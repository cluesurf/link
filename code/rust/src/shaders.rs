//! Production WebGPU WGSL compute shaders for the discrete deterministic Link engine.
//!
//! All four kernels operate exclusively over 32-bit integers (`u32`, `i32`, `atomic<u32>`)
//! with `INF = 0xFFFFFFFFu`. Because `(u32, min, INF)`, `(u32, max, 0)`, and `(u32, |, 0)`
//! are commutative, associative, idempotent semilattices, GPU execution is guaranteed to be
//! bit-for-bit identical to the multi-threaded Rust CPU engine regardless of thread schedule.

/// Sentinel representing unreachable discrete cost `infinity` in `u32` GPU buffers.
pub const WGSL_INF_LITERAL: &str = "0xFFFFFFFFu";

/// Compute exact discrete tropical `L_inf` Yoneda distances:
/// `d(x, y) = max_k (f_k(y) monus f_k(x))`
/// handling `INF = 0xFFFFFFFFu` (`INF monus INF = 0`, `INF monus fin = INF`, `fin monus INF = 0`).
pub const TROPICAL_LINF_MONUS_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct TropicalParams {
    num_nodes: u32,
    num_anchors: u32,
    num_queries: u32,
    pad0: u32,
};

@group(0) @binding(0) var<uniform> params: TropicalParams;
@group(0) @binding(1) var<storage, read> potentials: array<u32>;
@group(0) @binding(2) var<storage, read> queries: array<u32>;
@group(0) @binding(3) var<storage, read_write> out_dist: array<u32>;

fn cost_monus_u32(a: u32, b: u32) -> u32 {
    if (b == INF) {
        return 0u;
    }
    if (a == INF) {
        return INF;
    }
    if (a <= b) {
        return 0u;
    }
    return a - b;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let q = gid.x;
    if (q >= params.num_queries) {
        return;
    }

    let src = queries[q * 2u];
    let dst = queries[q * 2u + 1u];
    if (src >= params.num_nodes || dst >= params.num_nodes) {
        out_dist[q] = INF;
        return;
    }

    var acc: u32 = 0u;
    for (var k: u32 = 0u; k < params.num_anchors; k = k + 1u) {
        let row_base = k * params.num_nodes;
        let fx = potentials[row_base + src];
        let fy = potentials[row_base + dst];
        let diff = cost_monus_u32(fy, fx);
        if (diff > acc) {
            acc = diff;
        }
        if (acc == INF) {
            break;
        }
    }

    out_dist[q] = acc;
}
"#;

/// Lock-free parallel integer Bellman edge relaxation over CSR edges:
/// `atomicMin(&dist[k * num_nodes + v], sat_add(dist[k * num_nodes + u], w))`
/// Sets `changed[0] = 1u` via `atomicOr` whenever any distance strictly decreases.
pub const BELLMAN_ATOMIC_MIN_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct BellmanParams {
    num_nodes: u32,
    num_anchors: u32,
    num_edges: u32,
    pad0: u32,
};

@group(0) @binding(0) var<uniform> params: BellmanParams;
@group(0) @binding(1) var<storage, read> row_offsets: array<u32>;
@group(0) @binding(2) var<storage, read> col_indices: array<u32>;
@group(0) @binding(3) var<storage, read> weights: array<u32>;
@group(0) @binding(4) var<storage, read_write> dist: array<atomic<u32>>;
@group(0) @binding(5) var<storage, read_write> changed: array<atomic<u32>>;

fn sat_add(a: u32, b: u32) -> u32 {
    if (a == INF || b == INF) {
        return INF;
    }
    if (b >= INF - a) {
        return INF;
    }
    return a + b;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let total = params.num_anchors * params.num_nodes;
    let idx = gid.x;
    if (idx >= total) {
        return;
    }

    let k = idx / params.num_nodes;
    let u = idx % params.num_nodes;
    let du = atomicLoad(&dist[idx]);
    if (du == INF) {
        return;
    }

    let edge_start = row_offsets[u];
    let edge_end = row_offsets[u + 1u];
    let row_base = k * params.num_nodes;

    for (var e: u32 = edge_start; e < edge_end; e = e + 1u) {
        let v = col_indices[e];
        let w = weights[e];
        let cand = sat_add(du, w);
        let prev = atomicMin(&dist[row_base + v], cand);
        if (cand < prev) {
            _ = atomicOr(&changed[0u], 1u);
        }
    }
}
"#;

/// Parallel discrete powerset `Pow(S)` belief propagation:
/// `atomicOr(&next_belief[word], mask)` masked by exact observation filter `obs_masks`.
/// Supports batched beliefs `B`, state count `N`, and `W = ceil(N / 32)` words per belief.
pub const BELIEF_BITSET_STEP_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct BeliefParams {
    num_states: u32,
    words_per_belief: u32,
    num_beliefs: u32,
    pad0: u32,
};

@group(0) @binding(0) var<uniform> params: BeliefParams;
@group(0) @binding(1) var<storage, read> cur_beliefs: array<u32>;
@group(0) @binding(2) var<storage, read> action_for_belief: array<u32>;
@group(0) @binding(3) var<storage, read> adj_masks: array<u32>;
@group(0) @binding(4) var<storage, read> obs_masks: array<u32>;
@group(0) @binding(5) var<storage, read_write> next_belief: array<atomic<u32>>;

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let total = params.num_beliefs * params.num_states;
    let idx = gid.x;
    if (idx >= total) {
        return;
    }

    let b = idx / params.num_states;
    let s = idx % params.num_states;
    let w_stride = params.words_per_belief;
    let belief_base = b * w_stride;

    let src_word = cur_beliefs[belief_base + (s >> 5u)];
    if (((src_word >> (s & 31u)) & 1u) == 0u) {
        return;
    }

    let action = action_for_belief[b];
    if (action == INF) {
        return;
    }

    let adj_base = (action * params.num_states + s) * w_stride;
    for (var w: u32 = 0u; w < w_stride; w = w + 1u) {
        let mask = adj_masks[adj_base + w] & obs_masks[belief_base + w];
        if (mask != 0u) {
            let word = belief_base + w;
            _ = atomicOr(&next_belief[word], mask);
        }
    }
}
"#;

/// Parallel non-dominated Pareto dominance check across the exact integer vector:
/// `(solved_count, neg_steps, neg_dl, solved_bitmask_lo, solved_bitmask_hi)`.
/// Preserves every specialist whose solved bitmask contains a task unsolved by rival `j`.
/// Inactive slots carry `solved_count == 0xFFFFFFFFu`.
pub const PARETO_BITMASK_FRONTIER_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct ParetoParams {
    num_candidates: u32,
    pad0: u32,
    pad1: u32,
    pad2: u32,
};

struct AgentProfile {
    solved_count: u32,
    neg_steps: i32,
    neg_dl: i32,
    solved_bitmask_lo: u32,
    solved_bitmask_hi: u32,
    pad0: u32,
    pad1: u32,
    pad2: u32,
};

@group(0) @binding(0) var<uniform> params: ParetoParams;
@group(0) @binding(1) var<storage, read> profiles: array<AgentProfile>;
@group(0) @binding(2) var<storage, read_write> non_dominated: array<u32>;

fn dominates(rival: AgentProfile, cand: AgentProfile, rival_idx: u32, cand_idx: u32) -> bool {
    if (rival.solved_count == INF) {
        return false;
    }

    // Specialist bitmask protection: rival must solve every task that candidate solves.
    if ((cand.solved_bitmask_lo & (~rival.solved_bitmask_lo)) != 0u) {
        return false;
    }
    if ((cand.solved_bitmask_hi & (~rival.solved_bitmask_hi)) != 0u) {
        return false;
    }

    // Scalar objectives must be at least as strong.
    if (rival.solved_count < cand.solved_count) {
        return false;
    }
    if (rival.neg_steps < cand.neg_steps) {
        return false;
    }
    if (rival.neg_dl < cand.neg_dl) {
        return false;
    }

    let strictly_better =
        (rival.solved_count > cand.solved_count) ||
        (rival.neg_steps > cand.neg_steps) ||
        (rival.neg_dl > cand.neg_dl) ||
        (rival.solved_bitmask_lo != cand.solved_bitmask_lo) ||
        (rival.solved_bitmask_hi != cand.solved_bitmask_hi);

    if (strictly_better) {
        return true;
    }

    // Exact duplicate profile tie-break: retain the lowest canonical index.
    return rival_idx < cand_idx;
}

@compute @workgroup_size(64)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let i = gid.x;
    if (i >= params.num_candidates) {
        return;
    }

    let cand = profiles[i];
    if (cand.solved_count == INF) {
        non_dominated[i] = 0u;
        return;
    }

    var keep: u32 = 1u;
    for (var j: u32 = 0u; j < params.num_candidates; j = j + 1u) {
        if (j == i) {
            continue;
        }
        if (dominates(profiles[j], cand, j, i)) {
            keep = 0u;
            break;
        }
    }

    non_dominated[i] = keep;
}
"#;

/// Canonical list of all four WGSL compute shaders paired with their names.
pub const ALL_WGSL_SHADERS: [(&str, &str); 4] = [
    ("TROPICAL_LINF_MONUS_WGSL", TROPICAL_LINF_MONUS_WGSL),
    ("BELLMAN_ATOMIC_MIN_WGSL", BELLMAN_ATOMIC_MIN_WGSL),
    ("BELIEF_BITSET_STEP_WGSL", BELIEF_BITSET_STEP_WGSL),
    ("PARETO_BITMASK_FRONTIER_WGSL", PARETO_BITMASK_FRONTIER_WGSL),
];
