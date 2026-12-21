//! Production WebGPU WGSL 1.0 compute shaders and static structural validator for `@cluesurf/link`.
//!
//! All six compute kernels operate exclusively over 32-bit integers (`u32`, `i32`, `atomic<u32>`)
//! with `INF = 0xFFFFFFFFu`, zero floating-point types, and zero randomness. Every kernel uses
//! 2D workgroup dispatch (`gid.y * params.grid_width + gid.x`) so dispatch dimensions remain
//! strictly within WebGPU's `65,535` per-axis workgroup limit at `10^5` to `10^7` state scales.

use std::collections::{BTreeMap, BTreeSet};

/// Sentinel representing unreachable discrete cost `infinity` in `u32` GPU buffers.
pub const WGSL_INF_LITERAL: &str = "0xFFFFFFFFu";

/// Maximum WebGPU 1.0 workgroups per dispatch axis (`maxComputeWorkgroupsPerDimension`).
pub const WEBGPU_MAX_WORKGROUPS_PER_DIM: u32 = 65_535;

/// Standard compute workgroup width across all six kernels.
pub const WEBGPU_WORKGROUP_SIZE_X: u32 = 64;

/// Compute exact 2D WebGPU dispatch dimensions `(dispatch_x, dispatch_y, grid_width)`
/// covering `total_invocations` threads without exceeding `65,535` workgroups on any axis.
#[inline]
pub const fn compute_dispatch_2d(total_invocations: u64) -> (u32, u32, u32) {
    if total_invocations == 0 {
        return (0, 0, 0);
    }
    let wg_size = WEBGPU_WORKGROUP_SIZE_X as u64;
    let total_wgs = total_invocations.div_ceil(wg_size);
    let max_dim = WEBGPU_MAX_WORKGROUPS_PER_DIM as u64;
    if total_wgs <= max_dim {
        let dx = total_wgs as u32;
        (dx, 1, dx * WEBGPU_WORKGROUP_SIZE_X)
    } else {
        let dx = WEBGPU_MAX_WORKGROUPS_PER_DIM;
        let dy = total_wgs.div_ceil(max_dim) as u32;
        (dx, dy, dx * WEBGPU_WORKGROUP_SIZE_X)
    }
}

/// 1. Exact discrete tropical `L_inf` ALT lower bound with `[N][K]` node-major forward and
/// reverse potentials plus optional modular cyclic coordinate `(theta(dst) - theta(src)) mod m`:
///
/// ```text
/// d_hat(src, dst) = max(
///     max_k (fwd[dst * K + k] monus fwd[src * K + k]),
///     max_k (rev[src * K + k] monus rev[dst * K + k]),
///     cyclic_scale * ((theta(dst) - theta(src)) mod m)
/// )
/// ```
///
/// Storing `[N][K]` node-major places all `K = 16` potentials of a node inside one contiguous
/// 64-byte cache line. When `K = N`, the forward table recovers the exact Yoneda isometry.
pub const TROPICAL_LINF_MONUS_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct TropicalParams {
    num_nodes: u32,
    num_anchors: u32,
    num_queries: u32,
    grid_width: u32,
    cyclic_modulus: u32,
    cyclic_scale: u32,
    use_reverse: u32,
    pad0: u32,
}

@group(0) @binding(0) var<uniform> params: TropicalParams;
@group(0) @binding(1) var<storage, read> fwd_potentials: array<u32>;
@group(0) @binding(2) var<storage, read> rev_potentials: array<u32>;
@group(0) @binding(3) var<storage, read> cyclic_coords: array<u32>;
@group(0) @binding(4) var<storage, read> queries: array<u32>;
@group(0) @binding(5) var<storage, read_write> out_dist: array<u32>;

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

fn cyclic_dist_u32(src_coord: u32, dst_coord: u32, modulus: u32, scale: u32) -> u32 {
    if (modulus == 0u || scale == 0u || src_coord == INF || dst_coord == INF) {
        return 0u;
    }
    let ts = src_coord % modulus;
    let td = dst_coord % modulus;
    var delta: u32 = 0u;
    if (td >= ts) {
        delta = td - ts;
    } else {
        delta = (modulus - ts) + td;
    }
    if (scale == 1u) {
        return delta;
    }
    let max_delta = (INF - 1u) / scale;
    if (delta > max_delta) {
        return INF - 1u;
    }
    return delta * scale;
}

@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let q = gid.y * params.grid_width + gid.x;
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
    let k_count = params.num_anchors;
    let src_base = src * k_count;
    let dst_base = dst * k_count;

    for (var k: u32 = 0u; k < k_count; k = k + 1u) {
        let fx = fwd_potentials[src_base + k];
        let fy = fwd_potentials[dst_base + k];
        let fwd_diff = cost_monus_u32(fy, fx);
        if (fwd_diff > acc) {
            acc = fwd_diff;
        }
        if (params.use_reverse != 0u) {
            let rx = rev_potentials[src_base + k];
            let ry = rev_potentials[dst_base + k];
            let rev_diff = cost_monus_u32(rx, ry);
            if (rev_diff > acc) {
                acc = rev_diff;
            }
        }
        if (acc == INF) {
            break;
        }
    }

    if (acc != INF && params.cyclic_modulus != 0u) {
        let cyc = cyclic_dist_u32(
            cyclic_coords[src],
            cyclic_coords[dst],
            params.cyclic_modulus,
            params.cyclic_scale
        );
        if (cyc > acc) {
            acc = cyc;
        }
    }

    out_dist[q] = acc;
}
"#;

/// 2. Lock-free parallel integer Bellman edge relaxation over CSR edges in `[N][K]` node-major
/// layout with 2D dispatch, pre-atomic load filtering (`cand < atomicLoad`), and workgroup-shared
/// `wg_changed` coalescing so `changed[0]` is written at most once per 64-thread workgroup.
pub const BELLMAN_ATOMIC_MIN_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct BellmanParams {
    num_nodes: u32,
    num_anchors: u32,
    grid_width: u32,
    pad0: u32,
}

@group(0) @binding(0) var<uniform> params: BellmanParams;
@group(0) @binding(1) var<storage, read> row_offsets: array<u32>;
@group(0) @binding(2) var<storage, read> col_indices: array<u32>;
@group(0) @binding(3) var<storage, read> weights: array<u32>;
@group(0) @binding(4) var<storage, read_write> dist: array<atomic<u32>>;
@group(0) @binding(5) var<storage, read_write> changed: array<atomic<u32>>;

var<workgroup> wg_changed: atomic<u32>;

fn sat_add(a: u32, b: u32) -> u32 {
    if (a == INF || b == INF) {
        return INF;
    }
    if (b >= INF - a) {
        return INF;
    }
    return a + b;
}

@compute @workgroup_size(64, 1, 1)
fn main(
    @builtin(global_invocation_id) gid: vec3<u32>,
    @builtin(local_invocation_index) lid: u32
) {
    if (lid == 0u) {
        atomicStore(&wg_changed, 0u);
    }
    workgroupBarrier();

    let total = params.num_nodes * params.num_anchors;
    let idx = gid.y * params.grid_width + gid.x;
    var local_changed: u32 = 0u;

    if (idx < total) {
        let u = idx / params.num_anchors;
        let k = idx % params.num_anchors;
        let du = atomicLoad(&dist[idx]);
        if (du != INF) {
            let edge_start = row_offsets[u];
            let edge_end = row_offsets[u + 1u];
            for (var e: u32 = edge_start; e < edge_end; e = e + 1u) {
                let v = col_indices[e];
                let w = weights[e];
                let cand = sat_add(du, w);
                let dst_idx = v * params.num_anchors + k;
                if (cand < atomicLoad(&dist[dst_idx])) {
                    let prev = atomicMin(&dist[dst_idx], cand);
                    if (cand < prev) {
                        local_changed = 1u;
                    }
                }
            }
        }
    }

    if (local_changed != 0u) {
        _ = atomicOr(&wg_changed, 1u);
    }
    workgroupBarrier();

    if (lid == 0u && atomicLoad(&wg_changed) != 0u) {
        _ = atomicOr(&changed[0u], 1u);
    }
}
"#;

/// 3. Sparse per-action CSR Spohn/Tropical ranked-belief propagation (`O(A * E)` memory)
/// with 2D dispatch, strict `action < num_actions` bounds checking, min-plus Viterbi updates,
/// and exact `cost_monus_u32` normalization (`normalize` entry point).
///
/// Recovers exact `Pow(S)` bitset belief filtering when transition and observation fault costs
/// lie in `{0, INF}`, while surviving noisy 1-bit sensor flips without collapsing to empty set.
pub const SPARSE_SPOHN_BELIEF_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;

struct SpohnBeliefParams {
    num_states: u32,
    num_actions: u32,
    num_beliefs: u32,
    grid_width: u32,
}

struct SparseBeliefEdge {
    target: u32,
    fault_cost: u32,
}

@group(0) @binding(0) var<uniform> params: SpohnBeliefParams;
@group(0) @binding(1) var<storage, read> row_offsets: array<u32>;
@group(0) @binding(2) var<storage, read> edges: array<SparseBeliefEdge>;
@group(0) @binding(3) var<storage, read> cur_ranks: array<u32>;
@group(0) @binding(4) var<storage, read> action_for_belief: array<u32>;
@group(0) @binding(5) var<storage, read> obs_faults: array<u32>;
@group(0) @binding(6) var<storage, read_write> next_ranks: array<atomic<u32>>;
@group(0) @binding(7) var<storage, read_write> min_rank_per_belief: array<atomic<u32>>;

fn sat_add(a: u32, b: u32) -> u32 {
    if (a == INF || b == INF) {
        return INF;
    }
    if (b >= INF - a) {
        return INF;
    }
    return a + b;
}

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

@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let total = params.num_beliefs * params.num_states;
    let idx = gid.y * params.grid_width + gid.x;
    if (idx >= total) {
        return;
    }

    let b = idx / params.num_states;
    let s = idx % params.num_states;
    let action = action_for_belief[b];
    if (action >= params.num_actions) {
        return;
    }

    let cur_r = cur_ranks[idx];
    if (cur_r == INF) {
        return;
    }

    let row_key = action * params.num_states + s;
    let edge_start = row_offsets[row_key];
    let edge_end = row_offsets[row_key + 1u];
    let belief_base = b * params.num_states;

    for (var e: u32 = edge_start; e < edge_end; e = e + 1u) {
        let edge = edges[e];
        let v = edge.target;
        if (v >= params.num_states) {
            continue;
        }
        let obs_f = obs_faults[belief_base + v];
        let cand = sat_add(sat_add(cur_r, edge.fault_cost), obs_f);
        if (cand != INF) {
            let dst_idx = belief_base + v;
            if (cand < atomicLoad(&next_ranks[dst_idx])) {
                _ = atomicMin(&next_ranks[dst_idx], cand);
            }
            if (cand < atomicLoad(&min_rank_per_belief[b])) {
                _ = atomicMin(&min_rank_per_belief[b], cand);
            }
        }
    }
}

@compute @workgroup_size(64, 1, 1)
fn normalize(@builtin(global_invocation_id) gid: vec3<u32>) {
    let total = params.num_beliefs * params.num_states;
    let idx = gid.y * params.grid_width + gid.x;
    if (idx >= total) {
        return;
    }

    let b = idx / params.num_states;
    let min_r = atomicLoad(&min_rank_per_belief[b]);
    if (min_r == INF || min_r == 0u) {
        return;
    }
    let cur_r = atomicLoad(&next_ranks[idx]);
    if (cur_r != INF) {
        atomicStore(&next_ranks[idx], cost_monus_u32(cur_r, min_r));
    }
}
"#;

/// 4. Arbitrary-width tiled integer Bitmask Pareto frontier dominance filter with 2D dispatch,
/// unsigned `u32` `total_steps` and `library_dl` objectives (eliminating `i32` negation wrap),
/// 16-byte `AgentProfileGpu` header matching Rust `#[repr(C)]` byte-for-byte, and workgroup
/// shared-memory tiling over rival blocks.
pub const PARETO_BITMASK_FRONTIER_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;
const TILE_SIZE: u32 = 64u;

struct ParetoParams {
    num_candidates: u32,
    words_per_mask: u32,
    grid_width: u32,
    last_word_mask: u32,
}

struct AgentProfileGpu {
    solved_count: u32,
    total_steps: u32,
    library_dl: u32,
    flags: u32,
}

@group(0) @binding(0) var<uniform> params: ParetoParams;
@group(0) @binding(1) var<storage, read> profiles: array<AgentProfileGpu>;
@group(0) @binding(2) var<storage, read> bitmasks: array<u32>;
@group(0) @binding(3) var<storage, read_write> non_dominated: array<u32>;

var<workgroup> tile_profiles: array<AgentProfileGpu, 64>;

fn active_word_mask(w: u32) -> u32 {
    if (w + 1u == params.words_per_mask) {
        return params.last_word_mask;
    }
    return 0xFFFFFFFFu;
}

fn dominates_tiled(
    rival: AgentProfileGpu,
    cand: AgentProfileGpu,
    rival_idx: u32,
    cand_idx: u32
) -> bool {
    if (rival.solved_count == INF || (rival.flags & 1u) != 0u) {
        return false;
    }

    // Fast scalar rejection using shared-memory rival header before global bitmask reads.
    if (rival.solved_count < cand.solved_count) {
        return false;
    }
    if (rival.total_steps > cand.total_steps) {
        return false;
    }
    if (rival.library_dl > cand.library_dl) {
        return false;
    }

    // Arbitrary-width specialist protection across all bitmask words.
    let w_count = params.words_per_mask;
    let cand_base = cand_idx * w_count;
    let rival_base = rival_idx * w_count;
    var mask_diff: bool = false;
    for (var w: u32 = 0u; w < w_count; w = w + 1u) {
        let wm = active_word_mask(w);
        let cw = bitmasks[cand_base + w] & wm;
        let rw = bitmasks[rival_base + w] & wm;
        if ((cw & (~rw)) != 0u) {
            return false;
        }
        if (cw != rw) {
            mask_diff = true;
        }
    }

    let strictly_better =
        (rival.solved_count > cand.solved_count) ||
        (rival.total_steps < cand.total_steps) ||
        (rival.library_dl < cand.library_dl) ||
        mask_diff;

    if (strictly_better) {
        return true;
    }

    // Canonical deterministic tie-break on exact duplicate profiles: retain lowest index.
    return rival_idx < cand_idx;
}

@compute @workgroup_size(64, 1, 1)
fn main(
    @builtin(global_invocation_id) gid: vec3<u32>,
    @builtin(local_invocation_index) lid: u32
) {
    let i = gid.y * params.grid_width + gid.x;
    let in_bounds = i < params.num_candidates;
    var cand: AgentProfileGpu = AgentProfileGpu(INF, 0u, 0u, 1u);
    var keep: u32 = 0u;
    if (in_bounds) {
        cand = profiles[i];
        if (cand.solved_count != INF && (cand.flags & 1u) == 0u) {
            keep = 1u;
        }
    }

    let num_tiles = (params.num_candidates + TILE_SIZE - 1u) / TILE_SIZE;
    for (var tile: u32 = 0u; tile < num_tiles; tile = tile + 1u) {
        let load_idx = tile * TILE_SIZE + lid;
        if (load_idx < params.num_candidates) {
            tile_profiles[lid] = profiles[load_idx];
        } else {
            tile_profiles[lid] = AgentProfileGpu(INF, 0u, 0u, 1u);
        }
        workgroupBarrier();

        if (keep == 1u) {
            let tile_base = tile * TILE_SIZE;
            let tile_end = min(TILE_SIZE, params.num_candidates - tile_base);
            for (var t: u32 = 0u; t < tile_end; t = t + 1u) {
                let j = tile_base + t;
                if (j == i) {
                    continue;
                }
                if (dominates_tiled(tile_profiles[t], cand, j, i)) {
                    keep = 0u;
                    break;
                }
            }
        }
        workgroupBarrier();
    }

    if (in_bounds) {
        non_dominated[i] = keep;
    }
}
"#;

/// 5. Parallel iterative CEGAR quotient decision tree evaluation over packed 16-byte
/// `QuotientNode` records with 2D dispatch.
///
/// Packing format of `QuotientNode` (16 bytes, matching Rust `#[repr(C)]`):
/// - `feature_idx`: integer feature channel index in `[0, feature_dim)`
/// - `op_and_thresh`: bits `31..30` select operator (`0 = Eq`, `1 = Ge`, `2 = Lt`, `3 = BitTest`),
///   bits `29..0` store threshold biased by `536870912` (`1 << 29`) for `Eq/Ge/Lt` or raw bitmask for `BitTest`
/// - `left_or_class`: output class id when leaf, else false-branch child node index
/// - `right_or_flag`: bit `31` = `1` for leaf (`0` for branch), bits `30..0` = true-branch child index
pub const QUOTIENT_TREE_EVAL_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;
const LEAF_FLAG: u32 = 0x80000000u;
const THRESH_MASK: u32 = 0x3FFFFFFFu;
const THRESH_BIAS: i32 = 536870912;

struct QuotientParams {
    num_samples: u32,
    feature_dim: u32,
    num_nodes: u32,
    grid_width: u32,
}

struct QuotientNode {
    feature_idx: u32,
    op_and_thresh: u32,
    left_or_class: u32,
    right_or_flag: u32,
}

@group(0) @binding(0) var<uniform> params: QuotientParams;
@group(0) @binding(1) var<storage, read> nodes: array<QuotientNode>;
@group(0) @binding(2) var<storage, read> features: array<i32>;
@group(0) @binding(3) var<storage, read_write> out_classes: array<u32>;

@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let s = gid.y * params.grid_width + gid.x;
    if (s >= params.num_samples) {
        return;
    }
    if (params.num_nodes == 0u) {
        out_classes[s] = INF;
        return;
    }

    let feat_base = s * params.feature_dim;
    var node_idx: u32 = 0u;
    var result: u32 = INF;
    let max_steps = min(params.num_nodes, 64u);

    for (var step: u32 = 0u; step < max_steps; step = step + 1u) {
        if (node_idx >= params.num_nodes) {
            result = INF;
            break;
        }
        let node = nodes[node_idx];
        if ((node.right_or_flag & LEAF_FLAG) != 0u) {
            result = node.left_or_class;
            break;
        }
        if (node.feature_idx >= params.feature_dim) {
            result = INF;
            break;
        }
        let val = features[feat_base + node.feature_idx];
        let op = (node.op_and_thresh >> 30u) & 3u;
        let payload = node.op_and_thresh & THRESH_MASK;
        var take_right: bool = false;
        if (op == 0u) {
            let thresh = i32(payload) - THRESH_BIAS;
            take_right = val == thresh;
        } else if (op == 1u) {
            let thresh = i32(payload) - THRESH_BIAS;
            take_right = val >= thresh;
        } else if (op == 2u) {
            let thresh = i32(payload) - THRESH_BIAS;
            take_right = val < thresh;
        } else {
            take_right = (u32(val) & payload) != 0u;
        }
        if (take_right) {
            node_idx = node.right_or_flag & 0x7FFFFFFFu;
        } else {
            node_idx = node.left_or_class;
        }
    }

    out_classes[s] = result;
}
"#;

/// 6. Parallel pure-integer linear MDL-weighted specialist candidate evaluator with 2D dispatch.
///
/// Each thread evaluates one packed specialist candidate action slice against a deterministic
/// dense transition table `(next_state_table[s * num_actions + a], step_cost_table[s * num_actions + a])`
/// and `state_flags[s]` (bit 0 = viable, bit 1 = goal), enforcing overflow-safe bounds checks
/// against every storage buffer length (`arrayLength`), enforcing `dl_bits <= max_dl_bits`,
/// rejecting illegal/non-viable/non-goal traces (`INF`), and computing an overflow-guarded
/// exact linear MDL-weighted integer cost score `dl_bits * mdl_weight + total_exec_cost`
/// (linear tradeoff score, not exponential Levin `t * 2^DL`).
pub const SPECIALIST_EVAL_MDL_WGSL: &str = r#"
const INF: u32 = 0xFFFFFFFFu;
const STATE_VIABLE_BIT: u32 = 1u;
const STATE_GOAL_BIT: u32 = 2u;
const CAND_DISABLED_BIT: u32 = 1u;

struct SpecialistEvalParams {
    num_candidates: u32,
    num_states: u32,
    num_actions: u32,
    initial_state: u32,
    max_dl_bits: u32,
    mdl_weight: u32,
    grid_width: u32,
    max_exec_steps: u32,
}

struct CandidateMeta {
    action_offset: u32,
    action_len: u32,
    dl_bits: u32,
    flags: u32,
}

struct CandidateEvalOut {
    status_valid: u32,
    total_exec_cost: u32,
    levin_mdl_score: u32,
    steps_executed: u32,
}

@group(0) @binding(0) var<uniform> params: SpecialistEvalParams;
@group(0) @binding(1) var<storage, read> candidate_meta: array<CandidateMeta>;
@group(0) @binding(2) var<storage, read> candidate_actions: array<u32>;
@group(0) @binding(3) var<storage, read> next_state_table: array<u32>;
@group(0) @binding(4) var<storage, read> step_cost_table: array<u32>;
@group(0) @binding(5) var<storage, read> state_flags: array<u32>;
@group(0) @binding(6) var<storage, read_write> out_results: array<CandidateEvalOut>;

fn sat_add_u32(a: u32, b: u32) -> u32 {
    if (a == INF || b == INF) {
        return INF;
    }
    if (b >= INF - a) {
        return INF;
    }
    return a + b;
}

fn sat_mul_u32(a: u32, b: u32) -> u32 {
    if (a == 0u || b == 0u) {
        return 0u;
    }
    if (a == INF || b == INF) {
        return INF;
    }
    let max_a = (INF - 1u) / b;
    if (a > max_a) {
        return INF;
    }
    return a * b;
}

@compute @workgroup_size(64, 1, 1)
fn main(@builtin(global_invocation_id) gid: vec3<u32>) {
    let row_base = sat_mul_u32(gid.y, params.grid_width);
    let cid = sat_add_u32(row_base, gid.x);
    if (cid == INF ||
        cid >= params.num_candidates ||
        cid >= arrayLength(&candidate_meta) ||
        cid >= arrayLength(&out_results)) {
        return;
    }

    let meta = candidate_meta[cid];
    let actions_len = arrayLength(&candidate_actions);
    let flags_len = arrayLength(&state_flags);
    let next_tbl_len = arrayLength(&next_state_table);
    let cost_tbl_len = arrayLength(&step_cost_table);

    if ((meta.flags & CAND_DISABLED_BIT) != 0u ||
        meta.dl_bits == 0u ||
        meta.dl_bits > params.max_dl_bits ||
        meta.action_len > params.max_exec_steps ||
        meta.action_offset > actions_len ||
        meta.action_len > actions_len - meta.action_offset ||
        params.initial_state >= params.num_states ||
        params.initial_state >= flags_len ||
        params.num_actions == 0u) {
        out_results[cid] = CandidateEvalOut(0u, INF, INF, 0u);
        return;
    }

    if ((state_flags[params.initial_state] & STATE_VIABLE_BIT) == 0u) {
        out_results[cid] = CandidateEvalOut(0u, INF, INF, 0u);
        return;
    }

    var cur_state: u32 = params.initial_state;
    var total_cost: u32 = 0u;
    var steps_executed: u32 = 0u;
    var valid: u32 = 1u;

    for (var step: u32 = 0u; step < meta.action_len; step = step + 1u) {
        let act = candidate_actions[meta.action_offset + step];
        if (act >= params.num_actions) {
            valid = 0u;
            break;
        }
        let tbl_idx = sat_add_u32(sat_mul_u32(cur_state, params.num_actions), act);
        if (tbl_idx == INF || tbl_idx >= next_tbl_len || tbl_idx >= cost_tbl_len) {
            valid = 0u;
            break;
        }
        let nxt = next_state_table[tbl_idx];
        let cost = step_cost_table[tbl_idx];
        if (nxt >= params.num_states || nxt >= flags_len || cost == INF) {
            valid = 0u;
            break;
        }
        if ((state_flags[nxt] & STATE_VIABLE_BIT) == 0u) {
            valid = 0u;
            break;
        }
        let next_total = sat_add_u32(total_cost, cost);
        if (next_total == INF) {
            valid = 0u;
            break;
        }
        total_cost = next_total;
        cur_state = nxt;
        steps_executed = steps_executed + 1u;
    }

    if (valid == 0u || cur_state >= flags_len || (state_flags[cur_state] & STATE_GOAL_BIT) == 0u) {
        out_results[cid] = CandidateEvalOut(0u, INF, INF, steps_executed);
        return;
    }

    let weighted_dl = sat_mul_u32(meta.dl_bits, params.mdl_weight);
    let levin_mdl_score = sat_add_u32(weighted_dl, total_cost);
    if (levin_mdl_score == INF) {
        out_results[cid] = CandidateEvalOut(0u, INF, INF, steps_executed);
        return;
    }

    out_results[cid] = CandidateEvalOut(1u, total_cost, levin_mdl_score, steps_executed);
}
"#;

/// Canonical list of all six WGSL 1.0 compute shaders paired with their names.
pub const ALL_WGSL_SHADERS: [(&str, &str); 6] = [
    ("TROPICAL_LINF_MONUS_WGSL", TROPICAL_LINF_MONUS_WGSL),
    ("BELLMAN_ATOMIC_MIN_WGSL", BELLMAN_ATOMIC_MIN_WGSL),
    ("SPARSE_SPOHN_BELIEF_WGSL", SPARSE_SPOHN_BELIEF_WGSL),
    ("PARETO_BITMASK_FRONTIER_WGSL", PARETO_BITMASK_FRONTIER_WGSL),
    ("QUOTIENT_TREE_EVAL_WGSL", QUOTIENT_TREE_EVAL_WGSL),
    ("SPECIALIST_EVAL_MDL_WGSL", SPECIALIST_EVAL_MDL_WGSL),
];

/// Result of statically auditing a WGSL 1.0 compute shader module.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WgslAuditReport {
    pub name: String,
    pub entry_points: Vec<String>,
    pub uniform_struct_bytes: BTreeMap<String, usize>,
    pub binding_count: usize,
    pub uses_workgroup_barrier: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Tok {
    Ident(String),
    Number(String),
    Punct(char),
}

fn strip_wgsl_comments(src: &str) -> Result<String, String> {
    let bytes = src.as_bytes();
    let mut out = String::with_capacity(src.len());
    let mut i = 0usize;
    while i < bytes.len() {
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'/' {
            i += 2;
            while i < bytes.len() && bytes[i] != b'\n' {
                i += 1;
            }
        } else if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'*' {
            i += 2;
            let mut closed = false;
            while i + 1 < bytes.len() {
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err("unterminated block comment".to_string());
            }
            out.push(' ');
        } else {
            out.push(bytes[i] as char);
            i += 1;
        }
    }
    Ok(out)
}

fn lex_wgsl(clean: &str) -> Result<Vec<Tok>, String> {
    let chars: Vec<char> = clean.chars().collect();
    let mut toks = Vec::new();
    let mut i = 0usize;
    while i < chars.len() {
        let c = chars[i];
        if c.is_ascii_whitespace() {
            i += 1;
            continue;
        }
        if c.is_ascii_alphabetic() || c == '_' {
            let start = i;
            i += 1;
            while i < chars.len() && (chars[i].is_ascii_alphanumeric() || chars[i] == '_') {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            toks.push(Tok::Ident(s));
        } else if c.is_ascii_digit() {
            let start = i;
            i += 1;
            while i < chars.len()
                && (chars[i].is_ascii_alphanumeric() || chars[i] == '_' || chars[i] == '.')
            {
                i += 1;
            }
            let s: String = chars[start..i].iter().collect();
            if s.contains('.') {
                return Err(format!("floating-point literal `{s}` is forbidden"));
            }
            toks.push(Tok::Number(s));
        } else {
            toks.push(Tok::Punct(c));
            i += 1;
        }
    }
    Ok(toks)
}

fn wgsl_type_layout(ty: &str) -> Option<(usize, usize)> {
    match ty {
        "u32" | "i32" => Some((4, 4)),
        "vec2" => Some((8, 8)),
        "vec3" => Some((12, 16)),
        "vec4" => Some((16, 16)),
        _ => None,
    }
}

#[inline]
fn align_up(offset: usize, align: usize) -> usize {
    if align == 0 {
        return offset;
    }
    let rem = offset % align;
    if rem == 0 {
        offset
    } else {
        offset + (align - rem)
    }
}

/// Perform full lexical and structural WGSL 1.0 validation:
/// - balanced delimiters (`{ }`, `( )`, `[ ]`)
/// - zero floats (`f32`, `f16`, `f64`, float literals) and zero randomness tokens
/// - zero negated `i32` cost fields (`neg_steps`, `neg_dl`)
/// - exact WGSL natural alignment & strict 16-byte uniform struct layout
/// - token-exact uniform field liveness (zero unused non-pad fields, no substring false passes)
/// - unique `@group(g) @binding(b)` declarations with <= 8 storage buffers per stage
/// - 2D workgroup dispatch (`gid.y` + `grid_width`) and `@workgroup_size(64, 1, 1)`
/// - uniform `workgroupBarrier()` safety (rejects early `return`, `if`/`else`/`switch`/`while`-guarded
///   barriers, and non-uniform `break`/`continue` targeting a barrier-containing loop)
pub fn validate_wgsl_module(name: &str, src: &str) -> Result<WgslAuditReport, String> {
    let clean = strip_wgsl_comments(src).map_err(|e| format!("{name}: {e}"))?;
    let toks = lex_wgsl(&clean).map_err(|e| format!("{name}: {e}"))?;

    // 1. Check balanced braces, parens, brackets, and forbidden identifiers
    let mut stack: Vec<char> = Vec::new();
    for tok in &toks {
        match tok {
            Tok::Ident(id) => {
                let low = id.to_ascii_lowercase();
                for bad in [
                    "f32",
                    "f16",
                    "f64",
                    "random",
                    "prng",
                    "rand",
                    "neg_steps",
                    "neg_dl",
                ] {
                    if low == bad {
                        return Err(format!("{name}: forbidden identifier `{id}`"));
                    }
                }
            }
            Tok::Punct(p) => match *p {
                '{' | '(' | '[' => stack.push(*p),
                '}' => {
                    if stack.pop() != Some('{') {
                        return Err(format!("{name}: unmatched `}}`"));
                    }
                }
                ')' => {
                    if stack.pop() != Some('(') {
                        return Err(format!("{name}: unmatched `)`"));
                    }
                }
                ']' => {
                    if stack.pop() != Some('[') {
                        return Err(format!("{name}: unmatched `]`"));
                    }
                }
                _ => {}
            },
            Tok::Number(_) => {}
        }
    }
    if !stack.is_empty() {
        return Err(format!("{name}: unclosed delimiter `{:?}`", stack));
    }

    if !clean.contains(WGSL_INF_LITERAL) {
        return Err(format!("{name}: missing `INF = {WGSL_INF_LITERAL}`"));
    }

    // 2. Parse struct declarations and compute exact WGSL-aligned byte sizes, alignments, and fields
    let mut structs: BTreeMap<String, (usize, usize, Vec<String>, bool)> = BTreeMap::new();
    let mut i = 0usize;
    while i < toks.len() {
        if let Tok::Ident(ref kw) = toks[i] {
            if kw == "struct" {
                let s_name = match toks.get(i + 1) {
                    Some(Tok::Ident(n)) => n.clone(),
                    _ => return Err(format!("{name}: expected struct name")),
                };
                if toks.get(i + 2) != Some(&Tok::Punct('{')) {
                    return Err(format!("{name}: expected `{{` after struct `{s_name}`"));
                }
                let mut j = i + 3;
                let mut offset = 0usize;
                let mut max_align = 1usize;
                let mut has_implicit_padding = false;
                let mut fields = Vec::new();
                while j < toks.len() && toks[j] != Tok::Punct('}') {
                    let fname = match &toks[j] {
                        Tok::Ident(f) => f.clone(),
                        _ => return Err(format!("{name}: expected field name in `{s_name}`")),
                    };
                    if toks.get(j + 1) != Some(&Tok::Punct(':')) {
                        return Err(format!("{name}: expected `:` after `{s_name}.{fname}`"));
                    }
                    let ftype = match toks.get(j + 2) {
                        Some(Tok::Ident(t)) => t.clone(),
                        _ => return Err(format!("{name}: expected type for `{s_name}.{fname}`")),
                    };
                    let (fsz, falign) = wgsl_type_layout(&ftype)
                        .ok_or_else(|| format!("{name}: unsupported field type `{ftype}`"))?;
                    let aligned_off = align_up(offset, falign);
                    if aligned_off != offset {
                        has_implicit_padding = true;
                    }
                    offset = aligned_off + fsz;
                    if falign > max_align {
                        max_align = falign;
                    }
                    fields.push(fname);
                    j += 3;
                    if toks.get(j) == Some(&Tok::Punct('<')) {
                        while j < toks.len() && toks[j] != Tok::Punct('>') {
                            j += 1;
                        }
                        j += 1;
                    }
                    if toks.get(j) == Some(&Tok::Punct(',')) {
                        j += 1;
                    }
                }
                // Official WGSL 1.0 forbids trailing semicolon after struct body
                if toks.get(j + 1) == Some(&Tok::Punct(';')) {
                    return Err(format!(
                        "{name}: WGSL 1.0 forbids trailing `;` after struct `{s_name}`"
                    ));
                }
                let final_size = align_up(offset, max_align);
                if final_size != offset {
                    has_implicit_padding = true;
                }
                structs.insert(s_name, (final_size, max_align, fields, has_implicit_padding));
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }

    // 3. Parse @group(g) @binding(b) var<...> declarations
    let mut bindings: BTreeSet<(u32, u32)> = BTreeSet::new();
    let mut storage_bindings = 0usize;
    let mut uniform_struct_bytes = BTreeMap::new();
    let mut uniform_var_fields: Vec<(String, String, Vec<String>)> = Vec::new();

    i = 0;
    while i < toks.len() {
        if toks[i] == Tok::Punct('@') && matches!(toks.get(i + 1), Some(Tok::Ident(s)) if s == "group") {
            let g = match toks.get(i + 3) {
                Some(Tok::Number(n)) => n.parse::<u32>().map_err(|_| format!("{name}: bad group"))?,
                _ => return Err(format!("{name}: malformed @group")),
            };
            // Expect @binding(b)
            let b = match (toks.get(i + 5), toks.get(i + 6), toks.get(i + 8)) {
                (Some(Tok::Punct('@')), Some(Tok::Ident(s)), Some(Tok::Number(n)))
                    if s == "binding" =>
                {
                    n.parse::<u32>().map_err(|_| format!("{name}: bad binding"))?
                }
                _ => return Err(format!("{name}: expected @binding after @group")),
            };
            if !bindings.insert((g, b)) {
                return Err(format!("{name}: duplicate binding @group({g}) @binding({b})"));
            }
            // Scan forward to `var<space...> name: Type;`
            let mut k = i + 10;
            let mut space = String::new();
            while k < toks.len() && toks[k] != Tok::Punct(';') {
                if matches!(&toks[k], Tok::Ident(w) if w == "var") && toks.get(k + 1) == Some(&Tok::Punct('<')) {
                    if let Some(Tok::Ident(sp)) = toks.get(k + 2) {
                        space = sp.clone();
                    }
                    while k < toks.len() && toks[k] != Tok::Punct('>') {
                        k += 1;
                    }
                    let var_name = match toks.get(k + 1) {
                        Some(Tok::Ident(vn)) => vn.clone(),
                        _ => return Err(format!("{name}: expected var name at binding ({g},{b})")),
                    };
                    let ty_name = match toks.get(k + 3) {
                        Some(Tok::Ident(tn)) => tn.clone(),
                        _ => return Err(format!("{name}: expected type for var `{var_name}`")),
                    };
                    if space == "storage" {
                        storage_bindings += 1;
                        // If array<StructType>, verify the element struct has zero implicit host/GPU padding.
                        if ty_name == "array"
                            && toks.get(k + 4) == Some(&Tok::Punct('<'))
                        {
                            if let Some(Tok::Ident(elem_ty)) = toks.get(k + 5) {
                                if let Some(&(sz, align, _, implicit_pad)) = structs.get(elem_ty) {
                                    if implicit_pad || sz % align != 0 {
                                        return Err(format!(
                                            "{name}: storage struct `{elem_ty}` has implicit padding or misaligned size {sz} (align {align})"
                                        ));
                                    }
                                }
                            }
                        }
                    } else if space == "uniform" {
                        let (sz, align, fields, implicit_pad) = structs
                            .get(&ty_name)
                            .ok_or_else(|| format!("{name}: unknown uniform struct `{ty_name}`"))?;
                        if *implicit_pad {
                            return Err(format!(
                                "{name}: uniform struct `{ty_name}` contains implicit alignment padding (align {align}, size {sz})"
                            ));
                        }
                        if sz % 16 != 0 {
                            return Err(format!(
                                "{name}: uniform struct `{ty_name}` size {sz} is not a multiple of 16 bytes"
                            ));
                        }
                        uniform_struct_bytes.insert(ty_name.clone(), *sz);
                        uniform_var_fields.push((var_name, ty_name, fields.clone()));
                    }
                    break;
                }
                k += 1;
            }
            i = k;
        }
        i += 1;
    }

    if storage_bindings > 8 {
        return Err(format!(
            "{name}: uses {storage_bindings} storage buffers (exceeds WebGPU 1.0 default limit of 8)"
        ));
    }

    // 4. Token-exact liveness check: every non-padding uniform field must be referenced as `var_name . field`
    for (var_name, ty_name, fields) in &uniform_var_fields {
        for field in fields {
            if field.starts_with("pad") {
                continue;
            }
            let used = toks.windows(3).any(|w| {
                matches!(
                    w,
                    [Tok::Ident(v), Tok::Punct('.'), Tok::Ident(f)]
                        if v == var_name && f == field
                )
            });
            if !used {
                return Err(format!(
                    "{name}: unused uniform field `{ty_name}.{field}` (`{var_name}.{field}` never read as token)"
                ));
            }
        }
    }

    // 5. Inspect every @compute entry point: workgroup_size, 2D dispatch, strict barrier uniformity
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum BlockKind {
        Root,
        ForLoop(usize),
        Conditional,
        Other,
    }

    let mut entry_points = Vec::new();
    let mut uses_workgroup_barrier = false;
    i = 0;
    while i < toks.len() {
        if toks[i] == Tok::Punct('@') && matches!(toks.get(i + 1), Some(Tok::Ident(s)) if s == "compute") {
            let mut k = i + 2;
            let mut saw_wg_size = false;
            while k < toks.len() {
                if toks[k] == Tok::Punct('@')
                    && matches!(toks.get(k + 1), Some(Tok::Ident(s)) if s == "workgroup_size")
                {
                    saw_wg_size = true;
                }
                if matches!(&toks[k], Tok::Ident(s) if s == "fn") {
                    break;
                }
                k += 1;
            }
            if !saw_wg_size {
                return Err(format!("{name}: @compute entry point missing @workgroup_size"));
            }
            let fn_name = match toks.get(k + 1) {
                Some(Tok::Ident(n)) => n.clone(),
                _ => return Err(format!("{name}: missing entry point function name")),
            };
            entry_points.push(fn_name.clone());

            // Find function body `{ ... }`
            let mut b = k + 2;
            while b < toks.len() && toks[b] != Tok::Punct('{') {
                b += 1;
            }
            if b >= toks.len() {
                return Err(format!("{name}: missing body for `{fn_name}`"));
            }
            let body_start = b;
            let mut depth = 0usize;
            while b < toks.len() {
                if toks[b] == Tok::Punct('{') {
                    depth += 1;
                } else if toks[b] == Tok::Punct('}') {
                    depth -= 1;
                    if depth == 0 {
                        break;
                    }
                }
                b += 1;
            }
            let body = &toks[body_start..=b];

            // Verify 2D dispatch (`gid.y` and `grid_width`) and strict barrier uniformity
            let mut saw_gid_y = false;
            let mut saw_grid_width = false;
            let mut first_return_pos: Option<usize> = None;
            let mut last_barrier_pos: Option<usize> = None;
            let mut block_stack: Vec<BlockKind> = Vec::new();
            let mut pending_kind: Option<BlockKind> = None;
            let mut loops_with_early_exit: BTreeSet<usize> = BTreeSet::new();
            let mut loops_with_barrier: BTreeSet<usize> = BTreeSet::new();

            for pos in 0..body.len() {
                match &body[pos] {
                    Tok::Ident(s) => {
                        if s == "gid"
                            && body.get(pos + 1) == Some(&Tok::Punct('.'))
                            && matches!(body.get(pos + 2), Some(Tok::Ident(f)) if f == "y")
                        {
                            saw_gid_y = true;
                        }
                        if s == "grid_width" {
                            saw_grid_width = true;
                        }
                        if s == "if" || s == "else" || s == "switch" || s == "while" {
                            pending_kind = Some(BlockKind::Conditional);
                        } else if s == "for" || s == "loop" {
                            pending_kind = Some(BlockKind::ForLoop(pos));
                        } else if s == "return" && first_return_pos.is_none() {
                            first_return_pos = Some(pos);
                        } else if s == "break" || s == "continue" {
                            // Attribute break/continue to its innermost enclosing loop
                            for bk in block_stack.iter().rev() {
                                if let BlockKind::ForLoop(loop_id) = bk {
                                    loops_with_early_exit.insert(*loop_id);
                                    break;
                                }
                            }
                        } else if s == "workgroupBarrier" {
                            uses_workgroup_barrier = true;
                            last_barrier_pos = Some(pos);
                            if block_stack.contains(&BlockKind::Conditional) {
                                return Err(format!(
                                    "{name}::{fn_name}: `workgroupBarrier()` inside conditional (`if`/`else`/`switch`/`while`) violates WGSL 1.0 uniformity"
                                ));
                            }
                            for bk in &block_stack {
                                if let BlockKind::ForLoop(loop_id) = bk {
                                    loops_with_barrier.insert(*loop_id);
                                }
                            }
                        }
                    }
                    Tok::Punct('{') => {
                        let kind = if pos == 0 {
                            BlockKind::Root
                        } else {
                            pending_kind.take().unwrap_or(BlockKind::Other)
                        };
                        block_stack.push(kind);
                    }
                    Tok::Punct('}') => {
                        block_stack.pop();
                    }
                    _ => {}
                }
            }

            if !saw_gid_y || !saw_grid_width {
                return Err(format!(
                    "{name}::{fn_name}: must use 2D dispatch (`gid.y * params.grid_width + gid.x`)"
                ));
            }
            if let (Some(ret_p), Some(bar_p)) = (first_return_pos, last_barrier_pos) {
                if ret_p < bar_p {
                    return Err(format!(
                        "{name}::{fn_name}: early `return` before `workgroupBarrier()` violates WGSL 1.0 uniformity"
                    ));
                }
            }
            for loop_id in loops_with_barrier {
                if loops_with_early_exit.contains(&loop_id) {
                    return Err(format!(
                        "{name}::{fn_name}: loop with `workgroupBarrier()` contains direct `break`/`continue` violating WGSL 1.0 uniformity"
                    ));
                }
            }
            i = b + 1;
            continue;
        }
        i += 1;
    }

    if entry_points.is_empty() {
        return Err(format!("{name}: no @compute entry point found"));
    }

    Ok(WgslAuditReport {
        name: name.to_string(),
        entry_points,
        uniform_struct_bytes,
        binding_count: bindings.len(),
        uses_workgroup_barrier,
    })
}
