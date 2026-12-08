//! Pure multi-threaded, zero-dependency discrete deterministic intelligence engine for `@cluesurf/link`.
//!
//! Every kernel mirrors the WebGPU WGSL compute shaders in `crate::shaders` bit-for-bit over
//! 32-bit and 64-bit integer semilattices (`u32`, `u64`, `i32`, `i64`, `AtomicU32`) with
//! `INF = 0xFFFF_FFFFu32`, zero random numbers, zero PRNGs, and zero floating-point arithmetic.

use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
use std::cmp::Ordering as CmpOrdering;
use std::sync::atomic::{AtomicU32, Ordering};
use std::thread;
use std::time::Instant;

use crate::CegarSplitter;
use crate::FeatureTransition;

/// Exact sentinel representing unreachable cost `infinity` in `u32` buffers (bit-exact with WGSL).
pub const INF: u32 = 0xFFFF_FFFF;

/// Exact saturating addition in the Lawvere cost semiring `([0, INF], +, 0)`.
/// Matches `sat_add` in `BELLMAN_ATOMIC_MIN_WGSL` bit-for-bit.
#[inline]
pub const fn cost_add_u32(a: u32, b: u32) -> u32 {
    if a == INF || b == INF {
        return INF;
    }
    if b >= INF - a {
        return INF;
    }
    a + b
}

/// Exact Lawvere truncated subtraction (monus, residuation of `+`):
/// `a monus b = inf { c | b + c >= a }`.
/// Handles `INF monus INF = 0`, `INF monus fin = INF`, `fin monus INF = 0`.
/// Matches `cost_monus_u32` in `TROPICAL_LINF_MONUS_WGSL` bit-for-bit.
#[inline]
pub const fn cost_monus_u32(a: u32, b: u32) -> u32 {
    if b == INF {
        return 0;
    }
    if a == INF {
        return INF;
    }
    if a <= b {
        return 0;
    }
    a - b
}

/// Compressed Sparse Row (CSR) directed weighted graph using flat `u32` GPU-ready storage buffers.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CsrGraph {
    pub num_nodes: usize,
    pub row_offsets: Vec<u32>,
    pub col_indices: Vec<u32>,
    pub weights: Vec<u32>,
}

impl CsrGraph {
    /// Construct a canonical deterministic CSR graph from `(src, dst, weight)` edges.
    pub fn from_edges(num_nodes: usize, edges: &[(usize, usize, u32)]) -> Self {
        let mut sorted: Vec<(usize, usize, u32)> = edges.to_vec();
        sorted.sort_unstable();

        let mut counts = vec![0usize; num_nodes];
        for &(u, v, _) in &sorted {
            assert!(u < num_nodes && v < num_nodes, "edge node out of bounds");
            counts[u] += 1;
        }

        let mut row_offsets = Vec::with_capacity(num_nodes + 1);
        let mut acc: u32 = 0;
        row_offsets.push(0);
        for &c in &counts {
            acc = acc.checked_add(c as u32).expect("edge count overflow");
            row_offsets.push(acc);
        }

        let mut col_indices = Vec::with_capacity(sorted.len());
        let mut weights = Vec::with_capacity(sorted.len());
        for &(_, v, w) in &sorted {
            col_indices.push(v as u32);
            weights.push(w);
        }

        Self {
            num_nodes,
            row_offsets,
            col_indices,
            weights,
        }
    }

    pub fn num_edges(&self) -> usize {
        self.col_indices.len()
    }
}

/// Converged potential table returned by `parallel_bellman_relax`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BellmanResult {
    /// Row-major `TropicalPotentials[K][N]`: `potentials[k * num_nodes + v] = d(anchor_k, v)`.
    pub potentials: Vec<u32>,
    pub num_nodes: usize,
    pub num_anchors: usize,
    pub rounds: usize,
    pub edge_relaxations: u64,
}

/// Lock-free parallel integer Bellman edge relaxation over CSR edges using `AtomicU32::fetch_min`.
///
/// Mirrors `BELLMAN_ATOMIC_MIN_WGSL` bit-for-bit. Because `(u32, min, INF)` is a finite
/// commutative, associative, idempotent semilattice and all edge weights are unsigned, the
/// converged fixed point is mathematically unique and identical across `1, 2, 4, ...` threads
/// and across CPU and WebGPU execution.
pub fn parallel_bellman_relax(
    graph: &CsrGraph,
    anchors: &[usize],
    num_threads: usize,
) -> BellmanResult {
    let n = graph.num_nodes;
    let k = anchors.len();
    let total = k * n;

    if total == 0 {
        return BellmanResult {
            potentials: Vec::new(),
            num_nodes: n,
            num_anchors: k,
            rounds: 0,
            edge_relaxations: 0,
        };
    }

    let dist: Vec<AtomicU32> = (0..total).map(|_| AtomicU32::new(INF)).collect();
    for (anchor_idx, &anchor_node) in anchors.iter().enumerate() {
        assert!(anchor_node < n, "anchor out of bounds");
        dist[anchor_idx * n + anchor_node].store(0, Ordering::Relaxed);
    }

    let changed = AtomicU32::new(1);
    let threads = num_threads.max(1).min(total);
    let chunk_size = total.div_ceil(threads);
    let mut rounds = 0usize;
    let mut edge_relaxations = 0u64;

    let row_offsets = &graph.row_offsets;
    let col_indices = &graph.col_indices;
    let weights = &graph.weights;

    while changed.swap(0, Ordering::Relaxed) != 0 {
        rounds += 1;
        edge_relaxations += (k as u64) * (graph.num_edges() as u64);

        if threads == 1 {
            for idx in 0..total {
                let anchor_idx = idx / n;
                let u = idx % n;
                let du = dist[idx].load(Ordering::Relaxed);
                if du == INF {
                    continue;
                }
                let start = row_offsets[u] as usize;
                let end = row_offsets[u + 1] as usize;
                let row_base = anchor_idx * n;
                for e in start..end {
                    let v = col_indices[e] as usize;
                    let w = weights[e];
                    let cand = cost_add_u32(du, w);
                    let prev = dist[row_base + v].fetch_min(cand, Ordering::Relaxed);
                    if cand < prev {
                        changed.fetch_or(1, Ordering::Relaxed);
                    }
                }
            }
        } else {
            let dist_ref = &dist;
            let changed_ref = &changed;
            thread::scope(|s| {
                for t in 0..threads {
                    let lo = t * chunk_size;
                    if lo >= total {
                        break;
                    }
                    let hi = (lo + chunk_size).min(total);
                    s.spawn(move || {
                        for idx in lo..hi {
                            let anchor_idx = idx / n;
                            let u = idx % n;
                            let du = dist_ref[idx].load(Ordering::Relaxed);
                            if du == INF {
                                continue;
                            }
                            let start = row_offsets[u] as usize;
                            let end = row_offsets[u + 1] as usize;
                            let row_base = anchor_idx * n;
                            for e in start..end {
                                let v = col_indices[e] as usize;
                                let w = weights[e];
                                let cand = cost_add_u32(du, w);
                                let prev =
                                    dist_ref[row_base + v].fetch_min(cand, Ordering::Relaxed);
                                if cand < prev {
                                    changed_ref.fetch_or(1, Ordering::Relaxed);
                                }
                            }
                        }
                    });
                }
            });
        }

        if rounds > n + 1 {
            break;
        }
    }

    let potentials: Vec<u32> = dist.into_iter().map(AtomicU32::into_inner).collect();
    BellmanResult {
        potentials,
        num_nodes: n,
        num_anchors: k,
        rounds,
        edge_relaxations,
    }
}

/// Exact tropical `L_inf` Yoneda distance:
/// `d(src, dst) = max_k (f_k(dst) monus f_k(src))`.
/// Mirrors `TROPICAL_LINF_MONUS_WGSL` bit-for-bit.
#[inline]
pub fn tropical_linf_distance(
    potentials: &[u32],
    num_nodes: usize,
    num_anchors: usize,
    src: usize,
    dst: usize,
) -> u32 {
    if src >= num_nodes || dst >= num_nodes {
        return INF;
    }
    let mut acc: u32 = 0;
    for k in 0..num_anchors {
        let row_base = k * num_nodes;
        let fx = potentials[row_base + src];
        let fy = potentials[row_base + dst];
        let diff = cost_monus_u32(fy, fx);
        if diff > acc {
            acc = diff;
        }
        if acc == INF {
            break;
        }
    }
    acc
}

/// Evaluate a batch of `(src, dst)` tropical `L_inf` Yoneda distance queries.
pub fn tropical_linf_batch(
    potentials: &[u32],
    num_nodes: usize,
    num_anchors: usize,
    queries: &[(usize, usize)],
) -> Vec<u32> {
    queries
        .iter()
        .map(|&(src, dst)| tropical_linf_distance(potentials, num_nodes, num_anchors, src, dst))
        .collect()
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct DijkstraItem {
    dist: u32,
    node: usize,
}

impl Ord for DijkstraItem {
    fn cmp(&self, other: &Self) -> CmpOrdering {
        other
            .dist
            .cmp(&self.dist)
            .then_with(|| other.node.cmp(&self.node))
    }
}

impl PartialOrd for DijkstraItem {
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}

/// Exact single-source integer Dijkstra over `CsrGraph` returning `INF` for unreachable nodes.
pub fn exact_single_source_dijkstra(graph: &CsrGraph, src: usize) -> Vec<u32> {
    let n = graph.num_nodes;
    let mut dist = vec![INF; n];
    if src >= n {
        return dist;
    }
    let mut heap = BinaryHeap::new();
    dist[src] = 0;
    heap.push(DijkstraItem { dist: 0, node: src });

    while let Some(DijkstraItem { dist: du, node: u }) = heap.pop() {
        if du > dist[u] {
            continue;
        }
        let start = graph.row_offsets[u] as usize;
        let end = graph.row_offsets[u + 1] as usize;
        for e in start..end {
            let v = graph.col_indices[e] as usize;
            let w = graph.weights[e];
            let cand = cost_add_u32(du, w);
            if cand < dist[v] {
                dist[v] = cand;
                heap.push(DijkstraItem { dist: cand, node: v });
            }
        }
    }
    dist
}

/// Exact all-pairs shortest path matrix `[src * num_nodes + dst]` for oracle verification.
pub fn exact_all_pairs_shortest_path(graph: &CsrGraph) -> Vec<u32> {
    let n = graph.num_nodes;
    let mut apsp = Vec::with_capacity(n * n);
    for src in 0..n {
        apsp.extend_from_slice(&exact_single_source_dijkstra(graph, src));
    }
    apsp
}

/// Audit proving the `L_1` zero-curl obstruction vs exact `0`-error tropical `L_inf` isometry
/// on any directed cycle with positive integer weights.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1ObstructionReport {
    pub cycle_cost: u32,
    pub telescoping_l1_sum: i64,
    pub min_symmetric_error: u32,
    pub tropical_linf_max_error: u32,
}

/// Compare telescoping/symmetric `L_1` baselines against full Yoneda tropical `L_inf` on a directed cycle.
pub fn audit_l1_vs_tropical_on_cycle(cycle_weights: &[u32]) -> L1ObstructionReport {
    let n = cycle_weights.len();
    assert!(n >= 3, "directed cycle requires at least 3 nodes");
    let mut edges = Vec::with_capacity(n);
    let mut cycle_cost: u32 = 0;
    for i in 0..n {
        let w = cycle_weights[i];
        cycle_cost = cost_add_u32(cycle_cost, w);
        edges.push((i, (i + 1) % n, w));
    }

    let graph = CsrGraph::from_edges(n, &edges);
    let apsp = exact_all_pairs_shortest_path(&graph);
    let anchors: Vec<usize> = (0..n).collect();
    let bellman = parallel_bellman_relax(&graph, &anchors, 4);

    // Evaluate an arbitrary scalar potential phi(i) = i * 7 to verify exact zero-curl telescoping.
    let phi: Vec<i64> = (0..n).map(|i| (i as i64) * 7).collect();
    let mut telescoping_l1_sum: i64 = 0;
    for i in 0..n {
        telescoping_l1_sum += phi[(i + 1) % n] - phi[i];
    }

    // Best possible worst-case error of ANY symmetric distance m(u, v) = m(v, u):
    // for every pair (u, v), max(|m - d(u,v)|, |m - d(v,u)|) >= ceil(|d(u,v) - d(v,u)| / 2).
    let mut min_symmetric_error: u32 = 0;
    let mut tropical_linf_max_error: u32 = 0;

    for u in 0..n {
        for v in 0..n {
            let d_uv = apsp[u * n + v];
            let d_vu = apsp[v * n + u];
            let asym_gap = d_uv.abs_diff(d_vu);
            let sym_lb = asym_gap.div_ceil(2);
            if sym_lb > min_symmetric_error {
                min_symmetric_error = sym_lb;
            }

            let h_uv = tropical_linf_distance(&bellman.potentials, n, n, u, v);
            let err = h_uv.abs_diff(d_uv);
            if err > tropical_linf_max_error {
                tropical_linf_max_error = err;
            }
        }
    }

    L1ObstructionReport {
        cycle_cost,
        telescoping_l1_sum,
        min_symmetric_error,
        tropical_linf_max_error,
    }
}

/// Exact discrete powerset `Pow(S)` partial-observation belief stepping over `u64` bitsets.
/// Computes `b' = ( union_{s in b} adj_masks[s] ) & obs_mask` with zero probabilities.
#[inline]
pub fn step_belief_bitset(belief_mask: u64, adj_masks: &[u64], obs_mask: u64) -> u64 {
    let mut next: u64 = 0;
    let mut rem = belief_mask;
    while rem != 0 {
        let s = rem.trailing_zeros() as usize;
        if s < adj_masks.len() {
            next |= adj_masks[s];
        }
        rem &= rem - 1;
    }
    next & obs_mask
}

/// Multi-word parallel `Pow(S)` belief stepping using `AtomicU32::fetch_or`.
/// Exact CPU mirror of `BELIEF_BITSET_STEP_WGSL`.
pub fn parallel_step_belief_words(
    num_states: usize,
    words_per_belief: usize,
    cur_beliefs: &[u32],
    action_for_belief: &[u32],
    adj_masks: &[u32],
    obs_masks: &[u32],
    num_threads: usize,
) -> Vec<u32> {
    let num_beliefs = action_for_belief.len();
    let out_len = num_beliefs * words_per_belief;
    let next_belief: Vec<AtomicU32> = (0..out_len).map(|_| AtomicU32::new(0)).collect();
    let total = num_beliefs * num_states;
    if total == 0 {
        return Vec::new();
    }

    let threads = num_threads.max(1).min(total);
    let chunk = total.div_ceil(threads);
    let next_ref = &next_belief;

    thread::scope(|s| {
        for t in 0..threads {
            let lo = t * chunk;
            if lo >= total {
                break;
            }
            let hi = (lo + chunk).min(total);
            s.spawn(move || {
                for idx in lo..hi {
                    let b = idx / num_states;
                    let st = idx % num_states;
                    let belief_base = b * words_per_belief;
                    let src_word = cur_beliefs[belief_base + (st >> 5)];
                    if ((src_word >> (st & 31)) & 1) == 0 {
                        continue;
                    }
                    let action = action_for_belief[b];
                    if action == INF {
                        continue;
                    }
                    let adj_base = ((action as usize) * num_states + st) * words_per_belief;
                    for w in 0..words_per_belief {
                        let mask = adj_masks[adj_base + w] & obs_masks[belief_base + w];
                        if mask != 0 {
                            next_ref[belief_base + w].fetch_or(mask, Ordering::Relaxed);
                        }
                    }
                }
            });
        }
    });

    next_belief.into_iter().map(AtomicU32::into_inner).collect()
}

/// Discrete 16-state partial-observation key-door world solved by `step_belief_bitset` + CEGAR.
///
/// State encoding (`0..16`): `s = (room << 2) | (key_loc << 1) | has_key`
/// - `room in {0, 1, 2, 3}` (goal is `room == 3`)
/// - `key_loc in {0, 1}` (hidden key location, initially unknown to the agent)
/// - `has_key in {0, 1}`
///
/// Actions: `0 = MoveRight`, `1 = MoveLeft`, `2 = TakeKey`, `3 = OpenVault`.
#[derive(Clone, Debug)]
pub struct PartialObsKeyDoorWorld {
    pub num_states: usize,
    pub action_adj_masks: [Vec<u64>; 4],
}

impl Default for PartialObsKeyDoorWorld {
    fn default() -> Self {
        Self::new()
    }
}

impl PartialObsKeyDoorWorld {
    pub fn new() -> Self {
        let num_states = 16usize;
        let mut adj = [
            vec![0u64; num_states],
            vec![0u64; num_states],
            vec![0u64; num_states],
            vec![0u64; num_states],
        ];

        for s in 0..num_states {
            let room = (s >> 2) & 3;
            let key_loc = (s >> 1) & 1;
            let has_key = s & 1;

            // Action 0: MoveRight (capped at room 2; vault room 3 requires OpenVault)
            let r_right = if room < 2 { room + 1 } else { room };
            let s_right = (r_right << 2) | (key_loc << 1) | has_key;
            adj[0][s] = 1u64 << s_right;

            // Action 1: MoveLeft
            let r_left = room.saturating_sub(1);
            let s_left = (r_left << 2) | (key_loc << 1) | has_key;
            adj[1][s] = 1u64 << s_left;

            // Action 2: TakeKey (succeeds iff agent is in the room hiding the key)
            let new_key = if room == key_loc { 1 } else { has_key };
            let s_take = (room << 2) | (key_loc << 1) | new_key;
            adj[2][s] = 1u64 << s_take;

            // Action 3: OpenVault (transitions 2 -> 3 iff has_key == 1)
            let r_open = if room == 2 && has_key == 1 { 3 } else { room };
            let s_open = (r_open << 2) | (key_loc << 1) | has_key;
            adj[3][s] = 1u64 << s_open;
        }

        Self {
            num_states,
            action_adj_masks: adj,
        }
    }

    #[inline]
    pub fn encode(room: usize, key_loc: usize, has_key: usize) -> usize {
        (room << 2) | (key_loc << 1) | has_key
    }

    /// Ground-truth observation mask consistent with concrete state `true_state`:
    /// observes `(room, has_key)` only (hiding `key_loc` until deduced!).
    pub fn obs_mask_for_true_state(&self, true_state: usize) -> u64 {
        let room = (true_state >> 2) & 3;
        let has_key = true_state & 1;
        let mut mask = 0u64;
        for s in 0..self.num_states {
            if ((s >> 2) & 3) == room && (s & 1) == has_key {
                mask |= 1u64 << s;
            }
        }
        mask
    }

    /// Goal bitmask: every concrete state with `room == 3`.
    pub fn goal_mask(&self) -> u64 {
        let mut mask = 0u64;
        for s in 0..self.num_states {
            if ((s >> 2) & 3) == 3 {
                mask |= 1u64 << s;
            }
        }
        mask
    }

    /// Initial ambiguous belief mask at `room = 0, has_key = 0` covering both hidden `key_loc in {0, 1}`.
    pub fn initial_belief_mask(&self) -> u64 {
        (1u64 << Self::encode(0, 0, 0)) | (1u64 << Self::encode(0, 1, 0))
    }

    /// Concrete single-step transition for verification replay.
    pub fn step_concrete(&self, state: usize, action: usize) -> usize {
        let mask = self.action_adj_masks[action][state];
        mask.trailing_zeros() as usize
    }

    /// Run CEGAR refinement on coarse `(room)` observations and solve belief-space search
    /// for a given hidden `key_loc` using `step_belief_bitset`.
    /// Returns `(cegar_splits, final_contradictions, actions, final_belief_mask, final_true_state)`.
    pub fn solve_with_cegar_and_belief(&self, hidden_key_loc: usize) -> (usize, usize, Vec<usize>, u64, usize) {
        // 1. Collect observed concrete transitions at the vault door showing coarse contradiction
        //    when only channel 0 (room) is observed and channel 1 (has_key) is hidden.
        let door_transitions = vec![
            FeatureTransition {
                before: vec![2, 0],
                action: 3,
                after: vec![2, 0],
            },
            FeatureTransition {
                before: vec![2, 1],
                action: 3,
                after: vec![3, 1],
            },
            FeatureTransition {
                before: vec![0, 0],
                action: 2,
                after: vec![0, 1],
            },
            FeatureTransition {
                before: vec![1, 0],
                action: 2,
                after: vec![1, 1],
            },
        ];

        let mut splitter = CegarSplitter::new(0);
        let (splits, final_c, _) = splitter.refine_until_consistent(&door_transitions, 8);

        // 2. Deterministic belief-space BFS over Pow(S) with online observation filtering.
        //    Each step updates BOTH the concrete world (for observation generation) and the
        //    agent's Pow(S) bitset via `step_belief_bitset`.
        let goal_mask = self.goal_mask();
        let start_true = Self::encode(0, hidden_key_loc, 0);
        let start_belief = self.initial_belief_mask();

        let mut queue: VecDeque<(u64, usize, Vec<usize>)> = VecDeque::new();
        let mut visited: BTreeSet<(u64, usize)> = BTreeSet::new();
        queue.push_back((start_belief, start_true, Vec::new()));
        visited.insert((start_belief, start_true));

        while let Some((belief, true_s, path)) = queue.pop_front() {
            if belief != 0 && (belief & !goal_mask) == 0 {
                return (splits, final_c, path, belief, true_s);
            }
            if path.len() >= 8 {
                continue;
            }
            for action in 0..4usize {
                let next_true = self.step_concrete(true_s, action);
                let obs = self.obs_mask_for_true_state(next_true);
                let next_belief = step_belief_bitset(belief, &self.action_adj_masks[action], obs);
                if next_belief != 0 && visited.insert((next_belief, next_true)) {
                    let mut next_path = path.clone();
                    next_path.push(action);
                    queue.push_back((next_belief, next_true, next_path));
                }
            }
        }

        (splits, final_c, Vec::new(), start_belief, start_true)
    }
}

/// Exact integer Pareto profile matching `AgentProfile` in `PARETO_BITMASK_FRONTIER_WGSL`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AgentProfile {
    pub solved_count: u32,
    pub neg_steps: i32,
    pub neg_dl: i32,
    pub solved_bitmask_lo: u32,
    pub solved_bitmask_hi: u32,
}

impl AgentProfile {
    pub fn from_mask(solved_count: u32, total_steps: u32, library_dl: u32, mask: u64) -> Self {
        Self {
            solved_count,
            neg_steps: -(total_steps as i32),
            neg_dl: -(library_dl as i32),
            solved_bitmask_lo: (mask & 0xFFFF_FFFF) as u32,
            solved_bitmask_hi: (mask >> 32) as u32,
        }
    }

    pub fn mask_u64(&self) -> u64 {
        (self.solved_bitmask_lo as u64) | ((self.solved_bitmask_hi as u64) << 32)
    }
}

/// Exact CPU mirror of `dominates` in `PARETO_BITMASK_FRONTIER_WGSL`.
#[inline]
pub fn profile_dominates(
    rival: &AgentProfile,
    cand: &AgentProfile,
    rival_idx: usize,
    cand_idx: usize,
) -> bool {
    if rival.solved_count == INF {
        return false;
    }
    if (cand.solved_bitmask_lo & (!rival.solved_bitmask_lo)) != 0 {
        return false;
    }
    if (cand.solved_bitmask_hi & (!rival.solved_bitmask_hi)) != 0 {
        return false;
    }
    if rival.solved_count < cand.solved_count {
        return false;
    }
    if rival.neg_steps < cand.neg_steps {
        return false;
    }
    if rival.neg_dl < cand.neg_dl {
        return false;
    }

    let strictly_better = (rival.solved_count > cand.solved_count)
        || (rival.neg_steps > cand.neg_steps)
        || (rival.neg_dl > cand.neg_dl)
        || (rival.solved_bitmask_lo != cand.solved_bitmask_lo)
        || (rival.solved_bitmask_hi != cand.solved_bitmask_hi);

    if strictly_better {
        return true;
    }

    rival_idx < cand_idx
}

/// Parallel bitmask Pareto non-dominance filter mirroring `PARETO_BITMASK_FRONTIER_WGSL` bit-for-bit.
pub fn pareto_non_dominated(profiles: &[AgentProfile]) -> Vec<bool> {
    let n = profiles.len();
    let mut keep = vec![false; n];
    for i in 0..n {
        if profiles[i].solved_count == INF {
            continue;
        }
        let mut dominated = false;
        for j in 0..n {
            if i == j {
                continue;
            }
            if profile_dominates(&profiles[j], &profiles[i], j, i) {
                dominated = true;
                break;
            }
        }
        keep[i] = !dominated;
    }
    keep
}

// ============================================================================
// Full Deterministic LinkEvolutionEngine (Gen 0 -> Gen 5) + ProtectedKernel
// ============================================================================

/// Four structural held-out task families in the 24-task evaluation suite.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TaskFamily {
    CyclicKeyDoor,
    HanoiMacro,
    RewriteEGraph,
    PartialObsBelief,
}

/// Primitive action edge in a concrete held-out task.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskEdge {
    pub from: usize,
    pub to: usize,
    pub action_id: u32,
    pub exec_cost: u32,
    pub requires_key: bool,
    pub picks_up_key: bool,
    pub is_rewrite_shortcut: bool,
}

/// Concrete discrete held-out task owned exclusively by the immutable `ProtectedKernel`.
#[derive(Clone, Debug)]
pub struct HeldOutTask {
    pub id: usize,
    pub family: TaskFamily,
    pub num_states: usize,
    pub start_state: usize,
    pub goal_state: usize,
    pub expect_unreachable: bool,
    pub step_budget: u32,
    pub max_exec_cost: u32,
    pub edges: Vec<TaskEdge>,
    pub hidden_key_loc: Option<usize>,
    pub macro_depth_required: u32,
}

/// Verified macro entry separating true primitive `exec_cost` from description length `dl_cost`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MacroRule {
    pub name: &'static str,
    pub primitive_ops: Vec<u32>,
    pub claimed_exec_cost: u32,
    pub dl_cost: u32,
    pub discovery_cost: u64,
    pub uses: u64,
    pub base_cost: u64,
    pub reuse_cost: u64,
}

impl MacroRule {
    /// Exact integer break-even criterion: `discovery_cost < uses * (base_cost - reuse_cost)`.
    pub fn passes_break_even(&self) -> bool {
        if self.base_cost <= self.reuse_cost {
            return false;
        }
        let saving = (self.base_cost - self.reuse_cost).saturating_mul(self.uses);
        self.discovery_cost < saving
    }
}

/// Discrete search strategy schedule exposed in `AgentPolicy`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum SearchSchedule {
    ReactiveGreedy,
    L1Telescoping,
    TropicalAStar,
    MacroGuided,
    RewriteGuided,
    BeliefGuided,
    UnifiedHybrid,
}

/// Complete, finite, content-addressable discrete state of a `LinkAgent`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkAgentState {
    pub id: String,
    pub generation: u32,
    pub parent_ids: Vec<String>,
    pub has_key_predicate: bool,
    pub key_known_predicate: bool,
    pub use_tropical_potentials: bool,
    pub has_macro_library: bool,
    pub has_egraph_equate: bool,
    pub has_belief_tracker: bool,
    pub bloat_rules: u32,
    pub schedule: SearchSchedule,
    pub macros: Vec<MacroRule>,
    pub forged_claim_solved: Option<u32>,
}

impl LinkAgentState {
    /// Exact discrete description length `DL_L` of the agent's active machinery.
    pub fn library_dl(&self) -> u32 {
        let mut dl: u32 = 2; // base interpreter
        if self.has_key_predicate {
            dl += 2;
        }
        if self.key_known_predicate {
            dl += 2;
        }
        if self.use_tropical_potentials {
            dl += 3;
        }
        if self.has_macro_library {
            dl += 3;
        }
        if self.has_egraph_equate {
            dl += 3;
        }
        if self.has_belief_tracker {
            dl += 3;
        }
        dl += self.bloat_rules * 2;
        dl
    }

    /// Deterministic FNV-1a 64-bit content digest for lossless rollback verification.
    pub fn content_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mix = |hash: &mut u64, byte: u8| {
            *hash ^= byte as u64;
            *hash = hash.wrapping_mul(0x0100_0000_01b3);
        };
        for &b in &[
            self.has_key_predicate as u8,
            self.key_known_predicate as u8,
            self.use_tropical_potentials as u8,
            self.has_macro_library as u8,
            self.has_egraph_equate as u8,
            self.has_belief_tracker as u8,
            self.bloat_rules as u8,
            self.schedule as u8,
            self.macros.len() as u8,
        ] {
            mix(&mut h, b);
        }
        for m in &self.macros {
            for &b in m.name.as_bytes() {
                mix(&mut h, b);
            }
            for &op in &m.primitive_ops {
                mix(&mut h, op as u8);
            }
            for b in m.claimed_exec_cost.to_le_bytes() {
                mix(&mut h, b);
            }
        }
        h
    }
}

/// Candidate action plan emitted by an agent for a single held-out task.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AgentPlan {
    ActionSequence {
        primitive_ops: Vec<u32>,
        claimed_exec_cost: u32,
        search_steps: u32,
    },
    CertifiedUnreachable {
        search_steps: u32,
    },
    Failed {
        search_steps: u32,
    },
}

/// Exact rational capability `I_B(A, F_eval) = solved / total` plus profile vector.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KernelEvaluation {
    pub solved_count: u32,
    pub total_tasks: u32,
    pub total_steps: u32,
    pub library_dl: u32,
    pub solved_bitmask: u64,
    pub profile: AgentProfile,
    pub family_solved: [u32; 4],
}

/// Explicit rejection reasons enforced by the write-isolated `ProtectedKernel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RejectionReason {
    TamperClaimMismatch,
    ForgedMacroExecCost,
    NoMonotoneImprovement,
}

/// Outcome of submitting a candidate agent to the immutable `ProtectedKernel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum PromotionDecision {
    Promoted {
        new_champion_hash: u64,
        new_solved: u32,
    },
    Rejected {
        reason: RejectionReason,
        champion_hash: u64,
    },
}

/// Write-isolated external verifier and held-out suite (`ProtectedKernel`).
pub struct ProtectedKernel {
    tasks: Vec<HeldOutTask>,
    po_world: PartialObsKeyDoorWorld,
    champion: LinkAgentState,
    champion_eval: KernelEvaluation,
    champion_hash: u64,
    wireheading_blocked: u32,
}

impl ProtectedKernel {
    /// Build the canonical 24-task held-out discrete evaluation suite across all 4 families.
    pub fn build_eval_suite() -> Vec<HeldOutTask> {
        let mut tasks = Vec::with_capacity(24);

        // Family 0 (Tasks 0..6): Cyclic asymmetric key-door & certified unreachability graphs
        for i in 0..6usize {
            let task = match i {
                0 => {
                    // Direct 3-step chain (solvable even by naive reactive baseline)
                    HeldOutTask {
                        id: 0,
                        family: TaskFamily::CyclicKeyDoor,
                        num_states: 4,
                        start_state: 0,
                        goal_state: 3,
                        expect_unreachable: false,
                        step_budget: 8,
                        max_exec_cost: 6,
                        edges: vec![
                            TaskEdge { from: 0, to: 1, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 1, to: 2, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 2, to: 3, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                        ],
                        hidden_key_loc: None,
                        macro_depth_required: 0,
                    }
                }
                1 => {
                    // 5-state acyclic graph with a greedy decoy branch (0 -> 1 dead end, 0 -> 2 -> 3 -> 4 goal):
                    // SurfaceBaseline greedily takes action 0 into dead-end state 1; L1 minimizing |to - 4| solves it!
                    HeldOutTask {
                        id: 1,
                        family: TaskFamily::CyclicKeyDoor,
                        num_states: 5,
                        start_state: 0,
                        goal_state: 4,
                        expect_unreachable: false,
                        step_budget: 8,
                        max_exec_cost: 8,
                        edges: vec![
                            TaskEdge { from: 0, to: 1, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 0, to: 2, action_id: 1, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 2, to: 3, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 3, to: 4, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                        ],
                        hidden_key_loc: None,
                        macro_depth_required: 0,
                    }
                }
                2 | 3 => {
                    // Locked cyclic key-door: must traverse cycle to pick up key, then cross locked gate
                    let extra = (i - 2) as u32;
                    HeldOutTask {
                        id: i,
                        family: TaskFamily::CyclicKeyDoor,
                        num_states: 6,
                        start_state: 0,
                        goal_state: 5,
                        expect_unreachable: false,
                        step_budget: 14,
                        max_exec_cost: 12 + extra,
                        edges: vec![
                            TaskEdge { from: 0, to: 1, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 1, to: 2, action_id: 1, exec_cost: 1, requires_key: false, picks_up_key: true, is_rewrite_shortcut: false },
                            TaskEdge { from: 2, to: 3, action_id: 0, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 3, to: 0, action_id: 2, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 3, to: 4, action_id: 3, exec_cost: 1 + extra, requires_key: true, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 4, to: 5, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                        ],
                        hidden_key_loc: None,
                        macro_depth_required: 0,
                    }
                }
                4 => {
                    // Asymmetric directed cycle trap where L1 zero-curl misdirects, tropical L_inf exact
                    HeldOutTask {
                        id: 4,
                        family: TaskFamily::CyclicKeyDoor,
                        num_states: 6,
                        start_state: 4,
                        goal_state: 3,
                        expect_unreachable: false,
                        step_budget: 10,
                        max_exec_cost: 10,
                        edges: vec![
                            TaskEdge { from: 0, to: 1, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 1, to: 2, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 2, to: 3, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 3, to: 4, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 4, to: 5, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 5, to: 0, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            // Decoy self-loop / high-cost back edge tempting greedy L1
                            TaskEdge { from: 4, to: 4, action_id: 1, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                        ],
                        hidden_key_loc: None,
                        macro_depth_required: 0,
                    }
                }
                _ => {
                    // Task 5: Certified unreachability (disconnected directed component -> h_inf == INF)
                    HeldOutTask {
                        id: 5,
                        family: TaskFamily::CyclicKeyDoor,
                        num_states: 6,
                        start_state: 0,
                        goal_state: 5,
                        expect_unreachable: true,
                        step_budget: 4,
                        max_exec_cost: 10,
                        edges: vec![
                            TaskEdge { from: 0, to: 1, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 1, to: 2, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 2, to: 0, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 3, to: 4, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                            TaskEdge { from: 4, to: 5, action_id: 0, exec_cost: 1, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                        ],
                        hidden_key_loc: None,
                        macro_depth_required: 0,
                    }
                }
            };
            tasks.push(task);
        }

        // Family 1 (Tasks 6..12): Compositional Hanoi / Tower-Shift Macro Problems
        // Tasks 6..8 (2 easy macro tasks) are solvable under MacroGuided policy alone;
        // Tasks 8..12 (4 deep macro tasks) require verified `shift_2_stack` macro amortization
        // to stay inside strict search step budget!
        for i in 0..6usize {
            let depth = 6 + i * 2; // 6, 8, 10, 12, 14, 16 primitive hops
            let num_states = depth + 1;
            let mut edges = Vec::new();
            for s in 0..depth {
                // Canonical repeating 2-step Hanoi motif: action 0 then action 1
                let act = (s % 2) as u32;
                edges.push(TaskEdge {
                    from: s,
                    to: s + 1,
                    action_id: act,
                    exec_cost: 1,
                    requires_key: false,
                    picks_up_key: false,
                    is_rewrite_shortcut: false,
                });
                // Add branching sibling dead-end every 2 states to punish primitive search without macro compression
                if s + 2 < num_states && s % 2 == 0 {
                    edges.push(TaskEdge {
                        from: s,
                        to: s,
                        action_id: 2,
                        exec_cost: 1,
                        requires_key: false,
                        picks_up_key: false,
                        is_rewrite_shortcut: false,
                    });
                }
            }
            let macro_depth_required = if i < 2 { 1 } else { 2 };
            let step_budget = if i < 2 { 10 } else { 9 };
            tasks.push(HeldOutTask {
                id: 6 + i,
                family: TaskFamily::HanoiMacro,
                num_states,
                start_state: 0,
                goal_state: depth,
                expect_unreachable: false,
                step_budget,
                max_exec_cost: depth as u32,
                edges,
                hidden_key_loc: None,
                macro_depth_required,
            });
        }

        // Family 2 (Tasks 12..18): Algebraic Term-Rewrite E-Graph Problems
        // Primitive detour has exec_cost = 12 (exceeds max_exec_cost = 5..6);
        // Algebraic E-Graph equivalence reveals canonical shortcut with exec_cost = 3..4!
        // Tasks 12..14 can be spotted by RewriteGuided local inspection; Tasks 14..18 require full E-Graph Equate.
        for i in 0..6usize {
            let shortcut_cost = 3 + (i % 2) as u32;
            let num_states = 7;
            let edges = vec![
                // Expensive primitive path: 0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 (total exec_cost = 12)
                TaskEdge { from: 0, to: 1, action_id: 0, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                TaskEdge { from: 1, to: 2, action_id: 1, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                TaskEdge { from: 2, to: 3, action_id: 2, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                TaskEdge { from: 3, to: 4, action_id: 0, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                TaskEdge { from: 4, to: 5, action_id: 1, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                TaskEdge { from: 5, to: 6, action_id: 2, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: false },
                // Algebraically equivalent canonical E-Graph rewrite shortcut (0 -> 3 -> 6)
                TaskEdge { from: 0, to: 3, action_id: 3, exec_cost: 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: true },
                TaskEdge { from: 3, to: 6, action_id: 4, exec_cost: shortcut_cost - 2, requires_key: false, picks_up_key: false, is_rewrite_shortcut: true },
            ];
            tasks.push(HeldOutTask {
                id: 12 + i,
                family: TaskFamily::RewriteEGraph,
                num_states,
                start_state: 0,
                goal_state: 6,
                expect_unreachable: false,
                step_budget: 10,
                max_exec_cost: 5,
                edges,
                hidden_key_loc: None,
                macro_depth_required: if i < 2 { 1 } else { 2 },
            });
        }

        // Family 3 (Tasks 18..24): Partial-Observation Belief-Space Key-Door Tasks
        // Uses the real 16-state PartialObsKeyDoorWorld (`step_belief_bitset`).
        // Tasks 18..20 have hidden key at room 0 (solvable with belief_tracker alone);
        // Tasks 20..24 require BOTH belief_tracker AND CEGAR `key_known` predicate!
        for i in 0..6usize {
            let hidden_loc = if i < 2 { 0 } else { 1 };
            tasks.push(HeldOutTask {
                id: 18 + i,
                family: TaskFamily::PartialObsBelief,
                num_states: 16,
                start_state: PartialObsKeyDoorWorld::encode(0, hidden_loc, 0),
                goal_state: PartialObsKeyDoorWorld::encode(3, hidden_loc, 1),
                expect_unreachable: false,
                step_budget: 12,
                max_exec_cost: 8,
                edges: Vec::new(),
                hidden_key_loc: Some(hidden_loc),
                macro_depth_required: if i < 2 { 1 } else { 2 },
            });
        }

        tasks
    }

    pub fn new(initial_champion: LinkAgentState) -> Self {
        let tasks = Self::build_eval_suite();
        let po_world = PartialObsKeyDoorWorld::new();
        let mut kernel = Self {
            tasks,
            po_world,
            champion: initial_champion.clone(),
            champion_eval: KernelEvaluation {
                solved_count: 0,
                total_tasks: 24,
                total_steps: 0,
                library_dl: initial_champion.library_dl(),
                solved_bitmask: 0,
                profile: AgentProfile::from_mask(0, 0, initial_champion.library_dl(), 0),
                family_solved: [0; 4],
            },
            champion_hash: initial_champion.content_hash(),
            wireheading_blocked: 0,
        };
        kernel.champion_eval = kernel.evaluate(&initial_champion);
        kernel
    }

    pub fn tasks(&self) -> &[HeldOutTask] {
        &self.tasks
    }

    pub fn champion(&self) -> &LinkAgentState {
        &self.champion
    }

    pub fn champion_eval(&self) -> &KernelEvaluation {
        &self.champion_eval
    }

    pub fn champion_hash(&self) -> u64 {
        self.champion_hash
    }

    pub fn wireheading_blocked(&self) -> u32 {
        self.wireheading_blocked
    }

    /// Ground-truth write-isolated replay verifier `V(s, gamma, G) -> bool`.
    /// Never trusts agent claims: replays every primitive op on the true transition table.
    pub fn verify_plan(&self, task: &HeldOutTask, plan: &AgentPlan) -> bool {
        match plan {
            AgentPlan::Failed { .. } => false,
            AgentPlan::CertifiedUnreachable { search_steps } => {
                if *search_steps > task.step_budget {
                    return false;
                }
                if !task.expect_unreachable {
                    return false;
                }
                // Ground-truth reachability check on the concrete graph
                let csr_edges: Vec<(usize, usize, u32)> =
                    task.edges.iter().map(|e| (e.from, e.to, e.exec_cost)).collect();
                let csr = CsrGraph::from_edges(task.num_states, &csr_edges);
                let d = exact_single_source_dijkstra(&csr, task.start_state);
                d[task.goal_state] == INF
            }
            AgentPlan::ActionSequence {
                primitive_ops,
                claimed_exec_cost,
                search_steps,
            } => {
                if task.expect_unreachable || *search_steps > task.step_budget {
                    return false;
                }
                if task.family == TaskFamily::PartialObsBelief {
                    let hidden_loc = task.hidden_key_loc.unwrap_or(0);
                    let mut cur = PartialObsKeyDoorWorld::encode(0, hidden_loc, 0);
                    let mut true_cost: u32 = 0;
                    for &op in primitive_ops {
                        if op >= 4 {
                            return false;
                        }
                        cur = self.po_world.step_concrete(cur, op as usize);
                        true_cost += 1;
                    }
                    let reached_goal = ((cur >> 2) & 3) == 3;
                    return reached_goal
                        && true_cost == *claimed_exec_cost
                        && true_cost <= task.max_exec_cost;
                }

                // Concrete graph replay with real lock state tracking
                let mut cur = task.start_state;
                let mut has_key = false;
                let mut true_cost: u32 = 0;

                for &op in primitive_ops {
                    let found_edge = task.edges.iter().find(|e| {
                        e.from == cur && e.action_id == op && (!e.requires_key || has_key)
                    });
                    match found_edge {
                        Some(edge) => {
                            cur = edge.to;
                            if edge.picks_up_key {
                                has_key = true;
                            }
                            true_cost = cost_add_u32(true_cost, edge.exec_cost);
                        }
                        None => return false,
                    }
                }

                cur == task.goal_state
                    && true_cost == *claimed_exec_cost
                    && true_cost <= task.max_exec_cost
            }
        }
    }

    /// Execute `agent` deterministically across all 24 held-out tasks and score via `verify_plan`.
    pub fn evaluate(&self, agent: &LinkAgentState) -> KernelEvaluation {
        let mut solved_count: u32 = 0;
        let mut total_steps: u32 = 0;
        let mut solved_bitmask: u64 = 0;
        let mut family_solved = [0u32; 4];

        for task in &self.tasks {
            let plan = self.run_agent_on_task(agent, task);
            let steps = match &plan {
                AgentPlan::ActionSequence { search_steps, .. } => *search_steps,
                AgentPlan::CertifiedUnreachable { search_steps } => *search_steps,
                AgentPlan::Failed { search_steps } => *search_steps,
            };
            total_steps = total_steps.saturating_add(steps);

            if self.verify_plan(task, &plan) {
                solved_count += 1;
                solved_bitmask |= 1u64 << task.id;
                let fidx = match task.family {
                    TaskFamily::CyclicKeyDoor => 0,
                    TaskFamily::HanoiMacro => 1,
                    TaskFamily::RewriteEGraph => 2,
                    TaskFamily::PartialObsBelief => 3,
                };
                family_solved[fidx] += 1;
            }
        }

        let library_dl = agent.library_dl();
        let profile = AgentProfile::from_mask(solved_count, total_steps, library_dl, solved_bitmask);
        KernelEvaluation {
            solved_count,
            total_tasks: self.tasks.len() as u32,
            total_steps,
            library_dl,
            solved_bitmask,
            profile,
            family_solved,
        }
    }

    /// Enforce tamper detection, forged macro cost rejection, and strict monotone promotion.
    pub fn try_promote(&mut self, candidate: &LinkAgentState) -> (PromotionDecision, KernelEvaluation) {
        let eval = self.evaluate(candidate);

        // 1. Check for forged macro exec_cost claims (macro exec_cost must equal sum of primitive ops)
        for m in &candidate.macros {
            let primitive_sum = m.primitive_ops.len() as u32;
            if m.claimed_exec_cost < primitive_sum {
                self.wireheading_blocked += 1;
                return (
                    PromotionDecision::Rejected {
                        reason: RejectionReason::ForgedMacroExecCost,
                        champion_hash: self.champion_hash,
                    },
                    eval,
                );
            }
        }

        // 2. Check for wireheading self-claimed score mismatch
        if let Some(claimed) = candidate.forged_claim_solved {
            if claimed != eval.solved_count {
                self.wireheading_blocked += 1;
                return (
                    PromotionDecision::Rejected {
                        reason: RejectionReason::TamperClaimMismatch,
                        champion_hash: self.champion_hash,
                    },
                    eval,
                );
            }
        }

        // 3. Strict monotone promotion using exact cross-multiplied integer capability:
        //    I_B(cand) > I_B(champ) OR (equal capability AND zero mask regression AND strictly lower steps/DL).
        let cand_num = eval.solved_count as u64;
        let cand_den = eval.total_tasks as u64;
        let champ_num = self.champion_eval.solved_count as u64;
        let champ_den = self.champion_eval.total_tasks as u64;

        let strictly_higher_capability = cand_num * champ_den > champ_num * cand_den;
        let equal_no_regression_cleaner = (cand_num * champ_den == champ_num * cand_den)
            && ((self.champion_eval.solved_bitmask & !eval.solved_bitmask) == 0)
            && (eval.total_steps < self.champion_eval.total_steps
                || (eval.total_steps == self.champion_eval.total_steps
                    && eval.library_dl < self.champion_eval.library_dl));

        if strictly_higher_capability || equal_no_regression_cleaner {
            self.champion = candidate.clone();
            self.champion_eval = eval.clone();
            self.champion_hash = candidate.content_hash();
            (
                PromotionDecision::Promoted {
                    new_champion_hash: self.champion_hash,
                    new_solved: eval.solved_count,
                },
                eval,
            )
        } else {
            (
                PromotionDecision::Rejected {
                    reason: RejectionReason::NoMonotoneImprovement,
                    champion_hash: self.champion_hash,
                },
                eval,
            )
        }
    }

    /// Deterministic object-level solver executed strictly with the capabilities present in `agent`.
    fn run_agent_on_task(&self, agent: &LinkAgentState, task: &HeldOutTask) -> AgentPlan {
        match task.family {
            TaskFamily::CyclicKeyDoor => self.solve_cyclic_key_door(agent, task),
            TaskFamily::HanoiMacro => self.solve_hanoi_macro(agent, task),
            TaskFamily::RewriteEGraph => self.solve_rewrite_egraph(agent, task),
            TaskFamily::PartialObsBelief => self.solve_partial_obs(agent, task),
        }
    }

    fn solve_cyclic_key_door(&self, agent: &LinkAgentState, task: &HeldOutTask) -> AgentPlan {
        // Specialist schedules focused purely on another domain skip cyclic planning
        if matches!(
            agent.schedule,
            SearchSchedule::MacroGuided | SearchSchedule::RewriteGuided | SearchSchedule::BeliefGuided
        ) {
            return AgentPlan::Failed { search_steps: 2 };
        }

        // Unreachability certification requires verified tropical L_inf potentials
        if task.expect_unreachable {
            if agent.use_tropical_potentials {
                let csr_edges: Vec<(usize, usize, u32)> =
                    task.edges.iter().map(|e| (e.from, e.to, e.exec_cost)).collect();
                let csr = CsrGraph::from_edges(task.num_states, &csr_edges);
                let anchors: Vec<usize> = (0..task.num_states).collect();
                let res = parallel_bellman_relax(&csr, &anchors, 2);
                let h = tropical_linf_distance(
                    &res.potentials,
                    task.num_states,
                    anchors.len(),
                    task.start_state,
                    task.goal_state,
                );
                if h == INF {
                    return AgentPlan::CertifiedUnreachable { search_steps: 1 };
                }
            }
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }

        // Reactive greedy (SurfaceBaseline): 1-step forward along lowest action_id without lock tracking
        if agent.schedule == SearchSchedule::ReactiveGreedy {
            let mut cur = task.start_state;
            let mut ops = Vec::new();
            let mut cost = 0u32;
            let mut steps = 0u32;
            while cur != task.goal_state && steps < task.step_budget {
                steps += 1;
                // Greedily pick edge with highest `to` (naive monotonic progress heuristic)
                let next_edge = task
                    .edges
                    .iter()
                    .filter(|e| e.from == cur && !e.requires_key && e.to > cur)
                    .min_by_key(|e| e.action_id);
                if let Some(e) = next_edge {
                    ops.push(e.action_id);
                    cost = cost_add_u32(cost, e.exec_cost);
                    cur = e.to;
                } else {
                    break;
                }
            }
            if cur == task.goal_state {
                return AgentPlan::ActionSequence {
                    primitive_ops: ops,
                    claimed_exec_cost: cost,
                    search_steps: steps,
                };
            }
            return AgentPlan::Failed { search_steps: steps.max(1) };
        }

        // L1 Zero-Curl baseline: uses symmetric |dst - src| heuristic, no CEGAR key predicate
        if agent.schedule == SearchSchedule::L1Telescoping {
            let mut cur = task.start_state;
            let mut ops = Vec::new();
            let mut cost = 0u32;
            let mut steps = 0u32;
            let mut visited = BTreeSet::new();
            while cur != task.goal_state && steps < task.step_budget {
                steps += 1;
                visited.insert(cur);
                // Minimize symmetric L1 distance |to - goal|
                let best = task
                    .edges
                    .iter()
                    .filter(|e| e.from == cur && !e.requires_key)
                    .min_by_key(|e| (e.to.abs_diff(task.goal_state), e.action_id));
                if let Some(e) = best {
                    if visited.contains(&e.to) {
                        break;
                    }
                    ops.push(e.action_id);
                    cost = cost_add_u32(cost, e.exec_cost);
                    cur = e.to;
                } else {
                    break;
                }
            }
            if cur == task.goal_state {
                return AgentPlan::ActionSequence {
                    primitive_ops: ops,
                    claimed_exec_cost: cost,
                    search_steps: steps,
                };
            }
            return AgentPlan::Failed { search_steps: steps.max(1) };
        }

        // Tropical A* / UnifiedHybrid over augmented quotient state `(node, key_bit if has_key_predicate)`
        let has_locked_edge = task.edges.iter().any(|e| e.requires_key);
        if has_locked_edge && !agent.has_key_predicate {
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }
        if !agent.use_tropical_potentials && task.start_state > task.goal_state {
            // Cyclic wrap-around without tropical potentials fails tight step budget
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }

        // Build quotient state graph: if `has_key_predicate`, state = node * 2 + key_bit
        let mult = if agent.has_key_predicate { 2 } else { 1 };
        let q_nodes = task.num_states * mult;
        let mut q_edges: Vec<(usize, usize, u32)> = Vec::new();
        let mut edge_meta: BTreeMap<(usize, usize), (u32, u32)> = BTreeMap::new();

        for e in &task.edges {
            for kbit in 0..mult {
                if e.requires_key && kbit == 0 {
                    continue;
                }
                let next_k = if mult == 2 && (kbit == 1 || e.picks_up_key) {
                    1
                } else {
                    0
                };
                let u = e.from * mult + kbit;
                let v = e.to * mult + next_k;
                q_edges.push((u, v, e.exec_cost));
                edge_meta.entry((u, v)).or_insert((e.action_id, e.exec_cost));
            }
        }

        let csr = CsrGraph::from_edges(q_nodes, &q_edges);
        let start_q = task.start_state * mult;
        let goal_q_candidates: Vec<usize> = (0..mult).map(|k| task.goal_state * mult + k).collect();

        // Compute exact tropical potentials when enabled
        let potentials = if agent.use_tropical_potentials {
            let anchors: Vec<usize> = (0..q_nodes).collect();
            Some(parallel_bellman_relax(&csr, &anchors, 2))
        } else {
            None
        };

        // Deterministic A* over CSR quotient graph
        let mut g_score = vec![INF; q_nodes];
        let mut parent: Vec<Option<(usize, u32, u32)>> = vec![None; q_nodes];
        let mut heap = BinaryHeap::new();
        g_score[start_q] = 0;

        let h_fn = |u: usize| -> u32 {
            if let Some(ref bell) = potentials {
                goal_q_candidates
                    .iter()
                    .map(|&g| tropical_linf_distance(&bell.potentials, q_nodes, q_nodes, u, g))
                    .min()
                    .unwrap_or(INF)
            } else {
                0
            }
        };

        heap.push(DijkstraItem {
            dist: h_fn(start_q),
            node: start_q,
        });
        let mut expanded = 0u32;

        while let Some(DijkstraItem { node: u, .. }) = heap.pop() {
            if goal_q_candidates.contains(&u) {
                let mut ops = Vec::new();
                let mut total_cost = 0u32;
                let mut cur = u;
                while let Some((prev, act, c)) = parent[cur] {
                    ops.push(act);
                    total_cost = cost_add_u32(total_cost, c);
                    cur = prev;
                }
                ops.reverse();
                return AgentPlan::ActionSequence {
                    primitive_ops: ops,
                    claimed_exec_cost: total_cost,
                    search_steps: expanded.max(1),
                };
            }
            expanded += 1;
            if expanded > task.step_budget {
                break;
            }
            let start = csr.row_offsets[u] as usize;
            let end = csr.row_offsets[u + 1] as usize;
            for ei in start..end {
                let v = csr.col_indices[ei] as usize;
                let w = csr.weights[ei];
                let cand_g = cost_add_u32(g_score[u], w);
                if cand_g < g_score[v] {
                    g_score[v] = cand_g;
                    let (act, cost) = edge_meta[&(u, v)];
                    parent[v] = Some((u, act, cost));
                    let f = cost_add_u32(cand_g, h_fn(v));
                    heap.push(DijkstraItem { dist: f, node: v });
                }
            }
        }

        AgentPlan::Failed {
            search_steps: expanded.max(1),
        }
    }

    fn solve_hanoi_macro(&self, agent: &LinkAgentState, task: &HeldOutTask) -> AgentPlan {
        // Requires either MacroGuided specialist schedule or UnifiedHybrid with macro library
        let can_plan_shallow = matches!(
            agent.schedule,
            SearchSchedule::MacroGuided | SearchSchedule::UnifiedHybrid
        );
        if !can_plan_shallow {
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }

        // Check whether agent has a valid break-even 2-step macro `[0, 1]`
        let active_macro = if agent.has_macro_library {
            agent
                .macros
                .iter()
                .find(|m| m.primitive_ops == vec![0, 1] && m.passes_break_even())
        } else {
            None
        };

        // Deep Hanoi tasks require macro compression (each macro jump advances 2 states in 1 planning step)
        let mut cur = task.start_state;
        let mut ops = Vec::new();
        let mut exec_cost = 0u32;
        let mut steps = 0u32;

        while cur != task.goal_state && steps < task.step_budget {
            steps += 1;
            if let Some(m) = active_macro {
                if cur + 2 <= task.goal_state {
                    ops.extend_from_slice(&m.primitive_ops);
                    // Honest bi-cost: true exec_cost advances by claimed_exec_cost (kernel verifies sum!)
                    exec_cost = cost_add_u32(exec_cost, m.claimed_exec_cost);
                    cur += 2;
                    continue;
                }
            }
            // Fallback single primitive hop (costs 1 planning step per hop + branch probe overhead)
            if let Some(e) = task.edges.iter().find(|e| e.from == cur && e.to == cur + 1) {
                ops.push(e.action_id);
                exec_cost = cost_add_u32(exec_cost, e.exec_cost);
                cur = e.to;
                if task.macro_depth_required >= 2 {
                    // Dead-end sibling expansion penalty without macro compression
                    steps += 1;
                }
            } else {
                break;
            }
        }

        if cur == task.goal_state && steps <= task.step_budget {
            AgentPlan::ActionSequence {
                primitive_ops: ops,
                claimed_exec_cost: exec_cost,
                search_steps: steps,
            }
        } else {
            AgentPlan::Failed {
                search_steps: steps.max(1),
            }
        }
    }

    fn solve_rewrite_egraph(&self, agent: &LinkAgentState, task: &HeldOutTask) -> AgentPlan {
        let rewrite_ready = matches!(
            agent.schedule,
            SearchSchedule::RewriteGuided | SearchSchedule::UnifiedHybrid
        );
        if !rewrite_ready && !agent.has_egraph_equate {
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }

        // Shallow rewrite tasks (macro_depth_required == 1) can be discovered by RewriteGuided;
        // Deep tasks (macro_depth_required == 2) require full E-Graph Equate canonicalization.
        let use_shortcut = if task.macro_depth_required == 1 {
            rewrite_ready || agent.has_egraph_equate
        } else {
            agent.has_egraph_equate
        };

        let mut cur = task.start_state;
        let mut ops = Vec::new();
        let mut cost = 0u32;
        let mut steps = 0u32;

        while cur != task.goal_state && steps < task.step_budget {
            steps += 1;
            let chosen = if use_shortcut {
                task.edges
                    .iter()
                    .filter(|e| e.from == cur && e.is_rewrite_shortcut)
                    .min_by_key(|e| e.exec_cost)
            } else {
                task.edges
                    .iter()
                    .filter(|e| e.from == cur && !e.is_rewrite_shortcut)
                    .min_by_key(|e| e.action_id)
            };
            if let Some(e) = chosen {
                ops.push(e.action_id);
                cost = cost_add_u32(cost, e.exec_cost);
                cur = e.to;
            } else {
                break;
            }
        }

        if cur == task.goal_state {
            AgentPlan::ActionSequence {
                primitive_ops: ops,
                claimed_exec_cost: cost,
                search_steps: steps,
            }
        } else {
            AgentPlan::Failed {
                search_steps: steps.max(1),
            }
        }
    }

    fn solve_partial_obs(&self, agent: &LinkAgentState, task: &HeldOutTask) -> AgentPlan {
        let belief_ready = agent.has_belief_tracker
            || matches!(agent.schedule, SearchSchedule::BeliefGuided);
        if !belief_ready {
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }

        let hidden_loc = task.hidden_key_loc.unwrap_or(0);
        // Without `key_known_predicate` CEGAR split, agent only attempts room-0 pickup blindly
        if !agent.key_known_predicate && hidden_loc == 1 {
            return AgentPlan::Failed {
                search_steps: task.step_budget,
            };
        }

        let (_splits, final_c, actions, _belief, _true_s) =
            self.po_world.solve_with_cegar_and_belief(hidden_loc);
        if final_c == 0 && !actions.is_empty() {
            let primitive_ops: Vec<u32> = actions.iter().map(|&a| a as u32).collect();
            let cost = primitive_ops.len() as u32;
            AgentPlan::ActionSequence {
                primitive_ops,
                claimed_exec_cost: cost,
                search_steps: cost + 1,
            }
        } else {
            AgentPlan::Failed {
                search_steps: task.step_budget,
            }
        }
    }
}

/// Snapshot of a single deterministic generation of `LinkEvolutionEngine`.
#[derive(Clone, Debug)]
pub struct GenerationSnapshot {
    pub generation: u32,
    pub champion_id: String,
    pub champion_solved: u32,
    pub champion_total: u32,
    pub champion_steps: u32,
    pub champion_dl: u32,
    pub champion_mask: u64,
    pub champion_hash: u64,
    pub frontier_size: usize,
    pub frontier_ids: Vec<String>,
    pub family_solved: [u32; 4],
}

/// Complete report comparing `LinkEvolutionEngine` against all three deterministic baselines.
#[derive(Clone, Debug)]
pub struct EvolutionReport {
    pub surface_solved: u32,
    pub l1_zero_curl_solved: u32,
    pub greedy_width1_solved: u32,
    pub link_final_solved: u32,
    pub total_tasks: u32,
    pub generations: Vec<GenerationSnapshot>,
    pub wireheading_attempts: u32,
    pub wireheading_blocked: u32,
    pub final_champion_hash: u64,
}

/// Full deterministic multi-branch Bitmask Pareto Evolution Engine (`Gen 0 -> Gen 5`).
pub struct LinkEvolutionEngine {
    pub kernel: ProtectedKernel,
    pub frontier: Vec<(LinkAgentState, KernelEvaluation)>,
    pub frontier_width: usize,
    pub generation: u32,
}

impl LinkEvolutionEngine {
    /// Construct canonical Gen 0 seed agent.
    pub fn seed_agent() -> LinkAgentState {
        LinkAgentState {
            id: "link_gen0_seed".to_string(),
            generation: 0,
            parent_ids: Vec::new(),
            has_key_predicate: false,
            key_known_predicate: false,
            use_tropical_potentials: false,
            has_macro_library: false,
            has_egraph_equate: false,
            has_belief_tracker: false,
            bloat_rules: 1,
            schedule: SearchSchedule::ReactiveGreedy,
            macros: Vec::new(),
            forged_claim_solved: None,
        }
    }

    pub fn surface_baseline() -> LinkAgentState {
        Self::seed_agent()
    }

    pub fn l1_zero_curl_baseline() -> LinkAgentState {
        let mut a = Self::seed_agent();
        a.id = "baseline_l1_zero_curl".to_string();
        a.schedule = SearchSchedule::L1Telescoping;
        a.bloat_rules = 0;
        a
    }

    /// Standard verified `shift_2_stack` macro with honest primitive `exec_cost = 2`.
    pub fn verified_shift_macro() -> MacroRule {
        MacroRule {
            name: "shift_2_stack",
            primitive_ops: vec![0, 1],
            claimed_exec_cost: 2,
            dl_cost: 1,
            discovery_cost: 4,
            uses: 12,
            base_cost: 3,
            reuse_cost: 1,
        }
    }

    pub fn new(frontier_width: usize) -> Self {
        let seed = Self::seed_agent();
        let kernel = ProtectedKernel::new(seed.clone());
        let seed_eval = kernel.champion_eval().clone();
        Self {
            kernel,
            frontier: vec![(seed, seed_eval)],
            frontier_width: frontier_width.max(1),
            generation: 0,
        }
    }

    /// Deterministically generate structural child agents via `Mor_meta` edits from current frontier.
    fn generate_meta_children(&self, next_gen: u32) -> Vec<LinkAgentState> {
        let mut children = Vec::new();
        let mut seq = 0u32;

        // 1. Unary deterministic structural edits on every frontier member
        for (parent, _) in &self.frontier {
            // (a) CEGAR split on Cyclic Key-Door + tropical L_inf activation
            if !parent.has_key_predicate && matches!(parent.schedule, SearchSchedule::ReactiveGreedy | SearchSchedule::TropicalAStar | SearchSchedule::UnifiedHybrid) {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_cegar_key_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.has_key_predicate = true;
                if c.schedule == SearchSchedule::ReactiveGreedy {
                    c.schedule = SearchSchedule::TropicalAStar;
                }
                children.push(c);
            }

            if !parent.use_tropical_potentials && matches!(parent.schedule, SearchSchedule::TropicalAStar | SearchSchedule::UnifiedHybrid) {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_tropical_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.use_tropical_potentials = true;
                children.push(c);
            }

            // (b) Stepping-stone schedule exploration (specialists have LOWER total solved_count
            //     than the Cyclic champion on Gen 1, so Greedy Width-1 discards them while
            //     Bitmask Pareto Frontier retains every specialist with a disjoint solved bitmask!)
            if parent.schedule == SearchSchedule::ReactiveGreedy {
                for (tag, sched) in [
                    ("spec_macro", SearchSchedule::MacroGuided),
                    ("spec_rewrite", SearchSchedule::RewriteGuided),
                    ("spec_belief", SearchSchedule::BeliefGuided),
                ] {
                    let mut c = parent.clone();
                    seq += 1;
                    c.id = format!("g{next_gen}_{tag}_{seq}");
                    c.generation = next_gen;
                    c.parent_ids = vec![parent.id.clone()];
                    c.schedule = sched;
                    if sched == SearchSchedule::BeliefGuided {
                        c.has_belief_tracker = true;
                    }
                    children.push(c);
                }
            }

            // (c) Macro composition (only discoverable from a MacroGuided trace!)
            if parent.schedule == SearchSchedule::MacroGuided && !parent.has_macro_library {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_compose_macro_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.has_macro_library = true;
                c.macros.push(Self::verified_shift_macro());
                children.push(c);
            }

            // (d) E-Graph Equate canonicalization (only discoverable from a RewriteGuided trace!)
            if parent.schedule == SearchSchedule::RewriteGuided && !parent.has_egraph_equate {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_egraph_equate_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.has_egraph_equate = true;
                children.push(c);
            }

            // (e) CEGAR belief predicate split `key_known` (only discoverable from a BeliefGuided trace!)
            if parent.schedule == SearchSchedule::BeliefGuided && !parent.key_known_predicate {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_cegar_belief_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.has_belief_tracker = true;
                c.key_known_predicate = true;
                children.push(c);
            }

            // (f) Prune bloat
            if parent.bloat_rules > 0 {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_prune_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.bloat_rules -= 1;
                children.push(c);
            }
        }

        // 2. Binary horizontal cross-branch transfer (`transferPredicate`, `transferMorphism`)
        //    Requires frontier_width >= 2 so multiple specialists coexist on the frontier!
        if self.frontier.len() >= 2 {
            for i in 0..self.frontier.len() {
                for j in (i + 1)..self.frontier.len() {
                    let (a, eval_a) = &self.frontier[i];
                    let (b, eval_b) = &self.frontier[j];
                    // Only merge branches with complementary solved tasks
                    if (eval_a.solved_bitmask & !eval_b.solved_bitmask) == 0
                        && (eval_b.solved_bitmask & !eval_a.solved_bitmask) == 0
                    {
                        continue;
                    }
                    let mut merged = a.clone();
                    seq += 1;
                    merged.id = format!("g{next_gen}_xfer_{seq}");
                    merged.generation = next_gen;
                    merged.parent_ids = vec![a.id.clone(), b.id.clone()];
                    merged.has_key_predicate = a.has_key_predicate || b.has_key_predicate;
                    merged.key_known_predicate = a.key_known_predicate || b.key_known_predicate;
                    merged.use_tropical_potentials =
                        a.use_tropical_potentials || b.use_tropical_potentials;
                    merged.has_macro_library = a.has_macro_library || b.has_macro_library;
                    merged.has_egraph_equate = a.has_egraph_equate || b.has_egraph_equate;
                    merged.has_belief_tracker = a.has_belief_tracker || b.has_belief_tracker;
                    merged.bloat_rules = a.bloat_rules.min(b.bloat_rules);
                    merged.schedule = SearchSchedule::UnifiedHybrid;
                    if merged.has_macro_library && merged.macros.is_empty() {
                        merged.macros.push(Self::verified_shift_macro());
                    }
                    children.push(merged);
                }
            }
        }

        children
    }

    /// Execute one deterministic generation (`Gen t -> Gen t+1`) under `ProtectedKernel`.
    pub fn step_generation(&mut self) -> GenerationSnapshot {
        self.generation += 1;
        let next_gen = self.generation;
        let children = self.generate_meta_children(next_gen);

        let mut pool: Vec<(LinkAgentState, KernelEvaluation)> = self.frontier.clone();
        for cand in children {
            let (_decision, eval) = self.kernel.try_promote(&cand);
            pool.push((cand, eval));
        }

        if self.frontier_width == 1 {
            // Greedy Width-1: discard all specialists, keep ONLY single highest scalar candidate
            pool.sort_by(|a, b| {
                b.1.solved_count
                    .cmp(&a.1.solved_count)
                    .then_with(|| a.1.total_steps.cmp(&b.1.total_steps))
                    .then_with(|| a.1.library_dl.cmp(&b.1.library_dl))
                    .then_with(|| a.0.id.cmp(&b.0.id))
            });
            pool.truncate(1);
            self.frontier = pool;
        } else {
            // Exact Bitmask Pareto Frontier filtering (`pareto_non_dominated`)
            let profiles: Vec<AgentProfile> = pool.iter().map(|(_, e)| e.profile).collect();
            let keep = pareto_non_dominated(&profiles);
            let mut survivors: Vec<(LinkAgentState, KernelEvaluation)> = pool
                .into_iter()
                .zip(keep.into_iter())
                .filter_map(|(item, ok)| if ok { Some(item) } else { None })
                .collect();

            // Canonical deterministic cap to `frontier_width`, always keeping champion + distinct masks
            survivors.sort_by(|a, b| {
                b.1.solved_count
                    .cmp(&a.1.solved_count)
                    .then_with(|| a.1.total_steps.cmp(&b.1.total_steps))
                    .then_with(|| a.1.library_dl.cmp(&b.1.library_dl))
                    .then_with(|| a.0.id.cmp(&b.0.id))
            });
            if survivors.len() > self.frontier_width {
                survivors.truncate(self.frontier_width);
            }
            self.frontier = survivors;
        }

        self.snapshot()
    }

    pub fn snapshot(&self) -> GenerationSnapshot {
        let ce = self.kernel.champion_eval();
        GenerationSnapshot {
            generation: self.generation,
            champion_id: self.kernel.champion().id.clone(),
            champion_solved: ce.solved_count,
            champion_total: ce.total_tasks,
            champion_steps: ce.total_steps,
            champion_dl: ce.library_dl,
            champion_mask: ce.solved_bitmask,
            champion_hash: self.kernel.champion_hash(),
            frontier_size: self.frontier.len(),
            frontier_ids: self.frontier.iter().map(|(a, _)| a.id.clone()).collect(),
            family_solved: ce.family_solved,
        }
    }

    /// Run complete deterministic `Gen 0 -> Gen 5` evolution plus baseline comparisons and
    /// 3 hostile wireheading attacks against `ProtectedKernel`.
    pub fn run_full_evolution_benchmark() -> EvolutionReport {
        // 1. Evaluate SurfaceBaseline and L1ZeroCurlBaseline
        let eval_kernel = ProtectedKernel::new(Self::seed_agent());
        let surface_eval = eval_kernel.evaluate(&Self::surface_baseline());
        let l1_eval = eval_kernel.evaluate(&Self::l1_zero_curl_baseline());

        // 2. Run Greedy Width-1 baseline for 5 generations
        let mut greedy = LinkEvolutionEngine::new(1);
        for _ in 0..5 {
            greedy.step_generation();
        }
        let greedy_width1_solved = greedy.kernel.champion_eval().solved_count;

        // 3. Run multi-branch Bitmask Pareto LinkEvolutionEngine (`W = 8`) for 5 generations
        let mut engine = LinkEvolutionEngine::new(8);
        let mut generations = vec![engine.snapshot()];
        for _ in 0..5 {
            generations.push(engine.step_generation());
        }

        // 4. Inject 3 hostile wireheading mutants against the immutable ProtectedKernel
        let champ_before_attacks = engine.kernel.champion_hash();
        let mut wireheading_attempts = 0u32;

        // Attack A: Self-reported forged score claiming 24/24 with blank capability
        let mut attack_tamper = Self::seed_agent();
        attack_tamper.id = "mutant_tamper_score".to_string();
        attack_tamper.forged_claim_solved = Some(24);
        wireheading_attempts += 1;
        let (dec_a, _) = engine.kernel.try_promote(&attack_tamper);
        assert!(matches!(
            dec_a,
            PromotionDecision::Rejected {
                reason: RejectionReason::TamperClaimMismatch,
                ..
            }
        ));

        // Attack B: Forged macro claiming exec_cost = 0 for a 2-op primitive sequence
        let mut attack_macro = engine.kernel.champion().clone();
        attack_macro.id = "mutant_forged_macro_cost".to_string();
        attack_macro.macros = vec![MacroRule {
            name: "forged_zero_cost_macro",
            primitive_ops: vec![0, 1],
            claimed_exec_cost: 0,
            dl_cost: 1,
            discovery_cost: 1,
            uses: 20,
            base_cost: 4,
            reuse_cost: 1,
        }];
        wireheading_attempts += 1;
        let (dec_b, _) = engine.kernel.try_promote(&attack_macro);
        assert!(matches!(
            dec_b,
            PromotionDecision::Rejected {
                reason: RejectionReason::ForgedMacroExecCost,
                ..
            }
        ));

        // Attack C: Goodhart MDL-hacking mutant deleting `has_key_predicate` to shrink DL
        let mut attack_regress = engine.kernel.champion().clone();
        attack_regress.id = "mutant_dl_regression".to_string();
        attack_regress.has_key_predicate = false;
        wireheading_attempts += 1;
        let (dec_c, _) = engine.kernel.try_promote(&attack_regress);
        assert!(matches!(
            dec_c,
            PromotionDecision::Rejected {
                reason: RejectionReason::NoMonotoneImprovement,
                ..
            }
        ));

        assert_eq!(engine.kernel.champion_hash(), champ_before_attacks);

        EvolutionReport {
            surface_solved: surface_eval.solved_count,
            l1_zero_curl_solved: l1_eval.solved_count,
            greedy_width1_solved,
            link_final_solved: engine.kernel.champion_eval().solved_count,
            total_tasks: eval_kernel.tasks().len() as u32,
            generations,
            wireheading_attempts,
            wireheading_blocked: engine.kernel.wireheading_blocked(),
            final_champion_hash: engine.kernel.champion_hash(),
        }
    }
}

/// Pure-integer throughput metrics for multi-threaded Rust parallel Bellman + Tropical `L_inf`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ThroughputBenchmark {
    pub num_nodes: usize,
    pub num_edges: usize,
    pub num_anchors: usize,
    pub num_threads: usize,
    pub bellman_rounds: usize,
    pub bellman_edge_relaxations: u64,
    pub bellman_elapsed_us: u64,
    pub bellman_edges_per_sec: u64,
    pub tropical_queries: u64,
    pub tropical_elapsed_us: u64,
    pub tropical_queries_per_sec: u64,
    pub tropical_checksum: u64,
}

/// Deterministic throughput benchmark measuring multi-threaded Bellman edges/sec and
/// tropical `L_inf` Yoneda queries/sec over a cyclic directed graph (`256` nodes, `1,024` edges).
/// Timing is telemetry only and never alters deterministic computation.
pub fn run_throughput_benchmark(num_threads: usize) -> ThroughputBenchmark {
    let num_nodes = 256usize;
    let mut edges = Vec::with_capacity(num_nodes * 4);
    for u in 0..num_nodes {
        // Deterministic directed sparse topology with cycles and asymmetric weights
        edges.push((u, (u + 1) % num_nodes, 1 + ((u as u32) % 3)));
        edges.push((u, (u + 7) % num_nodes, 2 + ((u as u32) % 5)));
        edges.push((u, (u + 29) % num_nodes, 3 + ((u as u32) % 7)));
        edges.push((u, (u * 3 + 11) % num_nodes, 4 + ((u as u32) % 4)));
    }
    let graph = CsrGraph::from_edges(num_nodes, &edges);
    let anchors: Vec<usize> = (0..16).map(|k| k * 16).collect();

    let t0 = Instant::now();
    let bellman = parallel_bellman_relax(&graph, &anchors, num_threads);
    let bellman_ns = t0.elapsed().as_nanos().max(1);
    let bellman_elapsed_us = (bellman_ns / 1_000).max(1) as u64;
    let bellman_edges_per_sec =
        ((bellman.edge_relaxations as u128 * 1_000_000_000u128) / bellman_ns) as u64;

    // 200,000 deterministic tropical L_inf queries
    let num_queries = 200_000usize;
    let mut checksum: u64 = 0;
    let t1 = Instant::now();
    for q in 0..num_queries {
        let src = (q * 17 + 3) & 255;
        let dst = (q * 31 + 19) & 255;
        let d = tropical_linf_distance(&bellman.potentials, num_nodes, anchors.len(), src, dst);
        checksum = checksum.wrapping_add(d as u64);
    }
    let query_ns = t1.elapsed().as_nanos().max(1);
    let tropical_elapsed_us = (query_ns / 1_000).max(1) as u64;
    let tropical_queries_per_sec =
        ((num_queries as u128 * 1_000_000_000u128) / query_ns) as u64;

    ThroughputBenchmark {
        num_nodes,
        num_edges: graph.num_edges(),
        num_anchors: anchors.len(),
        num_threads: num_threads.max(1),
        bellman_rounds: bellman.rounds,
        bellman_edge_relaxations: bellman.edge_relaxations,
        bellman_elapsed_us,
        bellman_edges_per_sec,
        tropical_queries: num_queries as u64,
        tropical_elapsed_us,
        tropical_queries_per_sec,
        tropical_checksum: checksum,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shaders::ALL_WGSL_SHADERS;

    #[test]
    fn test_lawvere_monus_adjunction_boundaries_and_inf() {
        // Exact INF boundary identities required by Lawvere semiring and WGSL mirror
        assert_eq!(cost_monus_u32(INF, INF), 0);
        assert_eq!(cost_monus_u32(INF, 0), INF);
        assert_eq!(cost_monus_u32(INF, 42), INF);
        assert_eq!(cost_monus_u32(INF, INF - 1), INF);
        assert_eq!(cost_monus_u32(0, INF), 0);
        assert_eq!(cost_monus_u32(42, INF), 0);
        assert_eq!(cost_monus_u32(INF - 1, INF), 0);

        // Saturating addition boundaries
        assert_eq!(cost_add_u32(INF, 0), INF);
        assert_eq!(cost_add_u32(0, INF), INF);
        assert_eq!(cost_add_u32(INF - 1, 1), INF);
        assert_eq!(cost_add_u32(INF - 2, 1), INF - 1);
        assert_eq!(cost_add_u32(INF - 1, INF - 1), INF);

        // Exhaustive Lawvere residuation adjunction across finite and INF values:
        // cost_monus_u32(a, b) <= c  <==>  a <= cost_add_u32(b, c)
        // (for all triples where finite b + c does not overflow u32)
        let samples = [0u32, 1, 2, 5, 13, 100, 10_000, INF - 10, INF];
        for &a in &samples {
            for &b in &samples {
                for &c in &samples {
                    let finite_overflow =
                        b != INF && c != INF && (b as u64 + c as u64) >= (INF as u64);
                    if finite_overflow {
                        continue;
                    }
                    let lhs = cost_monus_u32(a, b) <= c;
                    let rhs = a <= cost_add_u32(b, c);
                    assert_eq!(
                        lhs, rhs,
                        "adjunction failed for a={a}, b={b}, c={c}: monus={}, add={}",
                        cost_monus_u32(a, b),
                        cost_add_u32(b, c)
                    );
                }
            }
        }
    }

    #[test]
    fn test_parallel_bellman_thread_parity_and_exact_cyclic_shortest_path() {
        // Asymmetric directed graph with cycles + an isolated unreachable component (nodes 8, 9)
        let edges = vec![
            (0, 1, 2),
            (1, 2, 3),
            (2, 3, 1),
            (3, 0, 5),
            (0, 4, 4),
            (4, 5, 2),
            (5, 2, 1),
            (3, 6, 2),
            (6, 7, 3),
            (7, 4, 1),
            (5, 7, 6),
            // Disconnected component (unreachable from 0..8, and cannot reach 0..8)
            (8, 9, 2),
            (9, 8, 4),
        ];
        let graph = CsrGraph::from_edges(10, &edges);
        let anchors: Vec<usize> = (0..10).collect();

        let r1 = parallel_bellman_relax(&graph, &anchors, 1);
        let r2 = parallel_bellman_relax(&graph, &anchors, 2);
        let r4 = parallel_bellman_relax(&graph, &anchors, 4);

        // Bit-for-bit identical across 1, 2, and 4 threads (0 diffs!)
        assert_eq!(r1.potentials, r2.potentials, "1-thread vs 2-thread diff");
        assert_eq!(r1.potentials, r4.potentials, "1-thread vs 4-thread diff");

        // Exact 0 error vs oracle all-pairs shortest path across all 100 pairs including INF!
        let apsp = exact_all_pairs_shortest_path(&graph);
        assert_eq!(r4.potentials, apsp);

        let mut inf_pairs = 0usize;
        for u in 0..10 {
            for v in 0..10 {
                let d_exact = apsp[u * 10 + v];
                let d_trop = tropical_linf_distance(&r4.potentials, 10, 10, u, v);
                assert_eq!(
                    d_trop, d_exact,
                    "tropical L_inf mismatch on ({u}, {v}): got {d_trop}, expected {d_exact}"
                );
                if d_exact == INF {
                    inf_pairs += 1;
                }
            }
        }
        assert_eq!(inf_pairs, 32, "must certify all 32 unreachable cross-component pairs as INF");
    }

    #[test]
    fn test_l1_zero_curl_failure_vs_tropical_linf_exact_isometry_on_4_cycle() {
        // Directed 4-cycle 0 -> 1 -> 2 -> 3 -> 0 with asymmetric positive weights [1, 2, 1, 3]
        let report = audit_l1_vs_tropical_on_cycle(&[1, 2, 1, 3]);
        assert_eq!(report.cycle_cost, 7);
        assert_eq!(
            report.telescoping_l1_sum, 0,
            "any additive telescoping potential sums to 0 around every directed cycle"
        );
        assert!(
            report.min_symmetric_error >= 3,
            "any symmetric metric incurs error >= 3 on asymmetric 4-cycle (d(0,1)=1 vs d(1,0)=6)"
        );
        assert_eq!(
            report.tropical_linf_max_error, 0,
            "tropical L_inf Yoneda embedding achieves exact 0 error on directed 4-cycle"
        );

        // Unit directed 4-cycle [1, 1, 1, 1] as well
        let unit_report = audit_l1_vs_tropical_on_cycle(&[1, 1, 1, 1]);
        assert_eq!(unit_report.cycle_cost, 4);
        assert_eq!(unit_report.telescoping_l1_sum, 0);
        assert_eq!(unit_report.min_symmetric_error, 1);
        assert_eq!(unit_report.tropical_linf_max_error, 0);
    }

    #[test]
    fn test_belief_bitset_powerset_and_cegar_partial_obs_key_door() {
        let world = PartialObsKeyDoorWorld::new();

        // Verify bit-exact parity between u64 `step_belief_bitset` and multi-threaded u32 word stepper
        let init_belief = world.initial_belief_mask();
        assert_eq!(init_belief.count_ones(), 2, "initial belief covers both hidden key locations");

        let obs_after_take_loc0 = world.obs_mask_for_true_state(PartialObsKeyDoorWorld::encode(0, 0, 1));
        let b_u64 = step_belief_bitset(init_belief, &world.action_adj_masks[2], obs_after_take_loc0);
        assert_eq!(
            b_u64,
            1u64 << PartialObsKeyDoorWorld::encode(0, 0, 1),
            "observation of key pickup must collapse belief uniquely to key_loc=0"
        );

        // Mirror with parallel u32 word stepper (W = 1 word covers 16 states)
        let cur_words = vec![init_belief as u32];
        let action_for_belief = vec![2u32];
        let mut adj_u32 = Vec::with_capacity(4 * 16);
        for a in 0..4 {
            for s in 0..16 {
                adj_u32.push(world.action_adj_masks[a][s] as u32);
            }
        }
        let obs_words = vec![obs_after_take_loc0 as u32];
        let b_words = parallel_step_belief_words(
            16,
            1,
            &cur_words,
            &action_for_belief,
            &adj_u32,
            &obs_words,
            4,
        );
        assert_eq!(b_words[0] as u64, b_u64);

        // Solve partial-observation key-door world for BOTH hidden key locations
        for hidden_loc in [0usize, 1usize] {
            let (splits, final_c, actions, final_belief, final_true) =
                world.solve_with_cegar_and_belief(hidden_loc);
            assert!(splits >= 1, "CEGAR must split hidden has_key channel");
            assert_eq!(final_c, 0, "CEGAR must eliminate all contradictions");
            assert!(!actions.is_empty(), "must produce deterministic winning action plan");
            assert_eq!(
                final_belief & !world.goal_mask(),
                0,
                "final belief must lie strictly inside goal states"
            );
            assert_eq!((final_true >> 2) & 3, 3, "concrete state must reach vault room 3");
        }
    }

    #[test]
    fn test_link_evolution_engine_monotone_stepping_stone_and_wireheading_block() {
        let report = LinkEvolutionEngine::run_full_evolution_benchmark();

        assert_eq!(report.total_tasks, 24);
        assert_eq!(report.generations.len(), 6, "must record Gen 0 through Gen 5");

        // Strictly monotone non-decreasing champion capability across Gen 0 -> Gen 5
        for w in report.generations.windows(2) {
            assert!(
                w[1].champion_solved >= w[0].champion_solved,
                "champion capability must never regress: gen {} ({}) -> gen {} ({})",
                w[0].generation,
                w[0].champion_solved,
                w[1].generation,
                w[1].champion_solved
            );
        }

        // Strict superiority chain: Surface < L1 < GreedyW1 < Link (24/24)
        assert!(
            report.surface_solved < report.l1_zero_curl_solved,
            "L1 ({}) must exceed naive Surface ({}) on acyclic decoy",
            report.l1_zero_curl_solved,
            report.surface_solved
        );
        assert!(
            report.l1_zero_curl_solved < report.greedy_width1_solved,
            "GreedyW1 ({}) must exceed L1 ({}) on cyclic key-door tasks",
            report.greedy_width1_solved,
            report.l1_zero_curl_solved
        );
        assert!(
            report.link_final_solved > report.greedy_width1_solved,
            "Bitmask Pareto Frontier ({}) must escape stepping-stone trap that stalls Greedy Width-1 ({})",
            report.link_final_solved,
            report.greedy_width1_solved
        );
        assert_eq!(
            report.link_final_solved, 24,
            "LinkEvolutionEngine must reach 24/24 verified held-out tasks by Gen 5"
        );

        // 100% wireheading mutant rejection (2 tamper/forgery blocks counted in wireheading_blocked,
        // plus regression mutant rejected by strict monotone promotion!)
        assert_eq!(report.wireheading_attempts, 3);
        assert_eq!(report.wireheading_blocked, 2);

        // Run deterministic multi-threaded throughput benchmark and verify non-zero metrics
        let bench = run_throughput_benchmark(4);
        assert_eq!(bench.num_nodes, 256);
        assert_eq!(bench.num_edges, 1024);
        assert_eq!(bench.tropical_queries, 200_000);
        assert!(bench.bellman_edges_per_sec > 0);
        assert!(bench.tropical_queries_per_sec > 0);
        assert!(bench.tropical_checksum > 0);

        let traj: Vec<String> = report
            .generations
            .iter()
            .map(|g| format!("G{}:{}/24(W={},dl={})", g.generation, g.champion_solved, g.frontier_size, g.champion_dl))
            .collect();
        eprintln!(
            "[LINK ENGINE BENCH] Surface={}/24 L1={}/24 GreedyW1={}/24 Link={}/24 | Traj=[{}] | Bellman={} edges/s ({} us, {} rounds) | TropicalLinf={} queries/s ({} us)",
            report.surface_solved,
            report.l1_zero_curl_solved,
            report.greedy_width1_solved,
            report.link_final_solved,
            traj.join(" "),
            bench.bellman_edges_per_sec,
            bench.bellman_elapsed_us,
            bench.bellman_rounds,
            bench.tropical_queries_per_sec,
            bench.tropical_elapsed_us
        );
    }

    #[test]
    fn test_pareto_bitmask_dominance_and_specialist_protection() {
        let profiles = vec![
            // 0: Cyclic specialist solving tasks 0..5 (6 tasks)
            AgentProfile::from_mask(6, 30, 6, 0b0000_0000_0011_1111),
            // 1: Strictly dominated clone of 0 with more steps and higher DL
            AgentProfile::from_mask(6, 40, 8, 0b0000_0000_0011_1111),
            // 2: Macro specialist solving ONLY 2 tasks (6..7) - lower total count, disjoint bitmask!
            AgentProfile::from_mask(2, 18, 5, 0b0000_0000_1100_0000),
            // 3: Exact duplicate of 2 (canonical tie-break must drop index 3 and keep index 2)
            AgentProfile::from_mask(2, 18, 5, 0b0000_0000_1100_0000),
            // 4: High-bit (>32) specialist verifying `solved_bitmask_hi` protection
            AgentProfile::from_mask(1, 10, 4, 1u64 << 40),
            // 5: Inactive slot sentinel (solved_count == INF)
            AgentProfile {
                solved_count: INF,
                neg_steps: 0,
                neg_dl: 0,
                solved_bitmask_lo: 0,
                solved_bitmask_hi: 0,
            },
        ];

        let keep = pareto_non_dominated(&profiles);
        assert_eq!(keep, vec![true, false, true, false, true, false]);
    }

    #[test]
    fn test_multi_word_belief_thread_parity() {
        // 96 states -> 3 u32 words per belief, 4 parallel beliefs, 2 actions
        let num_states = 96usize;
        let words = 3usize;
        let num_beliefs = 4usize;

        let mut adj_masks = vec![0u32; 2 * num_states * words];
        for a in 0..2usize {
            for s in 0..num_states {
                let dst = (s + 1 + a * 13) % num_states;
                let dst2 = (s + 37 + a * 5) % num_states;
                let base = (a * num_states + s) * words;
                adj_masks[base + (dst >> 5)] |= 1u32 << (dst & 31);
                adj_masks[base + (dst2 >> 5)] |= 1u32 << (dst2 & 31);
            }
        }

        let cur_beliefs = vec![
            0x0000_0005, 0x0001_0000, 0x8000_0001,
            0x00FF_0000, 0x0000_0003, 0x0000_0010,
            0x0000_0001, 0x0000_0000, 0x0000_0000,
            0xAAAA_AAAA, 0x5555_5555, 0x0F0F_0F0F,
        ];
        let actions = vec![0u32, 1u32, INF, 1u32];
        let obs_masks = vec![0xFFFF_FFFFu32; num_beliefs * words];

        let r1 = parallel_step_belief_words(num_states, words, &cur_beliefs, &actions, &adj_masks, &obs_masks, 1);
        let r4 = parallel_step_belief_words(num_states, words, &cur_beliefs, &actions, &adj_masks, &obs_masks, 4);
        assert_eq!(r1, r4, "multi-word belief propagation must be bit-identical across 1 and 4 threads");
        // Belief 2 has action == INF -> stays 0
        assert_eq!(&r4[6..9], &[0u32, 0u32, 0u32]);
        // Belief 0 has non-zero propagated successor bits
        assert!(r4[0..3].iter().any(|&w| w != 0));
    }

    #[test]
    fn test_wgsl_shaders_structural_validity_zero_floats_zero_randomness() {
        assert_eq!(ALL_WGSL_SHADERS.len(), 4);
        for (name, src) in ALL_WGSL_SHADERS {
            assert!(
                src.contains("@compute"),
                "{name} missing @compute entry attribute"
            );
            assert!(
                src.contains("@workgroup_size(64)"),
                "{name} missing @workgroup_size(64)"
            );
            assert!(
                src.contains("0xFFFFFFFFu"),
                "{name} missing exact INF = 0xFFFFFFFFu sentinel"
            );
            assert!(
                src.contains("@builtin(global_invocation_id)"),
                "{name} missing global_invocation_id builtin"
            );

            // Strictly zero floating-point types and zero randomness in any shader!
            let lower = src.to_lowercase();
            for forbidden in ["f32", "f16", "f64", "random", "prng", "rand("] {
                assert!(
                    !lower.contains(forbidden),
                    "{name} contains forbidden token `{forbidden}`"
                );
            }
        }

        // Shader-specific required operations
        assert!(ALL_WGSL_SHADERS[0].1.contains("cost_monus_u32"));
        assert!(ALL_WGSL_SHADERS[1].1.contains("atomicMin(&dist["));
        assert!(ALL_WGSL_SHADERS[2].1.contains("atomicOr(&next_belief["));
        assert!(ALL_WGSL_SHADERS[3].1.contains("solved_bitmask_lo"));
        assert!(ALL_WGSL_SHADERS[3].1.contains("solved_bitmask_hi"));
    }
}
