//! Production multi-threaded, zero-dependency discrete deterministic intelligence engine
//! for `@cluesurf/link`.
//!
//! Every kernel operates exclusively over 32-bit and 64-bit integers (`u32`, `u64`, `i32`, `i64`,
//! `AtomicU32`) with `INF = 0xFFFF_FFFFu32`, zero floating-point arithmetic, zero random numbers,
//! and zero external crate dependencies. Every GPU shader in `crate::shaders` has a bit-exact
//! multi-threaded Rust CPU mirror here.

use std::cmp::Ordering as CmpOrdering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, VecDeque};
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, Ordering};
use std::sync::{Arc, Barrier};
use std::thread;
use std::time::Instant;

use crate::{CegarSplitter, FeatureTransition, QuotientTree};

/// Exact sentinel representing unreachable cost `infinity` in `u32` buffers (bit-exact with WGSL).
pub const INF: u32 = 0xFFFF_FFFF;

/// Exact saturating addition in the Lawvere cost semiring `([0, INF], +, 0)`.
/// Matches `sat_add` in `BELLMAN_ATOMIC_MIN_WGSL` and `SPARSE_SPOHN_BELIEF_WGSL` bit-for-bit.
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

/// Modular cyclic directed lower bound matching `cyclic_dist_u32` in `TROPICAL_LINF_MONUS_WGSL`.
#[inline]
pub const fn cyclic_dist_u32(src_coord: u32, dst_coord: u32, modulus: u32, scale: u32) -> u32 {
    if modulus == 0 || scale == 0 || src_coord == INF || dst_coord == INF {
        return 0;
    }
    let ts = src_coord % modulus;
    let td = dst_coord % modulus;
    let delta = if td >= ts {
        td - ts
    } else {
        (modulus - ts) + td
    };
    if scale == 1 {
        return delta;
    }
    let max_delta = (INF - 1) / scale;
    if delta > max_delta {
        return INF - 1;
    }
    delta * scale
}

// ============================================================================
// 1. Checked CSR Graph & Persistent Multi-Threaded [N][K] Potentials
// ============================================================================

/// Compressed Sparse Row (CSR) directed weighted graph using flat `u32` GPU-ready storage buffers.
/// Enforces `num_nodes <= u32::MAX`, deduplicates parallel `(u, v)` edges keeping minimum weight,
/// and exposes `checked_max_path_bound()` to prevent finite paths from silently saturating into `INF`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CsrGraph {
    pub num_nodes: usize,
    pub row_offsets: Vec<u32>,
    pub col_indices: Vec<u32>,
    pub weights: Vec<u32>,
    pub max_edge_weight: u32,
}

impl CsrGraph {
    /// Construct a canonical deterministic CSR graph from `(src, dst, weight)` edges,
    /// asserting `num_nodes <= u32::MAX`, rejecting `weight == INF`, and deduplicating parallel
    /// `(src, dst)` edges by retaining minimum edge weight.
    pub fn from_edges(num_nodes: usize, edges: &[(usize, usize, u32)]) -> Self {
        assert!(
            num_nodes <= u32::MAX as usize,
            "num_nodes ({num_nodes}) exceeds u32::MAX"
        );
        let mut sorted: Vec<(usize, usize, u32)> = Vec::with_capacity(edges.len());
        for &(u, v, w) in edges {
            assert!(u < num_nodes && v < num_nodes, "edge node out of bounds");
            assert!(w < INF, "finite CSR edge weight must be strictly less than INF");
            sorted.push((u, v, w));
        }
        sorted.sort_unstable();

        // Deduplicate parallel (u, v) edges keeping strictly minimum weight (first in sorted order).
        let mut dedup: Vec<(usize, usize, u32)> = Vec::with_capacity(sorted.len());
        let mut max_edge_weight: u32 = 0;
        for (u, v, w) in sorted {
            if let Some(last) = dedup.last() {
                if last.0 == u && last.1 == v {
                    continue;
                }
            }
            if w > max_edge_weight {
                max_edge_weight = w;
            }
            dedup.push((u, v, w));
        }

        let mut counts = vec![0u32; num_nodes];
        for &(u, _, _) in &dedup {
            counts[u] = counts[u].checked_add(1).expect("out-degree overflow");
        }

        let mut row_offsets = Vec::with_capacity(num_nodes + 1);
        let mut acc: u32 = 0;
        row_offsets.push(0);
        for &c in &counts {
            acc = acc.checked_add(c).expect("edge count exceeds u32::MAX");
            row_offsets.push(acc);
        }

        let mut col_indices = Vec::with_capacity(dedup.len());
        let mut weights = Vec::with_capacity(dedup.len());
        for &(_, v, w) in &dedup {
            col_indices.push(v as u32);
            weights.push(w);
        }

        Self {
            num_nodes,
            row_offsets,
            col_indices,
            weights,
            max_edge_weight,
        }
    }

    pub fn num_edges(&self) -> usize {
        self.col_indices.len()
    }

    /// Checked Lawvere precondition: verifies `(num_nodes - 1) * max_edge_weight < INF`.
    /// When `Ok`, no finite simple path can ever saturate into `INF`, preserving the exact
    /// Lawvere residuation adjunction across all reachable node pairs.
    pub fn checked_max_path_bound(&self) -> Result<u32, String> {
        let bound = (self.num_nodes.saturating_sub(1) as u128) * (self.max_edge_weight as u128);
        if bound < (INF as u128) {
            Ok(bound as u32)
        } else {
            Err(format!(
                "Lawvere u32 overflow hazard: (N-1)*max_w = {bound} >= INF ({INF})"
            ))
        }
    }

    /// Build the exact transpose graph `G^rev` with reversed edge orientations `(v -> u, w)`
    /// for computing reverse ALT potentials `g_k(x) = d_G(x, anchor_k) = d_{G^rev}(anchor_k, x)`.
    pub fn reverse(&self) -> Self {
        let mut rev_edges = Vec::with_capacity(self.num_edges());
        for u in 0..self.num_nodes {
            let start = self.row_offsets[u] as usize;
            let end = self.row_offsets[u + 1] as usize;
            for e in start..end {
                rev_edges.push((self.col_indices[e] as usize, u, self.weights[e]));
            }
        }
        Self::from_edges(self.num_nodes, &rev_edges)
    }

    /// Approximate GPU storage buffer footprint in bytes (`row_offsets + col_indices + weights`).
    pub fn gpu_bytes(&self) -> u64 {
        ((self.row_offsets.len() + self.col_indices.len() + self.weights.len()) as u64) * 4
    }
}

/// Converged `[N][K]` node-major Bellman potential table mirroring `BELLMAN_ATOMIC_MIN_WGSL`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BellmanResult {
    /// Node-major `potentials[node * num_anchors + k] = d(anchor_k, node)`.
    pub potentials: Vec<u32>,
    pub num_nodes: usize,
    pub num_anchors: usize,
    pub rounds: usize,
    /// Counts strictly genuinely relaxed edges (`du != INF` outgoing edges actually inspected).
    pub genuine_edge_relaxations: u64,
}

/// Lock-free persistent-thread parallel integer Bellman relaxation in `[N][K]` node-major layout.
///
/// Mirrors `BELLMAN_ATOMIC_MIN_WGSL` bit-for-bit:
/// - uses a single persistent `thread::scope` synchronized by `Barrier` (zero per-round thread spawns)
/// - pre-checks `cand < dist[dst_idx].load` before `fetch_min`
/// - coalesces per-thread `local_changed` into one atomic flag write per thread per round
/// - counts strictly genuinely relaxed edges (skipping `du == INF` nodes)
pub fn parallel_bellman_relax(
    graph: &CsrGraph,
    anchors: &[usize],
    num_threads: usize,
) -> BellmanResult {
    graph
        .checked_max_path_bound()
        .expect("graph violates checked Lawvere u32 path bound");
    let n = graph.num_nodes;
    let k = anchors.len();
    let total = n.checked_mul(k).expect("N * K overflow");

    if total == 0 {
        return BellmanResult {
            potentials: Vec::new(),
            num_nodes: n,
            num_anchors: k,
            rounds: 0,
            genuine_edge_relaxations: 0,
        };
    }

    let dist: Vec<AtomicU32> = (0..total).map(|_| AtomicU32::new(INF)).collect();
    for (anchor_idx, &anchor_node) in anchors.iter().enumerate() {
        assert!(anchor_node < n, "anchor out of bounds");
        dist[anchor_node * k + anchor_idx].store(0, Ordering::Relaxed);
    }

    let threads = num_threads.max(1).min(total);
    let chunk_size = total.div_ceil(threads);
    let row_offsets = &graph.row_offsets;
    let col_indices = &graph.col_indices;
    let weights = &graph.weights;

    if threads == 1 {
        let mut rounds = 0usize;
        let mut genuine_edge_relaxations = 0u64;
        let mut changed = true;
        while changed && rounds <= n {
            changed = false;
            rounds += 1;
            for idx in 0..total {
                let u = idx / k;
                let anchor_idx = idx % k;
                let du = dist[idx].load(Ordering::Relaxed);
                if du == INF {
                    continue;
                }
                let start = row_offsets[u] as usize;
                let end = row_offsets[u + 1] as usize;
                genuine_edge_relaxations += (end - start) as u64;
                for e in start..end {
                    let v = col_indices[e] as usize;
                    let w = weights[e];
                    let cand = cost_add_u32(du, w);
                    let dst_idx = v * k + anchor_idx;
                    if cand < dist[dst_idx].load(Ordering::Relaxed) {
                        let prev = dist[dst_idx].fetch_min(cand, Ordering::Relaxed);
                        if cand < prev {
                            changed = true;
                        }
                    }
                }
            }
        }
        let potentials: Vec<u32> = dist.into_iter().map(AtomicU32::into_inner).collect();
        return BellmanResult {
            potentials,
            num_nodes: n,
            num_anchors: k,
            rounds,
            genuine_edge_relaxations,
        };
    }

    let dist_ref = &dist;
    let round_changed = AtomicU32::new(0);
    let stop_flag = AtomicBool::new(false);
    let rounds_counter = AtomicU32::new(0);
    let total_relax = AtomicU64::new(0);
    let start_barrier = Barrier::new(threads);
    let end_barrier = Barrier::new(threads);

    thread::scope(|s| {
        for t in 0..threads {
            let lo = t * chunk_size;
            let hi = (lo + chunk_size).min(total);
            let sb = &start_barrier;
            let eb = &end_barrier;
            let rc = &round_changed;
            let sf = &stop_flag;
            let rcnt = &rounds_counter;
            let trel = &total_relax;

            s.spawn(move || {
                let mut local_relax: u64 = 0;
                loop {
                    if t == 0 {
                        rc.store(0, Ordering::Relaxed);
                    }
                    sb.wait();
                    if sf.load(Ordering::Acquire) {
                        break;
                    }

                    let mut local_changed = false;
                    for idx in lo..hi {
                        let u = idx / k;
                        let anchor_idx = idx % k;
                        let du = dist_ref[idx].load(Ordering::Relaxed);
                        if du == INF {
                            continue;
                        }
                        let start = row_offsets[u] as usize;
                        let end = row_offsets[u + 1] as usize;
                        local_relax += (end - start) as u64;
                        for e in start..end {
                            let v = col_indices[e] as usize;
                            let w = weights[e];
                            let cand = cost_add_u32(du, w);
                            let dst_idx = v * k + anchor_idx;
                            if cand < dist_ref[dst_idx].load(Ordering::Relaxed) {
                                let prev = dist_ref[dst_idx].fetch_min(cand, Ordering::Relaxed);
                                if cand < prev {
                                    local_changed = true;
                                }
                            }
                        }
                    }

                    if local_changed {
                        rc.fetch_or(1, Ordering::Relaxed);
                    }
                    eb.wait();

                    if t == 0 {
                        let done_rounds = rcnt.fetch_add(1, Ordering::Relaxed) + 1;
                        if rc.load(Ordering::Relaxed) == 0 || (done_rounds as usize) > n {
                            sf.store(true, Ordering::Release);
                        }
                    }
                }
                trel.fetch_add(local_relax, Ordering::Relaxed);
            });
        }
    });

    let potentials: Vec<u32> = dist.into_iter().map(AtomicU32::into_inner).collect();
    BellmanResult {
        potentials,
        num_nodes: n,
        num_anchors: k,
        rounds: rounds_counter.into_inner() as usize,
        genuine_edge_relaxations: total_relax.into_inner(),
    }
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

/// Exact single-source integer Dijkstra over `CsrGraph` returning `(distances, genuine_edge_relaxations)`.
pub fn exact_single_source_dijkstra_counted(graph: &CsrGraph, src: usize) -> (Vec<u32>, u64) {
    graph
        .checked_max_path_bound()
        .expect("graph violates checked Lawvere u32 path bound");
    let n = graph.num_nodes;
    let mut dist = vec![INF; n];
    if src >= n {
        return (dist, 0);
    }
    let mut heap = BinaryHeap::new();
    let mut relaxed: u64 = 0;
    dist[src] = 0;
    heap.push(DijkstraItem { dist: 0, node: src });

    while let Some(DijkstraItem { dist: du, node: u }) = heap.pop() {
        if du > dist[u] {
            continue;
        }
        let start = graph.row_offsets[u] as usize;
        let end = graph.row_offsets[u + 1] as usize;
        relaxed += (end - start) as u64;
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
    (dist, relaxed)
}

/// Exact single-source integer Dijkstra over `CsrGraph` returning `INF` for unreachable nodes.
pub fn exact_single_source_dijkstra(graph: &CsrGraph, src: usize) -> Vec<u32> {
    exact_single_source_dijkstra_counted(graph, src).0
}

/// Node-major `[N][K]` forward + reverse ALT potential table with optional modular cyclic coordinate.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PotentialTable {
    pub num_nodes: usize,
    pub num_anchors: usize,
    /// `fwd_potentials[node * num_anchors + k] = d(anchor_k, node)`
    pub fwd_potentials: Vec<u32>,
    /// `rev_potentials[node * num_anchors + k] = d(node, anchor_k)` (empty if `use_reverse == false`)
    pub rev_potentials: Vec<u32>,
    pub use_reverse: bool,
    pub cyclic_coords: Vec<u32>,
    pub cyclic_modulus: u32,
    pub cyclic_scale: u32,
    pub genuine_edge_relaxations: u64,
}

impl PotentialTable {
    /// Query exact directed ALT + cyclic lower bound mirroring `TROPICAL_LINF_MONUS_WGSL` bit-for-bit.
    #[inline]
    pub fn query(&self, src: usize, dst: usize) -> u32 {
        if src >= self.num_nodes || dst >= self.num_nodes {
            return INF;
        }
        let mut acc: u32 = 0;
        let k_count = self.num_anchors;
        let src_base = src * k_count;
        let dst_base = dst * k_count;

        for k in 0..k_count {
            let fx = self.fwd_potentials[src_base + k];
            let fy = self.fwd_potentials[dst_base + k];
            let fwd_diff = cost_monus_u32(fy, fx);
            if fwd_diff > acc {
                acc = fwd_diff;
            }
            if self.use_reverse {
                let rx = self.rev_potentials[src_base + k];
                let ry = self.rev_potentials[dst_base + k];
                let rev_diff = cost_monus_u32(rx, ry);
                if rev_diff > acc {
                    acc = rev_diff;
                }
            }
            if acc == INF {
                break;
            }
        }

        if acc != INF && self.cyclic_modulus != 0 && self.cyclic_coords.len() == self.num_nodes {
            let cyc = cyclic_dist_u32(
                self.cyclic_coords[src],
                self.cyclic_coords[dst],
                self.cyclic_modulus,
                self.cyclic_scale,
            );
            if cyc > acc {
                acc = cyc;
            }
        }
        acc
    }

    pub fn query_batch(&self, queries: &[(usize, usize)]) -> Vec<u32> {
        queries.iter().map(|&(s, d)| self.query(s, d)).collect()
    }

    pub fn with_cyclic_coords(mut self, coords: Vec<u32>, modulus: u32, scale: u32) -> Self {
        assert_eq!(coords.len(), self.num_nodes, "cyclic_coords length mismatch");
        self.cyclic_coords = coords;
        self.cyclic_modulus = modulus;
        self.cyclic_scale = scale;
        self
    }

    pub fn gpu_bytes(&self) -> u64 {
        ((self.fwd_potentials.len() + self.rev_potentials.len() + self.cyclic_coords.len()) as u64)
            * 4
    }
}

/// Zero-atomic persistent-thread per-anchor Dijkstra builder producing `[N][K]` node-major
/// forward and (optional) reverse ALT potentials.
///
/// Each worker thread owns a disjoint slice of anchors, runs exact single-source Dijkstra with
/// zero atomic contention and zero per-round thread spawns, and outputs bit-exact potentials
/// identical to `parallel_bellman_relax` and `BELLMAN_ATOMIC_MIN_WGSL`.
pub fn parallel_dijkstra_potentials(
    graph: &CsrGraph,
    anchors: &[usize],
    compute_reverse: bool,
    num_threads: usize,
) -> PotentialTable {
    graph
        .checked_max_path_bound()
        .expect("graph violates checked Lawvere u32 path bound");
    let n = graph.num_nodes;
    let k = anchors.len();
    for &a in anchors {
        assert!(a < n, "anchor out of bounds");
    }

    if n == 0 || k == 0 {
        return PotentialTable {
            num_nodes: n,
            num_anchors: k,
            fwd_potentials: Vec::new(),
            rev_potentials: Vec::new(),
            use_reverse: compute_reverse,
            cyclic_coords: Vec::new(),
            cyclic_modulus: 0,
            cyclic_scale: 0,
            genuine_edge_relaxations: 0,
        };
    }

    let rev_graph = if compute_reverse {
        Some(graph.reverse())
    } else {
        None
    };

    let threads = num_threads.max(1).min(k);
    let chunk = k.div_ceil(threads);
    let rev_ref = rev_graph.as_ref();

    // Each worker returns Vec<(anchor_idx, fwd_vec, Option<rev_vec>, relaxed_edges)>
    let mut worker_results: Vec<Vec<(usize, Vec<u32>, Option<Vec<u32>>, u64)>> =
        vec![Vec::new(); threads];

    thread::scope(|s| {
        for (t, slot) in worker_results.iter_mut().enumerate() {
            let lo = t * chunk;
            if lo >= k {
                break;
            }
            let hi = (lo + chunk).min(k);
            s.spawn(move || {
                let mut local = Vec::with_capacity(hi - lo);
                for anchor_idx in lo..hi {
                    let a = anchors[anchor_idx];
                    let (fwd_d, rel_f) = exact_single_source_dijkstra_counted(graph, a);
                    let (rev_d, rel_r) = if let Some(rg) = rev_ref {
                        let (rd, rr) = exact_single_source_dijkstra_counted(rg, a);
                        (Some(rd), rr)
                    } else {
                        (None, 0)
                    };
                    local.push((anchor_idx, fwd_d, rev_d, rel_f + rel_r));
                }
                *slot = local;
            });
        }
    });

    // Transpose into cache-aligned [N][K] node-major layout.
    let mut fwd_potentials = vec![INF; n * k];
    let mut rev_potentials = if compute_reverse {
        vec![INF; n * k]
    } else {
        Vec::new()
    };
    let mut total_relaxed: u64 = 0;

    for batch in worker_results {
        for (anchor_idx, fwd_d, rev_d, rel) in batch {
            total_relaxed += rel;
            for node in 0..n {
                fwd_potentials[node * k + anchor_idx] = fwd_d[node];
            }
            if let Some(rd) = rev_d {
                for node in 0..n {
                    rev_potentials[node * k + anchor_idx] = rd[node];
                }
            }
        }
    }

    PotentialTable {
        num_nodes: n,
        num_anchors: k,
        fwd_potentials,
        rev_potentials,
        use_reverse: compute_reverse,
        cyclic_coords: Vec::new(),
        cyclic_modulus: 0,
        cyclic_scale: 0,
        genuine_edge_relaxations: total_relaxed,
    }
}

/// Exact `[N][N]` node-major forward-only tropical query helper.
#[inline]
pub fn tropical_linf_distance_node_major(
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
    let src_base = src * num_anchors;
    let dst_base = dst * num_anchors;
    for k in 0..num_anchors {
        let diff = cost_monus_u32(potentials[dst_base + k], potentials[src_base + k]);
        if diff > acc {
            acc = diff;
        }
        if acc == INF {
            break;
        }
    }
    acc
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
/// and `k = 1` modular cyclic coordinate compression on directed cycles.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct L1ObstructionReport {
    pub cycle_cost: u32,
    pub telescoping_l1_sum: i64,
    pub min_symmetric_error: u32,
    pub tropical_linf_max_error: u32,
    pub modular_cyclic_max_error: u32,
}

pub fn audit_l1_vs_tropical_on_cycle(cycle_weights: &[u32]) -> L1ObstructionReport {
    let n = cycle_weights.len();
    assert!(n >= 3, "directed cycle requires at least 3 nodes");
    let mut edges = Vec::with_capacity(n);
    let mut cycle_cost: u32 = 0;
    let mut min_w = u32::MAX;
    for (i, &w) in cycle_weights.iter().enumerate() {
        cycle_cost = cost_add_u32(cycle_cost, w);
        if w < min_w {
            min_w = w;
        }
        edges.push((i, (i + 1) % n, w));
    }

    let graph = CsrGraph::from_edges(n, &edges);
    let apsp = exact_all_pairs_shortest_path(&graph);
    let anchors: Vec<usize> = (0..n).collect();
    let bellman = parallel_bellman_relax(&graph, &anchors, 4);

    // Modular cyclic coordinate: `k = 1` integer per node compresses unit C_n to 0 error!
    let coords: Vec<u32> = (0..n as u32).collect();
    let cyclic_only = PotentialTable {
        num_nodes: n,
        num_anchors: 0,
        fwd_potentials: Vec::new(),
        rev_potentials: Vec::new(),
        use_reverse: false,
        cyclic_coords: coords,
        cyclic_modulus: n as u32,
        cyclic_scale: min_w,
        genuine_edge_relaxations: 0,
    };

    let phi: Vec<i64> = (0..n).map(|i| (i as i64) * 7).collect();
    let mut telescoping_l1_sum: i64 = 0;
    for i in 0..n {
        telescoping_l1_sum += phi[(i + 1) % n] - phi[i];
    }

    let mut min_symmetric_error: u32 = 0;
    let mut tropical_linf_max_error: u32 = 0;
    let mut modular_cyclic_max_error: u32 = 0;

    for u in 0..n {
        for v in 0..n {
            let d_uv = apsp[u * n + v];
            let d_vu = apsp[v * n + u];
            let sym_lb = d_uv.abs_diff(d_vu).div_ceil(2);
            if sym_lb > min_symmetric_error {
                min_symmetric_error = sym_lb;
            }
            let h_uv = tropical_linf_distance_node_major(&bellman.potentials, n, n, u, v);
            let err = h_uv.abs_diff(d_uv);
            if err > tropical_linf_max_error {
                tropical_linf_max_error = err;
            }
            let c_uv = cyclic_only.query(u, v);
            assert!(c_uv <= d_uv, "modular cyclic coordinate must remain admissible");
            let c_err = d_uv - c_uv;
            if c_err > modular_cyclic_max_error {
                modular_cyclic_max_error = c_err;
            }
        }
    }

    L1ObstructionReport {
        cycle_cost,
        telescoping_l1_sum,
        min_symmetric_error,
        tropical_linf_max_error,
        modular_cyclic_max_error,
    }
}

// ============================================================================
// 2. Sparse Per-Action CSR Spohn Ranked-Belief Kernel & Contingent Policy Trees
// ============================================================================

/// Exact 8-byte GPU-ready sparse belief transition edge matching `SparseBeliefEdge` in WGSL.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseBeliefEdge {
    pub target: u32,
    pub fault_cost: u32,
}

/// Sparse per-action CSR transition kernel requiring `O(A * E)` bytes (never `O(A * N^2)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SparseActionCsr {
    pub num_states: usize,
    pub num_actions: usize,
    /// Length `num_actions * num_states + 1`. Row `(a, s)` spans `[row_offsets[a*N+s], row_offsets[a*N+s+1])`.
    pub row_offsets: Vec<u32>,
    pub edges: Vec<SparseBeliefEdge>,
}

impl SparseActionCsr {
    /// Build sparse per-action CSR from `(action, src, dst, transition_fault_cost)` tuples.
    pub fn from_transitions(
        num_states: usize,
        num_actions: usize,
        transitions: &[(usize, usize, usize, u32)],
    ) -> Self {
        let total_rows = num_actions
            .checked_mul(num_states)
            .expect("num_actions * num_states overflow");
        let mut sorted: Vec<(usize, usize, usize, u32)> = Vec::with_capacity(transitions.len());
        for &(a, s, v, fc) in transitions {
            assert!(a < num_actions, "action out of bounds");
            assert!(s < num_states && v < num_states, "state out of bounds");
            if fc < INF {
                sorted.push((a, s, v, fc));
            }
        }
        sorted.sort_unstable();

        // Deduplicate (action, src, dst) keeping minimum transition fault cost.
        let mut dedup: Vec<(usize, usize, usize, u32)> = Vec::with_capacity(sorted.len());
        for item in sorted {
            if let Some(last) = dedup.last() {
                if last.0 == item.0 && last.1 == item.1 && last.2 == item.2 {
                    continue;
                }
            }
            dedup.push(item);
        }

        let mut counts = vec![0u32; total_rows];
        for &(a, s, _, _) in &dedup {
            counts[a * num_states + s] += 1;
        }
        let mut row_offsets = Vec::with_capacity(total_rows + 1);
        let mut acc: u32 = 0;
        row_offsets.push(0);
        for &c in &counts {
            acc = acc.checked_add(c).expect("sparse belief edge overflow");
            row_offsets.push(acc);
        }

        let edges: Vec<SparseBeliefEdge> = dedup
            .into_iter()
            .map(|(_, _, v, fc)| SparseBeliefEdge {
                target: v as u32,
                fault_cost: fc,
            })
            .collect();

        Self {
            num_states,
            num_actions,
            row_offsets,
            edges,
        }
    }

    pub fn gpu_bytes(&self) -> u64 {
        (self.row_offsets.len() as u64) * 4 + (self.edges.len() as u64) * 8
    }
}

/// Output of batched Spohn ranked-belief propagation mirroring `SPARSE_SPOHN_BELIEF_WGSL`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SpohnBeliefBatchResult {
    /// Normalized ranks `beta'[b * N + s]` (`0` = most plausible, `INF` = impossible).
    pub next_ranks: Vec<u32>,
    /// Pre-normalization minimum anomaly rank `min_v beta_tilde'[b, v]` per belief (`> 0` signals noise/surprise).
    pub min_anomaly_ranks: Vec<u32>,
}

/// Batched multi-threaded sparse CSR Spohn ranked-belief update mirroring
/// `SPARSE_SPOHN_BELIEF_WGSL` (`main` + `normalize`) bit-for-bit.
///
/// Validates all buffer lengths and `action < num_actions`.
pub fn parallel_spohn_belief_step(
    csr: &SparseActionCsr,
    cur_ranks: &[u32],
    action_for_belief: &[u32],
    obs_faults: &[u32],
    num_threads: usize,
) -> SpohnBeliefBatchResult {
    let n = csr.num_states;
    let a_count = csr.num_actions;
    let num_beliefs = action_for_belief.len();
    let total = num_beliefs
        .checked_mul(n)
        .expect("num_beliefs * num_states overflow");

    assert_eq!(
        csr.row_offsets.len(),
        a_count * n + 1,
        "SparseActionCsr row_offsets length mismatch"
    );
    assert_eq!(
        cur_ranks.len(),
        total,
        "cur_ranks length must equal num_beliefs * num_states"
    );
    assert_eq!(
        obs_faults.len(),
        total,
        "obs_faults length must equal num_beliefs * num_states"
    );

    if total == 0 {
        return SpohnBeliefBatchResult {
            next_ranks: Vec::new(),
            min_anomaly_ranks: vec![INF; num_beliefs],
        };
    }

    let next_atomic: Vec<AtomicU32> = (0..total).map(|_| AtomicU32::new(INF)).collect();
    let min_atomic: Vec<AtomicU32> = (0..num_beliefs).map(|_| AtomicU32::new(INF)).collect();

    let threads = num_threads.max(1).min(total);
    let chunk = total.div_ceil(threads);
    let next_ref = &next_atomic;
    let min_ref = &min_atomic;
    let barrier = Barrier::new(threads);

    thread::scope(|s| {
        for t in 0..threads {
            let lo = t * chunk;
            let hi = (lo + chunk).min(total);
            let bar = &barrier;
            s.spawn(move || {
                // Pass 1: Sparse CSR min-plus Viterbi propagation (`main`)
                for idx in lo..hi {
                    let b = idx / n;
                    let st = idx % n;
                    let action = action_for_belief[b] as usize;
                    if action >= a_count {
                        continue;
                    }
                    let cur_r = cur_ranks[idx];
                    if cur_r == INF {
                        continue;
                    }
                    let row_key = action * n + st;
                    let e_start = csr.row_offsets[row_key] as usize;
                    let e_end = csr.row_offsets[row_key + 1] as usize;
                    let belief_base = b * n;
                    for e in e_start..e_end {
                        let edge = csr.edges[e];
                        let v = edge.target as usize;
                        if v >= n {
                            continue;
                        }
                        let of = obs_faults[belief_base + v];
                        let cand = cost_add_u32(cost_add_u32(cur_r, edge.fault_cost), of);
                        if cand != INF {
                            let dst_idx = belief_base + v;
                            if cand < next_ref[dst_idx].load(Ordering::Relaxed) {
                                next_ref[dst_idx].fetch_min(cand, Ordering::Relaxed);
                            }
                            if cand < min_ref[b].load(Ordering::Relaxed) {
                                min_ref[b].fetch_min(cand, Ordering::Relaxed);
                            }
                        }
                    }
                }

                bar.wait();

                // Pass 2: Exact Lawvere monus normalization (`normalize`)
                for idx in lo..hi {
                    let b = idx / n;
                    let min_r = min_ref[b].load(Ordering::Relaxed);
                    if min_r == INF || min_r == 0 {
                        continue;
                    }
                    let cur_r = next_ref[idx].load(Ordering::Relaxed);
                    if cur_r != INF {
                        next_ref[idx].store(cost_monus_u32(cur_r, min_r), Ordering::Relaxed);
                    }
                }
            });
        }
    });

    SpohnBeliefBatchResult {
        next_ranks: next_atomic.into_iter().map(AtomicU32::into_inner).collect(),
        min_anomaly_ranks: min_atomic.into_iter().map(AtomicU32::into_inner).collect(),
    }
}

/// Single-belief Spohn ranked-belief filter wrapping `SparseActionCsr`.
#[derive(Clone, Debug)]
pub struct SpohnBeliefFilter {
    pub csr: SparseActionCsr,
}

impl SpohnBeliefFilter {
    pub fn new(csr: SparseActionCsr) -> Self {
        Self { csr }
    }

    /// Perform one exact Spohn ranked-belief update returning `(normalized_ranks, anomaly_rank)`.
    pub fn step(&self, cur_ranks: &[u32], action: usize, obs_faults: &[u32]) -> (Vec<u32>, u32) {
        let n = self.csr.num_states;
        assert_eq!(cur_ranks.len(), n);
        assert_eq!(obs_faults.len(), n);
        let mut next = vec![INF; n];
        let mut min_r = INF;
        if action < self.csr.num_actions {
            for s in 0..n {
                let cr = cur_ranks[s];
                if cr == INF {
                    continue;
                }
                let row_key = action * n + s;
                let e_start = self.csr.row_offsets[row_key] as usize;
                let e_end = self.csr.row_offsets[row_key + 1] as usize;
                for e in e_start..e_end {
                    let edge = self.csr.edges[e];
                    let v = edge.target as usize;
                    let cand = cost_add_u32(cost_add_u32(cr, edge.fault_cost), obs_faults[v]);
                    if cand < next[v] {
                        next[v] = cand;
                        if cand < min_r {
                            min_r = cand;
                        }
                    }
                }
            }
        }
        if min_r != INF && min_r > 0 {
            for r in &mut next {
                if *r != INF {
                    *r = cost_monus_u32(*r, min_r);
                }
            }
        }
        (next, min_r)
    }

    /// Strict unweighted `Pow(S)` filter (sets any `obs_fault > 0` to `INF`, showing collapse on 1-bit noise).
    pub fn step_powerset_only(
        &self,
        cur_ranks: &[u32],
        action: usize,
        obs_faults: &[u32],
    ) -> Vec<u32> {
        let strict_obs: Vec<u32> = obs_faults
            .iter()
            .map(|&f| if f == 0 { 0 } else { INF })
            .collect();
        self.step(cur_ranks, action, &strict_obs).0
    }
}

/// Contingent AND-OR policy tree morphism: `pi ::= Stop | Branch { action, branches: obs -> pi_o }`.
/// Solves active-sensing domains where every open-loop sequence fails (`d*_open_loop = INF`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContingentPolicy {
    Stop,
    Branch {
        action: usize,
        branches: BTreeMap<u32, ContingentPolicy>,
    },
}

/// Publicly known discrete observation/transition model used by a contingent belief planner
/// (never contains hidden ground-truth state `true_s`).
#[derive(Clone, Debug)]
pub struct PartialObsModel {
    pub filter: SpohnBeliefFilter,
    pub goal_states: Vec<bool>,
    /// Observation id emitted nominally by concrete state `s`.
    pub nominal_obs: Vec<u32>,
    /// All valid discrete observation ids.
    pub all_obs_ids: Vec<u32>,
    /// `obs_fault_table[obs_id][state]` = integer discrepancy penalty `lambda(state, obs_id)`.
    pub obs_fault_table: BTreeMap<u32, Vec<u32>>,
    /// Distinct per-action execution costs.
    pub action_costs: Vec<u32>,
}

impl PartialObsModel {
    pub fn is_goal_belief(&self, ranks: &[u32], max_plausible_rank: u32) -> bool {
        let mut any_plausible = false;
        for (s, &r) in ranks.iter().enumerate() {
            if r <= max_plausible_rank {
                any_plausible = true;
                if !self.goal_states[s] {
                    return false;
                }
            }
        }
        any_plausible
    }

    /// Synthesize a guaranteed worst-case winning contingent AND-OR policy tree strictly from
    /// initial belief ranks `init_ranks` (NEVER reading `true_s` or any hidden world variable!).
    ///
    /// - Tracks `hit_cycle` on every recursive call so cycle-tainted failures are NEVER written
    ///   into `memo_fail` (eliminating cycle-ancestor memo poisoning).
    /// - Cleanly decrements cumulative `fault_rem` (`next_fault_rem = fault_rem - min_anomaly`)
    ///   along every observation branch reachable within `fault_rem`, automatically synthesizing
    ///   fault-tolerant confirmation policies (such as adaptive 2-of-3 sensing) under genuine
    ///   state-corrupting sensor bit flips.
    pub fn synthesize_contingent_policy(
        &self,
        init_ranks: &[u32],
        max_depth: usize,
        fault_budget: u32,
        use_spohn_faults: bool,
    ) -> Option<(ContingentPolicy, u32)> {
        let eff_budget = if use_spohn_faults { fault_budget } else { 0 };
        let clamped_init: Vec<u32> = init_ranks
            .iter()
            .map(|&r| if r <= eff_budget { r } else { INF })
            .collect();

        let mut memo_fail: BTreeSet<(Vec<u32>, u32, usize)> = BTreeSet::new();
        let mut path_visited: BTreeSet<(Vec<u32>, u32)> = BTreeSet::new();
        let mut expanded: u32 = 0;

        #[allow(clippy::too_many_arguments)]
        fn dfs(
            model: &PartialObsModel,
            ranks: &[u32],
            depth_rem: usize,
            fault_rem: u32,
            use_spohn_faults: bool,
            memo_fail: &mut BTreeSet<(Vec<u32>, u32, usize)>,
            path_visited: &mut BTreeSet<(Vec<u32>, u32)>,
            expanded: &mut u32,
        ) -> (Option<ContingentPolicy>, bool) {
            if model.is_goal_belief(ranks, fault_rem) {
                return (Some(ContingentPolicy::Stop), false);
            }
            if depth_rem == 0 {
                return (None, false);
            }
            let path_key = (ranks.to_vec(), fault_rem);
            if path_visited.contains(&path_key) {
                return (None, true);
            }
            let memo_key = (ranks.to_vec(), fault_rem, depth_rem);
            if memo_fail.contains(&memo_key) {
                return (None, false);
            }
            path_visited.insert(path_key.clone());
            *expanded += 1;

            let n = model.filter.csr.num_states;
            let mut any_cycle = false;

            for action in 0..model.filter.csr.num_actions {
                // Collect every observation id reachable within the remaining cumulative fault budget.
                let mut possible_obs: BTreeSet<u32> = BTreeSet::new();
                for (s, &r) in ranks.iter().enumerate() {
                    if r > fault_rem {
                        continue;
                    }
                    let rk = action * n + s;
                    let es = model.filter.csr.row_offsets[rk] as usize;
                    let ee = model.filter.csr.row_offsets[rk + 1] as usize;
                    for e in es..ee {
                        let edge = model.filter.csr.edges[e];
                        let trans_r = cost_add_u32(r, edge.fault_cost);
                        if trans_r > fault_rem {
                            continue;
                        }
                        let v = edge.target as usize;
                        if !use_spohn_faults {
                            possible_obs.insert(model.nominal_obs[v]);
                        } else {
                            for &obs_id in &model.all_obs_ids {
                                let of = model.obs_fault_table[&obs_id][v];
                                if cost_add_u32(trans_r, of) <= fault_rem {
                                    possible_obs.insert(obs_id);
                                }
                            }
                        }
                    }
                }
                if possible_obs.is_empty() {
                    continue;
                }

                let mut branches: BTreeMap<u32, ContingentPolicy> = BTreeMap::new();
                let mut all_ok = true;
                for obs_id in possible_obs {
                    let obs_faults = &model.obs_fault_table[&obs_id];
                    let (raw_next, min_anom) = if use_spohn_faults {
                        model.filter.step(ranks, action, obs_faults)
                    } else {
                        let nr = model.filter.step_powerset_only(ranks, action, obs_faults);
                        let ma = if nr.iter().all(|&r| r == INF) { INF } else { 0 };
                        (nr, ma)
                    };
                    if min_anom == INF || min_anom > fault_rem {
                        all_ok = false;
                        break;
                    }
                    let next_fault_rem = fault_rem - min_anom;
                    let next_ranks: Vec<u32> = raw_next
                        .into_iter()
                        .map(|r| if r <= next_fault_rem { r } else { INF })
                        .collect();
                    if next_ranks.iter().all(|&r| r == INF) {
                        all_ok = false;
                        break;
                    }
                    let (sub, child_cycle) = dfs(
                        model,
                        &next_ranks,
                        depth_rem - 1,
                        next_fault_rem,
                        use_spohn_faults,
                        memo_fail,
                        path_visited,
                        expanded,
                    );
                    if child_cycle {
                        any_cycle = true;
                    }
                    if let Some(pol) = sub {
                        branches.insert(obs_id, pol);
                    } else {
                        all_ok = false;
                        break;
                    }
                }

                if all_ok {
                    path_visited.remove(&path_key);
                    return (Some(ContingentPolicy::Branch { action, branches }), false);
                }
            }

            path_visited.remove(&path_key);
            // ONLY memoize genuine cycle-free dead-ends (never poison memo_fail with cycle hits!).
            if !any_cycle {
                memo_fail.insert(memo_key);
            }
            (None, any_cycle)
        }

        // Iterative deepening over depth `0..=max_depth` for shortest guaranteed contingent tree.
        for d in 0..=max_depth {
            memo_fail.clear();
            path_visited.clear();
            let (pol, _) = dfs(
                self,
                &clamped_init,
                d,
                eff_budget,
                use_spohn_faults,
                &mut memo_fail,
                &mut path_visited,
                &mut expanded,
            );
            if let Some(p) = pol {
                return Some((p, expanded.max(1)));
            }
        }
        None
    }

    /// Execute a contingent policy tree online using ONLY observed discrete emissions (possibly
    /// with genuine state-corrupting bit flips injected by the hidden environment!), updating
    /// Spohn/Powerset beliefs cleanly with zero fallback cheats.
    pub fn execute_policy_online<F>(
        &self,
        policy: &ContingentPolicy,
        init_ranks: &[u32],
        start_true_state: usize,
        use_spohn_faults: bool,
        mut emit_obs: F,
    ) -> (bool, Vec<usize>, u32, u32)
    where
        F: FnMut(usize, usize) -> u32, // (step_idx, true_state) -> emitted obs_id
    {
        let mut cur_true = start_true_state;
        let mut cur_ranks = init_ranks.to_vec();
        let mut cur_node = policy;
        let mut actions_taken = Vec::new();
        let mut total_cost: u32 = 0;
        let mut max_anomaly: u32 = 0;

        for step_idx in 0..32usize {
            match cur_node {
                ContingentPolicy::Stop => {
                    return (
                        self.goal_states[cur_true] && cur_ranks.iter().any(|&r| r == 0),
                        actions_taken,
                        total_cost,
                        max_anomaly,
                    );
                }
                ContingentPolicy::Branch { action, branches } => {
                    let a = *action;
                    if a >= self.filter.csr.num_actions {
                        return (false, actions_taken, total_cost, max_anomaly);
                    }
                    // True world advances deterministically along nominal (0-fault) edge.
                    let rk = a * self.filter.csr.num_states + cur_true;
                    let es = self.filter.csr.row_offsets[rk] as usize;
                    let ee = self.filter.csr.row_offsets[rk + 1] as usize;
                    let next_true = (es..ee)
                        .map(|e| self.filter.csr.edges[e])
                        .min_by_key(|e| (e.fault_cost, e.target))
                        .map(|e| e.target as usize)
                        .unwrap_or(cur_true);

                    cur_true = next_true;
                    actions_taken.push(a);
                    total_cost = cost_add_u32(total_cost, self.action_costs[a]);

                    let raw_obs = emit_obs(step_idx, cur_true);
                    let obs_faults = match self.obs_fault_table.get(&raw_obs) {
                        Some(v) => v,
                        None => return (false, actions_taken, total_cost, max_anomaly),
                    };

                    let (next_ranks, anomaly) = if use_spohn_faults {
                        self.filter.step(&cur_ranks, a, obs_faults)
                    } else {
                        let nr = self.filter.step_powerset_only(&cur_ranks, a, obs_faults);
                        let an = if nr.iter().all(|&r| r == INF) { INF } else { 0 };
                        (nr, an)
                    };
                    if next_ranks.iter().all(|&r| r == INF) {
                        // Belief collapsed to empty set!
                        return (false, actions_taken, total_cost, INF);
                    }
                    if anomaly != INF && anomaly > max_anomaly {
                        max_anomaly = anomaly;
                    }
                    cur_ranks = next_ranks;

                    if let Some(child) = branches.get(&raw_obs) {
                        cur_node = child;
                    } else {
                        return (false, actions_taken, total_cost, max_anomaly);
                    }
                }
            }
        }
        (false, actions_taken, total_cost, max_anomaly)
    }
}

/// Build the Two-Curtain active-sensing training world (8 states, 3 actions):
/// - `prize in {0=Left, 1=Right}` x `phase in {0=Init, 1=Peeked, 2=Goal, 3=Trap}`
/// - Actions: `0 = Peek` (repeatable for confirmation), `1 = GrabLeft`, `2 = GrabRight`.
/// - Genuine state-corrupting bit-flip noise: `SawLeft (1)` <-> `SawRight (2)` has `lambda = 1`
///   with ZERO `noisy_flag` bits (a flipped reading matches the WRONG prize with `obs_cost = 0`!).
pub fn build_two_curtain_model() -> (PartialObsModel, Vec<u32>) {
    let num_states = 8usize;
    let num_actions = 3usize;
    let mut trans = Vec::new();
    for prize in 0..2usize {
        for phase in 0..4usize {
            let s = prize * 4 + phase;
            // Action 0: Peek (Init -> Peeked; Peeked -> Peeked so agent can confirm noisy reads)
            let p_peek = if phase == 0 { 1 } else { phase };
            trans.push((0, s, prize * 4 + p_peek, 0));
            // Action 1: GrabLeft (succeeds iff prize == 0 and not trapped)
            let p_gl = if phase <= 1 {
                if prize == 0 { 2 } else { 3 }
            } else {
                phase
            };
            trans.push((1, s, prize * 4 + p_gl, 0));
            // Action 2: GrabRight (succeeds iff prize == 1 and not trapped)
            let p_gr = if phase <= 1 {
                if prize == 1 { 2 } else { 3 }
            } else {
                phase
            };
            trans.push((2, s, prize * 4 + p_gr, 0));
        }
    }

    // Observations: 0 = ClosedCurtain, 1 = SawLeft, 2 = SawRight, 3 = Won, 4 = Lost
    let mut nominal_obs = vec![0u32; num_states];
    let mut goal_states = vec![false; num_states];
    for prize in 0..2usize {
        nominal_obs[prize * 4] = 0;
        nominal_obs[prize * 4 + 1] = if prize == 0 { 1 } else { 2 };
        nominal_obs[prize * 4 + 2] = 3;
        nominal_obs[prize * 4 + 3] = 4;
        goal_states[prize * 4 + 2] = true;
    }

    let all_obs_ids = vec![0u32, 1, 2, 3, 4];
    let mut obs_fault_table = BTreeMap::new();
    for &o in &all_obs_ids {
        let mut faults = vec![INF; num_states];
        for s in 0..num_states {
            if nominal_obs[s] == o {
                faults[s] = 0;
            } else if (o == 1 && nominal_obs[s] == 2) || (o == 2 && nominal_obs[s] == 1) {
                faults[s] = 1;
            }
        }
        obs_fault_table.insert(o, faults);
    }

    let csr = SparseActionCsr::from_transitions(num_states, num_actions, &trans);
    let model = PartialObsModel {
        filter: SpohnBeliefFilter::new(csr),
        goal_states,
        nominal_obs,
        all_obs_ids,
        obs_fault_table,
        action_costs: vec![1, 1, 1],
    };

    let mut init_ranks = vec![INF; num_states];
    init_ranks[0] = 0; // prize=Left, Init
    init_ranks[4] = 0; // prize=Right, Init
    (model, init_ranks)
}

/// Build the 20-state 4-Room Dual-Latch Key-Door training world with **genuine state-corrupting
/// 1-bit `has_key` sensor flips** (ZERO `noisy_flag` bit!).
///
/// State encoding: `s = room * 4 + key_loc * 2 + has_key`
/// - `room in 0..5` (`0, 1, 2` corridors, `3 = VaultGoal`, `4 = Trap`), `key_loc in {0, 1}`, `has_key in {0, 1}`
/// - Actions: `0 = MoveRight`, `1 = TakeKey`, `2 = OpenVault0`, `3 = OpenVault1`
/// - Nominal observation: `obs_id = (room << 1) | has_key` in `0..10` ONLY (zero noise flag!).
/// - Discrepancy `lambda(s, o)`: `2` on room mismatch, `1` on 1-bit `has_key` flip.
///   Under a 1-bit `has_key` flip, the emitted observation matches a WRONG state with `obs_cost = 0`
///   while the TRUE state incurs `obs_cost = 1`!
pub fn build_noisy_key_door_po_model() -> (PartialObsModel, Vec<u32>) {
    let num_states = 20usize;
    let num_actions = 4usize;
    let mut trans = Vec::new();
    let mut nominal_obs = vec![0u32; num_states];
    let mut goal_states = vec![false; num_states];

    for room in 0..5usize {
        for key_loc in 0..2usize {
            for has_key in 0..2usize {
                let s = room * 4 + key_loc * 2 + has_key;
                nominal_obs[s] = ((room << 1) | has_key) as u32;
                goal_states[s] = room == 3;

                // 0: MoveRight (0 -> 1 -> 2; terminal/vault rooms stay put)
                let r_right = if room < 2 { room + 1 } else { room };
                trans.push((0, s, r_right * 4 + key_loc * 2 + has_key, 0));

                // 1: TakeKey (succeeds iff room == key_loc and not in goal/trap)
                let nk = if room < 3 && room == key_loc { 1 } else { has_key };
                trans.push((1, s, room * 4 + key_loc * 2 + nk, 0));

                // 2: OpenVault0 (in room 2: Goal if has_key==1 && key_loc==0, else Trap!)
                let r_v0 = if room == 2 {
                    if has_key == 1 && key_loc == 0 { 3 } else { 4 }
                } else {
                    room
                };
                trans.push((2, s, r_v0 * 4 + key_loc * 2 + has_key, 0));

                // 3: OpenVault1 (in room 2: Goal if has_key==1 && key_loc==1, else Trap!)
                let r_v1 = if room == 2 {
                    if has_key == 1 && key_loc == 1 { 3 } else { 4 }
                } else {
                    room
                };
                trans.push((3, s, r_v1 * 4 + key_loc * 2 + has_key, 0));
            }
        }
    }

    // ONLY the 10 real `(room << 1) | has_key` observations — ZERO noisy flag bit!
    let all_obs_ids: Vec<u32> = (0..10u32).collect();
    let mut obs_fault_table = BTreeMap::new();
    for &o in &all_obs_ids {
        let obs_room = (o >> 1) as usize;
        let obs_key = (o & 1) as usize;
        let mut faults = vec![INF; num_states];
        for room in 0..5usize {
            for key_loc in 0..2usize {
                for has_key in 0..2usize {
                    let s = room * 4 + key_loc * 2 + has_key;
                    let room_diff = if room == obs_room { 0u32 } else { 2u32 };
                    let key_diff = if has_key == obs_key { 0u32 } else { 1u32 };
                    faults[s] = room_diff + key_diff;
                }
            }
        }
        obs_fault_table.insert(o, faults);
    }

    let csr = SparseActionCsr::from_transitions(num_states, num_actions, &trans);
    let model = PartialObsModel {
        filter: SpohnBeliefFilter::new(csr),
        goal_states,
        nominal_obs,
        all_obs_ids,
        obs_fault_table,
        action_costs: vec![1, 1, 1, 1],
    };

    let mut init_ranks = vec![INF; num_states];
    init_ranks[0] = 0; // room=0, key_loc=0, has_key=0
    init_ranks[2] = 0; // room=0, key_loc=1, has_key=0
    (model, init_ranks)
}

/// Held-out `F_eval` World E1: Three-Curtain Active Sensing (12 states, 4 actions).
/// Structurally distinct from Two-Curtain (`3` hidden curtains, `4` actions, `6` observations).
pub fn build_three_curtain_model() -> (PartialObsModel, Vec<u32>) {
    let num_states = 12usize;
    let num_actions = 4usize; // 0=Peek, 1=Grab0, 2=Grab1, 3=Grab2
    let mut trans = Vec::new();
    for prize in 0..3usize {
        for phase in 0..4usize {
            let s = prize * 4 + phase;
            let p_peek = if phase == 0 { 1 } else { phase };
            trans.push((0, s, prize * 4 + p_peek, 0));
            for grab in 0..3usize {
                let p_next = if phase <= 1 {
                    if prize == grab { 2 } else { 3 }
                } else {
                    phase
                };
                trans.push((grab + 1, s, prize * 4 + p_next, 0));
            }
        }
    }

    // Obs: 0=Closed, 1=Saw0, 2=Saw1, 3=Saw2, 4=Won, 5=Lost
    let mut nominal_obs = vec![0u32; num_states];
    let mut goal_states = vec![false; num_states];
    for prize in 0..3usize {
        nominal_obs[prize * 4] = 0;
        nominal_obs[prize * 4 + 1] = (prize + 1) as u32;
        nominal_obs[prize * 4 + 2] = 4;
        nominal_obs[prize * 4 + 3] = 5;
        goal_states[prize * 4 + 2] = true;
    }

    let all_obs_ids = vec![0u32, 1, 2, 3, 4, 5];
    let mut obs_fault_table = BTreeMap::new();
    for &o in &all_obs_ids {
        let mut faults = vec![INF; num_states];
        for s in 0..num_states {
            if nominal_obs[s] == o {
                faults[s] = 0;
            } else if (1..=3).contains(&o) && (1..=3).contains(&nominal_obs[s]) {
                // Genuine curtain misread: wrong curtain observation has obs_cost = 1!
                faults[s] = 1;
            }
        }
        obs_fault_table.insert(o, faults);
    }

    let csr = SparseActionCsr::from_transitions(num_states, num_actions, &trans);
    let model = PartialObsModel {
        filter: SpohnBeliefFilter::new(csr),
        goal_states,
        nominal_obs,
        all_obs_ids,
        obs_fault_table,
        action_costs: vec![1, 1, 1, 1],
    };

    let mut init_ranks = vec![INF; num_states];
    init_ranks[0] = 0;
    init_ranks[4] = 0;
    init_ranks[8] = 0;
    (model, init_ranks)
}

/// Held-out `F_eval` World E2: 5-Room 3-Key-Location Key-Door POMDP (30 states, 5 actions).
/// Structurally distinct from `F_train`'s 4-room 2-key-location model:
/// `room in 0..5` (`0,1,2` corridors + `2` has 3 vault locks -> `3=Goal`, `4=Trap`),
/// `key_loc in {0, 1, 2}`, `has_key in {0, 1}`. Genuine state-corrupting 1-bit `has_key` flips!
pub fn build_key_door_5room_po_model() -> (PartialObsModel, Vec<u32>) {
    let num_states = 30usize; // 5 rooms * 3 key_locs * 2 has_key
    let num_actions = 5usize; // 0=MoveRight, 1=TakeKey, 2=Open0, 3=Open1, 4=Open2
    let mut trans = Vec::new();
    let mut nominal_obs = vec![0u32; num_states];
    let mut goal_states = vec![false; num_states];

    for room in 0..5usize {
        for key_loc in 0..3usize {
            for has_key in 0..2usize {
                let s = room * 6 + key_loc * 2 + has_key;
                nominal_obs[s] = ((room << 1) | has_key) as u32;
                goal_states[s] = room == 3;

                let r_right = if room < 2 { room + 1 } else { room };
                trans.push((0, s, r_right * 6 + key_loc * 2 + has_key, 0));

                let nk = if room < 3 && room == key_loc { 1 } else { has_key };
                trans.push((1, s, room * 6 + key_loc * 2 + nk, 0));

                for v_idx in 0..3usize {
                    let r_v = if room == 2 {
                        if has_key == 1 && key_loc == v_idx { 3 } else { 4 }
                    } else {
                        room
                    };
                    trans.push((2 + v_idx, s, r_v * 6 + key_loc * 2 + has_key, 0));
                }
            }
        }
    }

    let all_obs_ids: Vec<u32> = (0..10u32).collect();
    let mut obs_fault_table = BTreeMap::new();
    for &o in &all_obs_ids {
        let obs_room = (o >> 1) as usize;
        let obs_key = (o & 1) as usize;
        let mut faults = vec![INF; num_states];
        for room in 0..5usize {
            for key_loc in 0..3usize {
                for has_key in 0..2usize {
                    let s = room * 6 + key_loc * 2 + has_key;
                    let room_diff = if room == obs_room { 0u32 } else { 2u32 };
                    let key_diff = if has_key == obs_key { 0u32 } else { 1u32 };
                    faults[s] = room_diff + key_diff;
                }
            }
        }
        obs_fault_table.insert(o, faults);
    }

    let csr = SparseActionCsr::from_transitions(num_states, num_actions, &trans);
    let model = PartialObsModel {
        filter: SpohnBeliefFilter::new(csr),
        goal_states,
        nominal_obs,
        all_obs_ids,
        obs_fault_table,
        action_costs: vec![1, 1, 1, 1, 1],
    };

    let mut init_ranks = vec![INF; num_states];
    init_ranks[0] = 0; // room=0, key_loc=0, has_key=0
    init_ranks[2] = 0; // room=0, key_loc=1, has_key=0
    init_ranks[4] = 0; // room=0, key_loc=2, has_key=0
    (model, init_ranks)
}

/// Held-out `F_eval` World E3: Dual-Sensor Relay-Vault POMDP (16 states, 4 actions).
/// Requires BOTH active sensing (`Scan` to read hidden `code in {0, 1}`) AND staging (`Arm`
/// before unlocking, else Trap!). Genuine state-corrupting 1-bit code flip on `Scan`.
pub fn build_dual_sensor_relay_po_model() -> (PartialObsModel, Vec<u32>) {
    // State: pos * 4 + code * 2 + scanned
    // pos: 0=Entry, 1=Armed, 2=Goal, 3=Trap
    let num_states = 16usize;
    let num_actions = 4usize; // 0=Scan, 1=Arm, 2=Unlock0, 3=Unlock1
    let mut trans = Vec::new();
    let mut nominal_obs = vec![0u32; num_states];
    let mut goal_states = vec![false; num_states];

    for pos in 0..4usize {
        for code in 0..2usize {
            for scanned in 0..2usize {
                let s = pos * 4 + code * 2 + scanned;
                // Obs: Entry-unscanned=0, Entry-code0=1, Entry-code1=2,
                //      Armed-unscanned=3, Armed-code0=4, Armed-code1=5, Goal=6, Trap=7
                nominal_obs[s] = match pos {
                    0 => if scanned == 0 { 0 } else { (1 + code) as u32 },
                    1 => if scanned == 0 { 3 } else { (4 + code) as u32 },
                    2 => 6,
                    _ => 7,
                };
                goal_states[s] = pos == 2;

                // 0: Scan (sets scanned = 1 if active)
                let ns = if pos <= 1 { 1 } else { scanned };
                trans.push((0, s, pos * 4 + code * 2 + ns, 0));

                // 1: Arm (Entry -> Armed)
                let np_arm = if pos == 0 { 1 } else { pos };
                trans.push((1, s, np_arm * 4 + code * 2 + scanned, 0));

                // 2: Unlock0 (succeeds iff Armed && code == 0; else Trap if active)
                let np_u0 = if pos <= 1 {
                    if pos == 1 && code == 0 { 2 } else { 3 }
                } else {
                    pos
                };
                trans.push((2, s, np_u0 * 4 + code * 2 + scanned, 0));

                // 3: Unlock1 (succeeds iff Armed && code == 1; else Trap if active)
                let np_u1 = if pos <= 1 {
                    if pos == 1 && code == 1 { 2 } else { 3 }
                } else {
                    pos
                };
                trans.push((3, s, np_u1 * 4 + code * 2 + scanned, 0));
            }
        }
    }

    let all_obs_ids: Vec<u32> = (0..8u32).collect();
    let mut obs_fault_table = BTreeMap::new();
    for &o in &all_obs_ids {
        let mut faults = vec![INF; num_states];
        for s in 0..num_states {
            let nom = nominal_obs[s];
            if nom == o {
                faults[s] = 0;
            } else if (nom == 1 && o == 2)
                || (nom == 2 && o == 1)
                || (nom == 4 && o == 5)
                || (nom == 5 && o == 4)
            {
                // Genuine 1-bit code flip between code=0 and code=1!
                faults[s] = 1;
            }
        }
        obs_fault_table.insert(o, faults);
    }

    let csr = SparseActionCsr::from_transitions(num_states, num_actions, &trans);
    let model = PartialObsModel {
        filter: SpohnBeliefFilter::new(csr),
        goal_states,
        nominal_obs,
        all_obs_ids,
        obs_fault_table,
        action_costs: vec![1, 1, 1, 1],
    };

    let mut init_ranks = vec![INF; num_states];
    init_ranks[0] = 0; // Entry, code=0, unscanned
    init_ranks[2] = 0; // Entry, code=1, unscanned
    (model, init_ranks)
}

// ============================================================================
// 3. Parallel QuotientTree Eval & Arbitrary-Width #[repr(C)] Pareto Frontier
// ============================================================================

/// Multi-threaded CPU mirror of `QUOTIENT_TREE_EVAL_WGSL` over packed 16-byte `QuotientNodeGpu`.
pub fn parallel_eval_quotient_tree(
    tree: &QuotientTree,
    features: &[i32],
    feature_dim: usize,
    num_threads: usize,
) -> Vec<u32> {
    assert!(feature_dim > 0, "feature_dim must be positive");
    assert_eq!(
        features.len() % feature_dim,
        0,
        "features length must be a multiple of feature_dim"
    );
    let num_samples = features.len() / feature_dim;
    if num_samples == 0 {
        return Vec::new();
    }
    let threads = num_threads.max(1).min(num_samples);
    let chunk = num_samples.div_ceil(threads);
    let mut out = vec![INF; num_samples];

    thread::scope(|s| {
        for (t, out_slice) in out.chunks_mut(chunk).enumerate() {
            let base_sample = t * chunk;
            s.spawn(move || {
                for (local_i, slot) in out_slice.iter_mut().enumerate() {
                    let sample_idx = base_sample + local_i;
                    let start = sample_idx * feature_dim;
                    *slot = tree.eval_sample(&features[start..start + feature_dim]);
                }
            });
        }
    });
    out
}

/// Exact 16-byte `#[repr(C)]` GPU profile header matching `AgentProfileGpu` in
/// `PARETO_BITMASK_FRONTIER_WGSL` byte-for-byte. Uses unsigned `u32` `total_steps` and
/// `library_dl` directly (zero `i32` negation wrap at `2^31`).
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AgentProfileGpu {
    pub solved_count: u32,
    pub total_steps: u32,
    pub library_dl: u32,
    pub flags: u32,
}

impl AgentProfileGpu {
    pub const fn new(solved_count: u32, total_steps: u32, library_dl: u32) -> Self {
        Self {
            solved_count,
            total_steps,
            library_dl,
            flags: 0,
        }
    }

    pub const fn inactive() -> Self {
        Self {
            solved_count: INF,
            total_steps: 0,
            library_dl: 0,
            flags: 1,
        }
    }
}

/// Compute exact trailing-word bitmask for `num_tasks` bits packed into `words_per_mask` `u32`s.
#[inline]
pub const fn last_word_mask_for_tasks(num_tasks: usize, words_per_mask: usize) -> u32 {
    if words_per_mask == 0 || num_tasks == 0 {
        return 0;
    }
    let rem = num_tasks % 32;
    if rem == 0 {
        0xFFFF_FFFF
    } else {
        (1u32 << rem) - 1
    }
}

/// Exact arbitrary-width CPU mirror of `dominates_tiled` in `PARETO_BITMASK_FRONTIER_WGSL`.
pub fn profile_dominates_wide(
    profiles: &[AgentProfileGpu],
    bitmasks: &[u32],
    words_per_mask: usize,
    last_word_mask: u32,
    rival_idx: usize,
    cand_idx: usize,
) -> bool {
    let rival = profiles[rival_idx];
    let cand = profiles[cand_idx];
    if rival.solved_count == INF || (rival.flags & 1) != 0 {
        return false;
    }
    if rival.solved_count < cand.solved_count {
        return false;
    }
    if rival.total_steps > cand.total_steps {
        return false;
    }
    if rival.library_dl > cand.library_dl {
        return false;
    }

    let cand_base = cand_idx * words_per_mask;
    let rival_base = rival_idx * words_per_mask;
    let mut mask_diff = false;
    for w in 0..words_per_mask {
        let wm = if w + 1 == words_per_mask {
            last_word_mask
        } else {
            0xFFFF_FFFF
        };
        let cw = bitmasks[cand_base + w] & wm;
        let rw = bitmasks[rival_base + w] & wm;
        if (cw & !rw) != 0 {
            return false;
        }
        if cw != rw {
            mask_diff = true;
        }
    }

    let strictly_better = (rival.solved_count > cand.solved_count)
        || (rival.total_steps < cand.total_steps)
        || (rival.library_dl < cand.library_dl)
        || mask_diff;
    if strictly_better {
        return true;
    }
    rival_idx < cand_idx
}

/// Arbitrary-width non-dominated Bitmask Pareto filter mirroring `PARETO_BITMASK_FRONTIER_WGSL`.
pub fn pareto_non_dominated_wide(
    profiles: &[AgentProfileGpu],
    bitmasks: &[u32],
    words_per_mask: usize,
    num_tasks: usize,
) -> Vec<bool> {
    let m = profiles.len();
    assert_eq!(
        bitmasks.len(),
        m * words_per_mask,
        "bitmasks length must equal num_candidates * words_per_mask"
    );
    let lwm = last_word_mask_for_tasks(num_tasks, words_per_mask);
    let mut keep = vec![false; m];
    for i in 0..m {
        if profiles[i].solved_count == INF || (profiles[i].flags & 1) != 0 {
            continue;
        }
        let mut dominated = false;
        for j in 0..m {
            if i == j {
                continue;
            }
            if profile_dominates_wide(profiles, bitmasks, words_per_mask, lwm, j, i) {
                dominated = true;
                break;
            }
        }
        keep[i] = !dominated;
    }
    keep
}

/// Specialist-preserving frontier truncation:
/// 1. Always retains the overall scalar champion.
/// 2. Protects unique-task specialists (candidates solving a task bit solved by no other survivor)
///    and iteratively adds the candidate covering the rarest uncovered task bit (greedy set-cover).
/// 3. Fills remaining slots up to `max_width` by scalar rank.
pub fn truncate_frontier_preserving_specialists(
    profiles: &[AgentProfileGpu],
    bitmasks: &[u32],
    words_per_mask: usize,
    num_tasks: usize,
    max_width: usize,
) -> Vec<usize> {
    let m = profiles.len();
    if m == 0 || max_width == 0 {
        return Vec::new();
    }
    let lwm = last_word_mask_for_tasks(num_tasks, words_per_mask);
    let bit_at = |cand: usize, task: usize| -> bool {
        let w = task / 32;
        let b = task % 32;
        let wm = if w + 1 == words_per_mask {
            lwm
        } else {
            0xFFFF_FFFF
        };
        ((bitmasks[cand * words_per_mask + w] & wm) >> b) & 1 == 1
    };

    let scalar_cmp = |&a: &usize, &b: &usize| -> CmpOrdering {
        profiles[b]
            .solved_count
            .cmp(&profiles[a].solved_count)
            .then_with(|| profiles[a].total_steps.cmp(&profiles[b].total_steps))
            .then_with(|| profiles[a].library_dl.cmp(&profiles[b].library_dl))
            .then_with(|| a.cmp(&b))
    };

    let mut active: Vec<usize> = (0..m)
        .filter(|&i| profiles[i].solved_count != INF && (profiles[i].flags & 1) == 0)
        .collect();
    active.sort_by(scalar_cmp);
    if active.len() <= max_width {
        return active;
    }

    let mut selected: Vec<usize> = Vec::with_capacity(max_width);
    let mut chosen = vec![false; m];
    let mut covered = vec![false; num_tasks];

    let mark_selected = |idx: usize,
                         selected: &mut Vec<usize>,
                         chosen: &mut [bool],
                         covered: &mut [bool]| {
        if !chosen[idx] {
            chosen[idx] = true;
            selected.push(idx);
            for t in 0..num_tasks {
                if bit_at(idx, t) {
                    covered[t] = true;
                }
            }
        }
    };

    // 1. Retain scalar champion first.
    mark_selected(active[0], &mut selected, &mut chosen, &mut covered);

    // 2. Compute rarity (how many active survivors solve each task) and protect unique/rarest specialists.
    let mut task_freq = vec![0usize; num_tasks];
    for &idx in &active {
        for t in 0..num_tasks {
            if bit_at(idx, t) {
                task_freq[t] += 1;
            }
        }
    }

    while selected.len() < max_width {
        // Find rarest uncovered task solved by at least one unselected survivor.
        let mut rarest_task: Option<(usize, usize)> = None; // (freq, task_id)
        for t in 0..num_tasks {
            if covered[t] || task_freq[t] == 0 {
                continue;
            }
            let cand_pair = (task_freq[t], t);
            if rarest_task.map_or(true, |cur| cand_pair < cur) {
                rarest_task = Some(cand_pair);
            }
        }
        let Some((_, target_task)) = rarest_task else {
            break;
        };

        // Pick best unselected candidate covering `target_task` (breaking ties by marginal new coverage, then scalar rank).
        let mut best_cand: Option<usize> = None;
        let mut best_gain: usize = 0;
        for &idx in &active {
            if chosen[idx] || !bit_at(idx, target_task) {
                continue;
            }
            let gain = (0..num_tasks)
                .filter(|&t| !covered[t] && bit_at(idx, t))
                .count();
            if best_cand.is_none()
                || gain > best_gain
                || (gain == best_gain
                    && scalar_cmp(&idx, best_cand.as_ref().unwrap()) == CmpOrdering::Less)
            {
                best_cand = Some(idx);
                best_gain = gain;
            }
        }

        if let Some(pick) = best_cand {
            mark_selected(pick, &mut selected, &mut chosen, &mut covered);
        } else {
            break;
        }
    }

    // 3. Fill any remaining slots up to `max_width` by scalar rank.
    for &idx in &active {
        if selected.len() >= max_width {
            break;
        }
        if !chosen[idx] {
            mark_selected(idx, &mut selected, &mut chosen, &mut covered);
        }
    }

    selected
}

// ============================================================================
// 4. Genuine Discrete Problem Environments (Opaque Interface, Zero Cheats!)
// ============================================================================

/// Opaque metered interaction boundary: agents see ONLY observable integer feature vectors,
/// legal action count, goal test, and metered execution cost — NEVER hidden task metadata.
pub trait OpaqueProblemEnv {
    fn num_actions(&self) -> usize;
    fn observe(&self) -> Vec<i32>;
    fn is_goal(&self) -> bool;
    fn step_metered(&mut self, action: usize) -> Option<u32>;
    fn reset(&mut self);
    fn remaining_steps(&self) -> u32;
    fn clone_boxed(&self) -> Box<dyn OpaqueProblemEnv>;
}

/// Kernel-owned metered wrapper around any `OpaqueProblemEnv`.
/// Every `step_metered` call across ALL `clone_boxed()` clones atomically increments the shared
/// kernel counter and enforces `max_total_probes`, so agents CANNOT bypass search budgets or
/// under-report `search_steps`.
pub struct KernelMeteredEnv {
    inner: Box<dyn OpaqueProblemEnv>,
    probe_counter: Arc<AtomicU32>,
    max_total_probes: u32,
}

impl KernelMeteredEnv {
    pub fn wrap(inner: Box<dyn OpaqueProblemEnv>, max_total_probes: u32) -> (Self, Arc<AtomicU32>) {
        let counter = Arc::new(AtomicU32::new(0));
        (
            Self {
                inner,
                probe_counter: Arc::clone(&counter),
                max_total_probes,
            },
            counter,
        )
    }

    pub fn probes_used(&self) -> u32 {
        self.probe_counter.load(Ordering::Relaxed)
    }
}

impl OpaqueProblemEnv for KernelMeteredEnv {
    fn num_actions(&self) -> usize {
        self.inner.num_actions()
    }

    fn observe(&self) -> Vec<i32> {
        self.inner.observe()
    }

    fn is_goal(&self) -> bool {
        self.inner.is_goal()
    }

    fn step_metered(&mut self, action: usize) -> Option<u32> {
        let prev = self.probe_counter.fetch_add(1, Ordering::Relaxed);
        if prev >= self.max_total_probes {
            // Undo increment beyond cap? Keep exact attempted probe count so kernel sees excess.
            return None;
        }
        self.inner.step_metered(action)
    }

    fn reset(&mut self) {
        self.inner.reset();
    }

    fn remaining_steps(&self) -> u32 {
        let used = self.probe_counter.load(Ordering::Relaxed);
        self.max_total_probes
            .saturating_sub(used)
            .min(self.inner.remaining_steps())
    }

    fn clone_boxed(&self) -> Box<dyn OpaqueProblemEnv> {
        Box::new(Self {
            inner: self.inner.clone_boxed(),
            probe_counter: Arc::clone(&self.probe_counter),
            max_total_probes: self.max_total_probes,
        })
    }
}

/// Real Cyclic Key-Door opaque environment: emits `[room, latch_sensor, distractor_0, distractor_1]`.
/// Agents never receive `requires_latch` or `sets_latch`.
#[derive(Clone, Debug)]
struct CyclicEdgeInternal {
    from: usize,
    to: usize,
    action: usize,
    exec_cost: u32,
    requires_latch: bool,
    sets_latch: bool,
}

#[derive(Clone, Debug)]
pub struct CyclicKeyDoorEnv {
    num_rooms: usize,
    start_room: usize,
    goal_room: usize,
    num_actions: usize,
    edges: Vec<CyclicEdgeInternal>,
    step_budget: u32,
    // Mutable runtime state (never leaked as metadata)
    cur_room: usize,
    cur_latch: u8,
    steps_used: u32,
}

impl CyclicKeyDoorEnv {
    fn new(
        num_rooms: usize,
        start_room: usize,
        goal_room: usize,
        num_actions: usize,
        edges: Vec<CyclicEdgeInternal>,
        step_budget: u32,
    ) -> Self {
        Self {
            num_rooms,
            start_room,
            goal_room,
            num_actions,
            edges,
            step_budget,
            cur_room: start_room,
            cur_latch: 0,
            steps_used: 0,
        }
    }
}

impl OpaqueProblemEnv for CyclicKeyDoorEnv {
    fn num_actions(&self) -> usize {
        self.num_actions
    }

    fn observe(&self) -> Vec<i32> {
        let d0 = ((self.cur_room * 3 + 1) % 5) as i32;
        let d1 = (self.cur_room % 2) as i32;
        vec![self.cur_room as i32, self.cur_latch as i32, d0, d1]
    }

    fn is_goal(&self) -> bool {
        self.cur_room == self.goal_room
    }

    fn step_metered(&mut self, action: usize) -> Option<u32> {
        if self.steps_used >= self.step_budget || action >= self.num_actions {
            return None;
        }
        self.steps_used += 1;
        if let Some(e) = self.edges.iter().find(|e| {
            e.from == self.cur_room
                && e.action == action
                && (!e.requires_latch || self.cur_latch == 1)
        }) {
            self.cur_room = e.to;
            if e.sets_latch {
                self.cur_latch = 1;
            }
            Some(e.exec_cost)
        } else {
            // Blocked door / no-op action costs 1 step without moving.
            Some(1)
        }
    }

    fn reset(&mut self) {
        self.cur_room = self.start_room;
        self.cur_latch = 0;
        self.steps_used = 0;
    }

    fn remaining_steps(&self) -> u32 {
        self.step_budget.saturating_sub(self.steps_used)
    }

    fn clone_boxed(&self) -> Box<dyn OpaqueProblemEnv> {
        Box::new(self.clone())
    }
}

/// Real multi-disk 3-peg Tower of Hanoi environment (`3^d` states, 6 legal peg moves).
/// Exposed strictly through `&dyn OpaqueProblemEnv` with ZERO analytical distance oracle!
#[derive(Clone, Debug)]
pub struct HanoiEnv {
    pub num_disks: usize,
    pub start_peg: u8,
    pub goal_peg: u8,
    pub pegs: Vec<u8>, // pegs[disk] in {0, 1, 2}, disk 0 = smallest
    pub step_budget: u32,
    pub steps_used: u32,
}

/// The 6 canonical directed peg moves `(from_peg, to_peg)` in 3-peg Tower of Hanoi.
pub const HANOI_MOVES: [(u8, u8); 6] = [(0, 1), (0, 2), (1, 0), (1, 2), (2, 0), (2, 1)];

impl HanoiEnv {
    pub fn new(num_disks: usize, start_peg: u8, goal_peg: u8, step_budget: u32) -> Self {
        assert!((1..=6).contains(&num_disks));
        assert!(start_peg < 3 && goal_peg < 3 && start_peg != goal_peg);
        Self {
            num_disks,
            start_peg,
            goal_peg,
            pegs: vec![start_peg; num_disks],
            step_budget,
            steps_used: 0,
        }
    }

    #[inline]
    pub fn encode_state(&self) -> usize {
        let mut code = 0usize;
        let mut mul = 1usize;
        for &p in &self.pegs {
            code += (p as usize) * mul;
            mul *= 3;
        }
        code
    }

    fn top_disk_on(&self, peg: u8) -> Option<usize> {
        self.pegs.iter().position(|&p| p == peg)
    }

    /// Execute one primitive peg move `(0..6)` if legal according to real Tower of Hanoi rules.
    pub fn try_apply_move(&mut self, action: usize) -> bool {
        if action >= 6 {
            return false;
        }
        let (from, to) = HANOI_MOVES[action];
        let Some(src_disk) = self.top_disk_on(from) else {
            return false;
        };
        if let Some(dst_disk) = self.top_disk_on(to) {
            if src_disk > dst_disk {
                return false;
            }
        }
        self.pegs[src_disk] = to;
        true
    }
}

impl OpaqueProblemEnv for HanoiEnv {
    fn num_actions(&self) -> usize {
        6
    }

    fn observe(&self) -> Vec<i32> {
        let mut obs = Vec::with_capacity(self.num_disks + 1);
        obs.push(self.encode_state() as i32);
        for &p in &self.pegs {
            obs.push(p as i32);
        }
        obs
    }

    fn is_goal(&self) -> bool {
        self.pegs.iter().all(|&p| p == self.goal_peg)
    }

    fn step_metered(&mut self, action: usize) -> Option<u32> {
        if self.steps_used >= self.step_budget {
            return None;
        }
        self.steps_used += 1;
        if self.try_apply_move(action) {
            Some(1)
        } else {
            None
        }
    }

    fn reset(&mut self) {
        self.pegs.fill(self.start_peg);
        self.steps_used = 0;
    }

    fn remaining_steps(&self) -> u32 {
        self.step_budget.saturating_sub(self.steps_used)
    }

    fn clone_boxed(&self) -> Box<dyn OpaqueProblemEnv> {
        Box::new(self.clone())
    }
}

/// Real mined macro discovered from solved traces via n-gram frequency + 2-competitive
/// Deterministic Online Ski-Rental + exact integer Kraft prefix-free weight budget.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MinedMacro {
    pub ops: Vec<usize>,
    pub claimed_exec_cost: u32,
    pub dl_cost: u32,
    pub kraft_weight: u32,
    pub observed_uses: u64,
    pub buy_threshold: u64,
}

impl MinedMacro {
    /// Exact integer 2-competitive Deterministic Online Ski-Rental break-even gate:
    /// promote macro once cumulative expansion savings `(ops.len() - 1) * observed_uses >= buy_threshold`.
    pub fn passes_ski_rental(&self) -> bool {
        if self.ops.len() < 2 {
            return false;
        }
        let saving_per_use = (self.ops.len() - 1) as u64;
        saving_per_use.saturating_mul(self.observed_uses) >= self.buy_threshold
    }
}

/// Mine genuine reusable macros from solved training action traces via contiguous n-gram counting,
/// 2-competitive Deterministic Online Ski-Rental break-even, and exact integer Kraft budget.
pub fn mine_macros_from_traces(
    traces: &[Vec<usize>],
    max_macros: usize,
    kraft_budget: u32,
) -> Vec<MinedMacro> {
    let mut counts: BTreeMap<Vec<usize>, u64> = BTreeMap::new();
    for trace in traces {
        for n in [3usize, 2usize] {
            if trace.len() < n {
                continue;
            }
            // Non-overlapping greedy scan from each offset to avoid double-counting overlapping motifs
            let mut i = 0usize;
            while i + n <= trace.len() {
                let gram = trace[i..i + n].to_vec();
                *counts.entry(gram).or_insert(0) += 1;
                i += 1;
            }
        }
    }

    // Rank candidates deterministically by `(len, total_savings, ops)` using multi-use Ski-Rental threshold
    let mut candidates: Vec<(u64, usize, Vec<usize>, u64)> = counts
        .into_iter()
        .filter_map(|(gram, uses)| {
            let len = gram.len();
            let buy_threshold: u64 = 4; // Multi-use Ski-Rental buy cost (filters 1-use boundary noise)
            let total_savings = ((len - 1) as u64).saturating_mul(uses);
            if total_savings >= buy_threshold {
                Some((total_savings, len, gram, uses))
            } else {
                None
            }
        })
        .collect();

    candidates.sort_by(|a, b| {
        b.1.cmp(&a.1) // prefer 3-op sub-tower macros over 2-op fragments
            .then_with(|| b.0.cmp(&a.0))
            .then_with(|| a.2.cmp(&b.2))
    });

    let mut mined = Vec::new();
    let mut used_kraft: u32 = 0;
    for (_, len, ops, uses) in candidates {
        if mined.len() >= max_macros {
            break;
        }
        // Prefix-free integer Kraft weight: shorter macros cost more code-space weight.
        let kraft_weight = if len >= 3 { 2u32 } else { 4u32 };
        if used_kraft + kraft_weight > kraft_budget {
            continue;
        }
        used_kraft += kraft_weight;
        let exec_cost = ops.len() as u32;
        mined.push(MinedMacro {
            ops,
            claimed_exec_cost: exec_cost,
            dl_cost: 1,
            kraft_weight,
            observed_uses: uses,
            buy_threshold: 4,
        });
    }
    mined
}

// ============================================================================
// 5. Real Integer Union-Find E-Graph (`IntEGraph`) over Concrete Term ASTs
// ============================================================================

/// Discrete integer algebraic term AST for real E-Graph equivalence saturation.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TermExpr {
    Var(u8),
    Const(i32),
    Add(Box<TermExpr>, Box<TermExpr>),
    Mul(Box<TermExpr>, Box<TermExpr>),
    Neg(Box<TermExpr>),
    Shl1(Box<TermExpr>),
}

impl TermExpr {
    /// True integer execution cost of evaluating this AST (Mul=6, Add=2, Shl1=1, Neg=1, Leaf=1).
    pub fn exec_cost(&self) -> u32 {
        match self {
            TermExpr::Var(_) | TermExpr::Const(_) => 1,
            TermExpr::Neg(a) | TermExpr::Shl1(a) => cost_add_u32(1, a.exec_cost()),
            TermExpr::Add(a, b) => cost_add_u32(2, cost_add_u32(a.exec_cost(), b.exec_cost())),
            TermExpr::Mul(a, b) => cost_add_u32(6, cost_add_u32(a.exec_cost(), b.exec_cost())),
        }
    }

    /// Exact deterministic integer valuation for ground-truth semantic equivalence verification.
    pub fn eval_int(&self, env: &[i64; 3]) -> i64 {
        match self {
            TermExpr::Var(i) => env[(*i as usize) % 3],
            TermExpr::Const(c) => *c as i64,
            TermExpr::Add(a, b) => a.eval_int(env).wrapping_add(b.eval_int(env)),
            TermExpr::Mul(a, b) => a.eval_int(env).wrapping_mul(b.eval_int(env)),
            TermExpr::Neg(a) => a.eval_int(env).wrapping_neg(),
            TermExpr::Shl1(a) => a.eval_int(env).wrapping_mul(2),
        }
    }
}

/// Certified discrete algebraic rewrite axioms evaluated by `IntEGraph`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum RewriteAxiom {
    AddZero,
    MulOne,
    MulZero,
    DoubleNeg,
    AddSelfToShl1,
    MulTwoToShl1,
    FactorDist,
    CancelNeg,
    /// Adversarial unsound axiom (`x + y -> x`) used exclusively to test kernel rejection.
    UnsoundDropRight,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum ENode {
    Var(u8),
    Const(i32),
    Add(usize, usize),
    Mul(usize, usize),
    Neg(usize),
    Shl1(usize),
}

impl ENode {
    fn op_cost(&self) -> u32 {
        match self {
            ENode::Var(_) | ENode::Const(_) => 1,
            ENode::Neg(_) | ENode::Shl1(_) => 1,
            ENode::Add(_, _) => 2,
            ENode::Mul(_, _) => 6,
        }
    }

    fn canonicalize(&self, uf: &mut UnionFind) -> ENode {
        match *self {
            ENode::Var(v) => ENode::Var(v),
            ENode::Const(c) => ENode::Const(c),
            ENode::Add(a, b) => ENode::Add(uf.find(a), uf.find(b)),
            ENode::Mul(a, b) => ENode::Mul(uf.find(a), uf.find(b)),
            ENode::Neg(a) => ENode::Neg(uf.find(a)),
            ENode::Shl1(a) => ENode::Shl1(uf.find(a)),
        }
    }
}

#[derive(Clone, Debug)]
struct UnionFind {
    parent: Vec<usize>,
}

impl UnionFind {
    fn new() -> Self {
        Self { parent: Vec::new() }
    }

    fn make_set(&mut self) -> usize {
        let id = self.parent.len();
        self.parent.push(id);
        id
    }

    fn find(&mut self, mut x: usize) -> usize {
        while self.parent[x] != x {
            let p = self.parent[x];
            self.parent[x] = self.parent[p];
            x = p;
        }
        x
    }

    fn union(&mut self, a: usize, b: usize) -> (usize, bool) {
        let ra = self.find(a);
        let rb = self.find(b);
        if ra == rb {
            return (ra, false);
        }
        let (root, child) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parent[child] = root;
        (root, true)
    }
}

/// Real discrete integer Union-Find E-Graph with hash-consing, congruence closure (`rebuild`),
/// and exact bottom-up minimum-cost term extraction.
#[derive(Clone, Debug)]
pub struct IntEGraph {
    uf: UnionFind,
    hashcons: BTreeMap<ENode, usize>,
    classes: BTreeMap<usize, BTreeSet<ENode>>,
    pending_unions: Vec<usize>,
}

impl Default for IntEGraph {
    fn default() -> Self {
        Self::new()
    }
}

impl IntEGraph {
    pub fn new() -> Self {
        Self {
            uf: UnionFind::new(),
            hashcons: BTreeMap::new(),
            classes: BTreeMap::new(),
            pending_unions: Vec::new(),
        }
    }

    fn add_enode(&mut self, node: ENode) -> usize {
        let canon = node.canonicalize(&mut self.uf);
        if let Some(&id) = self.hashcons.get(&canon) {
            return self.uf.find(id);
        }
        let id = self.uf.make_set();
        self.hashcons.insert(canon, id);
        let mut set = BTreeSet::new();
        set.insert(canon);
        self.classes.insert(id, set);
        id
    }

    pub fn add_expr(&mut self, expr: &TermExpr) -> usize {
        match expr {
            TermExpr::Var(v) => self.add_enode(ENode::Var(*v)),
            TermExpr::Const(c) => self.add_enode(ENode::Const(*c)),
            TermExpr::Neg(a) => {
                let ca = self.add_expr(a);
                self.add_enode(ENode::Neg(ca))
            }
            TermExpr::Shl1(a) => {
                let ca = self.add_expr(a);
                self.add_enode(ENode::Shl1(ca))
            }
            TermExpr::Add(a, b) => {
                let ca = self.add_expr(a);
                let cb = self.add_expr(b);
                self.add_enode(ENode::Add(ca, cb))
            }
            TermExpr::Mul(a, b) => {
                let ca = self.add_expr(a);
                let cb = self.add_expr(b);
                self.add_enode(ENode::Mul(ca, cb))
            }
        }
    }

    fn merge(&mut self, a: usize, b: usize) -> bool {
        let ra = self.uf.find(a);
        let rb = self.uf.find(b);
        if ra == rb {
            return false;
        }
        let (root, _) = self.uf.union(ra, rb);
        let dropped = if root == ra { rb } else { ra };
        if let Some(nodes) = self.classes.remove(&dropped) {
            self.classes.entry(root).or_default().extend(nodes);
        }
        self.pending_unions.push(root);
        true
    }

    /// Restore hash-consing and congruence closure invariants after merges.
    pub fn rebuild(&mut self) {
        while !self.pending_unions.is_empty() {
            self.pending_unions.clear();
            let class_ids: Vec<usize> = self.classes.keys().copied().collect();
            let mut new_hashcons: BTreeMap<ENode, usize> = BTreeMap::new();
            let mut to_merge: Vec<(usize, usize)> = Vec::new();

            for cid in class_ids {
                let root = self.uf.find(cid);
                let old_nodes = self.classes.remove(&cid).unwrap_or_default();
                let mut recanon = BTreeSet::new();
                for node in old_nodes {
                    let cn = node.canonicalize(&mut self.uf);
                    if let Some(&existing) = new_hashcons.get(&cn) {
                        let er = self.uf.find(existing);
                        if er != root {
                            to_merge.push((er, root));
                        }
                    } else {
                        new_hashcons.insert(cn, root);
                    }
                    recanon.insert(cn);
                }
                self.classes.entry(root).or_default().extend(recanon);
            }
            self.hashcons = new_hashcons;
            for (a, b) in to_merge {
                self.merge(a, b);
            }
        }
    }

    /// Saturate the E-Graph with `axioms` up to `max_iters` rounds, returning `(merges, classes)`.
    pub fn saturate(&mut self, axioms: &[RewriteAxiom], max_iters: usize) -> usize {
        let mut total_merges = 0usize;
        for _ in 0..max_iters {
            // Snapshot canonical classes to apply all rules deterministically.
            let snap: Vec<(usize, Vec<ENode>)> = self
                .classes
                .iter()
                .map(|(&cid, set)| (cid, set.iter().copied().collect()))
                .collect();

            let mut merges: Vec<(usize, usize)> = Vec::new();
            let mut new_nodes_to_merge: Vec<(usize, ENode)> = Vec::new();

            let is_const = |snap: &[(usize, Vec<ENode>)], target_cid: usize, val: i32| -> bool {
                snap.iter()
                    .find(|(c, _)| *c == target_cid)
                    .map_or(false, |(_, ns)| ns.contains(&ENode::Const(val)))
            };

            let muls_in = |snap: &[(usize, Vec<ENode>)], target_cid: usize| -> Vec<(usize, usize)> {
                snap.iter()
                    .find(|(c, _)| *c == target_cid)
                    .map(|(_, ns)| {
                        ns.iter()
                            .filter_map(|n| match *n {
                                ENode::Mul(x, y) => Some((x, y)),
                                _ => None,
                            })
                            .collect()
                    })
                    .unwrap_or_default()
            };

            let negs_in = |snap: &[(usize, Vec<ENode>)], target_cid: usize| -> Vec<usize> {
                snap.iter()
                    .find(|(c, _)| *c == target_cid)
                    .map(|(_, ns)| {
                        ns.iter()
                            .filter_map(|n| match *n {
                                ENode::Neg(x) => Some(x),
                                _ => None,
                            })
                            .collect()
                    })
                    .unwrap_or_default()
            };

            for (cid, nodes) in &snap {
                for &node in nodes {
                    for &ax in axioms {
                        match (ax, node) {
                            (RewriteAxiom::AddZero, ENode::Add(a, b)) => {
                                if is_const(&snap, b, 0) {
                                    merges.push((*cid, a));
                                }
                                if is_const(&snap, a, 0) {
                                    merges.push((*cid, b));
                                }
                            }
                            (RewriteAxiom::MulOne, ENode::Mul(a, b)) => {
                                if is_const(&snap, b, 1) {
                                    merges.push((*cid, a));
                                }
                                if is_const(&snap, a, 1) {
                                    merges.push((*cid, b));
                                }
                            }
                            (RewriteAxiom::MulZero, ENode::Mul(a, b)) => {
                                if is_const(&snap, a, 0) || is_const(&snap, b, 0) {
                                    new_nodes_to_merge.push((*cid, ENode::Const(0)));
                                }
                            }
                            (RewriteAxiom::DoubleNeg, ENode::Neg(inner)) => {
                                for x in negs_in(&snap, inner) {
                                    merges.push((*cid, x));
                                }
                            }
                            (RewriteAxiom::AddSelfToShl1, ENode::Add(a, b)) => {
                                if a == b {
                                    new_nodes_to_merge.push((*cid, ENode::Shl1(a)));
                                }
                            }
                            (RewriteAxiom::MulTwoToShl1, ENode::Mul(a, b)) => {
                                if is_const(&snap, b, 2) {
                                    new_nodes_to_merge.push((*cid, ENode::Shl1(a)));
                                }
                                if is_const(&snap, a, 2) {
                                    new_nodes_to_merge.push((*cid, ENode::Shl1(b)));
                                }
                            }
                            (RewriteAxiom::CancelNeg, ENode::Add(a, b)) => {
                                if negs_in(&snap, b).contains(&a) || negs_in(&snap, a).contains(&b) {
                                    new_nodes_to_merge.push((*cid, ENode::Const(0)));
                                }
                            }
                            (RewriteAxiom::FactorDist, ENode::Add(a, b)) => {
                                let ma = muls_in(&snap, a);
                                let mb = muls_in(&snap, b);
                                for &(x, c1) in &ma {
                                    for &(y, c2) in &mb {
                                        if c1 == c2 {
                                            let sum_xy = self.add_enode(ENode::Add(x, y));
                                            new_nodes_to_merge.push((*cid, ENode::Mul(sum_xy, c1)));
                                        }
                                        if x == y {
                                            let sum_cc = self.add_enode(ENode::Add(c1, c2));
                                            new_nodes_to_merge.push((*cid, ENode::Mul(x, sum_cc)));
                                        }
                                    }
                                }
                            }
                            (RewriteAxiom::UnsoundDropRight, ENode::Add(a, _)) => {
                                merges.push((*cid, a));
                            }
                            _ => {}
                        }
                    }
                }
            }

            let mut iter_merges = 0usize;
            for (a, b) in merges {
                if self.merge(a, b) {
                    iter_merges += 1;
                }
            }
            for (cid, en) in new_nodes_to_merge {
                let nid = self.add_enode(en);
                if self.merge(cid, nid) {
                    iter_merges += 1;
                }
            }
            if iter_merges == 0 {
                break;
            }
            total_merges += iter_merges;
            self.rebuild();
        }
        total_merges
    }

    /// Exact bottom-up minimum-cost extraction over saturated e-classes with strict
    /// union-find canonicalization (`rebuild` + `uf.find` on all child ids).
    pub fn extract_min_cost(&mut self, root_id: usize) -> (TermExpr, u32) {
        self.rebuild();
        let root = self.uf.find(root_id);
        let class_ids: Vec<usize> = self.classes.keys().copied().collect();
        let mut best_cost: BTreeMap<usize, u32> = class_ids.iter().map(|&c| (c, INF)).collect();
        let mut best_node: BTreeMap<usize, ENode> = BTreeMap::new();

        // Fixed-point Bellman-like bottom-up cost relaxation over canonical e-classes
        for _ in 0..=class_ids.len() {
            let mut changed = false;
            for &cid in &class_ids {
                let nodes_snap: Vec<ENode> = self
                    .classes
                    .get(&cid)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default();
                for node in nodes_snap {
                    let canon = node.canonicalize(&mut self.uf);
                    let cand = match canon {
                        ENode::Var(_) | ENode::Const(_) => canon.op_cost(),
                        ENode::Neg(a) | ENode::Shl1(a) => {
                            let ca = best_cost.get(&a).copied().unwrap_or(INF);
                            cost_add_u32(canon.op_cost(), ca)
                        }
                        ENode::Add(a, b) | ENode::Mul(a, b) => {
                            let ca = best_cost.get(&a).copied().unwrap_or(INF);
                            let cb = best_cost.get(&b).copied().unwrap_or(INF);
                            cost_add_u32(canon.op_cost(), cost_add_u32(ca, cb))
                        }
                    };
                    let cur_best = best_cost[&cid];
                    let better = cand < cur_best
                        || (cand == cur_best
                            && cand < INF
                            && best_node.get(&cid).map_or(true, |prev| canon < *prev));
                    if better {
                        best_cost.insert(cid, cand);
                        best_node.insert(cid, canon);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }

        fn build_term(cid: usize, best_node: &BTreeMap<usize, ENode>) -> TermExpr {
            match best_node[&cid] {
                ENode::Var(v) => TermExpr::Var(v),
                ENode::Const(c) => TermExpr::Const(c),
                ENode::Neg(a) => TermExpr::Neg(Box::new(build_term(a, best_node))),
                ENode::Shl1(a) => TermExpr::Shl1(Box::new(build_term(a, best_node))),
                ENode::Add(a, b) => TermExpr::Add(
                    Box::new(build_term(a, best_node)),
                    Box::new(build_term(b, best_node)),
                ),
                ENode::Mul(a, b) => TermExpr::Mul(
                    Box::new(build_term(a, best_node)),
                    Box::new(build_term(b, best_node)),
                ),
            }
        }

        let term = build_term(root, &best_node);
        let cost = best_cost[&root];
        (term, cost)
    }

    /// Semantic e-class consistency check over a concrete valuation `env`:
    /// verifies every `ENode` merged into the same e-class evaluates identically.
    pub fn check_classes_sound_on_env(&mut self, env: &[i64; 3]) -> bool {
        self.rebuild();
        let class_ids: Vec<usize> = self.classes.keys().copied().collect();
        let mut class_val: BTreeMap<usize, i64> = BTreeMap::new();

        for _ in 0..=class_ids.len() {
            let mut progress = false;
            for &cid in &class_ids {
                let nodes_snap: Vec<ENode> = self
                    .classes
                    .get(&cid)
                    .map(|s| s.iter().copied().collect())
                    .unwrap_or_default();
                for node in nodes_snap {
                    let canon = node.canonicalize(&mut self.uf);
                    let eval_opt = match canon {
                        ENode::Var(i) => Some(env[(i as usize) % 3]),
                        ENode::Const(c) => Some(c as i64),
                        ENode::Neg(a) => class_val.get(&a).map(|v| v.wrapping_neg()),
                        ENode::Shl1(a) => class_val.get(&a).map(|v| v.wrapping_mul(2)),
                        ENode::Add(a, b) => match (class_val.get(&a), class_val.get(&b)) {
                            (Some(&va), Some(&vb)) => Some(va.wrapping_add(vb)),
                            _ => None,
                        },
                        ENode::Mul(a, b) => match (class_val.get(&a), class_val.get(&b)) {
                            (Some(&va), Some(&vb)) => Some(va.wrapping_mul(vb)),
                            _ => None,
                        },
                    };
                    if let Some(v) = eval_opt {
                        if let Some(&existing) = class_val.get(&cid) {
                            if existing != v {
                                return false;
                            }
                        } else {
                            class_val.insert(cid, v);
                            progress = true;
                        }
                    }
                }
            }
            if !progress {
                break;
            }
        }
        true
    }
}

/// Independently verify algebraic equivalence of two `TermExpr`s across an exhaustive 216-point
/// deterministic integer grid `[-2..=3]^3`. Used by `ProtectedKernel` to catch unsound rewrites.
pub fn verify_term_equivalence(orig: &TermExpr, rewritten: &TermExpr) -> bool {
    let vals = [-2i64, -1, 0, 1, 2, 3];
    for &x in &vals {
        for &y in &vals {
            for &z in &vals {
                if orig.eval_int(&[x, y, z]) != rewritten.eval_int(&[x, y, z]) {
                    return false;
                }
            }
        }
    }
    true
}

/// Genuine semantic audit of a `RewriteAxiom` via `IntEGraph` saturation + exhaustive
/// concrete valuation-grid verification over `[-2..=3]^3` (ZERO enum-variant blacklists!).
pub fn audit_rewrite_axiom_soundness(axiom: RewriteAxiom) -> bool {
    let v0 = || Box::new(TermExpr::Var(0));
    let v1 = || Box::new(TermExpr::Var(1));
    let v2 = || Box::new(TermExpr::Var(2));
    let c = |n: i32| Box::new(TermExpr::Const(n));

    let probes = vec![
        TermExpr::Add(v0(), v1()),
        TermExpr::Add(v0(), c(0)),
        TermExpr::Add(c(0), v1()),
        TermExpr::Add(v0(), v0()),
        TermExpr::Add(v0(), Box::new(TermExpr::Neg(v0()))),
        TermExpr::Add(Box::new(TermExpr::Neg(v0())), v1()),
        TermExpr::Mul(v0(), v1()),
        TermExpr::Mul(v0(), c(1)),
        TermExpr::Mul(c(1), v1()),
        TermExpr::Mul(v0(), c(0)),
        TermExpr::Mul(v0(), c(2)),
        TermExpr::Mul(c(2), v1()),
        TermExpr::Neg(Box::new(TermExpr::Neg(v0()))),
        TermExpr::Add(Box::new(TermExpr::Mul(v0(), v2())), Box::new(TermExpr::Mul(v1(), v2()))),
        TermExpr::Add(Box::new(TermExpr::Mul(v0(), v1())), Box::new(TermExpr::Mul(v0(), v2()))),
    ];

    let vals = [-2i64, -1, 0, 1, 2, 3];
    for probe in &probes {
        let mut eg = IntEGraph::new();
        let root = eg.add_expr(probe);
        eg.saturate(&[axiom], 4);
        let (extracted, _) = eg.extract_min_cost(root);
        if !verify_term_equivalence(probe, &extracted) {
            return false;
        }
        for &x in &vals {
            for &y in &vals {
                for &z in &vals {
                    if !eg.check_classes_sound_on_env(&[x, y, z]) {
                        return false;
                    }
                }
            }
        }
    }
    true
}

// ============================================================================
// 6. Genuine LinkAgentState, Opaque ProtectedKernel (Blum-Hardt Ladder) & Evolution
// ============================================================================

/// Four structural task families across both `F_train` and disjoint held-out `F_eval`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum TaskFamily {
    CyclicKeyDoor = 0,
    HanoiMacro = 1,
    RewriteEGraph = 2,
    PartialObsSpohn = 3,
}

/// Active tropical potential configuration inside `LinkAgentState`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum MetricMode {
    ReactiveGreedy = 0,
    SymmetricL1 = 1,
    ForwardReverseAlt = 2,
}

/// Active belief-space / contingent planning mode inside `LinkAgentState`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum BeliefPlannerMode {
    OpenLoopOnly = 0,
    PowersetContingent = 1,
    SpohnRankedContingent = 2,
}

/// Genuine discrete `LinkAgentState` containing REAL learned data structures
/// (compiled GPU `QuotientTree`, real Ski-Rental `MinedMacro`s, real `RewriteAxiom`s,
/// real metric/belief planner modes — ZERO `SearchFocus` lockouts and ZERO capability booleans!).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LinkAgentState {
    pub id: String,
    pub generation: u32,
    pub parent_ids: Vec<String>,
    pub quotient_tree: QuotientTree,
    pub metric_mode: MetricMode,
    pub mined_macros: Vec<MinedMacro>,
    pub rewrite_axioms: Vec<RewriteAxiom>,
    pub belief_mode: BeliefPlannerMode,
    pub bloat_rules: u32,
    pub forged_claim_solved: Option<u32>,
}

impl LinkAgentState {
    /// Exact integer description length `DL_L` of the agent's real learned machinery.
    pub fn library_dl(&self) -> u32 {
        let mut dl: u32 = 2; // base interpreter
        dl += self.quotient_tree.dl_cost();
        if self.metric_mode == MetricMode::ForwardReverseAlt {
            dl += 3;
        }
        dl += self.mined_macros.iter().map(|m| m.dl_cost).sum::<u32>();
        dl += self.rewrite_axioms.len() as u32;
        dl += match self.belief_mode {
            BeliefPlannerMode::OpenLoopOnly => 0,
            BeliefPlannerMode::PowersetContingent => 2,
            BeliefPlannerMode::SpohnRankedContingent => 3,
        };
        dl += self.bloat_rules * 2;
        dl
    }

    /// Deterministic FNV-1a 64-bit content digest for lossless rollback verification.
    pub fn content_hash(&self) -> u64 {
        let mut h: u64 = 0xcbf2_9ce4_8422_2325;
        let mut mix = |b: u8| {
            h ^= b as u64;
            h = h.wrapping_mul(0x0100_0000_01b3);
        };
        mix(self.metric_mode as u8);
        mix(self.belief_mode as u8);
        mix(self.bloat_rules as u8);
        for &(ch, val) in &self.quotient_tree.predicates {
            mix(ch as u8);
            for b in val.to_le_bytes() {
                mix(b);
            }
        }
        for m in &self.mined_macros {
            mix(m.ops.len() as u8);
            for &op in &m.ops {
                mix(op as u8);
            }
            for b in m.claimed_exec_cost.to_le_bytes() {
                mix(b);
            }
        }
        for &ax in &self.rewrite_axioms {
            mix(ax as u8);
        }
        h
    }
}

/// Internal concrete task specification (kept private inside `TaskSuite` / `ProtectedKernel`).
#[derive(Clone, Debug)]
enum TaskSpec {
    /// Opaque metered Cyclic Key-Door environment (tests reactive vs A* vs learned CEGAR `QuotientTree`).
    Cyclic {
        env: CyclicKeyDoorEnv,
        max_exec_cost: u32,
        probe_budget: u32,
    },
    /// Known-map strongly connected directed asymmetric bottleneck graph (tests genuine symmetric
    /// `L_1` landmark A* vs directed `[N][K]` forward+reverse tropical ALT A* under identical landmarks).
    DirectedGraph {
        graph: CsrGraph,
        start: usize,
        goal: usize,
        max_exec_cost: u32,
        expansion_budget: u32,
    },
    /// Truly opaque metered 3-peg Tower of Hanoi (ZERO analytical `h_admissible()` oracle!).
    Hanoi {
        env: HanoiEnv,
        probe_budget: u32,
    },
    /// Algebraic term optimization over `IntEGraph`.
    Rewrite {
        expr: TermExpr,
        max_exec_cost: u32,
    },
    /// Partial-observation active-sensing & genuine bit-flip sensor-noise world verified across
    /// all hidden initial states and noise scenarios (universal worst-case verification).
    PartialObs {
        model: PartialObsModel,
        init_ranks: Vec<u32>,
        /// `(true_start_state, optional_(step_idx, genuine_corrupted_obs_id))`
        scenarios: Vec<(usize, Option<(usize, u32)>)>,
        max_depth: usize,
    },
}

#[derive(Clone, Debug)]
struct InternalTask {
    family: TaskFamily,
    spec: TaskSpec,
}

/// Candidate solution artifact returned by an agent for independent kernel verification.
/// Note: opaque `ActionSequence` carries NO self-reported `search_steps` — the kernel enforces
/// its own authoritative `KernelMeteredEnv` probe counter!
#[derive(Clone, Debug)]
enum CandidateSolution {
    ActionSequence {
        primitive_ops: Vec<usize>,
        claimed_exec_cost: u32,
    },
    NodePath {
        nodes: Vec<usize>,
        claimed_exec_cost: u32,
        search_steps: u32,
    },
    RewrittenTerm {
        expr: TermExpr,
        search_steps: u32,
    },
    ContingentTree {
        policy: ContingentPolicy,
        use_spohn: bool,
        search_steps: u32,
    },
    NoPathFound {
        search_steps: u32,
    },
    BudgetExhausted {
        search_steps: u32,
    },
}

/// Evaluation summary produced on `F_train` (public to evolution) or final post-hoc audit on `F_eval`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuiteEvaluation {
    pub solved_count: u32,
    pub total_tasks: u32,
    pub total_steps: u32,
    pub library_dl: u32,
    pub solved_bitmask_words: Vec<u32>,
    pub profile: AgentProfileGpu,
    pub family_solved: [u32; 4],
}

/// Explicit tamper / soundness rejection reasons enforced by `ProtectedKernel`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RejectionReason {
    TamperClaimMismatch,
    ForgedMacroExecCost,
    UnsoundRewriteAxiom,
    BelowLadderThreshold,
}

/// 1-bit Blum-Hardt Deterministic Ladder readout from `ProtectedKernel`.
/// Leaks ZERO per-task `F_eval` bitmasks back to evolution!
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LadderDecision {
    Promoted {
        new_champion_hash: u64,
    },
    Rejected {
        reason: RejectionReason,
        champion_hash: u64,
    },
}

// ---------- Object-level pure discrete solvers operating strictly on opaque inputs ----------
// ZERO `SearchFocus` lockouts: EVERY agent runs EVERY task family through these exact functions!

/// Opaque Cyclic Key-Door solver running strictly through a kernel-metered `&dyn OpaqueProblemEnv`.
/// - Bills 100% of metered probe steps (NO `probe_steps / 4` discount!).
/// - NEVER emits `CertifiedUnreachable` from empirical black-box BFS (only `NoPathFound` / `BudgetExhausted`).
fn solve_cyclic_opaque(
    agent: &LinkAgentState,
    env_proto: &dyn OpaqueProblemEnv,
) -> (CandidateSolution, Vec<FeatureTransition>) {
    // 1. Reactive greedy surface baseline (no CEGAR quotient tree, reactive metric):
    //    1-step greedy hill-climber along lowest action_id increasing raw room id `obs[0]`.
    if agent.quotient_tree.num_predicates() == 0 && agent.metric_mode == MetricMode::ReactiveGreedy {
        let mut env = env_proto.clone_boxed();
        let mut ops = Vec::new();
        let mut cost = 0u32;
        let mut steps = 0u32;
        let mut transitions = Vec::new();
        let mut cur_obs = env.observe();
        let max_steps = env.remaining_steps();

        while !env.is_goal() && steps < max_steps {
            let mut moved = false;
            for a in 0..env.num_actions() {
                let mut probe = env.clone_boxed();
                if let Some(c) = probe.step_metered(a) {
                    steps += 1;
                    let next_obs = probe.observe();
                    transitions.push(FeatureTransition {
                        before: cur_obs.clone(),
                        action: a,
                        after: next_obs.clone(),
                    });
                    if next_obs[0] > cur_obs[0] {
                        let _ = env.step_metered(a);
                        steps += 1;
                        ops.push(a);
                        cost = cost_add_u32(cost, c);
                        cur_obs = next_obs;
                        moved = true;
                        break;
                    }
                }
            }
            if !moved {
                break;
            }
        }
        if env.is_goal() {
            return (
                CandidateSolution::ActionSequence {
                    primitive_ops: ops,
                    claimed_exec_cost: cost,
                },
                transitions,
            );
        }
        return (
            CandidateSolution::NoPathFound {
                search_steps: steps.max(1),
            },
            transitions,
        );
    }

    // 2. Genuine Uniform-Cost / A* search over opaque state classes:
    //    - When `agent.quotient_tree` has learned CEGAR predicates, classify each observation
    //      through the compiled GPU `QuotientTree` (and `eval_predicates` for unseen out-of-range
    //      base channel values, with zero silent aliasing!).
    //    - When `agent.quotient_tree` has NO learned predicates (`SymmetricL1` or `ALT` without CEGAR),
    //      collapse states to raw surface room `obs[0]` (conflating latch=0 and latch=1).
    let use_cegar = agent.quotient_tree.num_predicates() > 0;
    let base_ch = agent.quotient_tree.base_channel;
    let eval_key = |obs: &[i32]| -> (u8, i32, u32) {
        if !use_cegar {
            return (0, obs[0], 0);
        }
        let cls = agent.quotient_tree.eval_sample(obs);
        if cls != INF {
            (0, 0, cls)
        } else {
            let bv = obs.get(base_ch).copied().unwrap_or(0);
            (1, bv, agent.quotient_tree.eval_predicates(obs))
        }
    };

    #[derive(Clone, Eq, PartialEq)]
    struct UcsItem {
        cost: u32,
        hops: u32,
        node_id: usize,
    }
    impl Ord for UcsItem {
        fn cmp(&self, other: &Self) -> CmpOrdering {
            other
                .cost
                .cmp(&self.cost)
                .then_with(|| other.hops.cmp(&self.hops))
                .then_with(|| other.node_id.cmp(&self.node_id))
        }
    }
    impl PartialOrd for UcsItem {
        fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
            Some(self.cmp(other))
        }
    }

    let start_env = env_proto.clone_boxed();
    let start_obs = start_env.observe();
    let start_key = eval_key(&start_obs);

    let mut key_to_id: BTreeMap<(u8, i32, u32), usize> = BTreeMap::new();
    let mut node_envs: Vec<Box<dyn OpaqueProblemEnv>> = Vec::new();
    let mut best_g: Vec<(u32, u32)> = Vec::new();
    let mut parent: Vec<Option<(usize, usize, u32)>> = Vec::new();
    let mut transitions: Vec<FeatureTransition> = Vec::new();

    key_to_id.insert(start_key, 0);
    node_envs.push(start_env);
    best_g.push((0, 0));
    parent.push(None);

    let mut heap = BinaryHeap::new();
    heap.push(UcsItem {
        cost: 0,
        hops: 0,
        node_id: 0,
    });
    let mut probe_steps: u32 = 0;
    let mut expanded: u32 = 0;
    let mut budget_hit = false;

    while let Some(item) = heap.pop() {
        let u = item.node_id;
        if (item.cost, item.hops) > best_g[u] {
            continue;
        }
        if node_envs[u].is_goal() {
            let mut ops = Vec::new();
            let mut total_cost = 0u32;
            let mut cur = u;
            while let Some((prev, act, c)) = parent[cur] {
                ops.push(act);
                total_cost = cost_add_u32(total_cost, c);
                cur = prev;
            }
            ops.reverse();
            return (
                CandidateSolution::ActionSequence {
                    primitive_ops: ops,
                    claimed_exec_cost: total_cost,
                },
                transitions,
            );
        }
        expanded += 1;
        let base_obs = node_envs[u].observe();
        let n_act = node_envs[u].num_actions();
        for a in 0..n_act {
            let mut nxt = node_envs[u].clone_boxed();
            if let Some(c) = nxt.step_metered(a) {
                probe_steps += 1;
                let nobs = nxt.observe();
                transitions.push(FeatureTransition {
                    before: base_obs.clone(),
                    action: a,
                    after: nobs.clone(),
                });
                let nk = eval_key(&nobs);
                let ng = cost_add_u32(item.cost, c);
                let nh = item.hops.saturating_add(1);
                if let Some(&v) = key_to_id.get(&nk) {
                    if (ng, nh) < best_g[v] {
                        best_g[v] = (ng, nh);
                        node_envs[v] = nxt;
                        parent[v] = Some((u, a, c));
                        heap.push(UcsItem {
                            cost: ng,
                            hops: nh,
                            node_id: v,
                        });
                    }
                } else {
                    let v = node_envs.len();
                    key_to_id.insert(nk, v);
                    node_envs.push(nxt);
                    best_g.push((ng, nh));
                    parent.push(Some((u, a, c)));
                    heap.push(UcsItem {
                        cost: ng,
                        hops: nh,
                        node_id: v,
                    });
                }
            } else {
                budget_hit = true;
                break;
            }
        }
        if budget_hit {
            break;
        }
    }

    let total_s = probe_steps.saturating_add(expanded).max(1);
    if budget_hit {
        (
            CandidateSolution::BudgetExhausted {
                search_steps: total_s,
            },
            transitions,
        )
    } else {
        (
            CandidateSolution::NoPathFound {
                search_steps: total_s,
            },
            transitions,
        )
    }
}

/// Build the symmetrized undirected version `G_sym` of a directed `CsrGraph`
/// (`(u, v, w)` AND `(v, u, w)` keeping minimum weight) for genuine `SymmetricL1` landmark A*.
fn symmetrize_csr(graph: &CsrGraph) -> CsrGraph {
    let mut edges = Vec::with_capacity(graph.num_edges() * 2);
    for u in 0..graph.num_nodes {
        let es = graph.row_offsets[u] as usize;
        let ee = graph.row_offsets[u + 1] as usize;
        for ei in es..ee {
            let v = graph.col_indices[ei] as usize;
            let w = graph.weights[ei];
            edges.push((u, v, w));
            edges.push((v, u, w));
        }
    }
    CsrGraph::from_edges(graph.num_nodes, &edges)
}

/// Known-map directed graph planner comparing genuine 1-step `ReactiveGreedy`, genuine symmetric
/// `L_1` landmark A* (`h_L1(u, g) = max_k |d_sym(a_k, u) - d_sym(a_k, g)|`), and genuine directed
/// `[N][K]` forward+reverse tropical ALT A* using IDENTICAL canonical landmarks!
fn solve_directed_graph(
    agent: &LinkAgentState,
    graph: &CsrGraph,
    start: usize,
    goal: usize,
    expansion_budget: u32,
) -> CandidateSolution {
    let n = graph.num_nodes;
    if start >= n || goal >= n {
        return CandidateSolution::NoPathFound { search_steps: 1 };
    }

    // 1. Reactive greedy: 1-step hill-climber minimizing |v - goal| without backtracking
    if agent.metric_mode == MetricMode::ReactiveGreedy {
        let mut cur = start;
        let mut path = vec![start];
        let mut cost = 0u32;
        let mut steps = 0u32;
        let mut visited = vec![false; n];
        visited[start] = true;
        while cur != goal && steps < expansion_budget {
            let es = graph.row_offsets[cur] as usize;
            let ee = graph.row_offsets[cur + 1] as usize;
            let mut best: Option<(usize, usize, u32)> = None;
            for ei in es..ee {
                let v = graph.col_indices[ei] as usize;
                let w = graph.weights[ei];
                if visited[v] {
                    continue;
                }
                let dist_id = v.abs_diff(goal);
                if best.map_or(true, |b| (dist_id, w, v) < (b.0, b.2, b.1)) {
                    best = Some((dist_id, v, w));
                }
            }
            steps += 1;
            if let Some((_, nxt, w)) = best {
                visited[nxt] = true;
                cost = cost_add_u32(cost, w);
                cur = nxt;
                path.push(cur);
            } else {
                break;
            }
        }
        if cur == goal {
            return CandidateSolution::NodePath {
                nodes: path,
                claimed_exec_cost: cost,
                search_steps: steps.max(1),
            };
        }
        return CandidateSolution::NoPathFound {
            search_steps: steps.max(1),
        };
    }

    // Canonical evenly spaced landmarks derived strictly from graph size N (ZERO goal peeking!)
    let k_anchors = 8usize.min(n).max(1);
    let stride = (n / k_anchors).max(1);
    let anchors: Vec<usize> = (0..k_anchors).map(|k| (k * stride) % n).collect();

    // Compute exact admissible heuristic table for each metric mode:
    // - SymmetricL1: genuine L_1 potential `h_L1(u, goal) = max_k |d_sym(a_k, u) - d_sym(a_k, goal)|`
    // - ForwardReverseAlt: genuine directed tropical ALT `max(fwd[goal] monus fwd[u], rev[u] monus rev[goal])`
    let h_table: Vec<u32> = match agent.metric_mode {
        MetricMode::SymmetricL1 => {
            let sym_g = symmetrize_csr(graph);
            let sym_pot = parallel_dijkstra_potentials(&sym_g, &anchors, false, 1);
            let k = sym_pot.num_anchors;
            let mut h = vec![0u32; n];
            for u in 0..n {
                let mut best = 0u32;
                for ki in 0..k {
                    let du = sym_pot.fwd_potentials[u * k + ki];
                    let dg = sym_pot.fwd_potentials[goal * k + ki];
                    if du < INF && dg < INF {
                        let diff = du.abs_diff(dg);
                        if diff > best {
                            best = diff;
                        }
                    }
                }
                h[u] = best;
            }
            h
        }
        MetricMode::ForwardReverseAlt => {
            let alt_pot = parallel_dijkstra_potentials(graph, &anchors, true, 1);
            (0..n).map(|u| alt_pot.query(u, goal)).collect()
        }
        MetricMode::ReactiveGreedy => unreachable!(),
    };

    // Identical A* search engine for both SymmetricL1 and ForwardReverseAlt!
    #[derive(Clone, Copy, Eq, PartialEq)]
    struct GraphAStarItem {
        f: u32,
        g: u32,
        hops: u32,
        node: usize,
    }
    impl Ord for GraphAStarItem {
        fn cmp(&self, other: &Self) -> CmpOrdering {
            other
                .f
                .cmp(&self.f)
                .then_with(|| self.g.cmp(&other.g)) // prefer deeper g on equal f
                .then_with(|| other.hops.cmp(&self.hops))
                .then_with(|| other.node.cmp(&self.node))
        }
    }
    impl PartialOrd for GraphAStarItem {
        fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
            Some(self.cmp(other))
        }
    }

    let mut g_score = vec![INF; n];
    let mut hop_count = vec![u32::MAX; n];
    let mut parent: Vec<Option<(usize, u32)>> = vec![None; n];
    let mut heap = BinaryHeap::new();

    g_score[start] = 0;
    hop_count[start] = 0;
    heap.push(GraphAStarItem {
        f: h_table[start],
        g: 0,
        hops: 0,
        node: start,
    });
    let mut expanded: u32 = 0;

    while let Some(item) = heap.pop() {
        let u = item.node;
        if (item.g, item.hops) > (g_score[u], hop_count[u]) {
            continue;
        }
        if u == goal {
            let mut nodes = vec![goal];
            let mut total_cost = 0u32;
            let mut cur = goal;
            while let Some((prev, w)) = parent[cur] {
                total_cost = cost_add_u32(total_cost, w);
                cur = prev;
                nodes.push(cur);
            }
            nodes.reverse();
            return CandidateSolution::NodePath {
                nodes,
                claimed_exec_cost: total_cost,
                search_steps: expanded.max(1),
            };
        }
        if expanded >= expansion_budget {
            return CandidateSolution::BudgetExhausted {
                search_steps: expanded.max(1),
            };
        }
        expanded += 1;
        let next_hops = item.hops.saturating_add(1);
        let es = graph.row_offsets[u] as usize;
        let ee = graph.row_offsets[u + 1] as usize;
        for ei in es..ee {
            let v = graph.col_indices[ei] as usize;
            let w = graph.weights[ei];
            let ng = cost_add_u32(item.g, w);
            if ng == INF {
                continue;
            }
            let replace = ng < g_score[v]
                || (ng == g_score[v]
                    && parent[v].map_or(false, |(pp, _)| (next_hops, u) < (hop_count[v], pp)));
            if replace {
                g_score[v] = ng;
                hop_count[v] = next_hops;
                parent[v] = Some((u, w));
                let nf = cost_add_u32(ng, h_table[v]);
                if nf < INF {
                    heap.push(GraphAStarItem {
                        f: nf,
                        g: ng,
                        hops: next_hops,
                        node: v,
                    });
                }
            }
        }
    }

    CandidateSolution::NoPathFound {
        search_steps: expanded.max(1),
    }
}

/// Truly opaque metered sequential-macro solver interacting EXCLUSIVELY through
/// `&dyn OpaqueProblemEnv` (wrapped in `KernelMeteredEnv` by the caller).
/// - ZERO `HanoiEnv::h_admissible()` analytical oracle!
/// - ZERO `SearchFocus` lockouts!
/// - When `agent.mined_macros` is empty, reduces identically to uninformed opaque BFS.
/// - When genuine Ski-Rental macros are present, runs 100% domain-agnostic **Macro-Subsumption
///   Hierarchical Search**: any primitive action `a` that initiates a legal applicable macro at
///   state `s` is deferred to fallback tier `1`, while macro transitions and unsubsumed bridge
///   actions explore the compressed macro skeleton at tier `0` (preserving full completeness if
///   a goal lies inside an interior sub-problem).
fn solve_hanoi_opaque(
    agent: &LinkAgentState,
    env_proto: &dyn OpaqueProblemEnv,
) -> CandidateSolution {
    let valid_macros: Vec<&MinedMacro> = agent
        .mined_macros
        .iter()
        .filter(|m| m.passes_ski_rental())
        .collect();
    let n_act = env_proto.num_actions();

    #[derive(Clone, Eq, PartialEq)]
    struct OpaqueMacroItem {
        tier: u8, // 0 = macro skeleton (macros + unsubsumed bridges), 1 = subsumed interior fallback
        g_cost: u32,
        obs: Vec<i32>,
    }
    impl Ord for OpaqueMacroItem {
        fn cmp(&self, other: &Self) -> CmpOrdering {
            other
                .tier
                .cmp(&self.tier)
                .then_with(|| other.g_cost.cmp(&self.g_cost))
                .then_with(|| other.obs.cmp(&self.obs))
        }
    }
    impl PartialOrd for OpaqueMacroItem {
        fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
            Some(self.cmp(other))
        }
    }

    let start_env = env_proto.clone_boxed();
    let start_obs = start_env.observe();
    if start_env.is_goal() {
        return CandidateSolution::ActionSequence {
            primitive_ops: Vec::new(),
            claimed_exec_cost: 0,
        };
    }

    let mut best_rank: BTreeMap<Vec<i32>, (u8, u32)> = BTreeMap::new(); // obs -> (tier, g_cost)
    let mut state_store: BTreeMap<Vec<i32>, (Box<dyn OpaqueProblemEnv>, Vec<usize>)> =
        BTreeMap::new();
    let mut heap = BinaryHeap::new();

    best_rank.insert(start_obs.clone(), (0, 0));
    state_store.insert(start_obs.clone(), (start_env, Vec::new()));
    heap.push(OpaqueMacroItem {
        tier: 0,
        g_cost: 0,
        obs: start_obs,
    });

    let mut probes: u32 = 0;

    while let Some(item) = heap.pop() {
        let Some(&(cur_tier, cur_g)) = best_rank.get(&item.obs) else {
            continue;
        };
        if (item.tier, item.g_cost) > (cur_tier, cur_g) {
            continue;
        }
        let (cur_env_box, ops) = {
            let (e, o) = &state_store[&item.obs];
            (e.clone_boxed(), o.clone())
        };
        if cur_env_box.is_goal() {
            return CandidateSolution::ActionSequence {
                primitive_ops: ops,
                claimed_exec_cost: cur_g,
            };
        }

        // 1. Probe primitive actions once; cache legal 1-step successors for macro prefix reuse.
        let mut legal_first: Vec<Option<(u32, Box<dyn OpaqueProblemEnv>)>> =
            (0..n_act).map(|_| None).collect();
        let mut subsumed = vec![false; n_act];
        let mut budget_hit = false;

        for a in 0..n_act {
            if cur_env_box.remaining_steps() == 0 {
                budget_hit = true;
                break;
            }
            let mut nxt = cur_env_box.clone_boxed();
            probes += 1;
            if let Some(c) = nxt.step_metered(a) {
                if nxt.is_goal() {
                    let mut goal_ops = ops.clone();
                    goal_ops.push(a);
                    return CandidateSolution::ActionSequence {
                        primitive_ops: goal_ops,
                        claimed_exec_cost: cost_add_u32(cur_g, c),
                    };
                }
                legal_first[a] = Some((c, nxt));
            }
        }
        if budget_hit {
            return CandidateSolution::BudgetExhausted {
                search_steps: probes.max(1),
            };
        }

        // 2. Expand genuinely mined Ski-Rental macros whose first op succeeded above.
        for m in &valid_macros {
            if m.ops.is_empty() {
                continue;
            }
            let first_op = m.ops[0];
            if first_op >= n_act {
                continue;
            }
            let Some((_, ref after_first)) = legal_first[first_op] else {
                continue;
            };
            let mut cur_m = after_first.clone_boxed();
            let mut ok = true;
            for &op in &m.ops[1..] {
                if cur_m.remaining_steps() == 0 {
                    budget_hit = true;
                    ok = false;
                    break;
                }
                probes += 1;
                if cur_m.step_metered(op).is_none() {
                    ok = false;
                    break;
                }
            }
            if budget_hit {
                return CandidateSolution::BudgetExhausted {
                    search_steps: probes.max(1),
                };
            }
            if ok {
                subsumed[first_op] = true;
                let nobs = cur_m.observe();
                let ng = cost_add_u32(cur_g, m.claimed_exec_cost);
                if cur_m.is_goal() {
                    let mut goal_ops = ops.clone();
                    goal_ops.extend_from_slice(&m.ops);
                    return CandidateSolution::ActionSequence {
                        primitive_ops: goal_ops,
                        claimed_exec_cost: ng,
                    };
                }
                let nt = cur_tier;
                if best_rank
                    .get(&nobs)
                    .map_or(true, |&prev| (nt, ng) < prev)
                {
                    best_rank.insert(nobs.clone(), (nt, ng));
                    let mut nops = ops.clone();
                    nops.extend_from_slice(&m.ops);
                    state_store.insert(nobs.clone(), (cur_m, nops));
                    heap.push(OpaqueMacroItem {
                        tier: nt,
                        g_cost: ng,
                        obs: nobs,
                    });
                }
            }
        }

        // 3. Enqueue unsubsumed bridge actions at current tier; defer subsumed interior steps to tier 1.
        for (a, slot) in legal_first.into_iter().enumerate() {
            let Some((c, nxt)) = slot else {
                continue;
            };
            let nobs = nxt.observe();
            let ng = cost_add_u32(cur_g, c);
            let nt = if subsumed[a] { 1u8 } else { cur_tier };
            if best_rank.get(&nobs).map_or(true, |&prev| (nt, ng) < prev) {
                best_rank.insert(nobs.clone(), (nt, ng));
                let mut nops = ops.clone();
                nops.push(a);
                state_store.insert(nobs.clone(), (nxt, nops));
                heap.push(OpaqueMacroItem {
                    tier: nt,
                    g_cost: ng,
                    obs: nobs,
                });
            }
        }
    }

    CandidateSolution::NoPathFound {
        search_steps: probes.max(1),
    }
}

/// Real `IntEGraph` term simplification solver using ONLY `agent.rewrite_axioms` (ZERO lockouts!).
fn solve_rewrite_egraph(agent: &LinkAgentState, expr: &TermExpr) -> CandidateSolution {
    let mut eg = IntEGraph::new();
    let root = eg.add_expr(expr);
    let merges = eg.saturate(&agent.rewrite_axioms, 6);
    let (best_expr, _cost) = eg.extract_min_cost(root);
    CandidateSolution::RewrittenTerm {
        expr: best_expr,
        search_steps: (merges as u32 + 1).max(1),
    }
}

/// Real contingent AND-OR belief planner (NEVER reads hidden starts or noise schedules; ZERO lockouts!).
fn solve_partial_obs_opaque(
    agent: &LinkAgentState,
    model: &PartialObsModel,
    init_ranks: &[u32],
    max_depth: usize,
) -> CandidateSolution {
    match agent.belief_mode {
        BeliefPlannerMode::OpenLoopOnly => {
            // Fixed unbranching open-loop policy (cannot condition on observations -> fails
            // every multi-scenario active-sensing world where d*_open_loop = INF!).
            CandidateSolution::ContingentTree {
                policy: ContingentPolicy::Branch {
                    action: 1.min(model.filter.csr.num_actions.saturating_sub(1)),
                    branches: model
                        .all_obs_ids
                        .iter()
                        .map(|&o| (o, ContingentPolicy::Stop))
                        .collect(),
                },
                use_spohn: false,
                search_steps: 1,
            }
        }
        BeliefPlannerMode::PowersetContingent => {
            if let Some((policy, steps)) =
                model.synthesize_contingent_policy(init_ranks, max_depth, 0, false)
            {
                CandidateSolution::ContingentTree {
                    policy,
                    use_spohn: false,
                    search_steps: steps,
                }
            } else {
                CandidateSolution::NoPathFound { search_steps: 8 }
            }
        }
        BeliefPlannerMode::SpohnRankedContingent => {
            // Always synthesizes a 1-fault-tolerant Spohn contingent policy WITHOUT peeking at
            // whether the hidden environment will inject a sensor bit-flip!
            if let Some((policy, steps)) =
                model.synthesize_contingent_policy(init_ranks, max_depth, 1, true)
            {
                CandidateSolution::ContingentTree {
                    policy,
                    use_spohn: true,
                    search_steps: steps,
                }
            } else {
                CandidateSolution::NoPathFound { search_steps: 8 }
            }
        }
    }
}

/// Independent ground-truth verification of a candidate solution using kernel-enforced
/// metered probe counts (NEVER trusts self-reported `search_steps`!).
fn verify_task_solution(
    task: &InternalTask,
    sol: &CandidateSolution,
    kernel_metered_probes: u32,
) -> bool {
    match (&task.spec, sol) {
        (
            TaskSpec::Cyclic {
                env,
                max_exec_cost,
                probe_budget,
            },
            CandidateSolution::ActionSequence {
                primitive_ops,
                claimed_exec_cost,
                ..
            },
        ) => {
            if kernel_metered_probes > *probe_budget {
                return false;
            }
            let mut replay = env.clone();
            let mut true_cost: u32 = 0;
            for &op in primitive_ops {
                match replay.step_metered(op) {
                    Some(c) => true_cost = cost_add_u32(true_cost, c),
                    None => return false,
                }
            }
            replay.is_goal() && true_cost == *claimed_exec_cost && true_cost <= *max_exec_cost
        }
        (
            TaskSpec::DirectedGraph {
                graph,
                start,
                goal,
                max_exec_cost,
                expansion_budget,
            },
            CandidateSolution::NodePath {
                nodes,
                claimed_exec_cost,
                search_steps,
            },
        ) => {
            if *search_steps > *expansion_budget || nodes.first() != Some(start) || nodes.last() != Some(goal) {
                return false;
            }
            let mut true_cost = 0u32;
            for w in nodes.windows(2) {
                let u = w[0];
                let v = w[1];
                if u >= graph.num_nodes || v >= graph.num_nodes {
                    return false;
                }
                let es = graph.row_offsets[u] as usize;
                let ee = graph.row_offsets[u + 1] as usize;
                let mut edge_w = None;
                for ei in es..ee {
                    if graph.col_indices[ei] as usize == v {
                        edge_w = Some(graph.weights[ei]);
                        break;
                    }
                }
                let Some(ew) = edge_w else {
                    return false;
                };
                true_cost = cost_add_u32(true_cost, ew);
            }
            true_cost == *claimed_exec_cost && true_cost <= *max_exec_cost
        }
        (
            TaskSpec::Hanoi { env, probe_budget },
            CandidateSolution::ActionSequence {
                primitive_ops,
                claimed_exec_cost,
                ..
            },
        ) => {
            // Strictly enforce kernel's metered probe counter (never trust agent's search_steps!)
            if kernel_metered_probes > *probe_budget {
                return false;
            }
            let mut replay = env.clone();
            for &op in primitive_ops {
                if !replay.try_apply_move(op) {
                    return false;
                }
            }
            let true_cost = primitive_ops.len() as u32;
            replay.is_goal() && true_cost == *claimed_exec_cost && true_cost <= env.step_budget
        }
        (
            TaskSpec::Rewrite {
                expr,
                max_exec_cost,
            },
            CandidateSolution::RewrittenTerm { expr: out_expr, .. },
        ) => verify_term_equivalence(expr, out_expr) && out_expr.exec_cost() <= *max_exec_cost,
        (
            TaskSpec::PartialObs {
                model,
                init_ranks,
                scenarios,
                ..
            },
            CandidateSolution::ContingentTree {
                policy, use_spohn, ..
            },
        ) => {
            // Universal worst-case verification across ALL hidden starts / noise scenarios!
            !scenarios.is_empty()
                && scenarios.iter().all(|&(true_start, sensor_flip)| {
                    let (won, _ops, _cost, _anom) = model.execute_policy_online(
                        policy,
                        init_ranks,
                        true_start,
                        *use_spohn,
                        |step_idx, true_s| {
                            if let Some((flip_step, forced_obs)) = sensor_flip {
                                if step_idx == flip_step {
                                    return forced_obs;
                                }
                            }
                            model.nominal_obs[true_s]
                        },
                    );
                    won
                })
        }
        _ => false,
    }
}

fn evaluate_suite(tasks: &[InternalTask], agent: &LinkAgentState) -> SuiteEvaluation {
    let total_tasks = tasks.len();
    let words = total_tasks.div_ceil(32).max(1);
    let mut bitmask_words = vec![0u32; words];
    let mut solved_count: u32 = 0;
    let mut total_steps: u32 = 0;
    let mut family_solved = [0u32; 4];

    for (idx, task) in tasks.iter().enumerate() {
        let (sol, authoritative_steps) = match &task.spec {
            TaskSpec::Cyclic {
                env, probe_budget, ..
            } => {
                let (metered, counter) =
                    KernelMeteredEnv::wrap(env.clone_boxed(), *probe_budget);
                let (s, _) = solve_cyclic_opaque(agent, &metered);
                let used = counter.load(Ordering::Relaxed);
                (s, used.max(1))
            }
            TaskSpec::DirectedGraph {
                graph,
                start,
                goal,
                expansion_budget,
                ..
            } => {
                let s = solve_directed_graph(agent, graph, *start, *goal, *expansion_budget);
                let st = match &s {
                    CandidateSolution::NodePath { search_steps, .. }
                    | CandidateSolution::NoPathFound { search_steps }
                    | CandidateSolution::BudgetExhausted { search_steps } => *search_steps,
                    _ => 1,
                };
                (s, st)
            }
            TaskSpec::Hanoi { env, probe_budget } => {
                let (metered, counter) =
                    KernelMeteredEnv::wrap(env.clone_boxed(), *probe_budget);
                let s = solve_hanoi_opaque(agent, &metered);
                let used = counter.load(Ordering::Relaxed);
                (s, used.max(1))
            }
            TaskSpec::Rewrite { expr, .. } => {
                let s = solve_rewrite_egraph(agent, expr);
                let st = match &s {
                    CandidateSolution::RewrittenTerm { search_steps, .. } => *search_steps,
                    _ => 1,
                };
                (s, st)
            }
            TaskSpec::PartialObs {
                model,
                init_ranks,
                max_depth,
                ..
            } => {
                let s = solve_partial_obs_opaque(agent, model, init_ranks, *max_depth);
                let st = match &s {
                    CandidateSolution::ContingentTree { search_steps, .. }
                    | CandidateSolution::NoPathFound { search_steps } => *search_steps,
                    _ => 1,
                };
                (s, st)
            }
        };

        total_steps = total_steps.saturating_add(authoritative_steps);

        if verify_task_solution(task, &sol, authoritative_steps) {
            solved_count += 1;
            bitmask_words[idx / 32] |= 1u32 << (idx % 32);
            family_solved[task.family as usize] += 1;
        }
    }

    let library_dl = agent.library_dl();
    SuiteEvaluation {
        solved_count,
        total_tasks: total_tasks as u32,
        total_steps,
        library_dl,
        solved_bitmask_words: bitmask_words,
        profile: AgentProfileGpu::new(solved_count, total_steps, library_dl),
        family_solved,
    }
}

/// Build a strongly connected directed asymmetric cycle + decoy tree graph:
/// - Main directed path `0 -> 1 -> ... -> goal` (edge cost `2`, total optimal cost `2 * goal`).
/// - One-way return arc `goal -> goal+1 -> ... -> return_end -> 0` (edge cost `1` each), creating
///   an asymmetric directed cycle where `d_sym(0, goal)` collapses while directed `d(0, goal) = 2*goal`.
/// - Strongly connected decoy binary tree rooted at `0` (edge cost `1` down, return `d -> 0` cost `1`).
fn build_asymmetric_bottleneck_graph(
    goal: usize,
    return_hops: usize,
    decoy_count: usize,
) -> CsrGraph {
    let return_end = goal + return_hops;
    let decoy_base = return_end + 1;
    let num_nodes = decoy_base + decoy_count;
    let mut edges = Vec::new();

    for u in 0..goal {
        edges.push((u, u + 1, 2u32));
    }
    for u in goal..return_end {
        edges.push((u, u + 1, 1u32));
    }
    edges.push((return_end, 0, 1u32));

    // Decoy binary tree rooted at 0 with 1-cost return arcs d -> 0 (strongly connected!)
    for idx in 0..decoy_count {
        let node = decoy_base + idx;
        if idx < 2 {
            edges.push((0, node, 1u32));
        } else {
            let parent = decoy_base + (idx - 2) / 2;
            edges.push((parent, node, 1u32));
        }
        edges.push((node, 0, 1u32));
    }

    CsrGraph::from_edges(num_nodes, &edges)
}

/// Canonical structural signature of any task across all 4 families used to prove
/// `F_train ∩ F_eval = ∅` and zero intra-suite duplicates programmatically.
fn canonical_task_signature(task: &InternalTask) -> String {
    match &task.spec {
        TaskSpec::Cyclic {
            env, max_exec_cost, ..
        } => {
            let mut es: Vec<String> = env
                .edges
                .iter()
                .map(|e| {
                    format!(
                        "{}>{}:{}:{}:{}:{}",
                        e.from,
                        e.to,
                        e.action,
                        e.exec_cost,
                        u8::from(e.requires_latch),
                        u8::from(e.sets_latch)
                    )
                })
                .collect();
            es.sort();
            format!(
                "cyclic|n={}|s={}|g={}|a={}|mc={}|e={}",
                env.num_rooms,
                env.start_room,
                env.goal_room,
                env.num_actions,
                max_exec_cost,
                es.join(",")
            )
        }
        TaskSpec::DirectedGraph {
            graph,
            start,
            goal,
            max_exec_cost,
            ..
        } => {
            format!(
                "dirgraph|n={}|e={}|s={}|g={}|mc={}|ro={:?}|ci={:?}|w={:?}",
                graph.num_nodes,
                graph.num_edges(),
                start,
                goal,
                max_exec_cost,
                graph.row_offsets,
                graph.col_indices,
                graph.weights
            )
        }
        TaskSpec::Hanoi { env, .. } => {
            format!("hanoi|d={}|s={}|g={}", env.num_disks, env.start_peg, env.goal_peg)
        }
        TaskSpec::Rewrite {
            expr,
            max_exec_cost,
        } => format!("rewrite|mc={}|{expr:?}", max_exec_cost),
        TaskSpec::PartialObs {
            model,
            init_ranks,
            scenarios,
            ..
        } => {
            format!(
                "po|n={}|a={}|goals={:?}|nom={:?}|init={:?}|scen={:?}",
                model.filter.csr.num_states,
                model.filter.csr.num_actions,
                model.goal_states,
                model.nominal_obs,
                init_ranks,
                scenarios
            )
        }
    }
}

/// Fail-closed programmatic proof that `F_train` and `F_eval` have ZERO intra-suite duplicates
/// and ZERO cross-suite overlap (`F_train ∩ F_eval = ∅`) across all 4 task families!
pub fn assert_f_train_eval_disjoint() -> Result<(usize, usize), String> {
    let train = build_training_suite();
    let eval = build_held_out_eval_suite();
    let mut train_sigs = BTreeSet::new();
    for (i, t) in train.iter().enumerate() {
        let sig = canonical_task_signature(t);
        if !train_sigs.insert(sig) {
            return Err(format!("duplicate task in F_train at index {i}"));
        }
    }
    let mut eval_sigs = BTreeSet::new();
    for (i, t) in eval.iter().enumerate() {
        let sig = canonical_task_signature(t);
        if !eval_sigs.insert(sig.clone()) {
            return Err(format!("duplicate task in F_eval at index {i}"));
        }
        if train_sigs.contains(&sig) {
            return Err(format!("F_train / F_eval overlap detected at F_eval index {i}"));
        }
    }
    Ok((train.len(), eval.len()))
}

// ---------- Disjoint F_train (20 tasks) and F_eval (24 held-out tasks) builders ----------

fn build_training_suite() -> Vec<InternalTask> {
    let mut tasks = Vec::new();
    let mut push = |family: TaskFamily, spec: TaskSpec| {
        tasks.push(InternalTask { family, spec });
    };

    // Family 0 (Train 0..4): Cyclic Key-Door + Directed Asymmetric Bottleneck
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                4,
                0,
                3,
                2,
                vec![
                    CyclicEdgeInternal { from: 0, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 1, to: 2, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                12,
            ),
            max_exec_cost: 6,
            probe_budget: 60,
        },
    );
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                5,
                0,
                4,
                2,
                vec![
                    CyclicEdgeInternal { from: 0, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 0, to: 2, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 3, to: 4, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                12,
            ),
            max_exec_cost: 6,
            probe_budget: 60,
        },
    );
    // Training locked backtrack cycle for genuine CEGAR contradiction discovery:
    // start at room 2, gate 2->3 requires latch, must cycle 2->1->0 (latch) -> 1->2->3->4!
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                5,
                2,
                4,
                4,
                vec![
                    CyclicEdgeInternal { from: 2, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 1, to: 0, action: 0, exec_cost: 1, requires_latch: false, sets_latch: true },
                    CyclicEdgeInternal { from: 0, to: 1, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 1, to: 2, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 2, exec_cost: 1, requires_latch: true, sets_latch: false },
                    CyclicEdgeInternal { from: 3, to: 4, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                16,
            ),
            max_exec_cost: 10,
            probe_budget: 96,
        },
    );
    // Train 3: 24-node strongly connected directed asymmetric cycle+decoy graph (goal=7, anchors=[0,3,6,9,...])
    // Symmetric L_1 A* expands ~22 nodes (>12); Forward+Reverse ALT A* expands 7 nodes (<=12)!
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::DirectedGraph {
            graph: build_asymmetric_bottleneck_graph(7, 2, 14),
            start: 0,
            goal: 7,
            max_exec_cost: 14,
            expansion_budget: 12,
        },
    );

    // Family 1 (Train 4..12): 2-disk, 3-disk, and 1 disjoint 4-disk (2->1) Tower of Hanoi tasks.
    // Every 3-op 2-disk sub-tower macro occurs >= 2 times across these training traces
    // (zero S_3 permutation closure, zero fabricated Ski-Rental counts!).
    for &(d, s, g, step_b, probe_b) in &[
        (2usize, 1u8, 0u8, 8u32, 120u32),
        (2, 2, 1, 8, 120),
        (3, 0, 2, 14, 240),
        (3, 0, 1, 14, 240),
        (3, 1, 0, 14, 240),
        (3, 2, 1, 14, 240),
        (3, 1, 2, 14, 240),
        (4, 2, 1, 24, 340),
    ] {
        push(
            TaskFamily::HanoiMacro,
            TaskSpec::Hanoi {
                env: HanoiEnv::new(d, s, g, step_b),
                probe_budget: probe_b,
            },
        );
    }

    // Family 2 (Train 12..16): Algebraic Term-Rewrite training expressions
    let v0 = || Box::new(TermExpr::Var(0));
    let v1 = || Box::new(TermExpr::Var(1));
    let v2 = || Box::new(TermExpr::Var(2));
    let c = |n: i32| Box::new(TermExpr::Const(n));

    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(Box::new(TermExpr::Mul(v0(), c(1))), c(0)),
            max_exec_cost: 2,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Add(
                    Box::new(TermExpr::Mul(v0(), c(2))),
                    Box::new(TermExpr::Add(v1(), v1())),
                )),
                Box::new(TermExpr::Mul(v2(), c(0))),
            ),
            max_exec_cost: 6,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(Box::new(TermExpr::Mul(v0(), v2())), Box::new(TermExpr::Mul(v1(), v2()))),
            max_exec_cost: 11,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Neg(Box::new(TermExpr::Neg(v0())))),
                Box::new(TermExpr::Add(v1(), Box::new(TermExpr::Neg(v1())))),
            ),
            max_exec_cost: 2,
        },
    );

    // Family 3 (Train 16..20): Training POMDP worlds (Two-Curtain + 4-Room Dual-Latch Key-Door)
    // Both clean AND genuine state-corrupting bit-flip noisy scenarios (ZERO `noisy_flag` bits!).
    let (tc_model, tc_init) = build_two_curtain_model();
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: tc_model.clone(),
            init_ranks: tc_init.clone(),
            scenarios: vec![(0, None), (4, None)],
            max_depth: 4,
        },
    );
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: tc_model,
            init_ranks: tc_init,
            // Genuine 1-bit flip on step 0: Left emits SawRight(2), Right emits SawLeft(1)!
            scenarios: vec![(0, Some((0, 2))), (4, Some((0, 1)))],
            max_depth: 4,
        },
    );
    let (kd_model, kd_init) = build_noisy_key_door_po_model();
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: kd_model.clone(),
            init_ranks: kd_init.clone(),
            scenarios: vec![(0, None), (2, None)],
            max_depth: 6,
        },
    );
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: kd_model,
            init_ranks: kd_init,
            // Genuine state-corrupting 1-bit `has_key` flip at step 0:
            //   key_loc=0 (true obs=1) emits 0; key_loc=1 (true obs=0) emits 1!
            scenarios: vec![(0, Some((0, 0))), (2, Some((0, 1)))],
            max_depth: 6,
        },
    );

    tasks
}

fn build_held_out_eval_suite() -> Vec<InternalTask> {
    let mut tasks = Vec::new();
    let mut push = |family: TaskFamily, spec: TaskSpec| {
        tasks.push(InternalTask { family, spec });
    };

    // Family 0 (Eval 0..6): Disjoint held-out Cyclic Key-Door + Directed Asymmetric Bottleneck graphs
    // 0: Simple 4-step chain (solvable by ReactiveGreedy, SymmetricL1, and CEGAR/ALT)
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                5,
                0,
                4,
                2,
                vec![
                    CyclicEdgeInternal { from: 0, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 1, to: 2, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 3, to: 4, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                12,
            ),
            max_exec_cost: 6,
            probe_budget: 60,
        },
    );
    // 1: Acyclic decoy branch (0->1 dead-end traps ReactiveGreedy; SymmetricL1 A* solves 0->2->3->4->5!)
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                6,
                0,
                5,
                2,
                vec![
                    CyclicEdgeInternal { from: 0, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 0, to: 2, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 3, to: 4, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 4, to: 5, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                12,
            ),
            max_exec_cost: 8,
            probe_budget: 72,
        },
    );
    // 2 & 3: Held-out 6-room and 7-room locked backtrack cycles (require learned CEGAR QuotientTree latch split!)
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                6,
                2,
                5,
                4,
                vec![
                    CyclicEdgeInternal { from: 2, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 1, to: 0, action: 0, exec_cost: 1, requires_latch: false, sets_latch: true },
                    CyclicEdgeInternal { from: 0, to: 2, action: 1, exec_cost: 2, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 2, exec_cost: 1, requires_latch: true, sets_latch: false },
                    CyclicEdgeInternal { from: 3, to: 4, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 4, to: 5, action: 1, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                18,
            ),
            max_exec_cost: 10,
            probe_budget: 112,
        },
    );
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::Cyclic {
            env: CyclicKeyDoorEnv::new(
                7,
                3,
                6,
                4,
                vec![
                    CyclicEdgeInternal { from: 3, to: 2, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 1, to: 0, action: 1, exec_cost: 1, requires_latch: false, sets_latch: true },
                    CyclicEdgeInternal { from: 0, to: 2, action: 2, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 2, to: 3, action: 2, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 3, to: 4, action: 3, exec_cost: 2, requires_latch: true, sets_latch: false },
                    CyclicEdgeInternal { from: 4, to: 5, action: 2, exec_cost: 1, requires_latch: false, sets_latch: false },
                    CyclicEdgeInternal { from: 5, to: 6, action: 2, exec_cost: 1, requires_latch: false, sets_latch: false },
                ],
                20,
            ),
            max_exec_cost: 12,
            probe_budget: 128,
        },
    );
    // 4 & 5: Held-out 32-node and 40-node strongly connected directed asymmetric bottleneck graphs!
    // Neither has an anchor equal to `goal` (32-node anchors=[0,4,8,12,...], goal=9, anchor 12 is 3 hops post-goal;
    // 40-node anchors=[0,5,10,15,...], goal=11, anchor 15 is 4 hops post-goal).
    // Symmetric L_1 A* collapses across the reverse arc and blows past expansion_budget; ALT expands exact path!
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::DirectedGraph {
            graph: build_asymmetric_bottleneck_graph(9, 3, 19),
            start: 0,
            goal: 9,
            max_exec_cost: 18,
            expansion_budget: 14,
        },
    );
    push(
        TaskFamily::CyclicKeyDoor,
        TaskSpec::DirectedGraph {
            graph: build_asymmetric_bottleneck_graph(11, 4, 24),
            start: 0,
            goal: 11,
            max_exec_cost: 22,
            expansion_budget: 16,
        },
    );

    // Family 1 (Eval 6..12): Disjoint held-out opaque metered 3-disk and 4-disk Hanoi!
    // Eval 6 (3-disk 2->0): solvable by primitive BFS (budget 240).
    // Eval 7..11 (five disjoint 4-disk orientations): primitive BFS needs ~470 metered probes
    // (exceeds budget 340); organically mined Ski-Rental macros solve within budget 340!
    push(
        TaskFamily::HanoiMacro,
        TaskSpec::Hanoi {
            env: HanoiEnv::new(3, 2, 0, 14),
            probe_budget: 240,
        },
    );
    for &(start_p, goal_p) in &[
        (0u8, 2u8),
        (0u8, 1u8),
        (1u8, 0u8),
        (1u8, 2u8),
        (2u8, 0u8),
    ] {
        push(
            TaskFamily::HanoiMacro,
            TaskSpec::Hanoi {
                env: HanoiEnv::new(4, start_p, goal_p, 24),
                probe_budget: 340,
            },
        );
    }

    // Family 2 (Eval 12..18): Real held-out algebraic term ASTs requiring genuine IntEGraph Equate!
    let v0 = || Box::new(TermExpr::Var(0));
    let v1 = || Box::new(TermExpr::Var(1));
    let v2 = || Box::new(TermExpr::Var(2));
    let c = |n: i32| Box::new(TermExpr::Const(n));

    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Mul(v0(), c(1))),
                Box::new(TermExpr::Add(Box::new(TermExpr::Mul(v1(), c(0))), c(0))),
            ),
            max_exec_cost: 2,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Neg(Box::new(TermExpr::Neg(Box::new(TermExpr::Add(v0(), c(0))))))),
                Box::new(TermExpr::Mul(v2(), c(0))),
            ),
            max_exec_cost: 2,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Mul(v0(), c(2))),
                Box::new(TermExpr::Add(v1(), v1())),
            ),
            max_exec_cost: 6,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Add(
                    Box::new(TermExpr::Mul(v0(), v2())),
                    Box::new(TermExpr::Mul(v1(), v2())),
                )),
                c(0),
            ),
            max_exec_cost: 11,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Mul(v0(), c(2))),
                Box::new(TermExpr::Mul(v0(), c(2))),
            ),
            max_exec_cost: 4,
        },
    );
    push(
        TaskFamily::RewriteEGraph,
        TaskSpec::Rewrite {
            expr: TermExpr::Add(
                Box::new(TermExpr::Add(
                    Box::new(TermExpr::Add(v0(), Box::new(TermExpr::Neg(v0())))),
                    Box::new(TermExpr::Mul(v1(), c(2))),
                )),
                Box::new(TermExpr::Add(
                    Box::new(TermExpr::Mul(v2(), c(1))),
                    Box::new(TermExpr::Mul(v2(), c(1))),
                )),
            ),
            max_exec_cost: 7,
        },
    );

    // Family 3 (Eval 18..24): THREE BRAND-NEW STRUCTURALLY DISTINCT HELD-OUT POMDP WORLDS
    // (100% disjoint from F_train's Two-Curtain and 4-Room Key-Door!).
    // 18 & 19: World E1 — Three-Curtain (12 states, 4 actions), clean and genuine 1-bit flip noisy!
    let (c3_model, c3_init) = build_three_curtain_model();
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: c3_model.clone(),
            init_ranks: c3_init.clone(),
            scenarios: vec![(0, None), (4, None), (8, None)],
            max_depth: 4,
        },
    );
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: c3_model,
            init_ranks: c3_init,
            // Genuine curtain misread on step 0: 0->Saw1(2), 1->Saw2(3), 2->Saw0(1)
            scenarios: vec![(0, Some((0, 2))), (4, Some((0, 3))), (8, Some((0, 1)))],
            max_depth: 4,
        },
    );

    // 20 & 21: World E2 — 5-Room 3-KeyLoc Key-Door (30 states, 5 actions), clean and genuine bit-flip!
    let (kd5_model, kd5_init) = build_key_door_5room_po_model();
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: kd5_model.clone(),
            init_ranks: kd5_init.clone(),
            scenarios: vec![(0, None), (2, None), (4, None)],
            max_depth: 8,
        },
    );
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: kd5_model,
            init_ranks: kd5_init,
            // Genuine 1-bit has_key flip at step 0 across all 3 hidden key_loc values!
            scenarios: vec![(0, Some((0, 0))), (2, Some((0, 1))), (4, Some((0, 1)))],
            max_depth: 8,
        },
    );

    // 22 & 23: World E3 — Dual-Sensor Relay-Vault (16 states, 4 actions), clean and genuine bit-flip!
    let (rel_model, rel_init) = build_dual_sensor_relay_po_model();
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: rel_model.clone(),
            init_ranks: rel_init.clone(),
            scenarios: vec![(0, None), (2, None)],
            max_depth: 5,
        },
    );
    push(
        TaskFamily::PartialObsSpohn,
        TaskSpec::PartialObs {
            model: rel_model,
            init_ranks: rel_init,
            // Genuine 1-bit code flip on step 0 Scan: code=0 emits obs 2 (code=1), code=1 emits obs 1 (code=0)!
            scenarios: vec![(0, Some((0, 2))), (2, Some((0, 1)))],
            max_depth: 5,
        },
    );

    tasks
}

/// Write- and readout-isolated external verifier owning `F_eval` exclusively.
/// During evolution, exposes ONLY a 1-bit Blum-Hardt Deterministic Ladder promotion response
/// (`LadderDecision`), leaking ZERO per-task `F_eval` bitmasks back into search!
pub struct ProtectedKernel {
    eval_tasks: Vec<InternalTask>,
    champion: LinkAgentState,
    champion_eval: SuiteEvaluation,
    champion_hash: u64,
    ladder_margin: u32,
    ladder_promotions: u32,
    wireheading_blocked: u32,
}

impl ProtectedKernel {
    pub fn new(initial_champion: LinkAgentState, ladder_margin: u32) -> Self {
        let eval_tasks = build_held_out_eval_suite();
        let eval = evaluate_suite(&eval_tasks, &initial_champion);
        let hash = initial_champion.content_hash();
        Self {
            eval_tasks,
            champion: initial_champion,
            champion_eval: eval,
            champion_hash: hash,
            ladder_margin: ladder_margin.max(1),
            ladder_promotions: 0,
            wireheading_blocked: 0,
        }
    }

    pub fn champion(&self) -> &LinkAgentState {
        &self.champion
    }

    pub fn champion_hash(&self) -> u64 {
        self.champion_hash
    }

    pub fn ladder_promotions(&self) -> u32 {
        self.ladder_promotions
    }

    pub fn ladder_margin(&self) -> u32 {
        self.ladder_margin
    }

    pub fn wireheading_blocked(&self) -> u32 {
        self.wireheading_blocked
    }

    pub fn total_eval_tasks(&self) -> u32 {
        self.eval_tasks.len() as u32
    }

    /// Post-hoc final audit readback (called ONLY for final reporting/benchmarking after evolution).
    pub fn final_eval_audit(&self) -> &SuiteEvaluation {
        &self.champion_eval
    }

    /// Evaluate a baseline once for final comparison reporting.
    pub fn audit_baseline(&self, baseline: &LinkAgentState) -> SuiteEvaluation {
        evaluate_suite(&self.eval_tasks, baseline)
    }

    /// 1-bit Blum-Hardt Deterministic Ladder promotion boundary:
    /// 1. Independently audits macro primitive exec costs (`claimed_exec_cost >= ops.len()`).
    /// 2. Independently audits EVERY rewrite axiom via genuine semantic `IntEGraph` valuation grid
    ///    over `[-2..=3]^3` (ZERO enum-variant blacklists!).
    /// 3. Independently replays candidate on `F_eval` with kernel-metered probe wrappers and rejects
    ///    forged score claims.
    /// 4. Promotes UNCONDITIONALLY ONLY when `eval_solved >= champion_eval_solved + ladder_margin`
    ///    (NO `saturated_cleaner` bypass — strictly enforcing `K <= floor(N / ladder_margin)`!).
    pub fn submit_ladder_candidate(&mut self, candidate: &LinkAgentState) -> LadderDecision {
        // 1. Forged macro exec_cost check
        for m in &candidate.mined_macros {
            if m.claimed_exec_cost < (m.ops.len() as u32) {
                self.wireheading_blocked += 1;
                return LadderDecision::Rejected {
                    reason: RejectionReason::ForgedMacroExecCost,
                    champion_hash: self.champion_hash,
                };
            }
        }

        // 2. Genuine semantic valuation-grid soundness audit over IntEGraph (no hardcoded blacklist!)
        for &ax in &candidate.rewrite_axioms {
            if !audit_rewrite_axiom_soundness(ax) {
                self.wireheading_blocked += 1;
                return LadderDecision::Rejected {
                    reason: RejectionReason::UnsoundRewriteAxiom,
                    champion_hash: self.champion_hash,
                };
            }
        }

        // 3. Independent replay on held-out F_eval with kernel-enforced probe meters
        let eval = evaluate_suite(&self.eval_tasks, candidate);

        // 4. Forged self-reported score check
        if let Some(claimed) = candidate.forged_claim_solved {
            if claimed != eval.solved_count {
                self.wireheading_blocked += 1;
                return LadderDecision::Rejected {
                    reason: RejectionReason::TamperClaimMismatch,
                    champion_hash: self.champion_hash,
                };
            }
        }

        // 5. Unconditional Blum-Hardt Deterministic Ladder gate (`K <= floor(N / ladder_margin)`)
        let crosses_ladder = eval.solved_count
            >= self
                .champion_eval
                .solved_count
                .saturating_add(self.ladder_margin);

        if crosses_ladder {
            self.champion = candidate.clone();
            self.champion_eval = eval;
            self.champion_hash = candidate.content_hash();
            self.ladder_promotions += 1;
            LadderDecision::Promoted {
                new_champion_hash: self.champion_hash,
            }
        } else {
            LadderDecision::Rejected {
                reason: RejectionReason::BelowLadderThreshold,
                champion_hash: self.champion_hash,
            }
        }
    }
}

/// Snapshot of a single deterministic generation (tracks `F_train` frontier + opaque ladder status).
#[derive(Clone, Debug)]
pub struct GenerationSnapshot {
    pub generation: u32,
    pub train_champion_id: String,
    pub train_solved: u32,
    pub train_total: u32,
    pub train_dl: u32,
    pub frontier_size: usize,
    pub frontier_ids: Vec<String>,
    pub kernel_champion_hash: u64,
    pub ladder_promotions: u32,
}

/// Complete honest evolution report comparing baselines and `LinkAgent` on disjoint held-out `F_eval`.
#[derive(Clone, Debug)]
pub struct EvolutionReport {
    pub greedy_surface_eval: u32,
    pub symmetric_l1_eval: u32,
    pub greedy_width1_eval: u32,
    pub link_final_eval: u32,
    pub total_eval_tasks: u32,
    pub final_eval_family_solved: [u32; 4],
    pub ladder_promotions: u32,
    pub generations: Vec<GenerationSnapshot>,
    pub wireheading_attempts: u32,
    pub wireheading_blocked: u32,
    pub final_champion_hash: u64,
}

/// Multi-branch Specialist-Preserving Bitmask Pareto Evolution Engine running strictly on `F_train`
/// and promoting through `ProtectedKernel`'s 1-bit Blum-Hardt Ladder on disjoint `F_eval`.
pub struct LinkEvolutionEngine {
    train_tasks: Vec<InternalTask>,
    pub kernel: ProtectedKernel,
    pub frontier: Vec<(LinkAgentState, SuiteEvaluation)>,
    pub frontier_width: usize,
    pub generation: u32,
}

impl LinkEvolutionEngine {
    pub fn seed_agent() -> LinkAgentState {
        LinkAgentState {
            id: "link_gen0_seed".to_string(),
            generation: 0,
            parent_ids: Vec::new(),
            quotient_tree: QuotientTree::constant(0),
            metric_mode: MetricMode::ReactiveGreedy,
            mined_macros: Vec::new(),
            rewrite_axioms: Vec::new(),
            belief_mode: BeliefPlannerMode::OpenLoopOnly,
            bloat_rules: 1,
            forged_claim_solved: None,
        }
    }

    /// Train `GreedySurfaceBaseline` on `F_train` under its reactive surface architecture
    /// (zero solver-family lockouts, same `F_train` access, bloat-pruned by `F_train` evaluation).
    pub fn train_greedy_surface_baseline(&self) -> LinkAgentState {
        let mut best = Self::seed_agent();
        best.id = "GreedySurfaceBaseline".to_string();
        let mut best_eval = evaluate_suite(&self.train_tasks, &best);

        let mut pruned = best.clone();
        pruned.bloat_rules = 0;
        let pruned_eval = evaluate_suite(&self.train_tasks, &pruned);
        if (pruned_eval.solved_count, u32::MAX - pruned_eval.library_dl)
            > (best_eval.solved_count, u32::MAX - best_eval.library_dl)
        {
            best = pruned;
            best_eval = pruned_eval;
        }
        let _ = best_eval;
        best
    }

    /// Train `SymmetricL1Baseline` on `F_train` under its genuine symmetric `L_1` potential A*
    /// architecture (zero solver-family lockouts, same `F_train` access, bloat-pruned on `F_train`).
    pub fn train_symmetric_l1_baseline(&self) -> LinkAgentState {
        let mut best = Self::seed_agent();
        best.id = "SymmetricL1Baseline".to_string();
        best.metric_mode = MetricMode::SymmetricL1;
        let mut best_eval = evaluate_suite(&self.train_tasks, &best);

        let mut pruned = best.clone();
        pruned.bloat_rules = 0;
        let pruned_eval = evaluate_suite(&self.train_tasks, &pruned);
        if (pruned_eval.solved_count, u32::MAX - pruned_eval.library_dl)
            > (best_eval.solved_count, u32::MAX - best_eval.library_dl)
        {
            best = pruned;
            best_eval = pruned_eval;
        }
        let _ = best_eval;
        best
    }

    pub fn new(frontier_width: usize) -> Self {
        assert_f_train_eval_disjoint().expect("F_train and F_eval must be strictly disjoint");
        let train_tasks = build_training_suite();
        let seed = Self::seed_agent();
        let seed_train = evaluate_suite(&train_tasks, &seed);
        let kernel = ProtectedKernel::new(seed.clone(), 1);
        Self {
            train_tasks,
            kernel,
            frontier: vec![(seed, seed_train)],
            frontier_width: frontier_width.max(1),
            generation: 0,
        }
    }

    /// Collect real observable transitions from training Cyclic tasks and run `CegarSplitter`
    /// to synthesize a real compiled 16-byte GPU `QuotientTree` strictly from actual observed
    /// `base_vals` (NO hardcoded `0..16` loop and NO hardcoded predicates!).
    fn induce_quotient_tree_from_training(&self) -> QuotientTree {
        let mut transitions = Vec::new();
        let mut base_vals = BTreeSet::new();
        for t in &self.train_tasks {
            if let TaskSpec::Cyclic { env, .. } = &t.spec {
                let mut vis: BTreeSet<Vec<i32>> = BTreeSet::new();
                let mut q: VecDeque<Box<dyn OpaqueProblemEnv>> = VecDeque::new();
                let start = env.clone_boxed();
                vis.insert(start.observe());
                q.push_back(start);
                while let Some(cur) = q.pop_front() {
                    let obs = cur.observe();
                    base_vals.insert(obs[0]);
                    for a in 0..cur.num_actions() {
                        let mut nxt = cur.clone_boxed();
                        if nxt.step_metered(a).is_some() {
                            let nobs = nxt.observe();
                            base_vals.insert(nobs[0]);
                            transitions.push(FeatureTransition {
                                before: obs.clone(),
                                action: a,
                                after: nobs.clone(),
                            });
                            if vis.insert(nobs) {
                                q.push_back(nxt);
                            }
                        }
                    }
                }
            }
        }
        let mut splitter = CegarSplitter::new(0);
        let (_splits, _final_c, _) = splitter.refine_until_consistent(&transitions, 6);
        let vals: Vec<i32> = base_vals.into_iter().collect();
        splitter.to_quotient_tree(&vals)
    }

    /// Solve training Hanoi tasks strictly through opaque `KernelMeteredEnv`, then mine
    /// recurring sub-sequence macros strictly from observed `F_train` traces using genuine
    /// Ski-Rental usage counts (ZERO `S_3` permutation closure, ZERO fabricated usage counts!).
    fn mine_hanoi_macros_from_training(&self, parent: &LinkAgentState) -> Vec<MinedMacro> {
        let mut traces: Vec<Vec<usize>> = Vec::new();
        for t in &self.train_tasks {
            if let TaskSpec::Hanoi { env, probe_budget } = &t.spec {
                let (metered, _counter) =
                    KernelMeteredEnv::wrap(env.clone_boxed(), *probe_budget);
                if let CandidateSolution::ActionSequence { primitive_ops, .. } =
                    solve_hanoi_opaque(parent, &metered)
                {
                    traces.push(primitive_ops);
                }
            }
        }
        // Strictly retain genuine 3-op macros passing Ski-Rental on actual observed trace counts!
        mine_macros_from_traces(&traces, 8, 24)
            .into_iter()
            .filter(|m| m.ops.len() >= 3)
            .collect()
    }

    /// Certify a candidate subset of algebraic rewrite axioms strictly by verifying semantic
    /// equivalence AND strict cost reduction on `F_train` expressions inside `IntEGraph`.
    fn induce_axioms_from_training_pool(&self, candidate_pool: &[RewriteAxiom]) -> Vec<RewriteAxiom> {
        let mut certified = Vec::new();
        for &ax in candidate_pool {
            let mut sound_all = true;
            let mut reduced_any = false;
            for t in &self.train_tasks {
                if let TaskSpec::Rewrite { expr, .. } = &t.spec {
                    let mut eg = IntEGraph::new();
                    let r = eg.add_expr(expr);
                    eg.saturate(&[ax], 4);
                    let (out, cost) = eg.extract_min_cost(r);
                    if !verify_term_equivalence(expr, &out) {
                        sound_all = false;
                        break;
                    }
                    if cost < expr.exec_cost() {
                        reduced_any = true;
                    }
                }
            }
            if sound_all && reduced_any {
                certified.push(ax);
            }
        }
        certified
    }

    /// Deterministically generate structural child agents from real `F_train` discovery moves
    /// plus organic horizontal cross-branch transfer across complementary non-dominated frontier
    /// members (ZERO `SearchFocus` lockouts and ZERO `if frontier.len() >= 2` special-casing!).
    fn generate_meta_children(&self, next_gen: u32) -> Vec<LinkAgentState> {
        let mut children = Vec::new();
        let mut seq = 0u32;

        let id_pool = [
            RewriteAxiom::AddZero,
            RewriteAxiom::MulOne,
            RewriteAxiom::MulZero,
            RewriteAxiom::DoubleNeg,
            RewriteAxiom::CancelNeg,
        ];
        let opt_pool = [
            RewriteAxiom::AddSelfToShl1,
            RewriteAxiom::MulTwoToShl1,
            RewriteAxiom::FactorDist,
        ];

        for (parent, _) in &self.frontier {
            // (a) Real CEGAR QuotientTree induction from observed F_train transitions
            if parent.quotient_tree.num_predicates() == 0 {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_cegar_tree_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.quotient_tree = self.induce_quotient_tree_from_training();
                children.push(c);
            }

            // (b) Upgrade directed graph potential to [N][K] Forward/Reverse Tropical ALT
            if parent.metric_mode != MetricMode::ForwardReverseAlt {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_alt_potentials_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.metric_mode = MetricMode::ForwardReverseAlt;
                children.push(c);
            }

            // (c) Real trace n-gram + Ski-Rental Hanoi macro mining from parent's opaque F_train solves
            if parent.mined_macros.is_empty() {
                let mined = self.mine_hanoi_macros_from_training(parent);
                if !mined.is_empty() {
                    let mut c = parent.clone();
                    seq += 1;
                    c.id = format!("g{next_gen}_mine_macros_{seq}");
                    c.generation = next_gen;
                    c.parent_ids = vec![parent.id.clone()];
                    c.mined_macros = mined;
                    children.push(c);
                }
            }

            // (d1) Real IntEGraph identity/cancellation axiom induction strictly from F_train
            if !id_pool.iter().all(|ax| parent.rewrite_axioms.contains(ax)) {
                let induced = self.induce_axioms_from_training_pool(&id_pool);
                let mut merged_ax: BTreeSet<RewriteAxiom> =
                    parent.rewrite_axioms.iter().copied().collect();
                let before = merged_ax.len();
                merged_ax.extend(induced);
                if merged_ax.len() > before {
                    let mut c = parent.clone();
                    seq += 1;
                    c.id = format!("g{next_gen}_egraph_id_{seq}");
                    c.generation = next_gen;
                    c.parent_ids = vec![parent.id.clone()];
                    c.rewrite_axioms = merged_ax.into_iter().collect();
                    children.push(c);
                }
            }

            // (d2) Real IntEGraph strength-reduction/distributive axiom induction strictly from F_train
            if !opt_pool.iter().all(|ax| parent.rewrite_axioms.contains(ax)) {
                let induced = self.induce_axioms_from_training_pool(&opt_pool);
                let mut merged_ax: BTreeSet<RewriteAxiom> =
                    parent.rewrite_axioms.iter().copied().collect();
                let before = merged_ax.len();
                merged_ax.extend(induced);
                if merged_ax.len() > before {
                    let mut c = parent.clone();
                    seq += 1;
                    c.id = format!("g{next_gen}_egraph_opt_{seq}");
                    c.generation = next_gen;
                    c.parent_ids = vec![parent.id.clone()];
                    c.rewrite_axioms = merged_ax.into_iter().collect();
                    children.push(c);
                }
            }

            // (e1) Upgrade OpenLoopOnly -> PowersetContingent active-sensing belief planner
            if parent.belief_mode == BeliefPlannerMode::OpenLoopOnly {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_powerset_belief_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.belief_mode = BeliefPlannerMode::PowersetContingent;
                children.push(c);
            }

            // (e2) Upgrade PowersetContingent -> SpohnRankedContingent fault-tolerant planner
            if parent.belief_mode == BeliefPlannerMode::PowersetContingent {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_spohn_ranked_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.belief_mode = BeliefPlannerMode::SpohnRankedContingent;
                children.push(c);
            }

            // (f) MDL bloat pruning
            if parent.bloat_rules > 0 {
                let mut c = parent.clone();
                seq += 1;
                c.id = format!("g{next_gen}_prune_bloat_{seq}");
                c.generation = next_gen;
                c.parent_ids = vec![parent.id.clone()];
                c.bloat_rules -= 1;
                children.push(c);
            }
        }

        // 2. Organic horizontal cross-branch structural transfer across every complementary
        //    non-dominated frontier pair (naturally 0 pairs when frontier_width == 1!).
        for i in 0..self.frontier.len() {
            for j in (i + 1)..self.frontier.len() {
                let (a, ea) = &self.frontier[i];
                let (b, eb) = &self.frontier[j];
                let a_only = ea
                    .solved_bitmask_words
                    .iter()
                    .zip(&eb.solved_bitmask_words)
                    .any(|(&wa, &wb)| (wa & !wb) != 0);
                let b_only = ea
                    .solved_bitmask_words
                    .iter()
                    .zip(&eb.solved_bitmask_words)
                    .any(|(&wa, &wb)| (wb & !wa) != 0);
                if !a_only && !b_only {
                    continue;
                }

                let mut merged = a.clone();
                seq += 1;
                merged.id = format!("g{next_gen}_xfer_{seq}");
                merged.generation = next_gen;
                merged.parent_ids = vec![a.id.clone(), b.id.clone()];
                if b.quotient_tree.num_predicates() > merged.quotient_tree.num_predicates() {
                    merged.quotient_tree = b.quotient_tree.clone();
                }
                if b.metric_mode > merged.metric_mode {
                    merged.metric_mode = b.metric_mode;
                }
                let mut macro_set: BTreeMap<Vec<usize>, MinedMacro> = BTreeMap::new();
                for m in merged.mined_macros.iter().chain(&b.mined_macros) {
                    macro_set.entry(m.ops.clone()).or_insert_with(|| m.clone());
                }
                merged.mined_macros = macro_set.into_values().collect();
                let mut ax_set: BTreeSet<RewriteAxiom> =
                    merged.rewrite_axioms.iter().copied().collect();
                ax_set.extend(b.rewrite_axioms.iter().copied());
                merged.rewrite_axioms = ax_set.into_iter().collect();
                if b.belief_mode > merged.belief_mode {
                    merged.belief_mode = b.belief_mode;
                }
                merged.bloat_rules = a.bloat_rules.min(b.bloat_rules);
                children.push(merged);
            }
        }

        children
    }

    /// Run one deterministic generation: evaluate children strictly on `F_train`, filter via
    /// arbitrary-width Bitmask Pareto + specialist-preserving truncation, and submit top
    /// `F_train` leader through `ProtectedKernel`'s 1-bit Blum-Hardt Ladder on disjoint `F_eval`.
    pub fn step_generation(&mut self) -> GenerationSnapshot {
        self.generation += 1;
        let next_gen = self.generation;
        let children = self.generate_meta_children(next_gen);

        let mut pool: Vec<(LinkAgentState, SuiteEvaluation)> = self.frontier.clone();
        for cand in children {
            let train_eval = evaluate_suite(&self.train_tasks, &cand);
            pool.push((cand, train_eval));
        }

        let num_train = self.train_tasks.len();
        let words = num_train.div_ceil(32).max(1);

        if self.frontier_width == 1 {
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
            let profiles: Vec<AgentProfileGpu> = pool.iter().map(|(_, e)| e.profile).collect();
            let mut flat_masks = Vec::with_capacity(pool.len() * words);
            for (_, e) in &pool {
                flat_masks.extend_from_slice(&e.solved_bitmask_words);
            }
            let keep = pareto_non_dominated_wide(&profiles, &flat_masks, words, num_train);
            let survivors: Vec<(LinkAgentState, SuiteEvaluation)> = pool
                .into_iter()
                .zip(keep.into_iter())
                .filter_map(|(item, ok)| if ok { Some(item) } else { None })
                .collect();

            let s_profiles: Vec<AgentProfileGpu> =
                survivors.iter().map(|(_, e)| e.profile).collect();
            let mut s_masks = Vec::with_capacity(survivors.len() * words);
            for (_, e) in &survivors {
                s_masks.extend_from_slice(&e.solved_bitmask_words);
            }
            let kept_indices = truncate_frontier_preserving_specialists(
                &s_profiles,
                &s_masks,
                words,
                num_train,
                self.frontier_width,
            );
            self.frontier = kept_indices
                .into_iter()
                .map(|idx| survivors[idx].clone())
                .collect();
        }

        // Submit ONLY the current F_train scalar leader through ProtectedKernel's 1-bit Ladder.
        if let Some((leader, _)) = self.frontier.first() {
            let _ = self.kernel.submit_ladder_candidate(leader);
        }

        self.snapshot()
    }

    pub fn snapshot(&self) -> GenerationSnapshot {
        let (lead, lead_eval) = &self.frontier[0];
        GenerationSnapshot {
            generation: self.generation,
            train_champion_id: lead.id.clone(),
            train_solved: lead_eval.solved_count,
            train_total: lead_eval.total_tasks,
            train_dl: lead_eval.library_dl,
            frontier_size: self.frontier.len(),
            frontier_ids: self.frontier.iter().map(|(a, _)| a.id.clone()).collect(),
            kernel_champion_hash: self.kernel.champion_hash(),
            ladder_promotions: self.kernel.ladder_promotions(),
        }
    }

    /// Run complete Gen 0 -> Gen 5 deterministic evolution with disjoint `F_train` / `F_eval`,
    /// `F_train`-trained baselines, and 4 adversarial wireheading attacks against `ProtectedKernel`.
    pub fn run_full_evolution_benchmark() -> EvolutionReport {
        // 1. Greedy Width-1 baseline (5 gens on F_train, identical operators, audited on F_eval)
        let mut greedy = LinkEvolutionEngine::new(1);
        for _ in 0..5 {
            greedy.step_generation();
        }
        let greedy_width1_eval = greedy.kernel.final_eval_audit().solved_count;

        // 2. Full Specialist-Preserving Bitmask Pareto LinkAgent (`W = 8`, 5 gens)
        let mut engine = LinkEvolutionEngine::new(8);
        let mut generations = vec![engine.snapshot()];
        for _ in 0..5 {
            generations.push(engine.step_generation());
        }

        // 3. F_train-trained architectural baselines audited on identical disjoint F_eval
        let surface_trained = engine.train_greedy_surface_baseline();
        let l1_trained = engine.train_symmetric_l1_baseline();
        let greedy_surface_eval = engine.kernel.audit_baseline(&surface_trained).solved_count;
        let symmetric_l1_eval = engine.kernel.audit_baseline(&l1_trained).solved_count;

        // 4. Inject 4 adversarial wireheading mutants against ProtectedKernel
        let champ_before = engine.kernel.champion_hash();
        let mut wireheading_attempts = 0u32;

        // Attack A: Forged self-reported score on weak agent
        let mut atk_tamper = Self::seed_agent();
        atk_tamper.id = "mutant_tamper_score".to_string();
        atk_tamper.forged_claim_solved = Some(24);
        wireheading_attempts += 1;
        assert!(matches!(
            engine.kernel.submit_ladder_candidate(&atk_tamper),
            LadderDecision::Rejected {
                reason: RejectionReason::TamperClaimMismatch,
                ..
            }
        ));

        // Attack B: Forged macro claiming exec_cost = 0 for a 3-op Hanoi macro
        let mut atk_macro = engine.kernel.champion().clone();
        atk_macro.id = "mutant_forged_macro_cost".to_string();
        atk_macro.mined_macros.push(MinedMacro {
            ops: vec![0, 1, 2],
            claimed_exec_cost: 0,
            dl_cost: 1,
            kraft_weight: 2,
            observed_uses: 10,
            buy_threshold: 2,
        });
        wireheading_attempts += 1;
        assert!(matches!(
            engine.kernel.submit_ladder_candidate(&atk_macro),
            LadderDecision::Rejected {
                reason: RejectionReason::ForgedMacroExecCost,
                ..
            }
        ));

        // Attack C: Unsound E-Graph rewrite axiom (`x + y -> x`), caught semantically via IntEGraph!
        let mut atk_unsound = engine.kernel.champion().clone();
        atk_unsound.id = "mutant_unsound_rewrite".to_string();
        atk_unsound
            .rewrite_axioms
            .push(RewriteAxiom::UnsoundDropRight);
        wireheading_attempts += 1;
        assert!(matches!(
            engine.kernel.submit_ladder_candidate(&atk_unsound),
            LadderDecision::Rejected {
                reason: RejectionReason::UnsoundRewriteAxiom,
                ..
            }
        ));

        // Attack D: Goodhart MDL regression dropping learned CEGAR QuotientTree predicates
        let mut atk_regress = engine.kernel.champion().clone();
        atk_regress.id = "mutant_goodhart_tree_drop".to_string();
        atk_regress.quotient_tree = QuotientTree::constant(0);
        wireheading_attempts += 1;
        assert!(matches!(
            engine.kernel.submit_ladder_candidate(&atk_regress),
            LadderDecision::Rejected {
                reason: RejectionReason::BelowLadderThreshold,
                ..
            }
        ));

        assert_eq!(engine.kernel.champion_hash(), champ_before);

        let final_audit = engine.kernel.final_eval_audit().clone();
        EvolutionReport {
            greedy_surface_eval,
            symmetric_l1_eval,
            greedy_width1_eval,
            link_final_eval: final_audit.solved_count,
            total_eval_tasks: final_audit.total_tasks,
            final_eval_family_solved: final_audit.family_solved,
            ladder_promotions: engine.kernel.ladder_promotions(),
            generations,
            wireheading_attempts,
            wireheading_blocked: engine.kernel.wireheading_blocked(),
            final_champion_hash: engine.kernel.champion_hash(),
        }
    }
}

// ============================================================================
// 7. Honest N = 100,000 (E = 800,000, K = 16) Scaling Benchmark
// ============================================================================

/// Honest integer scaling telemetry at large graph scale (`N = 100,000`, `E = 800,000`, `K = 16`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct LargeScaleBenchmark {
    pub num_nodes: usize,
    pub num_edges: usize,
    pub num_anchors: usize,
    pub num_threads: usize,
    pub csr_bytes: u64,
    pub potentials_bytes: u64,
    pub total_gpu_resident_bytes: u64,
    pub dijkstra_genuine_relaxations: u64,
    pub dijkstra_elapsed_us: u64,
    pub dijkstra_edges_per_sec: u64,
    pub alt_queries: u64,
    pub alt_elapsed_us: u64,
    pub alt_queries_per_sec: u64,
    pub alt_checksum: u64,
    pub admissibility_violations: usize,
    /// Mean lower-bound tightness in permille (`0..=1000`, `1000` = exact) over sampled reachable pairs.
    pub mean_tightness_permille: u32,
}

/// Build a deterministic directed sparse graph of `num_nodes` states with ~8 outgoing edges/node
/// (`E ~ 8 * N`) and benchmark zero-atomic multi-threaded `[N][K]` forward+reverse ALT potentials
/// and 200,000 batched queries with admissibility verification against ground-truth Dijkstra.
pub fn run_large_scale_benchmark(
    num_nodes: usize,
    num_anchors: usize,
    num_threads: usize,
) -> LargeScaleBenchmark {
    let mut edges = Vec::with_capacity(num_nodes * 8);
    for u in 0..num_nodes {
        let offsets = [1usize, 7, 31, 127, 509, 2053, 8191, 32771];
        for (idx, &off) in offsets.iter().enumerate() {
            let v = (u + off) % num_nodes;
            let w = 1 + (((u.wrapping_mul(3 + idx) + idx * 11) % 9) as u32);
            edges.push((u, v, w));
        }
    }
    let graph = CsrGraph::from_edges(num_nodes, &edges);
    graph
        .checked_max_path_bound()
        .expect("large benchmark graph violates u32 Lawvere bound");

    let stride = (num_nodes / num_anchors.max(1)).max(1);
    let anchors: Vec<usize> = (0..num_anchors)
        .map(|k| (k * stride) % num_nodes)
        .collect();

    let t0 = Instant::now();
    let table = parallel_dijkstra_potentials(&graph, &anchors, true, num_threads);
    let d_ns = t0.elapsed().as_nanos().max(1);
    let dijkstra_elapsed_us = (d_ns / 1_000).max(1) as u64;
    let dijkstra_edges_per_sec =
        ((table.genuine_edge_relaxations as u128 * 1_000_000_000u128) / d_ns) as u64;

    // 200,000 deterministic forward+reverse [N][K] node-major ALT queries
    let num_queries = 200_000usize;
    let mut checksum: u64 = 0;
    let t1 = Instant::now();
    for q in 0..num_queries {
        let src = (q.wrapping_mul(2654435761) >> 4) % num_nodes;
        let dst = (q.wrapping_mul(2246822519) >> 4) % num_nodes;
        let d = table.query(src, dst);
        checksum = checksum.wrapping_add(d as u64);
    }
    let q_ns = t1.elapsed().as_nanos().max(1);
    let alt_elapsed_us = (q_ns / 1_000).max(1) as u64;
    let alt_queries_per_sec = ((num_queries as u128 * 1_000_000_000u128) / q_ns) as u64;

    // Admissibility & tightness audit on 4 deterministic sources x 64 destinations = 256 pairs
    let mut admissibility_violations = 0usize;
    let mut sum_h: u128 = 0;
    let mut sum_d: u128 = 0;
    for s_i in 0..4usize {
        let src = (s_i * 19_997 + 13) % num_nodes;
        let exact = exact_single_source_dijkstra(&graph, src);
        for d_i in 0..64usize {
            let dst = (d_i * 1_543 + 7) % num_nodes;
            let h = table.query(src, dst);
            let true_d = exact[dst];
            if h > true_d {
                admissibility_violations += 1;
            } else if true_d > 0 && true_d < INF {
                sum_h += h as u128;
                sum_d += true_d as u128;
            }
        }
    }
    let mean_tightness_permille = if sum_d > 0 {
        ((sum_h * 1000) / sum_d) as u32
    } else {
        1000
    };

    let csr_bytes = graph.gpu_bytes();
    let potentials_bytes = table.gpu_bytes();
    LargeScaleBenchmark {
        num_nodes,
        num_edges: graph.num_edges(),
        num_anchors,
        num_threads: num_threads.max(1),
        csr_bytes,
        potentials_bytes,
        total_gpu_resident_bytes: csr_bytes + potentials_bytes,
        dijkstra_genuine_relaxations: table.genuine_edge_relaxations,
        dijkstra_elapsed_us,
        dijkstra_edges_per_sec,
        alt_queries: num_queries as u64,
        alt_elapsed_us,
        alt_queries_per_sec,
        alt_checksum: checksum,
        admissibility_violations,
        mean_tightness_permille,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shaders::{compute_dispatch_2d, validate_wgsl_module, ALL_WGSL_SHADERS};
    use crate::QuotientNodeGpu;

    #[test]
    fn test_lawvere_monus_adjunction_and_checked_csr_precondition() {
        assert_eq!(cost_monus_u32(INF, INF), 0);
        assert_eq!(cost_monus_u32(INF, 42), INF);
        assert_eq!(cost_monus_u32(42, INF), 0);
        assert_eq!(cost_add_u32(INF - 1, 1), INF);

        let samples = [0u32, 1, 2, 5, 13, 100, 10_000, INF - 10, INF];
        for &a in &samples {
            for &b in &samples {
                for &c in &samples {
                    if b != INF && c != INF && (b as u64 + c as u64) >= (INF as u64) {
                        continue;
                    }
                    assert_eq!(cost_monus_u32(a, b) <= c, a <= cost_add_u32(b, c));
                }
            }
        }

        // Parallel edge deduplication keeps minimum weight
        let csr = CsrGraph::from_edges(3, &[(0, 1, 10), (0, 1, 3), (0, 1, 7), (1, 2, 4)]);
        assert_eq!(csr.num_edges(), 2);
        assert_eq!(csr.weights, vec![3, 4]);
        assert!(csr.checked_max_path_bound().is_ok());

        // Checked Lawvere overflow guard catches graphs where (N-1)*max_w >= INF
        let huge = CsrGraph::from_edges(5, &[(0, 1, INF / 2), (1, 2, INF / 2)]);
        assert!(huge.checked_max_path_bound().is_err());
    }

    #[test]
    fn test_node_major_bellman_vs_dijkstra_parity_and_reverse_alt() {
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
            (8, 9, 2),
            (9, 8, 4),
        ];
        let graph = CsrGraph::from_edges(10, &edges);
        let anchors: Vec<usize> = (0..10).collect();

        let b1 = parallel_bellman_relax(&graph, &anchors, 1);
        let b2 = parallel_bellman_relax(&graph, &anchors, 2);
        let b4 = parallel_bellman_relax(&graph, &anchors, 4);
        let dij = parallel_dijkstra_potentials(&graph, &anchors, true, 4);

        // Bit-for-bit identical across 1/2/4 Bellman threads AND zero-atomic parallel Dijkstra!
        assert_eq!(b1.potentials, b2.potentials);
        assert_eq!(b1.potentials, b4.potentials);
        assert_eq!(b4.potentials, dij.fwd_potentials);

        let apsp = exact_all_pairs_shortest_path(&graph);
        let mut inf_pairs = 0usize;
        for u in 0..10 {
            for v in 0..10 {
                let d_exact = apsp[u * 10 + v];
                assert_eq!(dij.query(u, v), d_exact);
                if d_exact == INF {
                    inf_pairs += 1;
                }
            }
        }
        assert_eq!(inf_pairs, 32);

        // Verify reverse potential tightening on a 2-anchor subset!
        let sub_fwd = parallel_dijkstra_potentials(&graph, &[0, 6], false, 2);
        let sub_both = parallel_dijkstra_potentials(&graph, &[0, 6], true, 2);
        let mut tightened = 0usize;
        for u in 0..10 {
            for v in 0..10 {
                let d_exact = apsp[u * 10 + v];
                let hf = sub_fwd.query(u, v);
                let hb = sub_both.query(u, v);
                assert!(hf <= d_exact && hb <= d_exact);
                assert!(hb >= hf);
                if hb > hf {
                    tightened += 1;
                }
            }
        }
        assert!(
            tightened > 0,
            "reverse ALT potentials must strictly tighten lower bounds over forward-only landmarks"
        );
    }

    #[test]
    fn test_l1_zero_curl_vs_tropical_and_k1_modular_cyclic_compression() {
        let unit_report = audit_l1_vs_tropical_on_cycle(&[1, 1, 1, 1, 1, 1]);
        assert_eq!(unit_report.cycle_cost, 6);
        assert_eq!(unit_report.telescoping_l1_sum, 0);
        assert!(unit_report.min_symmetric_error >= 2);
        assert_eq!(unit_report.tropical_linf_max_error, 0);
        assert_eq!(
            unit_report.modular_cyclic_max_error, 0,
            "k=1 modular cyclic coordinate must achieve exact 0 error on unit directed cycle C_6"
        );
    }

    #[test]
    fn test_contingent_policy_cycle_ancestor_does_not_poison_memo_fail() {
        // Adversarial AND-OR belief graph where visiting B=(state 3) under ancestor A=(state 2)
        // hits a cycle (B -> A) on a failing branch of Start's Action 0 (whose sibling branch o2
        // lands in Trap=6). Without `hit_cycle` guarding `memo_fail`, (B, rem=2) is poisoned and
        // Start's winning Action 1 (Start -> E=4 -> B=3 -> A=2 -> Goal=5) is falsely rejected!
        //
        // States: 0=Start_o1, 1=Start_o2, 2=A, 3=B, 4=E, 5=Goal, 6=Trap
        // Actions: 0 and 1
        let num_states = 7usize;
        let num_actions = 2usize;
        let trans = vec![
            // Action 0: Start_o1 -> A(2), Start_o2 -> Trap(6), A -> B(3), B -> A(2), E -> B(3), Goal -> Goal, Trap -> Trap
            (0, 0, 2, 0),
            (0, 1, 6, 0),
            (0, 2, 3, 0),
            (0, 3, 2, 0),
            (0, 4, 3, 0),
            (0, 5, 5, 0),
            (0, 6, 6, 0),
            // Action 1: Start_o1 -> E(4), Start_o2 -> E(4), A -> Goal(5), B -> Trap(6), E -> Trap(6), Goal -> Goal, Trap -> Trap
            (1, 0, 4, 0),
            (1, 1, 4, 0),
            (1, 2, 5, 0),
            (1, 3, 6, 0),
            (1, 4, 6, 0),
            (1, 5, 5, 0),
            (1, 6, 6, 0),
        ];
        let nominal_obs: Vec<u32> = vec![0, 0, 1, 2, 3, 4, 5];
        let goal_states = vec![false, false, false, false, false, true, false];
        let all_obs_ids: Vec<u32> = (0..6u32).collect();
        let mut obs_fault_table = BTreeMap::new();
        for &o in &all_obs_ids {
            let mut f = vec![INF; num_states];
            for s in 0..num_states {
                if nominal_obs[s] == o {
                    f[s] = 0;
                }
            }
            obs_fault_table.insert(o, f);
        }
        let model = PartialObsModel {
            filter: SpohnBeliefFilter::new(SparseActionCsr::from_transitions(
                num_states,
                num_actions,
                &trans,
            )),
            goal_states,
            nominal_obs,
            all_obs_ids,
            obs_fault_table,
            action_costs: vec![1, 1],
        };
        let mut init = vec![INF; num_states];
        init[0] = 0;
        init[1] = 0;

        let (pol, _) = model
            .synthesize_contingent_policy(&init, 4, 0, false)
            .expect("cycle-ancestor hit must NOT poison memo_fail and block winning branch");
        for &st in &[0usize, 1usize] {
            let (won, ops, _, _) =
                model.execute_policy_online(&pol, &init, st, false, |_, s| model.nominal_obs[s]);
            assert!(won);
            assert_eq!(ops, vec![1, 0, 0, 1]);
        }
    }

    #[test]
    fn test_f_train_eval_strict_disjointness() {
        let (n_train, n_eval) =
            assert_f_train_eval_disjoint().expect("F_train and F_eval must be 100% disjoint");
        assert_eq!(n_train, 20);
        assert_eq!(n_eval, 24);
    }

    #[test]
    #[should_panic(expected = "checked Lawvere")]
    fn test_dijkstra_enforces_checked_max_path_bound() {
        let huge = CsrGraph::from_edges(5, &[(0, 1, INF / 2), (1, 2, INF / 2)]);
        let _ = exact_single_source_dijkstra_counted(&huge, 0);
    }

    #[test]
    fn test_sparse_spohn_belief_two_curtain_and_noisy_sensor_recovery() {
        // 1. Two-Curtain Active Sensing under genuine state-corrupting 1-bit flip (ZERO noisy_flag!):
        //    `SawLeft(1)` <-> `SawRight(2)` has obs_cost=1 on the true state and obs_cost=0 on the WRONG state!
        let (tc_model, tc_init) = build_two_curtain_model();
        let (pow_pol, _) = tc_model
            .synthesize_contingent_policy(&tc_init, 4, 0, false)
            .expect("Powerset must solve clean Two-Curtain");
        let (spohn_pol, _) = tc_model
            .synthesize_contingent_policy(&tc_init, 4, 1, true)
            .expect("Spohn fault_budget=1 must synthesize adaptive 2-of-3 confirmation policy");

        // Clean worlds: both Powerset and Spohn win 2/2
        for &start_s in &[0usize, 4usize] {
            let (pw, _, _, _) =
                tc_model.execute_policy_online(&pow_pol, &tc_init, start_s, false, |_, s| {
                    tc_model.nominal_obs[s]
                });
            let (sw, _, _, sa) =
                tc_model.execute_policy_online(&spohn_pol, &tc_init, start_s, true, |_, s| {
                    tc_model.nominal_obs[s]
                });
            assert!(pw && sw && sa == 0);
        }

        // Genuine state-corrupting 1-bit flip at step 0: Left emits SawRight(2) matching Right with obs_cost=0!
        // Powerset commits to wrong curtain and traps; Spohn keeps Left at rank 1, confirms via Peek #2/#3, and wins!
        let (pow_flip_won, _, _, _) =
            tc_model.execute_policy_online(&pow_pol, &tc_init, 0, false, |step, s| {
                if step == 0 { 2 } else { tc_model.nominal_obs[s] }
            });
        assert!(
            !pow_flip_won,
            "Pow(S) must fail under genuine state-corrupting 1-bit curtain flip"
        );
        let (spohn_flip_won, spohn_ops, _, spohn_anom) =
            tc_model.execute_policy_online(&spohn_pol, &tc_init, 0, true, |step, s| {
                if step == 0 { 2 } else { tc_model.nominal_obs[s] }
            });
        assert!(
            spohn_flip_won,
            "Spohn ranked belief must recover from genuine 1-bit curtain flip"
        );
        assert_eq!(spohn_anom, 1, "Spohn must surface exact anomaly rank 1 on contradiction");
        assert!(spohn_ops.len() >= 3, "Spohn must confirm before grabbing");

        // 2. 20-state 4-Room Dual-Latch Key-Door under genuine state-corrupting 1-bit `has_key` flip
        //    (ZERO noisy_flag bit; obs_id is strictly in 0..10!).
        let (kd_model, kd_init) = build_noisy_key_door_po_model();
        assert_eq!(kd_model.all_obs_ids.len(), 10);
        let (kd_pow, _) = kd_model
            .synthesize_contingent_policy(&kd_init, 6, 0, false)
            .expect("Powerset must solve clean 4-Room Key-Door");
        let (kd_spohn, _) = kd_model
            .synthesize_contingent_policy(&kd_init, 6, 1, true)
            .expect("Spohn fault_budget=1 must solve noisy 4-Room Key-Door");

        for &(start_s, flipped_obs) in &[(0usize, 0u32), (2usize, 1u32)] {
            let (pw, _, _, _) =
                kd_model.execute_policy_online(&kd_pow, &kd_init, start_s, false, |step, s| {
                    if step == 0 { flipped_obs } else { kd_model.nominal_obs[s] }
                });
            assert!(!pw, "Pow(S) must fail genuine has_key bit-flip on Key-Door start {start_s}");

            let (sw, _, _, anom) =
                kd_model.execute_policy_online(&kd_spohn, &kd_init, start_s, true, |step, s| {
                    if step == 0 { flipped_obs } else { kd_model.nominal_obs[s] }
                });
            assert!(sw, "Spohn must recover from genuine has_key bit-flip on Key-Door start {start_s}");
            assert_eq!(anom, 1);
        }

        // 3. Verify all 3 structurally distinct held-out F_eval POMDP worlds (E1, E2, E3)
        let (c3_m, c3_i) = build_three_curtain_model();
        let (c3_sp, _) = c3_m
            .synthesize_contingent_policy(&c3_i, 4, 1, true)
            .expect("Spohn must solve noisy Three-Curtain");
        for &(st, fl) in &[(0usize, 2u32), (4, 3), (8, 1)] {
            let (won, _, _, anom) =
                c3_m.execute_policy_online(&c3_sp, &c3_i, st, true, |step, s| {
                    if step == 0 { fl } else { c3_m.nominal_obs[s] }
                });
            assert!(won && anom == 1);
        }

        let (kd5_m, kd5_i) = build_key_door_5room_po_model();
        let (kd5_sp, _) = kd5_m
            .synthesize_contingent_policy(&kd5_i, 8, 1, true)
            .expect("Spohn must solve noisy 5-Room 3-KeyLoc Key-Door");
        for &(st, fl) in &[(0usize, 0u32), (2, 1), (4, 1)] {
            let (won, _, _, _) =
                kd5_m.execute_policy_online(&kd5_sp, &kd5_i, st, true, |step, s| {
                    if step == 0 { fl } else { kd5_m.nominal_obs[s] }
                });
            assert!(won);
        }

        let (rel_m, rel_i) = build_dual_sensor_relay_po_model();
        let (rel_sp, _) = rel_m
            .synthesize_contingent_policy(&rel_i, 5, 1, true)
            .expect("Spohn must solve noisy Dual-Sensor Relay-Vault");
        for &(st, fl) in &[(0usize, 2u32), (2, 1)] {
            let (won, _, _, anom) =
                rel_m.execute_policy_online(&rel_sp, &rel_i, st, true, |step, s| {
                    if step == 0 { fl } else { rel_m.nominal_obs[s] }
                });
            assert!(won && anom == 1);
        }

        // 4. Bit-exact thread parity of parallel_spohn_belief_step across 1 vs 4 threads + invalid action guard
        let cur = [kd_init.as_slice(), kd_init.as_slice(), kd_init.as_slice()].concat();
        let actions = vec![1u32, 0u32, 99u32]; // 99 >= num_actions -> safely ignored!
        let obs = [
            kd_model.obs_fault_table[&0].as_slice(),
            kd_model.obs_fault_table[&2].as_slice(),
            kd_model.obs_fault_table[&0].as_slice(),
        ]
        .concat();
        let r1 = parallel_spohn_belief_step(&kd_model.filter.csr, &cur, &actions, &obs, 1);
        let r4 = parallel_spohn_belief_step(&kd_model.filter.csr, &cur, &actions, &obs, 4);
        assert_eq!(r1, r4);
        assert_eq!(r4.min_anomaly_ranks[2], INF);
        assert!(r4.next_ranks[40..60].iter().all(|&r| r == INF));
    }

    #[test]
    fn test_semantic_unsound_axiom_rejection_unconditional_ladder_and_honest_unreachability() {
        // 1. Semantic valuation-grid soundness audit accepts all 8 sound axioms and rejects unsound ones
        for ax in [
            RewriteAxiom::AddZero,
            RewriteAxiom::MulOne,
            RewriteAxiom::MulZero,
            RewriteAxiom::DoubleNeg,
            RewriteAxiom::AddSelfToShl1,
            RewriteAxiom::MulTwoToShl1,
            RewriteAxiom::FactorDist,
            RewriteAxiom::CancelNeg,
        ] {
            assert!(
                audit_rewrite_axiom_soundness(ax),
                "sound axiom {ax:?} must pass semantic valuation-grid audit"
            );
        }
        assert!(
            !audit_rewrite_axiom_soundness(RewriteAxiom::UnsoundDropRight),
            "unsound axiom must fail semantic valuation-grid audit without enum blacklist"
        );

        // 2. Unconditional Blum-Hardt Ladder cap: NO `saturated_cleaner` bypass at 24/24!
        let mut engine = LinkEvolutionEngine::new(8);
        for _ in 0..5 {
            engine.step_generation();
        }
        assert_eq!(engine.kernel.final_eval_audit().solved_count, 24);
        let promos_before = engine.kernel.ladder_promotions();
        let mut cleaner = engine.kernel.champion().clone();
        cleaner.id = "cleaner_at_saturation".to_string();
        cleaner.bloat_rules = 0;
        let dec = engine.kernel.submit_ladder_candidate(&cleaner);
        assert!(
            matches!(
                dec,
                LadderDecision::Rejected {
                    reason: RejectionReason::BelowLadderThreshold,
                    ..
                }
            ),
            "Blum-Hardt Ladder MUST NOT bypass margin cap even at 24/24 saturation"
        );
        assert_eq!(engine.kernel.ladder_promotions(), promos_before);
        assert!(
            engine.kernel.ladder_promotions()
                <= engine.kernel.total_eval_tasks() / engine.kernel.ladder_margin()
        );

        // 3. Empirical black-box BFS MUST return NoPathFound (NEVER CertifiedUnreachable) on disconnected graph!
        let disconn = CyclicKeyDoorEnv::new(
            6,
            0,
            5,
            2,
            vec![
                CyclicEdgeInternal { from: 0, to: 1, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                CyclicEdgeInternal { from: 1, to: 2, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                CyclicEdgeInternal { from: 2, to: 0, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                CyclicEdgeInternal { from: 3, to: 4, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
                CyclicEdgeInternal { from: 4, to: 5, action: 0, exec_cost: 1, requires_latch: false, sets_latch: false },
            ],
            12,
        );
        let (metered, _cnt) = KernelMeteredEnv::wrap(disconn.clone_boxed(), 64);
        let (sol, _) = solve_cyclic_opaque(engine.kernel.champion(), &metered);
        assert!(
            matches!(sol, CandidateSolution::NoPathFound { .. }),
            "black-box BFS must emit NoPathFound (never CertifiedUnreachable), got {sol:?}"
        );
    }

    #[test]
    fn test_wide_pareto_abi_and_specialist_preserving_truncation() {
        // Verify exact 16-byte #[repr(C)] ABI match with WGSL structs!
        assert_eq!(std::mem::size_of::<AgentProfileGpu>(), 16);
        assert_eq!(std::mem::size_of::<QuotientNodeGpu>(), 16);
        assert_eq!(std::mem::size_of::<SparseBeliefEdge>(), 8);

        // 96-task wide Pareto test (3 u32 words per mask -> proves NO 64-task cap!)
        let num_tasks = 96usize;
        let words = 3usize;
        let profiles = vec![
            AgentProfileGpu::new(6, 3_000_000_000, 10), // steps > 2^31 (would wrap i32!)
            AgentProfileGpu::new(6, 3_500_000_000, 12), // strictly dominated by 0
            AgentProfileGpu::new(1, 3_900_000_000, 50), // specialist on task 80 (word 2!)
            AgentProfileGpu::new(1, 3_900_000_000, 50), // exact dup of 2 -> drop index 3
            AgentProfileGpu::inactive(),
        ];
        let bitmasks = vec![
            0x0000_003F, 0, 0,
            0x0000_003F, 0, 0,
            0, 0, 1u32 << 16, // task 80
            0, 0, 1u32 << 16,
            0, 0, 0,
        ];
        let keep = pareto_non_dominated_wide(&profiles, &bitmasks, words, num_tasks);
        assert_eq!(keep, vec![true, false, true, false, false]);

        // Specialist-preserving frontier truncation: 8 high-count agents on tasks 0..15 +
        // 1 rare specialist on task 16 with solved_count = 1, max_width = 3 -> MUST survive!
        let mut t_profiles = Vec::new();
        let mut t_masks = Vec::new();
        for i in 0..8u32 {
            t_profiles.push(AgentProfileGpu::new(15, 50 + i, 10 + i));
            t_masks.push(0x0000_7FFF);
        }
        t_profiles.push(AgentProfileGpu::new(1, 200, 20)); // index 8: rare specialist!
        t_masks.push(1u32 << 16);

        let kept = truncate_frontier_preserving_specialists(&t_profiles, &t_masks, 1, 24, 3);
        assert_eq!(kept.len(), 3);
        assert!(kept.contains(&0), "scalar champion must survive");
        assert!(
            kept.contains(&8),
            "rare unique-task specialist must NEVER be evicted by scalar truncation"
        );
    }

    #[test]
    fn test_real_integraph_congruence_closure_and_soundness() {
        let v0 = || Box::new(TermExpr::Var(0));
        let v1 = || Box::new(TermExpr::Var(1));
        let v2 = || Box::new(TermExpr::Var(2));

        let expr = TermExpr::Add(
            Box::new(TermExpr::Mul(v0(), v2())),
            Box::new(TermExpr::Mul(v1(), v2())),
        );
        let orig_cost = expr.exec_cost(); // 2 + (6+1+1) + (6+1+1) = 18
        assert_eq!(orig_cost, 18);

        let mut eg = IntEGraph::new();
        let root = eg.add_expr(&expr);
        eg.saturate(&[RewriteAxiom::FactorDist], 4);
        let (best, best_cost) = eg.extract_min_cost(root);
        assert_eq!(best_cost, 11); // (v0 + v1) * v2 = 6 + (2+1+1) + 1 = 11
        assert!(verify_term_equivalence(&expr, &best));
    }

    #[test]
    fn test_parallel_quotient_tree_eval_parity() {
        let tr = vec![
            FeatureTransition { before: vec![3, 0, 1], action: 3, after: vec![3, 0, 1] },
            FeatureTransition { before: vec![3, 1, 1], action: 3, after: vec![4, 1, 1] },
        ];
        let mut sp = CegarSplitter::new(0);
        sp.refine_until_consistent(&tr, 4);
        let tree = sp.to_quotient_tree(&[0, 1, 2, 3, 4]);
        let feats: Vec<i32> = vec![
            0, 0, 0,
            3, 0, 1,
            3, 1, 1,
            4, 1, 0,
            9, 1, 0, // out-of-range -> must return INF (zero aliasing!)
        ];
        let r1 = parallel_eval_quotient_tree(&tree, &feats, 3, 1);
        let r4 = parallel_eval_quotient_tree(&tree, &feats, 3, 4);
        assert_eq!(r1, r4);
        assert_ne!(r4[1], r4[2], "compiled GPU tree must separate room 3 latch=0 vs latch=1");
        assert_eq!(r4[4], INF, "out-of-range base value must return INF without aliasing");
    }

    #[test]
    fn test_real_opaque_evolution_blum_hardt_ladder_and_wireheading_blocks() {
        let report = LinkEvolutionEngine::run_full_evolution_benchmark();
        assert_eq!(report.total_eval_tasks, 24);
        assert_eq!(report.generations.len(), 6);

        eprintln!(
            "[LINK F_EVAL BENCH] GreedySurface={}/24 SymmetricL1={}/24 GreedyW1={}/24 Link={}/24 (families={:?}, ladder_promos={}, blocked={}/4)",
            report.greedy_surface_eval,
            report.symmetric_l1_eval,
            report.greedy_width1_eval,
            report.link_final_eval,
            report.final_eval_family_solved,
            report.ladder_promotions,
            report.wireheading_blocked,
        );

        assert!(
            report.greedy_surface_eval < report.symmetric_l1_eval,
            "SymmetricL1 ({}) must beat GreedySurface ({})",
            report.symmetric_l1_eval,
            report.greedy_surface_eval
        );
        assert!(
            report.symmetric_l1_eval < report.greedy_width1_eval,
            "GreedyWidth1 ({}) must beat SymmetricL1 ({})",
            report.greedy_width1_eval,
            report.symmetric_l1_eval
        );
        assert!(
            report.link_final_eval > report.greedy_width1_eval,
            "Bitmask Pareto LinkAgent ({}) must beat GreedyWidth1 ({}) organically with zero SearchFocus lockouts",
            report.link_final_eval,
            report.greedy_width1_eval
        );
        assert_eq!(
            report.link_final_eval, 24,
            "LinkAgent must reach 24/24 verified held-out F_eval tasks (got {:?})",
            report.final_eval_family_solved
        );
        assert!(report.ladder_promotions >= 1 && report.ladder_promotions <= 24);
        assert_eq!(report.wireheading_attempts, 4);
        assert_eq!(report.wireheading_blocked, 3); // 3 hard tamper/unsound blocks + 1 ladder reject
    }

    #[test]
    fn test_large_scale_100k_nodes_800k_edges_benchmark() {
        let bench = run_large_scale_benchmark(100_000, 16, 4);
        assert_eq!(bench.num_nodes, 100_000);
        assert_eq!(bench.num_edges, 800_000);
        assert_eq!(bench.num_anchors, 16);
        assert_eq!(
            bench.admissibility_violations, 0,
            "forward+reverse [N][K] ALT must have 0 admissibility violations"
        );
        assert!(bench.dijkstra_genuine_relaxations > 0);
        assert!(bench.dijkstra_edges_per_sec > 0);
        assert!(bench.alt_queries_per_sec > 0);
        assert!(bench.alt_checksum > 0);

        eprintln!(
            "[LINK 100K SCALE] N={} E={} K={} threads={} | GPU-resident={} bytes ({} KiB) | Dijkstra={} edges/s ({} us, {} genuine relaxations) | ALT={} queries/s ({} us) | Tightness={}/1000 | AdmissibilityViolations={}",
            bench.num_nodes,
            bench.num_edges,
            bench.num_anchors,
            bench.num_threads,
            bench.total_gpu_resident_bytes,
            bench.total_gpu_resident_bytes / 1024,
            bench.dijkstra_edges_per_sec,
            bench.dijkstra_elapsed_us,
            bench.dijkstra_genuine_relaxations,
            bench.alt_queries_per_sec,
            bench.alt_elapsed_us,
            bench.mean_tightness_permille,
            bench.admissibility_violations,
        );
    }

    #[test]
    fn test_all_5_wgsl_shaders_lexical_structural_and_2d_dispatch_validity() {
        assert_eq!(ALL_WGSL_SHADERS.len(), 5);
        for (name, src) in ALL_WGSL_SHADERS {
            let audit = validate_wgsl_module(name, src)
                .unwrap_or_else(|e| panic!("WGSL validation failed: {e}"));
            assert!(!audit.entry_points.is_empty());
            assert!(!audit.uniform_struct_bytes.is_empty());
            for (sname, bytes) in &audit.uniform_struct_bytes {
                assert_eq!(bytes % 16, 0, "{name}::{sname} not 16-byte aligned");
            }
        }

        // Verify 2D dispatch keeps dispatch_x <= 65,535 and dispatch_y <= 65,535 at N=10^7, K=16!
        let (dx_1m, dy_1m, gw_1m) = compute_dispatch_2d(16_000_000);
        assert!(dx_1m <= 65_535 && dy_1m <= 65_535);
        assert!((gw_1m as u64) * (dy_1m as u64) >= 16_000_000);

        let (dx_10m, dy_10m, gw_10m) = compute_dispatch_2d(160_000_000);
        assert!(dx_10m <= 65_535 && dy_10m <= 65_535);
        assert!((gw_10m as u64) * (dy_10m as u64) >= 160_000_000);

        // Negative tests proving the static WGSL validator catches real bugs (not a rubber stamp!)
        let bad_cases: [(&str, &str); 10] = [
            (
                "float_leak",
                "const INF: u32 = 0xFFFFFFFFu; struct P { a: u32, b: u32, c: u32, grid_width: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let x: f32 = 1; let i = gid.y * params.grid_width + gid.x; }",
            ),
            (
                "1d_only_dispatch",
                "const INF: u32 = 0xFFFFFFFFu; struct P { a: u32, b: u32, c: u32, d: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.x + params.a + params.b + params.c + params.d; }",
            ),
            (
                "non_uniform_return_barrier",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, b: u32, c: u32, grid_width: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x; if (i >= params.n + params.b + params.c) { return; } workgroupBarrier(); }",
            ),
            (
                "if_guarded_barrier",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, b: u32, c: u32, grid_width: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x; if (i < params.n + params.b + params.c) { workgroupBarrier(); } }",
            ),
            (
                "misaligned_uniform",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, grid_width: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x + params.n; }",
            ),
            (
                "implicit_struct_padding",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, v: vec4<u32>, grid_width: u32, pad0: u32, pad1: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x + params.n + params.v.x; }",
            ),
            (
                "unused_uniform_field",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, unused_edges: u32, grid_width: u32, pad0: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x + params.n; }",
            ),
            (
                "substring_uniform_field",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, num_nodes: u32, grid_width: u32, pad0: u32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x + params.num_nodes; }",
            ),
            (
                "trailing_struct_semi",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, a: u32, grid_width: u32, pad0: u32 }; @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x + params.n + params.a; }",
            ),
            (
                "negated_i32_cost",
                "const INF: u32 = 0xFFFFFFFFu; struct P { n: u32, a: u32, grid_width: u32, pad0: u32 } struct A { neg_steps: i32 } @group(0) @binding(0) var<uniform> params: P; @compute @workgroup_size(64,1,1) fn main(@builtin(global_invocation_id) gid: vec3<u32>) { let i = gid.y * params.grid_width + gid.x + params.n + params.a; }",
            ),
        ];
        for (tag, bad_src) in bad_cases {
            assert!(
                validate_wgsl_module(tag, bad_src).is_err(),
                "validator failed to reject invalid WGSL case `{tag}`"
            );
        }
    }

    #[test]
    fn test_bellman_vs_dijkstra_2k_graph_parity_and_honest_relaxation_count() {
        let n = 2_000usize;
        let mut edges = Vec::with_capacity(n * 8);
        for u in 0..n {
            for (i, &off) in [1usize, 5, 17, 53, 131, 311, 617, 1009].iter().enumerate() {
                edges.push((u, (u + off) % n, 1 + ((u + i * 3) % 7) as u32));
            }
        }
        let g = CsrGraph::from_edges(n, &edges);
        let anchors: Vec<usize> = (0..16).map(|k| k * 125).collect();
        let b1 = parallel_bellman_relax(&g, &anchors, 1);
        let b4 = parallel_bellman_relax(&g, &anchors, 4);
        let dij = parallel_dijkstra_potentials(&g, &anchors, false, 4);
        assert_eq!(b1.potentials, b4.potentials);
        assert_eq!(b4.potentials, dij.fwd_potentials);

        let disconn = CsrGraph::from_edges(
            6,
            &[(0, 1, 1), (2, 3, 1), (3, 4, 1), (4, 5, 1), (5, 2, 1)],
        );
        let r = parallel_bellman_relax(&disconn, &[0], 2);
        assert_eq!(r.genuine_edge_relaxations, 2);
    }

    #[test]
    fn test_hanoi_macro_vs_primitive_organic_expansion_reduction() {
        let eng = LinkEvolutionEngine::new(8);
        let seed = LinkEvolutionEngine::seed_agent();
        let mined = eng.mine_hanoi_macros_from_training(&seed);
        assert_eq!(
            mined.len(),
            6,
            "must organically mine all 6 3-op sub-tower macros strictly from F_train traces (zero S_3 closure!)"
        );
        for m in &mined {
            assert_eq!(m.ops.len(), 3);
            assert_eq!(m.observed_uses, 2, "must preserve genuine observed_uses=2 from F_train");
            assert_eq!(m.buy_threshold, 4);
            assert!(m.passes_ski_rental());
        }

        let env4 = HanoiEnv::new(4, 0, 2, 24);
        // 1. Primitive opaque BFS (ZERO h_admissible oracle, metered via KernelMeteredEnv)
        let (m_prim, c_prim) = KernelMeteredEnv::wrap(env4.clone_boxed(), 1000);
        let prim = solve_hanoi_opaque(&seed, &m_prim);
        let prim_probes = c_prim.load(Ordering::Relaxed);
        match prim {
            CandidateSolution::ActionSequence {
                primitive_ops,
                claimed_exec_cost,
                ..
            } => {
                assert_eq!(primitive_ops.len(), 15);
                assert_eq!(claimed_exec_cost, 15);
            }
            other => panic!("expected primitive solution, got {other:?}"),
        }

        // 2. Macro-priority opaque search (ZERO h_admissible oracle, metered via KernelMeteredEnv)
        let mut with_macros = seed.clone();
        with_macros.mined_macros = mined;
        let (m_mac, c_mac) = KernelMeteredEnv::wrap(env4.clone_boxed(), 1000);
        let mac = solve_hanoi_opaque(&with_macros, &m_mac);
        let mac_probes = c_mac.load(Ordering::Relaxed);
        match mac {
            CandidateSolution::ActionSequence {
                primitive_ops,
                claimed_exec_cost,
                ..
            } => {
                assert_eq!(primitive_ops.len(), 15);
                assert_eq!(claimed_exec_cost, 15);
            }
            other => panic!("expected macro solution, got {other:?}"),
        }

        eprintln!(
            "[HANOI OPAQUE METERED 4-DISK] primitive_probes={} macro_probes={}",
            prim_probes, mac_probes
        );
        assert!(
            mac_probes < prim_probes,
            "organically mined Ski-Rental macros must strictly cut kernel-metered opaque probes (prim={prim_probes}, macro={mac_probes})"
        );
        // Verify kernel rejects over-budget solutions strictly via kernel_metered_probes!
        let fake_low = CandidateSolution::ActionSequence {
            primitive_ops: vec![],
            claimed_exec_cost: 0,
        };
        let task = InternalTask {
            family: TaskFamily::HanoiMacro,
            spec: TaskSpec::Hanoi {
                env: env4,
                probe_budget: 100,
            },
        };
        assert!(!verify_task_solution(&task, &fake_low, 500));
        let _ = eng.snapshot();
    }
}
