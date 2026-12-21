//! Zero-dependency deterministic Rust primitives for `@cluesurf/link`:
//! - `ProblemGraph` with deterministic A* (sound for arbitrary admissible heuristics via re-opening)
//!   and exact weighted bidirectional Dijkstra
//! - `ReversibleTernaryEmbedding` realizing `U_R(x, y) = (x, (y + R(x)) mod 3)` with `U_R^3 = I`
//! - `CegarSplitter` performing order-independent failure-driven state abstraction refinement
//!   with witness-pair fallback and compilation to 16-byte GPU `QuotientNodeGpu` trees
//! - `shaders`: production 2D-dispatched WebGPU WGSL 1.0 compute shaders and static validator
//! - `engine`: persistent multi-threaded CPU kernels, `[N][K]` forward/reverse tropical ALT + cyclic
//!   potentials, sparse CSR Spohn ranked beliefs, contingent policy trees, integer E-Graphs,
//!   Ski-Rental trace macro mining, arbitrary-width tiled Pareto, and opaque `ProtectedKernel`
//! - `sense`: modality-agnostic CDF 5/3 integer lifting, invariance kernels, tropical JEPA with `k = 1` lazy unpack, and sparse 3D metric-portal loop closure

pub mod engine;
pub mod sense;
pub mod shaders;
pub mod specializer;
pub mod tropical_rrtn;
pub mod vm;

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

/// Sentinel representing unreachable discrete cost `infinity` in `u32` buffers.
pub const INF_U32: u32 = 0xFFFF_FFFF;

/// Directed weighted edge in a discrete problem space.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Edge {
    pub to: usize,
    pub action: String,
    pub cost: u64,
}

/// Deterministic search outcome.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SearchOutcome {
    pub found: bool,
    pub states: Vec<usize>,
    pub actions: Vec<String>,
    pub total_cost: u64,
    pub states_expanded: usize,
}

#[derive(Clone, Eq, PartialEq)]
struct AStarNode {
    f_score: u64,
    g_score: u64,
    hops: u32,
    state: usize,
}

impl Ord for AStarNode {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .f_score
            .cmp(&self.f_score)
            .then_with(|| other.g_score.cmp(&self.g_score))
            .then_with(|| other.hops.cmp(&self.hops))
            .then_with(|| other.state.cmp(&self.state))
    }
}

impl PartialOrd for AStarNode {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

#[derive(Clone, Eq, PartialEq)]
struct BidirNode {
    dist: u64,
    hops: u32,
    state: usize,
}

impl Ord for BidirNode {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .dist
            .cmp(&self.dist)
            .then_with(|| other.hops.cmp(&self.hops))
            .then_with(|| other.state.cmp(&self.state))
    }
}

impl PartialOrd for BidirNode {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Directed weighted problem graph with O(1) edge insertion and canonical lazy finalization.
#[derive(Clone, Debug, Default)]
pub struct ProblemGraph {
    num_states: usize,
    forward: Vec<Vec<Edge>>,
    backward: Vec<Vec<(usize, String, u64)>>,
    finalized: bool,
}

impl ProblemGraph {
    pub fn new(num_states: usize) -> Self {
        Self {
            num_states,
            forward: vec![Vec::new(); num_states],
            backward: vec![Vec::new(); num_states],
            finalized: true,
        }
    }

    /// Insert a directed weighted edge in O(1) amortized time without per-insert re-sorting.
    pub fn add_edge(&mut self, from: usize, to: usize, action: impl Into<String>, cost: u64) {
        assert!(
            from < self.num_states && to < self.num_states,
            "state out of bounds"
        );
        let act = action.into();
        self.forward[from].push(Edge {
            to,
            action: act.clone(),
            cost,
        });
        self.backward[to].push((from, act, cost));
        self.finalized = false;
    }

    /// Sort all adjacency lists once in O(E log d) and deduplicate identical `(to, action)`
    /// parallel edges keeping the minimum edge cost.
    pub fn finalize(&mut self) {
        if self.finalized {
            return;
        }
        for list in &mut self.forward {
            list.sort_by(|a, b| {
                a.to.cmp(&b.to)
                    .then_with(|| a.action.cmp(&b.action))
                    .then_with(|| a.cost.cmp(&b.cost))
            });
            let mut dedup: Vec<Edge> = Vec::with_capacity(list.len());
            for edge in list.drain(..) {
                if let Some(last) = dedup.last() {
                    if last.to == edge.to && last.action == edge.action {
                        continue;
                    }
                }
                dedup.push(edge);
            }
            dedup.sort_by(|a, b| {
                a.action
                    .cmp(&b.action)
                    .then_with(|| a.to.cmp(&b.to))
                    .then_with(|| a.cost.cmp(&b.cost))
            });
            *list = dedup;
        }
        for list in &mut self.backward {
            list.sort_by(|a, b| {
                a.0.cmp(&b.0)
                    .then_with(|| a.1.cmp(&b.1))
                    .then_with(|| a.2.cmp(&b.2))
            });
            let mut dedup: Vec<(usize, String, u64)> = Vec::with_capacity(list.len());
            for item in list.drain(..) {
                if let Some(last) = dedup.last() {
                    if last.0 == item.0 && last.1 == item.1 {
                        continue;
                    }
                }
                dedup.push(item);
            }
            dedup.sort_by(|a, b| {
                a.1.cmp(&b.1)
                    .then_with(|| a.0.cmp(&b.0))
                    .then_with(|| a.2.cmp(&b.2))
            });
            *list = dedup;
        }
        self.finalized = true;
    }

    pub fn num_states(&self) -> usize {
        self.num_states
    }

    /// Deterministic A* search sound for ANY admissible heuristic `h` (including inconsistent
    /// heuristics and zero-cost cycles) by re-opening nodes on strictly better `(g_score, hop_count)`
    /// and breaking equal-cost ties strictly by `(next_hops, cur, &edge.action)` so parent-cycles
    /// are mathematically impossible.
    pub fn astar_search<H>(&self, start: usize, goal: usize, heuristic: H) -> SearchOutcome
    where
        H: Fn(usize) -> u64,
    {
        assert!(
            start < self.num_states && goal < self.num_states,
            "start or goal out of bounds"
        );
        let mut heap = BinaryHeap::new();
        let mut g_score = vec![u64::MAX; self.num_states];
        let mut hop_count = vec![u32::MAX; self.num_states];
        let mut parent: Vec<Option<(usize, String, u64)>> = vec![None; self.num_states];

        g_score[start] = 0;
        hop_count[start] = 0;
        heap.push(AStarNode {
            f_score: heuristic(start),
            g_score: 0,
            hops: 0,
            state: start,
        });
        let mut states_expanded = 0usize;

        while let Some(node) = heap.pop() {
            let cur = node.state;
            // Skip stale heap entries after a strictly better (g_score, hop_count) was found.
            if (node.g_score, node.hops) > (g_score[cur], hop_count[cur]) {
                continue;
            }
            if cur == goal {
                let mut states = vec![goal];
                let mut actions = Vec::new();
                let mut u = goal;
                while let Some((prev, act, _)) = &parent[u] {
                    actions.push(act.clone());
                    u = *prev;
                    states.push(u);
                }
                states.reverse();
                actions.reverse();
                return SearchOutcome {
                    found: true,
                    states,
                    actions,
                    total_cost: g_score[goal],
                    states_expanded,
                };
            }
            states_expanded += 1;

            let next_hops = match hop_count[cur].checked_add(1) {
                Some(h) if h < u32::MAX => h,
                _ => continue,
            };

            for edge in &self.forward[cur] {
                let next_g = match g_score[cur].checked_add(edge.cost) {
                    Some(v) if v < u64::MAX => v,
                    _ => continue,
                };
                let replace = if next_g < g_score[edge.to] {
                    true
                } else if next_g == g_score[edge.to] {
                    match &parent[edge.to] {
                        Some((p_prev, p_act, _)) => {
                            (next_hops, cur, &edge.action) < (hop_count[edge.to], *p_prev, p_act)
                        }
                        None => false,
                    }
                } else {
                    false
                };
                if replace {
                    g_score[edge.to] = next_g;
                    hop_count[edge.to] = next_hops;
                    parent[edge.to] = Some((cur, edge.action.clone(), edge.cost));
                    let f = next_g.saturating_add(heuristic(edge.to));
                    heap.push(AStarNode {
                        f_score: f,
                        g_score: next_g,
                        hops: next_hops,
                        state: edge.to,
                    });
                }
            }
        }

        SearchOutcome {
            found: false,
            states: Vec::new(),
            actions: Vec::new(),
            total_cost: u64::MAX,
            states_expanded,
        }
    }

    /// Exact deterministic weighted bidirectional Dijkstra returning a minimum-cost path.
    /// Tracks `fwd_hops` and `bwd_hops` alongside distances to prevent parent cycles on
    /// zero-cost cycles.
    pub fn bidirectional_search(&self, start: usize, goal: usize) -> SearchOutcome {
        assert!(
            start < self.num_states && goal < self.num_states,
            "start or goal out of bounds"
        );
        if start == goal {
            return SearchOutcome {
                found: true,
                states: vec![start],
                actions: Vec::new(),
                total_cost: 0,
                states_expanded: 0,
            };
        }

        let mut fwd_dist = vec![u64::MAX; self.num_states];
        let mut bwd_dist = vec![u64::MAX; self.num_states];
        let mut fwd_hops = vec![u32::MAX; self.num_states];
        let mut bwd_hops = vec![u32::MAX; self.num_states];
        let mut fwd_parent: Vec<Option<(usize, String, u64)>> = vec![None; self.num_states];
        let mut bwd_child: Vec<Option<(usize, String, u64)>> = vec![None; self.num_states];

        let mut fwd_heap = BinaryHeap::new();
        let mut bwd_heap = BinaryHeap::new();

        fwd_dist[start] = 0;
        bwd_dist[goal] = 0;
        fwd_hops[start] = 0;
        bwd_hops[goal] = 0;
        fwd_heap.push(BidirNode {
            dist: 0,
            hops: 0,
            state: start,
        });
        bwd_heap.push(BidirNode {
            dist: 0,
            hops: 0,
            state: goal,
        });

        let mut best_cost: u64 = u64::MAX;
        let mut best_hops: u32 = u32::MAX;
        let mut best_meet: Option<usize> = None;
        let mut states_expanded = 0usize;

        let consider_meet = |m: usize,
                                 cand_total: u64,
                                 cand_hops: u32,
                                 best_cost: &mut u64,
                                 best_hops: &mut u32,
                                 best_meet: &mut Option<usize>| {
            let better = cand_total < *best_cost
                || (cand_total == *best_cost
                    && (cand_hops < *best_hops
                        || (cand_hops == *best_hops && best_meet.map_or(true, |bm| m < bm))));
            if better {
                *best_cost = cand_total;
                *best_hops = cand_hops;
                *best_meet = Some(m);
            }
        };

        while !fwd_heap.is_empty() && !bwd_heap.is_empty() {
            let top_f = fwd_heap.peek().map(|n| n.dist).unwrap_or(u64::MAX);
            let top_b = bwd_heap.peek().map(|n| n.dist).unwrap_or(u64::MAX);
            if best_cost < u64::MAX && (top_f as u128) + (top_b as u128) >= (best_cost as u128) {
                break;
            }

            if top_f <= top_b {
                if let Some(BidirNode {
                    dist: du,
                    hops: hu,
                    state: u,
                }) = fwd_heap.pop()
                {
                    if (du, hu) > (fwd_dist[u], fwd_hops[u]) {
                        continue;
                    }
                    states_expanded += 1;
                    if bwd_dist[u] < u64::MAX {
                        if let Some(cand_total) = du.checked_add(bwd_dist[u]) {
                            let cand_hops = hu.saturating_add(bwd_hops[u]);
                            consider_meet(
                                u,
                                cand_total,
                                cand_hops,
                                &mut best_cost,
                                &mut best_hops,
                                &mut best_meet,
                            );
                        }
                    }
                    let next_h = match hu.checked_add(1) {
                        Some(h) if h < u32::MAX => h,
                        _ => continue,
                    };
                    for edge in &self.forward[u] {
                        let next_d = match du.checked_add(edge.cost) {
                            Some(v) if v < u64::MAX => v,
                            _ => continue,
                        };
                        let replace = if next_d < fwd_dist[edge.to] {
                            true
                        } else if next_d == fwd_dist[edge.to] {
                            match &fwd_parent[edge.to] {
                                Some((p_prev, p_act, _)) => {
                                    (next_h, u, &edge.action)
                                        < (fwd_hops[edge.to], *p_prev, p_act)
                                }
                                None => false,
                            }
                        } else {
                            false
                        };
                        if replace {
                            fwd_dist[edge.to] = next_d;
                            fwd_hops[edge.to] = next_h;
                            fwd_parent[edge.to] = Some((u, edge.action.clone(), edge.cost));
                            fwd_heap.push(BidirNode {
                                dist: next_d,
                                hops: next_h,
                                state: edge.to,
                            });
                            if bwd_dist[edge.to] < u64::MAX {
                                if let Some(cand_total) = next_d.checked_add(bwd_dist[edge.to]) {
                                    let cand_hops = next_h.saturating_add(bwd_hops[edge.to]);
                                    consider_meet(
                                        edge.to,
                                        cand_total,
                                        cand_hops,
                                        &mut best_cost,
                                        &mut best_hops,
                                        &mut best_meet,
                                    );
                                }
                            }
                        }
                    }
                }
            } else if let Some(BidirNode {
                dist: dv,
                hops: hv,
                state: v,
            }) = bwd_heap.pop()
            {
                if (dv, hv) > (bwd_dist[v], bwd_hops[v]) {
                    continue;
                }
                states_expanded += 1;
                if fwd_dist[v] < u64::MAX {
                    if let Some(cand_total) = fwd_dist[v].checked_add(dv) {
                        let cand_hops = fwd_hops[v].saturating_add(hv);
                        consider_meet(
                            v,
                            cand_total,
                            cand_hops,
                            &mut best_cost,
                            &mut best_hops,
                            &mut best_meet,
                        );
                    }
                }
                let next_h = match hv.checked_add(1) {
                    Some(h) if h < u32::MAX => h,
                    _ => continue,
                };
                for (prev, act, cost) in &self.backward[v] {
                    let next_d = match dv.checked_add(*cost) {
                        Some(val) if val < u64::MAX => val,
                        _ => continue,
                    };
                    let replace = if next_d < bwd_dist[*prev] {
                        true
                    } else if next_d == bwd_dist[*prev] {
                        match &bwd_child[*prev] {
                            Some((c_next, c_act, _)) => {
                                (next_h, v, act) < (bwd_hops[*prev], *c_next, c_act)
                            }
                            None => false,
                        }
                    } else {
                        false
                    };
                    if replace {
                        bwd_dist[*prev] = next_d;
                        bwd_hops[*prev] = next_h;
                        bwd_child[*prev] = Some((v, act.clone(), *cost));
                        bwd_heap.push(BidirNode {
                            dist: next_d,
                            hops: next_h,
                            state: *prev,
                        });
                        if fwd_dist[*prev] < u64::MAX {
                            if let Some(cand_total) = fwd_dist[*prev].checked_add(next_d) {
                                let cand_hops = fwd_hops[*prev].saturating_add(next_h);
                                consider_meet(
                                    *prev,
                                    cand_total,
                                    cand_hops,
                                    &mut best_cost,
                                    &mut best_hops,
                                    &mut best_meet,
                                );
                            }
                        }
                    }
                }
            }
        }

        if let Some(meet) = best_meet {
            let mut states = vec![meet];
            let mut actions = Vec::new();
            let mut total_cost = 0u64;
            let mut u = meet;
            while let Some((prev, act, cost)) = &fwd_parent[u] {
                actions.push(act.clone());
                total_cost = total_cost.saturating_add(*cost);
                u = *prev;
                states.push(u);
            }
            states.reverse();
            actions.reverse();

            let mut v = meet;
            while let Some((next, act, cost)) = &bwd_child[v] {
                actions.push(act.clone());
                total_cost = total_cost.saturating_add(*cost);
                v = *next;
                states.push(v);
            }

            return SearchOutcome {
                found: true,
                states,
                actions,
                total_cost,
                states_expanded,
            };
        }

        SearchOutcome {
            found: false,
            states: Vec::new(),
            actions: Vec::new(),
            total_cost: u64::MAX,
            states_expanded,
        }
    }
}

/// Exact order-3 reversible ternary associative embedding `U_R(x, y) = (x, (y + R(x)) mod 3)`
/// supporting arbitrary (including strictly non-injective many-to-one) retrieval tables `R`.
#[derive(Clone, Debug)]
pub struct ReversibleTernaryEmbedding {
    retrieval_table: Vec<Vec<u8>>,
    target_dim: usize,
}

impl ReversibleTernaryEmbedding {
    pub fn new(retrieval_table: Vec<Vec<u8>>, target_dim: usize) -> Self {
        for row in &retrieval_table {
            assert_eq!(row.len(), target_dim, "retrieval output dimension mismatch");
            for &v in row {
                assert!(v < 3, "trit values must lie in {{0, 1, 2}}");
            }
        }
        Self {
            retrieval_table,
            target_dim,
        }
    }

    pub fn forward(&self, x_idx: usize, y: &[u8]) -> (usize, Vec<u8>) {
        assert_eq!(y.len(), self.target_dim);
        let r = &self.retrieval_table[x_idx];
        let y_next = y
            .iter()
            .zip(r.iter())
            .map(|(&yi, &ri)| (yi + ri) % 3)
            .collect();
        (x_idx, y_next)
    }

    pub fn inverse(&self, x_idx: usize, y: &[u8]) -> (usize, Vec<u8>) {
        assert_eq!(y.len(), self.target_dim);
        let r = &self.retrieval_table[x_idx];
        let y_prev = y
            .iter()
            .zip(r.iter())
            .map(|(&yi, &ri)| (yi + (3 - ri)) % 3)
            .collect();
        (x_idx, y_prev)
    }

    pub fn apply_power(&self, x_idx: usize, y: &[u8], power: usize) -> (usize, Vec<u8>) {
        let mut cur_x = x_idx;
        let mut cur_y = y.to_vec();
        for _ in 0..power {
            let (nx, ny) = self.forward(cur_x, &cur_y);
            cur_x = nx;
            cur_y = ny;
        }
        (cur_x, cur_y)
    }
}

/// Comparison operator encoded in the top 2 bits of `QuotientNodeGpu::op_and_thresh`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum QuotientOp {
    Eq = 0,
    Ge = 1,
    Lt = 2,
    BitTest = 3,
}

/// Exact 16-byte GPU-compatible quotient tree node matching `QuotientNode` in `QUOTIENT_TREE_EVAL_WGSL`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuotientNodeGpu {
    pub feature_idx: u32,
    pub op_and_thresh: u32,
    pub left_or_class: u32,
    pub right_or_flag: u32,
}

const QUOTIENT_LEAF_FLAG: u32 = 0x8000_0000;
const QUOTIENT_THRESH_MASK: u32 = 0x3FFF_FFFF;
const QUOTIENT_THRESH_BIAS: i32 = 536_870_912; // 1 << 29

impl QuotientNodeGpu {
    pub const fn leaf(class_id: u32) -> Self {
        Self {
            feature_idx: 0,
            op_and_thresh: 0,
            left_or_class: class_id,
            right_or_flag: QUOTIENT_LEAF_FLAG,
        }
    }

    pub fn branch(
        feature_idx: u32,
        op: QuotientOp,
        thresh: i32,
        false_child: u32,
        true_child: u32,
    ) -> Self {
        assert!(
            (true_child & QUOTIENT_LEAF_FLAG) == 0,
            "true_child index exceeds 31 bits"
        );
        let payload = match op {
            QuotientOp::BitTest => (thresh as u32) & QUOTIENT_THRESH_MASK,
            _ => {
                let biased = thresh
                    .checked_add(QUOTIENT_THRESH_BIAS)
                    .expect("threshold overflow");
                assert!(
                    biased >= 0 && (biased as u32) <= QUOTIENT_THRESH_MASK,
                    "threshold out of 30-bit biased range"
                );
                biased as u32
            }
        };
        Self {
            feature_idx,
            op_and_thresh: ((op as u32) << 30) | payload,
            left_or_class: false_child,
            right_or_flag: true_child,
        }
    }

    #[inline]
    pub const fn is_leaf(&self) -> bool {
        (self.right_or_flag & QUOTIENT_LEAF_FLAG) != 0
    }
}

/// Maximum predicate depth compiled into a flat GPU `QuotientTree` (bounds tree size cleanly).
pub const MAX_QUOTIENT_PREDS: usize = 10;

/// Maximum packed 16-byte GPU nodes allowed in a single compiled `QuotientTree`.
pub const MAX_QUOTIENT_NODES: usize = 65_536;

/// Concrete compiled CEGAR quotient decision tree mirroring `QUOTIENT_TREE_EVAL_WGSL` bit-for-bit.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuotientTree {
    pub base_channel: usize,
    pub predicates: Vec<(usize, i32)>,
    pub nodes: Vec<QuotientNodeGpu>,
    /// Compact `2^(|predicates|+1) - 1` predicate-only GPU node table mapping any observation
    /// to its learned predicate bitmask without duplicating over `base_values`.
    pub pred_nodes: Vec<QuotientNodeGpu>,
}

impl QuotientTree {
    /// Trivial single-leaf tree mapping every observation to class 0.
    pub fn constant(base_channel: usize) -> Self {
        Self {
            base_channel,
            predicates: Vec::new(),
            nodes: vec![QuotientNodeGpu::leaf(0)],
            pred_nodes: vec![QuotientNodeGpu::leaf(0)],
        }
    }

    /// Core packed `QuotientNodeGpu` evaluator mirroring `QUOTIENT_TREE_EVAL_WGSL` bit-for-bit.
    pub fn eval_nodes(nodes: &[QuotientNodeGpu], features: &[i32]) -> u32 {
        let num_nodes = nodes.len() as u32;
        if num_nodes == 0 {
            return INF_U32;
        }
        let feature_dim = features.len() as u32;
        let mut node_idx: u32 = 0;
        let max_steps = num_nodes.min(64);
        for _ in 0..max_steps {
            if node_idx >= num_nodes {
                return INF_U32;
            }
            let node = nodes[node_idx as usize];
            if (node.right_or_flag & QUOTIENT_LEAF_FLAG) != 0 {
                return node.left_or_class;
            }
            if node.feature_idx >= feature_dim {
                return INF_U32;
            }
            let val = features[node.feature_idx as usize];
            let op = (node.op_and_thresh >> 30) & 3;
            let payload = node.op_and_thresh & QUOTIENT_THRESH_MASK;
            let take_right = match op {
                0 => {
                    let thresh = (payload as i32) - QUOTIENT_THRESH_BIAS;
                    val == thresh
                }
                1 => {
                    let thresh = (payload as i32) - QUOTIENT_THRESH_BIAS;
                    val >= thresh
                }
                2 => {
                    let thresh = (payload as i32) - QUOTIENT_THRESH_BIAS;
                    val < thresh
                }
                _ => ((val as u32) & payload) != 0,
            };
            node_idx = if take_right {
                node.right_or_flag & 0x7FFF_FFFF
            } else {
                node.left_or_class
            };
        }
        INF_U32
    }

    /// Evaluate one integer observation vector through the packed `QuotientNodeGpu` array.
    /// Returns `INF_U32` if `features[base_channel]` is outside the compiled base domain
    /// (zero silent aliasing). Mirrors `QUOTIENT_TREE_EVAL_WGSL` bit-for-bit.
    pub fn eval_sample(&self, features: &[i32]) -> u32 {
        Self::eval_nodes(&self.nodes, features)
    }

    /// Evaluate only the learned CEGAR predicate splits through `pred_nodes` (returns bitmask
    /// in `0..(1 << predicates.len())`, generalizing cleanly to unseen base channel values).
    pub fn eval_predicates(&self, features: &[i32]) -> u32 {
        Self::eval_nodes(&self.pred_nodes, features)
    }

    /// Number of internal split predicates learned by CEGAR.
    pub fn num_predicates(&self) -> usize {
        self.predicates.len()
    }

    /// Exact description length contribution of the learned decision tree.
    pub fn dl_cost(&self) -> u32 {
        1 + (self.predicates.len() as u32) * 2
    }
}

/// Deterministic order-independent failure-driven CEGAR state abstraction splitter
/// over finite integer observations.
#[derive(Clone, Debug)]
pub struct CegarSplitter {
    base_channel: usize,
    predicates: Vec<(usize, i32)>,
}

/// Observed concrete transition between raw integer feature vectors.
#[derive(Clone, Debug)]
pub struct FeatureTransition {
    pub before: Vec<i32>,
    pub action: usize,
    pub after: Vec<i32>,
}

impl CegarSplitter {
    pub fn new(base_channel: usize) -> Self {
        Self {
            base_channel,
            predicates: Vec::new(),
        }
    }

    pub fn base_channel(&self) -> usize {
        self.base_channel
    }

    pub fn abstract_class(&self, obs: &[i32]) -> Vec<i32> {
        let mut key = Vec::with_capacity(1 + self.predicates.len());
        key.push(obs[self.base_channel]);
        for &(ch, val) in &self.predicates {
            key.push(if obs[ch] == val { 1 } else { 0 });
        }
        key
    }

    pub fn class_count(&self, transitions: &[FeatureTransition]) -> usize {
        let mut classes = BTreeSet::new();
        for tr in transitions {
            classes.insert(self.abstract_class(&tr.before));
            classes.insert(self.abstract_class(&tr.after));
        }
        classes.len()
    }

    /// Order-independent contradiction count: groups transitions by `(before_class, action)`
    /// and sums `(distinct_after_classes - 1)` across every non-deterministic group.
    pub fn contradiction_count(&self, transitions: &[FeatureTransition]) -> usize {
        let mut groups: BTreeMap<(Vec<i32>, usize), BTreeSet<Vec<i32>>> = BTreeMap::new();
        for tr in transitions {
            let src = self.abstract_class(&tr.before);
            let dst = self.abstract_class(&tr.after);
            groups.entry((src, tr.action)).or_default().insert(dst);
        }
        groups
            .values()
            .map(|outs| outs.len().saturating_sub(1))
            .sum()
    }

    /// Assign canonical order-independent dense integer class ids `(before_ids, after_ids)`
    /// once per outer CEGAR round by sorting unique class keys in `BTreeSet` order so candidate
    /// evaluation and witness fallback are 100% invariant to input transition order.
    fn dense_class_ids(&self, transitions: &[FeatureTransition]) -> (Vec<u32>, Vec<u32>, usize) {
        let mut unique_keys: BTreeSet<Vec<i32>> = BTreeSet::new();
        for tr in transitions {
            unique_keys.insert(self.abstract_class(&tr.before));
            unique_keys.insert(self.abstract_class(&tr.after));
        }
        let mut table: BTreeMap<Vec<i32>, u32> = BTreeMap::new();
        for (idx, key) in unique_keys.into_iter().enumerate() {
            table.insert(key, idx as u32);
        }

        let mut before_ids = Vec::with_capacity(transitions.len());
        let mut after_ids = Vec::with_capacity(transitions.len());
        for tr in transitions {
            before_ids.push(table[&self.abstract_class(&tr.before)]);
            after_ids.push(table[&self.abstract_class(&tr.after)]);
        }

        (before_ids, after_ids, table.len())
    }

    /// Allocation-free candidate contradiction evaluator using a reused flat scratch buffer.
    fn eval_candidate_contradictions(
        transitions: &[FeatureTransition],
        before_ids: &[u32],
        after_ids: &[u32],
        cand: (usize, i32),
        scratch: &mut Vec<(u32, u8, usize, u32, u8)>,
    ) -> usize {
        scratch.clear();
        let (ch, val) = cand;
        for i in 0..transitions.len() {
            let b_bit = u8::from(transitions[i].before[ch] == val);
            let a_bit = u8::from(transitions[i].after[ch] == val);
            scratch.push((
                before_ids[i],
                b_bit,
                transitions[i].action,
                after_ids[i],
                a_bit,
            ));
        }
        scratch.sort_unstable();
        scratch.dedup();

        let mut contradictions = 0usize;
        for w in scratch.windows(2) {
            if w[0].0 == w[1].0 && w[0].1 == w[1].1 && w[0].2 == w[1].2 {
                // Same (before_class, bit, action), distinct (after_class, bit) since deduped
                contradictions += 1;
            }
        }
        contradictions
    }

    /// Locate the canonical, strictly order-independent distinguishing feature predicate
    /// `(ch, val)` across all contradicting witness pairs when 1-step contradiction reduction
    /// ties (for example on XOR or coupled multi-channel predicates).
    fn find_witness_pair_split(
        &self,
        transitions: &[FeatureTransition],
        before_ids: &[u32],
        after_ids: &[u32],
        num_channels: usize,
    ) -> Option<(usize, i32)> {
        // Group canonical deduplicated `(before_vec, after_id)` records by `(before_id, action)`
        // in sorted `BTreeSet` order so results are 100% invariant to input permutation.
        let mut by_key: BTreeMap<(u32, usize), BTreeSet<(Vec<i32>, u32)>> = BTreeMap::new();
        for i in 0..transitions.len() {
            by_key
                .entry((before_ids[i], transitions[i].action))
                .or_default()
                .insert((transitions[i].before.clone(), after_ids[i]));
        }

        let mut best_cand: Option<(usize, i32)> = None;
        for records in by_key.values() {
            if records.len() < 2 {
                continue;
            }
            let items: Vec<&(Vec<i32>, u32)> = records.iter().collect();
            for i in 0..items.len() {
                for j in (i + 1)..items.len() {
                    if items[i].1 == items[j].1 {
                        continue;
                    }
                    for ch in 0..num_channels {
                        if ch == self.base_channel {
                            continue;
                        }
                        let va = items[i].0[ch];
                        let vb = items[j].0[ch];
                        if va != vb {
                            for v in [va.min(vb), va.max(vb)] {
                                let cand = (ch, v);
                                if !self.predicates.contains(&cand)
                                    && best_cand.map_or(true, |cur| cand < cur)
                                {
                                    best_cand = Some(cand);
                                }
                            }
                        }
                    }
                }
            }
        }
        best_cand
    }

    /// Runs failure-driven splitting until 0 contradictions remain or budget expires.
    /// Uses allocation-free flat sorting for candidate scoring and witness-pair fallback
    /// for coupled/XOR predicates. Returns `(splits_performed, final_contradictions, class_history)`.
    pub fn refine_until_consistent(
        &mut self,
        transitions: &[FeatureTransition],
        max_splits: usize,
    ) -> (usize, usize, Vec<usize>) {
        let (mut before_ids, mut after_ids, mut cur_classes) = self.dense_class_ids(transitions);
        let mut history = vec![cur_classes];
        let mut splits = 0usize;
        let num_channels = transitions.first().map(|t| t.before.len()).unwrap_or(0);

        let mut cand_set = BTreeSet::new();
        for tr in transitions {
            for ch in 0..num_channels {
                if ch != self.base_channel {
                    cand_set.insert((ch, tr.before[ch]));
                }
            }
        }
        let candidates: Vec<(usize, i32)> = cand_set.into_iter().collect();
        let mut scratch: Vec<(u32, u8, usize, u32, u8)> = Vec::with_capacity(transitions.len());

        let count_current =
            |b_ids: &[u32], a_ids: &[u32], trs: &[FeatureTransition], buf: &mut Vec<(u32, u8, usize, u32, u8)>| -> usize {
                buf.clear();
                for i in 0..trs.len() {
                    buf.push((b_ids[i], 0, trs[i].action, a_ids[i], 0));
                }
                buf.sort_unstable();
                buf.dedup();
                buf.windows(2)
                    .filter(|w| w[0].0 == w[1].0 && w[0].2 == w[1].2)
                    .count()
            };

        while splits < max_splits {
            let cur_contradictions = count_current(&before_ids, &after_ids, transitions, &mut scratch);
            if cur_contradictions == 0 {
                break;
            }

            let mut best_cand: Option<(usize, i32)> = None;
            let mut best_rem = cur_contradictions;

            for &cand in &candidates {
                if self.predicates.contains(&cand) {
                    continue;
                }
                let rem = Self::eval_candidate_contradictions(
                    transitions,
                    &before_ids,
                    &after_ids,
                    cand,
                    &mut scratch,
                );
                if rem < best_rem {
                    best_rem = rem;
                    best_cand = Some(cand);
                }
            }

            let chosen = best_cand.or_else(|| {
                self.find_witness_pair_split(transitions, &before_ids, &after_ids, num_channels)
            });

            if let Some(pred) = chosen {
                self.predicates.push(pred);
                splits += 1;
                let (nb, na, nc) = self.dense_class_ids(transitions);
                before_ids = nb;
                after_ids = na;
                cur_classes = nc;
                history.push(cur_classes);
            } else {
                break;
            }
        }

        let final_c = count_current(&before_ids, &after_ids, transitions, &mut scratch);
        (splits, final_c, history)
    }

    pub fn predicates(&self) -> &[(usize, i32)] {
        &self.predicates
    }

    /// Compile this learned CEGAR splitter into a balanced 16-byte GPU `QuotientTree`
    /// covering sorted `base_values` on `self.base_channel` followed by all learned predicates.
    /// Emits exact `Eq` checks at every base-value leaf routed to a shared `INF_U32` sentinel
    /// so out-of-range or gap values NEVER alias onto compiled classes, and rejects tree sizes
    /// exceeding `MAX_QUOTIENT_PREDS` / `MAX_QUOTIENT_NODES` cleanly.
    pub fn try_to_quotient_tree(&self, base_values: &[i32]) -> Result<QuotientTree, String> {
        let mut sorted_vals: Vec<i32> = base_values.to_vec();
        sorted_vals.sort_unstable();
        sorted_vals.dedup();

        let preds = &self.predicates;
        if preds.len() > MAX_QUOTIENT_PREDS {
            return Err(format!(
                "predicate count {} exceeds MAX_QUOTIENT_PREDS ({MAX_QUOTIENT_PREDS})",
                preds.len()
            ));
        }

        fn build_pred_chain(
            nodes: &mut Vec<QuotientNodeGpu>,
            preds: &[(usize, i32)],
            depth: usize,
            base_offset: u32,
            pred_bits: u32,
        ) -> u32 {
            if depth == preds.len() {
                let idx = nodes.len() as u32;
                nodes.push(QuotientNodeGpu::leaf(base_offset + pred_bits));
                return idx;
            }
            let (ch, val) = preds[depth];
            let my_idx = nodes.len() as u32;
            nodes.push(QuotientNodeGpu::leaf(0));
            let false_child = build_pred_chain(nodes, preds, depth + 1, base_offset, pred_bits);
            let true_child = build_pred_chain(
                nodes,
                preds,
                depth + 1,
                base_offset,
                pred_bits | (1u32 << depth),
            );
            nodes[my_idx as usize] = QuotientNodeGpu::branch(
                ch as u32,
                QuotientOp::Eq,
                val,
                false_child,
                true_child,
            );
            my_idx
        }

        let mut pred_nodes: Vec<QuotientNodeGpu> = Vec::new();
        build_pred_chain(&mut pred_nodes, preds, 0, 0, 0);

        if sorted_vals.is_empty() {
            return Ok(QuotientTree {
                base_channel: self.base_channel,
                predicates: self.predicates.clone(),
                nodes: vec![QuotientNodeGpu::leaf(INF_U32)],
                pred_nodes,
            });
        }

        let pred_subtree_nodes = (1u64 << (preds.len() + 1)) - 1;
        let est_nodes = (sorted_vals.len() as u64)
            .checked_mul(pred_subtree_nodes + 2)
            .ok_or_else(|| "QuotientTree node count overflow".to_string())?;
        if est_nodes > MAX_QUOTIENT_NODES as u64 {
            return Err(format!(
                "QuotientTree requires {est_nodes} nodes, exceeding MAX_QUOTIENT_NODES ({MAX_QUOTIENT_NODES})"
            ));
        }

        // Check max traversal depth fits strictly within WGSL 64-step loop bound.
        let mut bst_depth = 0usize;
        let mut span = sorted_vals.len();
        while span > 1 {
            span = span.div_ceil(2);
            bst_depth += 1;
        }
        if bst_depth + 1 + preds.len() + 1 > 64 {
            return Err(format!(
                "QuotientTree depth {} exceeds 64-step WGSL evaluation bound",
                bst_depth + 2 + preds.len()
            ));
        }

        let mut nodes: Vec<QuotientNodeGpu> = Vec::with_capacity(est_nodes as usize);
        let stride = 1u32 << preds.len();

        // Index 0 = root slot (populated by build_base_bst), Index 1 = shared INF_U32 out-of-range leaf.
        nodes.push(QuotientNodeGpu::leaf(INF_U32));
        nodes.push(QuotientNodeGpu::leaf(INF_U32));
        let invalid_idx: u32 = 1;

        #[allow(clippy::too_many_arguments)]
        fn build_base_bst(
            nodes: &mut Vec<QuotientNodeGpu>,
            base_ch: usize,
            vals: &[i32],
            lo_idx: usize,
            preds: &[(usize, i32)],
            stride: u32,
            invalid_idx: u32,
            forced_slot: Option<u32>,
        ) -> u32 {
            let my_idx = forced_slot.unwrap_or_else(|| {
                let idx = nodes.len() as u32;
                nodes.push(QuotientNodeGpu::leaf(INF_U32));
                idx
            });
            if vals.len() == 1 {
                let exact_val = vals[0];
                let true_child =
                    build_pred_chain(nodes, preds, 0, (lo_idx as u32) * stride, 0);
                nodes[my_idx as usize] = QuotientNodeGpu::branch(
                    base_ch as u32,
                    QuotientOp::Eq,
                    exact_val,
                    invalid_idx,
                    true_child,
                );
                return my_idx;
            }
            let mid = vals.len() / 2;
            let pivot = vals[mid];
            let left_child = build_base_bst(
                nodes,
                base_ch,
                &vals[..mid],
                lo_idx,
                preds,
                stride,
                invalid_idx,
                None,
            );
            let right_child = build_base_bst(
                nodes,
                base_ch,
                &vals[mid..],
                lo_idx + mid,
                preds,
                stride,
                invalid_idx,
                None,
            );
            nodes[my_idx as usize] = QuotientNodeGpu::branch(
                base_ch as u32,
                QuotientOp::Ge,
                pivot,
                left_child,
                right_child,
            );
            my_idx
        }

        build_base_bst(
            &mut nodes,
            self.base_channel,
            &sorted_vals,
            0,
            preds,
            stride,
            invalid_idx,
            Some(0),
        );
        Ok(QuotientTree {
            base_channel: self.base_channel,
            predicates: self.predicates.clone(),
            nodes,
            pred_nodes,
        })
    }

    /// Compile this learned CEGAR splitter into a balanced 16-byte GPU `QuotientTree`.
    pub fn to_quotient_tree(&self, base_values: &[i32]) -> QuotientTree {
        self.try_to_quotient_tree(base_values)
            .expect("CegarSplitter::to_quotient_tree exceeded GPU tree bounds")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_weighted_bidirectional_and_astar_inconsistent_reopening() {
        // Weighted graph: direct edge cost 10 vs 3-hop path cost 2 + 2 + 2 = 6.
        // True weighted bidirectional Dijkstra must return cost 6, NOT 10.
        let mut weighted = ProblemGraph::new(4);
        weighted.add_edge(0, 3, "expensive", 10);
        weighted.add_edge(0, 1, "e01", 2);
        weighted.add_edge(1, 2, "e12", 2);
        weighted.add_edge(2, 3, "e23", 2);
        weighted.finalize();

        let opt = weighted.astar_search(0, 3, |_| 0);
        let bidir = weighted.bidirectional_search(0, 3);
        assert!(opt.found);
        assert_eq!(opt.total_cost, 6);
        assert_eq!(opt.states, vec![0, 1, 2, 3]);
        assert!(bidir.found);
        assert_eq!(bidir.total_cost, 6, "bidirectional search must respect edge weights");
        assert_eq!(bidir.states, vec![0, 1, 2, 3]);

        // Classic admissible-but-inconsistent heuristic test:
        // Edges: 0->1 (1), 0->2 (2), 1->3 (5), 2->3 (1), 3->4 (10).
        // True distances to goal 4: d(0)=13, d(1)=15, d(2)=11, d(3)=10, d(4)=0.
        // Admissible inconsistent h: h(0)=0, h(1)=10, h(2)=11, h(3)=0, h(4)=0.
        let mut inc = ProblemGraph::new(5);
        inc.add_edge(0, 1, "a", 1);
        inc.add_edge(0, 2, "b", 2);
        inc.add_edge(1, 3, "c", 5);
        inc.add_edge(2, 3, "d", 1);
        inc.add_edge(3, 4, "e", 10);
        inc.finalize();

        let h_inconsistent = |s: usize| match s {
            0 => 0,
            1 => 10,
            2 => 11,
            3 => 0,
            _ => 0,
        };
        let res = inc.astar_search(0, 4, h_inconsistent);
        assert!(res.found);
        assert_eq!(
            res.total_cost, 13,
            "A* must re-open closed nodes to stay optimal on admissible inconsistent heuristics"
        );
        assert_eq!(res.states, vec![0, 2, 3, 4]);
    }

    #[test]
    fn test_zero_cost_cycles_terminate_cleanly_in_astar_and_bidirectional() {
        // Adversarial zero-cost cycle where node-id order `1 < 3` previously caused parent-cycle
        // infinite loop / OOM:
        //   0 -> 3 (cost 0) -> 2 (cost 0) -> 1 (cost 0) -> 2 (cost 0)
        //   1 -> 4 (cost 0), 3 -> 3 (self-loop cost 0), plus unreachable goal 5!
        let mut g = ProblemGraph::new(6);
        g.add_edge(0, 3, "a", 0);
        g.add_edge(3, 3, "loop", 0);
        g.add_edge(3, 2, "b", 0);
        g.add_edge(2, 1, "c", 0);
        g.add_edge(1, 2, "back_zero", 0);
        g.add_edge(1, 0, "to_start_zero", 0);
        g.add_edge(1, 4, "finish", 0);
        g.add_edge(4, 1, "from_goal_zero", 0);
        g.finalize();

        let a_ok = g.astar_search(0, 4, |_| 0);
        assert!(a_ok.found);
        assert_eq!(a_ok.total_cost, 0);
        assert_eq!(a_ok.states, vec![0, 3, 2, 1, 4]);

        let b_ok = g.bidirectional_search(0, 4);
        assert!(b_ok.found);
        assert_eq!(b_ok.total_cost, 0);
        assert_eq!(b_ok.states, vec![0, 3, 2, 1, 4]);

        // Unreachable goal 5 MUST terminate cleanly without looping on the zero-cost cycle!
        let a_miss = g.astar_search(0, 5, |_| 0);
        assert!(!a_miss.found);
        let b_miss = g.bidirectional_search(0, 5);
        assert!(!b_miss.found);

        // Zero-cost cycle attached to goal side (tests backward Dijkstra hop tie-breaking too)
        let mut g2 = ProblemGraph::new(6);
        g2.add_edge(0, 1, "step", 2);
        g2.add_edge(1, 4, "enter", 0);
        g2.add_edge(4, 3, "z1", 0);
        g2.add_edge(3, 2, "z2", 0);
        g2.add_edge(2, 3, "zback", 0);
        g2.add_edge(2, 5, "exit", 0);
        g2.finalize();

        let a2 = g2.astar_search(0, 5, |_| 0);
        let b2 = g2.bidirectional_search(0, 5);
        assert!(a2.found && b2.found);
        assert_eq!(a2.total_cost, 2);
        assert_eq!(b2.total_cost, 2);
        assert_eq!(a2.states, vec![0, 1, 4, 3, 2, 5]);
        assert_eq!(b2.states, vec![0, 1, 4, 3, 2, 5]);
    }

    #[test]
    fn test_reversible_ternary_embedding_order_three_and_bijection() {
        let table = vec![
            vec![1, 0],
            vec![1, 0],
            vec![2, 1],
            vec![1, 0],
            vec![2, 1],
            vec![0, 2],
            vec![2, 1],
            vec![0, 2],
            vec![0, 2],
        ];
        let embed = ReversibleTernaryEmbedding::new(table, 2);
        let mut images = BTreeSet::new();

        for x in 0..9 {
            for y0 in 0..3u8 {
                for y1 in 0..3u8 {
                    let y = vec![y0, y1];
                    let (fx, fy) = embed.forward(x, &y);
                    images.insert((fx, fy.clone()));
                    let (ix, iy) = embed.inverse(fx, &fy);
                    assert_eq!((ix, iy), (x, y.clone()));
                    let (cx, cy) = embed.apply_power(x, &y, 3);
                    assert_eq!((cx, cy), (x, y));
                }
            }
        }
        assert_eq!(images.len(), 81);
    }

    #[test]
    fn test_cegar_order_independence_xor_witness_fallback_and_quotient_tree() {
        // 1. Order independence test across reversed transition sequences
        let t_fwd = vec![
            FeatureTransition { before: vec![1, 0], action: 0, after: vec![1, 0] },
            FeatureTransition { before: vec![1, 1], action: 0, after: vec![2, 1] },
            FeatureTransition { before: vec![1, 2], action: 0, after: vec![3, 2] },
        ];
        let mut t_rev = t_fwd.clone();
        t_rev.reverse();
        let sp = CegarSplitter::new(0);
        assert_eq!(sp.contradiction_count(&t_fwd), 2);
        assert_eq!(
            sp.contradiction_count(&t_fwd),
            sp.contradiction_count(&t_rev),
            "contradiction_count must be invariant to transition ordering"
        );

        // 2. XOR coupled predicate test + permutation invariance of witness-pair fallback!
        let xor_transitions = vec![
            FeatureTransition { before: vec![1, 0, 0], action: 0, after: vec![1, 0, 0] },
            FeatureTransition { before: vec![1, 1, 1], action: 0, after: vec![1, 1, 1] },
            FeatureTransition { before: vec![1, 0, 1], action: 0, after: vec![2, 0, 1] },
            FeatureTransition { before: vec![1, 1, 0], action: 0, after: vec![2, 1, 0] },
        ];
        let mut xor_rev = xor_transitions.clone();
        xor_rev.reverse();
        let xor_rot = vec![
            xor_transitions[2].clone(),
            xor_transitions[0].clone(),
            xor_transitions[3].clone(),
            xor_transitions[1].clone(),
        ];

        let mut xor_splitter = CegarSplitter::new(0);
        let (splits, final_c, history) = xor_splitter.refine_until_consistent(&xor_transitions, 6);
        assert_eq!(splits, 2, "XOR coupled predicates must resolve in exactly 2 splits");
        assert_eq!(final_c, 0, "witness-pair fallback must eliminate all XOR contradictions");
        assert!(history.last().unwrap() > history.first().unwrap());

        let mut xor_splitter_rev = CegarSplitter::new(0);
        xor_splitter_rev.refine_until_consistent(&xor_rev, 6);
        let mut xor_splitter_rot = CegarSplitter::new(0);
        xor_splitter_rot.refine_until_consistent(&xor_rot, 6);
        assert_eq!(
            xor_splitter.predicates(),
            xor_splitter_rev.predicates(),
            "CEGAR witness-pair fallback must be 100% invariant to reversed transition order"
        );
        assert_eq!(
            xor_splitter.predicates(),
            xor_splitter_rot.predicates(),
            "CEGAR witness-pair fallback must be 100% invariant to arbitrary transition permutations"
        );

        // 3. Compile learned CEGAR splitter to 16-byte GPU QuotientTree and verify exact parity
        //    AND zero out-of-range / gap base-value aliasing!
        assert_eq!(std::mem::size_of::<QuotientNodeGpu>(), 16);
        let tree = xor_splitter.to_quotient_tree(&[1, 3]);
        let c00 = tree.eval_sample(&[1, 0, 0]);
        let c01 = tree.eval_sample(&[1, 0, 1]);
        let c10 = tree.eval_sample(&[1, 1, 0]);
        let c11 = tree.eval_sample(&[1, 1, 1]);
        let distinct: BTreeSet<u32> = [c00, c01, c10, c11].into_iter().collect();
        assert_eq!(distinct.len(), 4, "compiled GPU QuotientTree must separate all 4 XOR quadrants");
        assert!(!distinct.contains(&INF_U32));

        // Out-of-range (<1, >3) and gap (2) MUST return INF_U32 (zero silent aliasing!)
        assert_eq!(tree.eval_sample(&[0, 0, 0]), INF_U32);
        assert_eq!(tree.eval_sample(&[-5, 1, 1]), INF_U32);
        assert_eq!(tree.eval_sample(&[2, 0, 1]), INF_U32);
        assert_eq!(tree.eval_sample(&[99, 1, 0]), INF_U32);

        // Predicate-only tree generalizes to unseen base values cleanly
        let p_distinct: BTreeSet<u32> = [
            tree.eval_predicates(&[99, 0, 0]),
            tree.eval_predicates(&[99, 0, 1]),
            tree.eval_predicates(&[99, 1, 0]),
            tree.eval_predicates(&[99, 1, 1]),
        ]
        .into_iter()
        .collect();
        assert_eq!(p_distinct.len(), 4);

        // Bounded blow-up check: > MAX_QUOTIENT_PREDS predicates is cleanly rejected
        let mut huge_splitter = CegarSplitter::new(0);
        for p in 0..(MAX_QUOTIENT_PREDS + 1) {
            huge_splitter.predicates.push((p + 1, 1));
        }
        assert!(huge_splitter.try_to_quotient_tree(&[0, 1]).is_err());
    }
}
