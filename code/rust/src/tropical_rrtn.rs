//! Pure-Discrete Order-Preserving `1`-Lipschitz Tropical Max-Plus / Min-Plus / Coupled
//! Recurrent Relational Transformation Network (Tropical RRTN) for `@cluesurf/link`.
//!
//! Hard invariants:
//! - 100% pure discrete integer arithmetic (`i128` / `u128` / `u64` / `usize`).
//! - Zero floating-point types or literals, zero random numbers, zero wall clocks,
//!   zero external crate dependencies (`BTreeMap`/`BTreeSet`/`BinaryHeap` exclusively).
//! - Exact order-preserving directed Lawvere `1`-Lipschitzness AND symmetric `L_inf` `1`-Lipschitzness
//!   across `MaxPlus`, `MinPlus`, and `Coupled` channel modes, arbitrary weight tensors, gated
//!   message passing, associative Lawvere memory convolution, and arbitrary depths `T >= 1`:
//!     `d_Law(F^T(H), F^T(H')) <= d_Law(H, H')`
//!     `||F^T(H) - F^T(H')||_inf <= ||H - H'||_inf`
//! - Adaptive-depth fixed-point halting when `H_{t+1} == H_t`.
//! - Constant description length `B_dl` and parameter count strictly independent of graph size `N`.
//! - Exact integer Bellman-Ford shortest-path relaxation and `100%` admissible A* search guidance.

use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap};

use crate::vm::{elias_gamma_non_neg_bits, elias_gamma_signed_bits};

// ---------------------------------------------------------------------------
// 1. Exact Integer, Symmetric L_inf & Directed Lawvere Metric Primitives
// ---------------------------------------------------------------------------

/// Exact mathematical floor division `floor(a / m)` for strictly positive divisor `m > 0`.
/// Monotone (`a <= b => floor_div(a, m) <= floor_div(b, m)`) and translation-equivariant
/// (`floor_div(a + k * m, m) == floor_div(a, m) + k`), making `floor_div(x_1 + ... + x_m, m)`
/// exact order-preserving Lawvere `1`-Lipschitz for all integers.
#[inline]
pub fn floor_div_i128(a: i128, m: i128) -> i128 {
    assert!(m > 0, "floor_div_i128 requires positive divisor, got {m}");
    a.div_euclid(m)
}

#[inline]
pub fn sign_i128(v: i128) -> i128 {
    if v < 0 {
        -1
    } else if v > 0 {
        1
    } else {
        0
    }
}

/// Exact integer `L_inf` norm `max_k |v[k]|`.
pub fn linf_norm(v: &[i128]) -> u128 {
    let mut best = 0u128;
    for &x in v {
        let a = x.unsigned_abs();
        if a > best {
            best = a;
        }
    }
    best
}

/// Exact symmetric integer `L_inf` distance `max_k |a[k] - b[k]|`.
pub fn linf_distance(a: &[i128], b: &[i128]) -> u128 {
    let len = a.len().max(b.len());
    let mut best = 0u128;
    for k in 0..len {
        let va = a.get(k).copied().unwrap_or(0);
        let vb = b.get(k).copied().unwrap_or(0);
        let diff = va.abs_diff(vb);
        if diff > best {
            best = diff;
        }
    }
    best
}

/// Exact symmetric matrix `L_inf` distance `max_{i, k} |A[i][k] - B[i][k]|`.
pub fn matrix_linf_distance(a: &[Vec<i128>], b: &[Vec<i128>]) -> u128 {
    assert_eq!(a.len(), b.len(), "Matrix row count mismatch");
    let mut best = 0u128;
    for (row_a, row_b) in a.iter().zip(b.iter()) {
        let d = linf_distance(row_a, row_b);
        if d > best {
            best = d;
        }
    }
    best
}

/// Exact directed Lawvere internal-Hom quasimetric over `Z^d`:
///   `d_Law(src, dst) = max_k max(0, dst[k] - src[k])`.
///
/// Satisfies:
/// 1. `d_Law(x, x) = 0`.
/// 2. `d_Law(x, z) <= d_Law(x, y) + d_Law(y, z)` (exact triangle inequality).
/// 3. `max(d_Law(x, y), d_Law(y, x)) == ||x - y||_inf`.
pub fn lawvere_directed_distance(src: &[i128], dst: &[i128]) -> u128 {
    let len = src.len().max(dst.len());
    let mut best = 0u128;
    for k in 0..len {
        let s = src.get(k).copied().unwrap_or(0);
        let d = dst.get(k).copied().unwrap_or(0);
        if d > s {
            let gap = d.abs_diff(s);
            if gap > best {
                best = gap;
            }
        }
    }
    best
}

/// Exact matrix directed Lawvere quasimetric:
///   `d_Law(A, B) = max_{i, k} max(0, B[i][k] - A[i][k])`.
pub fn matrix_lawvere_directed_distance(src: &[Vec<i128>], dst: &[Vec<i128>]) -> u128 {
    assert_eq!(src.len(), dst.len(), "Matrix row count mismatch");
    let mut best = 0u128;
    for (row_s, row_d) in src.iter().zip(dst.iter()) {
        let d = lawvere_directed_distance(row_s, row_d);
        if d > best {
            best = d;
        }
    }
    best
}

/// Extended discrete cost quantale `N U {inf}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiscreteCost {
    Finite(u128),
    Inf,
}

impl DiscreteCost {
    pub const ZERO: Self = Self::Finite(0);

    #[inline]
    pub const fn is_finite(self) -> bool {
        matches!(self, Self::Finite(_))
    }

    #[inline]
    pub const fn finite_or(self, fallback: u128) -> u128 {
        match self {
            Self::Finite(v) => v,
            Self::Inf => fallback,
        }
    }

    #[inline]
    pub const fn add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => match a.checked_add(b) {
                Some(sum) => Self::Finite(sum),
                None => Self::Inf,
            },
            _ => Self::Inf,
        }
    }

    #[inline]
    pub const fn monus(self, other: Self) -> Self {
        match (self, other) {
            (_, Self::Inf) => Self::Finite(0),
            (Self::Inf, Self::Finite(_)) => Self::Inf,
            (Self::Finite(a), Self::Finite(b)) => {
                if a <= b {
                    Self::Finite(0)
                } else {
                    Self::Finite(a - b)
                }
            }
        }
    }
}

impl Ord for DiscreteCost {
    fn cmp(&self, other: &Self) -> Ordering {
        match (self, other) {
            (Self::Finite(a), Self::Finite(b)) => a.cmp(b),
            (Self::Finite(_), Self::Inf) => Ordering::Less,
            (Self::Inf, Self::Finite(_)) => Ordering::Greater,
            (Self::Inf, Self::Inf) => Ordering::Equal,
        }
    }
}

impl PartialOrd for DiscreteCost {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn pad_or_truncate(v: &[i128], dim: usize) -> Vec<i128> {
    let mut out = Vec::with_capacity(dim);
    for k in 0..dim {
        out.push(v.get(k).copied().unwrap_or(0));
    }
    out
}

// ---------------------------------------------------------------------------
// 2. Unified Sparse Relational Workspace Graph & Lawvere Associative Memory
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkspaceNodeRole {
    State,
    Goal,
    Rule,
    Program,
    Memory,
    Residual,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceNode {
    pub id: String,
    pub role: WorkspaceNodeRole,
    pub features: Vec<i128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WorkspaceEdge {
    pub src: usize,
    pub dst: usize,
    pub edge_type: usize,
    pub weight: i128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelationalWorkspaceGraph {
    pub nodes: Vec<WorkspaceNode>,
    pub edges: Vec<WorkspaceEdge>,
    pub goal_node_index: Option<usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssociativeMemoryEntry {
    pub id: String,
    pub embedding: Vec<i128>,
    pub payload: Vec<i128>,
    pub solved_cost: DiscreteCost,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssociativeMemoryRetrieval {
    pub entry_id: String,
    pub distance: u128,
    pub solved_cost: DiscreteCost,
}

/// Dual Lawvere-enriched associative memory inf/sup convolution outputs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TropicalMemoryMessages {
    pub min_msg: Vec<i128>,
    pub max_msg: Vec<i128>,
}

/// Validates node indices, goal index, and edge types fail-closed.
pub fn validate_workspace_graph(
    graph: &RelationalWorkspaceGraph,
    num_edge_types: Option<usize>,
) -> Result<(), String> {
    let n = graph.nodes.len();
    if let Some(g) = graph.goal_node_index {
        if g >= n {
            return Err(format!("goal_node_index {g} out of bounds for {n} nodes"));
        }
    }
    for (idx, e) in graph.edges.iter().enumerate() {
        if e.src >= n || e.dst >= n {
            return Err(format!(
                "edge {idx} endpoint out of bounds: {} -> {} (N={n})",
                e.src, e.dst
            ));
        }
        if let Some(max_t) = num_edge_types {
            if e.edge_type >= max_t {
                return Err(format!(
                    "edge {idx} edge_type {} out of range (num_edge_types={max_t})",
                    e.edge_type
                ));
            }
        }
    }
    Ok(())
}

/// Deterministic top-`k` associative memory retrieval ranked by exact integer `L_inf` distance,
/// then solved cost, then lexicographic `entry_id`.
pub fn retrieve_top_k_memory(
    query: &[i128],
    bank: &[AssociativeMemoryEntry],
    k: usize,
) -> Vec<AssociativeMemoryRetrieval> {
    if k == 0 || bank.is_empty() {
        return Vec::new();
    }
    let mut scored: Vec<AssociativeMemoryRetrieval> = bank
        .iter()
        .map(|entry| AssociativeMemoryRetrieval {
            entry_id: entry.id.clone(),
            distance: linf_distance(query, &entry.embedding),
            solved_cost: entry.solved_cost,
        })
        .collect();
    scored.sort_by(|a, b| {
        a.distance
            .cmp(&b.distance)
            .then_with(|| a.solved_cost.cmp(&b.solved_cost))
            .then_with(|| a.entry_id.cmp(&b.entry_id))
    });
    scored.truncate(k);
    scored
}

/// Exact order-preserving Lawvere-enriched associative memory inf/sup convolution:
///   `min_msg[k](q) = min_{m in bank} ( d_Law(m.embedding, q) + m.payload[k] )`
///   `max_msg[k](q) = max_{m in bank} ( m.payload[k] - d_Law(q, m.embedding) )`
///
/// By the triangle inequality of the directed Lawvere quasimetric `d_Law`, BOTH channels are
/// provably order-preserving directed Lawvere `1`-Lipschitz AND symmetric `L_inf` `1`-Lipschitz
/// with exact payload recovery at `q == m.embedding`.
pub fn tropical_associative_lawvere_convolution(
    query: &[i128],
    bank: &[AssociativeMemoryEntry],
    dim: usize,
) -> Option<TropicalMemoryMessages> {
    if bank.is_empty() {
        return None;
    }
    let mut min_msg = vec![0i128; dim];
    let mut max_msg = vec![0i128; dim];

    for (idx, entry) in bank.iter().enumerate() {
        let d_in = lawvere_directed_distance(&entry.embedding, query).min(i128::MAX as u128) as i128;
        let d_out = lawvere_directed_distance(query, &entry.embedding).min(i128::MAX as u128) as i128;
        if idx == 0 {
            for k in 0..dim {
                let pay = entry.payload.get(k).copied().unwrap_or(0);
                min_msg[k] = pay.saturating_add(d_in);
                max_msg[k] = pay.saturating_sub(d_out);
            }
        } else {
            for k in 0..dim {
                let pay = entry.payload.get(k).copied().unwrap_or(0);
                let cand_min = pay.saturating_add(d_in);
                let cand_max = pay.saturating_sub(d_out);
                if cand_min < min_msg[k] {
                    min_msg[k] = cand_min;
                }
                if cand_max > max_msg[k] {
                    max_msg[k] = cand_max;
                }
            }
        }
    }

    Some(TropicalMemoryMessages { min_msg, max_msg })
}

// ---------------------------------------------------------------------------
// 3. Tropical Max-Plus / Min-Plus Linear Operators, Weights & Constant B_dl
// ---------------------------------------------------------------------------

/// Exact tropical max-plus matrix-vector product with additive bias:
///   `(W (x) x (+) b)_i = max_{j: W[i][j] = Some(w)} (w + x[j]) + b[i]`
/// Exact order-preserving Lawvere `1`-Lipschitz and symmetric `L_inf` `1`-Lipschitz for all `W, b`.
pub fn tropical_max_plus_linear(
    matrix: &[Vec<Option<i128>>],
    x: &[i128],
    bias: Option<&[i128]>,
) -> Vec<i128> {
    let mut out = Vec::with_capacity(matrix.len());
    for (i, row) in matrix.iter().enumerate() {
        let b = bias.and_then(|bv| bv.get(i).copied()).unwrap_or(0);
        let mut active = false;
        let mut acc = 0i128;
        for (j, entry) in row.iter().enumerate() {
            if let Some(w) = *entry {
                let cand = w.saturating_add(x.get(j).copied().unwrap_or(0));
                if !active || cand > acc {
                    acc = cand;
                    active = true;
                }
            }
        }
        out.push(if active { acc.saturating_add(b) } else { b });
    }
    out
}

/// Exact tropical min-plus matrix-vector product with additive bias:
///   `(W (x)_min x (+) b)_i = min_{j: W[i][j] = Some(w)} (w + x[j]) + b[i]`
/// Exact order-preserving Lawvere `1`-Lipschitz and symmetric `L_inf` `1`-Lipschitz for all `W, b`.
pub fn tropical_min_plus_linear(
    matrix: &[Vec<Option<i128>>],
    x: &[i128],
    bias: Option<&[i128]>,
) -> Vec<i128> {
    let mut out = Vec::with_capacity(matrix.len());
    for (i, row) in matrix.iter().enumerate() {
        let b = bias.and_then(|bv| bv.get(i).copied()).unwrap_or(0);
        let mut active = false;
        let mut acc = 0i128;
        for (j, entry) in row.iter().enumerate() {
            if let Some(w) = *entry {
                let cand = w.saturating_add(x.get(j).copied().unwrap_or(0));
                if !active || cand < acc {
                    acc = cand;
                    active = true;
                }
            }
        }
        out.push(if active { acc.saturating_add(b) } else { b });
    }
    out
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TropicalChannelMode {
    MinPlus,
    MaxPlus,
    Coupled,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TropicalRrtnConfig {
    pub dim: usize,
    pub num_edge_types: usize,
    pub channel_mode: TropicalChannelMode,
    pub value_bound: i128,
    pub weight_bound: i128,
    pub dist_channels: usize,
    pub dist_scale_den: i128,
    pub residual_average: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TropicalRrtnWeights {
    pub config: TropicalRrtnConfig,
    pub self_matrix: Vec<Vec<Option<i128>>>,
    pub self_bias: Vec<i128>,
    pub query_weights: Vec<Vec<Option<i128>>>,
    pub msg_min_matrix: Vec<Vec<Vec<Option<i128>>>>,
    pub msg_min_bias: Vec<Vec<i128>>,
    pub msg_max_matrix: Vec<Vec<Vec<Option<i128>>>>,
    pub msg_max_bias: Vec<Vec<i128>>,
    pub gate_min_bias: Vec<Vec<Option<i128>>>,
    pub gate_max_bias: Vec<Vec<Option<i128>>>,
    pub dist_matrix: Vec<Vec<i128>>,
    pub action_sign_weights: Vec<Vec<i128>>,
    pub action_gap_weights: Vec<Vec<i128>>,
    pub action_tropical_weights: Vec<Vec<i128>>,
    pub action_edge_bias: Vec<i128>,
    pub action_dist_progress_weight: i128,
    pub action_step_cost_weight: i128,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RrtnDescriptionLengthReport {
    pub total_bits: u64,
    pub header_bits: u64,
    pub block_bits: u64,
    pub distance_head_bits: u64,
    pub action_head_bits: u64,
    pub parameter_count: u64,
    pub active_parameter_count: u64,
}

#[inline]
const fn optional_signed_bits(v: Option<i128>) -> u64 {
    match v {
        None => 1,
        Some(val) => 1 + elias_gamma_signed_bits(val),
    }
}

/// Exact prefix-free Elias-gamma description length `B_dl` (in bits) for `TropicalRrtnWeights`.
/// Depends solely on constant architecture parameters (`dim`, `num_edge_types`, `dist_channels`)
/// and weight magnitudes — strictly independent of workspace graph size `N`.
pub fn rrtn_description_length_report(weights: &TropicalRrtnWeights) -> RrtnDescriptionLengthReport {
    let cfg = &weights.config;
    let header_bits = elias_gamma_non_neg_bits(cfg.dim as u128)
        + elias_gamma_non_neg_bits(cfg.num_edge_types as u128)
        + 2
        + 1
        + elias_gamma_non_neg_bits(cfg.value_bound.unsigned_abs())
        + elias_gamma_non_neg_bits(cfg.weight_bound.unsigned_abs())
        + elias_gamma_non_neg_bits(cfg.dist_channels as u128)
        + elias_gamma_non_neg_bits(cfg.dist_scale_den.unsigned_abs());

    let mut block_bits = 0u64;
    let mut distance_head_bits = 0u64;
    let mut action_head_bits = 0u64;
    let mut parameter_count = 0u64;
    let mut active_parameter_count = 0u64;

    fn count_opt(v: Option<i128>, parameter_count: &mut u64, active_parameter_count: &mut u64) -> u64 {
        *parameter_count += 1;
        if v.is_some() {
            *active_parameter_count += 1;
        }
        optional_signed_bits(v)
    }

    fn count_dense(v: i128, parameter_count: &mut u64, active_parameter_count: &mut u64) -> u64 {
        *parameter_count += 1;
        if v != 0 {
            *active_parameter_count += 1;
        }
        elias_gamma_signed_bits(v)
    }

    for row in &weights.self_matrix {
        for &v in row {
            block_bits += count_opt(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for &v in &weights.self_bias {
        block_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
    }
    for row in &weights.query_weights {
        for &v in row {
            block_bits += count_opt(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for mat in &weights.msg_min_matrix {
        for row in mat {
            for &v in row {
                block_bits += count_opt(v, &mut parameter_count, &mut active_parameter_count);
            }
        }
    }
    for row in &weights.msg_min_bias {
        for &v in row {
            block_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for mat in &weights.msg_max_matrix {
        for row in mat {
            for &v in row {
                block_bits += count_opt(v, &mut parameter_count, &mut active_parameter_count);
            }
        }
    }
    for row in &weights.msg_max_bias {
        for &v in row {
            block_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for row in &weights.gate_min_bias {
        for &v in row {
            block_bits += count_opt(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for row in &weights.gate_max_bias {
        for &v in row {
            block_bits += count_opt(v, &mut parameter_count, &mut active_parameter_count);
        }
    }

    for row in &weights.dist_matrix {
        for &v in row {
            distance_head_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
        }
    }

    for row in &weights.action_sign_weights {
        for &v in row {
            action_head_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for row in &weights.action_gap_weights {
        for &v in row {
            action_head_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for row in &weights.action_tropical_weights {
        for &v in row {
            action_head_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
        }
    }
    for &v in &weights.action_edge_bias {
        action_head_bits += count_dense(v, &mut parameter_count, &mut active_parameter_count);
    }
    action_head_bits += count_dense(
        weights.action_dist_progress_weight,
        &mut parameter_count,
        &mut active_parameter_count,
    );
    action_head_bits += count_dense(
        weights.action_step_cost_weight,
        &mut parameter_count,
        &mut active_parameter_count,
    );

    let total_bits = header_bits + block_bits + distance_head_bits + action_head_bits;
    RrtnDescriptionLengthReport {
        total_bits,
        header_bits,
        block_bits,
        distance_head_bits,
        action_head_bits,
        parameter_count,
        active_parameter_count,
    }
}

pub fn rrtn_description_bits(weights: &TropicalRrtnWeights) -> u64 {
    rrtn_description_length_report(weights).total_bits
}

fn make_identity_tropical_matrix(dim: usize) -> Vec<Vec<Option<i128>>> {
    (0..dim)
        .map(|i| (0..dim).map(|j| if i == j { Some(0) } else { None }).collect())
        .collect()
}

/// Creates an uninformed (zero-heuristic, identity-propagating) `TropicalRrtnWeights`.
pub fn create_default_tropical_rrtn_weights(
    dim: usize,
    num_edge_types: usize,
    channel_mode: TropicalChannelMode,
) -> TropicalRrtnWeights {
    assert!(dim > 0, "TropicalRrtn dim must be positive");
    assert!(
        num_edge_types > 0,
        "TropicalRrtn num_edge_types must be positive"
    );
    let dist_channels = dim * 4;
    let config = TropicalRrtnConfig {
        dim,
        num_edge_types,
        channel_mode,
        value_bound: 1_000_000,
        weight_bound: 64,
        dist_channels,
        dist_scale_den: 1,
        residual_average: false,
    };

    let id_mat = make_identity_tropical_matrix(dim);
    let zero_vec = vec![0i128; dim];
    let null_vec = vec![None; dim];

    TropicalRrtnWeights {
        config,
        self_matrix: id_mat.clone(),
        self_bias: zero_vec.clone(),
        query_weights: vec![vec![Some(0); dim]; num_edge_types],
        msg_min_matrix: vec![id_mat.clone(); num_edge_types],
        msg_min_bias: vec![zero_vec.clone(); num_edge_types],
        msg_max_matrix: vec![id_mat; num_edge_types],
        msg_max_bias: vec![zero_vec.clone(); num_edge_types],
        gate_min_bias: vec![null_vec.clone(); num_edge_types],
        gate_max_bias: vec![null_vec; num_edge_types],
        dist_matrix: vec![zero_vec.clone(); dist_channels],
        action_sign_weights: vec![zero_vec.clone(); num_edge_types],
        action_gap_weights: vec![zero_vec.clone(); num_edge_types],
        action_tropical_weights: vec![zero_vec; num_edge_types],
        action_edge_bias: vec![0i128; num_edge_types],
        action_dist_progress_weight: 0,
        action_step_cost_weight: 0,
    }
}

/// Exact Bellman-Ford shortest-path instantiation of `TropicalRrtnWeights`:
///   `d_i^{(t+1)} = min(d_i^{(t)}, min_{(j -> i, w)} (d_j^{(t)} + w))`.
pub fn create_bellman_ford_tropical_rrtn_weights(
    dim: usize,
    num_edge_types: usize,
    value_bound: i128,
) -> TropicalRrtnWeights {
    let mut w = create_default_tropical_rrtn_weights(
        dim,
        num_edge_types,
        TropicalChannelMode::MinPlus,
    );
    w.config.value_bound = value_bound;
    w.config.dist_channels = dim;
    w.dist_matrix = vec![vec![0i128; dim]; dim];
    w.query_weights = vec![vec![None; dim]; num_edge_types];
    w
}

// ---------------------------------------------------------------------------
// 4. Lawvere-Yoneda Admissible Distance, Subgoal Midpoint & Action Priority
// ---------------------------------------------------------------------------

/// Exact Lawvere-Yoneda internal-Hom lower-bound distance over tropical embeddings:
///   `d_hat(s, g) = max_k (goal_embed[k] monus state_embed[k])`.
///
/// Guaranteed for ALL embeddings in `Z^d`:
/// - Non-negativity (`>= 0`), zero self-distance (`d_hat(g, g) = 0`),
/// - Exact triangle inequality (`d_hat(u, v) <= d_hat(u, w) + d_hat(w, v)`),
/// - Admissibility whenever every edge `(u -> v, c)` satisfies `phi(v)[k] - phi(u)[k] <= c`.
#[inline]
pub fn predict_admissible_lower_bound(state_embed: &[i128], goal_embed: &[i128]) -> DiscreteCost {
    DiscreteCost::Finite(lawvere_directed_distance(state_embed, goal_embed))
}

/// Projects raw node features into the learned Lawvere potential space:
///   `phi_c(x) = floor( (sum_j dist_matrix[c][j] * x[j]) / dist_scale_den )`.
pub fn project_distance_potential(features: &[i128], weights: &TropicalRrtnWeights) -> Vec<i128> {
    let den = weights.config.dist_scale_den;
    assert!(den > 0, "dist_scale_den must be strictly positive");
    let mut out = Vec::with_capacity(weights.dist_matrix.len());
    for row in &weights.dist_matrix {
        let mut acc = 0i128;
        for (j, &w) in row.iter().enumerate() {
            if w != 0 {
                let f = features.get(j).copied().unwrap_or(0);
                acc = acc.saturating_add(w.saturating_mul(f));
            }
        }
        out.push(if den == 1 {
            acc
        } else {
            floor_div_i128(acc, den)
        });
    }
    out
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubgoalCandidate {
    pub id: String,
    pub embedding: Vec<i128>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SubgoalMidpointProposal {
    pub candidate_id: String,
    pub candidate_index: usize,
    pub dist_start_to_mid: DiscreteCost,
    pub dist_mid_to_goal: DiscreteCost,
    pub total_split_cost: DiscreteCost,
    pub balance_imbalance: u128,
}

/// Proposes deterministic recursive subgoal midpoint `argmin_u (d_hat(s, u) + d_hat(u, g))`,
/// breaking ties by minimum balance imbalance `|d_hat(s, u) - d_hat(u, g)|` then `candidate_id`.
pub fn propose_subgoal_midpoint(
    candidates: &[SubgoalCandidate],
    start_embed: &[i128],
    goal_embed: &[i128],
) -> Option<SubgoalMidpointProposal> {
    let mut best: Option<SubgoalMidpointProposal> = None;
    for (idx, cand) in candidates.iter().enumerate() {
        let d_su = predict_admissible_lower_bound(start_embed, &cand.embedding);
        let d_ug = predict_admissible_lower_bound(&cand.embedding, goal_embed);
        let total = d_su.add(d_ug);
        let imb = match (d_su, d_ug) {
            (DiscreteCost::Finite(a), DiscreteCost::Finite(b)) => a.abs_diff(b),
            _ => 0,
        };
        let prop = SubgoalMidpointProposal {
            candidate_id: cand.id.clone(),
            candidate_index: idx,
            dist_start_to_mid: d_su,
            dist_mid_to_goal: d_ug,
            total_split_cost: total,
            balance_imbalance: imb,
        };
        let take = match &best {
            None => true,
            Some(cur) => match prop.total_split_cost.cmp(&cur.total_split_cost) {
                Ordering::Less => true,
                Ordering::Greater => false,
                Ordering::Equal => match prop.balance_imbalance.cmp(&cur.balance_imbalance) {
                    Ordering::Less => true,
                    Ordering::Greater => false,
                    Ordering::Equal => prop.candidate_id < cur.candidate_id,
                },
            },
        };
        if take {
            best = Some(prop);
        }
    }
    best
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CandidateActionInput {
    pub id: String,
    pub edge_type: usize,
    pub next_embed: Vec<i128>,
    pub step_cost: i128,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ScoredCandidateAction {
    pub id: String,
    pub edge_type: usize,
    pub score: i128,
    pub dist_progress: i128,
    pub tropical_term: i128,
    pub tropical_active_coord: usize,
}

/// Deterministic integer scoring of candidate outgoing transitions combining Lawvere distance
/// progress, coordinate alignment, gap reduction, and tropical max-plus action matching.
pub fn score_candidate_actions(
    weights: &TropicalRrtnWeights,
    state_embed: &[i128],
    goal_embed: &[i128],
    candidates: &[CandidateActionInput],
) -> Vec<ScoredCandidateAction> {
    validate_tropical_rrtn_weights(weights);
    let dim = weights.config.dim;
    let num_edge_types = weights.config.num_edge_types;
    let state_pot = project_distance_potential(state_embed, weights);
    let goal_pot = project_distance_potential(goal_embed, weights);
    let base_dist = predict_admissible_lower_bound(&state_pot, &goal_pot)
        .finite_or(0)
        .min(i128::MAX as u128) as i128;

    let mut scored = Vec::with_capacity(candidates.len());
    for cand in candidates {
        let r = cand.edge_type % num_edge_types;
        let next_pot = project_distance_potential(&cand.next_embed, weights);
        let next_dist = predict_admissible_lower_bound(&next_pot, &goal_pot)
            .finite_or(base_dist as u128)
            .min(i128::MAX as u128) as i128;
        let dist_progress = base_dist.saturating_sub(cand.step_cost.saturating_add(next_dist));

        let sign_row = &weights.action_sign_weights[r];
        let gap_row = &weights.action_gap_weights[r];
        let trop_row = &weights.action_tropical_weights[r];

        let mut linear_score = weights.action_edge_bias[r]
            .saturating_add(weights.action_dist_progress_weight.saturating_mul(dist_progress))
            .saturating_sub(weights.action_step_cost_weight.saturating_mul(cand.step_cost));

        let mut trop_active = 0usize;
        let mut trop_best = 0i128;
        let mut has_trop = false;

        for k in 0..dim {
            let s_k = state_embed.get(k).copied().unwrap_or(0);
            let g_k = goal_embed.get(k).copied().unwrap_or(0);
            let n_k = cand.next_embed.get(k).copied().unwrap_or(0);
            let step_delta = n_k.saturating_sub(s_k);
            let goal_delta = g_k.saturating_sub(s_k);

            let align = sign_i128(step_delta) * sign_i128(goal_delta);
            // Overflow-free exact absolute gap difference across full i128::MIN..=i128::MAX
            let dist_before = g_k.abs_diff(s_k);
            let dist_after = g_k.abs_diff(n_k);
            let gap_reduce = if dist_before >= dist_after {
                (dist_before - dist_after).min(i128::MAX as u128) as i128
            } else {
                -((dist_after - dist_before).min(i128::MAX as u128) as i128)
            };
            let clamped_gap = gap_reduce.clamp(-8, 8);

            linear_score = linear_score
                .saturating_add(sign_row[k].saturating_mul(align))
                .saturating_add(gap_row[k].saturating_mul(clamped_gap));

            let clamped_step = step_delta.clamp(-8, 8);
            let trop_cand =
                trop_row[k].saturating_add(clamped_step.saturating_mul(sign_i128(goal_delta)));
            if !has_trop || trop_cand > trop_best {
                trop_best = trop_cand;
                trop_active = k;
                has_trop = true;
            }
        }

        let total_score = linear_score.saturating_add(if has_trop { trop_best } else { 0 });
        scored.push(ScoredCandidateAction {
            id: cand.id.clone(),
            edge_type: cand.edge_type,
            score: total_score,
            dist_progress,
            tropical_term: if has_trop { trop_best } else { 0 },
            tropical_active_coord: trop_active,
        });
    }

    scored.sort_by(|a, b| b.score.cmp(&a.score).then_with(|| a.id.cmp(&b.id)));
    scored
}

// ---------------------------------------------------------------------------
// 5. TropicalRrtn Shared Adaptive-Depth Relational Block & Lipschitz Auditor
// ---------------------------------------------------------------------------

/// Validates `TropicalRrtnConfig` structural invariants fail-closed.
pub fn validate_tropical_rrtn_config(cfg: &TropicalRrtnConfig) {
    assert!(
        cfg.dim > 0,
        "TropicalRrtn dim must be positive, got {}",
        cfg.dim
    );
    assert!(
        cfg.num_edge_types > 0,
        "TropicalRrtn num_edge_types must be positive, got {}",
        cfg.num_edge_types
    );
    assert!(
        cfg.dist_scale_den > 0,
        "TropicalRrtn dist_scale_den must be strictly positive, got {}",
        cfg.dist_scale_den
    );
    assert!(
        cfg.value_bound >= 0 && cfg.value_bound < i128::MAX,
        "TropicalRrtn value_bound must satisfy 0 <= value_bound < i128::MAX, got {}",
        cfg.value_bound
    );
    assert!(
        cfg.weight_bound >= 0 && cfg.weight_bound < i128::MAX,
        "TropicalRrtn weight_bound must satisfy 0 <= weight_bound < i128::MAX, got {}",
        cfg.weight_bound
    );
}

/// Validates BOTH `TropicalRrtnConfig` invariants AND exact tensor shapes of `TropicalRrtnWeights`
/// fail-closed at construction/scoring/training boundaries.
pub fn validate_tropical_rrtn_weights(weights: &TropicalRrtnWeights) {
    let cfg = &weights.config;
    validate_tropical_rrtn_config(cfg);
    let dim = cfg.dim;
    let r = cfg.num_edge_types;

    assert_eq!(
        weights.self_matrix.len(),
        dim,
        "TropicalRrtn self_matrix row count {} != dim {dim}",
        weights.self_matrix.len()
    );
    for (i, row) in weights.self_matrix.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn self_matrix[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.self_bias.len(),
        dim,
        "TropicalRrtn self_bias len {} != dim {dim}",
        weights.self_bias.len()
    );
    assert_eq!(
        weights.query_weights.len(),
        r,
        "TropicalRrtn query_weights len {} != num_edge_types {r}",
        weights.query_weights.len()
    );
    for (i, row) in weights.query_weights.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn query_weights[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.msg_min_matrix.len(),
        r,
        "TropicalRrtn msg_min_matrix len {} != num_edge_types {r}",
        weights.msg_min_matrix.len()
    );
    for (e, mat) in weights.msg_min_matrix.iter().enumerate() {
        assert_eq!(
            mat.len(),
            dim,
            "TropicalRrtn msg_min_matrix[{e}] row count {} != dim {dim}",
            mat.len()
        );
        for (i, row) in mat.iter().enumerate() {
            assert_eq!(
                row.len(),
                dim,
                "TropicalRrtn msg_min_matrix[{e}][{i}] len {} != dim {dim}",
                row.len()
            );
        }
    }
    assert_eq!(
        weights.msg_min_bias.len(),
        r,
        "TropicalRrtn msg_min_bias len {} != num_edge_types {r}",
        weights.msg_min_bias.len()
    );
    for (i, row) in weights.msg_min_bias.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn msg_min_bias[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.msg_max_matrix.len(),
        r,
        "TropicalRrtn msg_max_matrix len {} != num_edge_types {r}",
        weights.msg_max_matrix.len()
    );
    for (e, mat) in weights.msg_max_matrix.iter().enumerate() {
        assert_eq!(
            mat.len(),
            dim,
            "TropicalRrtn msg_max_matrix[{e}] row count {} != dim {dim}",
            mat.len()
        );
        for (i, row) in mat.iter().enumerate() {
            assert_eq!(
                row.len(),
                dim,
                "TropicalRrtn msg_max_matrix[{e}][{i}] len {} != dim {dim}",
                row.len()
            );
        }
    }
    assert_eq!(
        weights.msg_max_bias.len(),
        r,
        "TropicalRrtn msg_max_bias len {} != num_edge_types {r}",
        weights.msg_max_bias.len()
    );
    for (i, row) in weights.msg_max_bias.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn msg_max_bias[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.gate_min_bias.len(),
        r,
        "TropicalRrtn gate_min_bias len {} != num_edge_types {r}",
        weights.gate_min_bias.len()
    );
    for (i, row) in weights.gate_min_bias.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn gate_min_bias[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.gate_max_bias.len(),
        r,
        "TropicalRrtn gate_max_bias len {} != num_edge_types {r}",
        weights.gate_max_bias.len()
    );
    for (i, row) in weights.gate_max_bias.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn gate_max_bias[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.dist_matrix.len(),
        cfg.dist_channels,
        "TropicalRrtn dist_matrix row count {} != dist_channels {}",
        weights.dist_matrix.len(),
        cfg.dist_channels
    );
    for (i, row) in weights.dist_matrix.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn dist_matrix[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.action_sign_weights.len(),
        r,
        "TropicalRrtn action_sign_weights len {} != num_edge_types {r}",
        weights.action_sign_weights.len()
    );
    for (i, row) in weights.action_sign_weights.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn action_sign_weights[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.action_gap_weights.len(),
        r,
        "TropicalRrtn action_gap_weights len {} != num_edge_types {r}",
        weights.action_gap_weights.len()
    );
    for (i, row) in weights.action_gap_weights.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn action_gap_weights[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.action_tropical_weights.len(),
        r,
        "TropicalRrtn action_tropical_weights len {} != num_edge_types {r}",
        weights.action_tropical_weights.len()
    );
    for (i, row) in weights.action_tropical_weights.iter().enumerate() {
        assert_eq!(
            row.len(),
            dim,
            "TropicalRrtn action_tropical_weights[{i}] len {} != dim {dim}",
            row.len()
        );
    }
    assert_eq!(
        weights.action_edge_bias.len(),
        r,
        "TropicalRrtn action_edge_bias len {} != num_edge_types {r}",
        weights.action_edge_bias.len()
    );
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TropicalForwardStepTrace {
    pub step: usize,
    pub max_delta_from_prev: u128,
    pub halted_fixed_point: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TropicalForwardResult {
    pub embeddings: Vec<Vec<i128>>,
    pub steps_executed: usize,
    pub halted_fixed_point: bool,
    pub trace: Vec<TropicalForwardStepTrace>,
    pub memory_hits_by_node: Vec<Vec<AssociativeMemoryRetrieval>>,
}

/// Pure-discrete, order-preserving `1`-Lipschitz Tropical Recurrent Relational
/// Transformation Network (`TropicalRrtn`).
#[derive(Clone, Debug)]
pub struct TropicalRrtn {
    weights: TropicalRrtnWeights,
}

impl TropicalRrtn {
    pub fn new(weights: TropicalRrtnWeights) -> Self {
        validate_tropical_rrtn_weights(&weights);
        Self { weights }
    }

    pub fn weights(&self) -> &TropicalRrtnWeights {
        &self.weights
    }

    pub fn description_bits(&self) -> u64 {
        rrtn_description_bits(&self.weights)
    }

    pub fn description_length_report(&self) -> RrtnDescriptionLengthReport {
        rrtn_description_length_report(&self.weights)
    }

    pub fn project_distance_potential(&self, features: &[i128]) -> Vec<i128> {
        project_distance_potential(features, &self.weights)
    }

    pub fn predict_potential_distance(
        &self,
        state_features: &[i128],
        goal_features: &[i128],
    ) -> DiscreteCost {
        predict_admissible_lower_bound(
            &project_distance_potential(state_features, &self.weights),
            &project_distance_potential(goal_features, &self.weights),
        )
    }

    pub fn score_candidate_actions(
        &self,
        state_embed: &[i128],
        goal_embed: &[i128],
        candidates: &[CandidateActionInput],
    ) -> Vec<ScoredCandidateAction> {
        score_candidate_actions(&self.weights, state_embed, goal_embed, candidates)
    }

    /// Executes ONE shared order-preserving tropical relational message-passing step:
    ///   `H_{t+1} = F_theta(H_t, E, G, M_bank)`.
    ///
    /// Every primitive operation (tropical linear maps, exact floor-average compatibility,
    /// additive edge weights, monotone min/max gates `compat + g_bias`, Lawvere associative
    /// memory inf/sup convolution, optional residual average, and symmetric clamping) is
    /// componentwise monotone and shift-sub-equivariant (`F(H + c*1) <= F(H) + c*1` for `c >= 0`),
    /// proving BOTH exact directed Lawvere `1`-Lipschitzness AND symmetric `L_inf` `1`-Lipschitzness
    /// for ALL weight tensors, ALL memory banks, and ALL depths `T >= 1`.
    pub fn forward_step(
        &self,
        embeddings: &[Vec<i128>],
        graph: &RelationalWorkspaceGraph,
        memory_bank: &[AssociativeMemoryEntry],
    ) -> Vec<Vec<i128>> {
        let w = &self.weights;
        let cfg = &w.config;
        let dim = cfg.dim;
        let n = graph.nodes.len();
        assert_eq!(
            embeddings.len(),
            n,
            "Embedding count {} does not match graph node count {n}",
            embeddings.len()
        );

        let mut incoming: Vec<Vec<&WorkspaceEdge>> = vec![Vec::new(); n];
        for e in &graph.edges {
            incoming[e.dst].push(e);
        }

        let goal_vec: Vec<i128> = match graph.goal_node_index {
            Some(g_idx) => pad_or_truncate(&embeddings[g_idx], dim),
            None => vec![0i128; dim],
        };

        let bound = cfg.value_bound;
        let neg_bound = -bound;
        let coupled_min_split = (dim + 1) / 2;
        let mut next_embeddings = Vec::with_capacity(n);

        for i in 0..n {
            let h_i = pad_or_truncate(&embeddings[i], dim);
            let self_min = if cfg.channel_mode == TropicalChannelMode::MaxPlus {
                None
            } else {
                Some(tropical_min_plus_linear(&w.self_matrix, &h_i, Some(&w.self_bias)))
            };
            let self_max = if cfg.channel_mode == TropicalChannelMode::MinPlus {
                None
            } else {
                Some(tropical_max_plus_linear(&w.self_matrix, &h_i, Some(&w.self_bias)))
            };

            let mut has_agg_min = false;
            let mut has_agg_max = false;
            let mut agg_min = vec![0i128; dim];
            let mut agg_max = vec![0i128; dim];

            for edge in &incoming[i] {
                let h_j = pad_or_truncate(&embeddings[edge.src], dim);
                let r = edge.edge_type % cfg.num_edge_types;

                // Order-preserving 1-Lipschitz goal-conditioned compatibility score:
                //   compat = min_k (w_q[r][k] + floor((h_i[k] + h_j[k] + g[k]) / 3))
                let q_row = &w.query_weights[r];
                let mut has_compat = false;
                let mut compat = 0i128;
                for k in 0..dim {
                    if let Some(q_w) = q_row[k] {
                        let sum3 = h_i[k]
                            .saturating_add(h_j[k])
                            .saturating_add(goal_vec[k]);
                        let avg3 = floor_div_i128(sum3, 3);
                        let term = q_w.saturating_add(avg3);
                        if !has_compat || term < compat {
                            compat = term;
                            has_compat = true;
                        }
                    }
                }
                let clamped_compat = if has_compat {
                    Some(compat.clamp(neg_bound, bound))
                } else {
                    None
                };

                if cfg.channel_mode != TropicalChannelMode::MaxPlus {
                    let v_min = tropical_min_plus_linear(
                        &w.msg_min_matrix[r],
                        &h_j,
                        Some(&w.msg_min_bias[r]),
                    );
                    let g_min_row = &w.gate_min_bias[r];
                    for k in 0..dim {
                        let mut msg = v_min[k].saturating_add(edge.weight);
                        if let (Some(cc), Some(gb)) = (clamped_compat, g_min_row[k]) {
                            // Order-preserving min-channel floor gate: max(msg, compat + g_bias)
                            let gate_val = cc.saturating_add(gb);
                            if gate_val > msg {
                                msg = gate_val;
                            }
                        }
                        if !has_agg_min || msg < agg_min[k] {
                            agg_min[k] = msg;
                        }
                    }
                    has_agg_min = true;
                }

                if cfg.channel_mode != TropicalChannelMode::MinPlus {
                    let v_max = tropical_max_plus_linear(
                        &w.msg_max_matrix[r],
                        &h_j,
                        Some(&w.msg_max_bias[r]),
                    );
                    let g_max_row = &w.gate_max_bias[r];
                    for k in 0..dim {
                        let mut msg = v_max[k].saturating_sub(edge.weight);
                        if let (Some(cc), Some(gb)) = (clamped_compat, g_max_row[k]) {
                            // Order-preserving max-channel ceiling gate: min(msg, compat + g_bias)
                            let gate_val = cc.saturating_add(gb);
                            if gate_val < msg {
                                msg = gate_val;
                            }
                        }
                        if !has_agg_max || msg > agg_max[k] {
                            agg_max[k] = msg;
                        }
                    }
                    has_agg_max = true;
                }
            }

            // Exact order-preserving Lawvere associative memory inf/sup convolution
            if let Some(mem_conv) = tropical_associative_lawvere_convolution(&h_i, memory_bank, dim)
            {
                if cfg.channel_mode != TropicalChannelMode::MaxPlus {
                    for k in 0..dim {
                        let mv = mem_conv.min_msg[k];
                        if !has_agg_min || mv < agg_min[k] {
                            agg_min[k] = mv;
                        }
                    }
                    has_agg_min = true;
                }
                if cfg.channel_mode != TropicalChannelMode::MinPlus {
                    for k in 0..dim {
                        let mv = mem_conv.max_msg[k];
                        if !has_agg_max || mv > agg_max[k] {
                            agg_max[k] = mv;
                        }
                    }
                    has_agg_max = true;
                }
            }

            let mut next_row = Vec::with_capacity(dim);
            for k in 0..dim {
                let use_min = cfg.channel_mode == TropicalChannelMode::MinPlus
                    || (cfg.channel_mode == TropicalChannelMode::Coupled && k < coupled_min_split);
                let mut combined = if use_min {
                    let s_val = self_min.as_ref().map(|v| v[k]).unwrap_or(h_i[k]);
                    if has_agg_min {
                        s_val.min(agg_min[k])
                    } else {
                        s_val
                    }
                } else {
                    let s_val = self_max.as_ref().map(|v| v[k]).unwrap_or(h_i[k]);
                    if has_agg_max {
                        s_val.max(agg_max[k])
                    } else {
                        s_val
                    }
                };

                if cfg.residual_average {
                    combined = floor_div_i128(h_i[k].saturating_add(combined), 2);
                }
                next_row.push(combined.clamp(neg_bound, bound));
            }
            next_embeddings.push(next_row);
        }

        next_embeddings
    }

    fn initial_embeddings(&self, graph: &RelationalWorkspaceGraph) -> Vec<Vec<i128>> {
        let dim = self.weights.config.dim;
        let bound = self.weights.config.value_bound;
        let neg_bound = -bound;
        graph
            .nodes
            .iter()
            .map(|node| {
                pad_or_truncate(&node.features, dim)
                    .into_iter()
                    .map(|v| v.clamp(neg_bound, bound))
                    .collect()
            })
            .collect()
    }

    /// Executes exactly `depth` shared steps without early halting.
    pub fn forward_fixed_depth(
        &self,
        graph: &RelationalWorkspaceGraph,
        depth: usize,
        memory_bank: &[AssociativeMemoryEntry],
    ) -> Vec<Vec<i128>> {
        validate_workspace_graph(graph, Some(self.weights.config.num_edge_types))
            .expect("invalid workspace graph");
        let mut cur = self.initial_embeddings(graph);
        for _ in 0..depth {
            cur = self.forward_step(&cur, graph, memory_bank);
        }
        cur
    }

    /// Adaptive-depth execution: runs shared block `t = 1..=max_steps` and halts early
    /// on the exact step where `H_{t+1} == H_t` (fixed point reached).
    pub fn forward_adaptive(
        &self,
        graph: &RelationalWorkspaceGraph,
        max_steps: usize,
        memory_bank: &[AssociativeMemoryEntry],
        top_k_memory_hits: usize,
    ) -> TropicalForwardResult {
        validate_workspace_graph(graph, Some(self.weights.config.num_edge_types))
            .expect("invalid workspace graph");
        let mut cur = self.initial_embeddings(graph);
        let mut trace = Vec::new();
        let mut halted_fixed_point = false;
        let mut steps_executed = 0usize;

        for t in 1..=max_steps {
            let next = self.forward_step(&cur, graph, memory_bank);
            let delta = matrix_linf_distance(&next, &cur);
            let fixed = next == cur;
            steps_executed = t;
            cur = next;
            trace.push(TropicalForwardStepTrace {
                step: t,
                max_delta_from_prev: delta,
                halted_fixed_point: fixed,
            });
            if fixed {
                halted_fixed_point = true;
                break;
            }
        }

        let memory_hits_by_node = cur
            .iter()
            .map(|row| retrieve_top_k_memory(row, memory_bank, top_k_memory_hits))
            .collect();

        TropicalForwardResult {
            embeddings: cur,
            steps_executed,
            halted_fixed_point,
            trace,
            memory_hits_by_node,
        }
    }
}

/// Exhaustive dual symmetric `L_inf` + directed Lawvere `1`-Lipschitz verification report.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LipschitzVerificationReport {
    pub passed: bool,
    pub pairs_tested: usize,
    pub max_depth_tested: usize,
    pub worst_symmetric_input_distance: u128,
    pub worst_symmetric_output_distance: u128,
    pub symmetric_violations: usize,
    pub worst_directed_input_distance: u128,
    pub worst_directed_output_distance: u128,
    pub directed_violations: usize,
}

/// Exhaustively verifies BOTH:
/// 1. Symmetric `L_inf` `1`-Lipschitzness: `||F^t(H) - F^t(H')||_inf <= ||H - H'||_inf`, AND
/// 2. Order-preserving directed Lawvere `1`-Lipschitzness in BOTH orientations:
///    `d_Law(F^t(H), F^t(H')) <= d_Law(H, H')` and `d_Law(F^t(H'), F^t(H)) <= d_Law(H', H)`
/// across all deterministic perturbations and depths `t = 1..=max_depth`.
pub fn verify_exact_one_lipschitz(
    rrtn: &TropicalRrtn,
    base_graph: &RelationalWorkspaceGraph,
    perturbations: &[Vec<Vec<i128>>],
    max_depth: usize,
    memory_bank: &[AssociativeMemoryEntry],
) -> LipschitzVerificationReport {
    let dim = rrtn.weights().config.dim;
    let bound = rrtn.weights().config.value_bound;
    let neg_bound = -bound;

    let base_init = rrtn.initial_embeddings(base_graph);

    let mut pairs_tested = 0usize;
    let mut symmetric_violations = 0usize;
    let mut directed_violations = 0usize;
    let mut worst_sym_in = 0u128;
    let mut worst_sym_out = 0u128;
    let mut worst_dir_in = 0u128;
    let mut worst_dir_out = 0u128;

    for pert in perturbations {
        if pert.len() != base_graph.nodes.len() {
            continue;
        }
        let pert_init: Vec<Vec<i128>> = pert
            .iter()
            .map(|row| {
                pad_or_truncate(row, dim)
                    .into_iter()
                    .map(|v| v.clamp(neg_bound, bound))
                    .collect()
            })
            .collect();

        let sym_in = matrix_linf_distance(&base_init, &pert_init);
        let dir_in_fwd = matrix_lawvere_directed_distance(&base_init, &pert_init);
        let dir_in_rev = matrix_lawvere_directed_distance(&pert_init, &base_init);

        if sym_in > worst_sym_in {
            worst_sym_in = sym_in;
        }
        let dir_in_max = dir_in_fwd.max(dir_in_rev);
        if dir_in_max > worst_dir_in {
            worst_dir_in = dir_in_max;
        }

        let mut cur_base = base_init.clone();
        let mut cur_pert = pert_init;

        for _ in 1..=max_depth {
            cur_base = rrtn.forward_step(&cur_base, base_graph, memory_bank);
            cur_pert = rrtn.forward_step(&cur_pert, base_graph, memory_bank);

            let sym_out = matrix_linf_distance(&cur_base, &cur_pert);
            let dir_out_fwd = matrix_lawvere_directed_distance(&cur_base, &cur_pert);
            let dir_out_rev = matrix_lawvere_directed_distance(&cur_pert, &cur_base);

            if sym_out > worst_sym_out {
                worst_sym_out = sym_out;
            }
            let dir_out_max = dir_out_fwd.max(dir_out_rev);
            if dir_out_max > worst_dir_out {
                worst_dir_out = dir_out_max;
            }

            pairs_tested += 1;
            if sym_out > sym_in {
                symmetric_violations += 1;
            }
            if dir_out_fwd > dir_in_fwd || dir_out_rev > dir_in_rev {
                directed_violations += 1;
            }
        }
    }

    LipschitzVerificationReport {
        passed: symmetric_violations == 0 && directed_violations == 0,
        pairs_tested,
        max_depth_tested: max_depth,
        worst_symmetric_input_distance: worst_sym_in,
        worst_symmetric_output_distance: worst_sym_out,
        symmetric_violations,
        worst_directed_input_distance: worst_dir_in,
        worst_directed_output_distance: worst_dir_out,
        directed_violations,
    }
}

// ---------------------------------------------------------------------------
// 6. Exact Integer Bellman-Ford Relaxation & 100% Admissible Guided A* Search
// ---------------------------------------------------------------------------

/// Directed weighted discrete search problem with integer node feature embeddings.
#[derive(Clone, Debug)]
pub struct WeightedGraphProblem {
    pub num_nodes: usize,
    pub start: usize,
    pub goal: usize,
    pub node_features: Vec<Vec<i128>>,
    /// Forward adjacency list: `edges[u]` holds `(dst, edge_type, step_cost)`.
    pub edges: Vec<Vec<(usize, usize, u64)>>,
    pub max_expansions: u64,
}

impl WeightedGraphProblem {
    pub fn new(
        num_nodes: usize,
        start: usize,
        goal: usize,
        node_features: Vec<Vec<i128>>,
        max_expansions: u64,
    ) -> Self {
        assert_eq!(node_features.len(), num_nodes);
        assert!(start < num_nodes && goal < num_nodes);
        Self {
            num_nodes,
            start,
            goal,
            node_features,
            edges: vec![Vec::new(); num_nodes],
            max_expansions,
        }
    }

    pub fn add_edge(&mut self, src: usize, dst: usize, edge_type: usize, cost: u64) {
        assert!(src < self.num_nodes && dst < self.num_nodes);
        self.edges[src].push((dst, edge_type, cost));
    }

    /// Builds a deterministic weighted 2D obstacle grid with asymmetric directional costs
    /// `(east, west, south, north)` and node features `[x, y]`.
    pub fn weighted_grid(
        width: usize,
        height: usize,
        start: (usize, usize),
        goal: (usize, usize),
        walls: &[(usize, usize)],
        move_costs: [u64; 4],
        max_expansions: u64,
    ) -> Self {
        let num_nodes = width * height;
        let wall_set: BTreeSet<usize> = walls
            .iter()
            .filter(|&&(x, y)| x < width && y < height)
            .map(|&(x, y)| y * width + x)
            .collect();
        let mut node_features = Vec::with_capacity(num_nodes);
        for y in 0..height {
            for x in 0..width {
                node_features.push(vec![x as i128, y as i128]);
            }
        }
        let mut prob = Self::new(
            num_nodes,
            start.1 * width + start.0,
            goal.1 * width + goal.0,
            node_features,
            max_expansions,
        );
        for y in 0..height {
            for x in 0..width {
                let u = y * width + x;
                if wall_set.contains(&u) {
                    continue;
                }
                if x + 1 < width {
                    let v = y * width + (x + 1);
                    if !wall_set.contains(&v) {
                        prob.add_edge(u, v, 0, move_costs[0]);
                    }
                }
                if x > 0 {
                    let v = y * width + (x - 1);
                    if !wall_set.contains(&v) {
                        prob.add_edge(u, v, 1, move_costs[1]);
                    }
                }
                if y + 1 < height {
                    let v = (y + 1) * width + x;
                    if !wall_set.contains(&v) {
                        prob.add_edge(u, v, 2, move_costs[2]);
                    }
                }
                if y > 0 {
                    let v = (y - 1) * width + x;
                    if !wall_set.contains(&v) {
                        prob.add_edge(u, v, 3, move_costs[3]);
                    }
                }
            }
        }
        prob
    }

    /// Independently verifies that `path` starts at `start`, ends at `goal`, follows valid
    /// edges, and matches `expected_cost`.
    pub fn verify_path(&self, path: &[usize], expected_cost: u64) -> bool {
        if path.first().copied() != Some(self.start) || path.last().copied() != Some(self.goal) {
            return false;
        }
        let mut total = 0u64;
        for w in path.windows(2) {
            let u = w[0];
            let v = w[1];
            let min_edge = self.edges[u]
                .iter()
                .filter(|&&(dst, _, _)| dst == v)
                .map(|&(_, _, c)| c)
                .min();
            match min_edge {
                Some(c) => total = total.saturating_add(c),
                None => return false,
            }
        }
        total == expected_cost
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GuidedSearchStatus {
    Solved,
    Unreachable,
    BudgetExhausted,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GuidedSearchOutcome {
    pub status: GuidedSearchStatus,
    pub path: Vec<usize>,
    pub total_cost: u64,
    pub expansions: u64,
    pub generated_nodes: u64,
    pub max_frontier_size: u64,
}

#[derive(Clone, Copy, Eq, PartialEq)]
struct GuidedHeapEntry {
    f_cost: u64,
    h_cost: u64,
    neg_action_score: i128,
    g_cost: u64,
    node: usize,
}

impl Ord for GuidedHeapEntry {
    fn cmp(&self, other: &Self) -> Ordering {
        other
            .f_cost
            .cmp(&self.f_cost)
            .then_with(|| other.h_cost.cmp(&self.h_cost))
            .then_with(|| other.neg_action_score.cmp(&self.neg_action_score))
            .then_with(|| other.g_cost.cmp(&self.g_cost))
            .then_with(|| other.node.cmp(&self.node))
    }
}

impl PartialOrd for GuidedHeapEntry {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

/// Computes exact shortest-path distances from every node to `problem.goal` using the
/// Bellman-Ford instantiation of `TropicalRrtn::forward_adaptive` until exact fixed-point halt!
pub fn bellman_ford_distances_via_rrtn(
    problem: &WeightedGraphProblem,
    max_steps: usize,
    value_bound: i128,
) -> (Vec<i128>, usize, bool) {
    let mut nodes = Vec::with_capacity(problem.num_nodes);
    for u in 0..problem.num_nodes {
        let init_d = if u == problem.goal { 0 } else { value_bound };
        nodes.push(WorkspaceNode {
            id: format!("n_{u}"),
            role: if u == problem.goal {
                WorkspaceNodeRole::Goal
            } else {
                WorkspaceNodeRole::State
            },
            features: vec![init_d],
        });
    }
    // Reverse edge orientation: edge (u -> v, cost) propagates message from v to u so
    // d[u] = min(d[u], d[v] + cost(u, v)) in `TropicalRrtn::forward_step`!
    let mut edges = Vec::new();
    let mut max_edge_type = 0usize;
    for u in 0..problem.num_nodes {
        for &(v, etype, cost) in &problem.edges[u] {
            if etype > max_edge_type {
                max_edge_type = etype;
            }
            edges.push(WorkspaceEdge {
                src: v,
                dst: u,
                edge_type: etype,
                weight: cost as i128,
            });
        }
    }
    let graph = RelationalWorkspaceGraph {
        nodes,
        edges,
        goal_node_index: Some(problem.goal),
    };
    let weights = create_bellman_ford_tropical_rrtn_weights(1, max_edge_type + 1, value_bound);
    let rrtn = TropicalRrtn::new(weights);
    let res = rrtn.forward_adaptive(&graph, max_steps, &[], 0);
    let dists = res.embeddings.into_iter().map(|row| row[0]).collect();
    (dists, res.steps_executed, res.halted_fixed_point)
}

/// Exact deterministic reverse Dijkstra distances from every reachable node to `problem.goal`.
pub fn exact_reverse_distances_to_goal(problem: &WeightedGraphProblem) -> Vec<Option<u64>> {
    let n = problem.num_nodes;
    let mut rev: Vec<Vec<(usize, u64)>> = vec![Vec::new(); n];
    for u in 0..n {
        for &(v, _, c) in &problem.edges[u] {
            rev[v].push((u, c));
        }
    }
    let mut dist = vec![u64::MAX; n];
    let mut heap = BinaryHeap::new();
    dist[problem.goal] = 0;
    heap.push(GuidedHeapEntry {
        f_cost: 0,
        h_cost: 0,
        neg_action_score: 0,
        g_cost: 0,
        node: problem.goal,
    });
    while let Some(cur) = heap.pop() {
        if cur.g_cost > dist[cur.node] {
            continue;
        }
        for &(prev, c) in &rev[cur.node] {
            let nd = cur.g_cost.saturating_add(c);
            if nd < dist[prev] {
                dist[prev] = nd;
                heap.push(GuidedHeapEntry {
                    f_cost: nd,
                    h_cost: 0,
                    neg_action_score: 0,
                    g_cost: nd,
                    node: prev,
                });
            }
        }
    }
    dist.into_iter()
        .map(|d| if d == u64::MAX { None } else { Some(d) })
        .collect()
}

/// Fuel-metered uninformed Dijkstra baseline under the exact same expansion meter as A*.
pub fn uninformed_dijkstra(problem: &WeightedGraphProblem) -> GuidedSearchOutcome {
    let n = problem.num_nodes;
    let mut best_g = vec![u64::MAX; n];
    let mut parent: Vec<Option<usize>> = vec![None; n];
    let mut heap = BinaryHeap::new();

    best_g[problem.start] = 0;
    heap.push(GuidedHeapEntry {
        f_cost: 0,
        h_cost: 0,
        neg_action_score: 0,
        g_cost: 0,
        node: problem.start,
    });

    let mut expansions = 0u64;
    let mut generated_nodes = 1u64;
    let mut max_frontier_size = 1u64;

    while let Some(cur) = heap.pop() {
        if cur.g_cost > best_g[cur.node] {
            continue;
        }
        if expansions >= problem.max_expansions {
            return GuidedSearchOutcome {
                status: GuidedSearchStatus::BudgetExhausted,
                path: Vec::new(),
                total_cost: u64::MAX,
                expansions,
                generated_nodes,
                max_frontier_size,
            };
        }
        expansions += 1;
        if cur.node == problem.goal {
            let mut path = vec![cur.node];
            let mut w = cur.node;
            while let Some(p) = parent[w] {
                path.push(p);
                w = p;
            }
            path.reverse();
            return GuidedSearchOutcome {
                status: GuidedSearchStatus::Solved,
                path,
                total_cost: cur.g_cost,
                expansions,
                generated_nodes,
                max_frontier_size,
            };
        }
        for &(nxt, _, cost) in &problem.edges[cur.node] {
            let next_g = cur.g_cost.saturating_add(cost);
            if next_g < best_g[nxt] {
                best_g[nxt] = next_g;
                parent[nxt] = Some(cur.node);
                heap.push(GuidedHeapEntry {
                    f_cost: next_g,
                    h_cost: 0,
                    neg_action_score: 0,
                    g_cost: next_g,
                    node: nxt,
                });
                generated_nodes += 1;
                let fs = heap.len() as u64;
                if fs > max_frontier_size {
                    max_frontier_size = fs;
                }
            }
        }
    }

    GuidedSearchOutcome {
        status: GuidedSearchStatus::Unreachable,
        path: Vec::new(),
        total_cost: u64::MAX,
        expansions,
        generated_nodes,
        max_frontier_size,
    }
}

/// Fuel-metered deterministic A* guided by `TropicalRrtn`'s Lawvere potential head
/// (`predict_admissible_lower_bound`) and tropical action-priority head (`score_candidate_actions`).
/// Sound for ANY admissible heuristic (re-opens nodes whenever a strictly lower `g_cost` is found).
pub fn rrtn_guided_astar(
    problem: &WeightedGraphProblem,
    rrtn: &TropicalRrtn,
    heuristic_weight: u64,
) -> GuidedSearchOutcome {
    let n = problem.num_nodes;
    let weights = rrtn.weights();
    let goal_feat = &problem.node_features[problem.goal];
    let goal_pot = project_distance_potential(goal_feat, weights);

    let start_pot = project_distance_potential(&problem.node_features[problem.start], weights);
    let start_h = predict_admissible_lower_bound(&start_pot, &goal_pot)
        .finite_or(0)
        .min(u64::MAX as u128) as u64;

    let mut best_g = vec![u64::MAX; n];
    let mut parent: Vec<Option<usize>> = vec![None; n];
    let mut heap = BinaryHeap::new();

    best_g[problem.start] = 0;
    heap.push(GuidedHeapEntry {
        f_cost: heuristic_weight.saturating_mul(start_h),
        h_cost: start_h,
        neg_action_score: 0,
        g_cost: 0,
        node: problem.start,
    });

    let mut expansions = 0u64;
    let mut generated_nodes = 1u64;
    let mut max_frontier_size = 1u64;

    while let Some(cur) = heap.pop() {
        if cur.g_cost > best_g[cur.node] {
            continue;
        }
        if expansions >= problem.max_expansions {
            return GuidedSearchOutcome {
                status: GuidedSearchStatus::BudgetExhausted,
                path: Vec::new(),
                total_cost: u64::MAX,
                expansions,
                generated_nodes,
                max_frontier_size,
            };
        }
        expansions += 1;
        if cur.node == problem.goal {
            let mut path = vec![cur.node];
            let mut w = cur.node;
            while let Some(p) = parent[w] {
                path.push(p);
                w = p;
            }
            path.reverse();
            return GuidedSearchOutcome {
                status: GuidedSearchStatus::Solved,
                path,
                total_cost: cur.g_cost,
                expansions,
                generated_nodes,
                max_frontier_size,
            };
        }

        let out_edges = &problem.edges[cur.node];
        if out_edges.is_empty() {
            continue;
        }

        let cand_inputs: Vec<CandidateActionInput> = out_edges
            .iter()
            .enumerate()
            .map(|(i, &(dst, etype, cost))| CandidateActionInput {
                id: format!("e_{i}"),
                edge_type: etype,
                next_embed: problem.node_features[dst].clone(),
                step_cost: cost as i128,
            })
            .collect();

        let scored = score_candidate_actions(
            weights,
            &problem.node_features[cur.node],
            goal_feat,
            &cand_inputs,
        );
        let mut score_by_id: BTreeMap<&str, i128> = BTreeMap::new();
        for sc in &scored {
            score_by_id.insert(sc.id.as_str(), sc.score);
        }

        for (i, &(dst, _, cost)) in out_edges.iter().enumerate() {
            let next_g = cur.g_cost.saturating_add(cost);
            if next_g < best_g[dst] {
                best_g[dst] = next_g;
                parent[dst] = Some(cur.node);
                let dst_pot = project_distance_potential(&problem.node_features[dst], weights);
                let h_val = predict_admissible_lower_bound(&dst_pot, &goal_pot)
                    .finite_or(0)
                    .min(u64::MAX as u128) as u64;
                let key = format!("e_{i}");
                let act_score = score_by_id.get(key.as_str()).copied().unwrap_or(0);
                heap.push(GuidedHeapEntry {
                    f_cost: next_g.saturating_add(heuristic_weight.saturating_mul(h_val)),
                    h_cost: h_val,
                    neg_action_score: act_score.saturating_neg(),
                    g_cost: next_g,
                    node: dst,
                });
                generated_nodes += 1;
                let fs = heap.len() as u64;
                if fs > max_frontier_size {
                    max_frontier_size = fs;
                }
            }
        }
    }

    GuidedSearchOutcome {
        status: GuidedSearchStatus::Unreachable,
        path: Vec::new(),
        total_cost: u64::MAX,
        expansions,
        generated_nodes,
        max_frontier_size,
    }
}

/// Independent admissibility audit across every reachable node of a `WeightedGraphProblem`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdmissibilityAudit {
    pub admissible: bool,
    pub reachable_nodes_checked: usize,
    pub violations: usize,
    pub max_predicted_lower_bound: u64,
    pub total_predicted_lower_bound: u128,
    pub total_true_distance: u128,
}

/// Independently verifies `h(u) <= true_dist(u, goal)` across 100% of reachable nodes.
pub fn audit_admissibility(
    problem: &WeightedGraphProblem,
    rrtn: &TropicalRrtn,
) -> AdmissibilityAudit {
    let true_dists = exact_reverse_distances_to_goal(problem);
    let goal_feat = &problem.node_features[problem.goal];

    let mut checked = 0usize;
    let mut violations = 0usize;
    let mut max_pred = 0u64;
    let mut sum_pred = 0u128;
    let mut sum_true = 0u128;

    for (u, maybe_d) in true_dists.into_iter().enumerate() {
        let Some(true_d) = maybe_d else {
            continue;
        };
        checked += 1;
        let pred = rrtn
            .predict_potential_distance(&problem.node_features[u], goal_feat)
            .finite_or(0);
        if pred > true_d as u128 {
            violations += 1;
        }
        let pred_u64 = pred.min(u64::MAX as u128) as u64;
        if pred_u64 > max_pred {
            max_pred = pred_u64;
        }
        sum_pred = sum_pred.saturating_add(pred);
        sum_true = sum_true.saturating_add(true_d as u128);
    }

    AdmissibilityAudit {
        admissible: violations == 0,
        reachable_nodes_checked: checked,
        violations,
        max_predicted_lower_bound: max_pred,
        total_predicted_lower_bound: sum_pred,
        total_true_distance: sum_true,
    }
}

/// Computes exact `sum_j row[j] * delta[j]` using checked `i128` arithmetic.
/// Returns `None` on signed `i128` overflow so admissibility checks fail closed.
fn checked_row_delta_dot(row: &[i128], delta: &[i128]) -> Option<i128> {
    let mut acc = 0i128;
    for (j, &w) in row.iter().enumerate() {
        if w != 0 {
            let d = delta.get(j).copied().unwrap_or(0);
            let prod = w.checked_mul(d)?;
            acc = acc.checked_add(prod)?;
        }
    }
    Some(acc)
}

/// Computes exact `sum_j row[j] * (to_feat[j] - from_feat[j])` using checked `i128` arithmetic.
/// Returns `None` on signed `i128` overflow so admissibility checks fail closed.
fn checked_row_feature_diff_dot(
    row: &[i128],
    from_feat: &[i128],
    to_feat: &[i128],
) -> Option<i128> {
    let mut acc = 0i128;
    for (j, &w) in row.iter().enumerate() {
        if w != 0 {
            let to_v = to_feat.get(j).copied().unwrap_or(0);
            let from_v = from_feat.get(j).copied().unwrap_or(0);
            let delta = to_v.checked_sub(from_v)?;
            let prod = w.checked_mul(delta)?;
            acc = acc.checked_add(prod)?;
        }
    }
    Some(acc)
}

/// Independently verifies the Lean-certified residue-uniform edge-admissibility condition
/// (`Link.tropical_scale_floor_residue_admissibility`) for EVERY channel row and EVERY edge
/// `(u -> v, c)` of `problem`:
///   `sum_j row[j] * (df[j] - sf[j]) <= c * dist_scale_den`
/// using checked `i128` arithmetic (failing closed on overflow).
///
/// Whenever this returns `true`, `floor((a + raw_dot) / d) - floor(a / d) <= c` holds across
/// EVERY residue class `a in Z`, certifying both 100% admissibility and 100% edge consistency
/// (`h(u) <= c + h(v)`) under arbitrary integer feature translations.
pub fn audit_residue_uniform_edge_admissibility(
    problem: &WeightedGraphProblem,
    rrtn: &TropicalRrtn,
) -> bool {
    let weights = rrtn.weights();
    let den = weights.config.dist_scale_den;
    if den <= 0 {
        return false;
    }
    for u in 0..problem.num_nodes {
        let sf = &problem.node_features[u];
        for &(v, _, cost) in &problem.edges[u] {
            let df = &problem.node_features[v];
            let Some(limit) = (cost as i128).checked_mul(den) else {
                return false;
            };
            for row in &weights.dist_matrix {
                let Some(raw_dot) = checked_row_feature_diff_dot(row, sf, df) else {
                    return false;
                };
                if raw_dot > limit {
                    return false;
                }
            }
        }
    }
    true
}

fn row_pot_diff(row: &[i128], from_feat: &[i128], to_feat: &[i128], den: i128) -> i128 {
    let mut acc_to = 0i128;
    let mut acc_from = 0i128;
    for (j, &w) in row.iter().enumerate() {
        if w != 0 {
            acc_to = acc_to.saturating_add(w.saturating_mul(to_feat.get(j).copied().unwrap_or(0)));
            acc_from =
                acc_from.saturating_add(w.saturating_mul(from_feat.get(j).copied().unwrap_or(0)));
        }
    }
    let p_to = if den == 1 {
        acc_to
    } else {
        floor_div_i128(acc_to, den)
    };
    let p_from = if den == 1 {
        acc_from
    } else {
        floor_div_i128(acc_from, den)
    };
    p_to.saturating_sub(p_from)
}

/// Deterministic zero-float Admissible Bellman-Residual Ascent over Lawvere distance potential
/// channels: harvests exact observed edges & hindsight shortest-path tuples from small training
/// graphs and grows integer `dist_matrix` rows strictly preserving residue-uniform admissibility
/// (`sum_j row[j] * delta[j] <= c * dist_scale_den`, checked `i128` fail-closed) on every
/// accepted update, guaranteeing `phi_c(v) - phi_c(u) <= c(u, v)` on EVERY residue class mod
/// `dist_scale_den` (`Link.tropical_scale_floor_residue_admissibility`).
pub fn train_admissible_potentials_deterministic(
    initial: &TropicalRrtnWeights,
    training_problems: &[WeightedGraphProblem],
    epochs: usize,
) -> TropicalRrtnWeights {
    validate_tropical_rrtn_weights(initial);
    let dim = initial.config.dim;
    let w_bound = initial.config.weight_bound;
    let den = initial.config.dist_scale_den;

    // Collect deduplicated observed single-step deltas (tracking minimum cost per exact delta)
    // plus hindsight pairs from exact shortest paths.
    let mut seen_deltas: BTreeMap<Vec<i128>, i128> = BTreeMap::new();
    let mut overflow_edges: Vec<(Vec<i128>, Vec<i128>, i128)> = Vec::new();
    let mut tuples: Vec<(Vec<i128>, Vec<i128>, i128)> = Vec::new();

    for prob in training_problems {
        for u in 0..prob.num_nodes {
            for &(v, _, c) in &prob.edges[u] {
                let sf = &prob.node_features[u];
                let df = &prob.node_features[v];
                let cost_i = c as i128;
                let mut delta = Vec::with_capacity(dim);
                let mut overflowed = false;
                for k in 0..dim {
                    let dv = df.get(k).copied().unwrap_or(0);
                    let sv = sf.get(k).copied().unwrap_or(0);
                    match dv.checked_sub(sv) {
                        Some(d) => delta.push(d),
                        None => {
                            overflowed = true;
                            break;
                        }
                    }
                }
                if overflowed {
                    overflow_edges.push((sf.clone(), df.clone(), cost_i));
                    continue;
                }
                match seen_deltas.get_mut(&delta) {
                    Some(min_cost) if cost_i < *min_cost => {
                        *min_cost = cost_i;
                    }
                    None => {
                        seen_deltas.insert(delta, cost_i);
                    }
                    _ => {}
                }
            }
        }
        let solved = uninformed_dijkstra(prob);
        if solved.status == GuidedSearchStatus::Solved && solved.path.len() >= 2 {
            let mut prefix = vec![0i128; solved.path.len()];
            for i in 0..(solved.path.len() - 1) {
                let u = solved.path[i];
                let v = solved.path[i + 1];
                let c = prob.edges[u]
                    .iter()
                    .filter(|&&(dst, _, _)| dst == v)
                    .map(|&(_, _, c)| c)
                    .min()
                    .unwrap_or(0) as i128;
                prefix[i + 1] = prefix[i].saturating_add(c);
            }
            for i in 0..solved.path.len() {
                for j in (i + 1)..solved.path.len() {
                    let s_feat = prob.node_features[solved.path[i]].clone();
                    let g_feat = prob.node_features[solved.path[j]].clone();
                    let rem = prefix[j].saturating_sub(prefix[i]);
                    tuples.push((s_feat, g_feat, rem));
                }
            }
        }
    }
    let obs_deltas: Vec<(Vec<i128>, i128)> = seen_deltas.into_iter().collect();

    // Exact Lean-certified residue-uniform admissibility gate:
    //   forall a in Z: floor((a + raw_dot) / den) - floor(a / den) <= c  <==>  raw_dot <= c * den.
    // Fails closed if any intermediate i128 arithmetic overflows.
    let is_row_admissible = |row: &[i128]| -> bool {
        for (delta, c) in &obs_deltas {
            let Some(raw_dot) = checked_row_delta_dot(row, delta) else {
                return false;
            };
            let Some(limit) = c.checked_mul(den) else {
                return false;
            };
            if raw_dot > limit {
                return false;
            }
        }
        for (sf, df, c) in &overflow_edges {
            let Some(raw_dot) = checked_row_feature_diff_dot(row, sf, df) else {
                return false;
            };
            let Some(limit) = c.checked_mul(den) else {
                return false;
            };
            if raw_dot > limit {
                return false;
            }
        }
        for (sf, gf, rem) in &tuples {
            let Some(raw_dot) = checked_row_feature_diff_dot(row, sf, gf) else {
                return false;
            };
            let Some(limit) = rem.checked_mul(den) else {
                return false;
            };
            if raw_dot > limit {
                return false;
            }
        }
        true
    };

    let mut dist_rows = initial.dist_matrix.clone();
    for row in &mut dist_rows {
        if !is_row_admissible(row) {
            for v in row.iter_mut() {
                *v = 0;
            }
        }
    }

    for _ in 0..epochs {
        let mut changed = false;
        for (sf, gf, rem) in &tuples {
            let mut cur_best = 0i128;
            for row in &dist_rows {
                let d = row_pot_diff(row, sf, gf, den);
                if d > cur_best {
                    cur_best = d;
                }
            }
            if cur_best >= *rem {
                continue;
            }

            let mut target_chan: Option<usize> = None;
            let mut best_aligned = -1i128;
            let mut first_zero: Option<usize> = None;

            for (c, row) in dist_rows.iter().enumerate() {
                let mut all_zero = true;
                let mut conflict = false;
                for j in 0..dim {
                    let wv = row[j];
                    let delta = gf
                        .get(j)
                        .copied()
                        .unwrap_or(0)
                        .saturating_sub(sf.get(j).copied().unwrap_or(0));
                    if wv != 0 {
                        all_zero = false;
                    }
                    if wv.saturating_mul(delta) < 0 {
                        conflict = true;
                        break;
                    }
                }
                if all_zero {
                    if first_zero.is_none() {
                        first_zero = Some(c);
                    }
                    continue;
                }
                if !conflict {
                    let sc = row_pot_diff(row, sf, gf, den);
                    if sc > best_aligned {
                        best_aligned = sc;
                        target_chan = Some(c);
                    }
                }
            }

            let mut try_chans = Vec::new();
            if let Some(c) = target_chan {
                try_chans.push(c);
            }
            if let Some(c) = first_zero {
                if target_chan != Some(c) {
                    try_chans.push(c);
                }
            }

            for c in try_chans {
                let mut chan_updated = false;
                for j in 0..dim {
                    let delta = gf
                        .get(j)
                        .copied()
                        .unwrap_or(0)
                        .saturating_sub(sf.get(j).copied().unwrap_or(0));
                    let step = sign_i128(delta);
                    if step == 0 {
                        continue;
                    }
                    let old_w = dist_rows[c][j];
                    let cand_w = old_w.saturating_add(step).clamp(-w_bound, w_bound);
                    if cand_w == old_w {
                        continue;
                    }
                    let prev_dot = checked_row_feature_diff_dot(&dist_rows[c], sf, gf);
                    let prev_gap = row_pot_diff(&dist_rows[c], sf, gf, den);
                    dist_rows[c][j] = cand_w;
                    let new_dot = checked_row_feature_diff_dot(&dist_rows[c], sf, gf);
                    let new_gap = row_pot_diff(&dist_rows[c], sf, gf, den);
                    let rem_limit = rem.checked_mul(den);
                    let improved = match (prev_dot, new_dot, rem_limit) {
                        (Some(pd), Some(nd), Some(lim)) => {
                            new_gap > prev_gap || (den > 1 && nd > pd && nd <= lim)
                        }
                        _ => false,
                    };
                    if improved && new_gap <= *rem && is_row_admissible(&dist_rows[c]) {
                        chan_updated = true;
                        changed = true;
                    } else {
                        dist_rows[c][j] = old_w;
                    }
                }
                if chan_updated {
                    break;
                }
            }
        }
        if !changed {
            break;
        }
    }

    let mut out = initial.clone();
    out.dist_matrix = dist_rows;
    out
}

// ---------------------------------------------------------------------------
// 7. Comprehensive Unit Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;

    fn build_sample_workspace(n: usize, dim: usize) -> RelationalWorkspaceGraph {
        let mut nodes = Vec::with_capacity(n);
        for i in 0..n {
            let feats: Vec<i128> = (0..dim)
                .map(|k| ((i * 7 + k * 5) % 31) as i128 - 15)
                .collect();
            nodes.push(WorkspaceNode {
                id: format!("node_{i}"),
                role: if i + 1 == n {
                    WorkspaceNodeRole::Goal
                } else {
                    WorkspaceNodeRole::State
                },
                features: feats,
            });
        }
        let mut edges = Vec::new();
        for i in 0..n {
            let nxt = (i + 1) % n;
            edges.push(WorkspaceEdge {
                src: i,
                dst: nxt,
                edge_type: i % 3,
                weight: ((i % 5) + 1) as i128,
            });
            if i + 2 < n {
                edges.push(WorkspaceEdge {
                    src: i,
                    dst: i + 2,
                    edge_type: (i + 1) % 3,
                    weight: ((i % 4) + 2) as i128,
                });
            }
        }
        RelationalWorkspaceGraph {
            nodes,
            edges,
            goal_node_index: Some(n - 1),
        }
    }

    fn build_nontrivial_weights(
        dim: usize,
        num_edge_types: usize,
        mode: TropicalChannelMode,
        residual_average: bool,
    ) -> TropicalRrtnWeights {
        let mut w = create_default_tropical_rrtn_weights(dim, num_edge_types, mode);
        w.config.residual_average = residual_average;
        w.config.value_bound = 10_000;
        for i in 0..dim {
            w.self_bias[i] = (i as i128) - 2;
            for j in 0..dim {
                if i == j {
                    w.self_matrix[i][j] = Some(1);
                } else if (i + j) % 2 == 0 {
                    w.self_matrix[i][j] = Some(-3 + ((i + j) as i128));
                }
            }
        }
        for r in 0..num_edge_types {
            for k in 0..dim {
                w.query_weights[r][k] = Some(((r + k) % 5) as i128 - 2);
                w.gate_min_bias[r][k] = Some(((r * 3 + k) % 7) as i128 - 3);
                w.gate_max_bias[r][k] = Some(((r * 2 + k) % 9) as i128 - 4);
                w.msg_min_bias[r][k] = (r as i128) - 1;
                w.msg_max_bias[r][k] = 2 - (r as i128);
                for j in 0..dim {
                    if j == k {
                        w.msg_min_matrix[r][k][j] = Some(r as i128);
                        w.msg_max_matrix[r][k][j] = Some(-(r as i128));
                    } else if (k + j + r) % 3 == 0 {
                        w.msg_min_matrix[r][k][j] = Some(2);
                        w.msg_max_matrix[r][k][j] = Some(-2);
                    }
                }
            }
        }
        w
    }

    #[test]
    fn test_zero_symmetric_and_directed_lawvere_one_lipschitz_violations_all_modes_depths_1_to_8() {
        let dim = 4;
        let num_edge_types = 3;
        let graph = build_sample_workspace(8, dim);

        // Non-empty associative memory bank exercises Lawvere inf/sup convolution too!
        let memory_bank = vec![
            AssociativeMemoryEntry {
                id: "m0".to_string(),
                embedding: vec![3, -4, 7, 1],
                payload: vec![12, -5, 8, 4],
                solved_cost: DiscreteCost::Finite(5),
            },
            AssociativeMemoryEntry {
                id: "m1".to_string(),
                embedding: vec![-9, 6, -2, 11],
                payload: vec![-3, 14, -7, 9],
                solved_cost: DiscreteCost::Finite(9),
            },
        ];

        // Deterministic diverse perturbations: positive-only (monotone ordering check),
        // negative-only, mixed-sign, single-coordinate spike, and goal-node perturbation.
        let base_feats: Vec<Vec<i128>> = graph.nodes.iter().map(|n| n.features.clone()).collect();
        let mut perturbations: Vec<Vec<Vec<i128>>> = Vec::new();
        // 1. Strictly greater everywhere (tests exact monotonicity d_Law(pert, base) == 0!)
        perturbations.push(
            base_feats
                .iter()
                .enumerate()
                .map(|(i, row)| {
                    row.iter()
                        .enumerate()
                        .map(|(k, &v)| v + ((i + k) % 4) as i128)
                        .collect()
                })
                .collect(),
        );
        // 2. Strictly smaller everywhere (tests dual monotonicity d_Law(base, pert) == 0!)
        perturbations.push(
            base_feats
                .iter()
                .enumerate()
                .map(|(i, row)| {
                    row.iter()
                        .enumerate()
                        .map(|(k, &v)| v - ((i * 2 + k + 1) % 5) as i128)
                        .collect()
                })
                .collect(),
        );
        // 3. Asymmetric mixed-sign perturbations with varying magnitudes
        for p in 1..=6i128 {
            perturbations.push(
                base_feats
                    .iter()
                    .enumerate()
                    .map(|(i, row)| {
                        row.iter()
                            .enumerate()
                            .map(|(k, &v)| {
                                let delta = (((i as i128) * 3 + (k as i128) * 5 + p * 7) % 13) - 6;
                                v + delta * p
                            })
                            .collect()
                    })
                    .collect(),
            );
        }

        let modes = [
            TropicalChannelMode::MaxPlus,
            TropicalChannelMode::MinPlus,
            TropicalChannelMode::Coupled,
        ];

        for mode in modes {
            for residual_avg in [false, true] {
                let w = build_nontrivial_weights(dim, num_edge_types, mode, residual_avg);
                let rrtn = TropicalRrtn::new(w);
                let report = verify_exact_one_lipschitz(&rrtn, &graph, &perturbations, 8, &memory_bank);
                assert!(
                    report.passed,
                    "Expected 0 violations for mode={mode:?}, residual_avg={residual_avg}: {report:?}"
                );
                assert_eq!(report.symmetric_violations, 0);
                assert_eq!(report.directed_violations, 0);
                assert_eq!(report.pairs_tested, perturbations.len() * 8);
                assert_eq!(report.max_depth_tested, 8);
            }
        }
    }

    #[test]
    fn test_adaptive_depth_fixed_point_halting_and_bellman_ford_exactness() {
        // Weighted directed graph with shortcuts, detours, and an unreachable node (node 6).
        // Shortest distances to goal=5:
        //   5 -> 0
        //   4 -> 5 (cost 2) => d(4) = 2
        //   3 -> 4 (cost 3) => d(3) = 5; direct 3 -> 5 (cost 10)
        //   2 -> 3 (cost 2) => d(2) = 7; 2 -> 4 (cost 4) => d(2) = 6!
        //   1 -> 2 (cost 3) => d(1) = 9; 1 -> 3 (cost 5) => d(1) = 10
        //   0 -> 1 (cost 2) => d(0) = 11; 0 -> 2 (cost 9) => d(0) = 15
        //   6 -> unreachable => d(6) = value_bound (10_000)
        let feats: Vec<Vec<i128>> = (0..7).map(|i| vec![i as i128]).collect();
        let mut prob = WeightedGraphProblem::new(7, 0, 5, feats, 500);
        prob.add_edge(0, 1, 0, 2);
        prob.add_edge(0, 2, 1, 9);
        prob.add_edge(1, 2, 0, 3);
        prob.add_edge(1, 3, 1, 5);
        prob.add_edge(2, 3, 0, 2);
        prob.add_edge(2, 4, 1, 4);
        prob.add_edge(3, 4, 0, 3);
        prob.add_edge(3, 5, 1, 10);
        prob.add_edge(4, 5, 0, 2);
        // Back-edge cycle to prove clean convergence even with cycles!
        prob.add_edge(4, 1, 2, 1);

        let (dists, steps, halted) = bellman_ford_distances_via_rrtn(&prob, 20, 10_000);
        assert!(halted, "TropicalRrtn Bellman-Ford must reach exact fixed point");
        assert!(steps <= 6, "Should halt early on fixed point (took {steps})");
        assert_eq!(dists, vec![11, 9, 6, 5, 2, 0, 10_000]);

        let exact = exact_reverse_distances_to_goal(&prob);
        for u in 0..6 {
            assert_eq!(dists[u] as u64, exact[u].unwrap());
        }
        assert!(exact[6].is_none());
    }

    #[test]
    fn test_constant_parameter_bdl_independent_of_graph_size_n_8_32_256() {
        let dim = 4;
        let num_edge_types = 3;
        let weights = build_nontrivial_weights(dim, num_edge_types, TropicalChannelMode::Coupled, false);
        let rrtn = TropicalRrtn::new(weights);
        let base_report = rrtn.description_length_report();
        assert!(base_report.total_bits > 0);
        assert!(base_report.parameter_count > 0);

        for n in [8usize, 32, 256] {
            let graph = build_sample_workspace(n, dim);
            let res = rrtn.forward_adaptive(&graph, 6, &[], 0);
            assert_eq!(res.embeddings.len(), n);
            let report_after = rrtn.description_length_report();
            assert_eq!(
                report_after.total_bits, base_report.total_bits,
                "B_dl must remain strictly constant independent of graph size N={n}"
            );
            assert_eq!(
                report_after.parameter_count, base_report.parameter_count,
                "Parameter count must remain strictly constant independent of graph size N={n}"
            );
        }
    }

    #[test]
    fn test_100_percent_admissible_astar_optimal_path_recovery_on_weighted_obstacle_graphs() {
        // Train admissible Lawvere distance potentials deterministically on small weighted grids
        // with asymmetric move costs: east=3, west=2, south=4, north=2.
        let costs = [3u64, 2, 4, 2];
        let train_grids = vec![
            WeightedGraphProblem::weighted_grid(5, 5, (0, 0), (4, 4), &[(2, 1), (2, 2)], costs, 500),
            WeightedGraphProblem::weighted_grid(6, 6, (5, 4), (0, 1), &[(3, 2), (3, 3)], costs, 500),
        ];

        let init_weights =
            create_default_tropical_rrtn_weights(2, 4, TropicalChannelMode::Coupled);
        let trained_weights = train_admissible_potentials_deterministic(&init_weights, &train_grids, 8);
        let rrtn = TropicalRrtn::new(trained_weights);

        // Evaluate on larger unseen weighted obstacle grids (12x12 and 16x16 with barriers!)
        let eval_grids = vec![
            WeightedGraphProblem::weighted_grid(
                12,
                12,
                (0, 0),
                (11, 11),
                &[
                    (4, 0),
                    (4, 1),
                    (4, 2),
                    (4, 3),
                    (4, 4),
                    (4, 5),
                    (8, 5),
                    (8, 6),
                    (8, 7),
                    (8, 8),
                    (8, 9),
                    (8, 10),
                ],
                costs,
                5_000,
            ),
            WeightedGraphProblem::weighted_grid(
                16,
                16,
                (14, 13),
                (1, 2),
                &[
                    (6, 2),
                    (6, 3),
                    (6, 4),
                    (6, 5),
                    (6, 6),
                    (6, 7),
                    (10, 7),
                    (10, 8),
                    (10, 9),
                    (10, 10),
                    (10, 11),
                    (10, 12),
                ],
                costs,
                10_000,
            ),
        ];

        for prob in &eval_grids {
            let audit = audit_admissibility(prob, &rrtn);
            assert!(
                audit.admissible,
                "Trained Lawvere potential must have 0 admissibility violations: {audit:?}"
            );
            assert_eq!(audit.violations, 0);
            assert!(
                audit.max_predicted_lower_bound > 0,
                "Trained potential must be non-trivial (> 0)"
            );

            let baseline = uninformed_dijkstra(prob);
            let guided = rrtn_guided_astar(prob, &rrtn, 1);

            assert_eq!(baseline.status, GuidedSearchStatus::Solved);
            assert_eq!(guided.status, GuidedSearchStatus::Solved);
            assert!(prob.verify_path(&baseline.path, baseline.total_cost));
            assert!(prob.verify_path(&guided.path, guided.total_cost));
            assert_eq!(
                guided.total_cost, baseline.total_cost,
                "100% admissible TropicalRrtn A* must recover exact optimal path cost"
            );
            assert!(
                guided.expansions < baseline.expansions,
                "Guided A* ({}) should expand strictly fewer states than uninformed Dijkstra ({})",
                guided.expansions,
                baseline.expansions
            );
        }
    }

    #[test]
    fn test_residue_uniform_admissibility_for_dist_scale_den_2_and_3() {
        // 1. Exact d = 2 residue-class counterexample:
        //    Training edges: 0 -> 1 (feat [0]->[1], cost 1) and 1 -> 3 (feat [1]->[3], cost 4).
        //    A single-residue check accepts w = 3 (since floor(3/2)-floor(0/2)=1<=1 and
        //    floor(9/2)-floor(3/2)=3<=4), which then OVERESTIMATES unseen shifted edge
        //    1 -> 2 (feat [1]->[2], cost 1) as floor(6/2)-floor(3/2)=2 > 1.
        //    Residue-uniform check enforces w * 1 <= 1 * 2 (w <= 2), certifying admissibility
        //    on EVERY residue class mod 2!
        let mut train_d2 =
            WeightedGraphProblem::new(3, 0, 2, vec![vec![0], vec![1], vec![3]], 500);
        train_d2.add_edge(0, 1, 0, 1);
        train_d2.add_edge(1, 2, 0, 4);

        let mut init_d2 =
            create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        init_d2.config.dist_scale_den = 2;
        init_d2.config.dist_channels = 2;
        init_d2.dist_matrix = vec![vec![0]; 2];

        let trained_d2 = train_admissible_potentials_deterministic(&init_d2, &[train_d2.clone()], 12);
        let rrtn_d2 = TropicalRrtn::new(trained_d2);
        assert!(audit_residue_uniform_edge_admissibility(&train_d2, &rrtn_d2));
        for row in &rrtn_d2.weights().dist_matrix {
            assert!(
                row[0] <= 2,
                "For d=2 and edge delta=+1 cost=1, residue-uniform admissibility requires w <= 2, got {}",
                row[0]
            );
        }
        // Must learn exact non-trivial bound w = 2 (predicting 1 for delta=+1)
        assert_eq!(rrtn_d2.predict_potential_distance(&[0], &[1]), DiscreteCost::Finite(1));
        assert_eq!(rrtn_d2.predict_potential_distance(&[1], &[2]), DiscreteCost::Finite(1));

        // Exhaustive residue sweep for d = 2 across a in -20..=20
        for a in -20..=20i128 {
            let d_step1 = rrtn_d2
                .predict_potential_distance(&[a], &[a + 1])
                .finite_or(u128::MAX);
            assert!(
                d_step1 <= 1,
                "d=2 admissibility violation at residue a={a}: predicted {d_step1} > 1"
            );
            let d_step2 = rrtn_d2
                .predict_potential_distance(&[a], &[a + 2])
                .finite_or(u128::MAX);
            assert!(
                d_step2 <= 4,
                "d=2 admissibility violation at residue a={a} (+2): predicted {d_step2} > 4"
            );
        }

        // Unseen test problem containing the shifted odd-residue edge [1] -> [2] (cost 1)
        let mut eval_d2 =
            WeightedGraphProblem::new(3, 0, 2, vec![vec![1], vec![2], vec![4]], 500);
        eval_d2.add_edge(0, 1, 0, 1);
        eval_d2.add_edge(1, 2, 0, 4);
        assert!(audit_residue_uniform_edge_admissibility(&eval_d2, &rrtn_d2));
        let audit_d2 = audit_admissibility(&eval_d2, &rrtn_d2);
        assert!(audit_d2.admissible);
        assert_eq!(audit_d2.violations, 0);
        let astar_d2 = rrtn_guided_astar(&eval_d2, &rrtn_d2, 1);
        assert_eq!(astar_d2.status, GuidedSearchStatus::Solved);
        assert_eq!(astar_d2.total_cost, 5);

        // 2. d = 3 residue-uniform test (both unit slope and fractional 1/2 slope approximated by 1/3):
        //    Training edges: [0]->[2] (delta=+2, cost=1) and [2]->[6] (delta=+4, cost=3).
        //    Residue-uniform bound: w * 2 <= 1 * 3 => w <= 1 (w = 2 fails at a = 1 mod 3 since
        //    floor(2*3/3) - floor(2*1/3) = 2 - 0 = 2 > 1!).
        let mut train_d3 =
            WeightedGraphProblem::new(3, 0, 2, vec![vec![0], vec![2], vec![6]], 500);
        train_d3.add_edge(0, 1, 0, 1);
        train_d3.add_edge(1, 2, 0, 3);

        let mut init_d3 =
            create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        init_d3.config.dist_scale_den = 3;
        init_d3.config.dist_channels = 2;
        init_d3.dist_matrix = vec![vec![0]; 2];

        let trained_d3 = train_admissible_potentials_deterministic(&init_d3, &[train_d3.clone()], 12);
        let rrtn_d3 = TropicalRrtn::new(trained_d3);
        assert!(audit_residue_uniform_edge_admissibility(&train_d3, &rrtn_d3));
        let mut learned_nonzero = false;
        for row in &rrtn_d3.weights().dist_matrix {
            assert!(
                row[0] * 2 <= 3,
                "For d=3 and edge delta=+2 cost=1, residue-uniform admissibility requires 2*w <= 3 (w <= 1), got {}",
                row[0]
            );
            if row[0] > 0 {
                learned_nonzero = true;
            }
        }
        assert!(learned_nonzero, "d=3 trainer must climb from 0 to w=1");

        // Exhaustive sweep across every residue class mod 3 in -30..=30
        for a in -30..=30i128 {
            let pred = rrtn_d3
                .predict_potential_distance(&[a], &[a + 2])
                .finite_or(u128::MAX);
            assert!(
                pred <= 1,
                "d=3 admissibility violation at residue a={a}: predicted {pred} > 1"
            );
        }

        // Verify all 3 residue shifts of a multi-hop eval problem under d = 3 have 0 violations
        // and exact optimal A* path recovery.
        for shift in 0..3i128 {
            let mut eval_d3 = WeightedGraphProblem::new(
                4,
                0,
                3,
                vec![
                    vec![shift],
                    vec![shift + 2],
                    vec![shift + 4],
                    vec![shift + 6],
                ],
                500,
            );
            eval_d3.add_edge(0, 1, 0, 1);
            eval_d3.add_edge(1, 2, 0, 1);
            eval_d3.add_edge(2, 3, 0, 1);
            eval_d3.add_edge(0, 3, 0, 10);
            assert!(audit_residue_uniform_edge_admissibility(&eval_d3, &rrtn_d3));
            let audit = audit_admissibility(&eval_d3, &rrtn_d3);
            assert!(audit.admissible);
            assert_eq!(audit.violations, 0);
            let guided = rrtn_guided_astar(&eval_d3, &rrtn_d3, 1);
            let base = uninformed_dijkstra(&eval_d3);
            assert_eq!(guided.status, GuidedSearchStatus::Solved);
            assert_eq!(guided.total_cost, base.total_cost);
            assert!(eval_d3.verify_path(&guided.path, guided.total_cost));
        }

        // 3. Checked i128 overflow fail-closed test: extreme coordinates near i128::MAX
        //    must fail closed cleanly without panicking.
        let mut ov_prob = WeightedGraphProblem::new(
            2,
            0,
            1,
            vec![vec![i128::MIN / 2], vec![i128::MAX / 2]],
            100,
        );
        ov_prob.add_edge(0, 1, 0, 5);
        let mut init_ov =
            create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        init_ov.config.dist_scale_den = 2;
        init_ov.dist_matrix = vec![vec![4]; 4];
        let trained_ov = train_admissible_potentials_deterministic(&init_ov, &[ov_prob], 4);
        assert!(trained_ov.dist_matrix.iter().all(|r| r[0] == 0));
    }

    #[test]
    fn test_score_candidate_actions_extreme_i128_bounds_no_panic_no_wrap() {
        let mut w = create_default_tropical_rrtn_weights(2, 2, TropicalChannelMode::Coupled);
        w.config.dist_channels = 2;
        w.dist_matrix = vec![vec![1, 0], vec![0, 1]];
        w.action_dist_progress_weight = 2;
        w.action_step_cost_weight = 1;
        w.action_sign_weights = vec![vec![3, 3], vec![3, 3]];
        w.action_gap_weights = vec![vec![4, 4], vec![4, 4]];
        w.action_tropical_weights = vec![vec![1, 1], vec![1, 1]];

        // Extreme i128::MIN and i128::MAX coordinates that previously panicked on .abs()
        // and wrapped on `u128 as i128` casts.
        let state = vec![i128::MIN, 0];
        let goal = vec![i128::MAX, i128::MIN];
        let candidates = vec![
            CandidateActionInput {
                id: "toward_goal".to_string(),
                edge_type: 0,
                next_embed: vec![i128::MIN + 2, -2],
                step_cost: 1,
            },
            CandidateActionInput {
                id: "away_from_goal".to_string(),
                edge_type: 1,
                next_embed: vec![i128::MIN, 2],
                step_cost: 1,
            },
        ];

        let scored = score_candidate_actions(&w, &state, &goal, &candidates);
        assert_eq!(scored.len(), 2);
        assert_eq!(scored[0].id, "toward_goal");
        assert!(scored[0].score > scored[1].score);
    }

    #[test]
    #[should_panic(expected = "dim must be positive")]
    fn test_tropical_rrtn_new_rejects_zero_dim() {
        let mut w = create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        w.config.dim = 0;
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "num_edge_types must be positive")]
    fn test_tropical_rrtn_new_rejects_zero_edge_types() {
        let mut w = create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        w.config.num_edge_types = 0;
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "dist_scale_den must be strictly positive")]
    fn test_tropical_rrtn_new_rejects_nonpositive_dist_scale_den() {
        let mut w = create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        w.config.dist_scale_den = 0;
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "value_bound")]
    fn test_tropical_rrtn_new_rejects_negative_or_max_value_bound() {
        let mut w = create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        w.config.value_bound = -1;
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "value_bound")]
    fn test_tropical_rrtn_new_rejects_i128_max_value_bound() {
        let mut w = create_default_tropical_rrtn_weights(1, 1, TropicalChannelMode::Coupled);
        w.config.value_bound = i128::MAX;
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "dist_matrix[0] len")]
    fn test_tropical_rrtn_new_rejects_mismatched_dist_matrix_row_width() {
        let mut w = create_default_tropical_rrtn_weights(2, 2, TropicalChannelMode::Coupled);
        w.dist_matrix[0] = vec![1]; // expected width 2
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "self_matrix")]
    fn test_tropical_rrtn_new_rejects_mismatched_self_matrix_shape() {
        let mut w = create_default_tropical_rrtn_weights(2, 2, TropicalChannelMode::Coupled);
        w.self_matrix.pop();
        let _ = TropicalRrtn::new(w);
    }

    #[test]
    #[should_panic(expected = "action_sign_weights[0] len")]
    fn test_tropical_rrtn_new_rejects_mismatched_action_weights_shape() {
        let mut w = create_default_tropical_rrtn_weights(2, 2, TropicalChannelMode::Coupled);
        w.action_sign_weights[0] = vec![1]; // expected width 2
        let _ = TropicalRrtn::new(w);
    }
}
