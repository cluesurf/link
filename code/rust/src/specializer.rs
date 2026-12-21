//! Zero-dependency pure-integer compositional self-specialization engine and bit-exact
//! `SPECIALIST_EVAL_MDL_WGSL` CPU emulator for `@cluesurf/link`.
//!
//! Operates strictly over exact integers (`u32`, `u64`, `u128`, `i128`) with zero floating-point
//! types, zero randomness, and bit-for-bit parity with Lean Theorem 26
//! (`code/proof/Link/RecursiveSelfSpecialization.lean`), TypeScript
//! (`code/base/recursive-self-specialization.ts`), and `shaders::SPECIALIST_EVAL_MDL_WGSL`.
//!
//! Scope Honesty:
//! - When compositional synthesis solves a stage with `object_search_expansions == 0`, it
//!   executes `O(meta_candidates_checked * horizon)` live legality, viability, and goal rollouts
//!   through `emulate_specialist_eval_mdl_wgsl` (not zero-work magic).
//! - Without an explicit `certified_optimal_cost` witness, compositional rollouts certify plan
//!   admissibility, viability, and goal satisfaction (selecting minimum call-site DL among
//!   enumerated candidates), NOT global minimum-cost optimality on arbitrary unseen graphs.
//! - `SPECIALIST_EVAL_MDL_WGSL` computes an exact overflow-guarded linear MDL-weighted integer
//!   cost score `dl_bits * mdl_weight + total_exec_cost` (not exponential Levin `t * 2^DL`).

use std::cmp::Reverse;
use std::collections::BinaryHeap;

use crate::shaders::compute_dispatch_2d;
use crate::INF_U32;

/// State flag bits matching `SPECIALIST_EVAL_MDL_WGSL`.
pub const STATE_VIABLE_BIT: u32 = 1;
pub const STATE_GOAL_BIT: u32 = 2;
pub const CAND_DISABLED_BIT: u32 = 1;

/// Exact 32-byte uniform header matching `SpecialistEvalParams` in `SPECIALIST_EVAL_MDL_WGSL`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecialistEvalParamsGpu {
    pub num_candidates: u32,
    pub num_states: u32,
    pub num_actions: u32,
    pub initial_state: u32,
    pub max_dl_bits: u32,
    pub mdl_weight: u32,
    pub grid_width: u32,
    pub max_exec_steps: u32,
}

/// Exact 16-byte candidate metadata record matching `CandidateMeta` in `SPECIALIST_EVAL_MDL_WGSL`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CandidateMetaGpu {
    pub action_offset: u32,
    pub action_len: u32,
    pub dl_bits: u32,
    pub flags: u32,
}

/// Exact 16-byte candidate evaluation output matching `CandidateEvalOut` in `SPECIALIST_EVAL_MDL_WGSL`.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CandidateEvalOutGpu {
    pub status_valid: u32,
    pub total_exec_cost: u32,
    pub levin_mdl_score: u32,
    pub steps_executed: u32,
}

/// Compositional specialist program AST mirroring TypeScript `SpecialistAst` and Lean Theorem 26.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SpecialistAst {
    Atom(u32),
    Seq(Box<SpecialistAst>, Box<SpecialistAst>),
    Repeat { count: u64, body: Box<SpecialistAst> },
    Call(usize),
}

impl SpecialistAst {
    pub fn atom(action: u32) -> Self {
        Self::Atom(action)
    }

    pub fn seq(left: Self, right: Self) -> Self {
        Self::Seq(Box::new(left), Box::new(right))
    }

    pub fn repeat(count: u64, body: Self) -> Self {
        Self::Repeat {
            count,
            body: Box::new(body),
        }
    }

    pub fn call(skill_index: usize) -> Self {
        Self::Call(skill_index)
    }
}

/// Exact minimum fixed-width integer bit-width matching Lean's `natBitWidth`
/// (`n <= 2 ^ exact_bit_width(n)`). Used for fixed action-alphabet widths.
#[inline]
pub const fn exact_bit_width(n: u64) -> u64 {
    if n <= 1 {
        return 1;
    }
    let mut value = n - 1;
    let mut bits = 0u64;
    while value > 0 {
        bits += 1;
        value >>= 1;
    }
    bits
}

/// True self-delimiting prefix-free Elias-gamma bit-length matching Lean Theorem 26:
/// `elias_gamma_bits(n) = 2 * floor(log2(n + 1)) + 1` (computed in `u128` for overflow safety).
#[inline]
pub const fn elias_gamma_bits(n: u64) -> u64 {
    let x = (n as u128) + 1;
    let floor_log2 = (127 - x.leading_zeros()) as u64;
    2 * floor_log2 + 1
}

/// Maximum `k <= cap` satisfying `elias_gamma_bits(k) <= max_gamma_bits` (0 if infeasible).
#[inline]
pub const fn max_feasible_elias_gamma_arg(max_gamma_bits: u64, cap: u64) -> u64 {
    if max_gamma_bits < 1 || cap == 0 {
        return 0;
    }
    let max_log = (max_gamma_bits - 1) / 2;
    if max_log >= 62 {
        return cap;
    }
    let bound = (1u64 << (max_log + 1)) - 2;
    if bound < cap {
        bound
    } else {
        cap
    }
}

/// Exact prefix-free call-site AST description length `DL(expr | lib)` in bits matching
/// Lean Theorem 26 (`specialistBits`):
/// - `Atom`: `2 + action_bits`
/// - `Seq(l, r)`: `2 + bits(l) + bits(r)`
/// - `Repeat(k, body)`: `2 + elias_gamma_bits(k) + bits(body)` (`k >= 1`)
/// - `Call(idx)`: `2 + elias_gamma_bits(idx)`
pub fn specialist_bits(ast: &SpecialistAst, action_bits: u64) -> u64 {
    assert!(action_bits >= 1, "action_bits must be >= 1");
    match ast {
        SpecialistAst::Atom(_) => 2u64.saturating_add(action_bits),
        SpecialistAst::Seq(left, right) => 2u64
            .saturating_add(specialist_bits(left, action_bits))
            .saturating_add(specialist_bits(right, action_bits)),
        SpecialistAst::Repeat { count, body } => {
            assert!(*count >= 1, "repeat count must be >= 1");
            2u64.saturating_add(elias_gamma_bits(*count))
                .saturating_add(specialist_bits(body, action_bits))
        }
        SpecialistAst::Call(skill_index) => {
            2u64.saturating_add(elias_gamma_bits(*skill_index as u64))
        }
    }
}

/// Exact `.atom`-tagged flat-plan bit length matching Lean Theorem 26:
/// `flatBits(action_bits, len) = len * (2 + action_bits)` (computed in `u128`).
#[inline]
pub fn flat_sequence_bits(action_count: u64, action_bits: u64) -> u128 {
    assert!(action_bits >= 1, "action_bits must be >= 1");
    (action_count as u128).saturating_mul(2u128 + (action_bits as u128))
}

/// Exact prefix-free bit cost of storing one skill macro of length `body_len` in the library:
/// `elias_gamma_bits(body_len) + flat_sequence_bits(body_len, action_bits)`.
#[inline]
pub fn library_entry_bits(body_len: u64, action_bits: u64) -> u128 {
    assert!(action_bits >= 1, "action_bits must be >= 1");
    (elias_gamma_bits(body_len) as u128).saturating_add(flat_sequence_bits(body_len, action_bits))
}

/// Total Kraft-McMillan prefix-free bit cost `DL(lib)` of storing every skill macro in `library`
/// (matching Lean Theorem 26 `libraryBits`):
/// `library.len() + 1 + sum(library_entry_bits(entry.len(), action_bits))`
/// (1-bit `"1"` continuation prefix per entry plus 1-bit `"0"` terminator).
pub fn library_bits(library: &[Vec<u32>], action_bits: u64) -> u128 {
    assert!(action_bits >= 1, "action_bits must be >= 1");
    let mut total = (library.len() as u128).saturating_add(1);
    for skill in library {
        total = total.saturating_add(library_entry_bits(skill.len() as u64, action_bits));
    }
    total
}

/// Exact signed bit savings (`flat_bits - target_bits`) without `u64 -> i64` truncation.
#[inline]
pub fn signed_bit_diff(flat_bits: u128, target_bits: u128) -> i128 {
    (flat_bits as i128) - (target_bits as i128)
}

/// Build the canonical flat binary `seq`-of-`atom` AST for a non-empty action slice.
pub fn build_flat_sequence_ast(actions: &[u32]) -> Option<SpecialistAst> {
    if actions.is_empty() {
        return None;
    }
    let mut current = SpecialistAst::atom(*actions.last()?);
    for &act in actions[..actions.len() - 1].iter().rev() {
        current = SpecialistAst::seq(SpecialistAst::atom(act), current);
    }
    Some(current)
}

/// Fail-closed specialist AST evaluator.
/// Returns `None` on out-of-bounds `Call`, `Repeat.count == 0`, or expanded length `> max_plan_len`.
/// Short-circuits zero-length repeat bodies immediately so `repeat(10^9, call(empty))` never spins.
pub fn evaluate_specialist(
    library: &[Vec<u32>],
    ast: &SpecialistAst,
    max_plan_len: usize,
) -> Option<Vec<u32>> {
    if max_plan_len == 0 {
        return None;
    }
    let mut out = Vec::new();
    fn expand(
        library: &[Vec<u32>],
        node: &SpecialistAst,
        max_plan_len: usize,
        out: &mut Vec<u32>,
    ) -> bool {
        match node {
            SpecialistAst::Atom(act) => {
                if out.len() >= max_plan_len {
                    return false;
                }
                out.push(*act);
                true
            }
            SpecialistAst::Seq(left, right) => {
                expand(library, left, max_plan_len, out)
                    && expand(library, right, max_plan_len, out)
            }
            SpecialistAst::Repeat { count, body } => {
                if *count == 0 {
                    return false;
                }
                let unit = match evaluate_specialist(library, body, max_plan_len) {
                    Some(v) => v,
                    None => return false,
                };
                if unit.is_empty() {
                    // Early-return prevents O(count) spin on empty skill bodies
                    return true;
                }
                let remaining = (max_plan_len - out.len()) as u128;
                let needed = (*count as u128).saturating_mul(unit.len() as u128);
                if needed > remaining {
                    return false;
                }
                for _ in 0..*count {
                    out.extend_from_slice(&unit);
                }
                true
            }
            SpecialistAst::Call(skill_index) => {
                let skill = match library.get(*skill_index) {
                    Some(s) => s,
                    None => return false,
                };
                if out.len().saturating_add(skill.len()) > max_plan_len {
                    return false;
                }
                out.extend_from_slice(skill);
                true
            }
        }
    }

    if expand(library, ast, max_plan_len, &mut out) {
        Some(out)
    } else {
        None
    }
}

/// Append-only promoted skill library with strict two-part Elias-gamma MDL promotion gating.
#[derive(Clone, Debug, Default)]
pub struct SkillLibrary {
    skills: Vec<Vec<u32>>,
}

impl SkillLibrary {
    pub fn new() -> Self {
        Self { skills: Vec::new() }
    }

    pub fn len(&self) -> usize {
        self.skills.len()
    }

    pub fn is_empty(&self) -> bool {
        self.skills.is_empty()
    }

    pub fn skills(&self) -> &[Vec<u32>] {
        &self.skills
    }

    pub fn total_definition_bits(&self, action_bits: u64) -> u128 {
        library_bits(&self.skills, action_bits)
    }

    /// Strict two-part Elias-gamma MDL promotion check:
    /// - Rejects `action_bits == 0`, empty blocks, and bloated 1-step wrappers (`block.len() < 2`).
    /// - When `observed_repeat_count >= 2`, enforces strict unconditional two-part compression:
    ///   `library_entry_bits(|block|, action_bits) + specialist_bits(repeat(k, call(idx))) < flat_sequence_bits(k * |block|, action_bits)`.
    pub fn passes_mdl_gate(
        &self,
        block: &[u32],
        action_bits: u64,
        observed_repeat_count: u64,
    ) -> bool {
        if action_bits == 0 || block.len() < 2 || observed_repeat_count == 0 {
            return false;
        }
        if observed_repeat_count >= 2 {
            let block_len = block.len() as u64;
            let framing_bits: u128 = if self.skills.is_empty() { 2 } else { 1 };
            let entry_bits = framing_bits.saturating_add(library_entry_bits(block_len, action_bits));
            let call_ast = SpecialistAst::repeat(
                observed_repeat_count,
                SpecialistAst::call(self.skills.len()),
            );
            let call_bits = specialist_bits(&call_ast, action_bits) as u128;
            let total_len = match (block_len as u128).checked_mul(observed_repeat_count as u128) {
                Some(v) => v,
                None => return false,
            };
            let flat_bits = total_len.saturating_mul(2u128 + (action_bits as u128));
            return entry_bits.saturating_add(call_bits) < flat_bits;
        }
        true
    }

    /// Promote a reusable skill block if it passes the two-part MDL gate and is not a duplicate.
    pub fn try_promote(
        &mut self,
        block: &[u32],
        action_bits: u64,
        observed_repeat_count: u64,
    ) -> Option<usize> {
        if !self.passes_mdl_gate(block, action_bits, observed_repeat_count) {
            return None;
        }
        if self.skills.iter().any(|existing| existing.as_slice() == block) {
            return None;
        }
        let idx = self.skills.len();
        self.skills.push(block.to_vec());
        Some(idx)
    }
}

/// Shortest exact periodic decomposition `block^repeat_count` (`repeat_count >= 2`).
pub fn discover_periodic_block(actions: &[u32]) -> Option<(Vec<u32>, u64)> {
    let n = actions.len();
    if n < 2 {
        return None;
    }
    for period in 1..=(n / 2) {
        if n % period != 0 {
            continue;
        }
        let mut ok = true;
        for i in period..n {
            if actions[i] != actions[i % period] {
                ok = false;
                break;
            }
        }
        if ok {
            return Some((actions[..period].to_vec(), (n / period) as u64));
        }
    }
    None
}

/// Dense GPU-ready discrete curriculum world mirroring `SPECIALIST_EVAL_MDL_WGSL` tables.
#[derive(Clone, Debug)]
pub struct ProceduralBlockWorld {
    pub num_states: u32,
    pub num_actions: u32,
    pub initial_state: u32,
    pub action_bits: u64,
    pub expected_optimal_cost: u64,
    pub next_state_table: Vec<u32>,
    pub step_cost_table: Vec<u32>,
    pub state_flags: Vec<u32>,
}

impl ProceduralBlockWorld {
    /// Build an unbounded periodic block curriculum world of horizon `block_depth * repeat_count`.
    pub fn new(block_depth: u32, repeat_count: u32, with_traps: bool) -> Self {
        Self::new_shifted(block_depth, repeat_count, 0, with_traps)
    }

    /// Build a shifted-action periodic block world where phase `p` expects `(p + action_shift) % block_depth`.
    pub fn new_shifted(
        block_depth: u32,
        repeat_count: u32,
        action_shift: u32,
        with_traps: bool,
    ) -> Self {
        assert!(block_depth >= 2, "block_depth must be >= 2");
        assert!(repeat_count >= 1, "repeat_count must be >= 1");

        let horizon = block_depth
            .checked_mul(repeat_count)
            .expect("horizon overflow");
        let trap_state = horizon + 1;
        let num_states = if with_traps { horizon + 2 } else { horizon + 1 };
        let num_actions = if with_traps {
            block_depth + 1
        } else {
            block_depth
        };

        let table_len = (num_states as usize) * (num_actions as usize);
        let mut next_state_table = vec![INF_U32; table_len];
        let mut step_cost_table = vec![INF_U32; table_len];
        let mut state_flags = vec![STATE_VIABLE_BIT; num_states as usize];

        state_flags[horizon as usize] = STATE_VIABLE_BIT | STATE_GOAL_BIT;
        if with_traps {
            state_flags[trap_state as usize] = 0;
        }

        for s in 0..horizon {
            let phase = (s % block_depth + action_shift) % block_depth;
            let row = (s as usize) * (num_actions as usize);
            next_state_table[row + phase as usize] = s + 1;
            step_cost_table[row + phase as usize] = 1;
            if with_traps {
                next_state_table[row + block_depth as usize] = trap_state;
                step_cost_table[row + block_depth as usize] = 1;
            }
        }

        Self {
            num_states,
            num_actions,
            initial_state: 0,
            action_bits: exact_bit_width(num_actions as u64),
            expected_optimal_cost: horizon as u64,
            next_state_table,
            step_cost_table,
            state_flags,
        }
    }

    /// Build a two-phase composite curriculum world requiring `block_a` repeated `repeat_a`
    /// times followed by `block_b` repeated `repeat_b` times, plus an irreversible trap.
    pub fn new_two_skill(block_a: u32, block_b: u32, repeat_a: u32, repeat_b: u32) -> Self {
        assert!(block_a >= 2 && block_b >= 2, "block_a and block_b must be >= 2");
        assert!(repeat_a + repeat_b >= 1, "repeat_a + repeat_b must be >= 1");

        let horizon_a = block_a.checked_mul(repeat_a).expect("horizon_a overflow");
        let horizon_b = block_b.checked_mul(repeat_b).expect("horizon_b overflow");
        let total_horizon = horizon_a
            .checked_add(horizon_b)
            .expect("total_horizon overflow");

        let trap_state = total_horizon + 1;
        let num_states = total_horizon + 2;
        let trap_action = block_a + block_b;
        let num_actions = trap_action + 1;

        let table_len = (num_states as usize) * (num_actions as usize);
        let mut next_state_table = vec![INF_U32; table_len];
        let mut step_cost_table = vec![INF_U32; table_len];
        let mut state_flags = vec![STATE_VIABLE_BIT; num_states as usize];
        state_flags[total_horizon as usize] = STATE_VIABLE_BIT | STATE_GOAL_BIT;
        state_flags[trap_state as usize] = 0;

        for s in 0..total_horizon {
            let row = (s as usize) * (num_actions as usize);
            let act = if s < horizon_a {
                s % block_a
            } else {
                block_a + ((s - horizon_a) % block_b)
            };
            next_state_table[row + act as usize] = s + 1;
            step_cost_table[row + act as usize] = 1;
            next_state_table[row + trap_action as usize] = trap_state;
            step_cost_table[row + trap_action as usize] = 1;
        }

        Self {
            num_states,
            num_actions,
            initial_state: 0,
            action_bits: exact_bit_width(num_actions as u64),
            expected_optimal_cost: total_horizon as u64,
            next_state_table,
            step_cost_table,
            state_flags,
        }
    }

    /// Direct step-by-step plan verifier enforcing action bounds, viability, and exact goal.
    pub fn verify_plan(&self, actions: &[u32]) -> Option<(u32, u64)> {
        if self.initial_state >= self.num_states
            || (self.initial_state as usize) >= self.state_flags.len()
        {
            return None;
        }
        if (self.state_flags[self.initial_state as usize] & STATE_VIABLE_BIT) == 0 {
            return None;
        }
        let mut cur = self.initial_state;
        let mut total_cost = 0u64;
        for &act in actions {
            if act >= self.num_actions {
                return None;
            }
            let idx = (cur as usize)
                .checked_mul(self.num_actions as usize)?
                .checked_add(act as usize)?;
            let nxt = *self.next_state_table.get(idx)?;
            let cost = *self.step_cost_table.get(idx)?;
            if nxt >= self.num_states
                || (nxt as usize) >= self.state_flags.len()
                || cost == INF_U32
            {
                return None;
            }
            if (self.state_flags[nxt as usize] & STATE_VIABLE_BIT) == 0 {
                return None;
            }
            total_cost = total_cost.checked_add(cost as u64)?;
            cur = nxt;
        }
        if (cur as usize) >= self.state_flags.len()
            || (self.state_flags[cur as usize] & STATE_GOAL_BIT) == 0
        {
            return None;
        }
        Some((cur, total_cost))
    }

    /// Exact deterministic weighted Dijkstra search (`BinaryHeap<(Reverse<u64>, Reverse<u32>, Reverse<usize>)>`)
    /// sound for arbitrary non-negative `u32` edge weights (including weighted detours and zero-cost edges).
    /// Returns `(Some((plan, total_cost)), states_expanded)`.
    pub fn solve_object_level(&self, max_expansions: usize) -> (Option<(Vec<u32>, u64)>, usize) {
        if self.initial_state >= self.num_states
            || (self.initial_state as usize) >= self.state_flags.len()
            || (self.state_flags[self.initial_state as usize] & STATE_VIABLE_BIT) == 0
        {
            return (None, 0);
        }
        if (self.state_flags[self.initial_state as usize] & STATE_GOAL_BIT) != 0 {
            return (Some((Vec::new(), 0)), 0);
        }

        let n = self.num_states as usize;
        let mut dist = vec![u64::MAX; n];
        let mut hops = vec![u32::MAX; n];
        let mut parent: Vec<Option<(u32, u32)>> = vec![None; n];
        let mut heap: BinaryHeap<(Reverse<u64>, Reverse<u32>, Reverse<usize>)> = BinaryHeap::new();

        let start = self.initial_state as usize;
        dist[start] = 0;
        hops[start] = 0;
        heap.push((Reverse(0), Reverse(0), Reverse(start)));

        let mut expansions = 0usize;
        while let Some((Reverse(d), Reverse(h), Reverse(cur))) = heap.pop() {
            if d > dist[cur] || (d == dist[cur] && h > hops[cur]) {
                continue;
            }
            if (self.state_flags[cur] & STATE_GOAL_BIT) != 0 {
                let mut plan = Vec::new();
                let mut s = cur;
                while let Some((prev, act)) = parent[s] {
                    plan.push(act);
                    s = prev as usize;
                }
                plan.reverse();
                return (Some((plan, dist[cur])), expansions);
            }
            if expansions >= max_expansions {
                break;
            }
            expansions += 1;

            let next_h = match h.checked_add(1) {
                Some(v) if v < u32::MAX => v,
                _ => continue,
            };
            let row = match cur.checked_mul(self.num_actions as usize) {
                Some(r) => r,
                None => continue,
            };
            for act in 0..self.num_actions {
                let idx = match row.checked_add(act as usize) {
                    Some(v) => v,
                    None => continue,
                };
                let nxt = match self.next_state_table.get(idx) {
                    Some(&v) => v,
                    None => continue,
                };
                let cost = match self.step_cost_table.get(idx) {
                    Some(&v) => v,
                    None => continue,
                };
                if nxt >= self.num_states
                    || (nxt as usize) >= self.state_flags.len()
                    || cost == INF_U32
                {
                    continue;
                }
                if (self.state_flags[nxt as usize] & STATE_VIABLE_BIT) == 0 {
                    continue;
                }
                let next_d = match d.checked_add(cost as u64) {
                    Some(v) if v < u64::MAX => v,
                    _ => continue,
                };
                let nxt_idx = nxt as usize;
                let better =
                    next_d < dist[nxt_idx] || (next_d == dist[nxt_idx] && next_h < hops[nxt_idx]);
                if better {
                    dist[nxt_idx] = next_d;
                    hops[nxt_idx] = next_h;
                    parent[nxt_idx] = Some((cur as u32, act));
                    heap.push((Reverse(next_d), Reverse(next_h), Reverse(nxt_idx)));
                }
            }
        }
        (None, expansions)
    }
}

#[inline]
const fn wgsl_sat_add_u32(a: u32, b: u32) -> u32 {
    if a == INF_U32 || b == INF_U32 {
        return INF_U32;
    }
    if b >= INF_U32 - a {
        return INF_U32;
    }
    a + b
}

#[inline]
const fn wgsl_sat_mul_u32(a: u32, b: u32) -> u32 {
    if a == 0 || b == 0 {
        return 0;
    }
    if a == INF_U32 || b == INF_U32 {
        return INF_U32;
    }
    let max_a = (INF_U32 - 1) / b;
    if a > max_a {
        return INF_U32;
    }
    a * b
}

/// Bit-exact CPU emulator mirroring `shaders::SPECIALIST_EVAL_MDL_WGSL` instruction-for-instruction
/// with an explicit 2D dispatch grid `(dispatch_x, dispatch_y)` and overflow-safe bounds checks
/// against every slice length (matching WGSL `arrayLength(&...)`). Never panics on OOB or
/// wrapping inputs.
pub fn emulate_specialist_eval_mdl_wgsl_with_grid(
    params: SpecialistEvalParamsGpu,
    dispatch_x: u32,
    dispatch_y: u32,
    candidate_meta: &[CandidateMetaGpu],
    candidate_actions: &[u32],
    next_state_table: &[u32],
    step_cost_table: &[u32],
    state_flags: &[u32],
) -> Vec<CandidateEvalOutGpu> {
    let out_len = (params.num_candidates as usize).min(candidate_meta.len());
    let mut out = vec![
        CandidateEvalOutGpu {
            status_valid: 0,
            total_exec_cost: INF_U32,
            levin_mdl_score: INF_U32,
            steps_executed: 0,
        };
        out_len
    ];
    if out_len == 0 || dispatch_x == 0 || dispatch_y == 0 {
        return out;
    }

    let actions_len = candidate_actions.len().min(u32::MAX as usize) as u32;
    let flags_len = state_flags.len().min(u32::MAX as usize) as u32;
    let next_tbl_len = next_state_table.len().min(u32::MAX as usize) as u32;
    let cost_tbl_len = step_cost_table.len().min(u32::MAX as usize) as u32;
    let meta_len = candidate_meta.len().min(u32::MAX as usize) as u32;
    let results_len = out.len().min(u32::MAX as usize) as u32;

    let threads_x = (dispatch_x as u64).saturating_mul(64);
    for gy in 0..dispatch_y {
        let row_base = wgsl_sat_mul_u32(gy, params.grid_width);
        for gx_u64 in 0..threads_x {
            if gx_u64 >= (INF_U32 as u64) {
                break;
            }
            let gx = gx_u64 as u32;
            let cid = wgsl_sat_add_u32(row_base, gx);
            if cid == INF_U32
                || cid >= params.num_candidates
                || cid >= meta_len
                || cid >= results_len
            {
                continue;
            }

            let meta = candidate_meta[cid as usize];
            if (meta.flags & CAND_DISABLED_BIT) != 0
                || meta.dl_bits == 0
                || meta.dl_bits > params.max_dl_bits
                || meta.action_len > params.max_exec_steps
                || meta.action_offset > actions_len
                || meta.action_len > actions_len - meta.action_offset
                || params.initial_state >= params.num_states
                || params.initial_state >= flags_len
                || params.num_actions == 0
            {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    steps_executed: 0,
                };
                continue;
            }

            if (state_flags[params.initial_state as usize] & STATE_VIABLE_BIT) == 0 {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    steps_executed: 0,
                };
                continue;
            }

            let mut cur_state = params.initial_state;
            let mut total_cost = 0u32;
            let mut steps_executed = 0u32;
            let mut valid = 1u32;

            for step in 0..meta.action_len {
                let act = candidate_actions[(meta.action_offset + step) as usize];
                if act >= params.num_actions {
                    valid = 0;
                    break;
                }
                let tbl_idx =
                    wgsl_sat_add_u32(wgsl_sat_mul_u32(cur_state, params.num_actions), act);
                if tbl_idx == INF_U32 || tbl_idx >= next_tbl_len || tbl_idx >= cost_tbl_len {
                    valid = 0;
                    break;
                }
                let nxt = next_state_table[tbl_idx as usize];
                let cost = step_cost_table[tbl_idx as usize];
                if nxt >= params.num_states || nxt >= flags_len || cost == INF_U32 {
                    valid = 0;
                    break;
                }
                if (state_flags[nxt as usize] & STATE_VIABLE_BIT) == 0 {
                    valid = 0;
                    break;
                }
                let next_total = wgsl_sat_add_u32(total_cost, cost);
                if next_total == INF_U32 {
                    valid = 0;
                    break;
                }
                total_cost = next_total;
                cur_state = nxt;
                steps_executed += 1;
            }

            if valid == 0
                || cur_state >= flags_len
                || (state_flags[cur_state as usize] & STATE_GOAL_BIT) == 0
            {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    steps_executed,
                };
                continue;
            }

            let weighted_dl = wgsl_sat_mul_u32(meta.dl_bits, params.mdl_weight);
            let levin_mdl_score = wgsl_sat_add_u32(weighted_dl, total_cost);
            if levin_mdl_score == INF_U32 {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    steps_executed,
                };
                continue;
            }

            out[cid as usize] = CandidateEvalOutGpu {
                status_valid: 1,
                total_exec_cost: total_cost,
                levin_mdl_score,
                steps_executed,
            };
        }
    }
    out
}

/// Convenience wrapper dispatching `emulate_specialist_eval_mdl_wgsl_with_grid` over
/// `compute_dispatch_2d(params.num_candidates as u64)`.
pub fn emulate_specialist_eval_mdl_wgsl(
    params: SpecialistEvalParamsGpu,
    candidate_meta: &[CandidateMetaGpu],
    candidate_actions: &[u32],
    next_state_table: &[u32],
    step_cost_table: &[u32],
    state_flags: &[u32],
) -> Vec<CandidateEvalOutGpu> {
    let (dx, dy, expected_gw) = compute_dispatch_2d(params.num_candidates as u64);
    assert_eq!(
        params.grid_width, expected_gw,
        "params.grid_width must match compute_dispatch_2d"
    );
    emulate_specialist_eval_mdl_wgsl_with_grid(
        params,
        dx,
        dy,
        candidate_meta,
        candidate_actions,
        next_state_table,
        step_cost_table,
        state_flags,
    )
}

/// Outcome of compositional specialist synthesis in Rust, reporting BOTH call-site bits
/// `DL(expr | lib)` and explicit two-part unconditional MDL bits `DL(lib) + DL(expr | lib)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SynthesisOutcome {
    pub solved: bool,
    pub used_fallback_search: bool,
    pub ast: Option<SpecialistAst>,
    pub plan: Vec<u32>,
    pub total_cost: u64,
    pub call_site_bits: u64,
    pub compressed_bits: u64,
    pub library_definition_bits: u128,
    pub total_two_part_mdl_bits: u128,
    pub flat_bits: u128,
    pub bits_saved: i128,
    pub two_part_bits_saved: i128,
    pub compressed_strictly: bool,
    pub two_part_compressed_strictly: bool,
    pub meta_candidates_checked: usize,
    pub object_search_expansions: usize,
    pub promoted_skill_index: Option<usize>,
}

/// Bounded bottom-up Elias-gamma compositional specialist synthesizer mirroring TypeScript
/// `synthesizeComposedSpecialist`.
///
/// Packs bounded enumerated candidate ASTs into `CandidateMetaGpu` + flat `candidate_actions`
/// and scores the batch live through `emulate_specialist_eval_mdl_wgsl` (selecting the minimum
/// call-site DL valid candidate satisfying optional `certified_optimal_cost`). Falls back to
/// exact Dijkstra `solve_object_level` + periodic factoring + strict two-part MDL promotion
/// (re-verified via `evaluate_specialist` and `world.verify_plan`) when no library composition
/// solves the problem.
#[allow(clippy::too_many_arguments)]
pub fn synthesize_composed_specialist_bounded(
    world: &ProceduralBlockWorld,
    library: &mut SkillLibrary,
    max_dl_bits: u64,
    max_repeat: u64,
    candidate_budget: usize,
    max_plan_len: usize,
    max_object_expansions: usize,
    certified_optimal_cost: Option<u32>,
) -> SynthesisOutcome {
    assert!(world.action_bits >= 1, "world.action_bits must be >= 1");
    assert!(max_dl_bits >= 1, "max_dl_bits must be >= 1");
    assert!(candidate_budget >= 1, "candidate_budget must be >= 1");
    assert!(max_plan_len >= 1, "max_plan_len must be >= 1");

    let max_stored = candidate_budget.saturating_mul(4);
    let mut ranked: Vec<(u64, u8, usize, SpecialistAst)> = Vec::new();
    let mut order = 0usize;
    let lib_len = library.len();

    let call_bits_by_skill: Vec<u64> = (0..lib_len)
        .map(|i| 2u64.saturating_add(elias_gamma_bits(i as u64)))
        .collect();
    let atom_bits = 2u64.saturating_add(world.action_bits);

    // Depth 0: single calls and atoms
    for (i, &bits) in call_bits_by_skill.iter().enumerate() {
        if ranked.len() >= max_stored {
            break;
        }
        if bits <= max_dl_bits {
            ranked.push((bits, 0, order, SpecialistAst::call(i)));
            order += 1;
        }
    }
    if atom_bits <= max_dl_bits {
        for a in 0..world.num_actions {
            if ranked.len() >= max_stored {
                break;
            }
            ranked.push((atom_bits, 0, order, SpecialistAst::atom(a)));
            order += 1;
        }
    }

    // Depth 1: repeat(k, call(i)), seq(call(i), call(j)), repeat(k, atom(a))
    for (i, &body_bits) in call_bits_by_skill.iter().enumerate() {
        if ranked.len() >= max_stored {
            break;
        }
        let feasible_k = max_feasible_elias_gamma_arg(
            max_dl_bits.saturating_sub(2u64.saturating_add(body_bits)),
            max_repeat,
        );
        for k in 2..=feasible_k {
            if ranked.len() >= max_stored {
                break;
            }
            let bits = 2u64
                .saturating_add(elias_gamma_bits(k))
                .saturating_add(body_bits);
            if bits <= max_dl_bits {
                ranked.push((
                    bits,
                    1,
                    order,
                    SpecialistAst::repeat(k, SpecialistAst::call(i)),
                ));
                order += 1;
            }
        }
    }
    for (i, &left_bits) in call_bits_by_skill.iter().enumerate() {
        if ranked.len() >= max_stored {
            break;
        }
        for (j, &right_bits) in call_bits_by_skill.iter().enumerate() {
            if ranked.len() >= max_stored {
                break;
            }
            let bits = 2u64.saturating_add(left_bits).saturating_add(right_bits);
            if bits <= max_dl_bits {
                ranked.push((
                    bits,
                    1,
                    order,
                    SpecialistAst::seq(SpecialistAst::call(i), SpecialistAst::call(j)),
                ));
                order += 1;
            }
        }
    }
    let feasible_atom_k = max_feasible_elias_gamma_arg(
        max_dl_bits.saturating_sub(2u64.saturating_add(atom_bits)),
        max_repeat,
    );
    for k in 2..=feasible_atom_k {
        if ranked.len() >= max_stored {
            break;
        }
        let bits = 2u64
            .saturating_add(elias_gamma_bits(k))
            .saturating_add(atom_bits);
        if bits <= max_dl_bits {
            for a in 0..world.num_actions {
                if ranked.len() >= max_stored {
                    break;
                }
                ranked.push((
                    bits,
                    1,
                    order,
                    SpecialistAst::repeat(k, SpecialistAst::atom(a)),
                ));
                order += 1;
            }
        }
    }

    // Depth 2: composed repeats + tails + dual-skill repeats
    for (i, &left_bits) in call_bits_by_skill.iter().enumerate() {
        if ranked.len() >= max_stored {
            break;
        }
        for (j, &right_bits) in call_bits_by_skill.iter().enumerate() {
            if ranked.len() >= max_stored {
                break;
            }
            let single_overhead = 4u64.saturating_add(left_bits).saturating_add(right_bits);
            let feasible_k = max_feasible_elias_gamma_arg(
                max_dl_bits.saturating_sub(single_overhead),
                max_repeat,
            );
            for k in 2..=feasible_k {
                if ranked.len() >= max_stored {
                    break;
                }
                let bits = single_overhead.saturating_add(elias_gamma_bits(k));
                if bits <= max_dl_bits {
                    ranked.push((
                        bits,
                        2,
                        order,
                        SpecialistAst::seq(
                            SpecialistAst::repeat(k, SpecialistAst::call(i)),
                            SpecialistAst::call(j),
                        ),
                    ));
                    order += 1;
                    if ranked.len() < max_stored {
                        ranked.push((
                            bits,
                            2,
                            order,
                            SpecialistAst::seq(
                                SpecialistAst::call(i),
                                SpecialistAst::repeat(k, SpecialistAst::call(j)),
                            ),
                        ));
                        order += 1;
                    }
                    if ranked.len() < max_stored {
                        ranked.push((
                            bits,
                            2,
                            order,
                            SpecialistAst::repeat(
                                k,
                                SpecialistAst::seq(SpecialistAst::call(i), SpecialistAst::call(j)),
                            ),
                        ));
                        order += 1;
                    }
                }
            }

            let dual_overhead = 6u64.saturating_add(left_bits).saturating_add(right_bits);
            let feasible_k1 = max_feasible_elias_gamma_arg(
                max_dl_bits.saturating_sub(dual_overhead.saturating_add(3)),
                max_repeat,
            );
            for k1 in 2..=feasible_k1 {
                if ranked.len() >= max_stored {
                    break;
                }
                let g1 = elias_gamma_bits(k1);
                let feasible_k2 = max_feasible_elias_gamma_arg(
                    max_dl_bits.saturating_sub(dual_overhead.saturating_add(g1)),
                    max_repeat,
                );
                for k2 in 2..=feasible_k2 {
                    if ranked.len() >= max_stored {
                        break;
                    }
                    let bits = dual_overhead
                        .saturating_add(g1)
                        .saturating_add(elias_gamma_bits(k2));
                    if bits <= max_dl_bits {
                        ranked.push((
                            bits,
                            2,
                            order,
                            SpecialistAst::seq(
                                SpecialistAst::repeat(k1, SpecialistAst::call(i)),
                                SpecialistAst::repeat(k2, SpecialistAst::call(j)),
                            ),
                        ));
                        order += 1;
                    }
                }
            }
        }
    }

    ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));
    ranked.truncate(candidate_budget);

    // Pack enumerated candidates into GPU buffers and score the entire batch LIVE via
    // `emulate_specialist_eval_mdl_wgsl`!
    let mut packed_actions: Vec<u32> = Vec::new();
    let mut candidate_meta: Vec<CandidateMetaGpu> = Vec::with_capacity(ranked.len());
    let mut expanded_plans: Vec<Option<Vec<u32>>> = Vec::with_capacity(ranked.len());

    for (bits, _, _, ast) in &ranked {
        if let Some(plan) = evaluate_specialist(library.skills(), ast, max_plan_len) {
            let offset = packed_actions.len() as u32;
            let len = plan.len() as u32;
            packed_actions.extend_from_slice(&plan);
            candidate_meta.push(CandidateMetaGpu {
                action_offset: offset,
                action_len: len,
                dl_bits: (*bits).min(u32::MAX as u64) as u32,
                flags: 0,
            });
            expanded_plans.push(Some(plan));
        } else {
            candidate_meta.push(CandidateMetaGpu {
                action_offset: 0,
                action_len: 0,
                dl_bits: (*bits).min(u32::MAX as u64) as u32,
                flags: CAND_DISABLED_BIT,
            });
            expanded_plans.push(None);
        }
    }

    let checked = ranked.len();
    let lib_bits_before = library.total_definition_bits(world.action_bits);

    if !candidate_meta.is_empty() {
        let (_, _, grid_width) = compute_dispatch_2d(candidate_meta.len() as u64);
        let params = SpecialistEvalParamsGpu {
            num_candidates: candidate_meta.len() as u32,
            num_states: world.num_states,
            num_actions: world.num_actions,
            initial_state: world.initial_state,
            max_dl_bits: max_dl_bits.min(u32::MAX as u64) as u32,
            mdl_weight: 1,
            grid_width,
            max_exec_steps: max_plan_len.min(u32::MAX as usize) as u32,
        };
        let gpu_results = emulate_specialist_eval_mdl_wgsl(
            params,
            &candidate_meta,
            &packed_actions,
            &world.next_state_table,
            &world.step_cost_table,
            &world.state_flags,
        );

        // `ranked` is sorted in ascending `(call_site_bits, depth, tie_order)`, so the first
        // valid entry meeting optional `certified_optimal_cost` is the exact minimum-DL winner!
        for (idx, res) in gpu_results.iter().enumerate() {
            if res.status_valid != 1 {
                continue;
            }
            if let Some(opt_cap) = certified_optimal_cost {
                if res.total_exec_cost > opt_cap {
                    continue;
                }
            }
            if let Some(plan) = expanded_plans[idx].take() {
                let (bits, _, _, ast) = &ranked[idx];
                let flat = flat_sequence_bits(plan.len() as u64, world.action_bits);
                let two_part = lib_bits_before.saturating_add(*bits as u128);
                return SynthesisOutcome {
                    solved: true,
                    used_fallback_search: false,
                    ast: Some(ast.clone()),
                    plan,
                    total_cost: res.total_exec_cost as u64,
                    call_site_bits: *bits,
                    compressed_bits: *bits,
                    library_definition_bits: lib_bits_before,
                    total_two_part_mdl_bits: two_part,
                    flat_bits: flat,
                    bits_saved: signed_bit_diff(flat, *bits as u128),
                    two_part_bits_saved: signed_bit_diff(flat, two_part),
                    compressed_strictly: (*bits as u128) < flat,
                    two_part_compressed_strictly: two_part < flat,
                    meta_candidates_checked: idx + 1,
                    object_search_expansions: 0,
                    promoted_skill_index: None,
                };
            }
        }
    }

    // Fallback to exact weighted Dijkstra object-level search
    let (search_res, expansions) = world.solve_object_level(max_object_expansions);
    if let Some((plan, cost)) = search_res {
        let verified_fallback = world.verify_plan(&plan);
        let opt_ok = certified_optimal_cost.map_or(true, |cap| cost <= cap as u64);
        if verified_fallback.is_none() || !opt_ok {
            return SynthesisOutcome {
                solved: false,
                used_fallback_search: true,
                ast: None,
                plan: Vec::new(),
                total_cost: 0,
                call_site_bits: 0,
                compressed_bits: 0,
                library_definition_bits: lib_bits_before,
                total_two_part_mdl_bits: lib_bits_before,
                flat_bits: 0,
                bits_saved: 0,
                two_part_bits_saved: 0,
                compressed_strictly: false,
                two_part_compressed_strictly: false,
                meta_candidates_checked: checked,
                object_search_expansions: expansions,
                promoted_skill_index: None,
            };
        }

        let mut promoted_idx = None;
        let mut final_ast = build_flat_sequence_ast(&plan);

        let candidate_promotion = if let Some((block, rep)) = discover_periodic_block(&plan) {
            Some((block, rep))
        } else {
            Some((plan.clone(), 1u64))
        };

        if let Some((block, rep)) = candidate_promotion {
            if let Some(idx) = library.try_promote(&block, world.action_bits, rep) {
                promoted_idx = Some(idx);
                let promoted_ast = if rep > 1 {
                    SpecialistAst::repeat(rep, SpecialistAst::call(idx))
                } else {
                    SpecialistAst::call(idx)
                };
                // Parity with TS: verify promoted AST fits max_dl_bits and passes evaluate + verify_plan
                if specialist_bits(&promoted_ast, world.action_bits) <= max_dl_bits {
                    if let Some(expanded) =
                        evaluate_specialist(library.skills(), &promoted_ast, max_plan_len)
                    {
                        if let Some((_, p_cost)) = world.verify_plan(&expanded) {
                            if certified_optimal_cost.map_or(true, |cap| p_cost <= cap as u64) {
                                final_ast = Some(promoted_ast);
                            }
                        }
                    }
                }
            }
        }

        let updated_lib_bits = library.total_definition_bits(world.action_bits);
        let flat = flat_sequence_bits(plan.len() as u64, world.action_bits);
        let call_bits = final_ast
            .as_ref()
            .map(|a| specialist_bits(a, world.action_bits))
            .unwrap_or(0);
        let two_part = updated_lib_bits.saturating_add(call_bits as u128);
        return SynthesisOutcome {
            solved: true,
            used_fallback_search: true,
            ast: final_ast,
            plan,
            total_cost: cost,
            call_site_bits: call_bits,
            compressed_bits: call_bits,
            library_definition_bits: updated_lib_bits,
            total_two_part_mdl_bits: two_part,
            flat_bits: flat,
            bits_saved: signed_bit_diff(flat, call_bits as u128),
            two_part_bits_saved: signed_bit_diff(flat, two_part),
            compressed_strictly: (call_bits as u128) < flat,
            two_part_compressed_strictly: two_part < flat,
            meta_candidates_checked: checked,
            object_search_expansions: expansions,
            promoted_skill_index: promoted_idx,
        };
    }

    SynthesisOutcome {
        solved: false,
        used_fallback_search: true,
        ast: None,
        plan: Vec::new(),
        total_cost: 0,
        call_site_bits: 0,
        compressed_bits: 0,
        library_definition_bits: lib_bits_before,
        total_two_part_mdl_bits: lib_bits_before,
        flat_bits: 0,
        bits_saved: 0,
        two_part_bits_saved: 0,
        compressed_strictly: false,
        two_part_compressed_strictly: false,
        meta_candidates_checked: checked,
        object_search_expansions: expansions,
        promoted_skill_index: None,
    }
}

/// Convenience wrapper with default `candidate_budget = 4096` and oracle-free `certified_optimal_cost = None`.
pub fn synthesize_composed_specialist(
    world: &ProceduralBlockWorld,
    library: &mut SkillLibrary,
    max_dl_bits: u64,
    max_repeat: u64,
    max_plan_len: usize,
    max_object_expansions: usize,
) -> SynthesisOutcome {
    synthesize_composed_specialist_bounded(
        world,
        library,
        max_dl_bits,
        max_repeat,
        4096,
        max_plan_len,
        max_object_expansions,
        None,
    )
}

/// Telemetry record per stage of `run_curriculum_scaling_benchmark`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CurriculumStageReport {
    pub stage: usize,
    pub repeat_count: u32,
    pub horizon: u32,
    pub solved: bool,
    pub total_cost: u64,
    pub object_search_expansions: usize,
    pub meta_candidates_checked: usize,
    pub flat_bits: u128,
    pub call_site_bits: u64,
    pub compressed_bits: u64,
    pub library_definition_bits: u128,
    pub total_two_part_mdl_bits: u128,
    pub bits_saved: i128,
    pub two_part_bits_saved: i128,
    pub two_part_compressed_strictly: bool,
    pub promoted_skill_count: usize,
}

/// Run the full multi-stage curriculum scaling benchmark across `repeat_counts` (oracle-free).
pub fn run_curriculum_scaling_benchmark(
    block_depth: u32,
    repeat_counts: &[u32],
    with_traps: bool,
    max_dl_bits: u64,
    max_repeat: u64,
) -> Vec<CurriculumStageReport> {
    let mut library = SkillLibrary::new();
    let mut reports = Vec::with_capacity(repeat_counts.len());

    for (idx, &rep) in repeat_counts.iter().enumerate() {
        let world = ProceduralBlockWorld::new(block_depth, rep, with_traps);
        let max_plan_len = (block_depth as usize) * (rep as usize) + 16;
        let outcome = synthesize_composed_specialist(
            &world,
            &mut library,
            max_dl_bits,
            max_repeat,
            max_plan_len,
            1024,
        );
        reports.push(CurriculumStageReport {
            stage: idx + 1,
            repeat_count: rep,
            horizon: block_depth * rep,
            solved: outcome.solved,
            total_cost: outcome.total_cost,
            object_search_expansions: outcome.object_search_expansions,
            meta_candidates_checked: outcome.meta_candidates_checked,
            flat_bits: outcome.flat_bits,
            call_site_bits: outcome.call_site_bits,
            compressed_bits: outcome.compressed_bits,
            library_definition_bits: outcome.library_definition_bits,
            total_two_part_mdl_bits: outcome.total_two_part_mdl_bits,
            bits_saved: outcome.bits_saved,
            two_part_bits_saved: outcome.two_part_bits_saved,
            two_part_compressed_strictly: outcome.two_part_compressed_strictly,
            promoted_skill_count: library.len(),
        });
    }
    reports
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::shaders::{validate_wgsl_module, SPECIALIST_EVAL_MDL_WGSL};

    #[test]
    fn test_elias_gamma_two_part_mdl_and_specialist_bits_match_theorem_26() {
        let expected_gamma: [(u64, u64); 11] = [
            (0, 1),
            (1, 3),
            (2, 3),
            (3, 5),
            (4, 5),
            (7, 7),
            (8, 7),
            (15, 9),
            (16, 9),
            (31, 11),
            (32, 11),
        ];
        for (n, bits) in expected_gamma {
            assert_eq!(elias_gamma_bits(n), bits, "elias_gamma_bits({n})");
        }

        // Verify max_feasible_elias_gamma_arg exactness
        assert_eq!(max_feasible_elias_gamma_arg(0, 100), 0);
        assert_eq!(max_feasible_elias_gamma_arg(1, 100), 0);
        assert_eq!(max_feasible_elias_gamma_arg(3, 100), 2);
        assert_eq!(max_feasible_elias_gamma_arg(5, 100), 6);
        assert_eq!(max_feasible_elias_gamma_arg(7, 100), 14);
        assert_eq!(max_feasible_elias_gamma_arg(9, 100), 30);

        assert_eq!(specialist_bits(&SpecialistAst::atom(0), 2), 4);
        assert_eq!(specialist_bits(&SpecialistAst::call(0), 2), 3);
        assert_eq!(specialist_bits(&SpecialistAst::call(1), 2), 5);
        assert_eq!(specialist_bits(&SpecialistAst::call(2), 2), 5);
        assert_eq!(
            specialist_bits(&SpecialistAst::repeat(16, SpecialistAst::call(0)), 2),
            14
        );
        assert_eq!(
            specialist_bits(
                &SpecialistAst::seq(SpecialistAst::call(0), SpecialistAst::call(1)),
                2
            ),
            10
        );

        let flat_ast = build_flat_sequence_ast(&[0, 1, 2, 0, 1, 2]).unwrap();
        assert_eq!(flat_sequence_bits(6, 2), 24);
        assert_eq!(specialist_bits(&flat_ast, 2), 34);
        assert_eq!(library_entry_bits(3, 2), 17); // eliasGamma(3)=5 + 3*4=12
    }

    #[test]
    fn test_wgsl_emulator_bit_exact_parity_oob_overflow_and_2d_dispatch() {
        assert_eq!(std::mem::size_of::<SpecialistEvalParamsGpu>(), 32);
        assert_eq!(std::mem::size_of::<CandidateMetaGpu>(), 16);
        assert_eq!(std::mem::size_of::<CandidateEvalOutGpu>(), 16);

        // World: d = 3, k = 2 (horizon 6), plus a suboptimal cost-10 detour edge at state 0 -> 1 via action 4
        let mut world = ProceduralBlockWorld::new(3, 2, true);
        let old_actions = world.num_actions as usize;
        let new_actions = old_actions + 1;
        let mut next_tbl = vec![INF_U32; (world.num_states as usize) * new_actions];
        let mut cost_tbl = vec![INF_U32; (world.num_states as usize) * new_actions];
        for s in 0..(world.num_states as usize) {
            for a in 0..old_actions {
                next_tbl[s * new_actions + a] = world.next_state_table[s * old_actions + a];
                cost_tbl[s * new_actions + a] = world.step_cost_table[s * old_actions + a];
            }
        }
        next_tbl[old_actions] = 1;
        cost_tbl[old_actions] = 10;
        world.num_actions = new_actions as u32;
        world.next_state_table = next_tbl;
        world.step_cost_table = cost_tbl;

        // Pack 11 candidates covering valid + all CRITICAL-1 fail-closed edge cases:
        // 0: valid optimal [0,1,2,0,1,2], dl=8
        // 1: over-budget dl=40 (> max_dl_bits=32)
        // 2: valid suboptimal detour [4,1,2,0,1,2], dl=8, cost=15
        // 3: trap-violating [3,0,1,2,0,1]
        // 4: out-of-bounds action [99,1,2]
        // 5: disabled flag
        // 6: incomplete non-goal [0,1,2]
        // 7: dl_bits == 0
        // 8: action_len > max_exec_steps (len=40 > 32)
        // 9: OOB action_offset (offset > candidate_actions.len())
        // 10: wrapping u32::MAX action_offset with action_len = 2
        let plans: [Vec<u32>; 7] = [
            vec![0, 1, 2, 0, 1, 2],
            vec![0, 1, 2, 0, 1, 2],
            vec![4, 1, 2, 0, 1, 2],
            vec![3, 0, 1, 2, 0, 1],
            vec![99, 1, 2],
            vec![0, 1, 2, 0, 1, 2],
            vec![0, 1, 2],
        ];
        let dls: [u32; 7] = [8, 40, 8, 8, 8, 8, 5];
        let flags: [u32; 7] = [0, 0, 0, 0, 0, CAND_DISABLED_BIT, 0];

        let mut packed_actions = Vec::new();
        let mut metas = Vec::new();
        for i in 0..7 {
            let offset = packed_actions.len() as u32;
            packed_actions.extend_from_slice(&plans[i]);
            metas.push(CandidateMetaGpu {
                action_offset: offset,
                action_len: plans[i].len() as u32,
                dl_bits: dls[i],
                flags: flags[i],
            });
        }
        // 7: dl_bits == 0
        metas.push(CandidateMetaGpu {
            action_offset: 0,
            action_len: 6,
            dl_bits: 0,
            flags: 0,
        });
        // 8: action_len > max_exec_steps
        let long_off = packed_actions.len() as u32;
        packed_actions.extend(std::iter::repeat(0u32).take(40));
        metas.push(CandidateMetaGpu {
            action_offset: long_off,
            action_len: 40,
            dl_bits: 8,
            flags: 0,
        });
        // 9: OOB action_offset
        metas.push(CandidateMetaGpu {
            action_offset: (packed_actions.len() as u32) + 50,
            action_len: 3,
            dl_bits: 8,
            flags: 0,
        });
        // 10: wrapping u32::MAX action_offset + action_len = 2
        metas.push(CandidateMetaGpu {
            action_offset: u32::MAX,
            action_len: 2,
            dl_bits: 8,
            flags: 0,
        });

        let (_, _, grid_width) = compute_dispatch_2d(metas.len() as u64);
        let params = SpecialistEvalParamsGpu {
            num_candidates: metas.len() as u32,
            num_states: world.num_states,
            num_actions: world.num_actions,
            initial_state: world.initial_state,
            max_dl_bits: 32,
            mdl_weight: 100,
            grid_width,
            max_exec_steps: 32,
        };

        let gpu_out = emulate_specialist_eval_mdl_wgsl(
            params,
            &metas,
            &packed_actions,
            &world.next_state_table,
            &world.step_cost_table,
            &world.state_flags,
        );

        for i in 0..7 {
            let direct = if flags[i] != 0 || dls[i] > params.max_dl_bits {
                None
            } else {
                world.verify_plan(&plans[i])
            };
            match direct {
                Some((_, cost)) => {
                    assert_eq!(gpu_out[i].status_valid, 1, "cand {i} valid");
                    assert_eq!(gpu_out[i].total_exec_cost, cost as u32);
                    assert_eq!(gpu_out[i].steps_executed, plans[i].len() as u32);
                    assert_eq!(gpu_out[i].levin_mdl_score, dls[i] * 100 + (cost as u32));
                }
                None => {
                    assert_eq!(gpu_out[i].status_valid, 0, "cand {i} must fail closed");
                    assert_eq!(gpu_out[i].total_exec_cost, INF_U32);
                    assert_eq!(gpu_out[i].levin_mdl_score, INF_U32);
                }
            }
        }
        // Cases 7..10 MUST all fail closed with steps_executed == 0 and zero panic
        for idx in 7..=10 {
            assert_eq!(gpu_out[idx].status_valid, 0, "guard case {idx} must fail closed");
            assert_eq!(gpu_out[idx].total_exec_cost, INF_U32);
            assert_eq!(gpu_out[idx].levin_mdl_score, INF_U32);
            assert_eq!(gpu_out[idx].steps_executed, 0);
        }

        // Truncated next_state_table & truncated state_flags fail closed without panicking
        let trunc_out = emulate_specialist_eval_mdl_wgsl(
            params,
            &metas,
            &packed_actions,
            &world.next_state_table[..2],
            &world.step_cost_table[..2],
            &world.state_flags[..1],
        );
        assert_eq!(trunc_out[0].status_valid, 0);
        assert_eq!(trunc_out[0].levin_mdl_score, INF_U32);

        // Non-viable initial_state fails closed
        let mut dead_flags = world.state_flags.clone();
        dead_flags[0] = 0;
        let dead_out = emulate_specialist_eval_mdl_wgsl(
            params,
            &metas,
            &packed_actions,
            &world.next_state_table,
            &world.step_cost_table,
            &dead_flags,
        );
        assert_eq!(dead_out[0].status_valid, 0);
        assert_eq!(dead_out[0].steps_executed, 0);

        // total_cost overflow to INF_U32 fails closed inside step loop
        let mut huge_costs = world.step_cost_table.clone();
        huge_costs[0] = INF_U32 - 2;
        huge_costs[(world.num_actions as usize) + 1] = 5;
        let cost_ovf_out = emulate_specialist_eval_mdl_wgsl(
            params,
            &metas,
            &packed_actions,
            &world.next_state_table,
            &huge_costs,
            &world.state_flags,
        );
        assert_eq!(cost_ovf_out[0].status_valid, 0);
        assert_eq!(cost_ovf_out[0].total_exec_cost, INF_U32);

        // mdl_weight * dl_bits overflow fails closed
        let ovf_params = SpecialistEvalParamsGpu {
            mdl_weight: INF_U32 - 1,
            ..params
        };
        let ovf_out = emulate_specialist_eval_mdl_wgsl(
            ovf_params,
            &metas,
            &packed_actions,
            &world.next_state_table,
            &world.step_cost_table,
            &world.state_flags,
        );
        assert_eq!(ovf_out[0].status_valid, 0);
        assert_eq!(ovf_out[0].levin_mdl_score, INF_U32);

        // Genuine 2D dispatch where dy > 1 (4 rows x 64 threads = 256 candidates, grid_width = 64)
        let mut actions_2d = Vec::new();
        let mut metas_2d = Vec::with_capacity(200);
        for cid in 0..200u32 {
            let off = actions_2d.len() as u32;
            let good = cid == 135 || cid == 199; // both in gid.y >= 2!
            if good {
                actions_2d.extend_from_slice(&[0, 1, 2, 0, 1, 2]);
            } else {
                actions_2d.extend_from_slice(&[1, 2, 0]);
            }
            metas_2d.push(CandidateMetaGpu {
                action_offset: off,
                action_len: (actions_2d.len() as u32) - off,
                dl_bits: 8,
                flags: 0,
            });
        }
        let params_2d = SpecialistEvalParamsGpu {
            num_candidates: 200,
            num_states: world.num_states,
            num_actions: world.num_actions,
            initial_state: 0,
            max_dl_bits: 32,
            mdl_weight: 100,
            grid_width: 64,
            max_exec_steps: 32,
        };
        let out_2d = emulate_specialist_eval_mdl_wgsl_with_grid(
            params_2d,
            1, // dispatch_x = 1 -> 64 threads per row
            4, // dispatch_y = 4 -> gid.y = 0, 1, 2, 3!
            &metas_2d,
            &actions_2d,
            &world.next_state_table,
            &world.step_cost_table,
            &world.state_flags,
        );
        assert_eq!(out_2d.len(), 200);
        assert_eq!(out_2d[135].status_valid, 1);
        assert_eq!(out_2d[199].status_valid, 1);
        assert_eq!(out_2d[0].status_valid, 0);
        let valid_2d_count = out_2d.iter().filter(|r| r.status_valid == 1).count();
        assert_eq!(valid_2d_count, 2);
    }

    #[test]
    fn test_solve_object_level_exact_weighted_dijkstra_beats_fewer_hop_detour() {
        // 3-state graph:
        //   0 -> 2 directly via action 0 at cost 10 (1 hop)
        //   0 -> 1 via action 1 at cost 1, then 1 -> 2 via action 0 at cost 1 (2 hops, total cost 2)
        // Exact Dijkstra MUST pick 0 -> 1 -> 2 (cost 2), NOT 0 -> 2 (cost 10)!
        let world = ProceduralBlockWorld {
            num_states: 3,
            num_actions: 2,
            initial_state: 0,
            action_bits: 1,
            expected_optimal_cost: 2,
            next_state_table: vec![
                2, 1, // state 0: act 0 -> 2, act 1 -> 1
                2, INF_U32, // state 1: act 0 -> 2
                INF_U32, INF_U32, // state 2 (goal)
            ],
            step_cost_table: vec![
                10, 1, // state 0: act 0 costs 10, act 1 costs 1
                1, INF_U32, // state 1: act 0 costs 1
                INF_U32, INF_U32,
            ],
            state_flags: vec![
                STATE_VIABLE_BIT,
                STATE_VIABLE_BIT,
                STATE_VIABLE_BIT | STATE_GOAL_BIT,
            ],
        };

        let (res, _exp) = world.solve_object_level(32);
        let (plan, cost) = res.expect("Dijkstra must solve weighted graph");
        assert_eq!(cost, 2, "Dijkstra must find cost-2 path over 1-hop cost-10 detour");
        assert_eq!(plan, vec![1, 0]);
        assert_eq!(world.verify_plan(&plan), Some((2, 2)));
    }

    #[test]
    fn test_unbounded_curriculum_scaling_strict_two_part_mdl_and_zero_object_expansions() {
        let schedule = [1u32, 2, 4, 8, 16, 32];
        let reports = run_curriculum_scaling_benchmark(3, &schedule, true, 32, 32);
        assert_eq!(reports.len(), 6);

        // Stage 1 (k=1): investment stage (library_def=19 = 1+1+17, call_site=3, two_part=22 > flat=12)
        assert!(reports[0].solved);
        assert!(reports[0].object_search_expansions > 0);
        assert_eq!(reports[0].library_definition_bits, 19);
        assert_eq!(reports[0].total_two_part_mdl_bits, 22);
        assert!(!reports[0].two_part_compressed_strictly);

        for r in &reports[1..] {
            assert!(r.solved, "stage {} must solve", r.stage);
            assert_eq!(r.total_cost, (3 * r.repeat_count) as u64);
            assert_eq!(r.promoted_skill_count, 1);
            assert_eq!(
                r.object_search_expansions, 0,
                "repeat_count={} must require 0 object-level graph search expansions",
                r.repeat_count
            );
            assert!(
                (r.call_site_bits as u128) < r.flat_bits,
                "repeat_count={} must strictly compress call-site bits",
                r.repeat_count
            );
            if r.repeat_count >= 4 {
                assert!(
                    r.two_part_compressed_strictly,
                    "repeat_count={} must strictly compress two-part unconditional MDL ({} < {})",
                    r.repeat_count,
                    r.total_two_part_mdl_bits,
                    r.flat_bits
                );
                assert!(r.two_part_bits_saved > 0);
            }
        }
        // At k = 32 (horizon = 96): call_site = 16b, lib = 19b, two_part = 35b vs flat = 384b (+349b net)
        let last = reports.last().unwrap();
        assert_eq!(last.horizon, 96);
        assert_eq!(last.call_site_bits, 16);
        assert_eq!(last.total_two_part_mdl_bits, 35);
        assert_eq!(last.flat_bits, 384);
        assert_eq!(last.two_part_bits_saved, 349);
    }

    #[test]
    fn test_two_skill_autonomous_composition_and_negative_controls() {
        let mut library = SkillLibrary::new();

        let w_a = ProceduralBlockWorld::new_two_skill(3, 2, 1, 0);
        let res_a = synthesize_composed_specialist(&w_a, &mut library, 32, 8, 64, 512);
        assert!(res_a.solved && res_a.promoted_skill_index == Some(0));

        let w_b = ProceduralBlockWorld::new_two_skill(3, 2, 0, 1);
        let res_b = synthesize_composed_specialist(&w_b, &mut library, 32, 8, 64, 512);
        assert!(res_b.solved && res_b.promoted_skill_index == Some(1));

        let w_comp = ProceduralBlockWorld::new_two_skill(3, 2, 3, 2);
        let res_comp = synthesize_composed_specialist(&w_comp, &mut library, 32, 8, 64, 512);
        assert!(res_comp.solved);
        assert_eq!(res_comp.object_search_expansions, 0);
        assert_eq!(res_comp.total_cost, 13);
        assert_eq!(res_comp.call_site_bits, 22);
        assert_eq!(res_comp.library_definition_bits, 36);
        assert_eq!(res_comp.total_two_part_mdl_bits, 58);
        assert_eq!(res_comp.flat_bits, 65);
        assert!(res_comp.two_part_compressed_strictly);
        assert_eq!(
            res_comp.ast,
            Some(SpecialistAst::seq(
                SpecialistAst::repeat(3, SpecialistAst::call(0)),
                SpecialistAst::repeat(2, SpecialistAst::call(1)),
            ))
        );
        assert!(w_comp.verify_plan(&res_comp.plan).is_some());

        // Negative control 1: out-of-bounds Call(99) fails closed
        assert!(evaluate_specialist(library.skills(), &SpecialistAst::call(99), 64).is_none());

        // Negative control 2: empty skill & bloated 1-step wrapper rejected, and empty repeat body doesn't spin
        assert!(!library.passes_mdl_gate(&[], 3, 1));
        assert!(!library.passes_mdl_gate(&[0], 3, 1));
        assert!(!library.passes_mdl_gate(&[0], 3, 2));
        assert!(library.try_promote(&[], 3, 1).is_none());
        assert!(library.try_promote(&[0], 3, 1).is_none());
        let empty_lib = vec![Vec::<u32>::new()];
        let empty_rep = evaluate_specialist(
            &empty_lib,
            &SpecialistAst::repeat(1_000_000_000, SpecialistAst::call(0)),
            64,
        );
        assert_eq!(empty_rep, Some(Vec::new()));

        // Negative control 3: NON-TRIVIAL two-part Elias-gamma Kraft-McMillan rejection:
        // d=2, k=2, action_bits=2: flat=16b, framed_entry=2+(3+8)=13b, call=2+3+3=8b -> 21b >= 16b => REJECTED!
        // Contrast d=2, k=3, action_bits=2: flat=24b, framed_entry=2+(3+8)=13b, call=2+5+3=10b -> 23b < 24b => ACCEPTED!
        let fresh_lib = SkillLibrary::new();
        assert!(!fresh_lib.passes_mdl_gate(&[0, 1], 2, 2));
        assert!(fresh_lib.passes_mdl_gate(&[0, 1], 2, 3));
        assert!(fresh_lib.passes_mdl_gate(&[0, 1, 2], 2, 3));

        // Negative control 4: shifted world invalidates old specialist and re-synthesizes cleanly
        let w_orig = ProceduralBlockWorld::new(3, 4, true);
        let mut shift_lib = SkillLibrary::new();
        let _ = synthesize_composed_specialist(
            &ProceduralBlockWorld::new(3, 1, true),
            &mut shift_lib,
            32,
            16,
            64,
            512,
        );
        let orig_res = synthesize_composed_specialist(&w_orig, &mut shift_lib, 32, 16, 64, 512);
        assert!(orig_res.solved && orig_res.object_search_expansions == 0);

        let w_shifted = ProceduralBlockWorld::new_shifted(3, 4, 1, true);
        assert!(w_shifted.verify_plan(&orig_res.plan).is_none());
        let shifted_res =
            synthesize_composed_specialist(&w_shifted, &mut shift_lib, 32, 16, 64, 512);
        assert!(shifted_res.solved);
        assert_eq!(shifted_res.promoted_skill_index, Some(1));
        assert_eq!(
            shifted_res.ast,
            Some(SpecialistAst::repeat(4, SpecialistAst::call(1)))
        );
        let w_shifted_8 = ProceduralBlockWorld::new_shifted(3, 8, 1, true);
        let shifted_8_res =
            synthesize_composed_specialist(&w_shifted_8, &mut shift_lib, 32, 16, 64, 512);
        assert!(shifted_8_res.solved && shifted_8_res.object_search_expansions == 0);
        assert_eq!(
            shifted_8_res.ast,
            Some(SpecialistAst::repeat(8, SpecialistAst::call(1)))
        );
    }

    #[test]
    fn test_parallel_batch_1024_candidates_2d_dispatch_and_shader_audit() {
        let audit = validate_wgsl_module("SPECIALIST_EVAL_MDL_WGSL", SPECIALIST_EVAL_MDL_WGSL)
            .expect("SPECIALIST_EVAL_MDL_WGSL must pass full WGSL 1.0 audit");
        assert_eq!(audit.entry_points, vec!["main".to_string()]);
        assert_eq!(audit.uniform_struct_bytes.get("SpecialistEvalParams"), Some(&32));
        assert_eq!(audit.binding_count, 7);

        let world = ProceduralBlockWorld::new(3, 4, true);
        let num_cands = 1024usize;
        let mut packed_actions = Vec::with_capacity(num_cands * 12);
        let mut metas = Vec::with_capacity(num_cands);

        for cid in 0..num_cands {
            let offset = packed_actions.len() as u32;
            let is_valid_pattern = cid % 64 == 17;
            if is_valid_pattern {
                for _ in 0..4 {
                    packed_actions.extend_from_slice(&[0, 1, 2]);
                }
            } else {
                let bad_first = ((cid % 3) as u32) + 1;
                packed_actions.extend_from_slice(&[bad_first, 1, 2, 0, 1, 2]);
            }
            let action_len = (packed_actions.len() as u32) - offset;
            metas.push(CandidateMetaGpu {
                action_offset: offset,
                action_len,
                dl_bits: if is_valid_pattern { 10 + (cid / 64) as u32 } else { 14 },
                flags: 0,
            });
        }

        let (dx, dy, grid_width) = compute_dispatch_2d(num_cands as u64);
        assert_eq!(dx, 16);
        assert_eq!(dy, 1);
        assert_eq!(grid_width, 1024);

        let params = SpecialistEvalParamsGpu {
            num_candidates: num_cands as u32,
            num_states: world.num_states,
            num_actions: world.num_actions,
            initial_state: world.initial_state,
            max_dl_bits: 32,
            mdl_weight: 100,
            grid_width,
            max_exec_steps: 32,
        };

        let results = emulate_specialist_eval_mdl_wgsl(
            params,
            &metas,
            &packed_actions,
            &world.next_state_table,
            &world.step_cost_table,
            &world.state_flags,
        );
        assert_eq!(results.len(), num_cands);

        let valid_indices: Vec<usize> = results
            .iter()
            .enumerate()
            .filter_map(|(i, r)| if r.status_valid == 1 { Some(i) } else { None })
            .collect();
        assert_eq!(valid_indices.len(), 16);
        assert_eq!(valid_indices[0], 17);
        assert_eq!(results[17].total_exec_cost, 12);
        assert_eq!(results[17].steps_executed, 12);
        assert_eq!(results[17].levin_mdl_score, 10 * 100 + 12);
        assert!(results[17].levin_mdl_score < results[81].levin_mdl_score);
    }
}
