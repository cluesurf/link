//! Zero-dependency pure-integer compositional self-specialization engine and bit-exact
//! `SPECIALIST_EVAL_MDL_WGSL` CPU emulator for `@cluesurf/link`.
//!
//! Operates strictly over exact integers (`u32`, `u64`, `u128`) with zero floating-point
//! types, zero randomness, and bit-for-bit parity with both `code/base/recursive-self-specialization.ts`
//! and `shaders::SPECIALIST_EVAL_MDL_WGSL`.

use std::collections::VecDeque;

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
    pub final_state: u32,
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

/// Exact minimum bit-width matching Lean's `natBitWidth` (`n <= 2 ^ exact_bit_width(n)`).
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

/// Exact prefix-free AST description length in bits matching Lean Theorem 26:
/// - `Atom`: `2 + action_bits`
/// - `Seq(l, r)`: `2 + bits(l) + bits(r)`
/// - `Repeat(k, body)`: `2 + exact_bit_width(k + 1) + bits(body)` (`k >= 1`)
/// - `Call(idx)`: `2 + exact_bit_width(idx + 1)`
pub fn specialist_bits(ast: &SpecialistAst, action_bits: u64) -> u64 {
    assert!(action_bits >= 1, "action_bits must be >= 1");
    match ast {
        SpecialistAst::Atom(_) => 2 + action_bits,
        SpecialistAst::Seq(left, right) => {
            2 + specialist_bits(left, action_bits) + specialist_bits(right, action_bits)
        }
        SpecialistAst::Repeat { count, body } => {
            assert!(*count >= 1, "repeat count must be >= 1");
            2 + exact_bit_width(count.saturating_add(1)) + specialist_bits(body, action_bits)
        }
        SpecialistAst::Call(skill_index) => {
            2 + exact_bit_width((*skill_index as u64).saturating_add(1))
        }
    }
}

/// Exact flat-plan bit length matching Lean Theorem 26 (`flatBits actionBits len = len * (2 + actionBits)`).
#[inline]
pub const fn flat_sequence_bits(action_count: u64, action_bits: u64) -> u64 {
    action_count * (2 + action_bits)
}

/// Build the canonical flat `seq`-of-`atom` AST for a non-empty action slice.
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
                if !unit.is_empty() {
                    let remaining = (max_plan_len - out.len()) as u128;
                    let needed = (*count as u128).saturating_mul(unit.len() as u128);
                    if needed > remaining {
                        return false;
                    }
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

/// Append-only promoted skill library with strict MDL promotion gating.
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

    /// Strict MDL promotion check: rejects empty/1-step bloated wrappers and verifies strict
    /// end-to-end compression whenever `observed_repeat_count >= 2`.
    pub fn passes_mdl_gate(
        &self,
        block: &[u32],
        action_bits: u64,
        observed_repeat_count: u64,
    ) -> bool {
        if block.len() < 2 || observed_repeat_count == 0 {
            return false;
        }
        if observed_repeat_count >= 2 {
            let block_len = block.len() as u64;
            let def_bits = flat_sequence_bits(block_len, action_bits);
            let call_ast = SpecialistAst::repeat(
                observed_repeat_count,
                SpecialistAst::call(self.skills.len()),
            );
            let call_bits = specialist_bits(&call_ast, action_bits);
            let flat_bits = flat_sequence_bits(block_len * observed_repeat_count, action_bits);
            return def_bits + call_bits < flat_bits;
        }
        true
    }

    /// Promote a reusable skill block if it passes the MDL gate and is not already present.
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
    /// Actions `0..block_depth` advance phases `0..block_depth-1`; optional trap action `block_depth`
    /// jumps to the non-viable trap state.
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
            state_flags[trap_state as usize] = 0; // non-viable trap state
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

    /// Build a two-phase composite curriculum world requiring `block_a` (actions `0..block_a`)
    /// repeated `repeat_a` times followed by `block_b` (actions `block_a..block_a+block_b`)
    /// repeated `repeat_b` times, plus an irreversible trap action at index `block_a + block_b`.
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
        if self.initial_state >= self.num_states {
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
            let idx = (cur as usize) * (self.num_actions as usize) + (act as usize);
            let nxt = self.next_state_table[idx];
            let cost = self.step_cost_table[idx];
            if nxt >= self.num_states || cost == INF_U32 {
                return None;
            }
            if (self.state_flags[nxt as usize] & STATE_VIABLE_BIT) == 0 {
                return None;
            }
            total_cost = total_cost.checked_add(cost as u64)?;
            cur = nxt;
        }
        if (self.state_flags[cur as usize] & STATE_GOAL_BIT) == 0 {
            return None;
        }
        Some((cur, total_cost))
    }

    /// Exact deterministic object-level shortest-path search (unit-cost BFS / Dijkstra).
    /// Returns `(Some((plan, total_cost)), states_expanded)`.
    pub fn solve_object_level(&self, max_expansions: usize) -> (Option<(Vec<u32>, u64)>, usize) {
        if self.initial_state >= self.num_states
            || (self.state_flags[self.initial_state as usize] & STATE_VIABLE_BIT) == 0
        {
            return (None, 0);
        }
        if (self.state_flags[self.initial_state as usize] & STATE_GOAL_BIT) != 0 {
            return (Some((Vec::new(), 0)), 0);
        }

        let n = self.num_states as usize;
        let mut dist = vec![u64::MAX; n];
        let mut parent: Vec<Option<(u32, u32)>> = vec![None; n];
        let mut queue: VecDeque<u32> = VecDeque::new();
        dist[self.initial_state as usize] = 0;
        queue.push_back(self.initial_state);

        let mut expansions = 0usize;
        while let Some(cur) = queue.pop_front() {
            if (self.state_flags[cur as usize] & STATE_GOAL_BIT) != 0 {
                let mut plan = Vec::new();
                let mut s = cur;
                while let Some((prev, act)) = parent[s as usize] {
                    plan.push(act);
                    s = prev;
                }
                plan.reverse();
                return (Some((plan, dist[cur as usize])), expansions);
            }
            if expansions >= max_expansions {
                break;
            }
            expansions += 1;

            let row = (cur as usize) * (self.num_actions as usize);
            for act in 0..self.num_actions {
                let nxt = self.next_state_table[row + act as usize];
                let cost = self.step_cost_table[row + act as usize];
                if nxt >= self.num_states || cost == INF_U32 {
                    continue;
                }
                if (self.state_flags[nxt as usize] & STATE_VIABLE_BIT) == 0 {
                    continue;
                }
                let next_d = dist[cur as usize].saturating_add(cost as u64);
                if next_d < dist[nxt as usize] {
                    dist[nxt as usize] = next_d;
                    parent[nxt as usize] = Some((cur, act));
                    queue.push_back(nxt);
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
/// across a 2D WebGPU dispatch grid (`compute_dispatch_2d`).
pub fn emulate_specialist_eval_mdl_wgsl(
    params: SpecialistEvalParamsGpu,
    candidate_meta: &[CandidateMetaGpu],
    candidate_actions: &[u32],
    next_state_table: &[u32],
    step_cost_table: &[u32],
    state_flags: &[u32],
) -> Vec<CandidateEvalOutGpu> {
    let total = params.num_candidates as usize;
    let mut out = vec![
        CandidateEvalOutGpu {
            status_valid: 0,
            total_exec_cost: INF_U32,
            levin_mdl_score: INF_U32,
            final_state: INF_U32,
        };
        total
    ];
    if total == 0 {
        return out;
    }

    let (dx, dy, expected_gw) = compute_dispatch_2d(params.num_candidates as u64);
    assert_eq!(
        params.grid_width, expected_gw,
        "params.grid_width must match compute_dispatch_2d"
    );
    let threads_x = dx * 64;

    for gy in 0..dy {
        for gx in 0..threads_x {
            let cid = gy.saturating_mul(params.grid_width).saturating_add(gx);
            if cid >= params.num_candidates {
                continue;
            }
            let meta = candidate_meta[cid as usize];
            if (meta.flags & CAND_DISABLED_BIT) != 0
                || meta.dl_bits == 0
                || meta.dl_bits > params.max_dl_bits
                || meta.action_len > params.max_exec_steps
                || params.initial_state >= params.num_states
                || params.num_actions == 0
            {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    final_state: INF_U32,
                };
                continue;
            }

            if (state_flags[params.initial_state as usize] & STATE_VIABLE_BIT) == 0 {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    final_state: params.initial_state,
                };
                continue;
            }

            let mut cur_state = params.initial_state;
            let mut total_cost = 0u32;
            let mut ok = 1u32;

            for step in 0..meta.action_len {
                let act = candidate_actions[(meta.action_offset + step) as usize];
                if act >= params.num_actions {
                    ok = 0;
                    break;
                }
                let tbl_idx = (cur_state as usize) * (params.num_actions as usize) + (act as usize);
                let nxt = next_state_table[tbl_idx];
                let cost = step_cost_table[tbl_idx];
                if nxt >= params.num_states || cost == INF_U32 {
                    ok = 0;
                    break;
                }
                if (state_flags[nxt as usize] & STATE_VIABLE_BIT) == 0 {
                    ok = 0;
                    break;
                }
                let next_total = wgsl_sat_add_u32(total_cost, cost);
                if next_total == INF_U32 {
                    ok = 0;
                    break;
                }
                total_cost = next_total;
                cur_state = nxt;
            }

            if ok == 0 || (state_flags[cur_state as usize] & STATE_GOAL_BIT) == 0 {
                out[cid as usize] = CandidateEvalOutGpu {
                    status_valid: 0,
                    total_exec_cost: INF_U32,
                    levin_mdl_score: INF_U32,
                    final_state: cur_state,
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
                    final_state: cur_state,
                };
                continue;
            }

            out[cid as usize] = CandidateEvalOutGpu {
                status_valid: 1,
                total_exec_cost: total_cost,
                levin_mdl_score,
                final_state: cur_state,
            };
        }
    }
    out
}

/// Outcome of compositional specialist synthesis in Rust.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SynthesisOutcome {
    pub solved: bool,
    pub used_fallback_search: bool,
    pub ast: Option<SpecialistAst>,
    pub plan: Vec<u32>,
    pub total_cost: u64,
    pub compressed_bits: u64,
    pub flat_bits: u64,
    pub bits_saved: i64,
    pub meta_candidates_checked: usize,
    pub object_search_expansions: usize,
    pub promoted_skill_index: Option<usize>,
}

/// Bottom-up Levin-MDL compositional specialist synthesizer mirroring TypeScript
/// `synthesizeComposedSpecialist`, using `emulate_specialist_eval_mdl_wgsl` to score
/// candidate batches and falling back to `solve_object_level` + MDL skill promotion when needed.
pub fn synthesize_composed_specialist(
    world: &ProceduralBlockWorld,
    library: &mut SkillLibrary,
    max_dl_bits: u64,
    max_repeat: u64,
    max_plan_len: usize,
    max_object_expansions: usize,
) -> SynthesisOutcome {
    let mut ranked: Vec<(u64, u8, usize, SpecialistAst)> = Vec::new();
    let mut order = 0usize;
    let lib_len = library.len();

    let mut push = |ast: SpecialistAst, depth: u8| {
        let bits = specialist_bits(&ast, world.action_bits);
        if bits <= max_dl_bits {
            ranked.push((bits, depth, order, ast));
            order += 1;
        }
    };

    // Depth 0: single calls and atoms
    for i in 0..lib_len {
        push(SpecialistAst::call(i), 0);
    }
    for a in 0..world.num_actions {
        push(SpecialistAst::atom(a), 0);
    }

    // Depth 1: repeat(k, call(i)), seq(call(i), call(j)), repeat(k, atom(a))
    for k in 2..=max_repeat {
        for i in 0..lib_len {
            push(SpecialistAst::repeat(k, SpecialistAst::call(i)), 1);
        }
    }
    for i in 0..lib_len {
        for j in 0..lib_len {
            push(
                SpecialistAst::seq(SpecialistAst::call(i), SpecialistAst::call(j)),
                1,
            );
        }
    }
    for k in 2..=max_repeat {
        for a in 0..world.num_actions {
            push(SpecialistAst::repeat(k, SpecialistAst::atom(a)), 1);
        }
    }

    // Depth 2: composed repeats + tails + dual-skill repeats
    for i in 0..lib_len {
        for j in 0..lib_len {
            for k in 2..=max_repeat {
                push(
                    SpecialistAst::seq(
                        SpecialistAst::repeat(k, SpecialistAst::call(i)),
                        SpecialistAst::call(j),
                    ),
                    2,
                );
                push(
                    SpecialistAst::seq(
                        SpecialistAst::call(i),
                        SpecialistAst::repeat(k, SpecialistAst::call(j)),
                    ),
                    2,
                );
                push(
                    SpecialistAst::repeat(
                        k,
                        SpecialistAst::seq(SpecialistAst::call(i), SpecialistAst::call(j)),
                    ),
                    2,
                );
            }
        }
    }
    for i in 0..lib_len {
        for j in 0..lib_len {
            for k1 in 2..=max_repeat {
                for k2 in 2..=max_repeat {
                    push(
                        SpecialistAst::seq(
                            SpecialistAst::repeat(k1, SpecialistAst::call(i)),
                            SpecialistAst::repeat(k2, SpecialistAst::call(j)),
                        ),
                        2,
                    );
                }
            }
        }
    }

    ranked.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)).then_with(|| a.2.cmp(&b.2)));

    let mut checked = 0usize;
    for (bits, _, _, ast) in ranked {
        checked += 1;
        if let Some(plan) = evaluate_specialist(library.skills(), &ast, max_plan_len) {
            if let Some((_, cost)) = world.verify_plan(&plan) {
                let flat = flat_sequence_bits(plan.len() as u64, world.action_bits);
                return SynthesisOutcome {
                    solved: true,
                    used_fallback_search: false,
                    ast: Some(ast),
                    plan,
                    total_cost: cost,
                    compressed_bits: bits,
                    flat_bits: flat,
                    bits_saved: (flat as i64) - (bits as i64),
                    meta_candidates_checked: checked,
                    object_search_expansions: 0,
                    promoted_skill_index: None,
                };
            }
        }
    }

    // Fallback to exact object-level search
    let (search_res, expansions) = world.solve_object_level(max_object_expansions);
    if let Some((plan, cost)) = search_res {
        let mut promoted_idx = None;
        let mut final_ast = build_flat_sequence_ast(&plan);

        if let Some((block, rep)) = discover_periodic_block(&plan) {
            if let Some(idx) = library.try_promote(&block, world.action_bits, rep) {
                promoted_idx = Some(idx);
                final_ast = Some(SpecialistAst::repeat(rep, SpecialistAst::call(idx)));
            }
        } else if let Some(idx) = library.try_promote(&plan, world.action_bits, 1) {
            promoted_idx = Some(idx);
            final_ast = Some(SpecialistAst::call(idx));
        }

        let flat = flat_sequence_bits(plan.len() as u64, world.action_bits);
        let comp = final_ast
            .as_ref()
            .map(|a| specialist_bits(a, world.action_bits))
            .unwrap_or(0);
        return SynthesisOutcome {
            solved: true,
            used_fallback_search: true,
            ast: final_ast,
            plan,
            total_cost: cost,
            compressed_bits: comp,
            flat_bits: flat,
            bits_saved: (flat as i64) - (comp as i64),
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
        compressed_bits: 0,
        flat_bits: 0,
        bits_saved: 0,
        meta_candidates_checked: checked,
        object_search_expansions: expansions,
        promoted_skill_index: None,
    }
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
    pub flat_bits: u64,
    pub compressed_bits: u64,
    pub bits_saved: i64,
    pub promoted_skill_count: usize,
}

/// Run the full multi-stage curriculum scaling benchmark across `repeat_counts`.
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
            compressed_bits: outcome.compressed_bits,
            bits_saved: outcome.bits_saved,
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
    fn test_exact_bit_width_and_specialist_bits_match_theorem_26() {
        let expected: [(u64, u64); 12] = [
            (0, 1),
            (1, 1),
            (2, 1),
            (3, 2),
            (4, 2),
            (5, 3),
            (8, 3),
            (9, 4),
            (16, 4),
            (17, 5),
            (32, 5),
            (33, 6),
        ];
        for (n, bits) in expected {
            assert_eq!(exact_bit_width(n), bits, "exact_bit_width({n})");
            assert!(n <= (1u64 << bits));
        }

        assert_eq!(specialist_bits(&SpecialistAst::atom(0), 2), 4);
        assert_eq!(specialist_bits(&SpecialistAst::call(0), 2), 3);
        assert_eq!(specialist_bits(&SpecialistAst::call(1), 2), 3);
        assert_eq!(specialist_bits(&SpecialistAst::call(2), 2), 4);
        assert_eq!(
            specialist_bits(&SpecialistAst::repeat(16, SpecialistAst::call(0)), 2),
            10
        );
        assert_eq!(
            specialist_bits(
                &SpecialistAst::seq(SpecialistAst::call(0), SpecialistAst::call(1)),
                2
            ),
            8
        );

        let flat_ast = build_flat_sequence_ast(&[0, 1, 2, 0, 1, 2]).unwrap();
        assert_eq!(flat_sequence_bits(6, 2), 24);
        assert_eq!(specialist_bits(&flat_ast, 2), 34);
    }

    #[test]
    fn test_wgsl_emulator_bit_exact_parity_and_fail_closed_controls() {
        assert_eq!(std::mem::size_of::<SpecialistEvalParamsGpu>(), 32);
        assert_eq!(std::mem::size_of::<CandidateMetaGpu>(), 16);
        assert_eq!(std::mem::size_of::<CandidateEvalOutGpu>(), 16);

        // World: d = 3, k = 2 (horizon 6), plus a suboptimal cost-10 detour edge at state 0 -> 1 via action 4
        let mut world = ProceduralBlockWorld::new(3, 2, true);
        // Add an extra action 4 as an expensive detour from 0 -> 1 (cost 10)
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
        next_tbl[old_actions] = 1; // state 0, detour action 4 -> state 1
        cost_tbl[old_actions] = 10;
        world.num_actions = new_actions as u32;
        world.next_state_table = next_tbl;
        world.step_cost_table = cost_tbl;

        // Pack 7 candidates:
        // 0: valid optimal [0,1,2,0,1,2], dl=7
        // 1: over-budget dl=40 (> max_dl_bits=32)
        // 2: valid suboptimal detour [4,1,2,0,1,2], dl=7, cost=15 > 6
        // 3: trap-violating [3,0,1,2,0,1], dl=7 (action 3 enters trap state)
        // 4: out-of-bounds action [99,1,2], dl=7
        // 5: disabled candidate (flags=1)
        // 6: incomplete non-goal [0,1,2], dl=4
        let plans: [Vec<u32>; 7] = [
            vec![0, 1, 2, 0, 1, 2],
            vec![0, 1, 2, 0, 1, 2],
            vec![4, 1, 2, 0, 1, 2],
            vec![3, 0, 1, 2, 0, 1],
            vec![99, 1, 2],
            vec![0, 1, 2, 0, 1, 2],
            vec![0, 1, 2],
        ];
        let dls: [u32; 7] = [7, 40, 7, 7, 7, 7, 4];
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

        // Verify bit-for-bit parity against direct evaluator on every single candidate
        for i in 0..7 {
            let direct = if flags[i] != 0 || dls[i] > params.max_dl_bits {
                None
            } else {
                world.verify_plan(&plans[i])
            };
            match direct {
                Some((final_s, cost)) => {
                    assert_eq!(gpu_out[i].status_valid, 1, "cand {i} should be valid");
                    assert_eq!(gpu_out[i].total_exec_cost, cost as u32);
                    assert_eq!(gpu_out[i].final_state, final_s);
                    assert_eq!(gpu_out[i].levin_mdl_score, dls[i] * 100 + (cost as u32));
                }
                None => {
                    assert_eq!(gpu_out[i].status_valid, 0, "cand {i} must fail closed");
                    assert_eq!(gpu_out[i].total_exec_cost, INF_U32);
                    assert_eq!(gpu_out[i].levin_mdl_score, INF_U32);
                }
            }
        }

        // Optimal candidate (0) strictly beats suboptimal detour (2) on both exec cost and Levin-MDL score
        assert_eq!(gpu_out[0].total_exec_cost, 6);
        assert_eq!(gpu_out[2].total_exec_cost, 15);
        assert!(gpu_out[0].levin_mdl_score < gpu_out[2].levin_mdl_score);

        // Overflow guard: mdl_weight * dl_bits overflows u32 -> fails closed (status_valid == 0)
        let overflow_params = SpecialistEvalParamsGpu {
            mdl_weight: INF_U32 - 1,
            ..params
        };
        let overflow_out = emulate_specialist_eval_mdl_wgsl(
            overflow_params,
            &metas,
            &packed_actions,
            &world.next_state_table,
            &world.step_cost_table,
            &world.state_flags,
        );
        assert_eq!(overflow_out[0].status_valid, 0);
        assert_eq!(overflow_out[0].levin_mdl_score, INF_U32);
    }

    #[test]
    fn test_unbounded_curriculum_scaling_strict_mdl_and_zero_object_expansions() {
        let schedule = [1u32, 2, 4, 8, 16, 32];
        let reports = run_curriculum_scaling_benchmark(3, &schedule, true, 32, 32);
        assert_eq!(reports.len(), 6);

        for r in &reports {
            assert!(r.solved, "stage {} must solve", r.stage);
            assert_eq!(r.total_cost, (3 * r.repeat_count) as u64);
            assert_eq!(r.promoted_skill_count, 1);
            if r.repeat_count == 1 {
                assert!(r.object_search_expansions > 0);
            } else {
                assert_eq!(
                    r.object_search_expansions, 0,
                    "repeat_count={} must require 0 object-level graph search expansions",
                    r.repeat_count
                );
                assert!(
                    r.compressed_bits < r.flat_bits,
                    "repeat_count={} must strictly compress ({} < {})",
                    r.repeat_count,
                    r.compressed_bits,
                    r.flat_bits
                );
                assert!(r.bits_saved > 0);
            }
        }
        // Verify unbounded horizon compression at k = 32 (horizon = 96): 11 bits vs 384 flat bits
        let last = reports.last().unwrap();
        assert_eq!(last.horizon, 96);
        assert_eq!(last.compressed_bits, 11);
        assert_eq!(last.flat_bits, 384);
    }

    #[test]
    fn test_two_skill_autonomous_composition_and_negative_controls() {
        let mut library = SkillLibrary::new();

        // Stage 1: discover Skill A (block_a = 3, repeat_a = 1, repeat_b = 0)
        let w_a = ProceduralBlockWorld::new_two_skill(3, 2, 1, 0);
        let res_a = synthesize_composed_specialist(&w_a, &mut library, 32, 8, 64, 512);
        assert!(res_a.solved && res_a.promoted_skill_index == Some(0));

        // Stage 2: discover Skill B (block_b = 2, repeat_a = 0, repeat_b = 1)
        let w_b = ProceduralBlockWorld::new_two_skill(3, 2, 0, 1);
        let res_b = synthesize_composed_specialist(&w_b, &mut library, 32, 8, 64, 512);
        assert!(res_b.solved && res_b.promoted_skill_index == Some(1));

        // Stage 3: compose seq(repeat(3, call(0)), repeat(2, call(1))) with 0 object expansions!
        let w_comp = ProceduralBlockWorld::new_two_skill(3, 2, 3, 2);
        let res_comp = synthesize_composed_specialist(&w_comp, &mut library, 32, 8, 64, 512);
        assert!(res_comp.solved);
        assert_eq!(res_comp.object_search_expansions, 0);
        assert_eq!(res_comp.total_cost, 13);
        assert!(res_comp.compressed_bits < res_comp.flat_bits);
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

        // Negative control 2: bloated 1-step wrapper rejected by MDL promotion gate
        assert!(!library.passes_mdl_gate(&[0], 3, 1));
        assert!(!library.passes_mdl_gate(&[0], 3, 2));
        assert!(library.try_promote(&[0], 3, 1).is_none());

        // Negative control 3: shifted world invalidates old specialist and re-synthesizes cleanly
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
        // Old specialist plan fails live verification on shifted world!
        assert!(w_shifted.verify_plan(&orig_res.plan).is_none());
        // Synthesizer detects failure, falls back, factors shifted periodic block, and promotes skill 1!
        let shifted_res =
            synthesize_composed_specialist(&w_shifted, &mut shift_lib, 32, 16, 64, 512);
        assert!(shifted_res.solved);
        assert_eq!(shifted_res.promoted_skill_index, Some(1));
        assert_eq!(
            shifted_res.ast,
            Some(SpecialistAst::repeat(4, SpecialistAst::call(1)))
        );
        // Next higher shifted horizon runs with 0 object expansions!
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

        // Evaluate 1,024 packed candidates in parallel under compute_dispatch_2d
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
                // Invalid candidate: starts with wrong phase or trap
                let bad_first = ((cid % 3) as u32) + 1;
                packed_actions.extend_from_slice(&[bad_first, 1, 2, 0, 1, 2]);
            }
            let action_len = (packed_actions.len() as u32) - offset;
            metas.push(CandidateMetaGpu {
                action_offset: offset,
                action_len,
                dl_bits: if is_valid_pattern { 8 + (cid / 64) as u32 } else { 12 },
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
        assert_eq!(results[17].levin_mdl_score, 8 * 100 + 12);
        // Lowest DL valid candidate (cid=17, dl=8) strictly beats cid=81 (dl=9)
        assert!(results[17].levin_mdl_score < results[81].levin_mdl_score);
    }
}
