# Adaptive Realizability and Practical General Intelligence

This specification closes the six structural and realizability gaps between Link Theory's top-level snapshot ontology ([`00-problem-solution-intelligence.md`](00-problem-solution-intelligence.md)) and an end-to-end implementable adaptive general intelligence engine. All six theorems are mechanized constructively in [`code/proof/Link/AdaptiveRealizability.lean`](../../code/proof/Link/AdaptiveRealizability.lean) (Lean `4.35.0`, zero `sorry`, zero `Classical.choice`, zero custom axioms) and mirrored alongside the unified `AdaptiveGeneralAgent` runtime in [`code/base/adaptive-intelligence.ts`](../../code/base/adaptive-intelligence.ts).

## 1. Six Closed Gaps

Snapshot capability $I_B(\mathrm{Ag}, F)$ defines what a fixed solver can solve right now under integer limits $B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}})$. Moving from an abstract static definition to a watertight, implementable adaptive solver requires closing six concrete loopholes:

1. **Unbypassable Machine-Metered Resource Accounting.** An abstract solver record with self-declared `discoverySteps`, `peakMemory`, and `descriptionBits` could theoretically under-report its own cost unless every program is compiled from explicit syntax and executed on a fuel-metered virtual machine.
2. **Joint Cumulative Learning and Solving Budget.** Measuring only post-training snapshot capability could hide an unbounded training phase outside $B$. Adaptive intelligence must pay for every learning update inside one shared step budget $B_{\mathrm{total}}$.
3. **Separating Hidden-State Aliasing from World Shifts Online.** When two observed transitions from the same coarse observation produce different outcomes, blindly wiping the map destroys valid knowledge during coarse aliasing, while blindly splitting states forever fails when the world's rules actually shift.
4. **Escaping Exponential Planning Horizons via Subgoal Chaining.** Flat search over a horizon $H$ hits an $O(b^H)$ wall even when the world decomposes cleanly into $k$ non-clobbering intermediate subgoals of depth $d = H / k$.
5. **Lifelong Skill Eviction Under Fixed Program-Size Budgets.** Under a hard description-length cap $B_{\mathrm{dl}}$, an append-only skill library eventually fills and locks out every future regime, while naive single-step replacement thrashes on transient one-off surprises.
6. **Anytime Monotone Planning and Viability-Guarded Safe Exploration.** Real agents cannot wait for complete search before holding a valid fallback plan, nor can they safely stumble into absorbing irreversible traps while exploring an unknown map.

## 2. Six Constructive Realizability Theorems

All six theorems are registered in `code/proof/Statements.lean` and `code/proof/Axioms.lean`:

1. **`Link.machine_metered_solver_soundness_and_dl_separation` (Unbypassable Metered Solver VM).** Every syntactic `SolverProgram` carries an exact computable bit-length `programBits` and executes on a deterministic fuel-metered machine `runMeteredVm` whose step count never exceeds `fuel` (`stepsUsed <= fuel`), lifting into `BoundedSolver` via `vmToBoundedSolver`. On every unseen cyclic-shift family ($m \ge 4$), a compact `emit` program takes $2 + \lceil \log_2 m \rceil$ bits and solves $(m - 1) / (m - 1)$, whereas an explicit memorized lookup table program takes $2 + (m - 1) \cdot 2\lceil \log_2 m \rceil$ bits (strictly larger) and scores $0 / (m - 1)$ under the tight description-length budget.
2. **`Link.adaptive_learning_capability_strictly_beats_static_under_joint_budget` (Formal Adaptive General Intelligence under Joint Budget).** An `AdaptiveAgent` pairs `(initMem, update, compile)` where `update` returns both the updated memory and exact integer learning steps. `jointBudgetCapability` enforces one shared ceiling:

$$\mathrm{learnSteps}(\mathrm{exps}) + |F| \cdot B_{\mathrm{steps}} \le B_{\mathrm{total}}.$$

For every $m \ge 4$ and non-zero shift $\Delta$ under $B_{\mathrm{total}} = m$, the adaptive agent scores $0 / (m - 1)$ with zero experience, the static frozen agent scores $0 / (m - 1)$ even with the training transition, and the adaptive agent paying $1$ learning step on a single unlabeled transition $(0 \to \Delta)$ stays inside $1 + (m - 1) = m \le B_{\mathrm{total}}$ and lifts joint capability to $(m - 1) / (m - 1)$.

3. **`Link.online_alias_split_vs_shift_reset_finite_mistake_bound` (Online Alias-Split vs Shift-Reset and Tight Mistake Bound).** `diagnoseContradiction` separates coarse-observation contradictions into `.aliasSplit` ($s_1 \neq s_2$, $\mathrm{out}_1 \neq \mathrm{out}_2$) and `.shiftReset` ($s_1 = s_2$, $\mathrm{out}_1 \neq \mathrm{out}_2$). On any stationary deterministic transition function $T : S \to A \to S$, `.shiftReset` never triggers. Across any finite transition stream of arbitrary length over $\mathrm{Fin}\ n \times \mathrm{Fin}\ a$ experiencing $R$ concrete-state shift resets, `runOnlineLearner` makes strictly at most

$$\mathrm{mistakes} \le (R + 1) \cdot n \cdot a$$

total prediction errors (and strictly at most $n \cdot a$ when $R = 0$).

4. **`Link.hierarchical_subgoal_decomposition_exponential_horizon_escape` (Hierarchical Subgoal Chains).** Any non-clobbering $k$-stage `SubgoalChain` constructively composes via `solveViaSubgoalChain` into a verified end-to-end `Solution P`. Directly instantiated on `binaryTreeProblem (k * d)` for every $k \ge 2$ and $d \ge 2$, `binaryTreeSubgoalChain k d` lifts into a verified solution while $k$ sequential depth-$d$ searches expand only $k \cdot (2^d - 1)$ states compared to flat blind breadth-first search's $2^{k \cdot d} - 1$ states:

$$k \cdot (2^d - 1) < 2^{k \cdot d} - 1.$$

5. **`Link.bounded_skill_eviction_prevents_lifelong_capacity_lockup` (Fixed-$B_{\mathrm{dl}}$ LRU Eviction and Hysteresis).** For every library capacity $C \ge 1$, modulus $m \ge 4$, full library of size $C$ missing a novel shift $\Delta$, and fixed budget $B_{\mathrm{dl}} = C \cdot \lceil \log_2 m \rceil + 1$: `evictLruInsert` strictly preserves $|\mathrm{lib}'| \le C$ and $\mathrm{DL} \le B_{\mathrm{dl}}$; `appendOnlyInsert` locks up permanently at $0 / (m - 1)$; `evictLruInsert` recovers $(m - 1) / (m - 1)$ inside the exact same $B_{\mathrm{dl}}$ ceiling; and `hysteresisEvictInsert` with dwell threshold $D \ge 2$ blocks single-step transient noise (`streak = 1`) from evicting active skills.
6. **`Link.anytime_monotone_planner_and_safe_exploration_viability` (Anytime Monotone Incumbent and Viability Guard).** For any problem $P$ and candidate plan stream, `anytimeIncumbent` guarantees every installed incumbent is a valid solution (`isValidPlan = true`) and once installed at step $t$, step $t + 1$ always holds a valid incumbent with monotonically non-increasing execution cost $\mathrm{cost}(t + 1) \le \mathrm{cost}(t)$. Paired with a viability guard, safe exploration stays inside viable states and solves in $1$ step while an unguarded step into an absorbing trap remains permanently stuck for every action sequence of any length.

## 3. Practical Unified Engine (`AdaptiveGeneralAgent`)

[`code/base/adaptive-intelligence.ts`](../../code/base/adaptive-intelligence.ts) combines all six theorems into one plug-and-play `AdaptiveGeneralAgent<S, A, O>` class operating over any opaque `DiscreteEnvironment<S, A, O>` with zero hidden simulator lookahead:

- **Explicit Safety Shield (`isActionSafe`).** Every candidate action is screened before live execution so absorbing traps are never entered.
- **Exact Quotient Re-Projection on `alias_split`.** Maintains a bounded concrete transition cache and deterministically re-projects all incoming and outgoing edges whenever a coarse observation class is refined, preventing dangling coarse keys.
- **Live Stale-Skill Eviction on `shift_reset`.** Executes cached skills step-by-step against the real environment; if a regime shift falsifies a cached skill mid-run, the agent immediately evicts the broken skill, resets stale transitions, and replans from the live state.
- **Shortest-Path Skill Distillation with Dwell Hysteresis.** Before promoting a solved episode into the fixed-capacity LRU library, the agent distills the shortest verified path over its updated world model so exploratory detours are never cached as permanent habits, and requires `skillDwellThreshold` confirmations before evicting established skills.

## 4. Verification

```bash
lake --dir code/proof build
pnpm verify -- --suite=adaptive-intelligence
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```
