# Adaptive Realizability and Practical General Intelligence

Scoring a fixed solver on paper leaves six practical loopholes when you try to build a real adaptive agent. This specification closes all six with machine-checked constructive proofs in [`code/proof/Link/AdaptiveRealizability.lean`](../../code/proof/Link/AdaptiveRealizability.lean) (Lean `4.35.0`, zero `sorry`, zero `Classical.choice`, zero custom axioms, all six theorem signatures kernel-pinned in `code/proof/Statements.lean`) alongside the pure-discrete runtime in [`code/base/adaptive-intelligence.ts`](../../code/base/adaptive-intelligence.ts) and the decoupled concept-world simulator in [`code/base/concept-universe.ts`](../../code/base/concept-universe.ts).

## 1. Six Loopholes Closed

Snapshot intelligence $I_B(\mathrm{Ag}, F)$ measures what a fixed solver can solve right now under integer limits $B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}})$ on discovery steps, working memory, and program size in bits. Turning that static measure into a watertight, implementable adaptive solver requires closing six concrete loopholes:

1. **Unbypassable Step-Metered Execution.** An abstract solver record that merely self-reports its step count, memory, and bit size could under-report its real work. Every solver must instead be written as explicit instructions (`SolverProgram`) with a computable bit size and executed inside a sandboxed runner that deducts one unit of step allowance ("fuel") per step and halts when fuel hits zero.
2. **One Shared Budget for Learning and Solving.** Measuring only post-training snapshot capability could hide an unlimited free training phase outside the budget. Adaptive intelligence must pay for every learning update and every test step inside one shared step ceiling $B_{\mathrm{total}}$.
3. **Separating Blurry Sensors from Changing World Rules.** When two observed transitions from the same blurry observation produce different outcomes, blindly wiping the map destroys valid knowledge if two distinct hidden states merely looked alike (*hidden-state aliasing*). Conversely, blindly splitting states forever fails when the exact same state's rules actually changed (*a world shift*).
4. **Stepping-Stone Subgoals Beat Long Horizons.** Flat search over a goal $H$ steps away with $b$ choices per step hits an exponential $O(b^H)$ wall even when the route breaks cleanly into $k$ stepping-stone subgoals of depth $d = H / k$ where later stages never undo earlier ones (*non-clobbering*).
5. **Bounded Skill Memory Without Thrashing.** Inside a fixed program-size cap $B_{\mathrm{dl}}$, a never-forgetting skill library eventually fills up and locks out every future task pattern. Dropping the least-recently-used (*LRU*) skill makes room for new patterns under the same cap, while requiring repeated consecutive confirmations before evicting an established skill (*dwell hysteresis*) stops one-off flukes from churning good skills out.
6. **Ready-Anytime Improving Plans and Safe Exploration.** Real agents cannot wait for a complete search to finish before holding a working backup plan (an *anytime incumbent* whose cost only improves or stays equal over time), nor can they safely wander into inescapable dead-end traps while exploring an unknown map.

## 2. Six Constructive Realizability Theorems

All six theorems are proved in [`code/proof/Link/AdaptiveRealizability.lean`](../../code/proof/Link/AdaptiveRealizability.lean) and kernel-pinned in `code/proof/Statements.lean` and `code/proof/Axioms.lean`:

1. **`Link.machine_metered_solver_soundness_and_dl_separation` (Unbypassable Metered Runner).** Every syntactic `SolverProgram m` carries an exact computable bit size `programBits` charging both key bits and action bits on every table row, and runs inside a step-by-step fuel-metered machine `runMeteredVm` whose step count never exceeds `fuel` (`stepsUsed <= fuel`). On an $m$-state cyclic ring shifted by a hidden offset $\Delta$ ($m \ge 4$, evaluated across the $m - 1$ unseen states $\{1, \dots, m - 1\}$), a compact `emit` program stores just the single shift in $2 + \lceil \log_2 m \rceil$ bits and solves all $m - 1$ unseen tasks under tight budget $B_{\mathrm{tight}} = (1, 1, 2 + \lceil \log_2 m \rceil)$. An explicit memorized lookup table stores $m - 1$ key-action rows taking $2 + (m - 1) \cdot 2\lceil \log_2 m \rceil$ bits (strictly larger). The proof verifies both that the memorized lookup table genuinely solves all $m - 1$ tasks when given an unbounded budget (proving it is not a broken baseline) and that it scores $0 / (m - 1)$ under $B_{\mathrm{tight}}$.

2. **`Link.adaptive_learning_capability_strictly_beats_static_under_joint_budget` (Honest Shared Learning-and-Solving Budget).** An `AdaptiveAgent` pairs `(initMem, update, compile)` where `compile` emits a fuel-metered VM program (`vmToBoundedSolver`) and `jointBudgetCapability` enforces one shared ceiling covering both learning updates and test steps:

$$\mathrm{learnSteps}(\mathrm{exps}) + |F| \cdot B_{\mathrm{steps}} \le B_{\mathrm{total}}.$$

For every $m \ge 4$ and non-zero shift $\Delta$ on the $m - 1$ unseen ring tasks, the single unlabeled training transition $(0 \to \Delta)$ bills exactly $1$ learning step. Starving the shared budget by one step ($B_{\mathrm{total}} = m - 1$) forces the score to $0$ (proving learning steps cannot be hidden). At $B_{\mathrm{total}} = m = 1 + (m - 1)$, zero experience scores $0 / (m - 1)$, a frozen static agent scores $0 / (m - 1)$ even with the training transition, and the adaptive agent lifts joint capability to $(m - 1) / (m - 1)$.

3. **`Link.online_alias_split_vs_shift_reset_finite_mistake_bound` (Observation-Gated Aliasing vs World Shifts and Finite Mistake Bound).** Given an explicit observation map $\mathrm{obs} : S \to O$, `diagnoseContradiction` classifies any pair of transitions into four exact outcomes: `.consistent` (matching outputs), `.shiftReset` (same concrete state produced a new output), `.aliasSplit` (two distinct hidden states shared the same blurry observation $\mathrm{obs}(s_1) = \mathrm{obs}(s_2)$ yet behaved differently), or `.distinctClasses` (observations were already different). On any steady deterministic law $T$, `.shiftReset` never triggers. Across any stream over a world with $n$ states and $a$ actions (`Fin n × Fin a`), `runOnlineLearner` makes $0$ resets and at most $n \cdot a$ mistakes on any steady world (each state-action pair can surprise the learner at most once). Across any piecewise-stationary stream with $R$ real rule switches, it triggers at most $R$ resets and makes at most

$$\mathrm{mistakes} \le (R + 1) \cdot n \cdot a$$

total prediction errors across any stream length.

4. **`Link.hierarchical_subgoal_decomposition_exponential_horizon_escape` (Executing Stepping-Stone Subgoal Search).** Any non-clobbering $k$-stage `SubgoalChain` constructively composes via `solveViaSubgoalChain` into a verified end-to-end `Solution P`. Directly on a depth-$k \cdot d$ binary tree (`binaryTreeProblem (k * d)`) for all $k \ge 2$ stages of depth $d \ge 2$, the actual executing sequential solver `hierarchicalTreeSolver` runs $k$ stage-by-stage breadth-first searches from the exact state reached by the previous stage and solves the full horizon using exactly $k \cdot (2^d - 1)$ expanded states:

$$k \cdot (2^d - 1) < 2^{k \cdot d} - 1.$$

Meanwhile, flat blind breadth-first search (`blindTreeSolver`) fails that step budget for **every** fuel setting $\mathrm{fuel}' \in \mathbb{N}$ (either halting early before reaching the goal or expanding $2^{k \cdot d} - 1$ states).

5. **`Link.bounded_skill_eviction_prevents_lifelong_capacity_lockup` (Oracle-Free Skill Scanning, Deduplicating LRU, and Two-Sided Hysteresis).** For any library capacity $C \ge 1$, ring size $m \ge 4$, full library of $C$ skills missing a novel shift $\Delta$, and fixed bit cap $B_{\mathrm{dl}} = C \cdot \lceil \log_2 m \rceil + 1$, the solver `libraryShiftSolver` takes **no hidden answer parameter** and instead scans its stored skills directly against the input problem. Under that fixed cap, deduplicating least-recently-used eviction (`evictLruInsert`) strictly keeps library size $\le C$ and program size $\le B_{\mathrm{dl}}$. An append-only library locks up permanently at $0 / (m - 1)$ on the new shift, whereas LRU eviction recovers $(m - 1) / (m - 1)$ inside the exact same cap. With dwell threshold $D \ge 2$, `hysteresisEvictInsert` blocks single-step transient flukes (`streak = 1`) from evicting active skills while admitting genuine sustained shifts (`streak = D`).

6. **`Link.anytime_monotone_planner_and_safe_exploration_viability` (Arbitrary-Horizon Anytime Fallback Plans and Viability Safety).** For any problem $P$ and any stream of candidate plans, `anytimeIncumbent` keeps a valid backup plan once found and guarantees that at **every** future step $t' \ge t$ the backup plan remains valid with execution cost never rising ($\mathrm{cost}(t') \le \mathrm{cost}(t)$). Second, a general polymorphic safety theorem proves that on any directed action graph with a viability invariant $V : S \to \mathrm{Bool}$ (identifying states that can still stay alive and reach goals) and any safety-filtered selector returning `Option A` (halting safely with `none` rather than forcing an unsafe move), the trajectory stays strictly inside $V$ across every horizon. A concrete trap-world corollary confirms that safe exploration reaches the viable goal in $1$ step while an unguarded step into an inescapable dead end stays non-viable forever.

## 3. Practical Engine and Decoupled Concept Universe

[`code/base/adaptive-intelligence.ts`](../../code/base/adaptive-intelligence.ts) integrates these mechanisms into the runnable `AdaptiveGeneralAgent<S, A, O>` class, and [`code/base/concept-universe.ts`](../../code/base/concept-universe.ts) models world states purely as discrete factored concept slots (`Record<string, string>`) completely decoupled from physical spacetime, pixels, or floating-point numbers:

- **Explicit Environment Interface (`DiscreteEnvironment<S, A, O>`).** The agent runs with zero hidden simulator peeking (every `step` call is a real world action). The adapter explicitly provides blurry observations (`observe`), fine-state identity (`encodeState`) used only when a contradiction requires splitting a blurry bucket, a pre-execution safety shield (`isActionSafe`), and optional stepping-stone predicates (`subgoalPredicates`).
- **Clean Map Rewiring on State Splits (`alias_split`).** Keeps a size-capped memory of concrete past transitions (`maxTransitionCacheEntries`) and re-maps every incoming and outgoing arrow whenever a merged observation bucket splits into finer states (handling both next-state and step-cost contradictions), so no stale links point at old coarse labels.
- **Live Stale-Skill Eviction on Rule Shifts (`shift_reset`).** Executes cached skills step-by-step against the real environment. If a world rule shift falsifies a cached skill mid-run, the agent evicts the broken skill immediately, resets stale transitions, and replans from the live state. A short episode step limit never falsely evicts an otherwise valid skill.
- **Single-Budget Multi-Stage Planning and Shortest-Path Skill Distillation.** Tracks one monotonically decremented expansion budget across all remaining subgoal stages, direct fallback, frontier-directed exploration, and post-episode distillation. Before saving a solved episode into the fixed-capacity LRU library (guarded by an $O(1)$ consecutive dwell streak), the agent extracts the shortest verified path over its updated world model so exploratory detours are never cached as permanent habits.

## 4. Scope and Boundaries

- **Scope:** Proves exact finite-horizon and parameterized resource-bounded separation witnesses for all six realizability mechanisms in Lean `4.35.0`, mirrors them in pure-discrete `bigint` TypeScript, and validates live end-to-end execution of `AdaptiveGeneralAgent` across the decoupled `ConceptUniverse` ("Forge & Beacon") and targeted negative controls.
- **Does not prove:** Automatic discovery of non-clobbering subgoals in arbitrary NP-hard or PSPACE-hard graphs (Theorem 13, item 4 above, assumes valid stage boundaries are supplied or discovered). Pure-observation alias disambiguation without fine-state identity or active distinguishing probes (handled separately by `Link.CegarRefinement` and `Link.RankedPsrAndAtlas`). Optimality in zero-sum adversarial games lacking pure equilibria (where deterministic agents face the $\Omega(T)$ lower bound proved in `Link.GameAndPolicy`).

## 5. Verification and Live Demo

```bash
lake --dir code/proof build
pnpm verify -- --suite=adaptive-intelligence
pnpm demo:intelligence
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```
