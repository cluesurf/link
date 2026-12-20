# Problem Solution and Intelligence

Link Theory starts from three plain, substrate-independent mathematical objects formalized constructively in `code/proof/Link/IntelligenceFoundation.lean` and `code/base/intelligence-foundation.ts`:

1. **Problem**: a difference between a current state and a desired state region inside a directed state-and-transformation graph.
2. **Solution**: a finite admissible path (or, under partial observation, a contingent policy tree) connecting the current state to a desired state.
3. **Intelligence**: resource-bounded capability to construct, compress, and traverse problem spaces within finite integer budgets `B = (B_steps, B_mem, B_dl)`.

Defining these terms cleanly separates **what a problem and intelligence are** (a mathematical specification invariant across substrates) from **which mechanism achieves them** (oscillatory dynamics, quotient refinement, macro composition, neural weights, or evolutionary search).

## 1. Formal Definitions

Let `G = (S, A, step, cost)` be a directed state-and-transformation graph (`ActionGraph S A`) where `S` is a discrete state space, `A` is an action alphabet, `step : S -> A -> S -> Prop` encodes admissible transitions, and `cost : S -> A -> Nat` assigns exact integer step costs.

- **Problem (`Problem S A`)**: a triple `P = (G, current, desired)` consisting of an action graph `G`, a current state `current in S`, and a desired-state predicate `desired : S -> Bool`.
- **Problem Gap (`HasGap P`)**: `P` has a non-trivial problem gap if and only if `desired(current) = false`. When `desired(current) = true`, the difference between current and desired state is zero and the empty path already satisfies `P`.
- **Solution (`Solution P`)**: a finite admissible path `p : ActionPath G current target` together with a proof `desired(target) = true`. Execution cost is strictly additive along primitive transitions (`execCost(p append q) = execCost(p) + execCost(q)`).
- **Multi-Resource Budget (`ResourceBudget`)**: an exact integer triple `B = (B_steps, B_mem, B_dl)` in `N^3` bounding discovery steps, peak working memory, and solver program description length.
- **Metered Solver (`BoundedSolver S A`)**: a deterministic procedure with explicit description length `descriptionBits`, outputting a candidate action sequence `solve(P)` while incurring metered `discoverySteps(P)` and `peakMemory(P)`.
- **Intelligence Capability (`I_B(A, F)`)**: over a finite held-out problem family `F`, the exact rational fraction of problems `P in F` for which `A` stays inside `(B_steps, B_mem, B_dl)` and produces a verified concrete solution path reaching `desired`.

## 2. Six Constructive Foundation Theorems

All six theorems below are machine-checked in pure Lean `4.35.0` (`Link.IntelligenceFoundation`, zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero custom axioms) and mirrored in pure-discrete TypeScript (`code/base/intelligence-foundation.ts`, `test/verify/intelligence-foundation.ts`):

1. **Substrate-Independence (`problem_solution_isomorphism_invariance`)**: Any isomorphism `(phi, psi)` between two state-and-transformation spaces preserves `HasGap`, `Solvable`, solution length, and exact execution cost bidirectionally. Physical hardware determines how a solver runs and pays thermodynamic cost, not what a problem, solution, or intelligence is mathematically.
2. **Anti-Lookup-Table Obstruction (`lookup_table_dl_obstruction_vs_compact_solver`)**: By constructive pigeonhole counting over `2^N` Boolean target tables, no `B_dl`-bit program with `B_dl < N` can memorize arbitrary `N`-bit tables. On the parameterized `2^k`-state modular-offset family under fixed `B_dl < 2^k`, an explicit lookup table scores `0 / 2^k` while a `1`-bit algorithmic rule scores `2^k / 2^k`.
3. **Combinatorial Explosion Separation (`blind_traversal_exponential_vs_compressed_linear`)**: On the depth-`k` binary branching family under linear budget `B = (4k, 4k, 4)` for all `k >= 5`, blind breadth-first traversal expands `2^k - 1 > 4k` non-goal states and fails (`0 / 1`), whereas quotient compression collapsing depth layers discovers a verified concrete path reaching `2^k` in `k` steps (`1 / 1`). Bare graph traversal is not intelligence, compressed resource-bounded traversal is.
4. **Coherence Ascent vs Intelligence (`coherence_ascent_without_problem_zero_intelligence`)**: An autonomous dynamical system monotonically ascending an internal coherence functional to its strict global maximum can score `0` on an external problem for all time `t`, while a goal-directed solver on the same graph solves it in `1` step. Internal agreement carries zero guarantee of solving an external problem.
5. **Dynamic Problem-Space Reconstruction (`dynamic_space_reconstruction_recovers_after_shift`)**: When the environment shifts transition polarity, a static fixed-space solver collapses (`1 / 2`), whereas a contradiction-driven solver detects the first transition mismatch, updates its internal problem space within `2` steps, and solves both regimes (`2 / 2`).
6. **Sound Compression Lift and Budget Monotonicity (`quotient_macro_lift_soundness_and_monotone_budget`)**: Any sound quotient/macro compression morphism `(q, liftStep)` lifts every abstract solution to a verified concrete solution (`Solvable P_abs -> Solvable P_conc`), and enlarging budget `B_1 <= B_2` in `N^3` monotonically preserves solved count `capabilityCount A B_1 F <= capabilityCount A B_2 F`.
