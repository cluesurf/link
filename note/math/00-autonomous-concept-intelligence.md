# Autonomous Concept Intelligence

This document specifies the five constructive Lean `4.35.0` theorems that remove the last manual scaffolding from `AdaptiveGeneralAgent` and expand Link Theory into an open-ended family of decoupled discrete concept worlds.

## 1. Three Remaining Autonomy Gaps Closed

In [`00-adaptive-realizability.md`](00-adaptive-realizability.md), `AdaptiveGeneralAgent` still leaned on two helper inputs from its environment adapter (`subgoalPredicates` for long horizons and `encodeState` for splitting aliased observations) and was tested on a single concept world (`Forge & Beacon`). Three extensions remove those crutches:

1. **Manual Stepping-Stone Subgoals (`Link.AutonomousSubgoalDiscovery`).** Instead of requiring a human to write `subgoalPredicates`, the agent inspects raw observed slot-flip transitions, infers which prior slots must already be unlocked before a downstream slot flips, runs topological sorting and cycle isolation, and constructs non-clobbering milestone predicates automatically.
2. **Hidden State-Identity Oracle (`Link.PureObservationSplitting`).** Instead of calling `encodeState` when two look-alike states behave differently, the agent synthesizes short active test probes (finite action sequences) whose observable outputs separate the two states, bounding total splits by the state count without ever reading hidden state identity.
3. **Single-World Evaluation vs. Cross-World Schema Transfer (`Link.ParametricConceptWorld`).** Instead of solving only one fixed world from scratch, a procedural suite generates unseen discrete concept worlds across arbitrary depths and vocabularies, verifying exact bidirectional slot-and-operator isomorphisms so a learned skill transfers with zero exploration steps while broken analogies fail closed.

## 2. Five Constructive Theorems

All five theorems are proved in Lean `4.35.0` with zero `Classical.choice`, zero unproven gaps, and zero custom axioms, and all five exact type signatures are kernel-pinned in `code/proof/Statements.lean` and audited in `code/proof/Axioms.lean`:

1. **`Link.autonomous_causal_subgoal_discovery_soundness` (Theorem 16: Autonomous Causal Subgoal Discovery).** Given a factored milestone world (`FactoredMilestoneWorld`) whose slot-sensor readout exposes $k$ discrete milestone slots and an offline log of slot-flip observations matching the world's prerequisite map, `discoverUnlockOrder` extracts an acyclic unlock chain with zero hand-supplied predicates and lifts it via `Link.AdaptiveRealizability.SubgoalChain` and `solveViaSubgoalChain` into a verified end-to-end `Solution`. On the depth-$k \cdot d$ milestone binary tree ($k, d \ge 2$), `autonomousHierarchicalSolver` solves `binaryTreeProblem (k * d)` with online sequential BFS expansions

$$k \cdot (2^d - 1) < 2^{k \cdot d} - 1,$$

while flat `blindTreeSolver` fails that step budget for every fuel setting $\mathrm{fuel}' \in \mathbb{N}$.

2. **`Link.dependency_cycle_obstruction_for_monotone_unlock` (Theorem 17: Cyclic Prerequisite Obstruction and Fail-Closed Detection).** On the concrete 2-slot mutual-prerequisite lock starting at `(false, false)` (where each slot requires the other to unlock first), every finite action sequence stays permanently at `(false, false)` and `cyclicLockProblem` has no solution. On any prerequisite graph containing a nonempty closed cycle, `hasUnlockCycle` returns `true` (and `discoverUnlockOrder` returns `none` on the mutual cycle), whereas on every valid linear chain `hasUnlockCycle` returns `false`.

3. **`Link.active_probe_disambiguates_aliased_states_without_state_oracle` (Theorem 18: Pure-Observation Active Probe Splitting).** On any deterministic partially observable system `ObsSystem S A O` exposing only `obs : S -> O` and never `S`, if two states share a coarse observation (`obs s1 = obs s2`) yet produce different observable output sequences along a finite action probe (`probeResponse sys s1 probe != probeResponse sys s2 probe`), adding that probe separates their pure-observation signatures (`probeSignature`) and strictly increases the number of observable equivalence classes (`probeClassCount`). On any `Fin n` system, equivalence classes never exceed $n$ and every strictly refining probe chain terminates in at most $n - 1$ splits. A concrete 3-state aliased mine witness separates `mineBarren` from `mineRich` using the length-1 probe `[.extractOre]`.

4. **`Link.bisimilar_states_inseparable_by_any_probe` (Theorem 19: Observational Bisimulation Impossibility Converse).** If an observational bisimulation `R` relates two states `s1` and `s2` (same observation now and `R`-related successors after every action), then for every finite action probe `probe : List A`, `R` holds after running `probe`, `probeResponse` is identical, and `probeSignature` is identical under every finite probe library. A non-vacuous distinct-twin witness (`TwinState.left != TwinState.right`) confirms that no finite probe of any length can separate bisimilar states.

5. **`Link.schema_isomorphic_concept_world_transfer` (Theorem 20: Isomorphic Concept-World Schema Transfer).** Any bidirectional slot-and-operator isomorphism `ConceptWorldIso W1 W2` transports any verified solution of `W1` via `transferSolution` into a verified solution of `W2` with identical step length and identical execution cost. Across every parametric chain depth $k \ge 2$, the transferred solver solves the genuinely renamed twin world `twinChainWorld k` with declarative `discoverySteps = 0` and cost $k$, whereas every valid plan on `twinChainWorld k` requires at least $k$ transitions ($0 < k \le \lvert \mathrm{acts} \rvert$). Rewiring the final unlock operator to a self-loop (`brokenTwinChainWorld k`) causes the transferred plan to fail cleanly (`isValidPlan = false`) and admits no `ConceptWorldIso`.

## 3. Pure-Discrete Runtime and Unified Demo

Three pure-discrete TypeScript modules mirror Theorems 16–20 using exact `bigint` resource counters (zero floats, zero PRNGs, zero `Math.*`, zero wall-clock gating):

- [`code/base/autonomous-subgoal.ts`](../../code/base/autonomous-subgoal.ts): `discoverSlotUnlockSubgoals` extracts causal unlock dependencies from raw factored transitions, filters clobbered distractor slots, rejects mutually contradictory requirements on the same slot (`unreachable_goal`), isolates true cycle members via exact Tarjan strongly connected components (`cyclic_dependency`), and emits Hasse-reduced non-clobbering milestone predicates. `runAutonomousHierarchicalTreeSearch` evaluates those discovered predicates directly inside its BFS loop.
- [`code/base/pure-observation-splitting.ts`](../../code/base/pure-observation-splitting.ts): `PureObservationSplitter` and `wrapEnvironmentWithPureObservationIdentity` replace hidden `encodeState` calls with canonical injective JSON probe signatures (using out-of-band `null` for blocked steps), meter every counterfactual simulator step in `totalProbeStepQueries`, flush stale signatures cleanly on probe-action regime shifts, and return `'probe_capacity_reached'` instead of falsely triggering `'shift_detected'` when the per-observation probe cap is full.
- [`code/base/parametric-concept-worlds.ts`](../../code/base/parametric-concept-worlds.ts): generates five decoupled discrete concept-world families (arbitrary-depth crafting chains, depth-1 to depth-3 latent lock chambers, live shifting protocol relays, renamed isomorphic twin worlds, and cyclic-lock negative controls), exhaustively verifies action/state/transition bijections with fail-closed missing-slot checks, and transfers learned skills across unseen vocabularies.

[`task/demo-autonomous-intelligence.ts`](../../task/demo-autonomous-intelligence.ts) (`pnpm demo:autonomous`) runs all three layers together live: solving `Forge & Beacon` with zero hand-supplied subgoals and a poisoned `encodeState` oracle that throws if called, transferring a 4-stage crafting skill with `0` exploration steps to the unseen `Orbital Relay` world (verified over all 10 reachable states and 50 transitions), and failing closed on a mutual cyclic lock.

## 4. Scope and Boundaries

- **Scope:** Proves constructive finite-horizon and parameterized theorems in Lean `4.35.0` for causal unlock ordering over factored slot sensors, resettable pure-observation probe refinement and its bisimulation converse, and exact bijective concept-world schema transfer. Mirrors each mechanism in pure-discrete TypeScript verified by paired negative controls and bit-identical dual-run checks.
- **Does not prove:** Automatic discovery of the underlying factored slot abstraction or stage depth $d$ from unfactored raw graphs, nor causal disambiguation of always-on coincidental monotone distractors from a single passive rollout without observational diversity or counterfactual interventions (Theorem 16 uses an explicit `hInfer` observation-coverage hypothesis and measures online BFS expansions rather than offline log-collection cost). Reset-free homing-sequence synthesis in non-resettable worlds or unbilled real-world probe execution (active probing in `PureObservationSplitter` requires a pure, side-effect-free, resettable simulator step oracle metered via `totalProbeStepQueries`). Worst-case graph-isomorphism discovery on unlabeled black-box graphs, approximate/non-bijective discrete analogies, or adversarial black-box exploration query-complexity lower bounds (Theorem 20 proves a universal plan-length lower bound paired with declarative `discoverySteps = 0` under a supplied or verified `ConceptWorldIso`).

## 5. Verification and Live Demo

```bash
lake --dir code/proof build
pnpm verify -- --suite=autonomous-subgoal
pnpm verify -- --suite=pure-observation-splitting
pnpm verify -- --suite=parametric-concept-worlds
pnpm demo:autonomous
pnpm check:math
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```
