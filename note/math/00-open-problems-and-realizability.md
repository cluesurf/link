# Open-Problem Closures and Real-World Realizability

This specification records five constructive Lean `4.35.0` theorems (Theorems 35 through 39) paired with pure-discrete TypeScript modules, a zero-dependency Rust stdio bridge, an out-of-process macOS Seatbelt and `node:vm` verification sandbox, a grounded raw-pixel and asynchronous telemetry perception runtime, and a three-domain sealed-holdout benchmark. Together they advance eight of Link Theory's ten open mathematical problems (`1`, `2`, `3`, `4`, `5`, `8`, `9`, and `10` in [05-open-mathematical-problems.md](05-open-mathematical-problems.md)) alongside bounded-adversary game bounds while closing the gap between formal theorems and runnable software systems.

Every Lean proof depends strictly on `{propext, Quot.sound}` (zero `sorry`, zero `Classical.choice`, zero `native_decide`, zero custom axioms). Every TypeScript and Rust module uses strictly exact integers and `BigInt` with zero floating-point arithmetic, zero PRNGs, and zero wall-clock budget gating.

## Theorem 35: Higher-Order Anti-Unification and Valley Equate

- **Lean module:** [`code/proof/Link/HigherOrderAntiUnificationAndEquate.lean`](../../code/proof/Link/HigherOrderAntiUnificationAndEquate.lean)
- **Headline theorem:** `Link.higher_order_anti_unification_and_valley_equate_sound`
- **TypeScript mirror and suite:** [`code/base/higher-order-anti-unification.ts`](../../code/base/higher-order-anti-unification.ts), [`test/verify/higher-order-anti-unification.ts`](../../test/verify/higher-order-anti-unification.ts)

### Mathematical Results

1. **Prefix-Free Higher-Order Codec:** Defines `HoSkillExpr` (`atom`, `seq`, `param`, `call`, `ifObs`, `whileFuel`) with complete binary tag prefixes `{00, 01, 100, 101, 110, 111}` (exact Kraft sum $2^{-2} + 2^{-2} + 4 \cdot 2^{-3} = 1$). Proves universal self-delimiting left-inverse round-trips against arbitrary trailing bitstrings (`encodeHoSkill ++ rest`, `encodeHoLibrary ++ rest`) and exact bit-length formulas (`hoSkillBits`, `hoLibBits`).
2. **Higher-Order Execution and Structural Anti-Unification:** Proves total execution soundness (`execHoSkill` respects `execActions` and `isValidPlan`), proves universal structural reproduction and behavioral equivalence for `antiUnifyHoExpr` across `ifObs` and `whileFuel`, and exhibits an infinite family `hoFamilyWorld m` ($m \ge 3$) exercising both loop (`5`-step) and fast (`3`-step) modes where one anti-unified higher-order template achieves strict actual encoded bitstream compression over $m$ flat programs.
3. **Valley-Crossing Certified `Equate` and Compute-Split Tradeoff (Open Problem 8):** On a concrete 6-state cyclic monoid `valleyGraph`, proves all 3 bidirectional rewrite rules (6 directed rules) preserve semantics across every state, proves global optimality (`cost = 2`) of `valleyShortcutWord`, proves every greedy monotone rewrite path stays trapped at cost `6`, proves every valid rewrite path from `valleyStartWord` (`cost = 6`) to `valleyShortcutWord` (`cost = 2`) crosses a peak of cost $\ge 10$, and proves that for `rounds >= 2`, bounded-peak breadth-first rewrite search discovers `valleyShortcutWord` iff `peakBound >= 10` (succeeding whenever `peakBound >= 10` and `rounds >= 2`, and failing whenever `peakBound < 10`). For a one-time rewrite saturation cost $c_{\mathrm{sat}}$, a batch of $n$ tasks, an unoptimized per-task plan cost $c_{\mathrm{raw}}$, and a shortcut per-task cost $c_{\mathrm{short}} < c_{\mathrm{raw}}$, proves the exact compute-split break-even equivalence

   $$c_{\mathrm{sat}} + n \cdot c_{\mathrm{short}} < n \cdot c_{\mathrm{raw}} \iff c_{\mathrm{sat}} < n \cdot (c_{\mathrm{raw}} - c_{\mathrm{short}})$$

   paired with concrete budget-feasibility separations in both regimes.
4. **Fail-Closed Negative Controls:** Mismatched constructors, guards, fuels, call indices, arities, free `.param` inputs, insufficient peaks (`peakBound < 10`), out-of-bounds slots or calls, zero depth, and truncated bitstreams all fail closed.

### Scope and Non-Claims

- Proves compression conditioned on fixed family size $m$ supplied out of band.
- Does not align programs with mismatched control-flow topologies, does not abstract inside `.call` argument lists, does not decide word equivalence in general finitely presented monoids, and does not cover unbounded non-terminating loops.

## Theorem 36: Directed Gromov-Hausdorff Transfer and Cliff

- **Lean module:** [`code/proof/Link/DirectedGromovHausdorffTransfer.lean`](../../code/proof/Link/DirectedGromovHausdorffTransfer.lean)
- **Headline theorem:** `Link.directed_gromov_hausdorff_transfer_bounds_and_cliff`
- **TypeScript mirror and suite:** [`code/base/directed-gromov-hausdorff.ts`](../../code/base/directed-gromov-hausdorff.ts), [`test/verify/directed-gromov-hausdorff.ts`](../../test/verify/directed-gromov-hausdorff.ts)

### Mathematical Results

1. **Exact Integer Directed Correspondence Algebra (Open Problem 9):** Formalizes `DirectedCorrespondence` between two Lawvere quasimetrics (directed shortest-path distance spaces allowing asymmetry and $\infty$), exact `Cost`-valued distortion `ghDistortionBound M1 M2 R eps`, zero-distortion distance equality, additive triangle composition (`eps1 + eps2`), and admissible deflated heuristic transport using truncated subtraction (monus, $a \mathbin{\dot{-}} b := \max(0, a - b)$):

   $$d_1(x, g_1) \mathbin{\dot{-}} \varepsilon \le d_2(y, g_2) \le d_1(x, g_1) + \varepsilon$$

2. **Graceful Degradation and Positive Transfer Gain:** On a parametric spine-plus-decoy family `(sourceGrid n, driftedGrid n)` ($n \ge 2$), proves constructive shortest-path characterizations (all-path lower bounds plus finite-pair attainment witnesses) linking both closed-form Lawvere quasimetrics directly to their transition graphs, proves global optimality `2 * n + 1` on the target search task, proves distortion `1` alongside a universal zero-distortion obstruction across *every* correspondence $R$ (certifying the two graphs are genuinely non-isomorphic, so distortion `1` is tight), and proves expansion-metered deterministic A* with the deflated transferred heuristic solves in $n$ expansions (passing tight fuel `n + 1` where cold search exhausts fuel and beating cold search's `2 * n` expansions under ample fuel).
3. **Sharp Unit-Distortion Cliff Counterexample:** On `(cliffSource n, cliffTarget n)` ($n \ge 2$), proves constructive shortest-path characterizations for both graphs, proves distortion `1` alongside a universal zero-distortion obstruction across every correspondence $R$, proves naive open-loop replay collapses to $0\%$ across *every* valid source action sequence, and proves bounded-radius local repair (`maxRepairLen = 2`, `defectCount = 1`) restores $100\%$ validity at cost `n + 1`.
4. **Infinite-Distortion Separation:** Proves no finite distortion bound `eps` exists whenever a correspondence links a finite-distance pair to an unreachable (`Cost.inf`) pair, instantiated on `(cliffSourceMetric n, severedTargetMetric n)`.
5. **Admissible Non-Consistent A* Re-Opening (TypeScript):** `solveWithGhTransferredHeuristic` uses a deterministic binary min-heap, parent pointers, and closed-state re-opening when a strictly cheaper path is discovered, verified on an `eps = 2` admissible-but-inconsistent witness (`totalCost = 13` vs. suboptimal `14`).

### Scope and Non-Claims

- Does not prove a universal lower bound on heuristic speedup for arbitrary target graphs of distortion $\delta_{\mathrm{GH}} \le \varepsilon$, does not prove polynomial-time minimum-distortion correspondence discovery on unlabeled graphs, and does not cover continuous Gromov-Hausdorff convergence.

## Theorem 37: Curriculum Complexity and Dynamic Paging

- **Lean module:** [`code/proof/Link/CurriculumComplexityAndDynamicPaging.lean`](../../code/proof/Link/CurriculumComplexityAndDynamicPaging.lean)
- **Headline theorem:** `Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`
- **TypeScript mirror and suite:** [`code/base/curriculum-and-dynamic-paging.ts`](../../code/base/curriculum-and-dynamic-paging.ts), [`test/verify/curriculum-and-dynamic-paging.ts`](../../test/verify/curriculum-and-dynamic-paging.ts)

### Mathematical Results

1. **Coupled Curriculum Scheduling Separation and Set Cover Reduction (Open Problem 2):** On `coupledChainDag m` ($m \ge 2$), proves topological unlock order costs $m$ while reverse order costs $2^{m + 1} - 3 > 2^m > m$. Constructs a polynomial-size reduction `setCoverToCurriculum` from a `SetCoverInstance` over a universe of $u$ elements with selection budget $k$ to disjunctive-unlocker curriculum selection (where any *single* unlocked prerequisite unlocks a downstream target), proving exact logical equivalence (`CurriculumUnlocksAll <-> IsValidSetCover`) and exact cost-threshold equivalence (`selectionTotalCost <= k + u <-> IsValidSetCover`), establishing NP-hardness alongside a concrete 4-element separation witness.
2. **Unguided Non-Stagnation and Sharp Percolation Threshold (Open Problem 3):** Replaces hardcoded stage hints with a genuine unguided $O(k^2)$ binary two-call enumerator `enumerateStageCandidateExprs` over the live promoted library. Proves `unguidedFindStageSolver` discovers `coupledStageExpr k` at exact bit budget `stageDlBudget k = 8 + 2 * eliasGammaBits (k - 1)` for every stage $k \ge 1$ and base block width $d \ge 2$ (scaling horizon $2^k \cdot d$ without stagnation), while proving a universal percolation plateau threshold across *every* `ParamSkillExpr` of arbitrary depth: below `stageDlBudget k`, every solver stalls permanently before reaching any stage $m \ge k + 1$.
3. **Matching Deterministic Dynamic Library Paging Bounds (Open Problem 4):** For fixed skill-cache slot capacity $K \ge 1$ and $P \ge 1$ adversarial phases, generalizes `OnlinePagingPolicy K` to arbitrary stateful deterministic policies with set-preserving hit stability, proves `lruOnlinePolicy` inhabits `OnlinePagingPolicy K`, proves the tight adversarial lower bound against every stateful online policy (`onlineMisses = P * K`, offline optimal `optMisses <= P`, `K * optMisses <= onlineMisses` over $K + 1$ skills), and proves the matching Sleator-Tarjan deterministic LRU upper bounds (`lruMisses <= K * optMisses + K` from arbitrary initial cache and `lruMisses <= K * optMisses` from empty cache) across non-stationary resurfacing regimes.

### Scope and Non-Claims

- The Set Cover reduction targets disjunctive-unlocker selection (`CoupledCurriculumSelection`), distinct from conjunctive `.all` DAG schedules (`CoupledCurriculumDag`).
- The unguided forward enumerator scans the binary two-call schema on `coupledStageWorld`, not arbitrary-arity prefix-free ASTs on arbitrary uncoupled infinite hierarchies.
- Dynamic paging models fixed slot capacity $K$ and uniform unit-cost misses over opaque `Nat` skill identifiers without variable bit-length weighted caching or Kraft/Levin re-synthesis cost weighting.

## Theorem 38: Relational Concept Discovery and Noisy Stability

- **Lean module:** [`code/proof/Link/NoisyJointRepresentationStability.lean`](../../code/proof/Link/NoisyJointRepresentationStability.lean)
- **Headline theorem:** `Link.noisy_joint_representation_and_relational_quotient_sound`
- **TypeScript mirror and suite:** [`code/base/noisy-joint-representation.ts`](../../code/base/noisy-joint-representation.ts), [`test/verify/noisy-joint-representation.ts`](../../test/verify/noisy-joint-representation.ts)

### Mathematical Results

1. **Non-Axis-Aligned Relational Parity Quotients and Concrete `1`-Lipschitz Potentials (Open Problem 1):** Lifts `RawStreamFactDiscovery` from axis-aligned coordinate masks to arbitrary `GF(2)` linear-parity projections `LinearParityProj m r` (XOR combinations of binary channels). Proves universal solution lifting via `SpaceCompression` and genuine concrete-graph `1`-Lipschitz inequalities (single step, arbitrary `ActionPath`, and concrete goal admissibility, ensuring distance estimates never overestimate true step counts) from `IsOneLipschitzQuotientPotential`. On `entangledParityWorld m` ($m \ge 3$), proves every sufficient axis-aligned mask must preserve all 8 distinct states of `entangledCube8 m`, whereas a rank-1 `GF(2)` parity quotient collapses $2^m$ raw states to `2` exact quotient states (`2 < 8 <= 2^m`) with a `1`-Lipschitz optimal potential.
2. **Noisy-Stream Quotient Stability and Coverage-Complete Optimality (Open Problem 5):** For a true finite quotient system of $M$ states encoded by a codebook with separation $d_H \ge 2 e + 1$ and any adversarial trace with $\le e$ bit flips per step, proves unique Spohn plausibility decoding, `0` false splits, `0` false shift resets, learned quotient state set size $\lvert Z \rvert \le M$, exact `executionCostDiscrepancy = 0` on arbitrary traces, and under `TraceCoversAllEdges`, exact transition-graph equality, bidirectional solution preservation, and global cost-minimality on the true system.
3. **Sharp Breakdown Converses:** Proves `e + 1` bit flips trigger false splits (`unshieldedQuotientSize > 2`) and positive goal-planning error (`trueGoalPlanningError > 0`), under-separated codebooks fail closed, and insufficient 2-channel parity projections fail sufficiency for every $m \ge 3$.
4. **Autonomous `GF(2)` Nullspace Discovery and Exact Dijkstra Minimax Gap (TypeScript):** `code/base/noisy-joint-representation.ts` implements autonomous `GF(2)` nullspace basis discovery (verified up to $m = 12$ for both rank-1 `2048x` and rank-2 conjunctive `1024x` collapses), Bellman-Ford potential induction, exact `spohnShieldStep`-aligned `NoisyShieldedQuotientLearner` (including `e = 0` and post-shift resets), and exact Dijkstra `evaluateMinimaxPlanningGap`.

### Scope and Non-Claims

- Lean proves sufficiency, concrete `1`-Lipschitz transport, and bounded adversarial `<= e` flip stability for known decoded class costs and goal predicates. Autonomous `GF(2)` nullspace discovery, Bellman-Ford induction, and active query counts are verified in the pure-discrete TypeScript lab rather than in Lean, and unbounded stochastic error-rate channels remain outside the bounded-fault guarantee.

## Theorem 39: Bounded Adversaries and Holdout Security

- **Lean module:** [`code/proof/Link/BoundedAdversaryAndHoldoutSecurity.lean`](../../code/proof/Link/BoundedAdversaryAndHoldoutSecurity.lean)
- **Headline theorem:** `Link.bounded_adversary_escape_and_generator_holdout_security`
- **TypeScript mirror and suite:** [`code/base/bounded-adversary-and-holdout.ts`](../../code/base/bounded-adversary-and-holdout.ts), [`test/verify/bounded-adversary-and-holdout.ts`](../../test/verify/bounded-adversary-and-holdout.ts)

### Mathematical Results

1. **Deterministic De Bruijn Escape Against Bounded-History Adversaries:** Sharpens `Link.GameAndPolicy`'s omniscient-adversary obstruction. Proves deterministic binary de Bruijn strategies (`deBruijn1Strategy`, period `4`, and `deBruijn2Strategy`, period `8`) achieve exact `0` per-period payoff (`50%` Nash win rate) against *every* deterministic `1`-history and `2`-history opponent, with tight constant-offset payoff bounds (`>= -1` over `1 + 4 * m` and `>= -2` over `2 + 8 * m`).
2. **Capacity-Asymmetry Converse:** Proves a deterministic opponent with strictly larger history window (`w = 2` vs. `deBruijn1Strategy`, `w = 3` vs. `deBruijn2Strategy`) restores `0` wins and `-H` cumulative payoff for every game horizon $H \in \mathbb{N}$.
3. **Finite-State Pigeonhole and Co-Adaptive Separation:** Proves every $M$-state deterministic `FiniteStateOpponent` repeats a state within $M$ steps (and enters exact periodicity when autonomous), and proves an observation-only deterministic `coAdaptiveMetaAgent` achieves strictly positive linear win surplus (`payoff >= H - 6 > 0`, `wins >= H - 3` for all horizons $H \ge 7$) against every `1`-history opponent.
4. **Procedural Holdout Generator-Inversion Resistance and Small-Seed Overfitting Converse (Open Problem 10):** Coupled directly to `Link.RecursiveKernel.runAdaptiveLadder`, let $T_{\mathrm{lad}}$ be the number of adaptive ladder rounds, $K = \lfloor (\mathrm{maxScore} - s_0) / \delta \rfloor$ the maximum promotion count, $b_{\mathrm{inv}}$ the solver's per-transcript key-guess budget, and $\mathrm{keyBits}$ the generator seed bit-length. Whenever

   $$(T_{\mathrm{lad}} + 1)^K \cdot b_{\mathrm{inv}} < 2^{\mathrm{keyBits}}$$

   at least $2^{\mathrm{keyBits}} - (T_{\mathrm{lad}} + 1)^K \cdot b_{\mathrm{inv}} \ge 1$ keys remain uninverted, an observed valid ladder transcript `trStar` has consistent key fiber strictly larger than $b_{\mathrm{inv}}$ containing an uninverted consistent key, and distinct keys collide on identical transcripts whenever $b_{\mathrm{inv}} \ge 1$. Conversely, whenever $2^{\mathrm{keyBits}} \le b_{\mathrm{inv}}$, `invertSmallSeedGenerator` recovers the exact secret key `k*` from its 1-bit ladder transcript, scoring `100%` on future batches from `k*` while collapsing to `0%` on a distinct parity-flipped key `kFresh != k*`.

### Scope and Non-Claims

- The generator-inversion bound is an unconditional information-theoretic pigeonhole theorem over finite keyspaces and transcript budgets. It does not assume cryptographic one-way functions, PRGs, or PRFs, and does not protect against an omniscient opponent with unbounded history or direct access to the secret generator seed.

## Real-World Runtime Closure and Sealed-Holdout Benchmark

Four new pure-discrete runtime modules and a zero-dependency Rust binary connect the formal engine directly to real external systems:

- **Native Rust Stdio NDJSON Bridge ([`code/rust/src/bin/link-bridge.rs`](../../code/rust/src/bin/link-bridge.rs), [`code/runtime/rust-engine-bridge.ts`](../../code/runtime/rust-engine-bridge.ts)):** Exposes exact `u128` budget-enforcing Dijkstra (`problem_graph` and `universal`), `IntEGraph` congruence extraction, and overflow-guarded `u64` specialist MDL scoring (`emulate_specialist_eval_mdl_wgsl`) directly to `SelfImprovingIntelligence` via `createRustEngineBridge` and `createRustAcceleratedUniversalAdapter`, with single-pass linear-time (`O(1)` per character) UTF-8 string decoding, bounded materialization matching `UniversalSolverBudget`, fail-closed malformed response rejection, and bit-identical pure-TypeScript fallback (`97` Rust release tests passing: `92` library + `5` bridge).
- **Out-of-Process OS Seatbelt and `node:vm` Code Sandbox plus Online Safe Basin ([`code/runtime/real-code-sandbox.ts`](../../code/runtime/real-code-sandbox.ts)):** Executes candidate JavaScript patches as JSON data literals inside a spawned child process confined by macOS Seatbelt (`sandbox-exec`, read-only, zero network, zero process-fork) and an isolated `node:vm` null-prototype context with pre-captured outer-realm intrinsics and per-call timeouts (`createIsolatedCodeSandboxEnvironment`). Blocks live kernel file writes and realm-escape exploits (`Object.is` poisoning, IIFE stdout spoofing, VM `JSON.stringify` poisoning), while reporting `sandboxEnforced` strictly from actual `macos_seatbelt` execution (failing closed when `requireOsSandbox: true` and Seatbelt is unavailable). Pairs with `OnlineSafeBasinDiscoverer`, which expands a reversible safe frontier online starting from `{home}` with no pre-supplied hypothesis list and contracts immediately on shifting traps.
- **Grounded Raw-Pixel and Asynchronous Telemetry Perception Runtime ([`code/runtime/grounded-perception-runtime.ts`](../../code/runtime/grounded-perception-runtime.ts)):** Wires 2D CDF 5/3 integer lifting (lossless integer wavelets), monotone-invariant Census signatures (local pixel-order features invariant to strictly increasing brightness or contrast curves), 3-channel `CausalStreamBus` ingestion, and `discoverCausalChannelDelays` directly into `SelfImprovingIntelligence` (`createRawPixelNavigationEnvironment`, `createRawTelemetryControlEnvironment`), verifying live observation-conditioned `branch_skill` (`if_obs`) transfer at `0` oracle calls across unseen affine and cubic shifts while rejecting non-monotonic intensity inversions.
- **Sealed-Holdout Multi-Domain Self-Improvement Benchmark ([`code/runtime/self-improvement-benchmark.ts`](../../code/runtime/self-improvement-benchmark.ts), [`task/demo-real-world-benchmark.ts`](../../task/demo-real-world-benchmark.ts)):** Evaluates three arms (`raw_proposer`, `static_retrieval`, `link_self_improving`) across three domains (`code_debugging`, `arc_grid_reasoning`, `symbolic_workflow`) under symmetric integer budgets (`pnpm demo:benchmark`). With the offline calibrated deterministic proposer, Link achieves `24/24` sealed-holdout pass rate, `87%` oracle/token reduction (`24 -> 3` calls, `3360 -> 420` tokens), and `0` unsafe executions (optional live external LLM providers are supported via `LINK_LLM_PROVIDER`).
