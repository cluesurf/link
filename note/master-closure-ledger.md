# Master Closure Ledger

Canonical status ledger for `@cluesurf/link` under **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)), tracking every Lean `4.35.0` formal proof module, strictly discrete TypeScript engine, Rust and WGSL systems module, deterministic verification suite, and open obligation.

## Formal Proof Suite (`code/proof/`)

Toolchain: `leanprover/lean4:v4.35.0` (pure Lean 4 standard library, zero `sorry`, zero `Classical.choice`, zero custom axioms, zero `native_decide`, enforced automatically via `Statements.lean` and CI `#print axioms` inspection in `pnpm check:lean`).

### Base v2 Lean Modules (`code/proof/Link/`)

- **`Link.ProblemSpace`**: admissible path concatenation, associativity, weighted shortest-path directed triangle inequality, constructive admissible heuristic lower bound (`0 Classical.choice`), and strict three-distance separation `d_S < d_T < d_C` with formal blind-search expansion distance `d_C`.
- **`Link.LawvereQuasimetric`**: discrete quantale `(ℕ ∪ {∞}, ≥, +, 0)`, exact Lawvere `Cost.monus` adjunction, exact Lawvere-Yoneda lower bound and attainment including `∞` states, `1`-Lipschitz functor admissibility and unreachability certification, and guarded `Cost32` overflow-free arithmetic precondition `(|S| − 1) · maxWeight < INF` bridging directly to Rust and WGSL kernels.
- **`Link.TropicalUniversality`**: Additive `L_1` Zero-Curl Obstruction (`d_{L_1}(x, y) − d_{L_1}(y, x) = Φ(y) − Φ(x)` and `Ω(n)` cycle distortion), finite Tropical `L_∞` exact universality (`max_k`), exact `C_n` dimension lower bound `k · ⌊D⌋ ≥ n`, and `k = 1` modular cyclic coordinate quasimetric `(θ(y) − θ(x)) mod m` soundness.
- **`Link.RankedBelief`**: Spohn/Tropical cost-ranked beliefs `β ∈ [S, ℕ ∪ {∞}]`, min-plus Viterbi filtering normalized via `Cost.monus`, exact recovery of `Pow(S)` at `{0, ∞}`, and non-collapse under finite sensor discrepancy `λ(s', o') < ∞`.
- **`Link.GameAndPolicy`**: Contingent Policy Tree Morphisms `π ::= stop | branch(a, { o ↦ π_o })`, `r`-plausible minimax cost soundness, strict separation over open-loop planning (Two-Curtain active sensing), Lexicographic-Pareto cost order `ℕ_∞ ×_lex ℕ_∞^m`, and the Adversarial Determinism Minimax Obstruction (`Ω(T)` linear regret on Matching Pennies).
- **`Link.CegarRefinement`**: constructive finite class-count bounds (`0 Classical.choice`), weighted Lawvere bisimulation preserving `(G, dom, w)`, top-down coinductive Hopcroft / Paige-Tarjan partition refinement (collapsing paired isomorphic 2-cycles to minimal `2` classes), and tight finite CEGAR split termination (`≤ |S| − 1`).
- **`Link.MacroComposition`**: acyclic multi-macro DAG reachability and execution-cost invariance, depth compression, integer prefix-free Kraft bloat accounting, and equivariant path transfer preserving action labels and goals.
- **`Link.RecursiveKernel`**: exact discrete Gronwall rollout bounds (`L_F ∈ ℕ`), Discrete Contraction Impossibility on separated `ℕ`-valued metrics, exact integer cross-multiplied rational contraction bound `q^H e_H (q − p) ≤ δ q (q^H − p^H)` on finite `ℚ_≥0`, non-interference Protected Kernel isolation, and holdout-overfitting obstruction.
- **`Link.MinimalKernel`**: exact break-even abstraction threshold, 2-competitive deterministic Online Ski-Rental bound, Bitmask Pareto specialist protection vs greedy width-`1` trapping, adaptive query-tree finite No-Free-Lunch conservation, and meta-category Lawvere self-application.
- **`Link.DiscreteAlgorithms`**: exact-integer E-Graph congruence closure soundness (`Certified Equate`), verified A* optimality with explicit termination hypotheses, and deterministic Blum-Hardt 1-bit Ladder transcript bound `(T + 1)^K`.
- **`Link.ReversibleAssociative`**: exact left and right invertibility of clean-ancilla ternary embedding `U_f(x, y) = (x, (y + f(x)) mod 3)`, exact order three (`U_f^3 = I`), non-injective bijection witness, fixed-law tripartite distinct behaviors, and global determinism with coarse-observation local branching.

## Strictly Discrete TypeScript Engines (`code/`)

Enforced fail-closed by `pnpm check:layers` (zero `Math.random`, zero PRNGs, zero `Float32Array` / `Float64Array`, zero transcendentals, zero wall-clock `performance.now()` budget gating across all verified discrete base modules) and exported cleanly from `code/index.ts`:

- **`code/base/minimal-kernel.ts`** (single canonical discrete base): `DiscreteCost`, `ExactRatio`, `LexParetoCost`, `RankedBelief`, `ContingentPolicyTree`, `P_DSL` compositional predicate synthesis, coinductive Hopcroft `Merge`, Kraft-valid `MorphismLibrary` (strict `g_exec + h_q` vs `DL_L` separation, 2-competitive Ski-Rental, Stratified `Equate`), `[N][K]` forward/reverse landmarks + modular cyclic coordinates, and write/readout-isolated 1-bit Blum-Hardt `ImmutableBoundary`.
- **`code/base/problem-space.ts`**, **`code/base/associative-memory.ts`**, **`code/base/autonomous-representation.ts`**: discrete transition graphs, reversible ternary clean-ancilla embeddings, tripartite fixed-law systems, and zero-catalog quotient synthesis.
- **`code/abstract/egraph-and-library.ts`**: bounded exact-integer E-Graph congruence closure and Plotkin AST anti-unification for parameterized/recursive combinators.
- **`code/ecology/capability-ecology.ts`**: exact integer Bitmask Pareto frontiers, deterministic `G(θ)` co-evolution minimizing `|2 · passCount(P) − |F_front||`, and surgical integer `do`-ablation audits.
- **`code/agent/link-agent.ts`**, **`code/agent/simulation.ts`**, **`code/agent/multimodal-and-emotion.ts`**: domain-agnostic `LinkAgent` solver (zero hardcoded Hanoi tables, zero `predicateCatalog`, zero `equate` unmetered cheats), equal-budget `GreedySurfaceBaseline` and `SymmetricL1Baseline`, factored equivariant `64 × 64` multi-object occlusion + Two-Curtain active sensing, and the Two Kernel Control Laws replacing ad-hoc emotion waterfalls.
- **`code/recurse/protected-kernel.ts`**, **`code/recurse/benchmarks.ts`**: pure data-encoded fuel-metered sandbox, immutable `Map`/`Set` snapshot cloning, 1-bit Blum-Hardt Ladder readout isolation, and domain-agnostic unified benchmark harness.

Any legacy continuous comparison adapters (`code/metric/quasimetric.ts`, `code/model/world-model.ts`, `code/memory/nine-system.ts`, `code/search/portfolio.ts` or quarantined comparison directories) are explicitly separated from the verified strictly discrete base contract.

## Rust and WebGPU Systems Engine (`code/rust/` and `view/`)

- **`code/rust/src/lib.rs`**: deterministic discrete CSR graphs (`CsrGraph::from_edges` asserting `(N − 1) · max_w < INF` and deduplicating parallel edges), weighted bidirectional and A* search (re-opening improved paths cleanly), `ReversibleTernaryEmbedding`, and deterministic coinductive partition refinement.
- **`code/rust/src/shaders.rs`**: validated 2D-dispatched WGSL compute shaders (`≤ 65,535` workgroups per axis) with `[N][K]` node-major forward + reverse tropical landmark layout, guarded `cand < atomicLoad` + workgroup-coalesced `changed` Bellman relaxation, sparse per-action CSR Spohn ranked-belief `atomicMin` kernel (eliminating `O(A · N^2 / 8)` dense bitmask blowup), and arbitrary-width tiled `u32` Bitmask Pareto frontier matching `#[repr(C)]` `AgentProfile` with direct `u32` comparisons.
- **`code/rust/src/engine.rs`**: persistent-thread / per-anchor multi-threaded solver, opaque-environment discrete evolution engine (zero 6-boolean capability flags, zero `is_rewrite_shortcut`, zero clairvoyant `true_s`), rare-task-preserving frontier truncation, and `N = 10^5` scaling benchmarks.
- **`view/link-webgpu-sim.html`**: live WebGPU execution (zero canned `EVOLUTION_GENS` playback arrays), awaited `getCompilationInfo()` and error-scope validation, batched GPU command passes, and live CPU/GPU parity telemetry.

## Deterministic Verification Suites (`test/verify/`)

All verification suites are registered and enforced fail-closed by `task/check-verify.ts` (rejecting any unregistered `test/verify/*.ts` file on disk) and synchronized with `task/model-table.json` via `task/check-model-table.ts`:

- `test/verify/base-math-theorems.ts`: tests real production exports from `code/base/minimal-kernel.ts` over `BigInt` and `ExactRatio`, covering Lawvere-Yoneda `Cost.monus`, `L_1` zero-curl, `C_n` `k · ⌊D⌋ ≥ n` vs `k = 1` modular escape, discrete Gronwall + rational cross-multiplication, 2-competitive Ski-Rental, and adaptive holdout bounds.
- `test/verify/discrete-minimal-kernel.ts`: verifies Spohn ranked beliefs under bit-flip noise, Two-Curtain contingent policy trees, coinductive Hopcroft 4-state 2-cycle collapse (`finalClassCount === 2n`), zero-catalog XOR `P_DSL` synthesis, 15-state probe-collision Stratified `Equate`, Kraft inequality and search-unit separation, and `T = 500` 1-bit Blum-Hardt adaptive attack resistance.
- `test/verify/problem-space-three-distances.ts`: verifies weighted shortest paths, strict `d_S < d_T < d_C` separation, admissible heuristics, and negative-control mutants.
- `test/verify/reversible-ternary-associative.ts`: verifies clean-ancilla `U_f^3 = I` bijections over non-injective maps, fixed-law tripartite learning, and coarse-observation branching.
- `test/verify/cegar-autonomous-solver.ts`: verifies zero-catalog `P_DSL` CEGAR splitting, coinductive weighted bisimulation merging, Plotkin macro composition, and equivariant domain transfer with ablation mutants.
- `test/verify/abstraction-and-recursion.ts`: verifies bounded integer E-Graph congruence closure, Plotkin AST anti-unification, and write/readout-isolated `ProtectedKernel` promotion and rollback.
- `test/verify/capability-ecology.ts`: verifies 2-competitive deterministic Ski-Rental with corpus bloat tax, Bitmask Pareto stepping-stone escape, deterministic `G(θ)` co-evolution, and exact integer `do`-ablation identifiability.
- `test/verify/link-agent-simulation.ts`: verifies domain-agnostic `LinkAgent` against equal-budget `GreedySurfaceBaseline` and `SymmetricL1Baseline` across withheld unseen domains under strict fuel metering.
- `test/verify/multimodal-and-emotion.ts`: verifies `64 × 64` noisy occluded multi-object tracking, non-Abelian `SE(2)` sensorimotor discovery, Two-Curtain active sensing, and Two Kernel Control Laws (cliff-edge bridge, consumable key, burning room, skeptical `trustTotal = 0` prior, stake-weighted defection defense) against rational equal-budget baselines.

## Open Formal Obligations

See [Complete Closure Roadmap](open/complete-closure-roadmap.md) and [Open Mathematical Problems](math/05-open-mathematical-problems.md) for remaining research obligations across joint representation-quasimetric sample complexity, coupled curriculum DAG scheduling, non-stagnation phase transitions, dynamic library eviction under distribution shift, noisy `P_DSL` stability, polylogarithmic compositional quasimetric dimension, macro contraction invariants, E-Graph vs search compute allocation, directed Gromov-Hausdorff transfer bounds, and unbounded procedural holdout generator capacity.
