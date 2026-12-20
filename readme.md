<br/>
<br/>

<p align='center'>
  <a href='https://clue.surf/link'><img src='https://github.com/cluesurf/link/blob/make/view/link-emblem.png?raw=true' alt='Link Theory emblem' height='220'/></a>
</p>

<h3 align='center'>Link Theory</h3>
<p align='center'>
  A general formal model of intelligence
</p>
<p align='center'>
  <b>Strictly discrete, 100% deterministic, substrate-independent intelligence defined as resource-bounded problem-solving capability.</b>
</p>
<p align='center'>
  <a href='#the-idea-in-plain-terms'>How It Works</a> ·
  <a href='#the-formal-model'>Formal Model</a> ·
  <a href='#foundation-theorems'>Foundation Theorems</a> ·
  <a href='#minimal-base-architecture'>Architecture</a> ·
  <a href='#scope-and-hard-walls'>Hard Walls</a> ·
  <a href='#verification-and-reproduction'>Verify</a>
</p>

<br/>

<p align='center'>
  <img src='https://github.com/cluesurf/link/blob/make/view/link-architecture.png?raw=true' alt='Link Theory architecture: Problem as current-to-desired state difference and Solution as admissible path on a directed action graph, Quotient and Macro compression defeating combinatorial explosion and lookup tables under multi-resource budget B = (B_steps, B_mem, B_dl), and write-isolated evidence separating intelligence, utility or coherence, and experience' width='100%'/>
</p>

## The Idea in Plain Terms

Most discussions of intelligence blur three separate things together: what a problem is, what mechanism happens to solve it, and what physical medium or subjective awareness accompanies it. Link Theory separates those layers cleanly so every claim can be stated as a theorem and checked by code.

A **problem** is a difference between a current state `s₀` and a desired state region `G` inside a space of admissible transformations. When the current state already lies inside `G`, the gap is zero and there is no problem left to solve. A **solution** is a finite admissible path (or, under partial observation, a contingent policy tree) that carries the system from `s₀` into `G`.

Bare graph traversal is not intelligence. Blind breadth-first search and random walks traverse graphs too, and an exponentially large lookup table can answer memorized queries in one step. What separates intelligence from brute-force traversal and memorization is solving problems under tight, simultaneous integer resource bounds `B = (B_steps, B_mem, B_dl)` counting discovery steps, peak working memory, and solver description length. A lookup table blows past `B_dl`. Blind search blows past `B_steps` and `B_mem`.

Real environments also do not hand an agent a clean, fixed graph up front. Link Theory models intelligence as the ability to construct, compress, and update its own effective problem space as the world shifts: collapsing equivalent states into quotients (`Merge`), splitting hidden distinctions on the first contradiction (`Split`), crystallizing recurring sequences into reusable macros (`Compose`), and replacing costly trajectories with proven cheaper equivalents (`Equate`).

Link Theory makes zero assumptions about natural language, neural weights, biological tissue, physical spacetime substrates, or subjective experience. Problem-solving capability (`I_B`), scalar utility or internal coherence ascent, and experiential valence are maintained as formally orthogonal axes, and every base proof and verifier uses zero random numbers, zero PRNGs, zero floating-point continua, and zero wall-clock gating.

## The Formal Model

The top-level ontology is formalized constructively in [`code/proof/Link/IntelligenceFoundation.lean`](code/proof/Link/IntelligenceFoundation.lean), mirrored in pure-discrete TypeScript in [`code/base/intelligence-foundation.ts`](code/base/intelligence-foundation.ts), and specified in [`note/math/00-problem-solution-intelligence.md`](note/math/00-problem-solution-intelligence.md).

### 1. Action Graph and Three Distances

A discrete transformation space is a directed action graph `G = (S, A, step, cost)` with state carrier `S`, primitive action alphabet `A`, admissible transitions `step : S → A → S → Prop`, and integer step costs `cost : S → A → ℕ`. Loops and cycles are unrestricted (self-loops and cyclic state spaces such as `C_n` are native), and undirected graphs sit inside this definition as the symmetric special case where every transition has a reverse transition of equal cost. Directionality is required in the general case because real actions can be irreversible or asymmetric in cost (locking a door, consuming a resource, breaking an object). Every finite admissible path `p : ActionPath G u v` carries strictly additive execution cost `execCost(p ++ q) = execCost(p) + execCost(q)`.

Link Theory separates three distances that are routinely conflated:

1. **Surface distance `d_S`**: structural difference between raw state encodings (small even when two states are separated by a locked door or parity constraint).
2. **Transformational distance `d_T`**: shortest admissible path cost `min { execCost(p) }` from `s₀` to `G` (`∞` when unreachable).
3. **Discovery cost `d_C`**: computational steps and memory a solver expends to *find* a verified path (`d_S < d_T < d_C` proved in `Link.ProblemSpace`).

### 2. Problem and Solution

- **Problem (`Problem S A`)**: a triple `P = (G, s₀, G_des)` pairing an action graph `G`, a current state `s₀ ∈ S`, and a desired-state predicate `G_des : S → Bool`. The problem has a non-trivial gap (`HasGap P`) iff `G_des(s₀) = false`.
- **Solution (`Solution P`)**: a finite admissible path `p : ActionPath G s₀ t` together with a proof `G_des(t) = true`. Under partial observation and noisy sensing, states lift to Spohn/Tropical cost-ranked beliefs `β : S → ℕ ∪ {∞}` and paths lift to finite contingent policy trees `π ::= stop | branch(a, { o ↦ π_o })`.

### 3. Resource Budget and Intelligence Capability

- **Multi-Resource Budget (`ResourceBudget`)**: an exact integer triple `B = (B_steps, B_mem, B_dl) ∈ ℕ³`.
- **Metered Solver (`BoundedSolver S A`)**: a deterministic solver carrying explicit description length `descriptionBits` (`DL`), producing a candidate action sequence `solve(P)` while paying metered `discoverySteps(P)` and `peakMemory(P)`.
- **Intelligence Capability (`I_B`)**: over a finite held-out problem family `F`, the exact rational fraction of problems `P ∈ F` whose candidate solution executes admissibly into `G_des` while satisfying `DL ≤ B_dl`, `discoverySteps(P) ≤ B_steps`, and `peakMemory(P) ≤ B_mem`:

```text
I_B(A, F) = |{ P ∈ F | A deterministically outputs verified path π to G_des within B }| / |F| ∈ ℚ ∩ [0, 1]
```

## Foundation Theorems

Nine constructive Lean `4.35.0` theorems in [`code/proof/Link/IntelligenceFoundation.lean`](code/proof/Link/IntelligenceFoundation.lean) (zero `sorry`, zero `Classical.choice`, zero custom axioms) lock down the boundary between genuine intelligence and degenerate lookalikes:

| Theorem | What It Proves |
| --- | --- |
| `problem_solution_isomorphism_invariance` | **Substrate-Independence.** Any graph isomorphism `(φ, ψ)` between two physical or symbolic carriers preserves `HasGap`, `Solvable`, solution length, and exact execution cost bidirectionally. |
| `lookup_table_dl_obstruction_vs_compact_solver` | **Anti-Lookup-Table Barrier.** Constructive pigeonhole counting proves no `B_dl`-bit program with `B_dl < N` can represent arbitrary `N`-bit target tables. On the `2^k` modular-offset family under fixed `B_dl < 2^k`, a lookup table scores `0 / 2^k` while a `1`-bit rule scores `2^k / 2^k`. |
| `blind_traversal_exponential_vs_compressed_linear` | **Combinatorial Explosion Escape.** On depth-`k` binary branching spaces under linear budget `B = (4k, 4k, 4)` (`k ≥ 5`), blind breadth-first traversal expands `2^k − 1 > 4k` states and fails (`0 / 1`), while quotient compression solves the concrete graph in `k` steps (`1 / 1`). |
| `coherence_ascent_without_problem_zero_intelligence` | **Coherence Ascent ≠ Intelligence.** An autonomous dynamical system monotonically ascending internal coherence to its strict global maximum can score `0` on an external problem for all time `t`, while a goal-directed solver on the same graph solves it in `1` step. |
| `dynamic_space_reconstruction_recovers_after_shift` | **Shifting Problem Spaces.** Across any `m ≥ 2` shifted action regimes, a static fixed-space solver solves only `1 / m` regimes, whereas a contradiction-driven solver probes at most `m` transitions, updates its map, and solves all `m / m` regimes. |
| `quotient_macro_lift_soundness_and_monotone_budget` | **Sound Compression and Monotonicity.** Every sound quotient/macro compression morphism `(q, liftStep)` lifts abstract solutions to verified concrete solutions, and larger budgets `B₁ ≤ B₂` in `ℕ³` monotonically preserve `I_B`. |
| `interactive_feedback_policy_strictly_stronger_than_open_loop` | **Reciprocal Closed-Loop Feedback.** Open-loop paths embed strictly inside `InteractiveProblem`, and on hidden-state tasks no open-loop path solves every branch whereas a depth-2 feedback policy tree solves all of them. |
| `directed_graph_subsumes_undirected_and_cycles` | **Loops, Cycles, and Irreversibility.** Self-loops and `n`-cycles are native, symmetric undirected graphs embed with bidirectional cost-preserving paths, and irreversible traps prove directionality is necessary in general. |
| `experience_driven_skill_acquisition_generalizes` | **Skill-Acquisition Generalization.** Across every `m ≥ 3`, compressing a single training transition from state `0` into a `1`-bit rule lifts capability on the strictly disjoint unseen family `{1 .. m − 1}` from `0 / (m − 1)` to `(m − 1) / (m − 1)`. |

## Minimal Base Architecture

The full working engine (**Base v2** through **Base v4**) reduces learning, abstraction, perception, planning, memory, reasoning, and recursive self-improvement to **three discrete primitive structures**, **two dual structural moves**, **two kernel control laws**, and **one self-application recursion**:

- **Structure I: Factored Weighted Action-Game Category `(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)`**:
  factored discrete states `S ⊆ X_1 × ... × X_m` acted upon partially by presented operator monoids `(M_i, ∘, ε)` inducing the Grothendieck action category `S ⋊ M` with state-indexed morphism costs in the viability-collapsed Lexicographic-Pareto cost monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (lifted to minimal Pareto antichains `𝒫_↑(Q_viable)` for multi-objective shortest paths, and reducing to `(ℕ ∪ {∞}, ≥, +, 0)` for scalar cost). Under partial observation and noisy sensing (`τ`, `λ`), states lift to **Spohn/Tropical cost-ranked beliefs** `β ∈ [S_disc, Cost]` updated by min-plus Viterbi relaxation with guarded `Cost.monus` normalization, and plans lift to **Contingent Policy Tree Morphisms** `π ::= stop | branch(a, { o ↦ π_o })`.
- **Structure II: Write-Isolated and Readout-Isolated Evidence Boundary `(E, B)`**:
  evaluates pure data-encoded candidate IR (`DiscreteCandidateIr` + `executeCandidateIr`) inside a fuel-metered and memory-metered VM under `B = (B_steps, B_mem, B_dl) ∈ ℕ³`, returns graded discrete evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)`, and prevents adaptive holdout overfitting via the **1-Bit Blum-Hardt Deterministic Ladder** (`(T + 1)^K` transcripts) or single-use disjoint procedural holdout batches.
- **Structure III: Compositional Agent State `(q_G, T̂, L, Φ)` and Two Dual Moves**:
  a goal-indexed factored quotient `q_G` over compositional discrete predicate grammar `P_DSL` updated by **Move 1** (top-down coinductive Moore partition refinement `Merge` and immediate `k = 1` `Split`), an explicit abstract transition model `T̂`, a Kraft-valid combinator library `L ⊆ M` updated by **Move 2** (Plotkin AST `Compose` via 2-competitive Online Ski-Rental + full corpus bloat tax, and Stratified **Certified vs Refutable `Equate`**), and structured compositional discrete quasimetrics `Φ` (`[N][K]` landmarks, `k = 1` modular cyclic coordinates, and pure-integer `1`-Lipschitz Tropical RRTNs).
- **Two Kernel Control Laws and Self-Application**:
  viability admissibility (`Win(G_viable)` and `Win_bel(G_viable)`) and budget-normalized marginal return (`ΔI_B / ΔB` + `k = 1` split) govern control without ad-hoc waterfalls. Lifting `(q_G, T̂, L, Φ)` onto meta-space `S_meta` with exact integer Bitmask Pareto frontiers (`W ≥ 2`), deterministic `G(θ)` co-evolution, and surgical integer `do`-ablations tests evolution and meta-learning with zero extra primitives.

Built directly on this minimal base, the discrete discovery, sensory grounding, and recursive self-improvement engines span:

- **Adhesive Graph Rewriting and Cospan Decomposition (`code/graph/`):**
  double-pushout (DPO) typed attributed graph rewriting with dangling-edge gluing guards, Local Church-Rosser commutation, Godefroid sleep-set `(W, D)` partial-order planning, Edmonds-Karp automatic cospan separator discovery, and provenance quantale residuation.
- **Active Ranked PSR and Representational Atlas (`code/model/`):**
  sparse `SE(2)` persistent object tracking with Hungarian matching, glitch-surviving Active Minimax Spohn Ranked PSR, dynamic four-chart atlas switching with white-box algebraic conservation certification, and label-blind cross-domain analogy transfer.
- **Tropical RRTNs and Program Graph Repair (`code/guide/`, `code/rust/`):**
  order-preserving `1`-Lipschitz max-plus/min-plus/coupled recurrent relational transformation networks with constant graph-size-independent `B_dl`, sparse doorway-portal workspace graphs, residue-uniform admissible A* guidance, and online-trained iterative DAG program repair.
- **Multi-Domain Compounding Self-Improvement (`code/evolve/`):**
  bounded E-Graph congruence closure, capture-avoiding Stitch lexical abstraction mining, `.link` Kraft-preserving library merging, disjunctive reverse curriculum rescue, viability-filtered empowerment, compositional Open Games, and sealed Blum-Hardt Ladder `do`-ablations with zero holdout leakage.
- **Self-Hosting Pure-Data Bytecode VM (`code/vm/`, `code/rust/`):**
  checked 128-bit register + linear-heap bytecode interpreter with memory-metered syscalls, dynamic table layout, and verified reflective CFG rewriting passes certified on held-out tasks.
- **Automated Science and Metric Skill Indexing (`code/science/`):**
  raw-stream ontology and symmetry-group induction, closed-loop `GF(2)` and Smith Normal Form invariant discovery and counterexample refutation with sound `O(1)` unreachability pruning, directed Lawvere `TropicalSkillIndex` exact retrieval, global parametric refactoring, and bounded-shadow regime eviction.
- **Multi-Scale Renormalization and Discovery Speed (`code/discover/`):**
  exact Levin-MDL bi-cost free energy `F_B` preventing library swamping and frog-boiling, yield-weighted dovetailed structural bias ladders, Spohn lazy `k = 1` contradiction unpacking, recursive renormalization towers, exact `𝔽₂` Gaussian elimination, and honest hard-wall refusal on nonlinear and high-conductance cubic expander controls.
- **Modality-Agnostic Sensory Grounding (`code/sense/`, `code/rust/`):**
  strictly discrete `d`-D lossless CDF 5/3 integer lifting wavelets, strictly monotone-invariant `d`-D ordinal Census signatures, memory-bounded asynchronous multi-rate event alignment with causal transport-delay discovery, directed Lawvere and Spohn-ranked Discrete Tropical H-JEPA with anti-collapse dispersion certificates and lazy `k = 1` contradiction unpacking, plus multi-scale `Σ₀ → Σ₁ → Σ₂` world mapping, hybrid law discovery, and three-tier anytime viability control validated across both physical audiovisual and non-spatial telemetry worlds.

## Scope and Hard Walls

Link Theory states its proved mathematical scope boundaries upfront:

- **Adversarial Determinism Minimax Obstruction**: enforcing zero randomness incurs `Ω(T)` linear regret in simultaneous indivisible zero-sum games lacking pure saddle points (such as Matching Pennies) and commitment gaps in Stackelberg games without exogenous entropy.
- **Levin `2^{DL_L}` Tractability Band**: universal search finds a solution `p*` inside budget `B` only when `DL_L(p*) ≤ log₂(B / t(p*)) − 1`, requiring incremental conditional-complexity curricula across deep domains.
- **Geometric Embedding Dimension Walls**: flat tropical `L_∞` tables hit `k · ⌊D⌋ ≥ n` on directed cycles `C_n` (escaped in `k = 1` integer by cyclic coordinates), Matoušek's `Ω(n^{1/2} / log n)` bound on `C_4`-free graphs, and `n^{c(d, λ_2)/D}` on bounded-degree expanders.
- **Discrete Contraction Impossibility**: on separated `ℕ`-valued metric spaces, strict contractions collapse unit edges, requiring exact rational scaling `ℚ_≥0` via integer cross-multiplication.
- **Optional Physical Substrate Bridge**: physical dynamics enter only via an optional clean-ancilla reversible ternary bijection `U_f(x, y) = (x, (y + f(x)) mod 3)` with Bennett pebbling metered inside `B`.

## Start Here

Formal specifications, mathematical proofs, architecture specs, and ledgers live in [`note/`](note/):

- [Problem Solution and Intelligence](note/math/00-problem-solution-intelligence.md),
  [The Minimal Base of General Intelligence](note/math/00-minimal-kernel.md),
  and [Base Mathematics of General Intelligence](note/math/readme.md)
- [Design of an Evolvable Discrete Intelligent Agent](note/agent-design.md)
- [Multimodal Perception Cognition and Multi-Agent Control](note/universal-world-and-cognition.md)
- [Rust and WebGPU Engine](note/rust-webgpu-engine.md) and
  [Recursive Intelligence Architecture](note/recursive-intelligence-architecture.md)
- [Master Closure Ledger](note/master-closure-ledger.md) and
  [Complete Closure Roadmap](note/open/complete-closure-roadmap.md)
- [Citations and References](note/citations.md)
- [Separation Decision](note/decision/0001-separation-from-vibe.md)

## Repository Layout

Every top-level directory follows the four-letter repository vocabulary:

- [`code/`](code/) holds the 100% pure-discrete integer/`BigInt` TypeScript base and engines exported from `code/index.ts`, the pure constructive Lean `4.35.0` formal proof suite (`code/proof/`), and the zero-dependency Rust plus 2D-dispatched WGSL crate (`code/rust/`).
- [`test/`](test/) holds standalone deterministic verification suites (`test/verify/`) with fail-closed negative-control mutants, falsification probes, and equal-budget ablation benchmarks.
- [`task/`](task/) holds the fail-closed verification runner, static discrete purity and layer gate, model-table audit, deterministic closure-ledger generator, and live discovery showcase.
- [`note/`](note/) holds the mathematical treatise, architecture designs, closure ledger, open problem catalog, and decision records.
- [`text/`](text/) holds formal manuscript sources.
- [`make/`](make/) holds reproducible build and benchmark scripts.
- [`view/`](view/) holds visual emblems, architectural infographics, and the live WebGPU browser simulator (`view/link-webgpu-sim.html`).

## Verification and Reproduction

```sh
# Deterministic TypeScript verification suites and negative-control mutants
pnpm verify

# Live pure-discrete discovery showcase across all engines
pnpm demo

# Static discrete-purity, zero-PRNG, zero-float, model-table, and ledger gates
pnpm check:layers
pnpm check:model-table
pnpm check:ledger

# Pure Rust crate unit tests and WGSL shader validation
pnpm check:rust

# Constructive Lean 4.35.0 formal proof suite and automated axiom audit
pnpm check:lean
```

## License

MIT license. Use, modify, and build on it freely with attribution. See [LICENSE](LICENSE). Written results and figures are shared under CC-BY-4.0 (attribution).

## ClueSurf

Made by [ClueSurf](https://clue.surf) · Interactive explorer at [clue.surf/link](https://clue.surf/link).
