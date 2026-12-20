<br/>
<br/>
<br/>
<br/>
<br/>
<br/>
<br/>
<br/>

<p align='center'>
  <a href='https://clue.surf/link'><img src='https://github.com/cluesurf/link/blob/make/view/link-emblem.png?raw=true' alt='Link intelligence architecture' height='256'/></a>
</p>

<h3 align='center'>Link Theory</h3>
<p align='center'>
  Exploring a general formal model of intelligence
</p>
<br/>
<br/>
<br/>

Link Theory (`@cluesurf/link`) explores a strictly discrete, 100% deterministic, substrate-independent
formal model of general intelligence defined as resource-bounded
problem-solving capability. A **problem** is a difference between a current
state and a desired state region inside a directed state-and-transformation
graph, a **solution** is a finite admissible path (or contingent policy tree)
connecting them, and **intelligence** is the resource-bounded capability to
construct, compress, and traverse problem spaces within finite integer compute,
memory, and description-length budgets `B = (B_steps, B_mem, B_dl)`. The
verified base (`code/base/`, `code/proof/`, `code/rust/`) uses zero random
numbers, zero PRNGs, zero floating-point continua, zero wall-clock budget
gating, and makes no assumptions about natural language, biological brains,
neural architectures, physical spacetime substrates, or subjective experience.

The current working base (**Base v2**) tests whether these mechanisms reduce to
**three discrete primitive structures**, **two dual structural moves**, **two
kernel control laws**, and **one self-application recursion**:

- **Structure I: Factored Weighted Action-Game Category `(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)`**:
  factored discrete states `S ⊆ X_1 × ... × X_m` acted upon partially by
  presented operator monoids `(M_i, ∘, ε)` inducing the Grothendieck action
  category `S ⋊ M` with state-indexed morphism costs `c : Mor(S ⋊ M) → Q_viable`
  in the viability-collapsed Lexicographic-Pareto cost monoid
  `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (lifted to minimal Pareto antichains
  `𝒫_↑(Q_viable)` for multi-objective shortest paths, and reducing to
  `(ℕ ∪ {∞}, ≥, +, 0)` for scalar cost). Under partial observation and noisy
  sensing (`τ`, action-conditioned `λ : S × M × O → Cost`), states lift to
  **Spohn/Tropical cost-ranked beliefs** `β ∈ [S_disc, Cost]` updated by
  min-plus Viterbi relaxation with guarded `Cost.monus` normalization
  (recovering `Pow(S)` at `{0, ∞}` including `∅` while avoiding empty-set
  collapse under finite sensor faults), and plans lift to **Contingent Policy
  Tree Morphisms** `π ::= stop | branch(a, { o ↦ π_o })` with exact
  `r`-plausible minimax cost over unnormalized `B_r(β̃'_o) ≠ ∅`.
- **Structure II: Write-Isolated and Readout-Isolated Evidence Boundary `(E, B)`**:
  formally evaluates pure data-encoded candidate IR (`DiscreteCandidateIr` +
  `executeCandidateIr`) inside a fuel-metered and memory-metered VM under
  multi-resource budget `B = (B_steps, B_mem, B_dl) ∈ ℕ^3` (blocking
  lookup-table memorization), alongside cooperative same-realm TypeScript
  evaluation via `#private` verifier guards, frozen snapshots, and
  `createFuelMeteredStep` (with out-of-process WASM/VM sandboxing required for
  untrusted code). Returns graded discrete evidence
  `E(β_0, π, G) → (falsified, residualCost, mdlBits)` and prevents adaptive
  holdout overfitting via the **1-Bit Blum-Hardt Deterministic Ladder**
  (`> Δ` strict promotion margin, `(T + 1)^K` transcripts) or single-use disjoint
  procedural holdout batches.
- **Structure III: Compositional Agent State `(q_G, T̂, L, Φ)` and Two Dual Moves**:
  a goal-indexed factored quotient `q_G` over compositional discrete predicate
  grammar `P_DSL` updated by **Move 1** (top-down coinductive Moore partition
  refinement `Merge` preserving `(G, dom, w)` and immediate `k = 1` `Split`),
  an explicit abstract transition model `T̂`, a Kraft-valid combinator library
  `L ⊆ M` updated by **Move 2** (Plotkin AST `Compose` via 2-competitive Online
  Ski-Rental + full corpus bloat tax, and Stratified **Certified vs Refutable
  `Equate`**), and structured compositional discrete quasimetrics `Φ`
  (implemented `[N][K]` forward/reverse landmarks, `k = 1` modular cyclic
  coordinates `(θ(y) − θ(x)) mod m`, and pure-integer order-preserving
  `1`-Lipschitz max-plus/min-plus Tropical RRTNs with adaptive fixed-point
  depth).
- **Two Kernel Control Laws and Self-Application**: viability admissibility
  (`Win(G_viable)` and `Win_bel(G_viable)` in `Q_viable` and `𝒫_↑(Q_viable)`)
  and budget-normalized marginal return (`ΔI_B / ΔB` + `k = 1` split) govern
  control without ad-hoc emotion waterfalls. Lifting `(q_G, T̂, L, Φ)` onto
  meta-space `S_meta` with exact integer Bitmask Pareto frontiers (`W ≥ 2`),
  deterministic `G(θ)` co-evolution minimizing integer split imbalance
  `|2 · passCount(P) − |F_front||`, and exact integer `do`-ablations tests
  evolution and meta-learning with zero extra primitives.

Built directly on this minimal base, the discrete discovery, sensory grounding,
and recursive self-improvement engines span these integrated capabilities:

- **Adhesive Graph Rewriting and Cospan Decomposition (`code/graph/`):**
  double-pushout (DPO) typed attributed graph rewriting with dangling-edge
  gluing guards, Local Church-Rosser commutation, Godefroid sleep-set `(W, D)`
  partial-order planning, Edmonds-Karp automatic cospan separator discovery,
  and provenance quantale residuation.
- **Active Ranked PSR and Representational Atlas (`code/model/`):** sparse
  `SE(2)` persistent object tracking with Hungarian matching, glitch-surviving
  Active Minimax Spohn Ranked PSR, dynamic four-chart atlas switching with
  white-box algebraic conservation certification, and label-blind cross-domain
  analogy transfer.
- **Tropical RRTNs and Program Graph Repair (`code/guide/`, `code/rust/`):**
  order-preserving `1`-Lipschitz max-plus/min-plus/coupled recurrent relational
  transformation networks with constant graph-size-independent `B_dl`, sparse
  doorway-portal workspace graphs, residue-uniform admissible A* guidance, and
  online-trained iterative DAG program repair.
- **Multi-Domain Compounding Self-Improvement (`code/evolve/`):** bounded
  E-Graph congruence closure, capture-avoiding Stitch lexical abstraction
  mining, `.link` Kraft-preserving library merging, disjunctive reverse
  curriculum rescue, viability-filtered empowerment, compositional Open Games,
  and sealed Blum-Hardt Ladder `do`-ablations with zero holdout leakage.
- **Self-Hosting Pure-Data Bytecode VM (`code/vm/`, `code/rust/`):** checked
  128-bit register + linear-heap bytecode interpreter with memory-metered
  syscalls, dynamic table layout, and verified reflective CFG rewriting passes
  certified on held-out tasks.
- **Automated Science and Metric Skill Indexing (`code/science/`):** raw-stream
  ontology and symmetry-group induction, closed-loop `GF(2)` and Smith Normal
  Form invariant discovery and counterexample refutation with sound `O(1)`
  unreachability pruning, directed Lawvere `TropicalSkillIndex` exact retrieval,
  global parametric refactoring, and bounded-shadow regime eviction.
- **Multi-Scale Renormalization and Discovery Speed (`code/discover/`):**
  exact Levin-MDL bi-cost free energy `F_B` preventing library swamping and
  frog-boiling, yield-weighted dovetailed structural bias ladders, Spohn lazy
  `k = 1` contradiction unpacking, recursive renormalization towers, exact
  `𝔽₂` Gaussian elimination, and honest hard-wall refusal on nonlinear and
  high-conductance cubic expander controls.
- **Modality-Agnostic Sensory Grounding (`code/sense/`, `code/rust/`):**
  strictly discrete `d`-D lossless CDF 5/3 integer lifting wavelets, strictly
  monotone-invariant `d`-D ordinal Census signatures, memory-bounded
  asynchronous multi-rate event alignment with causal transport-delay
  discovery, directed Lawvere and Spohn-ranked Discrete Tropical H-JEPA with
  anti-collapse dispersion certificates and lazy `k = 1` contradiction
  unpacking, plus multi-scale `Σ₀ → Σ₁ → Σ₂` world mapping, hybrid law
  discovery, and three-tier anytime viability control validated across both
  physical audiovisual and non-spatial telemetry worlds.

Link states its proved mathematical scope boundaries upfront, including the
Adversarial Determinism Minimax Obstruction (`Ω(T)` regret in simultaneous
indivisible zero-sum games such as Matching Pennies plus mixed-commitment gaps
in Stackelberg games without exogenous entropy), Levin's
`DL_L ≤ log_2(B / t) − 1` tractability band, the `C_n` `k · ⌊D⌋ ≥ n` flat
tropical wall, Matoušek's `Ω(n^{1/2})` `C_4`-free (1996) and
`n^{c(d, λ_2)/D}` expander (1997) `L_∞` walls, and Discrete Contraction
Impossibility on separated `ℕ`-valued spaces. Physical substrates enter only
via an optional clean-ancilla reversible ternary bijection
`U_f(x, y) = (x, (y + f(x)) mod 3)` with Bennett pebbling metered inside `B`.

## Start Here

Formal specifications, mathematical proofs, architecture specs, and ledgers
live in [`note/`](note/):

- [Formal Ontology of Problem Solution and Intelligence](note/math/00-problem-solution-intelligence.md),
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

- [`code/`](code/) holds the 100% pure-discrete integer/`BigInt` TypeScript
  base and modules exported from `code/index.ts` (`code/base/`, `code/metric/`,
  `code/search/`, `code/model/`, `code/memory/`, `code/abstract/`,
  `code/recurse/`, `code/ecology/`, `code/agent/`, `code/graph/`, `code/guide/`,
  `code/evolve/`, `code/vm/`, `code/science/`, `code/discover/`, and
  `code/sense/`), the pure constructive Lean `4.35.0` formal proof suite
  (`code/proof/`), and the zero-dependency Rust plus 2D-dispatched WGSL crate
  (`code/rust/`).
- [`test/`](test/) holds standalone deterministic verification suites
  (`test/verify/`) with fail-closed negative-control mutants, falsification
  probes, and equal-budget ablation benchmarks.
- [`task/`](task/) holds the fail-closed verification runner, static discrete
  purity and layer gate, model-table audit, deterministic closure-ledger
  generator, and live discovery showcase (`task/check-verify.ts`,
  `task/check-layers.ts`, `task/check-model-table.ts`,
  `task/generate-closure-ledger.ts`, `task/model-table.json`,
  `task/demo-discovery.ts`).
- [`note/`](note/) holds the mathematical treatise, architecture designs,
  closure ledger, open problem catalog, and decision records.
- [`text/`](text/) holds formal manuscript sources.
- [`make/`](make/) holds reproducible build and benchmark scripts.
- [`view/`](view/) holds visual emblems, figures, and the live WebGPU browser
  simulator (`view/link-webgpu-sim.html`).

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

MIT license. Use, modify, and build on it freely with attribution. See
[LICENSE](LICENSE). Written results and figures are shared under CC-BY-4.0
(attribution).

## ClueSurf

Made by [ClueSurf](https://clue.surf) · Interactive explorer at
[clue.surf/link](https://clue.surf/link).
