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

<h3 align='center'>link</h3>
<p align='center'>
  Exploring a general model of intelligence
</p>
<br/>
<br/>
<br/>

Link is a strictly discrete, 100% deterministic, substrate-independent formal
model of general intelligence defined as resource-bounded problem-solving
capability. The verified base (`code/base/`, `code/proof/`, `code/rust/`) uses
zero random numbers, zero PRNGs, zero floating-point continua, zero wall-clock
budget gating, and makes no assumptions about natural language, biological
brains, neural architectures, physical spacetime substrates, or subjective
experience.

Everything reduces to **three discrete primitive structures**, **two dual
structural moves**, **two kernel control laws**, and **one self-application
recursion** (**Base v2**):

- **Structure I: Factored Weighted Action-Game Category `((S, ⊗), I, (M_i, ∘, ε), τ, λ, c)`**:
  factored discrete states `S ⊆ X_1 × ... × X_m` acted upon partially by
  presented operator monoids `(M_i, ∘, ε)` inducing the Grothendieck action
  category `S ⋊ M` over the Lexicographic-Pareto discrete cost quantale
  `Q = ℕ_∞ ×_lex ℕ_∞^m` (reducing to `(ℕ ∪ {∞}, ≥, +, 0)` for scalar cost).
  Under partial observation and noisy sensing, states lift to **Spohn/Tropical
  cost-ranked beliefs** `β ∈ [S, ℕ ∪ {∞}]` updated by min-plus Viterbi
  relaxation with `Cost.monus` normalization (recovering `Pow(S)` at `{0, ∞}`
  with zero empty-set collapse), and plans lift to **Contingent Policy Tree
  Morphisms** `π ::= stop | branch(a, { o ↦ π_o })` with exact `r`-plausible
  minimax cost.
- **Structure II: Write-Isolated and Readout-Isolated Evidence Boundary `(E, B)`**:
  evaluates pure data-encoded candidate IR inside an unbypassable integer
  fuel-metered sandbox under multi-resource budget `B = (B_steps, B_mem, B_dl)
  ∈ ℕ^3` (blocking lookup-table memorization), returning graded discrete
  evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)` and preventing
  adaptive holdout overfitting via the **1-Bit Blum-Hardt Deterministic
  Ladder** (`(T + 1)^K` transcripts) or single-use disjoint procedural holdout
  batches.
- **Structure III: Compositional Agent State `(q_G, T̂, L, Φ)` and Two Dual Moves**:
  a goal-indexed factored quotient `q_G` over compositional discrete predicate
  grammar `P_DSL` updated by **Move 1** (top-down coinductive Hopcroft `Merge`
  preserving `(G, dom, w)` and immediate `k = 1` `Split`), an explicit abstract
  transition model `T̂`, a Kraft-valid combinator library `L ⊆ M` updated by
  **Move 2** (Plotkin AST `Compose` via 2-competitive Online Ski-Rental + full
  corpus bloat tax, and Stratified **Certified vs Refutable `Equate`**), and
  structured compositional discrete quasimetrics `Φ` (`[N][K]` forward/reverse
  landmarks, `k = 1` modular cyclic coordinates `(θ(y) − θ(x)) mod m`, and
  pure-integer `1`-Lipschitz max-plus networks).
- **Two Kernel Control Laws and Self-Application**: viability admissibility
  (`Win(G_viable)` in `ℕ_∞ ×_lex ℕ_∞^m`) and budget-normalized marginal return
  (`ΔI_B / ΔB` + `k = 1` split) govern control without ad-hoc emotion
  waterfalls. Lifting `(q_G, T̂, L, Φ)` onto meta-space `S_meta` with exact
  integer Bitmask Pareto frontiers (`W ≥ 2`), deterministic `G(θ)` co-evolution
  minimizing integer split imbalance `|2 · passCount(P) − |F_front||`, and
  exact integer `do`-ablations accounts for evolution and meta-learning with
  zero extra primitives.

Link states its proved mathematical scope boundaries upfront, including the
Adversarial Determinism Minimax Obstruction (`Ω(T)` regret in simultaneous
indivisible zero-sum games without exogenous entropy), Levin's
`DL_L ≤ log_2(B / t) − 1` tractability band, the `C_n` `k · ⌊D⌋ ≥ n` flat
tropical wall and Matoušek's `Ω(n^{1/2})` expander wall, and Discrete
Contraction Impossibility on separated `ℕ`-valued spaces. Physical substrates
enter only via an optional clean-ancilla reversible ternary bijection
`U_f(x, y) = (x, (y + f(x)) mod 3)` with Bennett pebbling metered inside `B`.

## Start Here

Formal specifications, mathematical proofs, architecture specs, and ledgers
live in [`note/`](note/):

- [The Minimal Base of General Intelligence](note/math/00-minimal-kernel.md)
  and [Base Mathematics of General Intelligence](note/math/readme.md)
- [Design of an Evolvable Discrete Intelligent Agent](note/agent-design.md)
- [Multimodal Perception Cognition and Multi-Agent Control](note/universal-world-and-cognition.md)
- [Rust and WebGPU Engine](note/rust-webgpu-engine.md) and
  [Recursive Intelligence Architecture](note/recursive-intelligence-architecture.md)
- [Master Closure Ledger](note/master-closure-ledger.md) and
  [Complete Closure Roadmap](note/open/complete-closure-roadmap.md)
- [Separation Decision](note/decision/0001-separation-from-vibe.md)

## Repository Layout

Every top-level directory follows the four-letter repository vocabulary:

- [`code/`](code/) holds the canonical zero-dependency discrete TypeScript base
  and engines (`code/base/`, `code/abstract/`, `code/ecology/`, `code/agent/`,
  `code/recurse/`, plus cleanly segregated continuous comparison adapters), the
  pure constructive Lean `4.35.0` formal proof suite (`code/proof/`), and the
  multi-threaded Rust plus 2D-dispatched WGSL crate (`code/rust/`).
- [`test/`](test/) holds standalone deterministic verification suites
  (`test/verify/`) with fail-closed negative-control mutants, falsification
  probes, and equal-budget ablation benchmarks.
- [`task/`](task/) holds the fail-closed verification runner, static discrete
  purity and layer gate, and model-table audit (`task/check-verify.ts`,
  `task/check-layers.ts`, `task/check-model-table.ts`, `task/model-table.json`).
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

# Static discrete-purity, zero-PRNG, zero-float, and layer isolation gate
pnpm check:layers
pnpm check:model-table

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
