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

<h3 align='center'>Link</h3>
<p align='center'>
  A general formal model of intelligence
</p>
<br/>
<br/>
<br/>

Link is a strictly discrete, 100% deterministic, substrate-independent formal
model of general intelligence defined as resource-bounded problem-solving
capability. It uses zero random numbers, zero PRNGs, zero floating-point
continua, and makes no assumptions about language, biological brains, neural
architectures, physical spacetime substrates, or subjective experience.

Everything reduces to three discrete primitive structures, two dual moves, and
one recursion principle:

- **Problem Category `(S, Mor, ∘, id, c)`**: discrete distinguishable states
  `S`, admissible transformations `Mor`, and exact discrete execution cost
  `c: Mor → ℕ ∪ {∞}` inducing an asymmetric Lawvere quasimetric
  `d*(s, G) = min { c(γ) } ∈ ℕ ∪ {∞}`. Under partial observation, `S` lifts to
  finite consistent belief subsets `b ⊆ S` (`Pow(S)`) with zero randomness.
- **Immutable Boundary `(V, B)`**: a fixed, deterministic, write-isolated
  verifier `V(s, γ, G) ∈ {0, 1}` and finite step budget `B ∈ ℕ`. Intelligence
  on a finite held-out family `F` is the exact rational solved ratio
  `I_B(A, F) = |{ P ∈ F | A solves P within B }| / |F|`.
- **Agent State `(q, L)` and Two Dual Moves**: a state quotient `q: S → Z`
  updated by `Merge / Split` (bisimulation, causal states, CEGAR), paired with
  a weighted generator library `L ⊆ Mor` updated by `Compose / Equate`
  (macro compression lowering description length `DL_L`, and equational
  rewriting lowering primitive execution cost `c`).
- **Self-Application**: because an agent configuration `A = (q, L, search)` is
  itself a discrete state, multi-branch frontier search (`width > 1`) plus the
  exact same two moves lifted onto `(S_meta, Mor_meta)` under immutable `V`
  accounts for stepping-stone evolution, meta-learning, and recursive
  self-improvement with zero extra primitives.

Link keeps intelligence strictly separate from both preference valuation and
experiential metaphysics. Physical substrates (including reversible ternary
cellular automata) enter only through an explicit lossless bijection bridge
`U_f(x, y) = (x, y + f(x) mod 3)` rather than as a premise of intelligence.

## Start Here

Core formal specifications, mathematical foundations, and verification ledgers
live in [`note/`](note/):

- [Foundations of Link](note/research/foundations-of-link.md) and
  [Recursive Intelligence Architecture](note/recursive-intelligence-architecture.md)
- [Base Mathematics of Intelligence](note/math/readme.md) (Lawvere problem
  geometry, bi-cost compression, bisimulation and rollout bounds, protected
  recursive closure, and open mathematical problems)
- [Master Closure Ledger](note/master-closure-ledger.md) and
  [Complete Closure Roadmap](note/open/complete-closure-roadmap.md)
- [Separation Decision](note/decision/0001-separation-from-vibe.md)

## Repository Layout

Every top-level directory follows the four-letter repository vocabulary:

- [`code/`](code/) holds the zero-dependency TypeScript engines (`code/base/`,
  `code/metric/`, `code/search/`, `code/model/`, `code/memory/`,
  `code/abstract/`, `code/recurse/`), the Lean `4.35.0` formal proof suite
  (`code/proof/`), and the pure Rust crate (`code/rust/`).
- [`test/`](test/) holds standalone deterministic verification suites
  (`test/verify/`) with fail-closed negative-control mutants and ground-truth
  ablation benchmarks.
- [`task/`](task/) holds the verification runner, static layer isolation gate,
  and model-table audit (`task/check-verify.ts`, `task/check-layers.ts`,
  `task/check-model-table.ts`, `task/model-table.json`).
- [`note/`](note/) holds the mathematical foundations, closure ledger, open
  problem catalog, and decision records.
- [`text/`](text/) holds formal manuscript sources.
- [`make/`](make/) holds reproducible build and benchmark scripts.
- [`view/`](view/) holds visual emblems and generated figures.

## Verification and Reproduction

```sh
# Deterministic TypeScript verification suites and negative-control mutants
pnpm verify

# Static layer isolation gate and model-table audit
pnpm check:layers
pnpm check:model-table

# Pure Rust crate unit tests
pnpm check:rust

# Lean 4.35.0 formal proof suite and headline theorem manifest
pnpm check:lean
```

## License

MIT license. Use, modify, and build on it freely with attribution. See
[LICENSE](LICENSE). Written results and figures are shared under CC-BY-4.0
(attribution).

## ClueSurf

Made by [ClueSurf](https://clue.surf) · Interactive explorer at
[clue.surf/link](https://clue.surf/link).
