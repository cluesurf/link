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

Link is a substrate-independent mathematical and computational model of general
intelligence defined as resource-bounded problem-solving capability. It builds
from minimal formal axioms requiring no assumptions about language, biological
brains, neural architectures, physical spacetime substrates, or subjective
experience.

Formally, a problem is a nine-tuple `P = (S, b, G, A, T, C, J, B, V)` over a
weighted directed problem space `(S, d)` (a Lawvere metric space with asymmetric
shortest-path quasimetric `d(s, g) ≠ d(g, s)`), initial belief `b`, goal
predicate `G: S → {0, 1}`, available operators `A`, transition model `T`,
invariants `C`, cost objective `J`, hard resource budget `B`, and independent
verification oracle `V`. A deterministic solution is an admissible path `γ`,
and a stochastic or partially observed solution is a conditional policy
`π: H → A` over observation-action histories.

Intelligence is measured by the resource-bounded capability frontier
`I_B(A, D) = Pr_{P ~ D}[C_A(P) ≤ B]` on held-out unseen instances. Recursive
intelligence applies the same seven core operations (`Distinguish`,
`Associate`, `Transform`, `Evaluate`, `Abstract`, `Compose`, `Recurse`) across
states, representations, operators, models, solvers, and architectures inside a
write-isolated protected evaluation kernel with guaranteed rollback.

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
