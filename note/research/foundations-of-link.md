# Foundations of Link

Link defines intelligence directly as general problem-solving capability under bounded discrete computational resources. No linguistic competence, biological substrate, neural architecture, floating-point continuum, random number generator, or subjective experience is presupposed.

## Base Primitives

Base v2 ([00-minimal-kernel.md](../math/00-minimal-kernel.md)) rests on three strictly discrete deterministic structures, two dual structural moves, two kernel control laws, and one self-application recursion:

- A **factored discrete state** `s ∈ S ⊆ X_1 × ... × X_m` is a distinguishable finite configuration decomposed across sparse causally coupled slots.
- A **distinction** is an inequality `s_1 ≠ s_2` witnessed by an observable predicate `p ∈ P_DSL`.
- A **presented operator monoid** `(M_i, ∘, ε)` for each player `i ∈ I` (`|I| ≥ 1`) acts partially on `S`, inducing the Grothendieck action category `S ⋊ M` with exact discrete execution costs in the Lexicographic-Pareto quantale `Q = ℕ_∞ ×_lex ℕ_∞^m` (reducing to `(ℕ ∪ {∞}, ≥, +, 0)` for scalar task cost).
- Under partial observation or noisy sensing, beliefs live in the discrete Lawvere presheaf space `[S, ℕ ∪ {∞}]` of **Spohn/Tropical cost-ranked beliefs** `β` (updated via min-plus Viterbi relaxation and exact `Cost.monus` normalization, recovering `Pow(S)` at `{0, ∞}` without empty-set collapse), and solutions are finite **Contingent Policy Tree Morphisms** `π ::= stop | branch(a, { o ↦ π_o })` with exact `r`-plausible minimax cost.
- An **immutable write-isolated and readout-isolated evidence boundary `(E, B)`** evaluates pure data-encoded candidate IR inside an unbypassable integer fuel meter `B = (B_steps, B_mem, B_dl) ∈ ℕ^3`, returning graded discrete evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)` and guarding against adaptive holdout overfitting via the **1-Bit Blum-Hardt Deterministic Ladder** or single-use disjoint procedural holdout batches.

## Three Distances of a Problem Space

Link separates three exact discrete distances that do not coincide in general weighted directed graphs:

- **Structural distance `d_S(s_i, s_g)`**: direct surface or observational mismatch between states (symmetric and blind to one-way constraints).
- **Transformational distance `d_T(s_i, s_g) = d^*(s_i, s_g)`**: minimum primitive execution cost along any admissible trajectory (or minimax `r`-plausible contingent policy tree) in `ℕ ∪ {∞}`, obeying asymmetry (`d^*(x, y) ≠ d^*(y, x)`) and `∞` unreachability.
- **Computational discovery cost `d_C(A, P)`**: exact integer work `(B_steps, B_mem, B_dl)` required by a deterministic solver `A` to discover and verify a valid solution to problem `P`.

Two states can sit at `d_S = 1` while requiring `d_T ≫ 1` admissible operations, and a problem with short `d_T` can still impose large `d_C` without factored quotients `q_G`, structured quasimetrics `Φ`, and combinator compression `L`.

## Discrete Associative Retrieval and Clean-Ancilla Reversible Embedding

Inside Link's discrete base, associative retrieval operates strictly over exact integer and finite-set structures (content-addressed quotient indices, cached verified morphisms, bitmask signatures, and exact integer similarity). Continuous softmax Modern Hopfield networks (`R(q) = V softmax(β K^T q)`) and continuous Koopman spectral subspaces sit strictly outside the discrete base as optional analytic comparison adapters.

Any finite-state discrete map `f : X → ℤ_3^m` inside Link (including strictly many-to-one associative retrieval) embeds without information loss into an exact order-3 reversible ternary bijection using an `m`-trit clean ancilla register `y = 0`:

```text
U_f(x, y)   = (x, (y + f(x)) mod 3)
U_f^{-1}(x, y) = (x, (y - f(x)) mod 3)
U_f^3       = I
```

Executing `T`-step, `S`-space irreversible computations cleanly without accumulating `O(T)` garbage registers incurs Bennett reversible pebbling overhead (`O(T^{1 + ε})` steps and `O(S log T)` ancilla space), accounted strictly inside integer budget `B = (B_steps, B_mem, B_dl)`. Under a single immutable global bijection `F(x, m, w)` partitioned into fast working state `x`, medium memory `m`, and slow coupling parameters `w`, changing `w` realizes distinct effective functions without altering the global update law, while coarse observation projections generate local branching uncertainty inside globally deterministic dynamics.

## Compositional Agent State and Two Dual Moves

An evolving Base v2 agent is specified by `A = (q_G, T̂, L, Φ)` paired with meta-policy `π_meta`:

- `q_G : S → Z_1 × ... × Z_m`: factored goal-indexed quotient synthesized from compositional discrete predicate grammar `P_DSL` over observable `Event` streams (zero `predicateCatalog`, zero hidden-state peeking).
- `T̂`: explicit weighted abstract transition and discrepancy model (distinguishing white-box sound unreachability from black-box empirical models).
- `L ⊆ M`: exact integer Kraft-valid library of primitives, parameterized/recursive combinators, and certified equational representatives.
- `Φ`: structured compositional discrete quasimetrics combining `[N][K]` forward/reverse landmarks, modular cyclic coordinates `(θ(y) − θ(x)) mod m` (collapsing `C_n` from `k = n` to `k = 1` integer), and pure-integer `1`-Lipschitz max-plus networks.

Two dual structural moves reshape `(q_G, T̂, L, Φ)` online:

- **Move 1 (`Coinductive Merge / Compositional Split` on `q_G`)**: `Split` synthesizes the minimal-`DL(p)` separating predicate in `P_DSL` immediately on the first concrete contradiction (`k = 1`, with witness-pair XOR/relational fallback), terminating in `≤ |S| − 1` splits on finite `S`. `Merge` runs top-down coinductive Hopcroft / Paige-Tarjan refinement preserving `(G, dom, w)` to compute the unique minimal weighted Lawvere bisimulation `S / ∼_bisim`.
- **Move 2 (`Parameterized Compose / Stratified Equate` on `L`)**: `Compose` extracts parameterized/recursive combinators via Plotkin AST anti-unification gated by 2-competitive Deterministic Online Ski-Rental and full corpus Kraft bloat tax `(N − n) · Δc_bloat`. `Equate` strictly separates **Certified `Equate`** (exact integer E-Graph proof, safe to prune) from **Refutable `Equate`** (probe hint, never deletes primitives, invalidated on first counterexample).

## Operational Capability and Conceptual Separation

Over an explicit finite held-out problem family `F_eval`, operational intelligence under pure integer budget `B = (B_steps, B_mem, B_dl)` is the exact reduced rational ratio:

```text
I_B(A, F_eval) = |{ P ∈ F_eval | A deterministically outputs verified π within B }| / |F_eval|
```

Self-application lifts `(q_G, T̂, L, Φ)` onto meta-space `S_meta` using exact integer Bitmask Pareto frontiers (`W ≥ 2`), deterministic distinguishing challenge enumeration `G(θ)` minimizing integer frontier imbalance `|2 · passCount(P) − |F_front||`, and exact integer `do`-ablation audits (`Δ_ko`, `Δ_xfer`).

Link keeps problem-solving capability formally separate from both agent utility preferences and first-person experiential metaphysics ([0001-separation-from-vibe.md](../decision/0001-separation-from-vibe.md)), and states its proved mathematical walls upfront: the Adversarial Determinism Minimax Obstruction (`Ω(T)` regret on Matching Pennies without exogenous entropy), Levin's `DL_L ≤ log_2(B / t) − 1` tractability band, Matoušek's `Ω(n^{1/2})` `L_∞` expander lower bound, and Discrete Contraction Impossibility on separated `ℕ` spaces.
