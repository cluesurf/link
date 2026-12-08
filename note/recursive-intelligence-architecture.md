# Recursive Intelligence Architecture and Gap Closure

This document specifies the substrate-independent recursive intelligence architecture for `@cluesurf/link` under **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)).

Link treats **intelligence as resource-bounded problem-solving capability** and remains architecturally decoupled from physical spacetime substrates and experiential metaphysics ([0001-separation-from-vibe.md](decision/0001-separation-from-vibe.md)). Any physical substrate enters strictly as an optional lower-layer reversible realization target (`U_f(x, y) = (x, (y + f(x)) mod 3)` with Bennett pebbling metered inside `B`), never as a dependency of the intelligence calculus.

## 1. Foundational Gap Closures

Twelve conceptual gaps from naive search or continuous prediction formulations are closed upfront as Base v2 invariants:

1. **Factored Weighted Action-Game Category**: a problem is never a bare state pair `(s_0, s_g)`. It sits inside `W = (S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)` paired with initial Spohn ranked belief `β_0 ∈ [S_disc, Cost]`, goal predicate `G : S → {0, 1}`, constraints `C`, viability-collapsed Lexicographic-Pareto cost monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (lifted to minimal Pareto antichains `𝒫_↑(Q_viable)` for multi-objective planning), pure integer multi-resource budget `B = (B_steps, B_mem, B_dl) ∈ ℕ^3` (zero wall-clock gating), and an independent graded evidence boundary `E(β_0, π, G) → (falsified, residualCost, mdlBits)`.
2. **Paths and Contingent Policy Trees**: under full observation (`|I| = 1`, deterministic sensing), a solution is an admissible path word `γ ∈ M*` reaching `G` with all constraints preserved. Under partial observation, sensor faults, or multi-agent play, a solution is a finite **Contingent Policy Tree Morphism** `π ::= stop | branch(a, { o ↦ π_o })` with exact non-vacuous `r`-plausible minimax cost `c_r(π, β)` evaluated over unnormalized `B_r(β̃'_o) ≠ ∅`.
3. **Counterfactual Branching vs Deterministic Realization**: a globally reversible physical law `X_{t+1} = F(X_t)` never branches microscopically. Local branching uncertainty arises inside an embedded agent's Spohn ranked belief `β` over unobserved degrees of freedom and counterfactual `do(a)` interventions.
4. **Structured Asymmetric Quasimetrics**: Euclidean embeddings are symmetric and blind to one-way traps, additive `L_1` potential sums fail on every directed `m`-cycle (`m ≥ 3`) by the Zero-Curl Obstruction (Theorem 1.2), and flat Tropical `L_∞` tables hit `k · ⌊D⌋ ≥ n` on `C_n` (Theorem 1.3) and Matoušek's `Ω(n^{1/2} / log n)` `C_4`-free (1996) and `n^{c(d, λ_2)/D}` expander (1997) `L_∞` walls. Base v2 uses **Structured Compositional Discrete Quasimetrics `Φ`**: forward + reverse `[N][K]` node-major landmarks, modular cyclic coordinates `(θ(y) − θ(x)) mod m` (`k = 1` on `C_n`), and pure-integer `1`-Lipschitz tropical max-plus networks over `ℕ ∪ {∞}`.
5. **Three Distinct Shortcut Classes and Stratified Equate**: adding a combinator `m = a_k ∘ ... ∘ a_1` lowers search depth and prefix-free description length `DL_L` (governed by 2-competitive Deterministic Online Ski-Rental and full corpus Kraft bloat tax `(N − n) · Δc_bloat`) while leaving true primitive execution cost `C_exec` strictly invariant. Genuine execution shortcuts (`C_exec(γ') < C_exec(γ)`) require **Certified `Equate`** (globally proved algebraic congruence via bounded integer E-Graphs), strictly separated from **Refutable `Equate`** hints that never delete primitive operators.
6. **Observation vs Intervention**: passive co-occurrence stays distinct from surgical counterfactual interventions (`Δ_ko`, `Δ_ki^{src}`, `Δ_ki^{tgt}`) over discrete architectural switches.
7. **Factored Weighted Abstraction and Coinductive Refinement**: goal-indexed factored quotients `q_G : S → Z_1 × ... × Z_m` synthesize predicates strictly in ascending `DL(p)` over `P_DSL` (zero `predicateCatalog`, zero hidden-state peeking), refine immediately on the first concrete contradiction (`k = 1`), and coarsen via **top-down coinductive Moore partition refinement** (`O(|M||S|^2)`, matching the Hopcroft / Paige-Tarjan greatest fixed point) preserving `(G, dom, w)`.
8. **Failure as Structured Knowledge**: every concrete contradiction, viability boundary hit, or model surprise (`min_u β_tilde'(u)` spike) triggers immediate `P_DSL` refinement or `T̂` revision rather than being discarded.
9. **Multi-Resource Exact Rational Frontier**: intelligence is measured on disjoint held-out problem families `F_eval` as exact reduced rational `I_B(A, F_eval) ∈ ℚ ∩ [0, 1]` under pure integer budget `B = (B_steps, B_mem, B_dl)` (blocking lookup-table memorization), paired with exact integer Bitmask Pareto dominance `(solvedCount, −totalSteps, −libraryDL, solvedBitmask)`.
10. **Recursive Transformation Closure**: states, factored quotients `q_G`, transition models `T̂`, combinator libraries `L`, quasimetrics `Φ`, and solver policies sit inside one pure data-encoded discrete `Artifact` universe with explicit provenance and immutable `Map`/`Set` snapshots.
11. **Write-Isolated and Readout-Isolated Protected Kernel**: self-modification executes pure data-encoded candidate IR inside an unbypassable fuel-metered sandbox leaving `(E^*, F_eval, B)` immutable, blocking adaptive holdout overfitting via the **1-Bit Blum-Hardt Deterministic Ladder** (`(T + 1)^K` transcripts) or single-use disjoint procedural holdout batches.
12. **Explicit Scope Boundaries**: Link separates problem-solving capability from subjective valence, and explicitly states the Adversarial Determinism Minimax Obstruction (`Ω(T)` regret on simultaneous indivisible zero-sum games without exogenous entropy), Levin's `DL_L ≤ log_2(B / t) − 1` regime, and Discrete Contraction Impossibility on separated `ℕ` spaces.

## 2. Seven Base Operations and Compositional Agent Objects

Every subsystem in `deck/link/` realizes seven strictly discrete deterministic operations over the artifact universe:

`Distinguish -> Associate -> Transform -> Evaluate -> Abstract -> Compose -> Recurse`

Coupled across four canonical Base v2 agent structures `A = (q_G, T̂, L, Φ)` plus meta-policy `π_meta`:

| Object | Signature | Role in Base v2 |
| --- | --- | --- |
| `q_G` | `S → Z_1 × ... × Z_m` | Factored goal-indexed quotient over compositional `P_DSL`, refined by immediate `k = 1` `Split` and top-down coinductive Moore `Merge` |
| `T̂` | `Z × M → (Z, τ, w)` | Explicit weighted abstract transition and discrepancy model (white-box sound vs black-box empirical) |
| `L` | `L ⊆ M` | Exact integer Kraft-valid parameterized/recursive combinator library (Plotkin `Compose` + Stratified `Equate`) |
| `Φ` | `Z × Z → ℕ ∪ {∞}` | Structured compositional discrete quasimetrics (`[N][K]` forward/reverse landmarks, modular `(θ(y) − θ(x)) mod m`, integer max-plus nets) |
| `β, π` | `[S_disc, Cost]`, AND-OR trees | Spohn cost-ranked beliefs and contingent policy tree morphisms under noise and partial observation |
| `(E, B)` | Immutable kernel | Fuel-metered sandbox, graded evidence `E`, integer budget `(B_steps, B_mem, B_dl)`, 1-bit Blum-Hardt Ladder |

## 3. Five Discrete Compressions

Intelligence growth is tracked across five measurable discrete compressions:

1. **State compression**: collapsing concrete factored configurations to minimal weighted Lawvere bisimulations `S / ∼_bisim` via top-down coinductive Moore partition refinement and `P_DSL` splitting.
2. **Path compression**: promoting recurring AST subtrees into parameterized/recursive combinators via Plotkin anti-unification under 2-competitive Ski-Rental and integer Kraft bloat accounting.
3. **Law compression**: certifying global algebraic congruences via bounded integer E-Graphs (`Certified Equate`) and discovering discrete sensorimotor group symmetries (`SE(2)`, `SE(3)`, cyclic groups).
4. **Problem compression**: indexing solved instances across domains by equivariant quotient skeletons `g ∘ φ = φ ∘ f` rather than surface syntax.
5. **Solver compression**: evolving `(q_G, T̂, L, Φ, π_meta)` over Bitmask Pareto stepping-stone frontiers (`W ≥ 2`) with deterministic `G(θ)` co-evolution and exact integer `do`-ablation audits.

## 4. Machine-Checked Formal Invariants

Foundational mathematical guarantees are verified in pure constructive Lean `4.35.0` (`0 sorry`, `0 Classical.choice`, `0` custom axioms) under `code/proof/Link/`:

1. Exact Lawvere-Yoneda `Cost.monus` adjunction, `L_1` Zero-Curl Obstruction, and Tropical `L_∞` universality plus the `C_n` `k · ⌊D⌋ ≥ n` lower bound.
2. Spohn cost-ranked belief non-collapse, `Pow(S)` recovery at `{0, ∞}`, contingent policy tree soundness, and the Adversarial Determinism Minimax Obstruction.
3. Guarded `Cost32` overflow-free arithmetic bridging Lean theorems directly to Rust and WGSL kernels.
4. Top-down coinductive Moore bisimulation preserving `(G, dom, w)` and finite CEGAR split termination (`≤ |S| − 1`).
5. Acyclic multi-macro DAG invariance, integer Kraft bloat accounting, exact-integer E-Graph congruence soundness, and exact integer cross-multiplied `ℚ_≥0` contraction bounds.
6. Bitmask Pareto specialist protection, finite adaptive No-Free-Lunch conservation, non-interference kernel isolation, and clean-ancilla reversible ternary bijection `U_f^3 = I`.

## 5. Ground-Truth Benchmark Universe and Equal-Budget Ablations

Every capability claim requires deterministic verification on held-out procedural environments against equal-budget domain-agnostic baselines (`GreedySurfaceBaseline`, `SymmetricL1Baseline`) and surgical knockout mutants:

- **Directed Asymmetric Cycles (`C_n`) and Weighted Graphs** (validating zero-curl `L_∞` and `k = 1` modular coordinates vs `SymmetricL1Baseline`).
- **Noisy Multi-Object `64 × 64` Occluded Worlds and Two-Curtain Active Sensing** (validating factored `q_G`, Spohn ranked beliefs `β`, and contingent policy trees `π` under bit-flip noise).
- **Zero-Catalog XOR and Relational Key-Door Worlds** (validating `P_DSL` synthesis without hidden-state peeking or `predicateCatalog`, plus paired 2-cycle top-down coinductive Moore convergence).
- **Recursive Planning and Equational Rewriting** (validating Plotkin AST anti-unification, 2-competitive Ski-Rental, and 15-state probe-collision Stratified `Equate` soundness).
- **Adaptive Holdout Attack Suites (`T = 250`)** (validating 1-bit Blum-Hardt Ladder readout isolation vs leaking holdout baselines).
