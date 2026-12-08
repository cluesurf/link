# Complete Closure Roadmap

Six formal research areas organize the development of `@cluesurf/link` under **Base v2** ([00-minimal-kernel.md](../math/00-minimal-kernel.md)), pairing pure constructive Lean `4.35.0` proofs (`0 sorry`, `0 Classical.choice`, `0` custom axioms) with strictly discrete TypeScript and Rust/WGSL implementations and equal-budget ablation suites.

## 1. Factored Action-Game Geometry and Structured Quasimetrics

Formalize the factored weighted action-game category `(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)`, the Grothendieck action category `S ⋊ M`, the viability-collapsed Lexicographic-Pareto cost monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (lifted to minimal Pareto antichains `𝒫_↑(Q_viable)`), strict separation across `d_S < d_T < d_C`, exact Lawvere-Yoneda `Cost.monus` isometry, the Additive `L_1` Zero-Curl Obstruction, the `C_n` Tropical `L_∞` lower bound (`k · ⌊D⌋ ≥ n`), Matoušek's (1996, 1997) `L_∞` walls, and Structured Compositional Quasimetrics `Φ` (`[N][K]` forward/reverse landmarks, modular cyclic coordinates `(θ(y) − θ(x)) mod m`, and planned pure-integer `1`-Lipschitz max-plus networks).

- **Closed in Base v2**: constructive Lean proofs of exact `Cost.monus` adjunction, Yoneda lower bound and attainment, `L_1` zero-curl, `C_n` `k · ⌊D⌋ ≥ n`, `d_S < d_T < d_C`, guarded `Cost32` overflow-free arithmetic, and deterministic TS/Rust/WGSL engines with bit-exact parity.
- **Open obligations**: tight polylogarithmic compositional dimension bounds for Cayley graphs and factored planning spaces (Open Problem 6) and native `wgpu` dynamic landmark refinement at `N ≥ 10^6`.

## 2. Spohn Ranked Beliefs and Contingent Policy Trees

Formalize discrete primitive-action transition and observation discrepancy kernels `τ : S × A × S → Cost` and `λ : S × A × O → Cost`, min-plus Viterbi filtering normalized by guarded `Cost.monus` (`β ∈ [S_disc, Cost]`), exact recovery of `Pow(S)` at `{0, ∞}`, non-collapse under bounded sensor bit flips, and **Contingent Policy Tree Morphisms** `π ::= stop | branch(a, { o ↦ π_o })` with non-vacuous `r`-plausible minimax cost `c_r(π, β)` solving active-sensing POMDPs (Two-Curtain and occluded multi-object worlds).

- **Closed in Base v2**: constructive Lean formalization of Spohn ranked beliefs and contingent policy tree soundness, plus sparse per-action CSR belief kernels in Rust/WGSL and noisy multi-object verification suites.
- **Open obligations**: quantitative stability bounds linking sensor fault rate `η`, plausibility radius `r`, planning horizon `H`, and `P_DSL` split false-positive rate (Open Problem 5).

## 3. Factored Weighted Bisimulation and Compositional `P_DSL` CEGAR

Formalize goal-indexed factored quotients `q_G : S → Z_1 × ... × Z_m` in `Part(S)`, weighted Lawvere bisimulation preserving `(G, dom, w)`, **top-down coinductive Moore partition refinement** (`O(|M||S|^2)`, matching the Hopcroft / Paige-Tarjan greatest fixed point and resolving the 4-state paired 2-cycle counterexample), white-box symbolic vs black-box empirical `P_DSL` CEGAR splitting (relational comparators, spatial stencils, integer aggregates, temporal latches, XOR witness-pair fallback), **Discrete Contraction Impossibility** on separated `ℕ` spaces, and exact integer cross-multiplied `ℚ_≥0` contraction bounds `q^H e_H (q − p) ≤ δ q (q^H − p^H)`.

- **Closed in Base v2**: constructive Lean proofs of weighted bisimulation, coinductive Moore refinement, finite CEGAR split termination, discrete Gronwall + rational cross-multiplied contraction, plus zero-catalog XOR and `64 × 64` multi-object suites.
- **Open obligations**: joint representation-and-quasimetric sample complexity without an equivalence oracle (Open Problem 1) and graph-theoretic conditions guaranteeing macro contraction `L_k < L_F^k` (Open Problem 7).

## 4. Bi-Cost Combinator Libraries and Stratified E-Graph Rewriting

Formalize strictly additive costs on `Path(G)` vs sub-additive costs on `Path(G) / ∼`, exact integer prefix-free Kraft weights (`Σ 2^{W_bits − ℓ(e)} + 2^{W_bits − ℓ(⊥)} ≤ 2^{W_bits}`), full corpus non-use bloat tax `(N − n) · Δc_bloat`, **2-Competitive Deterministic Online Ski-Rental**, genuine Plotkin AST anti-unification for parameterized/recursive combinators, strict search-unit separation (`g_exec + h_q` vs `DL_L`), and **Stratified Certified vs Refutable `Equate`** via bounded integer E-Graphs.

- **Closed in Base v2**: constructive Lean proofs of acyclic multi-macro DAG cost invariance, Kraft bloat accounting, integer E-Graph congruence soundness, plus 15-state probe-collision and adversarial Ski-Rental verification suites.
- **Open obligations**: dynamic online library eviction under distribution shift (Open Problem 4), compute splits between E-Graph saturation and heuristic search (Open Problem 8), and directed Gromov-Hausdorff cross-domain transfer bounds (Open Problem 9).

## 5. Protected Recursive Closure and Adaptive Holdout Isolation

Formalize pure integer multi-resource budgets `B = (B_steps, B_mem, B_dl)` (zero wall-clock gating), graded discrete evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)`, pure data-encoded fuel-metered sandboxes, write-channel and readout-channel isolation via the **1-Bit Blum-Hardt Deterministic Ladder** (`(T + 1)^K` transcripts, `n_eval = O((ln T) / ε^3)`) or single-use disjoint procedural holdout batches, exact Bitmask Pareto stepping-stone frontiers (`W ≥ 2`), deterministic `G(θ)` co-evolution minimizing integer split imbalance `|2 · passCount(P) − |F_front||`, exact integer `do`-ablation audits, Rice undecidability, `∀ B` Gödel incompleteness, and finite adaptive No-Free-Lunch conservation.

- **Closed in Base v2**: constructive Lean proofs of non-interference kernel isolation, holdout-overfitting obstruction, Bitmask Pareto specialist survival, adaptive query-tree NFL, plus `T = 500` adaptive attack tests.
- **Open obligations**: coupled curriculum scheduling complexity (Open Problem 2), phase transitions for non-stagnation (Open Problem 3), and procedural generator complexity bounds under unbounded self-modification (Open Problem 10).

## 6. Kernel Control Laws and Multi-Agent Limits

Formalize the **Two Kernel Control Laws** (Viability-Kernel Admissibility Gate `Win(G_viable)` and `Win_bel(G_viable)` via viability-collapsed Lexicographic-Pareto `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` and Pareto antichains `𝒫_↑(Q_viable)`, plus Budget-Normalized Marginal Return `ΔI_B / ΔB` and immediate `k = 1` split), bounded Level-`k` ranked-belief Theory of Mind, stake-weighted trust calibration and individually rational cooperation, the **Adversarial Determinism Minimax Obstruction** (`Ω(T)` regret on Matching Pennies without exogenous entropy), and clean-ancilla reversible ternary embedding `U_f^3 = I` with Bennett pebbling metered inside `B`.

- **Closed in Base v2**: constructive Lean proofs of `U_f` bijectivity, order `3`, fixed-law tripartite dynamics, and the Adversarial Determinism Minimax Obstruction, plus multi-hazard control tests (cliff-edge bridge, consumable key, burning room) against equal-budget rational baselines.
- **Open obligations**: large-scale real-world coding (`lake`, `cargo`, `tsc`), multimodal control, and community `.link` capability bundle merging.
