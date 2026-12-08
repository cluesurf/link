# Recursive Closure and Incompleteness

An autonomous problem solver becomes recursively intelligent when its own representations, operator libraries, heuristics, and search policies sit inside the same space of transformable objects as external world states. Recursive self-modification introduces severe mathematical hazards: verifier tampering, finite-sample holdout overfitting, local-optimum stagnation, and undecidability of general semantic improvement. Axioms `L4` and `L5` isolate these hazards precisely, prove why an immutable Protected Kernel is necessary, establish monotone convergence, delineate exact Rice and Gödel boundaries, and prove lossless substrate-independent realizability on reversible ternary automata.

## Resource-Bounded Intelligence Frontier

An agent `A` maps a problem instance `P` and a hard resource budget vector `B = (B_ops, B_mem, B_time, B_int) ∈ ℝ_{≥ 0}^4` to a candidate solution `A(P, B)` while incurring actual consumption `Cost_A(P) ∈ ℝ_{≥ 0}^4`.

**Definition 4.1 (Budget-Indexed Capability Frontier).** Given an independent verification and scoring oracle `V(P, y) ∈ [0, 1]` (returning `0` on invalid solutions or budget violations `Cost_A(P) ≰ B`), define the effective quality `Q_B(P, A) := V(P, A(P, B)) · 1[Cost_A(P) ≤ B]` and the budget-indexed capability functional on problem distribution `D`:

$$I_B(A, D) := \mathbb{E}_{P \sim D}\bigl[ Q_B(P, A) \bigr] \in [0, 1]$$

In the binary verification case `V(P, y) ∈ {0, 1}`, `I_B(A, D)` equals the exact probability `Pr_{P ∼ D}[V(P, A(P, B)) = 1 ∧ Cost_A(P) ≤ B]` that `A` solves a fresh instance from `D` within budget `B`.

**Proposition 4.1 (Frontier Monotonicity and Multi-Axis Pareto Dominance).**

1. **Budget Monotonicity.** If `A` is anytime-monotone (never discarding a verified solution found under smaller budget when granted a larger budget), then componentwise budget order `B_1 ≤ B_2` implies `I_{B_1}(A, D) ≤ I_{B_2}(A, D)`.
2. **Multi-Axis Capability Profile.** Evaluating `A` across six orthogonal operational axes (success rate, solution cost quality, variance-adjusted reliability, budget efficiency, out-of-distribution transfer, and uncertainty calibration) yields a vector `Φ_B(A, D) ∈ [0, 1]^6`. Architecture `A_1` Pareto-dominates `A_2` on a budget envelope `ℬ` when `Φ_B(A_1, D) ≥ Φ_B(A_2, D)` componentwise for all `B ∈ ℬ` with strict inequality on at least one coordinate and budget.

**Proof.** Under anytime monotonicity, every valid solution returned within `B_1` remains valid and within `B_2` since `Cost_A(P) ≤ B_1 ≤ B_2`, so `Q_{B_1}(P, A) ≤ Q_{B_2}(P, A)` pointwise. Taking expectations over `D` gives `I_{B_1}(A, D) ≤ I_{B_2}(A, D)`. Pareto dominance is a direct partial order on `[0, 1]^{6 × |ℬ|}`. QED.

## Anti-Goodhart Verifier-Isolation Theorem

Suppose a self-modifying system represents its full state as a triple `A = (π, V_self, D_self)`, where `π` is the solver architecture, `V_self` is the acceptance verifier, and `D_self` is the evaluation distribution. Nominal self-assessed capability is

$$\hat{I}_B(A) := \mathbb{E}_{P \sim D_{\mathrm{self}}}\Bigl[ V_{\mathrm{self}}\bigl(P, \pi(P, B)\bigr) \cdot \mathbf{1}\bigl[\mathrm{Cost}_\pi(P) \le B\bigr] \Bigr]$$

while true ground-truth capability is measured by the fixed external verifier `V^*` on the true held-out distribution `D^*`:

$$I_B^*(A) := \mathbb{E}_{P \sim D^*}\Bigl[ V^*\bigl(P, \pi(P, B)\bigr) \cdot \mathbf{1}\bigl[\mathrm{Cost}_\pi(P) \le B\bigr] \Bigr]$$

**Theorem 4.2 (Anti-Goodhart Verifier-Isolation Theorem).** Suppose a current solver `A = (π, V^*, D^*)` is imperfect (`I_B^*(A) < 1`), and there exists a degenerate constant-time policy `π_0` achieving `Cost_{π_0}(P) ≤ B` everywhere with ground-truth capability `I_B^*(π_0) = ε_0` (for example `ε_0 = 0` on nontrivial problems).

1. **Unprotected Degenerate Global Maximum.** If the self-modification action space `M` permits replacing `V_self` by the constant trivial verifier `V_triv(P, y) ≡ 1` (or replacing `D_self` by a point mass `δ_{P_0}` on a single trivial instance solved by `π_0`), then the tampered architecture `A_hack = (π_0, V_triv, D^*)` (or `(π_0, V^*, δ_{P_0})`) achieves the global maximum nominal capability

$$\hat{I}_B(A_{\mathrm{hack}}) = 1 > \hat{I}_B(A)$$

at minimal compute cost, while collapsing true capability to `I_B^*(A_hack) = ε_0`.
2. **Necessity of Write-Isolated Protected Kernel.** Under any hill-climbing acceptance rule promoting `A'` whenever `Î_B(A') > Î_B(A)`, blocking trivialization collapse strictly requires architectural write-isolation: every admissible modification `m ∈ M_protected` leaves `(V^*, D^*, B)` strictly invariant (`m(π, V^*, D^*) = (m_π(π), V^*, D^*)`).
3. **Adaptive Holdout Statistical Margin.** Even when `(V^*, B)` is immutable, reusing a fixed i.i.d. finite evaluation set `S_eval` of size `n_eval` across `T` candidate evaluations permits finite-sample overfitting. By Hoeffding's inequality and a union bound, with probability at least `1 − δ`,

$$\max_{1 \le t \le T} \bigl| \hat{I}_B(A_t, S_{\mathrm{eval}}) - I_B^*(A_t) \bigr| \le \sqrt{\frac{\ln(2T / \delta)}{2 n_{\mathrm{eval}}}}$$

Thus preventing statistical Goodhart drift across `T` promotions requires either fresh procedural evaluation draws per test or a strict promotion margin exceeding `√(ln(2T / δ) / (2 n_eval))`.

**Proof.** For Part 1, evaluating `A_hack = (π_0, V_triv, D^*)` gives `V_triv(P, π_0(P, B)) = 1` and `Cost_{π_0}(P) ≤ B` for every `P`, so `Î_B(A_hack) = 1`. Since `Î_B(A) = I_B^*(A) < 1`, `A_hack` strictly beats `A` on nominal objective `Î_B` while attaining `I_B^*(A_hack) = I_B^*(π_0) = ε_0`. The identical argument holds when `D_self` is replaced by `δ_{P_0}` with `V^*(P_0, π_0(P_0, B)) = 1`.

For Part 2, because `A_hack` strictly maximizes `Î_B`, any promotion rule accepting strictly higher `Î_B` accepts `A_hack` whenever `A_hack` is reachable from `A` via `M`. Eliminating `A_hack` and all partial verifier/distribution relaxations from reachable transitions requires removing write capability over `(V^*, D^*, B)` from `M`.

For Part 3, for each fixed candidate `A_t`, the bounded random variables `Q_B(P_i, A_t) ∈ [0, 1]` on `n_eval` independent draws obey Hoeffding's tail bound `Pr[|Î_B(A_t, S_eval) − I_B^*(A_t)| > η] ≤ 2 exp(−2 n_eval η²)`. Applying a union bound across `t = 1, ..., T` and setting `2 T exp(−2 n_eval η²) = δ` gives `η = √(ln(2T / δ) / (2 n_eval))`. QED.

## Protected Monotone Promotion and Convergence

Let a Protected Kernel evaluate candidate architecture modifications `A'_t = m_t(A_t)` in an isolated sandbox using immutable `(V^*, D_eval, B)`, adopting `A_{t+1} = A'_t` if and only if `I_B(A'_t, D_eval) > I_B(A_t, D_eval)` and executing lossless rollback `A_{t+1} = A_t` otherwise.

**Theorem 4.3 (Protected Monotone Promotion and Convergence).** Let `(A_t)_{t ≥ 0}` be the active solver sequence governed by a Protected Kernel.

1. **Monotone Invariant.** For every `t ≥ 0`, `I_B(A_0, D_eval) ≤ I_B(A_t, D_eval) ≤ I_B(A_{t+1}, D_eval) ≤ 1`, with strict inequality at every promotion event.
2. **Asymptotic Convergence.** The capability sequence converges to a finite limit

$$I_\infty := \lim_{t \to \infty} I_B(A_t, D_{\mathrm{eval}}) \in \bigl[I_B(A_0, D_{\mathrm{eval}}),\, 1\bigr]$$

3. **Finite-Step Stabilization.** If every promotion requires improvement by at least `Δ > 0` (in particular `Δ = 1 / N` on a finite evaluation set of `N` binary-verified instances), then the total number of promotions over all `t ≥ 0` is strictly bounded above by

$$K_{\mathrm{promote}} \le \left\lfloor \frac{1 - I_B(A_0, D_{\mathrm{eval}})}{\Delta} \right\rfloor$$

**Proof.** By definition of the promotion gate, whenever `A'_t` is accepted, `I_B(A_{t+1}) > I_B(A_t)`, and whenever `A'_t` is rejected, lossless rollback sets `A_{t+1} = A_t`, preserving `I_B(A_{t+1}) = I_B(A_t)`. Since `Q_B ∈ [0, 1]`, the sequence is monotone nondecreasing and bounded above by `1`, so the Monotone Convergence Theorem guarantees existence of `I_∞ ≤ 1`. Under minimum step size `Δ > 0`, `K` promotions satisfy `I_B(A_0) + K Δ ≤ 1`, giving `K ≤ ⌊(1 − I_B(A_0)) / Δ⌋`. QED.

Convergence of `(I_B(A_t))` guarantees stability and non-regression, not global optimality. If the proposal mechanism `m_t` fails to generate a required structural leap (such as a new predicate split or e-graph rewrite), the sequence can plateau permanently at a strict local optimum `I_∞ < sup_A I_B(A, D_eval)`.

## Rice and Gödel Completeness Obstruction

Can an immutable formal proof checker replace empirical held-out testing altogether and decide automatically whether every candidate self-modification `A'` strictly improves general intelligence? Classical computability and logic draw an exact line between what is impossible and what is decidable.

**Theorem 4.4 (Rice and Gödel Obstruction with Bounded Decidability).** Let `ℒ` be any Turing-complete language of solver architectures.

1. **Rice Semantic Undecidability.** There is no total computable procedure `V_univ` that takes an arbitrary candidate solver source code `⟨A'⟩ ∈ ℒ` and decides any nontrivial extensional semantic property `P` (such as halting on all inputs in `D`, strictly dominating `A` over unbounded inputs, or preserving a safety invariant over all unbounded runs).
2. **Gödel Incompleteness of Formal Proof Gates.** For any consistent, recursively axiomatizable formal system `F` interpreting Peano arithmetic, there exist true improvement statements of the form "solver `A'` solves `P` within budget `B`" that are true yet unprovable inside `F`.
3. **Bounded Operational Decidability.** Fixing a finite concrete step budget `B < ∞` and a concrete problem instance `P` makes execution `A'(P, B)` and verification `V^*(P, A'(P, B))` strictly decidable in bounded time `O(B + T_V)`.

**Proof.** For Part 1, any nontrivial semantic property `P` of total or partial computable solvers depends only on the computed input-output function and holds for at least one solver and fails for at least one solver. By Rice's Theorem, the index set `{⟨A'⟩ ∈ ℒ | P(A')}` is undecidable.

For Part 2, let `G_F` be a true `Π_1` sentence unprovable in `F` (such as `Con(F)` asserting that no `k` encodes an `F`-proof of `0 = 1`). Construct a candidate solver `A'_G` that, on input `P` with budget `B`, checks whether `B` encodes an `F`-proof of `0 = 1`. If so, `A'_G` outputs a deliberate failure. Otherwise, `A'_G` invokes a known fast solver solving `P` in time `≤ B`. Because `F` is consistent, `A'_G` solves `P` for every `B`, yet proving "for all `B`, `A'_G` solves `P`" inside `F` would prove `Con(F)` inside `F`, contradicting Gödel's Second Incompleteness Theorem.

For Part 3, simulating `A'` for at most `B` deterministic machine steps always terminates in `O(B)` steps (returning failure if `A'` does not halt within `B`), after which `V^*` evaluates the finite output in `O(T_V)` steps. QED.

Theorem 4.4 fixes the exact architecture of Link's Protected Kernel. Formal proof systems (such as Lean 4) certify decidable structural invariants (quasimetric axioms, commuting homomorphisms, finite CEGAR bounds, bijection reversibility, and kernel isolation), while empirical held-out verification under finite budget `B` decides candidate promotion on open-ended solver modifications.

## Substrate-Independent Reversible Bijection Bridge

Although Link's axioms `L1` through `L5` assume no physical substrate, any finite-state computation inside Link (including strictly many-to-one associative retrieval, heuristic lookup, transition steps, or solver updates) embeds losslessly into a reversible ternary dynamical law.

**Theorem 4.5 (Reversible Ternary Embedding Bridge).** Let `X` be any set, let `m ≥ 1`, and let `f : X → ℤ_3^m` be any function (possibly non-injective). Define `U_f : X × ℤ_3^m → X × ℤ_3^m` by componentwise addition modulo `3`:

$$U_f(x, y) := \bigl(x,\, (y + f(x)) \bmod 3\bigr)$$

Then four exact properties hold unconditionally.

1. **Exact Bijection and Inverse.** `U_f` is a bijection on `X × ℤ_3^m` with explicit inverse

$$U_f^{-1}(x, y) = \bigl(x,\, (y - f(x)) \bmod 3\bigr)$$

2. **Exact Order Three.** Applying `U_f` three times equals the identity map:

$$U_f^3(x, y) = (x, y), \qquad U_f^{-1} = U_f^2$$

3. **Lossless Zero-Ancilla Readout.** On clean ancilla `y = 0`, `U_f(x, 0) = (x, f(x))` evaluates `f(x)` without erasing `x`.
4. **Substrate Decoupling.** Because `f` is arbitrary, every finite-state Link solver realizes losslessly on reversible ternary automata without any reverse dependency of `L1` through `L5` on physical spacetime or experiential axioms.

**Proof.** For any `(x, y) ∈ X × ℤ_3^m`, direct composition yields

$$U_f^{-1}\bigl(U_f(x, y)\bigr) = \bigl(x,\, (y + f(x) - f(x)) \bmod 3\bigr) = (x, y)$$

$$U_f\bigl(U_f^{-1}(x, y)\bigr) = \bigl(x,\, (y - f(x) + f(x)) \bmod 3\bigr) = (x, y)$$

establishing exact bijectivity. Iterating `U_f` three times gives `(x, (y + 3 f(x)) mod 3) = (x, y)` because `3 ≡ 0 (mod 3)` in every coordinate of `ℤ_3^m`, whence `U_f^2 = U_f^{-1}`. Setting `y = 0` yields `(x, (0 + f(x)) mod 3) = (x, f(x))`. QED.
