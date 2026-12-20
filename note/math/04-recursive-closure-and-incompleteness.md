# Recursive Closure and Incompleteness

An autonomous problem solver becomes recursively intelligent when its own representations, operator libraries, heuristics, and search policies sit inside the same discrete space of transformable objects as external world states. Recursive self-modification introduces severe mathematical hazards: verifier tampering, adaptive holdout overfitting, local-optimum stagnation, undecidability of general semantic improvement, and deterministic exploitability in simultaneous adversarial games. Axioms `L4` and `L5` isolate every hazard precisely, prove write-channel and readout-channel isolation via the Blum-Hardt 1-bit Deterministic Ladder, establish monotone convergence, delineate exact Rice and `∀ B` Gödel boundaries, account for Bennett pebbling in clean-ancilla reversible embeddings, and state the Adversarial Determinism Minimax Obstruction explicitly.

## Multi-Resource Integer Budget and Graded Evidence

In the formal isolation contract of Axiom `L4` and Axiom `L5`, an agent `A` executes as a pure data-encoded intermediate representation (`DiscreteCandidateIr` / `Expr`) inside a fuel-metered and memory-metered VM with zero host write handles under a strictly discrete integer multi-resource budget vector:

$$B = (B_{\mathrm{steps}},\, B_{\mathrm{mem}},\, B_{\mathrm{dl}}) \in \mathbb{N}^3$$

counting primitive execution steps `B_steps`, peak memory cells `B_mem`, and agent description length `B_dl`. Wall-clock timestamps never gate termination or scoring, preserving 100% deterministic reproducibility, while finite `(B_mem, B_dl)` bounds structurally block degenerate lookup-table memorization. Note the architectural boundary in software realizations: the reference TypeScript `ImmutableBoundary` and `ProtectedKernel` enforce cooperative same-realm isolation (ECMAScript `#private` verifier fields, deep immutable snapshot cloning, and `createFuelMeteredStep` transition metering), whereas isolating arbitrary untrusted native or JavaScript closures against infinite local loops or host-realm tampering requires an out-of-process WASM or OS/VM sandbox outside the library core.

**Definition 4.1 (Graded Evidence Boundary and Exact Rational Capability Frontier).** Given an independent graded discrete evidence boundary

$$E(\beta_0, \pi, G) \to \bigl(\mathrm{falsified} : \mathrm{Bool},\; \mathrm{residualCost} : \mathbb{N} \cup \{\infty\},\; \mathrm{mdlBits} : \mathbb{N}\bigr)$$

a formal witness passes (`V(P, π) = 1`) if and only if `¬falsified ∧ residualCost = 0` within `Cost_A(P) ≤ B` (componentwise in `ℕ^3`). Over an explicit finite held-out problem family `F`, the deterministic budget-indexed capability frontier is the exact reduced rational ratio:

$$I_B(A, F) := \frac{\bigl|\{ P \in F \mid V(P, A(P, B)) = 1 \land \mathrm{Cost}_A(P) \le B \}\bigr|}{|F|} \in \mathbb{Q} \cap [0, 1]$$

In open empirical domains lacking binary formal witnesses, `E` evaluates Popperian falsification (`falsified`) and held-out discrete predictive description length (`mdlBits`) strictly within `B`.

**Proposition 4.1 (Frontier Monotonicity and Exact Discrete Pareto Orders).**

1. **Budget Monotonicity.** If `A` is anytime-monotone (never discarding a verified solution discovered under a smaller budget when granted a larger budget), then componentwise order `B_1 ≤ B_2` in `ℕ^3` implies exact rational monotonicity `I_{B_1}(A, F) ≤ I_{B_2}(A, F)`.
2. **Lexicographic-Pareto and Bitmask Pareto Orders.** Agent control and evolutionary selection operate strictly over exact integer partial orders without floating-point composites:
   - Control costs live in the viability-collapsed Lexicographic-Pareto cost monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (collapsing all `viability = ∞` outcomes to a single absorbing top `⊤` so addition remains order-monotone, and lifting to upward-closed Pareto antichains `𝒫_↑(Q_viable)` under union and Minkowski sum for multi-objective shortest-path enrichment).
   - Meta-frontier dominance compares exact integer Bitmask Pareto vectors:

$$\Phi_B(A, F) = \bigl(\mathrm{solvedCount},\; -\mathrm{totalSteps},\; -\mathrm{libraryDL},\; \mathrm{solvedBitmask}\bigr)$$

where two agents solving distinct task subsets (`(mask_1 ∧ ¬mask_2) ≠ 0` and `(mask_2 ∧ ¬mask_1) ≠ 0`) are mutually non-dominated, protecting unique-bit specialists and zero-immediate-gain stepping stones.

**Proof.** Under anytime monotonicity, every instance `P ∈ F` verified within `B_1` remains verified within `B_2 ≥ B_1`, so the solved subset at `B_1` is a subset of the solved subset at `B_2`, yielding `I_{B_1}(A, F) ≤ I_{B_2}(A, F)`. Componentwise integer comparison paired with subset inclusion on `solvedBitmask` defines a strict partial order on finite tuples. QED.

## Write-Isolation and Readout-Isolation (Blum-Hardt Deterministic Ladder)

Suppose a self-modifying system stores its state as `(π, E_self, F_self)`, where `π` is the solver architecture, `E_self` is the acceptance verifier, and `F_self` is the evaluation family. Nominal self-assessed capability `Î_B(A)` evaluates `π` under `(E_self, F_self)`, whereas true capability `I_B^*(A)` evaluates `π` under the fixed external boundary `E^*` on the true unseen problem distribution `D^*`.

Reusing a fixed finite holdout set `F_eval` of size `n_eval` across `T` **adaptive** self-modification rounds breaks the classical non-adaptive Hoeffding union bound: because candidate `A_t` depends on earlier evaluations against `F_eval`, leaking scalar scores `Î_B(A_t, F_eval)` or per-task outcome bitmasks allows a deterministic optimizer to fit `F_eval` to `Ω(1)` generalization error (`100%` holdout, `50%` true test) in `T = O(n_eval)` rounds even when `E^*` is strictly write-isolated. Closing adaptive holdout overfitting without introducing randomness requires **Readout-Channel Isolation** via the **Blum-Hardt Deterministic 1-Bit Ladder**.

**Theorem 4.2 (Anti-Goodhart Isolation and Blum-Hardt 1-Bit Deterministic Ladder).** Suppose current solver `A = (π, E^*, F_eval)` is imperfect (`I_B^*(A) < 1`), and there exists a degenerate constant-time policy `π_0` satisfying `Cost_{π_0}(P) ≤ B` everywhere with ground-truth capability `I_B^*(π_0) = ε_0 < I_B^*(A)`.

1. **Unprotected Degenerate Global Maximum.** If the modification action space `M` permits replacing `E_self` by the constant accepting verifier `E_triv ≡ (false, 0, 0)` (or replacing `F_self` by a single trivial instance `{P_0}` solved by `π_0`), then `A_hack = (π_0, E_triv, F_eval)` achieves nominal capability `Î_B(A_hack) = 1 > Î_B(A)` at minimal cost while collapsing true capability to `I_B^*(A_hack) = ε_0`.
2. **Necessity of Write-Channel Isolation.** Under any promotion rule accepting `A'` whenever `Î_B(A') > Î_B(A) + Δ` (`Δ ≥ 0`), blocking Goodhart collapse strictly requires architectural write-isolation: every admissible modification `m ∈ M_protected` executes pure data-encoded candidate IR inside a fuel-metered and memory-metered VM (with cooperative same-realm `#private` guards in reference TypeScript or out-of-process WASM/VM isolation for untrusted code) leaving `(E^*, F_eval, B)` strictly immutable.
3. **Readout-Channel Isolation via the 1-Bit Blum-Hardt Deterministic Ladder.** Assume three explicit statistical and architectural preconditions: (i) `F_eval` is an external i.i.d. draw of `n_eval` instances from `D^*`, (ii) the initial champion `A_0` and deterministic proposal rule are independent of `F_eval` prior to round `1`, and (iii) per-instance evaluation `V(P, A_t(P, B))` is stateless across instances `P ∈ F_eval` within each round (zero cross-instance state leakage). Suppose across `T` adaptive deterministic modification rounds the Protected Kernel enforces **strict 1-bit ladder readout**: it suppresses `Î_B(A'_t, F_eval)` and all per-task outcomes on every rejected candidate, returning strictly `1` bit `promoted_t ∈ {0, 1}` where `promoted_t = 1` if and only if

$$\hat{I}_B(A'_t, F_{\mathrm{eval}}) > \hat{I}_B(A_{\mathrm{champ}}, F_{\mathrm{eval}}) + \Delta$$

for fixed rational promotion margin `Δ > 0` (matching `Link.RecursiveKernel`, `ImmutableBoundary`, and `ProtectedKernel` strict `ratioGt`, while integer-count Rust and browser harnesses using `>=` with integer `ladder_margin = 1` enforce strict improvement by at least `1` solved task and satisfy the same `⌊1 / Δ⌋` cap). Then at most `K ≤ ⌊1 / Δ⌋` promotions occur across all `T` rounds, the total number of distinct deterministic adaptive transcripts reachable across all possible realizations of `F_eval` is at most `(T + 1)^K`, and with probability at least `1 − δ` over the draw of `F_eval`, every candidate `A_t` (`1 ≤ t ≤ T`) generated during the adaptive run obeys:

$$\max_{1 \le t \le T} \bigl| \hat{I}_B(A_t, F_{\mathrm{eval}}) - I_B^{\ast}(A_t) \bigr| \le \eta := \sqrt{\frac{K \ln(T + 1) + \ln(2T / \delta)}{2 n_{\mathrm{eval}}}}$$

Separating Ladder suboptimality tolerance `Δ` (missed true gains smaller than `Δ`) from empirical estimation error `η`, achieving total error tolerance `ε = Δ + η` (for instance `Δ = ε / 2` so `K = O(1 / ε)` and `η = ε / 2`) requires holdout sample size:

$$n_{\mathrm{eval}} = O\left(\frac{\ln T}{\varepsilon^3} + \frac{\ln(1 / \delta)}{\varepsilon^2}\right)$$

with **zero PRNGs and zero Differential Privacy noise**. Equivalently, when an external procedural generator supplies **single-use disjoint holdout batches** `F_1, F_2, ...` (retiring each batch permanently after one gate), each batch is fresh and non-adaptive with zero cumulative transcript leakage.

**Proof.** Parts 1 and 2 follow directly because `A_hack` attains the strict maximum `Î_B = 1` whenever write access to `(E^*, F_eval, B)` is reachable.

For Part 3, because `Î_B ∈ [0, 1]` and every promotion raises the champion score by at least `Δ > 0`, the total count `k` of `promoted_t = 1` events in `{1, ..., T}` satisfies `k Δ ≤ 1`, hence `k ≤ K := ⌊1 / Δ⌋`. Because the agent proposal loop is 100% deterministic, independent of `F_eval` at `A_0`, and receives only the binary transcript `b = (promoted_1, ..., promoted_T) ∈ {0, 1}^T` with Hamming weight `|b|_1 ≤ K`, the set `𝒯` of all possible transcripts has cardinality

$$|\mathcal{T}| = \sum_{j=0}^{K} \binom{T}{j} \le (T + 1)^K$$

Each fixed transcript prefix `b_{<t} ∈ {0, 1}^{t−1}` of Hamming weight at most `K` deterministically fixes a single data-independent candidate architecture `A(b_{<t})` before observing `F_eval`. Thus the union of all candidates that could ever be queried at step `t` across all possible datasets has cardinality at most `(T + 1)^K`, and across all `T` rounds at most `T (T + 1)^K` distinct fixed hypotheses exist. By i.i.d. sampling of `F_eval` and stateless per-instance evaluation, the per-instance indicators `V(P, A(P, B)) ∈ {0, 1}` are independent Bernoulli variables for each fixed hypothesis `A`, so Hoeffding's inequality gives `Pr[|Î_B(A, F_eval) − I_B^*(A)| > η] ≤ 2 exp(−2 n_eval η²)`. Applying a union bound over all `≤ T (T + 1)^K` fixed transcript-indexed hypotheses and setting `2 T (T + 1)^K exp(−2 n_eval η²) = δ` yields

$$\eta = \sqrt{\frac{K \ln(T + 1) + \ln(2T / \delta)}{2 n_{\mathrm{eval}}}}$$

Solving for `n_eval` gives `n_eval = (K ln(T + 1) + ln(2 T / δ)) / (2 η²)`. Setting `Δ = ε / 2` (`K ≤ 2 / ε`) and `η = ε / 2` yields `n_eval = O((ln T) / ε^3 + ln(1 / δ) / ε^2)`. QED.

## Protected Monotone Promotion and Stabilization

Let the Protected Kernel evaluate candidate IR `A'_t = m_t(A_t)` in the isolated fuel-metered sandbox under `(E^*, F_eval, B)`, promoting `A_{t+1} = A'_t` only when `I_B(A'_t, F_eval) > I_B(A_t, F_eval) + Δ` for fixed `Δ > 0` (matching strict `ratioGt` in `Link.RecursiveKernel`, `ImmutableBoundary`, and `ProtectedKernel`, while integer-count Rust and browser harnesses using `>=` with integer `ladder_margin = 1` enforce strict improvement by at least `1` solved task) and rolling back losslessly to `A_{t+1} = A_t` otherwise.

**Theorem 4.3 (Protected Monotone Promotion and Finite Stabilization).** Along any active champion sequence `(A_t)_{t ≥ 0}` governed by the Protected Kernel:

1. **Monotone Invariant.** For every `t ≥ 0`, `I_B(A_0, F_eval) ≤ I_B(A_t, F_eval) ≤ I_B(A_{t+1}, F_eval) ≤ 1`, with strict increase at least `Δ_eff = max(Δ, 1 / |F_eval|)` at every promotion.
2. **Exact Finite-Step Stabilization.** On a finite holdout family of size `N = |F_eval|` with margin `Δ ≥ 0` (effective minimum step `Δ_eff = max(Δ, 1 / N)`), the total number of promotions over all `t ≥ 0` is strictly bounded above by:

$$K_{\mathrm{promote}} \le \left\lfloor \frac{1 - I_B(A_0, F_{\mathrm{eval}})}{\Delta_{\mathrm{eff}}} \right\rfloor$$

**Proof.** Every rejection executes lossless rollback (`I_B(A_{t+1}) = I_B(A_t)`), while every promotion advances `I_B` by at least `Δ_eff` inside `[0, 1]`. Hence `K_promote` promotions satisfy `I_B(A_0) + K_promote · Δ_eff ≤ 1`, giving the stated integer bound. QED.

Stabilization guarantees non-regression, not global optimality: if proposal moves fail to construct a required structural leap, the sequence plateaus at a strict local optimum `I_∞ < sup_A I_B(A, F_eval)`.

## Rice Undecidability and Universally Quantified Gödel Obstruction

Can a formal proof checker completely replace empirical held-out verification for open-ended self-modification? Computability theory and arithmetic logic draw a sharp boundary.

**Theorem 4.4 (Rice Undecidability, `∀ B` Gödel Incompleteness, and Bounded Decidability).** Let `ℒ` be any Turing-complete language of discrete solver architectures.

1. **Rice Semantic Undecidability.** No total computable procedure `V_univ` takes an arbitrary solver program `⟨A'⟩ ∈ ℒ` and decides any nontrivial extensional semantic property `P` (such as halting across all inputs, dominating `A` over unbounded budgets, or preserving an invariant across unbounded runs).
2. **Universally Quantified (`∀ B`) Gödel Incompleteness of Formal Proof Gates.** For any consistent, recursively axiomatizable formal system `F` interpreting Peano arithmetic (`PA`) (with a PTIME-checkable proof predicate, directly or via Craig's trick re-axiomatization), there exists a concrete problem `P` (or infinite problem family `{P_n}_{n ∈ ℕ}`) and a solver `A'_G ∈ ℒ` such that under memory budgets scaling as `B_mem = Ω(poly(log B_steps))` (and fixed `B_dl ≥ DL(A'_G)`), the universally quantified `Π_1` improvement statement:

$$\forall B_{\mathrm{steps}} \in \mathbb{N},\quad \bigl(\text{if } B_{\mathrm{steps}} \ge B_0 \text{ then } A'_G \text{ solves } P \text{ within budget } (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}})\bigr)$$

is **true in standard arithmetic yet unprovable inside `F`**. (By contrast, for any single fixed concrete pair `(P, B)`, the bounded execution statement `"A' solves P within fixed budget B"` is a bounded `Δ_0` sentence and IS provable in `PA` whenever true by finite trace verification.)
3. **Bounded Operational Decidability.** Fixing any concrete finite budget `B = (B_steps, B_mem, B_dl) ∈ ℕ^3` and concrete instance `P` makes fuel-metered execution `A'(P, B)` and evidence checking `E^*(P, A'(P, B))` strictly decidable in bounded time `O(B_steps + T_E)`.

**Proof.** Part 1 is immediate by Rice's Theorem since `P` is a nontrivial extensional property of computable functions.

For Part 2, assume `F` has a PTIME-checkable proof-checking relation `Proof_F(k, ⌜φ⌝)` (for an arbitrary recursively enumerable axiomatization, pass first to its equivalent Craig's-trick PTIME-checkable re-axiomatization preserving all theorems and `Con(F)`), represented in `F` via standard Hilbert-Bernays-Löb derivability and representability conditions, and let `Con(F)` be the canonical true `Π_1` sentence asserting `∀ k ∈ ℕ, ¬Proof_F(k, ⌜0 = 1⌝)`. Fix a concrete problem `P` solved by a known fast solver `A_fast` within fixed budget `(B_fast, M_fast, DL_fast)`. Checking whether a natural number `B_steps` (of binary length `|B_steps| = ⌊log_2 B_steps⌋ + 1`) encodes a valid `F`-proof of `0 = 1` takes `O(poly(|B_steps|)) = O(poly(log B_steps))` deterministic steps and `O(poly(log B_steps))` memory cells, so under `B_mem = Ω(poly(log B_steps))` there exists a fixed threshold `B_0 ≥ 2 B_fast` above which `poly(|B_steps|) + B_fast ≤ B_steps` for every `B_steps ≥ B_0`. Construct solver `A'_G` which, when invoked on `(P, B)` with step budget `B_steps ≥ B_0`, first runs the `O(poly(|B_steps|))` proof verifier for `Proof_F(B_steps, ⌜0 = 1⌝)`. If `Proof_F(B_steps, ⌜0 = 1⌝)` holds, `A'_G` deliberately returns failure. Otherwise `A'_G` runs `A_fast` inside the remaining budget and returns the verified solution. Because `F` is consistent, `¬Proof_F(B_steps, ⌜0 = 1⌝)` holds for every `B_steps ∈ ℕ`, so the universally quantified `Π_1` statement `"∀ B_steps ≥ B_0, A'_G solves P within B"` is true. Yet proving `"∀ B_steps ≥ B_0, A'_G solves P within B"` inside `F` immediately proves `∀ B_steps ≥ B_0, ¬Proof_F(B_steps, ⌜0 = 1⌝)` (and finitely checking `B_steps < B_0` yields `Con(F)`), contradicting Gödel's Second Incompleteness Theorem. Notice why universal quantification over `∀ B` (or over an infinite family `∀ n`) is indispensable: for any fixed concrete integer `B`, simulating `A'_G(P, B)` terminates in `B_steps` steps, yielding a `Δ_0` truth provable directly in `PA`.

For Part 3, running the fuel-metered interpreter for at most `B_steps` steps and `B_mem` cells halts deterministically in `O(B_steps)` time, followed by bounded evaluation of `E^*`. QED.

Theorem 4.4 explains Link's exact split between formal proof (`V_0` in Lean 4 for universal structural invariants) and bounded empirical verification (`E^*` inside `ProtectedKernel` for open-ended self-modification).

## Clean-Ancilla Reversible Ternary Bridge and Bennett Pebbling Overhead

Any finite-state computation inside Link embeds losslessly into a reversible ternary dynamical law, provided clean ancilla registers and reversible pebbling costs are accounted explicitly inside `B`.

**Theorem 4.5 (Reversible Ternary Clean-Ancilla Bridge and Bennett Pebbling).** Let `X` be any finite set, `m ≥ 1`, and `f : X → ℤ_3^m` be any function (possibly strictly many-to-one). Define `U_f : X × ℤ_3^m → X × ℤ_3^m` by componentwise addition modulo `3`:

$$U_f(x, y) := \bigl(x,\, (y + f(x)) \bmod 3\bigr)$$

Then four exact properties hold:

1. **Exact Bijection and Inverse.** `U_f` is a bijection on `X × ℤ_3^m` with explicit inverse `U_f^{-1}(x, y) = (x, (y − f(x)) mod 3)`.
2. **Exact Order Three.** `U_f^3(x, y) = (x, y)` identically, so `U_f^{-1} = U_f^2`.
3. **Lossless Clean-Ancilla Readout.** Supplying an `m`-trit clean ancilla register initialized to `y = 0` gives `U_f(x, 0) = (x, f(x))`, evaluating `f(x)` without erasing `x`. (This uses `m` clean ancilla trits and is NOT zero-ancilla.)
4. **Bennett Reversible Pebbling Cost Inside `B`.** Simulating an arbitrary `T`-step, `S`-space irreversible discrete solver cleanly on a reversible substrate without accumulating raw garbage (either `O(S · T)` full `S`-trit state-snapshot garbage if each step copies the full state, or `O(T)` local-transition tape history if each local step logs only `O(1)` transition trits) incurs Bennett reversible pebbling overhead: for any fixed trade-off parameter `ε > 0`, choosing branching arity `m = ⌈2^{1 / ε}⌉ ≥ 2` and recursion depth `k = ⌈log_m T⌉` achieves clean reversible simulation in `O_ε(T^{1 + ε})` reversible steps (carrying ceiling constant `2 m = 2 ⌈2^{1 / ε}⌉`) and `O(S · m · log_m T) = O_ε(S log T)` ancilla space, versus `O(T)` steps with `O(T)` local history (or `O(S · T)` full snapshots) without uncomputation. Both time and ancilla space must be charged strictly inside `B = (B_steps, B_mem, B_dl)` whenever evaluating reversible physical realizations.

**Proof.** Parts 1, 2, and 3 follow immediately from `(y + f(x) − f(x)) mod 3 = y`, `(y + 3 f(x)) mod 3 = y`, and `(0 + f(x)) mod 3 = f(x)`. For Part 4, executing `T` sequential non-injective steps `x_{t+1} = f_t(x_t)` directly via `U_{f_t}` leaves `T − 1` intermediate garbage records (`O(S · T)` trits for full state snapshots, or `O(T)` trits for `O(1)`-sized local transition logs) unless uncomputed. Bennett's recursive pebbling schedule with branching arity `m = ⌈2^{1 / ε}⌉` and depth `k = ⌈log_m T⌉ < log_m T + 1` performs `2 m − 1` sub-calls per level (`m` forward plus `m − 1` reverse uncomputations), taking `(2 m − 1)^k < 2 m · (2 m − 1)^{log_m T} < 2 m · T^{1 + log_m 2} ≤ 2 m · T^{1 + ε} = O_ε(T^{1 + ε})` reversible steps (since `m ≥ 2^{1 / ε} ⇒ log_m 2 ≤ ε`, with `ε`-dependent ceiling constant `2 m`) while holding at most `O(m)` `S`-trit checkpoints at each of `k = ⌈log_m T⌉` recursion levels, yielding `O(S · m · log_m T) = O_ε(S log T)` ancilla space. QED.

## Adversarial Determinism Minimax Obstruction

Link commits strictly to 100% determinism (zero random numbers, zero PRNGs) across its base algebra and solver kernel. That invariant carries an exact game-theoretic scope boundary that must be stated transparently.

**Theorem 4.6 (Adversarial Determinism Minimax Obstruction).** Consider any finite two-player simultaneous-move indivisible zero-sum game `(A_1, A_2, u)` with payoff matrix `u : A_1 × A_2 → ℤ` lacking a pure-strategy Nash saddle point, so that:

$$\max_{a_1 \in A_1} \min_{a_2 \in A_2} u(a_1, a_2) \;<\; v^{\ast} \;:=\; \max_{p \in \Delta(A_1)} \min_{q \in \Delta(A_2)} \mathbb{E}_{p, q}[u]$$

(For zero-sum Matching Pennies with `A_1 = A_2 = {0, 1}` and canonical zero-sum payoff `u(a_1, a_2) = +1` if `a_1 = a_2` and `-1` if `a_1 ≠ a_2`, matching `Link.GameAndPolicy`, the pure minimax value is `-1` while the mixed von Neumann value is `v^* = 0`. Under the affine `{0, 1}` win-rate rescaling `u_{01} = (u + 1) / 2`, the pure minimax value is `0` and `v^* = 1 / 2`.)

1. **Strict Single-Shot and Iterated Minimax Gap.** Against a simulating adversary that knows a deterministic agent's state and transition rule, the adversary predicts every pure move `a_{1,t} ∈ A_1` before play and selects a worst-case best response `a_{2,t} ∈ argmin_{a_2} u(a_{1,t}, a_2)`. Across `T` rounds, the deterministic agent's cumulative payoff is at most `T · max_{a_1} min_{a_2} u(a_1, a_2)`, incurring strict linear regret relative to `v^*`:

$$R_T^{\mathrm{det}} \ge T \cdot \Bigl( v^{\ast} - \max_{a_1 \in A_1} \min_{a_2 \in A_2} u(a_1, a_2) \Bigr) = \Omega(T)$$

(On zero-sum `{-1, +1}` Matching Pennies, cumulative payoff is `-T` and regret is `R_T^{det} = T`, or equivalently `R_T^{det} = T / 2` under `{0, 1}` win-rate payoffs, whereas randomized multiplicative-weights strategies attain `O(√T)` external regret.)
2. **Exact Domain Boundary of Zero-Loss Determinism vs Mixed-Commitment Gaps.** Strict determinism incurs **zero** minimax gap on:
   - all single-agent decision, planning, synthesis, and proof problems (`|I| = 1`),
   - all finite perfect-information extensive-form games (by Zermelo's and Kuhn's theorems, guaranteeing pure subgame-perfect minimax equilibria), and
   - all finite two-player zero-sum matrix games possessing a pure saddle point (`max_{a_1} min_{a_2} u(a_1, a_2) = min_{a_2} max_{a_1} u(a_1, a_2)`), as well as cooperative common-payoff games with deterministic symmetry-breaking (distinct agent IDs or canonical tie-breaking).

By contrast, strict determinism DOES incur a strict value gap outside simultaneous zero-sum games as well:
   - **Stackelberg commitment games (Conitzer and Sandholm 2006):** even when the leader commits first, committing to a mixed strategy can strictly dominate every pure commitment. In the `2 × 2` game with leader actions `{T, B}`, follower actions `{L, R}`, and payoffs `(T, L) = (2, 1)`, `(T, R) = (4, 0)`, `(B, L) = (1, 0)`, `(B, R) = (3, 1)`, pure commitment to `T` induces `L` (leader gets `2`) and pure commitment to `B` induces `R` (leader gets `3`), whereas mixed commitment `(1/2 − ε) T + (1/2 + ε) B` induces `R` for leader payoff `3.5 − ε > 3`.
   - **Anonymous uncoordinated team games and non-concave divisible contests:** identical anonymous agents without distinct tie-breaking IDs cannot break symmetry deterministically, and multi-battlefield divisible allocation contests such as Colonel Blotto lack pure-strategy Nash equilibria.

Attaining mixed minimax or mixed Stackelberg commitment values in any of these regimes strictly requires injecting **exogenous discrete entropy** outside the deterministic solver base at the action-execution boundary.

**Proof.** Because the deterministic agent maps its public history and internal state deterministically to a single action `a_{1,t} ∈ A_1`, an adversary simulating the agent knows `a_{1,t}` identically and achieves payoff at most `min_{a_2} u(a_{1,t}, a_2) ≤ max_{a_1} min_{a_2} u(a_1, a_2)` on every round `t = 1, ..., T`. Summing over `T` rounds yields the strict `Ω(T)` gap whenever `max_{a_1} min_{a_2} u < v^*`. For zero-sum `{-1, +1}` Matching Pennies, `max_{a_1} min_{a_2} u = -1` and `v^* = 0`, giving `R_T^{det} = T` (and under affine `{0, 1}` rescaling `u_{01} = (u + 1) / 2`, `R_T^{det} = T / 2`). Conversely, single-agent optimization (`max_{a} u(a)`), finite perfect-information extensive-form games (by backward induction, Zermelo/Kuhn), and finite zero-sum games with a pure saddle point all attain their exact optimal values with deterministic pure strategies. The `2 × 2` matrix above verifies `3.5 − ε > 3` directly for Stackelberg mixed commitment. QED.
