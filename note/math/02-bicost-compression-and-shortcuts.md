# Bi-Cost Path Compression and Shortcuts

Naming a recurring sequence of primitive operations as a single macro shortens how a plan is written and searched, yet it never reduces how many primitive operations the physical or formal system must execute. Confusing representational brevity with primitive execution savings breaks cost accounting. Axiom `L2` enforces strict separation among primitive execution cost, library-relative description length, and semantic path congruence, establishes exact integer prefix-free Kraft bloat accounting, stratifies certified from refutable equational rewrites, delineates the Levin tractability regime, and proves finite adaptive No-Free-Lunch conservation.

## Bi-Cost Path Category and Action Monoid

Let `G = (S, A, src, dst, w)` be a weighted directed multigraph whose primitive edges `a ∈ A` carry exact integer execution costs `w(a) ∈ ℕ`. The free path category `Path(G)` has objects `S` and morphisms consisting of composable finite edge sequences `γ = a_k ∘ ... ∘ a_1` with identity `id_s` at each state `s`. Under the Grothendieck action category `S ⋊ M` induced by a presented operator monoid `(M, ∘, ε)` acting partially on `S`, primitive words lift to globally reusable operators `w ∈ M` with state-indexed instances `(s, w) : s → w · s`.

Cost additivity separates sharply across the free and quotient layers:

- On the **free path category `Path(G)`**, primitive execution cost `C_exec : Path(G) → ℕ ∪ {∞}` is **strictly additive**: `C_exec(id_s) = 0` and `C_exec(g ∘ f) = C_exec(f) + C_exec(g)`.
- On the **behavioral quotient `Path(G) / ∼`** and induced shortest-path Lawvere distances `d*` on `S ⋊ M`, cost is **sub-additive**: `c([g ∘ f]_∼) ≤ c([f]_∼) + c([g]_∼)`, because equivalent trajectories can strictly shorten primitive execution cost.

**Definition 2.1 (Discrete Bi-Cost Path Category).** A discrete bi-cost path category `(Path(G), C_exec, ∼, L, DL_L)` equips `Path(G)` with three exact structures:

1. **Primitive Execution Cost.** The strictly additive functor `C_exec : Path(G) → (ℕ ∪ {∞}, +, 0)` extending edge weights `w`:

$$C_{\mathrm{exec}}(a_k \circ \dots \circ a_1) = \sum_{j=1}^{k} w(a_j), \qquad C_{\mathrm{exec}}(\mathrm{id}_s) = 0$$

2. **Global Behavioral Congruence.** An equivalence relation `∼` on global operators in `M` (and parallel morphisms in `Path(G)`) closed under composition: `w_1 ∼ w_2` means `dom(w_1) = dom(w_2)` and `∀ s ∈ dom(w_1), w_1 · s = w_2 · s`, implying `α ∘ w_1 ∘ β ∼ α ∘ w_2 ∘ β` for all contexts `α, β`.
3. **Exact Integer Prefix-Free Combinator Library.** A finite operator alphabet `L = A ∪ M_lib ⊆ M` extending primitives `A` with parameterized or recursive combinators `m ∈ M_lib`, together with an expansion homomorphism `exp : Path(L) → Path(G)` fixing `A` pointwise. At integer bit precision `W_bits ∈ ℕ`, each symbol `e ∈ L` and a distinguished stop token `⊥` carry positive integer code lengths `ℓ_L : L ∪ {⊥} → {1, ..., W_bits}` with exact dyadic integer Kraft weights `w_e := 2^{W_bits − ℓ_L(e)} ∈ ℕ` satisfying the exact integer Kraft inequality:

$$\sum_{e \in L} 2^{W_{\mathrm{bits}} - \ell_L(e)} + 2^{W_{\mathrm{bits}} - \ell_L(\perp)} \le 2^{W_{\mathrm{bits}}}$$

Equivalently, `Σ_{e ∈ L} 2^{-ℓ_L(e)} + 2^{-ℓ_L(⊥)} ≤ 1` checked purely in `BigInt` integer arithmetic with zero floating-point drift. The integer description length of a macro program `p = e_r ∘ ... ∘ e_1 ∈ Path(L)` is:

$$DL_L(p) := \ell_L(\perp) + \sum_{j=1}^{r} \ell_L(e_j) \in \mathbb{N}$$

**Lemma 2.1 (Global Prefix-Free Kraft Bound).** Over all finite programs `p ∈ L^*`, the induced integer code lengths satisfy:

$$\sum_{p \in L^{\ast}} 2^{-DL_L(p)} \le 1$$

**Proof.** Let `q = 2^{-ℓ_L(⊥)} ∈ (0, 1)` and `P = Σ_{e ∈ L} 2^{-ℓ_L(e)}`. By the integer Kraft bound, `P ≤ 1 − q`. Expanding by program length `r ≥ 0` yields:

$$\sum_{p \in L^{\ast}} 2^{-DL_L(p)} = \sum_{r=0}^{\infty} q \cdot P^r \le \sum_{r=0}^{\infty} q (1 - q)^r = 1$$

certifying that `DL_L` defines a valid prefix-free code across all finite operator programs. QED.

The library-relative description length of a primitive path `γ ∈ Path(G)` minimizes over all valid macro factorizations:

$$DL_L(\gamma) := \min \bigl\{ DL_L(p) \mid p \in \mathrm{Path}(L),\; \mathrm{exp}(p) = \gamma \bigr\} \in \mathbb{N}$$

## Three-Way Shortcut Separation and Stratified Equate

Extending `L` to `L' = L ∪ {m}` or installing an equational rewrite induces three distinct operational effects that must never be conflated.

**Theorem 2.1 (Three-Way Shortcut Separation and Stratified Equate).** Let `L' = L ∪ {m}` be a pure combinator extension with `exp(m) = γ_m ∈ Path(G)` of primitive length `k = |γ_m| ≥ 2`.

1. **Execution Cost Invariance.** Every macro program `p ∈ Path(L')` has true primitive execution cost `C_exec(exp(p))`. Consequently, the shortest primitive path distance `d^*(s, G)` between any state `s` and goal set `G` is strictly invariant under pure macro composition.
2. **Representational and Search Compression.** If a primitive path `γ` factors into `r ≥ 1` disjoint occurrences of `γ_m` plus `u` remaining symbols from `L`, plan length drops strictly from `u + r k` to `u + r`, reducing search depth by `r(k − 1)` steps. Whenever `DL_{L'}(γ) < DL_L(γ)`, universal Levin search work drops by the exponential factor `2^{DL_L(γ) − DL_{L'}(γ)}`.
3. **Stratified Equate Soundness.** A strict reduction in primitive execution cost `C_exec(γ') < C_exec(γ)` for identical end-to-end semantics strictly requires replacing `γ` by a distinct concrete path `γ' ≠ γ` in the global congruence class `[γ]_∼`. Soundness splits Move 2b into two non-interchangeable tiers:
   - **Certified `Equate`**: backed by an exact global proof (`dom(w_1) = dom(w_2) ∧ ∀ s ∈ dom(w_1), w_1 · s = w_2 · s ∧ C_exec(w_2) < C_exec(w_1)`) via exact integer E-Graph congruence closure or formal verification. Safe to permanently replace `w_1` by `w_2` in `L`.
   - **Refutable / Hypothesized `Equate`**: inferred empirically from finite probes (`w_1 · s = w_2 · s` on sampled states). Used strictly as a search priority hint, **never deletes primitive operators from `L`**, and is invalidated immediately upon its first diverging counterexample state.

**Proof.** Part 1 follows from functoriality of `exp : Path(L') → Path(G)` and `exp(Path(L')) = Path(G)`, leaving the minimum of `C_exec` over `s → G` paths unchanged. Part 2 follows by replacing `r` disjoint `k`-edge segments with `r` single symbols, reducing length by `r(k − 1)` and scaling Levin search by Theorem 2.3. For Part 3, any pure macro refactoring `p` satisfies `exp(p) = γ` and hence `C_exec(exp(p)) = C_exec(γ)`. Thus `C_exec(γ') < C_exec(γ)` requires `γ' ≠ γ`. If two global operators `w_1, w_2 ∈ M` agree on `k` sampled states yet diverge on an unseen state `s_{k+1}` (`w_1 · s_{k+1} ≠ w_2 · s_{k+1}`), deleting `w_1` from `L` destroys completeness on problems requiring `w_1 · s_{k+1}`, proving that only globally certified congruence justifies operator deletion. QED.

**Strict Search-Unit Separation Rule.** Description length `DL_L` (measured in prefix-free bits) and execution cost `C_exec` / admissible heuristic `h_q` (measured in domain cost units) are dimensionally incompatible. Search implementations must never add `DL_L` bits directly to `g_exec + h_q` or prune lower-`C_exec` paths by `DL_L`:

- **`c`-Optimal Graph Search** orders states by exact execution priority `(g_exec + h_q)` (using `DL_L` at most as a lexicographic tie-breaker on equal `g_exec + h_q`).
- **`DL_L`-Guided Program Synthesis** orders candidate programs strictly by integer `(DL_L(p), steps)` inside phase-resumed Levin enumeration.

## Exact Integer Kraft Library Bloat Tax

Every bit of Kraft budget assigned to a new combinator `m` must be reallocated from existing symbols, imposing both a per-path tax on untouched symbols and a **full corpus non-use bloat tax** across every task where `m` does not appear.

**Proposition 2.2 (Exact Kraft Bloat and Corpus Non-Use Tax).** Suppose a tight prefix-free library `L` adds a new combinator `m` allocating Kraft weight `p_m = 2^{-ℓ_{L'}(m)} ∈ (0, 1)` (maintained in integer arithmetic via `W_bits`) so that untouched symbols incur code-length increase `Δℓ_bloat ≥ log_2(1 / (1 − p_m)) > 0` (and search-branching dispatch cost `Δc_bloat > 0` per non-using task).

1. **Per-Path Criterion.** On a single path `γ` containing `r` disjoint occurrences of `γ_m` and `u` untouched symbols (plus stop token `⊥`), `DL_{L'}(γ) < DL_L(γ)` holds if and only if:

$$r \cdot \bigl( \Sigma_L(\gamma_m) - \ell_{L'}(m) \bigr) > (u + 1) \cdot \Delta\ell_{\mathrm{bloat}}$$

2. **Full Corpus Amortization With Non-Use Bloat Tax.** Across a corpus of `N` problems in which `m` is used on `n ≤ N` problems (yielding per-use savings `Δc_use > 0` after discovery cost `C_discover(m)`) and unused on the remaining `N − n` problems (each paying search/Kraft bloat tax `Δc_bloat > 0`), net corpus return is strictly positive if and only if:

$$n \cdot \Delta c_{\mathrm{use}} > C_{\mathrm{discover}}(m) + (N - n) \cdot \Delta c_{\mathrm{bloat}}$$

Equivalently, the empirical reuse frequency `p_use = n / N` must exceed the exact bloat floor `Δc_bloat / (Δc_use + Δc_bloat)` even as `N → ∞`.

**Proof.** On a single path, each untouched symbol and `⊥` adds `Δℓ_bloat`, while each occurrence of `m` saves `Σ_L(γ_m) − ℓ_{L'}(m)`, giving `DL_{L'}(γ) − DL_L(γ) = (u + 1) Δℓ_bloat − r (Σ_L(γ_m) − ℓ_{L'}(m))`. Summing over `n` using problems and `N − n` non-using problems across the corpus yields net savings `n Δc_use − C_discover(m) − (N − n) Δc_bloat`, which is strictly positive if and only if the stated inequality holds. Dividing by `N` and letting `N → ∞` gives `p_use > Δc_bloat / (Δc_use + Δc_bloat)`. QED.

In online streams where the future horizon `N` and reuse count `n` are unknown, Base v2 pairs Proposition 2.2 with **2-Competitive Deterministic Online Ski-Rental** (formalized in [06-computational-ecology-and-evolution.md](06-computational-ecology-and-evolution.md)), eliminating clairvoyant `n*` thresholds.

## Levin Universal Search and the Tractability Regime

Prefix-free integer description length connects library compression directly to universal deterministic search speed, while exposing an exact exponential tractability boundary.

**Theorem 2.3 (Levin Universal Search, Tractability Wall, and Incremental Bridge).** Let `Π` be a countable program space with prefix-free integer code lengths `DL_L : Π → ℕ_{≥ 1}` obeying `Σ_{p ∈ Π} 2^{-DL_L(p)} ≤ 1`, and let a deterministic verifier check any candidate `p ∈ Π` in integer time `t(p) ≥ 1`.

1. **Stateful Phase-Resumed Bound.** Running phase-resumed Levin search in rounds `k = 1, 2, ...` where every program `p` with `DL_L(p) ≤ k` resumes up to cumulative step limit `⌊2^{k − DL_L(p)}⌋` certifies any valid solution `p^*` within total work:

$$W_{\mathrm{res}} < 2^{DL_L(p^{\ast}) + 1} \cdot t(p^{\ast})$$

(Stateless restarts multiply the bound by at most `2`: `W_stateless < 2^{DL_L(p^*) + 2} · t(p^*)`.)
2. **Compression Amplification.** Updating `L` to `L'` with `ΔDL = DL_L(p^*) − DL_{L'}(p^*) > 0` reduces the guaranteed Levin budget by `2^{-ΔDL}`.
3. **Explicit Exponential Tractability Regime.** Under a hard step budget `B ∈ ℕ`, Levin enumeration is guaranteed to discover `p^*` only within the logarithmic description-length band:

$$DL_L(p^{\ast}) \le \log_2\left(\frac{B}{t(p^{\ast})}\right) - 1$$

Furthermore, changing the underlying universal reference machine shifts `DL_L` by an additive compiler constant `c_U`, scaling worst-case search work by `2^{c_U}`.
4. **Incremental Conditional-Complexity Bridge.** Solving a deep target `p_m` with initial description length `DL_{L_0}(p_m) ≫ log_2 B` in polynomial total work strictly requires an incremental curriculum `P_1, ..., P_m` along which updating `L_{i−1} → L_i` keeps every stage inside the logarithmic tractability band with exponent `0 < c_0 < 1`:

$$DL_{L_{i-1}}(p_i) \le \min\left(c_0 \log_2 B,\; \log_2\left(\frac{B}{t(p_i)}\right) - 1\right) \qquad \forall i \in \{1, \dots, m\}$$

Under this bridge condition, each stage finishes strictly inside budget `B` (`W_{res,i} < min(2 · B^{c_0} · t(p_i), B)`), collapsing total cumulative discovery work from exponential `2^{DL_{L_0}(p_m)}` to polynomial `Σ_{i=1}^m O(B^{c_0} · t(p_i))`.

**Proof.** Let `k^* = ⌈DL_L(p^*) + log_2 t(p^*)⌉`. Then `⌊2^{k^* − DL_L(p^*)}⌋ ≥ t(p^*)`, so `p^*` completes by phase `k^*`. Since `k^* < DL_L(p^*) + log_2 t(p^*) + 1`, summing work across active programs and applying Lemma 2.1 gives `W_res ≤ 2^{k^*} Σ_{p ∈ Π} 2^{-DL_L(p)} ≤ 2^{k^*} < 2^{DL_L(p^*) + 1} · t(p^*)`. Setting `2^{DL_L(p^*) + 1} · t(p^*) ≤ B` and taking base-2 logarithms yields `DL_L(p^*) ≤ log_2(B / t(p^*)) − 1`. Shifting `DL` by `c_U` multiplies `2^{DL}` by `2^{c_U}`. Summing Part 1 across `i = 1, ..., m` under `DL_{L_{i−1}}(p_i) ≤ min(c_0 log_2 B, log_2(B / t(p_i)) − 1)` (`0 < c_0 < 1`) bounds each stage strictly inside budget `B` by `W_{res,i} < min(2 · B^{c_0} · t(p_i), B)`. QED.

Note that **graph Dijkstra is not Levin enumeration**: genuine Levin enumeration time-slices candidate programs `p ∈ Π` by `(DL_L(p), steps)` with resumable execution state. In the current codebase, the implemented Levin verifier (`code/search/portfolio.ts`) enumerates open-loop and iterative `LevinProgramAst` action programs (`prim`, `seq`, `repeat`, `loop`), whereas phase-resumed Levin enumeration over the full Turing-expressive `Expr` language in `code/abstract/egraph-and-library.ts` is a planned extension.

## Exact Finite Adaptive No-Free-Lunch Conservation

Compression, heuristics, and libraries accelerate search only on problem families possessing exploitable regularity. Across uniformly permuted unstructured problems, every non-repeating deterministic adaptive query tree achieves identical capability.

**Theorem 2.4 (Exact Finite Adaptive No-Free-Lunch Conservation).** Let `X` be a finite search domain with `|X| = N`, let `Y` be a finite outcome set, and let `f_0 : X → Y` be any fixed objective landscape. Let `D_{S_N}` be the uniform distribution over all `N!` permuted problems `f_σ = f_0 ∘ σ` (`σ ∈ S_N`). Let `A` be any deterministic non-repeating adaptive query tree with integer budget `B ∈ {1, ..., N}` (at step `t`, `A` deterministically selects `x_t ∈ X \ {x_1, ..., x_{t−1}}` as a function of the full observed history `(x_1, y_1, ..., x_{t−1}, y_{t−1})`).

Then the exact discrete frequency distribution of observed outcome tuples `(y_1, ..., y_B) = (f_σ(x_1), ..., f_σ(x_B))` across `σ ∈ S_N` is identical for every non-repeating adaptive strategy `A`, matching sampling `B` items without replacement from `{f_0(x) | x ∈ X}`. Consequently, for every budget-indexed capability functional `I_B(A, D_{S_N})` averaged over `S_N`:

$$I_B(A_1, D_{S_N}) = I_B(A_2, D_{S_N})$$

for all non-repeating deterministic adaptive strategies `A_1, A_2`. The identical conservation holds across all `|Y|^N` functions in `Y^X`, where every outcome tuple `y⃗ ∈ Y^B` appears in exact fraction `|Y|^{-B}`.

**Proof.** Induct on `B`. For `B = 1`, `A` queries a fixed `x_1 ∈ X`. As `σ` ranges over all `N!` permutations in `S_N`, `σ(x_1)` takes each value in `X` exactly `(N − 1)!` times, making the distribution of `y_1 = f_0(σ(x_1))` independent of `x_1`.

For `B − 1 → B`, fix any feasible observed prefix `h = (y_1, ..., y_{B−1})`. Determinism of `A` fixes `(x_1, ..., x_{B−1})` and the next distinct query `x_B ∉ {x_1, ..., x_{B−1}}`. Partition the set `Σ_h` of permutations consistent with `h` by the ordered tuple of distinct images `u⃗ = (u_1, ..., u_{B−1}) = (σ(x_1), ..., σ(x_{B−1}))` satisfying `f_0(u_j) = y_j`. For each valid `u⃗`, exactly `(N − B + 1)!` permutations extend `x_j ↦ u_j`, and across them `σ(x_B)` visits every remaining element `u ∈ X \ {u_1, ..., u_{B−1}}` equally often. Because the remaining value multiset `M(h) := {f_0(x) | x ∈ X} \ {y_1, ..., y_{B−1}}` depends solely on `h` and never on `u⃗` or `x_B`, the exact conditional fraction of permutations yielding `y_B = y` equals `mult(y, M(h)) / (N − B + 1)` independently of `A`. Counting over `Y^X` follows immediately since `f(x_t)` is unconstrained by prior queries on `x_1, ..., x_{t−1}`. QED.

**Corollary 2.1 (Regularity Necessity and Anti-Memorization).** On `D_{S_N}` with a single goal state, every non-repeating adaptive solver achieves exact hit fraction `B / N`, and performance differences across `S_N` sum identically to zero. Intelligence exceeding blind non-repeating search requires exploitable regularity (low conditional `DL_L`, compositional reuse, symmetry, or factored causal structure), while enforcing finite `(B_mem, B_dl)` inside Structure II prevents trivial memorization of finite static tables and ties generalization to bounded-description streaming mistake bounds.
