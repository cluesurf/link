# Bi-Cost Path Compression and Shortcuts

Naming a recurring sequence of primitive operations as a single macro shortens how a plan is written and searched, yet it does not change how many primitive operations the physical or formal system must execute. Confusing representational brevity with primitive execution savings breaks cost accounting. Axiom `L2` enforces a strict separation between primitive execution cost, library-relative description length, and semantic path equivalence, yielding exact laws for macro compression, library bloat, universal search amplification, and No-Free-Lunch conservation.

## Bi-Cost Path Category

Let `G = (S, A, src, dst, w)` be a weighted directed multigraph whose primitive edges `a ∈ A` carry nonnegative execution costs `w(a) ≥ 0`. The free category `Path(G)` has objects `S` and morphisms consisting of composable finite edge sequences `γ = a_k ∘ ... ∘ a_1` (with empty identity `id_s` at each state `s`).

**Definition 2.1 (Bi-Cost Path Category).** A bi-cost path category `(Path(G), C_exec, ∼, L, DL_L)` equips `Path(G)` with three structures.

1. **Primitive Execution Cost.** The unique additive functor `C_exec : Path(G) → ([0, ∞), +, 0)` extending edge weights `w`, satisfying

$$C_{\mathrm{exec}}(a_k \circ \dots \circ a_1) = \sum_{j=1}^{k} w(a_j), \qquad C_{\mathrm{exec}}(\mathrm{id}_s) = 0$$

2. **Semantic Congruence.** An equivalence relation `∼` on parallel morphisms (`γ_1 ∼ γ_2` implies matching source and target states) closed under composition (`γ_1 ∼ γ_2` implies `α ∘ γ_1 ∘ β ∼ α ∘ γ_2 ∘ β`). In algebraic rewriting and e-graphs, `∼` equates paths having identical observable effect.
3. **Prefix-Free Macro Library.** A finite or countable operator alphabet `L = A ∪ M` extending primitive edges `A` with named macros `m ∈ M`, together with a functorial expansion homomorphism `exp : Path(L) → Path(G)` fixing `A` pointwise and mapping each macro `m` to a nonempty primitive sequence `γ_m = exp(m) ∈ Path(G)`. Each symbol `e ∈ L` and a distinguished stop token `⊥` carry positive code lengths `ℓ_L : L ∪ {⊥} → (0, ∞)` obeying Kraft's inequality.

$$\sum_{e \in L} 2^{-\ell_L(e)} + 2^{-\ell_L(\perp)} \le 1$$

The description length of a macro program `p = e_r ∘ ... ∘ e_1 ∈ Path(L)` is

$$DL_L(p) := \ell_L(\perp) + \sum_{j=1}^{r} \ell_L(e_j)$$

**Lemma 2.1 (Global Prefix-Free Kraft Bound).** Over all finite programs `p ∈ L^*`, the induced code lengths satisfy

$$\sum_{p \in L^*} 2^{-DL_L(p)} \le 1$$

**Proof.** Let `q = 2^{-ℓ_L(⊥)} ∈ (0, 1)` and `P = Σ_{e ∈ L} 2^{-ℓ_L(e)}`. By hypothesis `P ≤ 1 − q`. Expanding by program length `r ≥ 0` yields

$$\sum_{p \in L^*} 2^{-DL_L(p)} = \sum_{r=0}^{\infty} q \cdot P^r \le \sum_{r=0}^{\infty} q (1 - q)^r = \frac{q}{1 - (1 - q)} = 1$$

which proves that `DL_L` defines a valid prefix-free code over the entire space of finite operator sequences. QED.

The library-relative description length of a primitive path `γ ∈ Path(G)` is defined by minimizing over all valid macro factorizations:

$$DL_L(\gamma) := \min \bigl\{ DL_L(p) \mid p \in \mathrm{Path}(L),\, \mathrm{exp}(p) = \gamma \bigr\}$$

## Three-Way Shortcut Separation Theorem

Extending `L` to `L' = L ∪ {m}` introduces three distinct effects that must be tracked separately.

**Theorem 2.1 (Three-Way Shortcut Separation).** Let `L' = L ∪ {m}` be a pure macro extension with `exp(m) = γ_m ∈ Path(G)` of primitive length `k = |γ_m| ≥ 2`.

1. **Execution Cost Invariance.** Every macro program `p ∈ Path(L')` has true primitive execution cost `C_exec(exp(p))`. Consequently, the shortest primitive path distance `d^*(s, G)` between any state `s` and goal set `G` is strictly invariant under pure macro extension.
2. **Representational and Search Compression.** If a primitive path `γ` factors into `r ≥ 1` disjoint occurrences of `γ_m` plus `u` remaining symbols from `L`, then the macro plan length drops strictly from `u + r k` to `u + r`, reducing search depth by `r(k − 1)` steps. Whenever `DL_{L'}(γ) < DL_L(γ)`, universal search work drops by the exponential factor `2^{DL_L(γ) − DL_{L'}(γ)}`.
3. **Necessity of Quotient Equivalence for Execution Shortcuts.** A strict reduction in primitive execution cost `C_exec(γ') < C_exec(γ)` for the same end-to-end semantics requires replacing `γ` by a distinct concrete path `γ' ≠ γ` in the equivalence class `[γ]_∼` (an e-graph rewrite or shorter primitive trajectory), never merely adding a macro symbol to `L`.

**Proof.** Part 1 follows directly from functoriality of `exp : Path(L') → Path(G)` and the definition of primitive execution cost `C_exec(p) := C_exec(exp(p))`. Since `exp(Path(L')) = Path(G)` contains the exact same set of primitive trajectories as `Path(G)`, taking the infimum of `C_exec` over paths from `s` to `G` yields the identical value `d^*(s, G)`.

For Part 2, substituting each of the `r` disjoint segments `γ_m` of length `k` by the single symbol `m` removes `k − 1` edges per occurrence, reducing plan length from `u + r k` to `u + r`. The search-work factor follows immediately from Theorem 2.3 below.

For Part 3, if an agent only rewrites `γ` into a macro factorization `p` with `exp(p) = γ`, Part 1 forces `C_exec(exp(p)) = C_exec(γ)`. Thus `C_exec(γ') < C_exec(γ)` implies `γ' ≠ γ`, while preserving end-to-end task validity requires `γ' ∼ γ`. QED.

Adding a macro is not free in prefix-free coding. Every bit of probability mass assigned to `m` must be reallocated from existing symbols, creating an exact bloat tax.

**Proposition 2.2 (Exact Kraft Library Bloat Criterion).** Suppose `L` has a tight Kraft code (`Σ_{e ∈ L ∪ {⊥}} 2^{-ℓ_L(e)} = 1`) and `L' = L ∪ {m}` allocates probability mass `p_m = 2^{-ℓ_{L'}(m)} ∈ (0, 1)` to `m` while scaling every existing symbol's probability by `1 − p_m`, giving `ℓ_{L'}(e) = ℓ_L(e) + τ` with bloat tax

$$\tau = \log_2\!\left(\frac{1}{1 - p_m}\right) > 0$$

Then for a path `γ` containing `r` disjoint occurrences of `γ_m` and `u` untouched symbols from `L` (plus stop token `⊥`), `DL_{L'}(γ) < DL_L(γ)` holds if and only if

$$r \cdot \bigl( \Sigma_L(\gamma_m) - \ell_{L'}(m) \bigr) > (u + 1) \cdot \log_2\!\left(\frac{1}{1 - 2^{-\ell_{L'}(m)}}\right)$$

where `Σ_L(γ_m)` is the symbol-length sum of `γ_m` under `ℓ_L`. In particular, adding an unused macro (`r = 0`) strictly increases description length by `(u + 1) τ > 0` on every path.

**Proof.** Before adding `m`, `DL_L(γ) = ℓ_L(⊥) + Σ_{u} ℓ_L(e_j) + r · Σ_L(γ_m)`. After adding `m` and rescaling untouched probabilities by `1 − p_m`, each of the `u` untouched symbols and the stop token `⊥` pays tax `τ`, giving

$$DL_{L'}(\gamma) - DL_L(\gamma) = (u + 1)\,\tau - r \cdot \bigl(\Sigma_L(\gamma_m) - \ell_{L'}(m)\bigr)$$

Rearranging `DL_{L'}(γ) − DL_L(γ) < 0` yields the stated inequality. Setting `r = 0` gives `(u + 1) τ > 0`. QED.

Proposition 2.2 establishes mathematically why indiscriminate memoization degrades search performance and why macro promotion requires an explicit MDL gain threshold across a problem corpus.

## Levin Compression Amplification

Prefix-free description length links compression directly to universal search speed.

**Theorem 2.3 (Levin Universal Search and Compression Amplification).** Let `Π` be a countable program space with prefix-free code lengths `DL_L : Π → (0, ∞)` obeying `Σ_{p ∈ Π} 2^{-DL_L(p)} ≤ 1`. Suppose a deterministic verifier checks any candidate `p ∈ Π` in integer time `t(p) ≥ 1`.

1. **Stateful Resumption Bound.** Running Levin phase search in rounds `k = 1, 2, ...` where each program `p` with `DL_L(p) ≤ k` is resumed until its cumulative runtime reaches `⌊2^{k − DL_L(p)}⌋` finds any verified solution `p^*` within total cumulative work

$$W_{\mathrm{res}} < 2^{DL_L(p^*) + 1} \cdot t(p^*)$$

2. **Stateless Restart Bound.** Running each phase from scratch without checkpointing increases total cumulative work by at most one factor of `2`:

$$W_{\mathrm{stateless}} < 2^{DL_L(p^*) + 2} \cdot t(p^*)$$

3. **Compression-Intelligence Amplification.** If updating library `L` to `L'` reduces the description length of a solution `p^*` by `ΔDL = DL_L(p^*) − DL_{L'}(p^*) > 0` bits at fixed verification time `t(p^*)`, the guaranteed Levin search budget drops by the exact factor `2^{-ΔDL}`. Equivalently, at any fixed search budget `B`, every `ΔDL` bits of library compression multiplies the maximum verifiable execution time frontier by `2^{ΔDL}`.

**Proof.** Let `k^* = ⌈DL_L(p^*) + log₂ t(p^*)⌉`. Then `k^* ≥ DL_L(p^*) + log₂ t(p^*)`, so `2^{k^* − DL_L(p^*)} ≥ t(p^*)`. Because `t(p^*)` is an integer, `⌊2^{k^* − DL_L(p^*)}⌋ ≥ t(p^*)`, guaranteeing that `p^*` completes and passes verification no later than phase `k^*`. By definition of the ceiling function, `k^* < DL_L(p^*) + log₂ t(p^*) + 1`, whence

$$2^{k^*} < 2^{DL_L(p^*) + 1} \cdot t(p^*)$$

In stateful resumption, every program `p` has executed at most `⌊2^{k^* − DL_L(p)}⌋` total steps by the end of phase `k^*`. Summing over all active programs and applying the Kraft inequality yields

$$W_{\mathrm{res}} \le \sum_{p : DL_L(p) \le k^*} 2^{k^* - DL_L(p)} \le 2^{k^*} \sum_{p \in \Pi} 2^{-DL_L(p)} \le 2^{k^*} < 2^{DL_L(p^*) + 1} \cdot t(p^*)$$

In stateless search, phase `k` spends at most `2^k` total steps, so summing `k = 1, ..., k^*` gives `W_stateless ≤ Σ_{k=1}^{k^*} 2^k = 2^{k^* + 1} − 2 < 2^{DL_L(p^*) + 2} · t(p^*)`. Replacing `DL_L(p^*)` by `DL_L(p^*) − ΔDL` scales the upper bound by `2^{-ΔDL}`, proving Part 3. QED.

## Exact Finite No-Free-Lunch Conservation

Compression and search heuristics accelerate problem solving only when the problem distribution carries exploitable structure. On structure-free uniform distributions, all non-repeating deterministic search strategies have identical expected capability.

**Theorem 2.4 (Exact Finite No-Free-Lunch Conservation).** Let `X` be a finite search domain with `|X| = N`, let `Y` be a finite outcome set, and let `f_0 : X → Y` be any fixed objective landscape (for example, a single goal state or a multi-level quality landscape). Let `D_{S_N}` be the uniform distribution over all `N!` permuted problems `f_σ = f_0 ∘ σ` for `σ ∈ S_N`. Let `A` be any deterministic non-repeating adaptive search strategy with query budget `B ∈ {1, ..., N}` (at step `t`, `A` selects `x_t ∈ X \ {x_1, ..., x_{t−1}}` deterministically from the history `(x_1, y_1, ..., x_{t−1}, y_{t−1})`).

Then the induced probability distribution of the observed outcome tuple `(y_1, ..., y_B) = (f_σ(x_1), ..., f_σ(x_B))` is identical for every non-repeating strategy `A` and equals sampling `B` outcomes uniformly without replacement from the multiset `{f_0(x) | x ∈ X}`. Consequently, for every budget-indexed capability functional `I_B(A, D_{S_N}) = E_σ[Φ(y_1, ..., y_B)]`,

$$I_B(A_1, D_{S_N}) = I_B(A_2, D_{S_N})$$

for all non-repeating deterministic strategies `A_1, A_2`. The same invariance holds over the uniform function space `Unif(Y^X)`, where every outcome tuple `y⃗ ∈ Y^B` occurs with exact probability `|Y|^{-B}`.

**Proof.** We prove the permutation result by induction on `B`. For `B = 1`, `A` deterministically selects a single initial query `x_1 ∈ X`. As `σ` ranges uniformly over `S_N`, `σ(x_1)` is uniform over `X`, so `y_1 = f_0(σ(x_1))` is distributed uniformly over the multiset `{f_0(x) | x ∈ X}` independently of `x_1`.

For the inductive step `B − 1 → B`, fix any feasible prefix of observed outcomes `h = (y_1, ..., y_{B−1})`. Because `A` is deterministic, `h` uniquely determines the query prefix `(x_1, ..., x_{B−1})` and the next distinct query `x_B ∉ {x_1, ..., x_{B−1}}`. Consider the set `Σ_h` of permutations `σ ∈ S_N` consistent with `h`. Partition `Σ_h` according to the ordered tuple of distinct image points `u⃗ = (u_1, ..., u_{B−1}) = (σ(x_1), ..., σ(x_{B−1}))` satisfying `f_0(u_j) = y_j`.

For each fixed valid tuple `u⃗`, exactly `(N − B + 1)!` permutations `σ ∈ S_N` extend `x_j ↦ u_j`, and across those permutations `σ(x_B)` visits every remaining element `u ∈ X \ {u_1, ..., u_{B−1}}` equally often. Crucially, the remaining value multiset

$$M(h) := \{ f_0(x) \mid x \in X \} \setminus \{ y_1, \dots, y_{B-1} \}$$

depends solely on the observed values `h` and not on which elements `u_j` realized them or which query `x_B` was chosen. Therefore, for every `y ∈ Y`, the conditional probability `Pr[y_B = y | h]` equals the multiplicity of `y` in `M(h)` divided by `N − B + 1`, independent of `A`.

By induction, the full joint distribution of `(y_1, ..., y_B)`, and hence every expectation `I_B(A, D_{S_N})`, is strictly invariant across all non-repeating `A`. For `Unif(Y^X)`, at every step `t` the unqueried point `x_t` has value `f(x_t)` independent of prior queries and uniform on `Y`, yielding `|Y|^{-B}` directly. QED.

**Corollary 2.1 (Regularity Necessity).** For a single goal state in `N` states under `D_{S_N}`, every non-repeating solver achieves exact hit rate `I_B(A, D_{S_N}) = B / N`. For any two non-repeating solvers `A_1, A_2`, performance differences sum to zero over `S_N`:

$$\sum_{\sigma \in S_N} \Bigl( I_B(A_1, f_\sigma) - I_B(A_2, f_\sigma) \Bigr) = 0$$

Intelligence exceeding blind non-repeating search is therefore mathematically impossible without structural regularity in the problem distribution `D` (low conditional description length, Lipschitz continuity in a Lawvere metric, symmetry, or compositional reuse across tasks). Conversely, any strategy that repeats queries strictly underperforms the non-repeating conservation value.
