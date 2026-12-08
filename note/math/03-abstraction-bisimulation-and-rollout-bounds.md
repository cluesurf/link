# Abstraction Bisimulation and Rollout Bounds

Solving large state-space problems requires replacing concrete states with compressed abstract representations. Compression loses validity whenever distinct behaviors are aliased, and approximate latent world models drift when rolled out across long horizons. Axiom `L3` characterizes exact sound quotients through the complete partition lattice and bisimulation, bounds counterexample-guided refinement strictly by state cardinality, quantifies multi-step latent rollout error via a discrete Gronwall law, and proves lower bounds blocking representation collapse.

## Partition Lattice and Predicate Galois Connection

Every state encoder `E : S → Z` induces a kernel equivalence relation `ker(E)` on `S` defined by `x ker(E) y` if and only if `E(x) = E(y)`. Let `Part(S)` denote the collection of all equivalence relations on `S`, ordered by refinement:

$${\equiv_1} \le {\equiv_2} \iff \forall x, y \in S,\, \bigl(x \equiv_1 y \implies x \equiv_2 y\bigr)$$

Under refinement order, a smaller relation is finer (preserves more distinctions) and a larger relation is coarser (compresses more states together). The discrete equality relation `⊥` is the minimum element and the single-block relation `⊤` is the maximum element.

**Proposition 3.1 (Complete Partition Lattice and Predicate Galois Connection).**

1. **Lattice Structure.** `(Part(S), ≤)` is a complete lattice in which the meet `⋀_i ≡_i` is set-theoretic intersection `⋂_i ≡_i` and the join `⋁_i ≡_i` is the transitive closure `(⋃_i ≡_i)^*` of the union.
2. **Predicate Galois Connection.** For any predicate family `Π ⊆ 2^S` and any partition `≡ ∈ Part(S)`, define the induced kernel `Ker(Π) ∈ Part(S)` and the saturated predicate algebra `Sat(≡) ⊆ 2^S` by

$$x \mathrel{\mathrm{Ker}(\Pi)} y \iff \forall p \in \Pi,\, (x \in p \iff y \in p)$$

$$\mathrm{Sat}(\equiv) := \bigl\{ p \subseteq S \mid \forall x, y \in S,\, x \equiv y \implies (x \in p \iff y \in p) \bigr\}$$

Then `(Ker, Sat)` forms an exact antitone Galois connection between `(2^{2^S}, ⊆)` and `(Part(S), ≤)`:

$$\Pi \subseteq \mathrm{Sat}(\equiv) \iff {\equiv} \le \mathrm{Ker}(\Pi)$$

**Proof.** Arbitrary intersections of equivalence relations remain reflexive, symmetric, and transitive, giving the greatest lower bound `⋀_i ≡_i`. Any equivalence relation containing `⋃_i ≡_i` must contain its transitive closure `(⋃_i ≡_i)^*`, which is itself an equivalence relation, giving the least upper bound `⋁_i ≡_i`. For the Galois connection, `Π ⊆ Sat(≡)` means every `p ∈ Π` is constant on every equivalence class of `≡`, which is logically equivalent to stating that `x ≡ y` implies `(x ∈ p ⇔ y ∈ p)` for every `p ∈ Π`, i.e., `≡ ≤ Ker(Π)`. QED.

Adding a new predicate `p` to `Π` replaces `Ker(Π)` by `Ker(Π) ∧ Ker({p})`, strictly refining the partition whenever `p ∉ Sat(Ker(Π))`.

## Unique Minimal Sound Quotient and Causal States

Consider a deterministic labeled transition system `(S, A, T, G)` with partial transition map `T : S × A ⇀ S`, admissible action set `dom(s) = {a ∈ A | T(s, a) defined}`, and goal indicator `G : S → {0, 1}`.

**Definition 3.1 (Goal-Respecting Bisimulation).** An equivalence relation `∼ ∈ Part(S)` is a goal-respecting bisimulation when every pair `s_1 ∼ s_2` satisfies three conditions:

1. `G(s_1) = G(s_2)`.
2. `dom(s_1) = dom(s_2)`.
3. For every `a ∈ dom(s_1)`, `T(s_1, a) ∼ T(s_2, a)`.

An encoder `E : S → Z` is a **sound commuting abstraction** when there exist abstract dynamics `T̄ : Z × A ⇀ Z` and abstract goal `Ḡ : Z → {0, 1}` such that for all `s ∈ S` and `a ∈ A`, `Ḡ(E(s)) = G(s)`, `T̄(E(s), a)` is defined if and only if `a ∈ dom(s)`, and `E(T(s, a)) = T̄(E(s), a)` whenever defined.

**Theorem 3.2 (Unique Minimal Sound Quotient).** Let `(S, A, T, G)` be any deterministic labeled transition system.

1. **Existence and Uniqueness.** There exists a unique coarsest goal-respecting bisimulation `∼_bisim ∈ Part(S)`.
2. **Universal Lower Bound for Sound Abstractions.** Every sound commuting abstraction `E : S → Z` satisfies `ker(E) ≤ ∼_bisim`. Consequently, its abstract state cardinality and Shannon entropy (under any state distribution `μ`) satisfy

$$|E(S)| \ge \bigl|S / {\sim_{\mathrm{bisim}}}\bigr|, \qquad H\bigl(E(S)\bigr) \ge H\bigl([S]_{\sim_{\mathrm{bisim}}}\bigr)$$

3. **Stochastic Causal-State Extension.** For a stochastic transducer or POMDP with history space `H` and action-conditioned future observation law `P(O_future | h, a_future)` (with goal status observable in `O`), causal equivalence

$$h_1 \sim_\varepsilon h_2 \iff \forall a_{\mathrm{future}},\, P(O_{\mathrm{future}} \mid h_1, a_{\mathrm{future}}) = P(O_{\mathrm{future}} \mid h_2, a_{\mathrm{future}})$$

defines the unique minimal predictive sufficient statistic (Crutchfield causal states `ε(h)`). Every causally sufficient representation `E(h)` refines `∼_ε` and obeys the statistical complexity lower bound `H(E(H)) ≥ H(ε(H)) = C_μ`, collapsing identically to `∼_bisim` in the deterministic limit.

**Proof.** For Part 1, let `B` be the family of all goal-respecting bisimulations. Clearly `⊥ ∈ B`, so `B` is nonempty. Let `∼_bisim := ⋁ B = (⋃ B)^*`. If `s ∼_bisim t`, there exists a finite chain `s = u_0 ∼_{i_1} u_1 ∼_{i_2} ... ∼_{i_m} u_m = t` with each `∼_{i_j} ∈ B`. Inducting along the chain yields `G(s) = G(u_0) = ... = G(u_m) = G(t)` and `dom(s) = dom(u_0) = ... = dom(u_m) = dom(t)`. For any `a ∈ dom(s)`, the image chain `T(s, a) = T(u_0, a) ∼_{i_1} ... ∼_{i_m} T(u_m, a) = T(t, a)` certifies `T(s, a) ∼_bisim T(t, a)`. Hence `∼_bisim ∈ B`, and by definition of join it is the unique coarsest element of `B`.

For Part 2, suppose `E : S → Z` is a sound commuting abstraction. Whenever `E(s_1) = E(s_2)`, soundness directly implies `G(s_1) = Ḡ(E(s_1)) = Ḡ(E(s_2)) = G(s_2)`, `dom(s_1) = dom(s_2)`, and `E(T(s_1, a)) = T̄(E(s_1), a) = T̄(E(s_2), a) = E(T(s_2, a))`. Thus `ker(E) ∈ B`, whence `ker(E) ≤ ∼_bisim`. Since `[s]_{∼_bisim}` is a deterministic function of `E(s)`, the surjection `E(S) ↠ S / ∼_bisim` forces `|E(S)| ≥ |S / ∼_bisim|`, and the data processing inequality for discrete entropy yields `H(E(S)) ≥ H([S]_{∼_bisim})`.

For Part 3, if `E(h)` is causally sufficient for predicting future observations under every future action sequence, then `E(h_1) = E(h_2)` implies `P(O_future | h_1, a_future) = P(O_future | h_2, a_future)`, meaning `ker(E) ≤ ∼_ε`. Applying the same deterministic-function entropy inequality gives `H(E(H)) ≥ H(ε(H))`. When transitions and observations are deterministic, equality of point-mass future distributions reduces to identical goal and future-transition behavior under all action words, which is exact deterministic bisimulation `∼_bisim`. QED.

On finite `S` of size `n`, exact iterative partition refinement starting from `∼_0` (`G(s) = G(t)` and `dom(s) = dom(t)`) computes `∼_bisim` in at most `n − 1` refinement steps.

## Finite CEGAR Termination Bound

When exact bisimulation is unknown upfront, Counterexample-Guided Abstraction Refinement (CEGAR) begins from a coarse partition `≡_0 ∈ Part(S)` and refines lazily only when an abstract plan fails concrete execution.

For any partition `≡_r` with blocks `Z_r = S / ≡_r`, define the existential (over-approximating) abstract transition relation and abstract goal predicate:

$$B \xrightarrow{a}_r B' \iff \exists u \in B,\, a \in \mathrm{dom}(u) \text{ and } T(u, a) \in B'$$

$$\bar{G}_r(B) = 1 \iff \exists u \in B,\, G(u) = 1$$

**Theorem 3.3 (Tight Finite CEGAR Termination Bound).** Let `(S, A, T, G)` be a finite transition system with `|S| = n ≥ 1` and initial state `s_0 ∈ S`.

1. **Soundness of Abstract Unreachability.** If no abstract path in `Z_r` reaches a block with `Ḡ_r(B) = 1` from `[s_0]_{≡_r}`, then `G` is concretely unreachable from `s_0`.
2. **Strict Refinement Progress.** If abstract search returns a path `B_0 →^{a_1}_r ... →^{a_L}_r B_L` with `s_0 ∈ B_0` and `Ḡ_r(B_L) = 1` whose concrete rollout fails, then the failure index yields a split dividing at least one block strictly into two nonempty sub-blocks, increasing `|S / ≡_{r+1}| ≥ |S / ≡_r| + 1`.
3. **Worst-Case Iteration Bound.** CEGAR terminates after at most `n − |S / ≡_0| ≤ n − 1` refinement splits, returning either a verified concrete solution or a sound certificate of concrete unreachability. The bound `n − 1` is tight.

**Proof.** For Part 1, every concrete solution `s_0 →^{a_1} s_1 → ... →^{a_L} s_L` with `G(s_L) = 1` witnesses existential abstract edges `[s_{k−1}] →^{a_k}_r [s_k]` and `Ḡ_r([s_L]) = 1`. Contrapositively, abstract unreachability implies concrete unreachability.

For Part 2, simulate `(a_1, ..., a_L)` concretely from `s_0`. If simulation succeeds with `s_k ∈ B_k` for all `k` and `G(s_L) = 1`, CEGAR halts with a verified concrete solution. Otherwise, let `k` be the first failure point.

- If concrete simulation fails at step `k ∈ {1, ..., L}` (`a_k ∉ dom(s_{k−1})` or `T(s_{k−1}, a_k) ∉ B_k`), then `s_{k−1} ∈ B_{k−1}` does not transition under `a_k` into `B_k`. Because `B_{k−1} →^{a_k}_r B_k` is an existential edge, there exists a witness `u ∈ B_{k−1}` with `T(u, a_k) ∈ B_k`. Splitting `B_{k−1}` into `{v ∈ B_{k−1} | T(v, a_k) ∈ B_k}` (containing `u`) and its complement in `B_{k−1}` (containing `s_{k−1}`) produces two nonempty blocks.
- If concrete simulation reaches `s_L ∈ B_L` with `G(s_L) = 0`, then `Ḡ_r(B_L) = 1` yields a witness `u ∈ B_L` with `G(u) = 1`. Splitting `B_L` into `B_L ∩ G` and `B_L \ G` produces two nonempty blocks.

In both cases, `|S / ≡_{r+1}| ≥ |S / ≡_r| + 1`. Since `|S / ≡_r| ≤ n` cannot exceed `n`, at most `n − |S / ≡_0| ≤ n − 1` splits can occur before termination. Tightness is achieved explicitly on `S = {0, 1, ..., n − 1}` with `s_0 = 0`, single action `a`, goal `G = {n − 1}`, `T(0, a)` undefined, and `T(k, a) = k + 1` for every `1 ≤ k ≤ n − 2`, initialized at `≡_0 = ⊤`. Round `0` fails goal validation at `0` and peels off `{n − 1}`. Each subsequent round `r = 1, ..., n − 2` proposes the abstract path `{0, ..., n − 1 − r} → {n − r} → ... → {n − 1}`, fails immediately at `T(0, a)`, and peels off the unique witness `{n − 1 − r}`. After exact `n − 1` splits, `{0}` becomes an isolated singleton block with no outgoing edge and CEGAR certifies unreachability. QED.

## Discrete Gronwall Rollout Error and Skill-JEPA Horizon Compression

Real-world predictive abstractions rarely commute with zero error. Instead, an encoder `E : S → Z` into a Lawvere quasimetric space `(Z, d_Z)` and a latent transition predictor `F : Z × A → Z` exhibit a bounded one-step commutation defect `δ ≥ 0` and Lipschitz factor `L_F ≥ 0`.

$$\sup_{s \in S,\, a \in A} d_Z\bigl(E(T(s, a)),\, F(E(s), a)\bigr) \le \delta$$

$$\forall z_1, z_2 \in Z,\, a \in A,\qquad d_Z\bigl(F(z_1, a),\, F(z_2, a)\bigr) \le L_F \, d_Z(z_1, z_2)$$

Starting from `ẑ_0 = E(s_0)`, an open-loop `H`-step latent rollout evolves by `ẑ_{t+1} = F(ẑ_t, a_t)` alongside true concrete states `s_{t+1} = T(s_t, a_t)`.

**Theorem 3.4 (Exact δ-Commuting Discrete Gronwall Rollout Bound).** For any action sequence `(a_0, ..., a_{H−1})` and any directed Lawvere quasimetric `d_Z`, the `H`-step latent prediction error `e_H := d_Z(E(s_H), ẑ_H)` satisfies

$$e_H \le \begin{cases} \delta \cdot \dfrac{L_F^H - 1}{L_F - 1} & \text{if } L_F \neq 1 \\[10pt] \delta \cdot H & \text{if } L_F = 1 \end{cases}$$

In the contractive regime `0 ≤ L_F < 1`, rollout error stays uniformly bounded across all horizons `H ≥ 0`:

$$e_H < \frac{\delta}{1 - L_F}$$

Every regime bound is attained with exact equality.

**Proof.** For `H = 0`, `e_0 = d_Z(E(s_0), E(s_0)) = 0`. For each step `t ≥ 0`, applying the directed triangle inequality in `(Z, d_Z)`, the one-step defect bound, and the directed Lipschitz condition gives

$$e_{t+1} = d_Z\bigl(E(T(s_t, a_t)),\, F(\hat{z}_t, a_t)\bigr) \le d_Z\bigl(E(T(s_t, a_t)),\, F(E(s_t), a_t)\bigr) + d_Z\bigl(F(E(s_t), a_t),\, F(\hat{z}_t, a_t)\bigr)$$

$$e_{t+1} \le \delta + L_F \, e_t$$

Unrolling this linear recurrence from `e_0 = 0` yields `e_H ≤ δ · Σ_{j=0}^{H−1} L_F^j`. Summing the geometric series gives `δ H` for `L_F = 1`, `δ (L_F^H − 1) / (L_F − 1)` for `L_F ≠ 1`, and `δ (1 − L_F^H) / (1 − L_F) < δ / (1 − L_F)` for `0 ≤ L_F < 1`. Exact equality holds on `Z = ℝ` with `d_Z(u, v) = max(0, v − u)` (or `|v − u|`), `E(s) = s`, `T(s, a) = L_F s`, and `F(z, a) = L_F z + δ`. QED.

Notice that Theorem 3.4 does not require symmetry of `d_Z`. It holds natively for any Lawvere quasimetric.

**Corollary 3.5 (Skill-JEPA Macro-Horizon Compression).** Suppose horizon `H = m k` is rolled out via `m = H / k` applications of a direct `k`-step temporal skill predictor `F^{(k)}` with single-skill defect `δ_k` and Lipschitz factor `L_k`. Then

$$d_Z\bigl(E(s_H),\, \hat{z}_H^{(k)}\bigr) \le \delta_k \cdot \frac{L_k^{H/k} - 1}{L_k - 1}$$

Two sharply contrasting regimes arise:

- **Sub-multiplicative skill stability (`L_k < L_F^k`).** When intermediate fast unstable modes damp out or stabilize at skill boundaries so that `L_k ≈ L_F > 1` with comparable defect `δ_k ≈ δ`, replacing primitive `1`-step rollouts with `k`-step macro rollouts cuts the chaotic error exponent from `L_F^H` down to `L_F^{H/k}`, yielding an exponential worst-case accuracy gain of order `L_F^{H(1 − 1/k)}`.
- **Naive composition null case.** If `F^{(k)}` is merely `k`-fold iteration of the primitive predictor `F`, then `L_k = L_F^k` and `δ_k = δ (L_F^k − 1) / (L_F − 1)`, substituting back into the bound gives the exact original primitive error `δ (L_F^H − 1) / (L_F − 1)` with zero improvement.

**Proof.** Applying Theorem 3.4 to the `k`-step coarse transition map `T^{(k)}` and skill predictor `F^{(k)}` over `m = H / k` macro steps immediately yields the stated bound. Substituting `L_k = L_F^k` and `δ_k = δ (L_F^k − 1) / (L_F − 1)` cancels `(L_F^k − 1)` identically, recovering the primitive bound. QED.

Temporal abstraction improves world-model horizons specifically because direct macro predictors can learn slow invariant transitions with `L_k < L_F^k`, not merely because they skip intermediate bookkeeping.

## Representation Collapse Obstruction

Joint-embedding predictive architectures (JEPA) minimize latent prediction error directly in `Z`. Without an explicit anti-collapse constraint, pure latent prediction admits a trivial zero-loss global optimum that erases all task information.

**Proposition 3.6 (Trivial Zero-Loss Collapse).** Consider the latent prediction risk

$$\mathcal{L}_{\mathrm{pred}}(E, F) = \mathbb{E}_{(s, a)}\Bigl[ d_Z\bigl(E(T(s, a)),\, F(E(s), a)\bigr) \Bigr]$$

For every constant encoder `E(s) ≡ c` and constant predictor `F(z, a) ≡ c`, reflexivity `d_Z(c, c) = 0` yields `L_pred(E, F) = 0` while achieving zero mutual information `I(S : E(S)) = 0` and zero entropy `H(E(S)) = 0`.

**Proof.** Substituting `E(T(s, a)) = c` and `F(E(s), a) = c` gives `d_Z(c, c) = 0` pointwise, so the expectation vanishes identically. Since `E(S)` is deterministic constant `c`, `H(E(S)) = 0`, whence `0 ≤ I(S : E(S)) ≤ H(E(S)) = 0`. QED.

Preventing collapse while maintaining task solvability imposes exact information-theoretic and geometric lower bounds.

**Theorem 3.7 (Anti-Collapse Entropy and Covariance Trace Bounds).** Let `M = |S / ∼_bisim|` be the number of goal-respecting bisimulation classes, with class probabilities `p_1, ..., p_M > 0` under state distribution `μ` and bisimulation Shannon entropy `H_bisim = −Σ_{i=1}^M p_i log₂ p_i`. For every deterministic encoder `E : S → Z` that separates all `M` bisimulation classes (`ker(E) ≤ ∼_bisim`):

1. **Information Lower Bound.** Both representation entropy and state-representation mutual information obey

$$I\bigl(S : E(S)\bigr) = H\bigl(E(S)\bigr) \ge H_{\mathrm{bisim}}$$

Under uniform class weights (or Hartley cardinality entropy `H_0`), `H(E(S)) ≥ log₂ M`.
2. **Euclidean Variance Trace Bound.** If `Z = ℝ^d` and distinct bisimulation classes are separated by at least `ε > 0` in Euclidean norm (`‖E(s_i) − E(s_j)‖₂ ≥ ε` whenever `s_i ≁_bisim s_j`), then the representation covariance matrix `Σ = Cov(E(S))` satisfies

$$\operatorname{tr}(\Sigma) \ge \frac{\varepsilon^2}{2}\left(1 - \sum_{i=1}^{M} p_i^2\right)$$

Under uniform class weights `p_i = 1 / M`, this reduces to `tr(Σ) ≥ (ε² / 2)(1 − 1 / M)`, achieved with exact equality by a regular `(M − 1)`-simplex of edge length `ε`.

**Proof.** For Part 1, because `E` is deterministic, `H(E(S) | S) = 0`, so `I(S : E(S)) = H(E(S))`. By Theorem 3.2 Part 2, `ker(E) ≤ ∼_bisim` forces `H(E(S)) ≥ H_bisim`.

For Part 2, let `S_1, S_2` be independent draws from `μ`. Using the standard identity `E[‖X − E[X]‖₂²] = (1/2) E[‖X_1 − X_2‖₂²]` and noting that `S_1` and `S_2` fall in distinct bisimulation classes with probability `1 − Σ_{i=1}^M p_i²`, where `‖E(S_1) − E(S_2)‖₂² ≥ ε²`:

$$\operatorname{tr}(\Sigma) = \frac{1}{2}\, \mathbb{E}\bigl[\|E(S_1) - E(S_2)\|_2^2\bigr] \ge \frac{\varepsilon^2}{2} \, \Pr\bigl[S_1 \not\sim_{\mathrm{bisim}} S_2\bigr] = \frac{\varepsilon^2}{2}\left(1 - \sum_{i=1}^{M} p_i^2\right)$$

Placing `M` uniform class centroids at the vertices of a regular `(M − 1)`-simplex of edge length `ε` puts every distinct pair at exact distance `ε`, attaining equality. QED.

Theorem 3.7 proves why variance, covariance, or contrastive anti-collapse regularization is not an ad-hoc training heuristic. It is a mathematical necessity whenever latent dynamics are learned without pixel-level reconstruction.
