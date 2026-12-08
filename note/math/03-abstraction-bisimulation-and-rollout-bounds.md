# Abstraction Bisimulation and Rollout Bounds

Solving large factored state spaces requires compressing concrete configurations into sound abstract representations while bounding prediction drift across multi-step latent rollouts. Axiom `L3` formalizes goal-indexed factored quotients in the complete partition lattice, upgrades bisimulation to preserve exact Lawvere edge costs `w(s, a)`, replaces broken bottom-up pairwise merging with top-down coinductive Moore partition refinement (producing the exact same greatest fixed point as Hopcroft / Paige-Tarjan refinement), separates white-box symbolic CEGAR from black-box compositional `P_DSL` CEGAR, proves **Discrete Contraction Impossibility** on separated `ℕ`-valued metrics alongside exact integer cross-multiplied `ℚ_≥0` contraction bounds, and establishes discrete cardinality anti-collapse lower bounds.

## Partition Lattice and Compositional Predicate Galois Connection

Every state encoder `E : S → Z` induces a kernel equivalence relation `ker(E)` on `S` defined by `x ker(E) y ⇔ E(x) = E(y)`. Let `Part(S)` denote the collection of all equivalence relations on `S`, ordered by refinement:

$${\equiv_1} \le {\equiv_2} \iff \forall x, y \in S,\; \bigl(x \equiv_1 y \implies x \equiv_2 y\bigr)$$

Under refinement order, a smaller relation is finer (retains more distinctions) and a larger relation is coarser (compresses more states together). Discrete equality `⊥` is the minimum element and the single-block partition `⊤` is the maximum element.

**Proposition 3.1 (Complete Partition Lattice and Predicate Galois Connection).**

1. **Complete Lattice.** `(Part(S), ≤)` is a complete lattice with meet `⋀_i ≡_i = ⋂_i ≡_i` and join `⋁_i ≡_i = (⋃_i ≡_i)^*` (transitive closure of union).
2. **Predicate Galois Connection.** For any predicate family `Π ⊆ 2^S` (in Base v2 drawn from the compositional discrete predicate grammar `P_DSL` over observable `Event` streams) and any partition `≡ ∈ Part(S)`, define:

$$x \mathrel{\mathrm{Ker}(\Pi)} y \iff \forall p \in \Pi,\; (x \in p \iff y \in p)$$

$$\mathrm{Sat}(\equiv) := \bigl\{ p \subseteq S \mid \forall x, y \in S,\; x \equiv y \implies (x \in p \iff y \in p) \bigr\}$$

Then `(Ker, Sat)` forms an exact antitone Galois connection:

$$\Pi \subseteq \mathrm{Sat}(\equiv) \iff {\equiv} \le \mathrm{Ker}(\Pi)$$

**Proof.** Intersections of equivalence relations remain equivalence relations, giving the greatest lower bound. Any equivalence relation containing `⋃_i ≡_i` must contain its transitive closure `(⋃_i ≡_i)^*`, which is itself an equivalence relation, giving the least upper bound. Finally, `Π ⊆ Sat(≡)` states that every `p ∈ Π` is constant on every class of `≡`, which is logically equivalent to `≡ ≤ Ker(Π)`. QED.

Adding a separating predicate `p ∉ Sat(Ker(Π))` strictly refines `Ker(Π)` to `Ker(Π) ∧ Ker({p})`.

## Weighted Lawvere Bisimulation and Coinductive Moore Merge

Cost-blind bisimulation destroys shortest-path problem geometry `d*`, and a single global quotient over all possible goals collapses to `⊥ = S`. Base v2 resolves both failures directly in Definition 3.1.

Consider a weighted deterministic labeled transition system `(S, M, T, w, G)` with partial transition `T : S × M ⇀ S`, admissible action set `dom(s) = {a ∈ M | T(s, a) defined}`, exact integer edge cost `w : S × M → ℕ ∪ {∞}`, and target predicate `G : S → {0, 1}`.

**Definition 3.1 (Goal-Indexed Weighted Lawvere Bisimulation).** An equivalence relation `∼ ∈ Part(S)` is a **weighted Lawvere bisimulation for goal `G`** when every pair `s_1 ∼ s_2` satisfies four conditions:

1. `G(s_1) = G(s_2)` (goal agreement).
2. `dom(s_1) = dom(s_2)` (admissible action domain agreement).
3. For every `a ∈ dom(s_1)`, **`w(s_1, a) = w(s_2, a)`** (exact execution cost agreement).
4. For every `a ∈ dom(s_1)`, `T(s_1, a) ∼ T(s_2, a)` (coinductive transition closure).

**Why Conditions 3, Goal-Indexing, and Factored Scope Matter:**
- **Cost-Blind Counterexample.** Let `S = {s_1, s_2, g}`, `G = {g}`, `T(s_1, a) = T(s_2, a) = T(s_1, b) = T(s_2, b) = g`, with `w(s_1, a) = 1`, `w(s_2, a) = 100`, and `w(s_1, b) = w(s_2, b) = 50`. Omitting Condition 3 merges `s_1 ∼ s_2`, destroying `d^*(s_1, G) = 1` vs `d^*(s_2, G) = 50`.
- **Multi-Goal Collapse Counterexample and Factored Quotient Scope.** Any single global quotient `q` required to respect every singleton goal `G_y = {y}` simultaneously satisfies `q(x) = q(y) ⇒ G_y(x) = G_y(y) = 1 ⇒ x = y`, collapsing to `⊥ = S` (zero compression). Base v2 therefore maintains **goal-indexed factored quotients `q_G = q_1 × ... × q_m : S → Z_1 × ... × Z_m`** over sparse causally coupled state slots. Slot-factored quotients `q_1 × ... × q_m` are always **sound refinements** (`ker(q_1 × ... × q_m) ≤ ∼_{bisim, G}`) whenever each slot preserves its relevant distinctions, and they match the exact coarsest quotient `S / ∼_{bisim, G}` **if and only if `∼_{bisim, G}` is a product equivalence relation `∼_{bisim, G} = (∏_j ∼_j)|_S`** (context-independent slot equivalence across every slot, so the entire partition is a Cartesian grid restricted to `S`). Merely requiring each individual equivalence class to be a Cartesian rectangle of slot subsets is strictly weaker and insufficient (for instance, on `{0, 1} × {0, 1}`, the 3-block T-partition `{{(0, 0), (0, 1)}, {(1, 0)}, {(1, 1)}}` consists solely of rectangular classes yet cannot be expressed as `q_1 × q_2`). On non-product dependencies such as XOR (`obs[0] XOR obs[1] == 1`) or context-dependent slot refinements, no slot-independent product `q_1 × q_2` matches `S / ∼_{bisim, G}` without either a joint relational predicate in `P_DSL` or a joint quotient block.

An encoder `E : S → Z` is a **sound weighted commuting abstraction** when there exist abstract dynamics `T̄ : Z × M ⇀ Z`, abstract edge costs `w̄ : Z × M → ℕ ∪ {∞}`, and abstract goal `Ḡ : Z → {0, 1}` satisfying `Ḡ(E(s)) = G(s)`, `dom(E(s)) = dom(s)`, `w̄(E(s), a) = w(s, a)`, and `E(T(s, a)) = T̄(E(s), a)` for all `s ∈ S, a ∈ dom(s)`.

**Why Local Bottom-Up Pairwise Merge Fails (4-State Paired 2-Cycle Counterexample).** Let `S = {x_1, x_2, y_1, y_2}`, single unit-cost action `a`, goal `G = {y_1, y_2}`, and transitions `T(x_1, a) = y_1`, `T(y_1, a) = x_1`, `T(x_2, a) = y_2`, `T(y_2, a) = x_2`.
- The unique coarsest weighted bisimulation `S / ∼_bisim` has **2 classes**: `X = {x_1, x_2}` and `Y = {y_1, y_2}`.
- Starting from the fine partition `⊥ = {{x_1}, {x_2}, {y_1}, {y_2}}`, local bottom-up pairwise merging tests each pair in isolation: `{x_1}` and `{x_2}` cannot merge because `T(x_1, a) = y_1` and `T(x_2, a) = y_2` lie in distinct classes `{y_1} ≠ {y_2}`, and symmetrically `{y_1}` and `{y_2}` cannot merge because `{x_1} ≠ {x_2}`. Pairwise merging stalls permanently at **4 classes**.

Because bisimulation `∼_bisim` is a **greatest fixed point (coinductive)**, mutually dependent bisimilar cycles justify each other simultaneously. Move 1 `Merge` therefore runs **top-down coinductive Moore partition refinement** (`O(|M||S|^2)` in the reference implementation, computing the exact same greatest fixed point `ν F_ref` as Hopcroft / Paige-Tarjan `O(|M||S| log |S|)`).

**Theorem 3.2 (Unique Coarsest Weighted Bisimulation and Coinductive Moore Convergence).** Let `(S, M, T, w, G)` be a weighted deterministic transition system.

1. **Existence, Uniqueness, and Metric Preservation.** There exists a unique coarsest weighted Lawvere bisimulation `∼_bisim ∈ Part(S)`, and the quotient projection `q : S → S / ∼_bisim` preserves exact shortest-path distance `d^*(s, G) = d^*_{Z}(q(s), Ḡ)` for every `s ∈ S`.
2. **Exact Discrete Cardinality Lower Bound.** Every sound weighted commuting abstraction `E : S → Z` satisfies `ker(E) ≤ ∼_bisim`, forcing the exact discrete lower bound:

$$|E(S)| \ge \bigl|S / {\sim_{\mathrm{bisim}}}\bigr|$$

3. **Coinductive Moore Partition Refinement Convergence.** On any finite `(S, M, T, w, G)` with `|S| = n`, initializing `∼_0` by grouping states with identical `(G(s), dom(s), w(s, ·))` signatures and iteratively splitting any block `B` whose elements transition under some `a ∈ M` into distinct current blocks terminates in at most `n − 1` splits (`O(|M| n^2)` via Moore refinement, or `O(|M| n log n)` via Hopcroft / Paige-Tarjan splitting) at the exact unique minimal quotient `S / ∼_bisim` (including collapsing the 4-state paired 2-cycle to `2` classes in `0` additional splits after initialization).
4. **Analytic Extension (Stochastic Causal States and Exact Deterministic Equivalence Condition).** For a stochastic transducer or POMDP with history space `H` and action-conditioned future observation law `P(O_future | h, a_future)` under an exploration policy inducing state distribution `μ`, Crutchfield causal equivalence `h_1 ∼_ε h_2 ⇔ ∀ a_future, P(O_future | h_1, a_future) = P(O_future | h_2, a_future)` defines the unique minimal predictive sufficient statistic with policy-dependent statistical complexity `C_μ = H_μ(ε(H))`. In the deterministic limit, `∼_ε = ∼_bisim` **if and only if** both `∼_bisim ≤ ker(O)` (no extraneous nuisance labels distinguishing bisimilar states) **and** `∼_ε ≤ ∼_0` (observations determine the base `(G(s), dom(s), w(s, ·))` signature, making `∼_ε` a weighted bisimulation). Whenever `∼_ε ≤ ∼_0` holds yet `O` also emits irrelevant nuisance tags (such as `O(s_1) = (0, red)` vs `O(s_2) = (0, blue)` on two states with identical `G`, `dom`, `w`, and futures), `∼_bisim ≰ ker(O)` and `∼_ε` is strictly finer than `∼_bisim` (`∼_ε < ∼_bisim`).

**Proof.** For Part 1, let `ℬ` be the family of all weighted Lawvere bisimulations for `G`. Clearly `⊥ ∈ ℬ`. Set `∼_bisim := ⋁ ℬ = (⋃ ℬ)^*`. Inducting along any finite equivalence chain `s = u_0 ∼_{i_1} ... ∼_{i_m} u_m = t` preserves `G`, `dom`, exact edge weights `w(·, a)`, and maps `T(s, a)` to `T(t, a)` via a chain of the same relations, proving `∼_bisim ∈ ℬ`. Because every concrete edge projects to an abstract edge of equal cost and every abstract path lifts step-by-step to a concrete path of equal cost starting from any representative `s ∈ B`, `d^*(s, G) = d^*_Z(q(s), Ḡ)`.

For Part 2, soundness of `E` implies `ker(E) ∈ ℬ`, so `ker(E) ≤ ∼_bisim`. Hence `E(S) ↠ S / ∼_bisim` is surjective, forcing `|E(S)| ≥ |S / ∼_bisim|`.

For Part 3, define the monotone refinement operator `F_ref(∼)` where `s F_ref(∼) t` iff `s ∼_0 t` and `∀ a ∈ dom(s), T(s, a) ∼ T(t, a)`. By Knaster-Tarski on the finite lattice `Part(S)`, iterating `∼_{k+1} = F_ref(∼_k)` downward from `∼_0` decreases strictly while `∼_{k+1} ≠ ∼_k` (increasing block count by at least `1` per step, hence at most `n − 1` steps) and reaches the greatest fixed point `ν F_ref = ∼_bisim`. Top-down Moore refinement computes this fixed point directly in `O(|M| n^2)` time, and Hopcroft / Paige-Tarjan splitting computes the identical fixed point in `O(|M| n log n)` time.

For Part 4, in the deterministic limit `s_1 ∼_ε s_2` means `∀ a_future ∈ M*, O(T(s_1, a_future)) = O(T(s_2, a_future))`. If `∼_bisim ≤ ker(O)` and `∼_ε ≤ ∼_0`, then (a) induction on `|a_future|` using transition closure of `∼_bisim` yields `∼_bisim ≤ ∼_ε`, and (b) because `∼_ε` is automatically transition-closed (`s_1 ∼_ε s_2 ⇒ T(s_1, a) ∼_ε T(s_2, a)` by prepending `a` to `a_future`) and satisfies `∼_ε ≤ ∼_0`, `∼_ε` is itself a weighted Lawvere bisimulation, hence `∼_ε ≤ ∼_bisim`. Together `∼_ε = ∼_bisim`. Conversely, if `∼_ε = ∼_bisim`, taking empty `a_future = ε` yields `∼_bisim = ∼_ε ≤ ker(O)`, and `∼_ε = ∼_bisim ≤ ∼_0` by Definition 3.1. If `∼_ε ≤ ∼_0` and `O(s_1) = (0, red) ≠ (0, blue) = O(s_2)` while `s_1 ∼_bisim s_2`, then `∼_ε ≤ ∼_bisim` (since `∼_ε` is a weighted bisimulation) yet `∼_bisim ≰ ker(O)` and `s_1 ≁_ε s_2`, proving strict refinement `∼_ε < ∼_bisim`. QED.

## White-Box Symbolic CEGAR vs Black-Box Compositional `P_DSL` CEGAR

Counterexample-Guided Abstraction Refinement (CEGAR) refines a coarse partition lazily whenever an abstract plan fails concrete verification. Base v2 separates white-box symbolic verification sharply from black-box empirical interaction.

**Theorem 3.3 (White-Box Symbolic CEGAR vs Black-Box `P_DSL` Empirical CEGAR).** Let `(S, M, T, w, G)` be a finite weighted transition system with `|S| = n ≥ 1` and initial state `s_0 ∈ S`.

1. **White-Box Symbolic Preimage CEGAR (Sound Unreachability).** When the abstract transition graph over `Z_r = S / ≡_r` is built from exact existential preimages (`B →^a_r B' ⇔ ∃ u ∈ B, a ∈ dom(u) ∧ T(u, a) ∈ B'`) and exact existential goals (`Ḡ_r(B) = 1 ⇔ ∃ u ∈ B, G(u) = 1`):
   - **Soundness of Abstract Unreachability:** If no abstract path reaches `Ḡ_r = 1` from `[s_0]_{≡_r}`, then `G` is concretely unreachable from `s_0`.
   - **Strict Refinement Progress and Tight Bound:** Every concrete execution failure of an abstract plan yields a symbolic preimage split dividing at least one block strictly into two nonempty sub-blocks (`|S / ≡_{r+1}| ≥ |S / ≡_r| + 1`), terminating in at most `n − |S / ≡_0| ≤ n − 1` splits with either a verified concrete solution or a sound unreachability certificate. The bound `n − 1` is tight on the `n`-state peeling chain `S = {0, ..., n − 1}` with initial state `s_0 = 0`, `T(0, a)` and `T(n − 1, a)` undefined, `T(k, a) = k + 1` (`1 ≤ k ≤ n − 2`), and `G = {n − 1}`.
2. **Black-Box Empirical `P_DSL` CEGAR (No Unreachability Soundness Without Completeness).** When concrete `S` cannot be enumerated and only observable `Event` streams are accessible:
   - An empirical abstract model `T̂` built from finitely many observed traces is an **under-approximation** of existential edges, so absence of a path in `T̂` **never certifies concrete unreachability** (`d* = ∞`).
   - Whenever an empirical contradiction occurs (`q(s_1) = q(s_2)` yet observed transitions, costs, or goal outcomes disagree), Base v2 synthesizes the minimal-`DL(p)` separating predicate `p ∈ P_DSL` over the compositional discrete grammar (relational comparators `ch[i] == ch[j]`, `ch[i] < ch[j]`, coordinate-relative spatial stencils, integer patch aggregates, bounded temporal latches, and witness-pair relational/XOR combinations for coupled channels where every unary predicate has zero gain).
   - Provided `P_DSL` separates distinct observable states, every contradiction strictly increases `|S / ≡_r|` by at least `1` with zero `predicateCatalog` and zero hidden-state peeking, terminating in at most `n − 1` splits on finite `S`.

**Proof.** Part 1 holds because every concrete solution projects to an existential abstract path (giving soundness by contrapositive), and every failure at step `k` separates the concrete state `s_{k−1}` from the existential witness `u ∈ B_{k−1}` (or `s_L` from `u ∈ B_L ∩ G`), strictly increasing block count up to at most `n`. On the `n`-state peeling chain from `≡_0 = ⊤`, round `0` peels `{n − 1}` and rounds `1, ..., n − 2` peel `{n − 1 − r}` one by one, taking exactly `n − 1` splits.

For Part 2, an unobserved concrete edge `(s_0, a) → g` can be absent from empirical `T̂` while `d*(s_0, G) = 1 < ∞`, proving empirical abstract unreachability is unsound. For progress, any `p ∈ P_DSL` with `p(s_1) ≠ p(s_2)` on colliding states `q(s_1) = q(s_2)` splits their common block strictly into `{u | p(u) = 1}` (nonempty) and `{u | p(u) = 0}` (nonempty), bounding total splits on finite `S` by `n − 1`. On `obs[0] XOR obs[1] == 1`, unary predicates fail (`obs[0]` alone and `obs[1]` alone each remain mixed), whereas ascending-`DL` enumeration in `P_DSL` directly synthesizes the depth-`2` relational predicate `obs[0] != obs[1]`. QED.

## Discrete Gronwall Bounds and Rational Contraction

Let an encoder `E : S → Z` and a latent transition predictor `F : Z × M → Z` operate over a Lawvere space `(Z, d_Z)` with forward one-step commutation defect `δ_fwd` and Lipschitz factor `L_F`:

$$\sup_{s \in S,\, a \in \mathrm{dom}(s)} d_Z\bigl(E(T(s, a)),\, F(E(s), a)\bigr) \le \delta_{\mathrm{fwd}}$$

$$\forall z_1, z_2 \in Z,\; a \in M,\qquad d_Z\bigl(F(z_1, a),\, F(z_2, a)\bigr) \le L_F \, d_Z(z_1, z_2)$$

Starting from `ẑ_0 = E(s_0)`, open-loop `H`-step rollout evolves by `ẑ_{t+1} = F(ẑ_t, a_t)` alongside concrete states `s_{t+1} = T(s_t, a_t)`, with forward error `e_H := d_Z(E(s_H), ẑ_H)`.

**Theorem 3.4 (Discrete Gronwall Bound, Contraction Impossibility, and Exact `ℚ_≥0` Cross-Multiplication).**

1. **Exact Integer Gronwall Bound (`L_F ∈ ℕ`, `δ_fwd ∈ ℕ`).** Over `(ℕ ∪ {∞}, ≥, +, 0)`, for every horizon `H ∈ ℕ`:

$$e_H \le \delta_{\mathrm{fwd}} \cdot \sum_{j=0}^{H-1} L_F^j = \begin{cases} \delta_{\mathrm{fwd}} \cdot H & \text{if } L_F = 1 \\[6pt] \delta_{\mathrm{fwd}} \cdot \dfrac{L_F^H - 1}{L_F - 1} & \text{if } L_F \ge 2 \\[6pt] \delta_{\mathrm{fwd}} \cdot \mathbf{1}[H \ge 1] & \text{if } L_F = 0 \end{cases}$$

2. **Discrete Contraction Impossibility on Separated `ℕ`-Valued Metrics.** Let `(Z, d_Z)` be any separated integer-valued Lawvere metric space (`d_Z : Z × Z → ℕ ∪ {∞}` with `d_Z(u, v) = 0 ⇒ u = v`) containing unit-distance pairs `d_Z(z_1, z_2) = 1`. If `F(·, a)` satisfies `d_Z(F(z_1, a), F(z_2, a)) ≤ L_F · d_Z(z_1, z_2)` for ANY real constant `0 < L_F < 1`, then for every unit-distance pair, `d_Z(F(z_1, a), F(z_2, a)) ≤ L_F < 1`, which forces `d_Z(F(z_1, a), F(z_2, a)) = 0` and hence `F(z_1, a) = F(z_2, a)`. By induction along paths, `F(·, a)` collapses every unit-step path-connected component of `Z` to a single point. Thus nontrivial strict contractions (`0 < L_F < 1`) are **mathematically impossible** on separated `ℕ`-valued spaces.
3. **Exact Integer Cross-Multiplied Rational Contraction Bound (Finite `ℚ_≥0` Scaling).** On a finite space `Z` with `ℚ_≥0`-valued distances (represented as exact integer fractions) and rational Lipschitz ratio `L_F = p / q` (`p, q ∈ ℕ`, `0 ≤ p < q`), the discrete contraction condition written purely in integers is `q · d_Z(F(z_1, a), F(z_2, a)) ≤ p · d_Z(z_1, z_2)`. For every horizon `H ∈ ℕ`, the exact integer cross-multiplied rollout bound holds with zero floating-point arithmetic:

$$q^H \, e_H \, (q - p) \le \delta_{\mathrm{fwd}} \, q \, (q^H - p^H)$$

yielding the horizon-uniform bound (valid including `δ_fwd = 0`):

$$e_H \, (q - p) \le \delta_{\mathrm{fwd}} \, q \qquad \text{(equivalently } e_H \le \frac{\delta_{\mathrm{fwd}}}{1 - L_F} \text{, with strict } < \text{ guaranteed whenever } \delta_{\mathrm{fwd}} > 0 \text{ and } (p > 0 \text{ or } H = 0) \text{)}$$

Every finite-`H` bound is attained with exact equality (`e_H = δ_fwd Σ_{j=0}^{H−1} L_F^j`), including `e_H = δ_fwd` at `p = 0, H ≥ 1`.
4. **Reverse-Defect Requirement for Admissible Heuristics.** Because `d_Z` is directed (asymmetric), bounding `d_Z(E(s_H), ẑ_H)` uses forward defect `δ_fwd`. Certifying an admissible lower bound on remaining distance to goal `E(g)` via exact Lawvere monus `d_Z(ẑ_H, E(g)) ∸ e_H^{rev} ≤ d_Z(E(s_H), E(g))` (following from `d_Z(ẑ_H, E(g)) ≤ e_H^{rev} + d_Z(E(s_H), E(g))` by Lemma 1.1, valid including `∞` and `d_Z < e_H^{rev}`) requires the **reverse one-step defect**:

$$\delta_{\mathrm{rev}} := \sup_{s \in S,\, a \in \mathrm{dom}(s)} d_Z\bigl(F(E(s), a),\, E(T(s, a))\bigr)$$

bounding `e_H^{rev} := d_Z(ẑ_H, E(s_H))` by the identical Gronwall recurrence with `δ_rev` in place of `δ_fwd`.

**Proof.** At `H = 0`, `e_0 = d_Z(E(s_0), E(s_0)) = 0`. For each step `t ≥ 0`, the directed triangle inequality in `(Z, d_Z)` gives:

$$e_{t+1} = d_Z\bigl(E(T(s_t, a_t)),\, F(\hat{z}_t, a_t)\bigr) \le d_Z\bigl(E(T(s_t, a_t)),\, F(E(s_t), a_t)\bigr) + d_Z\bigl(F(E(s_t), a_t),\, F(\hat{z}_t, a_t)\bigr) \le \delta_{\mathrm{fwd}} + L_F \, e_t$$

Unrolling from `e_0 = 0` yields `e_H ≤ δ_fwd Σ_{j=0}^{H−1} L_F^j`, establishing Part 1. Part 2 follows immediately since the only nonnegative integer strictly less than `1` is `0`.

For Part 3, multiplying `e_{t+1} ≤ δ_fwd + (p / q) e_t` by `q` gives `q e_{t+1} ≤ q δ_fwd + p e_t`. By induction on `H`, `q^H e_H ≤ δ_fwd q Σ_{j=0}^{H−1} p^j q^{H−1−j}`. Multiplying both sides by `(q − p) > 0` telescopes the finite integer sum `(q − p) Σ_{j=0}^{H−1} p^j q^{H−1−j} = q^H − p^H`, giving `q^H e_H (q − p) ≤ δ_fwd q (q^H − p^H)`. Since `p^H ≥ 0`, `q^H − p^H ≤ q^H` (strictly `< q^H` when `p > 0` or `H = 0` with `δ_fwd > 0`), and dividing by `q^H > 0` yields `e_H (q − p) ≤ δ_fwd q`, which holds cleanly at `δ_fwd = 0` (`0 ≤ 0`, avoiding the `0 < 0` failure).

For Part 4, `d_Z(ẑ_H, E(g)) ≤ d_Z(ẑ_H, E(s_H)) + d_Z(E(s_H), E(g)) = e_H^{rev} + d_Z(E(s_H), E(g))`, where `e_{t+1}^{rev} ≤ d_Z(F(ẑ_t, a_t), F(E(s_t), a_t)) + d_Z(F(E(s_t), a_t), E(T(s_t, a_t))) ≤ L_F e_t^{rev} + δ_rev`. QED.

**Corollary 3.5 (Guarded Skill-JEPA Macro-Horizon Compression).** Suppose horizon `H = m k` is rolled out via `m = H / k` applications of a direct `k`-step macro predictor `F^{(k)}` with single-skill defect `δ_k` and Lipschitz factor `L_k`. Then:

$$d_Z\bigl(E(s_H),\, \hat{z}_H^{(k)}\bigr) \le \begin{cases} \delta_k \cdot \dfrac{L_k^{H/k} - 1}{L_k - 1} & \text{if } L_k \ne 1 \\[10pt] \delta_k \cdot \dfrac{H}{k} & \text{if } L_k = 1 \end{cases}$$

- **Sub-multiplicative skill stability (`L_k < L_F^k`).** When fast transient modes damp at skill boundaries so `L_k < L_F^k` with comparable defect `δ_k ≈ δ`, `k`-step macro rollouts compress the chaotic growth exponent from `L_F^H` down to `L_k^{H/k}`.
- **Naive composition null case (both `L_F ≠ 1` and `L_F = 1`).** If `F^{(k)}` is merely `k`-fold iteration of primitive `F`, then `L_k = L_F^k`. When `L_F ≠ 1`, `δ_k = δ (L_F^k − 1) / (L_F − 1)`, so substituting into the `L_k ≠ 1` branch cancels `(L_F^k − 1)` and recovers `δ (L_F^H − 1) / (L_F − 1)`. When `L_F = 1`, `L_k = 1` and `δ_k = δ · k`, so substituting into the guarded `L_k = 1` branch yields `(δ k)(H / k) = δ H`, again giving zero improvement.

**Proof.** Apply Theorem 3.4 to `T^{(k)}` and `F^{(k)}` over `m = H / k` steps, handling `L_k ≠ 1` and `L_k = 1` explicitly. QED.

## Discrete Anti-Collapse Bounds

Pure latent prediction risk without distinction constraints admits a trivial zero-loss collapse.

**Proposition 3.6 (Trivial Zero-Loss Collapse).** For any constant encoder `E(s) ≡ c` and constant predictor `F(z, a) ≡ c`, reflexivity `d_Z(c, c) = 0` yields `d_Z(E(T(s, a)), F(E(s), a)) = 0` pointwise across every transition `(s, a)`, while collapsing all concrete distinctions (`|E(S)| = 1`).

**Proof.** Substituting `E(T(s, a)) = c` and `F(E(s), a) = c` gives `d_Z(c, c) = 0` identically on all transitions. QED.

**Theorem 3.7 (Discrete Cardinality Anti-Collapse Bound and Analytic Euclidean Extension).** Let `M = |S / ∼_bisim|` be the number of goal-respecting weighted Lawvere bisimulation classes. For every deterministic encoder `E : S → Z` separating all `M` bisimulation classes (`ker(E) ≤ ∼_bisim`):

1. **Primary Discrete Cardinality Lower Bound (Base).** The realized abstract image cardinality and minimum integer representation bit-width obey:

$$|E(S)| \ge M, \qquad \lceil \log_2 |E(S)| \rceil \ge \lceil \log_2 M \rceil$$

with equality attained by the exact minimal quotient `q : S → S / ∼_bisim`.
2. **Analytic Limit Extension (Continuous Entropy and Euclidean Variance Trace).** Under any state distribution `μ` inducing class probabilities `p_1, ..., p_M > 0` with bisimulation Shannon entropy `H_bisim = −Σ_{i=1}^M p_i log_2 p_i`:
   - `I(S : E(S)) = H(E(S)) ≥ H_bisim`.
   - If `Z = ℝ^d` and distinct bisimulation classes are separated by at least `ε > 0` in Euclidean norm (`‖E(s_i) − E(s_j)‖_2 ≥ ε` whenever `s_i ≁_bisim s_j`), then `Σ = Cov(E(S))` obeys:

$$\operatorname{tr}(\Sigma) \ge \frac{\varepsilon^2}{2}\left(1 - \sum_{i=1}^{M} p_i^2\right)$$

Under uniform class weights `p_i = 1 / M`, this reduces to `tr(Σ) ≥ (ε² / 2)(1 − 1 / M)`, **attained with exact equality by a regular `(M − 1)`-simplex of edge length `ε` if and only if ambient dimension satisfies `d ≥ M − 1`** (when `d < M − 1`, the regular `(M − 1)`-simplex does not embed isometrically in `ℝ^d` and the inequality is strict for `M ≥ d + 2`).

**Proof.** Part 1 follows immediately from Theorem 3.2 Part 2 since `E(S) ↠ S / ∼_bisim` is surjective. For Part 2, determinism of `E` gives `H(E(S) | S) = 0`, so `I(S : E(S)) = H(E(S)) ≥ H_bisim` by the data processing inequality. For independent `S_1, S_2 ∼ μ`, `tr(Σ) = (1/2) E[‖E(S_1) − E(S_2)‖_2^2] ≥ (ε² / 2) Pr[S_1 ≁_bisim S_2] = (ε² / 2)(1 − Σ p_i²)`. Equality requires `‖E(s_i) − E(s_j)‖_2 = ε` for all `M(M − 1) / 2` distinct class pairs simultaneously, which characterizes an equidistant `M`-point set in `ℝ^d` (a regular `(M − 1)`-simplex) and exists in `ℝ^d` if and only if `d ≥ M − 1`. QED.
