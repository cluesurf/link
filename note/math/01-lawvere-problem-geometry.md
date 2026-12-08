# Lawvere Problem Geometry

Deterministic problem solving is inherently directional. Actions such as breaking an object, consuming a resource, locking a one-way door, or hashing a state create shortest-path distances where reaching `y` from `x` costs far less than returning from `y` to `x`, or where return is impossible altogether. Symmetric Euclidean distances erase this geometry. Axiom `L1` models every deterministic problem space as a Lawvere metric space and lifts that geometry functorially to belief distributions under partial observability.

## Enriched Category Formulation

Let `V` denote the extended nonnegative real line `[0, ∞]` ordered by the reverse inequality `≥`, equipped with extended addition `+` (with `a + ∞ = ∞ + a = ∞`) and monoidal unit `0`. Under this ordering, a morphism `a → b` in `V` exists if and only if `a ≥ b`, making `V` a complete symmetric monoidal closed poset (a quantale).

**Definition 1.1 (Lawvere Metric Space).** A Lawvere metric space `(S, d)` is a `V`-enriched category. Concretely, it consists of a set of states `S` and an extended directed quasimetric `d : S × S → [0, ∞]` satisfying two axioms for all `x, y, z ∈ S`.

$$d(x, x) = 0$$

$$d(x, z) \le d(x, y) + d(y, z)$$

Neither symmetry (`d(x, y) = d(y, x)`) nor separation (`d(x, y) = 0 ⇒ x = y`) is assumed. Unreachability from `x` to `y` corresponds directly to `d(x, y) = ∞`.

Every weighted directed transition graph `G = (S, A, T, w)` with nonnegative step costs `w(s, a) ≥ 0` induces a canonical Lawvere metric space `(S, d^*)` where `d^*(x, y)` is the infimum of cumulative path cost over all finite admissible trajectories from `x` to `y`, taking value `∞` when no path exists.

## Internal Hom and Exact Monus

Because `V` is a quantale, addition admits an exact right adjoint called the extended monus `∸`.

**Definition 1.2 (Extended Monus).** For any `a, b ∈ [0, ∞]`, define

$$a \mathbin{\dot{-}} b := \inf \bigl\{ c \in [0, \infty] \mid b + c \ge a \bigr\}$$

Evaluating all four finiteness regimes gives an explicit, total formula with zero undefined `∞ − ∞` forms.

$$a \mathbin{\dot{-}} b = \begin{cases} \max(0,\, a - b) & \text{if } a < \infty \text{ and } b < \infty \\ \infty & \text{if } a = \infty \text{ and } b < \infty \\ 0 & \text{if } b = \infty \end{cases}$$

**Lemma 1.1 (Monus Adjunction).** For all `a, b, c ∈ [0, ∞]`,

$$b + c \ge a \iff c \ge a \mathbin{\dot{-}} b$$

Furthermore, `a ∸ 0 = a` for every `a ∈ [0, ∞]`.

**Proof.** When `a` and `b` are finite, `b + c ≥ a` holds if and only if `c ≥ a − b`, which for nonnegative `c` is equivalent to `c ≥ max(0, a − b)` (including `c = ∞`). When `a = ∞` and `b < ∞`, `b + c ≥ ∞` holds if and only if `c = ∞`, matching `c ≥ ∞`. When `b = ∞`, both `∞ + c ≥ a` and `c ≥ 0` hold identically for every `c ∈ [0, ∞]`. Setting `b = 0` yields `max(0, a) = a` for finite `a` and `∞ ∸ 0 = ∞` for `a = ∞`. QED.

## Exact Lawvere-Yoneda Potential Universality

The enriched Yoneda lemma yields an unconditional exact potential representation of every extended directed quasimetric, including disconnected spaces with `∞` distances.

**Theorem 1.1 (Exact Lawvere-Yoneda Isometry).** For every Lawvere metric space `(S, d)` and all `x, y ∈ S`,

$$d(x, y) = \sup_{z \in S} \bigl( d(z, y) \mathbin{\dot{-}} d(z, x) \bigr) = \sup_{z \in S} \bigl( d(x, z) \mathbin{\dot{-}} d(y, z) \bigr)$$

**Proof.** Fix `x, y ∈ S`. For the first equality, every `z ∈ S` satisfies the directed triangle inequality

$$d(z, x) + d(x, y) \ge d(z, y)$$

Applying Lemma 1.1 with `a = d(z, y)`, `b = d(z, x)`, and `c = d(x, y)` gives

$$d(x, y) \ge d(z, y) \mathbin{\dot{-}} d(z, x)$$

Taking the supremum over all `z ∈ S` yields `sup_z (d(z, y) ∸ d(z, x)) ≤ d(x, y)`. For the reverse bound, choose `z = x`. Since `d(x, x) = 0`, Lemma 1.1 yields

$$d(x, y) \mathbin{\dot{-}} d(x, x) = d(x, y) \mathbin{\dot{-}} 0 = d(x, y)$$

Hence the supremum is attained at `z = x` and equals `d(x, y)` identically. For the second equality, `d(x, y) + d(y, z) ≥ d(x, z)` yields `d(x, y) ≥ d(x, z) ∸ d(y, z)` by Lemma 1.1, and choosing `z = y` attains `d(x, y) ∸ d(y, y) = d(x, y)`. QED.

Categorically, the map `y(x) := d(−, x)` sends each state `x ∈ S` to a `V`-functor `S^op → V`. The enriched hom in `[S^op, V]` between `y(x)` and `y(y)` is precisely the left supremum above, so Theorem 1.1 states that the Lawvere-Yoneda embedding `y : S → [S^op, V]` is an exact isometry.

## Additive L₁ Obstruction and Tropical L∞ Universality

A common parametric quasimetric family aggregates nonnegative potential differences additively across `k` scalar features `f_1, ..., f_k : S → ℝ`.

$$d_{L_1}(x, y) = \sum_{i=1}^{k} \max\bigl(0,\, f_i(y) - f_i(x)\bigr)$$

This family unconditionally satisfies reflexivity, nonnegativity, and the directed triangle inequality, and it permits strict asymmetry whenever `f_i(y) ≠ f_i(x)`. Despite its structural soundness, it fails to be universal even on three-state directed graphs.

**Theorem 1.2 (Additive L₁ Zero-Curl Obstruction).** Let `d_{L_1}` be any finite additive potential quasimetric of arbitrary dimension `k ≥ 1` on `S`. Define the aggregate potential `Φ(x) = Σ_{i=1}^k f_i(x)`. Then for every pair `x, y ∈ S`,

$$d_{L_1}(x, y) - d_{L_1}(y, x) = \Phi(y) - \Phi(x)$$

Consequently, along every closed cycle `x_0, x_1, ..., x_m = x_0` of length `m ≥ 3`, forward and reverse cycle costs are strictly equal.

$$\sum_{j=0}^{m-1} d_{L_1}(x_j, x_{j+1}) = \sum_{j=0}^{m-1} d_{L_1}(x_{j+1}, x_j)$$

**Proof.** For any real numbers `u, v ∈ ℝ`, the elementary identity

$$\max(0,\, v - u) - \max(0,\, u - v) = v - u$$

holds in both cases `v ≥ u` and `v < u`. Summing over `i = 1, ..., k` gives `d_{L_1}(x, y) − d_{L_1}(y, x) = Φ(y) − Φ(x)`. Summing this difference along any cycle `x_0, ..., x_m = x_0` telescopes identically to `Φ(x_m) − Φ(x_0) = 0`. QED.

**Corollary 1.1 (Unbounded Distortion on Directed Cycles).** Consider the directed `n`-cycle `C_n` (`n ≥ 3`) with unit forward edges `j → (j + 1) mod n` and no reverse edges, so `d^*(j, j + 1) = 1` and `d^*(j + 1, j) = n − 1`. For any additive `L₁` quasimetric `d_{L_1}` of any finite dimension `k`:

- The maximum uniform additive approximation error `ε = max_{x, y} |d_{L_1}(x, y) − d^*(x, y)|` satisfies

$$\varepsilon \ge \frac{n - 2}{2}$$

- Any multiplicative bi-Lipschitz embedding `α d^* ≤ d_{L_1} ≤ β d^*` with `α > 0` satisfies

$$\frac{\beta}{\alpha} \ge n - 1$$

**Proof.** Let `F` and `R` denote the forward and reverse cycle sums of `d_{L_1}` around `C_n`, while `F^* = n` and `R^* = n(n − 1)`. Theorem 1.2 forces `F = R`. For the additive error bound,

$$n(n - 2) = (R^* - F^*) - (R - F) = (R^* - R) + (F - F^*) \le n\varepsilon + n\varepsilon = 2n\varepsilon$$

Dividing by `2n` gives `ε ≥ (n − 2) / 2`. For the multiplicative bound, `R ≥ α R^* = α n(n − 1)` and `F ≤ β F^* = β n`. Equating `F = R` yields `α n(n − 1) ≤ β n`, hence `β / α ≥ n − 1`. QED.

On `C_4`, every additive `L₁` family incurs at least `ε ≥ 1` additive error and at least `3×` distortion regardless of feature dimension `k`. Even on symmetric spaces, `d_{L_1}` lies inside the directed cut cone, which already misses finite graph metrics at five vertices (such as `K_{2,3}`). On asymmetric problem graphs, the obstruction strikes immediately at three vertices whenever a state space contains reversible cycles of unequal forward and reverse cost.

Replacing the outer sum with the tropical supremum removes this obstruction completely.

**Theorem 1.3 (Tropical L∞ Exact Universality and Smooth L_p Approximation).**

1. **Exact Tropical Representation.** For every finite Lawvere metric space `(S, d)` with `|S| = n`, there exist `n` extended potentials `f_1, ..., f_n : S → [0, ∞]` such that for all `x, y ∈ S`,

$$d(x, y) = \max_{1 \le i \le n} \bigl( f_i(y) \mathbin{\dot{-}} f_i(x) \bigr)$$

2. **Smooth Differentiable L_p Universality.** For every finite Lawvere metric space `(S, d)` with finite distances, every `p ∈ [1, ∞)`, and any finite potential family `f_1, ..., f_k : S → ℝ`, the `L_p` asymmetric potential function

$$d_p(x, y) = \left( \sum_{i=1}^{k} \max\bigl(0,\, f_i(y) - f_i(x)\bigr)^p \right)^{1/p}$$

is a valid Lawvere quasimetric on `S`. Choosing `k = n` with the Yoneda potentials `f_z(x) = d(z, x)` satisfies

$$d(x, y) \le d_p(x, y) \le n^{1/p}\, d(x, y)$$

In particular, for any tolerance `ε > 0`, selecting `p ≥ (log n) / log(1 + ε)` yields a differentiable `(1 + ε)`-bi-Lipschitz quasimetric representation of `(S, d)`.

**Proof.** Part 1 is immediate from Theorem 1.1 by enumerating `S = {z_1, ..., z_n}` and setting `f_i(x) = d(z_i, x)`. For Part 2, let `u_i = max(0, f_i(y) − f_i(x))`, `v_i = max(0, f_i(z) − f_i(y))`, and `w_i = max(0, f_i(z) − f_i(x))`. Since `f_i(z) − f_i(x) ≤ u_i + v_i` and `u_i + v_i ≥ 0`, every coordinate satisfies `0 ≤ w_i ≤ u_i + v_i`. Monotonicity of the `ℓ_p` norm on nonnegative vectors and Minkowski's inequality (`p ≥ 1`) yield

$$d_p(x, z) = \|w\|_p \le \|u + v\|_p \le \|u\|_p + \|v\|_p = d_p(x, y) + d_p(y, z)$$

Reflexivity `d_p(x, x) = 0` is immediate. Finally, for any nonnegative vector `w ∈ ℝ^n`, standard norm comparison gives `‖w‖_∞ ≤ ‖w‖_p ≤ n^{1/p} ‖w‖_∞`. Substituting `‖w‖_∞ = d(x, y)` from Part 1 completes the proof. QED.

This explains mathematically why `L_1` potential sums work well on acyclic DAG structures while failing catastrophically on asymmetric loops, and why tropical `max` pooling (or high-`p` `L_p` / interval-union embeddings) is required for general problem geometry.

## Functorial Admissible Heuristics

A morphism `E : (S, d_S) → (Z, d_Z)` in the category of Lawvere metric spaces is precisely a `1`-Lipschitz map satisfying

$$d_Z\bigl(E(x), E(y)\bigr) \le d_S(x, y) \quad \forall x, y \in S$$

For a transition graph `(S, A, T, w)` with induced shortest-path quasimetric `d_S`, a map `E : S → Z` is `1`-Lipschitz if and only if every single admissible edge satisfies `d_Z(E(s), E(T(s, a))) ≤ w(s, a)`.

**Theorem 1.4 (Functorial Admissible and Consistent Heuristic).** Let `E : (S, d_S) → (Z, d_Z)` be a `1`-Lipschitz map and let `G ⊆ S` be a nonempty goal set. Define the heuristic

$$h_G(s) := \inf_{g \in G} d_Z\bigl(E(s), E(g)\bigr)$$

Then three guarantees hold unconditionally.

1. **Global Admissibility.** For every `s ∈ S`, `h_G(s) ≤ d_S(s, G) := inf_{g ∈ G} d_S(s, g)`.
2. **Global Consistency.** For every admissible transition `s' = T(s, a)` of cost `w(s, a)`,

$$h_G(s) \le w(s, a) + h_G(s')$$

3. **Unreachability Certification.** Whenever `h_G(s) = ∞`, no finite-cost concrete path reaches `G` from `s` (`d_S(s, G) = ∞`).

**Proof.** For admissibility, `1`-Lipschitzness gives `h_G(s) ≤ d_Z(E(s), E(g)) ≤ d_S(s, g)` for every `g ∈ G`. Taking the infimum over `g ∈ G` gives `h_G(s) ≤ d_S(s, G)`. For consistency, fix an admissible transition `s' = T(s, a)` and any `g ∈ G`. The directed triangle inequality in `(Z, d_Z)` together with `d_Z(E(s), E(s')) ≤ d_S(s, s') ≤ w(s, a)` yields

$$h_G(s) \le d_Z\bigl(E(s), E(g)\bigr) \le d_Z\bigl(E(s), E(s')\bigr) + d_Z\bigl(E(s'), E(g)\bigr) \le w(s, a) + d_Z\bigl(E(s'), E(g)\bigr)$$

Because `w(s, a)` does not depend on `g`, taking the infimum over `g ∈ G` on the right gives `h_G(s) ≤ w(s, a) + h_G(s')` (including when `h_G(s') = ∞`). Unreachability follows immediately from `∞ = h_G(s) ≤ d_S(s, G)`. QED.

Because `h_G` is both admissible and consistent, best-first `A*` search using `f(s) = g(s) + h_G(s)` expands each reachable state at most once and certifies optimal cost `d_S(s_0, G)` upon its first goal expansion.

## Stochastic Lifting via Directed Optimal Transport

When initial states or transitions are uncertain, the agent tracks beliefs `μ ∈ Δ(S)` over the state space. On finite `S`, the simplex `Δ(S)` inherits an exact Lawvere metric structure from `(S, d)` via directed optimal transport.

**Definition 1.3 (Directed Kantorovich-Wasserstein Quasimetric).** For `μ, ν ∈ Δ(S)`, let `Π(μ, ν)` be the polytope of joint distributions `π ∈ Δ(S × S)` with first marginal `μ` and second marginal `ν`. Using the convention `0 · ∞ = 0`, define

$$W_d(\mu, \nu) := \inf_{\pi \in \Pi(\mu, \nu)} \sum_{x, y \in S} \pi(x, y)\, d(x, y)$$

If every coupling places positive mass on at least one pair with `d(x, y) = ∞`, then `W_d(μ, ν) = ∞`.

**Theorem 1.5 (Lawvere Lifting and Extended Directed Duality).** Let `(S, d)` be a finite Lawvere metric space.

1. **Lawvere Structure.** `(Δ(S), W_d)` is a Lawvere metric space, and the Dirac embedding `x ↦ δ_x` is an exact isometry (`W_d(δ_x, δ_y) = d(x, y)`).
2. **Exact Directed Kantorovich-Rubinstein Duality.** For all `μ, ν ∈ Δ(S)`, including unreachable belief pairs with `W_d(μ, ν) = ∞`,

$$W_d(\mu, \nu) = \sup_{\substack{f : S \to \mathbb{R} \\ \forall x, y,\, f(y) - f(x) \le d(x, y)}} \bigl( \mathbb{E}_\nu[f] - \mathbb{E}_\mu[f] \bigr)$$

**Proof.** For Part 1, nonnegativity is immediate, and the diagonal coupling `π_id(x, y) = μ(x) 1[x = y]` yields `W_d(μ, μ) = 0`. For `δ_x` and `δ_y`, `Π(δ_x, δ_y)` is the singleton `{δ_{(x, y)}}`, giving `W_d(δ_x, δ_y) = d(x, y)`. For the directed triangle inequality `W_d(μ, ρ) ≤ W_d(μ, ν) + W_d(ν, ρ)`, assume both right-hand distances are finite (else the bound is trivial). By compactness of `Π(μ, ν)` and `Π(ν, ρ)`, optimal finite-cost couplings `π_1` and `π_2` exist. Define the glued three-way coupling `γ` on `S³` by

$$\gamma(x, y, z) := \begin{cases} \dfrac{\pi_1(x, y)\,\pi_2(y, z)}{\nu(y)} & \text{if } \nu(y) > 0 \\ 0 & \text{if } \nu(y) = 0 \end{cases}$$

Whenever `ν(y) = 0`, marginal constraints force `π_1(x, y) = 0` and `π_2(y, z) = 0`. Hence `Σ_z γ(x, y, z) = π_1(x, y)` and `Σ_x γ(x, y, z) = π_2(y, z)` everywhere, so `π_3(x, z) := Σ_y γ(x, y, z)` belongs to `Π(μ, ρ)`. Every triple with `γ(x, y, z) > 0` has finite `d(x, y)` and `d(y, z)`, so `d(x, z) ≤ d(x, y) + d(y, z)`. Summing against `γ` yields

$$W_d(\mu, \rho) \le \sum_{x, y, z} \gamma(x, y, z)\, d(x, z) \le \sum_{x, y, z} \gamma(x, y, z)\bigl(d(x, y) + d(y, z)\bigr) = W_d(\mu, \nu) + W_d(\nu, \rho)$$

For Part 2, weak duality holds unconditionally since for any `1`-Lipschitz `f` and any finite-cost coupling `π ∈ Π(μ, ν)`,

$$\mathbb{E}_\nu[f] - \mathbb{E}_\mu[f] = \sum_{x, y} \pi(x, y)\bigl(f(y) - f(x)\bigr) \le \sum_{x, y} \pi(x, y)\, d(x, y)$$

For strong duality when `W_d(μ, ν) < ∞`, linear programming duality over finite edges `E_fin = {(x, y) | d(x, y) < ∞}` yields potentials `φ, ψ : S → ℝ` satisfying `ψ(y) − φ(x) ≤ d(x, y)` everywhere with `E_ν[ψ] − E_μ[φ] = W_d(μ, ν)`. Define

$$f(y) := \inf_{x \in S} \bigl( \phi(x) + d(x, y) \bigr)$$

Since `d(y, y) = 0`, we have `ψ(y) ≤ f(y) ≤ φ(y)` for every `y ∈ S`, so `f` is real-valued everywhere and satisfies `E_ν[f] − E_μ[f] ≥ E_ν[ψ] − E_μ[φ] = W_d(μ, ν)`. Moreover, for any `x, y, z ∈ S`, `f(z) ≤ φ(x) + d(x, z) ≤ φ(x) + d(x, y) + d(y, z)`. Taking the infimum over `x` proves `f(z) − f(y) ≤ d(y, z)`.

Finally, when `W_d(μ, ν) = ∞`, the finite-edge transportation LP is infeasible. By Max-Flow Min-Cut (or Farkas' Lemma), there exists a forward-closed subset `A ⊆ S` (meaning `x ∈ A` and `d(x, y) < ∞` implies `y ∈ A`) with `μ(A) > ν(A)`. For every `M > 0`, define `f_M(x) = 0` on `A` and `f_M(x) = M` on `S \ A`. Whenever `f_M(y) − f_M(x) > 0`, we have `x ∈ A` and `y ∉ A`, whence `d(x, y) = ∞ ≥ M`, so `f_M` is `1`-Lipschitz. Its dual value is

$$\mathbb{E}_\nu[f_M] - \mathbb{E}_\mu[f_M] = M\bigl(\mu(A) - \nu(A)\bigr) \xrightarrow{M \to \infty} \infty$$

establishing equality in the `∞` case as well. QED.

**Corollary 1.2 (Clairvoyant Optimal-Transport Lower Bound for POMDPs).** Suppose an agent starts from initial belief `b_0 ∈ Δ(S)` and executes any closed-loop contingent history policy `π : H → A` over a problem space with underlying transition cost quasimetric `d`, reaching a terminal state `s_T ∈ G` with probability `1` and terminal distribution `b_T ∈ Δ(G)`. Then the expected execution cost of `π` satisfies

$$\mathbb{E}_\pi\bigl[C_{\mathrm{exec}}\bigr] \ge W_d(b_0, b_T) \ge \inf_{\nu \in \Delta(G)} W_d(b_0, \nu)$$

Furthermore, the minimum expected cost `d_Π(b, b')` across admissible closed-loop contingent policies from belief `b` to belief `b'` itself defines a Lawvere metric space `(Δ(S), d_Π)` dominating `W_d`.

**Proof.** Executing `π` induces a joint distribution `π_joint ∈ Π(b_0, b_T)` over initial and terminal states `(s_0, s_T)`. Every realized concrete path from `s_0` to `s_T` has execution cost at least `d(s_0, s_T)`. Taking expectations yields `E_π[C_exec] ≥ E_{(s_0, s_T)}[d(s_0, s_T)] ≥ W_d(b_0, b_T) ≥ inf_{ν ∈ Δ(G)} W_d(b_0, ν)`. Policy concatenation satisfies reflexivity (`d_Π(b, b) = 0`) and the directed triangle inequality (`d_Π(b_1, b_3) ≤ d_Π(b_1, b_2) + d_Π(b_2, b_3)`), preserving `L1` directly on belief space. QED.

Open-loop transport `W_d` therefore provides a tight, computable, admissible heuristic lower bound on closed-loop POMDP planning, while `d_Π(b_0, b_T) − W_d(b_0, b_T) ≥ 0` quantifies the exact irreducible cost of partial observability (information-gathering overhead).
