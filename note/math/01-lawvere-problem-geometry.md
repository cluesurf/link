# Lawvere Problem Geometry

Deterministic problem solving is inherently directional. Actions such as breaking an object, consuming a resource, locking a one-way door, or hashing a state create shortest-path costs where reaching `y` from `x` costs far less than returning from `y` to `x`, or where return is impossible altogether. Symmetric Euclidean distances erase this geometry. Axiom `L1` models every discrete problem space as a factored weighted action-game category enriched over the complete discrete quantale `(ℕ ∪ {∞}, ≥, +, 0)`, lifts partial observation natively to Spohn/Tropical cost-ranked beliefs and contingent policy trees, and characterizes the exact geometric walls and compositional escapes of discrete quasimetric representations.

## Discrete Quantale and Action-Game Category

Let `Cost := ℕ ∪ {∞}` ordered by the reverse inequality `≥`, equipped with extended integer addition `+` (`a + ∞ = ∞ + a = ∞`) and monoidal unit `0`. Under this ordering, a morphism `a → b` exists in `Cost` if and only if `a ≥ b`. Because every subset of `ℕ ∪ {∞}` has a least element (greatest lower bound under `≤`, hence supremum under `≥`) and a supremum under `≤`, `(ℕ ∪ {∞}, ≥, +, 0)` is a **complete symmetric monoidal closed poset (a discrete quantale)**.

Notice the exact algebraic distinctions among three related value spaces:

- `(ℕ ∪ {∞}, ≥, +, 0)` is strictly discrete and order-complete (a genuine quantale on arbitrary sets `S`), yet indivisible (it contains no elements strictly between `0` and `1`).
- `(ℚ_≥0 ∪ {∞}, ≥, +, 0)` is divisible and exact over integer pairs, yet fails order-completeness on infinite `S` (making it valid for finitary exact rational scaling on finite spaces `Z` rather than an infinite-state quantale).
- `([0, ∞], ≥, +, 0)` is a continuous real quantale that sits strictly outside Link's discrete base and appears only in segregated analytic limit remarks below.

**Definition 1.1 (Discrete Lawvere Metric Space and Action Category).** A discrete Lawvere metric space `(S, d)` is a `Cost`-enriched category consisting of a discrete state set `S` and an extended directed quasimetric `d : S × S → ℕ ∪ {∞}` satisfying for all `x, y, z ∈ S`:

$$d(x, x) = 0$$

$$d(x, z) \le d(x, y) + d(y, z)$$

Neither symmetry (`d(x, y) = d(y, x)`) nor separation (`d(x, y) = 0 ⇒ x = y`) is assumed. Unreachability from `x` to `y` is represented natively by `d(x, y) = ∞`.

In Base v2, a multi-agent or single-agent discrete environment is presented as a **Factored Weighted Action-Game Category** `(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)`, where factored discrete states `S ⊆ X_1 × ... × X_m` (with monoidal tensor `⊗` acting on factor spaces in the ambient category rather than as an internal binary operation on `S`) are acted upon partially by presented operator monoids `(M_i, ∘, ε)` for players `i ∈ I`, with observation alphabet `O`. Each partial monoid action obeys `dom(ε) = S` with `ε · s = s`, composition domain closure `s ∈ dom(w_2 ∘ w_1) ⇔ s ∈ dom(w_1) ∧ (w_1 · s) ∈ dom(w_2)`, and associativity `(w_2 ∘ w_1) · s = w_2 · (w_1 · s)`. For `|I| ≥ 2`, player actions compose either simultaneously as `M = ∏_{i ∈ I} M_i` with profiles `(a_i, a_{-i})` (`a_{-i} ∈ ∏_{j ≠ i} M_j`) or as turn-based alternating play governed by `turn : S → I` (passive players applying `ε`). The partial action induces the **Grothendieck action category `S ⋊ M`** whose objects are states `s ∈ S` and whose state-indexed arrows are pairs `(s, w) : s → w · s` for `s ∈ dom(w)`. Execution cost is typed on state-indexed morphisms as `c : Mor(S ⋊ M) → Q_viable` (written `c(s, w)` or `w(s, a)`, specializing to state-independent `c(w)` when cost does not depend on `s`). Cost is strictly additive on the free path category `Path(G)` of primitive words (`c(s, w_2 ∘ w_1) = c(s, w_1) + c(w_1 · s, w_2)`), while induced shortest-path distance on `S ⋊ M` (and cost on behavioral quotients `Path(G) / ∼`) is sub-additive:

$$d^*(x, y) := \min \bigl\{ c(x, w) \mid w \in M,\; x \in \mathrm{dom}(w),\; w \cdot x = y \bigr\} \in \mathbb{N} \cup \{\infty\}$$

taking value `∞` when no finite admissible word maps `x` to `y`. For multi-objective viability control, scalar `Cost` lifts to the **Viability-Collapsed Lexicographic-Pareto cost monoid** `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}`, which places finite viability loss (`ℕ`) strictly above `m` task-cost axes (`ℕ_∞^m`) and collapses all `viability = ∞` outcomes to a single absorbing top `⊤` (`a + ⊤ = ⊤ + a = ⊤`, `x ≤ ⊤`), restoring exact order monotonicity `a ≤ b ⇒ a + c ≤ b + c` (which fails on uncollapsed `ℕ_∞ ×_lex ℕ_∞^m` because `(0, 10) ≤ (1, 0)` while `(0, 10) + (∞, 0) = (∞, 10) > (∞, 0) = (1, 0) + (∞, 0)`). Because `Q_viable` is only partially ordered when `m ≥ 2`, true multi-objective Pareto-frontier shortest-path enrichment operates over the quantale of upward-closed subsets `𝒫_↑(Q_viable)` (canonically represented by minimal Pareto antichains) under set union `∪` and Minkowski sum `A ⊕ B = ↑{a + b | a ∈ A, b ∈ B}`, ensuring incomparable vectors `(0, (1, 10))` and `(0, (10, 1))` never collapse into an unrealizable utopia `(0, (1, 1))`.

## Internal Hom and Exact Discrete Monus

Because `(ℕ ∪ {∞}, ≥, +, 0)` is a complete quantale, integer addition admits an exact right adjoint called the extended discrete monus `∸`.

**Definition 1.2 (Extended Discrete Monus).** For any `a, b ∈ ℕ ∪ {∞}`, define

$$a \mathbin{\dot{-}} b := \min \bigl\{ c \in \mathbb{N} \cup \{\infty\} \mid b + c \ge a \bigr\}$$

Evaluating all finiteness regimes gives an explicit, total formula with zero undefined `∞ − ∞` forms:

$$a \mathbin{\dot{-}} b = \begin{cases} \max(0,\, a - b) & \text{if } a < \infty \text{ and } b < \infty \\ \infty & \text{if } a = \infty \text{ and } b < \infty \\ 0 & \text{if } b = \infty \end{cases}$$

**Lemma 1.1 (Exact Discrete Monus Adjunction).** For all `a, b, c ∈ ℕ ∪ {∞}`,

$$b + c \ge a \iff c \ge a \mathbin{\dot{-}} b$$

Furthermore, `a ∸ 0 = a` for every `a ∈ ℕ ∪ {∞}`.

**Proof.** When `a` and `b` are finite integers, `b + c ≥ a` holds if and only if `c ≥ a − b`, which for `c ∈ ℕ ∪ {∞}` is equivalent to `c ≥ max(0, a − b)`. When `a = ∞` and `b < ∞`, `b + c ≥ ∞` holds if and only if `c = ∞`, matching `c ≥ ∞`. When `b = ∞`, both `∞ + c ≥ a` and `c ≥ 0` hold identically for every `c ∈ ℕ ∪ {∞}`. Setting `b = 0` yields `max(0, a) = a` for finite `a` and `∞ ∸ 0 = ∞` for `a = ∞`. QED.

## Exact Lawvere-Yoneda Potential Universality

The enriched Yoneda lemma yields an unconditional exact potential representation of every discrete Lawvere metric space, including disconnected spaces with `∞` distances.

**Theorem 1.1 (Exact Lawvere-Yoneda Isometry).** For every discrete Lawvere metric space `(S, d)` over `ℕ ∪ {∞}` and all `x, y ∈ S`,

$$d(x, y) = \sup_{z \in S} \bigl( d(z, y) \mathbin{\dot{-}} d(z, x) \bigr) = \sup_{z \in S} \bigl( d(x, z) \mathbin{\dot{-}} d(y, z) \bigr)$$

**Proof.** Fix `x, y ∈ S`. For the first equality, every `z ∈ S` obeys `d(z, x) + d(x, y) ≥ d(z, y)`. Applying Lemma 1.1 with `a = d(z, y)`, `b = d(z, x)`, and `c = d(x, y)` gives `d(x, y) ≥ d(z, y) ∸ d(z, x)`. Taking the supremum over `z ∈ S` yields `sup_z (d(z, y) ∸ d(z, x)) ≤ d(x, y)`. Choosing `z = x` attains `d(x, y) ∸ d(x, x) = d(x, y) ∸ 0 = d(x, y)`. For the second equality, `d(x, y) + d(y, z) ≥ d(x, z)` yields `d(x, y) ≥ d(x, z) ∸ d(y, z)` by Lemma 1.1, and choosing `z = y` attains `d(x, y) ∸ d(y, y) = d(x, y)`. QED.

Categorically, `y(x) := d(−, x)` embeds `S` isometrically into the enriched presheaf category `[S^op, Cost]`, and `x ↦ d(x, −)` embeds `S` isometrically into `[S, Cost]^op`.

## Additive L₁ Zero-Curl Obstruction

A widely used quasimetric parameterization aggregates nonnegative potential differences additively across `k` finite potentials `f_1, ..., f_k : S → ℤ` (or `ℝ`):

$$d_{L_1}(x, y) = \sum_{i=1}^{k} \max\bigl(0,\, f_i(y) - f_i(x)\bigr)$$

Although `d_{L_1}` unconditionally satisfies reflexivity, nonnegativity, and the directed triangle inequality, it fails structurally on every asymmetric directed cycle of length `m ≥ 3`.

**Theorem 1.2 (Additive L₁ Zero-Curl Obstruction).** Let `d_{L_1}` be any finite additive potential quasimetric of arbitrary dimension `k ≥ 1` on `S`. Define the aggregate potential `Φ(x) = Σ_{i=1}^k f_i(x)`. Then for every pair `x, y ∈ S`,

$$d_{L_1}(x, y) - d_{L_1}(y, x) = \Phi(y) - \Phi(x)$$

Consequently, along every closed cycle `x_0, x_1, ..., x_m = x_0` of length `m ≥ 3`, forward and reverse cycle costs are strictly equal:

$$\sum_{j=0}^{m-1} d_{L_1}(x_j, x_{j+1}) = \sum_{j=0}^{m-1} d_{L_1}(x_{j+1}, x_j)$$

**Proof.** For any `u, v ∈ ℤ` (or `ℝ`), the identity `max(0, v − u) − max(0, u − v) = v − u` holds in both cases `v ≥ u` and `v < u`. Summing over `i = 1, ..., k` yields `d_{L_1}(x, y) − d_{L_1}(y, x) = Φ(y) − Φ(x)`. Summing along `x_0, ..., x_m = x_0` telescopes to `Φ(x_m) − Φ(x_0) = 0`. QED.

**Corollary 1.1 (Unbounded Distortion on Directed Cycles).** Consider the directed `n`-cycle `C_n` (`n ≥ 3`) with unit forward edges `j → (j + 1) mod n` and no reverse edges, so `d^*(j, j + 1) = 1` and `d^*(j + 1, j) = n − 1`. For any additive `L₁` quasimetric `d_{L_1}` of arbitrary finite dimension `k`:

1. Maximum uniform additive error `ε = max_{x, y} |d_{L_1}(x, y) − d^*(x, y)|` satisfies `ε ≥ (n − 2) / 2`.
2. Any multiplicative bi-Lipschitz embedding `α d^* ≤ d_{L_1} ≤ β d^*` with `α > 0` satisfies `β / α ≥ n − 1`.

**Proof.** Let `F` and `R` be the forward and reverse cycle sums of `d_{L_1}`, while `F^* = n` and `R^* = n(n − 1)`. Theorem 1.2 enforces `F = R`. Hence `n(n − 2) = (R^* − F^*) − (R − F) = (R^* − R) + (F − F^*) ≤ 2 n ε`, giving `ε ≥ (n − 2) / 2`. Likewise `α n(n − 1) = α R^* ≤ R = F ≤ β F^* = β n`, giving `β / α ≥ n − 1`. QED.

Even on undirected graphs, `d_{L_1}` lies inside the cut cone and fails at five vertices (`K_{2,3}`). On directed problem graphs, zero-curl strikes immediately at three vertices.

## Tropical L∞ Universality and Dimension Walls

Replacing the outer sum by tropical `max` removes the zero-curl obstruction, yet flat tropical tables carry exact geometric dimension lower bounds that force structured compositional quasimetrics in Base v2.

**Theorem 1.3 (Tropical L∞ Universality, `C_n` Dimension Lower Bound, and Modular Escape).**

1. **Exact Finite Tropical Representation.** For every finite discrete Lawvere metric space `(S, d)` with `|S| = n`, there exist `n` discrete potentials `f_1, ..., f_n : S → ℕ ∪ {∞}` such that for all `x, y ∈ S`,

$$d(x, y) = \max_{1 \le i \le n} \bigl( f_i(y) \mathbin{\dot{-}} f_i(x) \bigr)$$

2. **Exact `C_n` Tropical `L_∞` Dimension Lower Bound (`k · ⌊D⌋ ≥ n`).** Let `C_n` (`n ≥ 2`) be the directed `n`-cycle with `d^*(r, r + 1) = 1` and `d^*(r + 1, r) = n − 1`. Suppose `d_k(x, y) = max_{1 ≤ i ≤ k} (f_i(y) ∸ f_i(x))` embeds `C_n` with multiplicative distortion `D = β / α ≥ 1`, meaning `α d^*(x, y) ≤ d_k(x, y) ≤ β d^*(x, y)` for all `x, y ∈ C_n` (`α > 0`). Then:

$$k \cdot \lfloor D \rfloor \ge n, \qquad \text{hence} \qquad k \ge \left\lceil \frac{n}{\lfloor D \rfloor} \right\rceil$$

In particular, exact representation (`D = 1`) and every `< 2`-distortion approximation (`D < 2`) on `C_n` both force **`k ≥ n = |S|`** flat channels (with `k = n` as the exact minimum).

3. **Modular Cyclic Coordinate Quasimetric Escape (`k = 1`).** For any integer modulus `m ≥ 2` and discrete coordinate map `θ : S → ℤ / mℤ` (with representatives in `{0, 1, ..., m − 1}`), define the modular cyclic quasimetric:

$$d_{\mathrm{mod}}(x, y) := \bigl(\theta(y) - \theta(x)\bigr) \bmod m \in \{0, 1, \dots, m - 1\} \subset \mathbb{N} \cup \{\infty\}$$

Then `(S, d_mod)` is an exact discrete Lawvere metric space (`d_mod(x, x) = 0` and `d_mod(x, z) ≤ d_mod(x, y) + d_mod(y, z)`), and choosing `θ(r) = r` embeds `C_n` with exact distortion **`D = 1` in `k = 1` integer coordinate**, compressing `k = n` down to `k = 1` with zero curl obstruction.

**Proof.** Part 1 follows immediately from Theorem 1.1 by enumerating `S = {z_1, ..., z_n}` and setting `f_i(x) = d(z_i, x)`.

For Part 2, because `d_k(x, y) ≤ β(n − 1) < ∞` for all `x, y ∈ C_n`, any coordinate `i` attaining a positive finite monus on `C_n` must take finite values everywhere on `C_n` (otherwise `∞ ∸ finite = ∞` would violate `≤ β d^*`). Discard any identically-`∞` coordinates. For each `j ∈ ℤ / nℤ`, the reverse step satisfies `d_k(j + 1, j) ≥ α(n − 1)`, so there exists at least one coordinate `i(j) ∈ {1, ..., k}` satisfying

$$\Delta_{i(j)}(j) := f_{i(j)}(j + 1) - f_{i(j)}(j) \le -\alpha(n - 1)$$

Meanwhile, for every coordinate `i` and every forward step `r ∈ ℤ / nℤ`, `Δ_i(r) := f_i(r + 1) − f_i(r) ≤ d_k(r, r + 1) ≤ β`. Fix any coordinate `i` and let `m_i := |{ j ∈ ℤ / nℤ | i(j) = i }|`. Telescoping around the closed cycle gives `Σ_{r=0}^{n−1} Δ_i(r) = 0`, whence:

$$0 = \sum_{j : i(j) = i} \Delta_i(j) + \sum_{r : i(r) \ne i} \Delta_i(r) \le -m_i \alpha(n - 1) + (n - m_i)\beta$$

Dividing by `α > 0` and substituting `D = β / α` yields

$$m_i (n - 1 + D) \le n D \implies m_i \le \frac{n D}{n - 1 + D} \le D$$

because `n − 1 + D ≥ n` whenever `D ≥ 1`. Since `m_i` is a nonnegative integer, `m_i ≤ ⌊D⌋`. Summing across `i = 1, ..., k` gives

$$n = \sum_{i=1}^{k} m_i \le k \cdot \lfloor D \rfloor$$

proving `k ≥ ⌈n / ⌊D⌋⌉`. Whenever `1 ≤ D < 2`, `⌊D⌋ = 1`, forcing `k ≥ n`.

For Part 3, `d_mod(x, x) = (θ(x) − θ(x)) mod m = 0`. For any `x, y, z ∈ S`, write `u = (θ(y) − θ(x)) mod m ∈ [0, m − 1]` and `v = (θ(z) − θ(y)) mod m ∈ [0, m − 1]`. Then `θ(z) − θ(x) ≡ u + v (mod m)`. Since `0 ≤ u + v < 2 m`, reducing modulo `m` gives either `u + v` (when `u + v < m`) or `u + v − m` (when `u + v ≥ m`). In both cases `((θ(z) − θ(x)) mod m) ≤ u + v = d_mod(x, y) + d_mod(y, z)`. On `C_n` with `m = n` and `θ(r) = r`, `d_mod(r, r + 1) = 1` and `d_mod(r + 1, r) = n − 1`, matching `d^*` identically in `k = 1` integer. QED.

**Expander and High-Girth Dimension Walls (Matoušek Lower Bounds).** Even for symmetric finite metrics, flat `L_∞` coordinate tables hit polynomial dimension walls across two distinct graph regimes: **Matoušek (1996)** proved that dense high-girth `C_4`-free graphs force `L_∞` dimension `k = Ω(n^{1/2})` at distortion `D < 3`, while **Matoušek (1997)** proved that any `D`-distortion `L_∞` embedding of an `n`-vertex bounded-degree expander graph (degree `d`, second eigenvalue `λ_2`) requires `k ≥ n^{c(d, λ_2) / D}` for an expander-dependent constant `c(d, λ_2) > 0`. Flat global coordinate tables cannot escape expander complexity. Base v2 therefore constructs **Structured Compositional Discrete Quasimetrics `Φ`** over factored quotients `q_G` by combining:

1. **Forward and Reverse `[N][K]` Node-Major Landmarks** (`f_k(x) = d(a_k, x)` and `g_k(x) = d(x, a_k)`), yielding exact lower bound `h_land(x, y) = max_k max(f_k(y) ∸ f_k(x), g_k(x) ∸ g_k(y))` in contiguous node-major memory (implemented in TypeScript, Rust, and WGSL).
2. **Modular and Cyclic Coordinate Quasimetrics** `(θ_j(y) − θ_j(x)) mod m_j` for discovered periodic or group-cyclic quotients (implemented in TypeScript, Rust, and WGSL).
3. **Pure-Integer `1`-Lipschitz Max-Plus Tropical Networks (Planned Extension)** operating strictly in `i32`/`u32` (zero floats) over factored state coordinates to preserve admissibility while generalizing across unseen states in constant channel width `K`.

## Functorial Admissible Heuristics

A `Cost`-functor `E : (S, d_S) → (Z, d_Z)` between discrete Lawvere metric spaces is precisely a `1`-Lipschitz map satisfying

$$d_Z\bigl(E(x), E(y)\bigr) \le d_S(x, y) \qquad \forall x, y \in S$$

For a transition graph `(S, M, T, w)` with induced shortest-path quasimetric `d_S`, a map `E : S → Z` is `1`-Lipschitz if and only if every admissible primitive transition satisfies `d_Z(E(s), E(T(s, a))) ≤ w(s, a)`.

**Theorem 1.4 (Functorial Admissible and Consistent Heuristic).** Let `E : (S, d_S) → (Z, d_Z)` be a `1`-Lipschitz map over `ℕ ∪ {∞}` and let `G ⊆ S` be a nonempty goal set. Define the discrete heuristic:

$$h_G(s) := \min_{g \in G} d_Z\bigl(E(s), E(g)\bigr) \in \mathbb{N} \cup \{\infty\}$$

Then three guarantees hold unconditionally:

1. **Global Admissibility.** For every `s ∈ S`, `h_G(s) ≤ d_S(s, G) := min_{g ∈ G} d_S(s, g)`.
2. **Global Consistency.** For every admissible transition `s' = T(s, a)` of cost `w(s, a) ∈ ℕ`,

$$h_G(s) \le w(s, a) + h_G(s')$$

3. **Unreachability Certification.** Whenever `h_G(s) = ∞`, no finite-cost concrete path reaches `G` from `s` (`d_S(s, G) = ∞`).

**Proof.** For admissibility, `1`-Lipschitzness gives `h_G(s) ≤ d_Z(E(s), E(g)) ≤ d_S(s, g)` for every `g ∈ G`. Taking the minimum over `g ∈ G` gives `h_G(s) ≤ d_S(s, G)`. For consistency, fix `s' = T(s, a)` and any `g ∈ G`. The directed triangle inequality in `(Z, d_Z)` together with `d_Z(E(s), E(s')) ≤ d_S(s, s') ≤ w(s, a)` yields

$$h_G(s) \le d_Z\bigl(E(s), E(g)\bigr) \le w(s, a) + d_Z\bigl(E(s'), E(g)\bigr)$$

Taking the minimum over `g ∈ G` yields `h_G(s) ≤ w(s, a) + h_G(s')` (including when `h_G(s') = ∞`). Unreachability follows from `∞ = h_G(s) ≤ d_S(s, G)`. QED.

**A* Optimality and Termination Hypothesis.** Because `h_G` is admissible and consistent, best-first A* search ordered by `f(s) = g(s) + h_G(s)` expands every reachable state at most once and certifies optimal cost `d_S(s_0, G)` upon its first goal expansion:
- When `S` is **finite**, A* terminates unconditionally (returning optimal `d_S(s_0, G)` when reachable, and certifying `∞` when unreachable).
- When `S` is **infinite** and locally finite (`|dom(s)| < ∞` at every state `s ∈ S`) with a strictly positive step floor `w(s, a) ≥ w_min ≥ 1` (and no infinite zero-cost simple paths), A* terminates with optimal cost **provided `d_S(s_0, G) < ∞`** (or `h_G(s_0) = ∞`, which prunes immediately at the root). Unconditional termination on unreachable goals (`d_S(s_0, G) = ∞` with `h_G < ∞`) requires finite `S`.

## Native Discrete Partial Observation: Spohn Ranked Beliefs and Contingent Policy Trees

Unweighted powerset filtering `Pow(S)` fails on two fundamental obstructions: (1) a single flipped sensor bit causes `b' = ∅` deadlock, while rare transition slips explode `b'` to `S`, and (2) linear open-loop sequences `γ ∈ M*` yield `d* = ∞` on active-sensing tasks (such as `Two-Curtain`: `peek` to observe `L` or `R`, then execute `grab_L` or `grab_R`). Base v2 closes both obstructions strictly inside `(ℕ ∪ {∞}, ≥, +, 0)` with zero probabilities and zero floats.

**Definition 1.3 (Spohn Cost-Ranked Belief and Contingent Policy Tree).** Equip a discrete action-game environment with discrete transition fault costs `τ : S × M × S → ℕ ∪ {∞}` and action-conditioned additive cross-modal observation discrepancy costs `λ : S × M × O → ℕ ∪ {∞}` (specializing to state-only `λ(s', o')` when sensing is action-independent, while cleanly modeling action-dependent sensing such as `peek` vs `grab_L`/`grab_R` in Two-Curtain).

1. A **Spohn/Tropical cost-ranked belief** is a finitely supported discrete ranking function `β ∈ [S_disc, Cost]` (a map `β : S → ℕ ∪ {∞}` on the discrete carrier `S_disc` forgetting `d*`, distinct from the space `[S, Cost]` of `1`-Lipschitz `Cost`-enriched functors `(S, d*) → Cost`) that is either normalized (`min_{s ∈ S} β(s) = 0`) or identically `∞` (representing the empty belief `∅`). For any plausibility threshold `r ∈ ℕ`, its `r`-plausible support is `B_r(β) := { s ∈ S | β(s) ≤ r }`.
2. Given prior rank `β`, action `a`, and received observation `o'`, the exact discrete **Min-Plus Viterbi Update with Guarded Normalization** computes:

$$\tilde{\beta}'(s') := \lambda(s', a, o') + \min_{s \in S} \bigl(\beta(s) + \tau(s, a, s')\bigr), \qquad m := \min_{u \in S} \tilde{\beta}'(u)$$

$$\beta'(s') := \begin{cases} \infty & \text{if } m = \infty \\ \tilde{\beta}'(s') \mathbin{\dot{-}} m & \text{if } m < \infty \end{cases}$$

Guarding `m = ∞` prevents Lawvere monus (`∞ ∸ ∞ = 0`) from turning an impossible observation (`∀ s', β̃'(s') = ∞`) into a uniform rank-`0` belief over all states.
3. A **Contingent Policy Tree Morphism (AND-OR Hyperarrow)** is an inductively defined finite decision tree:

$$\pi ::= \mathrm{stop} \mid \mathrm{branch}\bigl(a,\, \{ o \mapsto \pi_o \}\bigr)$$

whose exact `r`-plausible minimax execution cost from belief `β` quantifies over observations `o ∈ O` whose **unnormalized** raw posterior `β̃'_o` remains `r`-plausible (`B_r(β̃'_o) ≠ ∅`, equivalently `min_{u ∈ S} β̃'_o(u) ≤ r`):

$$c_r(\mathrm{stop}, \beta) := 0, \qquad c_r\bigl(\mathrm{branch}(a, \{o \mapsto \pi_o\}),\, \beta\bigr) := c(a) + \max_{o : B_r(\tilde{\beta}'_o) \ne \emptyset} c_r(\pi_o,\, \beta'_o)$$

(using the convention `max ∅ = 0` when no `r`-plausible observation exists, and `∞` if an `r`-plausible observation lacks a valid goal-reaching branch). Quantifying over unnormalized `β̃'_o` is mandatory because normalized `β'_o` always resets `min_u β'_o(u) = 0 ≤ r` for every finite-discrepancy observation regardless of how large `min_u β̃'_o(u)` is. Passing the same `r` into `c_r(π_o, β'_o)` enforces a **per-step anomaly cap** `r`, whereas passing remaining fault budget `r_rem := r ∸ min_u β̃'_o(u)` into `c_{r_rem}(π_o, β'_o)` enforces a **cumulative trajectory discrepancy budget** `r`.

**Theorem 1.5 (Spohn Belief Non-Collapse and Contingent Active-Sensing Soundness).**

1. **Exact Recovery of `Pow(S)` (Including `∅`).** When `β(s) ∈ {0, ∞}`, `τ(s, a, s') ∈ {0, ∞}`, and `λ(s', a, o') ∈ {0, ∞}` (binary prior and deterministic noise-free transitions and observations), the rank-`0` set `B_0(β')` under guarded normalization equals the exact powerset filter `{ s' ∈ S | ∃ s ∈ B_0(β), τ(s, a, s') = 0 ∧ λ(s', a, o') = 0 }`, including the empty set `∅` when no state matches.
2. **Non-Collapse Under Bounded Sensor Faults.** Whenever there exists at least one reachable successor `s'` with finite `β(s) + τ(s, a, s') < ∞` and finite observation discrepancy `λ(s', a, o') < ∞`, the raw minimum `m := min_u β̃'(u)` is finite, `β'` is normalized with `min_u β'(u) = 0` (`B_0(β') ≠ ∅`), and every state `s'` minimizing accumulated discrete faults retains rank `0`.
3. **Strict Separation Over Open-Loop Planning.** On the 4-state Two-Curtain active-sensing space (`S = {L, R, G, Dead}`, `β_0(L) = β_0(R) = 0`, action-conditioned sensing `λ(L, peek, 0) = λ(R, peek, 1) = 0` and `∞` on mismatched labels, terminal/null observation on `grab_L`/`grab_R`, actions `{peek, grab_L, grab_R}`), every open-loop word `γ ∈ M*` yields `d*_{open}(β_0, G) = ∞`, whereas the depth-`2` contingent policy tree `branch(peek, {0 ↦ branch(grab_L, stop), 1 ↦ branch(grab_R, stop)})` certifies `B_0(β_final) ⊆ G` with finite minimax cost `c(peek) + max(c(grab_L), c(grab_R))`.

**Proof.** For Part 1, because `β, τ, λ ∈ {0, ∞}`, every raw value `β̃'(s')` lies in `{0, ∞}`, with `β̃'(s') = 0` iff `λ(s', a, o') = 0` and there exists `s` with `β(s) = 0` and `τ(s, a, s') = 0`. If at least one such `s'` exists, then `m = min_u β̃'(u) = 0`, so `β'(s') = β̃'(s') ∸ 0 = β̃'(s')`, giving `B_0(β') = { s' | β̃'(s') = 0 }`. If no such `s'` exists, then `m = ∞`, so the guarded normalization sets `β'(s') = ∞` for all `s'`, giving `B_0(β') = ∅`. Thus `B_0(β')` recovers `Pow(S)` unconditionally. For Part 2, finiteness of `β(s) + τ(s, a, s') + λ(s', a, o')` guarantees `m = min_u β̃'(u) ∈ ℕ`. For any minimizer `u*` achieving `β̃'(u*) = m`, Lemma 1.1 gives `β'(u*) = m ∸ m = 0`, so `u* ∈ B_0(β') ≠ ∅`. Part 3 follows directly by evaluating both `0`-plausible observation branches after `peek`: `o = 0` yields `B_0 = {L} → {G}` and `o = 1` yields `B_0 = {R} → {G}`, whereas any open-loop sequence maps `{L, R}` into `{L, R}` or a set containing `Dead`. QED.

## Analytic Limit Extensions (Non-Base Continuous Regimes)

The following two results operate over the continuous real quantale `([0, ∞], ≥, +, 0)` and probability simplex `Δ(S)`. They sit strictly outside Link's discrete deterministic base and are documented as analytic bridges to continuous optimization and stochastic POMDP theory.

### Smooth Differentiable L_p Approximation (Non-Base)

On any finite Lawvere space `(S, d)` with **all pairwise distances finite** (`d(x, y) < ∞`) and real potentials `f_1, ..., f_k : S → ℝ`, the `L_p` asymmetric potential (`p ∈ [1, ∞)`)

$$d_p(x, y) = \left( \sum_{i=1}^{k} \max\bigl(0,\, f_i(y) - f_i(x)\bigr)^p \right)^{1/p}$$

satisfies reflexivity and the directed triangle inequality via Minkowski's inequality. Choosing `k = n` Yoneda potentials `f_z(x) = d(z, x)` obeys `d(x, y) ≤ d_p(x, y) ≤ n^{1/p} d(x, y)`, giving `(1 + ε)`-approximation for `p ≥ (log n) / log(1 + ε)`. Two sharp numerical limits apply: `d_p` breaks whenever any pair has `d = ∞`, and at `n = 10^{20}, ε = 0.01` it requires `p ≥ 4628`, overflowing IEEE-754 float64 immediately for any potential gap exceeding `1.17`.

### Directed Optimal Transport and QMDP Collapse (Non-Base)

On a finite Lawvere space `(S, d)` lifted to the probability simplex `Δ(S)`, define the directed Kantorovich-Wasserstein quasimetric over couplings `Π(μ, ν)` (with `0 · ∞ = 0`):

$$W_d(\mu, \nu) := \inf_{\pi \in \Pi(\mu, \nu)} \sum_{x, y \in S} \pi(x, y)\, d(x, y)$$

**Theorem 1.6 (Analytic Extension: Directed Kantorovich-Wasserstein Duality).** On finite `(S, d)`:

1. `(Δ(S), W_d)` is a Lawvere metric space and `x ↦ δ_x` is an exact isometry.
2. For all `μ, ν ∈ Δ(S)`, including unreachable pairs with `W_d(μ, ν) = ∞`,

$$W_d(\mu, \nu) = \sup_{\substack{f : S \to \mathbb{R} \\ \forall x, y,\, f(y) - f(x) \le d(x, y)}} \bigl( \mathbb{E}_\nu[f] - \mathbb{E}_\mu[f] \bigr)$$

**Proof.** Gluing optimal finite-cost couplings via `γ(x, y, z) = π_1(x, y) π_2(y, z) / ν(y)` (and `0` when `ν(y) = 0`) yields the directed triangle inequality. Strong duality for finite `W_d` follows from LP duality over finite edges `E_fin` via `f(y) = inf_x (φ(x) + d(x, y))`. When `W_d(μ, ν) = ∞`, Max-Flow Min-Cut yields a forward-closed set `A ⊆ S` with `μ(A) > ν(A)`, and `f_M = M · 1_{S \ A}` is `1`-Lipschitz with `E_ν[f_M] − E_μ[f_M] = M(μ(A) − ν(A)) → ∞`. QED.

**Corollary 1.2 (Exact QMDP Collapse and Posterior Belief Distinction).** Suppose an agent starts from initial marginal state distribution `b_0 ∈ Δ(S)` and executes a closed-loop history policy `π` reaching a terminal state `s_T ∈ G` with probability `1` and terminal marginal distribution `b_T ∈ Δ(G)`. Then:

1. **Exact QMDP Collapse Identity.** Minimizing open-loop optimal transport over target distributions `ν ∈ Δ(G)` collapses identically to the clairvoyant QMDP expectation:

$$\inf_{\nu \in \Delta(G)} W_d(b_0, \nu) = \mathbb{E}_{s_0 \sim b_0}\bigl[ d(s_0, G) \bigr]$$

and lower-bounds every closed-loop policy: `E_π[C_exec] ≥ W_d(b_0, b_T) ≥ E_{s_0 ~ b_0}[d(s_0, G)]`.
2. **Marginal vs Posterior Belief Distinction.** A closed-loop POMDP policy induces a distribution over posterior beliefs in `Δ(Δ(S))`, not merely a marginal state distribution in `Δ(S)`. Defining a Lawvere metric `d_Π(b, b')` over `Δ(S)` requires restricting to stopping-time policies that terminate at a single deterministic posterior belief `b'` (so policy concatenation `π_{b_1 → b_2}` followed by `π_{b_2 → b_3}` is well-defined and satisfies `d_Π(b_1, b_3) ≤ d_Π(b_1, b_2) + d_Π(b_2, b_3)`).

**Proof.** For any `ν ∈ Δ(G)` and coupling `π ∈ Π(b_0, ν)`, `Σ_{x, y} π(x, y) d(x, y) ≥ Σ_x b_0(x) d(x, G) = E_{s_0 ~ b_0}[d(s_0, G)]`. Equality is attained by coupling each `x ∈ S` deterministically to a minimizer `g^*(x) ∈ argmin_{g ∈ G} d(x, g)` and setting `ν = g^*_# b_0 ∈ Δ(G)`. The lower bound on `E_π[C_exec]` follows because the realized `(s_0, s_T)` joint law lies in `Π(b_0, b_T)`. Under the deterministic-posterior stopping-time hypothesis, concatenating `π_1` reaching exact posterior `b_2` with `π_2` starting from `b_2` yields a valid policy from `b_1` to `b_3` of expected cost `E[C(π_1)] + E[C(π_2)]`. QED.
