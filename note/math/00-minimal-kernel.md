# The Minimal Kernel of Intelligence

Everything in intelligence, learning, abstraction, memory, reasoning, and open-ended evolution reduces to **three discrete, deterministic primitive structures**, **two dual moves**, and **one recursion principle**, with zero continuous assumptions, zero random numbers, zero PRNGs, and zero assumptions about neurons, language, biology, or physical substrates.

## 1. Three Primitive Structures

### I. Discrete Problem Category `(S, Mor, ∘, id, c)`
- `S`: a discrete set of distinguishable finite configurations (states).
- `Mor`: admissible discrete transformations (morphisms) `f: x → y` closed under associative composition `∘` with identities `id_x: x → x`.
- `c: Mor → ℕ ∪ {∞}`: an exact discrete additive execution cost (`c(id) = 0`, `c(g ∘ f) = c(f) + c(g)`).

Every other geometric property is derived rather than posited:
- A **problem** is a pair `(s, G)` with start `s ∈ S` and decidable target predicate `G: S → {0, 1}`.
- A **solution** is any finite morphism `γ: s → g` with `G(g) = 1`.
- The **true problem distance** is the induced discrete Lawvere extended quasimetric:

```text
d*(s, G) = min { c(γ) | γ: s → g, G(g) = 1 } ∈ ℕ ∪ {∞}
```

Asymmetry (`d*(x, y) ≠ d*(y, x)`), the directed triangle inequality (`d*(x, z) ≤ d*(x, y) + d*(y, z)`), and unreachability (`d* = ∞`) follow automatically. Under partial observation, replace `S` by finite belief subsets `b ⊆ S` (the discrete powerset lift `Pow(S)` tracking every state consistent with observed history, with zero hidden dice or randomness) without changing a single axiom.

### II. Independent Boundary `(V, B)`
- `V(s, γ, G) ∈ {0, 1}`: a fixed, deterministic, sound verification check confirming that `γ` transforms `s` into `G`.
- `B ∈ ℕ`: a finite discrete computational step budget.

Intelligence of a deterministic agent `A` over an explicit finite problem family `F` is the exact discrete solved fraction:

```text
I_B(A, F) = |{ (s, G) ∈ F | A deterministically outputs γ with V(s, γ, G) = 1 within B steps }| / |F|
```

No random sampling, Monte Carlo draws, or hidden probabilities enter at any level. `V` must remain strictly outside `A`'s writable state. Otherwise modifying `V` to `λ _ => 1` trivially achieves `I_B = 1` with zero true problem-solving capability (Anti-Goodhart Obstruction).

### III. Agent State `(q, L)`
An agent is completely specified by two finite objects sitting on top of `(S, Mor)`:
- `q: S → Z`: a state quotient (equivalence partition identifying states treated as the same).
- `L ⊆ Mor`: a weighted generator library assigning every path `γ` a search/description length `DL_L(γ)` distinct from its execution cost `c(γ)`.

Search is simply finding a `V`-verified morphism `γ: s → G` ordered by `(DL_L, h_q)` where `h_q(x, G) = d_Z(q(x), q(G)) ≤ d*(x, G)` is the quotient lower bound.

## 2. Two Dual Structural Moves

By No-Free-Lunch conservation, no fixed solver beats blind enumeration across unstructured uniform problems. Every improvement in `I_B(A, D)` comes strictly from two dual moves reshaping `(q, L)`:

### Move 1: State Quotient (`Merge / Split` on `q`)
- **Merge**: collapse states `s₁, s₂` whose transitions and goal membership agree (`q(f(s₁)) = q(f(s₂))`, `G(s₁) = G(s₂)`), shrinking the search space toward the unique minimal behavioral quotient `S / ∼_bisim`.
- **Split**: whenever a verified execution contradicts the quotient (`q(s₁) = q(s₂)` yet `q(f(s₁)) ≠ q(f(s₂))` or `G(s₁) ≠ G(s₂)`), refine `q` strictly by one distinguishing predicate (`≤ |S| - 1` splits on any finite `S`).

*What collapses into Move 1*: representation learning, JEPA embeddings, Crutchfield causal states, behavioral bisimulation, invariants, symmetries, and CEGAR predicate invention.

### Move 2: Morphism Compression (`Compose / Equate` on `L`)
- **Compose**: promote a recurring verified composition `m = f_k ∘ ... ∘ f_1` into `L` whenever its net amortized savings beat its discovery cost and search-branching penalty (`n > C_discover / Δc`), lowering `DL_L` (giving `2^{ΔDL}` discovery speedup and `H → H/k` rollout horizon compression) while keeping true execution cost `c` accounted faithfully.
- **Equate**: whenever two morphisms share identical observable endpoints (`γ₁ ∼ γ₂`) with `c(γ₂) < c(γ₁)`, replace `γ₁` by `γ₂` in `L`, which is the unique move producing genuine primitive execution shortcuts (`c(γ₂) < c(γ₁)`).

*What collapses into Move 2*: associative memory (cached `s → G` jumps), DreamCoder library learning, options and skills, e-graph equality saturation, learned quasimetric shortcuts, and cross-domain structural transfer (two domains quotienting to the same compressed morphism).

## 3. One Recursion Principle: Self-Application

Because an agent configuration `A = (q, L, search)` is itself a finite distinguishable state, **evolution and recursive intelligence require zero new primitives**. Lift the exact same triple `(S, Mor, c)` one level up:

- **Meta-states `S_meta`**: finite agent configurations `A = (q, L, search)`.
- **Meta-morphisms `Mor_meta`**: edits, compositions, and transfers between agents (`A → A'`).
- **Meta-goal `G_meta`**: verified capability gain `I_B(A', D_eval) > I_B(A, D_eval)` checked by the immutable boundary `V`.

Three consequences follow immediately with zero ad-hoc machinery:

1. **Stepping stones = Frontier Width `> 1`**: Greedy search (`width = 1`) traps on any non-convex landscape where an intermediate state `A_1` has `ΔI_B = 0` before reaching `A_2` with `ΔI_B > 0`. Maintaining a multi-branch frontier (non-dominated by cost, novelty, and composability) is simply beam/frontier search applied to `(S_meta, Mor_meta)`.
2. **Anti-stagnation = Expanding `D` on Unsolved Gaps**: Whenever all frontier agents saturate `D`, generate new verifiable pairs `(s, G)` near `p ≈ 0.5` where frontier agents disagree (`A_i` succeeds, `A_j` fails), keeping `d*(A, G_meta) > 0`.
3. **Ontology expansion = Quotienting `Mor` across domains**: Applying Move 1 (`Merge / Split`) not only to states `S` but to morphisms `Mor` across distinct domains extracts shared structural laws (`g ∘ φ = φ ∘ f`) as higher-order abstractions.

## 4. Collapse Table

Every mechanism surveyed across AI, RL, program synthesis, formal verification, and artificial life is a concrete instantiation of one piece of this minimal kernel:

| Specialized Field / Mechanism | Minimal Kernel Reduction |
| --- | --- |
| BFS, Dijkstra, A*, Bidirectional, Levin Search | Morphism search in `(S, Mor)` guided by `(DL_L, h_q)` |
| Quasimetric RL, Successor Representations | Yoneda `1`-Lipschitz duals of `d*(s, G)` |
| JEPA, Causal States, Bisimulation, CEGAR | Move 1 (`Merge / Split` on `q: S → Z`) |
| Associative Memory, Hopfield, VSA, Case Retrieval | Cached morphisms & counterexample splits in `(q, L)` |
| DreamCoder, Options, Skill-JEPA | Move 2a (`Compose` on `L`, lowering `DL_L`) |
| E-Graphs, Compiler Optimization, Algebra | Move 2b (`Equate` on `L`, lowering `c`) |
| Structural Analogy, Cross-Domain Transfer | Shared quotient morphism `g ∘ φ = φ ∘ f` |
| Evolution, Quality-Diversity, POET, Meta-Learning | Frontier search + `(q, L)` lifted onto `(S_meta, Mor_meta)` |
| Protected Sandbox & Safety Gate | Immutable write-isolated boundary `(V, B)` |
| Physical / Reversible Realization (e.g. Vibe) | Optional bijection embedding `U_f(x, y) = (x, y + f(x) mod 3)` |
