# Foundations of Link

Link defines intelligence directly as general problem-solving capability under bounded computational resources. No linguistic competence, biological substrate, neural architecture, or subjective experience is presupposed.

## Base Primitives

- A state `s ∈ S` is a distinguishable configuration.
- A distinction is an inequality `s₁ ≠ s₂`.
- A problem is a gap between a current state and a target state set.
- An admissible transformation `a ∈ A` maps states through transition dynamics `s_{t+1} = T(s_t, a_t)` subject to constraints `C(s, a)`.
- A solution `γ = (s_0, s_1, ..., s_k)` is an admissible path reaching a goal state `s_k ∈ G`.
- Intelligence is the capability to discover valid, low-cost solutions across problem distributions within a finite computational budget `B`.

## Universal Incomplete Problem Tuple

Every problem encountered by an autonomous agent is represented by the six-tuple:

```text
P = (S_i, G, A, C, K, U)
```

- `S_i` is the set of possible initial states.
- `G` is the goal set or goal predicate.
- `A` is the set of available transformations.
- `C` is the admissibility constraint set.
- `K` is the agent's current knowledge.
- `U` is the uncertainty over missing states, rules, constraints, or goals.

Any component of `P` may initially be unknown. Discovering missing states, hidden constraints, causal rules, reusable operators, or better abstractions is itself a state-to-state problem inside the same formalism.

## Three Distances of a Problem Space

Link separates three distances that do not coincide in general problem graphs.

- Structural distance `d_S(s_i, s_g)` measures direct representation difference between states, such as Hamming or coordinate mismatch.
- Transformational distance `d_T(s_i, s_g)` measures the minimum number of admissible operations along a valid path `γ ∈ Γ(s_i, s_g)`.
- Computational search difficulty `d_C(P)` measures the computational work required by a specified solver class to discover a valid path.

Two states can have `d_S = 1` while requiring `d_T ≫ 1` admissible transformations, and a problem with short `d_T` can still impose large `d_C` without an informative heuristic or macro-operator library.

## Universal Associative Operator and Reversible Embedding

Associative retrieval and transformation share a single algebraic form. Given a query `q`, keys `K`, values `V`, and a similarity-normalization map `σ`:

```text
R(q) = V σ(Kᵀ q)
```

Choosing `σ(z) = softmax(β z)` recovers Modern Hopfield energy descent for:

```text
E(q) = (1/2) ‖q‖² − (1/β) log Σ_μ exp(β x_μᵀ q)
```

where a unit gradient step yields `q' = X softmax(β Xᵀ q)`, matching scaled dot-product attention when queries, keys, and values are projected linearly.

Even when a retrieval map `R : X → ℤ₃^m` is strictly many-to-one and non-injective, it embeds without information loss into an exact order-3 reversible ternary bijection:

```text
U_R(x, y) = (x, (y + R(x)) mod 3)
U_R⁻¹(x, y) = (x, (y − R(x)) mod 3)
U_R³ = I
```

Under a single immutable global bijection `F(x, m, w) = (x', m', w')` partitioned into fast working state `x`, medium memory `m`, and slow coupling parameters `w`, changing only `w` realizes strictly distinct effective computations `C_{w₁} ≠ C_{w₂}` without altering the base update law. When an embedded observer reads only a coarse projection `O(s)`, deterministic global transitions (`H(X_{t+1} | X_t) = 0`) generate genuine local branching uncertainty (`H(O_{t+1} | O_t) > 0`).

## Predictive Coarse-Graining

An abstraction map `π : X → Z` paired with latent dynamics `G : Z → Z` forms an approximate dynamical semiconjugacy when `π ∘ F ≈ G ∘ π`. Finite-dimensional Koopman invariant subspaces yield linear multi-horizon predictors `φ(F(x)) = A φ(x)`. Grouping histories by identical conditional future distributions (`x⁻ ∼ y⁻`) produces Crutchfield causal states minimizing statistical complexity `C_μ = H(S)`.

## Evolving Solver and Four Structural Operators

An autonomous solver is represented by the evolving six-tuple:

```text
I_t = (S_t, A_t, T_t, M_t, H_t, Φ_t)
```

- `S_t` is the current abstract state space.
- `A_t` is the current primitive and macro-operator library.
- `T_t` is the learned transition model.
- `M_t` is the associative memory of solved problems, failed paths, and operators.
- `H_t` is the search heuristic and metareasoning controller.
- `Φ_t = {φ_1, ..., φ_n}` is a dynamic representational atlas linked by chart translations `τ_{ij} : Z_i → Z_j`.

Four structural operators rewrite `(S_t, A_t)` online during interaction.

- Split (CEGAR predicate invention) detects aliased states `φ(s₁) = φ(s₂)` whose transitions diverge (`φ(T(s₁, a)) ≠ φ(T(s₂, a))`) and refines the abstraction via `φ'(s) = (φ(s), c*(s))`. On any finite space `S`, valid splits terminate in at most `|S| − 1` steps.
- Merge (behavioral equivalence) collapses distinct states `s₁ ≠ s₂` whose transitions and goal memberships match across actions, shrinking representational complexity without losing solvability.
- Compose (solutions becoming edges) turns a verified multi-step path `f_k ∘ ... ∘ f_1` into a single macro-operator `F` scored under resource-weighted compression `J(f) = L(f) + Σ_i [L(γ_i | f, P_i) + λ C(f, P_i)]`, preserving exact reachability while compressing planning depth from `k` to `1`.
- Transfer (equivariant analogy) discovers a structure-preserving correspondence `φ` satisfying `g ∘ φ = φ ∘ f`, transporting solved paths and macro-operators directly across isomorphic or surface-permuted domains.

## Bidirectional Discovery and Operational Measures

Forward search from current capabilities and backward search from goal preconditions expose unbridged gaps as concrete subproblems `P_missing = (s_f, s_b)`. Autonomous problem generation targets the boundary of current competence via `U(P) = 4 p(1 − p)`, peaking at estimated success probability `p = 0.5`, while rational metareasoning allocates computation by positive Value of Computation `VOC(c)`.

Operational intelligence on a problem distribution `D` under computational budget `B` is measured by:

```text
I_B(A, D) = E_{P ~ D}[Q(P, A(P, B))]
```

Paired with experience `n`, the conversion rate `ΔI / Δn` separates standing problem-solving capability from skill-acquisition efficiency.

## Orthogonal Triad

Link formalizes Problem-Solving Intelligence, Mathematical Utility, and Experiential Valence as three independent binary or graded axes. A system can solve hard state-space problems with or without an explicit utility function, and with or without subjective experience. Every combination of the eight boolean assignments in `Fin 8` is realizable without contradiction.
