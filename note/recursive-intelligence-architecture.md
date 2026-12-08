# Recursive Intelligence Architecture and Gap Closure

This document specifies the substrate-independent recursive intelligence architecture for `@cluesurf/link`.

Link treats **intelligence as resource-bounded problem-solving capability** and remains architecturally decoupled from Vibe Theory (`deck/vibe/`, which models the physical and experiential `{3,4,3,4}` substrate). Any physical substrate appears strictly as an optional lower-layer realization target (`L0–L3`), never as a dependency of the intelligence algebra (`L4–L7`).

## 1. Foundational Gap Closures

Twelve conceptual gaps from naive search-or-prediction formulations are closed upfront as hard architectural invariants:

1. **Universal Problem Tuple**: A problem is never a bare state pair `(s_0, s_g)`. It is a nine-tuple `P = (S, b, G, A, T, C, J, B, V)` comprising state space `S`, initial belief `b`, goal predicate `G: S -> {0,1}`, operator set `A`, transition model `T`, invariants/constraints `C`, cost objective `J`, hard resource budget `B = (operations, memoryBytes, wallTimeMs, interactions)`, and an independent verification oracle `V`.
2. **Paths and Contingent Policies**: Under deterministic dynamics, a solution is an admissible path `γ = (s_0, a_0, ..., s_n)` with `G(s_n) = 1` and all constraints preserved. Under stochastic or partially observed dynamics, a solution is a conditional policy `π: H -> A` over observation-action histories satisfying `Pr_π(G(s_n) = 1) >= 1 - ε` within budget `B`.
3. **Counterfactual Branching vs Deterministic Physics**: A deterministic reversible physical law `X_{t+1} = F(X_t)` never branches microscopically. Branching lives inside an embedded agent's controlled effective model `s_{t+1} ~ T(s_t, a_t)` over unobserved environment degrees of freedom and counterfactual interventions.
4. **Asymmetric Problem Geometry (Quasimetrics)**: Euclidean embedding distance `‖E(x) - E(y)‖` is symmetric and blind to one-way transitions. Problem-solving distance `d*(s,g) = inf_{γ: s ~> g} cost(γ)` is an extended directed quasimetric (`d(x,x) = 0`, `d(x,z) <= d(x,y) + d(y,z)`, generally `d(x,y) != d(y,x)`, with `∞` for unreachable pairs). Parameterized asymmetric intervals `d_θ(x,y) = Σ_i max(0, f_i(y) - f_i(x))` enforce nonnegativity and the triangle inequality by construction.
5. **Three Distinct Shortcut Classes**: Adding a learned macro operator `g = a_k ∘ ... ∘ a_1` creates distinct gains that must be accounted separately:
   - *Search shortcut*: fewer node expansions to discover an existing path.
   - *Representational shortcut*: shorter description length `DL(p | L)`.
   - *Execution shortcut*: strictly lower true primitive execution cost `J(γ)`.
   Compressing `k` steps into one named macro never fabricates free primitive execution savings.
6. **Observation vs Intervention**: Predictive correlation `p(s' | s, a)` must stay distinct from causal intervention `p(s' | do(a), s)` and inverse reachability `p(a | s, s')`.
7. **Abstraction Preservation (Commuting Diagrams)**: An encoder `E: S -> Z` is sound for planning when `E(T(s,a)) = T̄(E(s), ā)` commutes, or carries explicit tracked defect bounds when approximate. When an abstract path fails concrete realization, CEGAR extracts the counterexample and strictly refines the partition `E`.
8. **Failure as Structured Knowledge**: Every failed search, violated constraint, or spurious abstract trace is stored in Failure Memory as an explicit counterexample predicate rather than discarded.
9. **Resource-Bounded Capability Profile**: Intelligence is measured on held-out, procedurally generated unseen instances as the budget-indexed capability frontier `I_B(A, D) = Pr_{P ~ D}[C_A(P) <= B]` paired with multi-axis scores (success, quality, reliability, efficiency, generalization, calibration), never single-benchmark memorization.
10. **Recursive Transformation Closure**: States, representations, operators, problems, models, memories, solvers, and architectures share one typed `Artifact` universe `U = S ∪ R ∪ A ∪ P ∪ M ∪ K ∪ Σ` with explicit provenance, dependencies, confidence, and version history.
11. **Protected Evaluation Kernel**: Self-modification (`A' = m(A_t)`) runs inside an isolated sandbox with immutable resource limits, independent held-out verifiers, and automatic rollback whenever `I_B(A') <= I_B(A_t)`. The agent cannot edit its own approval criteria.
12. **Valence vs Preference vs Intelligence**: Elementary physical valence (in `vibe`), effective agent preferences, and problem-solving capability (`link`) remain formally distinct axes.

## 2. Seven Core Operations and Six Coupled Mathematical Objects

Every subsystem in `deck/link/` realizes seven primitive operations over the unified artifact store:

`Distinguish -> Associate -> Transform -> Evaluate -> Abstract -> Compose -> Recurse`

Coupled across six learnable mathematical objects:

| Object | Signature | Role in `deck/link/` |
| --- | --- | --- |
| `E(s)` | `S -> Z` | Multiscale / causal-state / bisimulation representation with anti-collapse variance regularization |
| `R(s,g)` | `S × S -> ProblemRelation` | Explicit difference, invariant, reachability, cost, and candidate-operator object |
| `F(s,a)` | `Z × A -> Z` | Action-conditioned latent world model (forward, inverse, uncertainty, constraint heads) |
| `D(s,g)` | `S × S -> ℝ_>=0 ∪ {∞}` | Learned asymmetric quasimetric + successor representation `M^π = (I - γ P^π)^{-1}` |
| `H(s,g)` | `S × S -> S` | Recursive subgoal generator minimizing `C_search(s,m) + C_search(m,g)` |
| `L(P,γ)` | `(P, γ) -> Library` | Wake-sleep macro compression, e-graph equality saturation, anti-unification, and CEGAR predicate invention |

## 3. Five Compressions and Capability Growth

Intelligence growth is tracked across five measurable compressions:

1. **State compression**: grouping observationally or behaviorally equivalent histories (Crutchfield causal states `ε(h)` and bisimulation quotients).
2. **Path compression**: promoting recurring verified operator sequences into typed macro operators and options.
3. **Law compression**: learning action-conditioned transition models `F(z, a)` and invariants `I(T(x)) = I(x)`.
4. **Problem compression**: indexing solved instances structurally across domains by graph/operator isomorphism rather than surface syntax.
5. **Solver compression**: learning solver selection `q(σ | P, K)` and recursive decomposition strategies across the portfolio (BFS, Dijkstra, A*, bidirectional search, MCTS, AND-OR decomposition, bounded Levin enumeration).

## 4. Formal Verification Targets (Lean 4)

Every mathematical guarantee below is proved with zero `sorry` and zero custom axioms in `deck/link/make/lean/Link/` (or `code/proof/Link/`):

1. **Extended Directed Quasimetric Soundness**: `d_θ(x,y) = Σ_i max(0, f_i(y) - f_i(x))` satisfies reflexivity, nonnegativity, and directed triangle inequality unconditionally, and permits strict asymmetry `d_θ(x,y) != d_θ(y,x)`.
2. **Commuting Abstraction Homomorphism**: Whenever `E(T(s,a)) = T̄(E(s), ā)` holds for every step, every concrete path projects to an exact abstract path of equal length, so abstract unreachability certifies concrete unreachability.
3. **Finite CEGAR Refinement Termination**: On any finite state space `|S| = n`, each spurious abstract counterexample splits at least one equivalence class, bounding total refinement iterations strictly by `n - 1` before either producing a verified concrete solution or proving concrete unreachability.
4. **Macro Path-Compression Monotonicity**: Augmenting an operator library with verified composite macro edges never increases shortest search depth and preserves exact underlying primitive execution cost accounting.
5. **Protected Kernel Promotion Monotonicity**: A sandboxed architectural promotion sequence accepting `A'` only when held-out `I_B(A') > I_B(A)` forms a strictly increasing chain bounded above by `1` with lossless rollback on rejection.
6. **Reversible Ternary Embedding Bridge**: For any finite function `f: X -> ℤ_3^m`, `U_f(x, y) = (x, y + f(x) mod 3)` is a strict bijection with inverse `U_f^{-1}(x, y) = (x, y - f(x) mod 3)`, establishing lossless realizability on reversible ternary substrates without coupling Link's intelligence algebra to any substrate.

## 5. Experimental Ground-Truth Benchmark Universe and Ablations

Every implementation claims zero progress until proven on held-out procedural ground-truth environments with explicit ablation controls:

- **Asymmetric Directed Graphs** (one-way doors testing quasimetric `d(x,y) != d(y,x)` vs symmetric Euclidean embeddings).
- **Key-Door Grid Worlds** (hidden-predicate CEGAR refinement where naive spatial abstractions produce spurious plans until key-state distinctions are invented).
- **Towers of Hanoi** (recursive subgoal decomposition `H(s,g)` and macro compression scaling).
- **String Rewriting and E-Graph Equational Worlds** (equality saturation, anti-unification, and representation change).
- **Finite Group Cayley Graphs** (algebraic symmetry, inverse discovery, and cross-domain structural analogy).
- **Hidden-Rule Partial-Observation Automata** (Crutchfield causal-state reconstruction `CSSR` from raw observation-action streams).
- **Ablation Matrix**: Removing each subsystem (quasimetric heuristic, associative retrieval, failure memory, macro abstraction, CEGAR refinement, autonomous curriculum, sandboxed meta-selection) must demonstrably drop `I_B(A, D)` on held-out families.
