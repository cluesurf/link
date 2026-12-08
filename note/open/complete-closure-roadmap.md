# Complete Closure Roadmap

Six formal research areas organize the development of Link from foundational theorems to complete autonomous problem-solving benchmarks. Each area pairs Lean 4 formal proofs with deterministic TypeScript and Rust implementations and fail-closed ablation suites.

## 1. Problem Space Ontology and Three Distances

Formalize the complete six-tuple problem representation `P = (S_i, G, A, C, K, U)`, directed path categories, weighted Bellman optimality, admissible heuristic bounds, and strict separation across structural distance `d_S`, transformational distance `d_T`, and computational search difficulty `d_C`.

- Closed in v0.1.0: finite transition systems, path composition associativity, directed triangle inequality, certified `d_S < d_T` witness, admissible heuristic lower bound, and deterministic BFS, Dijkstra, A*, and bidirectional solvers.
- Open obligations: incomplete-information belief-space lifting over `(S_i, U)`, formal `d_C` lower bounds for blind versus informed search families, and exact category-theoretic morphism colimits for composite subproblems.

## 2. Associative Memory and Computation Equivalence

Formalize the unified associative operator `R(q) = V σ(Kᵀ q)`, Modern Hopfield energy descent `E(q)`, exact order-3 reversible ternary embedding `U_R(x, y) = (x, (y + R(x)) mod 3)`, fixed-law tripartite learning `s = (x, m, w)`, and local partial-observation uncertainty arising from globally deterministic dynamics.

- Closed in v0.1.0: Lean proofs of `U_R` bijectivity and `U_R³ = I` for arbitrary non-injective `R`, fixed-law tripartite distinct-behavior theorem, partial-observation branching witness, and deterministic TypeScript plus Rust verification with negative controls.
- Open obligations: exact convergence-rate and basin-separation proofs for finite-precision Modern Hopfield updates, compositional associative routing across stacked layers, and associative retrieval capacity bounds under structured problem memories.

## 3. Predictive Coarse-Graining and Causal States

Formalize approximate dynamical semiconjugacy `π ∘ F ≈ G ∘ π`, multi-horizon rollout error bounds, finite-dimensional Koopman invariant subspaces `φ(F(x)) = A φ(x)`, and Crutchfield causal-state partitions `x⁻ ∼ y⁻` minimizing statistical complexity `C_μ = H(S)`.

- Open obligations: Lean formalization of `T`-step semiconjugate rollout drift `‖π(F^T(x)) − G^T(π(x))‖`, Koopman subspace invariance theorem, Crutchfield minimal sufficiency and uniqueness theorem, and deterministic empirical causal-state discovery benchmarks.

## 4. Autonomous Problem Representation

Formalize online rewriting of `I_t = (S_t, A_t, T_t, M_t, H_t, Φ_t)` through the four structural operators Split (CEGAR failure-driven predicate invention), Merge (behavioral equivalence), Compose (macro-edge crystallization under resource-weighted compression `J(f)`), and Transfer (equivariant analogies `g ∘ φ = φ ∘ f`), extended to a dynamic representational atlas `Φ = {φ_1, ..., φ_n}` with chart translations `τ_{ij}`.

- Closed in v0.1.0: Lean proofs of finite CEGAR Split termination in at most `|S| − 1` steps, behavioral-equivalence Merge transition preservation, macro-edge reachability preservation and `k → 1` depth compression, equivariant path transfer, the `Fin 8` orthogonal triad witness, and an executable hidden-ontology CEGAR solver with surface-permuted twin transfer.
- Open obligations: formal bisimulation-convergence theorem under interleaved Split and Merge, resource-weighted MDL optimality bounds for parameterized macro-operator libraries `J(f)`, and automated chart-switching across multi-chart atlases `Φ`.

## 5. Bidirectional Gap Search and Autonomous Curriculum

Formalize bidirectional forward-backward collision exposing concrete missing subproblems `P_missing = (s_f, s_b)`, boundary-seeking autonomous problem generation `U(P) = 4 p(1 − p)`, and rational metareasoning via Value of Computation `VOC(c)`.

- Closed in v0.1.0: executable bidirectional search and gap extraction `P_missing = (s_f, s_b)` inside the hidden-ontology autonomous solver.
- Open obligations: Lean formalization of exact gap-bridge completeness, proof of `U(P) = 4 p(1 − p)` maximum at `p = 0.5` with monotone capability-frontier coverage, and provably bounded VOC computation allocation over competing search and representation-refinement actions.

## 6. Operational Intelligence Benchmarks

Formalize and measure budget-conditioned intelligence `I_B(A, D) = E_{P ~ D}[Q(P, A(P, B))]` and experience-to-capability conversion `ΔI / Δn` across families of zero-label hidden-ontology environments with surface permutations, causal switches, locked gates, and variable obstacle dynamics.

- Closed in v0.1.0: deterministic hidden-ontology grid-world and isomorphic surface-permuted twin benchmark with fail-closed ablation mutants.
- Open obligations: multi-domain benchmark harness spanning hidden grid-worlds, unknown symbolic rewrite systems, causal circuit repair, and relational graph puzzles, reporting full budget curves `I_B(A, D)` and sample-efficiency curves `ΔI / Δn` under strict layer isolation.
