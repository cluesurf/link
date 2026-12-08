# Open Mathematical Problems

Theorems `T1.1` through `T4.5` establish the structural foundations of the Five-Axiom Link Calculus (`L1` through `L5`). Beyond those proved guarantees lie ten deep, falsifiable mathematical questions where sharp quantitative bounds or necessary and sufficient characterizations remain open.

## 1. Joint Representation and Quasimetric Sample Complexity

Given black-box transition access `(s, a) ↦ (T(s, a), G(s))` to an unknown finite deterministic or stochastic transition system with unknown minimal bisimulation size `M = |S / ∼_bisim|` and diameter `D`, what is the minimax query complexity `N(M, |A|, D, ε, δ)` to jointly learn an encoder `E : S → Z` and a `1`-Lipschitz tropical `L_∞` or smooth `L_p` quasimetric `d_θ` whose induced `A*` heuristic achieves `(1 + ε)`-approximate optimality with probability at least `1 − δ`?

- **Known status.** Separate bounds exist for tabular shortest paths and exact deterministic automata learning (`L*` with equivalence queries), and Theorem `1.3` proves existential exactness at dimension `k = M`.
- **What is open.** Tight sample complexity when the state equivalence partition `∼_bisim` and the asymmetric distance potentials must be discovered simultaneously from active trajectory rollouts without an external equivalence oracle.
- **Falsification target.** Matching information-theoretic lower bounds and constructive polynomial-in-`(M, |A|, D)` algorithms (or a cryptographic/parity separation proving super-polynomial lower bounds without structural priors).

## 2. Optimal Exploration and Exploitation in Autonomous Problem Generation

An autonomous solver can invest compute budget `C(P)` into generating and solving self-proposed training problems `P` that update its operator library `L` and heuristics, aiming to maximize downstream held-out capability `I_B(A, D)`. Define the marginal competence gain per unit cost:

$$\rho(P \mid A_t) := \frac{\mathbb{E}\bigl[\Delta I_B(A_t, D \mid P)\bigr]}{C(P)}$$

- **Known status.** Local heuristics such as competence-boundary targeting `U(P) = 4 p (1 − p)` (peaking at `p = 0.5`) maximize immediate binary outcome entropy, while Gittins indices solve independent multi-armed bandits without cross-arm coupling.
- **What is open.** When solving problem `P_1` unlocks macros or abstractions that compress `P_2`, arms are strongly coupled across a dependency DAG. Does optimal curriculum selection admit a tractable constant-factor approximation index policy, or is finite-horizon curriculum scheduling NP-hard or PSPACE-hard even on known finite DAGs?
- **Falsification target.** Either a polynomial-time approximation scheme with provable regret bound relative to the clairvoyant curriculum, or a formal hardness reduction from a canonical DAG scheduling problem.

## 3. Phase Transitions and Non-Stagnation in Open-Ended Curricula

Theorem `4.3` guarantees convergence of protected self-improvement to a limit `I_∞ ≤ 1`, yet allows premature stagnation at a strict local optimum `I_∞ < I^*`.

- **Known status.** Monotone promotion prevents regression and finite grids bound total promotions, while Theorem `4.4` proves no universal computable check guarantees global optimality across Turing-complete solvers.
- **What is open.** For structured infinite problem families parameterized by complexity scale `n` (such as arbitrary-size planning, rewriting, or theorem-proving domains), what necessary and sufficient conditions on the proposal distribution `m_t`, macro-compression threshold, and problem generator `G_prob` guarantee a strictly positive capability phase `lim inf_{n → ∞} I_{B(n)}(A_{t(n)}, D_n) > 0` without plateauing?
- **Falsification target.** A sharp percolation or branching-process threshold separating stagnating regimes from unboundedly scaling regimes on a concrete infinite benchmark hierarchy.

## 4. Sharp Compression versus Branching Bloat Equilibrium

Proposition `2.2` establishes the exact prefix-free Kraft bloat tax `τ = log₂(1 / (1 − 2^{-ℓ(m)}))` for Levin universal search, while in graph search (`A*`, MCTS, bidirectional BFS) adding a macro `m` simultaneously reduces solution depth `d` and increases effective branching factor from `b` to `b + 1`.

- **Known status.** In exact Levin search, net gain is positive if and only if total corpus bit savings exceed the Kraft tax across untouched tokens. For fixed depth reduction `Δd` in uniform tree search of branching factor `b`, macro addition helps when `(b + 1)^{d − Δd} < b^d`.
- **What is open.** What is the exact dynamic retention and eviction law for an evolving library `L_t` under shifting task distributions that maximizes `I_B(A_{L_t}, D)` jointly across heuristic graph search and Levin enumeration without catastrophic library bloat?
- **Falsification target.** A closed-form online eviction threshold provably competitive with the optimal hindsight static library `L^*` within an explicit multiplicative factor.

## 5. Continuous-to-Discrete Bisimulation Stability under Observation Noise

Theorem `3.2` proves exact minimality of `∼_bisim` and Crutchfield causal states `∼_ε` when future distributions match identically. Under noisy continuous sensors, almost every pair of histories differs slightly (`P(O' | h_1, a) ≠ P(O' | h_2, a)`), collapsing exact equivalence back to `⊥`.

- **Known status.** Approximate probabilistic bisimulation pseudometrics (Ferns, Panangaden, and Precup) bound value-function differences via discounted Kantorovich fixed points, at high computational cost and sensitivity to discount factor `γ`.
- **What is open.** What is the sharpest quantitative stability theorem relating `ε`-approximate causal-state clustering under finite sample noise directly to bounded multi-step planning suboptimality without exponential growth in abstract state count `|Z|`?
- **Falsification target.** Tight upper and lower bounds linking cluster radius `ε`, sample count `N`, planning horizon `H`, and concrete policy suboptimality gap.

## 6. Minimal Tropical Embedding Dimension of Finite Lawvere Spaces

Theorem `1.3` guarantees exact isometric tropical `L_∞` representation of every `n`-state Lawvere metric space using `k = n` potentials `f_1, ..., f_n : S → [0, ∞]`. Define the minimal tropical dimension `dim_∞(S, d)` as the smallest `k` achieving exact equality `d(x, y) = max_{1 ≤ i ≤ k} (f_i(y) ∸ f_i(x))` for all `x, y ∈ S`.

- **Known status.** Clearly `dim_∞(S, d) ≤ |S|`. For special poset reachability quasimetrics (`d ∈ {0, ∞}`), `dim_∞` relates closely to Dushnik-Miller order dimension, for which deciding `dim ≤ k` is NP-complete for every fixed `k ≥ 3`.
- **What is open.** What graph-theoretic or categorical invariants tightly characterize `dim_∞(S, d)` for general weighted asymmetric problem graphs, and which natural combinatorial planning families admit polylogarithmic tropical dimension `dim_∞(S, d) = O(log |S|)` or `O(polylog |S|)`?
- **Falsification target.** Exact characterizations for Cayley graphs, grid worlds with keys, and planar directed graphs, plus tight approximate `(1 + ε)`-distortion dimension reduction bounds analogous to Bourgain and Johnson-Lindenstrauss theorems for directed quasimetrics.

## 7. Exact Dynamical Conditions for Skill-JEPA Macro Contraction

Corollary `3.5` proves that a `k`-step temporal skill predictor beats primitive `1`-step rollout exponentially when `L_k < L_F^k`, while naive `k`-fold composition yields zero gain (`L_k = L_F^k`).

- **Known status.** Exact Gronwall bounds hold in every regime (`L_F < 1`, `L_F = 1`, `L_F > 1`), and saturation is proved.
- **What is open.** Under what exact structural invariants of the underlying system (timescale separation, Koopman spectral gaps, bottleneck funnel states, or Lyapunov basin contraction at subgoal boundaries) does an optimal `k`-step latent predictor `F^{(k)}` provably achieve strictly sub-multiplicative expansion `L_k < L_F^k`?
- **Falsification target.** A theorem predicting `L_k / L_F^k` quantitatively from the spectral gap or bottleneck conductance of the underlying transition operator `T`.

## 8. Statistical and Computational Complexity of E-Graph Equivalence Discovery

Theorem `2.1` proves that genuine primitive execution shortcuts (`C_exec(γ') < C_exec(γ)`) strictly require discovering nontrivial semantic equivalences `γ' ∼ γ` in the quotient path category.

- **Known status.** Equality saturation in e-graphs compactly represents exponentially many equivalent expressions once rewrite rules are known, yet deciding equivalence in general term-rewriting systems can be undecidable or non-elementary, and discovering new algebraic identities from black-box transitions is even harder.
- **What is open.** What is the optimal compute split between expanding an e-graph congruence closure versus direct heuristic search in `Path(G)` when shortest equivalent proofs pass through intermediate states of higher execution cost than either endpoint?
- **Falsification target.** Quantitative tradeoff bounds parameterized by peak intermediate rewrite height and congruence branching factor.

## 9. Directed Gromov-Hausdorff Bounds on Cross-Domain Transfer

Given two Lawvere problem spaces `(S_1, d_1)` and `(S_2, d_2)` with minimal bisimulation quotients `Q_1 = S_1 / ∼_1` and `Q_2 = S_2 / ∼_2`, an agent trained on `D_1` transfers its learned library `L_1` and representation atlas to `D_2`.

- **Known status.** Exact equivariant isomorphism `φ : Q_1 ≅ Q_2` transports solved paths and macros with zero loss.
- **What is open.** Can the cross-domain transfer capability gain `I_B(A(L_1), D_2) − I_B(A(∅), D_2)` be tightly bounded from below and above by a directed Gromov-Hausdorff or directed Gromov-Wasserstein distortion between the Lawvere quotients `(Q_1, d_1)` and `(Q_2, d_2)`?
- **Falsification target.** A constructive transfer bound showing graceful degradation with directed Gromov-Hausdorff distortion `δ_GH(Q_1, Q_2)`, or counterexamples where small geometric distortion destroys algebraic macro transfer.

## 10. Adaptive Holdout Capacity Under Unbounded Recursive Self-Modification

Theorem `4.2` Part 3 gives a worst-case union bound `O(√(ln(T / δ) / n_eval))` when `T` architectures are evaluated on a fixed holdout set of size `n_eval`.

- **Known status.** Standard union bounds scale logarithmically in `T` for non-adaptive queries, while fully adaptive query sequences in statistical learning can overfit in `O(n_eval)` rounds unless protected by differential privacy or thresholdout noise (which achieves `O(n_eval^2)` adaptive queries).
- **What is open.** In a Protected Kernel using a procedural problem generator `D_eval` with finite parametric complexity `d_gen`, what is the exact minimum fresh-entropy rate per accepted promotion needed to hold generalization error `|Î_B(A_t) − I_B^*(A_t)| ≤ ε` across unbounded recursive iterations `t → ∞`?
- **Falsification target.** A sharp information-theoretic lower bound on fresh holdout bits per promotion step matched by a concrete procedural kernel protocol.
