# Open Mathematical Problems

Theorems `T1.1` through `T4.6` establish the strictly discrete foundations and impossibility boundaries of Base v2 (`L1` through `L5`). Beyond those proved guarantees lie ten deep, falsifiable mathematical questions where sharp quantitative bounds or necessary and sufficient characterizations remain open.

## 1. Joint Representation and Quasimetric Sample Complexity

Given black-box transition access `(s, a) ↦ (T(s, a), w(s, a), G(s))` to an unknown finite weighted transition system with unknown minimal weighted bisimulation size `M = |S / ∼_bisim|` and diameter `D`, what is the minimax query complexity `N(M, |M_ops|, D, ε)` to jointly discover a factored goal-indexed quotient `q_G : S → Z_1 × ... × Z_m` over `P_DSL` and a `1`-Lipschitz structured discrete quasimetric `Φ` whose induced `A*` heuristic achieves `(1 + ε)`-approximate optimality?

- **Known status.** Separate bounds exist for tabular shortest paths and exact deterministic automata learning (`L*` with equivalence queries), Theorem `1.3` proves existential exactness at `k = M` alongside the `k · ⌊D⌋ ≥ n` `C_n` lower bound, and Theorem `3.3` separates white-box symbolic CEGAR from black-box empirical `P_DSL` CEGAR. Theorem 38 (`Link.NoisyJointRepresentationStability`) extends exact quotient lifting beyond axis-aligned masks to arbitrary `GF(2)` linear-parity projections, proves genuine concrete-graph `1`-Lipschitzness and goal admissibility from quotient potentials, and separates an `entangledParityWorld` where axis-aligned masks require at least `8` states while a rank-`1` `GF(2)` parity quotient collapses $2^m$ states to `2` (paired with autonomous `GF(2)` nullspace discovery and Bellman-Ford induction in TypeScript).
- **What is open.** Tight minimax active query complexity `N(M, |M_ops|, D, ε)` when arbitrary nonlinear weighted bisimulation `∼_bisim` and compositional potentials must be discovered simultaneously from active trajectories without an external equivalence oracle.
- **Falsification target.** Matching information-theoretic lower bounds and constructive polynomial-in-`(M, |M_ops|, D)` algorithms (or a cryptographic/parity separation proving super-polynomial lower bounds without structural priors).

## 2. Optimal Exploration and Exploitation in Autonomous Problem Generation

An autonomous solver can invest integer compute budget `C(P) ∈ ℕ` into generating and solving self-proposed training problems `P` that update `(q_G, T̂, L, Φ)`, aiming to maximize downstream held-out capability `I_B(A, F)`. Define the discrete marginal competence return per unit budget:

$$\rho(P \mid A_t) := \frac{\Delta I_B(A_t, F \mid P)}{C(P)}$$

- **Known status.** Integer frontier split balance `|2 · passCount(P) − |F_front||` targets immediate disagreement across the Pareto frontier, while Gittins indices solve independent multi-armed bandits without cross-arm dependency coupling. Theorem 37 (`Link.CurriculumComplexityAndDynamicPaging`) proves exponential topological-vs-reverse scheduling separation (`m` vs `2^{m + 1} - 3`) on `coupledChainDag` and constructs a polynomial-size Karp-style reduction from `SetCover` to disjunctive-unlocker curriculum selection (`CurriculumUnlocksAll ↔ IsValidSetCover` and `selectionTotalCost ≤ k + u ↔ IsValidSetCover`), establishing NP-hardness for the disjunctive coupled selection problem.
- **What is open.** Tight approximation ratios (e.g., whether greedy/index policies match `ln u` or whether conjunctive-prerequisite DAG scheduling with partial unlock discounts is even harder, e.g., PSPACE-hard under adaptive discovery uncertainty).
- **Falsification target.** Either a polynomial-time approximation scheme with provable competitive ratio relative to the clairvoyant curriculum, or a formal hardness reduction from a canonical DAG scheduling problem.

## 3. Phase Transitions and Non-Stagnation in Open-Ended Curricula

Theorem `4.3` guarantees finite stabilization of protected self-improvement, yet allows premature plateauing at a strict local optimum `I_∞ < I^*`.

- **Known status.** Monotone promotion prevents regression and Bitmask Pareto frontiers (`W ≥ 2`) escape deceptive stepping-stone traps, while Theorem `4.4` proves no computable proof gate can verify universal `∀ B` improvement across Turing-complete solvers. Theorem 33 (`Link.UnifiedClosedLoopIntelligence`) exhibits a doubling-horizon coupled hierarchy, and Theorem 37 (`Link.CurriculumComplexityAndDynamicPaging`) removes hardcoded stage hints by proving a genuinely unguided `O(k^2)` binary two-call enumerator bootstraps every stage `k ≥ 1` at exact budget `stageDlBudget k = 8 + 2 · eliasGammaBits(k − 1)` while proving a sharp universal percolation plateau threshold across *all* `ParamSkillExpr` whenever `paramSkillBits actionBits e < stageDlBudget k`.
- **What is open.** Generalizing this sharp percolation threshold from binary two-call doubling hierarchies to arbitrary-arity prefix-free AST enumerators over arbitrary uncoupled infinite problem families parameterized by scale `n`.
- **Falsification target.** A sharp percolation or branching-process threshold separating stagnating regimes from unboundedly scaling regimes on a concrete infinite benchmark hierarchy.

## 4. Optimal Online Library Eviction Under Distribution Shift

Proposition `2.2` establishes the exact integer Kraft bloat tax and full corpus non-use penalty `(N − n) · Δc_bloat`, while [06-computational-ecology-and-evolution.md](06-computational-ecology-and-evolution.md) proves that deterministic Online Ski-Rental achieves exact competitive ratio `2` (versus `e / (e − 1) ≈ 1.582` randomized) on stationary horizons.

- **Known status.** Under stationary reuse frequency `p_use`, promoting a combinator strictly pays off iff `p_use > Δc_bloat / (Δc_use + Δc_bloat)` and deterministic Ski-Rental bounds cumulative cost by `2 · OPT`. For non-stationary resurfacing regimes over fixed slot capacity `K` and uniform unit miss cost, Theorem 37 (`Link.CurriculumComplexityAndDynamicPaging`) proves matching deterministic bounds: every stateful deterministic `OnlinePagingPolicy K` suffers worst-case `K · OPT` misses on a `K + 1`-skill adversarial stream, while deterministic LRU (inhabiting `OnlinePagingPolicy K`) achieves the matching Sleator-Tarjan upper bounds `≤ K · OPT + K` (arbitrary initial cache) and `≤ K · OPT` (empty initial cache).
- **What is open.** Extending these tight uniform-slot bounds to variable-size bit-length caching (weighted paging) coupled jointly with Kraft bloat tax and Levin re-synthesis cost.
- **Falsification target.** A deterministic paging/caching-style eviction policy with matching competitive lower and upper bounds in terms of active library capacity and distribution-shift count.

## 5. Ranked-Belief Stability Under Bounded Adversarial and Sensor Noise

Theorem `1.5` upgrades unweighted `Pow(S)` to Spohn/Tropical cost-ranked beliefs `β ∈ [S_disc, Cost]` with guarded `Cost.monus` normalization, preventing empty-set collapse under finite sensor discrepancies `λ(s', a, o') < ∞`, while Theorem `3.2` characterizes exact weighted bisimulation `∼_bisim`.

- **Known status.** Under bounded cumulative fault rate, rank-`0` states track minimum-fault trajectories and `r`-plausible contingent policy trees preserve soundness over unnormalized `B_r(β̃'_o) ≠ ∅`. Theorem 21 (`Link.NoisySensorRecovery`) adds deterministic Hamming-margin decoding (`d_H ≥ 2 e + 1`) with stateful Spohn glitch shielding, Theorem 32 (`Link.ExactRationalStochasticAndCostlyVerifier`) adds exact rational $\mathbb{Q}_{\ge 0}$ i.i.d. 3-way majority amplification alongside certified `SafeReversibleBasin` exploration, and Theorem 38 (`Link.NoisyJointRepresentationStability`) proves that under any adversarial trace with `≤ e` bit flips per step and `d_H ≥ 2 e + 1`, the shielded quotient learner incurs `0` false splits, `0` false shift resets, bounded quotient size `|Z| ≤ M`, `0` execution-cost discrepancy on arbitrary traces, and exact global optimality under full edge coverage (paired with an `e + 1` false-split and goal-error breakdown converse).
- **What is open.** Sharp minimax planning gaps and quotient-size bounds under unbounded stochastic bit-flip rate `η` (including correlated bursts exceeding `e` per step) when both class costs and goal predicates must also be estimated online from noisy observations.
- **Falsification target.** Tight upper and lower bounds linking `(η, r, H)` to worst-case minimax planning gap and `P_DSL` split false-positive rate.

## 6. Minimal Compositional Quasimetric Dimension Beyond Flat Tropical Tables

Theorem `1.3` proves that flat Tropical `L_∞` embeddings `max_{1 ≤ i ≤ k} (f_i(y) ∸ f_i(x))` suffer an exact linear lower bound `k · ⌊D⌋ ≥ n` on directed cycles `C_n` (forcing `k ≥ n` for all `D < 2`), while modular cyclic coordinates `(θ(y) − θ(x)) mod m` collapse `C_n` to `k = 1` integer. Meanwhile, Matoušek (1996) establishes `L_∞` lower bounds of `Ω(n^{1/2} / log n)` up to `D < 5` on `C_4`-free girth-6 graphs and `Ω(n / log n)` at `D < 3` on `K_{n/2, n/2}`, distinct from Matoušek (1997) forcing `k ≥ n^{c(d, λ_2)/D}` on `n`-vertex bounded-degree expanders.

- **Known status.** Flat `dim_∞(S, d) ≤ |S|` reduces to Dushnik-Miller order dimension on posets (NP-complete for `k ≥ 3`), while combining implemented `[N][K]` forward/reverse landmarks and modular coordinates (with planned integer `1`-Lipschitz max-plus tropical networks) circumvents cyclic walls.
- **What is open.** Which natural combinatorial planning families (Cayley graphs, factored key-door worlds, planar directed graphs, AST rewrite graphs) admit exact or `(1 + ε)`-approximate representations of size `O(polylog |S|)` using Base v2's compositional primitive family (landmarks, modular coordinates, and planned bounded-depth integer max-plus networks)?
- **Falsification target.** Exact compositional dimension bounds for finite-group Cayley graphs and factored planning domains, or circuit lower bounds showing where compositional integer tropical networks still hit exponential walls.

## 7. Exact Dynamical Conditions for Skill-JEPA Macro Contraction

Theorem `3.4` proves **Discrete Contraction Impossibility** on separated `ℕ`-valued spaces alongside exact integer cross-multiplied contraction `q^H e_H (q − p) ≤ δ q (q^H − p^H)` on finite `ℚ_≥0` spaces, and Corollary `3.5` proves macro-horizon compression whenever `L_k < L_F^k` (guarded at `L_k = 1` and `L_F = 1`).

- **Known status.** Exact Gronwall bounds hold across all Lipschitz regimes with both forward defect `δ_fwd` and reverse admissibility defect `δ_rev`.
- **What is open.** Under what exact discrete graph-theoretic invariants (bottleneck conductance, funnel vertex cuts, quotient mixing, or finite rational Lyapunov basins at subgoal boundaries) does a direct `k`-step macro predictor `F^{(k)}` over `ℚ_≥0` provably achieve strictly sub-multiplicative expansion `L_k < L_F^k`?
- **Falsification target.** A theorem predicting `L_k / L_F^k` quantitatively from the discrete cut conductance or bottleneck structure of `(Z, T̂)`.

## 8. Computational Complexity of Certified E-Graph Equivalence Discovery

Theorem `2.1` proves that genuine primitive execution shortcuts (`C_exec(γ') < C_exec(γ)`) strictly require globally certified semantic equivalences `γ' ∼ γ`, separating Certified `Equate` from Refutable `Equate`, while AC rules can trigger combinatorial e-graph blowup.

- **Known status.** Bounded integer E-Graphs compactly pack exponentially many equivalent derivations once rewrite rules are certified, yet deciding word equivalence in general finitely presented monoids is undecidable, and discovering globally valid congruences from black-box transitions is strictly harder. Theorem 35 (`Link.HigherOrderAntiUnificationAndEquate`) proves a concrete valley-crossing separation on a 6-state cyclic monoid (`3` bidirectional rules, `6` directed rules, `cost 6 -> peak 10 -> optimal shortcut 2`) where greedy monotone search is trapped forever while bounded-peak search (for `rounds ≥ 2`) succeeds iff `peakBound ≥ 10`, and establishes the exact compute-split break-even iff `c_sat + n · c_short < n · c_raw ↔ c_sat < n · (c_raw − c_short)`.
- **What is open.** General quantitative tradeoff bounds on black-box Refutable `Equate` discovery and saturation scheduling parameterized jointly by peak intermediate rewrite height and congruence branching factor across arbitrary rewrite systems.
- **Falsification target.** Quantitative tradeoff bounds parameterized by peak intermediate rewrite height and congruence branching factor.

## 9. Directed Gromov-Hausdorff Bounds on Cross-Domain Transfer

Given two discrete Lawvere action spaces `(S_1, d_1)` and `(S_2, d_2)` with minimal weighted bisimulation quotients `Q_1` and `Q_2`, an agent trained on `F_1` transfers its `P_DSL` quotient and combinator library `L_1` to `F_2` via Plotkin anti-unification (`g ∘ φ = φ ∘ f`).

- **Known status.** Exact equivariant isomorphism `φ : Q_1 ≅ Q_2` transports verified paths and combinators with zero loss, and Theorem 30 (`Link.ApproximateMorphismTransfer`) extends this to partial world morphisms with bounded local repair. Theorem 36 (`Link.DirectedGromovHausdorffTransfer`) formalizes exact integer directed Lawvere correspondence distortion `δ_GH`, proves triangle composition and deflated admissible heuristic transport (`d_1(x, g_1) ∸ ε ≤ d_2(y, g_2) ≤ d_1(x, g_1) + ε`), exhibits a positive-gain graceful-degradation family at `δ_GH = 1` where deflated A* beats cold search by `n` expansions, exhibits a sharp unit-distortion cliff counterexample at `δ_GH = 1` where naive open-loop replay collapses to `0%` across every valid source plan while bounded local repair restores `100%`, and proves infinite-distortion unreachability separation.
- **What is open.** Tight universal lower and upper bounds on transferred search speedup across arbitrary graph classes of bounded `δ_GH`, and tractable algorithms for discovering low-distortion correspondences on unlabeled graphs.
- **Falsification target.** A constructive transfer bound showing graceful degradation with `δ_GH(Q_1, Q_2)`, or sharp counterexamples where unit distortion breaks algebraic combinator transfer.

## 10. Adaptive Holdout Capacity Under Unbounded Deterministic Self-Modification

Theorem `4.2` Part 3 proves that under external i.i.d. sampling, `A_0`-independence, and stateless per-instance evaluation, the **1-Bit Blum-Hardt Deterministic Ladder** protects a static holdout set of size `n_eval` across `T` adaptive rounds with zero PRNGs using `n_eval = O((ln T) / ε^3 + ln(1 / δ) / ε^2)` samples (capping promotions at `K ≤ ⌊1 / Δ⌋` and adaptive transcripts at `(T + 1)^K`).

- **Known status.** Without readout isolation, deterministic adaptive optimization overfits a fixed holdout set in `T = O(n_eval)` rounds. The 1-bit Ladder extends survival exponentially to `T = exp(Ω(n_eval ε^3))` at fixed `K`. Theorem 39 (`Link.BoundedAdversaryAndHoldoutSecurity`) couples the Blum-Hardt Ladder directly to procedural generator keyspaces and proves an exact unconditional integer pigeonhole inversion-resistance bound: whenever `(T + 1)^K · b_inv < 2^{keyBits}`, at least `2^{keyBits} − (T + 1)^K · b_inv ≥ 1` keys remain uninverted and an observed valid transcript has consistent key fiber strictly larger than `b_inv`, matched by a small-seed inversion overfitting converse (`2^{keyBits} ≤ b_inv`) scoring `100%` on the inverted generator vs `0%` on a fresh key.
- **What is open.** Tighter computational (non-information-theoretic) generalization guarantees when an adversary runs for super-polynomial time or leverages structural side information about a fixed low-description-length generator family `G_eval` across unbounded `t → ∞`.
- **Falsification target.** A sharp information-theoretic lower bound linking generator complexity `d_gen`, promotion count `K`, and generalization gap matched by a concrete deterministic kernel protocol.
