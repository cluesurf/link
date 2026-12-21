# Base Mathematics of General Intelligence

This treatise formalizes the strictly discrete, 100% deterministic mathematical foundations of general intelligence in `@cluesurf/link`, defined as resource-bounded problem-solving capability. Every base theorem operates over exact discrete integers `ℕ ∪ {∞}` (and finitary exact rational ratios `ℚ_≥0` via integer cross-multiplication where scaling ratios enter), using zero random numbers, zero PRNGs, zero floating-point continua, and zero assumptions about natural language, neural weights, biological substrates, or subjective experience. Optional continuous analytic extensions (`[0, ∞]`, `L_p`, `Δ(S)`, `ℝ^d`) are explicitly segregated from the discrete base.

## The Five-Axiom Discrete Calculus

Every mechanism in Link derives from five coupled discrete axioms (`L1` through `L5`) unified by the minimal Base v2 specification in [00-minimal-kernel.md](00-minimal-kernel.md).

- **Axiom L1 (Factored Lawvere Action-Game Geometry).** A discrete problem space is a factored weighted action-game category `(S, I, (M_i, ∘, ε)_{i ∈ I}, O, τ, λ, c)` over factored states `S ⊆ X_1 × ... × X_m` with presented per-player operator monoids `M_i = ⟨A_i | R_i⟩` over primitive alphabets `A_i` (acting partially on `S` via joint words `M = (∏_{i ∈ I} A_i)*` in simultaneous lockstep play, where individual `M_i` do not act directly on `S`, or via the presented free product `M = *_{i ∈ I} M_i = ⟨⨆_{i ∈ I} A_i | ⋃_{i ∈ I} R_i⟩` specializing to `(⨆_{i ∈ I} A_i)*` when each `M_i` is free in turn-based play with `dom(i, a_i) ⊆ {s ∈ S | turn(s) = i}` and zero cross-player commutation) inducing the Grothendieck action category `S ⋊ M` with state-indexed morphism costs `c : Mor(S ⋊ M) → Q_viable` in the viability-collapsed Lexicographic-Pareto cost monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (lifted to minimal Pareto antichains `𝒫_↑(Q_viable)` under union and Minkowski sum for multi-objective shortest paths, and reducing to the complete quantale `(ℕ ∪ {∞}, ≥, +, 0)` for scalar task cost after excluding `⊤`). Under partial observation and sensor or transition faults on primitive actions `A` (`τ : S × A × S → Cost` with finite transition support and action-conditioned `λ : S × A × O → Cost`, inducing multi-step min-plus Chapman-Kolmogorov transitions on `M = A*` with `τ*(s, ε, s') = 0` iff `s = s'` else `∞` and trace discrepancies on `O*`), states lift to finitely supported **Spohn/Tropical cost-ranked beliefs** `β ∈ [S_disc, Cost]` updated by min-plus Viterbi filtering with guarded `Cost.monus` normalization, and plans lift to **Contingent Policy Tree Morphisms** `π ::= stop | branch(a, o ↦ π_o)` with non-vacuous `r`-plausible minimax cost over unnormalized `B_r(β̃'_o) ≠ ∅`.
- **Axiom L2 (Bi-Cost Path Category and Stratified Equivalence).** Admissible executions form a free path category `Path(G)` with strictly additive primitive execution cost `C_exec : Path(G) → ℕ ∪ {∞}` and a behavioral quotient `Path(G) / ∼` with sub-additive cost. A parameterized combinator library `L ⊆ M` carries exact integer prefix-free Kraft weights (`∑ w_e + w_⊥ ≤ W_max`), cleanly separating `c`-optimal execution search from `DL_L`-guided synthesis and stratifying **Certified `Equate`** from **Refutable/Hypothesized `Equate`**.
- **Axiom L3 (Factored Weighted Bisimulation Lattice and Discrete Rollouts).** Goal-indexed factored state quotients `q_G : S → Z_1 × ... × Z_m` sit in the complete partition lattice `Part(S)`, matching `S / ∼_{bisim, G}` if and only if `∼_{bisim, G}` is a product equivalence relation `∼_{bisim, G} = (∏_j ∼_j)|_S` (context-independent slot equivalence restricting a Cartesian grid partition to `S`). Coinductive top-down Moore partition refinement (`O(|M||S|^2)`, matching Hopcroft / Paige-Tarjan `O(|M||S| log |S|)`) computes the unique coarsest weighted Lawvere bisimulation preserving `(G, dom, w)`, while compositional `P_DSL` CEGAR splitting refines observable contradictions strictly within `≤ |S| − 1` splits. Approximate latent rollouts obey exact discrete Gronwall bounds and integer cross-multiplied rational contraction bounds on finite `ℚ_≥0`.
- **Axiom L4 (Multi-Resource Graded Evidence Boundary).** An agent `A` is evaluated on an explicit finite problem family `F` under a pure integer multi-resource budget `B = (B_steps, B_mem, B_dl) ∈ ℕ^3` (zero wall-clock gating) by an independent graded discrete evidence boundary `E(β_0, π, G) → (falsified, residualCost, mdlBits)`, yielding exact reduced rational capability `I_B(A, F) ∈ ℚ ∩ [0, 1]`.
- **Axiom L5 (Write-Isolated and Readout-Isolated Recursive Closure).** In the formal contract, self-modification `m` transforms pure data-encoded solver IRs inside a fuel-metered and memory-metered VM (realized cooperatively via `#private` guards and `createFuelMeteredStep` in reference TypeScript, with out-of-process WASM/VM sandboxing required for untrusted code) while keeping `(E, F_eval, B)` write-isolated and readout-isolated via either the **1-Bit Blum-Hardt Deterministic Ladder** (`(T + 1)^K` transcripts) or single-use disjoint procedural holdout batches.

## Theorem Dependency Graph

Every theorem in the treatise traces back to `L1` through `L5` without circularity.

```text
L1 (Factored Lawvere Action-Game Geometry on ℕ ∪ {∞}, Q_viable, 𝒫_↑(Q_viable))
 ├── T1.1 Exact Lawvere-Yoneda Isometry (with ∞ states via exact monus ∸)
 │    ├── T1.2 Additive L₁ Zero-Curl Obstruction (Ω(n) distortion on C_n)
 │    └── T1.3 Tropical L_∞ Universality, C_n Wall (k·⌊D⌋ ≥ n) & Modular Escape (k = 1)
 ├── T1.4 Functorial Admissible & Consistent Heuristic + ∞-Unreachability
 ├── T1.5 Spohn Ranked Beliefs [S_disc, Cost] (Guarded Monus) & Contingent Policy Trees
 └── [Analytic Limit Extension] T1.6 Directed Optimal Transport & C1.2 QMDP Collapse

L2 (Bi-Cost Path Category) + L4 (Multi-Resource Evaluation)
 ├── T2.1 Three-Way Shortcut Separation & Stratified Certified vs Refutable Equate
 │    └── P2.2 Exact Integer Kraft Library Bloat Tax ((N − n)·Δc_bloat)
 ├── T2.3 Levin Universal Search Tractability Regime & Conditional-Complexity Bridge
 └── T2.4 Exact Finite Adaptive No-Free-Lunch Conservation & Regularity Necessity

L3 (Factored Weighted Bisimulation Lattice) + L1 (Lawvere Geometry)
 ├── P3.1 Partition Lattice & Compositional Predicate Galois Connection
 ├── T3.2 Unique Coarsest Weighted Lawvere Bisimulation & Coinductive Moore Merge
 ├── T3.3 White-Box Symbolic vs Black-Box P_DSL Empirical CEGAR Termination
 ├── T3.4 Discrete Gronwall Bound, Discrete Contraction Impossibility & ℚ Cross-Multiplication
 │    └── C3.5 Skill-JEPA Macro-Horizon Compression (guarded at L_k = 1, L_F = 1)
 └── P3.6 Trivial Zero-Loss Collapse & T3.7 Discrete Cardinality Anti-Collapse Bound

L4 (Multi-Resource Evidence Boundary) + L5 (Isolated Recursive Closure)
 ├── P4.1 Capability Monotonicity & Viability-Collapsed Lex-Pareto / Bitmask Pareto Orders
 ├── T4.2 Anti-Goodhart Isolation & Blum-Hardt Deterministic 1-Bit Ladder Bound
 ├── T4.3 Protected Monotone Promotion & Finite-Step Stabilization
 ├── T4.4 Rice Undecidability, ∀B Gödel Incompleteness & Bounded Decidability
 ├── T4.5 Reversible Ternary Clean-Ancilla Bridge (U_f³ = I) & Bennett Pebbling Cost
 └── T4.6 Adversarial Determinism Minimax Obstruction (Matching Pennies + Stackelberg)
```

## Epistemic Status Tiers

Every claim in this directory obeys four strict epistemic tiers (synchronized automatically in [master-closure-ledger.md](../master-closure-ledger.md)):

- **Proved in Lean `4.35.0`.** Machine-checked constructive proofs with zero `sorry`, zero `Classical.choice`, zero `native_decide`, and zero custom axioms under `code/proof/Link/` and `code/proof/Statements.lean`.
- **Verified in Code.** Deterministic pure-discrete TypeScript, Rust, and WGSL implementations checked against fail-closed unit and invariant suites under `test/verify/` with zero PRNGs and zero floating-point drift.
- **Controlled Experiment.** Equal-budget ablations, unseen-domain transfers, negative-control mutants, and finite empirical witnesses (including paired 2-cycles, `C_n`, noisy bit flips, Two-Curtain active sensing, adaptive holdout attacks, probe-collision rewrites, and Ski-Rental horizons).
- **Planned and Open.** Unimplemented extensions (pure-integer max-plus tropical networks, full `Expr` Levin enumeration, out-of-process WASM/VM adversarial isolation) plus ten falsifiable open mathematical problems isolated in [05-open-mathematical-problems.md](05-open-mathematical-problems.md).

## Chapter Index

- [00-problem-solution-intelligence.md](00-problem-solution-intelligence.md) formalizes the top-level ontology of `Problem` (current-to-desired state difference), `Solution` (admissible path), and resource-bounded `Intelligence` `I_B` under `B = (B_steps, B_mem, B_dl)`, together with the nine Lean 4 foundation theorems (substrate-independence, anti-lookup-table, combinatorial explosion, coherence ascent vs problem solving, dynamic shift reconstruction, sound compression lift, closed-loop feedback, loops/cycles/undirected embedding, and state-delta generalization).
- [00-adaptive-realizability.md](00-adaptive-realizability.md) closes the six realizability and practical implementation gaps (unbypassable fuel-metered solver VM, joint learning-plus-solving budget capability, online alias-split vs shift-reset diagnosis with finite `(R + 1) * n * a` mistake bound, hierarchical subgoal horizon escape, fixed-`B_dl` LRU skill eviction with dwell hysteresis, anytime monotone planning with viability-guarded safe exploration, and the unified `AdaptiveGeneralAgent` runtime).
- [00-autonomous-concept-intelligence.md](00-autonomous-concept-intelligence.md) removes the remaining manual adapter scaffolding via five constructive Lean 4 theorems: autonomous causal-unlock subgoal discovery and cyclic-lock obstruction (`Link.AutonomousSubgoalDiscovery`), pure-observation active probe splitting with zero `encodeState` oracle and its bisimulation converse (`Link.PureObservationSplitting`), and parametric concept worlds with zero-exploration isomorphic schema transfer (`Link.ParametricConceptWorld`).
- [00-open-frontiers-closure.md](00-open-frontiers-closure.md) closes four open frontiers (bounded-glitch Hamming sensor recovery and Spohn glitch shielding in `Link.NoisySensorRecovery`, reset-free viable homing probes in irreversible worlds in `Link.ResetFreeHomingProbe`, autonomous raw-stream feature projection in `Link.RawStreamFactDiscovery`, and zero-hint structural isomorphism discovery in `Link.AutonomousIsomorphismDiscovery`) and unifies every scale under a single domain-agnostic, recursively self-specializing universal solver (`Link.UniversalProblemSolver`).
- [00-recursive-self-specialization.md](00-recursive-self-specialization.md) upgrades self-specialization from fixed candidate pools to autonomous compositional AST synthesis, append-only skill promotion, Kraft-McMillan prefix-free Elias-gamma two-part MDL compression (`Link.RecursiveSelfSpecialization`), Rust/WebGPU parallel candidate evaluation (`SPECIALIST_EVAL_MDL_WGSL`), and the interactive six-scale browser explorer (`view/problem-space-explorer.html`).
- [00-untrusted-proposer-and-branching-skills.md](00-untrusted-proposer-and-branching-skills.md) closes the formal and engineering bridge for mounting any external model proposer on top of `@cluesurf/link`: fuel- and depth-bounded branching and parameterized skills with Kraft-McMillan two-part family Minimum Description Length (MDL) compression (`Link.BranchingParameterizedSkills`) and a fail-closed untrusted-proposer firewall with all-prefix viability checks, monotone capability, joint oracle/token collapse, tamper-evident polynomial-checksum envelopes, and live shift eviction (`Link.UntrustedProposerFirewall`), paired with a pure-discrete TypeScript runtime adding automatic anti-unification, alias predicate refinement, and pure-integer FIPS-180-4 SHA-256 persistence.
- [00-minimal-kernel.md](00-minimal-kernel.md) specifies Base v2: three discrete structures, two dual moves, two kernel control laws, one self-application recursion, and explicit impossibility boundaries.
- [01-lawvere-problem-geometry.md](01-lawvere-problem-geometry.md) develops `L1` on `(ℕ ∪ {∞}, ≥, +, 0)`, `Q_viable`, and `𝒫_↑(Q_viable)`, exact Lawvere-Yoneda isometry, `L₁` zero-curl obstruction, the `C_n` `k · ⌊D⌋ ≥ n` tropical dimension wall and modular `k = 1` escape, Matoušek's (1996, 1997) `L_∞` walls, functorial heuristics, guarded Spohn ranked beliefs and contingent policy trees, and segregated analytic optimal-transport extensions.
- [02-bicost-compression-and-shortcuts.md](02-bicost-compression-and-shortcuts.md) develops `L2`, strict vs sub-additive costs, stratified Certified vs Refutable `Equate`, integer Kraft bloat tax, Levin's tractability regime and incremental bridge, strict search-unit separation, and finite adaptive No-Free-Lunch conservation.
- [03-abstraction-bisimulation-and-rollout-bounds.md](03-abstraction-bisimulation-and-rollout-bounds.md) develops `L3`, weighted Lawvere bisimulation, coinductive Moore refinement (with the 4-state 2-cycle counterexample), white-box vs black-box `P_DSL` CEGAR, Discrete Contraction Impossibility, exact integer cross-multiplied `ℚ_≥0` contraction bounds, guarded macro-horizon compression, and discrete cardinality anti-collapse bounds.
- [04-recursive-closure-and-incompleteness.md](04-recursive-closure-and-incompleteness.md) develops `L4` and `L5`, multi-resource integer budgets `B = (B_steps, B_mem, B_dl)`, write- and readout-isolation via the Blum-Hardt 1-bit Deterministic Ladder, protected monotone promotion, Rice and `∀ B` Gödel boundaries, clean-ancilla reversible ternary embedding with Bennett pebbling overhead, and the Adversarial Determinism Minimax Obstruction (including Conitzer-Sandholm Stackelberg bounds).
- [05-open-mathematical-problems.md](05-open-mathematical-problems.md) catalogs ten open mathematical problems with formal statements, known partial bounds, and falsification targets.
- [06-computational-ecology-and-evolution.md](06-computational-ecology-and-evolution.md) develops capability ecology, exact `(2 − 1 / C_discover)`-bounded deterministic Online Ski-Rental with corpus bloat tax, unified `Q_viable` and Bitmask Pareto frontiers, guarded co-evolution separation, interventional causal audits, and open-ended expansion.
- [07-how-intelligence-evolves-and-discovers.md](07-how-intelligence-evolves-and-discovers.md) maps discovery methodology, the four structural levers, five evolutionary traps and escapes, and the `E0 → E9` scaffolding-removal ladder onto Base v2.
- [recursive-intelligence-architecture.md](../recursive-intelligence-architecture.md) aligns these foundations with the operational subsystems of `@cluesurf/link`.
