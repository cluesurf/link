# Base Mathematics of General Intelligence

This specification formalizes the axiomatic foundations of general intelligence in `@cluesurf/link`, defined strictly as resource-bounded problem-solving capability. The calculus operates without presupposing natural language, neural weights, biological substrates, or subjective experience. Physical realization enters only as a substrate-independent reversible embedding bridge.

## The Five-Axiom Link Calculus

Every mechanism in Link derives from five coupled axioms (`L1` through `L5`).

- **Axiom L1 (Lawvere Problem Geometry).** A deterministic problem space is a Lawvere metric space `(S, d)`, meaning a category enriched over the symmetric monoidal closed quantale `([0, ∞], ≥, +, 0)`. Directed shortest-path cost satisfies reflexivity and the directed triangle inequality, permits strict asymmetry, and represents unreachability natively by `∞`. Under uncertainty, `(S, d)` lifts functorially to belief distributions `Δ(S)` through directed optimal transport.
- **Axiom L2 (Bi-Cost Path Category).** Admissible executions form a free path category `Path(G)` equipped with two separate cost functionals and a behavioral congruence `∼`. Additive primitive execution cost `C_exec` tracks real world-step work, while library-relative description length `DL_L` tracks prefix-free specification cost over an evolving operator library `L`.
- **Axiom L3 (Abstraction and Bisimulation Lattice).** State distinctions form equivalence relations ordered by refinement in the complete partition lattice `Part(S)`. Sound abstractions are commuting homomorphisms refining the unique coarsest goal-respecting bisimulation `∼_bisim`. Approximate latent world models carry an explicit one-step commutation defect `δ` and Lipschitz expansion rate `L_F`.
- **Axiom L4 (Resource-Bounded Verifiable Evaluation).** An agent `A` is measured on a problem distribution `D` under a hard computational budget `B` using an independent verifier `V`, defining the capability frontier `I_B(A, D)` in `[0, 1]`.
- **Axiom L5 (Protected Recursive Closure).** Self-modification `m` transforms solvers inside a typed artifact universe while keeping `(V, D_eval, B)` write-isolated inside an immutable Protected Kernel. Promotion requires strict held-out improvement with lossless rollback on rejection.

## Theorem Dependency Graph

Every theorem in the five chapters traces directly back to `L1` through `L5` without circularity.

```text
L1 (Lawvere Problem Geometry)
 ├── T1.1 Exact Lawvere-Yoneda Isometry (with ∞ states)
 │    ├── T1.2 Additive L1 Zero-Curl Obstruction (Ω(n) distortion on C_n)
 │    └── T1.3 Tropical L∞ Exact Universality & Smooth Lp Convergence
 ├── T1.4 Functorial Admissible & Consistent Heuristic + ∞-Unreachability
 └── T1.5 Directed Kantorovich-Wasserstein Lawvere Lifting & Duality
      └── C1.6 Clairvoyant Optimal-Transport Lower Bound for POMDPs

L2 (Bi-Cost Path Category) + L4 (Resource-Bounded Evaluation)
 ├── T2.1 Three-Way Shortcut Separation (Search vs DL vs C_exec)
 │    └── P2.2 Exact Kraft Library Bloat Criterion
 ├── T2.3 Levin Universal Search Bound & Compression Amplification (2^ΔDL)
 └── T2.4 Exact Finite No-Free-Lunch Conservation & Regularity Necessity

L3 (Abstraction Lattice) + L1 (Lawvere Geometry)
 ├── P3.1 Partition Lattice & Predicate Galois Connection
 ├── T3.2 Unique Minimal Sound Quotient (Coarsest Bisimulation & Causal States)
 ├── T3.3 Tight Finite CEGAR Termination Bound (≤ |S| - 1 Splits)
 ├── T3.4 Exact δ-Commuting Discrete Gronwall Rollout Bound
 │    └── C3.5 Skill-JEPA Macro-Horizon Compression (L_k < L_F^k Criterion)
 └── P3.6 Trivial Zero-Loss Collapse & T3.7 Anti-Collapse Entropy/Trace Bounds

L4 (Resource-Bounded Evaluation) + L5 (Protected Recursive Closure)
 ├── P4.1 Capability Frontier Monotonicity & Multi-Axis Pareto Dominance
 ├── T4.2 Anti-Goodhart Verifier-Isolation Theorem & Adaptive Hoeffding Margin
 ├── T4.3 Protected Monotone Promotion & Finite-Grid Stabilization
 ├── T4.4 Rice & Gödel Completeness Obstruction + Bounded Decidability
 └── T4.5 Substrate-Independent Reversible Ternary Bijection Bridge (U_f^3 = I)
```

## Epistemic Status Ledger

Every mathematical claim in this directory is classified under three strict epistemic tiers.

- **Formally Proved.** All theorems labeled `T1.1` through `T4.5` and propositions `P2.2`, `P3.1`, `P3.6`, `P4.1` carry complete, self-contained mathematical proofs in the five chapters below with explicit hypotheses and edge-case checks (including `∞`, zero probabilities, and boundary regimes).
- **Computationally Verified.** Every finite theorem, sharp counterexample, bound saturation case, and negative-control ablation mutant is checked deterministically (with zero calls to `Math.random()`) in [base-math-theorems.ts](../../test/verify/base-math-theorems.ts). Passing that verifier confirms consistency on finite witness spaces and detects broken hypotheses, while full mathematical generality rests on the analytic proofs.
- **Mathematically Open.** Ten falsifiable open problems concerning joint representation-quasimetric sample complexity, optimal curriculum scheduling, non-stagnation conditions, macro-library bloat equilibria, noisy bisimulation stability, minimal tropical dimension, macro-contraction invariants, e-graph complexity barriers, cross-domain transfer distance, and adaptive holdout capacity are isolated in [05-open-mathematical-problems.md](05-open-mathematical-problems.md).

## Chapter Index

- [00-minimal-kernel.md](00-minimal-kernel.md) distills the discrete deterministic kernel into three primitive structures, two dual moves, and one recursion principle.
- [01-lawvere-problem-geometry.md](01-lawvere-problem-geometry.md) develops `L1`, exact Lawvere-Yoneda universality with `∞`, the additive `L₁` zero-curl obstruction, tropical `L_∞` and smooth `L_p` universality, functorial heuristics, and directed optimal transport on belief space.
- [02-bicost-compression-and-shortcuts.md](02-bicost-compression-and-shortcuts.md) develops `L2`, the bi-cost path category, the three-way shortcut separation theorem, the exact Kraft bloat tax, Levin compression amplification, and finite No-Free-Lunch conservation.
- [03-abstraction-bisimulation-and-rollout-bounds.md](03-abstraction-bisimulation-and-rollout-bounds.md) develops `L3`, the partition lattice and Galois connection, unique minimal sound quotients and Crutchfield causal states, tight finite CEGAR termination, exact `δ`-commuting Gronwall rollout bounds, Skill-JEPA horizon compression, and anti-collapse bounds.
- [04-recursive-closure-and-incompleteness.md](04-recursive-closure-and-incompleteness.md) develops `L4` and `L5`, the resource-bounded capability frontier, the Anti-Goodhart Verifier-Isolation theorem, protected monotone promotion, Rice and Gödel obstructions, and the reversible ternary bijection bridge.
- [05-open-mathematical-problems.md](05-open-mathematical-problems.md) catalogs ten open mathematical problems with formal statements, known partial bounds, and falsification criteria.
- [06-computational-ecology-and-evolution.md](06-computational-ecology-and-evolution.md) develops capability ecology, Pareto stepping-stone retention, co-evolving challenge matrices, and open-ended framework expansion.
- [07-how-intelligence-evolves-and-discovers.md](07-how-intelligence-evolves-and-discovers.md) maps scientific discovery methodology and evolutionary mechanisms onto Link's operators.
- [recursive-intelligence-architecture.md](../recursive-intelligence-architecture.md) aligns these foundations with the operational subsystems of `@cluesurf/link`.
