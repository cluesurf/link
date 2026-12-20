# Formal Model of Problem, Solution, and Intelligence

This specification defines the top-level mathematical ontology of **Link Theory**, mechanized constructively in [`code/proof/Link/IntelligenceFoundation.lean`](../../code/proof/Link/IntelligenceFoundation.lean) (Lean 4.35.0, zero `sorry`, zero `Classical.choice`, zero custom axioms) and mirrored in pure-discrete TypeScript in [`code/base/intelligence-foundation.ts`](../../code/base/intelligence-foundation.ts).

## 1. Everyday Intuition

Consider the simplest possible example of a problem. You are standing here, and you want to be over there. The problem is simply the fact that you are not yet in the final position. Many routes can carry you from here to there, and some routes cost far less effort than others.

Link Theory formalizes that exact picture without relying on human language, neural networks, biological tissue, or subjective experience:

1. A **problem** is the gap between a current state and a desired goal region inside a directed graph of allowed moves.
2. A **solution** is a valid path of allowed moves connecting the current state into the goal region (or, when the exact state is hidden, a branching if-then feedback tree).
3. **Snapshot intelligence** ($I_B$) is a measure of what a solver is capable of right now at a fixed point in time across a non-empty family of problems, under strict integer limits on steps, working memory, and program size.
4. **Adaptive general intelligence** is a stronger dynamic capability: revising an internal compressed map when the world shifts and extracting reusable rules from experience so snapshot capability rises across strictly unseen problem families.

## 2. Five-Stage Mental Ladder

To build the general picture cleanly without hand-waving, climb five stages from the simplest network up to a self-updating general solver (illustrated visually in [`view/link-mental-ladder.png`](../../view/link-mental-ladder.png)):

1. **Stage 1: States and Links Traversal.** Picture a directed network of nodes connected by arrows. One highlighted set holds where you could be right now (the current set), and another highlighted set marks where you want to be (the goal set). A problem exists whenever your current node sits outside the goal set. A solution is any valid path of arrows from your current node into the goal set. Directed links allow loops, cycles, symmetric two-way moves, and irreversible one-way traps.
2. **Stage 2: Budgets and Compression.** Bare traversal is too loose because blind search traverses graphs and giant lookup tables answer in one step. Adding strict integer limits $B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}})$ on discovery steps, peak memory, and program size eliminates both extremes. To succeed inside tight limits, a solver must compress the giant raw network into a small reusable map of grouped states and shortcuts.
3. **Stage 3: Fog and Branching Plans.** In realistic environments, multiple distinct worlds produce the same initial reading. One fixed straight path fails on at least one hidden branch. Solutions therefore generalize from straight action lists into contingent feedback trees: act, read the resulting observation, and branch until every plausible world enters the goal set.
4. **Stage 4: Shifting Links and Map Revision.** Real worlds rarely hand a solver a permanent graph up front. Links can rewire mid-run. When a live transition contradicts the solver's predicted map, a static solver stays stuck while an adaptive solver detects the contradiction, revises its internal transition map, and replans to the goal.
5. **Stage 5: General Intelligence and Skill Transfer.** Combining all four earlier stages produces a single bounded loop: maintain a compact map and reusable skill library, execute branching feedback policies, revise the map on surprise, and transfer inferred rules from solved instances onto strictly unseen goal sets verified behind an independent test gate.

## 3. Core Formal Definitions

Throughout Link Theory, notation is kept strictly non-colliding: $M$ denotes a move/action graph, $G$ denotes the goal region, $\mathrm{Act}$ denotes primitive actions, $\mathrm{Ag}$ denotes a solver/agent, and $F$ denotes a non-empty held-out problem family ($|F| \ge 1$).

### Directed Action Graph and Admissible Paths

A discrete transformation space is a directed action graph

$$M = (S, \mathrm{Act}, \mathrm{step}, \mathrm{cost})$$

with state carrier $S$, primitive action alphabet $\mathrm{Act}$, transition relation $\mathrm{step} : S \to \mathrm{Act} \to S \to \mathrm{Prop}$, and exact integer step cost $\mathrm{cost} : S \to \mathrm{Act} \to \mathbb{N}$.

- **Loops and cycles are native.** Nothing forbids self-loops $\mathrm{step}(s, a, s)$ or closed $n$-cycles $s_0 \to s_1 \to \dots \to s_n = s_0$.
- **Undirected graphs are a strict special case.** Any symmetric undirected graph embeds canonically into $M$ as bidirectional transitions of equal cost, while directionality remains required in general to model irreversible actions and asymmetric costs.
- **Admissible paths** $p : \mathrm{ActionPath}\ M\ u\ v$ compose associatively with strictly additive length and execution cost:

$$\mathrm{length}(p \cdot q) = \mathrm{length}(p) + \mathrm{length}(q), \qquad \mathrm{execCost}(p \cdot q) = \mathrm{execCost}(p) + \mathrm{execCost}(q).$$

### Three Distinct Distances

Link Theory separates three distances that are frequently conflated:

1. **Surface distance $d_S$**: structural difference between raw state encodings (two states can sit one bit apart on paper even when separated by a locked door).
2. **Transformational distance $d_T$**: minimum admissible execution cost from $s_0$ into $G$ ($\infty$ if unreachable).
3. **Discovery cost $d_C$**: computational steps and memory a solver spends searching for a valid path.

Strict existential separation $d_S < d_T < d_C$ is proved on an 11-state branching witness in `Link.ProblemSpace.three_distance_strict_separation`.

### Problem and Solution

- **Problem (`Problem S Act`)**: a triple $P = (M, s_0, G)$ pairing an action graph $M$, a current state $s_0 \in S$, and a decidable goal predicate $G : S \to \mathrm{Bool}$. A non-trivial problem gap holds iff $G(s_0) = \mathrm{false}$ (`HasGap P`).
- **Solution (`Solution P`)**: a pair $(t, p)$ with an admissible path $p : \mathrm{ActionPath}\ M\ s_0\ t$ and a proof $G(t) = \mathrm{true}$.
- **Interactive generalization (`InteractiveProblem S Act O`)**: under partial observation with non-empty plausible initial states $S_0 \subseteq S$, solutions generalize from open-loop action lists to finite contingent policy trees $\pi ::= \mathrm{stop} \mid \mathrm{branch}(a, \{ o \mapsto \pi_o \})$ that reach $G$ from every $s \in S_0$.

### Multi-Resource Budget, Snapshot Capability, and Metering Scope

- **Resource Budget (`ResourceBudget`)**: an exact integer triple $B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}}) \in \mathbb{N}^3$ bounding discovery steps, peak working memory, and solver program size (description length in bits).
- **Metered Solver (`BoundedSolver S Act`)**: a deterministic solver over `DetProblem S Act` with program description length $\mathrm{DL}(\mathrm{Ag}) \in \mathbb{N}$, candidate plan output $\mathrm{solve}(P)$, discovery step count $\mathrm{discoverySteps}(P)$, and peak memory $\mathrm{peakMemory}(P)$.
  - *Metering boundary note*: `BoundedSolver` is the abstract foundation interface over `DetProblem`. Each concrete separation theorem below derives `descriptionBits`, `discoverySteps`, and `peakMemory` directly from actual data structures (explicit lookup tables, `natBitWidth`, and live executing BFS, quotient-walk, and map-revision loops). Unbypassable syntactic fuel-metered VM execution, joint learning-plus-solving budgets, and practical adaptive realizability are formalized directly on top of this ontology in [`00-adaptive-realizability.md`](00-adaptive-realizability.md) (`Link.AdaptiveRealizability`) and enforced in Structure II (`Link.MinimalKernel` / `DiscreteCandidateIr`). Relational `Problem` and closed-loop `InteractiveProblem` are handled by Theorems 1, 6, 7, and 8 and by `Link.GameAndPolicy`.
- **Snapshot Intelligence Capability ($I_B$)**: for any non-empty finite held-out problem family $F$ ($|F| \ge 1$),

$$I_B(\mathrm{Ag}, F) = \frac{|\{ P \in F \mid \mathrm{SolvesWithinBudget}(\mathrm{Ag}, B, P) \}|}{|F|} \in \mathbb{Q} \cap [0, 1].$$

## 4. Nine Constructive Foundation Theorems

All nine theorems are proved in [`code/proof/Link/IntelligenceFoundation.lean`](../../code/proof/Link/IntelligenceFoundation.lean) and registered in `Statements.lean` and `Axioms.lean`:

1. **`Link.problem_solution_isomorphism_invariance` (Substrate-Independence of Problem and Solution).** Any bidirectional graph isomorphism $(\varphi, \psi)$ between two discrete carriers preserves `HasGap`, `Solvable`, path length, execution cost, mapped action lists, and round-trip target and action identity in both directions. Running solvers always operate in physical matter and consume energy, while the mathematical structure of a problem and its valid solutions is invariant across realizations. Resource-bounded capability $I_B$ is invariant up to the step, memory, and description-length cost of the encoding translation $(\varphi, \psi)$.
2. **`Link.lookup_table_dl_obstruction_vs_compact_solver` (Anti-Lookup-Table Obstruction).** Constructive pigeonhole counting over all bitstring programs of length $\le B_{\mathrm{dl}}$ (total count $2^{B_{\mathrm{dl}} + 1} - 1 < 2^N$ whenever $B_{\mathrm{dl}} < N$) proves that for every deterministic decoder there exists an $N$-bit table unrepresentable by every program within $B_{\mathrm{dl}}$. On the $2^k$-state modular-offset family ($k \ge 1$), an explicit $2^k$-entry lookup table solver (`offsetLookupTable`) solves $2^k / 2^k$ when unbounded yet scores $0 / 2^k$ under $B = (1, 1, 2^k - 1)$, while a uniform $1$-bit rule solver scores $2^k / 2^k$.
3. **`Link.blind_traversal_exponential_vs_compressed_linear` (Executing Blind BFS vs Quotient Compression).** On depth-$k$ binary branching spaces ($k \ge 5$) under $B = (k, k + 1, 8)$, executing FIFO breadth-first search (`bfsSearch`) expands exactly $2^k - 1 > k$ states when given sufficient fuel and fails budget $B$ for **every** fuel setting $\mathrm{fuel}' \in \mathbb{N}$ (returning `[]` on early cutoff or exceeding $B_{\mathrm{steps}} = k$ otherwise), whereas a uniform parameter-free quotient descent solver (`quotientWalk`, zero $k$ baked in, constant $4$-bit description) executes exactly $k$ steps and solves the problem, and the concrete `SpaceCompression` morphism $q(s) = \lfloor \log_2 s \rfloor$ constructively lifts the $k$-step abstract chain solution back onto the tree.
4. **`Link.coherence_ascent_without_problem_zero_intelligence` (Coherence Ascent Without Grounded Goals).** For any discrete `CoherenceSystem` $C$, if $x^{\ast}$ is a strict global coherence maximum ($\forall y \neq x^{\ast},\ \mathrm{coherence}(y) < \mathrm{coherence}(x^{\ast})$), then `monotoneAscent` forces $C.\mathrm{step}(x^{\ast}) = x^{\ast}$ and locks the trajectory outside any external goal $G$ with $G(x^{\ast}) = \mathrm{false}$ for all $t$. On a shift-invariant coupled 2-clock phase space ($\mathrm{Fin}\ 4 \times \mathrm{Fin}\ 4$, where $\mathrm{coherence}(a, a) = \mathrm{coherence}(b, b) = 1$ depends only on relative phase agreement), clocks synchronized on wrong time $(1, 1)$ remain locked forever and any coherence-following solver scores `capabilityCount = 0` for every horizon and every budget $B$, while external calibration solves the problem in $1$ step.
5. **`Link.dynamic_space_reconstruction_recovers_after_shift` (Stateful Map Revision Under World Shifts).** Across any $m \ge 2$ shifted transition regimes under honest budget $B = (m, m + 1, \lceil \log_2 m \rceil + 2)$, `reviseMapAndPlan` maintains an explicit `InternalTransitionMap` starting at regime $0$, detects prediction contradictions against live transitions, revises `believedRegime` until it matches every true regime $r \in \{0, \dots, m - 1\}$, and solves $m / m$ shifted regimes, while a static solver frozen to regime $0$ solves only $1 / m$.
6. **`Link.quotient_macro_lift_soundness_and_monotone_budget` (Computable Compression Lifting and Budget Monotonicity).** Every data-valued `SpaceCompression` morphism `(project, goalSound, liftStep)` constructively lifts abstract solutions into verified concrete solutions, and loosening $B_1 \le B_2$ in $\mathbb{N}^3$ monotonically preserves `capabilityCount`.
7. **`Link.interactive_feedback_policy_strictly_stronger_than_open_loop` (Reciprocal Closed-Loop Feedback).** Every open-loop path embeds cleanly inside `InteractiveProblem`, and on Two-Curtain no open-loop sequence of any length solves both hidden states while a depth-$2$ feedback `PolicyTree` solves both.
8. **`Link.directed_graph_subsumes_undirected_and_cycles` (Loops, Cycles, Undirected Embedding, and Traps).** Directed action graphs natively support self-loops of any length and genuine non-trivial $n$-cycles ($n \ge 2$, stepping through distinct states before returning), canonically embed all symmetric undirected graphs with length-preserving path reversal, and capture irreversible directed traps impossible in undirected graphs.
9. **`Link.experience_driven_skill_acquisition_generalizes` (State-Delta Rule Inference and Unseen Transfer).** Across every modulus $m \ge 3$ and non-zero hidden shift $\Delta$, given a single unlabeled transition $(0 \to \Delta)$ containing no action label, `inferModularDelta` computes $\Delta = (\text{outcome} - \text{start}) \bmod m$ in honest $\lceil \log_2 m \rceil + 1$ bits (proved strictly smaller than an $(m - 1)\lceil \log_2 m \rceil$-bit per-state lookup table for all $m \ge 4$) and lifts capability on the strictly disjoint unseen family $\{1, \dots, m - 1\}$ from $0 / (m - 1)$ to $(m - 1) / (m - 1)$.

## 5. Verification Commands

Run the Lean 4.35.0 build and axiom audit, TypeScript verifier, and discrete-purity checks:

```bash
lake --dir code/proof build
pnpm verify -- --suite=intelligence-foundation
pnpm check:layers
pnpm check:model-table
```
