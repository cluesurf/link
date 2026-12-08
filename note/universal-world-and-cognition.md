# Multimodal Perception Cognition and Multi-Agent Control in Link

This specification explains how perception, multimodal binding, world modeling, language pragmatics, bounded Theory of Mind, multi-agent coordination, and adaptive control emerge as strictly discrete, 100% deterministic specializations of **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)). It replaces ad-hoc emotion rule waterfalls and noise-fragile `Pow(S)` toys with exact kernel laws, grounded multi-agent game theory, and clear mathematical scope boundaries.

In keeping with Link's separation decision ([0001-separation-from-vibe.md](decision/0001-separation-from-vibe.md)), this document models the computational, structural, and functional architecture of perception and adaptive control. It makes zero claim regarding first-person subjective qualia.

## 1. Universal Discrete Sensorimotor Interface

Every sensory stream and internal telemetry signal enters Link through one uniform discrete event algebra:

```text
Event         = (channel: u32, coords: u32[], value: i32, tick: u64)
Observation_t = FiniteSet<Event>
Action_t      = a in M_i   (controllable discrete operator for player i)
```

- **Low-dimensional sensors and proprioception**: scalar, ternary, or joint-contact channels coupled directly to motor operators `a`.
- **Auditory and temporal streams**: `1D` temporal grids `coords = [mic_id, t]` with exact integer quantized amplitudes.
- **Visual and higher-dimensional spatial grids**: `2D`/`dD` discrete arrays `coords = [x, y, band]` (scaling to `64 × 64` and higher multi-object scenes without pre-segmented oracle coordinates).
- **Symbolic tokens and ASTs**: discrete symbol streams `coords = [pos]` with `value = token_id` or typed graph node handles.
- **Internal solver telemetry**: exact integer counters emitted by the agent itself (`steps_used`, `min_belief_rank`, `h_phi`, `residual_cost`, `delta_dl`, `frontier_imbalance`).

Crucially, Link never assumes stationary zero-drift worlds (`stay = id` is NOT assumed) and never assumes clean noiseless sensors. Exogenous environmental dynamics enter directly through transition discrepancy kernels `τ(s, a, s')` and action-conditioned additive cross-modal observation discrepancies `λ(s', a, o')` (specializing to state-only `λ(s', o')` when sensing is action-independent).

## 2. Factored Equivariant Perception and Contingent Active Sensing

Monolithic quotients `q : S → Z` explode combinatorially (`|Z_obj|^K > 10^{14}` on a 4-object `64 × 64` scene), unweighted `Pow(S)` collapses to `∅` on a single flipped bit, and open-loop action sequences yield `d* = ∞` on active-sensing tasks. Base v2 grounds perception on four coupled discrete primitives:

### 2.1 Factored Equivariant Product Quotients (`q_G = (q_1, ..., q_m)`)

An object is never an isolated pixel patch or a hardcoded coordinate tuple. Inside Base v2, spatial geometry and objects emerge from **factored equivariant quotients** over sparse causally coupled state slots:

- **Non-Abelian and Abelian Sensorimotor Group Discovery**: controllable body or viewpoint operators `a ∈ M` induce discrete group actions on `Event` streams. Discovering algebraic relations through Move 2 (`left ∘ right ∼ id` for translations, `rot^4 ∼ id` and `rot ∘ fwd ≠ fwd ∘ rot` for non-Abelian `SE(2)` / `SE(3)` rigid motions) identifies the exact discrete transformation group without hardcoding 2D Abelian coordinates.
- **Linear Multi-Object Scaling (`O(K · |Z_obj|)`)**: each independent or weakly coupled object occupies a factored slot `q_j` invariant under background shifts and viewpoint changes, updated on sparse deltas rather than a monolithic `|Z_obj|^K` product table.
- **Zero-Catalog Predicate Discovery (`P_DSL`)**: Move 1 synthesizes separating predicates strictly in ascending integer `DL(p)` over `P_DSL` (coordinate-relative spatial stencils, relational comparators `ch[i] == ch[j]`, integer patch aggregates, bounded temporal latches, and XOR/coupled witness-pair fallbacks) with zero `predicateCatalog` and zero hidden-state peeking.

### 2.2 Noise-Tolerant Spohn Ranked Beliefs and Cross-Modal Binding

Visual, auditory, tactile, and motor `Event` channels carry action-conditioned additive integer discrepancy costs `λ(s', a, o') = Σ_c λ_c(s', a, o'_c)`. Updating the agent's **Spohn/Tropical cost-ranked belief** `β ∈ [S_disc, Cost]` (a discrete ranking `β : S → ℕ ∪ {∞}` distinct from `1`-Lipschitz functors `[S, Cost]`) via min-plus Viterbi relaxation with guarded Lawvere monus normalization (`β'(s') = ∞` if `m := min_u β̃'(u) = ∞`, else `β̃'(s') ∸ m`) solves three problems simultaneously:

1. **Zero `∅`-Collapse Under Sensor Noise**: a single corrupted pixel or dropped auditory frame raises discrepancy by `+1` rather than wiping out the consistent set or triggering full-universe amnesia, while impossible noise-free observations (`m = ∞`) cleanly return `β' ≡ ∞` (`∅`).
2. **Cross-Modal Redundancy Under Occlusion**: when an object disappears visually behind an occluder, auditory or tactile channels continue constraining `β` through the exact same additive discrepancy kernel `λ` over the shared factored slot `q_j`.
3. **Anomaly-Triggered World-Model Revision**: whenever raw minimum surprise `min_u β̃'(u)` spikes unexpectedly under stationary actions (signaling exogenous physical change or a broken transition rule in `T̂`), the agent flags a transition anomaly and invokes immediate `k = 1` `P_DSL` refinement.

### 2.3 Contingent Active Sensing (`π ::= stop | branch(a, { o ↦ π_o })`)

When current `r`-plausible support `B_r(β) = { s | β(s) ≤ r }` spans states requiring different actions (such as Two-Curtain: hidden target behind left or right curtain), open-loop sequences fail (`d* = ∞`). Link plans **Contingent Policy Trees** `π` choosing information-gathering primitive actions `a ∈ A` (`peek`, camera pans, probing `do(a)` interventions) whose observation branches collapse `B_r(β'_o)` onto action-decisive subsets at minimum non-vacuous `r`-plausible minimax cost evaluated over **unnormalized** `r`-plausible posteriors `B_r(β̃'_o) ≠ ∅` (equivalently `min_u β̃'_o(u) ≤ r`): `c_r(stop, β) = 0` if `B_r(β) ≠ ∅ ∧ B_r(β) ⊆ G` (else `∞`), and `c_r(branch(a, {o ↦ π_o}), β) = max_{s ∈ B_r(β)} c(s, a) + max_{o : B_r(β̃'_o) ≠ ∅} c_{r_rem}(π_o, β'_o)` whenever `B_r(β) ≠ ∅`, `{o : B_r(β̃'_o) ≠ ∅} ≠ ∅`, and every `s ∈ B_r(β)` admits a `≤ r`-plausible finite continuation under `a` (else `∞`), with `r_rem = r ∸ min_u β̃'_o(u)` under a cumulative trajectory discrepancy budget `r` (or fixed `r` under a per-step anomaly cap).

### 2.4 Episodic Memory and Bounded Counterfactual Simulation

- **Episodic Memory**: immutable content-addressed traces `(β_t, a_t, o_{t+1}, E_t)` stored with exact provenance inside the artifact ledger.
- **Counterfactual Rollouts**: internal execution of abstract model `T̂` bounded strictly by Theorem 3.4's discrete Gronwall bound (and exact integer cross-multiplied `ℚ_≥0` contraction on finite scaled spaces), keeping verified observations strictly type-separated from simulated rollouts.

## 3. Language Pragmatics and Bounded Theory of Mind

**Implementation Scope Boundary (Verified Modules vs Planned Extensions).** The reference TypeScript implementation (`code/agent/multimodal-and-emotion.ts`, verified fail-closed in `test/verify/multimodal-and-emotion.ts`) currently ships three compact, strictly discrete verified multi-agent and signaling modules: **`DiscreteTwoPlayerGame`** (exact pure-minimax saddle-point vs saddle-free duality-gap separation), **`BoundedRankedToM`** (bounded Level-`0..2` Spohn ranked-belief opponent modeling on a 3-action cyclic duel `{strike, feint, guard}` with deterministic execution-slip tolerance), and **`DiscretePragmaticSignaler`** (static-world exact-integer Tropical/Spohn Lewis-RSA signaling resolving scalar `"some"` and contrastive `"blue"` implicatures while preserving stronger literal worlds at finite positive cancellable Spohn rank). Richer compositional relational language over factored `P_DSL` predicates, dynamic object-slot quantifiers, indexicals, and general Theory of Mind over arbitrary learned `(q_j, L_j, G_j)` agent models are **planned extensions** built on these same Base v2 primitives.

### 3.1 Grounded Relational Language and Discrete Pragmatics

Natural and formal communication cannot reduce to clone-only decision-tree dumps across identical agents. Between heterogeneous agents sharing partial environments:

- **Discrete Rational Signaling (Verified Static-World Baseline: `DiscretePragmaticSignaler`)**: an utterance `u` is a controllable discrete action chosen to shift a listener's Spohn ranked belief `β_listener` at low integer message cost `DL_L(u)` and ambiguity penalty `α · (|W_u| − 1)`. Pragmatic inference (resolving scalar and contrastive implicature via exact `costMonus` speaker regret) ranks the intended world at rank `0` while keeping stronger literal interpretations at finite cancellable positive Spohn rank.
- **Typed Relational Signatures (Planned Extension)**: extending static-world signaling to compositional symbols addressing factored `P_DSL` predicates, relational roles, quantifiers over active object slots, indexicals anchored to the speaker's local frame, verified parameterized combinators in `L`, and clarifying queries whenever `|B_0(β)| > 1` spans distinct optimal actions.

### 3.2 Bounded Level-`k` Theory of Mind

Modeling another agent `j` via unbounded nested powersets `Pow(S_agent)` violates Cantor's cardinality theorem (`|Pow(S_agent)| > |S_agent|`), collapses to `∅` on one unexpected move, and projects egocentrically if it assumes agent `j` runs Link's exact solver. Base v2 models other agents cleanly via **Bounded Level-`k` Ranked Cognitive Hierarchy**:

- **Verified Cyclic-Duel Baseline (`BoundedRankedToM`)**: maintains a finitely supported Spohn ranked belief `β_j : {L0, L1, L2} → ℕ ∪ {∞}` over bounded recursive reasoning levels in a 3-action cyclic duel (`(a + 1) mod 3` beats `a`), adding exact integer discrepancy `λ_j(h, a_j)` on mismatched opponent moves so single execution slips never collapse `β_j` to `∅` and best-response play outperforms egocentric `L0` assumptions.
- **General Multi-Domain ToM (Planned Extension)**: generalizing the hypothesis space `H_j` from fixed cyclic-duel levels to arbitrary finite candidate agent tuples `(q_j, L_j, G_j, level_j)` up to finite recursion depth `k_max` (explicitly accommodating non-Link heuristics, myopic policies, and differing goals `G_j`).

## 4. Two Kernel Control Laws Replacing Ad-Hoc Emotion Waterfalls

Hand-crafted multi-branch `if/else` emotion waterfalls fail under multi-hazard conflicts:
- A static `alarm` trigger freezes an agent permanently on a narrow cliff-edge bridge even when safe traversal exists.
- A static `distress` trigger aborts required consumable-key or temporary-dive trajectories whose net path reaches `G_viable`.
- Priority ordering between `alarm` and `distress` deadlocks in a burning room beside a pit.
- Fixed retry counters (`frustrationThreshold = 2`) force a deterministic planner to replay the exact same failing trajectory twice before splitting `q_G`.
- Fixed stagnation windows (`boredom`) prematurely abandon hard solvable tasks.

Base v2 replaces every ad-hoc emotion waterfall with **two exact, conflict-free kernel control laws** over computable belief-space bounds:

### Control Law 1: Viability-Kernel Admissibility Gate (`Win(G_viable)` and `Win_bel(G_viable)`)

Equip the action-game category with the viability-collapsed Lexicographic-Pareto cost monoid `Q_viable := (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (collapsing all `viability = ∞` outcomes to a single absorbing top `⊤` so addition remains order-monotone, and lifting to minimal Pareto antichains `𝒫_↑(Q_viable)` under union and Minkowski sum for multi-objective shortest-path enrichment). Hard viability loss sits strictly above all `m` finite task costs. State-space and belief-space viability kernels are two cleanly separated greatest fixed points:

1. **State-Space Viability Kernel `Win(G_viable) ⊆ S`** (fully observed or bounded transition-fault setting, requiring at least one `≤ r`-plausible successor so dead-end actions cannot satisfy the universal quantifier vacuously):

$$s \in \mathrm{Win}(G_{\mathrm{viable}}) \iff G_{\mathrm{viable}}(s) = 1 \land \exists a \in \mathrm{dom}(s),\; \bigl(\exists s' \in S,\; \tau(s, a, s') \le r\bigr) \land \bigl(\forall s' \in S \text{ with } \tau(s, a, s') \le r,\; s' \in \mathrm{Win}(G_{\mathrm{viable}})\bigr)$$

2. **Belief-Space Viability Kernel `Win_bel(G_viable) ⊆ [S_disc, Cost]`** (partially observed and noisy sensing setting, quantifying over unnormalized `r`-plausible posteriors `min_u β̃'_o(u) ≤ r` and guarded normalized posteriors `β'_o` with explicit non-emptiness guards `B_r(β) ≠ ∅` and `∃ o ∈ O, min_u β̃'_o(u) ≤ r`):

$$\beta \in \mathrm{Win}_{\mathrm{bel}, r}(G_{\mathrm{viable}}) \iff B_r(\beta) \ne \emptyset \land B_r(\beta) \subseteq G_{\mathrm{viable}} \land \exists a \in \bigcap_{s \in B_r(\beta)} \mathrm{dom}(s),\; \Bigl(\exists o \in O,\; \min_{u \in S} \tilde{\beta}'_o(u) \le r\Bigr) \land \Bigl(\forall o \in O \text{ with } \min_{u \in S} \tilde{\beta}'_o(u) \le r,\; \beta'_o \in \mathrm{Win}_{\mathrm{bel}, r_{\mathrm{next}}}(G_{\mathrm{viable}})\Bigr)$$

Setting `r_next = r` enforces a stationary **per-step anomaly cap** `r` across infinite horizons, whereas setting `r_next = r ∸ min_{u ∈ S} β̃'_o(u)` tracks a **cumulative trajectory discrepancy budget** `r` across remaining budget levels `r_rem ∈ {0, ..., r}`. The explicit guards `B_r(β) ≠ ∅` and `∃ o ∈ O, min_u β̃'_o(u) ≤ r` prevent vacuous satisfaction on empty beliefs or dead-end actions.

An action `a` is admissible if and only if it keeps the state inside `Win(G_viable)` (or keeps every `r`-plausible posterior belief inside `Win_bel(G_viable)`, minimizing lexicographic viability loss in `Q_viable` when every branch incurs unavoidable degradation). Every multi-hazard conflict resolves cleanly without priority hacks:
- **Narrow cliff-edge bridge**: stepping along the safe corridor stays strictly inside `Win(G_viable)` (`viability = 0`), so the agent crosses without panic freeze.
- **Required consumable key or temporary dive**: consuming a key or taking recoverable step cost maintains `s' ∈ Win(G_viable)` while shortening task distance `d*(s', G)`, so the agent commits without false distress abort.
- **Burning room beside a pit**: staying in the fire leaves `Win(G_viable)` at finite horizon `k_burn`, jumping into the pit leaves `Win(G_viable)` immediately (`⊤`), and exiting through the safe door stays inside `Win(G_viable)`, resolving the choice uniquely by lexicographic dominance.

### Control Law 2: Budget-Normalized Marginal Return and Immediate `k = 1` Split

Allocate remaining integer budget `B = (B_steps, B_mem, B_dl)` across active sensing, contingent search, `P_DSL` refinement, and combinator consolidation strictly by estimated discrete marginal capability return per unit resource `ΔI_B / ΔB`:

- **Immediate `k = 1` CEGAR Split**: on the very first concrete verification failure (`k = 1`, zero redundant replays), invoke Move 1 `Split` over `P_DSL` to separate the contradicting concrete trace before re-planning.
- **Rational Resource Reallocation**: shift budget from training onto co-evolving distinguishing challenges `G(θ)` strictly when marginal return `ΔI_B / ΔB` on current tasks falls below the expected return of distinguishing challenges, never starving hard unsolved problems that still yield informative contradictions.

### Diagnostic Projection of Classical Affective and Social Concepts

Classical affective and social terms correspond to readable telemetry projections of Control Laws 1 and 2 plus game-theoretic rationality, never separate hand-coded `if/else` branches:

| Telemetry Label | Exact Base v2 Mechanism | Hazard Resolved |
| --- | --- | --- |
| **Viability Protection (Alarm / Avoidance)** | Control Law 1: `Win(G_viable)` / `Win_bel(G_viable)` admissibility filter in `Q_viable = (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` | Eliminates cliff-edge freeze and burning-room deadlocks |
| **Repair and Loss Re-Indexing (Distress / Grief)** | Control Law 1 + `T̂` anomaly revision when `min_u β̃'(u)` spikes or anchor becomes `∞` | Preserves recoverable stepping-stone costs while invalidating dead macro paths |
| **Exploration and Consolidation (Curiosity / Satisfaction / Boredom)** | Control Law 2: `ΔI_B / ΔB` allocation + 2-competitive Ski-Rental consolidation + `G(θ)` co-evolution | Blocks noise fixation, wireheading, and premature abandonment of hard tasks |
| **Model Diagnosis (Frustration)** | Control Law 2: immediate `k = 1` CEGAR `Split` on first verified contradiction | Eliminates deterministic double-replay loops |
| **Calibrated Trust** | Skeptical prior at `0` interactions (never blindly trusts strangers when `trustTotal = 0`) + **stake-weighted defection ledger** weighting verification cost by downside viability stake | Blocks round-1 Prisoner's Dilemma exploitation and long-con trust farming (10 low-stakes cooperations cannot buy 9 catastrophic betrayals) |
| **Individually Rational Cooperation** | Joint multi-agent contingent plan `π_coop` must satisfy Individual Rationality (weakly `c_i(π_coop) ≤ c_i(π_solo)` with at least one strict gain, and **strictly** `c_i(π_coop) < c_i(π_solo)` for every participating agent `i` in `evaluateCooperation`, never merely lower sum `c_1 + c_2`) and stay protected against defection | Blocks asymmetric exploitation where `c_solo = (5, 5)` and `c_coop = (8, 1)` lowers the sum `9 < 10` while harming agent 1 |

## 5. Multi-Agent Games and the Adversarial Determinism Boundary

Multi-agent interaction lives natively inside Structure I (`|I| ≥ 2`) via alternating or simultaneous minimax contingent strategy trees `π_i` over observation histories. Because Link enforces 100% determinism (zero random numbers, zero PRNGs), Theorem 4.6 ([04-recursive-closure-and-incompleteness.md](math/04-recursive-closure-and-incompleteness.md)) draws a permanent, exact boundary:

- **Zero-Loss Domains for Strict Determinism**: single-agent decision, planning, synthesis, and proof problems (`|I| = 1`), finite perfect-information extensive-form games (Zermelo/Kuhn pure subgame-perfect equilibria), and finite two-player zero-sum matrix games possessing a pure saddle point (plus cooperative common-payoff games with deterministic tie-breaking).
- **Adversarial Determinism Minimax and Mixed-Commitment Obstructions**: in simultaneous-move indivisible zero-sum games lacking pure saddle points (such as Matching Pennies: exact regret `R_T^{det} = T` under zero-sum `{-1, +1}` payoffs with equilibrium value `0`, matching `Link.GameAndPolicy`, or equivalently `T / 2` under `{0, 1}` win-rate rescaling with equilibrium value `1 / 2`, versus randomized `O(√T)` external regret), a simulating adversary predicts every deterministic pure move. Strict pure-vs-mixed gaps also arise in Stackelberg commitment games (Conitzer and Sandholm 2006, where mixed commitment attains `3.5 − ε > 3` on a `2 × 2` game), anonymous uncoordinated team games, and non-concave multi-battlefield Colonel Blotto contests. Attaining mixed minimax or mixed Stackelberg values strictly requires injecting **exogenous discrete entropy** outside the deterministic base at the action-execution boundary.

## 6. Architectural Tradeoffs Relative to Biological Cognition

Comparing Link's strictly discrete formal model against biological human cognition reveals distinct strengths and open limitations on both sides rather than blanket superiority:

- **Proved Structural Advantages of Discrete Base v2**:
  1. *Asymmetric Geometry*: exact Lawvere-Yoneda potentials, modular cyclic coordinates, and certified `∞` unreachability avoid systematic human errors on directed cycles and irreversible traps.
  2. *Deterministic Auditability and Isolation*: exact integer fuel budgets `B = (B_steps, B_mem, B_dl)`, write-isolated and readout-isolated `ProtectedKernel` gates, and surgical `do`-ablations eliminate motivated reasoning and Goodhart drift by construction.
  3. *Lossless Inspection and Horizontal Transfer*: factored `P_DSL` quotients, certified E-Graph equivalences, and parameterized combinators serialize bit-exact and transfer directly across agent lineages without slow lossy verbal re-explanation.
  4. *Modality Generality*: the uniform `Event` algebra applies identically across arbitrary spatial dimensions, spectral bands, and discrete timescales.
- **Open Challenges Where Biological and Continuous Systems Still Lead**:
  1. *High-Dimensional Embodied Generalization*: human sensory cortices generalize zero-shot across continuous lighting, non-rigid physics, and open-world tactile ambiguity far beyond current discrete `P_DSL` grammars.
  2. *Open-Ended Goal and Value Formation*: biological agents operate continuously in unformalized physical environments lacking clean external verifiers `E^*`.
  3. *Adversarial Unpredictability*: biological neural noise and stochastic mixed strategies naturally break deterministic exploitability in simultaneous zero-sum games without an external entropy boundary.

## 7. Strict Scope Boundary

This document specifies how perception, multimodal world modeling, pragmatics, bounded Theory of Mind, multi-agent strategy, and adaptive control operate inside Link's discrete deterministic calculus. It makes zero claim that executing these loops constitutes or generates first-person subjective experience, preserving the strict boundary separating general intelligence (`@cluesurf/link`) from experiential reality.
