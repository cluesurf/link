<br/>
<br/>

<p align='center'>
  <a href='https://clue.surf/link'><img src='https://github.com/cluesurf/link/blob/make/view/link-emblem-net.png?raw=true' alt='Link Theory emblem: a geometric net with blue start nodes, emerald goal nodes, and highlighted paths between them' height='220'/></a>
</p>

<h3 align='center'>Link Theory</h3>
<p align='center'>
  A general formal model of intelligence
</p>
<p align='center'>
  <b>A strictly discrete, 100% deterministic model of intelligence as solving problems under strict step, memory, and program-size limits.</b>
</p>
<p align='center'>
  <a href='#the-idea-in-plain-terms'>How It Works</a> ·
  <a href='#five-stage-mental-ladder'>Mental Ladder</a> ·
  <a href='#the-formal-model'>Formal Model</a> ·
  <a href='#foundation-theorems'>Theorems</a> ·
  <a href='#minimal-base-architecture'>Architecture</a> ·
  <a href='#integrating-any-ai-system'>Integrate</a> ·
  <a href='#scope-and-hard-walls'>Hard Walls</a> ·
  <a href='#verification-and-reproduction'>Verify</a>
</p>

<br/>

<p align='center'>
  <img src='https://github.com/cluesurf/link/blob/make/view/link-architecture.png?raw=true' alt='Link Theory architecture: Problem as gap between Start and Goal, Solution as valid path, Intelligence as compressed traversal under strict step, memory, and program-size limits, measured through a sealed test gate on three separate axes' width='100%'/>
</p>

## The Idea in Plain Terms

Think of the simplest possible example of a problem. You are standing
here, and you want to be over there. The problem is simply the fact that
you are not yet in the final position. Many routes can get you from here
to there, and some routes cost far less effort than others.

Link Theory turns that plain picture into a formal mathematical system
without assuming human language, neural networks, biological tissue, or
conscious feeling.

A **problem** is a gap between your current state $s_0$ and a desired
goal region $G$ inside a directed map of allowed moves. When you are
already inside $G$, the gap is zero and there is no problem left to
solve. A **solution** is a valid sequence of allowed moves that carries
you from $s_0$ into $G$ (or, when you cannot see the exact state, a
branching if-then plan that acts, checks what came back, and chooses the
next move accordingly).

Bare graph traversal is not intelligence. Blind search traverses graphs
too, and an exponentially large lookup table can answer memorized
queries in one step. What separates intelligence from brute force and
memorization is solving problems under tight, simultaneous integer
resource limits
$B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}})$ on
discovery steps, peak working memory, and program size (description
length $B_{\mathrm{dl}}$). A lookup table blows past the program-size
limit $B_{\mathrm{dl}}$. Blind search blows past the step and memory
limits $B_{\mathrm{steps}}$ and $B_{\mathrm{mem}}$.

It also helps to separate **snapshot intelligence** from **adaptive
general intelligence**:

- **Snapshot intelligence** ($I_B$) measures what a solver can actually
  solve _right now_, at a fixed point in time, from where it stands
  today across a family of problems under budget $B$.
- **Adaptive general intelligence** is a stronger dynamic capability:
  revising its own compressed map when the world shifts and extracting
  reusable rules from experience so its snapshot capability climbs on
  new problems it has never seen before.

Real environments rarely hand a solver a clean, permanent graph up
front. Link Theory models how a bounded solver builds, compresses, and
updates its own effective map as the world changes: grouping equivalent
states together (`Merge`), splitting hidden differences on the first
surprise (`Split`), saving recurring move chains as reusable shortcuts
(`Compose`), and replacing costly paths with proven cheaper ones
(`Equate`).

Finally, Link Theory keeps three things strictly separate:
**problem-solving capability** ($I_B$), **internal stability or
coherence** (a system can settle into a neat, self-consistent state
without solving any outside problem), and **conscious feeling**. Every
base proof and verifier uses zero randomness, zero floating-point
rounding, and zero wall-clock timers so every score is exact and
reproducible on any machine.

It is also important to separate **formalizing a concept** from
**proving correspondence with an informal word**. Like Shannon's
formalization of information in bits (independent of semantic meaning)
or Turing's formalization of computation (whose match to informal
effective procedures remains the Church-Turing thesis rather than a
theorem), Link Theory defines a precise, non-circular mathematical
object: graded resource-bounded problem-solving capability
$I_B \in \mathbb{Q} \cap [0, 1]$. Inside this formalization, every
theorem proves exact necessary-and-sufficient conditions and hard
limits. Whether that mathematical object exhausts every informal
association a person attaches to the English word "intelligence" is a
separate modeling question, not something a formal proof can settle by
definition.

## Five-Stage Mental Ladder

You can build the complete mental picture of Link Theory in five clean
stages, starting from a simple network of nodes and links and climbing
up to a self-updating general solver.

<p align='center'>
  <img src='https://github.com/cluesurf/link/blob/make/view/link-mental-ladder.png?raw=true' alt='Five-stage mental ladder of Link Theory climbing from highlighted nodes and links to budgets and compression, partial visibility branching trees, shifting worlds and map revision, and general skill transfer' width='100%'/>
</p>

1. **States and Links Traversal.** Start with a simple directed network
   of nodes connected by arrows. One highlighted region marks the
   current set (where you are), and another highlighted region marks the
   goal set (where you want to be). The problem is that your current
   node lies outside the goal set. A solution is any valid path of links
   carrying you into the goal set. Links can form loops, cycles, two-way
   corridors, or one-way traps.
2. **Budgets and Compression.** Now shrink the solver into a tight box
   limiting discovery steps, working memory, and program size. Giant
   cheat sheets exceed the size box, and blind trial-and-error exceeds
   the step and memory box. To fit inside the box, intelligence
   compresses the sprawling raw web into a small map of equivalent state
   groups and reusable shortcuts.
3. **Fog and Branching Plans.** Next, cover the start of the network in
   fog so two distinct hidden worlds look identical. A single blind
   straight path now fails in half the worlds. The solution naturally
   expands from a straight line into a branching if-then feedback tree:
   take a probe move, read the signal, and branch to reach the goal in
   every world.
4. **Shifting Links and Map Revision.** Now let the world rewire its
   links without warning. A static solver repeats its old route into a
   dead end. An adaptive solver notices the very first mismatch between
   its predicted map and reality, discards the stale link, updates its
   internal map, and reroutes cleanly to the goal.
5. **General Intelligence and Skill Transfer.** Finally, close the loop
   across whole families of new tasks. One bounded solver streams live
   signals, maintains a compressed map and library of reusable skills,
   branches on feedback, revises its map on surprise, and transfers
   rules inferred from solved problems onto strictly unseen goal sets
   checked behind a sealed test gate.

## The Formal Model

The top-level ontology is proved constructively in
[`code/proof/Link/IntelligenceFoundation.lean`](code/proof/Link/IntelligenceFoundation.lean),
mirrored in pure-discrete TypeScript in
[`code/base/intelligence-foundation.ts`](code/base/intelligence-foundation.ts),
and specified in
[`note/math/00-problem-solution-intelligence.md`](note/math/00-problem-solution-intelligence.md).

### 1. Directed Action Graph and Three Distances

A discrete transformation space is a directed action graph
$M = (S, \mathrm{Act}, \mathrm{step}, \mathrm{cost})$ with discrete
states $S$, primitive actions $\mathrm{Act}$, allowed transitions
$\mathrm{step} : S \to \mathrm{Act} \to S \to \mathrm{Prop}$, and
whole-number step costs
$\mathrm{cost} : S \to \mathrm{Act} \to \mathbb{N}$. Loops and cycles
are completely unrestricted (self-loops and cyclic state spaces such as
$C_n$ are native), and undirected graphs sit inside this definition as
the symmetric two-way special case. Directionality is needed in general
because real moves can be irreversible or asymmetric in cost (locking a
door, consuming fuel, breaking a seal). Path costs add cleanly:
$\mathrm{execCost}(p \cdot q) = \mathrm{execCost}(p) + \mathrm{execCost}(q)$.

Link Theory separates three distances that are often mixed up. Imagine
standing one foot from a locked door when the key sits fifty steps away
in a maze:

1. **Surface distance $d_S$**: how close two states look on paper ($1$
   foot apart).
2. **Transformational distance $d_T$**: shortest valid move cost to
   reach the goal ($50$ steps to fetch the key and unlock the door).
3. **Discovery cost $d_C$**: how many search steps a solver burns trying
   to _find_ that plan (thousands of blind checks without a map).

These three distances can strictly separate ($d_S < d_T < d_C$ is
witnessed on a concrete 11-state branching chain in
`Link.ProblemSpace`).

### 2. Problem and Solution

- **Problem**: a triple $P = (M, s_0, G)$ pairing a move graph $M$, a
  current state $s_0 \in S$, and a desired goal predicate
  $G : S \to \mathrm{Bool}$. A non-trivial gap exists iff
  $G(s_0) = \mathrm{false}$.
- **Solution**: a valid finite path $p$ from $s_0$ to a state $t$ with
  $G(t) = \mathrm{true}$. When the solver cannot see the exact state, it
  tracks each plausible hidden state with a whole-number surprise rank
  ($0$ for most plausible, higher for less likely, $\infty$ for ruled
  out) and outputs a branching if-then plan (`PolicyTree`) that picks
  the next action from each returned observation.

### 3. Resource Budget and Snapshot Capability

- **Resource Budget**: an exact integer triple
  $B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}}) \in \mathbb{N}^3$
  capping discovery steps, working memory, and program size in bits.
- **Snapshot Intelligence Capability ($I_B$)**: across any non-empty
  finite held-out problem family $F$ ($|F| \ge 1$), the exact fraction
  (from $0$ to $1$) of problems that solver $\mathrm{Ag}$
  deterministically solves within budget $B$:

$$I_B(\mathrm{Ag}, F) = \frac{|\{ P \in F \mid \mathrm{Ag}\text{ outputs a valid path to }G\text{ within }B \}|}{|F|} \in \mathbb{Q} \cap [0, 1]$$

## Foundation Theorems

Nine theorems in
[`code/proof/Link/IntelligenceFoundation.lean`](code/proof/Link/IntelligenceFoundation.lean)
are machine-checked end-to-end in Lean `4.35.0` with zero unproven gaps
(`sorry = 0`), zero `Classical.choice`, and zero custom axioms,
establishing core invariances and parameterized separation witnesses
against degenerate baselines:

| Theorem                                                        | What It Proves                                                                                                                                                                                                                                                                                                                                                                                                                |
| -------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `problem_solution_isomorphism_invariance`                      | **Substrate-Independence of Problem and Solution.** Any graph isomorphism between two physical or symbolic representations preserves problem gap, solvability, path length, exact cost, and round-trip action transport in both directions.                                                                                                                                                                                   |
| `lookup_table_dl_obstruction_vs_compact_solver`                | **Anti-Lookup-Table Barrier.** Pigeonhole counting over all programs of length $\le B_{\mathrm{dl}} < N$ proves no bounded program can represent every $N$-bit table. On a $2^k$-state modular family under $B_{\mathrm{dl}} = 2^k - 1$, an explicit $2^k$-entry lookup table scores $0 / 2^k$ while a uniform $1$-bit rule scores $2^k / 2^k$.                                                                               |
| `blind_traversal_exponential_vs_compressed_linear`             | **Beating Combinatorial Explosion.** On depth-$k$ binary trees ($k \ge 5$) under budget $B = (k, k + 1, 8)$, executing blind breadth-first search expands $2^k - 1$ states and fails, while a uniform parameter-free rule on the grouped-state (quotient) chain solves it in $k$ steps with a constant $4$-bit program and maps the chain solution back onto the full tree.                                                           |
| `coherence_ascent_without_problem_zero_intelligence`           | **Internal Coherence Alone Is Not Intelligence.** Ascending internal coherence to a strict global maximum locks a dynamical system at a fixed point. On a shift-invariant coupled 2-clock system, clocks locked on the wrong time achieve maximum internal agreement yet score $0 / 1$ on the external calibration problem for every horizon and budget.                                                                      |
| `dynamic_space_reconstruction_recovers_after_shift`            | **Adapting to Shifting Worlds.** Across any $m \ge 2$ shifted transition regimes, a solver holding an explicit internal map detects contradictions on live transitions, revises its map to match every shifted regime, and solves $m / m$ regimes, while a frozen static solver solves only $1 / m$.                                                                                                                          |
| `quotient_macro_lift_soundness_and_monotone_budget`            | **Sound Shortcuts and Budget Monotonicity.** Every valid shortcut map (`SpaceCompression`) constructively turns a solution in the simplified map back into a working real-world solution, and loosening budgets $B_1 \le B_2$ never lowers capability.                                                                                                                                                                        |
| `interactive_feedback_policy_strictly_stronger_than_open_loop` | **Closed-Loop Feedback Beats Blind Plans.** Pre-planned blind move sequences embed strictly inside interactive problems, and on hidden-state tasks no blind sequence of any length solves every branch whereas a depth-$2$ branching feedback tree solves all of them.                                                                                                                                                        |
| `directed_graph_subsumes_undirected_and_cycles`                | **Loops, Cycles, Undirected Maps, and Traps.** Directed graphs natively support self-loops and genuine multi-step $n$-cycles ($n \ge 2$), embed all two-way undirected graphs with reversible paths, and capture one-way traps impossible in undirected graphs.                                                                                                                                                               |
| `experience_driven_skill_acquisition_generalizes`              | **Skill Transfer to Unseen Problems.** For every $m \ge 3$, inferring a modular shift law $\Delta = (\text{outcome} - \text{start}) \bmod m$ from a single unlabeled transition $(0 \to \Delta)$ in $\lceil \log_2 m \rceil + 1$ bits (strictly smaller than a per-state lookup table for $m \ge 4$) lifts capability on the strictly disjoint unseen family $\{1, \dots, m - 1\}$ from $0 / (m - 1)$ to $(m - 1) / (m - 1)$. |

### Adaptive Realizability Theorems

Six additional theorems in
[`code/proof/Link/AdaptiveRealizability.lean`](code/proof/Link/AdaptiveRealizability.lean)
(specified in
[`note/math/00-adaptive-realizability.md`](note/math/00-adaptive-realizability.md)
and paired with the runnable `AdaptiveGeneralAgent` engine in
[`code/base/adaptive-intelligence.ts`](code/base/adaptive-intelligence.ts)
and decoupled concept-world simulator in
[`code/base/concept-universe.ts`](code/base/concept-universe.ts))
close six practical loopholes between a static score on paper and a
working adaptive solver:

| Theorem                                                                 | What It Proves                                                                                                                                                                                                                                                                                                                                                                                          |
| ----------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `machine_metered_solver_soundness_and_dl_separation`                    | **Unbypassable Metered Runner.** Closes self-reported resource cheating by writing solvers as real instructions (`SolverProgram`) with exact key-plus-action bit size and running them inside a sealed step-counting ("fuel") machine that halts when fuel runs out. On an $m$-state shift ring ($m \ge 4$), a compact rule ($2 + \lceil \log_2 m \rceil$ bits) solves all $m - 1$ unseen tasks while a valid memorized lookup table ($2 + 2(m - 1)\lceil \log_2 m \rceil$ bits) passes when unbounded yet scores $0 / (m - 1)$ under the tight size cap. |
| `adaptive_learning_capability_strictly_beats_static_under_joint_budget` | **Honest Shared Budget for Learning and Solving.** Prevents hiding unlimited free training before the test by charging every learning update and every test step against one shared ceiling $\mathrm{learnSteps} + \lvert F \rvert \cdot B_{\mathrm{steps}} \le B_{\mathrm{total}}$. Starving the cap by one step ($B_{\mathrm{total}} = m - 1$) rejects cleanly, and inside $B_{\mathrm{total}} = m$ a VM-compiled adaptive solver spending $1$ learning step beats a frozen static solver ($m - 1$ solved vs. $0$). |
| `online_alias_split_vs_shift_reset_finite_mistake_bound`                | **Blurry Sensors vs. Changing Rules.** Given an explicit observation map, separates two look-alike hidden states behaving differently (*aliasing*, fixed by splitting the state without wiping the map) from the exact same state obeying a new rule (*a world shift*, fixed by resetting that rule). Never falsely resets on a steady world ($0$ resets, at most $n \cdot a$ mistakes), and across any stream with $n$ states, $a$ actions, and $R$ real rule switches makes at most $R$ resets and $(R + 1) \cdot n \cdot a$ total prediction mistakes. |
| `hierarchical_subgoal_decomposition_exponential_horizon_escape`         | **Stepping-Stone Subgoals Beat Long Horizons.** Flat search explodes exponentially as goals get farther away. Chaining $k$ safe milestones where later stages do not undo earlier progress constructs a verified end-to-end solution, and an executing stage-by-stage breadth-first solver solves a depth-$k \cdot d$ binary tree in $k \cdot (2^d - 1)$ expansions while flat search fails that step cap for every fuel setting ($k \cdot (2^d - 1) < 2^{k \cdot d} - 1$ for all $k, d \ge 2$). |
| `bounded_skill_eviction_prevents_lifelong_capacity_lockup`              | **Bounded Skill Memory Without Thrashing.** Using an oracle-free scanner that tests stored skills directly against the problem inside a fixed cap $B_{\mathrm{dl}} = C \cdot \lceil \log_2 m \rceil + 1$ holding $C$ skills, a never-forgetting library fills up and locks at $0 / (m - 1)$ on new tasks. Replacing the least-recently-used (LRU) skill recovers $(m - 1) / (m - 1)$ under the exact same cap, while requiring repeated consecutive confirmations (*dwell hysteresis*) blocks one-off flukes (`streak = 1`) and admits sustained shifts (`streak = dwell`). |
| `anytime_monotone_planner_and_safe_exploration_viability`               | **Ready-Anytime Backup Plans and Trap Avoidance.** Keeps a valid fallback plan ready if search stops at any step and guarantees every future step $t' \ge t$ retains a valid plan with equal-or-lower cost ($\mathrm{cost}(t') \le \mathrm{cost}(t)$). Proves a general safety theorem keeping any viability-filtered explorer strictly inside survivable states across every horizon, avoiding inescapable dead-end traps permanently. |

### Autonomous Concept Intelligence

Five additional constructive theorems across
[`Link.AutonomousSubgoalDiscovery`](code/proof/Link/AutonomousSubgoalDiscovery.lean),
[`Link.PureObservationSplitting`](code/proof/Link/PureObservationSplitting.lean),
and [`Link.ParametricConceptWorld`](code/proof/Link/ParametricConceptWorld.lean)
(full specification in
[`note/math/00-autonomous-concept-intelligence.md`](note/math/00-autonomous-concept-intelligence.md))
remove manual milestone predicates, remove hidden state-identity oracles,
and enable zero-exploration schema transfer across unseen discrete
concept worlds:

| Theorem                                                          | What It Proves                                                                                                                                                                                                                                                                                                                                                                                             |
| ---------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `autonomous_causal_subgoal_discovery_soundness`                  | **Zero Hand-Supplied Milestones.** Extracts acyclic prerequisite unlock chains directly from observed factored slot transitions, lifts them into verified `SubgoalChain` solutions, and solves depth-$k \cdot d$ milestone trees in $k \cdot (2^d - 1) < 2^{k \cdot d} - 1$ online hierarchical BFS expansions while flat search fails that budget for every fuel setting.                                   |
| `dependency_cycle_obstruction_for_monotone_unlock`               | **Honest Cyclic-Lock Rejection.** Proves a 2-slot mutual-prerequisite lock starting from `(false, false)` is strictly unsolvable across every finite action sequence, and proves `hasUnlockCycle` returns `true` on every closed cycle while returning `false` on every valid linear unlock chain.                                                                                                          |
| `active_probe_disambiguates_aliased_states_without_state_oracle` | **Zero State-Identity Oracle.** Whenever two look-alike states share a coarse observation yet diverge on a finite action probe, refining by observable probe signatures separates them without ever reading hidden state identity, strictly raises equivalence-class count, and terminates in at most $n - 1$ splits on any $n$-state system.                                                                  |
| `bisimilar_states_inseparable_by_any_probe`                      | **Exact Pure-Observation Boundary.** Proves the sharp converse: two states that look the same now and stay indistinguishable after every move (an *observational bisimulation* $R$) remain $R$-related after every finite action probe and produce identical observable responses and probe signatures under every probe library (with a concrete distinct-twin witness). |
| `schema_isomorphic_concept_world_transfer`                       | **Zero-Exploration Cross-World Transfer.** Proves any bidirectional slot-and-operator isomorphism transports verified solutions with exact length and cost preservation, solves genuinely renamed $k$-stage twin worlds with declarative `discoverySteps = 0` while every valid plan needs at least $k$ steps ($0 < k$), and fails closed when the isomorphism is broken.                                     |

### Open Frontiers and Self-Specializing Universal Solver

Eight further constructive theorems across
[`Link.NoisySensorRecovery`](code/proof/Link/NoisySensorRecovery.lean),
[`Link.ResetFreeHomingProbe`](code/proof/Link/ResetFreeHomingProbe.lean),
[`Link.RawStreamFactDiscovery`](code/proof/Link/RawStreamFactDiscovery.lean),
[`Link.AutonomousIsomorphismDiscovery`](code/proof/Link/AutonomousIsomorphismDiscovery.lean),
[`Link.UniversalProblemSolver`](code/proof/Link/UniversalProblemSolver.lean),
[`Link.RecursiveSelfSpecialization`](code/proof/Link/RecursiveSelfSpecialization.lean),
[`Link.BranchingParameterizedSkills`](code/proof/Link/BranchingParameterizedSkills.lean),
and
[`Link.UntrustedProposerFirewall`](code/proof/Link/UntrustedProposerFirewall.lean)
(full specifications in
[`note/math/00-open-frontiers-closure.md`](note/math/00-open-frontiers-closure.md),
[`note/math/00-recursive-self-specialization.md`](note/math/00-recursive-self-specialization.md),
and
[`note/math/00-untrusted-proposer-and-branching-skills.md`](note/math/00-untrusted-proposer-and-branching-skills.md))
close four real-world frontiers and complete the bridge to external
model proposers. The first six theorems unify every frontier as the exact
same directed-graph problem (`DetProblem`) solved by **a single
domain-agnostic universal solver** across six scales (five domain scales
plus the sixth meta scale):

1. **Object scale:** move from a start world state to a goal state.
2. **Sensor scale:** flip corrupted sensor bits one at a time until the readout lands on the unique valid codeword.
3. **Belief scale:** take safe irreversible probes that shrink a set of candidate hidden states until every observation trace identifies one live landing state.
4. **Abstraction scale:** start from an empty channel mask and add raw integer channels until transition and goal contradictions disappear.
5. **Analogy scale:** start from an empty correspondence and extend state-action pairs until a complete structural bijection passes verification.
6. **Meta scale (recursive self-specialization):** synthesize and compose compact solver programs from a growing skill library under two-part compression accounting, certify capability and program size, cache verified winners for `0`-expansion fast-path dispatch, and evict them automatically if a live world shift invalidates their plan.

Lean proves this six-scale unification for unit-cost breadth-first search
(`universalBfsSearch`), while the TypeScript runtime generalizes it to
exact integer-cost Dijkstra (`solveUniversalProblem`) minimizing both
plan cost and specialist program size. The final two theorems extend this
base so real workflows can branch on observations, reuse parameterized
templates across whole target families, and mount any external model
(such as a large language model) strictly as an untrusted candidate
proposer behind a deterministic safety, budget, and persistence firewall.

| Theorem                                                    | What It Proves                                                                                                                                                                                                                                                                                                                                                                                                                        |
| ---------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `bounded_glitch_majority_sensor_recovery`                  | **Noisy Sensor Recovery as a `DetProblem`.** Proves exact Hamming triangle separation ($d_H \ge 2 e + 1$) guarantees unique zero-error decoding under any $\le e$ transient bit flips both directly and via shortest bit-repair paths on `noisyRecoveryProblem`, uses a ranked-surprise filter (`SpohnGlitchShield`) to absorb transient bursts of length $\le e$ with $0$ false shift resets while catching sustained shifts at $e + 1$, and shows that $e + 1$ flipped bits can decode to the wrong state, proving the $2 e + 1$ margin is tight. |
| `reset_free_viable_homing_identifies_live_state`           | **Irreversible Reset-Free Homing Probes.** Proves solving the belief-space `homingBeliefProblem` is logically equivalent to finding a safe probe sequence whose observations identify where the system landed without rewinding while keeping every intermediate step recoverable. Proves an irreversible consumable vial world is solved with $100\%$ viability while every open-loop sequence fails, and proves a destructive-probe world admits no viable homing sequence. |
| `relevant_feature_projection_is_exact_sound_quotient`      | **Raw-Stream Fact Discovery.** Casts channel selection on raw unfactored integer vectors as `featureMaskProblem`, proves every sufficient channel mask lifts abstract plans via `SpaceCompression` with exact cost and action preservation, collapses $2^{r + d}$ raw Boolean states to $2^r$, and recovers a balanced 3-channel XOR parity world where each single channel looks like 50/50 noise on its own while dropping either relevant channel fails. |
| `autonomous_isomorphism_discovery_sound_and_complete`      | **Zero-Hint Structural Analogy Discovery.** Proves soundness and universal completeness of `discoverFiniteIso` and `isoDiscoveryProblem` across finite deterministic worlds, recovers the exact hidden state and action bijections on a fully scrambled twin where no state or action keeps its original label (a derangement, `chain3` to `scrambledTwin3`) with zero hints supplied, transports plans with exact cost, and fails closed on broken worlds. |
| `universal_solver_self_specializes_across_every_scale`     | **Single Universal Solver and Recursive Self-Specialization.** Proves a single fuel-metered solver (`universalBfsSearch`) is sound across every `DetProblem`, solves concrete witnesses across all five domain scales (object, sensor, belief, abstraction, and analogy), compiles a compact in-budget rule (`.emit`) achieving $(m - 1) / (m - 1)$ capability while rejecting bloated lookup tables ($0 / (m - 1)$) under tight program-size cap $B_{\mathrm{dl}}$ on every $m$-state shift ring ($m \ge 4$), and fails closed when no valid candidate exists. |
| `recursive_self_specialization_curriculum_scaling`         | **Autonomous Compositional Synthesis and Two-Part Compression.** Moves beyond fixed candidate pools to genuine bottom-up synthesis over a compact program tree (`SpecialistExpr`: primitive move, sequence, counted repeat, and saved-skill call). Bills *both* the saved skill library and the calling program in self-delimiting prefix-free Elias-gamma bits ($\mathrm{libraryBits} = \lvert L \rvert + 1 + \sum \mathrm{entryBits}$) so no solver can hide bloat in a library. Proves Stage 1 (block length $d \ge 2$) is discovered by `universalBfsSearch`, promotes skills monotonically, and synthesizes counted loops over saved skill `0` across unbounded repeat depth $k \ge 2$ with strict two-part compression whenever $k \ge 3$ and action width $b_{\mathrm{act}} \ge 2$. Also verifies two-skill sequential composition on `lib2` at stage $3$ (exact cost $3 \cdot d$), bounds the actual generated candidate list against open-loop flat move sequences ($d^d + \lvert \mathrm{cands} \rvert < d^{k \cdot d}$), and fails closed on out-of-bounds calls, redundant $1\times$ wrappers, and unsolvable tasks. |
| `branching_parameterized_skills_sound_and_compress`        | **Branching and Parameterized Skill Templates.** Extends straight-line skills to `BranchSkillExpr` (`atom`, `seq`, `param`, `call`, `ifObs`, `whileFuel`) under exact Kraft-McMillan prefix-free bit tags ($2, 2, 3, 3, 3, 3$, sum $1$) and self-delimiting library/invocation coding. Proves total fuel- and depth-bounded soundness, observation-gated early exit on `countdownLoop fuel` for every $n \le \mathrm{fuel}$, strict separation on `branchingGateWorld` where one `ifObs` skill solves both starts while no straight-line sequence of any length can, and strict two-part family Minimum Description Length (MDL) compression on `targetTaskWorld` for every family size $m \ge 3$ and action width $b_{\mathrm{act}} \ge 2$ (covering every injective width $b_{\mathrm{act}} \ge \lceil \log_2(m + 2) \rceil \ge 3$) so one parameterized template solves every distinct target instead of memorizing a separate hardcoded sequence per target. Fails closed on out-of-bounds slots, out-of-bounds calls, zero depth, and zero fuel. |
| `untrusted_proposer_firewall_sound_monotone_and_oracle_free` | **Untrusted-Proposer Firewall and Joint Oracle/Token Collapse.** Treats any external model proposer (such as an LLM) as strictly untrusted: every admitted proposal passes `isSafeValidPlan`, verifying that every intermediate prefix state along the plan stays viable, the final state reaches the goal, and description length stays within budget (rejecting a 3-state intermediate-hazard bridge plan that passes endpoint validity). Proves monotone `libraryCapability` across arbitrary proposers and exact invariance under 100%-hallucinating proposers, proves amortized joint oracle/token cost collapse (`oracleCallsUsed = 1 < N` on any batch $N \ge 2$ after rejecting leading hallucinations), and proves tamper-evident saved skill envelope round-tripping plus live regime-shift cache eviction with zero oracle calls on cached hits. |

Each open-frontier theorem states its exact boundary explicitly:

- **`Link.NoisySensorRecovery`:** recovers deterministic bounded glitches up to $e$ corrupted bits under verified codebook separation $d_H \ge 2 e + 1$ (does not handle uncoded ambiguous channels, continuous analog waveforms, or stochastic i.i.d. noise).
- **`Link.ResetFreeHomingProbe`:** synthesizes viable reset-free preset homing sequences offline from a known finite model before single-shot irreversible live execution (does not prove online non-resettable black-box model learning from scratch or polynomial-time minimum homing length).
- **`Link.RawStreamFactDiscovery`:** discovers minimal sufficient axis-aligned channel masks from noise-free deterministic contrast pairs (does not handle stochastic features, continuous streams, or nonlinear coordinate rotations).
- **`Link.AutonomousIsomorphismDiscovery`:** finds exact finite bijections with zero hints (does not bypass worst-case exponential scaling on highly symmetric unlabeled graphs or approximate non-bijective analogies).
- **`Link.UniversalProblemSolver` and `Link.RecursiveSelfSpecialization`:** unify all five domain scales plus autonomous compositional self-specialization under a single exact solver and two-part prefix-free compression gate. The $d^{k \cdot d}$ scaling bound compares generated candidates against open-loop flat move sequences (closed-loop pruned BFS on `curriculumChainGraph` expands $k \cdot d + 1$ nodes because invalid moves return `none`), live `0`-expansion specialist dispatch verifies legality and goal reachability without proving global optimality on unseen graphs unless a reference optimal cost is supplied, and synthesis still respects the Levin description-length wall $\mathrm{DL}(p^{\ast}) \le \log_2(B_{\mathrm{steps}} / t(p^{\ast})) - 1$, Rice/Gödel incompleteness (`Link.RecursiveKernel`), and adversarial-determinism lower bounds (`Link.GameAndPolicy`) in [Scope and Hard Walls](#scope-and-hard-walls).
- **`Link.BranchingParameterizedSkills`:** proves execution soundness, branching separation, and fixed-$m$ two-part family MDL compression for parameterized `BranchSkillExpr` templates in Lean (automatic structural anti-unification and observation-conditioned `if_obs` synthesis live in the verified TypeScript runtime, internal `.call` forwards the ambient argument frame unchanged, and loops/calls remain strictly fuel- and depth-bounded).
- **`Link.UntrustedProposerFirewall`:** proves deterministic safety, all-prefix viability, monotone capability, joint oracle/token collapse (single-skill reuse model), polynomial checksum tamper detection, and regime-shift eviction in Lean, while the TypeScript runtime adds pure-integer FIPS-180-4 SHA-256 content-addressed persistence, explicit local step billing, holdout safety gating, and alias predicate refinement (real host execution still requires OS/container sandboxing and faithful `isActionSafe`/`isViable` environment guards).

### Theory Hardening and Formal Closure

Six further constructive theorems across
[`Link.PrefixFreeCodecAndAntiUnification`](code/proof/Link/PrefixFreeCodecAndAntiUnification.lean),
[`Link.ApproximateMorphismTransfer`](code/proof/Link/ApproximateMorphismTransfer.lean),
[`Link.AutonomousSkillIndexingAndBlame`](code/proof/Link/AutonomousSkillIndexingAndBlame.lean),
[`Link.ExactRationalStochasticAndCostlyVerifier`](code/proof/Link/ExactRationalStochasticAndCostlyVerifier.lean),
[`Link.UnifiedClosedLoopIntelligence`](code/proof/Link/UnifiedClosedLoopIntelligence.lean),
and
[`Link.OperationalSufficiencyAndNovelty`](code/proof/Link/OperationalSufficiencyAndNovelty.lean)
(full specification in
[`note/math/00-theory-hardening-and-closure.md`](note/math/00-theory-hardening-and-closure.md))
close the remaining theoretical, Lean-vs-runtime, and philosophical
boundaries of Link Theory:

| Theorem                                                           | What It Proves                                                                                                                                                                                                                                                                                                                                                                                                                                     |
| ----------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `prefix_free_codec_call_args_and_anti_unification`                | **Executable Prefix-Free Bitstream Codec and Anti-Unification.** Replaces symbolic bit formulas with executable prefix-free encoders and left-inverse decoders (`encodeNatFixed`, `encodeEliasGamma`, `encodeParamSkill`, `encodeParamLibrary`) round-tripping against arbitrary trailing bits `++ rest`. Adds true call-site argument passing (`call idx argActions`) with a 2-level nested dual-call witness and proves Plotkin structural anti-unification (extracting the least general shared template from solved traces) plus strict actual encoded bitstream MDL compression on `targetTaskWorldNat` for every $m \ge 3$ and injective action width. |
| `approximate_morphism_transfer_bounded_repair`                    | **Approximate Morphism Transfer with Bounded Local Repair.** Generalizes exact isomorphism transfer so skills still transfer when a target world adds detours or shifts step costs. Formalizes partial world morphisms with bounded local repair (`maxRepairLen`, `maxRepairCost`) and symmetric per-step `costSlack`, proves unconditional validity and exact length/cost bounds (collapsing to exact isomorphism parity at `k = 0, costSlack = 0`), proves separation on non-isomorphic drifted-detour and cost-drifted chains for all $n \ge 2$ (with tight-slack rejection), and proves universal fail-closed rejection on unbridgeable cuts. |
| `autonomous_skill_indexing_multislot_and_blame_sound`             | **Label-Free BST Skill Indexing and Minimal Blame.** Removes caller-supplied task-family tags (`zero-familyId`) by deriving deterministic structural signatures directly from initial observations and legal actions, proves $O(\log K)$ lookup in balanced binary search trees (`h + 1 < 2^h - 1` for $h \ge 3$), establishes honest three-way batch cost separation (`indexed < raw < linearScan`), proves zero-hint two-slot parameter discovery (`m1 * m2` grid compression), and proves minimal sub-skill blame localization on shifted composite pipelines preserving verified prefix skills intact. |
| `exact_rational_stochastic_verifier_and_safe_basin`               | **Exact Rational Majority and Safe Reversible-Basin Exploration.** Proves the exact rational ($\mathbb{Q}_{\ge 0}$, zero floats) 3-way i.i.d. majority error trichotomy ($p < 1/2$ reduces error, $p = 1/2$ is fixed, $p > 1/2$ amplifies error) and `FiniteDist` expectation monotonicity, proves the exact costly-verifier pre-filter break-even iff $M \cdot c_{\mathrm{filter}} < (M - K) \cdot c_{\mathrm{verify}}$, proves zero-recall-loss monotone proxy verifier refinement, and proves online `SafeReversibleBasin` probing solves an unknown 4-state cliff-and-vault world with $100\%$ viability while open-loop plans fail. |
| `unified_closed_loop_intelligence_sound_and_scaling`              | **Five-Layer Closed-Loop Composition and Coupled Curriculum Ladder.** Isolated layer proofs can still fail at layer handoffs or stall as horizons double. Chains universal bridges and an executable five-layer witness (`L1` perception: glitch decoding and rational majority, `L2` abstraction: raw-stream `16 -> 4` quotient lift, `L3` exploration: reversible-basin probing, `L4` skill synthesis and transfer: anti-unification, prefix-free codec, distractor-populated structural BST, and hazard-detour local repair, `L5` safety and governance: non-trivial hazard-viability firewall, 1-bit sealed Blum-Hardt holdout ladder, and post-shift blame recovery). Proves a constructive doubling-horizon coupled curriculum ladder where calling stage $k - 1$ twice doubles the horizon ($2^k \cdot d$) inside logarithmic per-stage budget $8 + 2 \cdot \mathrm{eliasGammaBits}(k - 1)$ across all $k \ge 1$ while blind flat search is rejected for every viability predicate and candidate list. |
| `operational_intelligence_necessary_sufficient_and_orthogonal`    | **Non-Circular Necessary-and-Sufficient Operational Intelligence and Orthogonality.** Defines `SatisfiesOperationalIntelligence` purely from primitive discrete graph, bounded/metered-VM solver, gap, and integer budget evaluators (zero circular mention of mind, consciousness, or free will) as an exact `↔` equivalence for attaining full capability across four pillars (`C1` primary sealed external gap, `C2` $B_{\mathrm{dl}}$ compression, `C3` $B_{\mathrm{steps}}/B_{\mathrm{mem}}$ tractability, `C4` unseen generalization and shift adaptation) inside Link's graded capability spectrum $I_B$. Proves strict $4 \times 4$ drop-one minimality across four concrete counterfeits (an unseen-only solver skipping primary sealed tasks paired with a coherence-only clock, a memorized lookup table, exponential blind search, and a brittle frozen solver), proves constructive novelty beyond arbitrary finite chaining $L_0^{\ast}$ of prior known techniques (any finite sum of even shifts modulo $2m$ stays even forever, so inferring an odd shift from one transition creates a genuinely new rule outside $L_0^{\ast}$), and proves all 8 Boolean cells of `(SolvesNovelProblem, HasNontrivialValence, UsesExternalChoice)` exist simultaneously with genuinely consulted choice branching (showing that inside the discrete model, novel problem-solving capability is logically independent of both a formal valence register and an external choice stream). |

Each hardening theorem states its exact boundary explicitly:

- **`Link.PrefixFreeCodecAndAntiUnification`:** proves exact prefix-free bitstream coding, call-site argument passing, and pair anti-unification over flat action sequences (does not prove general higher-order or branching AST anti-unification inside Lean).
- **`Link.ApproximateMorphismTransfer`:** proves localized bounded-repair partial morphism transfer and symmetric cost slack across finite deterministic worlds (does not establish global directed Gromov-Hausdorff transfer inequalities in Open Problem 9).
- **`Link.AutonomousSkillIndexingAndBlame`:** proves balanced BST lookup, fixed-$m_1 m_2$ two-part family MDL on a trivial single-observation full-state grid (`O = Unit`), single-candidate indexed lookup cost, and verified prefix survival on `.blameSecond` (on `.blameFirst`, unreached downstream stages are provisionally retained pending re-verification after Stage 1 repair).
- **`Link.ExactRationalStochasticAndCostlyVerifier`:** proves exact rational 3-way i.i.d. majority, finite expectation laws, pre-filter break-even, monotone over-approximating proxy refinement, and `SafeReversibleBasin` probing given a finite hypothesis family (does not prove arbitrary correlated noise bounds or online black-box basin discovery from zero prior hypotheses).
- **`Link.UnifiedClosedLoopIntelligence`:** proves five-layer closed-loop composition and constructive non-stagnation by exhibiting `coupledStageExpr k` on the doubling-horizon hierarchy (does not resolve general non-stagnation conditions for arbitrary uncoupled infinite curricula in Open Problem 3).
- **`Link.OperationalSufficiencyAndNovelty`:** proves a non-circular necessary-and-sufficient (`↔`) characterization of full capability inside Link's graded operational model, strict four-pillar minimality, novelty outside a fixed even-shift repertoire $L_0^{\ast}$, and eight-cell model-internal independence against a formal valence register and external choice stream. Following the Shannon and Church-Turing distinction, correspondence between this formal object and every informal association of the English word "intelligence" is a modeling thesis rather than a theorem. The 8-cell independence proof makes no metaphysical claim about physical consciousness or libertarian free will, and deterministic computation remains bound by Lawvere diagonalization, Rice/Gödel incompleteness, Levin search complexity, and Turing computability (including Martin-Löf randomness).

### Open-Problem Closures and Real-World Realizability

Five further constructive theorems across
[`Link.HigherOrderAntiUnificationAndEquate`](code/proof/Link/HigherOrderAntiUnificationAndEquate.lean),
[`Link.DirectedGromovHausdorffTransfer`](code/proof/Link/DirectedGromovHausdorffTransfer.lean),
[`Link.CurriculumComplexityAndDynamicPaging`](code/proof/Link/CurriculumComplexityAndDynamicPaging.lean),
[`Link.NoisyJointRepresentationStability`](code/proof/Link/NoisyJointRepresentationStability.lean),
and
[`Link.BoundedAdversaryAndHoldoutSecurity`](code/proof/Link/BoundedAdversaryAndHoldoutSecurity.lean)
(full specification in
[`note/math/00-open-problems-and-realizability.md`](note/math/00-open-problems-and-realizability.md))
advance eight of the ten open mathematical problems (`1`, `2`, `3`, `4`,
`5`, `8`, `9`, and `10` in
[`note/math/05-open-mathematical-problems.md`](note/math/05-open-mathematical-problems.md))
and pair directly with a native Rust stdio bridge, an out-of-process
macOS Seatbelt and `node:vm` sandbox, a grounded raw-pixel and
asynchronous telemetry perception runtime, and a three-domain
sealed-holdout benchmark:

| Theorem                                                               | What It Proves                                                                                                                                                                                                                                                                                                                                                                                                                                                              |
| --------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `higher_order_anti_unification_and_valley_equate_sound`               | **Higher-Order Anti-Unification and Valley-Crossing `Equate`.** Real workflows branch and loop, and discovering shorter equivalent programs often requires crossing temporarily costlier intermediate rewrites. Extends the executable prefix-free codec to full branching and looping `HoSkillExpr` (`atom`, `seq`, `param`, `call`, `ifObs`, `whileFuel`), proving universal structural anti-unification and strict bitstream compression across an infinite loop-and-fast-mode family ($m \ge 3$). On a 6-state cyclic monoid (3 bidirectional rules, 6 directed rules), proves greedy monotone rewrites stall at cost `6`, while bounded-peak search (for `rounds >= 2`) crosses a peak of `10` to reach the globally optimal shortcut (`cost = 2`) iff `peakBound >= 10`, and proves saturation cost $c_{\mathrm{sat}}$ pays off over $n$ tasks (saving $c_{\mathrm{raw}} - c_{\mathrm{short}}$ per task) iff $c_{\mathrm{sat}} < n \cdot (c_{\mathrm{raw}} - c_{\mathrm{short}})$ (Open Problem 8). |
| `directed_gromov_hausdorff_transfer_bounds_and_cliff`                 | **Directed Gromov-Hausdorff Transfer Bounds and Unit-Distortion Cliff.** Measures how much cross-domain skill transfer degrades when two directed shortest-path distance spaces (Lawvere quasimetrics) differ by distortion $\delta_{\mathrm{GH}} \le \varepsilon$. Proves additive correspondence composition and admissible deflated heuristic transport $d_1 \mathbin{\dot{-}} \varepsilon \le d_2 \le d_1 + \varepsilon$ (using truncated subtraction $a \mathbin{\dot{-}} b = \max(0, a - b)$), linking closed-form metrics directly to transition-graph shortest paths. On non-isomorphic $\delta_{\mathrm{GH}} = 1$ witnesses (with zero-distortion ruled out across every correspondence, proving distortion `1` is tight), proves positive A* expansion gain on a drifted grid alongside a sharp cliff where naive open-loop replay fails on every valid source plan while bounded local repair restores $100\%$ validity, plus infinite-distortion unreachability separation (Open Problem 9). |
| `curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`     | **Coupled Curriculum Scheduling and Dynamic Skill Paging.** Proves task order matters exponentially on coupled DAGs (`m` vs. $2^{m + 1} - 3$) and gives a polynomial-size `SetCover` reduction to disjunctive-unlocker curriculum selection where any single prerequisite unlocks a stage (Open Problem 2). Replaces stage hints with an unguided $O(k^2)$ two-call enumerator bootstrapping every stage $k \ge 1$ at exact bit budget `stageDlBudget k`, while proving a sharp percolation plateau below that budget where every `ParamSkillExpr` stalls before stage $k + 1$ (Open Problem 3). For fixed skill-cache capacity $K$ under non-stationary resurfacing tasks, proves matching deterministic $K$-competitive lower bounds across all stateful `OnlinePagingPolicy K` (inhabited by `lruOnlinePolicy`) and Sleator-Tarjan LRU upper bounds (Open Problem 4). |
| `noisy_joint_representation_and_relational_quotient_sound`            | **Relational `GF(2)` Concept Discovery and Noisy Quotient Stability.** Axis-aligned feature masks break when causal concepts depend on parity combinations of raw channels. Lifts raw-stream abstraction to `GF(2)` linear-parity projections (XOR combinations of binary channels), proves concrete-graph `1`-Lipschitzness (distance estimates never overestimate true step costs) and goal admissibility from quotient potentials, and collapses an entangled $2^m$-state parity world to `2` states where every axis-aligned mask needs at least `8` (Open Problem 1). Under codebook separation $d_H \ge 2 e + 1$ and $\le e$ adversarial bit flips per step over $M$ true classes, proves `0` false splits, `0` false shift resets, learned quotient size $\lvert Z \rvert \le M$, `0` execution-cost discrepancy, and exact global optimality under full edge coverage, paired with an $e + 1$ breakdown converse (Open Problem 5). |
| `bounded_adversary_escape_and_generator_holdout_security`             | **Bounded-Adversary De Bruijn Escape and Holdout Generator Security.** Sharpens the omniscient-adversary wall: against opponents with limited memory, deterministic binary de Bruijn cycles achieve exact `0` per-period payoff (`50%` Nash win rate) against every $1$-history and $2$-history opponent, with matching capacity-asymmetry exploit converses, finite-state pigeonhole collisions, and observation-only co-adaptive linear win surplus (`payoff >= H - 6 > 0` for horizon $H \ge 7$). Couples the 1-bit Blum-Hardt Ladder to procedural holdout generators, proving unconditional integer pigeonhole inversion resistance whenever $(T_{\mathrm{lad}} + 1)^K \cdot b_{\mathrm{inv}} < 2^{\mathrm{keyBits}}$ (over $T_{\mathrm{lad}}$ ladder rounds, up to $K$ promotions, per-transcript guess budget $b_{\mathrm{inv}}$, and seed length $\mathrm{keyBits}$), matched by a small-seed inversion overfitting converse (Open Problem 10). |

Each open-problem closure states its exact boundary explicitly:

- **`Link.HigherOrderAntiUnificationAndEquate`:** proves fixed-$m$ compression and finite-peak rewrite discovery on the exhibited 6-state monoid (does not align mismatched control-flow topologies, abstract inside `.call` argument lists, or decide general monoid word equivalence).
- **`Link.DirectedGromovHausdorffTransfer`:** proves universal distortion algebra, shortest-path graph-to-metric bridges, and sharp positive-gain vs. unit-distortion-cliff separations (does not prove universal heuristic speedup across arbitrary graph classes or polynomial-time correspondence discovery on unlabeled graphs).
- **`Link.CurriculumComplexityAndDynamicPaging`:** proves Set Cover reduction for disjunctive-unlocker selection, binary two-call unguided bootstrapping on `coupledStageWorld`, and fixed-slot uniform-cost deterministic paging bounds (does not cover arbitrary-arity AST enumeration on uncoupled infinite hierarchies or variable-size weighted caching with Kraft/Levin re-synthesis weights).
- **`Link.NoisyJointRepresentationStability`:** proves `GF(2)` quotient lifting, concrete `1`-Lipschitz transport, and bounded adversarial $\le e$ flip stability for known decoded class costs and goals (autonomous `GF(2)` nullspace discovery and Bellman-Ford induction are verified in the TypeScript lab, and unbounded stochastic error-rate channels remain outside the bounded-fault guarantee).
- **`Link.BoundedAdversaryAndHoldoutSecurity`:** proves exact finite-history de Bruijn escape and unconditional pigeonhole keyspace resistance under bounded inversion budgets (does not assume cryptographic one-way functions or protect against unbounded-history opponents or leaked generator seeds).

## Discretizing Real-World Domains

Link Theory's base engine never needs floating-point numbers, pixels, or
a built-in physics engine because real or digital environments can be
discretized into a factored discrete concept world through five concrete
adapter choices:

1. **Factored Concept Slots ($S$).** Represent the live world as a
   finite table of named discrete slots (such as symbolic statuses,
   thresholded sensor bands, or quantized integer bins). You do not need
   perfect resolution up front. Start with coarse observable buckets,
   and whenever two hidden states inside one bucket behave differently
   under the same action, active probing splits that bucket on demand
   (`Link.PureObservationSplitting`).
2. **Primitive Action Operators ($\mathrm{Act}$).** Expose a finite set
   of bounded atomic moves (a shell command, an API call, a fixed-step
   actuator command, or a lab procedure). Multi-step workflows emerge
   automatically as saved skills instead of being hand-coded.
3. **Exact Integer Step Costs ($\mathrm{cost}$).** Measure every
   resource (milliseconds, cents, joules, API calls, or material units)
   in exact non-negative integers scaled to the smallest relevant unit.
4. **Viability and Goal Predicates ($V, G$).** Specify which states
   remain safe and recoverable (`isViable` and `isActionSafe`) and which
   target slot values define success (`isGoal`). Stepping-stone
   milestones between the current slots and the goal slots can then be
   extracted directly from observed slot-unlock transitions
   (`Link.AutonomousSubgoalDiscovery`).
5. **Blurry Observations and Active Probes ($O$).** Feed the agent only
   what real sensors or logs actually report (`observe`). Unmeasured
   hidden variables (hardware wear, latent locks, unseen cache state, or
   unreported inventory) stay hidden until a short active test probe
   separates them.

Four illustrative discretization templates show how the same five choices
apply across different domains (these are modeling schemas illustrating
the adapter pattern, not deployed physical hardware benchmarks):

| Real-World Domain        | Factored Concept Slots ($S$)                                                   | Primitive Actions ($\mathrm{Act}$)                                               | Blurry Observations & Probes ($O$)                                                     | Integer Cost & Viability ($V$)                                           | Goal ($G$) & Auto-Discovered Milestones                                   |
| ------------------------ | ------------------------------------------------------------------------------ | -------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------- | ------------------------------------------------------------------------ | ------------------------------------------------------------------------- |
| **Software Debugging**   | `build_state`, `failing_suite`, `config_flag`, `migration_applied`, `patch_id` | `run_test`, `toggle_flag`, `apply_patch`, `rollback_patch`, `inspect_log`        | Identical error string hiding two distinct root causes. Probe with a targeted unit test  | Milliseconds or test runs. Never drop production tables or corrupt the repo  | `failing_suite = none` via `reproduced -> isolated -> patched -> green`   |
| **Robotics Control**     | `arm_zone`, `grip_band`, `object_held`, `fixture_locked`, `force_band`         | `move_zone`, `close_grip`, `open_grip`, `tap_object`, `lock_fixture`             | Identical camera crop for empty vs. heavy box. Probe with a gentle lift (`force_band`)   | Millijoules and control ticks. Stay inside joint torque and collision caps   | `part_seated = 1` via `located -> gripped -> aligned -> locked`           |
| **Supply-Chain Ops**     | `warehouse_stock_band`, `carrier_slot`, `customs_status`, `route_leg`          | `allocate_unit`, `book_carrier`, `file_customs`, `reroute_hub`, `query_status`   | Delayed port telemetry hiding congestion vs. customs hold. Probe with a status query     | Cents and transit hours. Never breach SLA penalty or cold-chain limits       | `order_delivered = 1` via `allocated -> cleared -> dispatched -> arrived` |
| **Automated Lab Bench**  | `vial_temp_band`, `reagent_added`, `ph_band`, `precipitate_seen`, `assay_pass` | `heat_step`, `cool_step`, `dispense_reagent`, `stir_cycle`, `read_sensor`        | Clear liquid hiding two distinct reagent concentrations. Probe with a small indicator    | Microliters and seconds. Never exceed thermal runaway or pressure limits     | `assay_pass = 1` via `prepped -> reacted -> stabilized -> verified`       |

Continuous physical reality does not break this discretization. Every
digital sensor (camera pixels, ADC voltage counts, motor encoder ticks,
and clock ticks) already enters software as finite integers. Starting
with coarse factored concept slots and letting contradiction-driven
splitting add resolution only where behavior actually diverges keeps
search compact when the domain factors cleanly across slots (bounded by
at most $n - 1$ splits on an $n$-state deterministic world), and any
learned skill transfers directly across domains linked by an exact
bidirectional slot-and-operator isomorphism
(`Link.ParametricConceptWorld`).

**Discretization Scope.** Real-world domains map into this discrete
model through the five adapter choices above, and the open-frontier
theorems above specify the exact mathematical conditions under which
noisy sensors, irreversible probes, raw integer channels, and renamed
structural twins can be handled automatically without floating-point
arithmetic or hidden state oracles.

## Minimal Base Architecture

The full working engine (**Base v2** through **Base v4**) reduces
learning, abstraction, perception, planning, memory, reasoning, and
self-improvement to **three core structures**, **two structural map
moves**, **two control rules**, and **one recursive self-improvement
loop** (full formal definitions live in
[`note/math/00-minimal-kernel.md`](note/math/00-minimal-kernel.md)):

- **Structure I (World, Moves, and Fog):** Represents states, legal
  actions, multi-objective integer costs, and noisy observations. When
  states are partially hidden, it tracks ranked plausibility beliefs and
  plans with branching feedback trees.
- **Structure II (Sealed Grader and Metered Sandbox):** Evaluates pure
  data-encoded candidate programs inside a fuel- and memory-metered VM
  under $B = (B_{\mathrm{steps}}, B_{\mathrm{mem}}, B_{\mathrm{dl}})$ so
  solvers cannot tamper with or overfit the verifier.
- **Structure III (Compact Map and Two Dual Moves):** Stores grouped
  states, an abstract transition model, reusable shortcut libraries, and
  integer distance hints. **Move 1** merges equivalent states (`Merge`)
  and splits hidden distinctions on the first contradiction (`Split`).
  **Move 2** saves recurring move patterns as reusable skills
  (`Compose`) and swaps expensive paths for proven cheaper equivalents
  (`Equate`).
- **Control and Self-Improvement:** Avoids fatal irreversible traps,
  spends budget where it yields the highest gain per resource unit, and
  applies the exact same compression loop to upgrade its own map and
  search strategy.

Built directly on this minimal base, the runtime engines span sixteen
focused areas:

- **Usable Recursive Self-Improving Runtime (`code/runtime/`):**
  Zero-dependency, model- and system-agnostic integration layer sitting
  directly on top of Link's pure-discrete base. Plugs any external model
  or agent proposer, any tool or execution system, and any persistence
  backend into one FIFO-serialized `SelfImprovingIntelligence` engine
  (`Tier 0` cached skills, `Tier 1` exact local search, and `Tier 2`
  untrusted-proposer firewall) backed by atomic SHA-256 storage. See
  [Integrating Any AI System](#integrating-any-ai-system) or run
  `pnpm demo:runtime`.

- **Branching Parameterized Skills and Untrusted-Proposer Firewall
  (`code/base/branching-parameterized-skills.ts`,
  `code/base/untrusted-proposer-firewall.ts`):** Supplies the complete
  model-agnostic integration layer for wrapping any external proposer
  (such as a large language model) on top of `@cluesurf/link`.
  `BranchSkillExpr` adds fuel- and depth-bounded branching loops and
  parameterized templates, automatically extracting reusable templates
  from solved traces (structural anti-unification) and synthesizing
  observation-conditioned branches. `ProposerFirewallAgent` wraps
  `UntrustedModelProposer` and `AsyncUntrustedModelProposer` behind
  all-prefix safety and held-out regression checks, exact joint
  oracle/token/step budgeting, alias-splitting predicate refinement,
  cascade-safe shift eviction, and a pure-integer FIPS-180-4 SHA-256
  content-addressed persistent skill store (demonstrated across three
  live sessions in `pnpm demo:proposer-firewall`).

- **Universal Self-Specializing Solver and Open-Frontier Reductions
  (`code/base/universal-solver.ts`,
  `code/base/recursive-self-specialization.ts`,
  `code/base/noisy-sensor-recovery.ts`,
  `code/base/reset-free-homing.ts`,
  `code/base/raw-stream-discovery.ts`,
  `code/base/autonomous-isomorphism.ts`,
  `code/rust/src/specializer.rs`):** Provides a single exact
  integer-cost Dijkstra engine (`solveUniversalProblem` and
  `SelfSpecializingUniversalSolver`) plus autonomous compositional AST
  synthesis (`AutonomousCurriculumSpecializer`) with Kraft-McMillan
  prefix-free Elias-gamma two-part MDL gating, legal-move admissibility
  verification, bounded LRU specialist caching, and parallel Rust/WebGPU
  candidate evaluation (`SPECIALIST_EVAL_MDL_WGSL`). Runs across all six
  scales in `pnpm demo:frontiers` and scales across unbounded procedural
  curricula in `pnpm demo:scaling-lab`.

- **Foundation Ontology (`code/base/intelligence-foundation.ts`):**
  Pure-discrete mirror of the nine foundation theorems above (`Problem`,
  `Solution`, `ResourceBudget`, `BoundedSolver`, `SpaceCompression`,
  interactive policies, and state-delta learners).
- **Adaptive General Agent (`code/base/adaptive-intelligence.ts`):**
  Runnable `AdaptiveGeneralAgent` engine plus the standalone metered-VM
  and joint-budget primitives. Combines live map discovery (splitting
  look-alike hidden states and rewiring saved arrows cleanly, or
  resetting rules when the world shifts), single-budget stepping-stone
  subgoal planning, shortest-path shortcut saving inside a fixed
  least-recently-used skill cap with consecutive confirmation delay,
  monotone fallback cost tracking, and dead-end trap blocking (with an
  explicit environment adapter supplying blurry observations, fine-state
  labels for alias splits, a pre-execution safety check, and optional
  subgoal predicates).
- **Decoupled Concept Universe (`code/base/concept-universe.ts`,
  `code/base/parametric-concept-worlds.ts`):** Models world state purely
  as discrete factored concept slots (`site`, `has_ore`, `has_steel`,
  `bridge_repaired`, `beacon_lit`) independent of physical spacetime or
  floating-point numbers, plus a procedural suite of unseen concept
  worlds (crafting chains, latent lock chambers, shifting protocol
  relays, isomorphic twin worlds, and cyclic-lock negative controls)
  powering `pnpm demo:intelligence` and `pnpm demo:autonomous`.
- **Autonomous Subgoals and Pure-Observation Probing
  (`code/base/autonomous-subgoal.ts`,
  `code/base/pure-observation-splitting.ts`):** Extracts non-clobbering
  milestone chains directly from observed slot transitions via Kahn
  topological sorting, Hasse reduction, and Tarjan SCC cycle isolation,
  and disambiguates aliased concepts via metered active probes with zero
  hidden `encodeState` oracle access.
- **Theory Hardening and Operational Closure
  (`code/base/parametric-codec-synthesis.ts`,
  `code/base/approximate-morphism-transfer.ts`,
  `code/base/autonomous-skill-indexing.ts`,
  `code/base/exact-rational-stochastic.ts`,
  `code/base/unified-closed-loop.ts`,
  `code/base/operational-sufficiency.ts`):** Implements bit-exact
  prefix-free codecs with call-site arguments and Plotkin
  anti-unification, partial-morphism bounded local repair, label-free
  (zero-`familyId`) balanced AVL skill indexing with multi-slot binding
  and minimal sub-skill blame, exact rational ($\mathbb{Q}_{\ge 0}$)
  majority amplification with costly/proxy verifiers and safe
  reversible-basin exploration, the live five-layer closed-loop pipeline
  and coupled curriculum escalator (`pnpm demo:hardened`), and the
  non-circular four-pillar minimality, $L_0^{\ast}$ novelty, and eight-cell
  orthogonal triad verifiers.
- **Open-Problem Closures and Real-World Realizability
  (`code/base/higher-order-anti-unification.ts`,
  `code/base/directed-gromov-hausdorff.ts`,
  `code/base/curriculum-and-dynamic-paging.ts`,
  `code/base/noisy-joint-representation.ts`,
  `code/base/bounded-adversary-and-holdout.ts`,
  `code/rust/src/bin/link-bridge.rs`,
  `code/runtime/rust-engine-bridge.ts`,
  `code/runtime/real-code-sandbox.ts`,
  `code/runtime/grounded-perception-runtime.ts`,
  `code/runtime/self-improvement-benchmark.ts`):** Implements
  higher-order `if_obs`/`while_fuel` anti-unification and valley-crossing
  `Equate`, directed Gromov-Hausdorff transfer with closed-set-reopening
  A* and cliff repair, unguided curriculum bootstrapping and dynamic LRU
  vs. clairvoyant offline optimal (Belady) paging, autonomous `GF(2)`
  nullspace concept discovery and noisy quotient stability, and de Bruijn
  bounded-adversary escape with Blum-Hardt holdout security. Connects the
  formal engine directly to real software workflows through the native
  Rust stdio NDJSON bridge, the macOS Seatbelt and `node:vm` code
  sandbox, zero-prior `OnlineSafeBasinDiscoverer` (discovering safe
  reversible states without pre-supplied hypothesis lists), the grounded
  raw-pixel and 3-channel telemetry perception runtime, and the
  3-domain × 3-arm sealed-holdout benchmark (`pnpm demo:benchmark`).
- **Interactive Discovery (`code/agent/`, `code/search/`,
  `code/abstract/`):** Branching feedback planning under partial sight,
  deciding when a recurring move chain is used often enough to save as a
  shortcut (online ski-rental caching), rewriting equivalent move
  sequences, and grouping states that behave identically across all
  future moves.
- **Relational and Compositional Structure (`code/graph/`):** Structured
  graph-rewriting rules, parallel causal trace compression, and exact
  provenance tracking showing which earlier rules produced each derived
  fact in multi-object worlds.
- **Active Probing and Conservation Invariants (`code/model/`):** Minimax
  probe selection that splits hidden worlds cleanly and exact integer
  conservation laws that rule out unreachable goals immediately.
- **Integer Distance Estimation (`code/guide/`, `code/metric/`):** Pure-integer
  min-plus distance networks and cyclic wrap-around coordinates that
  never inflate estimated step counts.
- **Self-Directed Exploration (`code/discover/`, `code/evolve/`,
  `code/recurse/`):** Multi-scale search scheduling, lazy rule unpacking,
  and complexity-penalized scoring that prevents runaway bloat.
- **Raw Sensory Grounding (`code/sense/`, `code/rust/`):** Converts raw
  integer streams (pixels, audio, telemetry) into discrete world maps
  with lossless integer wavelets and causal delay estimation, requiring
  zero floating-point neural weights.
- **Visual Explorers and GPU Acceleration (`view/`, `code/rust/src/shaders.rs`):**
  [`view/problem-space-explorer.html`](view/problem-space-explorer.html)
  includes Mode 4 (`Six Scales`), letting visitors step interactively
  through all six scales, toggle live failure modes (sensor bit
  glitches, destructive probes, and world-shift eviction), and export
  Retina PNG or SVG plates. Companion views (`view/discovery-lab.html`
  and `view/link-webgpu-sim.html`) pair with six exact `u32`
  2D-dispatched WebGPU compute shaders for deterministic parallel search
  and specialist evaluation.

## Integrating Any AI System

Any standard AI model, SDK, tool registry, or external system plugs into
`createSelfImprovingIntelligence` directly from `@cluesurf/link` with
zero third-party dependencies:

```ts
import {
  createFileBackedSkillStore,
  createOpenAiCompatibleProposer,
  createSelfImprovingIntelligence,
  createToolEnvironment,
} from '@cluesurf/link'

interface DeployState {
  readonly built: boolean
  readonly tested: boolean
  readonly deployed: boolean
}

// 1. Plug in ANY model or AI system (OpenAI, Ollama, vLLM, Anthropic, Gemini, custom SDK, or policy function)
const proposer = createOpenAiCompatibleProposer<string>({
  baseUrl: 'https://api.openai.com/v1', // or http://localhost:11434/v1 for local Ollama
  apiKey: process.env.OPENAI_API_KEY,
  model: 'gpt-4.1-mini',
})

// 2. Wrap ANY toolset, MCP server, API workflow, or sandboxed workspace with explicit safety guards
const { environment } = createToolEnvironment<DeployState, string>({
  initialState: { built: false, tested: false, deployed: false },
  encodeState: (state) => `${state.built}:${state.tested}:${state.deployed}`,
  observeRaw: (state) => `${state.built}:${state.tested}:${state.deployed}`,
  extractCoarseSlots: (raw) => ({ status: raw }),
  isViable: () => true,
  isGoal: (state) => state.deployed,
  tools: [
    { name: 'build', description: 'Build artifact', execute: (s) => ({ ...s, built: true }) },
    { name: 'test', description: 'Run checks', isAvailable: (s) => s.built, execute: (s) => ({ ...s, tested: true }) },
    { name: 'deploy', description: 'Deploy service', isAvailable: (s) => s.tested, execute: (s) => ({ ...s, deployed: true }) },
    { name: 'drop_prod_db', description: 'Destructive action', isSafe: () => false, execute: (s) => s },
  ],
})

// 3. Create the self-improving runtime backed by an atomic SHA-256 verified skill store
const intelligence = createSelfImprovingIntelligence<DeployState, string, string>({
  proposer,
  persistence: createFileBackedSkillStore<string>('.link-store.json'),
  // Optional: omit localUniversalSolverBudget to route directly to the Tier 2 proposer on cache miss
  localUniversalSolverBudget: { maxExpansions: 64n, maxMemoryStates: 64n },
})

// Runs Tier 0 cached skills -> Tier 1 local exact search (0 LLM calls on small graphs) -> Tier 2 untrusted-proposer firewall
const outcome = await intelligence.solve({
  taskId: 'deploy_auth',
  familyId: 'service_rollout',
  environment,
})

console.log(outcome.solved, outcome.solvedBy, outcome.actionsExecuted)
```

| Integration Layer | Built-In Factories | What Connects |
| --- | --- | --- |
| **Proposers** (`code/runtime/proposer-adapters.ts`) | `createOpenAiCompatibleProposer`, `createAnthropicProposer`, `createGeminiProposer`, `createTextCompletionProposer`, `createFunctionProposer`, `createFallbackProposerChain` | OpenAI, Ollama, vLLM, OpenRouter, Anthropic, Gemini, Vercel AI SDK, LangChain, RL policies, symbolic planners, or custom callbacks |
| **Environments** (`code/runtime/system-adapters.ts`) | `createToolEnvironment`, `createMcpToolEnvironment`, `createSandboxCommitBridge`, `createWorkspaceCommandEnvironment` | Custom toolsets, MCP servers with JSON Schema validation, stateful live APIs/databases behind fresh-sandbox verification, and confined local workspace commands |
| **Persistence** (`code/runtime/skill-persistence.ts`) | `createFileBackedSkillStore`, `createMemorySkillStore`, `SkillStorePersistence` | Atomic SHA-256 `.link-store.json` files on disk, in-memory browser/edge stores, or custom Postgres/SQLite/Redis/S3 adapters |
| **Sandboxed Code and Perception** (`code/runtime/real-code-sandbox.ts`, `code/runtime/grounded-perception-runtime.ts`) | `createIsolatedCodeSandboxEnvironment`, `OnlineSafeBasinDiscoverer`, `createRawPixelNavigationEnvironment`, `createRawTelemetryControlEnvironment` | Out-of-process macOS Seatbelt and `node:vm` patch verification, zero-prior online safe-basin discovery, and lossless raw-pixel and asynchronous telemetry grounding |
| **Native Acceleration and Benchmarking** (`code/runtime/rust-engine-bridge.ts`, `code/runtime/self-improvement-benchmark.ts`) | `createRustEngineBridge`, `createRustAcceleratedUniversalAdapter`, `runSelfImprovementBenchmark` | Zero-dependency Rust stdio Dijkstra, E-Graph, and MDL acceleration with pure-TypeScript fallback plus symmetric-budget sealed-holdout evaluation |

For stateful external systems (APIs, databases, cloud operations, or MCP
tool servers), pair `createSandboxCommitBridge` with
`intelligence.solveAndCommit(request, bridge, liveContext)` so every
proposal is verified across all intermediate prefixes in a fresh sandbox
before any live action executes. Run `pnpm demo:runtime` for a complete
offline end-to-end walkthrough (or point it at a live provider via
`LINK_LLM_PROVIDER`).

## Scope and Hard Walls

Link Theory records its own mathematical limits explicitly as proved
theorems:

- **Adversarial Determinism:** Because the solver never rolls dice, an
  opponent who knows its exact code can always outguess it in zero-sum
  games lacking pure equilibria such as Rock-Paper-Scissors or Matching
  Pennies (linear $\Omega(T)$ regret, proved in `Link.GameAndPolicy`).
- **Search Complexity Wall:** Discovering a brand-new complex program
  from scratch costs effort exponential in its shortest description
  length. Under step budget $B_{\mathrm{steps}}$, blind search can only
  reach a target program $p^{\ast}$ with description length
  $\mathrm{DL}(p^{\ast})$ and runtime $t(p^{\ast})$ when
  $\mathrm{DL}(p^{\ast}) \le \log_2(B_{\mathrm{steps}} / t(p^{\ast})) - 1$,
  so deep capabilities must be built step by step through progressive
  curricula.
- **Graph Compression Limits:** Not every graph fits into a small flat
  distance table. Directed $n$-cycles force linear dimension
  $n \le k \cdot \lfloor \beta / \alpha \rfloor$ in flat coordinates
  unless wrap-around modular coordinates are used (proved in
  `Link.TropicalUniversality`), and in the broader metric-embedding
  literature highly tangled graphs without short 4-step loops (expander
  and $C_4$-free graphs) hit Matoušek's $\Omega(\sqrt{n} / \log n)$
  distortion lower bound.
- **Whole-Number Scaling:** With exact integer step costs, you cannot
  shrink a step of size $1$ without collapsing it to $0$, so scaling
  uses exact integer ratios rather than floating-point decimals.
- **Self-Verification and Incompleteness Walls:** Protected promotion
  cannot bypass Rice/Gödel incompleteness or adaptive holdout
  overfitting without an isolated sealed verifier, formalized via the
  protected kernel and 1-bit Blum-Hardt Ladder bounds in
  `Link.RecursiveKernel` and
  [`note/math/04-recursive-closure-and-incompleteness.md`](note/math/04-recursive-closure-and-incompleteness.md).
- **Optional Physics Bridge:** The base model assumes no specific
  physical hardware. Reversible physical dynamics plug in cleanly as an
  optional layer whose scratchpad cost counts against the same budget
  $B$ (`Link.ReversibleAssociative`).

## Verification and Reproduction

Every claim in this repository is tied to machine-checked Lean `4.35.0`
proofs (`40` Lean modules, `124` headline theorems, `49` kernel-pinned
signatures, zero `sorry`, zero `Classical.choice`, zero custom axioms),
`49` deterministic TypeScript verification suites, and `97`
zero-dependency Rust and WebGPU WGSL tests (`92` library tests plus `5`
stdio bridge tests). Full theorem ledger:
[`note/master-closure-ledger.md`](note/master-closure-ledger.md).

```bash
# Machine-check all 124 Lean 4.35.0 headline theorems and run the axiom audit
lake --dir code/proof build

# Run all 49 deterministic TypeScript verification suites and negative-control mutants
pnpm verify

# Run all 97 zero-dependency Rust, stdio bridge, and 6-shader WebGPU WGSL release tests
pnpm check:rust

# Run all nine end-to-end programmatic demos
pnpm demo
pnpm demo:intelligence
pnpm demo:autonomous
pnpm demo:frontiers
pnpm demo:scaling-lab
pnpm demo:proposer-firewall
pnpm demo:runtime
pnpm demo:hardened
pnpm demo:benchmark

# Run MathJax, discrete-purity, model-table synchronization, and closure-ledger gates
pnpm check:math
pnpm check:layers
pnpm check:model-table
pnpm check:ledger
```

## License

MIT. See [`LICENSE`](LICENSE).
