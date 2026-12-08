# The Minimal Base of General Intelligence

Everything in intelligence, learning, abstraction, perception, planning, memory, reasoning, and open-ended evolution reduces to **three strictly discrete deterministic primitive structures**, **two dual structural moves**, and **one recursion principle**. The base uses zero random numbers, zero PRNGs, zero floating-point continua, and zero assumptions about biological tissue, neural weights, natural language, physical spacetime, or subjective experience.

## 1. Three Primitive Structures

### Structure I: Factored Weighted Action-Game Category

The world and its admissible dynamics form a **Factored Weighted Action-Game Category**:

```text
W = ((S, ⊗), I, (M_i, ∘, ε), τ, λ, c)
```

- **Factored Discrete States `(S, ⊗)`**: a discrete set of distinguishable finite configurations factored across sparse causally coupled slots `S ⊆ X_1 × ... × X_m`. Factored state representation scales linearly (`O(K · |Z_obj|)`) across multi-object scenes rather than blowing up exponentially (`|Z_obj|^K`).
- **Presented Operator Monoids `(M_i, ∘, ε)` for Players `i ∈ I`**: each player `i ∈ I` (`|I| ≥ 1`, reducing to single-agent problem solving at `|I| = 1`) acts partially on `S` via globally reusable operators `w ∈ M_i` closed under associative composition `∘` with identity `ε`. This partial action induces the **Grothendieck action category `S ⋊ M`** whose objects are states `s ∈ S` and whose state-indexed morphisms are pairs `(s, w) : s → w · s` defined for `s ∈ dom(w)`. Separating global operators `w ∈ M` from state-indexed arrows `(s, w)` makes cross-state operator reuse `q(w · s_1) = q(w · s_2)` and algebraic congruence well-typed.
- **Lexicographic-Pareto Discrete Cost Quantale `Q = ℕ_∞ ×_lex ℕ_∞^m`**: every operator carries an exact discrete cost `c(w) ∈ Q`, placing hard viability loss (`ℕ_∞ = ℕ ∪ {∞}`) strictly above an `m`-axis Pareto vector of task costs (`ℕ_∞^m`). When viability is trivial and `m = 1`, `Q` reduces to the complete discrete Lawvere quantale `(ℕ ∪ {∞}, ≥, +, 0)`.
- **Strict Additivity on Free Paths vs Sub-Additivity on Quotients**: on the free path category `Path(G)` of primitive transition words, execution cost is strictly additive (`c(id) = 0`, `c(g ∘ f) = c(f) + c(g)`). On the behavioral quotient `Path(G) / ∼` and on induced shortest-path distances `d*`, cost is sub-additive (`d*(x, z) ≤ d*(x, y) + d*(y, z)`).
- **Discrete Discrepancy Kernels and Spohn Ranked Beliefs `β ∈ [S, ℕ ∪ {∞}]`**: transition anomalies `τ : S × M × S → ℕ ∪ {∞}` and additive cross-modal observation discrepancies `λ : S × O → ℕ ∪ {∞}` lift states into the Lawvere-enriched presheaf space `[S, ℕ ∪ {∞}]` of finitely supported **Spohn/Tropical cost-ranked beliefs**. Given prior rank `β`, action `a`, and observation `o'`, exact min-plus Viterbi filtering normalized via the exact Lawvere monus `∸` computes:

```text
β_tilde'(s') = λ(s', o') + min_{s ∈ S} (β(s) + τ(s, a, s'))
β'(s')       = β_tilde'(s') ∸ min_{u ∈ S} β_tilde'(u)
```

Rank `0` marks maximally consistent states, finite rank `k > 0` records the exact minimum number of accumulated discrete observation or transition faults, and `∞` marks structural impossibility. Whenever `τ, λ ∈ {0, ∞}` (noise-free deterministic sensing), `β` collapses identically to the unweighted consistent subset lift `Pow(S)`. Under noisy sensing (`λ < ∞`), `β` never collapses to `∅` on flipped bits and supports `r`-plausible robust planning over `B_r(β) = { s ∈ S | β(s) ≤ r }`.
- **Contingent Policy Tree Morphisms (AND-OR Hyperarrows)**: under partial observation or multi-agent play, solutions are finite contingent policy trees:

```text
π ::= stop | branch(a, { o ↦ π_o })
```

with exact `r`-plausible minimax cost:

```text
c_r(stop) = 0
c_r(branch(a, { o ↦ π_o })) = c(a) + max_{o : B_r(β'_o) ≠ ∅} c_r(π_o)
```

When `|I| = 1` and observations are deterministic, contingent policy trees reduce identically to open-loop words `γ ∈ M*`, recovering the induced discrete Lawvere extended quasimetric:

```text
d*(s, G) = min { c(γ) | γ : s → g, G(g) = 1 } ∈ ℕ ∪ {∞}
```

### Structure II: Write-Isolated and Readout-Isolated Immutable Evidence Boundary

Intelligence is anchored externally by a strictly immutable boundary `(E, B)` sitting outside every agent's writable artifact space:

- **Graded Discrete Evidence `E(β_0, π, G) → (falsified: Bool, residualCost: ℕ ∪ {∞}, mdlBits: ℕ)`**: unifies formal witness verification (`V = 1 ⇔ ¬falsified ∧ residualCost = 0`) with Popperian empirical falsification (`falsified = true`) and held-out discrete predictive compression (`mdlBits`).
- **Pure Integer Multi-Resource Budget `B = (B_steps, B_mem, B_dl) ∈ ℕ^3`**: counts exact primitive operations, memory slots, and candidate description length deterministically. Wall-clock timestamps never gate control flow or scoring, and explicit `(B_mem, B_dl)` bounds block degenerate lookup-table memorization.
- **Exact Rational Capability Frontier**: over an explicit finite held-out problem family `F`, the deterministic capability of agent `A` is the exact reduced rational ratio:

```text
I_B(A, F) = |{ P ∈ F | A deterministically outputs π with ¬falsified(π) ∧ residualCost(π) = 0 within B }| / |F|
```

- **Write-Channel and Readout-Channel Isolation**: every candidate solver executes as pure data-encoded intermediate representation inside an unbypassable fuel-metered sandbox with zero host write handles (Anti-Goodhart Verifier Isolation). To prevent deterministic adaptive overfitting across `T` self-modification rounds on a finite holdout set `F_eval`, the boundary enforces either:
  1. **1-Bit Blum-Hardt Deterministic Ladder**: suppresses `candidateIB` and all per-task outcome bitmasks on rejected candidates, returning strictly `1` bit `promoted ∈ {0, 1}` when `Î_B(A'_t) > Î_B(A_champ) + Δ`, capping promotions at `K ≤ ⌊1 / Δ⌋` and reachable adaptive transcripts at `(T + 1)^K`, or
  2. **Single-Use Disjoint Procedural Holdout Batches** `F_1, F_2, ...` drawn fresh from an external generator with zero reuse across gates.

### Structure III: Compositional Agent State

An agent is fully specified by four finite, inspectable, serializable discrete objects `A = (q_G, T̂, L, Φ)`:

- **Factored Goal-Indexed Quotient `q_G : S → Z_1 × ... × Z_m`**: partitions factored concrete states into abstract classes indexed by goal relevance (preventing multi-goal collapse to `⊥`). Every splitting predicate is synthesized strictly from a **Compositional Discrete Predicate Grammar `P_DSL`** over observable `Event` streams (relational comparators, coordinate-relative spatial stencils, integer patch aggregates, bounded temporal latches) with zero hidden-state peeking and zero hand-fed domain catalogs.
- **Explicit Abstract Transition Model `T̂`**: a weighted discrete transition and discrepancy model over quotient space `Z`. White-box symbolic models computed from exact preimages certify sound abstract unreachability (`h = ∞ ⇒ d* = ∞`), whereas black-box empirical models learned from traces cannot certify concrete unreachability and trigger anomaly-driven witness revision whenever `min_s β_tilde(s)` spikes.
- **Kraft-Valid Parameterized Combinator Library `L ⊆ M`**: stores primitive operators, parameterized or recursive combinators, and certified equational representatives with exact integer prefix-free **Kraft weights** (`∑_{e ∈ L} w_e + w_⊥ ≤ W_max`). Execution-cost search (`g_c + h_q`) and description-length synthesis (`DL_L`) are strictly separated and never summed across incompatible units.
- **Structured Compositional Discrete Quasimetrics `Φ`**: combines (a) forward and reverse `[N][K]` node-major landmark potentials (`f_k(x) = d(a_k, x)`, `g_k(x) = d(x, a_k)`), (b) **modular/cyclic coordinate quasimetrics** `(θ(y) − θ(x)) mod m` representing directed `n`-cycles `C_n` exactly in `k = 1` integer instead of `k = n`, and (c) pure-integer `1`-Lipschitz tropical max-plus potential networks generalizing across unseen factored states in constant width `K`.

## 2. Two Dual Structural Moves

By finite No-Free-Lunch conservation, no non-repeating deterministic solver outperforms blind enumeration on uniformly permuted unstructured problems. Every verified gain in `I_B(A, F)` arises strictly from two dual moves reshaping `(q_G, T̂, L, Φ)`:

### Move 1: Coinductive Merge and Compositional Split on `q_G`

- **Coinductive `Merge`**: executes top-down Hopcroft / Paige-Tarjan partition refinement over quotient graph `Z` starting from `(G, dom, w)` equivalence, collapsing states to the unique coarsest weighted Lawvere bisimulation `S / ∼_bisim` preserving goal membership `G`, admissible action domain `dom`, and exact edge cost `w`. Coinductive refinement converges globally on coupled cyclic states where local bottom-up pairwise merging permanently stalls.
- **Compositional `Split`**: on the first observable contradiction (`k = 1`, where `q_G(s_1) = q_G(s_2)` yet observed transitions, costs, or goal outcomes diverge), enumerates separating predicates in ascending integer `DL(p)` over `P_DSL` (with explicit witness-pair relational fallback for XOR and coupled multi-channel dependencies) and refines the contradicting block immediately. On finite `S`, splits terminate in at most `|S| − 1` steps.

*What reduces to Move 1*: representation learning, behavioral bisimulation, Crutchfield causal states, CEGAR predicate invention, equivariant object discovery, and cross-modal binding.

### Move 2: Parameterized Compose and Stratified Equate on `L`

- **Parameterized `Compose`**: mines recurring verified operator patterns via genuine Plotkin AST anti-unification into parameterized and recursive combinators. Promotion into `L` is governed by **2-Competitive Deterministic Online Ski-Rental** coupled to empirical reuse frequency `p_use` and full corpus non-use Kraft bloat tax `(N − n) · Δc_bloat`. Pure composition compresses description length `DL_L` (`2^{ΔDL}` Levin search amplification) and planning depth (`H → H / k`) while keeping primitive execution cost `c` strictly invariant.
- **Stratified `Equate`**: divides equational rewriting into two strictly separated tiers:
  1. **Certified `Equate`**: exact algebraic congruence proved globally (`∀ s ∈ dom(w_1), w_1 · s = w_2 · s ∧ c(w_2) < c(w_1)`) via bounded integer E-Graph congruence closure or formal proof. Safe to prune `w_1` permanently and the unique move producing genuine primitive execution shortcuts (`c(w_2) < c(w_1)`).
  2. **Refutable/Hypothesized `Equate`**: probe-inferred equivalence used strictly as a search priority hint. Never deletes primitive operators from `L` and is invalidated immediately on its first counterexample state.

*What reduces to Move 2*: associative skill retrieval, DreamCoder library learning, options and hierarchical macros, e-graph equality saturation, and cross-domain structural analogy (`g ∘ φ = φ ∘ f`).

## 3. Two Kernel Control Laws

All high-level self-preservation, exploration, repair, and resource-allocation control reduces without ad-hoc rule waterfalls to two kernel laws:

1. **Viability-Kernel Admissibility Gate**: an action `a` is admissible only if every `r`-plausible successor stays inside the discrete viability winning set `Win(G_viable)` enforced strictly above task costs by the Lexicographic-Pareto quantale `Q = ℕ_∞ ×_lex ℕ_∞^m`.
2. **Budget-Normalized Marginal Return Scheduling**: remaining compute budget `B` is allocated across search, active sensing, `P_DSL` splitting, and library consolidation by discrete marginal capability gain per unit resource `ΔI_B / ΔB`, triggering an immediate `k = 1` CEGAR `Split` on the first verified contradiction.

## 4. One Recursion Principle: Self-Application

Because an agent configuration `A = (q_G, T̂, L, Φ)` is itself a finite distinguishable discrete state, evolution and meta-learning require zero additional primitives. Lift the same structure onto meta-space:

- **Parameterized Meta-Problems `((A, D), G_{A,D})`**: meta-states pair an agent configuration `A` with an active training family `D`, meta-morphisms `Mor_meta` are deterministic structural edits (predicate transfer, combinator transfer, Plotkin anti-unification, policy steps, bloat pruning), and meta-cost `c_meta` explicitly accounts for the full evaluation expenditure `|D_eval| · B`.
- **Meta-Goal `G_{A,D}`**: verified promotion through the write-isolated and readout-isolated Evidence Boundary `(E, B)` (`1`-bit Blum-Hardt Ladder or fresh single-use holdout batch).

Three consequences follow immediately:

1. **Stepping-Stone Retention via Bitmask Pareto Frontier (`W ≥ 2`)**: scalar greedy search (`W = 1`) traps permanently on deceptive landscapes where intermediate abstractions have `ΔI_B = 0` before composition unlocks `ΔI_B > 0`. Maintaining a width-`W` non-dominated frontier over exact integer vectors `(solvedCount, negTotalSteps, negLibraryDL, solvedBitmask)` protects unique-bit specialists and zero-utility stepping stones with zero floating-point novelty scores.
2. **Anti-Stagnation via Integer Frontier Balance**: whenever all frontier agents saturate `D`, enumerate the next independently admissible challenge `P` minimizing exact integer frontier split imbalance:

```text
imbalance(P) = |2 · passCount(P) − |F_front||
```

selecting separating challenges with `0 < passCount(P) < |F_front|` rather than continuous probability estimates.
3. **Cross-Domain Ontology Expansion**: applying Move 1 (`Merge / Split`) and Plotkin anti-unification to morphisms `Mor` across distinct domains extracts shared equivariant skeletons `g ∘ φ = φ ∘ f` as reusable higher-order laws.

## 5. Explicit Scope and Impossibility Boundaries

Base v2 states its proved mathematical boundaries upfront without overclaiming:

1. **Adversarial Determinism Minimax Obstruction**: enforcing zero randomness incurs an irreducible minimax value gap and `Ω(T)` linear regret against a simulating adversary in simultaneous indivisible zero-sum games lacking pure saddle points (such as Matching Pennies), unless exogenous discrete entropy enters at the action-execution boundary. Determinism remains full-power in single-agent, cooperative, Stackelberg, and divisible-allocation domains.
2. **Levin `2^{DL_L}` Tractability Regime**: universal Levin search finds a verified solution `p*` within budget `B` only when `DL_L(p*) ≤ log_2(B / t(p*)) − 1`. Practical polynomial scaling across deep domains strictly requires an **Incremental Conditional-Complexity Bridge** along a curriculum `P_1, ..., P_m` where each stage satisfies `K(p_{i+1} | L_i) ≤ O(log B)`.
3. **Geometric Embedding Dimension Walls**: flat Tropical `L_∞` Yoneda tables suffer an exact linear lower bound `k · ⌊D⌋ ≥ n` on directed cycles `C_n` (solved in `k = 1` integer by modular/cyclic coordinates) and Matoušek's `Ω(n^{1/2})` `L_∞` lower bound on bounded-degree expander graphs (requiring hierarchical/factored quotients rather than flat global coordinate tables).
4. **Hard Complexity and Verification Walls**: polynomial-time discrete search cannot invert cryptographic one-way functions, decide arbitrary `EXPTIME` game trees without polynomial structure, or certify general `co-NP` universal non-existence without formal proofs (`V_0`) or sound white-box preimages.
5. **Discrete Contraction Impossibility**: on any separated `ℕ`-valued metric space containing unit-distance steps (`d_Z(z_1, z_2) = 1`), any strict contraction factor `L_F ∈ (0, 1)` forces `d_Z(F(z_1, a), F(z_2, a)) = 0`, collapsing connected components. Nontrivial contractive rollout bounds (`0 < L_F < 1`) require finite-domain rational scaling `ℚ_≥0` expressed via exact integer cross-multiplication (`q · d(F(x), F(y)) ≤ p · d(x, y)` with `0 ≤ p < q`).

## 6. Collapse Table

| Mechanism | Base v2 Reduction |
| --- | --- |
| BFS, Dijkstra, A*, Bidirectional, Levin | Morphism search in `S ⋊ M` with separated `(g_c + h_q)` and `DL_L` |
| Quasimetric Planning, Landmarks | Structured `Φ`: `[N][K]` forward/reverse landmarks, modular `(θ(y) − θ(x)) mod m`, integer max-plus nets |
| Noisy Sensing, Occlusion, Active Sensing | Spohn ranked beliefs `β ∈ [S, ℕ ∪ {∞}]` + contingent policy trees `π` |
| Representation Learning, JEPA, Causal States, CEGAR | Move 1 (`Coinductive Hopcroft Merge` + ascending-`DL` `P_DSL` `Split` on `q_G`) |
| DreamCoder, Options, Macros | Move 2a (`Plotkin Compose` via 2-competitive Ski-Rental + Kraft bloat tax) |
| E-Graphs, Compiler Optimization, Algebra | Move 2b (`Certified Equate` vs `Refutable Equate` on `L`) |
| Emotions, Self-Preservation, Exploration | Viability-Kernel Gate (`ℕ_∞ ×_lex ℕ_∞^m`) + `ΔI_B / ΔB` + `k = 1` split |
| Evolution, Quality-Diversity, Meta-Learning | Bitmask Pareto frontier (`W ≥ 2`) + `(q_G, T̂, L, Φ)` lifted onto `S_meta` |
| Anti-Goodhart and Anti-Overfitting Gate | Write-isolated and readout-isolated `(E, B)` (`1`-bit Blum-Hardt Ladder or fresh holdout) |
| Physical Reversible Realization | Optional clean-ancilla bijection `U_f(x, y) = (x, (y + f(x)) mod 3)` with Bennett pebbling metered in `B` |
