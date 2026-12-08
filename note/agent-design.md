# Design of an Evolvable Discrete Intelligent Agent

This specification defines `LinkAgent`, a strictly discrete, 100% deterministic intelligent agent implementing **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)). Every component operates strictly in exact integers (`bigint` / `u32` / `u64`), exact reduced rationals (`ExactRatio`), and finite sets, with zero random numbers, zero PRNGs, zero floating-point continua, zero wall-clock budget gates, and zero domain-specific cheats.

## 1. Architecture Overview

```text
+-------------------------------------------------------------------------+
|  PROTECTED EVIDENCE BOUNDARY (write-isolated and readout-isolated)      |
|  - E(beta_0, pi, G) -> (falsified, residualCost, mdlBits)               |
|  - B = (maxSteps, maxMemoryUnits, maxDescriptionBits) : Nat^3           |
|  - Formal pure-IR metered VM / cooperative TS #private + fuel proxy     |
|  - 1-Bit Blum-Hardt Deterministic Ladder (promoted in {0, 1} at > Delta) |
|    OR single-use disjoint procedural holdout batches F_1, F_2, ...      |
|  - championDigest : Digest              lossless rollback anchor        |
+------------------------------------+------------------------------------+
                                     | 1-bit ladder / rollback gate
                                     v
+-------------------------------------------------------------------------+
|  META-FRONTIER (Self-Application on S_meta, width W >= 2, zero PRNG)    |
|  - Champion A*   : strictly monotone held-out I_B(A*, F_eval)           |
|  - Frontier P    : Bitmask Pareto non-dominated stepping stones         |
|                    (solvedCount, -totalSteps, -libraryDL, solvedMask)   |
|  - Meta-Morphisms Mor_meta (metered including |D_eval| * B):            |
|      transferPredicate | transferCombinator | plotkinAntiUnify |        |
|      stepMetaPolicy    | pruneBloat                                     |
|  - Co-Evolution  : deterministic G(theta) minimizing integer imbalance  |
|                    |2 * passCount(P) - |F_front|| on F_train            |
|  - Causal Audit  : exact integer do-ablation Delta_ko and Delta_xfer    |
+------------------------------------+------------------------------------+
                                     | runs deterministic object cycle
                                     v
+-------------------------------------------------------------------------+
|  COMPOSITIONAL AGENT STATE A = (q_G, T_hat, L, Phi, pi_meta)            |
|                                                                         |
|  1. q_G : S -> Z_1 x ... x Z_m   factored goal-indexed quotient over    |
|                                  P_DSL (eq/lt const/channels, xor_eq,   |
|                                  mod_sum_eq, stencil_sum_eq, latch)     |
|                                  Move 1: immediate k=1 Split +          |
|                                          coinductive Moore Merge        |
|  2. T_hat : Z x M -> (Z, tau, w) explicit abstract transition model     |
|                                  (white-box sound vs black-box empirical|
|                                  with min-rank anomaly revision)        |
|  3. L <= M                       Kraft-valid parameterized/recursive    |
|                                  combinator library                     |
|                                  Move 2: Plotkin Compose (2-competitive |
|                                          Ski-Rental + bloat tax) +      |
|                                          Stratified Certified vs        |
|                                          Refutable Equate               |
|  4. Phi                          [N][K] forward+reverse landmarks +     |
|                                  modular (theta(y)-theta(x)) mod m      |
|                                  (planned: integer 1-Lip max-plus nets) |
|  5. Control Laws                 Law 1: Viability-Kernel Gate (Q_viable)|
|                                  Law 2: Marginal Return Delta I_B / dB  |
+-------------------------------------------------------------------------+
```

## 2. Compositional Agent State Representation

An agent is fully specified by inspectable, serializable, content-addressed discrete structures aligned directly with `code/base/minimal-kernel.ts` and `code/abstract/egraph-and-library.ts`. Zero hidden state, zero `predicateCatalog`, and zero hardcoded domain solution tables exist anywhere in the agent.

```ts
type DiscreteCost = { readonly kind: 'finite'; readonly value: bigint } | { readonly kind: 'inf' }

interface ExactRatio {
  readonly num: bigint
  readonly den: bigint // reduced, den > 0n
}

// Viability-collapsed Lexicographic-Pareto cost in Q_viable = (N x_lex N_inf^m) u {T}:
// makeLexParetoCost collapses viability === inf identically to absorbing top T,
// and paretoAntichainMin maintains minimal Pareto antichains in P_up(Q_viable).
interface LexParetoCost {
  readonly viability: DiscreteCost
  readonly objectives: readonly DiscreteCost[]
}

// Spohn/Tropical cost-ranked belief in [S_disc, Cost]:
// guarded normalization returns empty (all inf) when rawMin === inf, recovering Pow(S) at {0n, inf}.
declare class RankedBelief<S> {
  readonly ranks: ReadonlyMap<string, DiscreteCost>
  plausibleCut(maxRank: DiscreteCost): FiniteBeliefSet<S>
  stepWithDiscrepancy<A, O>(
    action: A,
    transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[],
    observation: O,
    obsCost: (state: S, obs: O) => DiscreteCost,
    maxRetainedRank?: DiscreteCost,
  ): RankedBeliefUpdateResult<S>
}

// Contingent Policy Tree Morphism (AND-OR hyperarrow)
type ContingentPolicyTree<A, O> =
  | { readonly kind: 'stop' }
  | {
      readonly kind: 'branch'
      readonly action: A
      readonly branches: ReadonlyMap<string, ContingentPolicyTree<A, O>>
      readonly observations?: ReadonlyMap<string, O>
    }

// Compositional Discrete Predicate Grammar P_DSL over ObservableEventTrace (code/base/minimal-kernel.ts).
// Primitive inequalities use strict `<` (`lt_const`, `lt_channels`), while `!=` and `>=` compose via `not`.
// The separate executable E-Graph IR (`Expr` in code/abstract/egraph-and-library.ts) supports both
// strict (`lt`, `gt`) and non-strict (`lte`, `gte`) integer comparisons.
type DiscretePredicateAst =
  | { readonly kind: 'eq_const'; readonly channel: number; readonly value: bigint }
  | { readonly kind: 'lt_const'; readonly channel: number; readonly value: bigint }
  | { readonly kind: 'eq_channels'; readonly left: number; readonly right: number }
  | { readonly kind: 'lt_channels'; readonly left: number; readonly right: number }
  | { readonly kind: 'xor_eq'; readonly left: number; readonly right: number; readonly value: bigint }
  | {
      readonly kind: 'mod_sum_eq'
      readonly left: number
      readonly right: number
      readonly modulus: bigint
      readonly remainder: bigint
    }
  | { readonly kind: 'stencil_sum_eq'; readonly indices: readonly number[]; readonly target: bigint }
  | { readonly kind: 'window_sum_eq'; readonly startChannel: number; readonly windowLength: number; readonly target: bigint }
  | { readonly kind: 'aggregate_ge'; readonly startChannel: number; readonly length: number; readonly threshold: bigint }
  | {
      readonly kind: 'temporal_latch'
      readonly setAction: string
      readonly setChannel: number
      readonly setValue: bigint
      readonly resetAction?: string
    }
  | { readonly kind: 'not'; readonly inner: DiscretePredicateAst }
  | { readonly kind: 'and'; readonly left: DiscretePredicateAst; readonly right: DiscretePredicateAst }

// Stratified Equate: Certified rewrites live directly inside MorphismLibrary via equateMorphism,
// while probe-inferred shortcuts stay strictly in HypothesizedShortcut and never delete primitives.
interface HypothesizedShortcut<S, A> {
  readonly id: string
  readonly targetName: string
  readonly shortcut: DiscreteMorphism<S, A>
  readonly probesVerified: bigint
  readonly invalidated: boolean
  readonly counterexampleKey: string | null
}

// Implemented Structured Quasimetrics Phi (code/base/minimal-kernel.ts):
// TropicalLandmarkQuasimetric ([N][K] forwardTable + reverseTable) fused with
// CyclicCoordQuasimetric ((theta(y) - theta(x)) mod m). Integer max-plus networks are planned.
interface StructuredQuasimetricTables {
  readonly forwardTable: readonly (readonly DiscreteCost[])[]
  readonly reverseTable: readonly (readonly DiscreteCost[])[]
  readonly cyclicCoords: readonly CyclicCoordQuasimetric[]
}

interface MultiResourceBudget {
  readonly maxSteps: bigint
  readonly maxMemoryUnits: bigint
  readonly maxDescriptionBits: bigint
}
```

### Why Every Component Is Necessary

1. **Factored Goal-Indexed Quotient `q_G` over `P_DSL`**: Scales linearly (`O(K · |Z_obj|)`) on multi-object scenes, avoids multi-goal collapse to `⊥`, matches `S / ∼_{bisim, G}` if and only if `∼_{bisim, G}` is a product equivalence relation `(∏_j ∼_j)|_S` with context-independent slot equivalence (falling back cleanly to joint relational `DiscretePredicateAst` terms like `xor_eq` on coupled channels), and synthesizes predicates strictly from observable contradictions without hidden-state peeking.
2. **Explicit Abstract Model `T̂`**: Separates white-box sound unreachability certificates from black-box empirical transition tables and triggers immediate revision when `min_u β̃'(u)` spikes under model surprise.
3. **Kraft-Valid Library `L`**: Enforces exact integer Kraft budget (`Σ 2^{W_bits − ℓ(e)} + 2^{W_bits − ℓ(⊥)} ≤ 2^{W_bits}`), keeps `c`-optimal search (`g_exec + h_q`) strictly separate from `DL_L`-guided Levin synthesis, and prevents 10-probe unsound operator deletion via Certified vs Refutable `Equate`.
4. **Structured Quasimetrics `Φ`**: Defeats both the `L_1` zero-curl obstruction and the flat tropical `C_n` `k · ⌊D⌋ ≥ n` wall (compressing `C_n` to `k = 1` integer via `CyclicCoordQuasimetric`) while enabling `[N][K]` cache-local forward + reverse landmark bounds via `TropicalLandmarkQuasimetric`.

## 3. Write-Isolated and Readout-Isolated Protected Kernel

The Protected Kernel sits strictly outside `AgentState` and enforces five explicit guarantees while stating its execution-isolation boundary honestly:

1. **Layered Isolation and Fuel Metering**: In the formal specification (Axiom `L5`), candidate architectures execute as pure data-encoded IR (`DiscreteCandidateIr` / `Expr`) inside a fuel-metered and memory-metered VM with zero host write handles enforcing `B = (maxSteps, maxMemoryUnits, maxDescriptionBits)`. In the reference TypeScript implementation (`ImmutableBoundary` and `ProtectedKernel`), cooperative same-realm `DiscreteAgent<S, A>` closures execute against `#private` verifier fields, frozen inputs, and `createFuelMeteredStep` transition metering (charging every `problem.step` call and rejecting `FORBIDDEN_TAMPER_KEYS` with zero wall-clock gating). Defending against adversarial untrusted JavaScript or native closures (such as infinite local loops that never invoke `problem.step` or host prototype tampering) requires an out-of-process WASM or OS/VM sandbox outside the library core.
2. **Deep Immutable Snapshot Cloning**: `deepImmutableSnapshot` clones `Map`, `Set`, arrays, and plain objects recursively so zero mutable handles escape across the kernel boundary.
3. **Graded Discrete Evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)`**: Replays contingent policy trees `π` against ground-truth transitions, discrepancies, and constraints `C` (certifying `V = 1 ⇔ ¬falsified ∧ residualCost = 0`) and supports empirical Popperian falsification + held-out predictive `mdlBits` in non-oracle domains.
4. **Readout-Channel Isolation (1-Bit Blum-Hardt Deterministic Ladder)**: On a fixed i.i.d. held-out set `F_eval` with `A_0`-independence and stateless per-instance evaluation, `ProtectedKernel` and `ImmutableBoundary` suppress `candidateIB` and all per-task outcome bitmasks on rejected candidates, returning strictly `1` bit `promoted ∈ {0, 1}` when `Î_B(A'_t, F_eval) > Î_B(A_champ, F_eval) + Δ` for fixed `Δ > 0` (matching `Link.RecursiveKernel`, `ImmutableBoundary`, and `ProtectedKernel` strict `ratioGt`, while integer-count Rust and browser harnesses using `>=` with integer `ladder_margin = 1` enforce strict improvement by at least `1` solved task). At most `K ≤ ⌊1 / Δ⌋` promotions occur across `T` adaptive rounds, bounding reachable adaptive transcripts by `(T + 1)^K` (Theorem 4.2 Part 3). Alternatively, an external generator supplies single-use disjoint procedural holdout batches `F_1, F_2, ...` retired immediately after one gate.
5. **Strict Monotone Promotion and Lossless Rollback**: Exact cross-multiplied `BigInt` ratio checks guarantee zero regression on `F_eval` and lossless restoration to `championDigest` on every failed or tampering candidate.

## 4. Object-Level Solving and Learning Loop

Given `(β_0, G, B)` in a deterministic, noisy, or partially observed environment:

1. **Spohn Ranked-Belief Filtering (`β ∈ [S_disc, Cost]`)**: After every action `a` and raw `Event` observation `o'`, update ranks via exact min-plus Viterbi relaxation with guarded Lawvere monus normalization:
   - `β̃'(s') = λ(s', a, o') + min_s (β(s) + τ(s, a, s'))`
   - `m = min_u β̃'(u)`
   - `β'(s') = ∞` if `m = ∞`, else `β̃'(s') ∸ m`
   Zero `∅`-collapse occurs under finite sensor discrepancies (`λ < ∞`), and exact `Pow(S)` (including `∅`) is recovered identically when `β, τ, λ ∈ {0, ∞}`. Whenever `m` exceeds expected fault threshold, flag a model anomaly on `T̂`.
2. **Two Kernel Control Laws**:
   - **Law 1 (Viability-Kernel Admissibility Gate)**: Filter every candidate action `a` through `Win(G_viable)` (state space) or `Win_bel(G_viable)` (belief space) in viability-collapsed `Q_viable = (ℕ ×_lex ℕ_∞^m) ∪ {⊤}` (and minimal Pareto antichains `𝒫_↑(Q_viable)` for multi-objective planning), blocking irreversible viability loss without freezing on recoverable costs or narrow safe bridges.
   - **Law 2 (Budget-Normalized Marginal Return Scheduling)**: Allocate remaining `B` across planning, active sensing, `P_DSL` refinement, and consolidation by `ΔI_B / ΔB`.
3. **Certified Unreachability Gate (White-Box Only)**: When `T̂` is a certified white-box over-approximation and `h_Φ(q_G(B_r(β)), q_G(G)) = ∞`, certify concrete unreachability immediately. Under black-box empirical `T̂`, never treat missing edges as proof of unreachability.
4. **Contingent Policy Tree Search and Phase-Resumed Levin Synthesis**:
   - Run `c`-optimal AND-OR / A* / Bidirectional search ordered strictly by exact execution priority `(g_exec + h_Φ)` (never summing `DL_L` bits into execution cost), producing a `ContingentPolicyTree` `π` (`stop | branch(a, { o ↦ π_o })`) with non-vacuous `r`-plausible minimax cost `c_r(π, β)` evaluated over unnormalized `B_r(β̃'_o) ≠ ∅` (returning `∞` on empty beliefs, empty observation sets, or `s ∈ B_r(β)` lacking an admissible `≤ r`-plausible continuation under `a`).
   - When graph search hits its budget slice, invoke phase-resumed Levin enumeration ordered strictly by `(DL_L(p), steps)` (enumerating open-loop/iterative `LevinProgramAst` programs in `code/search/portfolio.ts`, with full Turing-expressive `Expr` enumeration as a planned extension).
5. **Move 1 (Immediate `k = 1` Compositional `Split` and Coinductive Moore `Merge`)**:
   - On the very first concrete contradiction (`q_G(s_1) = q_G(s_2)` yet observed transitions, edge costs `w`, or goal outcomes disagree), enumerate `DiscretePredicateAst` expressions in ascending integer `DL(p)` (with witness-pair relational/XOR fallback when unary channels have zero gain) and split the contradicting leaf immediately.
   - Periodically execute **top-down coinductive Moore partition refinement** (`O(|M||S|^2)`, producing the exact same unique coarsest greatest fixed point as Hopcroft / Paige-Tarjan `O(|M||S| log |S|)`) initialized from `(G, dom, w)` equivalence to collapse behaviorally isomorphic states (including paired 2-cycles) to the unique minimal weighted bisimulation `S / ∼_bisim`.
6. **Structured Quasimetric Update (`Φ`)**:
   - Update `[N][K]` forward and reverse landmark tables via exact integer Bellman relaxation (promoting high-error bottlenecks as new landmarks) and fit discovered cyclic quotients into modular `(θ(y) − θ(x)) mod m` channels (`CyclicCoordQuasimetric`), with pure-integer `1`-Lipschitz max-plus tropical networks tracked as a planned extension.
7. **Move 2 (Plotkin `Compose` via 2-Competitive Ski-Rental and Stratified `Equate`)**:
   - **Compose**: Mine recurring AST subtrees across verified solution trees via genuine Plotkin anti-unification into parameterized/recursive combinators. Promote a candidate combinator into `L` only when (a) cumulative missed savings reach `C_discover` (exact `(2 − 1 / C_discover)`-bounded deterministic Ski-Rental threshold `k_buy = ⌈C_discover / Δc_use⌉`), (b) empirical frequency clears the full corpus non-use bloat floor `n_seen · Δc_use > (N_seen − n_seen) · Δc_bloat`, and (c) exact integer Kraft weights remain valid (`Σ 2^{W_bits − ℓ(e)} + 2^{W_bits − ℓ(⊥)} ≤ 2^{W_bits}`).
   - **Stratified Equate**: Run bounded exact-integer E-Graph congruence closure to install **Certified `Equate`** rewrites (safe to prune more expensive primitives). Any probe-inferred shortcut stays strictly inside `HypothesizedShortcut`, never deletes primitives from `L`, and is evicted on its first counterexample.

## 5. Meta-Level Loop: Deterministic Evolution

Self-application lifts the identical discrete machinery onto `S_meta` with zero random mutations and zero PRNGs:

1. **Bitmask Pareto Frontier (`W ≥ 2`)**: Tracks champion `A*` (gated strictly by `ProtectedKernel`) alongside a bounded non-dominated frontier on training family `F_train` ordered by `(solvedCount, −totalSteps, −libraryDL, solvedBitmask)`. Any specialist solving a unique task bit survives automatically for cross-branch composition.
2. **Deterministic Meta-Morphisms (`Mor_meta`)**: Enumerates `transferPredicate`, `transferCombinator`, `plotkinAntiUnify`, `stepMetaPolicy`, and `pruneBloat` in canonical order, charging full evaluation work `|D_eval| · B` inside meta-cost `c_meta` and checking both transfer adequacy and the Kraft and dispatch non-regression guard before accepting transfers.
3. **Deterministic Co-Evolution (`G(θ)`)**: Enumerates independently admissible challenges from bounded grid `Θ_B` (zero random seeds) into `F_train`, selecting separating challenges (`0 < passCount(P) < |ℱ_front|`) minimizing exact integer imbalance `|2 · passCount(P) − |ℱ_front||`. Held-out `F_eval` remains strictly untouched.
4. **Exact Integer `do`-Ablation Audit**: Before archiving any discovered capability `k`, runs controlled knockout `Δ_ko = solved(do(k = 1)) − solved(do(k = 0))` and unseen-domain knock-in `Δ_xfer`, discarding spurious passengers (`Δ_ko ≤ 0`).

## 6. Equal-Budget Baselines and Formal Invariants

Every experimental evaluation compares `LinkAgent` against domain-agnostic baselines given matched per-task fuel budgets, matched `F_train` access, and identical step meters:

- **`GreedySurfaceBaseline`**: searches using raw surface discrepancy `d_S` with matched per-task fuel budget and `F_train` access.
- **`SymmetricL1Baseline`**: searches using symmetric/additive `L_1` potential heuristics (exposing the Zero-Curl Obstruction on cyclic domains cleanly without strawman caricatures).
- **Ablation Mutants**: identical `LinkAgent` with individual Base v2 components surgically disabled (`do(P_DSL_split = off)`, `do(moore_merge = off)`, `do(spohn_belief = off)`, `do(contingent_tree = off)`, `do(ski_rental = off)`, `do(ladder_isolation = off)`).

All foundational finite invariants are machine-checked in pure constructive Lean `4.35.0` (`0 sorry`, `0 Classical.choice`, `0 native_decide`, `0` custom axioms) under `code/proof/Link/` and tracked dynamically in [master-closure-ledger.md](master-closure-ledger.md).
