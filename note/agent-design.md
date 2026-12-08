# Design of an Evolvable Discrete Intelligent Agent

This specification defines `LinkAgent`, a strictly discrete, 100% deterministic intelligent agent implementing **Base v2** ([00-minimal-kernel.md](math/00-minimal-kernel.md)). Every component operates strictly in exact integers (`bigint` / `u32` / `u64`), exact reduced rationals (`ExactRatio`), and finite sets, with zero random numbers, zero PRNGs, zero floating-point continua, zero wall-clock budget gates, and zero domain-specific cheats.

## 1. Architecture Overview

```text
+-------------------------------------------------------------------------+
|  PROTECTED EVIDENCE BOUNDARY (write-isolated and readout-isolated)      |
|  - E(beta_0, pi, G) -> (falsified, residualCost, mdlBits)               |
|  - B = (B_steps, B_mem, B_dl) : Nat^3   unbypassable BigInt fuel meter  |
|  - Pure data-encoded candidate IR sandbox (immutable Map/Set snapshots) |
|  - 1-Bit Blum-Hardt Deterministic Ladder (promoted in {0, 1} at Delta)  |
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
|                                  P_DSL (relational, stencil, aggregate, |
|                                  temporal latch, XOR witness fallback)  |
|                                  Move 1: immediate k=1 Split +          |
|                                          coinductive Hopcroft Merge     |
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
|                                  modular (theta(y)-theta(x)) mod m +    |
|                                  integer 1-Lipschitz max-plus nets      |
|  5. Control Laws                 Law 1: Viability-Kernel Gate (Q_lex)   |
|                                  Law 2: Marginal Return Delta I_B / dB  |
+-------------------------------------------------------------------------+
```

## 2. Compositional Agent State Representation

An agent is fully specified by inspectable, serializable, content-addressed discrete structures. Zero hidden state, zero `predicateCatalog`, and zero hardcoded domain solution tables exist anywhere in the agent.

```ts
type DiscreteCost = { kind: 'finite'; value: bigint } | { kind: 'inf' }

type ExactRatio = { num: bigint; den: bigint } // reduced, den > 0n

// Lexicographic-Pareto cost: viabilityViolation strictly dominates taskCosts
interface LexParetoCost {
  readonly viabilityLoss: DiscreteCost
  readonly taskCosts: readonly DiscreteCost[]
}

// Spohn/Tropical cost-ranked belief: min_s beta(s) = 0n (Pow(S) at {0n, inf})
type RankedBelief = ReadonlyMap<bigint, DiscreteCost>

// Contingent Policy Tree Morphism (AND-OR hyperarrow)
type ContingentPolicyTree =
  | { readonly kind: 'stop' }
  | {
      readonly kind: 'branch'
      readonly actionId: string
      readonly branches: ReadonlyMap<string, ContingentPolicyTree>
    }

// Compositional Discrete Predicate Grammar P_DSL over raw Event streams
type PredicateExpr =
  | { readonly kind: 'eq'; readonly chA: number; readonly chB: number }
  | { readonly kind: 'lt'; readonly chA: number; readonly chB: number }
  | { readonly kind: 'const_eq'; readonly ch: number; readonly value: bigint }
  | { readonly kind: 'stencil'; readonly dx: number; readonly dy: number; readonly band: number; readonly value: bigint }
  | { readonly kind: 'aggregate_ge'; readonly band: number; readonly threshold: bigint }
  | { readonly kind: 'temporal_latch'; readonly inner: PredicateExpr; readonly window: number }
  | { readonly kind: 'not'; readonly inner: PredicateExpr }
  | { readonly kind: 'and'; readonly left: PredicateExpr; readonly right: PredicateExpr }
  | { readonly kind: 'xor'; readonly left: PredicateExpr; readonly right: PredicateExpr }

// Stratified Equate status: ONLY 'certified' permits operator deletion
type EquateTier = 'certified' | 'refutable_hint'

interface CombinatorEntry {
  readonly id: string
  readonly params: readonly string[]       // parameterized / recursive slots
  readonly bodyIr: readonly string[]       // pure data-encoded AST IR
  readonly execCost: bigint                // honest primitive execution cost
  readonly kraftBits: bigint               // integer prefix-free Kraft length
  readonly uses: bigint                    // verified empirical use count
  readonly seenTasks: bigint               // total corpus tasks seen (for p_use)
  readonly discoveryCost: bigint           // exact compute spent discovering it
  readonly equateTier?: EquateTier
  readonly canonicalEquivId?: string
}

interface StructuredQuasimetric {
  // Contiguous node-major [N][K] forward f_k(x) = d(a_k, x) and reverse g_k(x) = d(x, a_k)
  readonly forwardLandmarks: readonly (readonly DiscreteCost[])[]
  readonly reverseLandmarks: readonly (readonly DiscreteCost[])[]
  // Exact modular cyclic coordinates d_mod(x, y) = (theta(y) - theta(x)) mod m
  readonly cyclicModuli: readonly bigint[]
  readonly cyclicCoords: readonly (readonly bigint[])[]
}

interface MultiResourceBudget {
  readonly steps: bigint
  readonly memoryCells: bigint
  readonly maxDescriptionBits: bigint
}
```

### Why Every Component Is Necessary

1. **Factored Goal-Indexed Quotient `q_G` over `P_DSL`**: Scales linearly (`O(K · |Z_obj|)`) on multi-object scenes, avoids multi-goal collapse to `⊥`, and synthesizes relational/XOR/spatial/temporal predicates strictly from observable contradictions without hidden-state peeking.
2. **Explicit Abstract Model `T̂`**: Separates white-box sound unreachability certificates from black-box empirical transition tables and triggers immediate revision when `min_s β_tilde(s)` spikes under model surprise.
3. **Kraft-Valid Library `L`**: Enforces exact integer Kraft budget (`Σ 2^{W_bits − ℓ(e)} + 2^{W_bits − ℓ(⊥)} ≤ 2^{W_bits}`), keeps `c`-optimal search (`g_exec + h_q`) strictly separate from `DL_L`-guided Levin synthesis, and prevents 10-probe unsound operator deletion via Certified vs Refutable `Equate`.
4. **Structured Quasimetrics `Φ`**: Defeats both the `L_1` zero-curl obstruction and the flat tropical `C_n` `k · ⌊D⌋ ≥ n` wall (compressing `C_n` to `k = 1` integer via modular coordinates) while enabling `[N][K]` cache-local forward + reverse landmark bounds.

## 3. Write-Isolated and Readout-Isolated Protected Kernel

The Protected Kernel sits strictly outside `AgentState` and enforces five non-negotiable guarantees:

1. **Unbypassable Fuel-Metered Sandbox**: Candidate architectures are serialized into pure data-encoded IR and executed through a step-counting, memory-counting interpreter proxy enforcing `B = (B_steps, B_mem, B_dl)`. Agents never self-report `stepsUsed`, cannot touch host prototypes or globals, and never branch on wall-clock `performance.now()`.
2. **Deep Immutable Snapshot Cloning**: Snapshots clone `Map`, `Set`, and typed arrays recursively so zero mutable handles escape across the kernel boundary.
3. **Graded Discrete Evidence `E(β_0, π, G) → (falsified, residualCost, mdlBits)`**: Replays contingent policy trees `π` against ground-truth transitions, discrepancies, and constraints `C` (certifying `V = 1 ⇔ ¬falsified ∧ residualCost = 0`) and supports empirical Popperian falsification + held-out predictive `mdlBits` in non-oracle domains.
4. **Readout-Channel Isolation (1-Bit Blum-Hardt Deterministic Ladder)**: On a fixed held-out set `F_eval`, `ProtectedKernel` suppresses `candidateIB` and all per-task outcome bitmasks on rejected candidates, returning strictly `1` bit `promoted ∈ {0, 1}` when `Î_B(A'_t, F_eval) > Î_B(A_champ, F_eval) + Δ`. At most `K ≤ ⌊1 / Δ⌋` promotions occur across `T` adaptive rounds, bounding reachable adaptive transcripts by `(T + 1)^K` (Theorem 4.2 Part 3). Alternatively, an external generator supplies single-use disjoint procedural holdout batches `F_1, F_2, ...` retired immediately after one gate.
5. **Strict Monotone Promotion and Lossless Rollback**: Exact cross-multiplied `BigInt` ratio checks guarantee zero regression on `F_eval` and lossless restoration to `championDigest` on every failed or tampering candidate.

## 4. Object-Level Solving and Learning Loop

Given `(β_0, G, B)` in a deterministic, noisy, or partially observed environment:

1. **Spohn Ranked-Belief Filtering (`β`)**: After every action `a` and raw `Event` observation `o'`, update ranks via exact min-plus Viterbi relaxation normalized by Lawvere monus:
   - `β_tilde'(s') = λ(s', o') + min_s (β(s) + τ(s, a, s'))`
   - `β'(s') = β_tilde'(s') ∸ min_u β_tilde'(u)`
   Zero `∅`-collapse occurs under finite sensor discrepancies (`λ < ∞`), and exact `Pow(S)` is recovered identically when `τ, λ ∈ {0, ∞}`. Whenever `min_u β_tilde'(u)` exceeds expected fault threshold, flag a model anomaly on `T̂`.
2. **Two Kernel Control Laws**:
   - **Law 1 (Viability-Kernel Admissibility Gate)**: Filter every candidate action `a` through `Win(G_viable)` in Lexicographic-Pareto `Q = ℕ_∞ ×_lex ℕ_∞^m` across all `r`-plausible states `B_r(β)`, blocking irreversible viability loss without freezing on recoverable costs or narrow safe bridges.
   - **Law 2 (Budget-Normalized Marginal Return Scheduling)**: Allocate remaining `B` across planning, active sensing, `P_DSL` refinement, and consolidation by `ΔI_B / ΔB`.
3. **Certified Unreachability Gate (White-Box Only)**: When `T̂` is a certified white-box over-approximation and `h_Φ(q_G(B_r(β)), q_G(G)) = ∞`, certify concrete unreachability immediately. Under black-box empirical `T̂`, never treat missing edges as proof of unreachability.
4. **Contingent Policy Tree Search and Phase-Resumed Levin Synthesis**:
   - Run `c`-optimal AND-OR / A* / Bidirectional search ordered strictly by exact execution priority `(g_exec + h_Φ)` (never summing `DL_L` bits into execution cost), producing a `ContingentPolicyTree` `π` (`stop | branch(a, { o ↦ π_o })`) with `r`-plausible minimax cost `c_r(π)`.
   - When graph search hits its budget slice, invoke genuine phase-resumed Levin enumeration over prefix-free combinator programs `p ∈ L^*` ordered strictly by `(DL_L(p), steps)`.
5. **Move 1 (Immediate `k = 1` Compositional `Split` and Coinductive Hopcroft `Merge`)**:
   - On the very first concrete contradiction (`q_G(s_1) = q_G(s_2)` yet observed transitions, edge costs `w`, or goal outcomes disagree), enumerate `P_DSL` expressions in ascending integer `DL(p)` (with witness-pair relational/XOR fallback when unary channels have zero gain) and split the contradicting leaf immediately.
   - Periodically execute **top-down coinductive Hopcroft / Paige-Tarjan refinement** initialized from `(G, dom, w)` equivalence to collapse behaviorally isomorphic states (including paired 2-cycles) to the unique minimal weighted bisimulation `S / ∼_bisim`.
6. **Structured Quasimetric Update (`Φ`)**:
   - Update `[N][K]` forward and reverse landmark tables via exact integer Bellman relaxation (promoting high-error bottlenecks as new landmarks), fit discovered cyclic quotients into modular `(θ(y) − θ(x)) mod m` channels, and train integer `1`-Lipschitz max-plus layers strictly in `i32`/`u32`.
7. **Move 2 (Plotkin `Compose` via 2-Competitive Ski-Rental and Stratified `Equate`)**:
   - **Compose**: Mine recurring AST subtrees across verified solution trees via genuine Plotkin anti-unification into parameterized/recursive combinators. Promote a candidate combinator into `L` only when (a) cumulative missed savings reach `C_discover` (exact 2-competitive deterministic Ski-Rental threshold `k_buy = ⌈C_discover / Δc_use⌉`), (b) empirical frequency clears the full corpus non-use bloat floor `n_seen · Δc_use > (N_seen − n_seen) · Δc_bloat`, and (c) exact integer Kraft weights remain valid (`Σ 2^{W_bits − ℓ(e)} + 2^{W_bits − ℓ(⊥)} ≤ 2^{W_bits}`).
   - **Stratified Equate**: Run bounded exact-integer E-Graph congruence closure to install **Certified `Equate`** rewrites (safe to prune more expensive primitives). Any probe-inferred shortcut stays strictly tagged `refutable_hint`, never deletes primitives from `L`, and is evicted on its first counterexample.

## 5. Meta-Level Loop: Deterministic Evolution

Self-application lifts the identical discrete machinery onto `S_meta` with zero random mutations and zero PRNGs:

1. **Bitmask Pareto Frontier (`W ≥ 2`)**: Tracks champion `A*` (gated strictly by `ProtectedKernel`) alongside a bounded non-dominated frontier on training family `F_train` ordered by `(solvedCount, −totalSteps, −libraryDL, solvedBitmask)`. Any specialist solving a unique task bit survives automatically for cross-branch composition.
2. **Deterministic Meta-Morphisms (`Mor_meta`)**: Enumerates `transferPredicate`, `transferCombinator`, `plotkinAntiUnify`, `stepMetaPolicy`, and `pruneBloat` in canonical order, charging full evaluation work `|D_eval| · B` inside meta-cost `c_meta` and checking the Kraft and dispatch non-regression guard before accepting transfers.
3. **Deterministic Co-Evolution (`G(θ)`)**: Enumerates independently admissible challenges from bounded grid `Θ_B` (zero random seeds) into `F_train`, selecting separating challenges (`0 < passCount(P) < |ℱ_front|`) minimizing exact integer imbalance `|2 · passCount(P) − |ℱ_front||`. Held-out `F_eval` remains strictly untouched.
4. **Exact Integer `do`-Ablation Audit**: Before archiving any discovered capability `k`, runs controlled knockout `Δ_ko = solved(do(k = 1)) − solved(do(k = 0))` and unseen-domain knock-in `Δ_xfer`, discarding spurious passengers (`Δ_ko ≤ 0`).

## 6. Honest Equal-Budget Baselines and Formal Invariants

Every experimental evaluation compares `LinkAgent` against domain-agnostic, equal-budget baselines given identical training budgets and identical step meters:

- **`GreedySurfaceBaseline`**: searches using raw surface discrepancy `d_S` with equal training and step budget.
- **`SymmetricL1Baseline`**: searches using symmetric/additive `L_1` potential heuristics (exposing the Zero-Curl Obstruction on cyclic domains cleanly without strawman caricatures).
- **Ablation Mutants**: identical `LinkAgent` with individual Base v2 components surgically disabled (`do(P_DSL_split = off)`, `do(hopcroft_merge = off)`, `do(spohn_belief = off)`, `do(contingent_tree = off)`, `do(ski_rental = off)`, `do(ladder_isolation = off)`).

All foundational invariants (Lawvere-Yoneda exact monus, `L_1` zero-curl, Tropical `L_∞` and `C_n` `k · ⌊D⌋ ≥ n`, Spohn ranked beliefs, contingent policy trees, guarded `Cost32` arithmetic, coinductive Hopcroft bisimulation, acyclic multi-macro DAG + Kraft tax, integer E-Graph soundness, Bitmask Pareto dominance, adaptive NFL, non-interference + holdout-overfitting obstruction, rational cross-multiplied contraction, clean-ancilla ternary reversibility, and the Adversarial Determinism Minimax Obstruction) are machine-checked in pure constructive Lean `4.35.0` (`0 sorry`, `0 Classical.choice`, `0` custom axioms) under `code/proof/Link/`.
