# Design of an Evolvable Discrete Intelligent Agent (`LinkAgent`)

This specification defines a complete, minimal, strictly discrete, 100% deterministic intelligent agent capable of learning, abstracting, self-auditing, and evolving across unseen problem families with zero random numbers, zero PRNGs, zero floating-point continua, and zero neural or substrate assumptions.

Every component is a direct realization of the [Minimal Kernel](math/00-minimal-kernel.md) (`3` primitive structures, `2` dual moves, `1` recursion principle) and inherits the constructive Lean `4.35.0` safety and soundness invariants in [`code/proof/Link/`](../code/proof/Link/).

## 1. Architecture Overview

```text
+-----------------------------------------------------------------------+
|  PROTECTED EXTERNAL KERNEL (immutable, write-isolated from all agents)|
|  - verify(s, gamma, G) -> {0, 1}   ground-truth path & goal oracle    |
|  - budget : Nat                    exact deterministic step meter     |
|  - evalSuite : FiniteList<Problem> disjoint held-out problem families |
|  - championHash : Digest           lossless rollback anchor           |
+-----------------------------------+-----------------------------------+
                                    | read-only evaluation & rollback
                                    v
+-----------------------------------------------------------------------+
|  META-FRONTIER (Self-Application on S_meta, width W >= 2, zero PRNG)  |
|  - Champion A*   : strictly monotone held-out I_B(A*, F_eval)         |
|  - Frontier P    : Pareto non-dominated stepping stones               |
|                    (solved, -steps, -libraryDL, solvedBitmask)        |
|  - Structural Edits Mor_meta:                                         |
|      transferPredicate | transferMacro | antiUnify | stepPolicy |     |
|      pruneBloat                                                       |
|  - Co-Evolution  : enumerate next distinguishing challenge (A_i != A_j)|
|  - Causal Audit  : exact integer do-ablation Delta = solved(1)-solved(0)|
+-----------------------------------+-----------------------------------+
                                    | runs deterministic object cycle
                                    v
+-----------------------------------------------------------------------+
|  AGENT STATE A = (quotient, library, potentials, policy)              |
|                                                                       |
|  1. quotient   q : S -> Z      decision tree of discrete predicates   |
|                                Move 1: Split on V-counterexample      |
|                                        Merge via exact bisimulation   |
|  2. library    L <= Mor        primitive ops + macros + e-graph terms |
|                                Move 2: Compose on BigInt break-even   |
|                                        Equate lower exec_cost paths   |
|  3. potentials F : Z -> Cost^k discrete tropical L_inf Yoneda duals   |
|                                h(x,y) = max_i (f_i(q(y)) -_m f_i(q(x)))|
|  4. policy     pi_meta         (frontierWidth, maxMacroLen,           |
|                                 breakEvenHorizon, searchSchedule)     |
+-----------------------------------------------------------------------+
```

## 2. Minimal Agent Representation (`AgentState`)

An agent is fully specified by four finite, serializable, content-addressed discrete structures. Nothing hidden exists outside this record.

```ts
type DiscreteCost = { kind: 'finite'; value: bigint } | { kind: 'inf' }

type ExactRatio = { num: bigint; den: bigint } // reduced, den > 0

interface PredicateNode {
  readonly id: string
  readonly kind: 'leaf' | 'branch'
  readonly classId?: number
  readonly predicateId?: string       // decidable S -> boolean
  readonly onFalse?: PredicateNode
  readonly onTrue?: PredicateNode
}

interface MorphismEntry {
  readonly id: string
  readonly ops: readonly string[]     // primitive expansion (never hidden)
  readonly execCost: bigint           // true primitive execution cost c(gamma)
  readonly dlCost: bigint             // library description length DL_L(gamma)
  readonly uses: bigint               // verified recurrence count
  readonly discoveryCost: bigint      // exact compute spent discovering it
  readonly canonicalEquivId?: string  // e-graph equivalence class representative
}

interface TropicalPotentialTable {
  // Exact discrete 1-Lipschitz potentials f_i : Z -> DiscreteCost.
  // Tropical L_inf monus h(x, y) = max_i (f_i(q(y)) monus f_i(q(x)))
  // avoids the L_1 Zero-Curl Obstruction (Theorem 1.2) and handles
  // unreachable Cost.inf states exactly (Theorem 1.1 and 1.3).
  readonly channels: readonly ReadonlyMap<number, DiscreteCost>[]
}

type SearchSchedule =
  | 'astar_then_levin'
  | 'bidirectional_then_astar'
  | 'and_or_then_astar'

interface MetaPolicy {
  readonly frontierWidth: number      // W >= 2 preserves stepping stones
  readonly maxMacroLength: number     // bounded compositional depth
  readonly breakEvenHorizon: bigint   // amortization window n
  readonly searchSchedule: SearchSchedule
}

interface AgentState {
  readonly id: string
  readonly generation: number
  readonly parentIds: readonly string[]
  readonly quotient: PredicateNode
  readonly library: readonly MorphismEntry[]
  readonly potentials: TropicalPotentialTable
  readonly policy: MetaPolicy
}
```

### Why These Four Fields Are Both Necessary and Minimal

1. **`quotient` (`q: S -> Z`)**: Encodes every distinction the agent perceives. Starting from a single undifferentiated leaf, every verified contradiction splits one leaf (`≤ |S| - 1` splits on finite `S`), and periodic Hopcroft-style refinement merges behaviorally identical leaves back to the unique minimal quotient `S / ∼_bisim`.
2. **`library` (`L`)**: Separates true execution cost `execCost` from search/description cost `dlCost`. Pure macro composition (`Compose`) shrinks `dlCost` and planning depth while leaving `execCost` strictly honest; equational rewriting (`Equate`) discovers cheaper equivalent sequences (`execCost' < execCost`).
3. **`potentials` (`F`)**: Uses discrete tropical `L_∞` max-monus over `ℕ ∪ {∞}` rather than additive `L₁` sums. By the Additive `L₁` Zero-Curl Obstruction, `L₁` sums fail on every directed `n`-cycle (`n ≥ 3`), whereas discrete tropical `L_∞` Yoneda potentials achieve exact `0`-error isometry on every finite directed problem space including `∞` unreachable states.
4. **`policy` (`pi_meta`)**: Exposes the agent's own search and abstraction parameters as finite discrete state, making the solver loop itself an editable object under self-application.

## 3. Immutable Protected Kernel (`ProtectedKernel`)

The kernel sits strictly outside `AgentState` and exposes zero write handles to any agent:

- **Sound Verifier `V(s, gamma, G) -> boolean`**: Replays every primitive operation in `gamma.ops` against ground-truth transitions and constraints `C`, verifying `G(end) === true`.
- **Exact Step Meter `B: bigint`**: Counts every state expansion, predicate evaluation, and verification check deterministically. Wall-clock timestamps never alter control flow or scoring.
- **Disjoint Held-Out Family `F_eval`**: A finite, deterministically enumerated set of unseen problem instances producing exact reduced rational capability:

```text
I_B(A, F_eval) = |{ P in F_eval | A solves P within B steps with V = 1 }| / |F_eval|
```

- **Strict Monotone Promotion and Rollback**: Candidate `A'` replaces champion `A*` if and only if `I_B(A', F_eval) > I_B(A*, F_eval)` (exact cross-multiplied `BigInt` comparison `num' * den > num * den'`) with zero invariant regressions. Every failing or tampering candidate rolls back losslessly to `championHash`.

## 4. Object-Level Loop: Solving and Learning (`solveAndLearn`)

Under partial observation, the agent tracks an exact finite consistent belief set `b ⊆ S` (`Pow(S)`) updated deterministically by observation filtering (`b' = { T(s, a) | s in b, obs(T(s, a)) = o }`), with zero probabilities or hidden dice.

Given `(b_0, G, B)`:

1. **Certified Unreachability Gate**: Evaluate `h_0 = tropicalDist(F, q(b_0), q(G))`. If `h_0 = inf` under a verified `1`-Lipschitz potential table, terminate immediately with certified `unreachable`.
2. **Deterministic Guided Search**: Run `policy.searchSchedule` over `library` with canonical tie-breaking `(g_exec + h_∞, dl_L, lex_id)` under strict step budget `B`. If guided search exhausts its slice without solving, fall back to bounded deterministic Levin enumeration over `L^*` ordered by `dl_L(gamma) + steps`.
3. **Independent Verification**: Pass candidate `gamma` to `V(b_0, gamma, G)`.
4. **Move 1 (Counterexample Splitting and Bisimulation Merging on `q`)**:
   - If `gamma` succeeds in quotient space `Z` yet fails concrete `V`, locate the earliest diverging step `(s_k, a_k)` where `q(s_k) = q(s'_k)` yet transitions or goals disagree.
   - Deterministically iterate candidate predicates in canonical description-length order and install the shortest separating predicate at that leaf (`Split`), then re-plan within remaining budget.
   - After every batch of solved tasks, run deterministic partition coarsening (`Merge`) to collapse behaviorally equivalent leaves without increasing contradictions.
5. **Exact Discrete Tropical Potential Relaxation (`F`)**:
   - For every observed quotient transition `(z, z', c)`, enforce exact integer `1`-Lipschitz constraints `f_i(z') ≤ f_i(z) + c` via deterministic integer Bellman relaxation (`f_i(z') <- min(f_i(z'), f_i(z) + c)`), initializing new channels anchored at discovered goal classes (`f_g(g) = 0`, all others `inf`, relaxed backward). Zero floats, zero learning rates, zero stochastic gradients.
6. **Move 2 (E-Graph Equating and Break-Even Macro Composition on `L`)**:
   - **Equate**: Hash-cons verified operator sequences by their observed transition signature on `Z`; whenever two sequences induce identical transitions across all observed contexts, keep the strictly lower `execCost` representative as canonical.
   - **Compose**: Enumerate recurring contiguous sub-sequences `m = a_k ∘ ... ∘ a_1` (`2 ≤ k ≤ policy.maxMacroLength`). Promote `m` into `L` strictly when exact `BigInt` break-even holds (`discoveryCost < uses * (baseCost - reuseCost)`) and extended integer MDL (`DL(L) + sum DL(p_i | L) + branchPenalty(L)`) strictly decreases.

## 5. Meta-Level Loop: Deterministic Evolution (`evolveGeneration`)

Evolution applies the exact same discrete problem-solving calculus to `S_meta` (the space of `AgentState` values) with **zero random mutations and zero PRNGs**.

### 5.1 Dual-Layer Memory: Champion + Bitmask Pareto Frontier

- **`champion`**: Single best `AgentState` ranked strictly by held-out `I_B(A, F_eval)`. Never regresses.
- **`frontier` (bounded size `W = policy.frontierWidth ≥ 2`)**: Keeps every candidate `A` that is Pareto non-dominated under the exact integer vector:

```text
profile(A) = (
  solvedCount : bigint,          // maximize
  negTotalSteps : bigint,        // maximize (minimize search work)
  negLibraryDL : bigint,         // maximize (minimize complexity)
  solvedBitmask : bigint         // exact bitset of solved tasks (specialist protection)
)
```

Whenever two agents solve distinct subsets (`(maskA & ~maskB) != 0n` and `(maskB & ~maskA) != 0n`), neither dominates the other. This automatically protects zero-immediate-gain stepping stones and domain specialists without arbitrary floating-point novelty weights.

### 5.2 Deterministic Structural Meta-Morphisms (`Mor_meta`)

Each generation deterministically enumerates structural child agents from the current frontier in canonical order:

1. **`transferPredicate(A_i, A_j)`**: Grafts a separating predicate present in `A_i.quotient` and missing in `A_j.quotient` (horizontal cross-branch transfer).
2. **`transferMorphism(A_i, A_j)`**: Imports a high-amortization macro or e-graph shortcut from `A_i.library` into `A_j.library` and checks break-even.
3. **`antiUnifySkeleton(A_i, A_j)`**: Compares verified solution traces across distinct solved task families, extracts their structural anti-unification (`g ∘ φ = φ ∘ f`), and installs the generalized operator template.
4. **`stepMetaPolicy(A_i)`**: Deterministically generates immediate neighbors of `A_i.policy` (`frontierWidth ± 1`, `maxMacroLength ± 1`, next `SearchSchedule`).
5. **`pruneLowestAmortization(A_i)`**: Removes the single weakest macro in `A_i.library` to eliminate branching bloat.

### 5.3 Anti-Stagnation Co-Evolution (`expandCurriculum`)

Whenever all frontier agents saturate the current training curriculum `F_train` or two distinct branches tie (`solvedBitmask(A_i) === solvedBitmask(A_j)`):

- Deterministically enumerate the next parameterized problem-family specification `(familyKind, scale, constraintLevel, observationMask)` in canonical complexity order.
- Accept a new challenge `P_new` into `F_train` strictly when:
  1. `P_new` passes independent admissibility (has a verified solution under ground-truth oracle), and
  2. `P_new` strictly separates the frontier (`0 < solvedByFrontier(P_new) < |frontier|`).
- Held-out `F_eval` stays completely untouched and isolated throughout training.

### 5.4 Controlled Causal Self-Audit (`auditCapability`)

Before archiving any newly discovered capability `k` (predicate, macro, shortcut, or policy edit) into the lineage registry, the kernel executes two exact deterministic counterfactual interventions on held-out families:

- **Knockout**: `Delta_ko = solved(A_with_k) - solved(A_without_k)`
- **Cross-domain knock-in**: `Delta_xfer = solved(A_base_plus_k, F_unseen) - solved(A_base, F_unseen)`

Capabilities are tagged deterministically as `spurious` (`Delta_ko <= 0`), `necessary` (`Delta_ko > 0`), or `transferable` (`Delta_ko > 0` and `Delta_xfer > 0`).

## 6. Formal Invariants and Substrate Bridge

Every critical safety and convergence property of `LinkAgent` is formally verified in pure constructive Lean `4.35.0` (`0 sorry`, `0 Classical.choice`, `0` custom axioms):

- **Exact Lawvere-Yoneda Potential Soundness**: `Link.lawvere_monus_adjunction`, `Link.lawvere_yoneda_lower_bound`, `Link.lawvere_yoneda_exact_attainment`, `Link.lipschitz_functor_admissible_and_unreachability`.
- **Finite CEGAR Split Termination**: `Link.cegar_split_terminates`, `Link.behavioral_merge_preserves_transitions`.
- **Honest Bi-Cost Macro vs Execution Shortcut Separation**: `Link.bicost_macro_preserves_exec_reduces_dl`, `Link.morphism_equate_strict_execution_shortcut`, `Link.break_even_abstraction_exact`.
- **Stepping-Stone Frontier Escape**: `Link.greedy_width_one_trapped_vs_frontier_two`.
- **Monotone Promotion and Anti-Goodhart Verifier Isolation**: `Link.protected_kernel_promotion_monotone`, `Link.unprotected_verifier_goodhart_collapse`.
- **Exact Finite No-Free-Lunch Conservation**: `Link.finite_no_free_lunch_conservation`.
- **Lossless Substrate Realizability**: Any finite deterministic step `f: X -> Z_3^m` of `LinkAgent` embeds bijectively into a reversible ternary dynamical rule via `U_f(x, y) = (x, (y + f(x)) mod 3)` (`Link.reversibleEmbed_bijective_for_noninjective_R`, `Link.reversibleEmbed_order_three`), preserving strict separation between Link's intelligence algebra and any physical substrate.
