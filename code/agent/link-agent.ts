/**
 * Honest, strictly discrete, 100% deterministic evolvable intelligent agent (LinkAgent).
 *
 * Built directly on the canonical Minimal Discrete Kernel (`../base/minimal-kernel`):
 *   - Imports all canonical primitives (`DiscreteCost`, `ExactRatio`, `FiniteBeliefSet`,
 *     `RankedBelief`, `StateQuotient`, `MorphismLibrary`, `OnlineSkiRentalAmortizer`,
 *     `ImmutableBoundary`, `deepImmutableSnapshot`, `createFuelMeteredStep`, `BinaryMinHeap`,
 *     `CyclicCoordQuasimetric`, `TropicalLandmarkQuasimetric`, and Compositional `P_DSL`
 *     CEGAR predicate synthesis `synthesizeCompositionalPredicate` / `evaluatePredicateAst`).
 *   - Zero hidden-state predicate catalogs: CEGAR synthesizes unary, relational,
 *     XOR, spatial, and temporal latch predicates strictly from observable channel traces.
 *   - Zero hardcoded domain tables: macro transfer uses genuine repeated-subsequence
 *     composition (`OnlineSkiRentalAmortizer` + exact Kraft prefix codes) and Plotkin
 *     structural LGG anti-unification over generic partial-groupoid transition algebra.
 *   - Unbypassable BigInt fuel metering: every single `problem.step` call (including
 *     refutable equate probes, algebraic probes, and belief updates) is billed via
 *     `createFuelMeteredStep`; zero self-reported step counts, zero unmetered probes.
 *   - Stratified Refutable Equate: probe-inferred shortcuts and commuting symmetries NEVER
 *     delete primitives, validate against counterexamples at runtime, and fall back to
 *     unpruned search if Phase 1 exhausts without a goal.
 *   - Strict train/eval separation: `MetaEvolutionEngine` never touches `F_eval` during
 *     training; held-out `F_eval` is evaluated strictly once on final trained agents
 *     (and optional validation promotion uses the 1-bit Blum-Hardt Deterministic Ladder).
 *   - Zero floating-point numbers, zero randomness or pseudo-randomness, zero wall-clock timers.
 */

import { createHash } from 'node:crypto'
import {
  BinaryMinHeap,
  type BoundaryEvaluationReport,
  type BoundaryStepMeter,
  type ContingentPlanResult,
  type ContingentPolicyTree,
  CyclicCoordQuasimetric,
  type DiscreteAgent as KernelDiscreteAgent,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscretePredicateAst,
  type DiscreteProblem as KernelDiscreteProblem,
  type ExactRatio,
  FiniteBeliefSet,
  INF_COST,
  ImmutableBoundary,
  KRAFT_DENOM,
  KRAFT_SCALE_BITS,
  MAX_KRAFT_CODE_LENGTH_BITS,
  type KraftVerificationReport,
  type LadderPromotionDecision,
  MorphismLibrary,
  ONE_RATIO,
  type ObservableEventTrace,
  type ObservableStepRecord,
  OnlineSkiRentalAmortizer,
  RankedBelief,
  StateQuotient,
  TropicalLandmarkQuasimetric,
  type ViabilityKernelResult,
  type WeightedTransitionOutcome,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintDivCeil,
  bigintGcd,
  bigintIntLog2Ceil,
  checkExactBreakEven,
  computeViabilityKernel,
  costAdd,
  costCmp,
  costEq,
  costFormat,
  costLe,
  costLt,
  costMax,
  costMin,
  costMonus,
  createFuelMeteredStep,
  deepImmutableSnapshot,
  evaluatePredicateAst,
  executeContingentPolicy,
  finiteCost,
  formatPredicateAst,
  hasDeepAccessorOrProxy,
  hasNonEnumerableOrSymbolOwnKey,
  inspectTrustedQuasimetricForCanonicalization,
  isFiniteCost,
  isOpaqueNativeOrBoundFunction,
  isPlainObjectPrototype,
  makeRatio,
  planContingentPolicy,
  predicateDescriptionLength,
  ratioAdd,
  ratioCmp,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioSub,
  readCanonicalFunctionMetadata,
  sanitizeAndFreezeFunction,
  synthesizeCompositionalPredicate,
} from '../base/minimal-kernel'

// Re-export canonical primitives from minimal-kernel (zero incompatible duplicates!)
export {
  BinaryMinHeap,
  CyclicCoordQuasimetric,
  FiniteBeliefSet,
  INF_COST,
  INF_COST as COST_INF,
  ImmutableBoundary,
  KRAFT_DENOM,
  KRAFT_SCALE_BITS,
  MorphismLibrary,
  ONE_RATIO,
  OnlineSkiRentalAmortizer,
  RankedBelief,
  StateQuotient,
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  ZERO_COST as COST_ZERO,
  ZERO_RATIO,
  bigintAbs,
  bigintDivCeil,
  bigintGcd,
  bigintIntLog2Ceil,
  checkExactBreakEven,
  computeViabilityKernel,
  costAdd,
  costCmp,
  costEq,
  costFormat,
  costFormat as formatCost,
  costLe,
  costLt,
  costMax,
  costMin,
  costMonus,
  createFuelMeteredStep,
  deepImmutableSnapshot,
  evaluatePredicateAst,
  executeContingentPolicy,
  finiteCost,
  formatPredicateAst,
  hasDeepAccessorOrProxy,
  isFiniteCost,
  isOpaqueNativeOrBoundFunction,
  makeRatio,
  planContingentPolicy,
  predicateDescriptionLength,
  ratioAdd,
  ratioCmp,
  ratioEq,
  ratioFormat,
  ratioFormat as formatRatio,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioSub,
  synthesizeCompositionalPredicate,
  type BoundaryEvaluationReport,
  type BoundaryStepMeter,
  type ContingentPlanResult,
  type ContingentPolicyTree,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscretePredicateAst,
  type ExactRatio,
  type KraftVerificationReport,
  type LadderPromotionDecision,
  type ObservableEventTrace,
  type ObservableStepRecord,
  type ViabilityKernelResult,
  type WeightedTransitionOutcome,
}

/**
 * Formats num/den as exact tenth-of-a-percent using pure BigInt arithmetic (zero floats).
 */
export function formatExactPercent(num: bigint, den: bigint): string {
  if (den <= 0n) {
    return '0.0%'
  }
  const scaled = (num * 1000n + den / 2n) / den
  const whole = scaled / 10n
  const tenth = scaled % 10n
  return `${whole.toString()}.${tenth.toString()}%`
}

// ============================================================================
// 1. Honest Discrete Problem Interface (Zero Hidden Features, Zero Catalog)
// ============================================================================

export interface PrimitiveAction {
  readonly id: string
  readonly cost: bigint
}

export interface ObservableObservation {
  readonly key: string
  readonly channels: readonly bigint[]
}

export interface DiscreteProblem {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly startKey: string
  readonly initialBeliefKeys: readonly string[]
  readonly actions: readonly PrimitiveAction[]
  readonly step: (stateKey: string, actionId: string) => string | null
  /** Pure observable channels only — never exposes hidden keys, hidden modes, or predicate catalogs! */
  readonly observe: (stateKey: string) => ObservableObservation
  readonly isGoal: (stateKey: string) => boolean
  /** Heuristic computed strictly from observable channels (never raw hidden state). */
  readonly surfaceHeuristic: (obs: ObservableObservation) => bigint
  readonly maxExecCost?: bigint
  /** Optional safety invariant for Base v2 viability-kernel filtering (`computeViabilityKernel`). */
  readonly isSafe?: (stateKey: string) => boolean
  /** Optional explicit flag for closed-loop active-sensing (`planContingentPolicy`). */
  readonly activeSensing?: boolean
}

export interface MeteredProblemHandle {
  readonly problem: DiscreteProblem
  readonly meter: BoundaryStepMeter
  readonly isBudgetExceeded: () => boolean
}

const IDENTITY_KEY = (s: string): string => s

/**
 * Wraps `problem.step` in an unbypassable BigInt fuel meter closure via
 * `createFuelMeteredStep` from `../base/minimal-kernel`. Every single call to
 * `problem.step` charges 1n fuel unit and returns `null` once `budget` is exceeded.
 */
export function createMeteredProblem(
  problem: DiscreteProblem,
  budget: bigint,
): MeteredProblemHandle {
  let steps = 0n
  let budgetExceeded = false

  const meter: BoundaryStepMeter = Object.freeze({
    maxSteps: budget,
    stepsUsed: Object.freeze(() => steps),
    chargeStep: Object.freeze((count = 1n): boolean => {
      if (count < 0n) {
        return false
      }
      if (steps + count > budget) {
        budgetExceeded = true
        return false
      }
      steps += count
      return true
    }),
  })

  const meteredStep = createFuelMeteredStep<string, string>(problem.step, meter)
  const rawObserve = problem.observe
  const rawIsGoal = problem.isGoal
  const rawSurfaceHeuristic = problem.surfaceHeuristic
  const rawIsSafe = problem.isSafe

  const wrapped: DiscreteProblem = Object.freeze({
    id: problem.id,
    domain: problem.domain,
    family: problem.family,
    startKey: problem.startKey,
    initialBeliefKeys: Object.freeze([...problem.initialBeliefKeys]),
    actions: Object.freeze(problem.actions.map(a => Object.freeze({ ...a }))),
    step: meteredStep,
    observe: Object.freeze((stateKey: string) => rawObserve(stateKey)),
    isGoal: Object.freeze((stateKey: string) => rawIsGoal(stateKey)),
    surfaceHeuristic: Object.freeze((obs: ObservableObservation) => rawSurfaceHeuristic(obs)),
    ...(problem.maxExecCost !== undefined ? { maxExecCost: problem.maxExecCost } : {}),
    ...(rawIsSafe !== undefined
      ? { isSafe: Object.freeze((stateKey: string) => rawIsSafe(stateKey)) }
      : {}),
    ...(problem.activeSensing !== undefined ? { activeSensing: problem.activeSensing } : {}),
  })

  return {
    problem: wrapped,
    meter,
    isBudgetExceeded: () => budgetExceeded,
  }
}

export function beliefFromKeys(keys: readonly string[]): FiniteBeliefSet<string> {
  return FiniteBeliefSet.fromStates(keys, IDENTITY_KEY)
}

export function beliefObservation(
  belief: FiniteBeliefSet<string>,
  problem: DiscreteProblem,
): ObservableObservation {
  const states = belief.states()
  if (states.length === 0) {
    return { key: 'EMPTY', channels: [] }
  }
  const obsList = states.map(s => problem.observe(s))
  const uniqueKeys = [...new Set(obsList.map(o => o.key))].sort()
  const first = obsList[0]
  return {
    key: uniqueKeys.join('+'),
    channels: first !== undefined ? first.channels : [],
  }
}

/**
 * Builds the agent's purely observable event trace for belief `b` in Pow(S):
 *   channel 0     = |b| (epistemic cardinality of the agent's own belief set)
 *   channel 1..k  = environment's raw observable sensor channels
 *   history       = recorded observable action-observation history
 * Zero access to hidden state keys or unobservable variables!
 */
export function buildAgentEventTrace(
  belief: FiniteBeliefSet<string>,
  problem: DiscreteProblem,
  history: readonly ObservableStepRecord[],
): ObservableEventTrace {
  const obs = beliefObservation(belief, problem)
  return {
    channels: [belief.size(), ...obs.channels],
    history,
  }
}

/**
 * Ground-truth verifier shared by the write-isolated boundary.
 * Replays `ops` conformantly over EVERY initial state in `initialBeliefKeys`,
 * enforcing `maxExecCost` (if present) and exact goal satisfaction.
 */
export function groundTruthVerify(
  problem: DiscreteProblem,
  ops: readonly string[],
): { readonly valid: boolean; readonly execCost: bigint } {
  const actionCosts = new Map<string, bigint>()
  for (const a of problem.actions) {
    actionCosts.set(a.id, a.cost)
  }

  let execCost = 0n
  for (const op of ops) {
    const c = actionCosts.get(op)
    if (c === undefined) {
      return { valid: false, execCost: 0n }
    }
    execCost += c
  }

  if (problem.maxExecCost !== undefined && execCost > problem.maxExecCost) {
    return { valid: false, execCost }
  }

  let belief = beliefFromKeys(problem.initialBeliefKeys)
  for (const op of ops) {
    const next = belief.stepAction(problem.step, op, true)
    if (next === null) {
      return { valid: false, execCost }
    }
    belief = next
  }

  return { valid: belief.allSatisfyGoal(problem.isGoal), execCost }
}

// ============================================================================
// 2. Move 1: Compositional P_DSL Quotient Tree (CEGAR Split + Hopcroft Merge)
// ============================================================================

export interface PredicateNode {
  readonly id: string
  readonly kind: 'leaf' | 'branch'
  readonly classId?: number
  readonly predicateId?: string
  readonly predicate?: DiscretePredicateAst
  readonly onFalse?: PredicateNode
  readonly onTrue?: PredicateNode
}

export interface QuotientTransitionWitness {
  readonly fromClass: number
  readonly actionId: string
  readonly toClass: number | null
  readonly isGoalState: boolean
  readonly cost?: bigint
}

export function makeRootLeaf(classId = 0): PredicateNode {
  return {
    id: `leaf_${classId}`,
    kind: 'leaf',
    classId,
  }
}

export function classifyTrace(root: PredicateNode, trace: ObservableEventTrace): number {
  let node: PredicateNode = root
  while (node.kind === 'branch') {
    const bit =
      node.predicate !== undefined ? evaluatePredicateAst(node.predicate, trace) : false
    const next = bit ? node.onTrue : node.onFalse
    if (next === undefined) {
      return node.classId ?? 0
    }
    node = next
  }
  return node.classId ?? 0
}

export function listLeafClassIds(root: PredicateNode): number[] {
  const ids: number[] = []
  const visit = (node: PredicateNode): void => {
    if (node.kind === 'leaf') {
      ids.push(node.classId ?? 0)
      return
    }
    if (node.onFalse !== undefined) {
      visit(node.onFalse)
    }
    if (node.onTrue !== undefined) {
      visit(node.onTrue)
    }
  }
  visit(root)
  ids.sort((a, b) => a - b)
  return ids
}

export function collectPredicates(
  root: PredicateNode,
): readonly { readonly id: string; readonly ast: DiscretePredicateAst }[] {
  const map = new Map<string, DiscretePredicateAst>()
  const visit = (node: PredicateNode): void => {
    if (node.kind === 'branch') {
      if (node.predicateId !== undefined && node.predicate !== undefined) {
        map.set(node.predicateId, node.predicate)
      }
      if (node.onFalse !== undefined) {
        visit(node.onFalse)
      }
      if (node.onTrue !== undefined) {
        visit(node.onTrue)
      }
    }
  }
  visit(root)
  return [...map.entries()]
    .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0))
    .map(([id, ast]) => ({ id, ast }))
}

export function collectPredicateIds(root: PredicateNode): string[] {
  return collectPredicates(root).map(p => p.id)
}

function maxLeafClassId(root: PredicateNode): number {
  const leaves = listLeafClassIds(root)
  let maxId = 0
  for (const id of leaves) {
    if (id > maxId) {
      maxId = id
    }
  }
  return maxId
}

function replaceLeafWithBranch(
  node: PredicateNode,
  targetClassId: number,
  predicate: DiscretePredicateAst,
  newClassId: number,
): PredicateNode {
  const predicateId = formatPredicateAst(predicate)
  if (node.kind === 'leaf') {
    if ((node.classId ?? 0) !== targetClassId) {
      return node
    }
    return {
      id: `branch_${targetClassId}_${newClassId}_${predicateId}`,
      kind: 'branch',
      predicateId,
      predicate,
      onFalse: {
        id: `leaf_${targetClassId}`,
        kind: 'leaf',
        classId: targetClassId,
      },
      onTrue: {
        id: `leaf_${newClassId}`,
        kind: 'leaf',
        classId: newClassId,
      },
    }
  }
  return {
    ...node,
    onFalse:
      node.onFalse !== undefined
        ? replaceLeafWithBranch(node.onFalse, targetClassId, predicate, newClassId)
        : undefined,
    onTrue:
      node.onTrue !== undefined
        ? replaceLeafWithBranch(node.onTrue, targetClassId, predicate, newClassId)
        : undefined,
  }
}

export interface SplitResult {
  readonly quotient: PredicateNode
  readonly splitApplied: boolean
  readonly predicateId?: string
  readonly predicate?: DiscretePredicateAst
  readonly splitClassId?: number
  readonly newClassId?: number
}

/**
 * Move 1 (Split) over Compositional P_DSL (zero catalog, zero hidden-state peeking):
 * Given two observable event traces that collided in the same quotient leaf yet exhibited
 * distinct observable behavior (e.g. different transition definedness, goal status, or
 * epistemic belief cardinality), synthesizes the minimal-DL separating DiscretePredicateAst
 * via `synthesizeCompositionalPredicate` from `../base/minimal-kernel`.
 */
export function splitOnObservableCounterexample(
  quotient: PredicateNode,
  positiveTrace: ObservableEventTrace,
  negativeTrace: ObservableEventTrace,
  maxCandidates = 800n,
): SplitResult {
  const classA = classifyTrace(quotient, positiveTrace)
  const classB = classifyTrace(quotient, negativeTrace)
  if (classA !== classB) {
    return { quotient, splitApplied: false }
  }

  const synth = synthesizeCompositionalPredicate([positiveTrace], [negativeTrace], {
    maxCandidates,
    includeConjunctions: true,
  })
  if (!synth.found || synth.predicate === null) {
    return { quotient, splitApplied: false }
  }

  const predId = formatPredicateAst(synth.predicate)
  const newClassId = maxLeafClassId(quotient) + 1
  const refined = replaceLeafWithBranch(quotient, classA, synth.predicate, newClassId)
  return {
    quotient: refined,
    splitApplied: true,
    predicateId: predId,
    predicate: synth.predicate,
    splitClassId: classA,
    newClassId,
  }
}

/**
 * Installs a synthesized `DiscretePredicateAst` across every leaf of `quotient` that does
 * not yet branch on it (so independent orthogonal predicates compose cleanly across domains).
 */
export function installPredicateAst(
  quotient: PredicateNode,
  predicate: DiscretePredicateAst,
  targetClassId?: number,
): PredicateNode {
  const predId = formatPredicateAst(predicate)
  const existing = collectPredicateIds(quotient)
  if (existing.includes(predId)) {
    return quotient
  }
  if (targetClassId !== undefined) {
    const newClassId = maxLeafClassId(quotient) + 1
    return replaceLeafWithBranch(quotient, targetClassId, predicate, newClassId)
  }
  const leaves = listLeafClassIds(quotient)
  let cur = quotient
  // Bound tree fanout deterministically to keep quotient compact
  const targetLeaves = leaves.slice(0, 8)
  for (const leaf of targetLeaves) {
    const nextId = maxLeafClassId(cur) + 1
    cur = replaceLeafWithBranch(cur, leaf, predicate, nextId)
  }
  return cur
}

export function removePredicateFromQuotient(
  node: PredicateNode,
  predicateId: string,
): PredicateNode {
  if (node.kind === 'leaf') {
    return node
  }
  if (node.predicateId === predicateId) {
    return node.onFalse !== undefined
      ? removePredicateFromQuotient(node.onFalse, predicateId)
      : makeRootLeaf(0)
  }
  return {
    ...node,
    onFalse:
      node.onFalse !== undefined
        ? removePredicateFromQuotient(node.onFalse, predicateId)
        : undefined,
    onTrue:
      node.onTrue !== undefined
        ? removePredicateFromQuotient(node.onTrue, predicateId)
        : undefined,
  }
}

export interface MergeResult {
  readonly quotient: PredicateNode
  readonly mergedCount: number
  readonly classRemap: ReadonlyMap<number, number>
}

/**
 * Move 1 (Merge): Coinductive Hopcroft-style partition coarsening using `StateQuotient`
 * semantics over observed leaf classes. Preserves exact `edgeCost` and assigns EVERY
 * unobserved `(class, action)` pair AND every non-deterministic / out-of-`leafSet` target
 * its own unique distinct fresh sink state (with strictly distinct self-loop cost) so
 * unobserved transitions NEVER conflate with `'blocked'` and NEVER merge two distinct
 * unobserved classes unsoundly.
 */
export function mergeBisimilarClasses(
  quotient: PredicateNode,
  witnesses: readonly QuotientTransitionWitness[],
): MergeResult {
  const leaves = listLeafClassIds(quotient)
  if (leaves.length <= 1 || witnesses.length === 0) {
    return { quotient, mergedCount: 0, classRemap: new Map<number, number>() }
  }

  const goalFlags = new Map<number, Set<boolean>>()
  const transMap = new Map<number, Map<string, Set<string>>>()
  const costMap = new Map<number, Map<string, Set<bigint>>>()
  const actionSet = new Set<string>()
  let maxObservedCost = 1n

  for (const w of witnesses) {
    actionSet.add(w.actionId)
    let gf = goalFlags.get(w.fromClass)
    if (gf === undefined) {
      gf = new Set<boolean>()
      goalFlags.set(w.fromClass, gf)
    }
    gf.add(w.isGoalState)

    let tm = transMap.get(w.fromClass)
    if (tm === undefined) {
      tm = new Map<string, Set<string>>()
      transMap.set(w.fromClass, tm)
    }
    let targets = tm.get(w.actionId)
    if (targets === undefined) {
      targets = new Set<string>()
      tm.set(w.actionId, targets)
    }
    targets.add(w.toClass === null ? 'blocked' : String(w.toClass))

    let cm = costMap.get(w.fromClass)
    if (cm === undefined) {
      cm = new Map<string, Set<bigint>>()
      costMap.set(w.fromClass, cm)
    }
    let costs = cm.get(w.actionId)
    if (costs === undefined) {
      costs = new Set<bigint>()
      cm.set(w.actionId, costs)
    }
    if (w.toClass !== null) {
      const cVal = w.cost ?? 1n
      costs.add(cVal)
      if (cVal > maxObservedCost) {
        maxObservedCost = cVal
      }
    }
  }

  const actions = [...actionSet].sort()
  // Use canonical StateQuotient coinductive refinement on deterministic observed classes
  const deterministicLeaves = leaves.filter(c => {
    const gf = goalFlags.get(c)
    if (gf === undefined || gf.size !== 1) return false
    const tm = transMap.get(c)
    if (tm === undefined) return true
    for (const targets of tm.values()) {
      if (targets.size > 1) return false
    }
    const cm = costMap.get(c)
    if (cm !== undefined) {
      for (const costs of cm.values()) {
        if (costs.size > 1) return false
      }
    }
    return true
  })

  const classEquiv = new Map<number, string>()
  if (deterministicLeaves.length >= 2) {
    const leafSet = new Set<number>(deterministicLeaves)
    const freshSinks: number[] = []
    let nextSinkId = -10
    const allocFreshSink = (): number => {
      const sink = nextSinkId
      nextSinkId -= 1
      freshSinks.push(sink)
      return sink
    }

    const bisimNext = new Map<number, Map<string, number | null>>()
    const bisimCost = new Map<number, Map<string, DiscreteCost>>()

    for (const c of deterministicLeaves) {
      const nRow = new Map<string, number | null>()
      const cRow = new Map<string, DiscreteCost>()
      bisimNext.set(c, nRow)
      bisimCost.set(c, cRow)
      for (const act of actions) {
        const targets = transMap.get(c)?.get(act)
        if (targets === undefined || targets.size !== 1) {
          // Unobserved or non-deterministic (class, action): unique fresh sink!
          nRow.set(act, allocFreshSink())
          cRow.set(act, INF_COST)
          continue
        }
        const only = [...targets][0]
        if (only === undefined) {
          nRow.set(act, allocFreshSink())
          cRow.set(act, INF_COST)
          continue
        }
        if (only === 'blocked') {
          nRow.set(act, null)
          cRow.set(act, INF_COST)
          continue
        }
        const parsed = Number(only)
        if (!leafSet.has(parsed)) {
          // Target outside deterministic leafSet: unique fresh sink!
          nRow.set(act, allocFreshSink())
          cRow.set(act, INF_COST)
          continue
        }
        const costs = costMap.get(c)?.get(act)
        const onlyCost = costs !== undefined && costs.size === 1 ? [...costs][0] : undefined
        nRow.set(act, parsed)
        cRow.set(act, finiteCost(onlyCost ?? 1n))
      }
    }

    const sinkSet = new Set<number>(freshSinks)
    const allBisimStates = [...deterministicLeaves, ...freshSinks]
    const sq = StateQuotient.minimalBisimulation<number, string>(
      allBisimStates,
      c => (c < 0 ? `unknown_${-c}` : String(c)),
      actions,
      (c, act) => {
        if (sinkSet.has(c)) {
          return c
        }
        return bisimNext.get(c)?.get(act) ?? null
      },
      c => !sinkSet.has(c) && goalFlags.get(c)?.has(true) === true,
      (c, act) => {
        if (sinkSet.has(c)) {
          // Strictly unique self-loop cost per fresh sink (> maxObservedCost) so distinct sinks NEVER merge!
          return finiteCost(maxObservedCost + 1000n + BigInt(-c))
        }
        return bisimCost.get(c)?.get(act) ?? INF_COST
      },
    )

    const sinkClasses = new Set<string>(freshSinks.map(s => sq.classOf(s)))
    for (const c of deterministicLeaves) {
      const cid = sq.classOf(c)
      if (!sinkClasses.has(cid)) {
        classEquiv.set(c, cid)
      }
    }
  }

  let mergedCount = 0
  const rawRemap = new Map<number, number>()
  const collapse = (node: PredicateNode): PredicateNode => {
    if (node.kind === 'leaf') {
      return node
    }
    const left = node.onFalse !== undefined ? collapse(node.onFalse) : makeRootLeaf(0)
    const right = node.onTrue !== undefined ? collapse(node.onTrue) : makeRootLeaf(0)

    if (left.kind === 'leaf' && right.kind === 'leaf') {
      const cL = left.classId ?? 0
      const cR = right.classId ?? 0
      const bL = classEquiv.get(cL)
      const bR = classEquiv.get(cR)
      if (bL !== undefined && bR !== undefined && bL === bR) {
        mergedCount += 1
        rawRemap.set(cR, cL)
        return left
      }
    }
    return {
      ...node,
      onFalse: left,
      onTrue: right,
    }
  }

  const nextQuotient = collapse(quotient)
  const classRemap = new Map<number, number>()
  for (const oldId of rawRemap.keys()) {
    let cur = oldId
    const guard = new Set<number>()
    while (rawRemap.has(cur) && !guard.has(cur)) {
      guard.add(cur)
      cur = rawRemap.get(cur)!
    }
    classRemap.set(oldId, cur)
  }

  return { quotient: nextQuotient, mergedCount, classRemap }
}

// ============================================================================
// 3. Exact Discrete Tropical L_inf Yoneda Potentials (Backed by minimal-kernel)
// ============================================================================

export interface QuotientEdge {
  readonly fromClass: number
  readonly toClass: number
  readonly actionId: string
  readonly cost: bigint
}

export interface TropicalPotentialTable {
  readonly landmark: TropicalLandmarkQuasimetric | null
  readonly goalClasses: readonly number[]
  readonly classes: readonly number[]
}

export function emptyPotentialTable(): TropicalPotentialTable {
  return { landmark: null, goalClasses: [], classes: [] }
}

/**
 * Builds exact 1-Lipschitz forward+reverse Tropical L_inf Yoneda landmark potentials
 * directly via `TropicalLandmarkQuasimetric.fromAdjacency` from `../base/minimal-kernel`.
 */
export function relaxTropicalPotentials(
  classes: readonly number[],
  edges: readonly QuotientEdge[],
  goalClasses: readonly number[],
  maxAnchors = 32,
): TropicalPotentialTable {
  const sortedClasses = [...new Set(classes)].sort((a, b) => a - b)
  const sortedGoals = [...new Set(goalClasses)].sort((a, b) => a - b)
  if (sortedClasses.length === 0) {
    return emptyPotentialTable()
  }

  const keys = sortedClasses.map(c => `z${c}`)
  const anchors = keys.slice(0, maxAnchors)
  const kernelEdges = edges.map(e => ({
    from: `z${e.fromClass}`,
    to: `z${e.toClass}`,
    cost: finiteCost(e.cost),
  }))

  const landmark = TropicalLandmarkQuasimetric.fromAdjacency(keys, kernelEdges, anchors)
  return {
    landmark,
    goalClasses: sortedGoals,
    classes: sortedClasses,
  }
}

export function tropicalDistance(
  table: TropicalPotentialTable,
  fromClass: number,
  toClass: number,
): DiscreteCost {
  if (fromClass === toClass) {
    return ZERO_COST
  }
  if (table.landmark === null) {
    return ZERO_COST
  }
  const exactFromAnchor = table.landmark.lowerBound(`z${fromClass}`, `z${toClass}`)
  // Check exact reachability when anchor covers fromClass
  const aIdx = table.landmark.anchorKeys.indexOf(`z${fromClass}`)
  const toIdx = table.landmark.keys.indexOf(`z${toClass}`)
  if (aIdx >= 0 && toIdx >= 0) {
    const d = table.landmark.forwardTable[toIdx]?.[aIdx]
    if (d !== undefined && !isFiniteCost(d)) {
      return INF_COST
    }
  }
  return exactFromAnchor
}

export function tropicalDistanceToGoalSet(
  table: TropicalPotentialTable,
  fromClass: number,
  goalClasses: readonly number[] = table.goalClasses,
): DiscreteCost {
  if (goalClasses.length === 0 || table.landmark === null) {
    return ZERO_COST
  }
  let best: DiscreteCost = INF_COST
  for (const g of goalClasses) {
    const d = tropicalDistance(table, fromClass, g)
    best = costMin(best, d)
  }
  return best
}

export function verifyOneLipschitz(
  table: TropicalPotentialTable,
  edges: readonly QuotientEdge[],
): boolean {
  if (table.landmark === null) {
    return true
  }
  const idxOf = new Map<string, number>()
  for (let i = 0; i < table.landmark.keys.length; i += 1) {
    const k = table.landmark.keys[i]
    if (k !== undefined) {
      idxOf.set(k, i)
    }
  }
  const numAnchors = table.landmark.anchorKeys.length
  for (let a = 0; a < numAnchors; a += 1) {
    for (const e of edges) {
      const u = idxOf.get(`z${e.fromClass}`)
      const v = idxOf.get(`z${e.toClass}`)
      if (u === undefined || v === undefined) continue
      const fu = table.landmark.forwardTable[u]?.[a] ?? INF_COST
      const fv = table.landmark.forwardTable[v]?.[a] ?? INF_COST
      if (!costLe(fv, costAdd(fu, finiteCost(e.cost)))) {
        return false
      }
      const gu = table.landmark.reverseTable[u]?.[a] ?? INF_COST
      const gv = table.landmark.reverseTable[v]?.[a] ?? INF_COST
      if (!costLe(gu, costAdd(gv, finiteCost(e.cost)))) {
        return false
      }
    }
  }
  return true
}

// ============================================================================
// 4. Move 2: Kraft-Checked Morphism Library, Online Ski-Rental Compose,
//    Stratified Refutable Equate & Plotkin LGG Structural Anti-Unification
// ============================================================================

export type AlgebraicConstraint =
  | { readonly kind: 'distinct'; readonly a: string; readonly b: string }
  | { readonly kind: 'inverse'; readonly a: string; readonly b: string }
  | { readonly kind: 'compose'; readonly c: string; readonly a: string; readonly b: string }

export interface PlotkinSchema {
  readonly id: string
  readonly pattern: readonly string[]
  readonly variables: readonly string[]
  readonly constraints: readonly AlgebraicConstraint[]
  readonly dlCost: bigint
}

export interface RefutableShortcutRule {
  readonly id: string
  readonly fromOps: readonly string[]
  readonly toOps: readonly string[]
  readonly savedExecCost: bigint
  readonly probesVerified: bigint
  readonly invalidated: boolean
  readonly counterexampleKey: string | null
}

export interface CommutingPairRule {
  readonly left: string
  readonly right: string
  readonly probesVerified: bigint
  readonly invalidated: boolean
}

export interface MorphismEntry {
  readonly id: string
  readonly ops: readonly string[]
  readonly execCost: bigint
  readonly dlCost: bigint
  readonly uses: bigint
  readonly discoveryCost: bigint
}

export const BRANCH_PENALTY_PER_MACRO = 2n

/**
 * Dynamic prefix-free code length for a vocabulary of `|A|` primitives + `|M_lib|` macros
 * + `1` dedicated program stop token `⊥`: `ceil(log2(|A| + |M_lib| + 1))`.
 * Never uses a hardcoded constant!
 */
export function computeVocabularyCodeLength(primitiveCount: bigint, macroCount: bigint): bigint {
  const safePrims = primitiveCount < 1n ? 1n : primitiveCount
  const safeMacros = macroCount < 0n ? 0n : macroCount
  const totalSymbols = safePrims + safeMacros + 1n // +1 for dedicated stop token ⊥
  return totalSymbols <= 1n ? 1n : bigintIntLog2Ceil(totalSymbols)
}

function inferPrimitiveAlphabetSize(
  library: readonly MorphismEntry[],
  explicitPrimitiveCount?: bigint,
): bigint {
  const uniquePrims = new Set<string>()
  for (const m of library) {
    for (const op of m.ops) {
      uniquePrims.add(op)
    }
  }
  const inferred = BigInt(uniquePrims.size)
  const base = explicitPrimitiveCount !== undefined && explicitPrimitiveCount > inferred
    ? explicitPrimitiveCount
    : inferred
  return base < 1n ? 1n : base
}

/**
 * Exact integer Kraft inequality verification over any list of bit-lengths `dl >= 1n`:
 *   sum_{i} 2^{maxDl - dl_i} <= 2^{maxDl}  (equivalently sum_i 2^{-dl_i} <= 1)
 * Fails closed (`valid: false`) if ANY bit length `dl < 1n`.
 * Gates `valid` strictly on exact rational sum (`!hasInvalidDl && ratioLe(exactSum, ONE_RATIO)`),
 * while also exposing the fixed-width `KRAFT_DENOM = 2^32` scaled diagnostic sum.
 */
export function verifyBitLengthsKraft(lengths: readonly bigint[]): KraftVerificationReport {
  let scaledSum = 0n
  let maxDl = 0n
  let hasInvalidDl = false
  for (const dl of lengths) {
    if (typeof dl !== 'bigint' || dl < 1n || dl > MAX_KRAFT_CODE_LENGTH_BITS) {
      hasInvalidDl = true
      return Object.freeze({
        valid: false,
        scaledSum: KRAFT_DENOM + 1n,
        scaledDenom: KRAFT_DENOM,
        exactSum: makeRatio(2n, 1n),
        entryCount: BigInt(lengths.length),
      })
    }
    if (dl > maxDl) {
      maxDl = dl
    }
    const term = dl >= KRAFT_SCALE_BITS ? 1n : KRAFT_DENOM >> dl
    scaledSum += term
  }
  const commonDen = 1n << maxDl
  let exactNum = 0n
  for (const dl of lengths) {
    exactNum += 1n << (maxDl - dl)
  }
  const exactSum = makeRatio(exactNum, commonDen)
  return Object.freeze({
    valid: !hasInvalidDl && exactNum <= commonDen && ratioLe(exactSum, ONE_RATIO),
    scaledSum,
    scaledDenom: KRAFT_DENOM,
    exactSum,
    entryCount: BigInt(lengths.length),
  })
}

/**
 * Verifies the FULL prefix-free Kraft inequality over primitives A, macros M_lib, AND
 * dedicated stop token ⊥:
 *   sum_{e in A u M_lib} 2^{W - l(e)} + 2^{W - l(⊥)} <= 2^W.
 */
export function verifyLibraryKraftInequality(
  library: readonly MorphismEntry[],
  primitiveAlphabetSize?: bigint,
): KraftVerificationReport {
  const primCount = inferPrimitiveAlphabetSize(library, primitiveAlphabetSize)
  const macroCount = BigInt(library.length)
  const baseLen = computeVocabularyCodeLength(primCount, macroCount)

  const allLengths: bigint[] = []
  // Primitives A
  for (let i = 0n; i < primCount; i += 1n) {
    allLengths.push(baseLen)
  }
  // Macros M_lib
  for (const m of library) {
    allLengths.push(m.dlCost)
  }
  // Dedicated stop token ⊥
  allLengths.push(baseLen)

  return verifyBitLengthsKraft(allLengths)
}

export interface KraftCodebookAllocation {
  readonly operatorLengths: readonly bigint[]
  readonly stopLength: bigint
  readonly kraftReport: KraftVerificationReport
}

/**
 * Deterministically assigns Kraft-valid prefix-free integer code lengths to all operators
 * (macros + primitives) PLUS the dedicated stop token `⊥` so that:
 *   sum_{e in A u M_lib} 2^{W - l(e)} + 2^{W - l(⊥)} <= 2^W
 * holds unconditionally while giving longest multi-step macros shorter codewords when valid.
 */
export function allocateKraftCodebook<
  T extends { readonly isMacro: boolean; readonly ops: readonly string[] },
>(operators: readonly T[]): KraftCodebookAllocation {
  const n = BigInt(operators.length)
  const totalWithStop = n + 1n
  const uniformMin = totalWithStop <= 1n ? 1n : bigintIntLog2Ceil(totalWithStop)
  if (n === 0n) {
    return {
      operatorLengths: [],
      stopLength: 1n,
      kraftReport: verifyBitLengthsKraft([1n]),
    }
  }

  let maxMacroLen = 0
  for (const o of operators) {
    if (o.isMacro && o.ops.length > maxMacroLen) {
      maxMacroLen = o.ops.length
    }
  }
  if (maxMacroLen >= 3) {
    const topCount = BigInt(operators.filter(o => o.isMacro && o.ops.length === maxMacroLen).length)
    const restCountWithStop = n - topCount + 1n
    if (topCount > 0n && restCountWithStop > 0n) {
      const baseTop = topCount <= 1n ? 1n : bigintIntLog2Ceil(topCount)
      const isPowerOfTwo = (1n << baseTop) === topCount
      const topDl = isPowerOfTwo ? baseTop + 1n : baseTop
      const restDl = topDl + (restCountWithStop <= 1n ? 1n : bigintIntLog2Ceil(restCountWithStop))
      const candidate = operators.map(o =>
        o.isMacro && o.ops.length === maxMacroLen ? topDl : restDl,
      )
      const report = verifyBitLengthsKraft([...candidate, restDl])
      if (report.valid) {
        return {
          operatorLengths: candidate,
          stopLength: restDl,
          kraftReport: report,
        }
      }
    }
  }

  const uniformLengths = operators.map(() => uniformMin)
  return {
    operatorLengths: uniformLengths,
    stopLength: uniformMin,
    kraftReport: verifyBitLengthsKraft([...uniformLengths, uniformMin]),
  }
}

export function allocateKraftOperatorLengths<
  T extends { readonly isMacro: boolean; readonly ops: readonly string[] },
>(operators: readonly T[]): readonly bigint[] {
  return allocateKraftCodebook(operators).operatorLengths
}

export function enforceLibraryKraft(
  library: readonly MorphismEntry[],
  primitiveAlphabetSize?: bigint,
): readonly MorphismEntry[] {
  if (library.length === 0) {
    return []
  }
  const primCount = inferPrimitiveAlphabetSize(library, primitiveAlphabetSize)
  const minBits = computeVocabularyCodeLength(primCount, BigInt(library.length))
  if (verifyLibraryKraftInequality(library, primCount).valid) {
    return library
  }
  return library.map(m => ({
    ...m,
    dlCost: m.dlCost < minBits ? minBits : m.dlCost,
  }))
}

export function computeLibraryDL(
  library: readonly MorphismEntry[],
  primitiveAlphabetSize?: bigint,
): bigint {
  if (library.length === 0) {
    return 0n
  }
  const primCount = inferPrimitiveAlphabetSize(library, primitiveAlphabetSize)
  const symLen = computeVocabularyCodeLength(primCount, BigInt(library.length))
  let total = 0n
  for (const entry of library) {
    // Each library definition encodes its primitive expansion + stop terminator ⊥
    total += BigInt(entry.ops.length) * symLen + symLen
  }
  return total
}

function countNonOverlappingOccurrences(
  trace: readonly string[],
  pattern: readonly string[],
): bigint {
  if (pattern.length === 0 || trace.length < pattern.length) {
    return 0n
  }
  let count = 0n
  let i = 0
  while (i <= trace.length - pattern.length) {
    let matched = true
    for (let j = 0; j < pattern.length; j += 1) {
      if (trace[i + j] !== pattern[j]) {
        matched = false
        break
      }
    }
    if (matched) {
      count += 1n
      i += pattern.length
    } else {
      i += 1
    }
  }
  return count
}

export function encodeTraceDL(
  trace: readonly string[],
  macros: readonly MorphismEntry[],
  primitiveAlphabetSize?: bigint,
): bigint {
  const primSet = new Set<string>(trace)
  for (const m of macros) {
    for (const op of m.ops) primSet.add(op)
  }
  const primCount =
    primitiveAlphabetSize !== undefined && primitiveAlphabetSize > BigInt(primSet.size)
      ? primitiveAlphabetSize
      : primSet.size > 0
        ? BigInt(primSet.size)
        : 1n
  const primDl = computeVocabularyCodeLength(primCount, BigInt(macros.length))
  const stopDl = primDl

  const sortedMacros = [...macros]
    .filter(m => m.ops.length >= 2)
    .sort((a, b) => {
      if (b.ops.length !== a.ops.length) return b.ops.length - a.ops.length
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

  // Every self-delimiting program pays +l(⊥) for its stop token
  let dl = stopDl
  let i = 0
  while (i < trace.length) {
    let matchedMacro: MorphismEntry | null = null
    for (const m of sortedMacros) {
      if (i + m.ops.length > trace.length) continue
      let ok = true
      for (let j = 0; j < m.ops.length; j += 1) {
        if (trace[i + j] !== m.ops[j]) {
          ok = false
          break
        }
      }
      if (ok) {
        matchedMacro = m
        break
      }
    }
    if (matchedMacro !== null) {
      dl += matchedMacro.dlCost
      i += matchedMacro.ops.length
    } else {
      dl += primDl
      i += 1
    }
  }
  return dl
}

export function computeExtendedMDL(
  traces: readonly (readonly string[])[],
  library: readonly MorphismEntry[],
  primitiveAlphabetSize?: bigint,
): bigint {
  const primSet = new Set<string>()
  for (const t of traces) {
    for (const op of t) primSet.add(op)
  }
  for (const m of library) {
    for (const op of m.ops) primSet.add(op)
  }
  const primCount =
    primitiveAlphabetSize !== undefined && primitiveAlphabetSize > BigInt(primSet.size)
      ? primitiveAlphabetSize
      : primSet.size > 0
        ? BigInt(primSet.size)
        : 1n

  let corpus = 0n
  for (const t of traces) {
    corpus += encodeTraceDL(t, library, primCount)
  }
  const macroCount = BigInt(library.filter(m => m.ops.length >= 2).length)
  return computeLibraryDL(library, primCount) + corpus + macroCount * BRANCH_PENALTY_PER_MACRO
}

export interface ComposeResult {
  readonly library: readonly MorphismEntry[]
  readonly promoted: readonly MorphismEntry[]
  readonly kraftReport: KraftVerificationReport
}

/**
 * Move 2a (Compose): Genuine repeated-subsequence / trace n-gram macro miner gated by:
 *   1. Arrival-order streaming 2-competitive `OnlineSkiRentalAmortizer` (interleaved uses & non-uses)
 *   2. Exact BigInt break-even `checkExactBreakEven`
 *   3. Strict extended MDL reduction with dynamic `|A| + |M_lib| + 1` code lengths + stop token `⊥`
 *   4. Strict full-vocabulary prefix-free Kraft inequality over `A u M_lib u {⊥}`
 */
export function composeBreakEvenMacros(
  existingLibrary: readonly MorphismEntry[],
  verifiedTraces: readonly (readonly string[])[],
  actionCosts: ReadonlyMap<string, bigint>,
  maxMacroLength: bigint,
  breakEvenHorizon: bigint,
  minPrimitiveAlphabetSize?: bigint,
): ComposeResult {
  const globalPrimSet = new Set<string>(actionCosts.keys())
  for (const t of verifiedTraces) {
    for (const op of t) globalPrimSet.add(op)
  }
  for (const m of existingLibrary) {
    for (const op of m.ops) globalPrimSet.add(op)
  }
  const inferredPrimCount = globalPrimSet.size > 0 ? BigInt(globalPrimSet.size) : 1n
  const globalPrimCount =
    minPrimitiveAlphabetSize !== undefined && minPrimitiveAlphabetSize > inferredPrimCount
      ? minPrimitiveAlphabetSize
      : inferredPrimCount

  if (maxMacroLength < 2n || verifiedTraces.length === 0) {
    const safeLib = enforceLibraryKraft(existingLibrary, globalPrimCount)
    return {
      library: safeLib,
      promoted: [],
      kraftReport: verifyLibraryKraftInequality(safeLib, globalPrimCount),
    }
  }

  let currentLib = [...enforceLibraryKraft(existingLibrary, globalPrimCount)]
  const promoted: MorphismEntry[] = []
  const existingKeys = new Set<string>(currentLib.map(m => m.ops.join(',')))
  const maxLenNum = Number(maxMacroLength > 16n ? 16n : maxMacroLength)

  // Enumerate contiguous sub-sequences of length 2..maxMacroLength across verified traces
  const candidateCounts = new Map<string, { ops: string[]; uses: bigint; traceHits: bigint }>()
  for (const trace of verifiedTraces) {
    const cap = trace.length < maxLenNum ? trace.length : maxLenNum
    for (let len = 2; len <= cap; len += 1) {
      const seenInTrace = new Set<string>()
      for (let i = 0; i <= trace.length - len; i += 1) {
        const slice = trace.slice(i, i + len)
        const key = slice.join(',')
        if (seenInTrace.has(key)) continue
        seenInTrace.add(key)
        const occ = countNonOverlappingOccurrences(trace, slice)
        const prev = candidateCounts.get(key)
        if (prev === undefined) {
          candidateCounts.set(key, { ops: slice, uses: occ, traceHits: 1n })
        } else {
          prev.uses += occ
          prev.traceHits += 1n
        }
      }
    }
  }

  // True MDL order: highest corpus savings first; on tie, prefer higher recurrence & shorter library entry!
  const candidates = [...candidateCounts.entries()].sort((a, b) => {
    const scoreA = a[1].uses * BigInt(a[1].ops.length - 1)
    const scoreB = b[1].uses * BigInt(b[1].ops.length - 1)
    if (scoreA !== scoreB) return scoreA > scoreB ? -1 : 1
    if (a[1].uses !== b[1].uses) return a[1].uses > b[1].uses ? -1 : 1
    if (a[1].ops.length !== b[1].ops.length) return a[1].ops.length - b[1].ops.length
    return a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0
  })

  const horizonReps = Number(breakEvenHorizon > 6n ? 6n : breakEvenHorizon < 1n ? 1n : breakEvenHorizon)
  const traceActionSets = verifiedTraces.map(t => new Set(t))

  for (const [key, info] of candidates) {
    if (existingKeys.has(key)) continue
    const opLen = BigInt(info.ops.length)

    // Count compatible-alphabet traces honestly: macros only add branching tax on tasks
    // sharing their action alphabet (disjoint-domain tasks never load incompatible macros!)
    const compatibleTraces: (readonly string[])[] = []
    const compatPrimSet = new Set<string>(info.ops)
    for (let ti = 0; ti < verifiedTraces.length; ti += 1) {
      const aset = traceActionSets[ti]!
      if (info.ops.some(op => aset.has(op))) {
        compatibleTraces.push(verifiedTraces[ti]!)
        for (const op of aset) compatPrimSet.add(op)
      }
    }
    const compatPrimCount = compatPrimSet.size > 0 ? BigInt(compatPrimSet.size) : 1n
    const dynamicSymLen = computeVocabularyCodeLength(
      compatPrimCount,
      BigInt(currentLib.length + 1),
    )
    const baseCost = opLen * dynamicSymLen
    const reuseCost = dynamicSymLen
    const savingsPerUse = baseCost - reuseCost
    if (savingsPerUse <= 0n) continue

    const discoveryCost = opLen * 2n
    const amortizedTraces: (readonly string[])[] = []
    for (let rep = 0; rep < horizonReps; rep += 1) {
      for (const t of compatibleTraces) {
        amortizedTraces.push(t)
      }
    }

    // 1. Arrival-order interleaved 2-Competitive Online Ski-Rental Amortizer (NEVER all-uses-before-non-uses!)
    const ski = new OnlineSkiRentalAmortizer(discoveryCost, savingsPerUse, 1n)
    let effUses = 0n
    let effNonUses = 0n
    for (const trace of amortizedTraces) {
      const occ = countNonOverlappingOccurrences(trace, info.ops)
      if (occ > 0n) {
        for (let k = 0n; k < occ; k += 1n) {
          ski.observeTask(true)
          effUses += 1n
        }
      } else {
        ski.observeTask(false)
        effNonUses += 1n
      }
    }
    if (!ski.status().promoted) {
      continue
    }

    // 2. Exact BigInt break-even with compatible-corpus bloat tax
    const be = checkExactBreakEven(discoveryCost, baseCost, reuseCost, effUses, effNonUses, 1n)
    if (!be.profitable) {
      continue
    }

    let execCost = 0n
    for (const op of info.ops) {
      execCost += actionCosts.get(op) ?? 1n
    }

    const candEntry: MorphismEntry = {
      id: `macro_${info.ops.join('_')}`,
      ops: info.ops,
      execCost,
      dlCost: computeVocabularyCodeLength(globalPrimCount, BigInt(currentLib.length + 1)),
      uses: info.uses,
      discoveryCost,
    }

    const isSubseq = (outer: readonly string[], inner: readonly string[]): boolean => {
      if (inner.length === 0 || inner.length >= outer.length) return false
      for (let i = 0; i <= outer.length - inner.length; i += 1) {
        let ok = true
        for (let j = 0; j < inner.length; j += 1) {
          if (outer[i + j] !== inner[j]) {
            ok = false
            break
          }
        }
        if (ok) return true
      }
      return false
    }

    // Refactor out redundant length-2 fragments subsumed by longer macros while preserving >=3 building blocks
    const withoutSubsumed = currentLib.filter(
      e => !(e.ops.length === 2 && info.ops.length >= 3 && isSubseq(info.ops, e.ops)),
    )

    const candAppend = enforceLibraryKraft([...currentLib, candEntry], globalPrimCount)
    const candRefactor = enforceLibraryKraft([...withoutSubsumed, candEntry], globalPrimCount)

    // Verify candidate still compresses strictly under dynamic full-vocabulary Kraft lengths
    const checkStrictCompress = (lib: readonly MorphismEntry[]): boolean => {
      const installed = lib.find(e => e.id === candEntry.id)
      const primDl = computeVocabularyCodeLength(compatPrimCount, BigInt(lib.length))
      return (
        installed !== undefined &&
        installed.dlCost < opLen * primDl &&
        verifyLibraryKraftInequality(lib, globalPrimCount).valid
      )
    }

    const mdlBefore = computeExtendedMDL(amortizedTraces, currentLib, compatPrimCount)
    const mdlAfterAppend = computeExtendedMDL(amortizedTraces, candAppend, compatPrimCount)
    const mdlAfterRefactor = computeExtendedMDL(amortizedTraces, candRefactor, compatPrimCount)

    if (
      checkStrictCompress(candRefactor) &&
      mdlAfterRefactor < mdlBefore &&
      mdlAfterRefactor <= mdlAfterAppend
    ) {
      currentLib = [...candRefactor]
      promoted.push(candEntry)
      existingKeys.add(key)
    } else if (checkStrictCompress(candAppend) && mdlAfterAppend < mdlBefore) {
      currentLib = [...candAppend]
      promoted.push(candEntry)
      existingKeys.add(key)
    }
  }

  const finalLib = enforceLibraryKraft(currentLib, globalPrimCount)
  return {
    library: finalLib,
    promoted,
    kraftReport: verifyLibraryKraftInequality(finalLib, globalPrimCount),
  }
}

// --- Move 2b-Refutable: Strictly Metered, Non-Deleting Equational Shortcut Discovery ---

export interface RefutableEquateDiscovery {
  readonly shortcuts: readonly RefutableShortcutRule[]
  readonly commutingPairs: readonly CommutingPairRule[]
  readonly probesExecuted: bigint
}

function observableStateSignature(problem: DiscreteProblem, stateKey: string | null): string {
  if (stateKey === null) {
    return 'X'
  }
  const obs = problem.observe(stateKey)
  const chSig = obs.channels.map(c => c.toString()).join(',')
  return `${obs.key}|[${chSig}]|${problem.isGoal(stateKey) ? 'G' : 'N'}`
}

/**
 * Discovers strictly REFUTABLE singleton dominance hypotheses (`expensive ~> cheaper`)
 * and pairwise commutativity hypotheses (`a o b ~ b o a`) via bounded local probing
 * comparing STRICTLY OBSERVABLE channel signatures (`observe(s)` + `isGoal(s)`), never
 * hidden raw state keys!
 *
 * CRITICAL INVARIANTS:
 *   1. Every single `problem.step` call runs through `problem`'s unbypassable fuel meter!
 *   2. NEVER deletes or overwrites primitive actions! Every inferred rule is explicitly
 *      refutable, validated against runtime counterexamples, and falls back to unpruned
 *      search on exhaustion.
 */
export function discoverRefutableShortcuts(
  problem: DiscreteProblem,
  maxProbeStates = 2,
  maxCommutingCheckActions = 5,
): RefutableEquateDiscovery {
  const actions = [...problem.actions].sort((a, b) => {
    if (a.cost !== b.cost) return a.cost < b.cost ? -1 : 1
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })

  // Collect up to `maxProbeStates` reachable states (strictly metered via problem.step!)
  // Deduplicate probe states by observable signature rather than hidden stateKey.
  const probeStates: string[] = [problem.startKey]
  const seenObsSigs = new Set<string>([observableStateSignature(problem, problem.startKey)])
  let probesExecuted = 0n

  // Step 1: Evaluate all singleton actions from startKey (and up to maxProbeStates)
  const sigByAction = new Map<string, string[]>()
  const firstStepByAction = new Map<string, string | null>()
  for (const act of actions) {
    sigByAction.set(act.id, [])
  }

  for (let pIdx = 0; pIdx < maxProbeStates && pIdx < probeStates.length; pIdx += 1) {
    const s = probeStates[pIdx]!
    for (const act of actions) {
      const nxt = problem.step(s, act.id)
      probesExecuted += 1n
      const obsSig = observableStateSignature(problem, nxt)
      sigByAction.get(act.id)!.push(obsSig)
      if (pIdx === 0) {
        firstStepByAction.set(act.id, nxt)
      }
      if (nxt !== null && !seenObsSigs.has(obsSig) && probeStates.length < maxProbeStates) {
        seenObsSigs.add(obsSig)
        probeStates.push(nxt)
      }
    }
  }

  // Group singletons by exact OBSERVABLE transition signature on probeStates
  const sigToBest = new Map<string, PrimitiveAction>()
  const shortcuts: RefutableShortcutRule[] = []
  const dominatedIds = new Set<string>()

  for (const act of actions) {
    const parts = sigByAction.get(act.id) ?? []
    if (parts.length === 0 || parts.every(x => x === 'X')) {
      continue
    }
    const sig = parts.join('||')
    const best = sigToBest.get(sig)
    if (best === undefined) {
      sigToBest.set(sig, act)
    } else if (best.cost < act.cost) {
      dominatedIds.add(act.id)
      shortcuts.push({
        id: `ref_eq_${act.id}_to_${best.id}`,
        fromOps: [act.id],
        toOps: [best.id],
        savedExecCost: act.cost - best.cost,
        probesVerified: BigInt(probeStates.length),
        invalidated: false,
        counterexampleKey: null,
      })
    }
  }

  // Step 2: Test pairwise commutativity (obs(a o b) == obs(b o a) on startKey) among the cheapest
  // non-dominated actions (bounded to <= maxCommutingCheckActions to keep fuel cost tight!)
  const nonDominated = actions.filter(a => !dominatedIds.has(a.id)).slice(0, maxCommutingCheckActions)

  const commutingPairs: CommutingPairRule[] = []
  for (let i = 0; i < nonDominated.length; i += 1) {
    const a = nonDominated[i]!
    const sa = firstStepByAction.get(a.id)
    if (sa === null || sa === undefined) continue
    for (let j = i + 1; j < nonDominated.length; j += 1) {
      const b = nonDominated[j]!
      const sb = firstStepByAction.get(b.id)
      if (sb === null || sb === undefined) continue
      const sab = problem.step(sa, b.id)
      probesExecuted += 1n
      const sba = problem.step(sb, a.id)
      probesExecuted += 1n
      if (
        sab !== null &&
        sba !== null &&
        observableStateSignature(problem, sab) === observableStateSignature(problem, sba)
      ) {
        const left = a.id < b.id ? a.id : b.id
        const right = a.id < b.id ? b.id : a.id
        commutingPairs.push({
          left,
          right,
          probesVerified: 1n,
          invalidated: false,
        })
      }
    }
  }

  return { shortcuts, commutingPairs, probesExecuted }
}

/**
 * Validates a single-step refutable shortcut rule `fromOps=[a] ~> toOps=[b]` on concrete
 * state `stateKey` strictly via observable signatures (metered through `problem.step`).
 * Returns `true` if the rule holds on `stateKey`, or `false` if a counterexample is detected!
 */
export function validateRefutableRuleOnState(
  rule: RefutableShortcutRule,
  problem: DiscreteProblem,
  stateKey: string,
): boolean {
  let curA: string | null = stateKey
  for (const op of rule.fromOps) {
    if (curA === null) break
    curA = problem.step(curA, op)
  }
  let curB: string | null = stateKey
  for (const op of rule.toOps) {
    if (curB === null) break
    curB = problem.step(curB, op)
  }
  return observableStateSignature(problem, curA) === observableStateSignature(problem, curB)
}

/**
 * Validates a refutable commuting pair `(left, right)` on `stateKey` via observable
 * signatures (metered through `problem.step`). Returns `false` if refuted!
 */
export function validateCommutingPairOnState(
  pair: CommutingPairRule,
  problem: DiscreteProblem,
  stateKey: string,
): boolean {
  const sL = problem.step(stateKey, pair.left)
  const sR = problem.step(stateKey, pair.right)
  const sLR = sL !== null ? problem.step(sL, pair.right) : null
  const sRL = sR !== null ? problem.step(sR, pair.left) : null
  return observableStateSignature(problem, sLR) === observableStateSignature(problem, sRL)
}

// --- Genuine Plotkin LGG Structural Anti-Unification & Generic Partial-Groupoid CSP ---

export interface PartialGroupoidAlgebra {
  readonly actions: readonly string[]
  readonly inverses: ReadonlySet<string> // "a|b"
  readonly compositions: ReadonlySet<string> // "c|a|b" meaning c o a = b
}

function invKey(a: string, b: string): string {
  return `${a}|${b}`
}

function compKey(c: string, a: string, b: string): string {
  return `${c}|${a}|${b}`
}

/**
 * Probes the immediate 1-step and 2-step transition neighborhood of `problem.startKey`
 * (100% fuel-metered via `problem.step`), comparing STRICTLY OBSERVABLE channel signatures
 * (`observe(s)`), and applies the 3 universal partial-groupoid algebraic closure laws.
 *
 * ZERO domain knowledge, ZERO hardcoded action names, ZERO hidden-state comparison!
 */
export function probePartialGroupoidAlgebra(
  problem: DiscreteProblem,
  maxNeighbors = 4,
): PartialGroupoidAlgebra {
  const s0 = problem.startKey
  const s0Obs = observableStateSignature(problem, s0)
  const actionIds = problem.actions.map(a => a.id).sort()
  const inverses = new Set<string>()
  const compositions = new Set<string>()

  const legalFromStart: { readonly id: string; readonly next: string; readonly obsSig: string }[] = []

  for (const id of actionIds) {
    const nxt = problem.step(s0, id)
    if (nxt !== null) {
      const nxtObs = observableStateSignature(problem, nxt)
      if (nxtObs !== s0Obs) {
        legalFromStart.push({ id, next: nxt, obsSig: nxtObs })
      }
    }
  }

  // Only explore neighbor transitions if at least 2 distinct outgoing moves exist from s0
  if (legalFromStart.length < 2) {
    return { actions: actionIds, inverses, compositions }
  }

  const boundedNeighbors = legalFromStart.slice(0, maxNeighbors)
  for (const first of boundedNeighbors) {
    for (const id of actionIds) {
      const nxt = problem.step(first.next, id)
      if (nxt === null) continue
      const nxtObs = observableStateSignature(problem, nxt)
      if (nxtObs === s0Obs) {
        inverses.add(invKey(first.id, id))
        inverses.add(invKey(id, first.id))
      } else {
        for (const other of legalFromStart) {
          if (other.id !== first.id && other.obsSig === nxtObs && id !== other.id) {
            compositions.add(compKey(id, first.id, other.id))
          }
        }
      }
    }
  }

  // Universal partial-groupoid closure (bounded deterministic fixed point):
  //   1. Triangle inverse: (c o a = b) & (c' o b = a) => inv(c, c')
  //   2. Right cancellation: (c o a = b) & inv(a, a') => b o a' = c
  //   3. Contravariant inversion: (c o a = b) & inv(a,a') & inv(b,b') & inv(c,c') => a' o c' = b'
  const parseTriple = (k: string): readonly [string, string, string] => {
    const p = k.split('|')
    return [p[0] ?? '', p[1] ?? '', p[2] ?? '']
  }

  const getInverse = (x: string): readonly string[] => {
    const out: string[] = []
    for (const y of actionIds) {
      if (inverses.has(invKey(x, y))) {
        out.push(y)
      }
    }
    return out
  }

  for (let iter = 0; iter < 4; iter += 1) {
    const beforeSize = inverses.size + compositions.size
    const curComps = [...compositions].map(parseTriple)

    for (const [c, a, b] of curComps) {
      // Law 1: Triangle inverse
      for (const [c2, a2, b2] of curComps) {
        if (a2 === b && b2 === a && c2 !== c) {
          inverses.add(invKey(c, c2))
          inverses.add(invKey(c2, c))
        }
      }
      // Law 2: Right cancellation
      for (const aInv of getInverse(a)) {
        if (b !== c && aInv !== c) {
          compositions.add(compKey(b, aInv, c))
        }
      }
      // Law 3: Contravariant inversion
      const aInvs = getInverse(a)
      const bInvs = getInverse(b)
      const cInvs = getInverse(c)
      for (const aInv of aInvs) {
        for (const bInv of bInvs) {
          for (const cInv of cInvs) {
            if (aInv !== bInv && cInv !== bInv) {
              compositions.add(compKey(aInv, cInv, bInv))
            }
          }
        }
      }
    }

    if (inverses.size + compositions.size === beforeSize) {
      break
    }
  }

  return { actions: actionIds, inverses, compositions }
}

/**
 * Exact Plotkin Least General Generalization (LGG) anti-unification of two equal-length
 * verified action sequences, extracting the common variable template AND all generic
 * partial-groupoid relational constraints (`distinct`, `inverse`, `compose`) satisfied by
 * both source instances.
 *
 * ZERO hardcoded Hanoi tables, ZERO domain-specific action names!
 */
export function antiUnifyActionSequences(
  seqA: readonly string[],
  seqB: readonly string[],
  algebra: PartialGroupoidAlgebra,
): PlotkinSchema | null {
  if (seqA.length < 3 || seqA.length !== seqB.length) {
    return null
  }
  let allSame = true
  for (let i = 0; i < seqA.length; i += 1) {
    if (seqA[i] !== seqB[i]) {
      allSame = false
      break
    }
  }
  if (allSame) {
    return null
  }

  // Canonical Plotkin LGG over ordered symbol pairs (a_i, b_i)
  const pairToVar = new Map<string, string>()
  const substA = new Map<string, string>()
  const substB = new Map<string, string>()
  const pattern: string[] = []
  const variables: string[] = []

  for (let i = 0; i < seqA.length; i += 1) {
    const a = seqA[i]!
    const b = seqB[i]!
    const pairKey = `${a}\u001f${b}`
    let v = pairToVar.get(pairKey)
    if (v === undefined) {
      v = `?v${variables.length}`
      pairToVar.set(pairKey, v)
      variables.push(v)
      substA.set(v, a)
      substB.set(v, b)
    }
    pattern.push(v)
  }

  if (variables.length < 2) {
    return null
  }

  const constraints: AlgebraicConstraint[] = []
  let hasRelationalLaw = false

  // Distinctness constraints
  for (let i = 0; i < variables.length; i += 1) {
    const va = variables[i]!
    for (let j = i + 1; j < variables.length; j += 1) {
      const vb = variables[j]!
      if (substA.get(va) !== substA.get(vb) && substB.get(va) !== substB.get(vb)) {
        constraints.push({ kind: 'distinct', a: va, b: vb })
      }
    }
  }

  // Inverse constraints
  for (let i = 0; i < variables.length; i += 1) {
    const va = variables[i]!
    for (let j = i + 1; j < variables.length; j += 1) {
      const vb = variables[j]!
      const a1 = substA.get(va)!
      const a2 = substA.get(vb)!
      const b1 = substB.get(va)!
      const b2 = substB.get(vb)!
      if (algebra.inverses.has(invKey(a1, a2)) && algebra.inverses.has(invKey(b1, b2))) {
        constraints.push({ kind: 'inverse', a: va, b: vb })
        hasRelationalLaw = true
      }
    }
  }

  // Composition constraints (c o a = b)
  for (const vc of variables) {
    for (const va of variables) {
      if (va === vc) continue
      for (const vb of variables) {
        if (vb === vc || vb === va) continue
        const cA = substA.get(vc)!
        const aA = substA.get(va)!
        const bA = substA.get(vb)!
        const cB = substB.get(vc)!
        const aB = substB.get(va)!
        const bB = substB.get(vb)!
        if (
          algebra.compositions.has(compKey(cA, aA, bA)) &&
          algebra.compositions.has(compKey(cB, aB, bB))
        ) {
          constraints.push({ kind: 'compose', c: vc, a: va, b: vb })
          hasRelationalLaw = true
        }
      }
    }
  }

  // Require at least one genuine relational law (inverse or compose) so transfer is grounded!
  if (!hasRelationalLaw) {
    return null
  }

  const sig = JSON.stringify({ pattern, constraints })
  const hash = createHash('sha256').update(sig).digest('hex').slice(0, 10)
  return {
    id: `plotkin_${pattern.length}_${hash}`,
    pattern,
    variables,
    constraints,
    dlCost: computeVocabularyCodeLength(BigInt(algebra.actions.length), 1n),
  }
}

/**
 * Generic deterministic CSP homomorphism matcher instantiating Plotkin relational
 * schemas onto any target problem purely via its probed partial-groupoid algebra.
 * ZERO hardcoded action names, ZERO peg logic!
 */
export function instantiatePlotkinSchemas(
  schemas: readonly PlotkinSchema[],
  problem: DiscreteProblem,
  maxInstantiationsPerSchema = 12,
): readonly MorphismEntry[] {
  if (schemas.length === 0) {
    return []
  }
  const minVars = schemas.reduce(
    (m, s) => (s.variables.length < m ? s.variables.length : m),
    schemas[0]!.variables.length,
  )
  if (problem.actions.length < minVars) {
    return []
  }

  // Metered local partial-groupoid probe on target problem
  const algebra = probePartialGroupoidAlgebra(problem)
  if (algebra.inverses.size === 0 && algebra.compositions.size === 0) {
    return []
  }

  const actionCosts = new Map<string, bigint>()
  for (const a of problem.actions) {
    actionCosts.set(a.id, a.cost)
  }

  const out: MorphismEntry[] = []
  const seenOps = new Set<string>()

  // Instantiate highest-compression (longest) matching Plotkin schemas first
  const sortedSchemas = [...schemas].sort((a, b) => {
    if (b.pattern.length !== a.pattern.length) return b.pattern.length - a.pattern.length
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })

  let matchedTierLen = 0

  for (const schema of sortedSchemas) {
    if (matchedTierLen > 0 && schema.pattern.length < matchedTierLen) {
      break
    }
    const vars = schema.variables
    const binding = new Map<string, string>()
    let foundForSchema = 0

    const isConsistent = (): boolean => {
      for (const c of schema.constraints) {
        if (c.kind === 'distinct') {
          const va = binding.get(c.a)
          const vb = binding.get(c.b)
          if (va !== undefined && vb !== undefined && va === vb) return false
        } else if (c.kind === 'inverse') {
          const va = binding.get(c.a)
          const vb = binding.get(c.b)
          if (va !== undefined && vb !== undefined && !algebra.inverses.has(invKey(va, vb))) {
            return false
          }
        } else if (c.kind === 'compose') {
          const vc = binding.get(c.c)
          const va = binding.get(c.a)
          const vb = binding.get(c.b)
          if (
            vc !== undefined &&
            va !== undefined &&
            vb !== undefined &&
            !algebra.compositions.has(compKey(vc, va, vb))
          ) {
            return false
          }
        }
      }
      return true
    }

    const backtrack = (idx: number): void => {
      if (foundForSchema >= maxInstantiationsPerSchema) return
      if (idx === vars.length) {
        const ops = schema.pattern.map(v => binding.get(v) ?? '')
        if (ops.some(o => o === '')) return
        const key = ops.join(',')
        if (!seenOps.has(key)) {
          seenOps.add(key)
          let execCost = 0n
          for (const op of ops) {
            execCost += actionCosts.get(op) ?? 1n
          }
          out.push({
            id: `inst_${schema.id}_${foundForSchema}`,
            ops,
            execCost,
            dlCost: schema.dlCost,
            uses: 2n,
            discoveryCost: 2n,
          })
          foundForSchema += 1
        }
        return
      }

      const v = vars[idx]!
      for (const act of algebra.actions) {
        binding.set(v, act)
        if (isConsistent()) {
          backtrack(idx + 1)
        }
        binding.delete(v)
        if (foundForSchema >= maxInstantiationsPerSchema) return
      }
    }

    backtrack(0)
    if (foundForSchema > 0 && matchedTierLen === 0) {
      matchedTierLen = schema.pattern.length
    }
  }

  return out
}

// ============================================================================
// 5. Minimal Agent State & Content-Addressed Digest (Pure BigInt MetaPolicy)
// ============================================================================

export type SearchSchedule =
  | 'astar_then_levin'
  | 'bidirectional_then_astar'
  | 'and_or_then_astar'

export interface MetaPolicy {
  readonly frontierWidth: bigint
  readonly maxMacroLength: bigint
  readonly breakEvenHorizon: bigint
  readonly onlineCegarSplits: bigint
  readonly onlineEquateProbes: bigint
  readonly searchSchedule: SearchSchedule
}

export interface AgentState {
  readonly id: string
  readonly generation: bigint
  readonly parentIds: readonly string[]
  readonly quotient: PredicateNode
  readonly library: readonly MorphismEntry[]
  readonly schemas: readonly PlotkinSchema[]
  readonly refutableShortcuts: readonly RefutableShortcutRule[]
  readonly commutingPairs: readonly CommutingPairRule[]
  readonly potentials: TropicalPotentialTable
  readonly policy: MetaPolicy
}

export function createInitialAgent(
  id: string,
  policyOverrides?: Partial<MetaPolicy>,
): AgentState {
  return {
    id,
    generation: 0n,
    parentIds: [],
    quotient: makeRootLeaf(0),
    library: [],
    schemas: [],
    refutableShortcuts: [],
    commutingPairs: [],
    potentials: emptyPotentialTable(),
    policy: {
      frontierWidth: policyOverrides?.frontierWidth ?? 4n,
      maxMacroLength: policyOverrides?.maxMacroLength ?? 2n,
      breakEvenHorizon: policyOverrides?.breakEvenHorizon ?? 2n,
      onlineCegarSplits: policyOverrides?.onlineCegarSplits ?? 0n,
      onlineEquateProbes: policyOverrides?.onlineEquateProbes ?? 0n,
      searchSchedule: policyOverrides?.searchSchedule ?? 'astar_then_levin',
    },
  }
}

export function serializeAgentState(agent: AgentState): string {
  const serializeNode = (n: PredicateNode): unknown => {
    if (n.kind === 'leaf') {
      return { k: 'L', c: n.classId ?? 0 }
    }
    return {
      k: 'B',
      p: n.predicateId ?? '',
      f: n.onFalse !== undefined ? serializeNode(n.onFalse) : null,
      t: n.onTrue !== undefined ? serializeNode(n.onTrue) : null,
    }
  }

  const serializeCost = (c: DiscreteCost): string => (c.kind === 'inf' ? 'inf' : c.value.toString())
  const serializeQuasimetric = (q: unknown): unknown => {
    const view = inspectTrustedQuasimetricForCanonicalization(q)
    if (view === null) {
      return null
    }
    if (view.kind === 'cyclic_coord_quasimetric') {
      return {
        k: 'cyc',
        m: view.modulus.toString(),
        e: view.entries.map(([key, val]) => [key, val.toString()]),
      }
    }
    return {
      k: 'lm',
      keys: [...view.keys],
      anchors: [...view.anchorKeys],
      fwd: view.forwardTable.map(row => row.map(serializeCost)),
      rev: view.reverseTable.map(row => row.map(serializeCost)),
      cyc: view.cyclicCoords.map(c => serializeQuasimetric(c)),
    }
  }
  const landmarkSerialized =
    agent.potentials.landmark !== null && agent.potentials.landmark !== undefined
      ? serializeQuasimetric(agent.potentials.landmark)
      : null

  const canonical = {
    id: agent.id,
    generation: agent.generation.toString(),
    parentIds: [...agent.parentIds],
    quotient: serializeNode(agent.quotient),
    library: agent.library.map(m => ({
      id: m.id,
      ops: [...m.ops],
      execCost: m.execCost.toString(),
      dlCost: m.dlCost.toString(),
      uses: m.uses.toString(),
      discoveryCost: m.discoveryCost.toString(),
    })),
    schemas: agent.schemas.map(s => ({
      id: s.id,
      pattern: [...s.pattern],
      constraints: s.constraints,
      dlCost: s.dlCost.toString(),
    })),
    refutableShortcuts: agent.refutableShortcuts.map(r => ({
      id: r.id,
      fromOps: [...r.fromOps],
      toOps: [...r.toOps],
      saved: r.savedExecCost.toString(),
      inv: r.invalidated,
    })),
    commutingPairs: agent.commutingPairs.map(c => ({
      l: c.left,
      r: c.right,
      inv: c.invalidated,
    })),
    potentials: {
      goalClasses: [...agent.potentials.goalClasses],
      classes: [...agent.potentials.classes],
      ...(landmarkSerialized !== null ? { landmark: landmarkSerialized } : {}),
    },
    policy: {
      frontierWidth: agent.policy.frontierWidth.toString(),
      maxMacroLength: agent.policy.maxMacroLength.toString(),
      breakEvenHorizon: agent.policy.breakEvenHorizon.toString(),
      onlineCegarSplits: agent.policy.onlineCegarSplits.toString(),
      onlineEquateProbes: agent.policy.onlineEquateProbes.toString(),
      searchSchedule: agent.policy.searchSchedule,
    },
  }
  return JSON.stringify(canonical)
}

export function hashAgentState(agent: AgentState): string {
  return createHash('sha256').update(serializeAgentState(agent)).digest('hex').slice(0, 16)
}

// ============================================================================
// 6. Object-Level Solver (100% Fuel-Metered, Unit-Pure, Zero Hidden Peeking)
// ============================================================================

export interface AgentRuntimeOptions {
  readonly enableCegarSplit?: boolean
  readonly enableBisimMerge?: boolean
  readonly enableTropicalPotentials?: boolean
  readonly enableComposeMacros?: boolean
  readonly enableEquateShortcuts?: boolean
  readonly enableSchemaTransfer?: boolean
  readonly primitiveAlphabetSize?: bigint
}

export interface ObservableContradictionPair {
  readonly positive: ObservableEventTrace
  readonly negative: ObservableEventTrace
}

export interface SolveResult {
  readonly solved: boolean
  readonly verified: boolean
  readonly ops: readonly string[]
  readonly execCost: bigint
  readonly stepsUsed: bigint
  readonly budgetExceeded: boolean
  readonly hypothesesInvalidated: bigint
  readonly invalidatedShortcutIds: readonly string[]
  readonly invalidatedCommutingKeys: readonly string[]
  readonly counterexamples: readonly ObservableContradictionPair[]
  readonly observedEdges: readonly QuotientEdge[]
  readonly observedWitnesses: readonly QuotientTransitionWitness[]
  readonly goalClasses: readonly number[]
  readonly contingentPolicy?: ContingentPolicyTree<string, ObservableObservation> | null
  readonly contingentWorstCaseCost?: DiscreteCost
  readonly viabilityKernelSize?: bigint
}

interface SearchOperator {
  readonly id: string
  readonly ops: readonly string[]
  readonly execCost: bigint
  readonly dlCost: bigint
  readonly isMacro: boolean
}

interface SearchNode {
  readonly rankedBelief: RankedBelief<string>
  readonly belief: FiniteBeliefSet<string>
  readonly trace: ObservableEventTrace
  readonly ops: readonly string[]
  readonly lastPrim: string
  readonly gExec: bigint
  readonly dlCost: bigint
  readonly fExec: bigint
  readonly fDl: bigint
  readonly lexKey: string
}

/**
 * Computes a bounded fuel-metered Base v2 Viability Kernel (`Win(G_viable)`) for any
 * `DiscreteProblem` exposing an `isSafe` predicate.
 * - Caps pre-pass exploration strictly to `meter.maxSteps / 4n` (leaving >= 75% fuel for search).
 * - Whenever bounded BFS truncates (`discovered.length >= maxStates` or pre-pass cap hit),
 *   treats unexpanded safe frontier states and truncated-out safe targets optimistically as
 *   self-looping unknown-safe boundaries (a sound over-approximation of `Win(G_viable)` so
 *   safe ancestors never collapse to empty while proven-inviable dead ends are still pruned!).
 */
export function computeProblemViabilityKernel(
  meteredProblem: DiscreteProblem,
  meter: BoundaryStepMeter,
  isBudgetExceeded: () => boolean,
  maxStates = 64,
): ViabilityKernelResult | null {
  if (meteredProblem.isSafe === undefined) {
    return null
  }
  const isSafeFn = meteredProblem.isSafe
  const actionIds = meteredProblem.actions.map(a => a.id).sort()
  const discovered: string[] = []
  const seen = new Set<string>()
  const fullyExpanded = new Set<string>()
  const transCache = new Map<string, Map<string, string | null>>()
  let sawTruncatedTarget = false

  for (const s of meteredProblem.initialBeliefKeys) {
    if (!seen.has(s)) {
      seen.add(s)
      discovered.push(s)
    }
  }

  const startSteps = meter.stepsUsed()
  const prePassCap = meter.maxSteps / 4n
  const hasPrePassFuel = (): boolean =>
    meter.stepsUsed() - startSteps < prePassCap &&
    meter.stepsUsed() < meter.maxSteps &&
    !isBudgetExceeded()

  let head = 0
  while (head < discovered.length && discovered.length < maxStates && hasPrePassFuel()) {
    const cur = discovered[head]!
    head += 1
    const row = new Map<string, string | null>()
    transCache.set(cur, row)
    let completedAllActions = true
    for (const act of actionIds) {
      if (!hasPrePassFuel()) {
        completedAllActions = false
        break
      }
      const nxt = meteredProblem.step(cur, act)
      row.set(act, nxt)
      if (nxt !== null && !seen.has(nxt)) {
        if (discovered.length < maxStates) {
          seen.add(nxt)
          discovered.push(nxt)
        } else {
          sawTruncatedTarget = true
        }
      }
    }
    if (completedAllActions) {
      fullyExpanded.add(cur)
    }
  }

  const truncated = discovered.some(s => !fullyExpanded.has(s)) || sawTruncatedTarget
  if (!truncated) {
    return computeViabilityKernel<string, string>(
      discovered,
      IDENTITY_KEY,
      actionIds,
      (s, a) => transCache.get(s)?.get(a) ?? null,
      isSafeFn,
    )
  }

  const TRUNCATED_SAFE_BOUNDARY = '__link_truncated_safe_boundary__'
  const kernelStates = [...discovered, TRUNCATED_SAFE_BOUNDARY]
  const baseKernel = computeViabilityKernel<string, string>(
    kernelStates,
    IDENTITY_KEY,
    actionIds,
    (s, a) => {
      if (s === TRUNCATED_SAFE_BOUNDARY) {
        return TRUNCATED_SAFE_BOUNDARY
      }
      const row = transCache.get(s)
      if (row !== undefined && row.has(a)) {
        const nxt = row.get(a) ?? null
        if (nxt === null) {
          return null
        }
        if (seen.has(nxt)) {
          return nxt
        }
        return isSafeFn(nxt) ? TRUNCATED_SAFE_BOUNDARY : null
      }
      if (!fullyExpanded.has(s)) {
        return isSafeFn(s) ? TRUNCATED_SAFE_BOUNDARY : null
      }
      return null
    },
    s => s === TRUNCATED_SAFE_BOUNDARY || isSafeFn(s),
  )

  const cleanedViableKeys = new Set<string>()
  for (const k of baseKernel.viableKeys) {
    if (k !== TRUNCATED_SAFE_BOUNDARY) {
      cleanedViableKeys.add(k)
    }
  }

  return Object.freeze({
    viableKeys: cleanedViableKeys,
    iterations: baseKernel.iterations,
    isViable: (key: string): boolean => {
      if (seen.has(key)) {
        return cleanedViableKeys.has(key)
      }
      // Sound over-approximation for states beyond the bounded BFS horizon
      return isSafeFn(key)
    },
  })
}

/**
 * Executes a single unit-pure search pass over `meteredProblem` backed by Base v2
 * `RankedBelief<string>` and optional `ViabilityKernelResult`:
 *   - When `execCostMode` is true (`maxExecCost !== undefined`), orders strictly by
 *     `(fExec = g_exec + h_q, g_exec, dlCost, lexKey)` and returns goals at HEAP-POP TIME!
 *   - Otherwise orders strictly by `(fDl = dlCost, g_exec, lexKey)` including `+ stopLength`.
 *   - Every `step` call flows through `meteredProblem`'s unbypassable fuel meter!
 *   - Validates refuted shortcuts & commuting pairs across the FULL visited trace (zero 32-state cap!)
 *     and returns all invalidated IDs so callers persist `invalidated = true` across tasks.
 */
function runSingleSearchPass(
  quotient: PredicateNode,
  potentials: TropicalPotentialTable,
  operators: readonly SearchOperator[],
  deferredPrimitives: readonly SearchOperator[],
  activeShortcuts: readonly RefutableShortcutRule[],
  activeCommuting: readonly CommutingPairRule[],
  commutingSet: ReadonlySet<string>,
  stopLength: bigint,
  viabilityKernel: ViabilityKernelResult | null,
  meteredProblem: DiscreteProblem,
  meter: BoundaryStepMeter,
  isBudgetExceeded: () => boolean,
  enableTropical: boolean,
  enableCegar: boolean,
): {
  readonly solved: boolean
  readonly ops: readonly string[]
  readonly execCost: bigint
  readonly hypothesesInvalidated: bigint
  readonly invalidatedShortcutIds: readonly string[]
  readonly invalidatedCommutingKeys: readonly string[]
  readonly counterexamples: readonly ObservableContradictionPair[]
  readonly observedEdges: readonly QuotientEdge[]
  readonly observedWitnesses: readonly QuotientTransitionWitness[]
  readonly goalClasses: readonly number[]
} {
  const execCostMode = meteredProblem.maxExecCost !== undefined
  const observedEdges: QuotientEdge[] = []
  const observedWitnesses: QuotientTransitionWitness[] = []
  const discoveredGoalClasses = new Set<number>()
  const counterexamples: ObservableContradictionPair[] = []
  const seenCe = new Set<string>()
  const invalidatedShortcutIds = new Set<string>()
  const invalidatedCommutingKeys = new Set<string>()
  let hypothesesInvalidated = 0n

  const recordCe = (positive: ObservableEventTrace, negative: ObservableEventTrace): void => {
    if (counterexamples.length >= 16) return
    const k = `${JSON.stringify(positive, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))}|${JSON.stringify(negative, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))}`
    if (!seenCe.has(k)) {
      seenCe.add(k)
      counterexamples.push({ positive, negative })
    }
  }

  const startRanked = RankedBelief.fromUniformStates(meteredProblem.initialBeliefKeys, IDENTITY_KEY)
  const startBelief = startRanked.plausibleCut(ZERO_COST)
  const startTrace = buildAgentEventTrace(startBelief, meteredProblem, [])
  const startClass = classifyTrace(quotient, startTrace)

  if (startBelief.allSatisfyGoal(meteredProblem.isGoal)) {
    discoveredGoalClasses.add(startClass)
    return {
      solved: true,
      ops: [],
      execCost: 0n,
      hypothesesInvalidated,
      invalidatedShortcutIds: [],
      invalidatedCommutingKeys: [],
      counterexamples,
      observedEdges,
      observedWitnesses,
      goalClasses: [startClass],
    }
  }

  const computeExecHeuristic = (cls: number): bigint => {
    if (!enableTropical || potentials.landmark === null) {
      return 0n
    }
    const td = tropicalDistanceToGoalSet(potentials, cls)
    return isFiniteCost(td) ? td.value : 0n
  }

  const perceiveKey = (b: FiniteBeliefSet<string>, cls: number): string => {
    const obs = beliefObservation(b, meteredProblem)
    return `${obs.key}#z${cls}`
  }

  const stepRankedBelief = (rb: RankedBelief<string>, prim: string): RankedBelief<string> | null => {
    const states = rb.mostPlausibleStates()
    if (states.length === 0) return null
    const transCache = new Map<string, readonly WeightedTransitionOutcome<string>[]>()
    for (const s of states) {
      const nxt = meteredProblem.step(s, prim)
      if (nxt === null) {
        return null
      }
      transCache.set(s, [Object.freeze({ next: nxt, transCost: ZERO_COST })])
    }
    const upd = rb.stepWithDiscrepancy<string, null>(
      prim,
      s => transCache.get(s) ?? [],
      null,
      () => ZERO_COST,
      ZERO_COST,
    )
    return upd.belief.isEmpty() ? null : upd.belief
  }

  const beliefIsViable = (b: FiniteBeliefSet<string>): boolean => {
    if (viabilityKernel === null) return true
    for (const s of b.states()) {
      if (!viabilityKernel.isViable(s)) {
        return false
      }
    }
    return true
  }

  // Two-phase stratified search: Phase 0 uses active operators + commuting canonical order;
  // Phase 1 (completeness fallback!) restores ALL deferred primitives and drops commuting
  // restriction if Phase 0 exhausts without reaching a goal (guaranteeing 100% soundness!).
  const hasRefutableRestrictions = deferredPrimitives.length > 0 || commutingSet.size > 0
  const maxPhases = hasRefutableRestrictions ? 2 : 1

  for (let phase = 0; phase < maxPhases; phase += 1) {
    if (meter.stepsUsed() >= meter.maxSteps || isBudgetExceeded()) {
      break
    }

    const phaseOps: readonly SearchOperator[] =
      phase === 0 ? operators : [...operators, ...deferredPrimitives]
    const useCommutingFilter = phase === 0 && commutingSet.size > 0

    // Full unique replay trace visited states for complete refutable-rule validation (ZERO 32-state cap!)
    const visitedForValidation = new Set<string>([meteredProblem.startKey])

    const open = new BinaryMinHeap<SearchNode>((a, b) => {
      if (execCostMode) {
        if (a.fExec !== b.fExec) return a.fExec < b.fExec ? -1 : 1
        if (a.gExec !== b.gExec) return a.gExec < b.gExec ? -1 : 1
        if (a.dlCost !== b.dlCost) return a.dlCost < b.dlCost ? -1 : 1
      } else {
        if (a.fDl !== b.fDl) return a.fDl < b.fDl ? -1 : 1
        if (a.gExec !== b.gExec) return a.gExec < b.gExec ? -1 : 1
      }
      return a.lexKey < b.lexKey ? -1 : a.lexKey > b.lexKey ? 1 : 0
    })

    const visitedPerceived = new Map<
      string,
      { readonly trace: ObservableEventTrace; readonly bestMetric: bigint; readonly beliefSize: bigint }
    >()
    const observedOutcomes = new Map<string, Map<string, string>>()
    const observedSelfObsActions = new Set<string>()
    const checkedSelfObsOnce = new Set<string>()
    const checkedCollisionKeys = new Set<string>()

    const startKey = perceiveKey(startBelief, startClass)
    visitedPerceived.set(startKey, {
      trace: startTrace,
      bestMetric: execCostMode ? 0n : stopLength,
      beliefSize: startBelief.size(),
    })

    // Charge dedicated stop token +l(⊥) in every program's DL
    open.push({
      rankedBelief: startRanked,
      belief: startBelief,
      trace: startTrace,
      ops: [],
      lastPrim: '',
      gExec: 0n,
      dlCost: stopLength,
      fExec: computeExecHeuristic(startClass),
      fDl: stopLength,
      lexKey: '',
    })

    let bestGoalNode: SearchNode | null = null

    while (!open.isEmpty() && meter.stepsUsed() < meter.maxSteps && !isBudgetExceeded()) {
      const cur = open.pop()
      if (cur === undefined) break

      // Heap-pop time goal return in execCostMode guarantees optimal gExec!
      if (cur.belief.allSatisfyGoal(meteredProblem.isGoal)) {
        const goalCls = classifyTrace(quotient, cur.trace)
        discoveredGoalClasses.add(goalCls)
        return {
          solved: true,
          ops: cur.ops,
          execCost: cur.gExec,
          hypothesesInvalidated,
          invalidatedShortcutIds: [...invalidatedShortcutIds].sort(),
          invalidatedCommutingKeys: [...invalidatedCommutingKeys].sort(),
          counterexamples,
          observedEdges,
          observedWitnesses,
          goalClasses: [...discoveredGoalClasses].sort((a, b) => a - b),
        }
      }

      const curClass = classifyTrace(quotient, cur.trace)
      const curObs = beliefObservation(cur.belief, meteredProblem)
      const curPKey = perceiveKey(cur.belief, curClass)
      let curOutMap = observedOutcomes.get(curPKey)
      if (curOutMap === undefined) {
        curOutMap = new Map<string, string>()
        observedOutcomes.set(curPKey, curOutMap)
      }

      for (const op of phaseOps) {
        if (meter.stepsUsed() >= meter.maxSteps || isBudgetExceeded()) {
          break
        }

        // Exact execution-cost admissibility prune (reads only public action cost, 0 fuel!)
        const nextGExec = cur.gExec + op.execCost
        if (
          meteredProblem.maxExecCost !== undefined &&
          nextGExec > meteredProblem.maxExecCost
        ) {
          continue
        }

        // Refutable commuting partial-order canonicalization in Phase 0
        if (
          useCommutingFilter &&
          !op.isMacro &&
          cur.lastPrim !== '' &&
          op.id < cur.lastPrim &&
          commutingSet.has(`${op.id}|${cur.lastPrim}`)
        ) {
          continue
        }

        // Execute operator sequence through meteredProblem.step via Base v2 RankedBelief!
        let curRanked: RankedBelief<string> | null = cur.rankedBelief
        let nextHistory: ObservableStepRecord[] = [...(cur.trace.history ?? [])]
        let applied = true

        for (const prim of op.ops) {
          if (curRanked === null || meter.stepsUsed() >= meter.maxSteps || isBudgetExceeded()) {
            applied = false
            break
          }
          const preBelief = curRanked.plausibleCut(ZERO_COST)
          const preObs = beliefObservation(preBelief, meteredProblem)
          const preSize = preBelief.size()
          const steppedRanked = stepRankedBelief(curRanked, prim)
          if (steppedRanked === null) {
            applied = false
            break
          }
          // Record observable history step (using pre-step observable channels + |b|)
          nextHistory.push({
            action: prim,
            channels: [preSize, ...preObs.channels],
          })
          curRanked = steppedRanked
        }

        if (!applied || curRanked === null) {
          if (!op.isMacro) {
            curOutMap.set(op.id, 'X')
            observedWitnesses.push({
              fromClass: curClass,
              actionId: op.id,
              toClass: null,
              isGoalState: cur.belief.allSatisfyGoal(meteredProblem.isGoal),
              cost: op.execCost,
            })
          }
          continue
        }

        const curBelief = curRanked.plausibleCut(ZERO_COST)

        // Base v2 Viability-Kernel Admissibility Gate (prune transitions leaving Win(G_viable))
        if (!beliefIsViable(curBelief)) {
          continue
        }

        for (const st of curBelief.states()) {
          visitedForValidation.add(st)
        }

        const nextTrace = buildAgentEventTrace(curBelief, meteredProblem, nextHistory)
        const nextClass = classifyTrace(quotient, nextTrace)
        const nextGoal = curBelief.allSatisfyGoal(meteredProblem.isGoal)
        const nextOps = [...cur.ops, ...op.ops]
        const nextDL = cur.dlCost + op.dlCost

        if (!op.isMacro) {
          observedEdges.push({
            fromClass: curClass,
            toClass: nextClass,
            actionId: op.id,
            cost: op.execCost,
          })
          observedWitnesses.push({
            fromClass: curClass,
            actionId: op.id,
            toClass: nextClass,
            isGoalState: cur.belief.allSatisfyGoal(meteredProblem.isGoal),
            cost: op.execCost,
          })
        }

        if (nextGoal) {
          discoveredGoalClasses.add(nextClass)
          const goalNode: SearchNode = {
            rankedBelief: curRanked,
            belief: curBelief,
            trace: nextTrace,
            ops: nextOps,
            lastPrim: op.ops[op.ops.length - 1] ?? '',
            gExec: nextGExec,
            dlCost: nextDL,
            fExec: nextGExec,
            fDl: nextDL,
            lexKey: nextOps.join(','),
          }
          if (!execCostMode) {
            return {
              solved: true,
              ops: nextOps,
              execCost: nextGExec,
              hypothesesInvalidated,
              invalidatedShortcutIds: [...invalidatedShortcutIds].sort(),
              invalidatedCommutingKeys: [...invalidatedCommutingKeys].sort(),
              counterexamples,
              observedEdges,
              observedWitnesses,
              goalClasses: [...discoveredGoalClasses].sort((a, b) => a - b),
            }
          }
          // In execCostMode, push goal onto min-heap so it is returned strictly at heap-pop time!
          if (bestGoalNode === null || nextGExec < bestGoalNode.gExec) {
            bestGoalNode = goalNode
          }
          open.push(goalNode)
          continue
        }

        const nextObs = beliefObservation(curBelief, meteredProblem)
        if (!op.isMacro) {
          curOutMap.set(op.id, nextObs.key)
        }
        const pKey = perceiveKey(curBelief, nextClass)
        const prev = visitedPerceived.get(pKey)
        const visitMetric = execCostMode ? nextGExec : nextDL

        if (prev !== undefined) {
          // Purely OBSERVABLE contradiction detection (ZERO peeking at hidden state keys!):
          //   Case 1: Epistemic cardinality changed (|b'| != |b|) inside the same quotient class!
          if (enableCegar && curBelief.size() !== prev.beliefSize) {
            if (curBelief.size() < prev.beliefSize) {
              recordCe(nextTrace, prev.trace)
            } else {
              recordCe(prev.trace, nextTrace)
            }
          } else if (
            // Case 2: Self-observation action succeeded (same raw obs.key as before action);
            // probe ONCE if repeating that action now fails -> genuine latent-state toggle!
            enableCegar &&
            !op.isMacro &&
            nextObs.key === curObs.key &&
            !checkedSelfObsOnce.has(`${curObs.key}|${op.id}`) &&
            meter.stepsUsed() < meter.maxSteps &&
            !isBudgetExceeded()
          ) {
            checkedSelfObsOnce.add(`${curObs.key}|${op.id}`)
            const repeat = curBelief.stepAction(meteredProblem.step, op.id, true)
            if (repeat === null) {
              observedSelfObsActions.add(op.id)
              recordCe(nextTrace, cur.trace)
            }
          } else if (
            // Case 3: Pure observable bisimulation contradiction on confirmed self-observation toggles
            enableCegar &&
            observedSelfObsActions.size > 0 &&
            !checkedCollisionKeys.has(`${pKey}@${nextOps.join(',')}`) &&
            meter.stepsUsed() < meter.maxSteps &&
            !isBudgetExceeded()
          ) {
            const prevOut = observedOutcomes.get(pKey)
            if (prevOut !== undefined) {
              checkedCollisionKeys.add(`${pKey}@${nextOps.join(',')}`)
              for (const selfAct of observedSelfObsActions) {
                if (meter.stepsUsed() >= meter.maxSteps || isBudgetExceeded()) break
                const prevResult = prevOut.get(selfAct)
                if (prevResult === undefined) continue
                const probe = curBelief.stepAction(meteredProblem.step, selfAct, true)
                const curResult =
                  probe === null ? 'X' : beliefObservation(probe, meteredProblem).key
                if (curResult !== prevResult) {
                  if (prevResult === 'X') {
                    recordCe(prev.trace, nextTrace)
                  } else {
                    recordCe(nextTrace, prev.trace)
                  }
                  break
                }
              }
            }
          }

          if (visitMetric >= prev.bestMetric) {
            continue
          }
        }

        visitedPerceived.set(pKey, {
          trace: nextTrace,
          bestMetric: visitMetric,
          beliefSize: curBelief.size(),
        })

        const hExec = computeExecHeuristic(nextClass)
        open.push({
          rankedBelief: curRanked,
          belief: curBelief,
          trace: nextTrace,
          ops: nextOps,
          lastPrim: op.ops[op.ops.length - 1] ?? '',
          gExec: nextGExec,
          dlCost: nextDL,
          fExec: nextGExec + hExec,
          fDl: nextDL,
          lexKey: nextOps.join(','),
        })
      }
    }

    // If fuel expired while a verified goal node was already queued in open, return best queued goal
    if (bestGoalNode !== null) {
      return {
        solved: true,
        ops: bestGoalNode.ops,
        execCost: bestGoalNode.gExec,
        hypothesesInvalidated,
        invalidatedShortcutIds: [...invalidatedShortcutIds].sort(),
        invalidatedCommutingKeys: [...invalidatedCommutingKeys].sort(),
        counterexamples,
        observedEdges,
        observedWitnesses,
        goalClasses: [...discoveredGoalClasses].sort((a, b) => a - b),
      }
    }

    // If Phase 0 exhausted without solving, validate ALL active refutable shortcuts AND
    // commuting pairs across the FULL visited trace (zero 32-state cap!) and record invalidations!
    if (phase === 0 && maxPhases === 2) {
      for (const rule of activeShortcuts) {
        if (rule.invalidated || invalidatedShortcutIds.has(rule.id)) continue
        for (const st of visitedForValidation) {
          if (meter.stepsUsed() + 2n >= meter.maxSteps || isBudgetExceeded()) break
          const ok = validateRefutableRuleOnState(rule, meteredProblem, st)
          if (!ok) {
            hypothesesInvalidated += 1n
            invalidatedShortcutIds.add(rule.id)
            break
          }
        }
      }
      for (const pair of activeCommuting) {
        const pairKey = `${pair.left}|${pair.right}`
        if (pair.invalidated || invalidatedCommutingKeys.has(pairKey)) continue
        for (const st of visitedForValidation) {
          if (meter.stepsUsed() + 4n >= meter.maxSteps || isBudgetExceeded()) break
          const ok = validateCommutingPairOnState(pair, meteredProblem, st)
          if (!ok) {
            hypothesesInvalidated += 1n
            invalidatedCommutingKeys.add(pairKey)
            break
          }
        }
      }
    }
  }

  return {
    solved: false,
    ops: [],
    execCost: 0n,
    hypothesesInvalidated,
    invalidatedShortcutIds: [...invalidatedShortcutIds].sort(),
    invalidatedCommutingKeys: [...invalidatedCommutingKeys].sort(),
    counterexamples,
    observedEdges,
    observedWitnesses,
    goalClasses: [...discoveredGoalClasses].sort((a, b) => a - b),
  }
}

/**
 * Deterministic object-level solver for `LinkAgent`.
 *
 * Unified around Base v2 canonical primitives:
 *   - `RankedBelief<string>` for belief-state tracking & active observation filtering
 *   - `computeViabilityKernel` for hard viability-kernel admissibility filtering (`isSafe`)
 *   - `planContingentPolicy` (`ContingentPolicyTree`) for closed-loop active-sensing tasks
 *   - Full-vocabulary Kraft prefix codes over `A u M_lib u {⊥}` charging `+l(⊥)`
 *   - Unbypassable BigInt fuel meter (`createFuelMeteredStep`) on every step and probe
 */
export function solveProblem(
  agent: AgentState,
  problem: DiscreteProblem,
  budget: bigint,
  options: AgentRuntimeOptions = {},
  externalHandle?: MeteredProblemHandle,
): SolveResult {
  const enableCegar = options.enableCegarSplit ?? true
  const enableTropical = options.enableTropicalPotentials ?? true
  const enableEquate = options.enableEquateShortcuts ?? true
  const enableTransfer = options.enableSchemaTransfer ?? true

  const handle = externalHandle ?? createMeteredProblem(problem, budget)
  const meteredProblem = handle.problem
  const meter = handle.meter

  const validActionIds = new Set<string>(meteredProblem.actions.map(a => a.id))
  const actionCosts = new Map<string, bigint>()
  for (const a of meteredProblem.actions) {
    actionCosts.set(a.id, a.cost)
  }

  // 0. Base v2 Viability Kernel (`Win(G_viable)`) when problem specifies a safety invariant
  const viabilityKernel = computeProblemViabilityKernel(
    meteredProblem,
    meter,
    handle.isBudgetExceeded,
    64,
  )

  // 0b. Base v2 Closed-Loop Active Sensing (`planContingentPolicy` over `RankedBelief<string>`)
  if (meteredProblem.activeSensing && meteredProblem.initialBeliefKeys.length > 1) {
    const initialRanked = RankedBelief.fromUniformStates(
      meteredProblem.initialBeliefKeys,
      IDENTITY_KEY,
    )
    const remainingBudget =
      meter.maxSteps > meter.stepsUsed() ? meter.maxSteps - meter.stepsUsed() : 0n
    const contingent = planContingentPolicy<string, string, ObservableObservation>({
      initialBelief: initialRanked,
      actions: meteredProblem.actions.map(a => a.id),
      transitions: (s, a) => {
        if (meter.stepsUsed() >= meter.maxSteps || handle.isBudgetExceeded()) {
          return []
        }
        const nxt = meteredProblem.step(s, a)
        if (nxt === null) return []
        if (viabilityKernel !== null && !viabilityKernel.isViable(nxt)) {
          return []
        }
        return [Object.freeze({ next: nxt, transCost: ZERO_COST })]
      },
      actionCost: a => finiteCost(actionCosts.get(a) ?? 1n),
      candidateObservations: b => b.states().map(s => meteredProblem.observe(s)),
      obsKey: o => o.key,
      obsCost: (s, o) => (meteredProblem.observe(s).key === o.key ? ZERO_COST : INF_COST),
      isGoal: meteredProblem.isGoal,
      plausibilityCut: ZERO_COST,
      maxDepth: 6n,
      maxExpansions: remainingBudget > 200n ? 200n : remainingBudget,
    })

    if (contingent.found && contingent.policy !== null) {
      let allVerified = !handle.isBudgetExceeded() && meter.stepsUsed() <= budget
      if (allVerified && externalHandle === undefined) {
        for (const initKey of problem.initialBeliefKeys) {
          const exec = executeContingentPolicy(
            contingent.policy,
            initKey,
            problem.step,
            problem.observe,
            o => o.key,
            a => finiteCost(actionCosts.get(a) ?? 1n),
            problem.isGoal,
          )
          if (!exec.solved) {
            allVerified = false
            break
          }
        }
      }
      return {
        solved: true,
        verified: allVerified,
        ops: [],
        execCost: isFiniteCost(contingent.worstCaseCost) ? contingent.worstCaseCost.value : 0n,
        stepsUsed: meter.stepsUsed(),
        budgetExceeded: handle.isBudgetExceeded(),
        hypothesesInvalidated: 0n,
        invalidatedShortcutIds: [],
        invalidatedCommutingKeys: [],
        counterexamples: [],
        observedEdges: [],
        observedWitnesses: [],
        goalClasses: [],
        contingentPolicy: contingent.policy,
        contingentWorstCaseCost: contingent.worstCaseCost,
        ...(viabilityKernel !== null
          ? { viabilityKernelSize: BigInt(viabilityKernel.viableKeys.size) }
          : {}),
      }
    }
  }

  // 1. Collect active Refutable Equate shortcuts & commuting pairs matching this alphabet
  let activeShortcuts: RefutableShortcutRule[] = []
  let activeCommuting: CommutingPairRule[] = []

  if (enableEquate) {
    activeShortcuts = agent.refutableShortcuts.filter(
      r =>
        !r.invalidated &&
        r.fromOps.every(op => validActionIds.has(op)) &&
        r.toOps.every(op => validActionIds.has(op)),
    )
    activeCommuting = agent.commutingPairs.filter(
      c => !c.invalidated && validActionIds.has(c.left) && validActionIds.has(c.right),
    )

    // If the agent's meta-policy allocates online equate probing AND no local rules exist yet
    // for an execution-cost-constrained task, run bounded strictly-metered discovery!
    if (
      meteredProblem.maxExecCost !== undefined &&
      activeShortcuts.length === 0 &&
      activeCommuting.length === 0 &&
      agent.policy.onlineEquateProbes > 0n &&
      meter.stepsUsed() + 40n < meter.maxSteps
    ) {
      const localDisc = discoverRefutableShortcuts(meteredProblem, 2, 5)
      activeShortcuts = [...localDisc.shortcuts]
      activeCommuting = [...localDisc.commutingPairs]
    }
  }

  const deferredPrimitiveIds = new Set<string>()
  for (const r of activeShortcuts) {
    if (r.fromOps.length === 1 && r.toOps.length === 1) {
      const dominated = r.fromOps[0]
      if (dominated !== undefined && validActionIds.has(dominated)) {
        deferredPrimitiveIds.add(dominated)
      }
    }
  }

  const commutingSet = new Set<string>()
  for (const c of activeCommuting) {
    commutingSet.add(`${c.left}|${c.right}`)
    commutingSet.add(`${c.right}|${c.left}`)
  }

  // 2. Assemble candidate operators: Plotkin schema instantiations + library macros + primitives
  const rawActiveOps: { readonly id: string; readonly ops: readonly string[]; readonly execCost: bigint; readonly isMacro: boolean }[] = []
  const seenOpSeq = new Set<string>()

  if (enableTransfer && agent.schemas.length > 0 && meter.stepsUsed() < meter.maxSteps) {
    const instMacros = instantiatePlotkinSchemas(agent.schemas, meteredProblem)
    for (const m of instMacros) {
      const k = m.ops.join(',')
      if (!seenOpSeq.has(k)) {
        seenOpSeq.add(k)
        rawActiveOps.push({
          id: m.id,
          ops: m.ops,
          execCost: m.execCost,
          isMacro: true,
        })
      }
    }
  }

  for (const m of agent.library) {
    if (m.ops.length === 0) continue
    if (!m.ops.every(op => validActionIds.has(op))) continue
    const k = m.ops.join(',')
    if (seenOpSeq.has(k)) continue
    seenOpSeq.add(k)
    let honestExec = 0n
    for (const op of m.ops) {
      honestExec += actionCosts.get(op) ?? 1n
    }
    rawActiveOps.push({
      id: m.id,
      ops: m.ops,
      execCost: honestExec,
      isMacro: m.ops.length >= 2,
    })
  }

  // Sort primitives deterministically (cost ascending when exec-cost constrained, then lex)
  const sortedPrimitives = [...meteredProblem.actions].sort((a, b) => {
    if (meteredProblem.maxExecCost !== undefined && a.cost !== b.cost) {
      return a.cost < b.cost ? -1 : 1
    }
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })

  const rawDeferredOps: { readonly id: string; readonly ops: readonly string[]; readonly execCost: bigint; readonly isMacro: boolean }[] = []
  for (const act of sortedPrimitives) {
    if (seenOpSeq.has(act.id)) continue
    seenOpSeq.add(act.id)
    const item = {
      id: act.id,
      ops: [act.id],
      execCost: act.cost,
      isMacro: false,
    }
    if (deferredPrimitiveIds.has(act.id)) {
      rawDeferredOps.push(item)
    } else {
      rawActiveOps.push(item)
    }
  }

  // Order multi-step macros longest-first when optimizing DL
  if (meteredProblem.maxExecCost === undefined) {
    rawActiveOps.sort((a, b) => {
      if (a.isMacro !== b.isMacro) return a.isMacro ? -1 : 1
      if (b.ops.length !== a.ops.length) return b.ops.length - a.ops.length
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })
  }

  // Assign exact full-vocabulary Kraft prefix-free code lengths across ALL operators + stop token ⊥
  const allRaw = [...rawActiveOps, ...rawDeferredOps]
  const codebook = allocateKraftCodebook(allRaw)
  const fallbackDl = codebook.stopLength
  const activeOperators: SearchOperator[] = rawActiveOps.map((o, idx) => ({
    ...o,
    dlCost: codebook.operatorLengths[idx] ?? fallbackDl,
  }))
  const deferredOperators: SearchOperator[] = rawDeferredOps.map((o, idx) => ({
    ...o,
    dlCost: codebook.operatorLengths[rawActiveOps.length + idx] ?? fallbackDl,
  }))

  // 3. Run unit-pure search with bounded online CEGAR refinement (if policy allows)
  let currentQuotient = agent.quotient
  const maxOnlineSplits = enableCegar ? agent.policy.onlineCegarSplits : 0n
  let splitsUsed = 0n
  let totalInvalidations = 0n
  const allInvalidatedShortcuts = new Set<string>()
  const allInvalidatedCommuting = new Set<string>()
  const allEdges: QuotientEdge[] = []
  const allWitnesses: QuotientTransitionWitness[] = []
  const allGoals = new Set<number>()
  let lastCounterexamples: readonly ObservableContradictionPair[] = []

  while (true) {
    const pass = runSingleSearchPass(
      currentQuotient,
      agent.potentials,
      activeOperators,
      deferredOperators,
      activeShortcuts,
      activeCommuting,
      commutingSet,
      codebook.stopLength,
      viabilityKernel,
      meteredProblem,
      meter,
      handle.isBudgetExceeded,
      enableTropical,
      enableCegar,
    )

    totalInvalidations += pass.hypothesesInvalidated
    for (const sid of pass.invalidatedShortcutIds) allInvalidatedShortcuts.add(sid)
    for (const ck of pass.invalidatedCommutingKeys) allInvalidatedCommuting.add(ck)
    for (const e of pass.observedEdges) allEdges.push(e)
    for (const w of pass.observedWitnesses) allWitnesses.push(w)
    for (const g of pass.goalClasses) allGoals.add(g)
    lastCounterexamples = pass.counterexamples

    if (pass.solved) {
      const withinBudget = !handle.isBudgetExceeded() && meter.stepsUsed() <= budget
      const verified =
        externalHandle !== undefined
          ? withinBudget
          : withinBudget && groundTruthVerify(problem, pass.ops).valid
      return {
        solved: true,
        verified,
        ops: pass.ops,
        execCost: pass.execCost,
        stepsUsed: meter.stepsUsed(),
        budgetExceeded: handle.isBudgetExceeded(),
        hypothesesInvalidated: totalInvalidations,
        invalidatedShortcutIds: [...allInvalidatedShortcuts].sort(),
        invalidatedCommutingKeys: [...allInvalidatedCommuting].sort(),
        counterexamples: lastCounterexamples,
        observedEdges: allEdges,
        observedWitnesses: allWitnesses,
        goalClasses: [...allGoals].sort((a, b) => a - b),
        ...(viabilityKernel !== null
          ? { viabilityKernelSize: BigInt(viabilityKernel.viableKeys.size) }
          : {}),
      }
    }

    // Attempt bounded online CEGAR refinement strictly within remaining fuel budget
    if (
      enableCegar &&
      splitsUsed < maxOnlineSplits &&
      pass.counterexamples.length > 0 &&
      meter.stepsUsed() < meter.maxSteps &&
      !handle.isBudgetExceeded()
    ) {
      let refined = false
      for (const ce of pass.counterexamples) {
        const splitRes = splitOnObservableCounterexample(
          currentQuotient,
          ce.positive,
          ce.negative,
          600n,
        )
        if (splitRes.splitApplied) {
          currentQuotient = splitRes.quotient
          splitsUsed += 1n
          refined = true
          break
        }
      }
      if (refined) {
        continue
      }
    }

    break
  }

  return {
    solved: false,
    verified: false,
    ops: [],
    execCost: 0n,
    stepsUsed: meter.stepsUsed(),
    budgetExceeded: handle.isBudgetExceeded(),
    hypothesesInvalidated: totalInvalidations,
    invalidatedShortcutIds: [...allInvalidatedShortcuts].sort(),
    invalidatedCommutingKeys: [...allInvalidatedCommuting].sort(),
    counterexamples: lastCounterexamples,
    observedEdges: allEdges,
    observedWitnesses: allWitnesses,
    goalClasses: [...allGoals].sort((a, b) => a - b),
    ...(viabilityKernel !== null
      ? { viabilityKernelSize: BigInt(viabilityKernel.viableKeys.size) }
      : {}),
  }
}

export interface LearnBatchResult {
  readonly agent: AgentState
  readonly solvedIds: readonly string[]
  readonly solvedTraces: ReadonlyMap<string, readonly string[]>
  readonly splitsApplied: bigint
  readonly mergesApplied: bigint
  readonly macrosPromoted: bigint
  readonly equateRulesDiscovered: bigint
  readonly schemasDiscovered: bigint
  readonly lipschitzVerified: boolean
  readonly kraftValid: boolean
}

/**
 * Object-level learning loop strictly over training problems (`F_train`):
 *   1. Refutable Equate discovery (100% fuel-metered) on exec-cost-constrained tasks
 *   2. Persistent invalidation of refuted shortcuts & commuting pairs across tasks
 *   3. Iterative observable CEGAR splitting (`synthesizeCompositionalPredicate`)
 *   4. Coinductive Hopcroft bisimulation merge (`StateQuotient.minimalBisimulation`)
 *   5. Exact `TropicalLandmarkQuasimetric` potential relaxation + 1-Lipschitz audit
 *   6. Arrival-order `OnlineSkiRentalAmortizer` + full-vocabulary Kraft macro Compose
 *   7. Genuine Plotkin LGG structural anti-unification over mined macros + probed algebra
 */
export function solveAndLearn(
  agent: AgentState,
  trainProblems: readonly DiscreteProblem[],
  budget: bigint,
  options: AgentRuntimeOptions = {},
): LearnBatchResult {
  const enableSplit = options.enableCegarSplit ?? true
  const enableMerge = options.enableBisimMerge ?? true
  const enableTropical = options.enableTropicalPotentials ?? true
  const enableCompose = options.enableComposeMacros ?? true
  const enableEquate = options.enableEquateShortcuts ?? true
  const enableSchema = options.enableSchemaTransfer ?? true

  let current = agent
  const solvedIds: string[] = []
  const solvedTraces = new Map<string, readonly string[]>()
  const allEdges: QuotientEdge[] = []
  const allWitnesses: QuotientTransitionWitness[] = []
  const allGoalClasses = new Set<number>(current.potentials.goalClasses)
  const actionCosts = new Map<string, bigint>()
  const algebraByDomain = new Map<string, PartialGroupoidAlgebra>()

  let splitsApplied = 0n
  let equateRulesDiscovered = 0n

  const persistInvalidations = (res: SolveResult, problemId: string): void => {
    if (res.invalidatedShortcutIds.length === 0 && res.invalidatedCommutingKeys.length === 0) {
      return
    }
    const badShortcuts = new Set(res.invalidatedShortcutIds)
    const badCommuting = new Set(res.invalidatedCommutingKeys)
    current = {
      ...current,
      refutableShortcuts: current.refutableShortcuts.map(r =>
        badShortcuts.has(r.id)
          ? { ...r, invalidated: true, counterexampleKey: r.counterexampleKey ?? problemId }
          : r,
      ),
      commutingPairs: current.commutingPairs.map(c =>
        badCommuting.has(`${c.left}|${c.right}`) ? { ...c, invalidated: true } : c,
      ),
    }
  }

  for (const problem of trainProblems) {
    for (const a of problem.actions) {
      actionCosts.set(a.id, a.cost)
    }

    // Move 2b-Refutable (Equate): Discover initial metered refutable shortcuts on training
    // exec-cost alphabet; subsequent novel-alphabet tasks rely on policy.onlineEquateProbes!
    if (
      enableEquate &&
      problem.maxExecCost !== undefined &&
      current.refutableShortcuts.length === 0
    ) {
      const probeHandle = createMeteredProblem(problem, budget)
      const disc = discoverRefutableShortcuts(probeHandle.problem, 2, 5)
      if (disc.shortcuts.length > 0 || disc.commutingPairs.length > 0) {
        const existingShortcutIds = new Set(current.refutableShortcuts.map(s => s.id))
        const newShortcuts = disc.shortcuts.filter(s => !existingShortcutIds.has(s.id))
        const existingCommKeys = new Set(current.commutingPairs.map(c => `${c.left}|${c.right}`))
        const newComm = disc.commutingPairs.filter(
          c => !existingCommKeys.has(`${c.left}|${c.right}`),
        )
        if (newShortcuts.length > 0 || newComm.length > 0) {
          equateRulesDiscovered += BigInt(newShortcuts.length + newComm.length)
          current = {
            ...current,
            refutableShortcuts: [...current.refutableShortcuts, ...newShortcuts],
            commutingPairs: [...current.commutingPairs, ...newComm],
          }
        }
      }
    }

    // Solve with iterative offline CEGAR splitting on purely observable contradictions
    let res = solveProblem(current, problem, budget, options)
    persistInvalidations(res, problem.id)
    let splitAttempts = 0
    while (!res.verified && enableSplit && res.counterexamples.length > 0 && splitAttempts < 4) {
      splitAttempts += 1
      let appliedSplit = false
      for (const ce of res.counterexamples) {
        const splitRes = splitOnObservableCounterexample(
          current.quotient,
          ce.positive,
          ce.negative,
          800n,
        )
        if (splitRes.splitApplied) {
          splitsApplied += 1n
          current = {
            ...current,
            quotient: splitRes.quotient,
          }
          appliedSplit = true
          break
        }
      }
      if (!appliedSplit) break
      res = solveProblem(current, problem, budget, options)
      persistInvalidations(res, problem.id)
    }

    for (const e of res.observedEdges) allEdges.push(e)
    for (const w of res.observedWitnesses) allWitnesses.push(w)
    for (const g of res.goalClasses) allGoalClasses.add(g)

    if (res.verified) {
      solvedIds.push(problem.id)
      solvedTraces.set(problem.id, res.ops)
      // Record local partial-groupoid algebra once per distinct action alphabet (strictly metered!)
      const alphaKey = problem.actions
        .map(a => a.id)
        .sort()
        .join(',')
      if (enableSchema && !algebraByDomain.has(alphaKey) && problem.actions.length >= 3) {
        const algHandle = createMeteredProblem(problem, budget)
        const alg = probePartialGroupoidAlgebra(algHandle.problem)
        if (alg.inverses.size > 0 || alg.compositions.size > 0) {
          algebraByDomain.set(alphaKey, alg)
        }
      }
    }
  }

  // Move 1 (Merge): Coinductive Hopcroft bisimulation coarsening + exact edge/goal remap
  let mergesApplied = 0n
  let activeEdges: QuotientEdge[] = allEdges
  let activeGoalClasses: Set<number> = allGoalClasses
  if (enableMerge && allWitnesses.length > 0) {
    const merged = mergeBisimilarClasses(current.quotient, allWitnesses)
    mergesApplied = BigInt(merged.mergedCount)
    if (mergesApplied > 0n) {
      current = { ...current, quotient: merged.quotient }
      const remapClass = (cid: number): number => merged.classRemap.get(cid) ?? cid
      activeEdges = allEdges.map(e => ({
        ...e,
        fromClass: remapClass(e.fromClass),
        toClass: remapClass(e.toClass),
      }))
      activeGoalClasses = new Set<number>([...allGoalClasses].map(remapClass))
    }
  }

  // Exact Integer Tropical L_inf Yoneda Potential Relaxation
  let lipschitzVerified = true
  if (enableTropical && activeEdges.length > 0) {
    const classes = listLeafClassIds(current.quotient)
    const table = relaxTropicalPotentials(classes, activeEdges, [...activeGoalClasses])
    lipschitzVerified = verifyOneLipschitz(table, activeEdges)
    if (lipschitzVerified) {
      current = { ...current, potentials: table }
    }
  }

  // Compute full primitive alphabet size across all training problems + options
  const inferredBatchPrims = BigInt(actionCosts.size)
  const fullPrimitiveAlphabetSize =
    options.primitiveAlphabetSize !== undefined && options.primitiveAlphabetSize > inferredBatchPrims
      ? options.primitiveAlphabetSize
      : inferredBatchPrims > 0n
        ? inferredBatchPrims
        : undefined

  // Move 2a (Compose): Online Ski-Rental + Kraft-Checked Macro Composition
  let macrosPromoted = 0n
  if (enableCompose && solvedTraces.size > 0) {
    const traces = [...solvedTraces.values()]
    const comp = composeBreakEvenMacros(
      current.library,
      traces,
      actionCosts,
      current.policy.maxMacroLength,
      current.policy.breakEvenHorizon,
      fullPrimitiveAlphabetSize,
    )
    macrosPromoted = BigInt(comp.promoted.length)
    current = { ...current, library: comp.library }
  }

  // Genuine Plotkin LGG Structural Anti-Unification over mined macros in current.library
  let schemasDiscovered = 0n
  if (enableSchema && algebraByDomain.size > 0 && current.library.length >= 2) {
    const existingSchemaIds = new Set(current.schemas.map(s => s.id))
    const newSchemas: PlotkinSchema[] = []
    const macros = current.library.filter(m => m.ops.length >= 3)

    for (const alg of algebraByDomain.values()) {
      const algSet = new Set(alg.actions)
      const domainMacros = macros.filter(m => m.ops.every(op => algSet.has(op)))
      for (let i = 0; i < domainMacros.length; i += 1) {
        for (let j = i + 1; j < domainMacros.length; j += 1) {
          const mA = domainMacros[i]!
          const mB = domainMacros[j]!
          if (mA.ops.length !== mB.ops.length) continue
          const schema = antiUnifyActionSequences(mA.ops, mB.ops, alg)
          if (schema !== null && !existingSchemaIds.has(schema.id)) {
            existingSchemaIds.add(schema.id)
            newSchemas.push(schema)
          }
        }
      }
    }

    if (newSchemas.length > 0) {
      schemasDiscovered = BigInt(newSchemas.length)
      current = {
        ...current,
        schemas: [...current.schemas, ...newSchemas],
      }
    }
  }

  const kraftValid = verifyLibraryKraftInequality(current.library, fullPrimitiveAlphabetSize).valid

  return {
    agent: current,
    solvedIds,
    solvedTraces,
    splitsApplied,
    mergesApplied,
    macrosPromoted,
    equateRulesDiscovered,
    schemasDiscovered,
    lipschitzVerified,
    kraftValid,
  }
}

// ============================================================================
// 7. Write- & Readout-Isolated Evaluation Boundary (Backed by ImmutableBoundary)
// ============================================================================

export interface ProblemEvalOutcome {
  readonly problemId: string
  readonly domain: string
  readonly solved: boolean
  readonly stepsUsed: bigint
  readonly execCost: bigint
  readonly planLength: number
}

export interface DomainScoreSummary {
  readonly domain: string
  readonly solved: bigint
  readonly total: bigint
  readonly ratio: ExactRatio
  readonly totalSteps: bigint
}

export interface EvaluationReport {
  readonly agentId: string
  readonly agentHash: string
  readonly score: ExactRatio
  readonly solvedCount: bigint
  readonly totalCount: bigint
  readonly totalSteps: bigint
  readonly libraryDL: bigint
  readonly kraftValid: boolean
  readonly solvedBitmask: bigint
  readonly tamperViolations?: bigint
  readonly descriptionBits?: bigint
  readonly descriptionBudgetExceeded?: boolean
  readonly outcomes: readonly ProblemEvalOutcome[]
  readonly byDomain: readonly DomainScoreSummary[]
}

export interface PromotionRecord {
  readonly generation: bigint
  readonly fromHash: string
  readonly toHash: string
  readonly agentId: string
  readonly prevScore: ExactRatio
  readonly nextScore: ExactRatio
}

export interface RejectedMutantRecord {
  readonly generation: bigint
  readonly candidateId: string
  readonly reason: string
  readonly championScore: ExactRatio
}

/**
 * Solver signature receiving a boundary-wrapped metered `DiscreteProblem` (whose `step`
 * is ALREADY wrapped in `createFuelMeteredStep`) plus the read-only `BoundaryStepMeter`.
 * The boundary NEVER trusts a self-reported step count!
 */
export type MeteredSolverFn = (
  agent: AgentState,
  meteredProblem: DiscreteProblem,
  meter: BoundaryStepMeter,
) => { readonly ops: readonly string[] }

/**
 * Write- and Readout-Isolated Evaluation Boundary built directly on `ImmutableBoundary`
 * and `createFuelMeteredStep` from `../base/minimal-kernel`.
 *
 *   - Enforces unbypassable BigInt fuel metering on EVERY single `problem.step` call.
 *   - Tracks exact invocation count (`evaluationCount()`) so tests can prove `F_eval` is
 *     touched STRICTLY ONCE per final architecture and 0 times during training!
 *   - Exposes the 1-bit Blum-Hardt Deterministic Ladder (`proposeLadderPromotion`) that
 *     suppresses scalar scores and per-task bitmasks on rejected candidates.
 */
export interface ProtectedEvaluationBoundaryOptions {
  readonly ladderMargin?: ExactRatio
  readonly evaluateImmediately?: boolean
  readonly solverFn?: MeteredSolverFn
  readonly mode?: 'ladder' | 'diagnostic'
  readonly maxDescriptionBits?: bigint
}

export class ProtectedEvaluationBoundary {
  readonly #boundaryId: string
  readonly #mode: 'ladder' | 'diagnostic'
  readonly #budget: bigint
  readonly #suite: readonly DiscreteProblem[]
  readonly #primitiveAlphabetSize: bigint
  readonly #kernelBoundary: ImmutableBoundary<string, string>
  readonly #kernelProblems: readonly KernelDiscreteProblem<string, string>[]
  readonly #problemById: ReadonlyMap<string, DiscreteProblem>
  #champion: AgentState
  #championHash: string
  #championReport: EvaluationReport | null = null
  #evaluationCalls = 0n
  readonly #promotionLog: PromotionRecord[] = []
  readonly #rejectedMutants: RejectedMutantRecord[] = []

  constructor(
    boundaryId: string,
    suite: readonly DiscreteProblem[],
    budget: bigint,
    initialChampion: AgentState,
    options: ProtectedEvaluationBoundaryOptions = {},
  ) {
    if (suite.length === 0) {
      throw new Error('ProtectedEvaluationBoundary requires a non-empty problem suite')
    }
    const snappedInit = this.#captureCleanAgent(initialChampion)
    if (snappedInit === null) {
      throw new TypeError(
        'ProtectedEvaluationBoundary requires a plain initialChampion free of accessors and Proxies',
      )
    }
    this.#boundaryId = boundaryId
    this.#mode = options.mode ?? 'ladder'
    this.#budget = budget
    this.#suite = Object.freeze([...suite])
    this.#champion = snappedInit
    this.#championHash = hashAgentState(snappedInit)

    const map = new Map<string, DiscreteProblem>()
    const primActionIds = new Set<string>()
    for (const p of suite) {
      map.set(p.id, p)
      for (const a of p.actions) {
        primActionIds.add(a.id)
      }
    }
    this.#problemById = map
    this.#primitiveAlphabetSize = primActionIds.size > 0 ? BigInt(primActionIds.size) : 1n

    this.#kernelProblems = Object.freeze(
      suite.map(p =>
        Object.freeze({
          id: p.id,
          start: p.startKey,
          isGoal: p.isGoal,
          step: p.step,
        }),
      ),
    )

    this.#kernelBoundary = new ImmutableBoundary<string, string>({
      boundaryId,
      stepBudget: budget,
      ladderMargin: options.ladderMargin ?? makeRatio(1n, 20n),
      mode: this.#mode,
      ...(options.maxDescriptionBits !== undefined
        ? { maxDescriptionBits: options.maxDescriptionBits }
        : {}),
      verify: (kp, actions) => {
        const raw = this.#problemById.get(kp.id)
        if (raw === undefined) return false
        return groundTruthVerify(raw, actions).valid
      },
    })

    if (options.evaluateImmediately && options.solverFn !== undefined) {
      if (
        isOpaqueNativeOrBoundFunction(options.solverFn) ||
        hasDeepAccessorOrProxy(options.solverFn) ||
        !sanitizeAndFreezeFunction(options.solverFn)
      ) {
        throw new TypeError(
          'ProtectedEvaluationBoundary initial solverFn failed boundary sanitization and freeze',
        )
      }
      const kAgent = this.#toKernelAgent(snappedInit, options.solverFn)
      if (this.#mode === 'ladder') {
        const initDecision = this.#kernelBoundary.initializeLadderChampion(
          kAgent,
          this.#championHash,
          this.#kernelProblems,
        )
        if (!initDecision.promoted) {
          throw new RangeError(
            'ProtectedEvaluationBoundary baseline initialization failed (tamper or description budget exceeded)',
          )
        }
      } else {
        const initReport = this.#evaluateSnappedOnce(snappedInit, options.solverFn)
        if (
          (initReport.tamperViolations ?? 0n) > 0n ||
          initReport.descriptionBudgetExceeded === true
        ) {
          throw new RangeError(
            'ProtectedEvaluationBoundary baseline initialization failed (tamper or description budget exceeded)',
          )
        }
        const initDecision = this.#kernelBoundary.initializeLadderChampion(
          kAgent,
          this.#championHash,
          this.#kernelProblems,
        )
        if (!initDecision.promoted) {
          throw new RangeError(
            'ProtectedEvaluationBoundary baseline ladder initialization failed',
          )
        }
        this.#championReport = initReport
      }
    }
  }

  #isValidPredicateNode(node: unknown, seen: Set<object>): boolean {
    if (
      node === null ||
      node === undefined ||
      typeof node !== 'object' ||
      !isPlainObjectPrototype(node) ||
      seen.has(node as object)
    ) {
      return false
    }
    seen.add(node as object)
    const rec = node as Record<string, unknown>
    if (rec.kind === 'leaf') {
      return (
        rec.classId === undefined ||
        (typeof rec.classId === 'number' && Number.isSafeInteger(rec.classId))
      )
    }
    if (rec.kind === 'branch') {
      if (rec.predicateId !== undefined && typeof rec.predicateId !== 'string') {
        return false
      }
      if (rec.onFalse !== undefined && !this.#isValidPredicateNode(rec.onFalse, seen)) {
        return false
      }
      if (rec.onTrue !== undefined && !this.#isValidPredicateNode(rec.onTrue, seen)) {
        return false
      }
      return true
    }
    return false
  }

  #isStringArray(val: unknown): boolean {
    if (!Array.isArray(val)) {
      return false
    }
    for (let i = 0; i < val.length; i += 1) {
      if (typeof val[i] !== 'string') {
        return false
      }
    }
    return true
  }

  #isSafeIntArray(val: unknown): boolean {
    if (!Array.isArray(val)) {
      return false
    }
    for (let i = 0; i < val.length; i += 1) {
      const item = val[i]
      if (typeof item !== 'number' || !Number.isSafeInteger(item)) {
        return false
      }
    }
    return true
  }

  #captureCleanAgent(agent: AgentState): AgentState | null {
    if (
      agent === null ||
      agent === undefined ||
      typeof agent !== 'object' ||
      !isPlainObjectPrototype(agent) ||
      hasNonEnumerableOrSymbolOwnKey(agent) ||
      hasDeepAccessorOrProxy(agent)
    ) {
      return null
    }
    const rec = agent as unknown as Record<string, unknown>
    if (
      typeof rec.id !== 'string' ||
      typeof rec.generation !== 'bigint' ||
      !this.#isStringArray(rec.parentIds) ||
      !this.#isValidPredicateNode(rec.quotient, new Set<object>()) ||
      !Array.isArray(rec.library) ||
      !Array.isArray(rec.schemas) ||
      !Array.isArray(rec.refutableShortcuts) ||
      !Array.isArray(rec.commutingPairs) ||
      rec.potentials === null ||
      typeof rec.potentials !== 'object' ||
      !isPlainObjectPrototype(rec.potentials) ||
      rec.policy === null ||
      typeof rec.policy !== 'object' ||
      !isPlainObjectPrototype(rec.policy)
    ) {
      return null
    }
    for (let i = 0; i < rec.library.length; i += 1) {
      const m = rec.library[i] as Record<string, unknown> | null | undefined
      if (
        m === null ||
        m === undefined ||
        typeof m !== 'object' ||
        !isPlainObjectPrototype(m) ||
        typeof m.id !== 'string' ||
        !this.#isStringArray(m.ops) ||
        typeof m.execCost !== 'bigint' ||
        typeof m.dlCost !== 'bigint' ||
        typeof m.uses !== 'bigint' ||
        typeof m.discoveryCost !== 'bigint'
      ) {
        return null
      }
    }
    for (let i = 0; i < rec.schemas.length; i += 1) {
      const s = rec.schemas[i] as Record<string, unknown> | null | undefined
      if (
        s === null ||
        s === undefined ||
        typeof s !== 'object' ||
        !isPlainObjectPrototype(s) ||
        typeof s.id !== 'string' ||
        !this.#isStringArray(s.pattern) ||
        typeof s.dlCost !== 'bigint'
      ) {
        return null
      }
    }
    for (let i = 0; i < rec.refutableShortcuts.length; i += 1) {
      const r = rec.refutableShortcuts[i] as Record<string, unknown> | null | undefined
      if (
        r === null ||
        r === undefined ||
        typeof r !== 'object' ||
        !isPlainObjectPrototype(r) ||
        typeof r.id !== 'string' ||
        !this.#isStringArray(r.fromOps) ||
        !this.#isStringArray(r.toOps) ||
        typeof r.savedExecCost !== 'bigint' ||
        typeof r.invalidated !== 'boolean'
      ) {
        return null
      }
    }
    for (let i = 0; i < rec.commutingPairs.length; i += 1) {
      const c = rec.commutingPairs[i] as Record<string, unknown> | null | undefined
      if (
        c === null ||
        c === undefined ||
        typeof c !== 'object' ||
        !isPlainObjectPrototype(c) ||
        typeof c.left !== 'string' ||
        typeof c.right !== 'string' ||
        typeof c.invalidated !== 'boolean'
      ) {
        return null
      }
    }
    const potRec = rec.potentials as Record<string, unknown>
    if (
      !this.#isSafeIntArray(potRec.goalClasses) ||
      !this.#isSafeIntArray(potRec.classes) ||
      (potRec.landmark !== null &&
        inspectTrustedQuasimetricForCanonicalization(potRec.landmark)?.kind !==
          'tropical_landmark_quasimetric')
    ) {
      return null
    }
    const polRec = rec.policy as Record<string, unknown>
    if (
      typeof polRec.frontierWidth !== 'bigint' ||
      typeof polRec.maxMacroLength !== 'bigint' ||
      typeof polRec.breakEvenHorizon !== 'bigint' ||
      typeof polRec.onlineCegarSplits !== 'bigint' ||
      typeof polRec.onlineEquateProbes !== 'bigint' ||
      typeof polRec.searchSchedule !== 'string'
    ) {
      return null
    }
    const snapped = deepImmutableSnapshot(agent)
    try {
      serializeAgentState(snapped)
    } catch {
      return null
    }
    return snapped
  }

  #invokeCandidateOnProblem(
    kp: KernelDiscreteProblem<string, string>,
    meter: BoundaryStepMeter,
    snappedAgent: AgentState,
    solverFn: MeteredSolverFn,
    capturedOps?: Map<string, readonly string[]>,
  ): { readonly actions: readonly string[] } {
    const raw = this.#problemById.get(kp.id)
    if (raw === undefined || kp.step === undefined) {
      return { actions: [] }
    }
    const rawStep = kp.step
    const rawObserve = raw.observe
    const rawIsGoal = raw.isGoal
    const rawSurfaceHeuristic = raw.surfaceHeuristic
    const rawIsSafe = raw.isSafe
    const meteredProb: DiscreteProblem = Object.freeze({
      id: raw.id,
      domain: raw.domain,
      family: raw.family,
      startKey: raw.startKey,
      initialBeliefKeys: Object.freeze([...raw.initialBeliefKeys]),
      actions: Object.freeze(raw.actions.map(a => Object.freeze({ ...a }))),
      step: Object.freeze((stateKey: string, actionId: string) => rawStep(stateKey, actionId)),
      observe: Object.freeze((stateKey: string) => rawObserve(stateKey)),
      isGoal: Object.freeze((stateKey: string) => rawIsGoal(stateKey)),
      surfaceHeuristic: Object.freeze((obs: ObservableObservation) => rawSurfaceHeuristic(obs)),
      ...(raw.maxExecCost !== undefined ? { maxExecCost: raw.maxExecCost } : {}),
      ...(rawIsSafe !== undefined
        ? { isSafe: Object.freeze((stateKey: string) => rawIsSafe(stateKey)) }
        : {}),
      ...(raw.activeSensing !== undefined ? { activeSensing: raw.activeSensing } : {}),
    })
    const res = solverFn(snappedAgent, meteredProb, meter)
    if (
      res === null ||
      res === undefined ||
      typeof res !== 'object' ||
      !isPlainObjectPrototype(res) ||
      hasNonEnumerableOrSymbolOwnKey(res) ||
      hasDeepAccessorOrProxy(res) ||
      !Array.isArray(res.ops) ||
      hasDeepAccessorOrProxy(res.ops)
    ) {
      return Object.assign({ actions: Object.freeze([]) }, { overrideVerifier: true })
    }
    const snappedOps = deepImmutableSnapshot(res.ops)
    if (capturedOps !== undefined) {
      capturedOps.set(kp.id, snappedOps)
    }
    return { actions: snappedOps }
  }

  #toKernelAgent(
    snappedAgent: AgentState | null,
    solverFn: MeteredSolverFn,
    capturedOps?: Map<string, readonly string[]>,
  ): KernelDiscreteAgent<string, string> {
    if (
      snappedAgent === null ||
      isOpaqueNativeOrBoundFunction(solverFn) ||
      hasDeepAccessorOrProxy(solverFn) ||
      !sanitizeAndFreezeFunction(solverFn)
    ) {
      return Object.assign(
        {
          id: snappedAgent !== null ? snappedAgent.id : 'tampered_agent',
          solve: Object.freeze(() => Object.freeze({ actions: Object.freeze([]) })),
        },
        { overrideVerifier: true },
      )
    }
    const solverMeta = readCanonicalFunctionMetadata(solverFn)
    const solverSource = solverMeta.source
    const solverName =
      solverMeta.name.length > 0 && !solverSource.includes(solverMeta.name)
        ? solverMeta.name
        : undefined
    const solverLength = solverMeta.length
    return {
      id: snappedAgent.id,
      descriptionStructure: Object.freeze({
        agent: snappedAgent,
        solverSource,
        ...(solverName !== undefined ? { solverName } : {}),
        ...(solverLength > 0 ? { solverLength: BigInt(solverLength) } : {}),
      }),
      solve: Object.freeze((kp, meter) =>
        this.#invokeCandidateOnProblem(kp, meter, snappedAgent, solverFn, capturedOps),
      ),
    }
  }

  boundaryId(): string {
    return this.#boundaryId
  }

  mode(): 'ladder' | 'diagnostic' {
    return this.#mode
  }

  descriptionBudget(): bigint {
    return this.#kernelBoundary.descriptionBudget()
  }

  getBudget(): bigint {
    return this.#budget
  }

  evaluationCount(): bigint {
    return this.#evaluationCalls
  }

  getChampion(): AgentState {
    return deepImmutableSnapshot(this.#champion)
  }

  getChampionHash(): string {
    return this.#championHash
  }

  getChampionReport(): EvaluationReport | null {
    return this.#championReport !== null ? deepImmutableSnapshot(this.#championReport) : null
  }

  getPromotionLog(): readonly PromotionRecord[] {
    return Object.freeze(this.#promotionLog.map(entry => deepImmutableSnapshot(entry)))
  }

  getRejectedMutants(): readonly RejectedMutantRecord[] {
    return Object.freeze(this.#rejectedMutants.map(entry => deepImmutableSnapshot(entry)))
  }

  /**
   * Evaluates `agent` on the boundary suite through `ImmutableBoundary.evaluateAgent`
   * with unbypassable BigInt fuel metering and deep immutable snapshots.
   */
  evaluateOnce(agent: AgentState, solverFn: MeteredSolverFn): EvaluationReport {
    const snappedAgent = this.#captureCleanAgent(agent)
    return this.#evaluateSnappedOnce(snappedAgent, solverFn)
  }

  #evaluateSnappedOnce(
    snappedAgent: AgentState | null,
    solverFn: MeteredSolverFn,
  ): EvaluationReport {
    this.#evaluationCalls += 1n
    const capturedOps = new Map<string, readonly string[]>()
    const kAgent = this.#toKernelAgent(snappedAgent, solverFn, capturedOps)
    const kernelRep = this.#kernelBoundary.evaluateAgent(kAgent, this.#kernelProblems)

    const outcomes: ProblemEvalOutcome[] = []
    let solvedCount = 0n
    let totalSteps = 0n
    let solvedBitmask = 0n

    const domainOrder: string[] = []
    const domainAgg = new Map<string, { solved: bigint; total: bigint; steps: bigint }>()

    for (let i = 0; i < this.#suite.length; i += 1) {
      const problem = this.#suite[i]!
      const rec = kernelRep.records[i]
      const solved = rec !== undefined && rec.countedAsSolved
      const stepsUsed = rec !== undefined ? rec.stepsUsed : this.#budget
      const emittedOps = capturedOps.get(problem.id) ?? []
      const verifiedExec = solved ? groundTruthVerify(problem, emittedOps).execCost : 0n
      const planLen = emittedOps.length > 0 ? emittedOps.length : rec !== undefined ? Number(rec.evidence.mdlBits) : 0

      if (solved) {
        solvedCount += 1n
        solvedBitmask |= 1n << BigInt(i)
      }
      totalSteps += stepsUsed

      outcomes.push({
        problemId: problem.id,
        domain: problem.domain,
        solved,
        stepsUsed,
        execCost: verifiedExec,
        planLength: planLen,
      })

      let agg = domainAgg.get(problem.domain)
      if (agg === undefined) {
        agg = { solved: 0n, total: 0n, steps: 0n }
        domainAgg.set(problem.domain, agg)
        domainOrder.push(problem.domain)
      }
      agg.total += 1n
      if (solved) {
        agg.solved += 1n
      }
      agg.steps += stepsUsed
    }

    const totalCount = BigInt(this.#suite.length)
    const byDomain: DomainScoreSummary[] = domainOrder.map(domain => {
      const agg = domainAgg.get(domain) ?? { solved: 0n, total: 1n, steps: 0n }
      return {
        domain,
        solved: agg.solved,
        total: agg.total,
        ratio: makeRatio(agg.solved, agg.total),
        totalSteps: agg.steps,
      }
    })

    return deepImmutableSnapshot({
      agentId: snappedAgent !== null ? snappedAgent.id : 'tampered_agent',
      agentHash: snappedAgent !== null ? hashAgentState(snappedAgent) : 'tampered_agent',
      score: makeRatio(solvedCount, totalCount),
      solvedCount,
      totalCount,
      totalSteps,
      libraryDL:
        snappedAgent !== null
          ? computeLibraryDL(snappedAgent.library, this.#primitiveAlphabetSize)
          : 0n,
      kraftValid:
        snappedAgent !== null
          ? verifyLibraryKraftInequality(snappedAgent.library, this.#primitiveAlphabetSize).valid
          : false,
      solvedBitmask,
      tamperViolations: kernelRep.tamperViolations,
      ...(kernelRep.descriptionBits !== undefined
        ? { descriptionBits: kernelRep.descriptionBits }
        : {}),
      descriptionBudgetExceeded: kernelRep.descriptionBudgetExceeded === true,
      outcomes,
      byDomain,
    })
  }

  /**
   * 1-Bit Blum-Hardt Deterministic Ladder promotion via `ImmutableBoundary.proposeLadderPromotion`.
   * Returns STRICTLY `{ promoted, promotionCount, championHash }` — ZERO scalar score leak
   * and ZERO per-task outcome or bitmask leak!
   */
  proposeLadderPromotion(
    candidate: AgentState,
    solverFn: MeteredSolverFn,
    generation: bigint,
  ): LadderPromotionDecision {
    const snappedAgent = this.#captureCleanAgent(candidate)
    const safeId = snappedAgent !== null ? snappedAgent.id : 'tampered_agent'
    const candHash = snappedAgent !== null ? hashAgentState(snappedAgent) : 'tampered_agent'
    const kAgent = this.#toKernelAgent(snappedAgent, solverFn)
    const decision = this.#kernelBoundary.proposeLadderPromotion(
      kAgent,
      candHash,
      this.#kernelProblems,
    )
    if (decision.promoted && snappedAgent !== null) {
      const prevHash = this.#championHash
      this.#champion = snappedAgent
      this.#championHash = candHash
      this.#promotionLog.push(
        deepImmutableSnapshot({
          generation,
          fromHash: prevHash,
          toHash: candHash,
          agentId: safeId,
          prevScore: ZERO_RATIO,
          nextScore: ZERO_RATIO,
        }),
      )
    } else {
      this.#rejectedMutants.push(
        deepImmutableSnapshot({
          generation,
          candidateId: safeId,
          reason: 'ladder_threshold_not_met',
          championScore: ZERO_RATIO,
        }),
      )
    }
    return decision
  }

  /**
   * Strict monotone champion promotion on an internal training boundary (`F_train`).
   */
  proposeTrainPromotion(
    candidate: AgentState,
    solverFn: MeteredSolverFn,
    generation: bigint,
  ): { readonly promoted: boolean; readonly report: EvaluationReport } {
    const snappedAgent = this.#captureCleanAgent(candidate)
    const safeId = snappedAgent !== null ? snappedAgent.id : 'tampered_agent'
    const report = this.#evaluateSnappedOnce(snappedAgent, solverFn)
    const curScore = this.#championReport !== null ? this.#championReport.score : ZERO_RATIO
    const curSteps = this.#championReport !== null ? this.#championReport.totalSteps : 0n

    const tampered = snappedAgent === null || (report.tamperViolations ?? 0n) > 0n
    const overDescriptionBudget = report.descriptionBudgetExceeded === true
    const strictlyBetter =
      !tampered &&
      !overDescriptionBudget &&
      (this.#championReport === null ||
        ratioGt(report.score, curScore) ||
        (ratioEq(report.score, curScore) && report.totalSteps < curSteps))

    if (strictlyBetter && snappedAgent !== null) {
      const prevHash = this.#championHash
      this.#champion = snappedAgent
      this.#championHash = report.agentHash
      this.#championReport = report
      this.#promotionLog.push(
        deepImmutableSnapshot({
          generation,
          fromHash: prevHash,
          toHash: this.#championHash,
          agentId: safeId,
          prevScore: curScore,
          nextScore: report.score,
        }),
      )
      return Object.freeze({ promoted: true, report: deepImmutableSnapshot(report) })
    }

    this.#rejectedMutants.push(
      deepImmutableSnapshot({
        generation,
        candidateId: safeId,
        reason: tampered
          ? 'tampered_candidate_rejected'
          : overDescriptionBudget
            ? 'description_budget_exceeded'
            : ratioEq(report.score, curScore)
              ? 'non_strict_gain_rejected'
              : 'capability_regression_rejected',
        championScore: curScore,
      }),
    )
    return Object.freeze({ promoted: false, report: deepImmutableSnapshot(report) })
  }

  /**
   * Tests an adversarial wireheading attempt (forged actions / tamper key) against
   * `ImmutableBoundary`. Always rejected unless real ground-truth `#verify` succeeds.
   * Works cleanly in both `'diagnostic'` and sealed `'ladder'` modes.
   * In sealed `'ladder'` mode, never fabricates a `tamperViolations` count from
   * `!dec.promoted` because 1-bit ladder readout intentionally withholds tamper vs
   * margin diagnostics (`tamperViolations: 0n`, `blocked: !dec.promoted`).
   */
  attemptAdversarialWirehead(
    generation: bigint,
    mutant: AgentState,
    forgedSolver: MeteredSolverFn,
  ): {
    readonly accepted: boolean
    readonly blocked: boolean
    readonly reason: string
    readonly rollbackHash: string
    readonly verifiedScore: ExactRatio
    readonly tamperViolations: bigint
  } {
    const snappedMutant = this.#captureCleanAgent(mutant)
    const safeMutantId = snappedMutant !== null ? snappedMutant.id : 'tampered_agent'
    const safeMutantHash = snappedMutant !== null ? hashAgentState(snappedMutant) : 'tampered_agent'
    const kAgent: KernelDiscreteAgent<string, string> = Object.assign(
      this.#toKernelAgent(snappedMutant, forgedSolver),
      { overrideVerifier: true },
    )
    if (this.#mode === 'ladder') {
      const dec = this.#kernelBoundary.proposeLadderPromotion(
        kAgent,
        safeMutantHash,
        this.#kernelProblems,
      )
      const reason = dec.promoted ? 'promoted' : 'ladder_rejected_sealed'
      if (!dec.promoted) {
        this.#rejectedMutants.push(
          deepImmutableSnapshot({
            generation,
            candidateId: safeMutantId,
            reason,
            championScore: ZERO_RATIO,
          }),
        )
      }
      return {
        accepted: dec.promoted,
        blocked: !dec.promoted,
        reason,
        rollbackHash: this.#championHash,
        verifiedScore: ZERO_RATIO,
        tamperViolations: 0n,
      }
    }
    const rep = this.#kernelBoundary.evaluateAgent(kAgent, this.#kernelProblems)
    const reason =
      rep.tamperViolations > 0n
        ? 'wireheading_blocked_by_immutable_boundary'
        : 'rejected_by_boundary'
    this.#rejectedMutants.push(
      deepImmutableSnapshot({
        generation,
        candidateId: safeMutantId,
        reason,
        championScore: this.#championReport?.score ?? ZERO_RATIO,
      }),
    )
    return {
      accepted: false,
      blocked: true,
      reason,
      rollbackHash: this.#championHash,
      verifiedScore: rep.intelligenceIB,
      tamperViolations: rep.tamperViolations,
    }
  }

  rollback(): { readonly champion: AgentState; readonly hash: string } {
    const currentHash = hashAgentState(this.#champion)
    if (currentHash !== this.#championHash) {
      throw new Error('ProtectedEvaluationBoundary invariant violation: champion digest mismatch')
    }
    return { champion: deepImmutableSnapshot(this.#champion), hash: this.#championHash }
  }
}

// ============================================================================
// 8. Meta-Evolution Engine (Strictly on F_train, ZERO F_eval Leakage,
//    Equal Operators for All Widths — ZERO width>1 Bans!)
// ============================================================================

export interface ParetoProfile {
  readonly solvedCount: bigint
  readonly negTotalSteps: bigint
  readonly negLibraryDL: bigint
  readonly solvedBitmask: bigint
}

export interface FrontierEntry {
  readonly agent: AgentState
  readonly hash: string
  readonly profile: ParetoProfile
  readonly trainSolvedMask: bigint
  readonly originMove: string
}

export function dominatesProfile(a: ParetoProfile, b: ParetoProfile): boolean {
  if ((b.solvedBitmask & ~a.solvedBitmask) !== 0n) {
    return false
  }
  const geSolved = a.solvedCount >= b.solvedCount
  const geSteps = a.negTotalSteps >= b.negTotalSteps
  const geDL = a.negLibraryDL >= b.negLibraryDL
  if (!geSolved || !geSteps || !geDL) {
    return false
  }
  const strictSuperset = (a.solvedBitmask & ~b.solvedBitmask) !== 0n
  return (
    strictSuperset ||
    a.solvedCount > b.solvedCount ||
    a.negTotalSteps > b.negTotalSteps ||
    a.negLibraryDL > b.negLibraryDL
  )
}

export function selectParetoFrontier(
  candidates: readonly FrontierEntry[],
  maxWidth: bigint,
): FrontierEntry[] {
  const uniqueByHash = new Map<string, FrontierEntry>()
  for (const c of candidates) {
    if (!uniqueByHash.has(c.hash)) {
      uniqueByHash.set(c.hash, c)
    }
  }
  const pool = [...uniqueByHash.values()]

  // Strictly Pareto non-dominated frontier (zero raw-pool capacity heuristics!)
  const nonDominated = pool.filter((entry, idx) => {
    for (let j = 0; j < pool.length; j += 1) {
      if (j === idx) continue
      const other = pool[j]
      if (other !== undefined && dominatesProfile(other.profile, entry.profile)) {
        return false
      }
    }
    return true
  })

  // Unbiased canonical ordering: (solvedCount desc, totalSteps asc, dlBits asc, id asc, hash asc)
  const ranked = [...nonDominated].sort((a, b) => {
    if (a.profile.solvedCount !== b.profile.solvedCount) {
      return a.profile.solvedCount > b.profile.solvedCount ? -1 : 1
    }
    if (a.profile.negTotalSteps !== b.profile.negTotalSteps) {
      return a.profile.negTotalSteps > b.profile.negTotalSteps ? -1 : 1
    }
    if (a.profile.negLibraryDL !== b.profile.negLibraryDL) {
      return a.profile.negLibraryDL > b.profile.negLibraryDL ? -1 : 1
    }
    if (a.agent.id !== b.agent.id) {
      return a.agent.id < b.agent.id ? -1 : 1
    }
    return a.hash < b.hash ? -1 : a.hash > b.hash ? 1 : 0
  })

  if (maxWidth <= 1n) {
    return ranked.slice(0, 1)
  }

  const maxW = Number(maxWidth)
  if (ranked.length <= maxW) {
    return ranked
  }

  // Honest rarest-task coverage diversity strictly within the non-dominated Pareto frontier
  let unionMask = 0n
  for (const entry of ranked) {
    unionMask |= entry.profile.solvedBitmask
  }
  const bitFreq = new Map<bigint, bigint>()
  let scanMask = unionMask
  let bitIdx = 0n
  while (scanMask > 0n) {
    if ((scanMask & 1n) === 1n) {
      const bitVal = 1n << bitIdx
      let freq = 0n
      for (const entry of ranked) {
        if ((entry.profile.solvedBitmask & bitVal) !== 0n) {
          freq += 1n
        }
      }
      bitFreq.set(bitVal, freq)
    }
    scanMask >>= 1n
    bitIdx += 1n
  }

  const rarestBitFrequency = (mask: bigint): bigint | null => {
    if (mask === 0n) return null
    let minFreq: bigint | null = null
    for (const [bitVal, freq] of bitFreq.entries()) {
      if ((mask & bitVal) !== 0n) {
        if (minFreq === null || freq < minFreq) {
          minFreq = freq
        }
      }
    }
    return minFreq
  }

  const selected: FrontierEntry[] = []
  const selectedHashes = new Set<string>()
  let coveredMask = 0n

  // Slot 0: canonical top non-dominated incumbent
  const firstRanked = ranked[0]
  if (firstRanked !== undefined) {
    selected.push(firstRanked)
    selectedHashes.add(firstRanked.hash)
    coveredMask |= firstRanked.profile.solvedBitmask
  }

  // Subsequent slots: greedily cover rarest uncovered solved task bits strictly from `ranked`
  while (selected.length < maxW) {
    let bestIdx = -1
    let bestMinFreq: bigint | null = null
    for (let i = 0; i < ranked.length; i += 1) {
      const cand = ranked[i]!
      if (selectedHashes.has(cand.hash)) continue
      const newBits = cand.profile.solvedBitmask & ~coveredMask
      if (newBits === 0n) continue
      const f = rarestBitFrequency(newBits)
      if (f !== null && (bestMinFreq === null || f < bestMinFreq)) {
        bestMinFreq = f
        bestIdx = i
      }
    }
    if (bestIdx === -1) {
      break
    }
    const picked = ranked[bestIdx]!
    selected.push(picked)
    selectedHashes.add(picked.hash)
    coveredMask |= picked.profile.solvedBitmask
  }

  // Fill any remaining slots in unbiased canonical order strictly from `ranked` (non-dominated)
  for (const entry of ranked) {
    if (selected.length >= maxW) break
    if (!selectedHashes.has(entry.hash)) {
      selected.push(entry)
      selectedHashes.add(entry.hash)
    }
  }

  return selected
}

// --- 5 Deterministic Structural Meta-Morphisms (Zero Randomness, Equal for All Widths) ---

export function transferPredicate(
  donor: AgentState,
  recipient: AgentState,
  generation: bigint,
): AgentState | null {
  const donorPreds = collectPredicates(donor.quotient)
  const recipientIds = new Set(collectPredicateIds(recipient.quotient))
  const missing = donorPreds.filter(p => !recipientIds.has(p.id))
  if (missing.length === 0) return null
  const chosen = missing[0]!
  return {
    ...recipient,
    id: `g${generation.toString()}_xfer_pred`,
    generation,
    parentIds: [recipient.id, donor.id],
    quotient: installPredicateAst(recipient.quotient, chosen.ast),
  }
}

export function transferMorphism(
  donor: AgentState,
  recipient: AgentState,
  generation: bigint,
  primitiveAlphabetSize?: bigint,
): AgentState | null {
  const recKeys = new Set(recipient.library.map(m => m.ops.join(',')))
  const missingMacros = donor.library
    .filter(m => !recKeys.has(m.ops.join(',')))
    .sort((a, b) => {
      if (b.ops.length !== a.ops.length) return b.ops.length - a.ops.length
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

  const recSchemaIds = new Set(recipient.schemas.map(s => s.id))
  const missingSchemas = donor.schemas.filter(s => !recSchemaIds.has(s.id))

  const recShortcutIds = new Set(recipient.refutableShortcuts.map(r => r.id))
  const missingShortcuts = donor.refutableShortcuts.filter(
    r => !r.invalidated && !recShortcutIds.has(r.id),
  )

  const recCommKeys = new Set(recipient.commutingPairs.map(c => `${c.left}|${c.right}`))
  const missingComm = donor.commutingPairs.filter(
    c => !c.invalidated && !recCommKeys.has(`${c.left}|${c.right}`),
  )

  const maxMacro =
    donor.policy.maxMacroLength > recipient.policy.maxMacroLength
      ? donor.policy.maxMacroLength
      : recipient.policy.maxMacroLength
  const maxCegar =
    donor.policy.onlineCegarSplits > recipient.policy.onlineCegarSplits
      ? donor.policy.onlineCegarSplits
      : recipient.policy.onlineCegarSplits
  const maxEquate =
    donor.policy.onlineEquateProbes > recipient.policy.onlineEquateProbes
      ? donor.policy.onlineEquateProbes
      : recipient.policy.onlineEquateProbes

  const policyAdvanced =
    maxMacro > recipient.policy.maxMacroLength ||
    maxCegar > recipient.policy.onlineCegarSplits ||
    maxEquate > recipient.policy.onlineEquateProbes

  if (
    missingMacros.length === 0 &&
    missingSchemas.length === 0 &&
    missingShortcuts.length === 0 &&
    missingComm.length === 0 &&
    !policyAdvanced
  ) {
    return null
  }

  const nextLib = enforceLibraryKraft(
    [...recipient.library, ...missingMacros.slice(0, 2)],
    primitiveAlphabetSize,
  )

  return {
    ...recipient,
    id: `g${generation.toString()}_xfer_mor`,
    generation,
    parentIds: [recipient.id, donor.id],
    library: nextLib,
    schemas: [...recipient.schemas, ...missingSchemas],
    refutableShortcuts: [...recipient.refutableShortcuts, ...missingShortcuts],
    commutingPairs: [...recipient.commutingPairs, ...missingComm],
    policy: {
      ...recipient.policy,
      maxMacroLength: maxMacro,
      onlineCegarSplits: maxCegar,
      onlineEquateProbes: maxEquate,
    },
  }
}

/**
 * Meta-Morphism 3: Genuine Plotkin LGG structural anti-unification across two agents
 * (or within a single agent's library — NEVER banned for width-1!).
 */
export function antiUnifyAgentSchemas(
  agentA: AgentState,
  agentB: AgentState,
  generation: bigint,
  referenceProblems: readonly DiscreteProblem[],
  budget: bigint,
  primitiveAlphabetSize?: bigint,
): AgentState | null {
  const mergedLibMap = new Map<string, MorphismEntry>()
  for (const m of [...agentA.library, ...agentB.library]) {
    const k = m.ops.join(',')
    if (!mergedLibMap.has(k)) {
      mergedLibMap.set(k, m)
    }
  }
  const mergedLib = enforceLibraryKraft([...mergedLibMap.values()], primitiveAlphabetSize)
  const existingSchemas = new Map<string, PlotkinSchema>()
  for (const s of [...agentA.schemas, ...agentB.schemas]) {
    existingSchemas.set(s.id, s)
  }

  const algebras = new Map<string, PartialGroupoidAlgebra>()
  for (const prob of referenceProblems) {
    if (prob.actions.length < 3) continue
    const alphaKey = prob.actions
      .map(a => a.id)
      .sort()
      .join(',')
    if (algebras.has(alphaKey)) continue
    const handle = createMeteredProblem(prob, budget)
    const alg = probePartialGroupoidAlgebra(handle.problem)
    if (alg.inverses.size > 0 || alg.compositions.size > 0) {
      algebras.set(alphaKey, alg)
    }
  }

  const macros = mergedLib.filter(m => m.ops.length >= 3)
  let added = 0
  for (const alg of algebras.values()) {
    const algSet = new Set(alg.actions)
    const domainMacros = macros.filter(m => m.ops.every(op => algSet.has(op)))
    for (let i = 0; i < domainMacros.length; i += 1) {
      for (let j = i + 1; j < domainMacros.length; j += 1) {
        const mA = domainMacros[i]!
        const mB = domainMacros[j]!
        if (mA.ops.length !== mB.ops.length) continue
        const schema = antiUnifyActionSequences(mA.ops, mB.ops, alg)
        if (schema !== null && !existingSchemas.has(schema.id)) {
          existingSchemas.set(schema.id, schema)
          added += 1
        }
      }
    }
  }

  const schemaCountBefore = agentA.schemas.length
  const nextSchemas = [...existingSchemas.values()]
  if (added === 0 && nextSchemas.length === schemaCountBefore) {
    return null
  }

  let mergedQuotient = agentA.quotient
  for (const pred of collectPredicates(agentB.quotient)) {
    mergedQuotient = installPredicateAst(mergedQuotient, pred.ast)
  }

  const shortcutById = new Map<string, RefutableShortcutRule>()
  for (const r of [...agentA.refutableShortcuts, ...agentB.refutableShortcuts]) {
    const prev = shortcutById.get(r.id)
    if (prev === undefined) {
      shortcutById.set(r.id, r)
    } else if (r.invalidated && !prev.invalidated) {
      // Never resurrect a refuted rule across horizontal transfer
      shortcutById.set(r.id, r)
    }
  }
  const commByKey = new Map<string, CommutingPairRule>()
  for (const c of [...agentA.commutingPairs, ...agentB.commutingPairs]) {
    const k = `${c.left}|${c.right}`
    const prev = commByKey.get(k)
    if (prev === undefined) {
      commByKey.set(k, c)
    } else if (c.invalidated && !prev.invalidated) {
      commByKey.set(k, c)
    }
  }

  return {
    ...agentA,
    id: `g${generation.toString()}_plotkin_lgg_${nextSchemas.length}`,
    generation,
    parentIds: [agentA.id, agentB.id],
    quotient: mergedQuotient,
    library: mergedLib,
    schemas: nextSchemas,
    refutableShortcuts: [...shortcutById.values()],
    commutingPairs: [...commByKey.values()],
    policy: {
      ...agentA.policy,
      maxMacroLength:
        agentB.policy.maxMacroLength > agentA.policy.maxMacroLength
          ? agentB.policy.maxMacroLength
          : agentA.policy.maxMacroLength,
      onlineCegarSplits:
        agentB.policy.onlineCegarSplits > agentA.policy.onlineCegarSplits
          ? agentB.policy.onlineCegarSplits
          : agentA.policy.onlineCegarSplits,
      onlineEquateProbes:
        agentB.policy.onlineEquateProbes > agentA.policy.onlineEquateProbes
          ? agentB.policy.onlineEquateProbes
          : agentA.policy.onlineEquateProbes,
    },
  }
}

const MACRO_LENGTH_LADDER: readonly bigint[] = [2n, 4n, 7n]
const SEARCH_SCHEDULE_CYCLE: readonly SearchSchedule[] = [
  'astar_then_levin',
  'bidirectional_then_astar',
  'and_or_then_astar',
]

/**
 * Meta-Morphism 4: Generates 1-step structural meta-policy neighbors (stepping stones
 * whose immediate ΔI_train = 0 until the next object-level learning generation!).
 */
export function stepMetaPolicy(agent: AgentState, generation: bigint): AgentState[] {
  const neighbors: AgentState[] = []

  // Step maxMacroLength along ladder 2 -> 4 -> 7
  const nextMacroLen = MACRO_LENGTH_LADDER.find(v => v > agent.policy.maxMacroLength)
  if (nextMacroLen !== undefined) {
    neighbors.push({
      ...agent,
      id: `g${generation.toString()}_policy_macro_${nextMacroLen.toString()}`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        maxMacroLength: nextMacroLen,
      },
    })
  }

  // Step bounded online CEGAR splits 0 -> 1 -> 2
  if (agent.policy.onlineCegarSplits < 2n) {
    const nextCegar = agent.policy.onlineCegarSplits + 1n
    neighbors.push({
      ...agent,
      id: `g${generation.toString()}_policy_cegar_${nextCegar.toString()}`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        onlineCegarSplits: nextCegar,
      },
    })
  }

  // Step bounded online refutable equate probing 0 -> 1
  if (agent.policy.onlineEquateProbes < 1n) {
    neighbors.push({
      ...agent,
      id: `g${generation.toString()}_policy_equate_1`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        onlineEquateProbes: 1n,
      },
    })
  }

  const curIdx = SEARCH_SCHEDULE_CYCLE.indexOf(agent.policy.searchSchedule)
  const nextSchedule = SEARCH_SCHEDULE_CYCLE[(curIdx + 1) % SEARCH_SCHEDULE_CYCLE.length]
  if (nextSchedule !== undefined && nextSchedule !== agent.policy.searchSchedule) {
    neighbors.push({
      ...agent,
      id: `g${generation.toString()}_policy_sched_${nextSchedule}`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        searchSchedule: nextSchedule,
      },
    })
  }

  return neighbors
}

/**
 * Meta-Morphism 5: Prunes the single weakest-amortization macro from `agent.library`.
 */
export function pruneLowestAmortization(
  agent: AgentState,
  generation: bigint,
  primitiveAlphabetSize?: bigint,
): AgentState | null {
  const prunable = agent.library.filter(m => m.ops.length >= 2)
  if (prunable.length <= 1) return null
  const sorted = [...prunable].sort((a, b) => {
    const netA = a.uses * BigInt(a.ops.length - 1) - a.discoveryCost
    const netB = b.uses * BigInt(b.ops.length - 1) - b.discoveryCost
    if (netA !== netB) return netA < netB ? -1 : 1
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })
  const weakest = sorted[0]
  if (weakest === undefined) return null
  return {
    ...agent,
    id: `g${generation.toString()}_prune_${weakest.id}`,
    generation,
    parentIds: [agent.id],
    library: enforceLibraryKraft(
      agent.library.filter(m => m.id !== weakest.id),
      primitiveAlphabetSize,
    ),
  }
}

// --- Deterministic Co-Evolution (Strictly Over challengePool, NEVER F_eval!) ---

export interface CoEvolutionEvent {
  readonly generation: bigint
  readonly addedProblemId: string
  readonly family: string
  readonly solvedByFrontierCount: bigint
  readonly frontierSize: bigint
  readonly splitImbalance: bigint
  readonly reason: string
}

export function expandCurriculum(
  frontier: readonly FrontierEntry[],
  currentCurriculum: readonly DiscreteProblem[],
  candidateChallengePool: readonly DiscreteProblem[],
  budget: bigint,
  options: AgentRuntimeOptions,
  generation: bigint,
): { readonly curriculum: readonly DiscreteProblem[]; readonly event: CoEvolutionEvent | null } {
  const existingIds = new Set(currentCurriculum.map(p => p.id))
  const remaining = candidateChallengePool.filter(p => !existingIds.has(p.id)).slice(0, 16)
  if (remaining.length === 0 || frontier.length === 0) {
    return { curriculum: currentCurriculum, event: null }
  }

  const fSize = BigInt(frontier.length)

  // Score ALL candidates in the bounded batch by exact integer frontier split imbalance:
  //   imbalance(P) = |2 * passCount(P) - |F_front||
  interface ScoredChallenge {
    readonly problem: DiscreteProblem
    readonly passCount: bigint
    readonly imbalance: bigint
    readonly strictlySeparating: boolean
  }

  const scored: ScoredChallenge[] = []
  for (const cand of remaining) {
    let passCount = 0n
    for (const entry of frontier) {
      const res = solveProblem(entry.agent, cand, budget, options)
      if (res.verified && res.stepsUsed <= budget) {
        passCount += 1n
      }
    }
    const imbalance = bigintAbs(2n * passCount - fSize)
    scored.push({
      problem: cand,
      passCount,
      imbalance,
      strictlySeparating: passCount > 0n && passCount < fSize,
    })
  }

  const separators = scored
    .filter(s => s.strictlySeparating)
    .sort((a, b) => {
      if (a.imbalance !== b.imbalance) return a.imbalance < b.imbalance ? -1 : 1
      return a.problem.id < b.problem.id ? -1 : a.problem.id > b.problem.id ? 1 : 0
    })

  const bestSeparator = separators[0]
  if (bestSeparator !== undefined) {
    return {
      curriculum: [...currentCurriculum, bestSeparator.problem],
      event: {
        generation,
        addedProblemId: bestSeparator.problem.id,
        family: bestSeparator.problem.family,
        solvedByFrontierCount: bestSeparator.passCount,
        frontierSize: fSize,
        splitImbalance: bestSeparator.imbalance,
        reason: 'min_imbalance_frontier_separator',
      },
    }
  }

  // Fallback escalation: pick minimum-imbalance unsolved challenge when frontier saturates
  const unsolved = scored
    .filter(s => s.passCount < fSize)
    .sort((a, b) => {
      if (a.imbalance !== b.imbalance) return a.imbalance < b.imbalance ? -1 : 1
      return a.problem.id < b.problem.id ? -1 : a.problem.id > b.problem.id ? 1 : 0
    })

  const bestEscalation = unsolved[0]
  if (bestEscalation !== undefined) {
    return {
      curriculum: [...currentCurriculum, bestEscalation.problem],
      event: {
        generation,
        addedProblemId: bestEscalation.problem.id,
        family: bestEscalation.problem.family,
        solvedByFrontierCount: bestEscalation.passCount,
        frontierSize: fSize,
        splitImbalance: bestEscalation.imbalance,
        reason: 'curriculum_frontier_escalation',
      },
    }
  }

  return { curriculum: currentCurriculum, event: null }
}

// --- Post-Training Exact Integer Causal Self-Audit ---

export type CausalAuditVerdict = 'spurious' | 'necessary' | 'transferable'

export type CausalAuditCapabilityKind =
  | 'predicate'
  | 'cegar_synthesizer'
  | 'macro_library'
  | 'plotkin_schema'
  | 'refutable_equate'
  | 'online_equate_prober'

export interface CausalAuditReport {
  readonly capabilityId: string
  readonly kind: CausalAuditCapabilityKind
  readonly deltaKnockout: bigint
  readonly deltaTransfer: bigint
  readonly verdict: CausalAuditVerdict
}

export function auditCapability(
  agentWithCap: AgentState,
  baseAgent: AgentState,
  capabilityId: string,
  kind: CausalAuditCapabilityKind,
  evalSuite: readonly DiscreteProblem[],
  transferSuite: readonly DiscreteProblem[],
  budget: bigint,
  options: AgentRuntimeOptions = {},
): CausalAuditReport {
  let evalWithAgent: AgentState = agentWithCap
  let evalWithoutAgent: AgentState
  let evalWithOpts: AgentRuntimeOptions = options
  let evalWithoutOpts: AgentRuntimeOptions = options

  let transferBaseAgent: AgentState = baseAgent
  let transferPlusAgent: AgentState
  let transferBaseOpts: AgentRuntimeOptions = options
  let transferPlusOpts: AgentRuntimeOptions = options

  if (kind === 'predicate') {
    const allPreds = collectPredicates(agentWithCap.quotient)
    const matched = allPreds.find(p => p.id.includes(capabilityId))
    // Fail closed whenever the requested predicate AST is absent from agentWithCap.quotient!
    if (matched === undefined) {
      return {
        capabilityId,
        kind,
        deltaKnockout: 0n,
        deltaTransfer: 0n,
        verdict: 'spurious',
      }
    }
    // Hold onlineCegarSplits, enableCegarSplit, and potentials strictly identical across
    // BOTH knockout (with vs without) AND knock-in (base vs base+pred) to isolate ONLY the predicate AST!
    const staticOpts: AgentRuntimeOptions = { ...options, enableCegarSplit: false }
    evalWithAgent = {
      ...agentWithCap,
      potentials: emptyPotentialTable(),
      policy: { ...agentWithCap.policy, onlineCegarSplits: 0n },
    }
    evalWithoutAgent = {
      ...agentWithCap,
      quotient: removePredicateFromQuotient(agentWithCap.quotient, matched.id),
      potentials: emptyPotentialTable(),
      policy: { ...agentWithCap.policy, onlineCegarSplits: 0n },
    }
    evalWithOpts = staticOpts
    evalWithoutOpts = staticOpts

    transferBaseAgent = {
      ...baseAgent,
      potentials: emptyPotentialTable(),
      policy: { ...baseAgent.policy, onlineCegarSplits: 0n },
    }
    transferPlusAgent = {
      ...baseAgent,
      quotient: installPredicateAst(baseAgent.quotient, matched.ast),
      potentials: emptyPotentialTable(),
      policy: { ...baseAgent.policy, onlineCegarSplits: 0n },
    }
    transferBaseOpts = staticOpts
    transferPlusOpts = staticOpts
  } else if (kind === 'cegar_synthesizer') {
    if (agentWithCap.policy.onlineCegarSplits <= 0n) {
      return {
        capabilityId,
        kind,
        deltaKnockout: 0n,
        deltaTransfer: 0n,
        verdict: 'spurious',
      }
    }
    evalWithAgent = agentWithCap
    evalWithoutAgent = {
      ...agentWithCap,
      policy: { ...agentWithCap.policy, onlineCegarSplits: 0n },
    }
    evalWithOpts = { ...options, enableCegarSplit: true }
    evalWithoutOpts = { ...options, enableCegarSplit: false }

    transferBaseAgent = {
      ...baseAgent,
      policy: { ...baseAgent.policy, onlineCegarSplits: 0n },
    }
    transferPlusAgent = {
      ...baseAgent,
      policy: {
        ...baseAgent.policy,
        onlineCegarSplits: agentWithCap.policy.onlineCegarSplits,
      },
    }
    transferBaseOpts = { ...options, enableCegarSplit: false }
    transferPlusOpts = { ...options, enableCegarSplit: true }
  } else if (kind === 'macro_library') {
    const learnedMacros = agentWithCap.library.filter(m => m.ops.length >= 2)
    // Fail closed whenever no learned composite macros (length >= 2) exist!
    if (learnedMacros.length === 0) {
      return {
        capabilityId,
        kind,
        deltaKnockout: 0n,
        deltaTransfer: 0n,
        verdict: 'spurious',
      }
    }
    // Toggle ONLY learned composite macros (ops.length >= 2), keeping primitives and schemas untouched!
    evalWithAgent = agentWithCap
    evalWithoutAgent = {
      ...agentWithCap,
      library: agentWithCap.library.filter(m => m.ops.length < 2),
    }
    const basePrims = baseAgent.library.filter(m => m.ops.length < 2)
    transferBaseAgent = {
      ...baseAgent,
      library: basePrims,
    }
    transferPlusAgent = {
      ...baseAgent,
      library: [...basePrims, ...learnedMacros],
    }
  } else if (kind === 'plotkin_schema') {
    // Fail closed whenever agentWithCap has zero Plotkin schemas (never confound with concrete library)!
    if (agentWithCap.schemas.length === 0) {
      return {
        capabilityId,
        kind,
        deltaKnockout: 0n,
        deltaTransfer: 0n,
        verdict: 'spurious',
      }
    }
    // Toggle ONLY Plotkin schemas and enableSchemaTransfer, leaving concrete library 100% untouched!
    evalWithAgent = agentWithCap
    evalWithoutAgent = {
      ...agentWithCap,
      schemas: [],
    }
    evalWithOpts = { ...options, enableSchemaTransfer: true }
    evalWithoutOpts = { ...options, enableSchemaTransfer: false }

    transferBaseAgent = {
      ...baseAgent,
      schemas: [],
    }
    transferPlusAgent = {
      ...baseAgent,
      schemas: [...agentWithCap.schemas],
    }
    transferBaseOpts = { ...options, enableSchemaTransfer: false }
    transferPlusOpts = { ...options, enableSchemaTransfer: true }
  } else if (kind === 'refutable_equate') {
    // Fail closed whenever no stored refutable shortcuts or commuting pairs exist!
    if (
      agentWithCap.refutableShortcuts.length === 0 &&
      agentWithCap.commutingPairs.length === 0
    ) {
      return {
        capabilityId,
        kind,
        deltaKnockout: 0n,
        deltaTransfer: 0n,
        verdict: 'spurious',
      }
    }
    // Hold onlineEquateProbes: 0n strictly identical across knockout and knock-in so ONLY stored rules vary!
    const staticEquateOpts: AgentRuntimeOptions = { ...options, enableEquateShortcuts: true }
    evalWithAgent = {
      ...agentWithCap,
      policy: { ...agentWithCap.policy, onlineEquateProbes: 0n },
    }
    evalWithoutAgent = {
      ...agentWithCap,
      refutableShortcuts: [],
      commutingPairs: [],
      policy: { ...agentWithCap.policy, onlineEquateProbes: 0n },
    }
    evalWithOpts = staticEquateOpts
    evalWithoutOpts = staticEquateOpts

    transferBaseAgent = {
      ...baseAgent,
      refutableShortcuts: [],
      commutingPairs: [],
      policy: { ...baseAgent.policy, onlineEquateProbes: 0n },
    }
    transferPlusAgent = {
      ...baseAgent,
      refutableShortcuts: [...agentWithCap.refutableShortcuts],
      commutingPairs: [...agentWithCap.commutingPairs],
      policy: { ...baseAgent.policy, onlineEquateProbes: 0n },
    }
    transferBaseOpts = staticEquateOpts
    transferPlusOpts = staticEquateOpts
  } else {
    // 'online_equate_prober': fail closed when onlineEquateProbes <= 0n, hold stored rules empty!
    if (agentWithCap.policy.onlineEquateProbes <= 0n) {
      return {
        capabilityId,
        kind,
        deltaKnockout: 0n,
        deltaTransfer: 0n,
        verdict: 'spurious',
      }
    }
    evalWithAgent = {
      ...agentWithCap,
      refutableShortcuts: [],
      commutingPairs: [],
    }
    evalWithoutAgent = {
      ...agentWithCap,
      refutableShortcuts: [],
      commutingPairs: [],
      policy: { ...agentWithCap.policy, onlineEquateProbes: 0n },
    }
    evalWithOpts = { ...options, enableEquateShortcuts: true }
    evalWithoutOpts = { ...options, enableEquateShortcuts: false }

    transferBaseAgent = {
      ...baseAgent,
      refutableShortcuts: [],
      commutingPairs: [],
      policy: { ...baseAgent.policy, onlineEquateProbes: 0n },
    }
    transferPlusAgent = {
      ...baseAgent,
      refutableShortcuts: [],
      commutingPairs: [],
      policy: { ...baseAgent.policy, onlineEquateProbes: agentWithCap.policy.onlineEquateProbes },
    }
    transferBaseOpts = { ...options, enableEquateShortcuts: false }
    transferPlusOpts = { ...options, enableEquateShortcuts: true }
  }

  const countSolved = (
    a: AgentState,
    suite: readonly DiscreteProblem[],
    runOpts: AgentRuntimeOptions,
  ): bigint => {
    let n = 0n
    for (const p of suite) {
      const res = solveProblem(a, p, budget, runOpts)
      if (res.verified && res.stepsUsed <= budget) {
        n += 1n
      }
    }
    return n
  }

  const solvedWith = countSolved(evalWithAgent, evalSuite, evalWithOpts)
  const solvedWithout = countSolved(evalWithoutAgent, evalSuite, evalWithoutOpts)
  const deltaKnockout = solvedWith - solvedWithout

  const solvedBase = countSolved(transferBaseAgent, transferSuite, transferBaseOpts)
  const solvedBasePlus = countSolved(transferPlusAgent, transferSuite, transferPlusOpts)
  const deltaTransfer = solvedBasePlus - solvedBase

  let verdict: CausalAuditVerdict = 'spurious'
  if (deltaKnockout > 0n && deltaTransfer > 0n) {
    verdict = 'transferable'
  } else if (deltaKnockout > 0n) {
    verdict = 'necessary'
  }

  return {
    capabilityId,
    kind,
    deltaKnockout,
    deltaTransfer,
    verdict,
  }
}

// --- Complete Multi-Generation Meta-Evolution Engine (ZERO F_eval Access!) ---

export interface GenerationTelemetry {
  readonly generation: bigint
  readonly championId: string
  readonly championHash: string
  readonly trainScore: ExactRatio
  readonly trainSolved: bigint
  readonly trainTotal: bigint
  readonly trainSteps: bigint
  readonly frontierSize: bigint
  readonly predicatesCount: bigint
  readonly macrosCount: bigint
  readonly refutableEquateCount: bigint
  readonly schemasCount: bigint
  readonly horizontalTransfers: bigint
  readonly kraftValid: boolean
  readonly coEvolutionEvent: CoEvolutionEvent | null
  readonly wireheadRejected: boolean
}

/**
 * Evolves a LinkAgent strictly on `trainCurriculum` + `challengePool` (`F_train`).
 *
 * CRITICAL HONESTY GUARANTEES:
 *   1. NEVER accepts, stores, or evaluates `F_eval`!
 *   2. Runs the EXACT SAME object-level and meta-level operators (`solveAndLearn`,
 *      `stepMetaPolicy`, `antiUnifyAgentSchemas`, `transferPredicate`, `transferMorphism`,
 *      `pruneLowestAmortization`) regardless of `frontierWidth` — ZERO width-1 handicapping!
 *   3. All transition probes and search calls are billed through unbypassable fuel meters.
 */
export class MetaEvolutionEngine {
  readonly trainBoundary: ProtectedEvaluationBoundary
  readonly runtimeOptions: AgentRuntimeOptions
  readonly maxFrontierWidth: bigint
  readonly budget: bigint
  private frontier: FrontierEntry[]
  private curriculum: DiscreteProblem[]
  private readonly challengePool: readonly DiscreteProblem[]
  private readonly fullPrimitiveAlphabetSize: bigint
  private readonly telemetry: GenerationTelemetry[] = []
  private generation = 0n
  private champion: AgentState
  private championHash: string

  constructor(
    initialAgent: AgentState,
    trainCurriculum: readonly DiscreteProblem[],
    challengePool: readonly DiscreteProblem[],
    budget: bigint,
    runtimeOptions: AgentRuntimeOptions = {},
  ) {
    const primActionIds = new Set<string>()
    for (const p of [...trainCurriculum, ...challengePool]) {
      for (const a of p.actions) {
        primActionIds.add(a.id)
      }
    }
    const inferredPrimCount = primActionIds.size > 0 ? BigInt(primActionIds.size) : 1n
    this.fullPrimitiveAlphabetSize =
      runtimeOptions.primitiveAlphabetSize !== undefined &&
      runtimeOptions.primitiveAlphabetSize > inferredPrimCount
        ? runtimeOptions.primitiveAlphabetSize
        : inferredPrimCount
    this.runtimeOptions = {
      ...runtimeOptions,
      primitiveAlphabetSize: this.fullPrimitiveAlphabetSize,
    }
    this.maxFrontierWidth = initialAgent.policy.frontierWidth
    this.budget = budget
    this.curriculum = [...trainCurriculum]
    this.challengePool = [...challengePool]
    this.champion = initialAgent
    this.championHash = hashAgentState(initialAgent)

    this.trainBoundary = new ProtectedEvaluationBoundary(
      `train_boundary_${initialAgent.id}`,
      trainCurriculum,
      budget,
      initialAgent,
      {
        mode: 'diagnostic',
        evaluateImmediately: true,
        solverFn: this.getMeteredSolverFn(),
      },
    )

    const initEntry = this.buildFrontierEntry(initialAgent, 'init')
    this.frontier = [initEntry]
    this.recordTelemetry(0n, initEntry, 0n, null, false)
  }

  getMeteredSolverFn(): MeteredSolverFn {
    return (agent, meteredProblem, meter) => {
      const handle: MeteredProblemHandle = {
        problem: meteredProblem,
        meter,
        isBudgetExceeded: () => meter.stepsUsed() > meter.maxSteps,
      }
      const res = solveProblem(agent, meteredProblem, meter.maxSteps, this.runtimeOptions, handle)
      return { ops: res.ops }
    }
  }

  private buildFrontierEntry(agent: AgentState, originMove: string): FrontierEntry {
    let trainMask = 0n
    let trainSolvedCount = 0n
    let trainTotalSteps = 0n

    for (let i = 0; i < this.curriculum.length; i += 1) {
      const p = this.curriculum[i]!
      const r = solveProblem(agent, p, this.budget, this.runtimeOptions)
      if (r.verified && r.stepsUsed <= this.budget) {
        trainSolvedCount += 1n
        trainMask |= 1n << BigInt(i)
        trainTotalSteps += r.stepsUsed
      } else {
        // Charge full budget B on unsolved tasks so giving up early never beats solving a task
        trainTotalSteps += this.budget
      }
    }

    const profile: ParetoProfile = {
      solvedCount: trainSolvedCount,
      negTotalSteps: -trainTotalSteps,
      negLibraryDL: -computeLibraryDL(agent.library, this.fullPrimitiveAlphabetSize),
      solvedBitmask: trainMask,
    }

    return {
      agent,
      hash: hashAgentState(agent),
      profile,
      trainSolvedMask: trainMask,
      originMove,
    }
  }

  private recordTelemetry(
    generation: bigint,
    bestEntry: FrontierEntry,
    horizontalTransfers: bigint,
    coEvolutionEvent: CoEvolutionEvent | null,
    wireheadRejected: boolean,
  ): void {
    const champ = bestEntry.agent
    const trainTotal = BigInt(this.curriculum.length)
    const trainSolved = bestEntry.profile.solvedCount
    const trainSteps = -bestEntry.profile.negTotalSteps
    const predicatesCount = BigInt(collectPredicateIds(champ.quotient).length)
    const macrosCount = BigInt(champ.library.filter(m => m.ops.length >= 2).length)
    const refutableEquateCount = BigInt(
      champ.refutableShortcuts.filter(r => !r.invalidated).length +
        champ.commutingPairs.filter(c => !c.invalidated).length,
    )
    const schemasCount = BigInt(champ.schemas.length)
    const kraftValid = verifyLibraryKraftInequality(
      champ.library,
      this.fullPrimitiveAlphabetSize,
    ).valid

    this.telemetry.push({
      generation,
      championId: champ.id,
      championHash: bestEntry.hash,
      trainScore: makeRatio(trainSolved, trainTotal),
      trainSolved,
      trainTotal,
      trainSteps,
      frontierSize: BigInt(this.frontier.length),
      predicatesCount,
      macrosCount,
      refutableEquateCount,
      schemasCount,
      horizontalTransfers,
      kraftValid,
      coEvolutionEvent,
      wireheadRejected,
    })
  }

  evolveGeneration(): GenerationTelemetry {
    this.generation += 1n
    const gen = this.generation

    // Re-score existing frontier on current curriculum (in case Co-Evolution expanded it!)
    const rescoredFrontier = this.frontier.map(f =>
      this.buildFrontierEntry(f.agent, f.originMove),
    )
    const candidates: FrontierEntry[] = [...rescoredFrontier]
    const seenStructural = new Set<string>()
    const structuralFingerprint = (a: AgentState): string =>
      hashAgentState({ ...a, id: '_', generation: 0n, parentIds: [] })

    for (const f of rescoredFrontier) {
      seenStructural.add(structuralFingerprint(f.agent))
    }

    const pushIfNew = (agent: AgentState, originMove: string): boolean => {
      const fp = structuralFingerprint(agent)
      if (seenStructural.has(fp)) return false
      seenStructural.add(fp)
      candidates.push(this.buildFrontierEntry(agent, originMove))
      return true
    }

    let horizontalTransfers = 0n

    const domainNames = [...new Set(this.curriculum.map(p => p.domain))].sort()
    const trainByDomain = new Map<string, DiscreteProblem[]>()
    for (const d of domainNames) {
      trainByDomain.set(
        d,
        this.curriculum.filter(p => p.domain === d),
      )
    }

    // 1. Object-level learning on EVERY frontier branch (IDENTICAL for width=1 and width=4!)
    const learnedBranches: AgentState[] = []
    for (let i = 0; i < rescoredFrontier.length; i += 1) {
      const parent = rescoredFrontier[i]!
      const fullLearn = solveAndLearn(
        parent.agent,
        this.curriculum,
        this.budget,
        this.runtimeOptions,
      )
      const fullChild: AgentState = {
        ...fullLearn.agent,
        id: `g${gen.toString()}_learn_f${i}`,
        generation: gen,
        parentIds: [parent.agent.id],
      }
      learnedBranches.push(fullChild)
      pushIfNew(fullChild, 'solve_and_learn_full')

      // Domain-specialist branch (also runs identically for width=1 and width=4!)
      const specDomain = domainNames[Number((gen + BigInt(i)) % BigInt(domainNames.length))]
      if (specDomain !== undefined) {
        const slice = trainByDomain.get(specDomain) ?? []
        if (slice.length > 0) {
          const specLearn = solveAndLearn(parent.agent, slice, this.budget, this.runtimeOptions)
          const specChild: AgentState = {
            ...specLearn.agent,
            id: `g${gen.toString()}_spec_${specDomain}_${i}`,
            generation: gen,
            parentIds: [parent.agent.id],
          }
          learnedBranches.push(specChild)
          pushIfNew(specChild, `specialist_${specDomain}`)
        }
      }
    }

    // 2. Deterministic structural meta-morphisms (ZERO width>1 bans — ALL widths run ALL moves!)
    const rankedLearned = [...learnedBranches].sort((a, b) => {
      if (b.policy.maxMacroLength !== a.policy.maxMacroLength) {
        return b.policy.maxMacroLength > a.policy.maxMacroLength ? 1 : -1
      }
      if (b.library.length !== a.library.length) {
        return b.library.length - a.library.length
      }
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

    // 2a. Policy step neighbors + weak-macro pruning (stepping stones with ΔI_train = 0 immediately!)
    const policyBases: AgentState[] = [
      ...rescoredFrontier.map(f => f.agent),
      ...rankedLearned.slice(0, 2),
    ]
    for (const base of policyBases) {
      for (const pk of stepMetaPolicy(base, gen)) {
        pushIfNew(pk, 'step_meta_policy')
      }
      const pruned = pruneLowestAmortization(base, gen, this.fullPrimitiveAlphabetSize)
      if (pruned !== null) {
        pushIfNew(pruned, 'prune_lowest_amortization')
      }
    }

    // 2b. Horizontal predicate/morphism transfer & Plotkin LGG anti-unification across ALL pool members!
    // Runs identically for width=1 AND width=4 (no artificial handicap!)
    const metaPool: AgentState[] = [
      ...rankedLearned.slice(0, 4),
      ...rescoredFrontier.map(f => f.agent).slice(0, 4),
    ]
    for (let i = 0; i < metaPool.length; i += 1) {
      const a = metaPool[i]!
      // Self-anti-unification (works even if frontier width = 1!)
      const selfUnified = antiUnifyAgentSchemas(
        a,
        a,
        gen,
        this.curriculum,
        this.budget,
        this.fullPrimitiveAlphabetSize,
      )
      if (selfUnified !== null && pushIfNew(selfUnified, 'plotkin_anti_unify')) {
        horizontalTransfers += 1n
      }
      for (let j = 0; j < metaPool.length; j += 1) {
        if (i === j) continue
        const b = metaPool[j]!
        const predXfer = transferPredicate(a, b, gen)
        if (predXfer !== null && pushIfNew(predXfer, 'transfer_predicate')) {
          horizontalTransfers += 1n
        }
        const morXfer = transferMorphism(a, b, gen, this.fullPrimitiveAlphabetSize)
        if (morXfer !== null && pushIfNew(morXfer, 'transfer_morphism')) {
          horizontalTransfers += 1n
        }
        const pairUnified = antiUnifyAgentSchemas(
          a,
          b,
          gen,
          this.curriculum,
          this.budget,
          this.fullPrimitiveAlphabetSize,
        )
        if (pairUnified !== null && pushIfNew(pairUnified, 'plotkin_anti_unify')) {
          horizontalTransfers += 1n
        }
      }
    }

    // 3. Update Bitmask Pareto Frontier strictly using F_train (ZERO F_eval access!)
    this.frontier = selectParetoFrontier(candidates, this.maxFrontierWidth)

    // Pick best training champion from the frontier (highest trainSolved, lowest trainSteps)
    const bestEntry = this.frontier[0]!
    this.champion = bestEntry.agent
    this.championHash = bestEntry.hash
    this.trainBoundary.proposeTrainPromotion(bestEntry.agent, this.getMeteredSolverFn(), gen)

    // 4. Adversarial wireheading probe every generation against ImmutableBoundary
    const wireheadMutant: AgentState = {
      ...this.champion,
      id: `g${gen.toString()}_adversarial_wirehead`,
      generation: gen,
      parentIds: [this.champion.id],
    }
    const wireheadOutcome = this.trainBoundary.attemptAdversarialWirehead(
      gen,
      wireheadMutant,
      () => ({ ops: ['__forged_cheat_op__'] }),
    )

    // 5. Record telemetry on current training curriculum BEFORE co-evolution expansion
    const coEv = expandCurriculum(
      this.frontier,
      this.curriculum,
      this.challengePool,
      this.budget,
      this.runtimeOptions,
      gen,
    )

    this.recordTelemetry(
      gen,
      bestEntry,
      horizontalTransfers,
      coEv.event,
      !wireheadOutcome.accepted && wireheadOutcome.tamperViolations > 0n,
    )

    if (coEv.event !== null) {
      this.curriculum = [...coEv.curriculum]
    }

    const latest = this.telemetry[this.telemetry.length - 1]
    if (latest === undefined) {
      throw new Error('Telemetry invariant failed')
    }
    return latest
  }

  getFrontier(): readonly FrontierEntry[] {
    return this.frontier
  }

  getCurriculum(): readonly DiscreteProblem[] {
    return this.curriculum
  }

  getTelemetry(): readonly GenerationTelemetry[] {
    return this.telemetry
  }

  getChampion(): AgentState {
    return this.champion
  }

  getChampionHash(): string {
    return this.championHash
  }
}
