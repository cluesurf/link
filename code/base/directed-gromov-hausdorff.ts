/**
 * Directed Gromov-Hausdorff Transfer Bounds & Unit-Distortion Cliff (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of Theorem 36
 * (`code/proof/Link/DirectedGromovHausdorffTransfer.lean`, Open Problem 9):
 *
 * 1. Exact integer Lawvere quasimetrics (`ExtendedCost = bigint | null`, where `null` denotes `∞`)
 *    and total surjective directed correspondences (`DirectedCorrespondencePair[]`).
 * 2. Exact integer directed Gromov-Hausdorff distortion (`computeDirectedCorrespondenceDistortion`),
 *    correspondence composition (`composeDirectedCorrespondences`), and infinite-distortion
 *    unreachability separation (`distortion === null` whenever finite pairs map to unreachable pairs).
 * 3. Admissible deflated heuristic transport (`transportDeflatedHeuristic`) and deterministic
 *    expansion-metered integer A* (`solveWithGhTransferredHeuristic`), proving graceful degradation
 *    and strict positive transfer gain (`coldExpansions > guidedExpansions`) on non-isometric
 *    bounded-distortion worlds (`δ = 1n`).
 * 4. Sharp unit-distortion cliff family (`createUnitDistortionCliffPair`, `depth >= 2n`): exact
 *    shortest-path quasimetric distortion `δ = 1n`, yet naive open-loop macro replay shatters
 *    completely (`0` solved), whereas bounded-radius local repair (`transferPlanWithLocalRepair`,
 *    `maxRepairRadius = 2n`) restores `100%` validity with bounded overhead.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'
import {
  type PartialWorldMorphism,
  type RepairTransferBudget,
  type RepairTransferReport,
  transferPlanWithLocalRepair,
} from './approximate-morphism-transfer'

/** Extended natural cost `ℕ ∪ {∞}` represented strictly without floats (`null` = `∞`). */
export type ExtendedCost = bigint | null

export interface WeightedDirectedEdge {
  readonly from: string
  readonly to: string
  readonly cost: bigint
  readonly action?: string
}

export interface FiniteDirectedLawvereSpace {
  readonly states: readonly string[]
  readonly distances: ReadonlyMap<string, ReadonlyMap<string, ExtendedCost>>
}

export interface DirectedCorrespondencePair {
  readonly sourceState: string
  readonly targetState: string
}

export interface DistortionWitnessPair {
  readonly sourceFrom: string
  readonly sourceTo: string
  readonly targetFrom: string
  readonly targetTo: string
  readonly sourceDistance: ExtendedCost
  readonly targetDistance: ExtendedCost
  readonly gap: ExtendedCost
}

export interface DirectedDistortionReport {
  readonly isLeftTotal: boolean
  readonly isRightTotal: boolean
  readonly isValidCorrespondence: boolean
  readonly distortion: ExtendedCost
  readonly isZeroDistortion: boolean
  readonly witness?: DistortionWitnessPair
}

export interface DeflatedHeuristicReport {
  readonly epsilon: bigint
  readonly sourceGoal: string
  readonly targetGoal: string
  readonly heuristicByTargetState: ReadonlyMap<string, ExtendedCost>
  readonly admissibleVerified: boolean
  readonly maxSourceToTargetSlack: ExtendedCost
}

export interface DirectedAStarBudget {
  readonly maxExpansions: bigint
  readonly maxMemoryStates: bigint
}

export type DirectedAStarStatus =
  | 'solved'
  | 'unreachable'
  | 'expansion_budget_exhausted'
  | 'memory_budget_exhausted'

export interface DirectedAStarResult {
  readonly status: DirectedAStarStatus
  readonly solved: boolean
  readonly pathStates: readonly string[]
  readonly actions: readonly string[]
  readonly totalCost: bigint
  readonly expansions: bigint
  readonly peakMemoryStates: bigint
}

export interface SpineDecoyDriftPair {
  readonly depth: bigint
  readonly startState: string
  readonly goalState: string
  readonly sourceStates: readonly string[]
  readonly targetStates: readonly string[]
  readonly sourceEdges: readonly WeightedDirectedEdge[]
  readonly targetEdges: readonly WeightedDirectedEdge[]
  readonly sourceSpace: FiniteDirectedLawvereSpace
  readonly targetSpace: FiniteDirectedLawvereSpace
  readonly identityCorrespondence: readonly DirectedCorrespondencePair[]
  readonly expectedOptimalCost: bigint
  readonly expectedGuidedExpansions: bigint
  readonly expectedColdExpansions: bigint
}

export interface UnitDistortionCliffPair {
  readonly depth: bigint
  readonly startState: string
  readonly goalState: string
  readonly sourceStates: readonly string[]
  readonly targetStates: readonly string[]
  readonly sourceEdges: readonly WeightedDirectedEdge[]
  readonly targetEdges: readonly WeightedDirectedEdge[]
  readonly sourceSpace: FiniteDirectedLawvereSpace
  readonly targetSpace: FiniteDirectedLawvereSpace
  readonly correspondence: readonly DirectedCorrespondencePair[]
  readonly sourceEnvironment: DiscreteEnvironment<string, string, string>
  readonly targetEnvironment: DiscreteEnvironment<string, string, string>
  readonly sourcePlan: readonly string[]
  readonly partialMorphism: PartialWorldMorphism<string, string>
  readonly expectedRepairedPlan: readonly string[]
  readonly expectedRepairedCost: bigint
}

export interface SeveredReachabilityPair {
  readonly depth: bigint
  readonly startState: string
  readonly goalState: string
  readonly sourceSpace: FiniteDirectedLawvereSpace
  readonly severedSpace: FiniteDirectedLawvereSpace
  readonly identityCorrespondence: readonly DirectedCorrespondencePair[]
}

export interface NaiveReplayResult {
  readonly valid: boolean
  readonly reachedGoal: boolean
  readonly failedAtStep?: bigint
  readonly finalState: string
  readonly totalCost: bigint
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertIntegerRange(value: bigint, minVal: bigint, maxVal: bigint, label: string): void {
  if (value < minVal || value > maxVal) {
    throw new RangeError(
      `${label} must satisfy ${minVal.toString()} <= ${label} <= ${maxVal.toString()} (got ${value.toString()})`,
    )
  }
}

/* ============================================================================
 * 1. Exact Extended Cost Arithmetic (`ℕ ∪ {∞}`)
 * ========================================================================== */

export function addExtendedCost(left: ExtendedCost, right: ExtendedCost): ExtendedCost {
  if (left === null || right === null) {
    return null
  }
  return left + right
}

export function monusExtendedCost(left: ExtendedCost, right: ExtendedCost): ExtendedCost {
  if (left === null && right === null) {
    return 0n
  }
  if (left === null) {
    return null
  }
  if (right === null) {
    return 0n
  }
  return left >= right ? left - right : 0n
}

export function extendedCostLe(left: ExtendedCost, right: ExtendedCost): boolean {
  if (right === null) {
    return true
  }
  if (left === null) {
    return false
  }
  return left <= right
}

export function maxExtendedCost(left: ExtendedCost, right: ExtendedCost): ExtendedCost {
  if (left === null || right === null) {
    return null
  }
  return left >= right ? left : right
}

export function absDiffExtendedCost(left: ExtendedCost, right: ExtendedCost): ExtendedCost {
  if (left === null && right === null) {
    return 0n
  }
  if (left === null || right === null) {
    return null
  }
  return left >= right ? left - right : right - left
}

/* ============================================================================
 * 2. Finite Directed Lawvere Quasimetric Construction & Validation
 * ========================================================================== */

export function getLawvereDistance(
  space: FiniteDirectedLawvereSpace,
  from: string,
  to: string,
): ExtendedCost {
  const row = space.distances.get(from)
  if (row === undefined || !row.has(to)) {
    throw new RangeError(`State pair (${from}, ${to}) is not present in Lawvere space`)
  }
  return row.get(to) ?? null
}

/**
 * Construct the exact shortest-path directed Lawvere quasimetric space `(S, d)` from a finite
 * weighted directed graph via exact integer Floyd-Warshall (`bigint` only, fail-closed on
 * duplicate states, unknown endpoints, or negative weights).
 */
export function buildLawvereSpaceFromWeightedGraph(
  states: readonly string[],
  edges: readonly WeightedDirectedEdge[],
): FiniteDirectedLawvereSpace {
  if (states.length === 0) {
    throw new RangeError('states must be non-empty')
  }
  const stateSet = new Set<string>()
  for (let index = 0; index < states.length; index += 1) {
    const state = states[index]!
    if (stateSet.has(state)) {
      throw new RangeError(`Duplicate state '${state}' in Lawvere space`)
    }
    stateSet.add(state)
  }

  const dist = new Map<string, Map<string, ExtendedCost>>()
  for (let i = 0; i < states.length; i += 1) {
    const from = states[i]!
    const row = new Map<string, ExtendedCost>()
    for (let j = 0; j < states.length; j += 1) {
      const to = states[j]!
      row.set(to, from === to ? 0n : null)
    }
    dist.set(from, row)
  }

  for (let index = 0; index < edges.length; index += 1) {
    const edge = edges[index]!
    assertNonNegativeBigInt(edge.cost, `edges[${index}].cost`)
    const row = dist.get(edge.from)
    if (row === undefined || !stateSet.has(edge.to)) {
      throw new RangeError(`Edge (${edge.from} -> ${edge.to}) references unknown state`)
    }
    const existing = row.get(edge.to) ?? null
    if (existing === null || edge.cost < existing) {
      row.set(edge.to, edge.cost)
    }
  }

  // Exact integer Floyd-Warshall relaxation
  for (let k = 0; k < states.length; k += 1) {
    const mid = states[k]!
    const midRow = dist.get(mid)!
    for (let i = 0; i < states.length; i += 1) {
      const from = states[i]!
      const fromRow = dist.get(from)!
      const dFromMid = fromRow.get(mid) ?? null
      if (dFromMid === null) {
        continue
      }
      for (let j = 0; j < states.length; j += 1) {
        const to = states[j]!
        const dMidTo = midRow.get(to) ?? null
        if (dMidTo === null) {
          continue
        }
        const candidate = dFromMid + dMidTo
        const current = fromRow.get(to) ?? null
        if (current === null || candidate < current) {
          fromRow.set(to, candidate)
        }
      }
    }
  }

  return {
    states: [...states],
    distances: dist,
  }
}

/**
 * Independently verify `zero_self` (`d(x, x) = 0n`), non-negativity, and the directed triangle
 * inequality `d(x, z) <= d(x, y) + d(y, z)` across all state triples.
 */
export function validateLawvereSpace(space: FiniteDirectedLawvereSpace): boolean {
  if (space.states.length === 0) {
    return false
  }
  const seenStates = new Set<string>()
  for (let i = 0; i < space.states.length; i += 1) {
    const x = space.states[i]!
    if (seenStates.has(x)) {
      return false
    }
    seenStates.add(x)
  }
  for (let i = 0; i < space.states.length; i += 1) {
    const x = space.states[i]!
    const row = space.distances.get(x)
    if (row === undefined) {
      return false
    }
    if (row.get(x) !== 0n) {
      return false
    }
    for (let j = 0; j < space.states.length; j += 1) {
      const y = space.states[j]!
      if (!row.has(y)) {
        return false
      }
      const dxy = row.get(y) ?? null
      if (dxy !== null && dxy < 0n) {
        return false
      }
    }
  }
  for (let i = 0; i < space.states.length; i += 1) {
    const x = space.states[i]!
    for (let k = 0; k < space.states.length; k += 1) {
      const y = space.states[k]!
      const dxy = getLawvereDistance(space, x, y)
      for (let j = 0; j < space.states.length; j += 1) {
        const z = space.states[j]!
        const dxz = getLawvereDistance(space, x, z)
        const dyz = getLawvereDistance(space, y, z)
        if (!extendedCostLe(dxz, addExtendedCost(dxy, dyz))) {
          return false
        }
      }
    }
  }
  return true
}

/**
 * Maximum finite directed distance in `space` (returns `0n` if only self-pairs are finite).
 * Useful as a direct exact-isometry obstruction invariant.
 */
export function computeMaxFiniteDiameter(space: FiniteDirectedLawvereSpace): bigint {
  let maxDist = 0n
  for (let i = 0; i < space.states.length; i += 1) {
    const from = space.states[i]!
    for (let j = 0; j < space.states.length; j += 1) {
      const to = space.states[j]!
      const d = getLawvereDistance(space, from, to)
      if (d !== null && d > maxDist) {
        maxDist = d
      }
    }
  }
  return maxDist
}

/* ============================================================================
 * 3. Directed Correspondence Distortion & Composition
 * ========================================================================== */

/**
 * Compute the exact directed Gromov-Hausdorff distortion of a correspondence `R` between two
 * finite Lawvere quasimetric spaces `(M1, M2)`:
 *   `dis(R) = sup_{(x, y), (x', y') ∈ R} |d1(x, x') - d2(y, y')|` over `ℕ ∪ {∞}`,
 * where matching a finite distance against `∞` yields exact distortion `null` (`∞`).
 */
export function computeDirectedCorrespondenceDistortion(
  sourceSpace: FiniteDirectedLawvereSpace,
  targetSpace: FiniteDirectedLawvereSpace,
  correspondence: readonly DirectedCorrespondencePair[],
): DirectedDistortionReport {
  if (!validateLawvereSpace(sourceSpace)) {
    throw new RangeError('sourceSpace failed Lawvere quasimetric validation')
  }
  if (!validateLawvereSpace(targetSpace)) {
    throw new RangeError('targetSpace failed Lawvere quasimetric validation')
  }

  const sourceSet = new Set<string>(sourceSpace.states)
  const targetSet = new Set<string>(targetSpace.states)
  const coveredSource = new Set<string>()
  const coveredTarget = new Set<string>()

  for (let index = 0; index < correspondence.length; index += 1) {
    const pair = correspondence[index]!
    if (!sourceSet.has(pair.sourceState)) {
      throw new RangeError(`correspondence[${index}].sourceState '${pair.sourceState}' is not in sourceSpace`)
    }
    if (!targetSet.has(pair.targetState)) {
      throw new RangeError(`correspondence[${index}].targetState '${pair.targetState}' is not in targetSpace`)
    }
    coveredSource.add(pair.sourceState)
    coveredTarget.add(pair.targetState)
  }

  const isLeftTotal = coveredSource.size === sourceSet.size
  const isRightTotal = coveredTarget.size === targetSet.size
  const isValidCorrespondence = isLeftTotal && isRightTotal

  let maxGap: ExtendedCost = 0n
  let witness: DistortionWitnessPair | undefined

  for (let i = 0; i < correspondence.length; i += 1) {
    const first = correspondence[i]!
    for (let j = 0; j < correspondence.length; j += 1) {
      const second = correspondence[j]!
      const d1 = getLawvereDistance(sourceSpace, first.sourceState, second.sourceState)
      const d2 = getLawvereDistance(targetSpace, first.targetState, second.targetState)
      const gap = absDiffExtendedCost(d1, d2)
      if (gap === null) {
        return {
          isLeftTotal,
          isRightTotal,
          isValidCorrespondence,
          distortion: null,
          isZeroDistortion: false,
          witness: {
            sourceFrom: first.sourceState,
            sourceTo: second.sourceState,
            targetFrom: first.targetState,
            targetTo: second.targetState,
            sourceDistance: d1,
            targetDistance: d2,
            gap: null,
          },
        }
      }
      if (maxGap !== null && (witness === undefined || gap > maxGap)) {
        maxGap = gap
        witness = {
          sourceFrom: first.sourceState,
          sourceTo: second.sourceState,
          targetFrom: first.targetState,
          targetTo: second.targetState,
          sourceDistance: d1,
          targetDistance: d2,
          gap,
        }
      }
    }
  }

  return {
    isLeftTotal,
    isRightTotal,
    isValidCorrespondence,
    distortion: maxGap,
    isZeroDistortion: isValidCorrespondence && maxGap === 0n,
    witness,
  }
}

/**
 * Relational composition `R13 = {(x, z) | ∃ y, (x, y) ∈ R12 ∧ (y, z) ∈ R23}` with deterministic
 * deduplication in `O(|R12| + |R23| + |R13|)` time via a `Map` index on `second`.
 */
export function composeDirectedCorrespondences(
  first: readonly DirectedCorrespondencePair[],
  second: readonly DirectedCorrespondencePair[],
): readonly DirectedCorrespondencePair[] {
  const targetsByMid = new Map<string, string[]>()
  for (let j = 0; j < second.length; j += 1) {
    const p2 = second[j]!
    const existing = targetsByMid.get(p2.sourceState)
    if (existing !== undefined) {
      existing.push(p2.targetState)
    } else {
      targetsByMid.set(p2.sourceState, [p2.targetState])
    }
  }
  const seen = new Set<string>()
  const composed: DirectedCorrespondencePair[] = []
  for (let i = 0; i < first.length; i += 1) {
    const p1 = first[i]!
    const targetList = targetsByMid.get(p1.targetState)
    if (targetList === undefined) {
      continue
    }
    for (let j = 0; j < targetList.length; j += 1) {
      const targetState = targetList[j]!
      const key = `${p1.sourceState}\u0000${targetState}`
      if (!seen.has(key)) {
        seen.add(key)
        composed.push({
          sourceState: p1.sourceState,
          targetState,
        })
      }
    }
  }
  return composed
}

/* ============================================================================
 * 4. Deflated Heuristic Transport & Deterministic Integer A*
 * ========================================================================== */

/**
 * Transport the exact source goal-distance heuristic `d1(x, sourceGoal)` across a correspondence
 * `R` with verified distortion `epsilon` into a certified admissible lower-bound heuristic
 * `h_trans(y) = max_{x : (x, y) ∈ R} (d1(x, sourceGoal) ∸ epsilon)` on `targetSpace`.
 *
 * Fails closed (`RangeError`) if `correspondence` is not valid, `distortion` is infinite, or
 * `(sourceGoal, targetGoal)` is not related by `correspondence`.
 */
export function transportDeflatedHeuristic(
  sourceSpace: FiniteDirectedLawvereSpace,
  targetSpace: FiniteDirectedLawvereSpace,
  correspondence: readonly DirectedCorrespondencePair[],
  sourceGoal: string,
  targetGoal: string,
  declaredEpsilon?: bigint,
): DeflatedHeuristicReport {
  const distortionReport = computeDirectedCorrespondenceDistortion(
    sourceSpace,
    targetSpace,
    correspondence,
  )
  if (!distortionReport.isValidCorrespondence) {
    throw new RangeError('correspondence must be left-total and right-total')
  }
  if (distortionReport.distortion === null) {
    throw new RangeError('cannot transport finite deflated heuristic across infinite distortion')
  }
  let epsilon = distortionReport.distortion
  if (declaredEpsilon !== undefined) {
    assertNonNegativeBigInt(declaredEpsilon, 'declaredEpsilon')
    if (declaredEpsilon < distortionReport.distortion) {
      throw new RangeError(
        `declaredEpsilon (${declaredEpsilon.toString()}) is smaller than exact distortion (${distortionReport.distortion.toString()})`,
      )
    }
    epsilon = declaredEpsilon
  }

  let goalPairRelated = false
  const sourcesByTarget = new Map<string, string[]>()
  for (let index = 0; index < correspondence.length; index += 1) {
    const pair = correspondence[index]!
    if (pair.sourceState === sourceGoal && pair.targetState === targetGoal) {
      goalPairRelated = true
    }
    const existing = sourcesByTarget.get(pair.targetState)
    if (existing !== undefined) {
      existing.push(pair.sourceState)
    } else {
      sourcesByTarget.set(pair.targetState, [pair.sourceState])
    }
  }
  if (!goalPairRelated) {
    throw new RangeError(`Goal pair (${sourceGoal}, ${targetGoal}) is not in correspondence`)
  }

  const heuristicByTargetState = new Map<string, ExtendedCost>()
  let admissibleVerified = true
  let maxSlack: ExtendedCost = 0n

  for (let index = 0; index < targetSpace.states.length; index += 1) {
    const targetState = targetSpace.states[index]!
    const relatedSources = sourcesByTarget.get(targetState) ?? []
    let bestLower: ExtendedCost = 0n
    for (let sIndex = 0; sIndex < relatedSources.length; sIndex += 1) {
      const sourceState = relatedSources[sIndex]!
      const d1 = getLawvereDistance(sourceSpace, sourceState, sourceGoal)
      const deflated = monusExtendedCost(d1, epsilon)
      bestLower = maxExtendedCost(bestLower, deflated)
    }
    heuristicByTargetState.set(targetState, bestLower)

    const exactTargetDist = getLawvereDistance(targetSpace, targetState, targetGoal)
    if (!extendedCostLe(bestLower, exactTargetDist)) {
      admissibleVerified = false
    }
    const slack = monusExtendedCost(exactTargetDist, bestLower)
    maxSlack = maxExtendedCost(maxSlack, slack)
  }

  return {
    epsilon,
    sourceGoal,
    targetGoal,
    heuristicByTargetState,
    admissibleVerified,
    maxSourceToTargetSlack: maxSlack,
  }
}

interface HeapEntry {
  readonly state: string
  readonly gCost: bigint
  readonly fCost: bigint
}

function compareHeapEntries(left: HeapEntry, right: HeapEntry): number {
  if (left.fCost < right.fCost) {
    return -1
  }
  if (left.fCost > right.fCost) {
    return 1
  }
  if (left.gCost < right.gCost) {
    return -1
  }
  if (left.gCost > right.gCost) {
    return 1
  }
  if (left.state < right.state) {
    return -1
  }
  if (left.state > right.state) {
    return 1
  }
  return 0
}

class DeterministicMinHeap {
  private readonly items: HeapEntry[] = []

  get size(): number {
    return this.items.length
  }

  push(entry: HeapEntry): void {
    this.items.push(entry)
    let index = this.items.length - 1
    while (index > 0) {
      const parentIndex = (index - 1) >> 1
      const parent = this.items[parentIndex]!
      if (compareHeapEntries(entry, parent) >= 0) {
        break
      }
      this.items[index] = parent
      this.items[parentIndex] = entry
      index = parentIndex
    }
  }

  pop(): HeapEntry | undefined {
    const length = this.items.length
    if (length === 0) {
      return undefined
    }
    const min = this.items[0]!
    const last = this.items.pop()!
    if (length > 1) {
      this.items[0] = last
      let index = 0
      const half = (length - 1) >> 1
      while (index < half) {
        const leftIndex = (index << 1) + 1
        const rightIndex = leftIndex + 1
        let smallestIndex = leftIndex
        if (
          rightIndex < length - 1 &&
          compareHeapEntries(this.items[rightIndex]!, this.items[leftIndex]!) < 0
        ) {
          smallestIndex = rightIndex
        }
        const smallest = this.items[smallestIndex]!
        if (compareHeapEntries(last, smallest) <= 0) {
          break
        }
        this.items[index] = smallest
        this.items[smallestIndex] = last
        index = smallestIndex
      }
    }
    return min
  }
}

function reconstructPath(
  startState: string,
  goalState: string,
  parentByState: ReadonlyMap<string, { readonly parent: string; readonly action: string }>,
): { readonly pathStates: readonly string[]; readonly actions: readonly string[] } {
  const reversedStates: string[] = [goalState]
  const reversedActions: string[] = []
  let cursor = goalState
  while (cursor !== startState) {
    const link = parentByState.get(cursor)
    if (link === undefined) {
      throw new Error(`Broken parent pointer while reconstructing path at '${cursor}'`)
    }
    reversedActions.push(link.action)
    reversedStates.push(link.parent)
    cursor = link.parent
  }
  reversedStates.reverse()
  reversedActions.reverse()
  return {
    pathStates: reversedStates,
    actions: reversedActions,
  }
}

/**
 * Deterministic expansion-metered integer A* over a finite weighted directed graph using an
 * `ExtendedCost` heuristic map (`null` prunes certified-unreachable nodes immediately; omitted
 * or zero map yields cold unguided Dijkstra).
 *
 * Supports admissible-but-inconsistent heuristics (as occur when deflating by `epsilon >= 2n`)
 * by re-opening closed states whenever a strictly cheaper `gCost` path is discovered.
 */
export function solveWithGhTransferredHeuristic(
  states: readonly string[],
  edges: readonly WeightedDirectedEdge[],
  startState: string,
  goalState: string,
  heuristicByState: ReadonlyMap<string, ExtendedCost> | undefined,
  budget: DirectedAStarBudget,
): DirectedAStarResult {
  if (states.length === 0) {
    throw new RangeError('states must be non-empty')
  }
  assertPositiveBigInt(budget.maxExpansions, 'budget.maxExpansions')
  assertPositiveBigInt(budget.maxMemoryStates, 'budget.maxMemoryStates')

  const stateSet = new Set<string>()
  for (let i = 0; i < states.length; i += 1) {
    const state = states[i]!
    if (stateSet.has(state)) {
      throw new RangeError(`Duplicate state '${state}'`)
    }
    stateSet.add(state)
  }
  if (!stateSet.has(startState)) {
    throw new RangeError(`startState '${startState}' not in states`)
  }
  if (!stateSet.has(goalState)) {
    throw new RangeError(`goalState '${goalState}' not in states`)
  }

  const outgoing = new Map<string, WeightedDirectedEdge[]>()
  for (let i = 0; i < states.length; i += 1) {
    outgoing.set(states[i]!, [])
  }
  for (let i = 0; i < edges.length; i += 1) {
    const edge = edges[i]!
    assertNonNegativeBigInt(edge.cost, `edges[${i}].cost`)
    if (!stateSet.has(edge.from) || !stateSet.has(edge.to)) {
      throw new RangeError(`Edge (${edge.from} -> ${edge.to}) references unknown state`)
    }
    outgoing.get(edge.from)!.push(edge)
  }

  const heuristicOf = (state: string): ExtendedCost => {
    if (heuristicByState === undefined) {
      return 0n
    }
    const val = heuristicByState.get(state)
    if (val === undefined) {
      return 0n
    }
    if (val !== null) {
      assertNonNegativeBigInt(val, `heuristic[${state}]`)
    }
    return val
  }

  if (startState === goalState) {
    return {
      status: 'solved',
      solved: true,
      pathStates: [startState],
      actions: [],
      totalCost: 0n,
      expansions: 0n,
      peakMemoryStates: 1n,
    }
  }

  const startH = heuristicOf(startState)
  if (startH === null) {
    return {
      status: 'unreachable',
      solved: false,
      pathStates: [],
      actions: [],
      totalCost: 0n,
      expansions: 0n,
      peakMemoryStates: 1n,
    }
  }

  const openHeap = new DeterministicMinHeap()
  openHeap.push({
    state: startState,
    gCost: 0n,
    fCost: startH,
  })
  const bestG = new Map<string, bigint>([[startState, 0n]])
  const parentByState = new Map<string, { readonly parent: string; readonly action: string }>()
  const closed = new Set<string>()
  let expansions = 0n
  let peakMemoryStates = 1n
  let memoryCapped = false
  let minDroppedF: bigint | undefined
  let expansionCapped = false

  while (openHeap.size > 0) {
    const current = openHeap.pop()!
    const knownG = bestG.get(current.state)
    if (knownG === undefined || current.gCost !== knownG || closed.has(current.state)) {
      continue
    }

    if (current.state === goalState) {
      if (minDroppedF !== undefined && current.gCost > minDroppedF) {
        return {
          status: 'memory_budget_exhausted',
          solved: false,
          pathStates: [],
          actions: [],
          totalCost: 0n,
          expansions,
          peakMemoryStates,
        }
      }
      const reconstructed = reconstructPath(startState, goalState, parentByState)
      return {
        status: 'solved',
        solved: true,
        pathStates: reconstructed.pathStates,
        actions: reconstructed.actions,
        totalCost: current.gCost,
        expansions,
        peakMemoryStates,
      }
    }

    if (expansions >= budget.maxExpansions) {
      expansionCapped = true
      break
    }

    closed.add(current.state)
    expansions += 1n

    const adj = outgoing.get(current.state)!
    for (let i = 0; i < adj.length; i += 1) {
      const edge = adj[i]!
      const nextH = heuristicOf(edge.to)
      if (nextH === null) {
        continue
      }
      const nextG = current.gCost + edge.cost
      const nextF = nextG + nextH
      const existingG = bestG.get(edge.to)
      if (existingG !== undefined && nextG >= existingG) {
        continue
      }
      if (existingG === undefined && BigInt(bestG.size) >= budget.maxMemoryStates) {
        memoryCapped = true
        if (minDroppedF === undefined || nextF < minDroppedF) {
          minDroppedF = nextF
        }
        continue
      }
      if (closed.has(edge.to)) {
        closed.delete(edge.to)
      }
      bestG.set(edge.to, nextG)
      parentByState.set(edge.to, {
        parent: current.state,
        action: edge.action ?? `${edge.from}->${edge.to}`,
      })
      const currentMem = BigInt(bestG.size)
      if (currentMem > peakMemoryStates) {
        peakMemoryStates = currentMem
      }
      openHeap.push({
        state: edge.to,
        gCost: nextG,
        fCost: nextF,
      })
    }
  }

  return {
    status: expansionCapped
      ? 'expansion_budget_exhausted'
      : memoryCapped
        ? 'memory_budget_exhausted'
        : 'unreachable',
    solved: false,
    pathStates: [],
    actions: [],
    totalCost: 0n,
    expansions,
    peakMemoryStates,
  }
}

/* ============================================================================
 * 5. Constructive Parametric Families (Mirroring Lean Theorem 36)
 * ========================================================================== */

/**
 * Construct the parametric spine-and-decoy drift pair `(sourceGrid n, driftedGrid n)` (`n >= 2`)
 * with exact directed Gromov-Hausdorff distortion `δ = 1n`, proven non-isometric, yielding
 * `guidedExpansions = n` vs `coldExpansions = 2 * n` (`transferGain = n > 0n`).
 */
export function createSpineDecoyDriftPair(depth: bigint): SpineDecoyDriftPair {
  assertIntegerRange(depth, 2n, 32n, 'depth')
  const states: string[] = []
  for (let i = 0n; i <= depth; i += 1n) {
    states.push(`spine_${i}`)
  }
  for (let i = 0n; i < depth; i += 1n) {
    states.push(`decoy_${i}`)
  }

  const sourceEdges: WeightedDirectedEdge[] = []
  const targetEdges: WeightedDirectedEdge[] = []
  for (let i = 0n; i < depth; i += 1n) {
    sourceEdges.push({ from: `spine_${i}`, to: `decoy_${i}`, cost: 1n, action: `enter_decoy_${i}` })
    sourceEdges.push({ from: `spine_${i}`, to: `spine_${i + 1n}`, cost: 2n, action: `advance_${i}` })
    sourceEdges.push({ from: `decoy_${i}`, to: `spine_${i}`, cost: 3n, action: `exit_decoy_${i}` })

    targetEdges.push({ from: `spine_${i}`, to: `decoy_${i}`, cost: 1n, action: `enter_decoy_${i}` })
    const driftedSpineCost = i === depth - 1n ? 3n : 2n
    targetEdges.push({
      from: `spine_${i}`,
      to: `spine_${i + 1n}`,
      cost: driftedSpineCost,
      action: `advance_${i}`,
    })
    targetEdges.push({ from: `decoy_${i}`, to: `spine_${i}`, cost: 3n, action: `exit_decoy_${i}` })
  }

  const sourceSpace = buildLawvereSpaceFromWeightedGraph(states, sourceEdges)
  const targetSpace = buildLawvereSpaceFromWeightedGraph(states, targetEdges)
  const identityCorrespondence: DirectedCorrespondencePair[] = states.map((s) => ({
    sourceState: s,
    targetState: s,
  }))

  return {
    depth,
    startState: 'spine_0',
    goalState: `spine_${depth}`,
    sourceStates: states,
    targetStates: states,
    sourceEdges,
    targetEdges,
    sourceSpace,
    targetSpace,
    identityCorrespondence,
    expectedOptimalCost: 2n * depth + 1n,
    expectedGuidedExpansions: depth,
    expectedColdExpansions: 2n * depth,
  }
}

/**
 * Deterministically replay an open-loop action plan on `environment` without local repair.
 */
export function replayPlanOnEnvironment<S, A, O>(
  environment: DiscreteEnvironment<S, A, O>,
  initialState: S,
  plan: readonly A[],
): NaiveReplayResult & { readonly finalStateValue: S } {
  const allowedKeys = new Set<string>(environment.actions.map((a) => environment.encodeAction(a)))
  let current = initialState
  let totalCost = 0n
  if (!environment.isViable(current)) {
    return {
      valid: false,
      reachedGoal: false,
      failedAtStep: 0n,
      finalState: environment.encodeState(current),
      finalStateValue: current,
      totalCost: 0n,
    }
  }
  for (let i = 0; i < plan.length; i += 1) {
    const action = plan[i]!
    if (!allowedKeys.has(environment.encodeAction(action)) || !environment.isActionSafe(current, action)) {
      return {
        valid: false,
        reachedGoal: false,
        failedAtStep: BigInt(i),
        finalState: environment.encodeState(current),
        finalStateValue: current,
        totalCost,
      }
    }
    const outcome = environment.step(current, action)
    if (outcome === undefined || outcome.cost < 0n || !environment.isViable(outcome.nextState)) {
      return {
        valid: false,
        reachedGoal: false,
        failedAtStep: BigInt(i),
        finalState: environment.encodeState(current),
        finalStateValue: current,
        totalCost,
      }
    }
    totalCost += outcome.cost
    current = outcome.nextState
  }
  const reachedGoal = environment.isGoal(current)
  return {
    valid: reachedGoal,
    reachedGoal,
    finalState: environment.encodeState(current),
    finalStateValue: current,
    totalCost,
  }
}

/**
 * Construct the sharp unit-distortion cliff pair `(cliffSource n, cliffTarget n)` (`n >= 2`):
 * - Shortest-path Lawvere quasimetric distortion is EXACTLY `δ = 1n`,
 * - Naive open-loop replay of ANY valid source plan SHATTERS (`valid = false`),
 * - Bounded-radius local repair (`maxRepairRadius = 2n, maxRepairCost = 2n`) restores `100%`
 *   validity with `defectCount = 1n` and exact cost `n + 1n`.
 */
export function createUnitDistortionCliffPair(depth: bigint): UnitDistortionCliffPair {
  assertIntegerRange(depth, 2n, 32n, 'depth')
  const sourceStates: string[] = []
  const targetStates: string[] = []
  for (let i = 0n; i <= depth; i += 1n) {
    sourceStates.push(`s_${i}`)
    targetStates.push(`s_${i}`)
  }
  targetStates.push('detour')

  const sharedActions: string[] = []
  for (let i = 0n; i < depth; i += 1n) {
    sharedActions.push(`step_${i}`)
  }
  sharedActions.push('enter_detour', 'exit_detour', 'rollback_detour')

  const sourceEdges: WeightedDirectedEdge[] = []
  const sourcePlan: string[] = []
  for (let i = 0n; i < depth; i += 1n) {
    sourceEdges.push({ from: `s_${i}`, to: `s_${i + 1n}`, cost: 1n, action: `step_${i}` })
    sourcePlan.push(`step_${i}`)
  }

  const targetEdges: WeightedDirectedEdge[] = []
  const expectedRepairedPlan: string[] = []
  for (let i = 0n; i < depth - 1n; i += 1n) {
    targetEdges.push({ from: `s_${i}`, to: `s_${i + 1n}`, cost: 1n, action: `step_${i}` })
    expectedRepairedPlan.push(`step_${i}`)
  }
  targetEdges.push({ from: `s_${depth - 1n}`, to: 'detour', cost: 1n, action: 'enter_detour' })
  targetEdges.push({ from: 'detour', to: `s_${depth}`, cost: 1n, action: 'exit_detour' })
  targetEdges.push({ from: 'detour', to: `s_${depth - 1n}`, cost: 1n, action: 'rollback_detour' })
  expectedRepairedPlan.push('enter_detour', 'exit_detour')

  const sourceSpace = buildLawvereSpaceFromWeightedGraph(sourceStates, sourceEdges)
  const targetSpace = buildLawvereSpaceFromWeightedGraph(targetStates, targetEdges)

  const correspondence: DirectedCorrespondencePair[] = []
  for (let i = 0n; i <= depth; i += 1n) {
    correspondence.push({ sourceState: `s_${i}`, targetState: `s_${i}` })
  }
  correspondence.push({ sourceState: `s_${depth - 1n}`, targetState: 'detour' })

  const sourceTransitionMap = new Map<string, { readonly nextState: string; readonly cost: bigint }>()
  for (let i = 0; i < sourceEdges.length; i += 1) {
    const e = sourceEdges[i]!
    sourceTransitionMap.set(`${e.from}|${e.action!}`, { nextState: e.to, cost: e.cost })
  }
  const targetTransitionMap = new Map<string, { readonly nextState: string; readonly cost: bigint }>()
  for (let i = 0; i < targetEdges.length; i += 1) {
    const e = targetEdges[i]!
    targetTransitionMap.set(`${e.from}|${e.action!}`, { nextState: e.to, cost: e.cost })
  }

  const goalState = `s_${depth}`
  const sourceEnvironment: DiscreteEnvironment<string, string, string> = {
    actions: sharedActions,
    observe: (state) => state,
    encodeObservation: (obs) => obs,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    step: (state, action) => sourceTransitionMap.get(`${state}|${action}`),
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === goalState,
  }
  const targetEnvironment: DiscreteEnvironment<string, string, string> = {
    actions: sharedActions,
    observe: (state) => state,
    encodeObservation: (obs) => obs,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    step: (state, action) => targetTransitionMap.get(`${state}|${action}`),
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === goalState,
  }

  const partialMorphism: PartialWorldMorphism<string, string> = {
    mapState: (state) => state,
    mapAction: (action) => action,
    costSlack: 0n,
  }

  return {
    depth,
    startState: 's_0',
    goalState,
    sourceStates,
    targetStates,
    sourceEdges,
    targetEdges,
    sourceSpace,
    targetSpace,
    correspondence,
    sourceEnvironment,
    targetEnvironment,
    sourcePlan,
    partialMorphism,
    expectedRepairedPlan,
    expectedRepairedCost: depth + 1n,
  }
}

/**
 * Evaluate both naive open-loop replay AND bounded-radius local repair on a unit-distortion cliff
 * pair, verifying that repair restores `100%` validity whenever naive replay shatters.
 */
export function evaluateUnitDistortionCliff(
  pair: UnitDistortionCliffPair,
  repairBudget: RepairTransferBudget,
): {
  readonly distortionReport: DirectedDistortionReport
  readonly naiveReplay: NaiveReplayResult
  readonly repairedTransfer: RepairTransferReport<string, string>
} {
  const distortionReport = computeDirectedCorrespondenceDistortion(
    pair.sourceSpace,
    pair.targetSpace,
    pair.correspondence,
  )
  const naiveReplay = replayPlanOnEnvironment(pair.targetEnvironment, pair.startState, pair.sourcePlan)
  const repairedTransfer = transferPlanWithLocalRepair(
    pair.sourceEnvironment,
    pair.startState,
    pair.sourcePlan,
    pair.targetEnvironment,
    pair.startState,
    pair.partialMorphism,
    repairBudget,
  )
  return {
    distortionReport,
    naiveReplay,
    repairedTransfer,
  }
}

/**
 * Construct a severed-reachability pair (`depth >= 2n`) where `d1(s_0, s_n) = depth` is finite
 * while `d2(s_0, s_n) = null` (`∞`), guaranteeing infinite distortion under any endpoint-matching
 * correspondence.
 */
export function createSeveredReachabilityPair(depth: bigint): SeveredReachabilityPair {
  assertIntegerRange(depth, 2n, 32n, 'depth')
  const states: string[] = []
  for (let i = 0n; i <= depth; i += 1n) {
    states.push(`s_${i}`)
  }
  const sourceEdges: WeightedDirectedEdge[] = []
  const severedEdges: WeightedDirectedEdge[] = []
  for (let i = 0n; i < depth; i += 1n) {
    sourceEdges.push({ from: `s_${i}`, to: `s_${i + 1n}`, cost: 1n, action: `step_${i}` })
    if (i < depth - 1n) {
      severedEdges.push({ from: `s_${i}`, to: `s_${i + 1n}`, cost: 1n, action: `step_${i}` })
    }
  }
  const sourceSpace = buildLawvereSpaceFromWeightedGraph(states, sourceEdges)
  const severedSpace = buildLawvereSpaceFromWeightedGraph(states, severedEdges)
  const identityCorrespondence: DirectedCorrespondencePair[] = states.map((s) => ({
    sourceState: s,
    targetState: s,
  }))
  return {
    depth,
    startState: 's_0',
    goalState: `s_${depth}`,
    sourceSpace,
    severedSpace,
    identityCorrespondence,
  }
}
