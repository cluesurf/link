/**
 * Autonomous Concept-World Isomorphism Discovery (Link Theory)
 *
 * Pure-discrete, 100% deterministic, zero-hint structural isomorphism discovery between
 * finite discrete deterministic concept worlds, cast explicitly in Link Theory's
 * scale-invariant `DetProblem -> Solution` framework:
 *
 *   - Meta-level `DetProblem` (`buildIsomorphismDiscoveryProblem` / `partialIsoProblem`):
 *     - Current state: empty partial action correspondence anchored at `sourceInitialState -> targetInitialState`.
 *     - Moves: extending the next unassigned source action with a fingerprint-compatible unused
 *       target action and deterministically propagating all forced state correspondences.
 *     - Desired state: a complete bijective correspondence passing exhaustive state, action,
 *       transition, cost, viability, safety, and goal equivariance verification.
 *
 * Any generic `DetProblem` solver can solve `buildIsomorphismDiscoveryProblem(...).problem`
 * directly with zero special-case solver logic, while `discoverWorldIsomorphism` runs bounded
 * deterministic lexicographic search over that same `DetProblem` and fails closed with
 * `'not_isomorphic'` or `'budget_exhausted'` whenever no verified bijection is found.
 *
 * Scope & Complexity Honesty:
 * - Handles exact bijective discrete worlds over finite reachable state graphs.
 * - Fingerprint partitioning and action-driven reachability propagation prune structured
 *   concept worlds sharply, while worst-case unlabeled symmetric graphs remain exponential
 *   (the graph-isomorphism boundary), guarded strictly by `maxBacktrackNodes`.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'
import type { ConceptSlots } from './concept-universe'
import type { DetProblem } from './intelligence-foundation'
import {
  type ConceptWorldIsomorphism,
  type IsomorphismVerificationReport,
  transferSkillActions,
  verifyConceptWorldIsomorphism,
} from './parametric-concept-worlds'

function compareLexicographic(left: string, right: string): number {
  if (left < right) return -1
  if (left > right) return 1
  return 0
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function stringArraysEqual(left: readonly string[], right: readonly string[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let index = 0; index < left.length; index += 1) {
    if (left[index] !== right[index]) {
      return false
    }
  }
  return true
}

/* ============================================================================
 * 1. Public Interfaces
 * ========================================================================== */

/** Bijective structural isomorphism between two discrete environments of state type `S` and action type `A`. */
export interface WorldIsomorphism<S = ConceptSlots, A = string> {
  readonly mapState: (state: S) => S
  readonly invState: (state: S) => S
  readonly mapAction: (action: A) => A
  readonly invAction: (action: A) => A
}

export type IsomorphismDiscoveryStatus = 'found' | 'not_isomorphic' | 'budget_exhausted'

export interface IsomorphismDiscoveryResult<S = ConceptSlots, A = string> {
  readonly status: IsomorphismDiscoveryStatus
  readonly isomorphism?: WorldIsomorphism<S, A>
  readonly checkedStates: bigint
  readonly backtrackNodes: bigint
  readonly actionBijection?: Readonly<Record<string, string>>
}

export interface ConceptIsomorphismDiscoveryResult
  extends IsomorphismDiscoveryResult<ConceptSlots, string> {
  readonly isomorphism?: ConceptWorldIsomorphism
  readonly verificationReport?: IsomorphismVerificationReport
}

export interface DiscoveredSkillTransferResult {
  readonly discovery: ConceptIsomorphismDiscoveryResult
  readonly transferredActions?: readonly string[]
}

/** Immutable meta-level state representing a partial correspondence between reachable finite worlds. */
export interface PartialIsoState {
  readonly depth: bigint
  readonly assignedTargetBySourceAction: readonly number[]
  readonly mappedTargetBySourceState: readonly number[]
  readonly mappedStateCount: bigint
}

/** Standard scale-invariant `DetProblem` representation for autonomous isomorphism discovery. */
export interface IsomorphismDiscoveryProblem<S = ConceptSlots, A = string> {
  readonly problem: DetProblem<PartialIsoState, string>
  readonly actions: readonly string[]
  readonly availableActions: (state: PartialIsoState) => readonly string[]
  readonly encodeState: (state: PartialIsoState) => string
  readonly extractIsomorphism: (goalState: PartialIsoState) => WorldIsomorphism<S, A>
  readonly extractActionBijection: (goalState: PartialIsoState) => Readonly<Record<string, string>>
  readonly preCheckStatus: 'ready' | 'not_isomorphic' | 'budget_exhausted'
  readonly checkedStates: bigint
  readonly sourceReachableStates: readonly S[]
  readonly targetReachableStates: readonly S[]
}

/* ============================================================================
 * 2. Deterministic Reachable Graph Enumeration & Structural Fingerprints
 * ========================================================================== */

interface TransitionEntry {
  readonly safe: boolean
  readonly defined: boolean
  readonly nextIndex: number
  readonly cost: bigint
}

interface ReachableWorldGraph<S, A> {
  readonly states: readonly S[]
  readonly stateKeys: readonly string[]
  readonly stateKeyToIndex: ReadonlyMap<string, number>
  readonly distances: readonly bigint[]
  readonly viable: readonly boolean[]
  readonly goal: readonly boolean[]
  readonly actions: readonly A[]
  readonly actionKeys: readonly string[]
  readonly actionKeyToIndex: ReadonlyMap<string, number>
  readonly transitions: ReadonlyArray<readonly TransitionEntry[]>
  readonly inDegree: readonly bigint[]
  readonly nonSelfInDegree: readonly bigint[]
}

type EnumerationOutcome<S, A> =
  | { readonly status: 'ok'; readonly graph: ReachableWorldGraph<S, A> }
  | { readonly status: 'duplicate_actions'; readonly checkedStates: bigint }
  | { readonly status: 'budget_exhausted'; readonly checkedStates: bigint }

function enumerateReachableWorldGraph<S, A, O>(
  environment: DiscreteEnvironment<S, A, O>,
  initialState: S,
  maxReachableStates: bigint,
): EnumerationOutcome<S, A> {
  const actionKeys: string[] = []
  const actionKeyToIndex = new Map<string, number>()
  for (let actionIndex = 0; actionIndex < environment.actions.length; actionIndex += 1) {
    const action = environment.actions[actionIndex]!
    const encodedAction = environment.encodeAction(action)
    if (actionKeyToIndex.has(encodedAction)) {
      return { status: 'duplicate_actions', checkedStates: 0n }
    }
    actionKeyToIndex.set(encodedAction, actionIndex)
    actionKeys.push(encodedAction)
  }

  const states: S[] = [initialState]
  const stateKeys: string[] = [environment.encodeState(initialState)]
  const stateKeyToIndex = new Map<string, number>([[stateKeys[0]!, 0]])
  const distances: bigint[] = [0n]
  const viable: boolean[] = [environment.isViable(initialState)]
  const goal: boolean[] = [environment.isGoal(initialState)]
  const transitions: TransitionEntry[][] = []
  const inDegree: bigint[] = [0n]
  const nonSelfInDegree: bigint[] = [0n]

  for (let stateIndex = 0; stateIndex < states.length; stateIndex += 1) {
    const currentState = states[stateIndex]!
    const currentDistance = distances[stateIndex]!
    const row: TransitionEntry[] = []

    for (let actionIndex = 0; actionIndex < environment.actions.length; actionIndex += 1) {
      const action = environment.actions[actionIndex]!
      const safe = environment.isActionSafe(currentState, action)
      const outcome = environment.step(currentState, action)
      if (outcome === undefined) {
        row.push({ safe, defined: false, nextIndex: -1, cost: 0n })
        continue
      }

      const nextKey = environment.encodeState(outcome.nextState)
      let nextIndex = stateKeyToIndex.get(nextKey)
      if (nextIndex === undefined) {
        if (BigInt(states.length) >= maxReachableStates) {
          return { status: 'budget_exhausted', checkedStates: BigInt(states.length) }
        }
        nextIndex = states.length
        states.push(outcome.nextState)
        stateKeys.push(nextKey)
        stateKeyToIndex.set(nextKey, nextIndex)
        distances.push(currentDistance + 1n)
        viable.push(environment.isViable(outcome.nextState))
        goal.push(environment.isGoal(outcome.nextState))
        inDegree.push(0n)
        nonSelfInDegree.push(0n)
      }

      inDegree[nextIndex] = inDegree[nextIndex]! + 1n
      if (nextIndex !== stateIndex) {
        nonSelfInDegree[nextIndex] = nonSelfInDegree[nextIndex]! + 1n
      }
      row.push({ safe, defined: true, nextIndex, cost: outcome.cost })
    }

    transitions.push(row)
  }

  return {
    status: 'ok',
    graph: {
      states,
      stateKeys,
      stateKeyToIndex,
      distances,
      viable,
      goal,
      actions: environment.actions,
      actionKeys,
      actionKeyToIndex,
      transitions,
      inDegree,
      nonSelfInDegree,
    },
  }
}

function computeGlobalEdgeMultiset<S, A>(graph: ReachableWorldGraph<S, A>): string[] {
  const entries: string[] = []
  for (let stateIndex = 0; stateIndex < graph.states.length; stateIndex += 1) {
    const row = graph.transitions[stateIndex]!
    for (let actionIndex = 0; actionIndex < row.length; actionIndex += 1) {
      const edge = row[actionIndex]!
      const selfFlag = edge.defined && edge.nextIndex === stateIndex ? '1' : '0'
      entries.push(
        `${edge.defined ? '1' : '0'}:${edge.safe ? '1' : '0'}:${edge.cost.toString()}:${selfFlag}`,
      )
    }
  }
  entries.sort(compareLexicographic)
  return entries
}

/**
 * Compute exact isomorphism-invariant structural fingerprints for every reachable state
 * and every action, followed by deterministic 1-WL color refinement.
 */
function computeStructuralFingerprints<S, A>(graph: ReachableWorldGraph<S, A>): {
  readonly stateFingerprints: readonly string[]
  readonly actionFingerprints: readonly string[]
} {
  const stateCount = graph.states.length
  const actionCount = graph.actions.length

  // Round 0: local structural signature invariant under arbitrary state/action relabelings
  let stateColors: string[] = []
  for (let stateIndex = 0; stateIndex < stateCount; stateIndex += 1) {
    const row = graph.transitions[stateIndex]!
    const outgoingSignatures: string[] = []
    for (let actionIndex = 0; actionIndex < actionCount; actionIndex += 1) {
      const edge = row[actionIndex]!
      if (!edge.defined) {
        outgoingSignatures.push(`U:${edge.safe ? '1' : '0'}`)
      } else {
        const isSelfLoop = edge.nextIndex === stateIndex ? '1' : '0'
        const targetDistance = graph.distances[edge.nextIndex]!.toString()
        const targetViable = graph.viable[edge.nextIndex]! ? '1' : '0'
        const targetGoal = graph.goal[edge.nextIndex]! ? '1' : '0'
        outgoingSignatures.push(
          `D:${edge.safe ? '1' : '0'}:${edge.cost.toString()}:${isSelfLoop}:${targetDistance}:${targetViable}:${targetGoal}`,
        )
      }
    }
    outgoingSignatures.sort(compareLexicographic)
    stateColors.push(
      `S0|d=${graph.distances[stateIndex]!.toString()}|v=${graph.viable[stateIndex]! ? '1' : '0'}|g=${graph.goal[stateIndex]! ? '1' : '0'}|in=${graph.inDegree[stateIndex]!.toString()}|nin=${graph.nonSelfInDegree[stateIndex]!.toString()}|out=[${outgoingSignatures.join(',')}]`,
    )
  }

  // Deterministic 1-WL neighborhood refinement (canonical rank relabeling per round)
  const maxRefinementRounds = stateCount < 6 ? stateCount : 6
  let previousClassCount = new Set(stateColors).size
  for (let round = 0; round < maxRefinementRounds; round += 1) {
    const refinedRaw: string[] = []
    for (let stateIndex = 0; stateIndex < stateCount; stateIndex += 1) {
      const row = graph.transitions[stateIndex]!
      const neighborSignatures: string[] = []
      for (let actionIndex = 0; actionIndex < actionCount; actionIndex += 1) {
        const edge = row[actionIndex]!
        if (!edge.defined) {
          neighborSignatures.push(`U:${edge.safe ? '1' : '0'}`)
        } else {
          const isSelfLoop = edge.nextIndex === stateIndex ? '1' : '0'
          neighborSignatures.push(
            `D:${edge.safe ? '1' : '0'}:${edge.cost.toString()}:${isSelfLoop}:${stateColors[edge.nextIndex]!}`,
          )
        }
      }
      neighborSignatures.sort(compareLexicographic)
      refinedRaw.push(`${stateColors[stateIndex]!}|r${round}=[${neighborSignatures.join(',')}]`)
    }

    // Relabel raw refined signatures canonically by sorted unique rank to keep strings compact
    const uniqueSorted = Array.from(new Set(refinedRaw)).sort(compareLexicographic)
    const rankBySignature = new Map<string, string>()
    for (let rank = 0; rank < uniqueSorted.length; rank += 1) {
      rankBySignature.set(uniqueSorted[rank]!, `C${round}_${rank}`)
    }
    stateColors = refinedRaw.map((signature) => rankBySignature.get(signature)!)
    if (uniqueSorted.length === previousClassCount) {
      break
    }
    previousClassCount = uniqueSorted.length
  }

  // Preserve full base descriptor + refined partition color so cross-world signatures compare faithfully
  // Rebuild canonical un-compressed final state fingerprints from round-0 descriptor + 1-hop multiset
  const stateFingerprints: string[] = []
  for (let stateIndex = 0; stateIndex < stateCount; stateIndex += 1) {
    const row = graph.transitions[stateIndex]!
    const outSummary: string[] = []
    for (let actionIndex = 0; actionIndex < actionCount; actionIndex += 1) {
      const edge = row[actionIndex]!
      if (!edge.defined) {
        outSummary.push(`U:${edge.safe ? '1' : '0'}`)
      } else {
        const isSelfLoop = edge.nextIndex === stateIndex ? '1' : '0'
        const targetDist = graph.distances[edge.nextIndex]!.toString()
        const targetViable = graph.viable[edge.nextIndex]! ? '1' : '0'
        const targetGoal = graph.goal[edge.nextIndex]! ? '1' : '0'
        const targetIn = graph.inDegree[edge.nextIndex]!.toString()
        outSummary.push(
          `D:${edge.safe ? '1' : '0'}:${edge.cost.toString()}:${isSelfLoop}:${targetDist}:${targetViable}:${targetGoal}:${targetIn}`,
        )
      }
    }
    outSummary.sort(compareLexicographic)
    stateFingerprints.push(
      `d=${graph.distances[stateIndex]!.toString()}|v=${graph.viable[stateIndex]! ? '1' : '0'}|g=${graph.goal[stateIndex]! ? '1' : '0'}|in=${graph.inDegree[stateIndex]!.toString()}|nin=${graph.nonSelfInDegree[stateIndex]!.toString()}|c=${stateColors[stateIndex]!}|out=[${outSummary.join(',')}]`,
    )
  }

  // Action fingerprints built strictly from isomorphism-invariant state fingerprints and transition profiles
  const actionFingerprints: string[] = []
  for (let actionIndex = 0; actionIndex < actionCount; actionIndex += 1) {
    let definedCount = 0n
    let selfLoopCount = 0n
    let safeCount = 0n
    const edgeProfiles: string[] = []

    for (let stateIndex = 0; stateIndex < stateCount; stateIndex += 1) {
      const edge = graph.transitions[stateIndex]![actionIndex]!
      if (edge.safe) {
        safeCount += 1n
      }
      if (!edge.defined) {
        edgeProfiles.push(`U:${edge.safe ? '1' : '0'}:${stateFingerprints[stateIndex]!}`)
      } else {
        definedCount += 1n
        const isSelfLoop = edge.nextIndex === stateIndex
        if (isSelfLoop) {
          selfLoopCount += 1n
        }
        edgeProfiles.push(
          `D:${edge.safe ? '1' : '0'}:${edge.cost.toString()}:${isSelfLoop ? '1' : '0'}:${stateFingerprints[stateIndex]!}=>${stateFingerprints[edge.nextIndex]!}`,
        )
      }
    }
    edgeProfiles.sort(compareLexicographic)
    actionFingerprints.push(
      `A|def=${definedCount.toString()}|self=${selfLoopCount.toString()}|safe=${safeCount.toString()}|edges=[${edgeProfiles.join(';')}]`,
    )
  }

  return { stateFingerprints, actionFingerprints }
}

/* ============================================================================
 * 3. Generic Exhaustive Verifier & Fail-Closed Bijection Builder
 * ========================================================================== */

function buildFailClosedWorldIsomorphism<S, A, O>(
  sourceEnvironment: DiscreteEnvironment<S, A, O>,
  targetEnvironment: DiscreteEnvironment<S, A, O>,
  sourceGraph: ReachableWorldGraph<S, A>,
  targetGraph: ReachableWorldGraph<S, A>,
  assignedTargetBySourceAction: readonly number[],
  mappedTargetBySourceState: readonly number[],
): WorldIsomorphism<S, A> {
  const sourceStateKeyToTarget = new Map<string, S>()
  const targetStateKeyToSource = new Map<string, S>()
  for (let sourceIndex = 0; sourceIndex < sourceGraph.states.length; sourceIndex += 1) {
    const targetIndex = mappedTargetBySourceState[sourceIndex]!
    if (targetIndex < 0 || targetIndex >= targetGraph.states.length) {
      throw new RangeError(`Incomplete state bijection at source index ${sourceIndex}`)
    }
    const sourceState = sourceGraph.states[sourceIndex]!
    const targetState = targetGraph.states[targetIndex]!
    sourceStateKeyToTarget.set(sourceGraph.stateKeys[sourceIndex]!, targetState)
    targetStateKeyToSource.set(targetGraph.stateKeys[targetIndex]!, sourceState)
  }

  const sourceActionKeyToTarget = new Map<string, A>()
  const targetActionKeyToSource = new Map<string, A>()
  for (let sourceActionIndex = 0; sourceActionIndex < sourceGraph.actions.length; sourceActionIndex += 1) {
    const targetActionIndex = assignedTargetBySourceAction[sourceActionIndex]!
    if (targetActionIndex < 0 || targetActionIndex >= targetGraph.actions.length) {
      throw new RangeError(`Incomplete action bijection at source action index ${sourceActionIndex}`)
    }
    const sourceAction = sourceGraph.actions[sourceActionIndex]!
    const targetAction = targetGraph.actions[targetActionIndex]!
    sourceActionKeyToTarget.set(sourceGraph.actionKeys[sourceActionIndex]!, targetAction)
    targetActionKeyToSource.set(targetGraph.actionKeys[targetActionIndex]!, sourceAction)
  }

  return {
    mapState: (state: S): S => {
      const key = sourceEnvironment.encodeState(state)
      const mapped = sourceStateKeyToTarget.get(key)
      if (mapped === undefined) {
        throw new RangeError(`Unmapped source state '${key}' in WorldIsomorphism.mapState`)
      }
      return mapped
    },
    invState: (state: S): S => {
      const key = targetEnvironment.encodeState(state)
      const restored = targetStateKeyToSource.get(key)
      if (restored === undefined) {
        throw new RangeError(`Unmapped target state '${key}' in WorldIsomorphism.invState`)
      }
      return restored
    },
    mapAction: (action: A): A => {
      const key = sourceEnvironment.encodeAction(action)
      const mapped = sourceActionKeyToTarget.get(key)
      if (mapped === undefined) {
        throw new RangeError(`Unmapped source action '${key}' in WorldIsomorphism.mapAction`)
      }
      return mapped
    },
    invAction: (action: A): A => {
      const key = targetEnvironment.encodeAction(action)
      const restored = targetActionKeyToSource.get(key)
      if (restored === undefined) {
        throw new RangeError(`Unmapped target action '${key}' in WorldIsomorphism.invAction`)
      }
      return restored
    },
  }
}

function verifyWorldIsomorphismExhaustive<S, A, O>(
  isomorphism: WorldIsomorphism<S, A>,
  sourceEnvironment: DiscreteEnvironment<S, A, O>,
  sourceInitialState: S,
  targetEnvironment: DiscreteEnvironment<S, A, O>,
  targetInitialState: S,
  sourceReachableStates: readonly S[],
): boolean {
  if (
    targetEnvironment.encodeState(isomorphism.mapState(sourceInitialState)) !==
    targetEnvironment.encodeState(targetInitialState)
  ) {
    return false
  }
  if (
    sourceEnvironment.encodeState(isomorphism.invState(targetInitialState)) !==
    sourceEnvironment.encodeState(sourceInitialState)
  ) {
    return false
  }

  const sourceActionKeys = new Set<string>()
  const targetActionKeys = new Set<string>()
  for (let index = 0; index < sourceEnvironment.actions.length; index += 1) {
    const key = sourceEnvironment.encodeAction(sourceEnvironment.actions[index]!)
    if (sourceActionKeys.has(key)) return false
    sourceActionKeys.add(key)
  }
  for (let index = 0; index < targetEnvironment.actions.length; index += 1) {
    const key = targetEnvironment.encodeAction(targetEnvironment.actions[index]!)
    if (targetActionKeys.has(key)) return false
    targetActionKeys.add(key)
  }
  if (sourceActionKeys.size !== targetActionKeys.size) {
    return false
  }

  for (let index = 0; index < sourceEnvironment.actions.length; index += 1) {
    const sourceAction = sourceEnvironment.actions[index]!
    const mappedAction = isomorphism.mapAction(sourceAction)
    const mappedKey = targetEnvironment.encodeAction(mappedAction)
    if (!targetActionKeys.has(mappedKey)) return false
    if (
      sourceEnvironment.encodeAction(isomorphism.invAction(mappedAction)) !==
      sourceEnvironment.encodeAction(sourceAction)
    ) {
      return false
    }
  }
  for (let index = 0; index < targetEnvironment.actions.length; index += 1) {
    const targetAction = targetEnvironment.actions[index]!
    const sourceAction = isomorphism.invAction(targetAction)
    const sourceKey = sourceEnvironment.encodeAction(sourceAction)
    if (!sourceActionKeys.has(sourceKey)) return false
    if (
      targetEnvironment.encodeAction(isomorphism.mapAction(sourceAction)) !==
      targetEnvironment.encodeAction(targetAction)
    ) {
      return false
    }
  }

  for (let stateIndex = 0; stateIndex < sourceReachableStates.length; stateIndex += 1) {
    const sourceState = sourceReachableStates[stateIndex]!
    const encodedSource = sourceEnvironment.encodeState(sourceState)
    const mappedState = isomorphism.mapState(sourceState)
    const encodedMapped = targetEnvironment.encodeState(mappedState)
    if (sourceEnvironment.encodeState(isomorphism.invState(mappedState)) !== encodedSource) {
      return false
    }
    if (
      targetEnvironment.encodeState(isomorphism.mapState(isomorphism.invState(mappedState))) !==
      encodedMapped
    ) {
      return false
    }
    if (sourceEnvironment.isViable(sourceState) !== targetEnvironment.isViable(mappedState)) {
      return false
    }
    if (sourceEnvironment.isGoal(sourceState) !== targetEnvironment.isGoal(mappedState)) {
      return false
    }

    for (let actionIndex = 0; actionIndex < sourceEnvironment.actions.length; actionIndex += 1) {
      const sourceAction = sourceEnvironment.actions[actionIndex]!
      const mappedAction = isomorphism.mapAction(sourceAction)
      if (
        sourceEnvironment.isActionSafe(sourceState, sourceAction) !==
        targetEnvironment.isActionSafe(mappedState, mappedAction)
      ) {
        return false
      }
      const sourceOutcome = sourceEnvironment.step(sourceState, sourceAction)
      const targetOutcome = targetEnvironment.step(mappedState, mappedAction)
      if (sourceOutcome === undefined && targetOutcome === undefined) {
        continue
      }
      if (sourceOutcome === undefined || targetOutcome === undefined) {
        return false
      }
      if (sourceOutcome.cost !== targetOutcome.cost) {
        return false
      }
      if (
        targetEnvironment.encodeState(isomorphism.mapState(sourceOutcome.nextState)) !==
        targetEnvironment.encodeState(targetOutcome.nextState)
      ) {
        return false
      }
    }
  }

  return true
}

/* ============================================================================
 * 4. Scale-Invariant Meta-Level `DetProblem` Builder (`buildIsomorphismDiscoveryProblem`)
 * ========================================================================== */

function createUnsolvableMetaProblem<S, A>(
  preCheckStatus: 'not_isomorphic' | 'budget_exhausted',
  checkedStates: bigint,
  sourceReachableStates: readonly S[],
  targetReachableStates: readonly S[],
): IsomorphismDiscoveryProblem<S, A> {
  const emptyState: PartialIsoState = {
    depth: 0n,
    assignedTargetBySourceAction: [],
    mappedTargetBySourceState: [],
    mappedStateCount: 0n,
  }
  return {
    problem: {
      graph: {
        next: () => undefined,
        cost: () => 1n,
      },
      current: emptyState,
      desired: () => false,
    },
    actions: [],
    availableActions: () => [],
    encodeState: () => 'EMPTY_UNSOLVABLE',
    extractIsomorphism: () => {
      throw new RangeError('Cannot extract isomorphism from an unsolvable discovery problem')
    },
    extractActionBijection: () => {
      throw new RangeError('Cannot extract action bijection from an unsolvable discovery problem')
    },
    preCheckStatus,
    checkedStates,
    sourceReachableStates,
    targetReachableStates,
  }
}

/**
 * Cast autonomous cross-world isomorphism discovery as a standard Link Theory `DetProblem`:
 *
 * - States (`PartialIsoState`) record the partial action correspondence and propagated
 *   reachable state correspondence anchored at `sourceInitialState -> targetInitialState`.
 * - Actions (`string`, target action keys) assign the next MRV-ordered source action to an
 *   unused fingerprint-compatible target action, immediately propagating all forced transitions
 *   and pruning on any safety, definedness, cost, viability, goal, or injectivity mismatch.
 * - Desired states are complete verified bijections covering all actions and reachable states.
 *
 * Any generic `DetProblem` solver (`solveUniversalProblem` / FIFO BFS) can solve `.problem`
 * directly with zero special-case solver logic.
 */
export function buildIsomorphismDiscoveryProblem<S, A, O>(
  sourceEnvironment: DiscreteEnvironment<S, A, O>,
  sourceInitialState: S,
  targetEnvironment: DiscreteEnvironment<S, A, O>,
  targetInitialState: S,
  maxReachableStates: bigint = 4096n,
): IsomorphismDiscoveryProblem<S, A> {
  assertPositiveBigInt(maxReachableStates, 'maxReachableStates')

  const sourceEnum = enumerateReachableWorldGraph(
    sourceEnvironment,
    sourceInitialState,
    maxReachableStates,
  )
  if (sourceEnum.status === 'duplicate_actions') {
    return createUnsolvableMetaProblem<S, A>('not_isomorphic', sourceEnum.checkedStates, [], [])
  }
  if (sourceEnum.status === 'budget_exhausted') {
    return createUnsolvableMetaProblem<S, A>('budget_exhausted', sourceEnum.checkedStates, [], [])
  }

  const targetEnum = enumerateReachableWorldGraph(
    targetEnvironment,
    targetInitialState,
    maxReachableStates,
  )
  if (targetEnum.status === 'duplicate_actions') {
    return createUnsolvableMetaProblem(
      'not_isomorphic',
      BigInt(sourceEnum.graph.states.length) + targetEnum.checkedStates,
      sourceEnum.graph.states,
      [],
    )
  }
  if (targetEnum.status === 'budget_exhausted') {
    return createUnsolvableMetaProblem(
      'budget_exhausted',
      BigInt(sourceEnum.graph.states.length) + targetEnum.checkedStates,
      sourceEnum.graph.states,
      [],
    )
  }

  const sourceGraph = sourceEnum.graph
  const targetGraph = targetEnum.graph
  const checkedStates = BigInt(sourceGraph.states.length + targetGraph.states.length)
  const stateCount = sourceGraph.states.length
  const actionCount = sourceGraph.actions.length

  // Global invariant pre-checks (fail closed immediately on any mismatch)
  if (
    stateCount !== targetGraph.states.length ||
    actionCount !== targetGraph.actions.length ||
    sourceGraph.viable[0] !== targetGraph.viable[0] ||
    sourceGraph.goal[0] !== targetGraph.goal[0]
  ) {
    return createUnsolvableMetaProblem(
      'not_isomorphic',
      checkedStates,
      sourceGraph.states,
      targetGraph.states,
    )
  }

  if (!stringArraysEqual(computeGlobalEdgeMultiset(sourceGraph), computeGlobalEdgeMultiset(targetGraph))) {
    return createUnsolvableMetaProblem(
      'not_isomorphic',
      checkedStates,
      sourceGraph.states,
      targetGraph.states,
    )
  }

  const sourceFp = computeStructuralFingerprints(sourceGraph)
  const targetFp = computeStructuralFingerprints(targetGraph)

  if (sourceFp.stateFingerprints[0] !== targetFp.stateFingerprints[0]) {
    return createUnsolvableMetaProblem(
      'not_isomorphic',
      checkedStates,
      sourceGraph.states,
      targetGraph.states,
    )
  }

  const sortedSourceStateFp = [...sourceFp.stateFingerprints].sort(compareLexicographic)
  const sortedTargetStateFp = [...targetFp.stateFingerprints].sort(compareLexicographic)
  if (!stringArraysEqual(sortedSourceStateFp, sortedTargetStateFp)) {
    return createUnsolvableMetaProblem(
      'not_isomorphic',
      checkedStates,
      sourceGraph.states,
      targetGraph.states,
    )
  }

  const sortedSourceActionFp = [...sourceFp.actionFingerprints].sort(compareLexicographic)
  const sortedTargetActionFp = [...targetFp.actionFingerprints].sort(compareLexicographic)
  if (!stringArraysEqual(sortedSourceActionFp, sortedTargetActionFp)) {
    return createUnsolvableMetaProblem(
      'not_isomorphic',
      checkedStates,
      sourceGraph.states,
      targetGraph.states,
    )
  }

  // Partition target actions into fingerprint-compatible buckets sorted lexicographically by key
  const targetBucketByFingerprint = new Map<string, number[]>()
  for (let targetActionIndex = 0; targetActionIndex < actionCount; targetActionIndex += 1) {
    const fingerprint = targetFp.actionFingerprints[targetActionIndex]!
    const existing = targetBucketByFingerprint.get(fingerprint)
    if (existing !== undefined) {
      existing.push(targetActionIndex)
    } else {
      targetBucketByFingerprint.set(fingerprint, [targetActionIndex])
    }
  }
  for (const bucket of targetBucketByFingerprint.values()) {
    bucket.sort((leftIndex, rightIndex) =>
      compareLexicographic(targetGraph.actionKeys[leftIndex]!, targetGraph.actionKeys[rightIndex]!),
    )
  }

  // Canonical MRV ordering of source actions: smallest bucket first, breaking ties lexicographically
  const orderedSourceActions: number[] = []
  for (let sourceActionIndex = 0; sourceActionIndex < actionCount; sourceActionIndex += 1) {
    orderedSourceActions.push(sourceActionIndex)
  }
  orderedSourceActions.sort((leftIndex, rightIndex) => {
    const leftBucketSize =
      targetBucketByFingerprint.get(sourceFp.actionFingerprints[leftIndex]!)?.length ?? 0
    const rightBucketSize =
      targetBucketByFingerprint.get(sourceFp.actionFingerprints[rightIndex]!)?.length ?? 0
    if (leftBucketSize !== rightBucketSize) {
      return leftBucketSize - rightBucketSize
    }
    return compareLexicographic(
      sourceGraph.actionKeys[leftIndex]!,
      sourceGraph.actionKeys[rightIndex]!,
    )
  })

  const compatibleTargetIndicesByDepth: ReadonlyArray<readonly number[]> = orderedSourceActions.map(
    (sourceActionIndex) =>
      targetBucketByFingerprint.get(sourceFp.actionFingerprints[sourceActionIndex]!) ?? [],
  )

  const compatibleTargetSetByDepth: ReadonlyArray<ReadonlySet<number>> =
    compatibleTargetIndicesByDepth.map((indices) => new Set(indices))

  const canonicalSortedTargetActionKeys = [...targetGraph.actionKeys].sort(compareLexicographic)

  const initialAssignedActions: number[] = []
  for (let actionIndex = 0; actionIndex < actionCount; actionIndex += 1) {
    initialAssignedActions.push(-1)
  }
  const initialMappedStates: number[] = []
  for (let stateIndex = 0; stateIndex < stateCount; stateIndex += 1) {
    initialMappedStates.push(stateIndex === 0 ? 0 : -1)
  }

  const initialPartialState: PartialIsoState = {
    depth: 0n,
    assignedTargetBySourceAction: initialAssignedActions,
    mappedTargetBySourceState: initialMappedStates,
    mappedStateCount: 1n,
  }

  const checkEdgeAndPropagate = (
    sourceStateIndex: number,
    targetStateIndex: number,
    sourceActionIndex: number,
    targetActionIndex: number,
    nextMappedStates: number[],
    usedTargetStates: boolean[],
    queue: number[],
  ): boolean => {
    const sourceEdge = sourceGraph.transitions[sourceStateIndex]![sourceActionIndex]!
    const targetEdge = targetGraph.transitions[targetStateIndex]![targetActionIndex]!
    if (
      sourceEdge.safe !== targetEdge.safe ||
      sourceEdge.defined !== targetEdge.defined ||
      sourceEdge.cost !== targetEdge.cost
    ) {
      return false
    }
    if (!sourceEdge.defined) {
      return true
    }

    const nextSourceState = sourceEdge.nextIndex
    const nextTargetState = targetEdge.nextIndex
    const existingTarget = nextMappedStates[nextSourceState]!
    if (existingTarget !== -1) {
      return existingTarget === nextTargetState
    }
    if (usedTargetStates[nextTargetState]!) {
      return false
    }
    if (
      sourceGraph.viable[nextSourceState] !== targetGraph.viable[nextTargetState] ||
      sourceGraph.goal[nextSourceState] !== targetGraph.goal[nextTargetState] ||
      sourceFp.stateFingerprints[nextSourceState] !== targetFp.stateFingerprints[nextTargetState]
    ) {
      return false
    }

    nextMappedStates[nextSourceState] = nextTargetState
    usedTargetStates[nextTargetState] = true
    queue.push(nextSourceState)
    return true
  }

  const stepPartialIso = (
    state: PartialIsoState,
    targetActionKey: string,
  ): PartialIsoState | undefined => {
    const depthNumber = Number(state.depth)
    if (depthNumber >= actionCount) {
      return undefined
    }

    const targetActionIndex = targetGraph.actionKeyToIndex.get(targetActionKey)
    if (targetActionIndex === undefined) {
      return undefined
    }
    if (!compatibleTargetSetByDepth[depthNumber]!.has(targetActionIndex)) {
      return undefined
    }
    for (let index = 0; index < actionCount; index += 1) {
      if (state.assignedTargetBySourceAction[index] === targetActionIndex) {
        return undefined
      }
    }

    const sourceActionIndex = orderedSourceActions[depthNumber]!
    const nextAssignedActions = [...state.assignedTargetBySourceAction]
    nextAssignedActions[sourceActionIndex] = targetActionIndex

    const nextMappedStates = [...state.mappedTargetBySourceState]
    const usedTargetStates: boolean[] = []
    for (let index = 0; index < stateCount; index += 1) {
      usedTargetStates.push(false)
    }
    for (let sourceIndex = 0; sourceIndex < stateCount; sourceIndex += 1) {
      const mapped = nextMappedStates[sourceIndex]!
      if (mapped !== -1) {
        usedTargetStates[mapped] = true
      }
    }

    const propagationQueue: number[] = []
    // First check the newly assigned action on every already-mapped state
    for (let sourceIndex = 0; sourceIndex < stateCount; sourceIndex += 1) {
      const targetIndex = nextMappedStates[sourceIndex]!
      if (targetIndex === -1) {
        continue
      }
      if (
        !checkEdgeAndPropagate(
          sourceIndex,
          targetIndex,
          sourceActionIndex,
          targetActionIndex,
          nextMappedStates,
          usedTargetStates,
          propagationQueue,
        )
      ) {
        return undefined
      }
    }

    // Propagate every newly discovered state correspondence across all currently assigned actions
    let newlyMappedCount = BigInt(propagationQueue.length)
    for (let head = 0; head < propagationQueue.length; head += 1) {
      const sourceIndex = propagationQueue[head]!
      const targetIndex = nextMappedStates[sourceIndex]!
      for (let actIdx = 0; actIdx < actionCount; actIdx += 1) {
        const mappedActIdx = nextAssignedActions[actIdx]!
        if (mappedActIdx === -1) {
          continue
        }
        const beforeQueueLength = propagationQueue.length
        if (
          !checkEdgeAndPropagate(
            sourceIndex,
            targetIndex,
            actIdx,
            mappedActIdx,
            nextMappedStates,
            usedTargetStates,
            propagationQueue,
          )
        ) {
          return undefined
        }
        if (propagationQueue.length > beforeQueueLength) {
          newlyMappedCount += BigInt(propagationQueue.length - beforeQueueLength)
        }
      }
    }

    return {
      depth: state.depth + 1n,
      assignedTargetBySourceAction: nextAssignedActions,
      mappedTargetBySourceState: nextMappedStates,
      mappedStateCount: state.mappedStateCount + newlyMappedCount,
    }
  }

  const isCompleteVerifiedState = (state: PartialIsoState): boolean => {
    if (Number(state.depth) !== actionCount || Number(state.mappedStateCount) !== stateCount) {
      return false
    }
    const isomorphism = buildFailClosedWorldIsomorphism(
      sourceEnvironment,
      targetEnvironment,
      sourceGraph,
      targetGraph,
      state.assignedTargetBySourceAction,
      state.mappedTargetBySourceState,
    )
    return verifyWorldIsomorphismExhaustive(
      isomorphism,
      sourceEnvironment,
      sourceInitialState,
      targetEnvironment,
      targetInitialState,
      sourceGraph.states,
    )
  }

  const availableActions = (state: PartialIsoState): readonly string[] => {
    const depthNumber = Number(state.depth)
    if (depthNumber >= actionCount) {
      return []
    }
    const used = new Set<number>()
    for (let index = 0; index < actionCount; index += 1) {
      const assigned = state.assignedTargetBySourceAction[index]!
      if (assigned !== -1) {
        used.add(assigned)
      }
    }
    const candidates: string[] = []
    const bucket = compatibleTargetIndicesByDepth[depthNumber]!
    for (let index = 0; index < bucket.length; index += 1) {
      const targetActionIndex = bucket[index]!
      if (!used.has(targetActionIndex)) {
        candidates.push(targetGraph.actionKeys[targetActionIndex]!)
      }
    }
    return candidates
  }

  const encodeState = (state: PartialIsoState): string =>
    `d=${state.depth.toString()}|a=${state.assignedTargetBySourceAction.join(',')}|s=${state.mappedTargetBySourceState.join(',')}`

  const extractIsomorphism = (goalState: PartialIsoState): WorldIsomorphism<S, A> => {
    if (!isCompleteVerifiedState(goalState)) {
      throw new RangeError('Cannot extract WorldIsomorphism from an unverified PartialIsoState')
    }
    return buildFailClosedWorldIsomorphism(
      sourceEnvironment,
      targetEnvironment,
      sourceGraph,
      targetGraph,
      goalState.assignedTargetBySourceAction,
      goalState.mappedTargetBySourceState,
    )
  }

  const extractActionBijection = (goalState: PartialIsoState): Readonly<Record<string, string>> => {
    if (!isCompleteVerifiedState(goalState)) {
      throw new RangeError('Cannot extract actionBijection from an unverified PartialIsoState')
    }
    const sortedSourceActionIndices = Array.from({ length: actionCount }, (_, index) => index).sort(
      (leftIndex, rightIndex) =>
        compareLexicographic(sourceGraph.actionKeys[leftIndex]!, sourceGraph.actionKeys[rightIndex]!),
    )
    const mapping: Record<string, string> = {}
    for (let index = 0; index < sortedSourceActionIndices.length; index += 1) {
      const sourceIndex = sortedSourceActionIndices[index]!
      const targetIndex = goalState.assignedTargetBySourceAction[sourceIndex]!
      mapping[sourceGraph.actionKeys[sourceIndex]!] = targetGraph.actionKeys[targetIndex]!
    }
    return mapping
  }

  return {
    problem: {
      graph: {
        next: stepPartialIso,
        cost: () => 1n,
      },
      current: initialPartialState,
      desired: isCompleteVerifiedState,
    },
    actions: canonicalSortedTargetActionKeys,
    availableActions,
    encodeState,
    extractIsomorphism,
    extractActionBijection,
    preCheckStatus: 'ready',
    checkedStates,
    sourceReachableStates: sourceGraph.states,
    targetReachableStates: targetGraph.states,
  }
}

/** Alias matching Link Theory's universal problem-space naming convention. */
export const partialIsoProblem = buildIsomorphismDiscoveryProblem

/* ============================================================================
 * 5. Bounded Autonomous Isomorphism Discovery & Concept-World Transfer Helpers
 * ========================================================================== */

/**
 * Autonomously discover a verified structural isomorphism between `sourceEnvironment`
 * (from `sourceInitialState`) and `targetEnvironment` (from `targetInitialState`) with
 * ZERO renaming hints, bounded strictly by `maxBacktrackNodes`.
 *
 * Internally builds the scale-invariant meta-level `DetProblem` (`buildIsomorphismDiscoveryProblem`)
 * and runs deterministic lexicographic backtracking over it, failing closed with
 * `'not_isomorphic'` or `'budget_exhausted'` whenever no complete verified bijection is found.
 */
export function discoverWorldIsomorphism<S, A, O>(
  sourceEnvironment: DiscreteEnvironment<S, A, O>,
  sourceInitialState: S,
  targetEnvironment: DiscreteEnvironment<S, A, O>,
  targetInitialState: S,
  maxBacktrackNodes: bigint = 4096n,
  maxReachableStates: bigint = 4096n,
): IsomorphismDiscoveryResult<S, A> {
  assertPositiveBigInt(maxBacktrackNodes, 'maxBacktrackNodes')
  assertPositiveBigInt(maxReachableStates, 'maxReachableStates')

  const meta = buildIsomorphismDiscoveryProblem(
    sourceEnvironment,
    sourceInitialState,
    targetEnvironment,
    targetInitialState,
    maxReachableStates,
  )

  if (meta.preCheckStatus !== 'ready') {
    return {
      status: meta.preCheckStatus,
      checkedStates: meta.checkedStates,
      backtrackNodes: 0n,
    }
  }

  let backtrackNodes = 0n
  let budgetExhausted = false
  let foundGoalState: PartialIsoState | undefined

  const search = (state: PartialIsoState): void => {
    if (foundGoalState !== undefined || budgetExhausted) {
      return
    }
    if (meta.problem.desired(state)) {
      foundGoalState = state
      return
    }
    const candidates = meta.availableActions(state)
    for (let index = 0; index < candidates.length; index += 1) {
      if (foundGoalState !== undefined || budgetExhausted) {
        return
      }
      if (backtrackNodes >= maxBacktrackNodes) {
        budgetExhausted = true
        return
      }
      backtrackNodes += 1n
      const nextState = meta.problem.graph.next(state, candidates[index]!)
      if (nextState !== undefined) {
        search(nextState)
      }
    }
  }

  search(meta.problem.current)

  if (foundGoalState !== undefined) {
    return {
      status: 'found',
      isomorphism: meta.extractIsomorphism(foundGoalState),
      checkedStates: meta.checkedStates,
      backtrackNodes,
      actionBijection: meta.extractActionBijection(foundGoalState),
    }
  }

  return {
    status: budgetExhausted ? 'budget_exhausted' : 'not_isomorphic',
    checkedStates: meta.checkedStates,
    backtrackNodes,
  }
}

/**
 * Concept-world specialization of `discoverWorldIsomorphism` that additionally runs
 * `verifyConceptWorldIsomorphism` from `./parametric-concept-worlds` across all reachable
 * source states as a second independent fail-closed verification gate.
 */
export function discoverConceptWorldIsomorphism(
  sourceEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  sourceInitialState: ConceptSlots,
  targetEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  targetInitialState: ConceptSlots,
  maxBacktrackNodes: bigint = 4096n,
  maxReachableStates: bigint = 4096n,
): ConceptIsomorphismDiscoveryResult {
  assertPositiveBigInt(maxBacktrackNodes, 'maxBacktrackNodes')
  assertPositiveBigInt(maxReachableStates, 'maxReachableStates')

  const meta = buildIsomorphismDiscoveryProblem(
    sourceEnvironment,
    sourceInitialState,
    targetEnvironment,
    targetInitialState,
    maxReachableStates,
  )
  const discovered = discoverWorldIsomorphism(
    sourceEnvironment,
    sourceInitialState,
    targetEnvironment,
    targetInitialState,
    maxBacktrackNodes,
    maxReachableStates,
  )

  if (discovered.status !== 'found' || discovered.isomorphism === undefined) {
    return {
      status: discovered.status,
      checkedStates: discovered.checkedStates,
      backtrackNodes: discovered.backtrackNodes,
    }
  }

  const verificationReport = verifyConceptWorldIsomorphism(
    discovered.isomorphism,
    sourceEnvironment,
    targetEnvironment,
    meta.sourceReachableStates,
  )
  if (!verificationReport.valid) {
    return {
      status: 'not_isomorphic',
      checkedStates: discovered.checkedStates,
      backtrackNodes: discovered.backtrackNodes,
      verificationReport,
    }
  }

  return {
    status: 'found',
    isomorphism: discovered.isomorphism,
    checkedStates: discovered.checkedStates,
    backtrackNodes: discovered.backtrackNodes,
    actionBijection: discovered.actionBijection,
    verificationReport,
  }
}

/**
 * End-to-end zero-hint discovery and schema transfer for concept worlds: discovers the
 * hidden isomorphism, verifies it via `verifyConceptWorldIsomorphism`, and translates
 * `sourceSkillActions` via `transferSkillActions`.
 */
export function discoverAndTransferConceptSkill(
  sourceEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  sourceInitialState: ConceptSlots,
  targetEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  targetInitialState: ConceptSlots,
  sourceSkillActions: readonly string[],
  maxBacktrackNodes: bigint = 4096n,
): DiscoveredSkillTransferResult {
  const discovery = discoverConceptWorldIsomorphism(
    sourceEnvironment,
    sourceInitialState,
    targetEnvironment,
    targetInitialState,
    maxBacktrackNodes,
  )
  if (discovery.status !== 'found' || discovery.isomorphism === undefined) {
    return { discovery }
  }
  return {
    discovery,
    transferredActions: transferSkillActions(discovery.isomorphism, sourceSkillActions),
  }
}
