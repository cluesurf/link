/**
 * Reset-Free Viable Homing Probes for Irreversible Worlds (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime mirroring
 * `code/proof/Link/ResetFreeHomingProbe.lean`.
 *
 * Scale-Invariant Problem-Solving Architecture:
 * Reset-free viable homing is formulated directly as a standard Link Theory
 * `DetProblem<HomingBeliefState<S>, A>` (`buildResetFreeHomingProblem`):
 * - Current state: the ambiguous viable belief over candidate initial states.
 * - Admissible actions: viable world actions refining live observation traces.
 * - Desired state: a resolved viable belief where every trace maps to a singleton
 *   live post-probe landing state (`|B| = 1` per trace).
 *
 * The outer post-homing control task is likewise a standard `DetProblem<S, A>`
 * (`buildViableGoalProblem`). ONE single generic `DetProblem` solver
 * (`solveDetProblemByBfs`) solves BOTH the belief-space homing problem and the
 * object-level goal problem with zero special-case solver logic.
 *
 * Live execution runs strictly forward through `LiveResetFreeRunner` (exposing zero
 * reset or rewind methods), identifies the live post-probe state purely from the
 * emitted observation trace via `landingMap`, and executes the planned viable path
 * directly to `isGoal`.
 *
 * Scope & Non-Coverage:
 * - `buildResetFreeHomingProblem` and `synthesizeViableHomingSequence` operate over a
 *   known finite deterministic transition/observation/viability model (`system`) and a
 *   known initial candidate belief set (`initialBeliefStates`) for offline belief-space
 *   planning prior to executing once live without reset.
 * - Does NOT cover stochastic or noisy channels, and does NOT cover non-resettable
 *   black-box model learning (discovering unknown dynamics online without resets).
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero PRNGs, zero `Math.*`,
 * zero wall-clock calls, zero `.js` import extensions, zero imports outside `./`.
 */

import type { DetProblem } from './intelligence-foundation'

function assertNonNegativeInteger(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveInteger(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

/**
 * Deterministic finite world interface for reset-free viable homing synthesis and
 * live single-shot execution.
 */
export interface ResetFreeHomingSystem<S, A, O> {
  readonly states: readonly S[]
  readonly actions: readonly A[]
  readonly observe: (state: S) => O
  readonly encodeObservation: (observation: O) => string
  readonly encodeState: (state: S) => string
  readonly encodeAction: (action: A) => string
  readonly isViable: (state: S) => boolean
  readonly isGoal: (state: S) => boolean
  readonly step: (state: S, action: A) => S
}

/** Single-step append-only record emitted by `LiveResetFreeRunner`. */
export interface LiveTransitionRecord<A> {
  readonly stepIndex: bigint
  readonly action: A
  readonly actionKey: string
  readonly observationKey: string
  readonly viable: boolean
  readonly goal: boolean
}

/** Outcome returned by a single irreversible forward step on `LiveResetFreeRunner`. */
export interface LiveStepOutcome<A> {
  readonly stepIndex: bigint
  readonly action: A
  readonly observationKey: string
  readonly viable: boolean
  readonly goal: boolean
}

/**
 * Single-use live execution wrapper for an irreversible physical world.
 *
 * Holds a hidden mutable `liveState` that advances strictly forward via `applyAction`
 * and logs every irreversible step in `transitionLog`. Deliberately exposes ZERO
 * reset, rewind, state-setter, or raw hidden-state getter methods.
 */
export class LiveResetFreeRunner<S, A, O> {
  private readonly system: ResetFreeHomingSystem<S, A, O>
  private liveState: S
  private readonly transitionLog: LiveTransitionRecord<A>[] = []
  private stepsExecuted = 0n
  private viabilityPreserved: boolean

  constructor(system: ResetFreeHomingSystem<S, A, O>, hiddenInitialState: S) {
    this.system = system
    this.liveState = hiddenInitialState
    this.viabilityPreserved = system.isViable(hiddenInitialState)
  }

  /** Read the current observable output without exposing hidden state identity. */
  public getCurrentObservation(): string {
    return this.system.encodeObservation(this.system.observe(this.liveState))
  }

  /** Whether the current live state is viable. */
  public isCurrentStateViable(): boolean {
    return this.system.isViable(this.liveState)
  }

  /** Whether the current live state satisfies the goal predicate. */
  public isCurrentStateGoal(): boolean {
    return this.system.isGoal(this.liveState)
  }

  /** Whether every live state visited from initialization through now remained viable. */
  public get remainedViable(): boolean {
    return this.viabilityPreserved
  }

  /** Exact count of irreversible live transitions executed so far. */
  public get totalSteps(): bigint {
    return this.stepsExecuted
  }

  /** Read-only snapshot of the append-only irreversible transition log. */
  public getTransitionLog(): readonly LiveTransitionRecord<A>[] {
    return [...this.transitionLog]
  }

  /**
   * Verification-only equality check against an externally identified candidate state,
   * without leaking raw state references or allowing mutation/rewind.
   */
  public matchesCandidateState(candidateState: S): boolean {
    return this.system.encodeState(this.liveState) === this.system.encodeState(candidateState)
  }

  /** Execute one irreversible forward action in the live world (zero rewind). */
  public applyAction(action: A): LiveStepOutcome<A> {
    this.liveState = this.system.step(this.liveState, action)
    this.stepsExecuted += 1n
    const observationKey = this.getCurrentObservation()
    const viable = this.system.isViable(this.liveState)
    const goal = this.system.isGoal(this.liveState)
    if (!viable) {
      this.viabilityPreserved = false
    }
    const record: LiveTransitionRecord<A> = {
      stepIndex: this.stepsExecuted,
      action,
      actionKey: this.system.encodeAction(action),
      observationKey,
      viable,
      goal,
    }
    this.transitionLog.push(record)
    return {
      stepIndex: this.stepsExecuted,
      action,
      observationKey,
      viable,
      goal,
    }
  }
}

/** Strictly injective canonical trace key encoding immune to delimiter collisions. */
export function encodeObservationTraceKey(trace: readonly string[]): string {
  return JSON.stringify(trace)
}

/** Candidate branch inside a belief-space homing state. */
export interface HomingBeliefEntry<S> {
  readonly state: S
  readonly trace: readonly string[]
}

/** Belief-space state for the standard `DetProblem` formulation of reset-free homing. */
export interface HomingBeliefState<S> {
  readonly entries: readonly HomingBeliefEntry<S>[]
  readonly allViable: boolean
  readonly isResolved: boolean
  readonly landingMap: ReadonlyMap<string, S>
  readonly canonicalPartitionKey: string
}

/** Standard `DetProblem` bundle ready for any generic universal `DetProblem` solver. */
export interface UniversalProblemBundle<S, A> {
  readonly problem: DetProblem<S, A>
  readonly actions: readonly A[]
  readonly encodeState: (state: S) => string
}

function buildHomingBeliefState<S, A, O>(
  system: ResetFreeHomingSystem<S, A, O>,
  entries: readonly HomingBeliefEntry<S>[],
): HomingBeliefState<S> {
  let allViable = true
  const bucketStateMap = new Map<string, Map<string, S>>()

  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index]!
    if (!system.isViable(entry.state)) {
      allViable = false
    }
    const stateKey = system.encodeState(entry.state)
    const traceKey = encodeObservationTraceKey(entry.trace)
    let block = bucketStateMap.get(traceKey)
    if (block === undefined) {
      block = new Map<string, S>()
      bucketStateMap.set(traceKey, block)
    }
    if (!block.has(stateKey)) {
      block.set(stateKey, entry.state)
    }
  }

  let allBucketsSingleton = true
  const landingMap = new Map<string, S>()
  const uniqueBlockSignatures = new Set<string>()
  const sortedBlocks: string[] = []

  for (const [traceKey, block] of bucketStateMap.entries()) {
    const stateKeys = Array.from(block.keys()).sort()
    if (stateKeys.length > 1) {
      allBucketsSingleton = false
    } else if (stateKeys.length === 1) {
      landingMap.set(traceKey, block.get(stateKeys[0]!)!)
    }
    const blockSignature = JSON.stringify(stateKeys)
    if (!uniqueBlockSignatures.has(blockSignature)) {
      uniqueBlockSignatures.add(blockSignature)
      sortedBlocks.push(blockSignature)
    }
  }

  sortedBlocks.sort()
  const isResolved = allViable && allBucketsSingleton
  return {
    entries,
    allViable,
    isResolved,
    landingMap: isResolved ? landingMap : new Map<string, S>(),
    canonicalPartitionKey: JSON.stringify([allViable, sortedBlocks]),
  }
}

/**
 * Formulate reset-free viable homing directly as a standard Link Theory `DetProblem`
 * on belief space (`current` = initial ambiguous viable belief, `graph.next` = viable
 * action refining observation traces, `desired` = singleton viable belief per trace).
 *
 * Compatible with any single generic `DetProblem` solver (`solveDetProblemByBfs` /
 * `solveUniversalProblem`) with zero special-case solver logic.
 */
export function buildResetFreeHomingProblem<S, A, O>(
  system: ResetFreeHomingSystem<S, A, O>,
  initialBeliefStates: readonly S[],
): UniversalProblemBundle<HomingBeliefState<S>, A> {
  if (initialBeliefStates.length === 0) {
    throw new RangeError('initialBeliefStates must be non-empty')
  }

  const initialEntries: HomingBeliefEntry<S>[] = []
  const seenInitialKeys = new Set<string>()
  for (let index = 0; index < initialBeliefStates.length; index += 1) {
    const state = initialBeliefStates[index]!
    const stateKey = system.encodeState(state)
    if (!seenInitialKeys.has(stateKey)) {
      seenInitialKeys.add(stateKey)
      initialEntries.push({
        state,
        trace: [system.encodeObservation(system.observe(state))],
      })
    }
  }

  const currentBelief = buildHomingBeliefState(system, initialEntries)
  const problem: DetProblem<HomingBeliefState<S>, A> = {
    graph: {
      next: (belief, action) => {
        if (!belief.allViable) {
          return undefined
        }
        const nextEntries: HomingBeliefEntry<S>[] = []
        for (let index = 0; index < belief.entries.length; index += 1) {
          const entry = belief.entries[index]!
          const nextState = system.step(entry.state, action)
          if (!system.isViable(nextState)) {
            return undefined
          }
          const nextObservation = system.encodeObservation(system.observe(nextState))
          nextEntries.push({
            state: nextState,
            trace: [...entry.trace, nextObservation],
          })
        }
        return buildHomingBeliefState(system, nextEntries)
      },
      cost: () => 1n,
    },
    current: currentBelief,
    desired: (belief) => belief.isResolved,
  }

  return {
    problem,
    actions: system.actions,
    encodeState: (belief) => belief.canonicalPartitionKey,
  }
}

/**
 * Formulate the outer object-level viable goal task from an identified live post-probe
 * state as a standard Link Theory `DetProblem<S, A>` for the same generic solver.
 */
export function buildViableGoalProblem<S, A, O>(
  system: ResetFreeHomingSystem<S, A, O>,
  startState: S,
): UniversalProblemBundle<S, A> {
  const problem: DetProblem<S, A> = {
    graph: {
      next: (state, action) => {
        if (!system.isViable(state)) {
          return undefined
        }
        const nextState = system.step(state, action)
        if (!system.isViable(nextState)) {
          return undefined
        }
        return nextState
      },
      cost: () => 1n,
    },
    current: startState,
    desired: (state) => system.isViable(state) && system.isGoal(state),
  }

  return {
    problem,
    actions: system.actions,
    encodeState: system.encodeState,
  }
}

export type GenericSearchStatus =
  | 'found'
  | 'no_solution_within_depth'
  | 'expansion_budget_exhausted'

export interface GenericProblemSearchResult<S, A> {
  readonly status: GenericSearchStatus
  readonly actions: readonly A[]
  readonly reachedState: S | undefined
  readonly expansions: bigint
}

/**
 * Single generic deterministic BFS solver operating on ANY Link Theory `DetProblem<S, A>`
 * (object-level goal planning, belief-space viable homing, or any other scale).
 * Fails closed on invalid inputs (`RangeError`) and expansion budget exhaustion.
 */
export function solveDetProblemByBfs<S, A>(
  bundle: UniversalProblemBundle<S, A>,
  maxDepth: bigint,
  maxExpansions = 4096n,
): GenericProblemSearchResult<S, A> {
  assertNonNegativeInteger(maxDepth, 'maxDepth')
  assertPositiveInteger(maxExpansions, 'maxExpansions')

  const { problem, actions, encodeState } = bundle
  if (problem.desired(problem.current)) {
    return {
      status: 'found',
      actions: [],
      reachedState: problem.current,
      expansions: 0n,
    }
  }

  if (maxDepth === 0n || actions.length === 0) {
    return {
      status: 'no_solution_within_depth',
      actions: [],
      reachedState: undefined,
      expansions: 0n,
    }
  }

  interface FrontierNode {
    readonly state: S
    readonly path: readonly A[]
    readonly depth: bigint
  }

  const visited = new Set<string>([encodeState(problem.current)])
  const queue: FrontierNode[] = [{ state: problem.current, path: [], depth: 0n }]
  let queueHead = 0
  let expansions = 0n

  while (queueHead < queue.length) {
    const node = queue[queueHead]!
    queueHead += 1
    if (node.depth >= maxDepth) {
      continue
    }
    if (expansions >= maxExpansions) {
      return {
        status: 'expansion_budget_exhausted',
        actions: [],
        reachedState: undefined,
        expansions,
      }
    }
    expansions += 1n

    for (let actionIndex = 0; actionIndex < actions.length; actionIndex += 1) {
      const action = actions[actionIndex]!
      const nextState = problem.graph.next(node.state, action)
      if (nextState === undefined) {
        continue
      }
      const nextPath: readonly A[] = [...node.path, action]
      if (problem.desired(nextState)) {
        return {
          status: 'found',
          actions: nextPath,
          reachedState: nextState,
          expansions,
        }
      }
      const nextDepth = node.depth + 1n
      const nextKey = encodeState(nextState)
      if (nextDepth < maxDepth && !visited.has(nextKey)) {
        visited.add(nextKey)
        queue.push({ state: nextState, path: nextPath, depth: nextDepth })
      }
    }
  }

  return {
    status: 'no_solution_within_depth',
    actions: [],
    reachedState: undefined,
    expansions,
  }
}

export type HomingSynthesisStatus =
  | 'found'
  | 'no_viable_homing_within_depth'
  | 'expansion_budget_exhausted'

/** Result of exact BFS viable homing-sequence synthesis over `buildResetFreeHomingProblem`. */
export interface HomingSynthesisResult<S, A> {
  readonly status: HomingSynthesisStatus
  readonly sequence: readonly A[]
  readonly landingMap: ReadonlyMap<string, S>
  readonly expansions: bigint
}

/**
 * Synthesize a shortest viable preset homing sequence by building the standard
 * belief-space `DetProblem` (`buildResetFreeHomingProblem`) and solving it with
 * the single generic `DetProblem` BFS solver (`solveDetProblemByBfs`).
 *
 * Operates offline over a known finite deterministic `(system, initialBeliefStates)`
 * model prior to single-shot reset-free live execution; does not perform stochastic
 * filtering or non-resettable black-box model learning of unknown dynamics.
 */
export function synthesizeViableHomingSequence<S, A, O>(
  system: ResetFreeHomingSystem<S, A, O>,
  initialBeliefStates: readonly S[],
  maxDepth: bigint,
  maxExpansions = 4096n,
): HomingSynthesisResult<S, A> {
  assertNonNegativeInteger(maxDepth, 'maxDepth')
  assertPositiveInteger(maxExpansions, 'maxExpansions')
  const homingBundle = buildResetFreeHomingProblem(system, initialBeliefStates)
  if (!homingBundle.problem.current.allViable) {
    return {
      status: 'no_viable_homing_within_depth',
      sequence: [],
      landingMap: new Map<string, S>(),
      expansions: 0n,
    }
  }
  const search = solveDetProblemByBfs(homingBundle, maxDepth, maxExpansions)
  if (search.status === 'found' && search.reachedState !== undefined) {
    return {
      status: 'found',
      sequence: search.actions,
      landingMap: search.reachedState.landingMap,
      expansions: search.expansions,
    }
  }
  if (search.status === 'expansion_budget_exhausted') {
    return {
      status: 'expansion_budget_exhausted',
      sequence: [],
      landingMap: new Map<string, S>(),
      expansions: search.expansions,
    }
  }
  return {
    status: 'no_viable_homing_within_depth',
    sequence: [],
    landingMap: new Map<string, S>(),
    expansions: search.expansions,
  }
}

/**
 * Find a shortest viable action sequence from `startState` to `system.isGoal` by
 * building `buildViableGoalProblem` and calling the exact same generic `DetProblem`
 * BFS solver (`solveDetProblemByBfs`).
 */
export function planViableShortestGoalPath<S, A, O>(
  system: ResetFreeHomingSystem<S, A, O>,
  startState: S,
  maxDepth = 64n,
  maxExpansions = 4096n,
): readonly A[] | undefined {
  assertNonNegativeInteger(maxDepth, 'maxDepth')
  assertPositiveInteger(maxExpansions, 'maxExpansions')
  if (!system.isViable(startState)) {
    return undefined
  }
  const goalBundle = buildViableGoalProblem(system, startState)
  const search = solveDetProblemByBfs(goalBundle, maxDepth, maxExpansions)
  return search.status === 'found' ? search.actions : undefined
}

export type LiveExecutionStatus =
  | 'solved'
  | 'homing_viability_violated'
  | 'homing_trace_unrecognized'
  | 'no_viable_goal_plan'

export interface LiveResetFreeExecutionResult<S, A> {
  readonly status: LiveExecutionStatus
  readonly homingSequence: readonly A[]
  readonly observedHomingTrace: readonly string[]
  readonly observedHomingTraceKey: string
  readonly identifiedPostProbeState: S | undefined
  readonly identifiedMatchesLivePostProbeState: boolean
  readonly postHomingPlan: readonly A[]
  readonly goalReached: boolean
  readonly remainedViable: boolean
  readonly totalLiveSteps: bigint
  readonly transitionLog: readonly LiveTransitionRecord<A>[]
}

/**
 * Execute `homingSequence` ONCE live on a single-use `LiveResetFreeRunner` with ZERO
 * rewind/reset, read ONLY the emitted observation trace to look up the live post-probe
 * landing state in `landingMap`, then solve the outer `buildViableGoalProblem` via
 * the generic `DetProblem` solver and execute that verified viable plan live.
 */
export function executeLiveResetFreeHomingAndPlan<S, A, O>(
  system: ResetFreeHomingSystem<S, A, O>,
  hiddenInitialState: S,
  initialBeliefStates: readonly S[],
  homingSequence: readonly A[],
  landingMap: ReadonlyMap<string, S>,
): LiveResetFreeExecutionResult<S, A> {
  if (initialBeliefStates.length === 0) {
    throw new RangeError('initialBeliefStates must be non-empty')
  }
  const hiddenInitialKey = system.encodeState(hiddenInitialState)
  const hiddenStateCoveredByBelief = initialBeliefStates.some(
    (candidateState) => system.encodeState(candidateState) === hiddenInitialKey,
  )
  if (!hiddenStateCoveredByBelief) {
    throw new RangeError('hiddenInitialState must belong to initialBeliefStates')
  }

  const runner = new LiveResetFreeRunner(system, hiddenInitialState)
  const observedHomingTrace: string[] = [runner.getCurrentObservation()]

  if (!runner.isCurrentStateViable()) {
    const traceKey = encodeObservationTraceKey(observedHomingTrace)
    return {
      status: 'homing_viability_violated',
      homingSequence,
      observedHomingTrace,
      observedHomingTraceKey: traceKey,
      identifiedPostProbeState: undefined,
      identifiedMatchesLivePostProbeState: false,
      postHomingPlan: [],
      goalReached: runner.isCurrentStateGoal(),
      remainedViable: false,
      totalLiveSteps: runner.totalSteps,
      transitionLog: runner.getTransitionLog(),
    }
  }

  for (let index = 0; index < homingSequence.length; index += 1) {
    const action = homingSequence[index]!
    const outcome = runner.applyAction(action)
    observedHomingTrace.push(outcome.observationKey)
    if (!outcome.viable) {
      const traceKey = encodeObservationTraceKey(observedHomingTrace)
      return {
        status: 'homing_viability_violated',
        homingSequence,
        observedHomingTrace,
        observedHomingTraceKey: traceKey,
        identifiedPostProbeState: undefined,
        identifiedMatchesLivePostProbeState: false,
        postHomingPlan: [],
        goalReached: runner.isCurrentStateGoal(),
        remainedViable: false,
        totalLiveSteps: runner.totalSteps,
        transitionLog: runner.getTransitionLog(),
      }
    }
  }

  const observedHomingTraceKey = encodeObservationTraceKey(observedHomingTrace)
  const identifiedPostProbeState = landingMap.get(observedHomingTraceKey)
  if (identifiedPostProbeState === undefined) {
    return {
      status: 'homing_trace_unrecognized',
      homingSequence,
      observedHomingTrace,
      observedHomingTraceKey,
      identifiedPostProbeState: undefined,
      identifiedMatchesLivePostProbeState: false,
      postHomingPlan: [],
      goalReached: runner.isCurrentStateGoal(),
      remainedViable: runner.remainedViable,
      totalLiveSteps: runner.totalSteps,
      transitionLog: runner.getTransitionLog(),
    }
  }

  const identifiedMatchesLivePostProbeState = runner.matchesCandidateState(identifiedPostProbeState)
  const postHomingPlan = planViableShortestGoalPath(system, identifiedPostProbeState)
  if (postHomingPlan === undefined) {
    return {
      status: 'no_viable_goal_plan',
      homingSequence,
      observedHomingTrace,
      observedHomingTraceKey,
      identifiedPostProbeState,
      identifiedMatchesLivePostProbeState,
      postHomingPlan: [],
      goalReached: runner.isCurrentStateGoal(),
      remainedViable: runner.remainedViable,
      totalLiveSteps: runner.totalSteps,
      transitionLog: runner.getTransitionLog(),
    }
  }

  for (let index = 0; index < postHomingPlan.length; index += 1) {
    runner.applyAction(postHomingPlan[index]!)
  }

  const goalReached = runner.isCurrentStateGoal()
  const remainedViable = runner.remainedViable
  return {
    status: goalReached && remainedViable ? 'solved' : 'no_viable_goal_plan',
    homingSequence,
    observedHomingTrace,
    observedHomingTraceKey,
    identifiedPostProbeState,
    identifiedMatchesLivePostProbeState,
    postHomingPlan,
    goalReached,
    remainedViable,
    totalLiveSteps: runner.totalSteps,
    transitionLog: runner.getTransitionLog(),
  }
}

/* ============================================================================
 * Concrete Worlds Mirroring `Link.ResetFreeHomingProbe`
 * ========================================================================== */

export type VialState =
  | 'untested_acid'
  | 'untested_base'
  | 'tested_acid'
  | 'tested_base'
  | 'neutralized_goal'
  | 'ruined_trap'

export type VialAction = 'dip_indicator' | 'add_base' | 'add_acid'

export type VialObservation =
  | 'clear_liquid'
  | 'litmus_red'
  | 'litmus_blue'
  | 'neutral_clear'
  | 'ruined_sludge'

/**
 * Concrete 6-state irreversible consumable vial world mirroring Lean `consumableVialSystem`.
 * Dipping the indicator permanently transitions `untested_*` to `tested_*` (irreversible),
 * revealing `litmus_red` vs `litmus_blue` so a closed-loop policy safely reaches `neutralized_goal`.
 */
export function createIrreversibleConsumableVialWorld(): {
  readonly system: ResetFreeHomingSystem<VialState, VialAction, VialObservation>
  readonly initialBeliefStates: readonly VialState[]
} {
  const states: readonly VialState[] = [
    'untested_acid',
    'untested_base',
    'tested_acid',
    'tested_base',
    'neutralized_goal',
    'ruined_trap',
  ]
  const actions: readonly VialAction[] = ['dip_indicator', 'add_base', 'add_acid']

  const system: ResetFreeHomingSystem<VialState, VialAction, VialObservation> = {
    states,
    actions,
    observe: (state) => {
      switch (state) {
        case 'untested_acid':
        case 'untested_base':
          return 'clear_liquid'
        case 'tested_acid':
          return 'litmus_red'
        case 'tested_base':
          return 'litmus_blue'
        case 'neutralized_goal':
          return 'neutral_clear'
        case 'ruined_trap':
          return 'ruined_sludge'
      }
    },
    encodeObservation: (observation) => observation,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    isViable: (state) => state !== 'ruined_trap',
    isGoal: (state) => state === 'neutralized_goal',
    step: (state, action) => {
      if (state === 'neutralized_goal') return 'neutralized_goal'
      if (state === 'ruined_trap') return 'ruined_trap'
      if (state === 'untested_acid') {
        if (action === 'dip_indicator') return 'tested_acid'
        if (action === 'add_base') return 'neutralized_goal'
        return 'ruined_trap'
      }
      if (state === 'untested_base') {
        if (action === 'dip_indicator') return 'tested_base'
        if (action === 'add_acid') return 'neutralized_goal'
        return 'ruined_trap'
      }
      if (state === 'tested_acid') {
        if (action === 'dip_indicator') return 'tested_acid'
        if (action === 'add_base') return 'neutralized_goal'
        return 'ruined_trap'
      }
      // tested_base
      if (action === 'dip_indicator') return 'tested_base'
      if (action === 'add_acid') return 'neutralized_goal'
      return 'ruined_trap'
    },
  }

  return {
    system,
    initialBeliefStates: ['untested_acid', 'untested_base'],
  }
}

export type DestructiveState = 'box_a' | 'box_b' | 'smashed_a' | 'smashed_b'
export type DestructiveAction = 'wait' | 'smash'
export type DestructiveObservation = 'sealed_box' | 'debris_a' | 'debris_b'

/**
 * Concrete 4-state destructive-probe impossibility world mirroring Lean `destructiveBoxSystem`.
 * Every distinguishing action (`smash`) violates viability (`smashed_a`, `smashed_b`), so no
 * viable homing sequence exists at any finite depth.
 */
export function createDestructiveProbeWorld(): {
  readonly system: ResetFreeHomingSystem<
    DestructiveState,
    DestructiveAction,
    DestructiveObservation
  >
  readonly initialBeliefStates: readonly DestructiveState[]
} {
  const states: readonly DestructiveState[] = ['box_a', 'box_b', 'smashed_a', 'smashed_b']
  const actions: readonly DestructiveAction[] = ['wait', 'smash']

  const system: ResetFreeHomingSystem<
    DestructiveState,
    DestructiveAction,
    DestructiveObservation
  > = {
    states,
    actions,
    observe: (state) => {
      switch (state) {
        case 'box_a':
        case 'box_b':
          return 'sealed_box'
        case 'smashed_a':
          return 'debris_a'
        case 'smashed_b':
          return 'debris_b'
      }
    },
    encodeObservation: (observation) => observation,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    isViable: (state) => state === 'box_a' || state === 'box_b',
    isGoal: () => false,
    step: (state, action) => {
      if (state === 'smashed_a') return 'smashed_a'
      if (state === 'smashed_b') return 'smashed_b'
      if (action === 'wait') return state
      return state === 'box_a' ? 'smashed_a' : 'smashed_b'
    },
  }

  return {
    system,
    initialBeliefStates: ['box_a', 'box_b'],
  }
}
