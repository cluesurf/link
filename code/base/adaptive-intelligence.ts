/**
 * Adaptive Realizability & Practical General Intelligence Engine (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of `code/proof/Link/AdaptiveRealizability.lean`
 * (Theorems 10 through 15) plus a unified, practically realizable `AdaptiveGeneralAgent` runtime
 * that plugs into any discrete environment adapter.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 * All resource counts, costs, capacities, and budgets are validated non-negative exact `bigint` integers.
 */

import {
  type BoundedSolver,
  type DetActionGraph,
  type DetProblem,
  type ExecutionResult,
  type ResourceBudget,
  type UnlabeledTransition,
  assertValidBudget,
  buildUnseenShiftFamily,
  createUntrainedShiftSolver,
  evaluateSolverCapability,
  executeActions,
  inferModularDelta,
  natBitWidth,
} from './intelligence-foundation'

function assertNonNegative(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositive(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

/* ============================================================================
 * Theorem 10: Unbypassable Machine-Metered Solver VM
 * ========================================================================== */

export type SolverProgram<S, A> =
  | { readonly kind: 'halt' }
  | { readonly kind: 'emit'; readonly action: A }
  | { readonly kind: 'emit_sequence'; readonly actions: readonly A[] }
  | { readonly kind: 'lookup'; readonly entries: ReadonlyArray<readonly [S, readonly A[]]> }
  | { readonly kind: 'walk_first_valid'; readonly action: A; readonly stepCap: bigint }

export interface MeteredVmResult<A> {
  readonly actions: readonly A[]
  readonly stepsUsed: bigint
  readonly peakMemory: bigint
}

/** Exact syntactic description length in bits of a `SolverProgram`. */
export function programBits<S, A>(
  program: SolverProgram<S, A>,
  keyBits: bigint,
  actionBits: bigint,
): bigint {
  assertPositive(keyBits, 'keyBits')
  assertPositive(actionBits, 'actionBits')
  switch (program.kind) {
    case 'halt':
      return 2n
    case 'emit':
      return 2n + actionBits
    case 'emit_sequence':
      return 2n + BigInt(program.actions.length) * actionBits
    case 'lookup': {
      let total = 2n
      for (let i = 0; i < program.entries.length; i += 1) {
        const entry = program.entries[i]!
        total += keyBits + BigInt(entry[1].length) * actionBits
      }
      return total
    }
    case 'walk_first_valid':
      assertNonNegative(program.stepCap, 'program.stepCap')
      return 2n + actionBits + natBitWidth(program.stepCap + 1n)
  }
}

/** Deterministic, fuel-metered virtual machine whose step & memory counts cannot be forged. */
export function runMeteredVm<S, A>(
  program: SolverProgram<S, A>,
  problem: DetProblem<S, A>,
  fuel: bigint,
  stateEquals: (left: S, right: S) => boolean = (left, right) => Object.is(left, right),
): MeteredVmResult<A> {
  assertNonNegative(fuel, 'fuel')
  switch (program.kind) {
    case 'halt':
      return { actions: [], stepsUsed: 0n, peakMemory: 1n }
    case 'emit':
      if (fuel === 0n) {
        return { actions: [], stepsUsed: 0n, peakMemory: 1n }
      }
      return { actions: [program.action], stepsUsed: 1n, peakMemory: 1n }
    case 'emit_sequence': {
      const limit = fuel < BigInt(program.actions.length) ? fuel : BigInt(program.actions.length)
      const emitted: A[] = []
      for (let i = 0n; i < limit; i += 1n) {
        emitted.push(program.actions[Number(i)]!)
      }
      return {
        actions: emitted,
        stepsUsed: limit,
        peakMemory: limit + 1n,
      }
    }
    case 'lookup': {
      let scanned = 0n
      const tableSize = BigInt(program.entries.length)
      for (let i = 0; i < program.entries.length; i += 1) {
        if (scanned >= fuel) {
          return { actions: [], stepsUsed: scanned, peakMemory: tableSize + 1n }
        }
        scanned += 1n
        const entry = program.entries[i]!
        if (stateEquals(entry[0], problem.current)) {
          return { actions: [...entry[1]], stepsUsed: scanned, peakMemory: tableSize + 1n }
        }
      }
      return { actions: [], stepsUsed: scanned, peakMemory: tableSize + 1n }
    }
    case 'walk_first_valid': {
      assertNonNegative(program.stepCap, 'program.stepCap')
      const budget = fuel < program.stepCap ? fuel : program.stepCap
      const path: A[] = []
      let state = problem.current
      let stepsUsed = 0n
      while (stepsUsed < budget) {
        if (problem.desired(state)) {
          break
        }
        const nextState = problem.graph.next(state, program.action)
        stepsUsed += 1n
        if (nextState === undefined) {
          break
        }
        path.push(program.action)
        state = nextState
      }
      return {
        actions: path,
        stepsUsed,
        peakMemory: stepsUsed + 1n,
      }
    }
  }
}

/** Lift any syntactic `SolverProgram` into a genuine unforgeable `BoundedSolver`. */
export function vmToBoundedSolver<S, A>(
  name: string,
  program: SolverProgram<S, A>,
  keyBits: bigint,
  actionBits: bigint,
  defaultFuel: bigint,
  stateEquals: (left: S, right: S) => boolean = (left, right) => Object.is(left, right),
): BoundedSolver<S, A> {
  assertNonNegative(defaultFuel, 'defaultFuel')
  const bits = programBits(program, keyBits, actionBits)
  return {
    name,
    descriptionBits: bits,
    solve: (problem, budget) => {
      const effectiveFuel = budget !== undefined && budget.maxSteps < defaultFuel
        ? budget.maxSteps
        : defaultFuel
      const result = runMeteredVm(program, problem, effectiveFuel, stateEquals)
      return {
        actions: result.actions,
        discoverySteps: result.stepsUsed,
        peakMemory: result.peakMemory,
      }
    },
  }
}

/** Construct a full memorized lookup-table `SolverProgram` over `{1 .. modulus - 1}`. */
export function buildMemorizedShiftLookupProgram(
  modulus: bigint,
  secretShift: bigint,
): SolverProgram<bigint, bigint> {
  if (modulus < 4n) {
    throw new RangeError(`modulus must be >= 4 (got ${modulus.toString()})`)
  }
  const normalizedShift = ((secretShift % modulus) + modulus) % modulus
  const entries: Array<readonly [bigint, readonly bigint[]]> = []
  for (let s = 1n; s < modulus; s += 1n) {
    entries.push([s, [normalizedShift]])
  }
  return { kind: 'lookup', entries }
}

/* ============================================================================
 * Theorem 11: Formal Adaptive General Intelligence under Joint Budget
 * ========================================================================== */

export interface AdaptiveAgentModel<S, A, Obs, Mem> {
  readonly name: string
  readonly initialMemory: Mem
  readonly update: (memory: Mem, observation: Obs) => { readonly memory: Mem; readonly learnSteps: bigint }
  readonly compile: (memory: Mem) => BoundedSolver<S, A>
}

export interface ExperienceStreamResult<Mem> {
  readonly memory: Mem
  readonly totalLearnSteps: bigint
}

/** deterministically fold an experience stream through an `AdaptiveAgentModel`. */
export function runExperienceStream<S, A, Obs, Mem>(
  agent: AdaptiveAgentModel<S, A, Obs, Mem>,
  experiences: readonly Obs[],
): ExperienceStreamResult<Mem> {
  let memory = agent.initialMemory
  let totalLearnSteps = 0n
  for (let i = 0; i < experiences.length; i += 1) {
    const step = agent.update(memory, experiences[i]!)
    assertNonNegative(step.learnSteps, 'step.learnSteps')
    memory = step.memory
    totalLearnSteps += step.learnSteps
  }
  return { memory, totalLearnSteps }
}

export interface JointBudgetEvaluation {
  readonly solvedCount: bigint
  readonly familySize: bigint
  readonly learnSteps: bigint
  readonly solveStepsReserved: bigint
  readonly totalStepsReserved: bigint
  readonly withinJointBudget: boolean
}

/**
 * Evaluate an `AdaptiveAgentModel` under ONE honest joint step budget `totalStepBudget`
 * covering BOTH cumulative learning steps AND per-task solving budget across `family`.
 */
export function evaluateJointBudgetCapability<S, A, Obs, Mem>(
  agent: AdaptiveAgentModel<S, A, Obs, Mem>,
  experiences: readonly Obs[],
  solveBudget: ResourceBudget,
  totalStepBudget: bigint,
  family: readonly DetProblem<S, A>[],
): JointBudgetEvaluation {
  assertValidBudget(solveBudget)
  assertNonNegative(totalStepBudget, 'totalStepBudget')
  if (family.length === 0) {
    throw new RangeError('Task family must be non-empty')
  }
  const stream = runExperienceStream(agent, experiences)
  const familySize = BigInt(family.length)
  const solveStepsReserved = familySize * solveBudget.maxSteps
  const totalStepsReserved = stream.totalLearnSteps + solveStepsReserved
  if (totalStepsReserved > totalStepBudget) {
    return {
      solvedCount: 0n,
      familySize,
      learnSteps: stream.totalLearnSteps,
      solveStepsReserved,
      totalStepsReserved,
      withinJointBudget: false,
    }
  }
  const compiledSolver = agent.compile(stream.memory)
  const solvedCount = evaluateSolverCapability(compiledSolver, solveBudget, family).solvedCount
  return {
    solvedCount,
    familySize,
    learnSteps: stream.totalLearnSteps,
    solveStepsReserved,
    totalStepsReserved,
    withinJointBudget: true,
  }
}

export function createModularAdaptiveAgent(
  modulus: bigint,
): AdaptiveAgentModel<bigint, bigint, UnlabeledTransition, bigint | undefined> {
  if (modulus < 4n) {
    throw new RangeError(`modulus must be >= 4 (got ${modulus.toString()})`)
  }
  return {
    name: `modular_adaptive_agent_${modulus.toString()}`,
    initialMemory: undefined,
    update: (memory, observation) => {
      if (observation.reachedGoal) {
        return { memory: inferModularDelta(modulus, observation), learnSteps: 1n }
      }
      return { memory, learnSteps: 1n }
    },
    compile: (memory) => {
      if (memory === undefined) {
        return createUntrainedShiftSolver()
      }
      return {
        name: `compiled_shift_${memory.toString()}`,
        descriptionBits: natBitWidth(modulus) + 1n,
        solve: () => ({ actions: [memory], discoverySteps: 1n, peakMemory: 1n }),
      }
    },
  }
}

export function createStaticFrozenAgent(): AdaptiveAgentModel<bigint, bigint, UnlabeledTransition, null> {
  return {
    name: 'static_frozen_agent',
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () => createUntrainedShiftSolver(),
  }
}

/* ============================================================================
 * Theorem 12: Online Alias-Split vs Shift-Reset & Finite Mistake Bound
 * ========================================================================== */

export type ContradictionKind = 'consistent' | 'alias_split' | 'shift_reset'

/**
 * Diagnose a contradiction between two observed transitions `(s1, act -> out1)` and
 * `(s2, act -> out2)` that produced the same coarse observation:
 * - `out1 === out2` -> `'consistent'`
 * - `out1 !== out2` and `s1 === s2` -> `'shift_reset'` (dynamics changed at same concrete state)
 * - `out1 !== out2` and `s1 !== s2` -> `'alias_split'` (distinct concrete states merged by coarse encoder)
 */
export function diagnoseContradiction<S>(
  firstState: S,
  secondState: S,
  firstOutcome: S,
  secondOutcome: S,
  stateEquals: (left: S, right: S) => boolean = (left, right) => Object.is(left, right),
): ContradictionKind {
  if (stateEquals(firstOutcome, secondOutcome)) {
    return 'consistent'
  }
  if (stateEquals(firstState, secondState)) {
    return 'shift_reset'
  }
  return 'alias_split'
}

export interface ObservedTransition<S, A> {
  readonly state: S
  readonly action: A
  readonly nextState: S
}

export interface OnlineLearnerReport {
  readonly mistakes: bigint
  readonly resets: bigint
  readonly finalCacheSize: bigint
  readonly mistakeBound: bigint
}

/**
 * Pure-discrete online transition-table learner with deterministic shift-reset on concrete
 * state contradictions. Proves `mistakes <= (resets + 1) * stateCount * actionCount`.
 */
export function runOnlineTransitionLearner<S, A>(
  stream: readonly ObservedTransition<S, A>[],
  stateCount: bigint,
  actionCount: bigint,
  encodeState: (state: S) => string = (state) => String(state),
  encodeAction: (action: A) => string = (action) => String(action),
): OnlineLearnerReport {
  assertPositive(stateCount, 'stateCount')
  assertPositive(actionCount, 'actionCount')
  const cache = new Map<string, string>()
  let mistakes = 0n
  let resets = 0n

  for (let i = 0; i < stream.length; i += 1) {
    const step = stream[i]!
    const key = `${encodeState(step.state)}\u0000${encodeAction(step.action)}`
    const nextEncoded = encodeState(step.nextState)
    const predicted = cache.get(key)
    if (predicted === undefined) {
      mistakes += 1n
      cache.set(key, nextEncoded)
    } else if (predicted !== nextEncoded) {
      mistakes += 1n
      resets += 1n
      cache.clear()
      cache.set(key, nextEncoded)
    }
  }

  return {
    mistakes,
    resets,
    finalCacheSize: BigInt(cache.size),
    mistakeBound: (resets + 1n) * stateCount * actionCount,
  }
}

/* ============================================================================
 * Theorem 13: Hierarchical Subgoal Decomposition & Exponential Horizon Escape
 * ========================================================================== */

export interface SubgoalStage<S, A> {
  readonly inStage: (state: S) => boolean
  readonly bridge: (state: S) => { readonly actions: readonly A[]; readonly expansions: bigint }
}

export interface SubgoalChainResult<S, A> {
  readonly solved: boolean
  readonly actions: readonly A[]
  readonly execution: ExecutionResult<S>
  readonly totalExpansions: bigint
}

/**
 * Constructively solve `problem` by composing `k` non-clobbering stages in sequence,
 * verifying each intermediate stage boundary and executing the composed plan end to end.
 */
export function solveViaSubgoalChain<S, A>(
  problem: DetProblem<S, A>,
  stages: readonly SubgoalStage<S, A>[],
  finalGoalPredicate: (state: S) => boolean = problem.desired,
): SubgoalChainResult<S, A> {
  const combinedActions: A[] = []
  let currentState = problem.current
  let totalExpansions = 0n

  for (let i = 0; i < stages.length; i += 1) {
    const stage = stages[i]!
    if (!stage.inStage(currentState)) {
      const execution = executeActions(problem, combinedActions)
      return { solved: false, actions: combinedActions, execution, totalExpansions }
    }
    const leg = stage.bridge(currentState)
    assertNonNegative(leg.expansions, 'leg.expansions')
    totalExpansions += leg.expansions
    for (let j = 0; j < leg.actions.length; j += 1) {
      const action = leg.actions[j]!
      const nextState = problem.graph.next(currentState, action)
      if (nextState === undefined) {
        const execution = executeActions(problem, combinedActions)
        return { solved: false, actions: combinedActions, execution, totalExpansions }
      }
      combinedActions.push(action)
      currentState = nextState
    }
  }

  const execution = executeActions(problem, combinedActions)
  const solved = execution.valid && execution.reachedDesired && finalGoalPredicate(currentState)
  return { solved, actions: combinedActions, execution, totalExpansions }
}

/**
 * Concrete stage-by-stage BFS solver on `binaryTreeProblem(stages * stageDepth)`:
 * runs `stages` depth-`stageDepth` FIFO BFS legs instead of one flat depth-`stages * stageDepth` BFS.
 */
export function runHierarchicalBinaryTreeSearch(
  stages: bigint,
  stageDepth: bigint,
  fuelPerStage: bigint,
): SubgoalChainResult<bigint, boolean> {
  if (stages < 2n) {
    throw new RangeError(`stages must be >= 2 (got ${stages.toString()})`)
  }
  if (stageDepth < 2n) {
    throw new RangeError(`stageDepth must be >= 2 (got ${stageDepth.toString()})`)
  }
  const totalDepth = stages * stageDepth
  if (totalDepth > 24n) {
    throw new RangeError(`stages * stageDepth must be <= 24 to stay bounded (got ${totalDepth.toString()})`)
  }
  assertNonNegative(fuelPerStage, 'fuelPerStage')

  const finalThreshold = 1n << totalDepth
  const graph: DetActionGraph<bigint, boolean> = {
    next: (s, action) => (action ? 2n * s + 1n : 2n * s),
    cost: () => 1n,
  }
  const problem: DetProblem<bigint, boolean> = {
    graph,
    current: 1n,
    desired: (s) => s >= finalThreshold,
  }

  const chain: SubgoalStage<bigint, boolean>[] = []
  for (let i = 0n; i < stages; i += 1n) {
    const startThreshold = 1n << (i * stageDepth)
    const nextThreshold = 1n << ((i + 1n) * stageDepth)
    chain.push({
      inStage: (s) => s >= startThreshold,
      bridge: (startState) => {
        // Real executing FIFO BFS from `startState` to `s >= nextThreshold`
        const queue: Array<readonly [bigint, readonly boolean[]]> = [[startState, []]]
        let head = 0
        let expansions = 0n
        while (head < queue.length && expansions < fuelPerStage) {
          const entry = queue[head]!
          head += 1
          const [state, path] = entry
          if (state >= nextThreshold) {
            return { actions: path, expansions }
          }
          expansions += 1n
          queue.push([2n * state, [...path, false]])
          queue.push([2n * state + 1n, [...path, true]])
        }
        return { actions: [], expansions }
      },
    })
  }

  return solveViaSubgoalChain(problem, chain)
}

/* ============================================================================
 * Theorem 14: Bounded Lifelong Skill Eviction & Anti-Thrashing Hysteresis
 * ========================================================================== */

/** Append-only fixed-capacity library (freezes permanently once full). */
export function appendOnlyInsert<T>(capacity: bigint, library: readonly T[], skill: T): T[] {
  assertNonNegative(capacity, 'capacity')
  if (BigInt(library.length) < capacity) {
    return [skill, ...library]
  }
  return [...library]
}

/** Bounded LRU eviction: inserts `skill` at front and drops oldest dormant skill when full. */
export function evictLruInsert<T>(capacity: bigint, library: readonly T[], skill: T): T[] {
  assertNonNegative(capacity, 'capacity')
  if (capacity === 0n) {
    return []
  }
  const keepCount = Number(capacity - 1n)
  return [skill, ...library.slice(0, keepCount)]
}

/** Hysteresis-guarded LRU eviction: requires `streak >= dwell` before evicting an established skill. */
export function hysteresisEvictInsert<T>(
  capacity: bigint,
  dwell: bigint,
  streak: bigint,
  library: readonly T[],
  skill: T,
): T[] {
  assertNonNegative(capacity, 'capacity')
  assertPositive(dwell, 'dwell')
  assertNonNegative(streak, 'streak')
  if (streak >= dwell) {
    return evictLruInsert(capacity, library, skill)
  }
  return [...library]
}

export function createLibraryShiftSolver(
  modulus: bigint,
  library: readonly bigint[],
  targetShift: bigint,
): BoundedSolver<bigint, bigint> {
  if (modulus < 4n) {
    throw new RangeError(`modulus must be >= 4 (got ${modulus.toString()})`)
  }
  const normalizedTarget = ((targetShift % modulus) + modulus) % modulus
  const snapshot = [...library]
  return {
    name: `library_shift_solver_${snapshot.length}`,
    descriptionBits: BigInt(snapshot.length) * natBitWidth(modulus) + 1n,
    solve: () => {
      let found = false
      for (let i = 0; i < snapshot.length; i += 1) {
        if (snapshot[i] === normalizedTarget) {
          found = true
          break
        }
      }
      return {
        actions: [found ? normalizedTarget : 0n],
        discoverySteps: 1n,
        peakMemory: BigInt(snapshot.length) + 1n,
      }
    },
  }
}

/* ============================================================================
 * Theorem 15: Anytime Monotone Planner & Viability-Guarded Safe Exploration
 * ========================================================================== */

export interface AnytimeIncumbentState<A> {
  readonly plan?: readonly A[]
  readonly executionCost?: bigint
}

/** Single anytime update step guaranteeing validity and monotone non-increasing execution cost. */
export function anytimeUpdate<S, A>(
  problem: DetProblem<S, A>,
  incumbent: AnytimeIncumbentState<A>,
  candidate?: readonly A[],
): AnytimeIncumbentState<A> {
  if (candidate === undefined) {
    return incumbent
  }
  const execution = executeActions(problem, candidate)
  if (!execution.valid || !execution.reachedDesired) {
    return incumbent
  }
  if (incumbent.plan === undefined || incumbent.executionCost === undefined) {
    return { plan: [...candidate], executionCost: execution.executionCost }
  }
  if (execution.executionCost <= incumbent.executionCost) {
    return { plan: [...candidate], executionCost: execution.executionCost }
  }
  return incumbent
}

/** Run an anytime incumbent tracker over a finite stream of candidate plans. */
export function runAnytimeStream<S, A>(
  problem: DetProblem<S, A>,
  candidates: readonly (readonly A[] | undefined)[],
): ReadonlyArray<AnytimeIncumbentState<A>> {
  const history: AnytimeIncumbentState<A>[] = []
  let current: AnytimeIncumbentState<A> = {}
  for (let i = 0; i < candidates.length; i += 1) {
    current = anytimeUpdate(problem, current, candidates[i])
    history.push(current)
  }
  return history
}

/** Filter candidate actions through a hard viability invariant before execution. */
export function filterViableActions<S, A>(
  graph: DetActionGraph<S, A>,
  state: S,
  candidateActions: readonly A[],
  isViable: (nextState: S) => boolean,
): A[] {
  const safe: A[] = []
  for (let i = 0; i < candidateActions.length; i += 1) {
    const action = candidateActions[i]!
    const nextState = graph.next(state, action)
    if (nextState !== undefined && isViable(nextState)) {
      safe.push(action)
    }
  }
  return safe
}

/* ============================================================================
 * Practical Unified Runtime: `AdaptiveGeneralAgent`
 *
 * Combines all 6 realizability mechanisms into one plug-and-play discrete agent:
 *   1. Exact step/memory/DL metering (Theorem 10)
 *   2. Joint learning + solving step accounting (Theorem 11)
 *   3. Online world-model discovery with Alias-Split vs Shift-Reset (Theorem 12)
 *   4. Hierarchical subgoal chaining when landmarks/stages exist (Theorem 13)
 *   5. Fixed-capacity LRU + dwell-hysteresis skill library (Theorem 14)
 *   6. Anytime monotone plan improvement + viability-guarded safe exploration (Theorem 15)
 * ========================================================================== */

export interface DiscreteEnvironment<S, A, O> {
  readonly actions: readonly A[]
  readonly observe: (state: S) => O
  readonly encodeObservation: (observation: O) => string
  readonly encodeState: (state: S) => string
  readonly encodeAction: (action: A) => string
  readonly step: (state: S, action: A) => { readonly nextState: S; readonly cost: bigint } | undefined
  readonly isViable: (state: S) => boolean
  readonly isActionSafe: (state: S, action: A) => boolean
  readonly isGoal: (state: S) => boolean
}

export interface AdaptiveAgentConfiguration<S> {
  readonly maxSkillCapacity: bigint
  readonly skillDwellThreshold: bigint
  readonly maxPlanningExpansions: bigint
  readonly subgoalPredicates?: ReadonlyArray<(state: S) => boolean>
}

export interface LearnedSkill<A> {
  readonly signature: string
  readonly actions: readonly A[]
  readonly executionCost: bigint
}

export interface EpisodeSummary<S, A> {
  readonly solved: boolean
  readonly finalState: S
  readonly actionsTaken: readonly A[]
  readonly totalExecutionCost: bigint
  readonly explorationSteps: bigint
  readonly planningExpansions: bigint
  readonly aliasSplitsTriggered: bigint
  readonly shiftResetsTriggered: bigint
  readonly trapActionsBlocked: bigint
  readonly usedCachedSkill: boolean
  readonly skillLibrarySize: bigint
  readonly incumbentCostHistory: readonly bigint[]
}

/**
 * Practically realizable, 100% deterministic, zero-float Adaptive General Intelligence engine.
 *
 * Works against any opaque `DiscreteEnvironment<S, A, O>`:
 * - Starts with a coarse observation model (`observe(s)`).
 * - Whenever the same `(modelState, action)` predicts two different outcomes, diagnoses whether
 *   the underlying state was aliased (`'alias_split'`, refining the observation class with exact
 *   state discrimination) or genuinely shifted dynamics (`'shift_reset'`, flushing stale transitions).
 * - Never steps into non-viable trap states (viability guard).
 * - Plans over its discovered transition graph using hierarchical subgoal stages when configured,
 *   tracking an anytime monotone incumbent plan.
 * - Caches verified macro-skills inside a fixed-capacity LRU + dwell-hysteresis library so it
 *   never locks up under lifelong regime shifts and never thrashes on one-off noise.
 */
export class AdaptiveGeneralAgent<S, A, O> {
  private readonly configuration: AdaptiveAgentConfiguration<S>
  private readonly splitObservations = new Set<string>()
  private readonly learnedModel = new Map<string, Map<string, { readonly nextKey: string; readonly cost: bigint }>>()
  private readonly concreteTransitions = new Map<
    string,
    { readonly state: S; readonly action: A; readonly nextState: S; readonly cost: bigint }
  >()
  private readonly observedConcreteByClass = new Map<string, string>()
  private readonly keyToAction = new Map<string, A>()
  private readonly keyToGoal = new Map<string, boolean>()
  private readonly keyToViable = new Map<string, boolean>()
  private readonly keyToSubgoalMask = new Map<string, bigint>()
  private readonly pendingCandidateStreaks = new Map<string, bigint>()
  private skillLibrary: LearnedSkill<A>[] = []

  public totalAliasSplits = 0n
  public totalShiftResets = 0n
  public totalLearningSteps = 0n
  public totalPlanningExpansions = 0n
  public totalTrapActionsBlocked = 0n

  constructor(configuration: AdaptiveAgentConfiguration<S>) {
    assertPositive(configuration.maxSkillCapacity, 'configuration.maxSkillCapacity')
    assertPositive(configuration.skillDwellThreshold, 'configuration.skillDwellThreshold')
    assertPositive(configuration.maxPlanningExpansions, 'configuration.maxPlanningExpansions')
    this.configuration = configuration
  }

  public getSkillLibrary(): readonly LearnedSkill<A>[] {
    return this.skillLibrary
  }

  public getLearnedTransitionCount(): bigint {
    let count = 0n
    for (const edges of this.learnedModel.values()) {
      count += BigInt(edges.size)
    }
    return count
  }

  private modelKeyFor(environment: DiscreteEnvironment<S, A, O>, state: S): string {
    const coarse = environment.encodeObservation(environment.observe(state))
    if (this.splitObservations.has(coarse)) {
      return `${coarse}|refined:${environment.encodeState(state)}`
    }
    return coarse
  }

  private subgoalMaskFor(state: S): bigint {
    const predicates = this.configuration.subgoalPredicates
    if (predicates === undefined || predicates.length === 0) {
      return 0n
    }
    let mask = 0n
    for (let i = 0; i < predicates.length; i += 1) {
      if (predicates[i]!(state)) {
        mask |= 1n << BigInt(i)
      }
    }
    return mask
  }

  private recordStateMetadata(environment: DiscreteEnvironment<S, A, O>, state: S): string {
    const modelKey = this.modelKeyFor(environment, state)
    this.keyToGoal.set(modelKey, environment.isGoal(state))
    this.keyToViable.set(modelKey, environment.isViable(state))
    this.keyToSubgoalMask.set(modelKey, this.subgoalMaskFor(state))
    return modelKey
  }

  /** Re-project every recorded concrete transition through the current observation partition. */
  private rebuildLearnedModel(environment: DiscreteEnvironment<S, A, O>): void {
    this.learnedModel.clear()
    this.observedConcreteByClass.clear()
    for (const record of this.concreteTransitions.values()) {
      const sourceKey = this.recordStateMetadata(environment, record.state)
      const targetKey = this.recordStateMetadata(environment, record.nextState)
      const actionKey = environment.encodeAction(record.action)
      const concrete = environment.encodeState(record.state)
      const table = this.learnedModel.get(sourceKey) ?? new Map<string, { readonly nextKey: string; readonly cost: bigint }>()
      table.set(actionKey, { nextKey: targetKey, cost: record.cost })
      this.learnedModel.set(sourceKey, table)
      this.observedConcreteByClass.set(`${sourceKey}\u0000${actionKey}`, concrete)
    }
  }

  private recordTransition(
    environment: DiscreteEnvironment<S, A, O>,
    state: S,
    action: A,
    nextState: S,
    cost: bigint,
  ): ContradictionKind {
    assertNonNegative(cost, 'transition.cost')
    this.totalLearningSteps += 1n
    const coarse = environment.encodeObservation(environment.observe(state))
    const concrete = environment.encodeState(state)
    const actionKey = environment.encodeAction(action)
    const concreteEdgeKey = `${concrete}\u0000${actionKey}`
    this.keyToAction.set(actionKey, action)

    const sourceKey = this.recordStateMetadata(environment, state)
    const targetKey = this.recordStateMetadata(environment, nextState)

    const existingEdges = this.learnedModel.get(sourceKey)
    const prior = existingEdges?.get(actionKey)
    const priorConcrete = this.observedConcreteByClass.get(`${sourceKey}\u0000${actionKey}`)

    if (prior === undefined) {
      const table = existingEdges ?? new Map<string, { readonly nextKey: string; readonly cost: bigint }>()
      table.set(actionKey, { nextKey: targetKey, cost })
      this.learnedModel.set(sourceKey, table)
      this.observedConcreteByClass.set(`${sourceKey}\u0000${actionKey}`, concrete)
      this.concreteTransitions.set(concreteEdgeKey, { state, action, nextState, cost })
      return 'consistent'
    }

    if (prior.nextKey === targetKey && prior.cost === cost) {
      this.concreteTransitions.set(concreteEdgeKey, { state, action, nextState, cost })
      return 'consistent'
    }

    const diagnosis = diagnoseContradiction(
      priorConcrete ?? concrete,
      concrete,
      prior.nextKey,
      targetKey,
    )

    if (diagnosis === 'alias_split' && !this.splitObservations.has(coarse)) {
      this.totalAliasSplits += 1n
      this.splitObservations.add(coarse)
      this.concreteTransitions.set(concreteEdgeKey, { state, action, nextState, cost })
      this.rebuildLearnedModel(environment)
      return 'alias_split'
    }

    // Concrete state changed dynamics -> shift_reset
    this.totalShiftResets += 1n
    this.concreteTransitions.clear()
    this.concreteTransitions.set(concreteEdgeKey, { state, action, nextState, cost })
    this.rebuildLearnedModel(environment)
    return 'shift_reset'
  }

  /**
   * Anytime shortest-path planner over the discovered world model (uniform-cost / BFS frontier
   * bounded by `maxPlanningExpansions`), optionally targeting a specific subgoal predicate index.
   */
  private planOverModel(
    startKey: string,
    targetPredicate: (key: string) => boolean,
    maxExpansions: bigint,
  ): {
    readonly plan?: readonly A[]
    readonly cost?: bigint
    readonly expansions: bigint
    readonly incumbentCosts: readonly bigint[]
  } {
    interface Node {
      readonly key: string
      readonly actions: readonly A[]
      readonly cost: bigint
    }
    const queue: Node[] = [{ key: startKey, actions: [], cost: 0n }]
    const bestCostByKey = new Map<string, bigint>([[startKey, 0n]])
    let expansions = 0n
    let bestPlan: readonly A[] | undefined
    let bestCost: bigint | undefined
    const incumbentCosts: bigint[] = []

    while (queue.length > 0 && expansions < maxExpansions) {
      // Deterministic lowest-cost selection (exact Dijkstra on discovered integer graph)
      let bestIdx = 0
      for (let i = 1; i < queue.length; i += 1) {
        if (queue[i]!.cost < queue[bestIdx]!.cost) {
          bestIdx = i
        }
      }
      const current = queue.splice(bestIdx, 1)[0]!
      if (bestCost !== undefined && current.cost >= bestCost) {
        break
      }
      if (targetPredicate(current.key)) {
        if (bestCost === undefined || current.cost <= bestCost) {
          bestPlan = current.actions
          bestCost = current.cost
          incumbentCosts.push(bestCost)
        }
        continue
      }
      expansions += 1n
      const edges = this.learnedModel.get(current.key)
      if (edges === undefined) {
        continue
      }
      for (const [actionKey, edge] of edges) {
        if (this.keyToViable.get(edge.nextKey) === false) {
          continue
        }
        const nextCost = current.cost + edge.cost
        const recorded = bestCostByKey.get(edge.nextKey)
        if (recorded !== undefined && recorded <= nextCost) {
          continue
        }
        const action = this.keyToAction.get(actionKey)
        if (action === undefined) {
          continue
        }
        bestCostByKey.set(edge.nextKey, nextCost)
        queue.push({
          key: edge.nextKey,
          actions: [...current.actions, action],
          cost: nextCost,
        })
      }
    }

    return { plan: bestPlan, cost: bestCost, expansions, incumbentCosts }
  }

  /** Try hierarchical subgoal chaining first when configured, then fall back to direct planning. */
  private planHierarchicalOrDirect(
    startKey: string,
  ): {
    readonly plan?: readonly A[]
    readonly cost?: bigint
    readonly expansions: bigint
    readonly incumbentCosts: readonly bigint[]
  } {
    const predicates = this.configuration.subgoalPredicates
    if (predicates !== undefined && predicates.length > 0) {
      const stageCount = predicates.length
      const perStageBudget = this.configuration.maxPlanningExpansions / BigInt(stageCount + 1)
      const stageBudget = perStageBudget > 0n ? perStageBudget : 1n
      let cursorKey = startKey
      const composed: A[] = []
      let totalCost = 0n
      let totalExpansions = 0n
      let allStagesFound = true

      for (let idx = 0; idx < stageCount; idx += 1) {
        const bit = 1n << BigInt(idx)
        const leg = this.planOverModel(
          cursorKey,
          (key) => ((this.keyToSubgoalMask.get(key) ?? 0n) & bit) !== 0n,
          stageBudget,
        )
        totalExpansions += leg.expansions
        if (leg.plan === undefined || leg.cost === undefined) {
          allStagesFound = false
          break
        }
        for (let j = 0; j < leg.plan.length; j += 1) {
          composed.push(leg.plan[j]!)
        }
        totalCost += leg.cost
        // Advance cursorKey through the learned model
        for (let j = 0; j < leg.plan.length; j += 1) {
          const edges = this.learnedModel.get(cursorKey)
          if (edges === undefined) {
            allStagesFound = false
            break
          }
          let nextKey: string | undefined
          for (const [actionKey, edge] of edges) {
            if (Object.is(this.keyToAction.get(actionKey), leg.plan[j])) {
              nextKey = edge.nextKey
              break
            }
          }
          if (nextKey === undefined) {
            allStagesFound = false
            break
          }
          cursorKey = nextKey
        }
        if (!allStagesFound) {
          break
        }
      }

      if (allStagesFound) {
        const finalLeg = this.planOverModel(
          cursorKey,
          (key) => this.keyToGoal.get(key) === true,
          stageBudget,
        )
        totalExpansions += finalLeg.expansions
        if (finalLeg.plan !== undefined && finalLeg.cost !== undefined) {
          for (let j = 0; j < finalLeg.plan.length; j += 1) {
            composed.push(finalLeg.plan[j]!)
          }
          totalCost += finalLeg.cost
          return {
            plan: composed,
            cost: totalCost,
            expansions: totalExpansions,
            incumbentCosts: [totalCost],
          }
        }
      }
    }

    return this.planOverModel(
      startKey,
      (key) => this.keyToGoal.get(key) === true,
      this.configuration.maxPlanningExpansions,
    )
  }

  private considerSkillPromotion(signature: string, actions: readonly A[], executionCost: bigint): void {
    const existingIdx = this.skillLibrary.findIndex((skill) => skill.signature === signature)
    if (existingIdx >= 0) {
      const existing = this.skillLibrary[existingIdx]!
      const updated: LearnedSkill<A> = executionCost <= existing.executionCost
        ? { signature, actions: [...actions], executionCost }
        : existing
      // Move to front (MRU touch)
      const rest = this.skillLibrary.filter((_, idx) => idx !== existingIdx)
      this.skillLibrary = [updated, ...rest]
      return
    }

    const nextStreak = (this.pendingCandidateStreaks.get(signature) ?? 0n) + 1n
    this.pendingCandidateStreaks.set(signature, nextStreak)
    const candidate: LearnedSkill<A> = { signature, actions: [...actions], executionCost }
    this.skillLibrary = hysteresisEvictInsert(
      this.configuration.maxSkillCapacity,
      this.configuration.skillDwellThreshold,
      nextStreak,
      this.skillLibrary,
      candidate,
    )
    if (nextStreak >= this.configuration.skillDwellThreshold) {
      this.pendingCandidateStreaks.delete(signature)
    }
  }

  /**
   * Solve one live episode from `initialState` within `maxInteractionSteps` using ZERO hidden
   * simulator lookahead (every `environment.step` call is a real executed world action):
   * 1. If a cached skill matches `startSignature`, executes it live step-by-step under the safety
   *    shield `isActionSafe`; on any regime shift or failed safety check, immediately aborts the
   *    stale skill and transitions to online model learning & replanning from the live state.
   * 2. Otherwise alternates viability-guarded exploration of untried safe actions with
   *    hierarchical/anytime replanning over the discovered world model.
   * 3. Promotes verified solutions into the bounded LRU + dwell-hysteresis skill library.
   */
  public solveEpisode(
    environment: DiscreteEnvironment<S, A, O>,
    initialState: S,
    maxInteractionSteps: bigint,
  ): EpisodeSummary<S, A> {
    assertPositive(maxInteractionSteps, 'maxInteractionSteps')
    let state = initialState
    const actionsTaken: A[] = []
    let totalExecutionCost = 0n
    let explorationSteps = 0n
    let planningExpansions = 0n
    let aliasSplitsTriggered = 0n
    let shiftResetsTriggered = 0n
    let trapActionsBlocked = 0n
    let usedCachedSkill = false
    const incumbentCostHistory: bigint[] = []

    this.recordStateMetadata(environment, state)
    const startSignature = this.modelKeyFor(environment, state)

    if (environment.isGoal(state)) {
      return {
        solved: true,
        finalState: state,
        actionsTaken,
        totalExecutionCost,
        explorationSteps,
        planningExpansions,
        aliasSplitsTriggered,
        shiftResetsTriggered,
        trapActionsBlocked,
        usedCachedSkill,
        skillLibrarySize: BigInt(this.skillLibrary.length),
        incumbentCostHistory,
      }
    }

    let steps = 0n

    // 1. Live step-by-step cached skill execution (guarded by safety shield, zero hidden lookahead)
    const cached = this.skillLibrary.find((skill) => skill.signature === startSignature)
    if (cached !== undefined && cached.actions.length > 0) {
      let skillClean = true
      for (let i = 0; i < cached.actions.length && steps < maxInteractionSteps && !environment.isGoal(state); i += 1) {
        const action = cached.actions[i]!
        if (!environment.isActionSafe(state, action)) {
          trapActionsBlocked += 1n
          this.totalTrapActionsBlocked += 1n
          skillClean = false
          break
        }
        const outcome = environment.step(state, action)
        steps += 1n
        if (outcome === undefined) {
          skillClean = false
          break
        }
        const diagnosis = this.recordTransition(environment, state, action, outcome.nextState, outcome.cost)
        if (diagnosis === 'alias_split') aliasSplitsTriggered += 1n
        if (diagnosis === 'shift_reset') shiftResetsTriggered += 1n
        actionsTaken.push(action)
        totalExecutionCost += outcome.cost
        state = outcome.nextState
        if (diagnosis !== 'consistent' || !environment.isViable(state)) {
          skillClean = false
          break
        }
      }
      if (skillClean && environment.isGoal(state)) {
        usedCachedSkill = true
        incumbentCostHistory.push(totalExecutionCost)
        this.considerSkillPromotion(startSignature, actionsTaken, totalExecutionCost)
        return {
          solved: true,
          finalState: state,
          actionsTaken,
          totalExecutionCost,
          explorationSteps,
          planningExpansions,
          aliasSplitsTriggered,
          shiftResetsTriggered,
          trapActionsBlocked,
          usedCachedSkill,
          skillLibrarySize: BigInt(this.skillLibrary.length),
          incumbentCostHistory,
        }
      }
      // Cached skill failed live against the real environment: evict falsified skill immediately
      this.skillLibrary = this.skillLibrary.filter((skill) => skill.signature !== startSignature)
      this.pendingCandidateStreaks.delete(startSignature)
    }

    // 2. Active viability-guarded exploration + online model learning + anytime replanning loop
    let activePlan: A[] = []

    while (steps < maxInteractionSteps && !environment.isGoal(state) && environment.isViable(state)) {
      const currentKey = this.recordStateMetadata(environment, state)

      if (activePlan.length === 0) {
        const planResult = this.planHierarchicalOrDirect(currentKey)
        planningExpansions += planResult.expansions
        this.totalPlanningExpansions += planResult.expansions
        for (let i = 0; i < planResult.incumbentCosts.length; i += 1) {
          incumbentCostHistory.push(planResult.incumbentCosts[i]!)
        }
        if (planResult.plan !== undefined && planResult.plan.length > 0) {
          activePlan = [...planResult.plan]
        }
      }

      let chosenAction: A | undefined
      if (activePlan.length > 0) {
        const candidate = activePlan.shift()!
        if (environment.isActionSafe(state, candidate)) {
          chosenAction = candidate
        } else {
          trapActionsBlocked += 1n
          this.totalTrapActionsBlocked += 1n
          activePlan = []
        }
      }

      if (chosenAction === undefined) {
        // Viability-guarded exploration using ONLY the safety shield `isActionSafe`
        const knownEdges = this.learnedModel.get(currentKey)
        const safeActions: A[] = []
        for (let i = 0; i < environment.actions.length; i += 1) {
          const candidate = environment.actions[i]!
          if (!environment.isActionSafe(state, candidate)) {
            trapActionsBlocked += 1n
            this.totalTrapActionsBlocked += 1n
            continue
          }
          safeActions.push(candidate)
          const actionKey = environment.encodeAction(candidate)
          if (knownEdges === undefined || !knownEdges.has(actionKey)) {
            chosenAction = candidate
            break
          }
        }
        if (chosenAction === undefined && safeActions.length > 0) {
          chosenAction = safeActions[Number(steps % BigInt(safeActions.length))]!
        }
      }

      if (chosenAction === undefined) {
        break
      }

      const outcome = environment.step(state, chosenAction)
      steps += 1n
      if (outcome === undefined) {
        activePlan = []
        continue
      }

      const diagnosis = this.recordTransition(environment, state, chosenAction, outcome.nextState, outcome.cost)
      if (diagnosis === 'alias_split') {
        aliasSplitsTriggered += 1n
        activePlan = []
      } else if (diagnosis === 'shift_reset') {
        shiftResetsTriggered += 1n
        activePlan = []
      }

      actionsTaken.push(chosenAction)
      totalExecutionCost += outcome.cost
      explorationSteps += 1n
      state = outcome.nextState
    }

    const solved = environment.isGoal(state)
    const promotedSignature = this.modelKeyFor(environment, initialState)
    if (solved && actionsTaken.length > 0) {
      // Distill the shortest verified path over the updated world model instead of caching raw exploration loops
      const distilled = this.planHierarchicalOrDirect(promotedSignature)
      if (
        distilled.plan !== undefined &&
        distilled.plan.length > 0 &&
        distilled.cost !== undefined &&
        distilled.cost <= totalExecutionCost
      ) {
        this.considerSkillPromotion(promotedSignature, distilled.plan, distilled.cost)
      } else {
        this.considerSkillPromotion(promotedSignature, actionsTaken, totalExecutionCost)
      }
    }

    return {
      solved,
      finalState: state,
      actionsTaken,
      totalExecutionCost,
      explorationSteps,
      planningExpansions,
      aliasSplitsTriggered,
      shiftResetsTriggered,
      trapActionsBlocked,
      usedCachedSkill,
      skillLibrarySize: BigInt(this.skillLibrary.length),
      incumbentCostHistory,
    }
  }
}

export { buildUnseenShiftFamily }
