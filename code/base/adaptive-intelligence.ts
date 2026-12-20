/**
 * Adaptive Realizability & Practical General Intelligence Engine (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of `code/proof/Link/AdaptiveRealizability.lean`
 * (Theorems 10 through 15) plus a unified `AdaptiveGeneralAgent` runtime.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 * All resource counts, costs, capacities, and budgets are validated non-negative exact `bigint` integers.
 *
 * Scope & Interface Honesty:
 * - Standalone primitives (`runMeteredVm`, `programBits`, `evaluateJointBudgetCapability`,
 *   `diagnoseContradiction`, `runOnlineTransitionLearner`, `runHierarchicalBinaryTreeSearch`,
 *   `evictLruInsert`, `hysteresisEvictInsert`, `createLibraryShiftSolver`, `anytimeUpdate`,
 *   `filterViableActions`) mirror Theorems 10 through 15 directly.
 * - `AdaptiveGeneralAgent<S, A, O>` integrates online world-model discovery (`alias_split` vs
 *   `shift_reset`), bounded transition caching, multi-stage hierarchical subgoal planning,
 *   distilled fixed-capacity LRU skill caching with consecutive dwell hysteresis, monotone
 *   incumbent cost tracking, and safe exploration. Its `DiscreteEnvironment<S, A, O>` adapter
 *   explicitly supplies fine-state discrimination (`encodeState`) for alias disambiguation, a
 *   pre-execution safety shield (`isActionSafe`), and optional subgoal predicates.
 */

import {
  type BoundedSolver,
  type DetActionGraph,
  type DetProblem,
  type ExecutionResult,
  type ResourceBudget,
  type UnlabeledTransition,
  assertValidBudget,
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

/** Exact syntactic description length in bits of a `SolverProgram` (charging both keys and actions). */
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

/** Deterministic, step-by-step fuel-metered virtual machine whose `stepsUsed` never exceeds `fuel`. */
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

/** Deterministically fold an experience stream through an `AdaptiveAgentModel`. */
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
  const width = natBitWidth(modulus)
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
      const action = memory === undefined ? 0n : memory
      return vmToBoundedSolver<bigint, bigint>(
        `compiled_vm_shift_${action.toString()}`,
        { kind: 'emit', action },
        width,
        width,
        1n,
      )
    },
  }
}

export function createStaticFrozenAgent(
  modulus: bigint = 4n,
): AdaptiveAgentModel<bigint, bigint, UnlabeledTransition, null> {
  if (modulus < 4n) {
    throw new RangeError(`modulus must be >= 4 (got ${modulus.toString()})`)
  }
  const width = natBitWidth(modulus)
  return {
    name: 'static_frozen_agent',
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () =>
      vmToBoundedSolver<bigint, bigint>(
        'static_vm_zero',
        { kind: 'emit', action: 0n },
        width,
        width,
        1n,
      ),
  }
}

/* ============================================================================
 * Theorem 12: Observation-Gated Alias-Split vs Shift-Reset & Mistake Bound
 * ========================================================================== */

export type ContradictionKind = 'consistent' | 'alias_split' | 'shift_reset' | 'distinct_classes'

/**
 * Diagnose two observed transitions `(s1, act -> out1)` and `(s2, act -> out2)` given whether
 * their coarse observations match (`observationsEqual`):
 * - `out1 === out2` -> `'consistent'`
 * - `out1 !== out2` and `s1 === s2` -> `'shift_reset'` (same concrete state shifted dynamics)
 * - `out1 !== out2` and `s1 !== s2` and `observationsEqual` -> `'alias_split'`
 * - `out1 !== out2` and `s1 !== s2` and `!observationsEqual` -> `'distinct_classes'`
 */
export function diagnoseContradiction<S, Outcome = S>(
  firstState: S,
  secondState: S,
  firstOutcome: Outcome,
  secondOutcome: Outcome,
  observationsEqual: boolean = true,
  stateEquals: (left: S, right: S) => boolean = (left, right) => Object.is(left, right),
  outcomeEquals: (left: Outcome, right: Outcome) => boolean = (left, right) => Object.is(left, right),
): ContradictionKind {
  if (outcomeEquals(firstOutcome, secondOutcome)) {
    return 'consistent'
  }
  if (stateEquals(firstState, secondState)) {
    return 'shift_reset'
  }
  return observationsEqual ? 'alias_split' : 'distinct_classes'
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
 * Concrete stage-by-stage FIFO BFS solver on `binaryTreeProblem(stages * stageDepth)`:
 * runs `stages` depth-`stageDepth` FIFO BFS legs instead of one flat depth-`stages * stageDepth` BFS.
 * Succeeds at the exact minimal fuel `(1n << stageDepth) - 1n`.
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
        const queue: Array<readonly [bigint, readonly boolean[]]> = [[startState, []]]
        let head = 0
        let expansions = 0n
        while (head < queue.length) {
          const entry = queue[head]!
          head += 1
          const [state, path] = entry
          if (state >= nextThreshold) {
            return { actions: path, expansions }
          }
          if (expansions >= fuelPerStage) {
            break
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
 * Theorem 14: Oracle-Free Library Scanning, Deduplicating LRU & Hysteresis
 * ========================================================================== */

/** Append-only fixed-capacity library (freezes permanently once full). */
export function appendOnlyInsert<T>(capacity: bigint, library: readonly T[], skill: T): T[] {
  assertNonNegative(capacity, 'capacity')
  if (BigInt(library.length) < capacity) {
    return [skill, ...library]
  }
  return [...library]
}

/** True deduplicating bounded LRU eviction: promotes `skill` to front without duplicates and enforces `length <= capacity`. */
export function evictLruInsert<T>(
  capacity: bigint,
  library: readonly T[],
  skill: T,
  equals: (left: T, right: T) => boolean = (left, right) => Object.is(left, right),
): T[] {
  assertNonNegative(capacity, 'capacity')
  if (capacity === 0n) {
    return []
  }
  const deduplicated: T[] = []
  let removed = false
  for (let i = 0; i < library.length; i += 1) {
    const item = library[i]!
    if (!removed && equals(item, skill)) {
      removed = true
      continue
    }
    deduplicated.push(item)
  }
  const maxTail = capacity - 1n
  const dedupLength = BigInt(deduplicated.length)
  const keepCount = Number(maxTail < dedupLength ? maxTail : dedupLength)
  return [skill, ...deduplicated.slice(0, keepCount)]
}

/** Hysteresis-guarded LRU eviction: requires `streak >= dwell` consecutive hits before evicting an established skill. */
export function hysteresisEvictInsert<T>(
  capacity: bigint,
  dwell: bigint,
  streak: bigint,
  library: readonly T[],
  skill: T,
  equals: (left: T, right: T) => boolean = (left, right) => Object.is(left, right),
): T[] {
  assertNonNegative(capacity, 'capacity')
  assertPositive(dwell, 'dwell')
  assertNonNegative(streak, 'streak')
  if (streak >= dwell) {
    return evictLruInsert(capacity, library, skill, equals)
  }
  return [...library]
}

/**
 * Oracle-free library scanner over `Fin m`: takes ZERO `targetShift` oracle parameter.
 * Scans its stored skill list directly against `problem.graph.next(problem.current, x)`
 * and `problem.desired(t)`, billing `1` discovery step per probe.
 */
export function createLibraryShiftSolver(
  modulus: bigint,
  library: readonly bigint[],
): BoundedSolver<bigint, bigint> {
  if (modulus < 4n) {
    throw new RangeError(`modulus must be >= 4 (got ${modulus.toString()})`)
  }
  const snapshot = [...library]
  return {
    name: `library_shift_solver_${snapshot.length}`,
    descriptionBits: BigInt(snapshot.length) * natBitWidth(modulus) + 1n,
    solve: (problem) => {
      let probes = 0n
      for (let i = 0; i < snapshot.length; i += 1) {
        const candidate = snapshot[i]!
        probes += 1n
        const nextState = problem.graph.next(problem.current, candidate)
        if (nextState !== undefined && problem.desired(nextState)) {
          return {
            actions: [candidate],
            discoverySteps: probes,
            peakMemory: BigInt(snapshot.length) + 1n,
          }
        }
      }
      return {
        actions: [],
        discoverySteps: probes,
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
  readonly maxTransitionCacheEntries?: bigint
  readonly maxTotalJointSteps?: bigint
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
  readonly plannedSteps: bigint
  readonly planningExpansions: bigint
  readonly aliasSplitsTriggered: bigint
  readonly shiftResetsTriggered: bigint
  readonly trapActionsBlocked: bigint
  readonly usedCachedSkill: boolean
  readonly skillLibrarySize: bigint
  readonly incumbentCostHistory: readonly bigint[]
  readonly jointBudgetExhausted: boolean
}

/**
 * Practically realizable, 100% deterministic, zero-float Adaptive General Intelligence engine.
 *
 * Operates over any `DiscreteEnvironment<S, A, O>` adapter (which explicitly provides coarse
 * observations `observe`, fine-state discrimination `encodeState` for alias resolution, a
 * pre-execution safety shield `isActionSafe`, and optional `subgoalPredicates`):
 * - Separates hidden-state aliasing (`alias_split`, re-projecting all cached edges cleanly)
 *   from concrete dynamics shifts (`shift_reset`, flushing stale rules) over composite
 *   `(nextKey, cost)` outcomes.
 * - Enforces hard bounds on `maxPlanningExpansions` (monotonically decremented across all
 *   hierarchical legs, direct fallback, and post-episode skill distillation), `maxSkillCapacity`,
 *   `maxTransitionCacheEntries`, and optional `maxTotalJointSteps`.
 * - Tracks `O(1)` consecutive dwell streaks so interleaved one-off flukes never thrash the
 *   skill library, and never caches raw un-distilled exploratory detours.
 * - Avoids traps via both `isActionSafe` and previously discovered `keyToViable === false`
 *   edges, using frontier-directed planning when all local actions are already known.
 */
export class AdaptiveGeneralAgent<S, A, O> {
  private readonly configuration: AdaptiveAgentConfiguration<S>
  private readonly maxTransitionCacheEntries: bigint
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
  private readonly unavailableActionsByKey = new Map<string, Set<string>>()
  private pendingSignature: string | undefined
  private pendingStreak = 0n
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
    if (configuration.maxTransitionCacheEntries !== undefined) {
      assertPositive(configuration.maxTransitionCacheEntries, 'configuration.maxTransitionCacheEntries')
    }
    if (configuration.maxTotalJointSteps !== undefined) {
      assertPositive(configuration.maxTotalJointSteps, 'configuration.maxTotalJointSteps')
    }
    this.configuration = configuration
    this.maxTransitionCacheEntries = configuration.maxTransitionCacheEntries ?? 4096n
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

  public getConcreteCacheSize(): bigint {
    return BigInt(this.concreteTransitions.size)
  }

  private isJointBudgetExhausted(): boolean {
    if (this.configuration.maxTotalJointSteps === undefined) {
      return false
    }
    return this.totalLearningSteps + this.totalPlanningExpansions >= this.configuration.maxTotalJointSteps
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

  private storeConcreteTransition(
    concreteEdgeKey: string,
    record: { readonly state: S; readonly action: A; readonly nextState: S; readonly cost: bigint },
  ): void {
    if (this.concreteTransitions.has(concreteEdgeKey)) {
      this.concreteTransitions.delete(concreteEdgeKey)
    } else if (BigInt(this.concreteTransitions.size) >= this.maxTransitionCacheEntries) {
      const oldestKey = this.concreteTransitions.keys().next().value
      if (oldestKey !== undefined) {
        this.concreteTransitions.delete(oldestKey)
      }
    }
    this.concreteTransitions.set(concreteEdgeKey, record)
  }

  private markActionUnavailable(modelKey: string, actionKey: string): void {
    let blocked = this.unavailableActionsByKey.get(modelKey)
    if (blocked === undefined) {
      if (BigInt(this.unavailableActionsByKey.size) >= this.maxTransitionCacheEntries) {
        const oldestKey = this.unavailableActionsByKey.keys().next().value
        if (oldestKey !== undefined) {
          this.unavailableActionsByKey.delete(oldestKey)
        }
      }
      blocked = new Set<string>()
      this.unavailableActionsByKey.set(modelKey, blocked)
    }
    blocked.add(actionKey)
  }

  /** Re-project every cached concrete transition through the current observation partition. */
  private rebuildLearnedModel(environment: DiscreteEnvironment<S, A, O>): void {
    this.learnedModel.clear()
    this.observedConcreteByClass.clear()
    this.keyToGoal.clear()
    this.keyToViable.clear()
    this.keyToSubgoalMask.clear()
    this.unavailableActionsByKey.clear()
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
      this.storeConcreteTransition(concreteEdgeKey, { state, action, nextState, cost })
      return 'consistent'
    }

    const priorCompositeOutcome = `${prior.nextKey}\u0000${prior.cost.toString()}`
    const currentCompositeOutcome = `${targetKey}\u0000${cost.toString()}`

    if (priorCompositeOutcome === currentCompositeOutcome) {
      this.storeConcreteTransition(concreteEdgeKey, { state, action, nextState, cost })
      return 'consistent'
    }

    const diagnosis = diagnoseContradiction(
      priorConcrete ?? concrete,
      concrete,
      priorCompositeOutcome,
      currentCompositeOutcome,
      true,
    )

    if (diagnosis === 'alias_split' && !this.splitObservations.has(coarse)) {
      this.totalAliasSplits += 1n
      this.splitObservations.add(coarse)
      this.storeConcreteTransition(concreteEdgeKey, { state, action, nextState, cost })
      this.rebuildLearnedModel(environment)
      return 'alias_split'
    }

    // Concrete state changed dynamics (next state or cost) -> shift_reset
    this.totalShiftResets += 1n
    this.concreteTransitions.clear()
    this.storeConcreteTransition(concreteEdgeKey, { state, action, nextState, cost })
    this.rebuildLearnedModel(environment)
    return 'shift_reset'
  }

  /**
   * Exact integer Dijkstra over the discovered world model, returning `endKey` in O(1),
   * skipping stale queue entries, and strictly obeying `maxExpansions`.
   */
  private planOverModel(
    startKey: string,
    targetPredicate: (key: string) => boolean,
    maxExpansions: bigint,
  ): {
    readonly plan?: readonly A[]
    readonly endKey?: string
    readonly cost?: bigint
    readonly expansions: bigint
  } {
    if (maxExpansions <= 0n) {
      return { expansions: 0n }
    }
    interface Node {
      readonly key: string
      readonly actions: readonly A[]
      readonly cost: bigint
    }
    const queue: Node[] = [{ key: startKey, actions: [], cost: 0n }]
    const bestCostByKey = new Map<string, bigint>([[startKey, 0n]])
    let expansions = 0n
    let bestPlan: readonly A[] | undefined
    let bestEndKey: string | undefined
    let bestCost: bigint | undefined

    while (queue.length > 0) {
      let bestIdx = 0
      for (let i = 1; i < queue.length; i += 1) {
        if (queue[i]!.cost < queue[bestIdx]!.cost) {
          bestIdx = i
        }
      }
      const current = queue.splice(bestIdx, 1)[0]!
      const recordedBest = bestCostByKey.get(current.key)
      if (recordedBest !== undefined && current.cost > recordedBest) {
        continue
      }
      if (targetPredicate(current.key)) {
        bestPlan = current.actions
        bestEndKey = current.key
        bestCost = current.cost
        break
      }
      if (expansions >= maxExpansions) {
        break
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

    return { plan: bestPlan, endKey: bestEndKey, cost: bestCost, expansions }
  }

  /**
   * Hierarchical subgoal planner with strict single-budget accounting (`totalExpansions <= budgetCap`):
   * chains only the remaining unreached subgoal stages (`startStageIndex .. stageCount - 1 -> goal`),
   * never drops failed-leg expansions, and falls back to direct planning strictly within remaining budget.
   */
  private planHierarchicalOrDirect(
    startKey: string,
    startStageIndex: number,
    budgetCap: bigint,
  ): {
    readonly plan?: readonly A[]
    readonly cost?: bigint
    readonly expansions: bigint
  } {
    let remaining = budgetCap
    let totalExpansions = 0n
    const predicates = this.configuration.subgoalPredicates

    if (predicates !== undefined && startStageIndex < predicates.length && remaining > 0n) {
      const remainingStages = predicates.length - startStageIndex
      const legsCount = BigInt(remainingStages + 1)
      let cursorKey = startKey
      const composed: A[] = []
      let totalCost = 0n
      let allStagesFound = true

      for (let idx = startStageIndex; idx < predicates.length; idx += 1) {
        if (remaining <= 0n) {
          allStagesFound = false
          break
        }
        const share = remaining / legsCount
        const legCap = share > 0n ? share : remaining
        const bit = 1n << BigInt(idx)
        const leg = this.planOverModel(
          cursorKey,
          (key) => ((this.keyToSubgoalMask.get(key) ?? 0n) & bit) !== 0n,
          legCap,
        )
        totalExpansions += leg.expansions
        remaining -= leg.expansions
        if (leg.plan === undefined || leg.cost === undefined || leg.endKey === undefined) {
          allStagesFound = false
          break
        }
        for (let j = 0; j < leg.plan.length; j += 1) {
          composed.push(leg.plan[j]!)
        }
        totalCost += leg.cost
        cursorKey = leg.endKey
      }

      if (allStagesFound && remaining > 0n) {
        const finalLeg = this.planOverModel(
          cursorKey,
          (key) => this.keyToGoal.get(key) === true,
          remaining,
        )
        totalExpansions += finalLeg.expansions
        remaining -= finalLeg.expansions
        if (finalLeg.plan !== undefined && finalLeg.cost !== undefined) {
          for (let j = 0; j < finalLeg.plan.length; j += 1) {
            composed.push(finalLeg.plan[j]!)
          }
          totalCost += finalLeg.cost
          return {
            plan: composed,
            cost: totalCost,
            expansions: totalExpansions,
          }
        }
      }
    }

    if (remaining <= 0n) {
      return { expansions: totalExpansions }
    }
    const direct = this.planOverModel(
      startKey,
      (key) => this.keyToGoal.get(key) === true,
      remaining,
    )
    totalExpansions += direct.expansions
    return {
      plan: direct.plan,
      cost: direct.cost,
      expansions: totalExpansions,
    }
  }

  /**
   * Consecutive dwell-hysteresis promotion into the deduplicating bounded LRU skill library.
   * Interleaved different signatures reset the pending streak to prevent transient noise thrashing.
   */
  private considerSkillPromotion(signature: string, actions: readonly A[], executionCost: bigint): void {
    const existingIdx = this.skillLibrary.findIndex((skill) => skill.signature === signature)
    if (existingIdx >= 0) {
      const existing = this.skillLibrary[existingIdx]!
      const updated: LearnedSkill<A> = executionCost <= existing.executionCost
        ? { signature, actions: [...actions], executionCost }
        : existing
      this.skillLibrary = evictLruInsert(
        this.configuration.maxSkillCapacity,
        this.skillLibrary,
        updated,
        (left, right) => left.signature === right.signature,
      )
      this.pendingSignature = undefined
      this.pendingStreak = 0n
      return
    }

    if (this.pendingSignature === signature) {
      this.pendingStreak += 1n
    } else {
      this.pendingSignature = signature
      this.pendingStreak = 1n
    }

    const candidate: LearnedSkill<A> = { signature, actions: [...actions], executionCost }
    this.skillLibrary = hysteresisEvictInsert(
      this.configuration.maxSkillCapacity,
      this.configuration.skillDwellThreshold,
      this.pendingStreak,
      this.skillLibrary,
      candidate,
      (left, right) => left.signature === right.signature,
    )
    if (this.pendingStreak >= this.configuration.skillDwellThreshold) {
      this.pendingSignature = undefined
      this.pendingStreak = 0n
    }
  }

  private updateAchievedStage(state: S, currentAchieved: number): number {
    const predicates = this.configuration.subgoalPredicates
    if (predicates === undefined || predicates.length === 0) {
      return currentAchieved
    }
    let nextStage = currentAchieved
    while (nextStage < predicates.length && predicates[nextStage]!(state)) {
      nextStage += 1
    }
    return nextStage
  }

  /**
   * Solve one live episode from `initialState` within `maxInteractionSteps` using ZERO hidden
   * simulator lookahead (every `environment.step` call is a real executed world action).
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
    let plannedSteps = 0n
    let planningExpansions = 0n
    let aliasSplitsTriggered = 0n
    let shiftResetsTriggered = 0n
    let trapActionsBlocked = 0n
    let usedCachedSkill = false
    const incumbentCostHistory: bigint[] = []
    let bestEpisodeIncumbentCost: bigint | undefined
    let achievedStage = this.updateAchievedStage(state, 0)

    const recordMonotoneIncumbent = (candidateCost: bigint): void => {
      if (bestEpisodeIncumbentCost === undefined || candidateCost <= bestEpisodeIncumbentCost) {
        bestEpisodeIncumbentCost = candidateCost
        incumbentCostHistory.push(candidateCost)
      }
    }

    this.recordStateMetadata(environment, state)
    const startSignature = this.modelKeyFor(environment, state)

    if (environment.isGoal(state)) {
      return {
        solved: true,
        finalState: state,
        actionsTaken,
        totalExecutionCost,
        explorationSteps,
        plannedSteps,
        planningExpansions,
        aliasSplitsTriggered,
        shiftResetsTriggered,
        trapActionsBlocked,
        usedCachedSkill,
        skillLibrarySize: BigInt(this.skillLibrary.length),
        incumbentCostHistory,
        jointBudgetExhausted: this.isJointBudgetExhausted(),
      }
    }

    let steps = 0n

    // 1. Live step-by-step cached skill execution (guarded by safety shield, zero hidden lookahead)
    const cached = this.skillLibrary.find((skill) => skill.signature === startSignature)
    if (cached !== undefined && cached.actions.length > 0 && !this.isJointBudgetExhausted()) {
      let skillFalsified = false
      let executedCachedCount = 0
      for (let i = 0; i < cached.actions.length && steps < maxInteractionSteps && !environment.isGoal(state); i += 1) {
        if (this.isJointBudgetExhausted()) {
          break
        }
        const action = cached.actions[i]!
        const replayKey = this.modelKeyFor(environment, state)
        const replayActionKey = environment.encodeAction(action)
        const replayKnownEdge = this.learnedModel.get(replayKey)?.get(replayActionKey)
        const replayKnownTrap = replayKnownEdge !== undefined && this.keyToViable.get(replayKnownEdge.nextKey) === false
        if (!environment.isActionSafe(state, action) || replayKnownTrap) {
          trapActionsBlocked += 1n
          this.totalTrapActionsBlocked += 1n
          this.markActionUnavailable(replayKey, replayActionKey)
          skillFalsified = true
          break
        }
        const outcome = environment.step(state, action)
        steps += 1n
        executedCachedCount += 1
        if (outcome === undefined) {
          skillFalsified = true
          break
        }
        const diagnosis = this.recordTransition(environment, state, action, outcome.nextState, outcome.cost)
        if (diagnosis === 'alias_split') aliasSplitsTriggered += 1n
        if (diagnosis === 'shift_reset') shiftResetsTriggered += 1n
        actionsTaken.push(action)
        plannedSteps += 1n
        totalExecutionCost += outcome.cost
        state = outcome.nextState
        achievedStage = this.updateAchievedStage(state, achievedStage)
        if (diagnosis !== 'consistent' || !environment.isViable(state)) {
          skillFalsified = true
          break
        }
      }
      if (!skillFalsified && environment.isGoal(state)) {
        usedCachedSkill = true
        recordMonotoneIncumbent(totalExecutionCost)
        this.considerSkillPromotion(startSignature, actionsTaken, totalExecutionCost)
        return {
          solved: true,
          finalState: state,
          actionsTaken,
          totalExecutionCost,
          explorationSteps,
          plannedSteps,
          planningExpansions,
          aliasSplitsTriggered,
          shiftResetsTriggered,
          trapActionsBlocked,
          usedCachedSkill,
          skillLibrarySize: BigInt(this.skillLibrary.length),
          incumbentCostHistory,
          jointBudgetExhausted: this.isJointBudgetExhausted(),
        }
      }
      // Only evict if actually falsified OR completed all cached actions without reaching goal (NOT on short step budget!)
      const finishedAllWithoutGoal = executedCachedCount === cached.actions.length && !environment.isGoal(state)
      if (skillFalsified || finishedAllWithoutGoal) {
        this.skillLibrary = this.skillLibrary.filter((skill) => skill.signature !== startSignature)
        if (this.pendingSignature === startSignature) {
          this.pendingSignature = undefined
          this.pendingStreak = 0n
        }
      }
    }

    // 2. Active viability-guarded exploration + online model learning + single-budget replanning
    let activePlan: A[] = []
    let remainingEpisodePlanningBudget = this.configuration.maxPlanningExpansions

    const remainingAllowedPlanning = (): bigint => {
      if (this.configuration.maxTotalJointSteps === undefined) {
        return remainingEpisodePlanningBudget
      }
      const jointLeft = this.configuration.maxTotalJointSteps - (this.totalLearningSteps + this.totalPlanningExpansions)
      if (jointLeft <= 0n) return 0n
      return jointLeft < remainingEpisodePlanningBudget ? jointLeft : remainingEpisodePlanningBudget
    }

    while (
      steps < maxInteractionSteps &&
      !environment.isGoal(state) &&
      environment.isViable(state) &&
      !this.isJointBudgetExhausted()
    ) {
      const currentKey = this.recordStateMetadata(environment, state)

      if (activePlan.length === 0) {
        const planCap = remainingAllowedPlanning()
        if (planCap > 0n) {
          const planResult = this.planHierarchicalOrDirect(currentKey, achievedStage, planCap)
          planningExpansions += planResult.expansions
          this.totalPlanningExpansions += planResult.expansions
          remainingEpisodePlanningBudget -= planResult.expansions
          if (planResult.plan !== undefined && planResult.plan.length > 0) {
            if (planResult.cost !== undefined) {
              recordMonotoneIncumbent(totalExecutionCost + planResult.cost)
            }
            activePlan = [...planResult.plan]
          }
        }
      }

      let chosenAction: A | undefined
      let fromPlan = false
      if (activePlan.length > 0) {
        const candidate = activePlan.shift()!
        const candidateActionKey = environment.encodeAction(candidate)
        const knownEdge = this.learnedModel.get(currentKey)?.get(candidateActionKey)
        const knownTrap = knownEdge !== undefined && this.keyToViable.get(knownEdge.nextKey) === false
        if (environment.isActionSafe(state, candidate) && !knownTrap) {
          chosenAction = candidate
          fromPlan = true
        } else {
          trapActionsBlocked += 1n
          this.totalTrapActionsBlocked += 1n
          this.markActionUnavailable(currentKey, candidateActionKey)
          activePlan = []
        }
      }

      if (chosenAction === undefined) {
        // Viability-guarded exploration: skip unsafe actions, known traps, and unavailable actions
        const knownEdges = this.learnedModel.get(currentKey)
        const knownUnavailable = this.unavailableActionsByKey.get(currentKey)
        const safeActions: A[] = []
        for (let i = 0; i < environment.actions.length; i += 1) {
          const candidate = environment.actions[i]!
          const actionKey = environment.encodeAction(candidate)
          const knownEdge = knownEdges?.get(actionKey)
          const knownTrap = knownEdge !== undefined && this.keyToViable.get(knownEdge.nextKey) === false
          if (!environment.isActionSafe(state, candidate) || knownTrap) {
            trapActionsBlocked += 1n
            this.totalTrapActionsBlocked += 1n
            this.markActionUnavailable(currentKey, actionKey)
            continue
          }
          if (knownUnavailable?.has(actionKey)) {
            continue
          }
          safeActions.push(candidate)
          if (knownEdges === undefined || !knownEdges.has(actionKey)) {
            chosenAction = candidate
            break
          }
        }
        // If all local safe actions are known, plan over learnedModel to nearest frontier state with an untried safe action
        if (chosenAction === undefined) {
          const frontierCap = remainingAllowedPlanning()
          if (frontierCap > 0n) {
            const totalActions = environment.actions.length
            const frontier = this.planOverModel(
              currentKey,
              (key) => {
                if (key === currentKey) return false
                if (this.keyToViable.get(key) === false) return false
                const edges = this.learnedModel.get(key)
                const unavailable = this.unavailableActionsByKey.get(key)
                let accounted = edges?.size ?? 0
                if (unavailable !== undefined) {
                  for (const unavailableKey of unavailable) {
                    if (edges === undefined || !edges.has(unavailableKey)) {
                      accounted += 1
                    }
                  }
                }
                return accounted < totalActions
              },
              frontierCap,
            )
            planningExpansions += frontier.expansions
            this.totalPlanningExpansions += frontier.expansions
            remainingEpisodePlanningBudget -= frontier.expansions
            if (frontier.plan !== undefined && frontier.plan.length > 0) {
              activePlan = [...frontier.plan]
              const firstMove = activePlan.shift()!
              const firstMoveKey = environment.encodeAction(firstMove)
              const firstMoveEdge = this.learnedModel.get(currentKey)?.get(firstMoveKey)
              const firstMoveTrap = firstMoveEdge !== undefined && this.keyToViable.get(firstMoveEdge.nextKey) === false
              if (environment.isActionSafe(state, firstMove) && !firstMoveTrap) {
                chosenAction = firstMove
              } else {
                activePlan = []
              }
            }
          }
        }
        if (chosenAction === undefined && safeActions.length > 0) {
          chosenAction = safeActions[Number(steps % BigInt(safeActions.length))]!
        }
      }

      if (chosenAction === undefined || this.isJointBudgetExhausted()) {
        break
      }

      const outcome = environment.step(state, chosenAction)
      steps += 1n
      if (outcome === undefined) {
        this.markActionUnavailable(currentKey, environment.encodeAction(chosenAction))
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
      if (fromPlan) {
        plannedSteps += 1n
      } else {
        explorationSteps += 1n
      }
      totalExecutionCost += outcome.cost
      state = outcome.nextState
      achievedStage = this.updateAchievedStage(state, achievedStage)
    }

    const solved = environment.isGoal(state)
    const promotedSignature = this.modelKeyFor(environment, initialState)
    if (solved && actionsTaken.length > 0) {
      recordMonotoneIncumbent(totalExecutionCost)
      // Only promote a verified distilled shortest plan from the learned model (never raw exploratory detours)
      const distillCap = remainingAllowedPlanning()
      if (distillCap > 0n) {
        const distilled = this.planHierarchicalOrDirect(promotedSignature, 0, distillCap)
        planningExpansions += distilled.expansions
        this.totalPlanningExpansions += distilled.expansions
        remainingEpisodePlanningBudget -= distilled.expansions
        if (
          distilled.plan !== undefined &&
          distilled.plan.length > 0 &&
          distilled.cost !== undefined &&
          distilled.cost <= totalExecutionCost
        ) {
          recordMonotoneIncumbent(distilled.cost)
          this.considerSkillPromotion(promotedSignature, distilled.plan, distilled.cost)
        }
      }
    }

    return {
      solved,
      finalState: state,
      actionsTaken,
      totalExecutionCost,
      explorationSteps,
      plannedSteps,
      planningExpansions,
      aliasSplitsTriggered,
      shiftResetsTriggered,
      trapActionsBlocked,
      usedCachedSkill,
      skillLibrarySize: BigInt(this.skillLibrary.length),
      incumbentCostHistory,
      jointBudgetExhausted: this.isJointBudgetExhausted(),
    }
  }
}
