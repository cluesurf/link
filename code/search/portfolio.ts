/**
 * Pure-discrete Universal 9-tuple problem contract, 100% step-metered deterministic
 * 7-solver portfolio (BFS, Dijkstra, A*, Bidirectional with Missing-Gap extraction,
 * Beam, AND-OR Recursive Decomposition, and genuine Phase-Resumed Discrete Levin
 * Universal Search), independent solution verification, exact admissibility auditing,
 * and ExactRatio SolverScheduler using integer UCB exploration.
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point numbers and zero transcendental functions.
 * - Zero random numbers or stochastic generators.
 * - Zero wall-clock timing gates.
 */

import {
  BinaryMinHeap,
  type DiscreteCost,
  type ExactRatio,
  INF_COST,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  bigintIntLog2Ceil,
  bigintIntLog2Floor,
  bigintSqrtFloor,
  costAdd,
  costCmp,
  costEq,
  costLe,
  costLt,
  costMonus,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioGt,
  ratioLt,
  ratioMul,
} from '../base/minimal-kernel'

export interface ResourceBudget {
  readonly operations: bigint
  readonly memoryUnits: bigint
  readonly interactions: bigint
}

export interface ResourceUsage {
  readonly operations: bigint
  readonly memoryUnits: bigint
  readonly interactions: bigint
}

export interface VerificationVerdict {
  readonly valid: boolean
  readonly reason?: string
}

export interface CandidateSolution<S, A> {
  readonly states: readonly S[]
  readonly actions: readonly A[]
  readonly totalCost: DiscreteCost
}

export interface PredecessorStep<S, A> {
  readonly prevState: S
  readonly action: A
  readonly cost: DiscreteCost
}

export interface StateSpaceSpec<S> {
  readonly keyOf: (state: S) => string
  readonly enumerate?: () => readonly S[]
  readonly estimateMemoryUnits?: (state: S) => bigint
}

/**
 * Universal 9-tuple discrete problem contract P = (S, b, G, A, T, C, J, B, V).
 */
export interface UniversalProblem<S, A> {
  readonly states: StateSpaceSpec<S>
  readonly initial: S
  readonly isGoal: (state: S) => boolean
  readonly operators: (state: S) => readonly A[]
  readonly transition: (state: S, action: A) => S | null
  readonly constraints: readonly ((state: S) => boolean)[]
  readonly cost: (state: S, action: A, nextState: S) => DiscreteCost
  readonly budget: ResourceBudget
  readonly verify: (solution: CandidateSolution<S, A>) => VerificationVerdict
  readonly predecessors?: (state: S) => readonly PredecessorStep<S, A>[]
  readonly goalStates?: readonly S[]
  readonly actionKey?: (action: A) => string
}

export type SolverName =
  | 'bfs'
  | 'dijkstra'
  | 'a_star'
  | 'bidirectional'
  | 'beam'
  | 'and_or_recursive'
  | 'levin_enumeration'

export type UnresolvedReason =
  | 'budget_exhausted'
  | 'unreachable'
  | 'verification_failed'

export interface AdmissibilityViolation {
  readonly stateKey: string
  readonly heuristicValue: DiscreteCost
  readonly trueRemainingCost: DiscreteCost
  readonly excess: DiscreteCost
}

export interface ChildBudgetAllocation {
  readonly depth: bigint
  readonly parentOperations: bigint
  readonly childOperations: bigint
  readonly parentInteractions: bigint
  readonly childInteractions: bigint
}

export interface MissingGap {
  readonly forwardFrontier: readonly string[]
  readonly backwardFrontier: readonly string[]
  readonly closestPair: readonly [string, string] | null
  readonly closestPairDistance: DiscreteCost | null
  readonly forwardVisitedCount: bigint
  readonly backwardVisitedCount: bigint
}

export type LevinProgramAst =
  | { readonly kind: 'prim'; readonly opIndex: number }
  | { readonly kind: 'seq'; readonly first: LevinProgramAst; readonly second: LevinProgramAst }
  | { readonly kind: 'loop'; readonly body: LevinProgramAst }
  | { readonly kind: 'repeat'; readonly count: bigint; readonly body: LevinProgramAst }

export interface LevinLibraryMacro {
  readonly name: string
  readonly program: LevinProgramAst
}

export interface LevinProgramTrace {
  readonly phase: bigint
  readonly descriptionLength: bigint
  readonly stepQuota: bigint
  readonly stepsExecuted: bigint
  readonly opsExecuted: bigint
  readonly programsEnumerated: bigint
  readonly programSummary: string
  readonly maxBudgetDlAtRuntime: bigint
}

export interface SolverResult<S, A> {
  readonly solver: SolverName
  readonly status: 'solved' | 'unresolved'
  readonly unresolvedReason: UnresolvedReason | null
  readonly verificationFailureReason?: string
  readonly states: readonly S[]
  readonly actions: readonly A[]
  readonly totalCost: DiscreteCost
  readonly stepCount: bigint
  readonly usage: ResourceUsage
  readonly budgetExhaustedBy?: keyof ResourceBudget
  readonly cyclesSkipped: bigint
  readonly admissibilityViolations?: readonly AdmissibilityViolation[]
  readonly childBudgetAllocations?: readonly ChildBudgetAllocation[]
  readonly missingGap?: MissingGap
  readonly levinTrace?: LevinProgramTrace
}

export type DiscreteHeuristicSource =
  | { readonly distance: (from: string, to: string) => DiscreteCost }
  | { readonly lowerBound: (from: string, to: string) => DiscreteCost }

export interface AStarOptions<S> {
  readonly heuristic: (state: S) => DiscreteCost
  readonly exactCostToGoal?: (state: S) => DiscreteCost
}

export interface BidirectionalOptions<S, A> {
  readonly goalStates?: readonly S[]
  readonly predecessors?: (state: S) => readonly PredecessorStep<S, A>[]
  /** Optional discrete quasimetric used to rank the closest gap pair when frontiers fail to meet. */
  readonly gapDistance?: (fromKey: string, toKey: string) => DiscreteCost
}

export interface BeamOptions<S> {
  readonly beamWidth?: bigint
  readonly heuristic?: (state: S) => DiscreteCost
  readonly maxDepth?: bigint
}

export interface AndOrRecursiveOptions<S> {
  /** Returns an ordered list of candidate OR-midpoints m (return [] for base case). */
  readonly decompose?: (start: S, goal: S, depth: bigint) => readonly S[]
  /** Single-midpoint generator H(s, g) -> m | null. */
  readonly decomposeSingle?: (start: S, goal: S, depth: bigint) => S | null
  readonly goalState?: S
  readonly maxDepth?: bigint
  /** Strictly rational decay factor in (0, 1); defaults to 3/4. */
  readonly childBudgetDecay?: ExactRatio
}

export interface LevinOptions<A> {
  /** Explicit fixed global action alphabet; when omitted, primitives index problem.operators(s)[opIndex]. */
  readonly actionAlphabet?: readonly A[]
  /** Explicit primitive branching bound M; defaults to problem.operators(problem.initial).length. */
  readonly maxBranching?: number
  /** Optional reusable macro library L lowering conditional description length DL_L(p*). */
  readonly libraryMacros?: readonly LevinLibraryMacro[]
  /** Maximum Levin phase P (enumerates programs with DL(p) <= P); defaults to 22n. */
  readonly maxPhase?: bigint
  /** Maximum finite repeat(k, body) bound k considered during enumeration; defaults to 32n. */
  readonly maxRepeatCount?: bigint
  /** Halt a program immediately if it revisits a state in its own execution trace; defaults to true. */
  readonly haltOnCycle?: boolean
}

export interface SolverAttemptRecord {
  readonly featureKey: string
  readonly solver: SolverName
  readonly success: boolean
  readonly operations: bigint
  readonly cost: DiscreteCost
}

export interface SolverStats {
  readonly solver: SolverName
  readonly attempts: bigint
  readonly successes: bigint
  readonly successRate: ExactRatio
  readonly meanOperations: ExactRatio
  readonly meanCost: ExactRatio
  readonly meanUtility: ExactRatio
}

export interface SolverSelection {
  readonly solver: SolverName
  /** Exact rational UCB score; null denotes unbounded exploration priority for an unseen solver. */
  readonly score: ExactRatio | null
  readonly distribution: Readonly<Record<SolverName, ExactRatio>>
  readonly reason: 'explored_unseen' | 'ucb_empirical'
}

export interface SolverSchedulerOptions {
  readonly solvers?: readonly SolverName[]
  readonly explorationWeight?: ExactRatio
  readonly operationScale?: bigint
  readonly costScale?: bigint
  readonly operationWeight?: ExactRatio
  readonly costWeight?: ExactRatio
  readonly priorPseudoCount?: ExactRatio
}

const ALL_SOLVERS: readonly SolverName[] = [
  'bfs',
  'dijkstra',
  'a_star',
  'bidirectional',
  'beam',
  'and_or_recursive',
  'levin_enumeration',
]

function lexCmp(a: string, b: string): number {
  return a < b ? -1 : a > b ? 1 : 0
}

function minBigInt(a: bigint, b: bigint): bigint {
  return a < b ? a : b
}

function validateBudget(budget: ResourceBudget): void {
  if (budget.operations < 0n) {
    throw new Error(`Invalid budget.operations: ${budget.operations.toString()}`)
  }
  if (budget.memoryUnits < 0n) {
    throw new Error(`Invalid budget.memoryUnits: ${budget.memoryUnits.toString()}`)
  }
  if (budget.interactions < 0n) {
    throw new Error(`Invalid budget.interactions: ${budget.interactions.toString()}`)
  }
}

class ResourceTracker {
  private operations = 0n
  private interactions = 0n
  private memoryUnits = 0n
  private peakMemoryUnits = 0n
  private exhausted: keyof ResourceBudget | null = null

  constructor(
    readonly budget: ResourceBudget,
    private readonly parent: ResourceTracker | null = null,
  ) {
    validateBudget(budget)
  }

  get exhaustedBy(): keyof ResourceBudget | null {
    if (this.exhausted !== null) {
      return this.exhausted
    }
    return this.parent?.exhaustedBy ?? null
  }

  get isExhausted(): boolean {
    return this.exhaustedBy !== null
  }

  remainingOperations(): bigint {
    const local = this.budget.operations > this.operations ? this.budget.operations - this.operations : 0n
    if (this.parent === null) {
      return local
    }
    return minBigInt(local, this.parent.remainingOperations())
  }

  remainingInteractions(): bigint {
    const local =
      this.budget.interactions > this.interactions ? this.budget.interactions - this.interactions : 0n
    if (this.parent === null) {
      return local
    }
    return minBigInt(local, this.parent.remainingInteractions())
  }

  remainingMemoryUnits(): bigint {
    const local =
      this.budget.memoryUnits > this.peakMemoryUnits
        ? this.budget.memoryUnits - this.peakMemoryUnits
        : 0n
    if (this.parent === null) {
      return local
    }
    return minBigInt(local, this.parent.remainingMemoryUnits())
  }

  consumeOperation(count = 1n): boolean {
    if (this.isExhausted) {
      return false
    }
    if (this.operations + count > this.budget.operations) {
      this.exhausted = 'operations'
      return false
    }
    if (this.parent !== null && !this.parent.consumeOperation(count)) {
      return false
    }
    this.operations += count
    return true
  }

  consumeInteraction(count = 1n): boolean {
    if (this.isExhausted) {
      return false
    }
    if (this.interactions + count > this.budget.interactions) {
      this.exhausted = 'interactions'
      return false
    }
    if (this.parent !== null && !this.parent.consumeInteraction(count)) {
      return false
    }
    this.interactions += count
    return true
  }

  allocateMemory(units: bigint): boolean {
    if (this.isExhausted) {
      return false
    }
    const nextMem = this.memoryUnits + units
    if (nextMem > this.budget.memoryUnits) {
      this.exhausted = 'memoryUnits'
      return false
    }
    if (this.parent !== null && !this.parent.allocateMemory(units)) {
      return false
    }
    this.memoryUnits = nextMem
    if (nextMem > this.peakMemoryUnits) {
      this.peakMemoryUnits = nextMem
    }
    return true
  }

  createChild(childBudget: ResourceBudget): ResourceTracker {
    return new ResourceTracker(childBudget, this)
  }

  snapshot(): ResourceUsage {
    return {
      operations: this.operations,
      memoryUnits: this.peakMemoryUnits,
      interactions: this.interactions,
    }
  }
}

function estimateStateMemoryUnits<S, A>(
  problem: UniversalProblem<S, A>,
  state: S,
  key: string,
): bigint {
  if (problem.states.estimateMemoryUnits !== undefined) {
    const est = problem.states.estimateMemoryUnits(state)
    return est > 1n ? est : 1n
  }
  return BigInt(key.length) + 8n
}

function satisfiesConstraints<S, A>(problem: UniversalProblem<S, A>, state: S): boolean {
  for (const predicate of problem.constraints) {
    if (!predicate(state)) {
      return false
    }
  }
  return true
}

function validateStepCost(cost: DiscreteCost): DiscreteCost {
  if (!isFiniteCost(cost) || cost.value < 0n) {
    throw new Error(
      `Step cost must be finite and non-negative, received ${isFiniteCost(cost) ? cost.value.toString() : 'inf'}`,
    )
  }
  return cost
}

interface ParentLink<S, A> {
  readonly prevKey: string
  readonly state: S
  readonly action: A
  readonly cost: DiscreteCost
}

function reconstructFromParents<S, A>(
  startState: S,
  goalKey: string,
  parentMap: ReadonlyMap<string, ParentLink<S, A>>,
): CandidateSolution<S, A> {
  const states: S[] = []
  const actions: A[] = []
  let totalCost: DiscreteCost = ZERO_COST
  let curKey = goalKey

  while (true) {
    const link = parentMap.get(curKey)
    if (link === undefined) {
      break
    }
    states.push(link.state)
    actions.push(link.action)
    totalCost = costAdd(totalCost, link.cost)
    curKey = link.prevKey
  }
  states.push(startState)
  states.reverse()
  actions.reverse()
  return { states, actions, totalCost }
}

function unresolvedResult<S, A>(
  solver: SolverName,
  reason: UnresolvedReason,
  tracker: ResourceTracker,
  cyclesSkipped: bigint,
  extras: {
    verificationFailureReason?: string
    admissibilityViolations?: readonly AdmissibilityViolation[]
    childBudgetAllocations?: readonly ChildBudgetAllocation[]
    missingGap?: MissingGap
    levinTrace?: LevinProgramTrace
  } = {},
): SolverResult<S, A> {
  return {
    solver,
    status: 'unresolved',
    unresolvedReason: reason,
    verificationFailureReason: extras.verificationFailureReason,
    states: [],
    actions: [],
    totalCost: INF_COST,
    stepCount: -1n,
    usage: tracker.snapshot(),
    budgetExhaustedBy: reason === 'budget_exhausted' ? (tracker.exhaustedBy ?? 'operations') : undefined,
    cyclesSkipped,
    admissibilityViolations: extras.admissibilityViolations,
    childBudgetAllocations: extras.childBudgetAllocations,
    missingGap: extras.missingGap,
    levinTrace: extras.levinTrace,
  }
}

function finalizeVerifiedSolution<S, A>(
  solver: SolverName,
  problem: UniversalProblem<S, A>,
  candidate: CandidateSolution<S, A>,
  tracker: ResourceTracker,
  cyclesSkipped: bigint,
  extras: {
    admissibilityViolations?: readonly AdmissibilityViolation[]
    childBudgetAllocations?: readonly ChildBudgetAllocation[]
    levinTrace?: LevinProgramTrace
  } = {},
): SolverResult<S, A> {
  const verdict = problem.verify(candidate)
  if (!verdict.valid) {
    return unresolvedResult(solver, 'verification_failed', tracker, cyclesSkipped, {
      verificationFailureReason: verdict.reason ?? 'Independent verifier rejected candidate solution',
      admissibilityViolations: extras.admissibilityViolations,
      childBudgetAllocations: extras.childBudgetAllocations,
      levinTrace: extras.levinTrace,
    })
  }
  return {
    solver,
    status: 'solved',
    unresolvedReason: null,
    states: candidate.states,
    actions: candidate.actions,
    totalCost: candidate.totalCost,
    stepCount: BigInt(candidate.actions.length),
    usage: tracker.snapshot(),
    cyclesSkipped,
    admissibilityViolations: extras.admissibilityViolations,
    childBudgetAllocations: extras.childBudgetAllocations,
    levinTrace: extras.levinTrace,
  }
}

/**
 * Adapts any discrete quasimetric (TropicalPotentialQuasimetric, ExactDiscreteQuasimetric,
 * or TropicalLandmarkQuasimetric) directly into a pure DiscreteCost A* heuristic.
 */
export function createQuasimetricHeuristic<S>(
  quasimetric: DiscreteHeuristicSource,
  keyOf: (state: S) => string,
  goalKey: string,
): (state: S) => DiscreteCost {
  if ('distance' in quasimetric) {
    return (state: S): DiscreteCost => quasimetric.distance(keyOf(state), goalKey)
  }
  return (state: S): DiscreteCost => quasimetric.lowerBound(keyOf(state), goalKey)
}

// ---------------------------------------------------------------------------
// Solver 1: Pure-Discrete Breadth-First Search
// ---------------------------------------------------------------------------

export function solveBfs<S, A>(problem: UniversalProblem<S, A>): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0n

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('bfs', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult('bfs', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'bfs',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      tracker,
      cyclesSkipped,
    )
  }

  const visited = new Set<string>([startKey])
  const parent = new Map<string, ParentLink<S, A>>()
  const queue: { readonly state: S; readonly key: string }[] = [
    { state: problem.initial, key: startKey },
  ]
  let head = 0

  while (head < queue.length) {
    if (!tracker.consumeOperation()) {
      return unresolvedResult('bfs', 'budget_exhausted', tracker, cyclesSkipped)
    }
    const cur = queue[head]
    head += 1
    if (cur === undefined) {
      break
    }

    for (const action of problem.operators(cur.state)) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('bfs', 'budget_exhausted', tracker, cyclesSkipped)
      }
      const next = problem.transition(cur.state, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (visited.has(nextKey)) {
        cyclesSkipped += 1n
        continue
      }
      const stepCost = validateStepCost(problem.cost(cur.state, action, next))
      if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))) {
        return unresolvedResult('bfs', 'budget_exhausted', tracker, cyclesSkipped)
      }
      visited.add(nextKey)
      parent.set(nextKey, { prevKey: cur.key, state: next, action, cost: stepCost })
      if (problem.isGoal(next)) {
        const candidate = reconstructFromParents(problem.initial, nextKey, parent)
        return finalizeVerifiedSolution('bfs', problem, candidate, tracker, cyclesSkipped)
      }
      queue.push({ state: next, key: nextKey })
    }
  }

  return unresolvedResult('bfs', 'unreachable', tracker, cyclesSkipped)
}

// ---------------------------------------------------------------------------
// Solver 2: Pure-Discrete Dijkstra / Uniform-Cost Search (BinaryMinHeap)
// ---------------------------------------------------------------------------

export function solveDijkstra<S, A>(problem: UniversalProblem<S, A>): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0n

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('dijkstra', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'dijkstra',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      tracker,
      cyclesSkipped,
    )
  }

  interface DijkstraEntry {
    readonly state: S
    readonly key: string
    readonly g: DiscreteCost
    readonly goalRank: number
  }

  const heap = new BinaryMinHeap<DijkstraEntry>((a, b) => {
    const cmp = costCmp(a.g, b.g)
    if (cmp !== 0) {
      return cmp
    }
    if (a.goalRank !== b.goalRank) {
      return a.goalRank - b.goalRank
    }
    return lexCmp(a.key, b.key)
  })
  const gScore = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
  const parent = new Map<string, ParentLink<S, A>>()
  const closed = new Set<string>()

  heap.push({ state: problem.initial, key: startKey, g: ZERO_COST, goalRank: 1 })

  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    if (closed.has(cur.key)) {
      continue
    }
    const bestG = gScore.get(cur.key)
    if (bestG !== undefined && costLt(bestG, cur.g)) {
      continue
    }

    if (problem.isGoal(cur.state)) {
      const candidate = reconstructFromParents(problem.initial, cur.key, parent)
      return finalizeVerifiedSolution('dijkstra', problem, candidate, tracker, cyclesSkipped)
    }

    if (!tracker.consumeOperation()) {
      return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
    }
    closed.add(cur.key)

    for (const action of problem.operators(cur.state)) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
      }
      const next = problem.transition(cur.state, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (closed.has(nextKey)) {
        cyclesSkipped += 1n
        continue
      }
      const stepCost = validateStepCost(problem.cost(cur.state, action, next))
      const nextG = costAdd(cur.g, stepCost)
      const prevG = gScore.get(nextKey)
      if (prevG === undefined || costLt(nextG, prevG)) {
        if (
          prevG === undefined &&
          !tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))
        ) {
          return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
        }
        gScore.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: cur.key, state: next, action, cost: stepCost })
        heap.push({
          state: next,
          key: nextKey,
          g: nextG,
          goalRank: problem.isGoal(next) ? 0 : 1,
        })
      } else {
        cyclesSkipped += 1n
      }
    }
  }

  return unresolvedResult('dijkstra', 'unreachable', tracker, cyclesSkipped)
}

// ---------------------------------------------------------------------------
// Solver 3: Pure-Discrete A* with Exact DiscreteCost Admissibility Auditor
// ---------------------------------------------------------------------------

function collectExploredSubgraphBounds(
  goalKey: string,
  reverseEdges: ReadonlyMap<string, readonly { readonly fromKey: string; readonly cost: DiscreteCost }[]>,
): Map<string, DiscreteCost> {
  const dist = new Map<string, DiscreteCost>([[goalKey, ZERO_COST]])
  const heap = new BinaryMinHeap<{ readonly key: string; readonly d: DiscreteCost }>((a, b) => {
    const cmp = costCmp(a.d, b.d)
    return cmp !== 0 ? cmp : lexCmp(a.key, b.key)
  })
  const settled = new Set<string>()
  heap.push({ key: goalKey, d: ZERO_COST })

  while (!heap.isEmpty()) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    if (settled.has(top.key)) {
      continue
    }
    settled.add(top.key)
    const incoming = reverseEdges.get(top.key)
    if (incoming === undefined) {
      continue
    }
    for (const edge of incoming) {
      if (settled.has(edge.fromKey)) {
        continue
      }
      const cand = costAdd(top.d, edge.cost)
      const prev = dist.get(edge.fromKey)
      if (prev === undefined || costLt(cand, prev)) {
        dist.set(edge.fromKey, cand)
        heap.push({ key: edge.fromKey, d: cand })
      }
    }
  }
  return dist
}

export function solveAStar<S, A>(
  problem: UniversalProblem<S, A>,
  options: AStarOptions<S>,
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0n

  const evaluatedH = new Map<string, DiscreteCost>()
  const violationByState = new Map<string, AdmissibilityViolation>()
  const reverseExplored = new Map<string, { readonly fromKey: string; readonly cost: DiscreteCost }[]>()

  const recordViolation = (stateKey: string, hVal: DiscreteCost, trueBound: DiscreteCost): void => {
    if (costLt(trueBound, hVal)) {
      const excess = costMonus(hVal, trueBound)
      const existing = violationByState.get(stateKey)
      if (existing === undefined || costLt(existing.excess, excess)) {
        violationByState.set(stateKey, {
          stateKey,
          heuristicValue: hVal,
          trueRemainingCost: trueBound,
          excess,
        })
      }
    }
  }

  const evalHeuristic = (state: S, key: string): DiscreteCost => {
    const cached = evaluatedH.get(key)
    if (cached !== undefined) {
      return cached
    }
    const hVal = options.heuristic(state)
    if (isFiniteCost(hVal) && hVal.value < 0n) {
      throw new Error(`A* heuristic must be non-negative for state ${key}`)
    }
    evaluatedH.set(key, hVal)
    if (options.exactCostToGoal !== undefined) {
      const exact = options.exactCostToGoal(state)
      if (isFiniteCost(exact)) {
        recordViolation(key, hVal, exact)
      }
    }
    return hVal
  }

  const sortedViolations = (): readonly AdmissibilityViolation[] => {
    return [...violationByState.values()].sort((a, b) => {
      const cmp = costCmp(b.excess, a.excess)
      return cmp !== 0 ? cmp : lexCmp(a.stateKey, b.stateKey)
    })
  }

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('a_star', 'unreachable', tracker, cyclesSkipped, {
      admissibilityViolations: sortedViolations(),
    })
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
      admissibilityViolations: sortedViolations(),
    })
  }

  const startH = evalHeuristic(problem.initial, startKey)
  if (problem.isGoal(problem.initial)) {
    recordViolation(startKey, startH, ZERO_COST)
    return finalizeVerifiedSolution(
      'a_star',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      tracker,
      cyclesSkipped,
      { admissibilityViolations: sortedViolations() },
    )
  }

  interface AStarEntry {
    readonly state: S
    readonly key: string
    readonly g: DiscreteCost
    readonly f: DiscreteCost
  }

  const heap = new BinaryMinHeap<AStarEntry>((a, b) => {
    const fCmp = costCmp(a.f, b.f)
    if (fCmp !== 0) {
      return fCmp
    }
    const gCmp = costCmp(a.g, b.g)
    if (gCmp !== 0) {
      return gCmp
    }
    return lexCmp(a.key, b.key)
  })
  const gScore = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
  const parent = new Map<string, ParentLink<S, A>>()
  const closed = new Set<string>()

  heap.push({ state: problem.initial, key: startKey, g: ZERO_COST, f: startH })

  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    const bestG = gScore.get(cur.key)
    if (bestG !== undefined && costLt(bestG, cur.g)) {
      continue
    }

    if (problem.isGoal(cur.state)) {
      const curH = evalHeuristic(cur.state, cur.key)
      recordViolation(cur.key, curH, ZERO_COST)
      const candidate = reconstructFromParents(problem.initial, cur.key, parent)

      let cumCost: DiscreteCost = ZERO_COST
      for (let i = 0; i < candidate.states.length; i += 1) {
        const st = candidate.states[i]
        if (st === undefined) {
          continue
        }
        const stKey = problem.states.keyOf(st)
        const hVal = evalHeuristic(st, stKey)
        const remaining = costMonus(candidate.totalCost, cumCost)
        recordViolation(stKey, hVal, remaining)
        if (i + 1 < candidate.states.length) {
          const nextSt = candidate.states[i + 1]
          const act = candidate.actions[i]
          if (nextSt !== undefined && act !== undefined) {
            cumCost = costAdd(cumCost, problem.cost(st, act, nextSt))
          }
        }
      }

      const reverseBounds = collectExploredSubgraphBounds(cur.key, reverseExplored)
      for (const [stKey, ub] of reverseBounds.entries()) {
        const hVal = evaluatedH.get(stKey)
        if (hVal !== undefined) {
          recordViolation(stKey, hVal, ub)
        }
      }

      return finalizeVerifiedSolution('a_star', problem, candidate, tracker, cyclesSkipped, {
        admissibilityViolations: sortedViolations(),
      })
    }

    if (!tracker.consumeOperation()) {
      return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
        admissibilityViolations: sortedViolations(),
      })
    }
    closed.add(cur.key)

    for (const action of problem.operators(cur.state)) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
          admissibilityViolations: sortedViolations(),
        })
      }
      const next = problem.transition(cur.state, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      const stepCost = validateStepCost(problem.cost(cur.state, action, next))

      let revList = reverseExplored.get(nextKey)
      if (revList === undefined) {
        revList = []
        reverseExplored.set(nextKey, revList)
      }
      revList.push({ fromKey: cur.key, cost: stepCost })

      const nextG = costAdd(cur.g, stepCost)
      const prevG = gScore.get(nextKey)
      if (prevG === undefined || costLt(nextG, prevG)) {
        if (
          prevG === undefined &&
          !tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))
        ) {
          return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
            admissibilityViolations: sortedViolations(),
          })
        }
        gScore.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: cur.key, state: next, action, cost: stepCost })
        if (closed.has(nextKey)) {
          closed.delete(nextKey)
        }
        const hVal = evalHeuristic(next, nextKey)
        heap.push({ state: next, key: nextKey, g: nextG, f: costAdd(nextG, hVal) })
      } else {
        if (options.exactCostToGoal !== undefined) {
          evalHeuristic(next, nextKey)
        }
        cyclesSkipped += 1n
      }
    }
  }

  return unresolvedResult('a_star', 'unreachable', tracker, cyclesSkipped, {
    admissibilityViolations: sortedViolations(),
  })
}

// ---------------------------------------------------------------------------
// Solver 4: Pure-Discrete Bidirectional Dijkstra with Missing-Gap Extraction
// ---------------------------------------------------------------------------

function extractMissingGap(
  gFwd: ReadonlyMap<string, DiscreteCost>,
  fwdClosed: ReadonlySet<string>,
  gBwd: ReadonlyMap<string, DiscreteCost>,
  bwdClosed: ReadonlySet<string>,
  gapDistance?: (fromKey: string, toKey: string) => DiscreteCost,
): MissingGap {
  const openFwd = [...gFwd.keys()].filter(k => !fwdClosed.has(k)).sort()
  const openBwd = [...gBwd.keys()].filter(k => !bwdClosed.has(k)).sort()
  const forwardFrontier = openFwd.length > 0 ? openFwd : [...gFwd.keys()].sort()
  const backwardFrontier = openBwd.length > 0 ? openBwd : [...gBwd.keys()].sort()

  let closestPair: readonly [string, string] | null = null
  let closestPairDistance: DiscreteCost | null = null

  if (forwardFrontier.length > 0 && backwardFrontier.length > 0) {
    if (gapDistance !== undefined) {
      for (const fKey of forwardFrontier) {
        for (const bKey of backwardFrontier) {
          const d = gapDistance(fKey, bKey)
          if (closestPair === null || closestPairDistance === null || costLt(d, closestPairDistance)) {
            closestPair = [fKey, bKey]
            closestPairDistance = d
          }
        }
      }
    } else {
      const fFirst = forwardFrontier[0]
      const bFirst = backwardFrontier[0]
      if (fFirst !== undefined && bFirst !== undefined) {
        closestPair = [fFirst, bFirst]
        closestPairDistance = null
      }
    }
  }

  return {
    forwardFrontier: Object.freeze(forwardFrontier),
    backwardFrontier: Object.freeze(backwardFrontier),
    closestPair,
    closestPairDistance,
    forwardVisitedCount: BigInt(gFwd.size),
    backwardVisitedCount: BigInt(gBwd.size),
  }
}

export function solveBidirectional<S, A>(
  problem: UniversalProblem<S, A>,
  options: BidirectionalOptions<S, A> = {},
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0n

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('bidirectional', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'bidirectional',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      tracker,
      cyclesSkipped,
    )
  }

  let goalStates: readonly S[] | undefined = options.goalStates ?? problem.goalStates
  let predecessorFn: ((state: S) => readonly PredecessorStep<S, A>[]) | undefined =
    options.predecessors ?? problem.predecessors

  if (
    (goalStates === undefined || predecessorFn === undefined) &&
    problem.states.enumerate !== undefined
  ) {
    const allStates = problem.states.enumerate()
    const foundGoals: S[] = []
    const revMap = new Map<string, PredecessorStep<S, A>[]>()

    for (const s of allStates) {
      if (!satisfiesConstraints(problem, s)) {
        continue
      }
      if (goalStates === undefined && problem.isGoal(s)) {
        foundGoals.push(s)
      }
      if (predecessorFn === undefined) {
        if (!tracker.consumeOperation()) {
          return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
        }
        for (const act of problem.operators(s)) {
          if (!tracker.consumeInteraction()) {
            return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
          }
          const next = problem.transition(s, act)
          if (next === null || !satisfiesConstraints(problem, next)) {
            continue
          }
          const nk = problem.states.keyOf(next)
          const stepCost = validateStepCost(problem.cost(s, act, next))
          let list = revMap.get(nk)
          if (list === undefined) {
            list = []
            revMap.set(nk, list)
          }
          list.push({ prevState: s, action: act, cost: stepCost })
        }
      }
    }
    if (goalStates === undefined) {
      goalStates = foundGoals
    }
    if (predecessorFn === undefined) {
      predecessorFn = (state: S): readonly PredecessorStep<S, A>[] =>
        revMap.get(problem.states.keyOf(state)) ?? []
    }
  }

  if (goalStates === undefined || goalStates.length === 0 || predecessorFn === undefined) {
    return unresolvedResult('bidirectional', 'unreachable', tracker, cyclesSkipped)
  }

  interface BidirEntry {
    readonly state: S
    readonly key: string
    readonly g: DiscreteCost
  }

  const cmpEntry = (a: BidirEntry, b: BidirEntry): number => {
    const cmp = costCmp(a.g, b.g)
    return cmp !== 0 ? cmp : lexCmp(a.key, b.key)
  }

  const fwdHeap = new BinaryMinHeap<BidirEntry>(cmpEntry)
  const bwdHeap = new BinaryMinHeap<BidirEntry>(cmpEntry)
  const gFwd = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
  const gBwd = new Map<string, DiscreteCost>()
  const fwdClosed = new Set<string>()
  const bwdClosed = new Set<string>()
  const fwdParent = new Map<string, ParentLink<S, A>>()
  const bwdChild = new Map<
    string,
    { readonly nextKey: string; readonly nextState: S; readonly action: A; readonly cost: DiscreteCost }
  >()

  fwdHeap.push({ state: problem.initial, key: startKey, g: ZERO_COST })

  let bestMeetCost: DiscreteCost = INF_COST
  let bestMeetKey: string | null = null

  for (const gState of goalStates) {
    if (!satisfiesConstraints(problem, gState)) {
      continue
    }
    const gk = problem.states.keyOf(gState)
    if (gBwd.has(gk)) {
      continue
    }
    if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, gState, gk))) {
      return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
        missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
      })
    }
    gBwd.set(gk, ZERO_COST)
    bwdHeap.push({ state: gState, key: gk, g: ZERO_COST })
    if (gk === startKey) {
      bestMeetCost = ZERO_COST
      bestMeetKey = startKey
    }
  }

  const updateMeet = (key: string): void => {
    const f = gFwd.get(key)
    const b = gBwd.get(key)
    if (f !== undefined && b !== undefined) {
      const total = costAdd(f, b)
      if (
        costLt(total, bestMeetCost) ||
        (costEq(total, bestMeetCost) && (bestMeetKey === null || key < bestMeetKey))
      ) {
        bestMeetCost = total
        bestMeetKey = key
      }
    }
  }

  while (!fwdHeap.isEmpty() && !bwdHeap.isEmpty()) {
    const topF = fwdHeap.peek()
    const topB = bwdHeap.peek()
    if (topF === undefined || topB === undefined) {
      break
    }
    if (bestMeetKey !== null && costLe(bestMeetCost, costAdd(topF.g, topB.g))) {
      break
    }

    const expandForward = costLe(topF.g, topB.g)
    if (expandForward) {
      const cur = fwdHeap.pop()
      if (cur === undefined) {
        break
      }
      if (fwdClosed.has(cur.key)) {
        continue
      }
      if (!tracker.consumeOperation()) {
        return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
          missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
        })
      }
      fwdClosed.add(cur.key)
      updateMeet(cur.key)

      for (const action of problem.operators(cur.state)) {
        if (!tracker.consumeInteraction()) {
          return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
            missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
          })
        }
        const next = problem.transition(cur.state, action)
        if (next === null || !satisfiesConstraints(problem, next)) {
          continue
        }
        const nextKey = problem.states.keyOf(next)
        if (fwdClosed.has(nextKey)) {
          cyclesSkipped += 1n
          continue
        }
        const stepCost = validateStepCost(problem.cost(cur.state, action, next))
        const nextG = costAdd(cur.g, stepCost)
        const prevG = gFwd.get(nextKey)
        if (prevG === undefined || costLt(nextG, prevG)) {
          if (
            prevG === undefined &&
            !tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))
          ) {
            return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
              missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
            })
          }
          gFwd.set(nextKey, nextG)
          fwdParent.set(nextKey, { prevKey: cur.key, state: next, action, cost: stepCost })
          fwdHeap.push({ state: next, key: nextKey, g: nextG })
          updateMeet(nextKey)
        } else {
          cyclesSkipped += 1n
        }
      }
    } else {
      const cur = bwdHeap.pop()
      if (cur === undefined) {
        break
      }
      if (bwdClosed.has(cur.key)) {
        continue
      }
      if (!tracker.consumeOperation()) {
        return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
          missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
        })
      }
      bwdClosed.add(cur.key)
      updateMeet(cur.key)

      if (!tracker.consumeInteraction()) {
        return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
          missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
        })
      }
      const preds = predecessorFn(cur.state)
      for (const pred of preds) {
        if (!satisfiesConstraints(problem, pred.prevState)) {
          continue
        }
        const prevKey = problem.states.keyOf(pred.prevState)
        if (bwdClosed.has(prevKey)) {
          cyclesSkipped += 1n
          continue
        }
        const stepCost = validateStepCost(pred.cost)
        const nextG = costAdd(cur.g, stepCost)
        const oldG = gBwd.get(prevKey)
        if (oldG === undefined || costLt(nextG, oldG)) {
          if (
            oldG === undefined &&
            !tracker.allocateMemory(estimateStateMemoryUnits(problem, pred.prevState, prevKey))
          ) {
            return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped, {
              missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
            })
          }
          gBwd.set(prevKey, nextG)
          bwdChild.set(prevKey, {
            nextKey: cur.key,
            nextState: cur.state,
            action: pred.action,
            cost: stepCost,
          })
          bwdHeap.push({ state: pred.prevState, key: prevKey, g: nextG })
          updateMeet(prevKey)
        } else {
          cyclesSkipped += 1n
        }
      }
    }
  }

  if (bestMeetKey === null) {
    return unresolvedResult('bidirectional', 'unreachable', tracker, cyclesSkipped, {
      missingGap: extractMissingGap(gFwd, fwdClosed, gBwd, bwdClosed, options.gapDistance),
    })
  }

  const left = reconstructFromParents(problem.initial, bestMeetKey, fwdParent)
  const rightStates: S[] = []
  const rightActions: A[] = []
  let rightCost: DiscreteCost = ZERO_COST
  let curKey = bestMeetKey
  while (true) {
    const link = bwdChild.get(curKey)
    if (link === undefined) {
      break
    }
    rightActions.push(link.action)
    rightStates.push(link.nextState)
    rightCost = costAdd(rightCost, link.cost)
    curKey = link.nextKey
  }

  const candidate: CandidateSolution<S, A> = {
    states: [...left.states, ...rightStates],
    actions: [...left.actions, ...rightActions],
    totalCost: costAdd(left.totalCost, rightCost),
  }
  return finalizeVerifiedSolution('bidirectional', problem, candidate, tracker, cyclesSkipped)
}

// ---------------------------------------------------------------------------
// Solver 5: Pure-Discrete Beam Search
// ---------------------------------------------------------------------------

export function solveBeam<S, A>(
  problem: UniversalProblem<S, A>,
  options: BeamOptions<S> = {},
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  const beamWidth = options.beamWidth ?? 8n
  if (beamWidth < 1n) {
    throw new Error(`beamWidth must be >= 1, received ${beamWidth.toString()}`)
  }
  const heuristic = options.heuristic ?? (() => ZERO_COST)
  const maxDepth = options.maxDepth ?? 1000n
  let cyclesSkipped = 0n

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('beam', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult('beam', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'beam',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      tracker,
      cyclesSkipped,
    )
  }

  interface BeamNode {
    readonly state: S
    readonly key: string
    readonly g: DiscreteCost
    readonly score: DiscreteCost
  }

  const bestSeenG = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
  const parent = new Map<string, ParentLink<S, A>>()
  let beam: BeamNode[] = [
    { state: problem.initial, key: startKey, g: ZERO_COST, score: heuristic(problem.initial) },
  ]

  for (let depth = 0n; depth < maxDepth && beam.length > 0; depth += 1n) {
    const nextLayerMap = new Map<string, BeamNode>()
    let bestGoalKey: string | null = null
    let bestGoalCost: DiscreteCost = INF_COST

    for (const node of beam) {
      if (!tracker.consumeOperation()) {
        return unresolvedResult('beam', 'budget_exhausted', tracker, cyclesSkipped)
      }
      for (const action of problem.operators(node.state)) {
        if (!tracker.consumeInteraction()) {
          return unresolvedResult('beam', 'budget_exhausted', tracker, cyclesSkipped)
        }
        const next = problem.transition(node.state, action)
        if (next === null || !satisfiesConstraints(problem, next)) {
          continue
        }
        const nextKey = problem.states.keyOf(next)
        const stepCost = validateStepCost(problem.cost(node.state, action, next))
        const nextG = costAdd(node.g, stepCost)
        const prevG = bestSeenG.get(nextKey)
        if (prevG !== undefined && !costLt(nextG, prevG)) {
          cyclesSkipped += 1n
          continue
        }
        if (
          prevG === undefined &&
          !tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))
        ) {
          return unresolvedResult('beam', 'budget_exhausted', tracker, cyclesSkipped)
        }
        bestSeenG.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: node.key, state: next, action, cost: stepCost })

        if (problem.isGoal(next)) {
          if (
            costLt(nextG, bestGoalCost) ||
            (costEq(nextG, bestGoalCost) && (bestGoalKey === null || nextKey < bestGoalKey))
          ) {
            bestGoalCost = nextG
            bestGoalKey = nextKey
          }
          continue
        }

        const hVal = heuristic(next)
        if (isFiniteCost(hVal) && hVal.value < 0n) {
          throw new Error(`Beam heuristic must be non-negative for state ${nextKey}`)
        }
        const candNode: BeamNode = { state: next, key: nextKey, g: nextG, score: costAdd(nextG, hVal) }
        const existing = nextLayerMap.get(nextKey)
        if (existing === undefined || costLt(candNode.g, existing.g)) {
          nextLayerMap.set(nextKey, candNode)
        }
      }
    }

    if (bestGoalKey !== null) {
      const candidate = reconstructFromParents(problem.initial, bestGoalKey, parent)
      return finalizeVerifiedSolution('beam', problem, candidate, tracker, cyclesSkipped)
    }

    const candidates = [...nextLayerMap.values()]
    candidates.sort((a, b) => {
      const sCmp = costCmp(a.score, b.score)
      if (sCmp !== 0) {
        return sCmp
      }
      const gCmp = costCmp(a.g, b.g)
      if (gCmp !== 0) {
        return gCmp
      }
      return lexCmp(a.key, b.key)
    })
    const keepCount =
      BigInt(candidates.length) < beamWidth ? candidates.length : Number(beamWidth)
    beam = candidates.slice(0, keepCount)
  }

  return unresolvedResult('beam', 'unreachable', tracker, cyclesSkipped)
}

// ---------------------------------------------------------------------------
// Solver 6: Pure-Discrete AND-OR Recursive Subgoal Decomposition
// ---------------------------------------------------------------------------

type LocalSubResult<S, A> =
  | { readonly kind: 'solved'; readonly solution: CandidateSolution<S, A> }
  | { readonly kind: 'budget_exhausted' }
  | { readonly kind: 'unreachable' }

function runBoundedLocalDijkstra<S, A>(
  problem: UniversalProblem<S, A>,
  start: S,
  goalKey: string,
  tracker: ResourceTracker,
  cyclesCounter: { count: bigint },
): LocalSubResult<S, A> {
  const startKey = problem.states.keyOf(start)
  if (startKey === goalKey) {
    return { kind: 'solved', solution: { states: [start], actions: [], totalCost: ZERO_COST } }
  }

  interface LocalEntry {
    readonly state: S
    readonly key: string
    readonly g: DiscreteCost
    readonly goalRank: number
  }

  const heap = new BinaryMinHeap<LocalEntry>((a, b) => {
    const cmp = costCmp(a.g, b.g)
    if (cmp !== 0) {
      return cmp
    }
    if (a.goalRank !== b.goalRank) {
      return a.goalRank - b.goalRank
    }
    return lexCmp(a.key, b.key)
  })
  const gScore = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
  const parent = new Map<string, ParentLink<S, A>>()
  const closed = new Set<string>()
  heap.push({ state: start, key: startKey, g: ZERO_COST, goalRank: 1 })

  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    if (closed.has(cur.key)) {
      continue
    }
    if (cur.key === goalKey) {
      return { kind: 'solved', solution: reconstructFromParents(start, goalKey, parent) }
    }
    if (!tracker.consumeOperation()) {
      return { kind: 'budget_exhausted' }
    }
    closed.add(cur.key)

    for (const action of problem.operators(cur.state)) {
      if (!tracker.consumeInteraction()) {
        return { kind: 'budget_exhausted' }
      }
      const next = problem.transition(cur.state, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (closed.has(nextKey)) {
        cyclesCounter.count += 1n
        continue
      }
      const stepCost = validateStepCost(problem.cost(cur.state, action, next))
      const nextG = costAdd(cur.g, stepCost)
      const prevG = gScore.get(nextKey)
      if (prevG === undefined || costLt(nextG, prevG)) {
        if (
          prevG === undefined &&
          !tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))
        ) {
          return { kind: 'budget_exhausted' }
        }
        gScore.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: cur.key, state: next, action, cost: stepCost })
        heap.push({
          state: next,
          key: nextKey,
          g: nextG,
          goalRank: nextKey === goalKey ? 0 : 1,
        })
      } else {
        cyclesCounter.count += 1n
      }
    }
  }

  return { kind: 'unreachable' }
}

export function solveAndOrDecomposition<S, A>(
  problem: UniversalProblem<S, A>,
  options: AndOrRecursiveOptions<S>,
): SolverResult<S, A> {
  const rootTracker = new ResourceTracker(problem.budget)
  const maxDepth = options.maxDepth ?? 16n
  const decay = options.childBudgetDecay ?? makeRatio(3n, 4n)
  if (!ratioGt(decay, ZERO_RATIO) || !ratioLt(decay, ONE_RATIO)) {
    throw new Error(`childBudgetDecay must lie strictly in (0, 1)`)
  }

  const cyclesCounter = { count: 0n }
  const activePairs = new Set<string>()
  const childBudgetAllocations: ChildBudgetAllocation[] = []

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('and_or_recursive', 'unreachable', rootTracker, cyclesCounter.count, {
      childBudgetAllocations,
    })
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!rootTracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult(
      'and_or_recursive',
      'budget_exhausted',
      rootTracker,
      cyclesCounter.count,
      { childBudgetAllocations },
    )
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'and_or_recursive',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      rootTracker,
      cyclesCounter.count,
      { childBudgetAllocations },
    )
  }

  let targetGoal: S | undefined = options.goalState ?? problem.goalStates?.[0]
  if (targetGoal === undefined && problem.states.enumerate !== undefined) {
    for (const st of problem.states.enumerate()) {
      if (satisfiesConstraints(problem, st) && problem.isGoal(st)) {
        targetGoal = st
        break
      }
    }
  }
  if (targetGoal === undefined || !satisfiesConstraints(problem, targetGoal)) {
    return unresolvedResult('and_or_recursive', 'unreachable', rootTracker, cyclesCounter.count, {
      childBudgetAllocations,
    })
  }

  const decayStrictly = (parentVal: bigint, remainingVal: bigint): bigint => {
    if (parentVal <= 0n || remainingVal <= 0n) {
      return 0n
    }
    const scaled = (parentVal * decay.num) / decay.den
    const strictCap = scaled < parentVal ? scaled : parentVal - 1n
    return minBigInt(remainingVal, strictCap)
  }

  const computeStrictChildBudget = (scope: ResourceTracker): ResourceBudget => ({
    operations: decayStrictly(scope.budget.operations, scope.remainingOperations()),
    interactions: decayStrictly(scope.budget.interactions, scope.remainingInteractions()),
    memoryUnits: decayStrictly(scope.budget.memoryUnits, scope.remainingMemoryUnits()),
  })

  const recurse = (
    start: S,
    goal: S,
    depth: bigint,
    scope: ResourceTracker,
  ): LocalSubResult<S, A> => {
    const sKey = problem.states.keyOf(start)
    const gKey = problem.states.keyOf(goal)
    if (sKey === gKey) {
      return { kind: 'solved', solution: { states: [start], actions: [], totalCost: ZERO_COST } }
    }

    const pairKey = `${sKey}=>${gKey}`
    if (activePairs.has(pairKey)) {
      cyclesCounter.count += 1n
      return { kind: 'unreachable' }
    }

    activePairs.add(pairKey)
    try {
      let sawBudgetExhausted = false

      if (depth < maxDepth) {
        if (!scope.consumeOperation()) {
          return { kind: 'budget_exhausted' }
        }
        let rawList: readonly S[] = []
        if (options.decompose !== undefined) {
          rawList = options.decompose(start, goal, depth)
        } else if (options.decomposeSingle !== undefined) {
          const single = options.decomposeSingle(start, goal, depth)
          rawList = single === null ? [] : [single]
        }

        const validMidpoints: S[] = []
        const seenMidKeys = new Set<string>()
        for (const mid of rawList) {
          const mKey = problem.states.keyOf(mid)
          if (
            mKey === sKey ||
            mKey === gKey ||
            seenMidKeys.has(mKey) ||
            !satisfiesConstraints(problem, mid) ||
            activePairs.has(`${sKey}=>${mKey}`) ||
            activePairs.has(`${mKey}=>${gKey}`)
          ) {
            cyclesCounter.count += 1n
            continue
          }
          seenMidKeys.add(mKey)
          validMidpoints.push(mid)
        }

        for (const mid of validMidpoints) {
          const leftBudget = computeStrictChildBudget(scope)
          childBudgetAllocations.push({
            depth: depth + 1n,
            parentOperations: scope.budget.operations,
            childOperations: leftBudget.operations,
            parentInteractions: scope.budget.interactions,
            childInteractions: leftBudget.interactions,
          })
          if (leftBudget.operations <= 0n || leftBudget.interactions <= 0n) {
            sawBudgetExhausted = true
            continue
          }

          const leftScope = scope.createChild(leftBudget)
          const leftRes = recurse(start, mid, depth + 1n, leftScope)
          if (leftRes.kind === 'budget_exhausted') {
            sawBudgetExhausted = true
            if (rootTracker.isExhausted) {
              return { kind: 'budget_exhausted' }
            }
            continue
          }
          if (leftRes.kind !== 'solved') {
            continue
          }

          const rightBudget = computeStrictChildBudget(scope)
          childBudgetAllocations.push({
            depth: depth + 1n,
            parentOperations: scope.budget.operations,
            childOperations: rightBudget.operations,
            parentInteractions: scope.budget.interactions,
            childInteractions: rightBudget.interactions,
          })
          if (rightBudget.operations <= 0n || rightBudget.interactions <= 0n) {
            sawBudgetExhausted = true
            continue
          }

          const rightScope = scope.createChild(rightBudget)
          const rightRes = recurse(mid, goal, depth + 1n, rightScope)
          if (rightRes.kind === 'budget_exhausted') {
            sawBudgetExhausted = true
            if (rootTracker.isExhausted) {
              return { kind: 'budget_exhausted' }
            }
            continue
          }
          if (rightRes.kind === 'solved') {
            return {
              kind: 'solved',
              solution: {
                states: [...leftRes.solution.states, ...rightRes.solution.states.slice(1)],
                actions: [...leftRes.solution.actions, ...rightRes.solution.actions],
                totalCost: costAdd(leftRes.solution.totalCost, rightRes.solution.totalCost),
              },
            }
          }
        }
      }

      if (rootTracker.isExhausted) {
        return { kind: 'budget_exhausted' }
      }

      const baseRes = runBoundedLocalDijkstra(problem, start, gKey, scope, cyclesCounter)
      if (baseRes.kind === 'solved') {
        return baseRes
      }
      if (baseRes.kind === 'budget_exhausted' || sawBudgetExhausted) {
        return { kind: 'budget_exhausted' }
      }
      return { kind: 'unreachable' }
    } finally {
      activePairs.delete(pairKey)
    }
  }

  const finalRes = recurse(problem.initial, targetGoal, 0n, rootTracker)
  if (finalRes.kind === 'solved') {
    return finalizeVerifiedSolution(
      'and_or_recursive',
      problem,
      finalRes.solution,
      rootTracker,
      cyclesCounter.count,
      { childBudgetAllocations },
    )
  }
  return unresolvedResult('and_or_recursive', finalRes.kind, rootTracker, cyclesCounter.count, {
    childBudgetAllocations,
  })
}

// ---------------------------------------------------------------------------
// Solver 7: Real Phase-Resumed Discrete Levin Universal Search
// ---------------------------------------------------------------------------

/** Exact prefix-free Elias-gamma bit length for positive integer n >= 1: 2 * floor(log2(n)) + 1. */
export function eliasGammaBits(n: bigint): bigint {
  if (n < 1n) {
    throw new Error(`eliasGammaBits requires positive integer >= 1, received ${n.toString()}`)
  }
  return 2n * bigintIntLog2Floor(n) + 1n
}

function symbolCodeBits(symbolCount: number): bigint {
  if (!Number.isInteger(symbolCount) || symbolCount < 1) {
    throw new Error(`Levin symbolCount must be a positive integer, received ${symbolCount}`)
  }
  return symbolCount <= 1 ? 1n : bigintIntLog2Ceil(BigInt(symbolCount))
}

/**
 * Exact prefix-free integer description length DL(p) for the LevinProgramAst grammar:
 *   - Tag '0'   (1 bit): prim(opIndex)        -> DL = 1 + ceil(log2(M))
 *   - Tag '10'  (2 bits): seq(first, second)  -> DL = 2 + DL(first) + DL(second)
 *   - Tag '110' (3 bits): loop(body)          -> DL = 3 + DL(body)
 *   - Tag '111' (3 bits): repeat(count, body) -> DL = 3 + eliasGamma(count - 1) + DL(body)
 *
 * Kraft sum over all finite programs in this grammar satisfies sum 2^{-DL(p)} < 1 strictly.
 */
export function levinProgramDescriptionLength(
  prog: LevinProgramAst,
  symbolCount: number,
): bigint {
  const symBits = symbolCodeBits(symbolCount)
  const measure = (node: LevinProgramAst): bigint => {
    switch (node.kind) {
      case 'prim':
        return 1n + symBits
      case 'seq':
        return 2n + measure(node.first) + measure(node.second)
      case 'loop':
        return 3n + measure(node.body)
      case 'repeat':
        if (node.count < 2n) {
          throw new Error(`repeat count must be >= 2, received ${node.count.toString()}`)
        }
        return 3n + eliasGammaBits(node.count - 1n) + measure(node.body)
    }
  }
  return measure(prog)
}

export function formatLevinProgram(prog: LevinProgramAst): string {
  switch (prog.kind) {
    case 'prim':
      return `op(${prog.opIndex})`
    case 'seq':
      return `seq(${formatLevinProgram(prog.first)}, ${formatLevinProgram(prog.second)})`
    case 'loop':
      return `loop(${formatLevinProgram(prog.body)})`
    case 'repeat':
      return `repeat(${prog.count.toString()}, ${formatLevinProgram(prog.body)})`
  }
}

/**
 * Computes exact floor(log2(B / t)) - 1 — the strict Levin universal search regime bound
 * accounting for cumulative phase overhead 2 * t * 2^{DL(p*)} <= B:
 *   DL(p*) <= floor(log2(B / t(p*))) - 1.
 * Returns -1n when B < 2 * t or t <= 0n.
 */
export function levinMaxDescriptionLength(
  budgetOperations: bigint,
  runtimeSteps: bigint,
): bigint {
  if (runtimeSteps <= 0n || budgetOperations < 2n * runtimeSteps) {
    return -1n
  }
  return bigintIntLog2Floor(budgetOperations / runtimeSteps) - 1n
}

/**
 * Deterministic 3-color DFS acyclicity verifier for Levin library macros.
 * Throws fail-closed if any direct or mutual macro recursion cycle exists.
 */
export function validateAcyclicLevinMacros(
  libraryMacros: readonly { readonly name: string; readonly program: LevinProgramAst }[],
  baseOpCount: number,
): void {
  const m = libraryMacros.length
  if (m === 0) {
    return
  }
  const collectDeps = (node: LevinProgramAst, out: Set<number>): void => {
    switch (node.kind) {
      case 'prim': {
        const idx = node.opIndex - baseOpCount
        if (idx >= 0 && idx < m) {
          out.add(idx)
        }
        return
      }
      case 'seq':
        collectDeps(node.first, out)
        collectDeps(node.second, out)
        return
      case 'loop':
      case 'repeat':
        collectDeps(node.body, out)
        return
    }
  }

  const adj: number[][] = Array.from({ length: m }, (_, i) => {
    const deps = new Set<number>()
    collectDeps(libraryMacros[i]!.program, deps)
    return [...deps].sort((a, b) => a - b)
  })

  // 0 = unvisited, 1 = visiting, 2 = visited
  const color = new Int8Array(m)
  const dfs = (u: number): void => {
    color[u] = 1
    for (const v of adj[u] ?? []) {
      if (color[v] === 1) {
        const uName = libraryMacros[u]?.name ?? `macro_${u}`
        const vName = libraryMacros[v]?.name ?? `macro_${v}`
        throw new Error(`Cyclic Levin library macro detected: '${uName}' -> '${vName}'`)
      }
      if (color[v] === 0) {
        dfs(v)
      }
    }
    color[u] = 2
  }

  for (let i = 0; i < m; i += 1) {
    if (color[i] === 0) {
      dfs(i)
    }
  }
}

/**
 * Verifies Kraft's inequality sum_{p} 2^{-DL(p)} <= 1 in exact ExactRatio arithmetic
 * across any finite collection of distinct programs in the Levin grammar.
 */
export function verifyLevinGrammarKraft(
  programs: readonly LevinProgramAst[],
  symbolCount: number,
): { readonly passed: boolean; readonly kraftSum: ExactRatio; readonly programCount: bigint } {
  const seen = new Set<string>()
  let kraftSum: ExactRatio = ZERO_RATIO

  for (const p of programs) {
    const key = formatLevinProgram(p)
    if (seen.has(key)) {
      continue
    }
    seen.add(key)
    const dl = levinProgramDescriptionLength(p, symbolCount)
    const weight = makeRatio(1n, 1n << dl)
    kraftSum = ratioAdd(kraftSum, weight)
  }

  return {
    passed: ratioCmp(kraftSum, ONE_RATIO) <= 0,
    kraftSum,
    programCount: BigInt(seen.size),
  }
}

function buildLevinBucketForDl(
  dl: bigint,
  symbolCount: number,
  maxRepeatCount: bigint,
  buckets: ReadonlyMap<bigint, readonly LevinProgramAst[]>,
): readonly LevinProgramAst[] {
  const symBits = symbolCodeBits(symbolCount)
  const primDl = 1n + symBits
  const out: LevinProgramAst[] = []

  // 1. Primitive symbols: DL = 1 + symBits
  if (dl === primDl) {
    for (let opIndex = 0; opIndex < symbolCount; opIndex += 1) {
      out.push({ kind: 'prim', opIndex })
    }
  }

  // 2. Unbounded loop(body): DL = 3 + DL(body), excluding redundant loop(loop(x))
  const loopBodyDl = dl - 3n
  if (loopBodyDl >= primDl) {
    for (const body of buckets.get(loopBodyDl) ?? []) {
      if (body.kind !== 'loop') {
        out.push({ kind: 'loop', body })
      }
    }
  }

  // 3. Bounded repeat(count, body): DL = 3 + eliasGamma(count - 1) + DL(body), count >= 2
  for (let count = 2n; count <= maxRepeatCount; count += 1n) {
    const countBits = eliasGammaBits(count - 1n)
    const bodyDl = dl - 3n - countBits
    if (bodyDl < primDl) {
      break
    }
    for (const body of buckets.get(bodyDl) ?? []) {
      if (body.kind !== 'loop') {
        out.push({ kind: 'repeat', count, body })
      }
    }
  }

  // 4. Sequential composition seq(first, second): DL = 2 + DL(first) + DL(second)
  const seqRem = dl - 2n
  for (let leftDl = primDl; leftDl <= seqRem - primDl; leftDl += 1n) {
    const rightDl = seqRem - leftDl
    const lefts = buckets.get(leftDl)
    const rights = buckets.get(rightDl)
    if (lefts === undefined || rights === undefined) {
      continue
    }
    for (const first of lefts) {
      for (const second of rights) {
        out.push({ kind: 'seq', first, second })
      }
    }
  }

  return out
}

/** Deterministically enumerates all LevinProgramAst programs with DL(p) <= maxDl grouped by DL. */
export function enumerateLevinProgramsByDl(
  maxDl: bigint,
  symbolCount: number,
  maxRepeatCount = 32n,
): Map<bigint, readonly LevinProgramAst[]> {
  const buckets = new Map<bigint, readonly LevinProgramAst[]>()
  for (let dl = 1n; dl <= maxDl; dl += 1n) {
    const list = buildLevinBucketForDl(dl, symbolCount, maxRepeatCount, buckets)
    if (list.length > 0) {
      buckets.set(dl, list)
    }
  }
  return buckets
}

type LevinVmFrame =
  | { readonly kind: 'ast'; readonly node: LevinProgramAst }
  | { readonly kind: 'repeat_rem'; readonly remaining: bigint; readonly body: LevinProgramAst }
  | { readonly kind: 'loop_body'; readonly body: LevinProgramAst }

interface LevinVmState<S, A> {
  readonly program: LevinProgramAst
  readonly dl: bigint
  state: S
  key: string
  readonly states: S[]
  readonly actions: A[]
  readonly visitedKeys: Set<string>
  totalCost: DiscreteCost
  readonly stack: LevinVmFrame[]
  peakStackDepth: number
  stepsExecuted: bigint
  opsExecuted: bigint
  halted: boolean
}

/**
 * Genuine time-sliced, phase-resumed Discrete Levin Universal Search:
 * In phase P = 1, 2, ..., enumerates prefix-free programs p with DL(p) <= P in
 * deterministic ascending DL order and runs each non-halted program up to cumulative
 * AST operation quota 2^(P - DL(p)) (strictly metered against ResourceBudget, zero
 * re-execution waste across phases). Enforces the exact DL(p*) <= floor(log2(B / t(p*))) - 1
 * regime in consistent AST operation units while tracking primitive transitions separately.
 */
export function solveLevinEnumeration<S, A>(
  problem: UniversalProblem<S, A>,
  options: LevinOptions<A> = {},
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0n

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('levin_enumeration', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, problem.initial, startKey))) {
    return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'levin_enumeration',
      problem,
      { states: [problem.initial], actions: [], totalCost: ZERO_COST },
      tracker,
      cyclesSkipped,
      {
        levinTrace: {
          phase: 0n,
          descriptionLength: 0n,
          stepQuota: 1n,
          stepsExecuted: 0n,
          opsExecuted: 0n,
          programsEnumerated: 0n,
          programSummary: 'id',
          maxBudgetDlAtRuntime: 0n,
        },
      },
    )
  }

  const initialOps = problem.operators(problem.initial)
  const baseOpCount =
    options.actionAlphabet !== undefined
      ? options.actionAlphabet.length
      : options.maxBranching !== undefined
        ? options.maxBranching
        : initialOps.length
  const libraryMacros = options.libraryMacros ?? []
  validateAcyclicLevinMacros(libraryMacros, baseOpCount)
  const symbolCount = baseOpCount + libraryMacros.length

  if (symbolCount === 0) {
    return unresolvedResult('levin_enumeration', 'unreachable', tracker, cyclesSkipped)
  }

  const maxPhase = options.maxPhase ?? 22n
  const maxRepeatCount = options.maxRepeatCount ?? 32n
  const haltOnCycle = options.haltOnCycle ?? true

  const buckets = new Map<bigint, readonly LevinProgramAst[]>()
  const activeVms: LevinVmState<S, A>[] = []
  let programsEnumerated = 0n

  type StepOutcome = 'stepped' | 'halted' | 'goal' | 'budget_exhausted'

  const chargeVmStackGrowth = (vm: LevinVmState<S, A>): boolean => {
    if (vm.stack.length > vm.peakStackDepth) {
      const delta = BigInt(vm.stack.length - vm.peakStackDepth)
      vm.peakStackDepth = vm.stack.length
      if (!tracker.allocateMemory(delta)) {
        return false
      }
    }
    return true
  }

  const executeOneVmStep = (vm: LevinVmState<S, A>): StepOutcome => {
    if (vm.stack.length === 0) {
      vm.halted = true
      return 'halted'
    }
    const frame = vm.stack.pop()
    if (frame === undefined) {
      vm.halted = true
      return 'halted'
    }
    // Unbypassable operation metering on EVERY AST frame pop (seq/loop/repeat/macro/prim)
    if (!tracker.consumeOperation()) {
      return 'budget_exhausted'
    }
    vm.opsExecuted += 1n

    if (frame.kind === 'repeat_rem') {
      if (frame.remaining > 1n) {
        vm.stack.push({ kind: 'repeat_rem', remaining: frame.remaining - 1n, body: frame.body })
      }
      if (frame.remaining > 0n) {
        vm.stack.push({ kind: 'ast', node: frame.body })
        if (!chargeVmStackGrowth(vm)) {
          return 'budget_exhausted'
        }
      }
      if (vm.stack.length === 0) {
        vm.halted = true
        return 'halted'
      }
      return 'stepped'
    }
    if (frame.kind === 'loop_body') {
      vm.stack.push({ kind: 'loop_body', body: frame.body })
      vm.stack.push({ kind: 'ast', node: frame.body })
      if (!chargeVmStackGrowth(vm)) {
        return 'budget_exhausted'
      }
      return 'stepped'
    }

    const node = frame.node
    if (node.kind === 'seq') {
      vm.stack.push({ kind: 'ast', node: node.second })
      vm.stack.push({ kind: 'ast', node: node.first })
      if (!chargeVmStackGrowth(vm)) {
        return 'budget_exhausted'
      }
      return 'stepped'
    }
    if (node.kind === 'repeat') {
      if (node.count > 1n) {
        vm.stack.push({ kind: 'repeat_rem', remaining: node.count - 1n, body: node.body })
      }
      if (node.count > 0n) {
        vm.stack.push({ kind: 'ast', node: node.body })
        if (!chargeVmStackGrowth(vm)) {
          return 'budget_exhausted'
        }
      }
      if (vm.stack.length === 0) {
        vm.halted = true
        return 'halted'
      }
      return 'stepped'
    }
    if (node.kind === 'loop') {
      vm.stack.push({ kind: 'loop_body', body: node.body })
      vm.stack.push({ kind: 'ast', node: node.body })
      if (!chargeVmStackGrowth(vm)) {
        return 'budget_exhausted'
      }
      return 'stepped'
    }

    // node.kind === 'prim'
    if (node.opIndex >= baseOpCount) {
      const macro = libraryMacros[node.opIndex - baseOpCount]
      if (macro === undefined) {
        vm.halted = true
        return 'halted'
      }
      vm.stack.push({ kind: 'ast', node: macro.program })
      if (!chargeVmStackGrowth(vm)) {
        return 'budget_exhausted'
      }
      return 'stepped'
    }

    const action =
      options.actionAlphabet !== undefined
        ? options.actionAlphabet[node.opIndex]
        : problem.operators(vm.state)[node.opIndex]
    if (action === undefined) {
      vm.halted = true
      return 'halted'
    }

    if (!tracker.consumeInteraction()) {
      return 'budget_exhausted'
    }

    const next = problem.transition(vm.state, action)
    if (next === null || !satisfiesConstraints(problem, next)) {
      vm.halted = true
      return 'halted'
    }

    const nextKey = problem.states.keyOf(next)
    if (!tracker.allocateMemory(estimateStateMemoryUnits(problem, next, nextKey))) {
      return 'budget_exhausted'
    }
    const stepCost = validateStepCost(problem.cost(vm.state, action, next))
    vm.stepsExecuted += 1n
    vm.state = next
    vm.key = nextKey
    vm.states.push(next)
    vm.actions.push(action)
    vm.totalCost = costAdd(vm.totalCost, stepCost)

    if (problem.isGoal(next)) {
      return 'goal'
    }

    if (haltOnCycle && vm.visitedKeys.has(nextKey)) {
      cyclesSkipped += 1n
      vm.halted = true
      return 'halted'
    }
    vm.visitedKeys.add(nextKey)
    if (vm.stack.length === 0) {
      vm.halted = true
      return 'halted'
    }
    return 'stepped'
  }

  for (let phase = 1n; phase <= maxPhase; phase += 1n) {
    // 1. Add newly eligible programs with DL(p) === phase
    const newPrograms = buildLevinBucketForDl(phase, symbolCount, maxRepeatCount, buckets)
    if (newPrograms.length > 0) {
      buckets.set(phase, newPrograms)
      for (const prog of newPrograms) {
        if (!tracker.allocateMemory(1n)) {
          return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
        }
        programsEnumerated += 1n
        activeVms.push({
          program: prog,
          dl: phase,
          state: problem.initial,
          key: startKey,
          states: [problem.initial],
          actions: [],
          visitedKeys: new Set<string>([startKey]),
          totalCost: ZERO_COST,
          stack: [{ kind: 'ast', node: prog }],
          peakStackDepth: 1,
          stepsExecuted: 0n,
          opsExecuted: 0n,
          halted: false,
        })
      }
    }

    // 2. Resume every non-halted program up to cumulative AST operation quota 2^(phase - DL(p))
    let anyActive = false
    for (const vm of activeVms) {
      if (vm.halted) {
        continue
      }
      anyActive = true
      const shift = phase - vm.dl
      const stepQuota = 1n << shift

      while (!vm.halted && vm.opsExecuted < stepQuota) {
        const outcome = executeOneVmStep(vm)
        if (outcome === 'budget_exhausted') {
          return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
        }
        if (outcome === 'goal') {
          const candidate: CandidateSolution<S, A> = {
            states: vm.states,
            actions: vm.actions,
            totalCost: vm.totalCost,
          }
          const trace: LevinProgramTrace = {
            phase,
            descriptionLength: vm.dl,
            stepQuota,
            stepsExecuted: vm.stepsExecuted,
            opsExecuted: vm.opsExecuted,
            programsEnumerated,
            programSummary: formatLevinProgram(vm.program),
            maxBudgetDlAtRuntime: levinMaxDescriptionLength(
              problem.budget.operations,
              vm.opsExecuted,
            ),
          }
          return finalizeVerifiedSolution(
            'levin_enumeration',
            problem,
            candidate,
            tracker,
            cyclesSkipped,
            { levinTrace: trace },
          )
        }
      }
    }

    // Prune halted VMs to keep active scan tight (keep count via programsEnumerated)
    if (anyActive) {
      let writeIdx = 0
      for (let i = 0; i < activeVms.length; i += 1) {
        const vm = activeVms[i]
        if (vm !== undefined && !vm.halted) {
          activeVms[writeIdx] = vm
          writeIdx += 1
        }
      }
      activeVms.length = writeIdx
    }
  }

  return unresolvedResult('levin_enumeration', 'unreachable', tracker, cyclesSkipped)
}

// ---------------------------------------------------------------------------
// Pure-Discrete ExactRatio SolverScheduler (Exact Rational + Integer UCB)
// ---------------------------------------------------------------------------

interface MutableSolverAccumulator {
  attempts: bigint
  successes: bigint
  totalOperations: bigint
  totalFiniteCost: bigint
  totalUtility: ExactRatio
}

const UCB_SQRT_SCALE = 1000n
const UCB_SQRT_SCALE_SQ = UCB_SQRT_SCALE * UCB_SQRT_SCALE
const DIST_SUPPORT_EPSILON: ExactRatio = makeRatio(1n, 1000n)
const DEFAULT_PRIOR_MEAN: ExactRatio = makeRatio(1n, 2n)

/**
 * Pure-discrete empirical solver portfolio scheduler learning exact rational
 * distribution q(solver | featureKey) from (success, operations, DiscreteCost)
 * records with deterministic integer-bonus UCB exploration via bigintSqrtFloor
 * and bigintIntLog2Floor (zero floats, zero transcendentals).
 */
export class SolverScheduler {
  readonly solvers: readonly SolverName[]
  readonly explorationWeight: ExactRatio
  readonly operationScale: bigint
  readonly costScale: bigint
  readonly operationWeight: ExactRatio
  readonly costWeight: ExactRatio
  readonly priorPseudoCount: ExactRatio

  private readonly table = new Map<string, Map<SolverName, MutableSolverAccumulator>>()
  private readonly globalPrior = new Map<SolverName, MutableSolverAccumulator>()

  constructor(options: SolverSchedulerOptions = {}) {
    this.solvers =
      options.solvers !== undefined && options.solvers.length > 0 ? [...options.solvers] : ALL_SOLVERS
    this.explorationWeight = options.explorationWeight ?? makeRatio(1n, 3n)
    this.operationScale = options.operationScale ?? 50n
    this.costScale = options.costScale ?? 10n
    this.operationWeight = options.operationWeight ?? makeRatio(3n, 5n)
    this.costWeight = options.costWeight ?? makeRatio(3n, 10n)
    this.priorPseudoCount = options.priorPseudoCount ?? makeRatio(1n, 2n)

    if (this.operationScale < 1n) {
      throw new Error(`operationScale must be >= 1, received ${this.operationScale.toString()}`)
    }
    if (this.costScale < 1n) {
      throw new Error(`costScale must be >= 1, received ${this.costScale.toString()}`)
    }
  }

  /**
   * Exact rational execution utility in [0, 1]:
   *   0/1 if !success, else 1 / (1 + w_op * (ops / opScale) + w_cost * (cost / costScale)).
   */
  computeUtility(success: boolean, operations: bigint, cost: DiscreteCost): ExactRatio {
    if (!success) {
      return ZERO_RATIO
    }
    const clampedOps = operations > 0n ? operations : 0n
    const opTerm = ratioMul(this.operationWeight, makeRatio(clampedOps, this.operationScale))
    const costTerm = isFiniteCost(cost)
      ? ratioMul(this.costWeight, makeRatio(cost.value, this.costScale))
      : makeRatio(100n, 1n)
    const denom = ratioAdd(ONE_RATIO, ratioAdd(opTerm, costTerm))
    return ratioDiv(ONE_RATIO, denom)
  }

  private getOrCreate(
    map: Map<SolverName, MutableSolverAccumulator>,
    solver: SolverName,
  ): MutableSolverAccumulator {
    let acc = map.get(solver)
    if (acc === undefined) {
      acc = {
        attempts: 0n,
        successes: 0n,
        totalOperations: 0n,
        totalFiniteCost: 0n,
        totalUtility: ZERO_RATIO,
      }
      map.set(solver, acc)
    }
    return acc
  }

  record(attempt: SolverAttemptRecord): void {
    let featureMap = this.table.get(attempt.featureKey)
    if (featureMap === undefined) {
      featureMap = new Map<SolverName, MutableSolverAccumulator>()
      this.table.set(attempt.featureKey, featureMap)
    }
    const utility = this.computeUtility(attempt.success, attempt.operations, attempt.cost)
    const clampedOps = attempt.operations > 0n ? attempt.operations : 0n
    const effectiveCost = isFiniteCost(attempt.cost) ? attempt.cost.value : 0n

    const local = this.getOrCreate(featureMap, attempt.solver)
    local.attempts += 1n
    if (attempt.success) {
      local.successes += 1n
    }
    local.totalOperations += clampedOps
    local.totalFiniteCost += effectiveCost
    local.totalUtility = ratioAdd(local.totalUtility, utility)

    const global = this.getOrCreate(this.globalPrior, attempt.solver)
    global.attempts += 1n
    if (attempt.success) {
      global.successes += 1n
    }
    global.totalOperations += clampedOps
    global.totalFiniteCost += effectiveCost
    global.totalUtility = ratioAdd(global.totalUtility, utility)
  }

  getStats(featureKey: string, solver: SolverName): SolverStats {
    const acc = this.table.get(featureKey)?.get(solver)
    if (acc === undefined || acc.attempts === 0n) {
      return {
        solver,
        attempts: 0n,
        successes: 0n,
        successRate: ZERO_RATIO,
        meanOperations: ZERO_RATIO,
        meanCost: ZERO_RATIO,
        meanUtility: ZERO_RATIO,
      }
    }
    const attRatio = makeRatio(acc.attempts, 1n)
    return {
      solver,
      attempts: acc.attempts,
      successes: acc.successes,
      successRate: makeRatio(acc.successes, acc.attempts),
      meanOperations: makeRatio(acc.totalOperations, acc.attempts),
      meanCost: makeRatio(acc.totalFiniteCost, acc.attempts),
      meanUtility: ratioDiv(acc.totalUtility, attRatio),
    }
  }

  getAllStats(featureKey: string, availableSolvers?: readonly SolverName[]): readonly SolverStats[] {
    const candidates = availableSolvers ?? this.solvers
    return candidates.map(s => this.getStats(featureKey, s))
  }

  /**
   * Computes exact rational empirical distribution q(solver | featureKey) summing to 1/1
   * via Empirical Bayes shrinkage + cubic rational concentration (zero transcendentals).
   */
  getDistribution(
    featureKey: string,
    availableSolvers?: readonly SolverName[],
  ): Readonly<Record<SolverName, ExactRatio>> {
    const candidates =
      availableSolvers !== undefined && availableSolvers.length > 0
        ? availableSolvers
        : this.solvers
    const featureMap = this.table.get(featureKey)

    const weights = new Map<SolverName, ExactRatio>()
    let weightSum: ExactRatio = ZERO_RATIO

    for (const solver of candidates) {
      const local = featureMap?.get(solver)
      const global = this.globalPrior.get(solver)
      const priorMean =
        global !== undefined && global.attempts > 0n
          ? ratioDiv(global.totalUtility, makeRatio(global.attempts, 1n))
          : DEFAULT_PRIOR_MEAN

      const effectiveUtility =
        local !== undefined && local.attempts > 0n
          ? ratioDiv(
              ratioAdd(local.totalUtility, ratioMul(this.priorPseudoCount, priorMean)),
              ratioAdd(makeRatio(local.attempts, 1n), this.priorPseudoCount),
            )
          : priorMean

      // Cubic exact rational sharpening w = u^3 + 1/1000 (strictly positive, zero floats)
      const u2 = ratioMul(effectiveUtility, effectiveUtility)
      const u3 = ratioMul(u2, effectiveUtility)
      const w = ratioAdd(u3, DIST_SUPPORT_EPSILON)
      weights.set(solver, w)
      weightSum = ratioAdd(weightSum, w)
    }

    const dist: Record<SolverName, ExactRatio> = {
      bfs: ZERO_RATIO,
      dijkstra: ZERO_RATIO,
      a_star: ZERO_RATIO,
      bidirectional: ZERO_RATIO,
      beam: ZERO_RATIO,
      and_or_recursive: ZERO_RATIO,
      levin_enumeration: ZERO_RATIO,
    }
    const uniform = makeRatio(1n, BigInt(candidates.length))
    for (const solver of candidates) {
      const w = weights.get(solver) ?? ZERO_RATIO
      dist[solver] = ratioGt(weightSum, ZERO_RATIO) ? ratioDiv(w, weightSum) : uniform
    }
    return dist
  }

  /** Greedy argmax of exact rational q(solver | featureKey) with deterministic tie-break. */
  bestSolver(featureKey: string, availableSolvers?: readonly SolverName[]): SolverName {
    const candidates =
      availableSolvers !== undefined && availableSolvers.length > 0
        ? availableSolvers
        : this.solvers
    const dist = this.getDistribution(featureKey, candidates)
    let best = candidates[0] ?? 'bfs'
    let bestProb: ExactRatio = dist[best]
    for (let i = 1; i < candidates.length; i += 1) {
      const solver = candidates[i]
      if (solver === undefined) {
        continue
      }
      const p = dist[solver]
      if (ratioGt(p, bestProb)) {
        bestProb = p
        best = solver
      }
    }
    return best
  }

  /**
   * Deterministic discrete UCB selector using exact rational mean utility plus
   * integer-floor exploration bonus:
   *   bonus = explorationWeight * floor(1000 * sqrt((floor(log2(N+1)) + 1) / n_i)) / 1000.
   */
  selectSolver(featureKey: string, availableSolvers?: readonly SolverName[]): SolverSelection {
    const candidates =
      availableSolvers !== undefined && availableSolvers.length > 0
        ? availableSolvers
        : this.solvers
    const dist = this.getDistribution(featureKey, candidates)
    const featureMap = this.table.get(featureKey)

    let totalAttempts = 0n
    for (const solver of candidates) {
      totalAttempts += featureMap?.get(solver)?.attempts ?? 0n
    }

    if (ratioGt(this.explorationWeight, ZERO_RATIO)) {
      for (const solver of candidates) {
        const count = featureMap?.get(solver)?.attempts ?? 0n
        if (count === 0n) {
          return {
            solver,
            score: null,
            distribution: dist,
            reason: 'explored_unseen',
          }
        }
      }
    }

    const logTerm = bigintIntLog2Floor(totalAttempts + 2n) + 1n
    let chosen = candidates[0] ?? 'bfs'
    let bestScore: ExactRatio | null = null

    for (const solver of candidates) {
      const acc = featureMap?.get(solver)
      const meanUtil =
        acc !== undefined && acc.attempts > 0n
          ? ratioDiv(acc.totalUtility, makeRatio(acc.attempts, 1n))
          : DEFAULT_PRIOR_MEAN
      const bonus =
        acc !== undefined && acc.attempts > 0n
          ? ratioMul(
              this.explorationWeight,
              makeRatio(
                bigintSqrtFloor((logTerm * UCB_SQRT_SCALE_SQ) / acc.attempts),
                UCB_SQRT_SCALE,
              ),
            )
          : this.explorationWeight
      const ucb = ratioAdd(meanUtil, bonus)
      if (bestScore === null || ratioGt(ucb, bestScore)) {
        bestScore = ucb
        chosen = solver
      }
    }

    return {
      solver: chosen,
      score: bestScore ?? ZERO_RATIO,
      distribution: dist,
      reason: 'ucb_empirical',
    }
  }

  /** Selects a solver, executes it, records its pure-discrete outcome, and returns both. */
  runSelected<S, A>(
    featureKey: string,
    problem: UniversalProblem<S, A>,
    runners: Partial<Record<SolverName, (p: UniversalProblem<S, A>) => SolverResult<S, A>>>,
  ): { readonly selection: SolverSelection; readonly result: SolverResult<S, A> } {
    const available = this.solvers.filter(s => runners[s] !== undefined)
    if (available.length === 0) {
      throw new Error('SolverScheduler.runSelected requires at least one available solver runner')
    }
    const selection = this.selectSolver(featureKey, available)
    const runner = runners[selection.solver]
    if (runner === undefined) {
      throw new Error(`Missing runner for selected solver ${selection.solver}`)
    }
    const result = runner(problem)
    this.record({
      featureKey,
      solver: selection.solver,
      success: result.status === 'solved',
      operations: result.usage.operations,
      cost: result.totalCost,
    })
    return { selection, result }
  }
}
