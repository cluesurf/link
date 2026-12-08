/**
 * Universal 9-tuple problem contract, exact deterministic 7-solver portfolio
 * (BFS, Dijkstra, A*, Bidirectional, Beam, AND-OR Recursive Decomposition,
 * Bounded Levin Enumeration) with hard multi-axis resource accounting,
 * cycle detection, independent solution verification, admissibility auditing,
 * and empirical SolverScheduler learning q(solver | featureKey).
 *
 * Strictly deterministic (zero Math.random).
 */

import type { AsymmetricQuasimetric } from '../metric/quasimetric'

export interface ResourceBudget {
  readonly operations: number
  readonly memoryBytes: number
  readonly wallTimeMs: number
  readonly interactions: number
}

export interface ResourceUsage {
  readonly operations: number
  readonly memoryBytes: number
  readonly wallTimeMs: number
  readonly interactions: number
}

export interface VerificationVerdict {
  readonly valid: boolean
  readonly reason?: string
}

export interface CandidateSolution<S, A> {
  readonly states: readonly S[]
  readonly actions: readonly A[]
  readonly totalCost: number
}

export interface PredecessorStep<S, A> {
  readonly prevState: S
  readonly action: A
  readonly cost: number
}

export interface StateSpaceSpec<S> {
  readonly keyOf: (state: S) => string
  readonly enumerate?: () => readonly S[]
  readonly estimateBytes?: (state: S) => number
}

/**
 * Universal 9-tuple problem contract P = (S, b, G, A, T, C, J, B, V).
 */
export interface UniversalProblem<S, A> {
  readonly states: StateSpaceSpec<S>
  readonly initial: S
  readonly isGoal: (state: S) => boolean
  readonly operators: (state: S) => readonly A[]
  readonly transition: (state: S, action: A) => S | null
  readonly constraints: readonly ((state: S) => boolean)[]
  readonly cost: (state: S, action: A, nextState: S) => number
  readonly budget: ResourceBudget
  readonly verify: (solution: CandidateSolution<S, A>) => VerificationVerdict
  readonly predecessors?: (state: S) => readonly PredecessorStep<S, A>[]
  readonly goalStates?: readonly S[]
  readonly actionKey?: (action: A) => string
  readonly actionWeight?: (action: A) => number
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
  readonly heuristicValue: number
  readonly trueRemainingCost: number
  readonly excess: number
}

export interface ChildBudgetAllocation {
  readonly depth: number
  readonly parentOperations: number
  readonly childOperations: number
  readonly parentInteractions: number
  readonly childInteractions: number
}

export interface SolverResult<S, A> {
  readonly solver: SolverName
  readonly status: 'solved' | 'unresolved'
  readonly unresolvedReason: UnresolvedReason | null
  readonly verificationFailureReason?: string
  readonly states: readonly S[]
  readonly actions: readonly A[]
  readonly totalCost: number
  readonly stepCount: number
  readonly usage: ResourceUsage
  readonly budgetExhaustedBy?: keyof ResourceBudget
  readonly cyclesSkipped: number
  readonly admissibilityViolations?: readonly AdmissibilityViolation[]
  readonly childBudgetAllocations?: readonly ChildBudgetAllocation[]
}

export interface AStarOptions<S> {
  readonly heuristic: (state: S) => number
  readonly exactCostToGoal?: (state: S) => number
  readonly tolerance?: number
}

export interface BidirectionalOptions<S, A> {
  readonly goalStates?: readonly S[]
  readonly predecessors?: (state: S) => readonly PredecessorStep<S, A>[]
}

export interface BeamOptions<S> {
  readonly beamWidth?: number
  readonly heuristic?: (state: S) => number
  readonly maxDepth?: number
}

export interface AndOrRecursiveOptions<S> {
  /** Returns an ordered list of candidate OR-midpoints m (return [] for base case). */
  readonly decompose?: (start: S, goal: S, depth: number) => readonly S[]
  /** Single-midpoint generator H(s, g) -> m | null (unambiguous even when S is an array/tuple). */
  readonly decomposeSingle?: (start: S, goal: S, depth: number) => S | null
  readonly goalState?: S
  readonly maxDepth?: number
  readonly childBudgetDecay?: number
}

export interface LevinOptions<A> {
  readonly actionWeight?: (action: A, branchingFactor: number) => number
  readonly maxDepth?: number
  readonly pruneDominatedStates?: boolean
}

export interface SolverAttemptRecord {
  readonly featureKey: string
  readonly solver: SolverName
  readonly success: boolean
  readonly operations: number
  readonly cost: number
  readonly wallTimeMs?: number
}

export interface SolverStats {
  readonly solver: SolverName
  readonly attempts: number
  readonly successes: number
  readonly successRate: number
  readonly meanOperations: number
  readonly meanCost: number
  readonly meanUtility: number
}

export interface SolverSelection {
  readonly solver: SolverName
  readonly score: number
  readonly distribution: Readonly<Record<SolverName, number>>
  readonly reason: 'explored_unseen' | 'ucb_empirical'
}

export interface SolverSchedulerOptions {
  readonly solvers?: readonly SolverName[]
  readonly explorationWeight?: number
  readonly temperature?: number
  readonly operationScale?: number
  readonly costScale?: number
  readonly operationWeight?: number
  readonly costWeight?: number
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

interface HeapEntry<T> {
  readonly priority: number
  readonly secondary: number
  readonly tieBreak: string
  readonly value: T
}

class DeterministicMinHeap<T> {
  private readonly items: HeapEntry<T>[] = []

  get size(): number {
    return this.items.length
  }

  peek(): HeapEntry<T> | undefined {
    return this.items[0]
  }

  push(priority: number, secondary: number, tieBreak: string, value: T): void {
    this.items.push({ priority, secondary, tieBreak, value })
    this.siftUp(this.items.length - 1)
  }

  pop(): HeapEntry<T> | undefined {
    if (this.items.length === 0) {
      return undefined
    }
    const top = this.items[0]
    const last = this.items.pop()
    if (this.items.length > 0 && last !== undefined) {
      this.items[0] = last
      this.siftDown(0)
    }
    return top
  }

  private less(i: number, j: number): boolean {
    const a = this.items[i]
    const b = this.items[j]
    if (a === undefined || b === undefined) {
      return false
    }
    if (a.priority !== b.priority) {
      return a.priority < b.priority
    }
    if (a.secondary !== b.secondary) {
      return a.secondary < b.secondary
    }
    return a.tieBreak < b.tieBreak
  }

  private siftUp(pos: number): void {
    let idx = pos
    while (idx > 0) {
      const parent = (idx - 1) >> 1
      if (!this.less(idx, parent)) {
        break
      }
      const cur = this.items[idx]
      const par = this.items[parent]
      if (cur !== undefined && par !== undefined) {
        this.items[idx] = par
        this.items[parent] = cur
      }
      idx = parent
    }
  }

  private siftDown(pos: number): void {
    let idx = pos
    const n = this.items.length
    while (true) {
      const left = idx * 2 + 1
      const right = left + 1
      let smallest = idx
      if (left < n && this.less(left, smallest)) {
        smallest = left
      }
      if (right < n && this.less(right, smallest)) {
        smallest = right
      }
      if (smallest === idx) {
        break
      }
      const cur = this.items[idx]
      const sm = this.items[smallest]
      if (cur !== undefined && sm !== undefined) {
        this.items[idx] = sm
        this.items[smallest] = cur
      }
      idx = smallest
    }
  }
}

function validateBudget(budget: ResourceBudget): void {
  if (!Number.isFinite(budget.operations) || budget.operations < 0) {
    throw new Error(`Invalid budget.operations: ${budget.operations}`)
  }
  if (!Number.isFinite(budget.memoryBytes) || budget.memoryBytes < 0) {
    throw new Error(`Invalid budget.memoryBytes: ${budget.memoryBytes}`)
  }
  if (!Number.isFinite(budget.wallTimeMs) || budget.wallTimeMs < 0) {
    throw new Error(`Invalid budget.wallTimeMs: ${budget.wallTimeMs}`)
  }
  if (!Number.isFinite(budget.interactions) || budget.interactions < 0) {
    throw new Error(`Invalid budget.interactions: ${budget.interactions}`)
  }
}

class ResourceTracker {
  private operations = 0
  private interactions = 0
  private memoryBytes = 0
  private peakMemoryBytes = 0
  private exhausted: keyof ResourceBudget | null = null
  private readonly startTimeMs: number

  constructor(
    readonly budget: ResourceBudget,
    private readonly parent: ResourceTracker | null = null,
  ) {
    validateBudget(budget)
    this.startTimeMs = performance.now()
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

  remainingOperations(): number {
    const local = Math.max(0, this.budget.operations - this.operations)
    if (this.parent === null) {
      return local
    }
    return Math.min(local, this.parent.remainingOperations())
  }

  remainingInteractions(): number {
    const local = Math.max(0, this.budget.interactions - this.interactions)
    if (this.parent === null) {
      return local
    }
    return Math.min(local, this.parent.remainingInteractions())
  }

  remainingMemoryBytes(): number {
    const local = Math.max(0, this.budget.memoryBytes - this.peakMemoryBytes)
    if (this.parent === null) {
      return local
    }
    return Math.min(local, this.parent.remainingMemoryBytes())
  }

  remainingWallTimeMs(): number {
    const elapsed = performance.now() - this.startTimeMs
    const local = Math.max(0, this.budget.wallTimeMs - elapsed)
    if (this.parent === null) {
      return local
    }
    return Math.min(local, this.parent.remainingWallTimeMs())
  }

  checkWallTime(): boolean {
    if (this.isExhausted) {
      return false
    }
    const elapsed = performance.now() - this.startTimeMs
    if (elapsed > this.budget.wallTimeMs) {
      this.exhausted = 'wallTimeMs'
      return false
    }
    if (this.parent !== null && !this.parent.checkWallTime()) {
      return false
    }
    return true
  }

  consumeOperation(count = 1): boolean {
    if (!this.checkWallTime()) {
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

  consumeInteraction(count = 1): boolean {
    if (!this.checkWallTime()) {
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

  allocateMemory(bytes: number): boolean {
    if (!this.checkWallTime()) {
      return false
    }
    const nextMem = this.memoryBytes + bytes
    if (nextMem > this.budget.memoryBytes) {
      this.exhausted = 'memoryBytes'
      return false
    }
    if (this.parent !== null && !this.parent.allocateMemory(bytes)) {
      return false
    }
    this.memoryBytes = nextMem
    if (nextMem > this.peakMemoryBytes) {
      this.peakMemoryBytes = nextMem
    }
    return true
  }

  createChild(childBudget: ResourceBudget): ResourceTracker {
    return new ResourceTracker(childBudget, this)
  }

  snapshot(): ResourceUsage {
    return {
      operations: this.operations,
      memoryBytes: this.peakMemoryBytes,
      wallTimeMs: performance.now() - this.startTimeMs,
      interactions: this.interactions,
    }
  }
}

function estimateStateBytes<S, A>(problem: UniversalProblem<S, A>, state: S, key: string): number {
  if (problem.states.estimateBytes !== undefined) {
    return Math.max(16, problem.states.estimateBytes(state))
  }
  return key.length * 2 + 128
}

function satisfiesConstraints<S, A>(problem: UniversalProblem<S, A>, state: S): boolean {
  for (const predicate of problem.constraints) {
    if (!predicate(state)) {
      return false
    }
  }
  return true
}

function defaultActionKey<S, A>(problem: UniversalProblem<S, A>, action: A): string {
  if (problem.actionKey !== undefined) {
    return problem.actionKey(action)
  }
  return typeof action === 'string' ? action : JSON.stringify(action)
}

function validateStepCost(cost: number): number {
  if (!Number.isFinite(cost) || cost < 0) {
    throw new Error(`Step cost must be finite and non-negative, received ${cost}`)
  }
  return cost
}

interface ParentLink<S, A> {
  readonly prevKey: string
  readonly state: S
  readonly action: A
  readonly cost: number
}

function reconstructFromParents<S, A>(
  startState: S,
  goalKey: string,
  parentMap: ReadonlyMap<string, ParentLink<S, A>>,
): CandidateSolution<S, A> {
  const states: S[] = []
  const actions: A[] = []
  let totalCost = 0
  let curKey = goalKey

  while (true) {
    const link = parentMap.get(curKey)
    if (link === undefined) {
      break
    }
    states.push(link.state)
    actions.push(link.action)
    totalCost += link.cost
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
  cyclesSkipped: number,
  extras: {
    verificationFailureReason?: string
    admissibilityViolations?: readonly AdmissibilityViolation[]
    childBudgetAllocations?: readonly ChildBudgetAllocation[]
  } = {},
): SolverResult<S, A> {
  return {
    solver,
    status: 'unresolved',
    unresolvedReason: reason,
    verificationFailureReason: extras.verificationFailureReason,
    states: [],
    actions: [],
    totalCost: Number.POSITIVE_INFINITY,
    stepCount: -1,
    usage: tracker.snapshot(),
    budgetExhaustedBy: reason === 'budget_exhausted' ? (tracker.exhaustedBy ?? 'operations') : undefined,
    cyclesSkipped,
    admissibilityViolations: extras.admissibilityViolations,
    childBudgetAllocations: extras.childBudgetAllocations,
  }
}

function finalizeVerifiedSolution<S, A>(
  solver: SolverName,
  problem: UniversalProblem<S, A>,
  candidate: CandidateSolution<S, A>,
  tracker: ResourceTracker,
  cyclesSkipped: number,
  extras: {
    admissibilityViolations?: readonly AdmissibilityViolation[]
    childBudgetAllocations?: readonly ChildBudgetAllocation[]
  } = {},
): SolverResult<S, A> {
  const verdict = problem.verify(candidate)
  if (!verdict.valid) {
    return unresolvedResult(solver, 'verification_failed', tracker, cyclesSkipped, {
      verificationFailureReason: verdict.reason ?? 'Independent verifier rejected candidate solution',
      admissibilityViolations: extras.admissibilityViolations,
      childBudgetAllocations: extras.childBudgetAllocations,
    })
  }
  return {
    solver,
    status: 'solved',
    unresolvedReason: null,
    states: candidate.states,
    actions: candidate.actions,
    totalCost: candidate.totalCost,
    stepCount: candidate.actions.length,
    usage: tracker.snapshot(),
    cyclesSkipped,
    admissibilityViolations: extras.admissibilityViolations,
    childBudgetAllocations: extras.childBudgetAllocations,
  }
}

/**
 * Helper to adapt a learned `AsymmetricQuasimetric` directly into an A* heuristic
 * targeting `goalKey`.
 */
export function createQuasimetricHeuristic<S>(
  quasimetric: AsymmetricQuasimetric,
  keyOf: (state: S) => string,
  goalKey: string,
): (state: S) => number {
  return (state: S): number => quasimetric.distance(keyOf(state), goalKey)
}

/**
 * Solver 1: Exact deterministic Breadth-First Search (minimum step count).
 */
export function solveBfs<S, A>(problem: UniversalProblem<S, A>): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('bfs', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('bfs', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'bfs',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
      tracker,
      cyclesSkipped,
    )
  }

  const visited = new Set<string>([startKey])
  const parent = new Map<string, ParentLink<S, A>>()
  const queue: { state: S; key: string }[] = [{ state: problem.initial, key: startKey }]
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

    const actions = problem.operators(cur.state)
    for (const action of actions) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('bfs', 'budget_exhausted', tracker, cyclesSkipped)
      }
      const next = problem.transition(cur.state, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (visited.has(nextKey)) {
        cyclesSkipped += 1
        continue
      }
      const stepCost = validateStepCost(problem.cost(cur.state, action, next))
      if (!tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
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

/**
 * Solver 2: Exact deterministic Dijkstra / Uniform-Cost Search (minimum total cost).
 */
export function solveDijkstra<S, A>(problem: UniversalProblem<S, A>): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('dijkstra', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'dijkstra',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
      tracker,
      cyclesSkipped,
    )
  }

  const heap = new DeterministicMinHeap<{ state: S; key: string; g: number }>()
  const gScore = new Map<string, number>([[startKey, 0]])
  const parent = new Map<string, ParentLink<S, A>>()
  const closed = new Set<string>()

  heap.push(0, 0, startKey, { state: problem.initial, key: startKey, g: 0 })

  while (heap.size > 0) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const { state: curState, key: curKey, g: curG } = top.value
    if (closed.has(curKey)) {
      continue
    }
    const bestG = gScore.get(curKey)
    if (bestG !== undefined && curG > bestG) {
      continue
    }

    if (problem.isGoal(curState)) {
      const candidate = reconstructFromParents(problem.initial, curKey, parent)
      return finalizeVerifiedSolution('dijkstra', problem, candidate, tracker, cyclesSkipped)
    }

    if (!tracker.consumeOperation()) {
      return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
    }
    closed.add(curKey)

    for (const action of problem.operators(curState)) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
      }
      const next = problem.transition(curState, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (closed.has(nextKey)) {
        cyclesSkipped += 1
        continue
      }
      const stepCost = validateStepCost(problem.cost(curState, action, next))
      const nextG = curG + stepCost
      const prevG = gScore.get(nextKey)
      if (prevG === undefined || nextG < prevG) {
        if (prevG === undefined && !tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
          return unresolvedResult('dijkstra', 'budget_exhausted', tracker, cyclesSkipped)
        }
        gScore.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: curKey, state: next, action, cost: stepCost })
        heap.push(nextG, problem.isGoal(next) ? 0 : 1, nextKey, { state: next, key: nextKey, g: nextG })
      } else {
        cyclesSkipped += 1
      }
    }
  }

  return unresolvedResult('dijkstra', 'unreachable', tracker, cyclesSkipped)
}

function collectExploredSubgraphBounds(
  goalKey: string,
  reverseEdges: ReadonlyMap<string, readonly { fromKey: string; cost: number }[]>,
): Map<string, number> {
  const dist = new Map<string, number>([[goalKey, 0]])
  const heap = new DeterministicMinHeap<string>()
  const settled = new Set<string>()
  heap.push(0, 0, goalKey, goalKey)

  while (heap.size > 0) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const u = top.value
    if (settled.has(u)) {
      continue
    }
    settled.add(u)
    const du = dist.get(u) ?? Number.POSITIVE_INFINITY
    const incoming = reverseEdges.get(u)
    if (incoming === undefined) {
      continue
    }
    for (const edge of incoming) {
      if (settled.has(edge.fromKey)) {
        continue
      }
      const cand = du + edge.cost
      const prev = dist.get(edge.fromKey)
      if (prev === undefined || cand < prev) {
        dist.set(edge.fromKey, cand)
        heap.push(cand, 0, edge.fromKey, edge.fromKey)
      }
    }
  }
  return dist
}

/**
 * Solver 3: Exact deterministic A* search accepting any heuristic (including
 * learned `AsymmetricQuasimetric`), with explicit admissibility violation auditing
 * across the discovered path, explored subgraph, and optional exact distance oracle.
 */
export function solveAStar<S, A>(
  problem: UniversalProblem<S, A>,
  options: AStarOptions<S>,
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  const tolerance = options.tolerance ?? 1e-9
  let cyclesSkipped = 0

  const evaluatedH = new Map<string, number>()
  const violationByState = new Map<string, AdmissibilityViolation>()
  const reverseExplored = new Map<string, { fromKey: string; cost: number }[]>()

  const recordViolation = (stateKey: string, hVal: number, trueBound: number): void => {
    const excess = hVal - trueBound
    if (excess > tolerance) {
      const existing = violationByState.get(stateKey)
      if (existing === undefined || excess > existing.excess) {
        violationByState.set(stateKey, {
          stateKey,
          heuristicValue: hVal,
          trueRemainingCost: trueBound,
          excess,
        })
      }
    }
  }

  const evalHeuristic = (state: S, key: string): number => {
    const cached = evaluatedH.get(key)
    if (cached !== undefined) {
      return cached
    }
    const hVal = options.heuristic(state)
    if (!Number.isFinite(hVal)) {
      throw new Error(`A* heuristic must return a finite number for state ${key}, received ${hVal}`)
    }
    evaluatedH.set(key, hVal)
    if (options.exactCostToGoal !== undefined) {
      const exact = options.exactCostToGoal(state)
      if (Number.isFinite(exact)) {
        recordViolation(key, hVal, exact)
      }
    }
    return hVal
  }

  const sortedViolations = (): readonly AdmissibilityViolation[] => {
    return [...violationByState.values()].sort((a, b) =>
      b.excess !== a.excess ? b.excess - a.excess : a.stateKey < b.stateKey ? -1 : 1,
    )
  }

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('a_star', 'unreachable', tracker, cyclesSkipped, {
      admissibilityViolations: sortedViolations(),
    })
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
      admissibilityViolations: sortedViolations(),
    })
  }

  const startH = evalHeuristic(problem.initial, startKey)
  if (problem.isGoal(problem.initial)) {
    recordViolation(startKey, startH, 0)
    return finalizeVerifiedSolution(
      'a_star',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
      tracker,
      cyclesSkipped,
      { admissibilityViolations: sortedViolations() },
    )
  }

  const heap = new DeterministicMinHeap<{ state: S; key: string; g: number }>()
  const gScore = new Map<string, number>([[startKey, 0]])
  const parent = new Map<string, ParentLink<S, A>>()
  const closed = new Set<string>()

  heap.push(startH, 0, startKey, { state: problem.initial, key: startKey, g: 0 })

  while (heap.size > 0) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const { state: curState, key: curKey, g: curG } = top.value
    const bestG = gScore.get(curKey)
    if (bestG !== undefined && curG > bestG) {
      continue
    }

    if (problem.isGoal(curState)) {
      const curH = evalHeuristic(curState, curKey)
      recordViolation(curKey, curH, 0)
      const candidate = reconstructFromParents(problem.initial, curKey, parent)

      // Audit every state along the discovered path and across the explored subgraph
      let cumCost = 0
      for (let i = 0; i < candidate.states.length; i += 1) {
        const st = candidate.states[i]
        if (st === undefined) {
          continue
        }
        const stKey = problem.states.keyOf(st)
        const hVal = evalHeuristic(st, stKey)
        const remaining = candidate.totalCost - cumCost
        recordViolation(stKey, hVal, remaining)
        if (i + 1 < candidate.states.length) {
          const nextSt = candidate.states[i + 1]
          const act = candidate.actions[i]
          if (nextSt !== undefined && act !== undefined) {
            cumCost += problem.cost(st, act, nextSt)
          }
        }
      }

      const reverseBounds = collectExploredSubgraphBounds(curKey, reverseExplored)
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
    closed.add(curKey)

    for (const action of problem.operators(curState)) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
          admissibilityViolations: sortedViolations(),
        })
      }
      const next = problem.transition(curState, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      const stepCost = validateStepCost(problem.cost(curState, action, next))

      let revList = reverseExplored.get(nextKey)
      if (revList === undefined) {
        revList = []
        reverseExplored.set(nextKey, revList)
      }
      revList.push({ fromKey: curKey, cost: stepCost })

      const nextG = curG + stepCost
      const prevG = gScore.get(nextKey)
      if (prevG === undefined || nextG < prevG) {
        if (prevG === undefined && !tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
          return unresolvedResult('a_star', 'budget_exhausted', tracker, cyclesSkipped, {
            admissibilityViolations: sortedViolations(),
          })
        }
        gScore.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: curKey, state: next, action, cost: stepCost })
        if (closed.has(nextKey)) {
          closed.delete(nextKey)
        }
        const hVal = evalHeuristic(next, nextKey)
        heap.push(nextG + hVal, nextG, nextKey, { state: next, key: nextKey, g: nextG })
      } else {
        // Still evaluate heuristic when oracle checking is requested so inadmissible pruned nodes are audited
        if (options.exactCostToGoal !== undefined) {
          evalHeuristic(next, nextKey)
        }
        cyclesSkipped += 1
      }
    }
  }

  return unresolvedResult('a_star', 'unreachable', tracker, cyclesSkipped, {
    admissibilityViolations: sortedViolations(),
  })
}

/**
 * Solver 4: Exact deterministic Bidirectional Dijkstra for predecessor-accessible
 * or reversible problems, using the exact meet-in-the-middle stopping criterion
 * mu <= topFwd + topBwd.
 */
export function solveBidirectional<S, A>(
  problem: UniversalProblem<S, A>,
  options: BidirectionalOptions<S, A> = {},
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  let cyclesSkipped = 0

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('bidirectional', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'bidirectional',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
      tracker,
      cyclesSkipped,
    )
  }

  // Resolve goal states and predecessor map
  let goalStates: readonly S[] | undefined = options.goalStates ?? problem.goalStates
  let predecessorFn: ((state: S) => readonly PredecessorStep<S, A>[]) | undefined =
    options.predecessors ?? problem.predecessors

  if ((goalStates === undefined || predecessorFn === undefined) && problem.states.enumerate !== undefined) {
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

  const fwdHeap = new DeterministicMinHeap<{ state: S; key: string; g: number }>()
  const bwdHeap = new DeterministicMinHeap<{ state: S; key: string; g: number }>()
  const gFwd = new Map<string, number>([[startKey, 0]])
  const gBwd = new Map<string, number>()
  const fwdClosed = new Set<string>()
  const bwdClosed = new Set<string>()
  const fwdParent = new Map<string, ParentLink<S, A>>()
  const bwdChild = new Map<string, { nextKey: string; nextState: S; action: A; cost: number }>()

  fwdHeap.push(0, 0, startKey, { state: problem.initial, key: startKey, g: 0 })

  let bestMeetCost = Number.POSITIVE_INFINITY
  let bestMeetKey: string | null = null

  for (const gState of goalStates) {
    if (!satisfiesConstraints(problem, gState)) {
      continue
    }
    const gk = problem.states.keyOf(gState)
    if (gBwd.has(gk)) {
      continue
    }
    if (!tracker.allocateMemory(estimateStateBytes(problem, gState, gk))) {
      return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
    }
    gBwd.set(gk, 0)
    bwdHeap.push(0, 0, gk, { state: gState, key: gk, g: 0 })
    if (gk === startKey) {
      bestMeetCost = 0
      bestMeetKey = startKey
    }
  }

  const updateMeet = (key: string): void => {
    const f = gFwd.get(key)
    const b = gBwd.get(key)
    if (f !== undefined && b !== undefined) {
      const total = f + b
      if (total < bestMeetCost || (total === bestMeetCost && (bestMeetKey === null || key < bestMeetKey))) {
        bestMeetCost = total
        bestMeetKey = key
      }
    }
  }

  while (fwdHeap.size > 0 && bwdHeap.size > 0) {
    const topF = fwdHeap.peek()
    const topB = bwdHeap.peek()
    if (topF === undefined || topB === undefined) {
      break
    }
    if (bestMeetKey !== null && topF.priority + topB.priority >= bestMeetCost) {
      break
    }

    const expandForward = topF.priority <= topB.priority
    if (expandForward) {
      const item = fwdHeap.pop()
      if (item === undefined) {
        break
      }
      const { state: curState, key: curKey, g: curG } = item.value
      if (fwdClosed.has(curKey)) {
        continue
      }
      if (!tracker.consumeOperation()) {
        return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
      }
      fwdClosed.add(curKey)
      updateMeet(curKey)

      for (const action of problem.operators(curState)) {
        if (!tracker.consumeInteraction()) {
          return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
        }
        const next = problem.transition(curState, action)
        if (next === null || !satisfiesConstraints(problem, next)) {
          continue
        }
        const nextKey = problem.states.keyOf(next)
        if (fwdClosed.has(nextKey)) {
          cyclesSkipped += 1
          continue
        }
        const stepCost = validateStepCost(problem.cost(curState, action, next))
        const nextG = curG + stepCost
        const prevG = gFwd.get(nextKey)
        if (prevG === undefined || nextG < prevG) {
          if (prevG === undefined && !tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
            return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
          }
          gFwd.set(nextKey, nextG)
          fwdParent.set(nextKey, { prevKey: curKey, state: next, action, cost: stepCost })
          fwdHeap.push(nextG, 0, nextKey, { state: next, key: nextKey, g: nextG })
          updateMeet(nextKey)
        } else {
          cyclesSkipped += 1
        }
      }
    } else {
      const item = bwdHeap.pop()
      if (item === undefined) {
        break
      }
      const { state: curState, key: curKey, g: curG } = item.value
      if (bwdClosed.has(curKey)) {
        continue
      }
      if (!tracker.consumeOperation()) {
        return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
      }
      bwdClosed.add(curKey)
      updateMeet(curKey)

      if (!tracker.consumeInteraction()) {
        return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
      }
      const preds = predecessorFn(curState)
      for (const pred of preds) {
        if (!satisfiesConstraints(problem, pred.prevState)) {
          continue
        }
        const prevKey = problem.states.keyOf(pred.prevState)
        if (bwdClosed.has(prevKey)) {
          cyclesSkipped += 1
          continue
        }
        const stepCost = validateStepCost(pred.cost)
        const nextG = curG + stepCost
        const oldG = gBwd.get(prevKey)
        if (oldG === undefined || nextG < oldG) {
          if (oldG === undefined && !tracker.allocateMemory(estimateStateBytes(problem, pred.prevState, prevKey))) {
            return unresolvedResult('bidirectional', 'budget_exhausted', tracker, cyclesSkipped)
          }
          gBwd.set(prevKey, nextG)
          bwdChild.set(prevKey, { nextKey: curKey, nextState: curState, action: pred.action, cost: stepCost })
          bwdHeap.push(nextG, 0, prevKey, { state: pred.prevState, key: prevKey, g: nextG })
          updateMeet(prevKey)
        } else {
          cyclesSkipped += 1
        }
      }
    }
  }

  if (bestMeetKey === null) {
    return unresolvedResult('bidirectional', 'unreachable', tracker, cyclesSkipped)
  }

  const left = reconstructFromParents(problem.initial, bestMeetKey, fwdParent)
  const rightStates: S[] = []
  const rightActions: A[] = []
  let rightCost = 0
  let curKey = bestMeetKey
  while (true) {
    const link = bwdChild.get(curKey)
    if (link === undefined) {
      break
    }
    rightActions.push(link.action)
    rightStates.push(link.nextState)
    rightCost += link.cost
    curKey = link.nextKey
  }

  const candidate: CandidateSolution<S, A> = {
    states: [...left.states, ...rightStates],
    actions: [...left.actions, ...rightActions],
    totalCost: left.totalCost + rightCost,
  }
  return finalizeVerifiedSolution('bidirectional', problem, candidate, tracker, cyclesSkipped)
}

/**
 * Solver 5: Deterministic Beam Search with bounded layer width, cycle detection,
 * and priority scoring g(s) + h(s).
 */
export function solveBeam<S, A>(
  problem: UniversalProblem<S, A>,
  options: BeamOptions<S> = {},
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  const beamWidth = options.beamWidth ?? 8
  if (!Number.isInteger(beamWidth) || beamWidth < 1) {
    throw new Error(`beamWidth must be a positive integer, received ${beamWidth}`)
  }
  const heuristic = options.heuristic ?? (() => 0)
  const maxDepth = options.maxDepth ?? 1000
  let cyclesSkipped = 0

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('beam', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('beam', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'beam',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
      tracker,
      cyclesSkipped,
    )
  }

  interface BeamNode {
    readonly state: S
    readonly key: string
    readonly g: number
    readonly score: number
  }

  const bestSeenG = new Map<string, number>([[startKey, 0]])
  const parent = new Map<string, ParentLink<S, A>>()
  let beam: BeamNode[] = [
    { state: problem.initial, key: startKey, g: 0, score: heuristic(problem.initial) },
  ]

  for (let depth = 0; depth < maxDepth && beam.length > 0; depth += 1) {
    const nextLayerMap = new Map<string, BeamNode>()
    let bestGoalKey: string | null = null
    let bestGoalCost = Number.POSITIVE_INFINITY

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
        const nextG = node.g + stepCost
        const prevG = bestSeenG.get(nextKey)
        if (prevG !== undefined && nextG >= prevG) {
          cyclesSkipped += 1
          continue
        }
        if (prevG === undefined && !tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
          return unresolvedResult('beam', 'budget_exhausted', tracker, cyclesSkipped)
        }
        bestSeenG.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: node.key, state: next, action, cost: stepCost })

        if (problem.isGoal(next)) {
          if (nextG < bestGoalCost || (nextG === bestGoalCost && (bestGoalKey === null || nextKey < bestGoalKey))) {
            bestGoalCost = nextG
            bestGoalKey = nextKey
          }
          continue
        }

        const hVal = heuristic(next)
        if (!Number.isFinite(hVal)) {
          throw new Error(`Beam heuristic must return a finite number for state ${nextKey}`)
        }
        const candNode: BeamNode = { state: next, key: nextKey, g: nextG, score: nextG + hVal }
        const existing = nextLayerMap.get(nextKey)
        if (existing === undefined || candNode.g < existing.g) {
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
      if (a.score !== b.score) {
        return a.score - b.score
      }
      if (a.g !== b.g) {
        return a.g - b.g
      }
      return a.key < b.key ? -1 : a.key > b.key ? 1 : 0
    })
    beam = candidates.slice(0, beamWidth)
  }

  return unresolvedResult('beam', 'unreachable', tracker, cyclesSkipped)
}

type LocalSubResult<S, A> =
  | { readonly kind: 'solved'; readonly solution: CandidateSolution<S, A> }
  | { readonly kind: 'budget_exhausted' }
  | { readonly kind: 'unreachable' }

function runBoundedLocalDijkstra<S, A>(
  problem: UniversalProblem<S, A>,
  start: S,
  goalKey: string,
  tracker: ResourceTracker,
  cyclesCounter: { count: number },
): LocalSubResult<S, A> {
  const startKey = problem.states.keyOf(start)
  if (startKey === goalKey) {
    return { kind: 'solved', solution: { states: [start], actions: [], totalCost: 0 } }
  }

  const heap = new DeterministicMinHeap<{ state: S; key: string; g: number }>()
  const gScore = new Map<string, number>([[startKey, 0]])
  const parent = new Map<string, ParentLink<S, A>>()
  const closed = new Set<string>()
  heap.push(0, 0, startKey, { state: start, key: startKey, g: 0 })

  while (heap.size > 0) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const { state: curState, key: curKey, g: curG } = top.value
    if (closed.has(curKey)) {
      continue
    }
    if (curKey === goalKey) {
      return { kind: 'solved', solution: reconstructFromParents(start, goalKey, parent) }
    }
    if (!tracker.consumeOperation()) {
      return { kind: 'budget_exhausted' }
    }
    closed.add(curKey)

    for (const action of problem.operators(curState)) {
      if (!tracker.consumeInteraction()) {
        return { kind: 'budget_exhausted' }
      }
      const next = problem.transition(curState, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (closed.has(nextKey)) {
        cyclesCounter.count += 1
        continue
      }
      const stepCost = validateStepCost(problem.cost(curState, action, next))
      const nextG = curG + stepCost
      const prevG = gScore.get(nextKey)
      if (prevG === undefined || nextG < prevG) {
        if (prevG === undefined && !tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
          return { kind: 'budget_exhausted' }
        }
        gScore.set(nextKey, nextG)
        parent.set(nextKey, { prevKey: curKey, state: next, action, cost: stepCost })
        heap.push(nextG, nextKey === goalKey ? 0 : 1, nextKey, { state: next, key: nextKey, g: nextG })
      } else {
        cyclesCounter.count += 1
      }
    }
  }

  return { kind: 'unreachable' }
}

/**
 * Solver 6: Deterministic AND-OR Recursive Subgoal Decomposition H(s, g) -> m.
 * Splits (s, g) into (s, m) AND (m, g) across candidate OR-midpoints with
 * strictly decreasing child budgets and an active-pair cycle guard.
 */
export function solveAndOrRecursive<S, A>(
  problem: UniversalProblem<S, A>,
  options: AndOrRecursiveOptions<S>,
): SolverResult<S, A> {
  const rootTracker = new ResourceTracker(problem.budget)
  const maxDepth = options.maxDepth ?? 16
  const decay = options.childBudgetDecay ?? 0.75
  if (!Number.isFinite(decay) || decay <= 0 || decay >= 1) {
    throw new Error(`childBudgetDecay must lie strictly in (0, 1), received ${decay}`)
  }

  const cyclesCounter = { count: 0 }
  const activePairs = new Set<string>()
  const childBudgetAllocations: ChildBudgetAllocation[] = []

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('and_or_recursive', 'unreachable', rootTracker, cyclesCounter.count, {
      childBudgetAllocations,
    })
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!rootTracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('and_or_recursive', 'budget_exhausted', rootTracker, cyclesCounter.count, {
      childBudgetAllocations,
    })
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'and_or_recursive',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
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

  const computeStrictChildBudget = (scope: ResourceTracker): ResourceBudget => {
    const parentOps = scope.budget.operations
    const parentInt = scope.budget.interactions
    const parentMem = scope.budget.memoryBytes
    const parentTime = scope.budget.wallTimeMs

    const decayedOps = parentOps > 0 ? Math.min(parentOps - 1, Math.floor(parentOps * decay)) : 0
    const decayedInt = parentInt > 0 ? Math.min(parentInt - 1, Math.floor(parentInt * decay)) : 0
    const decayedMem = parentMem > 0 ? Math.min(parentMem - 1, Math.floor(parentMem * decay)) : 0
    const decayedTime = parentTime > 0 ? parentTime * decay : 0

    return {
      operations: Math.min(scope.remainingOperations(), Math.max(0, decayedOps)),
      interactions: Math.min(scope.remainingInteractions(), Math.max(0, decayedInt)),
      memoryBytes: Math.min(scope.remainingMemoryBytes(), Math.max(0, decayedMem)),
      wallTimeMs: Math.min(scope.remainingWallTimeMs(), Math.max(0, decayedTime)),
    }
  }

  const recurse = (start: S, goal: S, depth: number, scope: ResourceTracker): LocalSubResult<S, A> => {
    const sKey = problem.states.keyOf(start)
    const gKey = problem.states.keyOf(goal)
    if (sKey === gKey) {
      return { kind: 'solved', solution: { states: [start], actions: [], totalCost: 0 } }
    }

    const pairKey = `${sKey}=>${gKey}`
    if (activePairs.has(pairKey)) {
      cyclesCounter.count += 1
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
            cyclesCounter.count += 1
            continue
          }
          seenMidKeys.add(mKey)
          validMidpoints.push(mid)
        }

        for (const mid of validMidpoints) {
          const leftBudget = computeStrictChildBudget(scope)
          childBudgetAllocations.push({
            depth: depth + 1,
            parentOperations: scope.budget.operations,
            childOperations: leftBudget.operations,
            parentInteractions: scope.budget.interactions,
            childInteractions: leftBudget.interactions,
          })
          if (leftBudget.operations <= 0 || leftBudget.interactions <= 0) {
            sawBudgetExhausted = true
            continue
          }

          const leftScope = scope.createChild(leftBudget)
          const leftRes = recurse(start, mid, depth + 1, leftScope)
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
            depth: depth + 1,
            parentOperations: scope.budget.operations,
            childOperations: rightBudget.operations,
            parentInteractions: scope.budget.interactions,
            childInteractions: rightBudget.interactions,
          })
          if (rightBudget.operations <= 0 || rightBudget.interactions <= 0) {
            sawBudgetExhausted = true
            continue
          }

          const rightScope = scope.createChild(rightBudget)
          const rightRes = recurse(mid, goal, depth + 1, rightScope)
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
                totalCost: leftRes.solution.totalCost + rightRes.solution.totalCost,
              },
            }
          }
        }
      }

      if (rootTracker.isExhausted) {
        return { kind: 'budget_exhausted' }
      }

      // Base case: bounded local Dijkstra between start and goal within current scope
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

  const finalRes = recurse(problem.initial, targetGoal, 0, rootTracker)
  if (finalRes.kind === 'solved') {
    return finalizeVerifiedSolution('and_or_recursive', problem, finalRes.solution, rootTracker, cyclesCounter.count, {
      childBudgetAllocations,
    })
  }
  return unresolvedResult('and_or_recursive', finalRes.kind, rootTracker, cyclesCounter.count, {
    childBudgetAllocations,
  })
}

/**
 * Solver 7: Bounded Levin Enumeration fallback ordering candidate operator
 * sequences by (length + descriptionWeight) with hard budget and cycle guards.
 */
export function solveLevinEnumeration<S, A>(
  problem: UniversalProblem<S, A>,
  options: LevinOptions<A> = {},
): SolverResult<S, A> {
  const tracker = new ResourceTracker(problem.budget)
  const maxDepth = options.maxDepth ?? 64
  const pruneDominated = options.pruneDominatedStates ?? true
  let cyclesSkipped = 0

  if (!satisfiesConstraints(problem, problem.initial)) {
    return unresolvedResult('levin_enumeration', 'unreachable', tracker, cyclesSkipped)
  }

  const startKey = problem.states.keyOf(problem.initial)
  if (!tracker.allocateMemory(estimateStateBytes(problem, problem.initial, startKey))) {
    return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
  }

  if (problem.isGoal(problem.initial)) {
    return finalizeVerifiedSolution(
      'levin_enumeration',
      problem,
      { states: [problem.initial], actions: [], totalCost: 0 },
      tracker,
      cyclesSkipped,
    )
  }

  interface LevinProgram {
    readonly state: S
    readonly key: string
    readonly states: readonly S[]
    readonly actions: readonly A[]
    readonly visitedKeys: ReadonlySet<string>
    readonly totalCost: number
    readonly descriptionWeight: number
    readonly signature: string
  }

  const heap = new DeterministicMinHeap<LevinProgram>()
  const bestStateScore = new Map<string, number>([[startKey, 0]])

  heap.push(0, 0, '', {
    state: problem.initial,
    key: startKey,
    states: [problem.initial],
    actions: [],
    visitedKeys: new Set<string>([startKey]),
    totalCost: 0,
    descriptionWeight: 0,
    signature: '',
  })

  while (heap.size > 0) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const prog = top.value

    if (problem.isGoal(prog.state)) {
      const candidate: CandidateSolution<S, A> = {
        states: prog.states,
        actions: prog.actions,
        totalCost: prog.totalCost,
      }
      return finalizeVerifiedSolution('levin_enumeration', problem, candidate, tracker, cyclesSkipped)
    }

    if (prog.actions.length >= maxDepth) {
      continue
    }

    if (!tracker.consumeOperation()) {
      return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
    }

    const actions = problem.operators(prog.state)
    const branching = Math.max(1, actions.length)
    const defaultBitWeight = 1 + Math.log2(Math.max(2, branching))

    for (const action of actions) {
      if (!tracker.consumeInteraction()) {
        return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
      }
      const next = problem.transition(prog.state, action)
      if (next === null || !satisfiesConstraints(problem, next)) {
        continue
      }
      const nextKey = problem.states.keyOf(next)
      if (prog.visitedKeys.has(nextKey)) {
        cyclesSkipped += 1
        continue
      }

      const stepCost = validateStepCost(problem.cost(prog.state, action, next))
      const rawWeight =
        options.actionWeight !== undefined
          ? options.actionWeight(action, branching)
          : problem.actionWeight !== undefined
            ? problem.actionWeight(action)
            : defaultBitWeight
      if (!Number.isFinite(rawWeight) || rawWeight < 0) {
        throw new Error(`Levin action description weight must be finite and non-negative: ${rawWeight}`)
      }

      const nextLength = prog.actions.length + 1
      const nextDescWeight = prog.descriptionWeight + rawWeight
      const levinScore = nextLength + nextDescWeight
      const nextCost = prog.totalCost + stepCost

      if (pruneDominated) {
        const prevBest = bestStateScore.get(nextKey)
        if (prevBest !== undefined && levinScore >= prevBest) {
          cyclesSkipped += 1
          continue
        }
        bestStateScore.set(nextKey, levinScore)
      }

      if (!tracker.allocateMemory(estimateStateBytes(problem, next, nextKey))) {
        return unresolvedResult('levin_enumeration', 'budget_exhausted', tracker, cyclesSkipped)
      }

      const nextVisited = new Set<string>(prog.visitedKeys)
      nextVisited.add(nextKey)
      const actKey = defaultActionKey(problem, action)
      const nextSig = prog.signature.length === 0 ? actKey : `${prog.signature}|${actKey}`

      heap.push(levinScore, nextCost, nextSig, {
        state: next,
        key: nextKey,
        states: [...prog.states, next],
        actions: [...prog.actions, action],
        visitedKeys: nextVisited,
        totalCost: nextCost,
        descriptionWeight: nextDescWeight,
        signature: nextSig,
      })
    }
  }

  return unresolvedResult('levin_enumeration', 'unreachable', tracker, cyclesSkipped)
}

interface MutableSolverAccumulator {
  attempts: number
  successes: number
  totalOperations: number
  totalCost: number
  totalUtility: number
}

/**
 * Empirical solver portfolio scheduler learning q(solver | featureKey)
 * from tracked (success, operations, cost) execution records.
 */
export class SolverScheduler {
  readonly solvers: readonly SolverName[]
  readonly explorationWeight: number
  readonly temperature: number
  readonly operationScale: number
  readonly costScale: number
  readonly operationWeight: number
  readonly costWeight: number

  private readonly table = new Map<string, Map<SolverName, MutableSolverAccumulator>>()
  private readonly globalPrior = new Map<SolverName, MutableSolverAccumulator>()

  constructor(options: SolverSchedulerOptions = {}) {
    this.solvers = options.solvers !== undefined && options.solvers.length > 0 ? [...options.solvers] : ALL_SOLVERS
    this.explorationWeight = options.explorationWeight ?? 0.35
    this.temperature = options.temperature ?? 6.0
    this.operationScale = options.operationScale ?? 50
    this.costScale = options.costScale ?? 10
    this.operationWeight = options.operationWeight ?? 0.6
    this.costWeight = options.costWeight ?? 0.3
  }

  computeUtility(success: boolean, operations: number, cost: number): number {
    if (!success) {
      return 0
    }
    const opTerm = this.operationWeight * (Math.max(0, operations) / Math.max(1e-9, this.operationScale))
    const costTerm =
      Number.isFinite(cost)
        ? this.costWeight * (Math.max(0, cost) / Math.max(1e-9, this.costScale))
        : 100
    return 1 / (1 + opTerm + costTerm)
  }

  private getOrCreate(
    map: Map<SolverName, MutableSolverAccumulator>,
    solver: SolverName,
  ): MutableSolverAccumulator {
    let acc = map.get(solver)
    if (acc === undefined) {
      acc = { attempts: 0, successes: 0, totalOperations: 0, totalCost: 0, totalUtility: 0 }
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
    const effectiveCost = Number.isFinite(attempt.cost) ? attempt.cost : 0

    const local = this.getOrCreate(featureMap, attempt.solver)
    local.attempts += 1
    if (attempt.success) {
      local.successes += 1
    }
    local.totalOperations += Math.max(0, attempt.operations)
    local.totalCost += effectiveCost
    local.totalUtility += utility

    const global = this.getOrCreate(this.globalPrior, attempt.solver)
    global.attempts += 1
    if (attempt.success) {
      global.successes += 1
    }
    global.totalOperations += Math.max(0, attempt.operations)
    global.totalCost += effectiveCost
    global.totalUtility += utility
  }

  getStats(featureKey: string, solver: SolverName): SolverStats {
    const acc = this.table.get(featureKey)?.get(solver)
    if (acc === undefined || acc.attempts === 0) {
      return {
        solver,
        attempts: 0,
        successes: 0,
        successRate: 0,
        meanOperations: 0,
        meanCost: 0,
        meanUtility: 0,
      }
    }
    return {
      solver,
      attempts: acc.attempts,
      successes: acc.successes,
      successRate: acc.successes / acc.attempts,
      meanOperations: acc.totalOperations / acc.attempts,
      meanCost: acc.totalCost / acc.attempts,
      meanUtility: acc.totalUtility / acc.attempts,
    }
  }

  getAllStats(featureKey: string, availableSolvers?: readonly SolverName[]): readonly SolverStats[] {
    const candidates = availableSolvers ?? this.solvers
    return candidates.map(s => this.getStats(featureKey, s))
  }

  /**
   * Computes empirical softmax distribution q(solver | featureKey) over all solvers.
   * Incorporates a weak global empirical prior when local data is sparse.
   */
  getDistribution(
    featureKey: string,
    availableSolvers?: readonly SolverName[],
  ): Readonly<Record<SolverName, number>> {
    const candidates = availableSolvers !== undefined && availableSolvers.length > 0 ? availableSolvers : this.solvers
    const featureMap = this.table.get(featureKey)
    const scores = new Map<SolverName, number>()
    let maxScore = Number.NEGATIVE_INFINITY

    for (const solver of candidates) {
      const local = featureMap?.get(solver)
      const global = this.globalPrior.get(solver)
      const priorMean = global !== undefined && global.attempts > 0 ? global.totalUtility / global.attempts : 0.5
      // Empirical Bayes shrinkage with pseudo-count 0.5 toward global prior
      const pseudoCount = 0.5
      const effectiveUtility =
        local !== undefined && local.attempts > 0
          ? (local.totalUtility + pseudoCount * priorMean) / (local.attempts + pseudoCount)
          : priorMean
      const scaled = this.temperature * effectiveUtility
      scores.set(solver, scaled)
      if (scaled > maxScore) {
        maxScore = scaled
      }
    }

    let z = 0
    const exps = new Map<SolverName, number>()
    for (const solver of candidates) {
      const val = Math.exp((scores.get(solver) ?? 0) - maxScore)
      exps.set(solver, val)
      z += val
    }

    const dist: Record<SolverName, number> = {
      bfs: 0,
      dijkstra: 0,
      a_star: 0,
      bidirectional: 0,
      beam: 0,
      and_or_recursive: 0,
      levin_enumeration: 0,
    }
    for (const solver of candidates) {
      dist[solver] = z > 0 ? (exps.get(solver) ?? 0) / z : 1 / candidates.length
    }
    return dist
  }

  /** Pure greedy argmax of q(solver | featureKey) with deterministic tie-break. */
  bestSolver(featureKey: string, availableSolvers?: readonly SolverName[]): SolverName {
    const candidates = availableSolvers !== undefined && availableSolvers.length > 0 ? availableSolvers : this.solvers
    const dist = this.getDistribution(featureKey, candidates)
    let best = candidates[0] ?? 'bfs'
    let bestProb = -1
    for (const solver of candidates) {
      const p = dist[solver]
      if (p > bestProb) {
        bestProb = p
        best = solver
      }
    }
    return best
  }

  /** Deterministic UCB1 empirical solver selector. */
  selectSolver(featureKey: string, availableSolvers?: readonly SolverName[]): SolverSelection {
    const candidates = availableSolvers !== undefined && availableSolvers.length > 0 ? availableSolvers : this.solvers
    const dist = this.getDistribution(featureKey, candidates)
    const featureMap = this.table.get(featureKey)

    let totalAttempts = 0
    for (const solver of candidates) {
      totalAttempts += featureMap?.get(solver)?.attempts ?? 0
    }

    if (this.explorationWeight > 0) {
      for (const solver of candidates) {
        const count = featureMap?.get(solver)?.attempts ?? 0
        if (count === 0) {
          return {
            solver,
            score: Number.POSITIVE_INFINITY,
            distribution: dist,
            reason: 'explored_unseen',
          }
        }
      }
    }

    let chosen = candidates[0] ?? 'bfs'
    let bestScore = Number.NEGATIVE_INFINITY
    for (const solver of candidates) {
      const acc = featureMap?.get(solver)
      const meanUtil = acc !== undefined && acc.attempts > 0 ? acc.totalUtility / acc.attempts : 0.5
      const bonus =
        acc !== undefined && acc.attempts > 0
          ? this.explorationWeight * Math.sqrt(Math.log(Math.max(2, totalAttempts + 1)) / acc.attempts)
          : this.explorationWeight
      const ucb = meanUtil + bonus
      if (ucb > bestScore) {
        bestScore = ucb
        chosen = solver
      }
    }

    return {
      solver: chosen,
      score: bestScore,
      distribution: dist,
      reason: 'ucb_empirical',
    }
  }

  /** Selects a solver, executes it, records its outcome, and returns both selection and result. */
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
      wallTimeMs: result.usage.wallTimeMs,
    })
    return { selection, result }
  }
}
