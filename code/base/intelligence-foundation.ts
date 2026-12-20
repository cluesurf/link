/**
 * Formal Foundation of Problem, Solution, and Intelligence (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of `code/proof/Link/IntelligenceFoundation.lean`.
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 *
 * All resource counts (`descriptionBits`, `discoverySteps`, `peakMemory`, edge costs, budgets)
 * are validated non-negative exact `bigint` integers matching Lean's `Nat`.
 */

import { type ExactRatio, makeRatio } from './minimal-kernel'

function assertNonNegative(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

/** Exact minimum bit-width `w ≥ 1` satisfying `n ≤ 2^w` (mirrors Lean `natBitWidth`). */
export function natBitWidth(n: bigint): bigint {
  assertNonNegative(n, 'n')
  if (n <= 1n) {
    return 1n
  }
  let x = n - 1n
  let bits = 0n
  while (x > 0n) {
    x >>= 1n
    bits += 1n
  }
  return bits
}

/** Deterministic partial directed action graph `(S, Act, next, cost)`. */
export interface DetActionGraph<S, A> {
  readonly next: (state: S, action: A) => S | undefined
  readonly cost: (state: S, action: A) => bigint
}

/** Deterministic formal problem `P = (M, s_0, G)`. */
export interface DetProblem<S, A> {
  readonly graph: DetActionGraph<S, A>
  readonly current: S
  readonly desired: (state: S) => boolean
}

/** Result of executing a finite candidate action sequence on a `DetProblem`. */
export interface ExecutionResult<S> {
  readonly valid: boolean
  readonly reached?: S
  readonly reachedDesired: boolean
  readonly length: bigint
  readonly executionCost: bigint
}

/** Exact integer multi-resource budget `B = (B_steps, B_mem, B_dl) ∈ ℕ³`. */
export interface ResourceBudget {
  readonly maxSteps: bigint
  readonly maxMemory: bigint
  readonly maxDescriptionBits: bigint
}

export function assertValidBudget(budget: ResourceBudget): void {
  assertNonNegative(budget.maxSteps, 'budget.maxSteps')
  assertNonNegative(budget.maxMemory, 'budget.maxMemory')
  assertNonNegative(budget.maxDescriptionBits, 'budget.maxDescriptionBits')
}

/** Result returned by a deterministic metered solver for a problem instance. */
export interface SolverRun<A> {
  readonly actions: readonly A[]
  readonly discoverySteps: bigint
  readonly peakMemory: bigint
}

/**
 * Metered deterministic solver.
 * Concrete witness solvers below derive `descriptionBits`, `discoverySteps`, and `peakMemory`
 * directly from actual lookup tables, bit-width bounds, and live executing search loops.
 */
export interface BoundedSolver<S, A> {
  readonly name: string
  readonly descriptionBits: bigint
  readonly solve: (problem: DetProblem<S, A>, budget?: ResourceBudget) => SolverRun<A>
}

/** Verification outcome for a solver evaluated against a single problem under budget `B`. */
export interface BudgetedEvaluation<S> {
  readonly solved: boolean
  readonly withinDescriptionBudget: boolean
  readonly withinStepBudget: boolean
  readonly withinMemoryBudget: boolean
  readonly execution: ExecutionResult<S>
  readonly discoverySteps: bigint
  readonly peakMemory: bigint
  readonly descriptionBits: bigint
}

/** Non-trivial problem gap: `HasGap(P) ↔ ¬G(s_0)`. */
export function hasProblemGap<S, A>(problem: DetProblem<S, A>): boolean {
  return !problem.desired(problem.current)
}

/** Deterministically execute an action list on `problem`, checking non-negative integer costs. */
export function executeActions<S, A>(
  problem: DetProblem<S, A>,
  actions: readonly A[],
): ExecutionResult<S> {
  let state = problem.current
  let totalCost = 0n
  for (let i = 0; i < actions.length; i += 1) {
    const action = actions[i]!
    const nextState = problem.graph.next(state, action)
    if (nextState === undefined) {
      return {
        valid: false,
        reachedDesired: false,
        length: BigInt(i),
        executionCost: totalCost,
      }
    }
    const stepCost = problem.graph.cost(state, action)
    assertNonNegative(stepCost, 'stepCost')
    totalCost += stepCost
    state = nextState
  }
  return {
    valid: true,
    reached: state,
    reachedDesired: problem.desired(state),
    length: BigInt(actions.length),
    executionCost: totalCost,
  }
}

/** Evaluate a `BoundedSolver` on a single `DetProblem` under strict integer budget `B`. */
export function evaluateSolverOnProblem<S, A>(
  solver: BoundedSolver<S, A>,
  budget: ResourceBudget,
  problem: DetProblem<S, A>,
): BudgetedEvaluation<S> {
  assertValidBudget(budget)
  assertNonNegative(solver.descriptionBits, 'solver.descriptionBits')
  const run = solver.solve(problem, budget)
  assertNonNegative(run.discoverySteps, 'run.discoverySteps')
  assertNonNegative(run.peakMemory, 'run.peakMemory')

  const withinDescriptionBudget = solver.descriptionBits <= budget.maxDescriptionBits
  const withinStepBudget = run.discoverySteps <= budget.maxSteps
  const withinMemoryBudget = run.peakMemory <= budget.maxMemory
  const execution = executeActions(problem, run.actions)
  const solved =
    withinDescriptionBudget &&
    withinStepBudget &&
    withinMemoryBudget &&
    execution.valid &&
    execution.reachedDesired
  return {
    solved,
    withinDescriptionBudget,
    withinStepBudget,
    withinMemoryBudget,
    execution,
    discoverySteps: run.discoverySteps,
    peakMemory: run.peakMemory,
    descriptionBits: solver.descriptionBits,
  }
}

/** Exact rational resource-bounded capability `I_B(Ag, F) = solved / |F| ∈ ℚ ∩ [0, 1]` (`|F| ≥ 1`). */
export function evaluateSolverCapability<S, A>(
  solver: BoundedSolver<S, A>,
  budget: ResourceBudget,
  family: readonly DetProblem<S, A>[],
): {
  readonly solvedCount: bigint
  readonly totalCount: bigint
  readonly ratio: ExactRatio
} {
  assertValidBudget(budget)
  if (family.length === 0) {
    throw new RangeError('Problem family F must be non-empty (|F| >= 1) to define I_B(Ag, F)')
  }
  let solvedCount = 0n
  for (const problem of family) {
    if (evaluateSolverOnProblem(solver, budget, problem).solved) {
      solvedCount += 1n
    }
  }
  const totalCount = BigInt(family.length)
  return {
    solvedCount,
    totalCount,
    ratio: makeRatio(solvedCount, totalCount),
  }
}

/** Componentwise partial order on multi-resource budgets (`B1 ≤ B2`). */
export function budgetLe(b1: ResourceBudget, b2: ResourceBudget): boolean {
  assertValidBudget(b1)
  assertValidBudget(b2)
  return (
    b1.maxSteps <= b2.maxSteps &&
    b1.maxMemory <= b2.maxMemory &&
    b1.maxDescriptionBits <= b2.maxDescriptionBits
  )
}

/* ============================================================================
 * Theorem 1: Substrate-Independence (Problem & Solution Isomorphism)
 * ========================================================================== */

export interface ProblemIsomorphism<S1, A1, S2, A2> {
  readonly mapState: (state: S1) => S2
  readonly invState: (state: S2) => S1
  readonly mapAction: (action: A1) => A2
  readonly invAction: (action: A2) => A1
}

export function transportSolutionForward<S1, A1, S2, A2>(
  iso: ProblemIsomorphism<S1, A1, S2, A2>,
  actions: readonly A1[],
): A2[] {
  return actions.map(iso.mapAction)
}

export function transportSolutionBackward<S1, A1, S2, A2>(
  iso: ProblemIsomorphism<S1, A1, S2, A2>,
  actions: readonly A2[],
): A1[] {
  return actions.map(iso.invAction)
}

/* ============================================================================
 * Theorem 6: Computable Quotient / Macro Space Compression
 * ========================================================================== */

export interface SpaceCompression<S, A, Q, AAbs> {
  readonly project: (state: S) => Q
  readonly goalSound: (state: S, abstractDesired: (q: Q) => boolean) => boolean
  readonly liftStep: (state: S, abstractAction: AAbs) => readonly A[] | undefined
}

/**
 * Lift an abstract action path into a concrete action sequence while explicitly verifying
 * `compression.project` commutation at every step against the abstract problem's transitions.
 */
export function liftAbstractSolution<S, A, Q, AAbs>(
  concreteProblem: DetProblem<S, A>,
  abstractProblem: DetProblem<Q, AAbs>,
  compression: SpaceCompression<S, A, Q, AAbs>,
  abstractActions: readonly AAbs[],
  equalQ: (a: Q, b: Q) => boolean = (a, b) => Object.is(a, b),
): {
  readonly valid: boolean
  readonly concreteActions: A[]
  readonly execution: ExecutionResult<S>
} {
  let state = concreteProblem.current
  let absState = abstractProblem.current
  if (!equalQ(compression.project(state), absState)) {
    return {
      valid: false,
      concreteActions: [],
      execution: { valid: false, reachedDesired: false, length: 0n, executionCost: 0n },
    }
  }
  const concreteActions: A[] = []
  let totalCost = 0n

  for (const aAbs of abstractActions) {
    const nextAbs = abstractProblem.graph.next(absState, aAbs)
    if (nextAbs === undefined) {
      return {
        valid: false,
        concreteActions,
        execution: {
          valid: false,
          reachedDesired: false,
          length: BigInt(concreteActions.length),
          executionCost: totalCost,
        },
      }
    }
    const segment = compression.liftStep(state, aAbs)
    if (segment === undefined) {
      return {
        valid: false,
        concreteActions,
        execution: {
          valid: false,
          reachedDesired: false,
          length: BigInt(concreteActions.length),
          executionCost: totalCost,
        },
      }
    }
    for (const act of segment) {
      const nextState = concreteProblem.graph.next(state, act)
      if (nextState === undefined) {
        return {
          valid: false,
          concreteActions,
          execution: {
            valid: false,
            reachedDesired: false,
            length: BigInt(concreteActions.length),
            executionCost: totalCost,
          },
        }
      }
      const stepCost = concreteProblem.graph.cost(state, act)
      assertNonNegative(stepCost, 'stepCost')
      totalCost += stepCost
      state = nextState
      concreteActions.push(act)
    }
    // Verify quotient commutation: project(state') == nextAbs
    if (!equalQ(compression.project(state), nextAbs)) {
      return {
        valid: false,
        concreteActions,
        execution: {
          valid: false,
          reachedDesired: false,
          length: BigInt(concreteActions.length),
          executionCost: totalCost,
        },
      }
    }
    absState = nextAbs
  }

  const reachedAbsGoal = abstractProblem.desired(absState)
  const reachedGoal =
    reachedAbsGoal &&
    compression.goalSound(state, abstractProblem.desired) &&
    concreteProblem.desired(state)
  return {
    valid: reachedGoal,
    concreteActions,
    execution: {
      valid: true,
      reached: state,
      reachedDesired: reachedGoal,
      length: BigInt(concreteActions.length),
      executionCost: totalCost,
    },
  }
}

/* ============================================================================
 * Theorem 2: Anti-Lookup-Table Pigeonhole & Explicit Table vs Compact Solver
 * ========================================================================== */

/**
 * Constructive pigeonhole obstruction witness: for any `tableBits N >= 1`,
 * `maxDescriptionBits < N`, and arbitrary deterministic decoder from programs
 * of length `≤ maxDescriptionBits` into `N`-bit Boolean tables, returns an
 * explicit `N`-bit table `f` unrepresentable by EVERY program of length `≤ maxDescriptionBits`.
 */
export function findUnrepresentableBooleanTable(
  tableBits: number,
  maxDescriptionBits: number,
  decode: (programBits: readonly boolean[]) => readonly boolean[],
): boolean[] {
  if (!Number.isInteger(tableBits) || tableBits < 1 || tableBits > 24) {
    throw new RangeError(`tableBits must be an integer in [1, 24] (got ${tableBits})`)
  }
  if (!Number.isInteger(maxDescriptionBits) || maxDescriptionBits < 0 || maxDescriptionBits >= tableBits) {
    throw new RangeError(
      `maxDescriptionBits must satisfy 0 <= maxDescriptionBits < tableBits (got ${maxDescriptionBits} vs ${tableBits})`,
    )
  }
  const seen = new Set<string>()
  const enumerate = (len: number, prefix: boolean[]): void => {
    if (prefix.length === len) {
      const table = decode(prefix)
      if (table.length === tableBits) {
        seen.add(table.map((b) => (b ? '1' : '0')).join(''))
      }
      return
    }
    prefix.push(false)
    enumerate(len, prefix)
    prefix.pop()
    prefix.push(true)
    enumerate(len, prefix)
    prefix.pop()
  }
  for (let len = 0; len <= maxDescriptionBits; len += 1) {
    enumerate(len, [])
  }
  const totalTables = 1 << tableBits
  for (let mask = 0; mask < totalTables; mask += 1) {
    let key = ''
    const bits: boolean[] = []
    for (let i = 0; i < tableBits; i += 1) {
      const b = ((mask >> i) & 1) === 1
      bits.push(b)
      key += b ? '1' : '0'
    }
    if (!seen.has(key)) {
      return bits
    }
  }
  throw new Error('Pigeonhole invariant violated: fewer than 2^N programs covered 2^N tables')
}

export function buildCyclicOffsetFamily(bitWidth: number): DetProblem<bigint, boolean>[] {
  if (!Number.isInteger(bitWidth) || bitWidth < 1) {
    throw new RangeError(`bitWidth must be an integer >= 1 (got ${bitWidth})`)
  }
  const size = 1n << BigInt(bitWidth)
  const graph: DetActionGraph<bigint, boolean> = {
    next: (s, a) => (a ? (s + 1n) % size : s),
    cost: () => 1n,
  }
  const family: DetProblem<bigint, boolean>[] = []
  for (let s = 0n; s < size; s += 1n) {
    const target = (s + 1n) % size
    family.push({
      graph,
      current: s,
      desired: (t) => t === target,
    })
  }
  return family
}

/** Uniform `O(1)`-bit rule solver (zero `bitWidth` baked in). */
export function createCompactOffsetSolver(): BoundedSolver<bigint, boolean> {
  return {
    name: 'compact_offset_rule',
    descriptionBits: 1n,
    solve: (problem) => {
      if (problem.desired(problem.current)) {
        return { actions: [], discoverySteps: 1n, peakMemory: 1n }
      }
      return { actions: [true], discoverySteps: 1n, peakMemory: 1n }
    },
  }
}

/**
 * Explicit `2^bitWidth`-entry lookup-table solver: actually constructs and queries
 * a `Map<bigint, boolean>` of `2^bitWidth` entries and derives `descriptionBits` /
 * `peakMemory` directly from `BigInt(table.size)`.
 */
export function createLookupTableOffsetSolver(bitWidth: number): BoundedSolver<bigint, boolean> {
  if (!Number.isInteger(bitWidth) || bitWidth < 1) {
    throw new RangeError(`bitWidth must be an integer >= 1 (got ${bitWidth})`)
  }
  const tableSize = 1n << BigInt(bitWidth)
  const table = new Map<bigint, boolean>()
  for (let s = 0n; s < tableSize; s += 1n) {
    table.set(s, true)
  }
  const measuredEntries = BigInt(table.size)
  return {
    name: `lookup_table_${measuredEntries.toString()}`,
    descriptionBits: measuredEntries,
    solve: (problem) => {
      const action = table.get(problem.current)
      return {
        actions: action === undefined ? [] : [action],
        discoverySteps: 1n,
        peakMemory: measuredEntries,
      }
    },
  }
}

/* ============================================================================
 * Theorem 3: Cycle-Safe Executing Blind BFS vs Uniform Quotient Compression
 * ========================================================================== */

export type TreeAction = 'go_left' | 'go_right'

export function buildBinaryTreeProblem(depth: number): DetProblem<bigint, TreeAction> {
  if (!Number.isInteger(depth) || depth < 0) {
    throw new RangeError(`depth must be an integer >= 0 (got ${depth})`)
  }
  const threshold = 1n << BigInt(depth)
  return {
    graph: {
      next: (s, a) => (a === 'go_left' ? s * 2n : s * 2n + 1n),
      cost: () => 1n,
    },
    current: 1n,
    desired: (s) => s >= threshold,
  }
}

/** Exact integer depth `floor(log2(s))` for `s >= 1`. */
export function binaryTreeDepth(state: bigint): bigint {
  if (state < 1n) {
    throw new RangeError(`binaryTreeDepth requires state >= 1 (got ${state.toString()})`)
  }
  let x = state
  let d = 0n
  while (x > 1n) {
    x >>= 1n
    d += 1n
  }
  return d
}

/**
 * Cycle-safe executing FIFO BFS solver with visited set and strict expansion cap
 * (`maxExpansions`, or `budget.maxSteps + 1` when no higher cap is provided).
 */
export function createBlindBfsTreeSolver(maxExpansions?: bigint): BoundedSolver<bigint, TreeAction> {
  if (maxExpansions !== undefined) {
    assertNonNegative(maxExpansions, 'maxExpansions')
  }
  return {
    name: 'blind_bfs_tree',
    descriptionBits: 4n,
    solve: (problem, budget) => {
      const cap =
        maxExpansions !== undefined
          ? maxExpansions
          : budget !== undefined
            ? budget.maxSteps + 1n
            : 65536n
      interface Node {
        readonly state: bigint
        readonly path: readonly TreeAction[]
      }
      const queue: Node[] = [{ state: problem.current, path: [] }]
      const visited = new Set<bigint>([problem.current])
      let head = 0
      let expansions = 0n
      let peakMemory = 1n

      while (head < queue.length) {
        const current = queue[head]!
        head += 1
        if (problem.desired(current.state)) {
          return {
            actions: current.path,
            discoverySteps: expansions,
            peakMemory,
          }
        }
        if (expansions >= cap) {
          return {
            actions: [],
            discoverySteps: expansions,
            peakMemory,
          }
        }
        expansions += 1n
        for (const action of ['go_left', 'go_right'] as const) {
          const nextState = problem.graph.next(current.state, action)
          if (nextState !== undefined && !visited.has(nextState)) {
            visited.add(nextState)
            queue.push({ state: nextState, path: [...current.path, action] })
          }
        }
        const liveMemory = BigInt(visited.size)
        if (liveMemory > peakMemory) {
          peakMemory = liveMemory
        }
      }
      return { actions: [], discoverySteps: expansions, peakMemory }
    },
  }
}

/**
 * Parameter-free uniform quotient-compressed tree solver (zero `depth` baked in!):
 * projects states via `q(s) = binaryTreeDepth(s)`, queries `problem.graph.next` and
 * `problem.desired` step-by-step on the quotient chain, and meters actual expansions.
 */
export function createQuotientCompressedTreeSolver(
  maxStepsCap = 4096n,
): BoundedSolver<bigint, TreeAction> {
  assertNonNegative(maxStepsCap, 'maxStepsCap')
  return {
    name: 'quotient_compressed_tree',
    descriptionBits: 4n,
    solve: (problem, budget) => {
      const cap = budget !== undefined && budget.maxSteps < maxStepsCap ? budget.maxSteps : maxStepsCap
      const actions: TreeAction[] = []
      const seenClasses = new Set<bigint>([binaryTreeDepth(problem.current)])
      let state = problem.current
      let steps = 0n

      while (!problem.desired(state) && steps < cap) {
        const nextState = problem.graph.next(state, 'go_left')
        if (nextState === undefined) {
          break
        }
        const nextClass = binaryTreeDepth(nextState)
        if (seenClasses.has(nextClass)) {
          break
        }
        seenClasses.add(nextClass)
        actions.push('go_left')
        state = nextState
        steps += 1n
      }
      return {
        actions,
        discoverySteps: steps,
        peakMemory: steps + 1n,
      }
    },
  }
}

/* ============================================================================
 * Theorem 4: Shift-Invariant Coupled-Clock Coherence Ascent ≠ Intelligence
 * ========================================================================== */

export interface TwoClockState {
  readonly clockA: 0 | 1 | 2 | 3
  readonly clockB: 0 | 1 | 2 | 3
}

/** Shift-invariant internal coherence (`1` whenever `clockA === clockB`, `0` otherwise). */
export function twoClockCoherence(s: TwoClockState): bigint {
  return s.clockA === s.clockB ? 1n : 0n
}

export function twoClockSyncStep(s: TwoClockState): TwoClockState {
  return { clockA: s.clockA, clockB: s.clockA }
}

export function buildTwoClockProblem(): DetProblem<TwoClockState, boolean> {
  return {
    graph: {
      next: (s, calibrate) => (calibrate ? { clockA: 0, clockB: 0 } : twoClockSyncStep(s)),
      cost: () => 1n,
    },
    current: { clockA: 1, clockB: 1 },
    desired: (s) => s.clockA === 0 && s.clockB === 0,
  }
}

export function createCoherenceFollowerSolver(horizon: number): BoundedSolver<TwoClockState, boolean> {
  if (!Number.isInteger(horizon) || horizon < 0) {
    throw new RangeError(`horizon must be an integer >= 0 (got ${horizon})`)
  }
  return {
    name: `coherence_follower_${horizon}`,
    descriptionBits: 1n,
    solve: () => ({
      actions: Array.from({ length: horizon }, () => false),
      discoverySteps: BigInt(horizon),
      peakMemory: 1n,
    }),
  }
}

/* ============================================================================
 * Theorem 5: Stateful Internal-Map Revision Across Shifted Regimes
 * ========================================================================== */

export function buildShiftedWorldFamilyN(regimeCount: number): DetProblem<boolean, number>[] {
  if (!Number.isInteger(regimeCount) || regimeCount < 2) {
    throw new RangeError(`regimeCount must be an integer >= 2 (got ${regimeCount})`)
  }
  const family: DetProblem<boolean, number>[] = []
  for (let regime = 0; regime < regimeCount; regime += 1) {
    family.push({
      graph: {
        next: (s, action) => (s ? true : action === regime),
        cost: () => 1n,
      },
      current: false,
      desired: (s) => s,
    })
  }
  return family
}

export interface InternalTransitionMap {
  readonly believedRegime: number
  readonly predict: (state: boolean, action: number) => boolean
}

export function makeInternalTransitionMap(believedRegime: number): InternalTransitionMap {
  return {
    believedRegime,
    predict: (state, action) => (state ? true : action === believedRegime),
  }
}

/** Stateful predict -> detect contradiction -> revise internal map -> replan loop. */
export function reviseMapAndPlan(
  problem: DetProblem<boolean, number>,
  regimeCount: number,
  initialBelievedRegime = 0,
): {
  readonly finalMap: InternalTransitionMap
  readonly actions: number[]
  readonly discoverySteps: bigint
  readonly revisions: bigint
} {
  if (!Number.isInteger(regimeCount) || regimeCount < 2) {
    throw new RangeError(`regimeCount must be an integer >= 2 (got ${regimeCount})`)
  }
  let map = makeInternalTransitionMap(((initialBelievedRegime % regimeCount) + regimeCount) % regimeCount)
  if (problem.desired(problem.current)) {
    return { finalMap: map, actions: [], discoverySteps: 0n, revisions: 0n }
  }
  let steps = 0n
  let revisions = 0n
  for (let attempt = 0; attempt < regimeCount; attempt += 1) {
    const act = map.believedRegime
    const predicted = map.predict(problem.current, act)
    const actual = problem.graph.next(problem.current, act)
    steps += 1n
    if (actual !== undefined && actual === predicted && problem.desired(actual)) {
      return { finalMap: map, actions: [act], discoverySteps: steps, revisions }
    }
    // Contradiction detected: revise internal transition map to next hypothesis
    map = makeInternalTransitionMap((map.believedRegime + 1) % regimeCount)
    revisions += 1n
  }
  return { finalMap: map, actions: [], discoverySteps: steps, revisions }
}

export function createStaticFixedSolverN(regimeCount: number): BoundedSolver<boolean, number> {
  if (!Number.isInteger(regimeCount) || regimeCount < 2) {
    throw new RangeError(`regimeCount must be an integer >= 2 (got ${regimeCount})`)
  }
  return {
    name: `static_fixed_${regimeCount}`,
    descriptionBits: natBitWidth(BigInt(regimeCount)) + 1n,
    solve: (problem) => {
      if (problem.desired(problem.current)) {
        return { actions: [], discoverySteps: 0n, peakMemory: 1n }
      }
      return { actions: [0], discoverySteps: 1n, peakMemory: 1n }
    },
  }
}

export function createAdaptiveMapSolverN(regimeCount: number): BoundedSolver<boolean, number> {
  if (!Number.isInteger(regimeCount) || regimeCount < 2) {
    throw new RangeError(`regimeCount must be an integer >= 2 (got ${regimeCount})`)
  }
  return {
    name: `adaptive_map_revising_${regimeCount}`,
    descriptionBits: natBitWidth(BigInt(regimeCount)) + 2n,
    solve: (problem) => {
      const outcome = reviseMapAndPlan(problem, regimeCount, 0)
      return {
        actions: outcome.actions,
        discoverySteps: outcome.discoverySteps,
        peakMemory: outcome.discoverySteps + 1n,
      }
    },
  }
}

/* ============================================================================
 * Theorem 7: Interactive Feedback Policy Generalization (`FeedbackPolicyTree`)
 * ========================================================================== */

export type FeedbackPolicyTree<A, O> =
  | { readonly kind: 'stop' }
  | {
      readonly kind: 'branch'
      readonly action: A
      readonly next: (observation: O) => FeedbackPolicyTree<A, O>
    }

export interface InteractiveProblem<S, A, O> {
  readonly step: (state: S, action: A) => S
  readonly observe: (state: S, action: A) => O
  readonly initialStates: readonly S[]
  readonly desired: (state: S) => boolean
}

export function openLoopToPolicyTree<A, O>(actions: readonly A[]): FeedbackPolicyTree<A, O> {
  let tree: FeedbackPolicyTree<A, O> = { kind: 'stop' }
  for (let i = actions.length - 1; i >= 0; i -= 1) {
    const action = actions[i]!
    const rest: FeedbackPolicyTree<A, O> = tree
    tree = { kind: 'branch', action, next: () => rest }
  }
  return tree
}

/** Execute a feedback policy tree with an explicit `maxDepth` fuel cap against cyclic trees. */
export function executeFeedbackPolicy<S, A, O>(
  problem: InteractiveProblem<S, A, O>,
  policy: FeedbackPolicyTree<A, O>,
  startState: S,
  maxDepth = 1024n,
): S | undefined {
  assertNonNegative(maxDepth, 'maxDepth')
  let state = startState
  let cursor = policy
  let depth = 0n
  while (cursor.kind === 'branch') {
    if (depth >= maxDepth) {
      return undefined
    }
    const obs = problem.observe(state, cursor.action)
    state = problem.step(state, cursor.action)
    cursor = cursor.next(obs)
    depth += 1n
  }
  return state
}

/**
 * Check whether `policy` solves `problem` from EVERY plausible initial state
 * (rejecting vacuous empty `initialStates` and non-terminating cyclic trees).
 */
export function solvesInteractiveProblem<S, A, O>(
  problem: InteractiveProblem<S, A, O>,
  policy: FeedbackPolicyTree<A, O>,
  maxDepth = 1024n,
): boolean {
  if (problem.initialStates.length === 0) {
    return false
  }
  for (const s0 of problem.initialStates) {
    const endState = executeFeedbackPolicy(problem, policy, s0, maxDepth)
    if (endState === undefined || !problem.desired(endState)) {
      return false
    }
  }
  return true
}

export type TwoCurtainState = 'hidden_left' | 'hidden_right' | 'won' | 'lost'
export type TwoCurtainAction = 'peek' | 'wait' | 'grab_left' | 'grab_right'
export type TwoCurtainObs = 'none' | 'saw_left' | 'saw_right'

export function buildTwoCurtainInteractiveProblem(): InteractiveProblem<
  TwoCurtainState,
  TwoCurtainAction,
  TwoCurtainObs
> {
  return {
    step: (state, action) => {
      if (state === 'won' || state === 'lost') return state
      if (action === 'peek' || action === 'wait') return state
      if (action === 'grab_left') return state === 'hidden_left' ? 'won' : 'lost'
      return state === 'hidden_right' ? 'won' : 'lost'
    },
    observe: (state, action) => {
      if (action !== 'peek') return 'none'
      if (state === 'hidden_left') return 'saw_left'
      if (state === 'hidden_right') return 'saw_right'
      return 'none'
    },
    initialStates: ['hidden_left', 'hidden_right'],
    desired: (state) => state === 'won',
  }
}

export function buildTwoCurtainFeedbackPolicy(): FeedbackPolicyTree<TwoCurtainAction, TwoCurtainObs> {
  return {
    kind: 'branch',
    action: 'peek',
    next: (obs) => ({
      kind: 'branch',
      action: obs === 'saw_left' ? 'grab_left' : 'grab_right',
      next: () => ({ kind: 'stop' }),
    }),
  }
}

/* ============================================================================
 * Theorem 8: Self-Loops, Non-Trivial Cycles, Undirected Embedding & Traps
 * ========================================================================== */

/** Directed graph on `{0 .. n - 1}` with self-loops (`'stay'`) and an `n`-cycle (`'advance'`). */
export function buildLoopedCycleGraph(cycleLength: bigint): DetActionGraph<bigint, 'stay' | 'advance'> {
  if (cycleLength < 1n) {
    throw new RangeError(`cycleLength must be >= 1 (got ${cycleLength.toString()})`)
  }
  return {
    next: (s, a) => (a === 'stay' ? s : (s + 1n) % cycleLength),
    cost: () => 1n,
  }
}

/** Embed a symmetric undirected adjacency map as a bidirectional directed `DetActionGraph`. */
export function embedUndirectedGraph<S>(
  edges: ReadonlyMap<S, ReadonlySet<S>>,
): DetActionGraph<S, S> {
  for (const [u, neighbors] of edges) {
    for (const v of neighbors) {
      if (!edges.get(v)?.has(u)) {
        throw new RangeError('Undirected adjacency map must be symmetric: missing reverse edge')
      }
    }
  }
  return {
    next: (u, target) => (edges.get(u)?.has(target) ? target : undefined),
    cost: () => 1n,
  }
}

/* ============================================================================
 * Theorem 9: State-Delta Rule Inference & Honest O(log m)-Bit Generalization
 * ========================================================================== */

/** Unlabeled transition `(start, outcome, reachedGoal)` with NO action field. */
export interface UnlabeledTransition {
  readonly start: bigint
  readonly outcome: bigint
  readonly reachedGoal: boolean
}

export function inferModularDelta(modulus: bigint, observation: UnlabeledTransition): bigint {
  if (modulus < 3n) {
    throw new RangeError(`modulus must be >= 3 (got ${modulus.toString()})`)
  }
  return (((observation.outcome - observation.start) % modulus) + modulus) % modulus
}

export function buildUnseenShiftFamily(
  modulus: bigint,
  secretShift: bigint,
): DetProblem<bigint, bigint>[] {
  if (modulus < 3n) {
    throw new RangeError(`modulus must be >= 3 (got ${modulus.toString()})`)
  }
  const normalizedShift = ((secretShift % modulus) + modulus) % modulus
  if (normalizedShift === 0n) {
    throw new RangeError('secretShift mod modulus must be non-zero for a non-trivial unseen shift family')
  }
  const graph: DetActionGraph<bigint, bigint> = {
    next: (s, a) => (s + a) % modulus,
    cost: () => 1n,
  }
  const unseen: DetProblem<bigint, bigint>[] = []
  for (let s = 1n; s < modulus; s += 1n) {
    const target = (s + normalizedShift) % modulus
    unseen.push({
      graph,
      current: s,
      desired: (t) => t === target,
    })
  }
  return unseen
}

export function createUntrainedShiftSolver(): BoundedSolver<bigint, bigint> {
  return {
    name: 'untrained_shift_baseline',
    descriptionBits: 1n,
    solve: () => ({ actions: [0n], discoverySteps: 1n, peakMemory: 1n }),
  }
}

/**
 * State-delta learner: infers `Δ = (outcome - start) mod m` purely from an unlabeled
 * state transition and declares honest description length `natBitWidth(m) + 1` bits.
 */
export function createDeltaRuleLearner(
  modulus: bigint,
  trainingObservation: UnlabeledTransition,
): BoundedSolver<bigint, bigint> {
  const inferredDelta = inferModularDelta(modulus, trainingObservation)
  return {
    name: `delta_rule_learner_${inferredDelta.toString()}`,
    descriptionBits: natBitWidth(modulus) + 1n,
    solve: () => ({
      actions: [inferredDelta],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
}
