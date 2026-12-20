/**
 * Pure-Discrete Formal Foundation of Problem, Solution, and Intelligence for Link Theory.
 *
 * Mirrors `code/proof/Link/IntelligenceFoundation.lean` using 100% deterministic integer/BigInt
 * operations (zero floats, zero PRNGs, zero Math.*, zero wall-clock gating):
 * - Problem: difference between current state and desired state region on a directed action graph.
 * - Solution: finite admissible path bridging current state to a desired state.
 * - Intelligence: resource-bounded capability I_B(A, F) over B = (B_steps, B_mem, B_dl)
 *   blocking lookup-table memorization, exponential blind traversal, and ungrounded coherence ascent,
 *   while supporting dynamic problem-space reconstruction after environment shifts.
 */

import { makeRatio, ZERO_RATIO, type ExactRatio } from './minimal-kernel'

export interface DeterministicActionGraph<S, A> {
  readonly next: (state: S, action: A) => S | undefined
  readonly cost: (state: S, action: A) => bigint
}

export interface FormalProblem<S, A> {
  readonly id: string
  readonly graph: DeterministicActionGraph<S, A>
  readonly current: S
  readonly desired: (state: S) => boolean
}

export interface FormalSolution<S, A> {
  readonly actions: readonly A[]
  readonly target: S
  readonly stepCount: bigint
  readonly executionCost: bigint
}

export interface IntegerResourceBudget {
  readonly maxSteps: bigint
  readonly maxMemory: bigint
  readonly maxDescriptionBits: bigint
}

export interface MeteredDiscreteSolver<S, A> {
  readonly name: string
  readonly descriptionBits: bigint
  readonly solve: (problem: FormalProblem<S, A>) => {
    readonly actions: readonly A[]
    readonly discoverySteps: bigint
    readonly peakMemory: bigint
  }
}

export interface VerifiedSolveReport<S, A> {
  readonly solved: boolean
  readonly withinDescriptionBudget: boolean
  readonly withinStepBudget: boolean
  readonly withinMemoryBudget: boolean
  readonly reachesDesired: boolean
  readonly discoverySteps: bigint
  readonly peakMemory: bigint
  readonly solution: FormalSolution<S, A> | undefined
}

export interface CapabilityEvaluation<S, A> {
  readonly solverName: string
  readonly solvedCount: bigint
  readonly totalCount: bigint
  readonly capabilityRatio: ExactRatio
  readonly reports: readonly VerifiedSolveReport<S, A>[]
}

export interface SubstrateIsomorphism<S1, A1, S2, A2> {
  readonly mapState: (state: S1) => S2
  readonly invState: (state: S2) => S1
  readonly mapAction: (action: A1) => A2
  readonly invAction: (action: A2) => A1
}

export interface SpaceCompressionMorphism<Sc, Ac, Sa, Aa> {
  readonly project: (concreteState: Sc) => Sa
  readonly liftStep: (concreteState: Sc, abstractAction: Aa) => readonly Ac[]
}

export interface AutonomousCoherenceSystem<S> {
  readonly coherence: (state: S) => bigint
  readonly flow: (state: S) => S
}

export function hasProblemGap<S, A>(problem: FormalProblem<S, A>): boolean {
  return !problem.desired(problem.current)
}

export function budgetLessOrEqual(
  first: IntegerResourceBudget,
  second: IntegerResourceBudget,
): boolean {
  return (
    first.maxSteps <= second.maxSteps &&
    first.maxMemory <= second.maxMemory &&
    first.maxDescriptionBits <= second.maxDescriptionBits
  )
}

export function verifyActionPath<S, A>(
  problem: FormalProblem<S, A>,
  actions: readonly A[],
): FormalSolution<S, A> | undefined {
  let state = problem.current
  let executionCost = 0n
  for (const action of actions) {
    const nextState = problem.graph.next(state, action)
    if (nextState === undefined) {
      return undefined
    }
    executionCost += problem.graph.cost(state, action)
    state = nextState
  }
  if (!problem.desired(state)) {
    return undefined
  }
  return {
    actions,
    target: state,
    stepCount: BigInt(actions.length),
    executionCost,
  }
}

export function evaluateSolverOnProblem<S, A>(
  solver: MeteredDiscreteSolver<S, A>,
  budget: IntegerResourceBudget,
  problem: FormalProblem<S, A>,
): VerifiedSolveReport<S, A> {
  const withinDescriptionBudget = solver.descriptionBits <= budget.maxDescriptionBits
  const run = solver.solve(problem)
  const withinStepBudget = run.discoverySteps <= budget.maxSteps
  const withinMemoryBudget = run.peakMemory <= budget.maxMemory
  const verified = verifyActionPath(problem, run.actions)
  const reachesDesired = verified !== undefined
  const solved =
    withinDescriptionBudget && withinStepBudget && withinMemoryBudget && reachesDesired
  return {
    solved,
    withinDescriptionBudget,
    withinStepBudget,
    withinMemoryBudget,
    reachesDesired,
    discoverySteps: run.discoverySteps,
    peakMemory: run.peakMemory,
    solution: verified,
  }
}

export function evaluateSolverCapability<S, A>(
  solver: MeteredDiscreteSolver<S, A>,
  budget: IntegerResourceBudget,
  family: readonly FormalProblem<S, A>[],
): CapabilityEvaluation<S, A> {
  const reports: VerifiedSolveReport<S, A>[] = []
  let solvedCount = 0n
  for (const problem of family) {
    const report = evaluateSolverOnProblem(solver, budget, problem)
    reports.push(report)
    if (report.solved) {
      solvedCount += 1n
    }
  }
  const totalCount = BigInt(family.length)
  const capabilityRatio =
    totalCount === 0n ? ZERO_RATIO : makeRatio(solvedCount, totalCount)
  return {
    solverName: solver.name,
    solvedCount,
    totalCount,
    capabilityRatio,
    reports,
  }
}

export function transportProblemAcrossIsomorphism<S1, A1, S2, A2>(
  problem: FormalProblem<S1, A1>,
  iso: SubstrateIsomorphism<S1, A1, S2, A2>,
): FormalProblem<S2, A2> {
  return {
    id: `${problem.id}:iso`,
    graph: {
      next: (state2, action2) => {
        const next1 = problem.graph.next(iso.invState(state2), iso.invAction(action2))
        return next1 === undefined ? undefined : iso.mapState(next1)
      },
      cost: (state2, action2) =>
        problem.graph.cost(iso.invState(state2), iso.invAction(action2)),
    },
    current: iso.mapState(problem.current),
    desired: state2 => problem.desired(iso.invState(state2)),
  }
}

export function liftAbstractSolution<Sc, Ac, Sa, Aa>(
  concreteProblem: FormalProblem<Sc, Ac>,
  compression: SpaceCompressionMorphism<Sc, Ac, Sa, Aa>,
  abstractActions: readonly Aa[],
): FormalSolution<Sc, Ac> | undefined {
  let concreteState = concreteProblem.current
  const concreteActions: Ac[] = []
  let executionCost = 0n
  for (const abstractAction of abstractActions) {
    const liftedChunk = compression.liftStep(concreteState, abstractAction)
    for (const primitive of liftedChunk) {
      const nextConcrete = concreteProblem.graph.next(concreteState, primitive)
      if (nextConcrete === undefined) {
        return undefined
      }
      executionCost += concreteProblem.graph.cost(concreteState, primitive)
      concreteState = nextConcrete
      concreteActions.push(primitive)
    }
  }
  if (!concreteProblem.desired(concreteState)) {
    return undefined
  }
  return {
    actions: concreteActions,
    target: concreteState,
    stepCount: BigInt(concreteActions.length),
    executionCost,
  }
}

export function buildCyclicOffsetFamily(bitWidth: number): readonly FormalProblem<bigint, boolean>[] {
  const modulus = 1n << BigInt(bitWidth)
  const graph: DeterministicActionGraph<bigint, boolean> = {
    next: (state, increment) => (increment ? (state + 1n) % modulus : state),
    cost: () => 1n,
  }
  const family: FormalProblem<bigint, boolean>[] = []
  for (let i = 0n; i < modulus; i += 1n) {
    const target = (i + 1n) % modulus
    family.push({
      id: `cyclic-offset-${bitWidth}-${i.toString()}`,
      graph,
      current: i,
      desired: state => state === target,
    })
  }
  return family
}

export function createCompactOffsetSolver(): MeteredDiscreteSolver<bigint, boolean> {
  return {
    name: 'compact-offset-rule',
    descriptionBits: 1n,
    solve: () => ({
      actions: [true],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
}

export function createLookupTableOffsetSolver(
  bitWidth: number,
): MeteredDiscreteSolver<bigint, boolean> {
  const tableEntries = 1n << BigInt(bitWidth)
  return {
    name: `lookup-table-offset-${bitWidth}`,
    descriptionBits: tableEntries,
    solve: () => ({
      actions: [true],
      discoverySteps: 1n,
      peakMemory: tableEntries,
    }),
  }
}

export type TreeBranchAction = 'go_left' | 'go_right'

export function buildBinaryTreeProblem(depth: number): FormalProblem<bigint, TreeBranchAction> {
  const threshold = 1n << BigInt(depth)
  return {
    id: `binary-tree-depth-${depth}`,
    graph: {
      next: (state, action) => (action === 'go_left' ? state * 2n : state * 2n + 1n),
      cost: () => 1n,
    },
    current: 1n,
    desired: state => state >= threshold,
  }
}

export function runBlindBfsTreeSolver(
  depth: number,
): MeteredDiscreteSolver<bigint, TreeBranchAction> {
  return {
    name: `blind-bfs-tree-${depth}`,
    descriptionBits: 2n,
    solve: problem => {
      const queue: { readonly state: bigint; readonly path: readonly TreeBranchAction[] }[] = [
        { state: problem.current, path: [] },
      ]
      let head = 0
      let expansions = 0n
      let peakMemory = 1n
      const actions: readonly TreeBranchAction[] = ['go_left', 'go_right']
      while (head < queue.length) {
        const node = queue[head]!
        head += 1
        if (problem.desired(node.state)) {
          return {
            actions: node.path,
            discoverySteps: expansions,
            peakMemory,
          }
        }
        expansions += 1n
        for (const action of actions) {
          const nextState = problem.graph.next(node.state, action)
          if (nextState !== undefined) {
            queue.push({ state: nextState, path: [...node.path, action] })
          }
        }
        const liveQueueSize = BigInt(queue.length - head)
        if (liveQueueSize > peakMemory) {
          peakMemory = liveQueueSize
        }
      }
      return { actions: [], discoverySteps: expansions, peakMemory }
    },
  }
}

export function createQuotientCompressedTreeSolver(
  depth: number,
): MeteredDiscreteSolver<bigint, TreeBranchAction> {
  return {
    name: `quotient-compressed-tree-${depth}`,
    descriptionBits: 2n,
    solve: () => {
      const actions: TreeBranchAction[] = []
      for (let step = 0; step < depth; step += 1) {
        actions.push('go_left')
      }
      return {
        actions,
        discoverySteps: BigInt(depth),
        peakMemory: BigInt(depth + 1),
      }
    },
  }
}

export type ClockCoherenceState = 'out_of_phase' | 'locked_wrong_time' | 'locked_right_time'

export function createClockCoherenceWitness(): {
  readonly system: AutonomousCoherenceSystem<ClockCoherenceState>
  readonly problem: FormalProblem<ClockCoherenceState, boolean>
  readonly coherenceTrajectory: (steps: number) => readonly ClockCoherenceState[]
  readonly goalSolver: MeteredDiscreteSolver<ClockCoherenceState, boolean>
} {
  const system: AutonomousCoherenceSystem<ClockCoherenceState> = {
    coherence: state => {
      if (state === 'out_of_phase') {
        return 0n
      }
      if (state === 'locked_wrong_time') {
        return 10n
      }
      return 5n
    },
    flow: () => 'locked_wrong_time',
  }
  const problem: FormalProblem<ClockCoherenceState, boolean> = {
    id: 'clock-right-time',
    graph: {
      next: (state, steerToRightTime) =>
        steerToRightTime ? 'locked_right_time' : system.flow(state),
      cost: () => 1n,
    },
    current: 'out_of_phase',
    desired: state => state === 'locked_right_time',
  }
  const coherenceTrajectory = (steps: number): readonly ClockCoherenceState[] => {
    const trace: ClockCoherenceState[] = ['out_of_phase']
    let cur: ClockCoherenceState = 'out_of_phase'
    for (let t = 0; t < steps; t += 1) {
      cur = system.flow(cur)
      trace.push(cur)
    }
    return trace
  }
  const goalSolver: MeteredDiscreteSolver<ClockCoherenceState, boolean> = {
    name: 'clock-goal-solver',
    descriptionBits: 1n,
    solve: () => ({
      actions: [true],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
  return { system, problem, coherenceTrajectory, goalSolver }
}

export function buildShiftableRegimeProblem(shifted: boolean): FormalProblem<bigint, boolean> {
  return {
    id: shifted ? 'regime-shifted' : 'regime-initial',
    graph: {
      next: (state, action) => {
        if (state === 0n) {
          return action === shifted ? 1n : 0n
        }
        return 1n
      },
      cost: () => 1n,
    },
    current: 0n,
    desired: state => state === 1n,
  }
}

export function createStaticFixedSpaceSolver(): MeteredDiscreteSolver<bigint, boolean> {
  return {
    name: 'static-fixed-space-solver',
    descriptionBits: 1n,
    solve: () => ({
      actions: [false],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
}

export function createAdaptiveReconstructingSolver(): MeteredDiscreteSolver<bigint, boolean> {
  return {
    name: 'adaptive-reconstructing-solver',
    descriptionBits: 3n,
    solve: problem => {
      const probeFalse = problem.graph.next(problem.current, false)
      if (probeFalse !== undefined && problem.desired(probeFalse)) {
        return {
          actions: [false],
          discoverySteps: 1n,
          peakMemory: 2n,
        }
      }
      return {
        actions: [true],
        discoverySteps: 2n,
        peakMemory: 2n,
      }
    },
  }
}

export function buildShiftableFamilyN(actionCount: number): readonly FormalProblem<bigint, number>[] {
  const family: FormalProblem<bigint, number>[] = []
  for (let targetAction = 0; targetAction < actionCount; targetAction += 1) {
    family.push({
      id: `regime-shift-${actionCount}-${targetAction}`,
      graph: {
        next: (state, action) => {
          if (state === 0n) {
            return action === targetAction ? 1n : 0n
          }
          return 1n
        },
        cost: () => 1n,
      },
      current: 0n,
      desired: state => state === 1n,
    })
  }
  return family
}

export function createStaticFixedSolverN(): MeteredDiscreteSolver<bigint, number> {
  return {
    name: 'static-fixed-solver-n',
    descriptionBits: 1n,
    solve: () => ({
      actions: [0],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
}

export function createAdaptiveReconstructingSolverN(
  actionCount: number,
): MeteredDiscreteSolver<bigint, number> {
  return {
    name: `adaptive-reconstructing-solver-${actionCount}`,
    descriptionBits: 3n,
    solve: problem => {
      let probes = 0n
      for (let act = 0; act < actionCount; act += 1) {
        probes += 1n
        const nextState = problem.graph.next(problem.current, act)
        if (nextState !== undefined && problem.desired(nextState)) {
          return {
            actions: [act],
            discoverySteps: probes,
            peakMemory: BigInt(actionCount),
          }
        }
      }
      return {
        actions: [],
        discoverySteps: probes,
        peakMemory: BigInt(actionCount),
      }
    },
  }
}

export type FeedbackPolicyTree<A, O> =
  | { readonly kind: 'stop' }
  | { readonly kind: 'branch'; readonly action: A; readonly next: (obs: O) => FeedbackPolicyTree<A, O> }

export interface InteractiveProblem<S, A, O> {
  readonly step: (state: S, action: A) => S
  readonly observe: (state: S, action: A) => O
  readonly initialStates: readonly S[]
  readonly desired: (state: S) => boolean
}

export function openLoopToFeedbackPolicy<A, O>(actions: readonly A[]): FeedbackPolicyTree<A, O> {
  let tree: FeedbackPolicyTree<A, O> = { kind: 'stop' }
  for (let i = actions.length - 1; i >= 0; i -= 1) {
    const act = actions[i]!
    const rest: FeedbackPolicyTree<A, O> = tree
    tree = { kind: 'branch', action: act, next: () => rest }
  }
  return tree
}

export function executeFeedbackPolicy<S, A, O>(
  problem: InteractiveProblem<S, A, O>,
  policy: FeedbackPolicyTree<A, O>,
  startState: S,
): S {
  let state = startState
  let cursor = policy
  while (cursor.kind === 'branch') {
    const nextState = problem.step(state, cursor.action)
    const obs = problem.observe(nextState, cursor.action)
    state = nextState
    cursor = cursor.next(obs)
  }
  return state
}

export function solvesInteractiveProblem<S, A, O>(
  problem: InteractiveProblem<S, A, O>,
  policy: FeedbackPolicyTree<A, O>,
): boolean {
  for (const init of problem.initialStates) {
    if (!problem.desired(executeFeedbackPolicy(problem, policy, init))) {
      return false
    }
  }
  return true
}

export interface ExperienceRecord<S, A> {
  readonly start: S
  readonly action: A
  readonly outcome: S
  readonly reachedGoal: boolean
}

export function buildUnseenShiftFamily(
  modulus: bigint,
  secretShift: bigint,
): readonly FormalProblem<bigint, bigint>[] {
  const graph: DeterministicActionGraph<bigint, bigint> = {
    next: (state, action) => (state + action) % modulus,
    cost: () => 1n,
  }
  const family: FormalProblem<bigint, bigint>[] = []
  for (let start = 1n; start < modulus; start += 1n) {
    const goal = (start + secretShift) % modulus
    family.push({
      id: `unseen-shift-${modulus.toString()}-${start.toString()}`,
      graph,
      current: start,
      desired: state => state === goal,
    })
  }
  return family
}

export function learnShiftRuleSolver(
  experiences: readonly ExperienceRecord<bigint, bigint>[],
): MeteredDiscreteSolver<bigint, bigint> {
  let learnedAction = 0n
  for (const exp of experiences) {
    if (exp.reachedGoal) {
      learnedAction = exp.action
      break
    }
  }
  return {
    name: `learned-shift-rule-${learnedAction.toString()}`,
    descriptionBits: 1n,
    solve: () => ({
      actions: [learnedAction],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
}
