/**
 * Universal Resource-Bounded Discrete Problem Solver (Link Theory)
 *
 * Implements ONE single general, domain-agnostic, 100% deterministic problem-solving
 * engine (`solveUniversalProblem`) operating strictly on the abstract `UniversalDiscreteProblem<S, A>`
 * interface (`initialState`, `encodeState`, `actionsFor`, `step`, `isViable`, `isGoal`).
 *
 * Scale-Invariant Principle:
 *   Whether a problem lives at the object scale (navigating a concept world), the sensor
 *   scale (recovering a unique consistent state under bounded sensor glitches), the belief
 *   scale (finding a reset-free viable homing path on irreversible worlds), the abstraction
 *   scale (discovering a contradiction-free minimal feature mask from raw integer streams),
 *   or the structural-analogy scale (discovering a verified bijection between scrambled
 *   concept worlds), EVERY scale is an instance of the exact same `UniversalDiscreteProblem`
 *   and is solved by this ONE single solver with ZERO domain-specific solver branches.
 *
 * Scope & Assumptions:
 *   - Pure discrete exact-integer (`bigint`) cost, step, and memory metering (zero floats,
 *     zero PRNGs, zero `Math.*`, zero wall-clock calls).
 *   - Strictly fail-closed under `maxExpansions` and `maxMemoryStates` caps: if a dropped
 *     state under `maxMemoryStates` has cost strictly below a popped goal, the solver fails
 *     closed with `'memory_budget_exhausted'` rather than silently returning a suboptimal path.
 *   - Guarantees minimum-cost optimal solutions for non-negative integer step costs whenever
 *     the optimal path lies within `(maxExpansions, maxMemoryStates)`.
 */

export interface UniversalTransition<S> {
  readonly nextState: S
  readonly cost: bigint
}

export interface UniversalDiscreteProblem<S, A> {
  readonly initialState: S
  readonly encodeState: (state: S) => string
  readonly encodeAction?: (action: A) => string
  readonly actionsFor: (state: S) => readonly A[]
  readonly step: (state: S, action: A) => UniversalTransition<S> | undefined
  readonly isViable?: (state: S) => boolean
  readonly isGoal: (state: S) => boolean
}

export interface UniversalSolverBudget {
  readonly maxExpansions: bigint
  readonly maxMemoryStates: bigint
}

export type UniversalSolveStatus =
  | 'solved'
  | 'unsolvable'
  | 'expansion_budget_exhausted'
  | 'memory_budget_exhausted'

export interface UniversalSolveResult<S, A> {
  readonly status: UniversalSolveStatus
  readonly solved: boolean
  readonly actions: readonly A[]
  readonly finalState: S
  readonly totalCost: bigint
  readonly expansions: bigint
  readonly peakMemoryStates: bigint
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function canonicalActionString(action: unknown): string {
  if (typeof action === 'bigint') {
    return `bigint:${action.toString()}`
  }
  if (action === null || typeof action !== 'object') {
    return `${typeof action}:${String(action)}`
  }
  const record = action as Record<string, unknown>
  const keys = Object.keys(record).sort()
  const entries: Array<readonly [string, string]> = []
  for (let index = 0; index < keys.length; index += 1) {
    const key = keys[index]!
    entries.push([key, canonicalActionString(record[key])])
  }
  return `obj:${JSON.stringify(entries)}`
}

function isActionAdmissible<A>(
  action: A,
  admissibleActions: readonly A[],
  encodeAction?: (candidate: A) => string,
): boolean {
  if (encodeAction !== undefined) {
    const targetKey = encodeAction(action)
    for (let index = 0; index < admissibleActions.length; index += 1) {
      if (encodeAction(admissibleActions[index]!) === targetKey) {
        return true
      }
    }
    return false
  }
  for (let index = 0; index < admissibleActions.length; index += 1) {
    if (Object.is(action, admissibleActions[index]!)) {
      return true
    }
  }
  if (action !== null && typeof action === 'object') {
    const targetKey = canonicalActionString(action)
    for (let index = 0; index < admissibleActions.length; index += 1) {
      const candidate = admissibleActions[index]!
      if (candidate !== null && typeof candidate === 'object' && canonicalActionString(candidate) === targetKey) {
        return true
      }
    }
  }
  return false
}

/**
 * Execute ONE single domain-agnostic exact-integer best-first (Dijkstra) solver over
 * ANY `UniversalDiscreteProblem<S, A>` at any scale under simultaneous `(maxExpansions,
 * maxMemoryStates)` integer caps, with viability filtering and fail-closed optimality under
 * memory truncation.
 */
export function solveUniversalProblem<S, A>(
  problem: UniversalDiscreteProblem<S, A>,
  budget: UniversalSolverBudget,
): UniversalSolveResult<S, A> {
  assertPositiveBigInt(budget.maxExpansions, 'budget.maxExpansions')
  assertPositiveBigInt(budget.maxMemoryStates, 'budget.maxMemoryStates')

  const isViable = problem.isViable ?? (() => true)
  const initialKey = problem.encodeState(problem.initialState)

  if (!isViable(problem.initialState)) {
    return {
      status: 'unsolvable',
      solved: false,
      actions: [],
      finalState: problem.initialState,
      totalCost: 0n,
      expansions: 0n,
      peakMemoryStates: 1n,
    }
  }

  if (problem.isGoal(problem.initialState)) {
    return {
      status: 'solved',
      solved: true,
      actions: [],
      finalState: problem.initialState,
      totalCost: 0n,
      expansions: 0n,
      peakMemoryStates: 1n,
    }
  }

  interface QueueNode {
    readonly key: string
    readonly state: S
    readonly actions: readonly A[]
    readonly cost: bigint
    readonly sequence: bigint
  }

  let nextSequence = 1n
  const queue: QueueNode[] = [
    {
      key: initialKey,
      state: problem.initialState,
      actions: [],
      cost: 0n,
      sequence: 0n,
    },
  ]
  const bestCostByKey = new Map<string, bigint>([[initialKey, 0n]])
  let expansions = 0n
  let peakMemoryStates = 1n
  let memoryCapped = false
  let minDroppedMemoryCost: bigint | undefined
  let expansionCapped = false

  while (queue.length > 0) {
    // Deterministic exact minimum-(cost, sequence) selection (zero randomness)
    let bestIndex = 0
    for (let index = 1; index < queue.length; index += 1) {
      const candidate = queue[index]!
      const incumbent = queue[bestIndex]!
      if (
        candidate.cost < incumbent.cost ||
        (candidate.cost === incumbent.cost && candidate.sequence < incumbent.sequence)
      ) {
        bestIndex = index
      }
    }

    const current = queue.splice(bestIndex, 1)[0]!

    if (problem.isGoal(current.state)) {
      if (minDroppedMemoryCost !== undefined && current.cost > minDroppedMemoryCost) {
        return {
          status: 'memory_budget_exhausted',
          solved: false,
          actions: [],
          finalState: problem.initialState,
          totalCost: 0n,
          expansions,
          peakMemoryStates,
        }
      }
      return {
        status: 'solved',
        solved: true,
        actions: current.actions,
        finalState: current.state,
        totalCost: current.cost,
        expansions,
        peakMemoryStates,
      }
    }

    if (expansions >= budget.maxExpansions) {
      expansionCapped = true
      break
    }

    expansions += 1n
    const availableActions = problem.actionsFor(current.state)
    for (let index = 0; index < availableActions.length; index += 1) {
      const action = availableActions[index]!
      const transition = problem.step(current.state, action)
      if (transition === undefined) {
        continue
      }
      assertNonNegativeBigInt(transition.cost, 'transition.cost')
      if (!isViable(transition.nextState)) {
        continue
      }
      const nextKey = problem.encodeState(transition.nextState)
      const nextCost = current.cost + transition.cost
      const existingBest = bestCostByKey.get(nextKey)
      if (existingBest !== undefined && nextCost >= existingBest) {
        continue
      }
      if (existingBest === undefined && BigInt(bestCostByKey.size) >= budget.maxMemoryStates) {
        memoryCapped = true
        if (minDroppedMemoryCost === undefined || nextCost < minDroppedMemoryCost) {
          minDroppedMemoryCost = nextCost
        }
        continue
      }
      bestCostByKey.set(nextKey, nextCost)
      const currentMemory = BigInt(bestCostByKey.size)
      if (currentMemory > peakMemoryStates) {
        peakMemoryStates = currentMemory
      }
      const updatedNode: QueueNode = {
        key: nextKey,
        state: transition.nextState,
        actions: [...current.actions, action],
        cost: nextCost,
        sequence: nextSequence,
      }
      nextSequence += 1n
      // Update existing queued entry in-place so queue.length stays strictly <= maxMemoryStates
      const existingQueueIndex = existingBest !== undefined ? queue.findIndex((node) => node.key === nextKey) : -1
      if (existingQueueIndex >= 0) {
        queue[existingQueueIndex] = updatedNode
      } else {
        queue.push(updatedNode)
      }
    }
  }

  return {
    status: expansionCapped
      ? 'expansion_budget_exhausted'
      : memoryCapped
        ? 'memory_budget_exhausted'
        : 'unsolvable',
    solved: false,
    actions: [],
    finalState: problem.initialState,
    totalCost: 0n,
    expansions,
    peakMemoryStates,
  }
}

export interface PlanVerificationResult<S> {
  readonly valid: boolean
  readonly finalState: S
  readonly totalCost: bigint
}

/**
 * Independently verify any proposed action sequence step-by-step against `problem`,
 * enforcing action admissibility (`problem.actionsFor(currentState)`), viability at every
 * intermediate state, and exact goal satisfaction at termination.
 */
export function verifyPlanOnProblem<S, A>(
  problem: UniversalDiscreteProblem<S, A>,
  actions: readonly A[],
): PlanVerificationResult<S> {
  const isViable = problem.isViable ?? (() => true)
  let currentState = problem.initialState
  let totalCost = 0n
  if (!isViable(currentState)) {
    return { valid: false, finalState: currentState, totalCost: 0n }
  }
  for (let index = 0; index < actions.length; index += 1) {
    const action = actions[index]!
    const admissibleActions = problem.actionsFor(currentState)
    if (!isActionAdmissible(action, admissibleActions, problem.encodeAction)) {
      return { valid: false, finalState: currentState, totalCost }
    }
    const transition = problem.step(currentState, action)
    if (transition === undefined) {
      return { valid: false, finalState: currentState, totalCost }
    }
    assertNonNegativeBigInt(transition.cost, 'transition.cost')
    if (!isViable(transition.nextState)) {
      return { valid: false, finalState: transition.nextState, totalCost: totalCost + transition.cost }
    }
    totalCost += transition.cost
    currentState = transition.nextState
  }
  return {
    valid: problem.isGoal(currentState),
    finalState: currentState,
    totalCost,
  }
}

export interface SpecializedSolverCandidate<S, A> {
  readonly id: string
  readonly descriptionBits: bigint
  readonly emitPlan: (problem: UniversalDiscreteProblem<S, A>) => readonly A[] | undefined
}

export interface SpecializationMetaResult<S, A> {
  readonly status: 'compiled' | 'no_valid_specializer' | 'reference_unsolvable' | 'budget_exhausted'
  readonly specializer?: SpecializedSolverCandidate<S, A>
  readonly metaExpansions: bigint
  readonly referenceExpansionsTotal: bigint
}

export interface UnifiedDispatchResult<S, A> extends UniversalSolveResult<S, A> {
  readonly usedSpecializedSolverId?: string
  readonly staleSpecializerEvicted: boolean
}

interface CertifiedFamilyEntry<S, A> {
  readonly familySignature: string
  readonly specializer: SpecializedSolverCandidate<S, A>
}

/**
 * Construct the meta-level `UniversalDiscreteProblem` whose goal is to find the minimum-
 * description-length (`descriptionBits <= maxDescriptionBits`) specialized solver candidate
 * certified exact-optimal across every `(problem, optimalCost)` witness in `certifiedReferences`.
 *
 * Notice: solving THIS meta-problem uses the EXACT SAME `solveUniversalProblem` function,
 * making self-specialization itself a first-class discrete problem inside Link Theory.
 */
export function buildSpecializationMetaProblem<S, A>(
  certifiedReferences: ReadonlyArray<{
    readonly problem: UniversalDiscreteProblem<S, A>
    readonly optimalCost: bigint
  }>,
  candidates: readonly SpecializedSolverCandidate<S, A>[],
  maxDescriptionBits: bigint,
): UniversalDiscreteProblem<
  { readonly kind: 'unspecialized' } | { readonly kind: 'candidate'; readonly candidate: SpecializedSolverCandidate<S, A> },
  number
> {
  assertPositiveBigInt(maxDescriptionBits, 'maxDescriptionBits')
  if (certifiedReferences.length === 0) {
    throw new RangeError('certifiedReferences must be non-empty')
  }
  const seenCandidateIds = new Set<string>()
  for (let index = 0; index < candidates.length; index += 1) {
    const candidate = candidates[index]!
    assertPositiveBigInt(candidate.descriptionBits, `candidates[${index}].descriptionBits`)
    if (seenCandidateIds.has(candidate.id)) {
      throw new RangeError(`Duplicate specialized solver candidate id '${candidate.id}'`)
    }
    seenCandidateIds.add(candidate.id)
  }

  const candidateIndices: number[] = []
  for (let index = 0; index < candidates.length; index += 1) {
    candidateIndices.push(index)
  }

  return {
    initialState: { kind: 'unspecialized' },
    encodeState: (state) => (state.kind === 'unspecialized' ? 'unspecialized' : `candidate:${state.candidate.id}`),
    actionsFor: (state) => (state.kind === 'unspecialized' ? candidateIndices : []),
    step: (state, actionIndex) => {
      if (state.kind !== 'unspecialized') {
        return undefined
      }
      const candidate = candidates[actionIndex]
      if (candidate === undefined || candidate.descriptionBits > maxDescriptionBits) {
        return undefined
      }
      return {
        nextState: { kind: 'candidate', candidate },
        cost: candidate.descriptionBits,
      }
    },
    isGoal: (state) => {
      if (state.kind !== 'candidate') {
        return false
      }
      for (let index = 0; index < certifiedReferences.length; index += 1) {
        const ref = certifiedReferences[index]!
        const emitted = state.candidate.emitPlan(ref.problem)
        if (emitted === undefined) {
          return false
        }
        const verified = verifyPlanOnProblem(ref.problem, emitted)
        if (!verified.valid || verified.totalCost > ref.optimalCost) {
          return false
        }
      }
      return true
    },
  }
}

/**
 * Recursive Self-Specializing Universal Problem Solver.
 *
 * Starts with ONE general solver (`solveUniversalProblem`). As it solves recurring problem
 * families, it invokes `solveUniversalProblem` on `buildSpecializationMetaProblem` to
 * compile, certify exact-optimality across the supplied reference problems, and cache
 * bounded-`B_dl` specialized solvers in a fixed-capacity LRU registry.
 *
 * Live Dispatch Scope:
 *   `0`-expansion specialized dispatch verifies action admissibility, viability, and goal
 *   validity in `O(|plan|)` and evicts stale specializers immediately whenever feasibility
 *   or goal validity fails (falling back to `solveUniversalProblem`). Global minimum-cost
 *   optimality is certified across `referenceProblems` during compilation; on unseen or
 *   cost-shifted instances where the cached path remains valid, live dispatch checks
 *   validity only unless the caller re-runs the general solver or re-specializes.
 */
export class SelfSpecializingUniversalSolver {
  private readonly maxSpecializedSolvers: bigint
  private readonly registry: Array<CertifiedFamilyEntry<unknown, unknown>> = []

  public totalGeneralSolves = 0n
  public totalSpecializedHits = 0n
  public totalSpecializationsCompiled = 0n
  public totalStaleSpecializersEvicted = 0n

  constructor(maxSpecializedSolvers: bigint) {
    assertPositiveBigInt(maxSpecializedSolvers, 'maxSpecializedSolvers')
    this.maxSpecializedSolvers = maxSpecializedSolvers
  }

  public getInstalledFamilies(): readonly string[] {
    return this.registry.map((entry) => entry.familySignature)
  }

  public getInstalledSpecializerId(familySignature: string): string | undefined {
    const found = this.registry.find((entry) => entry.familySignature === familySignature)
    return found?.specializer.id
  }

  private touchOrInsert<S, A>(familySignature: string, specializer: SpecializedSolverCandidate<S, A>): void {
    const existingIndex = this.registry.findIndex((entry) => entry.familySignature === familySignature)
    if (existingIndex >= 0) {
      this.registry.splice(existingIndex, 1)
    } else if (BigInt(this.registry.length) >= this.maxSpecializedSolvers) {
      this.registry.shift()
    }
    this.registry.push({
      familySignature,
      specializer: specializer as SpecializedSolverCandidate<unknown, unknown>,
    })
  }

  private evict(familySignature: string): void {
    const existingIndex = this.registry.findIndex((entry) => entry.familySignature === familySignature)
    if (existingIndex >= 0) {
      this.registry.splice(existingIndex, 1)
      this.totalStaleSpecializersEvicted += 1n
    }
  }

  /**
   * Solve `problem` under `budget`: validates `budget` unconditionally, short-circuits
   * non-viable or already-at-goal initial states cleanly, dispatches to an installed
   * specialized solver if one exists for `familySignature` (checking admissibility,
   * viability, and goal validity live in `O(|plan|)` and evicting on failure), and
   * otherwise runs the single general `solveUniversalProblem` engine.
   */
  public solve<S, A>(
    familySignature: string,
    problem: UniversalDiscreteProblem<S, A>,
    budget: UniversalSolverBudget,
  ): UnifiedDispatchResult<S, A> {
    assertPositiveBigInt(budget.maxExpansions, 'budget.maxExpansions')
    assertPositiveBigInt(budget.maxMemoryStates, 'budget.maxMemoryStates')

    const isViable = problem.isViable ?? (() => true)
    if (!isViable(problem.initialState)) {
      this.totalGeneralSolves += 1n
      return {
        status: 'unsolvable',
        solved: false,
        actions: [],
        finalState: problem.initialState,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        staleSpecializerEvicted: false,
      }
    }
    if (problem.isGoal(problem.initialState)) {
      this.totalGeneralSolves += 1n
      return {
        status: 'solved',
        solved: true,
        actions: [],
        finalState: problem.initialState,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        staleSpecializerEvicted: false,
      }
    }

    let staleSpecializerEvicted = false
    const entry = this.registry.find((item) => item.familySignature === familySignature)
    if (entry !== undefined) {
      const typedSpecializer = entry.specializer as SpecializedSolverCandidate<S, A>
      const candidatePlan = typedSpecializer.emitPlan(problem)
      if (candidatePlan !== undefined) {
        const verified = verifyPlanOnProblem(problem, candidatePlan)
        if (verified.valid) {
          this.touchOrInsert(familySignature, typedSpecializer)
          this.totalSpecializedHits += 1n
          return {
            status: 'solved',
            solved: true,
            actions: candidatePlan,
            finalState: verified.finalState,
            totalCost: verified.totalCost,
            expansions: 0n,
            peakMemoryStates: 1n,
            usedSpecializedSolverId: typedSpecializer.id,
            staleSpecializerEvicted: false,
          }
        }
      }
      this.evict(familySignature)
      staleSpecializerEvicted = true
    }

    const generalResult = solveUniversalProblem(problem, budget)
    this.totalGeneralSolves += 1n
    return {
      ...generalResult,
      staleSpecializerEvicted,
    }
  }

  /**
   * Solve the meta-problem of compiling the minimum-`B_dl` certified exact-optimal
   * specialized solver for `familySignature` using `solveUniversalProblem` itself.
   */
  public specializeForFamily<S, A>(
    familySignature: string,
    referenceProblems: readonly UniversalDiscreteProblem<S, A>[],
    candidates: readonly SpecializedSolverCandidate<S, A>[],
    referenceBudget: UniversalSolverBudget,
    metaBudget: UniversalSolverBudget,
    maxDescriptionBits: bigint,
  ): SpecializationMetaResult<S, A> {
    if (referenceProblems.length === 0) {
      throw new RangeError('referenceProblems must be non-empty')
    }
    const certifiedReferences: Array<{
      readonly problem: UniversalDiscreteProblem<S, A>
      readonly optimalCost: bigint
    }> = []
    let referenceExpansionsTotal = 0n

    for (let index = 0; index < referenceProblems.length; index += 1) {
      const refProblem = referenceProblems[index]!
      const refResult = solveUniversalProblem(refProblem, referenceBudget)
      referenceExpansionsTotal += refResult.expansions
      if (!refResult.solved) {
        return {
          status: 'reference_unsolvable',
          metaExpansions: 0n,
          referenceExpansionsTotal,
        }
      }
      certifiedReferences.push({
        problem: refProblem,
        optimalCost: refResult.totalCost,
      })
    }

    const metaProblem = buildSpecializationMetaProblem(certifiedReferences, candidates, maxDescriptionBits)
    const metaResult = solveUniversalProblem(metaProblem, metaBudget)
    if (metaResult.solved && metaResult.finalState.kind === 'candidate') {
      this.touchOrInsert(familySignature, metaResult.finalState.candidate)
      this.totalSpecializationsCompiled += 1n
      return {
        status: 'compiled',
        specializer: metaResult.finalState.candidate,
        metaExpansions: metaResult.expansions,
        referenceExpansionsTotal,
      }
    }

    return {
      status:
        metaResult.status === 'expansion_budget_exhausted' || metaResult.status === 'memory_budget_exhausted'
          ? 'budget_exhausted'
          : 'no_valid_specializer',
      metaExpansions: metaResult.expansions,
      referenceExpansionsTotal,
    }
  }
}
