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
 *   - Strictly fail-closed under `maxExpansions` and `maxMemoryStates` caps (zero silent
 *     truncation or unbilled exploration).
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
  readonly incumbentCostHistory: readonly bigint[]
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

/**
 * Execute ONE single domain-agnostic exact-integer best-first (Dijkstra) solver over
 * ANY `UniversalDiscreteProblem<S, A>` at any scale under simultaneous `(maxExpansions,
 * maxMemoryStates)` integer caps, with viability filtering and monotone incumbent tracking.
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
      incumbentCostHistory: [],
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
      incumbentCostHistory: [0n],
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
    const recordedBest = bestCostByKey.get(current.key)
    if (recordedBest !== undefined && current.cost > recordedBest) {
      continue
    }

    if (problem.isGoal(current.state)) {
      return {
        status: 'solved',
        solved: true,
        actions: current.actions,
        finalState: current.state,
        totalCost: current.cost,
        expansions,
        peakMemoryStates,
        incumbentCostHistory: [current.cost],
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
        continue
      }
      bestCostByKey.set(nextKey, nextCost)
      const currentMemory = BigInt(bestCostByKey.size)
      if (currentMemory > peakMemoryStates) {
        peakMemoryStates = currentMemory
      }
      queue.push({
        key: nextKey,
        state: transition.nextState,
        actions: [...current.actions, action],
        cost: nextCost,
        sequence: nextSequence,
      })
      nextSequence += 1n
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
    incumbentCostHistory: [],
  }
}

export interface PlanVerificationResult<S> {
  readonly valid: boolean
  readonly finalState: S
  readonly totalCost: bigint
}

/**
 * Independently verify any proposed action sequence step-by-step against `problem`,
 * enforcing viability at every intermediate state and exact goal satisfaction at termination.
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
    const transition = problem.step(currentState, actions[index]!)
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
 * compile, certify exact-optimality, and cache bounded-`B_dl` specialized solvers in a
 * fixed-capacity LRU registry. Every specialized execution is verified live against the
 * target problem: if a world shift invalidates a cached specializer, it is evicted
 * immediately and execution falls back cleanly to the general solver.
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
   * Solve `problem` under `budget`: dispatches to an installed verified specialized solver
   * if one exists for `familySignature` (verifying its output live and evicting on mismatch),
   * otherwise runs the single general `solveUniversalProblem` engine.
   */
  public solve<S, A>(
    familySignature: string,
    problem: UniversalDiscreteProblem<S, A>,
    budget: UniversalSolverBudget,
  ): UnifiedDispatchResult<S, A> {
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
            incumbentCostHistory: [verified.totalCost],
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
