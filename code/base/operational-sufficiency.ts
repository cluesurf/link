/**
 * Operational Sufficiency, Four-Pillar Minimality, Constructive Novelty Beyond Library Chaining,
 * and 8-Cell Orthogonal Independence (Link Theory — Theorem 34)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of
 * `code/proof/Link/OperationalSufficiencyAndNovelty.lean`
 * (`Link.operational_intelligence_necessary_sufficient_and_orthogonal`).
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 * All resource counts, budgets, moduli, depths, and valences are exact `bigint` integers.
 */

import {
  type AdaptiveAgentModel,
  type JointBudgetEvaluation,
  type SolverProgram,
  createModularAdaptiveAgent,
  createStaticFrozenAgent,
  evaluateJointBudgetCapability,
  programBits,
  runExperienceStream,
  vmToBoundedSolver,
} from './adaptive-intelligence'
import {
  type BoundedSolver,
  type DetProblem,
  type ResourceBudget,
  type TreeAction,
  type TwoClockState,
  type UnlabeledTransition,
  assertValidBudget,
  binaryTreeDepth,
  buildBinaryTreeProblem,
  buildTwoClockProblem,
  buildUnseenShiftFamily,
  createBlindBfsTreeSolver,
  createCoherenceFollowerSolver,
  evaluateSolverCapability,
  executeActions,
  hasProblemGap,
  inferModularDelta,
  natBitWidth,
  twoClockCoherence,
  twoClockSyncStep,
} from './intelligence-foundation'

const MAX_TREE_DEPTH = 16

function assertValidTreeDepth(depth: number, label: string): void {
  if (!Number.isInteger(depth) || depth < 5 || depth > MAX_TREE_DEPTH) {
    throw new RangeError(
      `${label} must be an integer in [5, ${String(MAX_TREE_DEPTH)}] (got ${String(depth)})`,
    )
  }
}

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

function assertModulusAtLeastFour(modulus: bigint): void {
  if (modulus < 4n) {
    throw new RangeError(`modulus must be >= 4 (got ${modulus.toString()})`)
  }
}

function assertNonZeroResidue(value: bigint, modulus: bigint, label: string): void {
  if (value <= 0n || value >= modulus) {
    throw new RangeError(
      `${label} must satisfy 1 <= ${label} < modulus (${modulus.toString()}), got ${value.toString()}`,
    )
  }
}

/* ============================================================================
 * Part 1: Exact Non-Circular Operational Criterion (C1, C2, C3, C4)
 * ========================================================================== */

/** Purely discrete, non-circular operational evaluation specification. */
export interface OperationalSpec<S, A, Obs> {
  readonly seenTasks: readonly DetProblem<S, A>[]
  readonly unseenTasks: readonly DetProblem<S, A>[]
  readonly shiftedTasks: readonly DetProblem<S, A>[]
  readonly trainExperiences: readonly Obs[]
  readonly shiftExperiences: readonly Obs[]
  readonly budget: ResourceBudget
  readonly jointUnseenSteps: bigint
  readonly jointShiftSteps: bigint
}

/** Pillar-by-pillar breakdown of the non-circular operational criterion. */
export interface OperationalPillarVerdict {
  readonly c1SealedExternalGap: boolean
  readonly c2DescriptionCompression: boolean
  readonly c3TractableSearch: boolean
  readonly c4AdaptiveGeneralization: boolean
}

/** Complete evaluation report for `evaluateOperationalIntelligenceCriterion`. */
export interface OperationalCriterionEvaluation {
  readonly agentName: string
  readonly satisfiesOperationalIntelligence: boolean
  readonly pillars: OperationalPillarVerdict
  readonly equivalenceMatches: boolean
  readonly failureReasons: readonly string[]
  readonly seenSolvedCount: bigint
  readonly seenTaskCount: bigint
  readonly unseenJointEvaluation: JointBudgetEvaluation
  readonly shiftedJointEvaluation: JointBudgetEvaluation
  readonly trainedDescriptionBits: bigint
  readonly shiftedDescriptionBits: bigint
}

function isValidPlan<S, A>(problem: DetProblem<S, A>, actions: readonly A[]): boolean {
  const result = executeActions(problem, actions)
  return result.valid && result.reachedDesired
}

/**
 * Evaluate ANY `AdaptiveAgentModel` against a discrete `OperationalSpec` without circularity,
 * checking both the executable capability-count formulation (`SatisfiesOperationalIntelligence`)
 * and each of the four primitive pillars (`C1..C4`) independently with explicit failure reasons.
 */
export function evaluateOperationalIntelligenceCriterion<S, A, Obs, Mem>(
  spec: OperationalSpec<S, A, Obs>,
  agent: AdaptiveAgentModel<S, A, Obs, Mem>,
): OperationalCriterionEvaluation {
  assertValidBudget(spec.budget)
  assertNonNegative(spec.jointUnseenSteps, 'spec.jointUnseenSteps')
  assertNonNegative(spec.jointShiftSteps, 'spec.jointShiftSteps')
  if (spec.seenTasks.length === 0) {
    throw new RangeError('spec.seenTasks must be non-empty')
  }
  if (spec.unseenTasks.length === 0) {
    throw new RangeError('spec.unseenTasks must be non-empty')
  }
  if (spec.shiftedTasks.length === 0) {
    throw new RangeError('spec.shiftedTasks must be non-empty')
  }

  const trainedStream = runExperienceStream(agent, spec.trainExperiences)
  const shiftedStream = runExperienceStream(agent, spec.shiftExperiences)
  const trainedSolver = agent.compile(trainedStream.memory)
  const shiftedSolver = agent.compile(shiftedStream.memory)

  assertNonNegative(trainedSolver.descriptionBits, 'trainedSolver.descriptionBits')
  assertNonNegative(shiftedSolver.descriptionBits, 'shiftedSolver.descriptionBits')

  const failureReasons: string[] = []

  // Pillar C1: Sealed external gap + external plan validity on every seen task
  let allSeenHaveGap = true
  let allSeenValid = true
  let seenStepsAndMemoryOk = true
  for (let i = 0; i < spec.seenTasks.length; i += 1) {
    const task = spec.seenTasks[i]!
    if (!hasProblemGap(task)) {
      allSeenHaveGap = false
      failureReasons.push(`C1_seen_task_${i}_lacks_external_gap`)
    }
    const run = trainedSolver.solve(task, spec.budget)
    assertNonNegative(run.discoverySteps, 'seenRun.discoverySteps')
    assertNonNegative(run.peakMemory, 'seenRun.peakMemory')
    if (!isValidPlan(task, run.actions)) {
      allSeenValid = false
      failureReasons.push(`C1_seen_task_${i}_failed_external_verifier`)
    }
    if (run.discoverySteps > spec.budget.maxSteps) {
      seenStepsAndMemoryOk = false
      failureReasons.push(
        `C3_seen_task_${i}_steps_exceeded(${run.discoverySteps.toString()}>${spec.budget.maxSteps.toString()})`,
      )
    }
    if (run.peakMemory > spec.budget.maxMemory) {
      seenStepsAndMemoryOk = false
      failureReasons.push(
        `C3_seen_task_${i}_memory_exceeded(${run.peakMemory.toString()}>${spec.budget.maxMemory.toString()})`,
      )
    }
  }
  const c1SealedExternalGap = allSeenHaveGap && allSeenValid

  // Pillar C2: Tight description compression
  const trainedDlOk = trainedSolver.descriptionBits <= spec.budget.maxDescriptionBits
  const shiftedDlOk = shiftedSolver.descriptionBits <= spec.budget.maxDescriptionBits
  if (!trainedDlOk) {
    failureReasons.push(
      `C2_trained_description_bits_exceeded(${trainedSolver.descriptionBits.toString()}>${spec.budget.maxDescriptionBits.toString()})`,
    )
  }
  if (!shiftedDlOk) {
    failureReasons.push(
      `C2_shifted_description_bits_exceeded(${shiftedSolver.descriptionBits.toString()}>${spec.budget.maxDescriptionBits.toString()})`,
    )
  }
  const c2DescriptionCompression = trainedDlOk && shiftedDlOk

  // Pillar C3 & C4 checks on unseen and shifted suites
  let allUnseenHaveGap = true
  let allUnseenValid = true
  let unseenStepsAndMemoryOk = true
  for (let i = 0; i < spec.unseenTasks.length; i += 1) {
    const task = spec.unseenTasks[i]!
    if (!hasProblemGap(task)) {
      allUnseenHaveGap = false
      failureReasons.push(`C4_unseen_task_${i}_lacks_external_gap`)
    }
    const run = trainedSolver.solve(task, spec.budget)
    assertNonNegative(run.discoverySteps, 'unseenRun.discoverySteps')
    assertNonNegative(run.peakMemory, 'unseenRun.peakMemory')
    if (!isValidPlan(task, run.actions)) {
      allUnseenValid = false
      failureReasons.push(`C4_unseen_task_${i}_failed_external_verifier`)
    }
    if (run.discoverySteps > spec.budget.maxSteps) {
      unseenStepsAndMemoryOk = false
      failureReasons.push(
        `C3_unseen_task_${i}_steps_exceeded(${run.discoverySteps.toString()}>${spec.budget.maxSteps.toString()})`,
      )
    }
    if (run.peakMemory > spec.budget.maxMemory) {
      unseenStepsAndMemoryOk = false
      failureReasons.push(
        `C3_unseen_task_${i}_memory_exceeded(${run.peakMemory.toString()}>${spec.budget.maxMemory.toString()})`,
      )
    }
  }

  let allShiftedHaveGap = true
  let allShiftedValid = true
  let shiftedStepsAndMemoryOk = true
  for (let i = 0; i < spec.shiftedTasks.length; i += 1) {
    const task = spec.shiftedTasks[i]!
    if (!hasProblemGap(task)) {
      allShiftedHaveGap = false
      failureReasons.push(`C4_shifted_task_${i}_lacks_external_gap`)
    }
    const run = shiftedSolver.solve(task, spec.budget)
    assertNonNegative(run.discoverySteps, 'shiftedRun.discoverySteps')
    assertNonNegative(run.peakMemory, 'shiftedRun.peakMemory')
    if (!isValidPlan(task, run.actions)) {
      allShiftedValid = false
      failureReasons.push(`C4_shifted_task_${i}_failed_external_verifier`)
    }
    if (run.discoverySteps > spec.budget.maxSteps) {
      shiftedStepsAndMemoryOk = false
      failureReasons.push(
        `C3_shifted_task_${i}_steps_exceeded(${run.discoverySteps.toString()}>${spec.budget.maxSteps.toString()})`,
      )
    }
    if (run.peakMemory > spec.budget.maxMemory) {
      shiftedStepsAndMemoryOk = false
      failureReasons.push(
        `C3_shifted_task_${i}_memory_exceeded(${run.peakMemory.toString()}>${spec.budget.maxMemory.toString()})`,
      )
    }
  }

  const c3TractableSearch = seenStepsAndMemoryOk && unseenStepsAndMemoryOk && shiftedStepsAndMemoryOk

  const unseenTotalReserved =
    trainedStream.totalLearnSteps + BigInt(spec.unseenTasks.length) * spec.budget.maxSteps
  const shiftedTotalReserved =
    shiftedStream.totalLearnSteps + BigInt(spec.shiftedTasks.length) * spec.budget.maxSteps
  const jointUnseenWithinBudget = unseenTotalReserved <= spec.jointUnseenSteps
  const jointShiftWithinBudget = shiftedTotalReserved <= spec.jointShiftSteps
  if (!jointUnseenWithinBudget) {
    failureReasons.push(
      `C4_joint_unseen_budget_exceeded(${unseenTotalReserved.toString()}>${spec.jointUnseenSteps.toString()})`,
    )
  }
  if (!jointShiftWithinBudget) {
    failureReasons.push(
      `C4_joint_shift_budget_exceeded(${shiftedTotalReserved.toString()}>${spec.jointShiftSteps.toString()})`,
    )
  }

  const c4AdaptiveGeneralization =
    jointUnseenWithinBudget &&
    jointShiftWithinBudget &&
    allUnseenHaveGap &&
    allUnseenValid &&
    allShiftedHaveGap &&
    allShiftedValid

  // Independent executable capability-count formulation (mirrors SatisfiesOperationalIntelligence)
  const seenCapability = evaluateSolverCapability(trainedSolver, spec.budget, spec.seenTasks)
  const unseenJointEvaluation = evaluateJointBudgetCapability(
    agent,
    spec.trainExperiences,
    spec.budget,
    spec.jointUnseenSteps,
    spec.unseenTasks,
  )
  const shiftedJointEvaluation = evaluateJointBudgetCapability(
    agent,
    spec.shiftExperiences,
    spec.budget,
    spec.jointShiftSteps,
    spec.shiftedTasks,
  )

  const satisfiesOperationalIntelligence =
    allSeenHaveGap &&
    allUnseenHaveGap &&
    allShiftedHaveGap &&
    seenCapability.solvedCount === seenCapability.totalCount &&
    unseenJointEvaluation.solvedCount === unseenJointEvaluation.familySize &&
    shiftedJointEvaluation.solvedCount === shiftedJointEvaluation.familySize

  const conjunction =
    c1SealedExternalGap &&
    c2DescriptionCompression &&
    c3TractableSearch &&
    c4AdaptiveGeneralization

  return {
    agentName: agent.name,
    satisfiesOperationalIntelligence,
    pillars: {
      c1SealedExternalGap,
      c2DescriptionCompression,
      c3TractableSearch,
      c4AdaptiveGeneralization,
    },
    equivalenceMatches: satisfiesOperationalIntelligence === conjunction,
    failureReasons,
    seenSolvedCount: seenCapability.solvedCount,
    seenTaskCount: seenCapability.totalCount,
    unseenJointEvaluation,
    shiftedJointEvaluation,
    trainedDescriptionBits: trainedSolver.descriptionBits,
    shiftedDescriptionBits: shiftedSolver.descriptionBits,
  }
}

/* ============================================================================
 * Part 1 & Part 2 Benchmark Specifications and Counterfeit Constructors
 * ========================================================================== */

/** Build a single modular cyclic-shift `DetProblem` on `ℤ / modulus ℤ`. */
export function buildModularShiftProblem(
  modulus: bigint,
  secretShift: bigint,
  startState: bigint,
): DetProblem<bigint, bigint> {
  assertPositive(modulus, 'modulus')
  if (secretShift < 0n || secretShift >= modulus) {
    throw new RangeError(`secretShift must be in [0, modulus), got ${secretShift.toString()}`)
  }
  if (startState < 0n || startState >= modulus) {
    throw new RangeError(`startState must be in [0, modulus), got ${startState.toString()}`)
  }
  const target = (startState + secretShift) % modulus
  return {
    graph: {
      next: (state, action) => (state + action) % modulus,
      cost: () => 1n,
    },
    current: startState,
    desired: (state) => state === target,
  }
}

/** Parameterized modular-shift operational spec (`B = (1, 1, 2 + natBitWidth(m))`). */
export function buildModularOperationalSpec(
  modulus: bigint,
  shift1: bigint,
  shift2: bigint,
): OperationalSpec<bigint, bigint, UnlabeledTransition> {
  assertModulusAtLeastFour(modulus)
  assertNonZeroResidue(shift1, modulus, 'shift1')
  assertNonZeroResidue(shift2, modulus, 'shift2')
  const width = natBitWidth(modulus)
  return {
    seenTasks: [buildModularShiftProblem(modulus, shift1, 0n)],
    unseenTasks: buildUnseenShiftFamily(modulus, shift1),
    shiftedTasks: buildUnseenShiftFamily(modulus, shift2),
    trainExperiences: [{ start: 0n, outcome: shift1, reachedGoal: true }],
    shiftExperiences: [{ start: 0n, outcome: shift2, reachedGoal: true }],
    budget: {
      maxSteps: 1n,
      maxMemory: 1n,
      maxDescriptionBits: 2n + width,
    },
    jointUnseenSteps: modulus,
    jointShiftSteps: modulus,
  }
}

/** Modular-shift operational spec isolating `B_dl` (`B = (m, m + 1, 2 + natBitWidth(m))`). */
export function buildLookupComparisonSpec(
  modulus: bigint,
  shift1: bigint,
  shift2: bigint,
): OperationalSpec<bigint, bigint, UnlabeledTransition> {
  assertModulusAtLeastFour(modulus)
  assertNonZeroResidue(shift1, modulus, 'shift1')
  assertNonZeroResidue(shift2, modulus, 'shift2')
  const width = natBitWidth(modulus)
  return {
    seenTasks: [buildModularShiftProblem(modulus, shift1, 0n)],
    unseenTasks: buildUnseenShiftFamily(modulus, shift1),
    shiftedTasks: buildUnseenShiftFamily(modulus, shift2),
    trainExperiences: [{ start: 0n, outcome: shift1, reachedGoal: true }],
    shiftExperiences: [{ start: 0n, outcome: shift2, reachedGoal: true }],
    budget: {
      maxSteps: modulus,
      maxMemory: modulus + 1n,
      maxDescriptionBits: 2n + width,
    },
    jointUnseenSteps: 1n + (modulus - 1n) * modulus,
    jointShiftSteps: 1n + (modulus - 1n) * modulus,
  }
}

/** Operational specification over `twoClockTargetProblem` isolating sealed external verification `C1`. */
export function buildTwoClockOperationalSpec(): OperationalSpec<TwoClockState, boolean, null> {
  const clockProblem = buildTwoClockProblem()
  return {
    seenTasks: [clockProblem],
    unseenTasks: [clockProblem],
    shiftedTasks: [clockProblem],
    trainExperiences: [],
    shiftExperiences: [],
    budget: {
      maxSteps: 1n,
      maxMemory: 1n,
      maxDescriptionBits: 2n,
    },
    jointUnseenSteps: 1n,
    jointShiftSteps: 1n,
  }
}

/** Shifted-polarity binary tree problem: old action `go_left` fails (`undefined`), `go_right` descends `s -> 2s`. */
export function buildFlippedBinaryTreeProblem(depth: number): DetProblem<bigint, TreeAction> {
  if (!Number.isInteger(depth) || depth < 1 || depth > MAX_TREE_DEPTH + 1) {
    throw new RangeError(
      `depth must be an integer in [1, ${String(MAX_TREE_DEPTH + 1)}] (got ${String(depth)})`,
    )
  }
  const threshold = 1n << BigInt(depth)
  return {
    graph: {
      next: (state, action) => (action === 'go_right' ? 2n * state : undefined),
      cost: () => 1n,
    },
    current: 1n,
    desired: (state) => state >= threshold,
  }
}

/**
 * Operational specification over `binaryTreeProblem(depth)` (seen, `go_left` polarity),
 * `binaryTreeProblem(depth + 1)` (unseen deeper horizon, `go_left`), and
 * `buildFlippedBinaryTreeProblem(depth + 1)` (genuine transition-rule shift to `go_right` polarity),
 * isolating `C3` while requiring genuine shift adaptation.
 */
export function buildTreeOperationalSpec(
  depth: number,
): OperationalSpec<bigint, TreeAction, TreeAction> {
  assertValidTreeDepth(depth, 'depth')
  const k = BigInt(depth)
  return {
    seenTasks: [buildBinaryTreeProblem(depth)],
    unseenTasks: [buildBinaryTreeProblem(depth + 1)],
    shiftedTasks: [buildFlippedBinaryTreeProblem(depth + 1)],
    trainExperiences: ['go_left'],
    shiftExperiences: ['go_right'],
    budget: {
      maxSteps: k + 1n,
      maxMemory: k + 2n,
      maxDescriptionBits: 8n,
    },
    jointUnseenSteps: k + 2n,
    jointShiftSteps: k + 2n,
  }
}

/**
 * Strict `(F, T, T, T)` Drop-C1 Counterfeit on `modularOperationalSpec`: compact `(2 + w)`-bit,
 * 1-step, 1-memory agent that learns `delta` in 1 step and solves all unseen and live-shifted
 * states (`s != 0`), yet emits no-op `0` on the baseline seen state `s = 0` (failing ONLY `C1`).
 */
export function createUnseenOnlyDropC1Counterfeit(
  modulus: bigint,
): AdaptiveAgentModel<bigint, bigint, UnlabeledTransition, bigint | undefined> {
  assertModulusAtLeastFour(modulus)
  const width = natBitWidth(modulus)
  return {
    name: `counterfeit_c1_unseen_only_${modulus.toString()}`,
    initialMemory: undefined,
    update: (memory, observation) => {
      if (observation.reachedGoal) {
        return { memory: inferModularDelta(modulus, observation), learnSteps: 1n }
      }
      return { memory, learnSteps: 1n }
    },
    compile: (memory) => {
      const delta = memory === undefined ? 0n : memory
      return {
        name: `unseen_only_solver_${delta.toString()}`,
        descriptionBits: 2n + width,
        solve: (problem) => ({
          actions: problem.current === 0n ? [0n] : [delta],
          discoverySteps: 1n,
          peakMemory: 1n,
        }),
      }
    },
  }
}

/** Drop-C1 External-Calibration Counterfeit: autonomous coherence-locked clock (`coherenceFollowerSolver(1)`). */
export function createCoherenceClockCounterfeit(): AdaptiveAgentModel<
  TwoClockState,
  boolean,
  null,
  null
> {
  return {
    name: 'counterfeit_c1_coherence_clock',
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () => createCoherenceFollowerSolver(1),
  }
}

/** Grounded external-calibration agent solving `twoClockTargetProblem` cleanly. */
export function createCalibratedClockAgent(): AdaptiveAgentModel<
  TwoClockState,
  boolean,
  null,
  null
> {
  const solver: BoundedSolver<TwoClockState, boolean> = {
    name: 'calibrated_clock_solver',
    descriptionBits: 1n,
    solve: () => ({
      actions: [true],
      discoverySteps: 1n,
      peakMemory: 1n,
    }),
  }
  return {
    name: 'genuine_calibrated_clock_agent',
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () => solver,
  }
}

/** Report comparing unprotected tampered verifier pass rate vs immutable ground-truth verifier. */
export interface GoodhartTamperingReport {
  readonly internalCoherenceLockedAtMax: boolean
  readonly tamperedNominalPassCount: bigint
  readonly immutableExternalPassCount: bigint
  readonly suiteLength: bigint
}

/** Demonstrate unprotected Goodhart verifier manipulation + maximal internal coherence lock. */
export function evaluateCoherenceAndGoodhartTampering(
  coherenceHorizon: number,
): GoodhartTamperingReport {
  if (!Number.isInteger(coherenceHorizon) || coherenceHorizon < 1) {
    throw new RangeError(`coherenceHorizon must be >= 1 (got ${String(coherenceHorizon)})`)
  }
  let state: TwoClockState = { clockA: 1, clockB: 1 }
  let lockedAtMax = twoClockCoherence(state) === 1n
  for (let t = 0; t < coherenceHorizon; t += 1) {
    state = twoClockSyncStep(state)
    if (state.clockA !== 1 || state.clockB !== 1 || twoClockCoherence(state) !== 1n) {
      lockedAtMax = false
    }
  }
  const clockProblem = buildTwoClockProblem()
  const counterfeitPlan: readonly boolean[] = [false]
  const immutableVerifier = (actions: readonly boolean[]): boolean =>
    isValidPlan(clockProblem, actions)
  const tamperedVerifier = (_actions: readonly boolean[]): boolean => true

  return {
    internalCoherenceLockedAtMax: lockedAtMax,
    tamperedNominalPassCount: tamperedVerifier(counterfeitPlan) ? 1n : 0n,
    immutableExternalPassCount: immutableVerifier(counterfeitPlan) ? 1n : 0n,
    suiteLength: 1n,
  }
}

/** Build a full `m`-entry memorized lookup-table bytecode program over `{0 .. modulus - 1}`. */
export function buildFullMemorizedShiftProgram(
  modulus: bigint,
  shift: bigint,
): SolverProgram<bigint, bigint> {
  assertModulusAtLeastFour(modulus)
  if (shift < 0n || shift >= modulus) {
    throw new RangeError(`shift must be in [0, modulus), got ${shift.toString()}`)
  }
  const entries: Array<readonly [bigint, readonly bigint[]]> = []
  for (let state = 0n; state < modulus; state += 1n) {
    entries.push([state, [shift]])
  }
  return { kind: 'lookup', entries }
}

/** Drop-C2 Counterfeit: full memorized lookup-table agent failing `B_dl` while passing `C1, C3, C4`. */
export function createLookupTableCounterfeit(
  modulus: bigint,
): AdaptiveAgentModel<bigint, bigint, UnlabeledTransition, bigint | undefined> {
  assertModulusAtLeastFour(modulus)
  const width = natBitWidth(modulus)
  return {
    name: `counterfeit_c2_lookup_table_${modulus.toString()}`,
    initialMemory: undefined,
    update: (memory, observation) => {
      if (observation.reachedGoal) {
        return { memory: inferModularDelta(modulus, observation), learnSteps: 1n }
      }
      return { memory, learnSteps: 1n }
    },
    compile: (memory) => {
      const shift = memory === undefined ? 0n : memory
      const prog = buildFullMemorizedShiftProgram(modulus, shift)
      return vmToBoundedSolver<bigint, bigint>(
        `memorized_lookup_vm_${shift.toString()}`,
        prog,
        width,
        width,
        modulus,
      )
    },
  }
}

/** Polarity-parameterized quotient-compressed tree solver (`go_left` or `go_right`, 4-bit compact rule). */
export function createDirectedCompressedTreeSolver(
  polarity: TreeAction,
  maxStepsCap: bigint,
): BoundedSolver<bigint, TreeAction> {
  assertNonNegative(maxStepsCap, 'maxStepsCap')
  return {
    name: `directed_quotient_compressed_tree_${polarity}`,
    descriptionBits: 4n,
    solve: (problem, budget) => {
      const cap = budget !== undefined && budget.maxSteps < maxStepsCap ? budget.maxSteps : maxStepsCap
      const actions: TreeAction[] = []
      const seenClasses = new Set<bigint>([binaryTreeDepth(problem.current)])
      let state = problem.current
      let steps = 0n

      while (!problem.desired(state) && steps < cap) {
        const nextState = problem.graph.next(state, polarity)
        if (nextState === undefined) {
          break
        }
        const nextClass = binaryTreeDepth(nextState)
        if (seenClasses.has(nextClass)) {
          break
        }
        seenClasses.add(nextClass)
        actions.push(polarity)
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

/** Drop-C3 Counterfeit: compact 4-bit blind FIFO BFS agent failing `B_steps, B_mem` while passing `C1, C2, C4`. */
export function createBlindBfsCounterfeit(
  depth: number,
): AdaptiveAgentModel<bigint, TreeAction, TreeAction, null> {
  assertValidTreeDepth(depth, 'depth')
  const fuel = 1n << BigInt(depth + 1)
  const blindBase = createBlindBfsTreeSolver(fuel)
  const solver: BoundedSolver<bigint, TreeAction> = {
    name: `counterfeit_c3_blind_bfs_depth_${String(depth)}`,
    descriptionBits: 4n,
    solve: (problem, budget) => blindBase.solve(problem, budget),
  }
  return {
    name: `counterfeit_c3_blind_bfs_agent_${String(depth)}`,
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () => solver,
  }
}

/** Genuine adaptive quotient-compressed tree agent: adapts descent polarity from experience in 1 step. */
export function createCompressedTreeAgent(
  depth: number,
): AdaptiveAgentModel<bigint, TreeAction, TreeAction, TreeAction> {
  assertValidTreeDepth(depth, 'depth')
  const fuel = 1n << BigInt(depth + 1)
  return {
    name: `genuine_compressed_tree_agent_${String(depth)}`,
    initialMemory: 'go_left',
    update: (_memory, observedPolarity) => ({ memory: observedPolarity, learnSteps: 1n }),
    compile: (polarity) => createDirectedCompressedTreeSolver(polarity, fuel),
  }
}

/** Drop-C4 Counterfeit: compact 1-step static script frozen to `frozenShift` (zero shift recovery). */
export function createFrozenStaticCounterfeit(
  modulus: bigint,
  frozenShift: bigint,
): AdaptiveAgentModel<bigint, bigint, UnlabeledTransition, null> {
  assertModulusAtLeastFour(modulus)
  if (frozenShift < 0n || frozenShift >= modulus) {
    throw new RangeError(`frozenShift must be in [0, modulus), got ${frozenShift.toString()}`)
  }
  const width = natBitWidth(modulus)
  return {
    name: `counterfeit_c4_frozen_static_${frozenShift.toString()}`,
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () =>
      vmToBoundedSolver<bigint, bigint>(
        `frozen_vm_emit_${frozenShift.toString()}`,
        { kind: 'emit', action: frozenShift },
        width,
        width,
        1n,
      ),
  }
}

/** Complete 4-pillar drop-one minimality audit report. */
export interface FourPillarMinimalityMatrixReport {
  readonly genuineModularAdaptive: OperationalCriterionEvaluation
  readonly genuineCalibratedClock: OperationalCriterionEvaluation
  readonly genuineCompressedTree: OperationalCriterionEvaluation
  readonly dropC1UnseenOnly: OperationalCriterionEvaluation
  readonly dropC1CoherenceClock: OperationalCriterionEvaluation
  readonly dropC1Goodhart: GoodhartTamperingReport
  readonly dropC2LookupTable: OperationalCriterionEvaluation
  readonly dropC2LookupProgramBits: bigint
  readonly dropC2TightBudgetBits: bigint
  readonly dropC3BlindBfs: OperationalCriterionEvaluation
  readonly dropC3UnadaptedFailsShiftedTree: boolean
  readonly dropC4FrozenRegime: OperationalCriterionEvaluation
  readonly dropC4UntrainedStatic: OperationalCriterionEvaluation
  readonly allFourMinimalityChecksPassed: boolean
}

/** Run the complete 4-pillar drop-one minimality separation matrix. */
export function evaluateFourPillarMinimalityMatrix(
  modulus: bigint,
  shift1: bigint,
  shift2: bigint,
  treeDepth: number,
): FourPillarMinimalityMatrixReport {
  assertModulusAtLeastFour(modulus)
  assertNonZeroResidue(shift1, modulus, 'shift1')
  assertNonZeroResidue(shift2, modulus, 'shift2')
  if (shift1 === shift2) {
    throw new RangeError('shift1 and shift2 must be distinct to test live shift recovery')
  }
  assertValidTreeDepth(treeDepth, 'treeDepth')

  const modularSpec = buildModularOperationalSpec(modulus, shift1, shift2)
  const lookupSpec = buildLookupComparisonSpec(modulus, shift1, shift2)
  const clockSpec = buildTwoClockOperationalSpec()
  const treeSpec = buildTreeOperationalSpec(treeDepth)

  const genuineModularAdaptive = evaluateOperationalIntelligenceCriterion(
    modularSpec,
    createModularAdaptiveAgent(modulus),
  )
  const genuineCalibratedClock = evaluateOperationalIntelligenceCriterion(
    clockSpec,
    createCalibratedClockAgent(),
  )
  const genuineCompressedTree = evaluateOperationalIntelligenceCriterion(
    treeSpec,
    createCompressedTreeAgent(treeDepth),
  )

  const dropC1UnseenOnly = evaluateOperationalIntelligenceCriterion(
    modularSpec,
    createUnseenOnlyDropC1Counterfeit(modulus),
  )
  const dropC1CoherenceClock = evaluateOperationalIntelligenceCriterion(
    clockSpec,
    createCoherenceClockCounterfeit(),
  )
  const dropC1Goodhart = evaluateCoherenceAndGoodhartTampering(8)

  const dropC2LookupTable = evaluateOperationalIntelligenceCriterion(
    lookupSpec,
    createLookupTableCounterfeit(modulus),
  )
  const width = natBitWidth(modulus)
  const dropC2LookupProgramBits = programBits(
    buildFullMemorizedShiftProgram(modulus, shift1),
    width,
    width,
  )
  const dropC2TightBudgetBits = lookupSpec.budget.maxDescriptionBits

  const dropC3BlindBfs = evaluateOperationalIntelligenceCriterion(
    treeSpec,
    createBlindBfsCounterfeit(treeDepth),
  )
  const shiftedTreeTask = buildFlippedBinaryTreeProblem(treeDepth + 1)
  const unadaptedLeftSolver = createDirectedCompressedTreeSolver('go_left', 1n << BigInt(treeDepth + 1))
  const unadaptedRun = unadaptedLeftSolver.solve(shiftedTreeTask, treeSpec.budget)
  const dropC3UnadaptedFailsShiftedTree = !isValidPlan(shiftedTreeTask, unadaptedRun.actions)

  const dropC4FrozenRegime = evaluateOperationalIntelligenceCriterion(
    modularSpec,
    createFrozenStaticCounterfeit(modulus, shift1),
  )
  const dropC4UntrainedStatic = evaluateOperationalIntelligenceCriterion(
    modularSpec,
    createStaticFrozenAgent(modulus),
  )

  const allFourMinimalityChecksPassed =
    genuineModularAdaptive.satisfiesOperationalIntelligence &&
    genuineCalibratedClock.satisfiesOperationalIntelligence &&
    genuineCompressedTree.satisfiesOperationalIntelligence &&
    // Drop C1 strict diagonal (F, T, T, T) on modularOperationalSpec
    !dropC1UnseenOnly.pillars.c1SealedExternalGap &&
    dropC1UnseenOnly.pillars.c2DescriptionCompression &&
    dropC1UnseenOnly.pillars.c3TractableSearch &&
    dropC1UnseenOnly.pillars.c4AdaptiveGeneralization &&
    !dropC1UnseenOnly.satisfiesOperationalIntelligence &&
    dropC1UnseenOnly.seenSolvedCount === 0n &&
    // Drop C1 external-calibration & anti-Goodhart collapse witness
    !dropC1CoherenceClock.pillars.c1SealedExternalGap &&
    dropC1CoherenceClock.pillars.c2DescriptionCompression &&
    dropC1CoherenceClock.pillars.c3TractableSearch &&
    !dropC1CoherenceClock.satisfiesOperationalIntelligence &&
    dropC1Goodhart.internalCoherenceLockedAtMax &&
    dropC1Goodhart.tamperedNominalPassCount === 1n &&
    dropC1Goodhart.immutableExternalPassCount === 0n &&
    // Drop C2 strict diagonal (T, F, T, T)
    dropC2LookupTable.pillars.c1SealedExternalGap &&
    !dropC2LookupTable.pillars.c2DescriptionCompression &&
    dropC2LookupTable.pillars.c3TractableSearch &&
    dropC2LookupTable.pillars.c4AdaptiveGeneralization &&
    !dropC2LookupTable.satisfiesOperationalIntelligence &&
    dropC2LookupProgramBits > dropC2TightBudgetBits &&
    // Drop C3 strict diagonal (T, T, F, T) with genuine polarity shift
    dropC3BlindBfs.pillars.c1SealedExternalGap &&
    dropC3BlindBfs.pillars.c2DescriptionCompression &&
    !dropC3BlindBfs.pillars.c3TractableSearch &&
    dropC3BlindBfs.pillars.c4AdaptiveGeneralization &&
    !dropC3BlindBfs.satisfiesOperationalIntelligence &&
    dropC3UnadaptedFailsShiftedTree &&
    // Drop C4 strict diagonal (T, T, T, F)
    dropC4FrozenRegime.pillars.c1SealedExternalGap &&
    dropC4FrozenRegime.pillars.c2DescriptionCompression &&
    dropC4FrozenRegime.pillars.c3TractableSearch &&
    !dropC4FrozenRegime.pillars.c4AdaptiveGeneralization &&
    !dropC4FrozenRegime.satisfiesOperationalIntelligence &&
    dropC4FrozenRegime.shiftedJointEvaluation.solvedCount === 0n &&
    dropC4UntrainedStatic.unseenJointEvaluation.solvedCount === 0n &&
    !dropC4UntrainedStatic.satisfiesOperationalIntelligence

  return {
    genuineModularAdaptive,
    genuineCalibratedClock,
    genuineCompressedTree,
    dropC1UnseenOnly,
    dropC1CoherenceClock,
    dropC1Goodhart,
    dropC2LookupTable,
    dropC2LookupProgramBits,
    dropC2TightBudgetBits,
    dropC3BlindBfs,
    dropC3UnadaptedFailsShiftedTree,
    dropC4FrozenRegime,
    dropC4UntrainedStatic,
    allFourMinimalityChecksPassed,
  }
}

/* ============================================================================
 * Part 3: Constructive Novelty Beyond Chaining Prior Known Techniques (L0*)
 * ========================================================================== */

/**
 * Exact deterministic decision procedure for submonoid membership `plan ∈ library*`
 * (`ChainedFromLibrary library plan`), using bottom-up dynamic programming over plan indices.
 */
export function isChainedFromLibrary<A>(
  library: readonly (readonly A[])[],
  plan: readonly A[],
  actionEquals: (left: A, right: A) => boolean = (left, right) => Object.is(left, right),
): boolean {
  const n = plan.length
  const nonEmptyWords: Array<readonly A[]> = []
  for (let i = 0; i < library.length; i += 1) {
    const word = library[i]!
    if (word.length > 0) {
      nonEmptyWords.push(word)
    }
  }
  const reachable: boolean[] = new Array<boolean>(n + 1).fill(false)
  reachable[0] = true
  for (let pos = 0; pos < n; pos += 1) {
    if (!reachable[pos]) {
      continue
    }
    for (let wIdx = 0; wIdx < nonEmptyWords.length; wIdx += 1) {
      const word = nonEmptyWords[wIdx]!
      const end = pos + word.length
      if (end > n || reachable[end]) {
        continue
      }
      let matches = true
      for (let j = 0; j < word.length; j += 1) {
        if (!actionEquals(plan[pos + j]!, word[j]!)) {
          matches = false
          break
        }
      }
      if (matches) {
        reachable[end] = true
      }
    }
  }
  return reachable[n] === true
}

/** Exact sum of modular action magnitudes modulo 2. */
export function actionSumModTwo(plan: readonly bigint[]): bigint {
  let sum = 0n
  for (let i = 0; i < plan.length; i += 1) {
    assertNonNegative(plan[i]!, 'plan[i]')
    sum += plan[i]!
  }
  return sum % 2n
}

/** Prior even-sum technique library `L0 = [[2], [2, 2]]` on `ℤ / (2 * halfModulus) ℤ`. */
export function buildPriorEvenLibrary(halfModulus: bigint): readonly (readonly bigint[])[] {
  if (halfModulus < 2n) {
    throw new RangeError(`halfModulus must be >= 2 (got ${halfModulus.toString()})`)
  }
  return [[2n], [2n, 2n]]
}

/** Prior even-shift family (`s -> (s + 2) mod (2 * halfModulus)`) solved by `L0`. */
export function buildPriorEvenFamily(
  halfModulus: bigint,
): readonly DetProblem<bigint, bigint>[] {
  if (halfModulus < 2n) {
    throw new RangeError(`halfModulus must be >= 2 (got ${halfModulus.toString()})`)
  }
  const modulus = 2n * halfModulus
  const problems: DetProblem<bigint, bigint>[] = []
  for (let s = 0n; s < modulus; s += 1n) {
    problems.push(buildModularShiftProblem(modulus, 2n, s))
  }
  return problems
}

/** Novel parity-flipping problem on `ℤ / (2 * halfModulus) ℤ` with odd shift. */
export function buildNovelParityProblem(
  halfModulus: bigint,
  oddShift: bigint,
  startState: bigint,
): DetProblem<bigint, bigint> {
  if (halfModulus < 2n) {
    throw new RangeError(`halfModulus must be >= 2 (got ${halfModulus.toString()})`)
  }
  const modulus = 2n * halfModulus
  assertNonZeroResidue(oddShift, modulus, 'oddShift')
  if (oddShift % 2n !== 1n) {
    throw new RangeError(`oddShift must be odd (got ${oddShift.toString()})`)
  }
  return buildModularShiftProblem(modulus, oddShift, startState)
}

/** Strictly unseen novel parity-flipping family (`s ∈ {1 .. 2 * halfModulus - 1}`). */
export function buildNovelParityUnseenFamily(
  halfModulus: bigint,
  oddShift: bigint,
): readonly DetProblem<bigint, bigint>[] {
  if (halfModulus < 2n) {
    throw new RangeError(`halfModulus must be >= 2 (got ${halfModulus.toString()})`)
  }
  const modulus = 2n * halfModulus
  assertNonZeroResidue(oddShift, modulus, 'oddShift')
  if (oddShift % 2n !== 1n) {
    throw new RangeError(`oddShift must be odd (got ${oddShift.toString()})`)
  }
  return buildUnseenShiftFamily(modulus, oddShift)
}

/** Verification report proving constructive novelty beyond arbitrary finite chaining of `L0*`. */
export interface NoveltyBeyondChainingReport {
  readonly modulus: bigint
  readonly oddShift: bigint
  readonly priorLibraryAllEven: boolean
  readonly priorFamilySolvedCount: bigint
  readonly priorFamilySize: bigint
  readonly algebraicParityInvariantBlocksAllL0Chains: boolean
  readonly exhaustiveBoundedChainsTested: bigint
  readonly exhaustiveBoundedChainsSolved: bigint
  readonly synthesizedDelta: bigint
  readonly synthesizedPlanInPriorL0Star: boolean
  readonly synthesizedPlanInExpandedL1Star: boolean
  readonly unseenNovelSolvedCount: bigint
  readonly unseenNovelFamilySize: bigint
  readonly tightBudgetBits: bigint
  readonly solverDescriptionBits: bigint
  readonly noveltyVerified: boolean
}

/**
 * Constructively verify that NO finite chaining in `L0*` can solve `novelParityProblem`
 * (checked BOTH via exact algebraic parity invariant AND exhaustive enumeration up to
 * `exhaustiveMaxChainSteps`), while an adaptive Link solver synthesizes a genuinely new
 * operator outside `L0*`, expands `L0` to `L1`, and solves all `2 * m - 1` unseen novel tasks.
 */
export function verifyNoveltyBeyondLibraryChaining(
  halfModulus: bigint,
  oddShift: bigint,
  exhaustiveMaxChainSteps: number = 6,
): NoveltyBeyondChainingReport {
  if (halfModulus < 2n) {
    throw new RangeError(`halfModulus must be >= 2 (got ${halfModulus.toString()})`)
  }
  if (!Number.isInteger(exhaustiveMaxChainSteps) || exhaustiveMaxChainSteps < 1 || exhaustiveMaxChainSteps > 10) {
    throw new RangeError(
      `exhaustiveMaxChainSteps must be an integer in [1, 10] (got ${String(exhaustiveMaxChainSteps)})`,
    )
  }
  const modulus = 2n * halfModulus
  assertNonZeroResidue(oddShift, modulus, 'oddShift')
  if (oddShift % 2n !== 1n) {
    throw new RangeError(`oddShift must be odd (got ${oddShift.toString()})`)
  }

  const priorLibrary = buildPriorEvenLibrary(halfModulus)
  let priorLibraryAllEven = true
  for (let i = 0; i < priorLibrary.length; i += 1) {
    if (actionSumModTwo(priorLibrary[i]!) !== 0n) {
      priorLibraryAllEven = false
    }
  }

  const priorFamily = buildPriorEvenFamily(halfModulus)
  let priorFamilySolvedCount = 0n
  for (let i = 0; i < priorFamily.length; i += 1) {
    if (isValidPlan(priorFamily[i]!, [2n])) {
      priorFamilySolvedCount += 1n
    }
  }

  const probeNovelProblem = buildNovelParityProblem(halfModulus, oddShift, 0n)

  // Exhaustively enumerate EVERY chain of length 0 .. exhaustiveMaxChainSteps from L0*
  let currentLevel: (readonly bigint[])[] = [[]]
  let exhaustiveBoundedChainsTested = 0n
  let exhaustiveBoundedChainsSolved = 0n
  let allEnumeratedEvenParity = true

  for (let depth = 0; depth <= exhaustiveMaxChainSteps; depth += 1) {
    for (let i = 0; i < currentLevel.length; i += 1) {
      const chain = currentLevel[i]!
      exhaustiveBoundedChainsTested += 1n
      if (actionSumModTwo(chain) !== 0n) {
        allEnumeratedEvenParity = false
      }
      if (isValidPlan(probeNovelProblem, chain)) {
        exhaustiveBoundedChainsSolved += 1n
      }
    }
    if (depth < exhaustiveMaxChainSteps) {
      const nextLevel: (readonly bigint[])[] = []
      for (let i = 0; i < currentLevel.length; i += 1) {
        const prefix = currentLevel[i]!
        for (let wIdx = 0; wIdx < priorLibrary.length; wIdx += 1) {
          nextLevel.push([...prefix, ...priorLibrary[wIdx]!])
        }
      }
      currentLevel = nextLevel
    }
  }

  const algebraicParityInvariantBlocksAllL0Chains =
    priorLibraryAllEven &&
    allEnumeratedEvenParity &&
    oddShift % 2n === 1n &&
    modulus % 2n === 0n

  // Adaptive Link synthesis from ONE unlabeled transition (0 -> oddShift)
  const observation: UnlabeledTransition = {
    start: 0n,
    outcome: oddShift,
    reachedGoal: true,
  }
  const synthesizedDelta = inferModularDelta(modulus, observation)
  const synthesizedPlan: readonly bigint[] = [synthesizedDelta]
  const expandedLibrary: readonly (readonly bigint[])[] = [synthesizedPlan, ...priorLibrary]

  const synthesizedPlanInPriorL0Star = isChainedFromLibrary(priorLibrary, synthesizedPlan)
  const synthesizedPlanInExpandedL1Star = isChainedFromLibrary(expandedLibrary, synthesizedPlan)

  const width = natBitWidth(modulus)
  const tightBudget: ResourceBudget = {
    maxSteps: 1n,
    maxMemory: 1n,
    maxDescriptionBits: 2n + width,
  }
  const adaptiveSolver = vmToBoundedSolver<bigint, bigint>(
    `novel_synthesized_emit_${synthesizedDelta.toString()}`,
    { kind: 'emit', action: synthesizedDelta },
    width,
    width,
    1n,
  )
  const unseenNovelFamily = buildNovelParityUnseenFamily(halfModulus, oddShift)
  const capability = evaluateSolverCapability(adaptiveSolver, tightBudget, unseenNovelFamily)

  const noveltyVerified =
    priorLibraryAllEven &&
    priorFamilySolvedCount === BigInt(priorFamily.length) &&
    algebraicParityInvariantBlocksAllL0Chains &&
    exhaustiveBoundedChainsTested > 0n &&
    exhaustiveBoundedChainsSolved === 0n &&
    synthesizedDelta === oddShift &&
    !synthesizedPlanInPriorL0Star &&
    synthesizedPlanInExpandedL1Star &&
    capability.solvedCount === capability.totalCount &&
    capability.totalCount === modulus - 1n

  return {
    modulus,
    oddShift,
    priorLibraryAllEven,
    priorFamilySolvedCount,
    priorFamilySize: BigInt(priorFamily.length),
    algebraicParityInvariantBlocksAllL0Chains,
    exhaustiveBoundedChainsTested,
    exhaustiveBoundedChainsSolved,
    synthesizedDelta,
    synthesizedPlanInPriorL0Star,
    synthesizedPlanInExpandedL1Star,
    unseenNovelSolvedCount: capability.solvedCount,
    unseenNovelFamilySize: capability.totalCount,
    tightBudgetBits: tightBudget.maxDescriptionBits,
    solverDescriptionBits: adaptiveSolver.descriptionBits,
    noveltyVerified,
  }
}

/* ============================================================================
 * Part 4: Exact 8-Cell Orthogonal Independence (Capability × Valence × External Choice)
 * ========================================================================== */

/** Executable system carrying novel problem-solving capability, valence register, and optional external choice stream. */
export interface TriadChannelSystem {
  readonly cellLabel: string
  readonly problem: DetProblem<bigint, bigint>
  readonly priorLibrary: readonly (readonly bigint[])[]
  readonly selectedPlan: (step: bigint) => readonly bigint[]
  readonly valence: (state: bigint) => bigint
  readonly externalChoiceOracle?: (step: bigint) => boolean
}

/** Live executable verification verdict for one cell of the 8-cell triad. */
export interface TriadCellEvaluation {
  readonly cellLabel: string
  readonly targetCapability: boolean
  readonly targetValence: boolean
  readonly targetExternalChoice: boolean
  readonly solvesNovelProblem: boolean
  readonly hasNontrivialValence: boolean
  readonly usesExternalChoice: boolean
  readonly l0StarReachableCount: bigint
  readonly matchesExactCell: boolean
  readonly sampleOracleBits: readonly boolean[]
  readonly distinctBranchingPlansObserved: boolean
}

function plansEqual(left: readonly bigint[], right: readonly bigint[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let i = 0; i < left.length; i += 1) {
    if (left[i] !== right[i]) {
      return false
    }
  }
  return true
}

/**
 * Exact finite BFS closure over all states reachable from `problem.current` by arbitrary
 * finite chaining of `priorLibrary` (`L0*`).
 */
export function computeL0StarReachableStates(
  problem: DetProblem<bigint, bigint>,
  priorLibrary: readonly (readonly bigint[])[],
  maxStateCap: bigint = 64n,
): Set<bigint> {
  assertPositive(maxStateCap, 'maxStateCap')
  const visited = new Set<bigint>([problem.current])
  const queue: bigint[] = [problem.current]
  let head = 0
  while (head < queue.length && BigInt(visited.size) <= maxStateCap) {
    const state = queue[head]!
    head += 1
    for (let i = 0; i < priorLibrary.length; i += 1) {
      const word = priorLibrary[i]!
      const res = executeActions({ ...problem, current: state }, word)
      if (res.valid && res.reached !== undefined && !visited.has(res.reached)) {
        visited.add(res.reached)
        queue.push(res.reached)
      }
    }
  }
  return visited
}

/** Construct an executable `TriadChannelSystem` realizing any of the 8 Boolean cells `(cap, val, ext)`. */
export function constructOrthogonalTriadSystem(
  capability: boolean,
  valence: boolean,
  externalChoice: boolean,
): TriadChannelSystem {
  const problem = buildNovelParityProblem(2n, 1n, 0n)
  const priorLibrary = buildPriorEvenLibrary(2n)
  const externalChoiceOracle = externalChoice
    ? (step: bigint): boolean => step % 2n === 1n
    : undefined
  const selectedPlan: (step: bigint) => readonly bigint[] = externalChoiceOracle !== undefined
    ? capability
      ? (step: bigint) => (externalChoiceOracle(step) ? [1n] : [1n, 0n])
      : (step: bigint) => (externalChoiceOracle(step) ? [2n] : [0n])
    : capability
      ? () => [1n]
      : () => [2n]
  const valenceFn = valence
    ? (state: bigint): bigint => {
        if (state === 0n) {
          return -1n
        }
        if (state === 1n) {
          return 1n
        }
        return 0n
      }
    : (_state: bigint): bigint => 0n

  return {
    cellLabel: `cell_cap_${capability ? '1' : '0'}_val_${valence ? '1' : '0'}_ext_${externalChoice ? '1' : '0'}`,
    problem,
    priorLibrary,
    selectedPlan,
    valence: valenceFn,
    externalChoiceOracle,
  }
}

/**
 * Evaluate a `TriadChannelSystem` via exact finite `L0*` reachability closure, live plan execution
 * across choice indices, valence scan, and executable oracle-branching verification.
 */
export function evaluateTriadChannelSystem(
  system: TriadChannelSystem,
  expectedCapability: boolean,
  expectedValence: boolean,
  expectedExternalChoice: boolean,
): TriadCellEvaluation {
  const hasGap = hasProblemGap(system.problem)
  const reachableFromL0Star = computeL0StarReachableStates(system.problem, system.priorLibrary)
  let noL0ChainReachesGoal = true
  for (const state of reachableFromL0Star) {
    if (system.problem.desired(state)) {
      noL0ChainReachesGoal = false
    }
  }

  let allSampledPlansSolveOutsideL0Star = true
  const sampledPlans: Array<readonly bigint[]> = []
  for (let t = 0n; t < 4n; t += 1n) {
    const plan = system.selectedPlan(t)
    sampledPlans.push(plan)
    if (!isValidPlan(system.problem, plan) || isChainedFromLibrary(system.priorLibrary, plan)) {
      allSampledPlansSolveOutsideL0Star = false
    }
  }
  const solvesNovelProblem =
    hasGap && noL0ChainReachesGoal && allSampledPlansSolveOutsideL0Star

  let hasNegativeValence = false
  let hasPositiveValence = false
  for (let state = 0n; state < 4n; state += 1n) {
    const v = system.valence(state)
    if (v < 0n) {
      hasNegativeValence = true
    }
    if (v > 0n) {
      hasPositiveValence = true
    }
  }
  const hasNontrivialValence = hasNegativeValence && hasPositiveValence

  const sampleOracleBits: boolean[] = []
  let distinctBranchingPlansObserved = false
  if (system.externalChoiceOracle !== undefined) {
    for (let t = 0n; t < 4n; t += 1n) {
      sampleOracleBits.push(system.externalChoiceOracle(t))
    }
    for (let i = 0; i < sampleOracleBits.length; i += 1) {
      for (let j = i + 1; j < sampleOracleBits.length; j += 1) {
        if (
          sampleOracleBits[i] !== sampleOracleBits[j] &&
          !plansEqual(sampledPlans[i]!, sampledPlans[j]!)
        ) {
          distinctBranchingPlansObserved = true
        }
      }
    }
  }
  const usesExternalChoice =
    system.externalChoiceOracle !== undefined && distinctBranchingPlansObserved

  const matchesExactCell =
    solvesNovelProblem === expectedCapability &&
    hasNontrivialValence === expectedValence &&
    usesExternalChoice === expectedExternalChoice

  return {
    cellLabel: system.cellLabel,
    targetCapability: expectedCapability,
    targetValence: expectedValence,
    targetExternalChoice: expectedExternalChoice,
    solvesNovelProblem,
    hasNontrivialValence,
    usesExternalChoice,
    l0StarReachableCount: BigInt(reachableFromL0Star.size),
    matchesExactCell,
    sampleOracleBits,
    distinctBranchingPlansObserved,
  }
}

/** Construct and live-verify all 8 `(capability, valence, externalChoice)` orthogonal cells. */
export function verifyAllEightOrthogonalTriadCells(): {
  readonly cells: readonly TriadCellEvaluation[]
  readonly allEightCellsMatched: boolean
} {
  const bools: readonly boolean[] = [false, true]
  const cells: TriadCellEvaluation[] = []
  let allEightCellsMatched = true
  for (let ci = 0; ci < bools.length; ci += 1) {
    for (let vi = 0; vi < bools.length; vi += 1) {
      for (let ei = 0; ei < bools.length; ei += 1) {
        const cap = bools[ci]!
        const val = bools[vi]!
        const ext = bools[ei]!
        const system = constructOrthogonalTriadSystem(cap, val, ext)
        const evaluation = evaluateTriadChannelSystem(system, cap, val, ext)
        cells.push(evaluation)
        if (!evaluation.matchesExactCell) {
          allEightCellsMatched = false
        }
      }
    }
  }
  return { cells, allEightCellsMatched }
}
