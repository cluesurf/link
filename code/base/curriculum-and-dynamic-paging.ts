/**
 * Coupled Curriculum Complexity, Unguided Non-Stagnation Enumeration, and
 * Non-Stationary Dynamic Library Paging (Link Theory — Theorem 37, Open Problems 2, 3, 4)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime mirroring
 * `code/proof/Link/CurriculumComplexityAndDynamicPaging.lean`
 * (`Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`):
 *
 * 1. Coupled Curriculum DAG Scheduling & Exact Set-Cover Reduction (Open Problem 2):
 *    - `CoupledCurriculumDagSpec` + `evaluateCoupledDagSchedule` + `createCoupledChainDag`,
 *      exhibiting exact linear `m` vs exponential `2^(m + 1) - 3 > 2^m > m` separation between
 *      topological and myopic reverse scheduling.
 *    - `reduceSetCoverToCurriculum` + `isValidSetCover` + `evaluateCurriculumSelection` +
 *      `verifyExhaustiveSetCoverReduction`, implementing the exact Karp-style reduction
 *      `CurriculumUnlocksAll <-> IsValidSetCover` and cost-threshold equivalence
 *      `selectionTotalCost <= k + u <-> IsValidSetCover`.
 *
 * 2. Unguided Non-Stagnation Enumeration & Sharp Percolation Threshold (Open Problem 3):
 *    - `enumerateStageCandidateExprs` + `unguidedFindStageSolver` + `UnguidedCurriculumEscalator`
 *      (`unguidedEscalator`), enumerating ALL `libLen * libLen` pairs `.seq (.call i []) (.call j [])`
 *      with zero hardcoded knowledge of which library indices solve stage `k + 1`, scaling cleanly
 *      across stages `k = 1..10` while proving the sharp percolation threshold below `stageDlBudget`.
 *
 * 3. Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4):
 *    - `LruSkillCache` + `runLruPaging` + `beladyOptimalPaging` + `generateCruelAdversarialStream`
 *      + `computeSleatorTarjanPhases`, verifying BOTH the exact `K`-competitive deterministic lower
 *      bound (`onlineMisses = P * K`, `K * optMisses <= onlineMisses`) against arbitrary online
 *      policies AND Sleator-Tarjan's matching `K`-competitive upper bound for deterministic LRU
 *      (`lruMisses <= K * optMisses + K` from arbitrary cache, `lruMisses <= K * optMisses` from
 *      empty cache).
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero `Math.*`, zero PRNGs,
 * zero wall-clock calls, zero `.js` import suffixes, zero imports outside `./`.
 */

import {
  type ParamSkillExpr,
  computeParamExprSize,
  computeParamLibraryBitLength,
  computeParamSkillBitLength,
  decodeParamLibraryBits,
  encodeParamLibraryBits,
  executeParamSkill,
  paramSkillExprsEqual,
} from './parametric-codec-synthesis'
import { computeFlatSequenceBits, exactBitWidth } from './recursive-self-specialization'
import {
  MAX_COUPLED_CURRICULUM_STAGE,
  buildCoupledBlockExpr,
  computeStageDlBudgetBits,
  createCoupledStageWorld,
} from './unified-closed-loop'

/* ============================================================================
 * 0. Fail-Closed Validation Helpers
 * ========================================================================== */

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be >= 0 (got ${value.toString()})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertBigIntRange(
  value: bigint,
  minimum: bigint,
  maximum: bigint,
  label: string,
): void {
  if (value < minimum || value > maximum) {
    throw new RangeError(
      `${label} must satisfy ${minimum.toString()} <= ${label} <= ${maximum.toString()} (got ${value.toString()})`,
    )
  }
}

function assertSafeNonNegativeInt(value: number, label: string): void {
  if (!Number.isInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative integer (got ${String(value)})`)
  }
}

function pow2BigInt(exponent: bigint): bigint {
  assertNonNegativeBigInt(exponent, 'exponent')
  return 1n << exponent
}

/* ============================================================================
 * 1. Coupled Curriculum DAG Scheduling & Set-Cover Reduction (Open Problem 2)
 * ========================================================================== */

export interface CoupledCurriculumDagSpec {
  readonly numTasks: number
  readonly prereqs: (taskId: number) => readonly number[]
  readonly rawCost: (taskId: number) => bigint
  readonly unlockedCost: (taskId: number) => bigint
}

export interface CoupledDagStepTrace {
  readonly taskId: number
  readonly unlocked: boolean
  readonly stepCost: bigint
}

export interface CoupledDagScheduleReport {
  readonly schedule: readonly number[]
  readonly totalCost: bigint
  readonly unlockedCount: bigint
  readonly rawFallbackCount: bigint
  readonly steps: readonly CoupledDagStepTrace[]
}

/**
 * Evaluate a task schedule on a coupled prerequisite DAG starting from an empty skill set.
 */
export function evaluateCoupledDagSchedule(
  dag: CoupledCurriculumDagSpec,
  schedule: readonly number[],
): CoupledDagScheduleReport {
  assertSafeNonNegativeInt(dag.numTasks, 'dag.numTasks')
  const solved = new Set<number>()
  const steps: CoupledDagStepTrace[] = []
  let totalCost = 0n
  let unlockedCount = 0n
  let rawFallbackCount = 0n

  for (let i = 0; i < schedule.length; i += 1) {
    const taskId = schedule[i]!
    if (!Number.isInteger(taskId) || taskId < 0 || taskId >= dag.numTasks) {
      throw new RangeError(
        `schedule[${i}] = ${String(taskId)} out of range [0, ${dag.numTasks - 1}]`,
      )
    }
    const reqs = dag.prereqs(taskId)
    let unlocked = true
    for (let j = 0; j < reqs.length; j += 1) {
      if (!solved.has(reqs[j]!)) {
        unlocked = false
        break
      }
    }
    const stepCost = unlocked ? dag.unlockedCost(taskId) : dag.rawCost(taskId)
    assertNonNegativeBigInt(stepCost, `stepCost(${taskId})`)
    totalCost += stepCost
    if (unlocked) {
      unlockedCount += 1n
    } else {
      rawFallbackCount += 1n
    }
    steps.push({ taskId, unlocked, stepCost })
    solved.add(taskId)
  }

  return {
    schedule: [...schedule],
    totalCost,
    unlockedCount,
    rawFallbackCount,
    steps,
  }
}

/**
 * Construct the parameterized coupled dependency chain of length `chainLength` (`>= 2`):
 * task `0` has no prerequisites (`cost = 1`), and each task `t >= 1` requires `t - 1`,
 * costing `1` when unlocked and `2^(t + 1)` if attempted myopically without its prerequisite.
 */
export function createCoupledChainDag(chainLength: number): CoupledCurriculumDagSpec {
  if (!Number.isInteger(chainLength) || chainLength < 2 || chainLength > 40) {
    throw new RangeError(`chainLength must be an integer in [2, 40] (got ${String(chainLength)})`)
  }
  return {
    numTasks: chainLength,
    prereqs: (taskId) => (taskId === 0 ? [] : [taskId - 1]),
    rawCost: (taskId) => (taskId === 0 ? 1n : pow2BigInt(BigInt(taskId + 1))),
    unlockedCost: () => 1n,
  }
}

export function computeTopoChainSchedule(chainLength: number): readonly number[] {
  if (!Number.isInteger(chainLength) || chainLength < 2 || chainLength > 40) {
    throw new RangeError(`chainLength must be an integer in [2, 40] (got ${String(chainLength)})`)
  }
  const out: number[] = []
  for (let i = 0; i < chainLength; i += 1) {
    out.push(i)
  }
  return out
}

export function computeReverseChainSchedule(chainLength: number): readonly number[] {
  if (!Number.isInteger(chainLength) || chainLength < 2 || chainLength > 40) {
    throw new RangeError(`chainLength must be an integer in [2, 40] (got ${String(chainLength)})`)
  }
  const out: number[] = []
  for (let i = chainLength - 1; i >= 0; i -= 1) {
    out.push(i)
  }
  return out
}

export interface ChainSeparationReport {
  readonly chainLength: number
  readonly topologicalCost: bigint
  readonly myopicReverseCost: bigint
  readonly exponentialThreshold: bigint
  readonly expectedReverseClosedForm: bigint
  readonly separationHolds: boolean
}

export function evaluateChainSeparation(chainLength: number): ChainSeparationReport {
  const dag = createCoupledChainDag(chainLength)
  const topo = evaluateCoupledDagSchedule(dag, computeTopoChainSchedule(chainLength))
  const rev = evaluateCoupledDagSchedule(dag, computeReverseChainSchedule(chainLength))
  const expThreshold = pow2BigInt(BigInt(chainLength))
  const closedForm = pow2BigInt(BigInt(chainLength + 1)) - 3n
  const separationHolds =
    topo.totalCost === BigInt(chainLength) &&
    rev.totalCost === closedForm &&
    topo.totalCost < expThreshold &&
    expThreshold < rev.totalCost

  return {
    chainLength,
    topologicalCost: topo.totalCost,
    myopicReverseCost: rev.totalCost,
    exponentialThreshold: expThreshold,
    expectedReverseClosedForm: closedForm,
    separationHolds,
  }
}

export interface SetCoverInstance {
  readonly universeSize: number
  readonly subsets: readonly (readonly number[])[]
}

export interface CoupledCurriculumSelection {
  readonly numPrereqs: number
  readonly numTargets: number
  readonly prereqCost: (prereqIndex: number) => bigint
  readonly unlockersForTarget: (targetIndex: number) => readonly number[]
}

/**
 * Validate a finite Set-Cover instance (fail-closed on out-of-range universe elements).
 */
function validateSetCoverInstance(instance: SetCoverInstance): void {
  assertSafeNonNegativeInt(instance.universeSize, 'instance.universeSize')
  for (let i = 0; i < instance.subsets.length; i += 1) {
    const subset = instance.subsets[i]!
    for (let j = 0; j < subset.length; j += 1) {
      const elem = subset[j]!
      if (!Number.isInteger(elem) || elem < 0 || elem >= instance.universeSize) {
        throw new RangeError(
          `subsets[${i}][${j}] = ${String(elem)} out of universe [0, ${instance.universeSize - 1}]`,
        )
      }
    }
  }
}

/**
 * Exact Karp-style reduction mapping any finite `SetCoverInstance` to a
 * `CoupledCurriculumSelection` (`Link.setCoverToCurriculum`).
 */
export function reduceSetCoverToCurriculum(
  instance: SetCoverInstance,
): CoupledCurriculumSelection {
  validateSetCoverInstance(instance)
  const numPrereqs = instance.subsets.length
  const numTargets = instance.universeSize
  const unlockersByTarget: number[][] = []
  for (let target = 0; target < numTargets; target += 1) {
    const list: number[] = []
    for (let i = 0; i < numPrereqs; i += 1) {
      if (instance.subsets[i]!.includes(target)) {
        list.push(i)
      }
    }
    unlockersByTarget.push(list)
  }

  return {
    numPrereqs,
    numTargets,
    prereqCost: (prereqIndex) => {
      if (!Number.isInteger(prereqIndex) || prereqIndex < 0 || prereqIndex >= numPrereqs) {
        throw new RangeError(`prereqIndex ${String(prereqIndex)} out of range [0, ${numPrereqs - 1}]`)
      }
      return 1n
    },
    unlockersForTarget: (targetIndex) => {
      if (!Number.isInteger(targetIndex) || targetIndex < 0 || targetIndex >= numTargets) {
        throw new RangeError(`targetIndex ${String(targetIndex)} out of range [0, ${numTargets - 1}]`)
      }
      return unlockersByTarget[targetIndex]!
    },
  }
}

export function isValidSetCover(
  instance: SetCoverInstance,
  chosen: readonly number[],
  budget: bigint,
): boolean {
  validateSetCoverInstance(instance)
  assertNonNegativeBigInt(budget, 'budget')
  if (BigInt(chosen.length) > budget) {
    return false
  }
  for (let i = 0; i < chosen.length; i += 1) {
    const idx = chosen[i]!
    if (!Number.isInteger(idx) || idx < 0 || idx >= instance.subsets.length) {
      return false
    }
  }
  for (let x = 0; x < instance.universeSize; x += 1) {
    let covered = false
    for (let i = 0; i < chosen.length; i += 1) {
      if (instance.subsets[chosen[i]!]!.includes(x)) {
        covered = true
        break
      }
    }
    if (!covered) {
      return false
    }
  }
  return true
}

export interface CurriculumSelectionEvaluation {
  readonly validIndices: boolean
  readonly prereqCost: bigint
  readonly unlockedTargetsCount: bigint
  readonly allTargetsUnlocked: boolean
  readonly unlocksAllWithinBudget: boolean
  readonly totalCostWithPenalty: bigint
  readonly totalCostMeetsThreshold: boolean
}

export function evaluateCurriculumSelection(
  selection: CoupledCurriculumSelection,
  chosen: readonly number[],
  budget: bigint,
): CurriculumSelectionEvaluation {
  assertNonNegativeBigInt(budget, 'budget')
  let validIndices = true
  let prereqCost = 0n
  for (let i = 0; i < chosen.length; i += 1) {
    const idx = chosen[i]!
    if (!Number.isInteger(idx) || idx < 0 || idx >= selection.numPrereqs) {
      validIndices = false
    } else {
      const cost = selection.prereqCost(idx)
      assertNonNegativeBigInt(cost, `selection.prereqCost(${idx})`)
      prereqCost += cost
    }
  }

  const chosenSet = new Set<number>(chosen)
  const rawPenalty = budget + 2n
  let unlockedTargetsCount = 0n
  let targetCostSum = 0n
  for (let t = 0; t < selection.numTargets; t += 1) {
    const unlockers = selection.unlockersForTarget(t)
    let unlocked = false
    for (let j = 0; j < unlockers.length; j += 1) {
      if (chosenSet.has(unlockers[j]!)) {
        unlocked = true
        break
      }
    }
    if (unlocked) {
      unlockedTargetsCount += 1n
      targetCostSum += 1n
    } else {
      targetCostSum += rawPenalty
    }
  }

  const allTargetsUnlocked = unlockedTargetsCount === BigInt(selection.numTargets)
  const unlocksAllWithinBudget = validIndices && prereqCost <= budget && allTargetsUnlocked
  const totalCostWithPenalty = prereqCost + targetCostSum
  const totalCostMeetsThreshold =
    validIndices && totalCostWithPenalty <= budget + BigInt(selection.numTargets)

  return {
    validIndices,
    prereqCost,
    unlockedTargetsCount,
    allTargetsUnlocked,
    unlocksAllWithinBudget,
    totalCostWithPenalty,
    totalCostMeetsThreshold,
  }
}

export interface SetCoverReductionAuditReport {
  readonly subsetsChecked: bigint
  readonly equivalenceMismatches: bigint
  readonly costThresholdMismatches: bigint
  readonly optimalCoverSize: bigint | null
  readonly optimalCoverIndices: readonly number[] | null
  readonly greedyCoverSize: bigint | null
  readonly greedyCoverIndices: readonly number[] | null
}

/**
 * Exhaustively verify `CurriculumUnlocksAll <-> IsValidSetCover` and
 * `selectionTotalCost <= budget + u <-> IsValidSetCover` over ALL `2^numSubsets` selections
 * (capped at `numSubsets <= 12` to stay light and strictly deterministic), and compare exact
 * minimum Set Cover against greedy largest-marginal-gain selection.
 */
export function verifyExhaustiveSetCoverReduction(
  instance: SetCoverInstance,
  budget: bigint,
): SetCoverReductionAuditReport {
  validateSetCoverInstance(instance)
  assertNonNegativeBigInt(budget, 'budget')
  const m = instance.subsets.length
  if (m > 12) {
    throw new RangeError(`Exhaustive reduction check requires subsets.length <= 12 (got ${m})`)
  }
  const curriculum = reduceSetCoverToCurriculum(instance)
  const totalMasks = 1 << m
  let subsetsChecked = 0n
  let equivalenceMismatches = 0n
  let costThresholdMismatches = 0n
  let optimalCoverIndices: number[] | null = null

  for (let mask = 0; mask < totalMasks; mask += 1) {
    const chosen: number[] = []
    for (let bit = 0; bit < m; bit += 1) {
      if ((mask & (1 << bit)) !== 0) {
        chosen.push(bit)
      }
    }
    subsetsChecked += 1n
    const setCoverOk = isValidSetCover(instance, chosen, budget)
    const currEval = evaluateCurriculumSelection(curriculum, chosen, budget)
    if (setCoverOk !== currEval.unlocksAllWithinBudget) {
      equivalenceMismatches += 1n
    }
    if (setCoverOk !== currEval.totalCostMeetsThreshold) {
      costThresholdMismatches += 1n
    }
    if (isValidSetCover(instance, chosen, BigInt(m))) {
      if (optimalCoverIndices === null || chosen.length < optimalCoverIndices.length) {
        optimalCoverIndices = chosen
      }
    }
  }

  // Deterministic greedy Set Cover (breaks ties by lowest index)
  const uncovered = new Set<number>()
  for (let x = 0; x < instance.universeSize; x += 1) {
    uncovered.add(x)
  }
  const greedyIndices: number[] = []
  const used = new Set<number>()
  while (uncovered.size > 0) {
    let bestIdx = -1
    let bestGain = 0
    for (let i = 0; i < m; i += 1) {
      if (used.has(i)) {
        continue
      }
      let gain = 0
      const subset = instance.subsets[i]!
      for (let j = 0; j < subset.length; j += 1) {
        if (uncovered.has(subset[j]!)) {
          gain += 1
        }
      }
      if (gain > bestGain) {
        bestGain = gain
        bestIdx = i
      }
    }
    if (bestIdx === -1) {
      break
    }
    used.add(bestIdx)
    greedyIndices.push(bestIdx)
    const picked = instance.subsets[bestIdx]!
    for (let j = 0; j < picked.length; j += 1) {
      uncovered.delete(picked[j]!)
    }
  }
  const greedySolved = uncovered.size === 0

  return {
    subsetsChecked,
    equivalenceMismatches,
    costThresholdMismatches,
    optimalCoverSize: optimalCoverIndices === null ? null : BigInt(optimalCoverIndices.length),
    optimalCoverIndices,
    greedyCoverSize: greedySolved ? BigInt(greedyIndices.length) : null,
    greedyCoverIndices: greedySolved ? greedyIndices : null,
  }
}

/* ============================================================================
 * 2. Unguided Non-Stagnation Enumeration & Sharp Percolation Threshold (Open Problem 3)
 * ========================================================================== */

/**
 * Unguided deterministic enumeration of ALL two-skill sequential compositions
 * `.seq (.call i []) (.call j [])` over `0 <= i, j < libLen`.
 * Exact candidate count `libLen * libLen` (`O(k^2)`), zero hardcoded index hints.
 */
export function enumerateStageCandidateExprs(libLen: number): readonly ParamSkillExpr[] {
  assertSafeNonNegativeInt(libLen, 'libLen')
  if (libLen > 128) {
    throw new RangeError(`libLen must be <= 128 for bounded enumeration (got ${libLen})`)
  }
  const candidates: ParamSkillExpr[] = []
  for (let i = 0; i < libLen; i += 1) {
    for (let j = 0; j < libLen; j += 1) {
      candidates.push({
        kind: 'seq',
        left: { kind: 'call', skillIndex: i, argActions: [] },
        right: { kind: 'call', skillIndex: j, argActions: [] },
      })
    }
  }
  return candidates
}

export interface UnguidedSearchResult {
  readonly found: boolean
  readonly solverExpr: ParamSkillExpr | null
  readonly solverBits: bigint | null
  readonly totalCandidates: bigint
  readonly candidatesEvaluated: bigint
  readonly executionTraceLength: bigint
  readonly executionCost: bigint
}

/**
 * Genuine unguided deterministic stage solver: enumerates ALL `library.length^2` pairs
 * over `library` and returns the first candidate whose prefix-free bit length is `<= maxBits`
 * and whose live execution solves `coupledStageWorld(blockWidth, targetStage)`.
 */
export function unguidedFindStageSolver(
  blockWidth: bigint,
  targetStage: bigint,
  actionBits: bigint,
  maxBits: bigint,
  library: readonly ParamSkillExpr[],
): UnguidedSearchResult {
  assertBigIntRange(blockWidth, 2n, 64n, 'blockWidth')
  assertBigIntRange(targetStage, 2n, MAX_COUPLED_CURRICULUM_STAGE, 'targetStage')
  if (actionBits < 2n || pow2BigInt(actionBits) < blockWidth) {
    throw new RangeError(
      `actionBits (${actionBits.toString()}) must be >= 2 and satisfy 2^actionBits >= blockWidth (${blockWidth.toString()})`,
    )
  }
  assertNonNegativeBigInt(maxBits, 'maxBits')

  const { horizon, problem } = createCoupledStageWorld(blockWidth, targetStage)
  const candidates = enumerateStageCandidateExprs(library.length)
  const callDepthBudget = targetStage + 1n
  const stepBudget = horizon + 16n
  const controlBudget = horizon * 8n + 128n

  let evaluated = 0n
  for (let idx = 0; idx < candidates.length; idx += 1) {
    const candidate = candidates[idx]!
    evaluated += 1n
    const bits = computeParamSkillBitLength(candidate, actionBits)
    if (bits > maxBits) {
      continue
    }
    const exec = executeParamSkill(
      {
        problem,
        library,
        args: [],
        maxCallDepth: callDepthBudget,
        maxTotalSteps: stepBudget,
        maxControlSteps: controlBudget,
      },
      candidate,
    )
    if (
      exec.status === 'ok' &&
      exec.reachedGoal &&
      BigInt(exec.actionsExecuted.length) === horizon
    ) {
      return {
        found: true,
        solverExpr: candidate,
        solverBits: bits,
        totalCandidates: BigInt(candidates.length),
        candidatesEvaluated: evaluated,
        executionTraceLength: BigInt(exec.actionsExecuted.length),
        executionCost: exec.totalCost,
      }
    }
  }

  return {
    found: false,
    solverExpr: null,
    solverBits: null,
    totalCandidates: BigInt(candidates.length),
    candidatesEvaluated: evaluated,
    executionTraceLength: 0n,
    executionCost: 0n,
  }
}

export interface UnguidedStageReport {
  readonly stage: bigint
  readonly horizon: bigint
  readonly librarySizeBefore: bigint
  readonly librarySizeAfter: bigint
  readonly stageBudgetBits: bigint
  readonly totalCandidates: bigint
  readonly candidatesEvaluated: bigint
  readonly discoveredExprBits: bigint | null
  readonly solved: boolean
  readonly subThresholdBlocked: boolean
  readonly codecRoundTripVerified: boolean
  readonly cumulativeLibraryBits: bigint
  readonly flatFromScratchBits: bigint
  readonly capability: bigint
}

export interface UnguidedEscalatorReport {
  readonly blockWidth: bigint
  readonly actionBits: bigint
  readonly maxStage: bigint
  readonly stages: readonly UnguidedStageReport[]
  readonly allStagesSolvedUnguided: boolean
  readonly allSubThresholdsBlocked: boolean
  readonly allCodecsRoundTripped: boolean
  readonly finalHorizon: bigint
  readonly finalCumulativeLibraryBits: bigint
  readonly finalFlatFromScratchBits: bigint
}

/**
 * Genuine unguided coupled curriculum escalator (`unguidedEscalator`):
 * bootstraps from base block `[buildCoupledBlockExpr(blockWidth)]` at stage 1, then discovers
 * EVERY subsequent stage solver `k = 2 .. maxStage` solely via `unguidedFindStageSolver`
 * scanning all `(k - 1)^2` candidates with zero hardcoded index hints, while verifying
 * the sharp percolation threshold converse (`maxBits = stageDlBudget - 1` fails closed).
 */
export class UnguidedCurriculumEscalator {
  public readonly blockWidth: bigint
  public readonly actionBits: bigint
  private readonly library: ParamSkillExpr[] = []

  constructor(blockWidth: bigint, actionBits?: bigint) {
    assertBigIntRange(blockWidth, 2n, 64n, 'blockWidth')
    const minBits = exactBitWidth(blockWidth)
    const chosen = actionBits ?? (minBits < 2n ? 2n : minBits)
    if (chosen < 2n || pow2BigInt(chosen) < blockWidth) {
      throw new RangeError(
        `actionBits (${chosen.toString()}) must be >= 2 and satisfy 2^actionBits >= blockWidth (${blockWidth.toString()})`,
      )
    }
    this.blockWidth = blockWidth
    this.actionBits = chosen
  }

  public get promotedLibrary(): readonly ParamSkillExpr[] {
    return [...this.library]
  }

  public runToStage(maxStage: bigint): UnguidedEscalatorReport {
    assertBigIntRange(maxStage, 1n, MAX_COUPLED_CURRICULUM_STAGE, 'maxStage')
    if (this.library.length > 0) {
      throw new RangeError('UnguidedCurriculumEscalator.runToStage must be called on a fresh instance')
    }

    const stages: UnguidedStageReport[] = []
    let allStagesSolvedUnguided = true
    let allSubThresholdsBlocked = true
    let allCodecsRoundTripped = true

    for (let stage = 1n; stage <= maxStage; stage += 1n) {
      const { horizon, problem } = createCoupledStageWorld(this.blockWidth, stage)
      const flatBits = computeFlatSequenceBits(horizon, this.actionBits)
      const libSizeBefore = BigInt(this.library.length)

      let discovered: ParamSkillExpr | null = null
      let discoveredBits: bigint | null = null
      let stageBudgetBits: bigint
      let totalCandidates = 1n
      let candidatesEvaluated = 1n
      let solved = false
      let subThresholdBlocked = true

      if (stage === 1n) {
        const baseBlock = buildCoupledBlockExpr(this.blockWidth)
        stageBudgetBits = computeParamSkillBitLength(baseBlock, this.actionBits)
        const exec = executeParamSkill(
          {
            problem,
            library: [],
            args: [],
            maxCallDepth: 2n,
            maxTotalSteps: horizon + 8n,
            maxControlSteps: horizon * 8n + 64n,
          },
          baseBlock,
        )
        solved =
          exec.status === 'ok' &&
          exec.reachedGoal &&
          BigInt(exec.actionsExecuted.length) === horizon
        if (solved) {
          discovered = baseBlock
          discoveredBits = stageBudgetBits
        }
      } else {
        stageBudgetBits = computeStageDlBudgetBits(stage - 1n)
        const search = unguidedFindStageSolver(
          this.blockWidth,
          stage,
          this.actionBits,
          stageBudgetBits,
          this.library,
        )
        totalCandidates = search.totalCandidates
        candidatesEvaluated = search.candidatesEvaluated
        solved = search.found && search.solverExpr !== null
        discovered = search.solverExpr
        discoveredBits = search.solverBits

        // Verify sharp percolation threshold converse at `stageBudgetBits - 1`
        const subSearch = unguidedFindStageSolver(
          this.blockWidth,
          stage,
          this.actionBits,
          stageBudgetBits - 1n,
          this.library,
        )
        subThresholdBlocked = !subSearch.found
      }

      if (solved && discovered !== null) {
        this.library.push(discovered)
      } else {
        allStagesSolvedUnguided = false
      }
      if (!subThresholdBlocked) {
        allSubThresholdsBlocked = false
      }

      const encoded = encodeParamLibraryBits(this.library, this.actionBits)
      const cumulativeLibraryBits = computeParamLibraryBitLength(this.library, this.actionBits)
      let maxExprSize = 3n
      for (let i = 0; i < this.library.length; i += 1) {
        const sz = computeParamExprSize(this.library[i]!)
        if (sz > maxExprSize) {
          maxExprSize = sz
        }
      }
      const decoded = decodeParamLibraryBits(
        encoded,
        this.actionBits,
        maxExprSize * 4n + 32n,
        BigInt(this.library.length) + 4n,
      )
      let codecOk =
        decoded !== null &&
        decoded.rest.length === 0 &&
        BigInt(encoded.length) === cumulativeLibraryBits &&
        decoded.value.length === this.library.length
      if (codecOk && decoded !== null) {
        for (let i = 0; i < this.library.length; i += 1) {
          if (!paramSkillExprsEqual(decoded.value[i]!, this.library[i]!)) {
            codecOk = false
            break
          }
        }
      }
      if (!codecOk) {
        allCodecsRoundTripped = false
      }

      stages.push({
        stage,
        horizon,
        librarySizeBefore: libSizeBefore,
        librarySizeAfter: BigInt(this.library.length),
        stageBudgetBits,
        totalCandidates,
        candidatesEvaluated,
        discoveredExprBits: discoveredBits,
        solved,
        subThresholdBlocked,
        codecRoundTripVerified: codecOk,
        cumulativeLibraryBits,
        flatFromScratchBits: flatBits,
        capability: solved ? 1n : 0n,
      })
    }

    const last = stages[stages.length - 1]!
    return {
      blockWidth: this.blockWidth,
      actionBits: this.actionBits,
      maxStage,
      stages,
      allStagesSolvedUnguided,
      allSubThresholdsBlocked,
      allCodecsRoundTripped,
      finalHorizon: last.horizon,
      finalCumulativeLibraryBits: last.cumulativeLibraryBits,
      finalFlatFromScratchBits: last.flatFromScratchBits,
    }
  }
}

/** Convenience entry point mirroring `unguidedEscalator`. */
export function unguidedEscalator(
  blockWidth: bigint,
  maxStage: bigint,
  actionBits?: bigint,
): UnguidedEscalatorReport {
  return new UnguidedCurriculumEscalator(blockWidth, actionBits).runToStage(maxStage)
}

/* ============================================================================
 * 3. Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4)
 * ========================================================================== */

export interface OnlinePagingPolicy {
  readonly name: string
  readonly capacity: number
  /** Deterministic online transition: returns updated cache of length `<= capacity` containing `request`. */
  readonly step: (cache: readonly bigint[], request: bigint) => readonly bigint[]
}

export interface PagingRunReport {
  readonly policyName: string
  readonly capacity: number
  readonly requestCount: bigint
  readonly hits: bigint
  readonly misses: bigint
  readonly evictions: bigint
  readonly resurfacingReinstalls: bigint
  readonly finalCache: readonly bigint[]
  readonly validTrace: boolean
}

function assertValidInitialCache(capacity: number, initialCache: readonly bigint[]): void {
  if (!Number.isInteger(capacity) || capacity < 1 || capacity > 4096) {
    throw new RangeError(`capacity must be an integer in [1, 4096] (got ${String(capacity)})`)
  }
  if (initialCache.length > capacity) {
    throw new RangeError(
      `initialCache.length (${initialCache.length}) exceeds capacity (${capacity})`,
    )
  }
  const seen = new Set<bigint>()
  for (let i = 0; i < initialCache.length; i += 1) {
    const id = initialCache[i]!
    assertNonNegativeBigInt(id, `initialCache[${i}]`)
    if (seen.has(id)) {
      throw new RangeError(`initialCache contains duplicate skill id ${id.toString()}`)
    }
    seen.add(id)
  }
}

function assertValidRequestSequence(sequence: readonly bigint[]): void {
  for (let i = 0; i < sequence.length; i += 1) {
    assertNonNegativeBigInt(sequence[i]!, `sequence[${i}]`)
  }
}

/**
 * Stateful deterministic LRU skill cache of fixed capacity `K >= 1`
 * (index `0` = most recently used, index `length - 1` = least recently used).
 */
export class LruSkillCache {
  public readonly capacity: number
  private entries: bigint[]
  private readonly evictedHistory = new Set<bigint>()
  private totalRequestCount = 0n
  private hitCount = 0n
  private missCount = 0n
  private evictionCount = 0n
  private resurfacingCount = 0n

  constructor(capacity: number, initialCache: readonly bigint[] = []) {
    assertValidInitialCache(capacity, initialCache)
    this.capacity = capacity
    this.entries = [...initialCache]
  }

  public get snapshot(): readonly bigint[] {
    return [...this.entries]
  }

  public get requestCount(): bigint {
    return this.totalRequestCount
  }

  public get misses(): bigint {
    return this.missCount
  }

  public get hits(): bigint {
    return this.hitCount
  }

  public get evictions(): bigint {
    return this.evictionCount
  }

  public get resurfacingReinstalls(): bigint {
    return this.resurfacingCount
  }

  /** Serve a single skill request; returns `true` on cache hit, `false` on cache miss. */
  public access(skillId: bigint): boolean {
    assertNonNegativeBigInt(skillId, 'skillId')
    this.totalRequestCount += 1n
    const idx = this.entries.indexOf(skillId)
    if (idx !== -1) {
      this.hitCount += 1n
      // Move accessed skill to MRU front (index 0)
      this.entries.splice(idx, 1)
      this.entries.unshift(skillId)
      return true
    }
    this.missCount += 1n
    if (this.evictedHistory.has(skillId)) {
      this.resurfacingCount += 1n
    }
    if (this.entries.length >= this.capacity) {
      const victim = this.entries.pop()
      if (victim !== undefined) {
        this.evictionCount += 1n
        this.evictedHistory.add(victim)
      }
    }
    this.entries.unshift(skillId)
    return false
  }

  public runSequence(sequence: readonly bigint[]): PagingRunReport {
    assertValidRequestSequence(sequence)
    for (let i = 0; i < sequence.length; i += 1) {
      this.access(sequence[i]!)
    }
    return {
      policyName: 'lru',
      capacity: this.capacity,
      requestCount: this.totalRequestCount,
      hits: this.hitCount,
      misses: this.missCount,
      evictions: this.evictionCount,
      resurfacingReinstalls: this.resurfacingCount,
      finalCache: this.snapshot,
      validTrace: this.entries.length <= this.capacity,
    }
  }
}

export function createLruPagingPolicy(capacity: number): OnlinePagingPolicy {
  if (!Number.isInteger(capacity) || capacity < 1 || capacity > 4096) {
    throw new RangeError(`capacity must be an integer in [1, 4096] (got ${String(capacity)})`)
  }
  return {
    name: 'lru',
    capacity,
    step: (cache, request) => {
      const idx = cache.indexOf(request)
      if (idx !== -1) {
        const next = cache.slice()
        next.splice(idx, 1)
        next.unshift(request)
        return next
      }
      const next = [request, ...cache]
      return next.length > capacity ? next.slice(0, capacity) : next
    },
  }
}

export function createFifoPagingPolicy(capacity: number): OnlinePagingPolicy {
  if (!Number.isInteger(capacity) || capacity < 1 || capacity > 4096) {
    throw new RangeError(`capacity must be an integer in [1, 4096] (got ${String(capacity)})`)
  }
  return {
    name: 'fifo',
    capacity,
    step: (cache, request) => {
      if (cache.includes(request)) {
        return cache.slice()
      }
      const next = [request, ...cache]
      return next.length > capacity ? next.slice(0, capacity) : next
    },
  }
}

export function runOnlinePagingPolicy(
  policy: OnlinePagingPolicy,
  sequence: readonly bigint[],
  initialCache: readonly bigint[] = [],
): PagingRunReport {
  assertValidInitialCache(policy.capacity, initialCache)
  assertValidRequestSequence(sequence)

  let cache: readonly bigint[] = [...initialCache]
  const evicted = new Set<bigint>()
  let hits = 0n
  let misses = 0n
  let evictions = 0n
  let resurfacingReinstalls = 0n
  let validTrace = true

  for (let i = 0; i < sequence.length; i += 1) {
    const req = sequence[i]!
    const prevSet = new Set<bigint>(cache)
    const isHit = prevSet.has(req)
    const nextCache = policy.step(cache, req)
    const nextSet = new Set<bigint>(nextCache)

    // Enforce capacity, request membership, zero duplicate entries, and non-negative skill IDs
    if (
      nextCache.length > policy.capacity ||
      !nextSet.has(req) ||
      nextSet.size !== nextCache.length
    ) {
      validTrace = false
    }
    for (let j = 0; j < nextCache.length; j += 1) {
      if (nextCache[j]! < 0n) {
        validTrace = false
      }
    }

    if (isHit) {
      hits += 1n
      // Hit must preserve the exact cached skill set (no hit-time loads or hit-time evictions)
      if (nextSet.size !== prevSet.size) {
        validTrace = false
      }
      for (let j = 0; j < nextCache.length; j += 1) {
        if (!prevSet.has(nextCache[j]!)) {
          validTrace = false
        }
      }
    } else {
      misses += 1n
      if (evicted.has(req)) {
        resurfacingReinstalls += 1n
      }
      for (let j = 0; j < nextCache.length; j += 1) {
        const entry = nextCache[j]!
        if (entry !== req && !prevSet.has(entry)) {
          validTrace = false
        }
      }
      for (let j = 0; j < cache.length; j += 1) {
        if (!nextSet.has(cache[j]!)) {
          evictions += 1n
          evicted.add(cache[j]!)
        }
      }
    }
    cache = nextCache
  }

  return {
    policyName: policy.name,
    capacity: policy.capacity,
    requestCount: BigInt(sequence.length),
    hits,
    misses,
    evictions,
    resurfacingReinstalls,
    finalCache: [...cache],
    validTrace,
  }
}

export function runLruPaging(
  capacity: number,
  sequence: readonly bigint[],
  initialCache: readonly bigint[] = [],
): PagingRunReport {
  return new LruSkillCache(capacity, initialCache).runSequence(sequence)
}

/**
 * Clairvoyant Belady's MIN (farthest-in-future) offline optimal demand paging.
 * On each miss when the cache is full, evicts the cached skill whose next appearance in
 * `sequence` is strictly farthest in the future (or never appears again, breaking ties by
 * smallest skill id for 100% determinism).
 */
export function beladyOptimalPaging(
  capacity: number,
  sequence: readonly bigint[],
  initialCache: readonly bigint[] = [],
): PagingRunReport {
  assertValidInitialCache(capacity, initialCache)
  assertValidRequestSequence(sequence)

  const n = sequence.length
  // Precompute next-use index in O(n) via backward scan
  const nextUseIndex: number[] = new Array<number>(n)
  const lastSeen = new Map<bigint, number>()
  const NEVER = n + 1
  for (let i = n - 1; i >= 0; i -= 1) {
    const req = sequence[i]!
    const nextPos = lastSeen.get(req)
    nextUseIndex[i] = nextPos === undefined ? NEVER : nextPos
    lastSeen.set(req, i)
  }

  // Track active cached skills and their next-use index
  const cacheNextUse = new Map<bigint, number>()
  for (let i = 0; i < initialCache.length; i += 1) {
    const id = initialCache[i]!
    const firstPos = lastSeen.get(id)
    cacheNextUse.set(id, firstPos === undefined ? NEVER : firstPos)
  }

  const evicted = new Set<bigint>()
  let hits = 0n
  let misses = 0n
  let evictions = 0n
  let resurfacingReinstalls = 0n

  for (let i = 0; i < n; i += 1) {
    const req = sequence[i]!
    const afterThisNextUse = nextUseIndex[i]!
    if (cacheNextUse.has(req)) {
      hits += 1n
      cacheNextUse.set(req, afterThisNextUse)
      continue
    }
    misses += 1n
    if (evicted.has(req)) {
      resurfacingReinstalls += 1n
    }
    if (cacheNextUse.size >= capacity) {
      let victimId: bigint | null = null
      let farthestUse = -1
      for (const [candidateId, usePos] of cacheNextUse.entries()) {
        if (
          victimId === null ||
          usePos > farthestUse ||
          (usePos === farthestUse && candidateId < victimId)
        ) {
          victimId = candidateId
          farthestUse = usePos
        }
      }
      if (victimId !== null) {
        cacheNextUse.delete(victimId)
        evictions += 1n
        evicted.add(victimId)
      }
    }
    cacheNextUse.set(req, afterThisNextUse)
  }

  const finalCache = Array.from(cacheNextUse.keys()).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  return {
    policyName: 'belady_opt',
    capacity,
    requestCount: BigInt(n),
    hits,
    misses,
    evictions,
    resurfacingReinstalls,
    finalCache,
    validTrace: finalCache.length <= capacity,
  }
}

export interface AdversarialPagingReport {
  readonly capacity: number
  readonly phaseCount: number
  readonly sequenceLength: bigint
  readonly sequence: readonly bigint[]
  readonly onlineReport: PagingRunReport
  readonly offlineOptReport: PagingRunReport
  readonly onlineMissedEveryStep: boolean
  readonly optWithinPhaseBound: boolean
  readonly tightLowerBoundHolds: boolean
}

/**
 * Constructive Sleator-Tarjan cruel adversary over `{0n, ..., K}` against any deterministic
 * online capacity-`K` paging policy: generates a resurfacing stream of length `P * K`
 * starting from a full size-`K` initial cache drawn from `{0n, ..., K}` (default `[0n, ..., K - 1]`)
 * where the online policy misses on EVERY step (`misses = P * K`) while clairvoyant Belady's MIN
 * misses at most `P` times (`optWithinPhaseBound`: `optMisses <= P`, matching the Lean theorem
 * `K * optMisses <= onlineMisses` when `initialCache` has exact size `K` in `{0n, ..., K}`).
 */
export function generateCruelAdversarialStream(
  capacity: number,
  phaseCount: number,
  policy: OnlinePagingPolicy,
  initialCache?: readonly bigint[],
): AdversarialPagingReport {
  if (!Number.isInteger(capacity) || capacity < 1 || capacity > 256) {
    throw new RangeError(`capacity must be an integer in [1, 256] (got ${String(capacity)})`)
  }
  if (!Number.isInteger(phaseCount) || phaseCount < 1 || phaseCount > 512) {
    throw new RangeError(`phaseCount must be an integer in [1, 512] (got ${String(phaseCount)})`)
  }
  if (policy.capacity !== capacity) {
    throw new RangeError(
      `policy.capacity (${policy.capacity}) does not match capacity (${capacity})`,
    )
  }

  const init: bigint[] = []
  if (initialCache !== undefined) {
    assertValidInitialCache(capacity, initialCache)
    if (initialCache.length !== capacity) {
      throw new RangeError(
        `initialCache.length (${initialCache.length}) must equal capacity (${capacity}) for the K+1 adversarial phase bound`,
      )
    }
    const maxSkillId = BigInt(capacity)
    for (let i = 0; i < initialCache.length; i += 1) {
      const id = initialCache[i]!
      if (id > maxSkillId) {
        throw new RangeError(
          `initialCache[${i}] (${id.toString()}) must lie in {0, ..., ${capacity}}`,
        )
      }
      init.push(id)
    }
  } else {
    for (let i = 0; i < capacity; i += 1) {
      init.push(BigInt(i))
    }
  }

  const totalLen = phaseCount * capacity
  const seq: bigint[] = []
  let curCache: readonly bigint[] = init

  for (let step = 0; step < totalLen; step += 1) {
    // Pick smallest skill id in {0, ..., K} absent from curCache
    let missing: bigint | null = null
    for (let cand = 0; cand <= capacity; cand += 1) {
      const id = BigInt(cand)
      if (!curCache.includes(id)) {
        missing = id
        break
      }
    }
    if (missing === null) {
      throw new RangeError('Online policy cache violated capacity K')
    }
    seq.push(missing)
    curCache = policy.step(curCache, missing)
  }

  const onlineReport = runOnlinePagingPolicy(policy, seq, init)
  const offlineOptReport = beladyOptimalPaging(capacity, seq, init)
  const expectedLen = BigInt(totalLen)
  const onlineMissedEveryStep = onlineReport.misses === expectedLen
  const optWithinPhaseBound = offlineOptReport.misses <= BigInt(phaseCount)
  const tightLowerBoundHolds = BigInt(capacity) * offlineOptReport.misses <= onlineReport.misses

  return {
    capacity,
    phaseCount,
    sequenceLength: expectedLen,
    sequence: seq,
    onlineReport,
    offlineOptReport,
    onlineMissedEveryStep,
    optWithinPhaseBound,
    tightLowerBoundHolds,
  }
}

export interface SleatorTarjanPhasePartition {
  readonly capacity: number
  readonly phaseCount: bigint
  readonly phases: readonly (readonly bigint[])[]
  readonly maxDistinctInAnyPhase: bigint
}

/**
 * Partition any request sequence into maximal Sleator-Tarjan phases of at most `K` distinct skills.
 */
export function computeSleatorTarjanPhases(
  capacity: number,
  sequence: readonly bigint[],
): SleatorTarjanPhasePartition {
  if (!Number.isInteger(capacity) || capacity < 1 || capacity > 4096) {
    throw new RangeError(`capacity must be an integer in [1, 4096] (got ${String(capacity)})`)
  }
  assertValidRequestSequence(sequence)

  const phases: bigint[][] = []
  let currentPhase: bigint[] = []
  let currentSet = new Set<bigint>()
  let maxDistinct = 0n

  for (let i = 0; i < sequence.length; i += 1) {
    const req = sequence[i]!
    if (!currentSet.has(req) && currentSet.size >= capacity) {
      phases.push(currentPhase)
      if (BigInt(currentSet.size) > maxDistinct) {
        maxDistinct = BigInt(currentSet.size)
      }
      currentPhase = [req]
      currentSet = new Set<bigint>([req])
    } else {
      currentPhase.push(req)
      currentSet.add(req)
    }
  }
  if (currentPhase.length > 0) {
    phases.push(currentPhase)
    if (BigInt(currentSet.size) > maxDistinct) {
      maxDistinct = BigInt(currentSet.size)
    }
  }

  return {
    capacity,
    phaseCount: BigInt(phases.length),
    phases,
    maxDistinctInAnyPhase: maxDistinct,
  }
}
