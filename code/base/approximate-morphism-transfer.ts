/**
 * Approximate / Partial Morphism Transfer with Bounded Repair Distance (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of Theorem 30
 * (`code/proof/Link/ApproximateMorphismTransfer.lean`, closing Open Problem 9):
 *
 * When a target world drifts away from a solved source world by inserting intermediate
 * verification gates, removing or renaming operators, adding dead-end branches, or inflating
 * step costs, exact bijective structural isomorphism (`discoverWorldIsomorphism`) fails closed
 * with `'not_isomorphic'`.
 *
 * Rather than discarding the source solution and paying full cold-start search cost, this
 * module transfers verified source plans along an approximate / incomplete state-and-action
 * correspondence (`PartialWorldMorphism`):
 *   - Intact mapped transitions execute directly at `0n` search expansions, checking symmetric
 *     per-step integer `costSlack`.
 *   - Drifted transitions invoke bounded local exact Dijkstra (`solveUniversalProblem`) from
 *     the current target state to `mapState(nextSourceState)` inside `(maxRepairRadius,
 *     maxRepairCost, maxRepairExpansions, maxRepairMemoryStates)`, enforcing action safety and
 *     intermediate state viability on every repair step.
 *   - Every transferred plan is re-executed end-to-end on the target environment before
 *     acceptance, failing closed on unbridgeable cuts, non-viable detours, exhausted repair
 *     radius, or exceeded cost/defect budgets.
 *   - `discoverPartialMorphismAndTransfer` automatically aligns preserved prefix and suffix
 *     structure across renamed drifted worlds without hints before invoking bounded repair.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'
import { type IsomorphismDiscoveryStatus, discoverWorldIsomorphism } from './autonomous-isomorphism'
import {
  type ConceptOperator,
  type ConceptSlots,
  type ConceptUniverseSpecification,
  createConceptUniverseEnvironment,
} from './concept-universe'
import {
  type UniversalDiscreteProblem,
  type UniversalSolveResult,
  type UniversalSolverBudget,
  solveUniversalProblem,
} from './universal-solver'

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertIntegerRange(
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

function compareLexicographic(left: string, right: string): number {
  if (left < right) return -1
  if (left > right) return 1
  return 0
}

function updateSlots(state: ConceptSlots, updates: ConceptSlots): ConceptSlots {
  return {
    ...state,
    ...updates,
  }
}

/* ============================================================================
 * 1. Public Interfaces
 * ========================================================================== */

/** Approximate / incomplete state and action correspondence from a source world into a drifted target world. */
export interface PartialWorldMorphism<S = ConceptSlots, A = string> {
  readonly mapState: (sourceState: S) => S | undefined
  readonly mapAction: (sourceAction: A) => A | undefined
  readonly costSlack: bigint
}

/** Exact integer bounds governing local repair transfer across drifted transitions. */
export interface RepairTransferBudget {
  readonly maxRepairRadius: bigint
  readonly maxRepairCost: bigint
  readonly maxRepairExpansions: bigint
  readonly maxRepairMemoryStates: bigint
  readonly maxTotalDefects?: bigint
}

export type RepairTransferStatus =
  | 'transferred'
  | 'source_plan_invalid'
  | 'initial_state_unmapped'
  | 'target_state_unmapped'
  | 'target_state_not_viable'
  | 'cost_slack_exceeded'
  | 'defect_budget_exceeded'
  | 'repair_radius_exceeded'
  | 'repair_cost_exceeded'
  | 'repair_failed'
  | 'final_goal_not_reached'

export interface RepairStepRecord<A = string> {
  readonly sourceStepIndex: bigint
  readonly sourceAction: A
  readonly mode: 'intact' | 'repaired'
  readonly targetActions: readonly A[]
  readonly sourceStepCost: bigint
  readonly targetSegmentCost: bigint
  readonly repairExpansions: bigint
  readonly repairPeakMemory: bigint
}

export interface RepairTransferReport<S = ConceptSlots, A = string> {
  readonly status: RepairTransferStatus
  readonly solved: boolean
  readonly transferredActions: readonly A[]
  readonly finalTargetState?: S
  readonly sourcePlanLength: bigint
  readonly sourcePlanCost: bigint
  readonly transferredPlanLength: bigint
  readonly transferredPlanCost: bigint
  readonly defectCount: bigint
  readonly intactStepCount: bigint
  readonly totalRepairExpansions: bigint
  readonly maxRepairPeakMemory: bigint
  readonly observedMaxRepairLength: bigint
  readonly observedMaxRepairCost: bigint
  readonly lengthBound: bigint
  readonly costBound: bigint
  readonly stepRecords: readonly RepairStepRecord<A>[]
}

export interface PartialAlignmentDiscoveryOptions {
  readonly maxDiscoveryStates?: bigint
  readonly costSlack?: bigint
  readonly exactIsoMaxBacktrackNodes?: bigint
}

export interface PartialAlignmentDiscoveryReport<S = ConceptSlots, A = string> {
  readonly exactIsomorphismStatus: IsomorphismDiscoveryStatus
  readonly discoveredAlignment: boolean
  readonly discoveryStatesEnumerated: bigint
  readonly alignedPrefixSteps: bigint
  readonly alignedSuffixSteps: bigint
  readonly mappedActionCount: bigint
  readonly discoveredActionMap: Readonly<Record<string, string>>
  readonly transferReport: RepairTransferReport<S, A>
}

/* ============================================================================
 * 2. Cold Blind Environment Solver (Baseline Comparison)
 * ========================================================================== */

/**
 * Solve a `DiscreteEnvironment` from scratch using the universal exact-integer Dijkstra solver
 * (`solveUniversalProblem`), enforcing safety and viability on every transition.
 */
export function solveEnvironmentColdBlind<S, A, O>(
  environment: DiscreteEnvironment<S, A, O>,
  initialState: S,
  budget: UniversalSolverBudget,
): UniversalSolveResult<S, A> {
  const problem: UniversalDiscreteProblem<S, A> = {
    initialState,
    encodeState: environment.encodeState,
    encodeAction: environment.encodeAction,
    actionsFor: (state) => {
      const safeActions: A[] = []
      for (let index = 0; index < environment.actions.length; index += 1) {
        const candidate = environment.actions[index]!
        if (environment.isActionSafe(state, candidate)) {
          safeActions.push(candidate)
        }
      }
      return safeActions
    },
    step: (state, action) => {
      if (!environment.isActionSafe(state, action)) {
        return undefined
      }
      const outcome = environment.step(state, action)
      if (outcome === undefined || !environment.isViable(outcome.nextState)) {
        return undefined
      }
      return outcome
    },
    isViable: environment.isViable,
    isGoal: environment.isGoal,
  }
  return solveUniversalProblem(problem, budget)
}

/* ============================================================================
 * 3. Bounded Local-Repair Transfer Engine (`transferPlanWithLocalRepair`)
 * ========================================================================== */

interface LocalRepairNode<S> {
  readonly state: S
  readonly depth: bigint
}

function validateTransferBudget(budget: RepairTransferBudget): void {
  assertNonNegativeBigInt(budget.maxRepairRadius, 'budget.maxRepairRadius')
  assertNonNegativeBigInt(budget.maxRepairCost, 'budget.maxRepairCost')
  assertPositiveBigInt(budget.maxRepairExpansions, 'budget.maxRepairExpansions')
  assertPositiveBigInt(budget.maxRepairMemoryStates, 'budget.maxRepairMemoryStates')
  if (budget.maxTotalDefects !== undefined) {
    assertNonNegativeBigInt(budget.maxTotalDefects, 'budget.maxTotalDefects')
  }
}

function validateTransferInputs<S, A>(
  morphism: PartialWorldMorphism<S, A>,
  budget: RepairTransferBudget,
): void {
  assertNonNegativeBigInt(morphism.costSlack, 'morphism.costSlack')
  validateTransferBudget(budget)
}

function buildFailureReport<S, A>(
  status: RepairTransferStatus,
  sourcePlanLength: bigint,
  sourcePlanCost: bigint,
  costSlack: bigint,
  budget: RepairTransferBudget,
  transferredActions: readonly A[],
  transferredPlanCost: bigint,
  defectCount: bigint,
  intactStepCount: bigint,
  totalRepairExpansions: bigint,
  maxRepairPeakMemory: bigint,
  observedMaxRepairLength: bigint,
  observedMaxRepairCost: bigint,
  stepRecords: readonly RepairStepRecord<A>[],
  finalTargetState?: S,
): RepairTransferReport<S, A> {
  const intactUpper = sourcePlanLength >= defectCount ? sourcePlanLength - defectCount : 0n
  const lengthBound = intactUpper + defectCount * budget.maxRepairRadius
  const costBound = sourcePlanCost + sourcePlanLength * costSlack + defectCount * budget.maxRepairCost
  return {
    status,
    solved: false,
    transferredActions,
    finalTargetState,
    sourcePlanLength,
    sourcePlanCost,
    transferredPlanLength: BigInt(transferredActions.length),
    transferredPlanCost,
    defectCount,
    intactStepCount,
    totalRepairExpansions,
    maxRepairPeakMemory,
    observedMaxRepairLength,
    observedMaxRepairCost,
    lengthBound,
    costBound,
    stepRecords,
  }
}

/**
 * Execute a verified source plan along a `PartialWorldMorphism` into a potentially drifted target
 * world:
 * - Intact mapped transitions execute at `0n` search expansions, checking symmetric `costSlack`.
 * - Drifted transitions run bounded local exact Dijkstra (`solveUniversalProblem`) from the
 *   current target state to `mapState(nextSourceState)` within `budget`.
 * - Every accepted patch and the final assembled plan are verified end-to-end against
 *   `targetEnvironment` viability, action safety, exact cost, and goal attainment.
 */
export function transferPlanWithLocalRepair<S, A, O>(
  sourceEnvironment: DiscreteEnvironment<S, A, O>,
  sourceInitialState: S,
  sourcePlan: readonly A[],
  targetEnvironment: DiscreteEnvironment<S, A, O>,
  targetInitialState: S,
  morphism: PartialWorldMorphism<S, A>,
  budget: RepairTransferBudget,
): RepairTransferReport<S, A> {
  validateTransferInputs(morphism, budget)

  const sourcePlanLength = BigInt(sourcePlan.length)

  // Precompute admissible action key sets for source and target environments
  const sourceActionKeys = new Set<string>()
  for (let index = 0; index < sourceEnvironment.actions.length; index += 1) {
    sourceActionKeys.add(sourceEnvironment.encodeAction(sourceEnvironment.actions[index]!))
  }
  const targetActionKeys = new Set<string>()
  for (let index = 0; index < targetEnvironment.actions.length; index += 1) {
    targetActionKeys.add(targetEnvironment.encodeAction(targetEnvironment.actions[index]!))
  }

  // Step 1: Verify source plan admissibility, safety, viability, and goal attainment
  const sourceStates: S[] = [sourceInitialState]
  const sourceStepCosts: bigint[] = []
  let sourcePlanCost = 0n

  if (!sourceEnvironment.isViable(sourceInitialState)) {
    return buildFailureReport(
      'source_plan_invalid',
      sourcePlanLength,
      0n,
      morphism.costSlack,
      budget,
      [],
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      [],
    )
  }

  let currentSourceState = sourceInitialState
  for (let stepIndex = 0; stepIndex < sourcePlan.length; stepIndex += 1) {
    const action = sourcePlan[stepIndex]!
    if (
      !sourceActionKeys.has(sourceEnvironment.encodeAction(action)) ||
      !sourceEnvironment.isActionSafe(currentSourceState, action)
    ) {
      return buildFailureReport(
        'source_plan_invalid',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        [],
        0n,
        0n,
        0n,
        0n,
        0n,
        0n,
        0n,
        [],
      )
    }
    const outcome = sourceEnvironment.step(currentSourceState, action)
    if (outcome === undefined || outcome.cost < 0n || !sourceEnvironment.isViable(outcome.nextState)) {
      return buildFailureReport(
        'source_plan_invalid',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        [],
        0n,
        0n,
        0n,
        0n,
        0n,
        0n,
        0n,
        [],
      )
    }
    sourceStepCosts.push(outcome.cost)
    sourcePlanCost += outcome.cost
    currentSourceState = outcome.nextState
    sourceStates.push(currentSourceState)
  }

  if (!sourceEnvironment.isGoal(currentSourceState)) {
    return buildFailureReport(
      'source_plan_invalid',
      sourcePlanLength,
      sourcePlanCost,
      morphism.costSlack,
      budget,
      [],
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      [],
    )
  }

  // Step 2: Anchor initial state correspondence and check viability
  if (!targetEnvironment.isViable(targetInitialState)) {
    return buildFailureReport(
      'target_state_not_viable',
      sourcePlanLength,
      sourcePlanCost,
      morphism.costSlack,
      budget,
      [],
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      [],
      targetInitialState,
    )
  }

  const mappedInitial = morphism.mapState(sourceInitialState)
  if (
    mappedInitial === undefined ||
    targetEnvironment.encodeState(mappedInitial) !== targetEnvironment.encodeState(targetInitialState)
  ) {
    return buildFailureReport(
      'initial_state_unmapped',
      sourcePlanLength,
      sourcePlanCost,
      morphism.costSlack,
      budget,
      [],
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      0n,
      [],
      targetInitialState,
    )
  }

  // Step 3: Walk source plan, reusing intact actions and repairing drifted edges locally
  const transferredActions: A[] = []
  const stepRecords: RepairStepRecord<A>[] = []
  let currentTargetState = targetInitialState
  let transferredPlanCost = 0n
  let defectCount = 0n
  let intactStepCount = 0n
  let totalRepairExpansions = 0n
  let maxRepairPeakMemory = 0n
  let observedMaxRepairLength = 0n
  let observedMaxRepairCost = 0n

  for (let stepIndex = 0; stepIndex < sourcePlan.length; stepIndex += 1) {
    const sourceAction = sourcePlan[stepIndex]!
    const nextSourceState = sourceStates[stepIndex + 1]!
    const sourceStepCost = sourceStepCosts[stepIndex]!

    const mappedNextTarget = morphism.mapState(nextSourceState)
    if (mappedNextTarget === undefined) {
      return buildFailureReport(
        'target_state_unmapped',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    if (!targetEnvironment.isViable(mappedNextTarget)) {
      return buildFailureReport(
        'target_state_not_viable',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    const desiredTargetKey = targetEnvironment.encodeState(mappedNextTarget)

    // Fast path: direct mapped action transport at 0n search expansions (only for admissible target actions)
    const mappedAction = morphism.mapAction(sourceAction)
    if (
      mappedAction !== undefined &&
      targetActionKeys.has(targetEnvironment.encodeAction(mappedAction)) &&
      targetEnvironment.isActionSafe(currentTargetState, mappedAction)
    ) {
      const directOutcome = targetEnvironment.step(currentTargetState, mappedAction)
      if (
        directOutcome !== undefined &&
        directOutcome.cost >= 0n &&
        targetEnvironment.isViable(directOutcome.nextState) &&
        targetEnvironment.encodeState(directOutcome.nextState) === desiredTargetKey
      ) {
        const withinSlack =
          directOutcome.cost <= sourceStepCost + morphism.costSlack &&
          sourceStepCost <= directOutcome.cost + morphism.costSlack
        if (!withinSlack) {
          return buildFailureReport(
            'cost_slack_exceeded',
            sourcePlanLength,
            sourcePlanCost,
            morphism.costSlack,
            budget,
            transferredActions,
            transferredPlanCost,
            defectCount,
            intactStepCount,
            totalRepairExpansions,
            maxRepairPeakMemory,
            observedMaxRepairLength,
            observedMaxRepairCost,
            stepRecords,
            currentTargetState,
          )
        }
        transferredActions.push(mappedAction)
        transferredPlanCost += directOutcome.cost
        intactStepCount += 1n
        currentTargetState = directOutcome.nextState
        stepRecords.push({
          sourceStepIndex: BigInt(stepIndex),
          sourceAction,
          mode: 'intact',
          targetActions: [mappedAction],
          sourceStepCost,
          targetSegmentCost: directOutcome.cost,
          repairExpansions: 0n,
          repairPeakMemory: 0n,
        })
        continue
      }
    }

    // Fallback path: bounded local exact Dijkstra repair inside budget
    defectCount += 1n
    if (budget.maxTotalDefects !== undefined && defectCount > budget.maxTotalDefects) {
      return buildFailureReport(
        'defect_budget_exceeded',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    let hitRadiusFrontier = false
    const repairProblem: UniversalDiscreteProblem<LocalRepairNode<S>, A> = {
      initialState: { state: currentTargetState, depth: 0n },
      encodeState: (node) => `${targetEnvironment.encodeState(node.state)}#${node.depth.toString()}`,
      encodeAction: targetEnvironment.encodeAction,
      actionsFor: (node) => {
        if (node.depth >= budget.maxRepairRadius) {
          for (let index = 0; index < targetEnvironment.actions.length; index += 1) {
            const candidate = targetEnvironment.actions[index]!
            if (!targetEnvironment.isActionSafe(node.state, candidate)) {
              continue
            }
            const probe = targetEnvironment.step(node.state, candidate)
            if (
              probe !== undefined &&
              targetEnvironment.isViable(probe.nextState) &&
              targetEnvironment.encodeState(probe.nextState) !== targetEnvironment.encodeState(node.state)
            ) {
              hitRadiusFrontier = true
              break
            }
          }
          return []
        }
        const admissible: A[] = []
        for (let index = 0; index < targetEnvironment.actions.length; index += 1) {
          const candidate = targetEnvironment.actions[index]!
          if (targetEnvironment.isActionSafe(node.state, candidate)) {
            admissible.push(candidate)
          }
        }
        return admissible
      },
      step: (node, action) => {
        if (node.depth >= budget.maxRepairRadius) {
          return undefined
        }
        if (!targetEnvironment.isActionSafe(node.state, action)) {
          return undefined
        }
        const outcome = targetEnvironment.step(node.state, action)
        if (outcome === undefined || outcome.cost < 0n || !targetEnvironment.isViable(outcome.nextState)) {
          return undefined
        }
        if (targetEnvironment.encodeState(outcome.nextState) === targetEnvironment.encodeState(node.state)) {
          return undefined
        }
        return {
          nextState: { state: outcome.nextState, depth: node.depth + 1n },
          cost: outcome.cost,
        }
      },
      isViable: (node) => targetEnvironment.isViable(node.state),
      isGoal: (node) => targetEnvironment.encodeState(node.state) === desiredTargetKey,
    }

    const repairResult = solveUniversalProblem(repairProblem, {
      maxExpansions: budget.maxRepairExpansions,
      maxMemoryStates: budget.maxRepairMemoryStates,
    })

    totalRepairExpansions += repairResult.expansions
    if (repairResult.peakMemoryStates > maxRepairPeakMemory) {
      maxRepairPeakMemory = repairResult.peakMemoryStates
    }

    if (!repairResult.solved) {
      const failureStatus: RepairTransferStatus =
        repairResult.status === 'unsolvable' && hitRadiusFrontier
          ? 'repair_radius_exceeded'
          : 'repair_failed'
      return buildFailureReport(
        failureStatus,
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    const patchLength = BigInt(repairResult.actions.length)
    if (patchLength > budget.maxRepairRadius) {
      return buildFailureReport(
        'repair_radius_exceeded',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    // Re-verify patch directly on targetEnvironment (enforcing action admissibility, safety, and viability)
    let replayState = currentTargetState
    let verifiedPatchCost = 0n
    for (let patchIndex = 0; patchIndex < repairResult.actions.length; patchIndex += 1) {
      const patchAction = repairResult.actions[patchIndex]!
      if (
        !targetActionKeys.has(targetEnvironment.encodeAction(patchAction)) ||
        !targetEnvironment.isActionSafe(replayState, patchAction)
      ) {
        return buildFailureReport(
          'repair_failed',
          sourcePlanLength,
          sourcePlanCost,
          morphism.costSlack,
          budget,
          transferredActions,
          transferredPlanCost,
          defectCount,
          intactStepCount,
          totalRepairExpansions,
          maxRepairPeakMemory,
          observedMaxRepairLength,
          observedMaxRepairCost,
          stepRecords,
          currentTargetState,
        )
      }
      const patchOutcome = targetEnvironment.step(replayState, patchAction)
      if (
        patchOutcome === undefined ||
        patchOutcome.cost < 0n ||
        !targetEnvironment.isViable(patchOutcome.nextState)
      ) {
        return buildFailureReport(
          'repair_failed',
          sourcePlanLength,
          sourcePlanCost,
          morphism.costSlack,
          budget,
          transferredActions,
          transferredPlanCost,
          defectCount,
          intactStepCount,
          totalRepairExpansions,
          maxRepairPeakMemory,
          observedMaxRepairLength,
          observedMaxRepairCost,
          stepRecords,
          currentTargetState,
        )
      }
      verifiedPatchCost += patchOutcome.cost
      replayState = patchOutcome.nextState
    }

    if (targetEnvironment.encodeState(replayState) !== desiredTargetKey) {
      return buildFailureReport(
        'repair_failed',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    if (verifiedPatchCost > budget.maxRepairCost) {
      return buildFailureReport(
        'repair_cost_exceeded',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        currentTargetState,
      )
    }

    for (let patchIndex = 0; patchIndex < repairResult.actions.length; patchIndex += 1) {
      transferredActions.push(repairResult.actions[patchIndex]!)
    }
    transferredPlanCost += verifiedPatchCost
    if (patchLength > observedMaxRepairLength) {
      observedMaxRepairLength = patchLength
    }
    if (verifiedPatchCost > observedMaxRepairCost) {
      observedMaxRepairCost = verifiedPatchCost
    }
    currentTargetState = replayState
    stepRecords.push({
      sourceStepIndex: BigInt(stepIndex),
      sourceAction,
      mode: 'repaired',
      targetActions: repairResult.actions,
      sourceStepCost,
      targetSegmentCost: verifiedPatchCost,
      repairExpansions: repairResult.expansions,
      repairPeakMemory: repairResult.peakMemoryStates,
    })
  }

  // Step 4: Final end-to-end verification from targetInitialState
  let verifiedState = targetInitialState
  let verifiedTotalCost = 0n
  for (let index = 0; index < transferredActions.length; index += 1) {
    const action = transferredActions[index]!
    if (
      !targetActionKeys.has(targetEnvironment.encodeAction(action)) ||
      !targetEnvironment.isActionSafe(verifiedState, action)
    ) {
      return buildFailureReport(
        'repair_failed',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        verifiedState,
      )
    }
    const outcome = targetEnvironment.step(verifiedState, action)
    if (
      outcome === undefined ||
      outcome.cost < 0n ||
      !targetEnvironment.isViable(outcome.nextState)
    ) {
      return buildFailureReport(
        'repair_failed',
        sourcePlanLength,
        sourcePlanCost,
        morphism.costSlack,
        budget,
        transferredActions,
        transferredPlanCost,
        defectCount,
        intactStepCount,
        totalRepairExpansions,
        maxRepairPeakMemory,
        observedMaxRepairLength,
        observedMaxRepairCost,
        stepRecords,
        verifiedState,
      )
    }
    verifiedTotalCost += outcome.cost
    verifiedState = outcome.nextState
  }

  if (verifiedTotalCost !== transferredPlanCost) {
    return buildFailureReport(
      'repair_failed',
      sourcePlanLength,
      sourcePlanCost,
      morphism.costSlack,
      budget,
      transferredActions,
      verifiedTotalCost,
      defectCount,
      intactStepCount,
      totalRepairExpansions,
      maxRepairPeakMemory,
      observedMaxRepairLength,
      observedMaxRepairCost,
      stepRecords,
      verifiedState,
    )
  }

  if (!targetEnvironment.isGoal(verifiedState)) {
    return buildFailureReport(
      'final_goal_not_reached',
      sourcePlanLength,
      sourcePlanCost,
      morphism.costSlack,
      budget,
      transferredActions,
      verifiedTotalCost,
      defectCount,
      intactStepCount,
      totalRepairExpansions,
      maxRepairPeakMemory,
      observedMaxRepairLength,
      observedMaxRepairCost,
      stepRecords,
      verifiedState,
    )
  }

  const lengthBound = (sourcePlanLength - defectCount) + defectCount * budget.maxRepairRadius
  const costBound =
    sourcePlanCost + sourcePlanLength * morphism.costSlack + defectCount * budget.maxRepairCost

  return {
    status: 'transferred',
    solved: true,
    transferredActions,
    finalTargetState: verifiedState,
    sourcePlanLength,
    sourcePlanCost,
    transferredPlanLength: BigInt(transferredActions.length),
    transferredPlanCost: verifiedTotalCost,
    defectCount,
    intactStepCount,
    totalRepairExpansions,
    maxRepairPeakMemory,
    observedMaxRepairLength,
    observedMaxRepairCost,
    lengthBound,
    costBound,
    stepRecords,
  }
}

/* ============================================================================
 * 4. Automatic Partial Alignment Discoverer (`discoverPartialMorphismAndTransfer`)
 * ========================================================================== */

interface TargetEdge<A> {
  readonly action: A
  readonly actionKey: string
  readonly nextIndex: number
  readonly cost: bigint
}

interface TargetGraphSnapshot<S, A> {
  readonly states: readonly S[]
  readonly stateKeys: readonly string[]
  readonly distances: readonly bigint[]
  readonly isGoal: readonly boolean[]
  readonly outgoing: ReadonlyArray<readonly TargetEdge<A>[]>
  readonly incoming: ReadonlyArray<ReadonlyArray<{ readonly fromIndex: number; readonly action: A; readonly actionKey: string; readonly cost: bigint }>>
  readonly canReachGoal: readonly boolean[]
  readonly distanceToGoal: readonly (bigint | undefined)[]
}

function enumerateViableTargetGraph<S, A, O>(
  environment: DiscreteEnvironment<S, A, O>,
  initialState: S,
  maxStates: bigint,
): TargetGraphSnapshot<S, A> {
  const states: S[] = [initialState]
  const stateKeys: string[] = [environment.encodeState(initialState)]
  const stateKeyToIndex = new Map<string, number>([[stateKeys[0]!, 0]])
  const distances: bigint[] = [0n]
  const isGoal: boolean[] = [environment.isGoal(initialState)]
  const outgoing: TargetEdge<A>[][] = []
  const incoming: Array<Array<{ readonly fromIndex: number; readonly action: A; readonly actionKey: string; readonly cost: bigint }>> = [[]]

  if (!environment.isViable(initialState)) {
    return {
      states,
      stateKeys,
      distances,
      isGoal,
      outgoing: [[]],
      incoming,
      canReachGoal: [false],
      distanceToGoal: [undefined],
    }
  }

  for (let stateIndex = 0; stateIndex < states.length; stateIndex += 1) {
    const currentState = states[stateIndex]!
    const currentDistance = distances[stateIndex]!
    const edges: TargetEdge<A>[] = []

    for (let actionIndex = 0; actionIndex < environment.actions.length; actionIndex += 1) {
      const action = environment.actions[actionIndex]!
      if (!environment.isActionSafe(currentState, action)) {
        continue
      }
      const outcome = environment.step(currentState, action)
      if (outcome === undefined || outcome.cost < 0n || !environment.isViable(outcome.nextState)) {
        continue
      }
      const nextKey = environment.encodeState(outcome.nextState)
      let nextIndex = stateKeyToIndex.get(nextKey)
      if (nextIndex === undefined) {
        if (BigInt(states.length) >= maxStates) {
          continue
        }
        nextIndex = states.length
        states.push(outcome.nextState)
        stateKeys.push(nextKey)
        stateKeyToIndex.set(nextKey, nextIndex)
        distances.push(currentDistance + 1n)
        isGoal.push(environment.isGoal(outcome.nextState))
        incoming.push([])
      }
      const actionKey = environment.encodeAction(action)
      edges.push({ action, actionKey, nextIndex, cost: outcome.cost })
      incoming[nextIndex]!.push({ fromIndex: stateIndex, action, actionKey, cost: outcome.cost })
    }

    edges.sort((left, right) => compareLexicographic(left.actionKey, right.actionKey))
    outgoing.push(edges)
  }

  // Deterministic backward BFS from all viable goal states to mark goal-reaching backbone states
  const canReachGoal: boolean[] = new Array<boolean>(states.length).fill(false)
  const distanceToGoal: Array<bigint | undefined> = new Array<bigint | undefined>(states.length).fill(undefined)
  const backwardQueue: number[] = []

  for (let stateIndex = 0; stateIndex < states.length; stateIndex += 1) {
    if (isGoal[stateIndex]!) {
      canReachGoal[stateIndex] = true
      distanceToGoal[stateIndex] = 0n
      backwardQueue.push(stateIndex)
    }
  }

  for (let head = 0; head < backwardQueue.length; head += 1) {
    const nodeIndex = backwardQueue[head]!
    const currentGoalDist = distanceToGoal[nodeIndex]!
    const incomingEdges = incoming[nodeIndex]!
    for (let edgeIndex = 0; edgeIndex < incomingEdges.length; edgeIndex += 1) {
      const prevIndex = incomingEdges[edgeIndex]!.fromIndex
      if (!canReachGoal[prevIndex]!) {
        canReachGoal[prevIndex] = true
        distanceToGoal[prevIndex] = currentGoalDist + 1n
        backwardQueue.push(prevIndex)
      }
    }
  }

  return {
    states,
    stateKeys,
    distances,
    isGoal,
    outgoing,
    incoming,
    canReachGoal,
    distanceToGoal,
  }
}

/**
 * Automatically discover a partial prefix/suffix structural alignment across renamed drifted
 * worlds (where exact `discoverWorldIsomorphism` fails with `'not_isomorphic'`), then invoke
 * `transferPlanWithLocalRepair` to verify and patch any drifted transitions.
 */
export function discoverPartialMorphismAndTransfer<S, A, O>(
  sourceEnvironment: DiscreteEnvironment<S, A, O>,
  sourceInitialState: S,
  sourcePlan: readonly A[],
  targetEnvironment: DiscreteEnvironment<S, A, O>,
  targetInitialState: S,
  budget: RepairTransferBudget,
  options?: PartialAlignmentDiscoveryOptions,
): PartialAlignmentDiscoveryReport<S, A> {
  validateTransferBudget(budget)
  const maxDiscoveryStates = options?.maxDiscoveryStates ?? 2048n
  const costSlack = options?.costSlack ?? 0n
  const exactIsoMaxBacktrackNodes = options?.exactIsoMaxBacktrackNodes ?? 128n
  assertPositiveBigInt(maxDiscoveryStates, 'options.maxDiscoveryStates')
  assertNonNegativeBigInt(costSlack, 'options.costSlack')
  assertPositiveBigInt(exactIsoMaxBacktrackNodes, 'options.exactIsoMaxBacktrackNodes')

  // First check exact isomorphism status cleanly
  const exactIso = discoverWorldIsomorphism(
    sourceEnvironment,
    sourceInitialState,
    targetEnvironment,
    targetInitialState,
    exactIsoMaxBacktrackNodes,
    maxDiscoveryStates,
  )

  if (exactIso.status === 'found' && exactIso.isomorphism !== undefined) {
    const exactMorphism: PartialWorldMorphism<S, A> = {
      mapState: (state) => {
        try {
          return exactIso.isomorphism!.mapState(state)
        } catch {
          return undefined
        }
      },
      mapAction: (action) => {
        try {
          return exactIso.isomorphism!.mapAction(action)
        } catch {
          return undefined
        }
      },
      costSlack,
    }
    const report = transferPlanWithLocalRepair(
      sourceEnvironment,
      sourceInitialState,
      sourcePlan,
      targetEnvironment,
      targetInitialState,
      exactMorphism,
      budget,
    )
    const actionMap: Record<string, string> = {}
    if (exactIso.actionBijection !== undefined) {
      const entries = Object.entries(exactIso.actionBijection)
      for (let index = 0; index < entries.length; index += 1) {
        const [sourceKey, targetKey] = entries[index]!
        actionMap[sourceKey] = targetKey
      }
    }
    return {
      exactIsomorphismStatus: exactIso.status,
      discoveredAlignment: report.solved,
      discoveryStatesEnumerated: exactIso.checkedStates,
      alignedPrefixSteps: report.intactStepCount,
      alignedSuffixSteps: 0n,
      mappedActionCount: BigInt(Object.keys(actionMap).length),
      discoveredActionMap: actionMap,
      transferReport: report,
    }
  }

  // Trace source plan states and costs (enforcing action admissibility, safety, and viability)
  const sourceActionKeys = new Set<string>()
  for (let index = 0; index < sourceEnvironment.actions.length; index += 1) {
    sourceActionKeys.add(sourceEnvironment.encodeAction(sourceEnvironment.actions[index]!))
  }
  const sourceStates: S[] = [sourceInitialState]
  const sourceStateKeys: string[] = [sourceEnvironment.encodeState(sourceInitialState)]
  const sourceStepCosts: bigint[] = []
  let traceValid = sourceEnvironment.isViable(sourceInitialState)
  let traceState = sourceInitialState

  for (let index = 0; traceValid && index < sourcePlan.length; index += 1) {
    const action = sourcePlan[index]!
    if (
      !sourceActionKeys.has(sourceEnvironment.encodeAction(action)) ||
      !sourceEnvironment.isActionSafe(traceState, action)
    ) {
      traceValid = false
      break
    }
    const outcome = sourceEnvironment.step(traceState, action)
    if (outcome === undefined || outcome.cost < 0n || !sourceEnvironment.isViable(outcome.nextState)) {
      traceValid = false
      break
    }
    sourceStepCosts.push(outcome.cost)
    traceState = outcome.nextState
    sourceStates.push(traceState)
    sourceStateKeys.push(sourceEnvironment.encodeState(traceState))
  }
  if (traceValid && !sourceEnvironment.isGoal(traceState)) {
    traceValid = false
  }

  const targetGraph = enumerateViableTargetGraph(
    targetEnvironment,
    targetInitialState,
    maxDiscoveryStates,
  )

  if (!traceValid) {
    const invalidMorphism: PartialWorldMorphism<S, A> = {
      mapState: () => undefined,
      mapAction: () => undefined,
      costSlack,
    }
    const report = transferPlanWithLocalRepair(
      sourceEnvironment,
      sourceInitialState,
      sourcePlan,
      targetEnvironment,
      targetInitialState,
      invalidMorphism,
      budget,
    )
    return {
      exactIsomorphismStatus: exactIso.status,
      discoveredAlignment: false,
      discoveryStatesEnumerated: BigInt(targetGraph.states.length),
      alignedPrefixSteps: 0n,
      alignedSuffixSteps: 0n,
      mappedActionCount: 0n,
      discoveredActionMap: {},
      transferReport: report,
    }
  }

  // Pick canonical nearest viable target goal state
  let chosenGoalIndex = -1
  let bestGoalDistance = -1n
  for (let stateIndex = 0; stateIndex < targetGraph.states.length; stateIndex += 1) {
    if (!targetGraph.isGoal[stateIndex]!) {
      continue
    }
    const distance = targetGraph.distances[stateIndex]!
    if (
      chosenGoalIndex === -1 ||
      distance < bestGoalDistance ||
      (distance === bestGoalDistance &&
        compareLexicographic(targetGraph.stateKeys[stateIndex]!, targetGraph.stateKeys[chosenGoalIndex]!) < 0)
    ) {
      chosenGoalIndex = stateIndex
      bestGoalDistance = distance
    }
  }

  // Map source states (by encoded key) and actions (by encoded key)
  const stateMapping = new Map<string, S>()
  const stateIndexMapping = new Map<number, number>()
  const actionMapping = new Map<string, A>()
  const discoveredActionMap: Record<string, string> = {}

  stateMapping.set(sourceStateKeys[0]!, targetGraph.states[0]!)
  stateIndexMapping.set(0, 0)

  if (chosenGoalIndex !== -1) {
    const finalSourceIndex = sourceStates.length - 1
    stateMapping.set(sourceStateKeys[finalSourceIndex]!, targetGraph.states[chosenGoalIndex]!)
    stateIndexMapping.set(finalSourceIndex, chosenGoalIndex)
  }

  // 1) Forward prefix alignment from initial state along goal-reaching backbone
  let alignedPrefixSteps = 0n
  let currentTargetIndex = 0
  const usedTargetIndices = new Set<number>([0])
  if (chosenGoalIndex !== -1) {
    usedTargetIndices.add(chosenGoalIndex)
  }

  for (let stepIndex = 0; stepIndex < sourcePlan.length; stepIndex += 1) {
    const sourceAction = sourcePlan[stepIndex]!
    const sourceActionKey = sourceEnvironment.encodeAction(sourceAction)
    const sourceCost = sourceStepCosts[stepIndex]!
    const nextSourceIndex = stepIndex + 1
    const isFinalSourceStep = nextSourceIndex === sourceStates.length - 1

    const existingTargetAction = actionMapping.get(sourceActionKey)
    const outgoing = targetGraph.outgoing[currentTargetIndex]!

    const candidates = outgoing.filter((edge) => {
      if (edge.nextIndex === currentTargetIndex) {
        return false
      }
      if (!targetGraph.canReachGoal[edge.nextIndex]!) {
        return false
      }
      if (edge.cost > sourceCost + costSlack || sourceCost > edge.cost + costSlack) {
        return false
      }
      if (
        existingTargetAction !== undefined &&
        edge.actionKey !== targetEnvironment.encodeAction(existingTargetAction)
      ) {
        return false
      }
      if (isFinalSourceStep) {
        return edge.nextIndex === chosenGoalIndex
      }
      if (usedTargetIndices.has(edge.nextIndex)) {
        return false
      }
      return targetGraph.distances[edge.nextIndex]! === targetGraph.distances[currentTargetIndex]! + 1n
    })

    // Deterministic unique or lowest-goal-distance progress selection
    if (candidates.length === 0) {
      break
    }

    candidates.sort((left, right) => {
      const leftDist = targetGraph.distanceToGoal[left.nextIndex] ?? 999999n
      const rightDist = targetGraph.distanceToGoal[right.nextIndex] ?? 999999n
      if (leftDist < rightDist) return -1
      if (leftDist > rightDist) return 1
      return compareLexicographic(left.actionKey, right.actionKey)
    })

    const chosen = candidates[0]!
    if (!isFinalSourceStep && chosen.nextIndex === chosenGoalIndex) {
      break
    }
    if (isFinalSourceStep && chosen.nextIndex !== chosenGoalIndex) {
      break
    }

    stateMapping.set(sourceStateKeys[nextSourceIndex]!, targetGraph.states[chosen.nextIndex]!)
    stateIndexMapping.set(nextSourceIndex, chosen.nextIndex)
    actionMapping.set(sourceActionKey, chosen.action)
    discoveredActionMap[sourceActionKey] = chosen.actionKey
    usedTargetIndices.add(chosen.nextIndex)
    currentTargetIndex = chosen.nextIndex
    alignedPrefixSteps += 1n
  }

  // 2) Backward suffix alignment from `chosenGoalIndex` for any unmapped trailing source states
  let alignedSuffixSteps = 0n
  if (chosenGoalIndex !== -1 && Number(alignedPrefixSteps) < sourcePlan.length) {
    let suffixTargetIndex = chosenGoalIndex
    for (let stepIndex = sourcePlan.length - 1; stepIndex > Number(alignedPrefixSteps); stepIndex -= 1) {
      const prevSourceIndex = stepIndex
      if (stateIndexMapping.has(prevSourceIndex)) {
        break
      }
      const sourceAction = sourcePlan[stepIndex]!
      const sourceActionKey = sourceEnvironment.encodeAction(sourceAction)
      const sourceCost = sourceStepCosts[stepIndex]!
      const existingTargetAction = actionMapping.get(sourceActionKey)

      const incomingCandidates = targetGraph.incoming[suffixTargetIndex]!.filter((edge) => {
        if (edge.fromIndex === suffixTargetIndex) {
          return false
        }
        if (usedTargetIndices.has(edge.fromIndex)) {
          return false
        }
        if (edge.cost > sourceCost + costSlack || sourceCost > edge.cost + costSlack) {
          return false
        }
        if (
          existingTargetAction !== undefined &&
          edge.actionKey !== targetEnvironment.encodeAction(existingTargetAction)
        ) {
          return false
        }
        return targetGraph.distances[edge.fromIndex]! + 1n === targetGraph.distances[suffixTargetIndex]!
      })

      if (incomingCandidates.length === 0) {
        break
      }
      incomingCandidates.sort((left, right) => compareLexicographic(left.actionKey, right.actionKey))
      const chosenIncoming = incomingCandidates[0]!

      stateMapping.set(sourceStateKeys[prevSourceIndex]!, targetGraph.states[chosenIncoming.fromIndex]!)
      stateIndexMapping.set(prevSourceIndex, chosenIncoming.fromIndex)
      if (!actionMapping.has(sourceActionKey)) {
        actionMapping.set(sourceActionKey, chosenIncoming.action)
        discoveredActionMap[sourceActionKey] = chosenIncoming.actionKey
      }
      usedTargetIndices.add(chosenIncoming.fromIndex)
      suffixTargetIndex = chosenIncoming.fromIndex
      alignedSuffixSteps += 1n
    }
  }

  // 3) Build the discovered PartialWorldMorphism and hand it to the fail-closed repair engine
  const discoveredMorphism: PartialWorldMorphism<S, A> = {
    mapState: (sourceState) => stateMapping.get(sourceEnvironment.encodeState(sourceState)),
    mapAction: (sourceAction) => actionMapping.get(sourceEnvironment.encodeAction(sourceAction)),
    costSlack,
  }

  const transferReport = transferPlanWithLocalRepair(
    sourceEnvironment,
    sourceInitialState,
    sourcePlan,
    targetEnvironment,
    targetInitialState,
    discoveredMorphism,
    budget,
  )

  return {
    exactIsomorphismStatus: exactIso.status,
    discoveredAlignment: transferReport.solved,
    discoveryStatesEnumerated: BigInt(targetGraph.states.length),
    alignedPrefixSteps,
    alignedSuffixSteps,
    mappedActionCount: BigInt(Object.keys(discoveredActionMap).length),
    discoveredActionMap,
    transferReport,
  }
}

/* ============================================================================
 * 5. Concrete Drifted Worlds & Negative Controls
 * ========================================================================== */

export interface DriftedDetourRelayWorldOptions {
  readonly detourAtStage?: bigint
  readonly costDrift?: bigint
  readonly detourStepCost?: bigint
  readonly renamedVocabulary?: boolean
  readonly includeDeadEndBranch?: boolean
}

export interface DriftedDetourRelayWorld {
  readonly depth: bigint
  readonly detourAtStage: bigint
  readonly costDrift: bigint
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly goalState: ConceptSlots
  readonly partialMorphism: PartialWorldMorphism<ConceptSlots, string>
  readonly expectedTransferredActions: readonly string[]
  readonly expectedTransferredCost: bigint
}

/**
 * Procedurally generate a non-isomorphic drifted relay world matching `createParametricCraftingChainWorld(depth, ...)`
 * EXCEPT:
 * - An extra intermediate verification gate (`verification_gate`) splits stage `detourAtStage`
 *   (default `depth - 1n`) into a 2-step detour (`stage -> verify_gate -> complete_stage`), strictly
 *   increasing state cardinality so exact isomorphism (`discoverWorldIsomorphism`) MUST fail.
 * - Optional dead-end error branch (`fault_latch = '1'`) and optional renamed vocabulary with
 *   scrambled operator ordering.
 * - Optional additive `costDrift >= 0n` inflating intact step costs from `1n` to `1n + costDrift`.
 */
export function createDriftedDetourRelayWorld(
  depth: bigint,
  options?: DriftedDetourRelayWorldOptions,
): DriftedDetourRelayWorld {
  assertIntegerRange(depth, 2n, 8n, 'depth')
  const depthNumber = Number(depth)
  const detourAtStage = options?.detourAtStage ?? (depth - 1n)
  assertIntegerRange(detourAtStage, 0n, depth - 1n, 'options.detourAtStage')
  const detourStageNumber = Number(detourAtStage)

  const costDrift = options?.costDrift ?? 0n
  assertNonNegativeBigInt(costDrift, 'options.costDrift')
  const detourStepCost = options?.detourStepCost ?? 1n
  assertPositiveBigInt(detourStepCost, 'options.detourStepCost')
  const renamedVocabulary = options?.renamedVocabulary ?? true
  const includeDeadEndBranch = options?.includeDeadEndBranch ?? true

  const slotPrefix = renamedVocabulary ? 'relay' : 'stage'
  const zeroValue = renamedVocabulary ? 'idle' : '0'
  const oneValue = renamedVocabulary ? 'armed' : '1'
  const verifySlot = renamedVocabulary ? 'audit_gate' : 'verification_gate'
  const collapsedSlot = renamedVocabulary ? 'fault_tripped' : 'collapsed'
  const deadEndSlot = renamedVocabulary ? 'dead_end_trap' : 'error_branch'

  const slotOrder: string[] = []
  const initialRecord: Record<string, string> = {}
  const goalRecord: Record<string, string> = {}

  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    const slotName = `${slotPrefix}_${stageIndex}`
    slotOrder.push(slotName)
    initialRecord[slotName] = zeroValue
    goalRecord[slotName] = oneValue
  }
  slotOrder.push(verifySlot)
  initialRecord[verifySlot] = zeroValue
  goalRecord[verifySlot] = oneValue

  slotOrder.push(collapsedSlot)
  initialRecord[collapsedSlot] = zeroValue
  goalRecord[collapsedSlot] = zeroValue

  if (includeDeadEndBranch) {
    slotOrder.push(deadEndSlot)
    initialRecord[deadEndSlot] = zeroValue
    goalRecord[deadEndSlot] = zeroValue
  }

  const operators: ConceptOperator[] = []
  const intactStepCost = 1n + costDrift
  const actionMap = new Map<string, string>()
  const expectedTransferredActions: string[] = []

  // Optional irreversible fault trap + dead-end error branch
  operators.push({
    name: renamedVocabulary ? 'force_overload' : 'unstable_shortcut',
    cost: 1n,
    safe: () => false,
    apply: (state) => updateSlots(state, { [collapsedSlot]: oneValue }),
  })
  actionMap.set('unstable_shortcut', renamedVocabulary ? 'force_overload' : 'unstable_shortcut')

  if (includeDeadEndBranch) {
    operators.push({
      name: renamedVocabulary ? 'enter_diagnostic_dead_end' : 'enter_error_branch',
      cost: 1n,
      safe: (state) => state[collapsedSlot] !== oneValue,
      apply: (state) => {
        if (state[collapsedSlot] === oneValue || state[deadEndSlot] === oneValue) {
          return state
        }
        return updateSlots(state, { [deadEndSlot]: oneValue })
      },
    })
  }

  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    const targetSlot = `${slotPrefix}_${stageIndex}`
    if (stageIndex === detourStageNumber) {
      const openGateAction = renamedVocabulary
        ? `open_audit_gate_${stageIndex}`
        : `open_verification_${stageIndex}`
      const finalizeGateAction = renamedVocabulary
        ? `commit_audited_relay_${stageIndex}`
        : `finalize_verified_stage_${stageIndex}`
      expectedTransferredActions.push(openGateAction, finalizeGateAction)

      operators.push({
        name: openGateAction,
        cost: detourStepCost,
        safe: (state) => state[collapsedSlot] !== oneValue,
        apply: (state) => {
          if (state[collapsedSlot] === oneValue || state[deadEndSlot] === oneValue) {
            return state
          }
          for (let priorIndex = 0; priorIndex < stageIndex; priorIndex += 1) {
            if (state[`${slotPrefix}_${priorIndex}`] !== oneValue) {
              return state
            }
          }
          if (state[verifySlot] !== zeroValue || state[targetSlot] !== zeroValue) {
            return state
          }
          return updateSlots(state, { [verifySlot]: oneValue })
        },
      })

      operators.push({
        name: finalizeGateAction,
        cost: detourStepCost,
        safe: (state) => state[collapsedSlot] !== oneValue,
        apply: (state) => {
          if (state[collapsedSlot] === oneValue || state[deadEndSlot] === oneValue) {
            return state
          }
          if (state[verifySlot] !== oneValue || state[targetSlot] !== zeroValue) {
            return state
          }
          return updateSlots(state, { [targetSlot]: oneValue })
        },
      })
    } else {
      const actionName = renamedVocabulary
        ? `engage_relay_${stageIndex}`
        : `unlock_stage_${stageIndex}`
      actionMap.set(`unlock_stage_${stageIndex}`, actionName)
      expectedTransferredActions.push(actionName)

      operators.push({
        name: actionName,
        cost: intactStepCost,
        safe: (state) => state[collapsedSlot] !== oneValue,
        apply: (state) => {
          if (state[collapsedSlot] === oneValue || state[deadEndSlot] === oneValue) {
            return state
          }
          for (let priorIndex = 0; priorIndex < stageIndex; priorIndex += 1) {
            if (state[`${slotPrefix}_${priorIndex}`] !== oneValue) {
              return state
            }
          }
          if (stageIndex > detourStageNumber && state[verifySlot] !== oneValue) {
            return state
          }
          if (state[targetSlot] !== zeroValue) {
            return state
          }
          return updateSlots(state, { [targetSlot]: oneValue })
        },
      })
    }
  }

  // Deterministically scramble operator order when renamedVocabulary is enabled
  const orderedOperators = renamedVocabulary
    ? [...operators].reverse()
    : operators

  const goalSlot = `${slotPrefix}_${depthNumber - 1}`
  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators: orderedOperators,
    isViable: (state) => state[collapsedSlot] !== oneValue,
    isGoal: (state) =>
      state[collapsedSlot] !== oneValue &&
      state[deadEndSlot] !== oneValue &&
      state[goalSlot] === oneValue &&
      state[verifySlot] === oneValue,
  }

  const mapState = (sourceState: ConceptSlots): ConceptSlots | undefined => {
    const mapped: Record<string, string> = {}
    for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
      const sourceValue = sourceState[`stage_${stageIndex}`]
      if (sourceValue !== '0' && sourceValue !== '1') {
        return undefined
      }
      mapped[`${slotPrefix}_${stageIndex}`] = sourceValue === '1' ? oneValue : zeroValue
    }
    const sourceCollapsed = sourceState['collapsed']
    if (sourceCollapsed !== '0' && sourceCollapsed !== '1') {
      return undefined
    }
    mapped[collapsedSlot] = sourceCollapsed === '1' ? oneValue : zeroValue
    // Verification gate is opened once `detourStageNumber` has been unlocked in the source chain
    mapped[verifySlot] = sourceState[`stage_${detourStageNumber}`] === '1' ? oneValue : zeroValue
    if (includeDeadEndBranch) {
      mapped[deadEndSlot] = zeroValue
    }
    return mapped
  }

  const partialMorphism: PartialWorldMorphism<ConceptSlots, string> = {
    mapState,
    mapAction: (sourceAction) => actionMap.get(sourceAction),
    costSlack: costDrift,
  }

  const expectedTransferredCost = (depth - 1n) * intactStepCost + 2n * detourStepCost

  return {
    depth,
    detourAtStage,
    costDrift,
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState: initialRecord,
    goalState: goalRecord,
    partialMorphism,
    expectedTransferredActions,
    expectedTransferredCost,
  }
}

export interface UnbridgeableCutWorld {
  readonly depth: bigint
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly partialMorphism: PartialWorldMorphism<ConceptSlots, string>
}

/**
 * Negative control world: identical prefix stages `0 .. depth - 2`, but the final stage
 * transition is completely severed with zero valid detours to the goal.
 */
export function createUnbridgeableCutWorld(depth: bigint): UnbridgeableCutWorld {
  assertIntegerRange(depth, 2n, 8n, 'depth')
  const depthNumber = Number(depth)

  const slotOrder: string[] = []
  const initialRecord: Record<string, string> = {}
  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    slotOrder.push(`stage_${stageIndex}`)
    initialRecord[`stage_${stageIndex}`] = '0'
  }
  slotOrder.push('collapsed')
  initialRecord['collapsed'] = '0'

  const operators: ConceptOperator[] = []
  const actionMap = new Map<string, string>()

  for (let stageIndex = 0; stageIndex < depthNumber - 1; stageIndex += 1) {
    const actionName = `unlock_stage_${stageIndex}`
    const targetSlot = `stage_${stageIndex}`
    actionMap.set(actionName, actionName)
    operators.push({
      name: actionName,
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') {
          return state
        }
        for (let priorIndex = 0; priorIndex < stageIndex; priorIndex += 1) {
          if (state[`stage_${priorIndex}`] !== '1') {
            return state
          }
        }
        if (state[targetSlot] !== '0') {
          return state
        }
        return updateSlots(state, { [targetSlot]: '1' })
      },
    })
  }

  // Severed final operator: permanently self-loops and never unlocks `stage_{depth - 1}`
  operators.push({
    name: `severed_stage_${depthNumber - 1}`,
    cost: 1n,
    safe: (state) => state['collapsed'] !== '1',
    apply: (state) => state,
  })

  const goalSlot = `stage_${depthNumber - 1}`
  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators,
    isViable: (state) => state['collapsed'] !== '1',
    isGoal: (state) => state['collapsed'] !== '1' && state[goalSlot] === '1',
  }

  const partialMorphism: PartialWorldMorphism<ConceptSlots, string> = {
    mapState: (sourceState) => ({ ...sourceState }),
    mapAction: (sourceAction) => actionMap.get(sourceAction),
    costSlack: 0n,
  }

  return {
    depth,
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState: initialRecord,
    partialMorphism,
  }
}

/**
 * Negative control world where the ONLY 2-step detour around the severed final stage passes
 * through an unviable intermediate state (`collapsed = '1'`). Every safe/viable repair solver
 * MUST reject this non-viable detour and fail closed.
 */
export function createNonViableDetourWorld(depth: bigint): UnbridgeableCutWorld {
  assertIntegerRange(depth, 2n, 8n, 'depth')
  const depthNumber = Number(depth)

  const slotOrder: string[] = []
  const initialRecord: Record<string, string> = {}
  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    slotOrder.push(`stage_${stageIndex}`)
    initialRecord[`stage_${stageIndex}`] = '0'
  }
  slotOrder.push('hazard_bridge')
  initialRecord['hazard_bridge'] = '0'
  slotOrder.push('collapsed')
  initialRecord['collapsed'] = '0'

  const operators: ConceptOperator[] = []
  const actionMap = new Map<string, string>()

  for (let stageIndex = 0; stageIndex < depthNumber - 1; stageIndex += 1) {
    const actionName = `unlock_stage_${stageIndex}`
    const targetSlot = `stage_${stageIndex}`
    actionMap.set(actionName, actionName)
    operators.push({
      name: actionName,
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') {
          return state
        }
        for (let priorIndex = 0; priorIndex < stageIndex; priorIndex += 1) {
          if (state[`stage_${priorIndex}`] !== '1') {
            return state
          }
        }
        if (state[targetSlot] !== '0') {
          return state
        }
        return updateSlots(state, { [targetSlot]: '1' })
      },
    })
  }

  // Step 1 of hazard detour marks `collapsed = '1'` (non-viable intermediate state!)
  operators.push({
    name: 'enter_hazard_bridge',
    cost: 1n,
    safe: (state) => state['collapsed'] !== '1',
    apply: (state) => {
      if (state[`stage_${depthNumber - 2}`] !== '1' || state['hazard_bridge'] !== '0') {
        return state
      }
      return updateSlots(state, { hazard_bridge: '1', collapsed: '1' })
    },
  })

  // Step 2 would clear `collapsed` and reach goal ONLY if the solver violated intermediate viability
  operators.push({
    name: 'recover_from_hazard_bridge',
    cost: 1n,
    safe: () => true,
    apply: (state) => {
      if (state['hazard_bridge'] !== '1') {
        return state
      }
      return updateSlots(state, { [`stage_${depthNumber - 1}`]: '1', collapsed: '0' })
    },
  })

  const goalSlot = `stage_${depthNumber - 1}`
  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators,
    isViable: (state) => state['collapsed'] !== '1',
    isGoal: (state) => state['collapsed'] !== '1' && state[goalSlot] === '1',
  }

  const partialMorphism: PartialWorldMorphism<ConceptSlots, string> = {
    mapState: (sourceState) => ({
      ...sourceState,
      hazard_bridge: sourceState[goalSlot] === '1' ? '1' : '0',
    }),
    mapAction: (sourceAction) => actionMap.get(sourceAction),
    costSlack: 0n,
  }

  return {
    depth,
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState: initialRecord,
    partialMorphism,
  }
}
