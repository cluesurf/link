/**
 * Deterministic Verification Lab: Approximate / Partial Morphism Transfer with Bounded Repair Distance
 *
 * Pure-discrete, 100% deterministic verification mirroring Theorem 30
 * (`code/proof/Link/ApproximateMorphismTransfer.lean`, closing Open Problem 9):
 *   1. Non-isomorphic drifted detour relay worlds (`depth = 3..8`): exact isomorphism fails closed
 *      (`'not_isomorphic'`), while `transferPlanWithLocalRepair` succeeds with `defectCount = 1n`,
 *      exact Theorem 30 length/cost bounds, and strictly fewer search expansions than cold blind search.
 *   2. Mid-chain detour repair: intact prefix AND intact suffix execute at `0n` expansions while
 *      only the drifted middle step triggers bounded local Dijkstra repair.
 *   3. Cost-drift slack witness (`costDrift = 1n, 2n`) + tight `costSlack = 0n` rejection.
 *   4. Zero-defect, zero-slack exact isomorphism parity (`k = 0n, totalRepairExpansions = 0n`).
 *   5. Zero-hint automatic partial alignment discovery (`discoverPartialMorphismAndTransfer`)
 *      across renamed, operator-scrambled, dead-end-augmented drifted worlds.
 *   6. Fail-closed negative controls: unbridgeable cut, exhausted repair radius, exceeded repair
 *      cost cap, exceeded defect budget, non-viable intermediate detour rejection, invalid source
 *      plan, unmapped states, and `RangeError` input validation.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DiscreteEnvironment } from '../../code/base/adaptive-intelligence'
import {
  type PartialWorldMorphism,
  type RepairTransferBudget,
  createDriftedDetourRelayWorld,
  createNonViableDetourWorld,
  createUnbridgeableCutWorld,
  discoverPartialMorphismAndTransfer,
  solveEnvironmentColdBlind,
  transferPlanWithLocalRepair,
} from '../../code/base/approximate-morphism-transfer'
import { discoverWorldIsomorphism } from '../../code/base/autonomous-isomorphism'
import {
  type ConceptSlots,
  createConceptUniverseEnvironment,
} from '../../code/base/concept-universe'
import {
  createIsomorphicTwinWorld,
  createParametricCraftingChainWorld,
} from '../../code/base/parametric-concept-worlds'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertRangeError(action: () => void, label: string): void {
  assertions += 1
  let caughtRangeError = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      caughtRangeError = true
    } else {
      throw new Error(`Expected RangeError for ${label}, got ${String(error)}`)
    }
  }
  if (!caughtRangeError) {
    throw new Error(`Expected RangeError for ${label}, but no error was thrown`)
  }
}

function stringArraysEqual(left: readonly string[], right: readonly string[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let index = 0; index < left.length; index += 1) {
    if (left[index] !== right[index]) {
      return false
    }
  }
  return true
}

function runVerificationPass(): string {
  const digestLines: string[] = []
  const standardBudget: RepairTransferBudget = {
    maxRepairRadius: 3n,
    maxRepairCost: 4n,
    maxRepairExpansions: 64n,
    maxRepairMemoryStates: 128n,
    maxTotalDefects: 2n,
  }
  const coldBudget = {
    maxExpansions: 4096n,
    maxMemoryStates: 4096n,
  }

  // ---------------------------------------------------------------------------
  // 1. Drifted Detour Relay Worlds (depths 3..8): Exact Iso Fails, Repair Wins
  // ---------------------------------------------------------------------------
  const depths: readonly bigint[] = [3n, 4n, 5n, 6n, 7n, 8n]
  for (let index = 0; index < depths.length; index += 1) {
    const depth = depths[index]!
    const source = createParametricCraftingChainWorld(depth, true)
    const drifted = createDriftedDetourRelayWorld(depth, {
      detourAtStage: depth - 1n,
      costDrift: 0n,
      renamedVocabulary: true,
      includeDeadEndBranch: true,
    })

    // Exact isomorphism MUST fail closed on the drifted world
    const exactIso = discoverWorldIsomorphism(
      source.environment,
      source.initialState,
      drifted.environment,
      drifted.initialState,
      128n,
      2048n,
    )
    assert(
      exactIso.status === 'not_isomorphic',
      `depth=${depth.toString()}: exact isomorphism must fail with not_isomorphic (got ${exactIso.status})`,
    )

    // Local-repair transfer MUST succeed with defectCount = 1n and exact bounds
    const transfer = transferPlanWithLocalRepair(
      source.environment,
      source.initialState,
      source.expectedOptimalActions,
      drifted.environment,
      drifted.initialState,
      drifted.partialMorphism,
      standardBudget,
    )
    assert(transfer.solved, `depth=${depth.toString()}: repair transfer must solve drifted world`)
    assert(
      transfer.status === 'transferred',
      `depth=${depth.toString()}: status must be transferred`,
    )
    assert(
      transfer.defectCount === 1n,
      `depth=${depth.toString()}: exact defectCount must be 1n (got ${transfer.defectCount.toString()})`,
    )
    assert(
      transfer.intactStepCount === depth - 1n,
      `depth=${depth.toString()}: intactStepCount must be ${String(depth - 1n)}`,
    )
    assert(
      transfer.transferredPlanLength === depth + 1n,
      `depth=${depth.toString()}: transferred length must be depth+1 (${String(depth + 1n)})`,
    )
    assert(
      transfer.transferredPlanCost === depth + 1n,
      `depth=${depth.toString()}: transferred cost must be depth+1 (${String(depth + 1n)})`,
    )
    assert(
      transfer.transferredPlanLength <= transfer.lengthBound,
      `depth=${depth.toString()}: transferredPlanLength <= Theorem 30 lengthBound`,
    )
    assert(
      transfer.transferredPlanCost <= transfer.costBound,
      `depth=${depth.toString()}: transferredPlanCost <= Theorem 30 costBound`,
    )
    assert(
      stringArraysEqual(transfer.transferredActions, drifted.expectedTransferredActions),
      `depth=${depth.toString()}: transferred actions match canonical detour plan`,
    )
    assert(
      transfer.observedMaxRepairLength === 2n && transfer.observedMaxRepairCost === 2n,
      `depth=${depth.toString()}: single 2-step / cost-2 repair observed`,
    )

    // Cold blind exact search baseline comparison: repair transfer uses strictly fewer expansions
    const cold = solveEnvironmentColdBlind(drifted.environment, drifted.initialState, coldBudget)
    assert(cold.solved, `depth=${depth.toString()}: cold blind search solves drifted world`)
    assert(
      cold.totalCost === depth + 1n,
      `depth=${depth.toString()}: cold optimal cost matches depth+1`,
    )
    assert(
      transfer.totalRepairExpansions < cold.expansions,
      `depth=${depth.toString()}: repair expansions (${transfer.totalRepairExpansions.toString()}) < cold expansions (${cold.expansions.toString()})`,
    )

    digestLines.push(
      `DRIFT_DETOUR | depth=${depth.toString()} | exact_iso=${exactIso.status} | defects=${transfer.defectCount.toString()} | intact=${transfer.intactStepCount.toString()} | len=${transfer.transferredPlanLength.toString()} | cost=${transfer.transferredPlanCost.toString()} | repair_expansions=${transfer.totalRepairExpansions.toString()} | cold_expansions=${cold.expansions.toString()}`,
    )
  }

  // ---------------------------------------------------------------------------
  // 2. Mid-Chain Detour (depth=6, detourAtStage=2): Intact Prefix + Suffix
  // ---------------------------------------------------------------------------
  const midSource = createParametricCraftingChainWorld(6n, true)
  const midDrifted = createDriftedDetourRelayWorld(6n, {
    detourAtStage: 2n,
    costDrift: 0n,
    renamedVocabulary: true,
    includeDeadEndBranch: true,
  })
  const midTransfer = transferPlanWithLocalRepair(
    midSource.environment,
    midSource.initialState,
    midSource.expectedOptimalActions,
    midDrifted.environment,
    midDrifted.initialState,
    midDrifted.partialMorphism,
    standardBudget,
  )
  const midCold = solveEnvironmentColdBlind(midDrifted.environment, midDrifted.initialState, coldBudget)
  assert(midTransfer.solved, 'mid-chain detour transfer must succeed')
  assert(midTransfer.defectCount === 1n, 'mid-chain detour must incur exactly 1 defect')
  assert(midTransfer.intactStepCount === 5n, 'mid-chain detour must preserve 5 intact steps (prefix+suffix)')
  assert(midTransfer.stepRecords.length === 6, 'mid-chain transfer records all 6 source steps')
  assert(
    midTransfer.stepRecords[0]!.mode === 'intact' &&
      midTransfer.stepRecords[1]!.mode === 'intact' &&
      midTransfer.stepRecords[2]!.mode === 'repaired' &&
      midTransfer.stepRecords[3]!.mode === 'intact' &&
      midTransfer.stepRecords[4]!.mode === 'intact' &&
      midTransfer.stepRecords[5]!.mode === 'intact',
    'mid-chain step modes must be [intact, intact, repaired, intact, intact, intact]',
  )
  assert(
    midTransfer.totalRepairExpansions < midCold.expansions,
    'mid-chain repair expansions strictly beat cold blind search',
  )
  digestLines.push(
    `MID_CHAIN_DETOUR | depth=6 | detour_stage=2 | defects=${midTransfer.defectCount.toString()} | intact=${midTransfer.intactStepCount.toString()} | repair_expansions=${midTransfer.totalRepairExpansions.toString()} | cold_expansions=${midCold.expansions.toString()}`,
  )

  // ---------------------------------------------------------------------------
  // 3. Cost-Drift Slack Witness (pure cost inflation + detour cost inflation)
  // ---------------------------------------------------------------------------
  const costSource = createParametricCraftingChainWorld(5n, false)
  const inflatedOperators = costSource.specification.operators.map((operator) => ({
    ...operator,
    cost: operator.cost + 1n,
  }))
  const costDriftedEnvironment = createConceptUniverseEnvironment({
    ...costSource.specification,
    operators: inflatedOperators,
  })
  const exactIsoCost = discoverWorldIsomorphism(
    costSource.environment,
    costSource.initialState,
    costDriftedEnvironment,
    costSource.initialState,
    128n,
    2048n,
  )
  assert(
    exactIsoCost.status === 'not_isomorphic',
    'pure +1 cost inflation must break exact ConceptWorldIso',
  )

  const costSlackMorphism: PartialWorldMorphism<ConceptSlots, string> = {
    mapState: (state) => ({ ...state }),
    mapAction: (action) => action,
    costSlack: 1n,
  }
  const costTransfer = transferPlanWithLocalRepair(
    costSource.environment,
    costSource.initialState,
    costSource.expectedOptimalActions,
    costDriftedEnvironment,
    costSource.initialState,
    costSlackMorphism,
    standardBudget,
  )
  assert(costTransfer.solved, 'cost-drifted world with costSlack=1n must transfer')
  assert(costTransfer.defectCount === 0n, 'pure cost drift transfers with 0 defects')
  assert(costTransfer.totalRepairExpansions === 0n, 'pure cost drift uses 0 repair expansions')
  assert(costTransfer.transferredPlanLength === 5n, 'pure cost drift preserves exact plan length 5n')
  assert(costTransfer.transferredPlanCost === 10n, 'pure +1 cost drift yields exact cost 2*5=10n')
  assert(costTransfer.transferredPlanCost <= costTransfer.costBound, 'pure cost drift meets Theorem 30 cost bound')

  // Tight costSlack = 0n MUST fail closed with 'cost_slack_exceeded'
  const zeroSlackMorphism: PartialWorldMorphism<ConceptSlots, string> = {
    mapState: (state) => ({ ...state }),
    mapAction: (action) => action,
    costSlack: 0n,
  }
  const slackFail = transferPlanWithLocalRepair(
    costSource.environment,
    costSource.initialState,
    costSource.expectedOptimalActions,
    costDriftedEnvironment,
    costSource.initialState,
    zeroSlackMorphism,
    standardBudget,
  )
  assert(!slackFail.solved && slackFail.status === 'cost_slack_exceeded', 'costSlack=0n fails closed on +1 cost inflation')

  // Combined detour + +2n cost inflation on intact steps
  const comboSource = createParametricCraftingChainWorld(5n, true)
  const comboDrifted = createDriftedDetourRelayWorld(5n, {
    detourAtStage: 4n,
    costDrift: 2n,
    renamedVocabulary: true,
    includeDeadEndBranch: true,
  })
  const comboTransfer = transferPlanWithLocalRepair(
    comboSource.environment,
    comboSource.initialState,
    comboSource.expectedOptimalActions,
    comboDrifted.environment,
    comboDrifted.initialState,
    comboDrifted.partialMorphism,
    standardBudget,
  )
  assert(comboTransfer.solved, 'combined detour + costDrift=2n transfer succeeds')
  assert(comboTransfer.defectCount === 1n, 'combined detour + costDrift=2n has 1 defect')
  assert(
    comboTransfer.transferredPlanCost === comboDrifted.expectedTransferredCost,
    `combined cost equals ${comboDrifted.expectedTransferredCost.toString()}`,
  )
  assert(
    comboTransfer.transferredPlanCost <= comboTransfer.costBound,
    'combined detour + costDrift meets Theorem 30 cost bound',
  )
  digestLines.push(
    `COST_DRIFT | pure_cost_iso=${exactIsoCost.status} | pure_defects=${costTransfer.defectCount.toString()} | pure_cost=${costTransfer.transferredPlanCost.toString()} | zero_slack_reject=${slackFail.status} | combo_cost=${comboTransfer.transferredPlanCost.toString()}`,
  )

  // ---------------------------------------------------------------------------
  // 4. Zero-Defect Exact Isomorphism Parity (k = 0n, costSlack = 0n)
  // ---------------------------------------------------------------------------
  const isoSource = createParametricCraftingChainWorld(4n, true)
  const isoTwin = createIsomorphicTwinWorld(
    isoSource.specification,
    {
      stage_0: 'bus_alpha',
      stage_1: 'bus_beta',
      stage_2: 'bus_gamma',
      stage_3: 'bus_delta',
      collapsed: 'breaker_blown',
    },
    {
      unstable_shortcut: 'trip_breaker',
      unlock_stage_0: 'charge_alpha',
      unlock_stage_1: 'charge_beta',
      unlock_stage_2: 'charge_gamma',
      unlock_stage_3: 'charge_delta',
    },
    { '0': 'off', '1': 'on' },
  )
  const twinInitial = isoTwin.isomorphism.mapState(isoSource.initialState)
  const isoMorphism: PartialWorldMorphism<ConceptSlots, string> = {
    mapState: (state) => isoTwin.isomorphism.mapState(state),
    mapAction: (action) => isoTwin.isomorphism.mapAction(action),
    costSlack: 0n,
  }
  const isoTransfer = transferPlanWithLocalRepair(
    isoSource.environment,
    isoSource.initialState,
    isoSource.expectedOptimalActions,
    isoTwin.environment,
    twinInitial,
    isoMorphism,
    standardBudget,
  )
  assert(isoTransfer.solved, 'zero-defect isomorphic twin transfer succeeds')
  assert(isoTransfer.defectCount === 0n, 'isomorphic twin has exact defectCount = 0n')
  assert(isoTransfer.totalRepairExpansions === 0n, 'isomorphic twin uses 0n repair expansions')
  assert(
    isoTransfer.transferredPlanLength === isoTransfer.sourcePlanLength,
    'k=0n, costSlack=0n preserves exact plan length',
  )
  assert(
    isoTransfer.transferredPlanCost === isoTransfer.sourcePlanCost,
    'k=0n, costSlack=0n preserves exact execution cost',
  )

  const autoIso = discoverPartialMorphismAndTransfer(
    isoSource.environment,
    isoSource.initialState,
    isoSource.expectedOptimalActions,
    isoTwin.environment,
    twinInitial,
    standardBudget,
  )
  assert(
    autoIso.exactIsomorphismStatus === 'found' && autoIso.transferReport.solved,
    'discoverPartialMorphismAndTransfer reduces cleanly to exact isomorphism when isomorphic',
  )
  assert(
    autoIso.transferReport.defectCount === 0n && autoIso.transferReport.totalRepairExpansions === 0n,
    'auto discovery on exact twin uses 0 defects and 0 repair expansions',
  )
  digestLines.push(
    `ZERO_DEFECT_ISO_PARITY | defects=${isoTransfer.defectCount.toString()} | len=${isoTransfer.transferredPlanLength.toString()} | cost=${isoTransfer.transferredPlanCost.toString()} | auto_exact_iso=${autoIso.exactIsomorphismStatus}`,
  )

  // ---------------------------------------------------------------------------
  // 5. Automatic Zero-Hint Partial Alignment Discovery on Drifted Renamed Worlds
  // ---------------------------------------------------------------------------
  const autoDepths: readonly bigint[] = [3n, 4n, 5n, 6n]
  for (let index = 0; index < autoDepths.length; index += 1) {
    const depth = autoDepths[index]!
    const source = createParametricCraftingChainWorld(depth, true)
    const drifted = createDriftedDetourRelayWorld(depth, {
      detourAtStage: depth - 1n,
      costDrift: 0n,
      renamedVocabulary: true,
      includeDeadEndBranch: true,
    })
    const autoDiscovery = discoverPartialMorphismAndTransfer(
      source.environment,
      source.initialState,
      source.expectedOptimalActions,
      drifted.environment,
      drifted.initialState,
      standardBudget,
      { costSlack: 0n, maxDiscoveryStates: 1024n, exactIsoMaxBacktrackNodes: 64n },
    )
    assert(
      autoDiscovery.exactIsomorphismStatus === 'not_isomorphic',
      `auto depth=${depth.toString()}: exact iso must be not_isomorphic`,
    )
    assert(
      autoDiscovery.discoveredAlignment && autoDiscovery.transferReport.solved,
      `auto depth=${depth.toString()}: zero-hint partial alignment + repair transfer must succeed`,
    )
    assert(
      autoDiscovery.alignedPrefixSteps === depth - 1n,
      `auto depth=${depth.toString()}: must auto-align all ${String(depth - 1n)} intact prefix steps`,
    )
    assert(
      autoDiscovery.transferReport.defectCount === 1n,
      `auto depth=${depth.toString()}: auto-aligned transfer must isolate exact 1 defect`,
    )
    assert(
      autoDiscovery.transferReport.transferredPlanLength === depth + 1n &&
        autoDiscovery.transferReport.transferredPlanCost === depth + 1n,
      `auto depth=${depth.toString()}: auto-aligned transfer achieves optimal length/cost ${String(depth + 1n)}`,
    )
    digestLines.push(
      `AUTO_PARTIAL_ALIGN | depth=${depth.toString()} | exact_iso=${autoDiscovery.exactIsomorphismStatus} | prefix=${autoDiscovery.alignedPrefixSteps.toString()} | suffix=${autoDiscovery.alignedSuffixSteps.toString()} | defects=${autoDiscovery.transferReport.defectCount.toString()} | repair_expansions=${autoDiscovery.transferReport.totalRepairExpansions.toString()}`,
    )
  }

  // Zero-hint auto discovery on cost-drifted renamed detour world (costDrift = 1n)
  const autoCostSource = createParametricCraftingChainWorld(4n, true)
  const autoCostDrifted = createDriftedDetourRelayWorld(4n, {
    detourAtStage: 3n,
    costDrift: 1n,
    renamedVocabulary: true,
    includeDeadEndBranch: true,
  })
  const autoCostResult = discoverPartialMorphismAndTransfer(
    autoCostSource.environment,
    autoCostSource.initialState,
    autoCostSource.expectedOptimalActions,
    autoCostDrifted.environment,
    autoCostDrifted.initialState,
    standardBudget,
    { costSlack: 1n },
  )
  assert(
    autoCostResult.exactIsomorphismStatus === 'not_isomorphic' &&
      autoCostResult.discoveredAlignment &&
      autoCostResult.transferReport.solved,
    'zero-hint auto discovery succeeds on renamed cost-drifted detour world with costSlack=1n',
  )
  assert(
    autoCostResult.transferReport.transferredPlanCost === autoCostDrifted.expectedTransferredCost,
    'zero-hint cost-drifted detour transfer achieves exact expected cost',
  )

  // Zero-hint auto discovery with genuine mid-chain prefix + suffix alignment (alignedSuffixSteps > 0n)
  const midAutoSource = createParametricCraftingChainWorld(6n, true)
  const midAutoDrifted = createDriftedDetourRelayWorld(6n, {
    detourAtStage: 2n,
    costDrift: 0n,
    detourStepCost: 2n,
    renamedVocabulary: true,
    includeDeadEndBranch: true,
  })
  const midAutoResult = discoverPartialMorphismAndTransfer(
    midAutoSource.environment,
    midAutoSource.initialState,
    midAutoSource.expectedOptimalActions,
    midAutoDrifted.environment,
    midAutoDrifted.initialState,
    standardBudget,
    { costSlack: 0n, maxDiscoveryStates: 1024n, exactIsoMaxBacktrackNodes: 64n },
  )
  assert(
    midAutoResult.exactIsomorphismStatus === 'not_isomorphic',
    'mid-chain auto discovery: exact iso must fail with not_isomorphic',
  )
  assert(
    midAutoResult.discoveredAlignment && midAutoResult.transferReport.solved,
    'mid-chain auto discovery must align prefix+suffix and repair middle detour',
  )
  assert(
    midAutoResult.alignedPrefixSteps === 2n,
    `mid-chain auto discovery: alignedPrefixSteps must be 2n (got ${midAutoResult.alignedPrefixSteps.toString()})`,
  )
  assert(
    midAutoResult.alignedSuffixSteps === 3n && midAutoResult.alignedSuffixSteps > 0n,
    `mid-chain auto discovery: alignedSuffixSteps must be 3n > 0n (got ${midAutoResult.alignedSuffixSteps.toString()})`,
  )
  assert(
    midAutoResult.transferReport.defectCount === 1n && midAutoResult.transferReport.intactStepCount === 5n,
    'mid-chain auto discovery isolates exact 1 middle defect and preserves 5 intact prefix+suffix steps',
  )
  assert(
    midAutoResult.transferReport.stepRecords[2]!.mode === 'repaired' &&
      midAutoResult.transferReport.stepRecords[0]!.mode === 'intact' &&
      midAutoResult.transferReport.stepRecords[1]!.mode === 'intact' &&
      midAutoResult.transferReport.stepRecords[3]!.mode === 'intact' &&
      midAutoResult.transferReport.stepRecords[4]!.mode === 'intact' &&
      midAutoResult.transferReport.stepRecords[5]!.mode === 'intact',
    'mid-chain auto discovery step modes must be [intact, intact, repaired, intact, intact, intact]',
  )
  assert(
    midAutoResult.transferReport.transferredPlanCost === midAutoDrifted.expectedTransferredCost &&
      midAutoResult.transferReport.transferredPlanCost <= midAutoResult.transferReport.costBound,
    'mid-chain auto discovery achieves exact expected cost 9n within Theorem 30 cost bound',
  )
  digestLines.push(
    `AUTO_MID_SUFFIX_ALIGN | depth=6 | detour_stage=2 | prefix=${midAutoResult.alignedPrefixSteps.toString()} | suffix=${midAutoResult.alignedSuffixSteps.toString()} | defects=${midAutoResult.transferReport.defectCount.toString()} | cost=${midAutoResult.transferReport.transferredPlanCost.toString()}`,
  )

  // ---------------------------------------------------------------------------
  // 6. Paired Fail-Closed Negative Controls
  // ---------------------------------------------------------------------------

  // 6a. Unbridgeable Cut (depths 3, 4, 5)
  const cutDepths: readonly bigint[] = [3n, 4n, 5n]
  for (let index = 0; index < cutDepths.length; index += 1) {
    const depth = cutDepths[index]!
    const source = createParametricCraftingChainWorld(depth, false)
    const cut = createUnbridgeableCutWorld(depth)

    const cutIso = discoverWorldIsomorphism(
      source.environment,
      source.initialState,
      cut.environment,
      cut.initialState,
      128n,
      1024n,
    )
    assert(cutIso.status === 'not_isomorphic', `cut depth=${depth.toString()}: exact iso fails closed`)

    const cutCold = solveEnvironmentColdBlind(cut.environment, cut.initialState, coldBudget)
    assert(!cutCold.solved && cutCold.status === 'unsolvable', `cut depth=${depth.toString()}: cold search proves unsolvable`)

    const cutTransfer = transferPlanWithLocalRepair(
      source.environment,
      source.initialState,
      source.expectedOptimalActions,
      cut.environment,
      cut.initialState,
      cut.partialMorphism,
      standardBudget,
    )
    assert(!cutTransfer.solved && cutTransfer.status === 'repair_failed', `cut depth=${depth.toString()}: repair transfer fails closed`)

    const cutAuto = discoverPartialMorphismAndTransfer(
      source.environment,
      source.initialState,
      source.expectedOptimalActions,
      cut.environment,
      cut.initialState,
      standardBudget,
    )
    assert(!cutAuto.discoveredAlignment && !cutAuto.transferReport.solved, `cut depth=${depth.toString()}: auto discovery fails closed`)
  }

  // 6b. Exhausted repair radius (detour requires 2 steps, radius capped at 1n and 0n)
  const radiusSource = createParametricCraftingChainWorld(4n, true)
  const radiusDrifted = createDriftedDetourRelayWorld(4n, {
    detourAtStage: 3n,
    costDrift: 0n,
    renamedVocabulary: true,
    includeDeadEndBranch: false,
  })
  const tightRadius1 = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    radiusDrifted.partialMorphism,
    { ...standardBudget, maxRepairRadius: 1n },
  )
  assert(
    !tightRadius1.solved && tightRadius1.status === 'repair_radius_exceeded',
    `maxRepairRadius=1n must fail closed with repair_radius_exceeded (got ${tightRadius1.status})`,
  )

  const tightRadius0 = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    radiusDrifted.partialMorphism,
    { ...standardBudget, maxRepairRadius: 0n },
  )
  assert(
    !tightRadius0.solved && tightRadius0.status === 'repair_radius_exceeded',
    `maxRepairRadius=0n must fail closed with repair_radius_exceeded (got ${tightRadius0.status})`,
  )

  // 6c. Exceeded repair cost cap (detour costs 2n, maxRepairCost = 1n)
  const tightCost = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    radiusDrifted.partialMorphism,
    { ...standardBudget, maxRepairCost: 1n },
  )
  assert(
    !tightCost.solved && tightCost.status === 'repair_cost_exceeded',
    `maxRepairCost=1n must fail closed with repair_cost_exceeded (got ${tightCost.status})`,
  )

  // 6d. Exceeded defect budget (maxTotalDefects = 0n on drifted detour world)
  const tightDefects = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    radiusDrifted.partialMorphism,
    { ...standardBudget, maxTotalDefects: 0n },
  )
  assert(
    !tightDefects.solved && tightDefects.status === 'defect_budget_exceeded',
    `maxTotalDefects=0n must fail closed with defect_budget_exceeded (got ${tightDefects.status})`,
  )

  // 6e. Non-viable intermediate detour MUST be rejected (safety/viability preservation)
  const hazardDepths: readonly bigint[] = [3n, 4n, 5n]
  for (let index = 0; index < hazardDepths.length; index += 1) {
    const depth = hazardDepths[index]!
    const source = createParametricCraftingChainWorld(depth, false)
    const hazard = createNonViableDetourWorld(depth)

    const hazardTransfer = transferPlanWithLocalRepair(
      source.environment,
      source.initialState,
      source.expectedOptimalActions,
      hazard.environment,
      hazard.initialState,
      hazard.partialMorphism,
      standardBudget,
    )
    assert(
      !hazardTransfer.solved && hazardTransfer.status === 'repair_failed',
      `hazard depth=${depth.toString()}: non-viable intermediate detour MUST be rejected (got ${hazardTransfer.status})`,
    )

    const hazardCold = solveEnvironmentColdBlind(hazard.environment, hazard.initialState, coldBudget)
    assert(
      !hazardCold.solved && hazardCold.status === 'unsolvable',
      `hazard depth=${depth.toString()}: cold viable solver also rejects non-viable detour`,
    )

    const hazardAuto = discoverPartialMorphismAndTransfer(
      source.environment,
      source.initialState,
      source.expectedOptimalActions,
      hazard.environment,
      hazard.initialState,
      standardBudget,
    )
    assert(
      !hazardAuto.discoveredAlignment && !hazardAuto.transferReport.solved,
      `hazard depth=${depth.toString()}: auto partial alignment also fails closed on non-viable detour`,
    )
  }

  // 6f. Invalid source plan, unmapped states, target_state_not_viable, final_goal_not_reached,
  //     exact-iso invalid plan alignedPrefixSteps = 0n, and cheat-action admissibility rejection
  const invalidPlanReport = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    ['unlock_stage_0'], // incomplete source plan does not reach goal
    radiusDrifted.environment,
    radiusDrifted.initialState,
    radiusDrifted.partialMorphism,
    standardBudget,
  )
  assert(
    !invalidPlanReport.solved && invalidPlanReport.status === 'source_plan_invalid',
    'incomplete source plan fails closed with source_plan_invalid',
  )

  const autoInvalidDrifted = discoverPartialMorphismAndTransfer(
    radiusSource.environment,
    radiusSource.initialState,
    ['unlock_stage_0'],
    radiusDrifted.environment,
    radiusDrifted.initialState,
    standardBudget,
  )
  assert(
    !autoInvalidDrifted.discoveredAlignment &&
      !autoInvalidDrifted.transferReport.solved &&
      autoInvalidDrifted.transferReport.status === 'source_plan_invalid',
    'discoverPartialMorphismAndTransfer fails closed on invalid source plan over drifted world',
  )

  const autoInvalidExactIso = discoverPartialMorphismAndTransfer(
    isoSource.environment,
    isoSource.initialState,
    ['unlock_stage_0'],
    isoTwin.environment,
    twinInitial,
    standardBudget,
  )
  assert(
    autoInvalidExactIso.exactIsomorphismStatus === 'found' &&
      !autoInvalidExactIso.discoveredAlignment &&
      !autoInvalidExactIso.transferReport.solved &&
      autoInvalidExactIso.transferReport.status === 'source_plan_invalid' &&
      autoInvalidExactIso.alignedPrefixSteps === 0n,
    'discoverPartialMorphismAndTransfer reports alignedPrefixSteps=0n on exact iso with invalid source plan',
  )

  const unmappedInitialReport = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    {
      mapState: () => undefined,
      mapAction: () => undefined,
      costSlack: 0n,
    },
    standardBudget,
  )
  assert(
    !unmappedInitialReport.solved && unmappedInitialReport.status === 'initial_state_unmapped',
    'unmapped initial state fails closed with initial_state_unmapped',
  )

  const unmappedMidReport = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    {
      mapState: (state) =>
        state['stage_1'] === '1' ? undefined : radiusDrifted.partialMorphism.mapState(state),
      mapAction: radiusDrifted.partialMorphism.mapAction,
      costSlack: 0n,
    },
    standardBudget,
  )
  assert(
    !unmappedMidReport.solved && unmappedMidReport.status === 'target_state_unmapped',
    'unmapped intermediate state fails closed with target_state_unmapped',
  )

  const nonViableMappedReport = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    {
      mapState: (state) => {
        const base = radiusDrifted.partialMorphism.mapState(state)
        if (base === undefined) return undefined
        if (state['stage_1'] === '1') {
          return { ...base, fault_tripped: 'armed' }
        }
        return base
      },
      mapAction: radiusDrifted.partialMorphism.mapAction,
      costSlack: 0n,
    },
    standardBudget,
  )
  assert(
    !nonViableMappedReport.solved && nonViableMappedReport.status === 'target_state_not_viable',
    `non-viable mapped target state fails closed with target_state_not_viable (got ${nonViableMappedReport.status})`,
  )

  // final_goal_not_reached: morphism maps source goal state onto a viable NON-goal target state
  const nonGoalFinalReport = transferPlanWithLocalRepair(
    radiusSource.environment,
    radiusSource.initialState,
    radiusSource.expectedOptimalActions,
    radiusDrifted.environment,
    radiusDrifted.initialState,
    {
      mapState: (state) => {
        const base = radiusDrifted.partialMorphism.mapState(state)
        if (base === undefined) return undefined
        if (state['stage_3'] === '1') {
          // Stay at stage 2 (viable, reachable in 0 repair steps from stage 2, but NOT a target goal!)
          return { ...base, relay_3: 'idle', audit_gate: 'idle' }
        }
        return base
      },
      mapAction: radiusDrifted.partialMorphism.mapAction,
      costSlack: 0n,
    },
    standardBudget,
  )
  assert(
    !nonGoalFinalReport.solved && nonGoalFinalReport.status === 'final_goal_not_reached',
    `viable non-goal mapped final state fails closed with final_goal_not_reached (got ${nonGoalFinalReport.status})`,
  )

  // Cheat-action admissibility enforcement: actions NOT listed in environment.actions
  // MUST be rejected even if step() would accept them directly
  const cheatSourceEnv: DiscreteEnvironment<string, string, string> = {
    actions: ['legit_step'],
    observe: (state) => state,
    encodeObservation: (obs) => obs,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    step: (state, action) => {
      if (state === 'start' && action === 'legit_step') {
        return { nextState: 'goal', cost: 1n }
      }
      if (state === 'start' && action === 'cheat_not_in_actions') {
        return { nextState: 'goal', cost: 1n }
      }
      return undefined
    },
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === 'goal',
  }
  const cheatTargetEnv: DiscreteEnvironment<string, string, string> = {
    actions: ['legit_noop'],
    observe: (state) => state,
    encodeObservation: (obs) => obs,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    step: (state, action) => {
      if (action === 'legit_noop') {
        return { nextState: state, cost: 1n }
      }
      if (state === 'start' && action === 'cheat_not_in_actions') {
        return { nextState: 'goal', cost: 1n }
      }
      return undefined
    },
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === 'goal',
  }

  const cheatInSourcePlan = transferPlanWithLocalRepair(
    cheatSourceEnv,
    'start',
    ['cheat_not_in_actions'],
    cheatSourceEnv,
    'start',
    {
      mapState: (state) => state,
      mapAction: (action) => action,
      costSlack: 0n,
    },
    standardBudget,
  )
  assert(
    !cheatInSourcePlan.solved && cheatInSourcePlan.status === 'source_plan_invalid',
    'inadmissible cheat action in sourcePlan MUST be rejected with source_plan_invalid',
  )

  const cheatInMappedTarget = transferPlanWithLocalRepair(
    cheatSourceEnv,
    'start',
    ['legit_step'],
    cheatTargetEnv,
    'start',
    {
      mapState: (state) => state,
      mapAction: () => 'cheat_not_in_actions',
      costSlack: 0n,
    },
    standardBudget,
  )
  assert(
    !cheatInMappedTarget.solved && cheatInMappedTarget.status === 'repair_failed',
    `inadmissible mapped target action MUST NOT bypass environment.actions (got ${cheatInMappedTarget.status})`,
  )

  const cheatInAutoSource = discoverPartialMorphismAndTransfer(
    cheatSourceEnv,
    'start',
    ['cheat_not_in_actions'],
    cheatTargetEnv,
    'start',
    standardBudget,
  )
  assert(
    !cheatInAutoSource.discoveredAlignment &&
      !cheatInAutoSource.transferReport.solved &&
      cheatInAutoSource.transferReport.status === 'source_plan_invalid',
    'discoverPartialMorphismAndTransfer MUST reject inadmissible cheat action in sourcePlan',
  )

  // 6g. RangeError validation on invalid integer budgets / depths (including upfront discovery budget check)
  assertRangeError(
    () =>
      discoverPartialMorphismAndTransfer(
        radiusSource.environment,
        radiusSource.initialState,
        radiusSource.expectedOptimalActions,
        radiusDrifted.environment,
        radiusDrifted.initialState,
        { ...standardBudget, maxRepairExpansions: 0n },
      ),
    'discoverPartialMorphismAndTransfer upfront zero maxRepairExpansions',
  )
  assertRangeError(
    () =>
      discoverPartialMorphismAndTransfer(
        radiusSource.environment,
        radiusSource.initialState,
        radiusSource.expectedOptimalActions,
        radiusDrifted.environment,
        radiusDrifted.initialState,
        { ...standardBudget, maxRepairRadius: -1n },
      ),
    'discoverPartialMorphismAndTransfer upfront negative maxRepairRadius',
  )
  assertRangeError(
    () =>
      transferPlanWithLocalRepair(
        radiusSource.environment,
        radiusSource.initialState,
        radiusSource.expectedOptimalActions,
        radiusDrifted.environment,
        radiusDrifted.initialState,
        { ...radiusDrifted.partialMorphism, costSlack: -1n },
        standardBudget,
      ),
    'negative costSlack',
  )
  assertRangeError(
    () =>
      transferPlanWithLocalRepair(
        radiusSource.environment,
        radiusSource.initialState,
        radiusSource.expectedOptimalActions,
        radiusDrifted.environment,
        radiusDrifted.initialState,
        radiusDrifted.partialMorphism,
        { ...standardBudget, maxRepairRadius: -1n },
      ),
    'negative maxRepairRadius',
  )
  assertRangeError(
    () =>
      transferPlanWithLocalRepair(
        radiusSource.environment,
        radiusSource.initialState,
        radiusSource.expectedOptimalActions,
        radiusDrifted.environment,
        radiusDrifted.initialState,
        radiusDrifted.partialMorphism,
        { ...standardBudget, maxRepairExpansions: 0n },
      ),
    'zero maxRepairExpansions',
  )
  assertRangeError(() => createDriftedDetourRelayWorld(1n), 'depth < 2n')
  assertRangeError(() => createUnbridgeableCutWorld(9n), 'depth > 8n')
  assertRangeError(() => createNonViableDetourWorld(1n), 'hazard depth < 2n')

  digestLines.push(
    `NEGATIVE_CONTROLS | cut_depths=3..5_rejected | radius1=${tightRadius1.status} | radius0=${tightRadius0.status} | cost1=${tightCost.status} | defect0=${tightDefects.status} | hazard_depths=3..5_rejected | non_viable=${nonViableMappedReport.status} | non_goal=${nonGoalFinalReport.status} | cheat_src=${cheatInSourcePlan.status} | cheat_tgt=${cheatInMappedTarget.status}`,
  )

  return digestLines.join('\n')
}

const firstRunDigest = runVerificationPass()
const firstRunAssertions = assertions
const secondRunDigest = runVerificationPass()
assert(
  firstRunDigest === secondRunDigest,
  'bit-identical deterministic replay across independent runs',
)

console.log(firstRunDigest)
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=12 (chain_depths={3,4,5,6,7,8}, mid_detour_stage=2, cost_drifts={0,1,2}, detour_step_costs={1,2}, max_repair_radius=3, max_repair_cost=4, max_repair_expansions=64, max_repair_memory=128, max_total_defects=2, cold_cap=4096, auto_discovery_cap=1024, cut_and_hazard_depths={3,4,5}) | regulators=none (exact integer bigint transitions, zero floats, zero PRNGs)',
)
console.log(
  `PASS approximate-morphism-transfer | assertions_per_pass=${firstRunAssertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
