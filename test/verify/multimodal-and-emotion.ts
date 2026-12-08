/**
 * Fail-Closed Verification Suite: Unified Multimodal Perception &
 * Functional-Emotion Meta-Controller for @cluesurf/link.
 *
 * Strictly discrete (bigint / ExactRatio / finite sets), 100% deterministic,
 * zero floating-point arithmetic in core assertions or logic, zero PRNGs.
 *
 * Verifies:
 * 1. Bit-for-bit determinism across repeated full runs (exact SHA-256 digest match).
 * 2. Unified DiscreteEvent stream (`vision_2d`, `audio_1d`, `tactile_contact`, `motor_action`)
 *    + Move 1 / Move 2 Cross-Modal Causal Binding Quotient (`CrossModalBinder`):
 *    - Discovers all 25 causal states (16 visible + 9 permanently occluded) purely from
 *      raw event packets with 0 bisimulation contradictions and 25 redundant flicker merges.
 *    - Visible-entry occluded transit: `vision_only` stays ambiguous (`|b| = 9 > 1`, 0% pinned),
 *      `audio_only` stays ambiguous (`|b| > 1`), while `CrossModalBinder` (`vision + audio +
 *      tactile + motor`) pins `|b| === 1` with 100% exact position recovery across every occluded tick.
 *    - Cold-occluded zero-vision localization: starting hidden behind the occluder with zero
 *      visual contact, `vision_only` (`|b| = 9`) and `vision_and_motor` (`|b| >= 2`) never pin,
 *      while `CrossModalBinder` converges monotonically to `|b| === 1` and tracks 100% exactly.
 * 3. Sensorimotor Spatial Group Discovery (`SensorimotorGroupDiscoverer`):
 *    - Proves `left o right = id`, `up o down = id`, and `[right, up] = 0` from opaque
 *      transitions alone (zero coordinates supplied).
 *    - Reconstructs a zero-holonomy 5x5 discrete 2D coordinate chart in Z^2 isometric to the
 *      hidden ground-truth grid across all 300 state pairs.
 * 4. Exact Discrete Functional-Emotion Meta-Controller (`FunctionalEmotionController`):
 *    - Exercises all 10 exact discrete signals and all 9 deterministic meta-actions.
 *    - Verifies benign stepping stones never falsely trigger `distress`, reversible hazards
 *      never falsely trigger `alarm`, and `V = 0` strictly blocks `satisfaction`.
 * 5. Head-to-Head Multi-Hazard Benchmark (`runMultimodalEmotionBenchmark`):
 *    - Emotion-Steered LinkAgent strictly beats Flat Emotionless Baseline on trap survival
 *      (4/4 vs 0/4), hidden-door step efficiency (< 1/3 steps), unseen hard curriculum solve
 *      rate (4/4 vs 0/4), wireheading rejection (0% vs 100% acceptance), and broken-anchor
 *      dependency re-indexing (0 vs 2 dead macros remaining).
 * 6. Kills 4/4 live negative-control mutants:
 *    - Mutant 1 (`disableAlarm`): enters irreversible trap (0/4 survival).
 *    - Mutant 2 (`disableFrustration`): stalls without CEGAR split (0 splits, unsolved).
 *    - Mutant 3 (`disableBoredom`): stagnates without curriculum expansion (0/4 unseen solved).
 *    - Mutant 4 (`decoupleSatisfactionFromV`): falls for 4/4 fake wireheading shortcuts.
 */

import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import {
  CrossModalBinder,
  FunctionalEmotionController,
  INF_COST,
  type MetaAction,
  MultimodalOcclusionWorld,
  ONE_RATIO,
  SensorimotorGroupDiscoverer,
  ZERO_COST,
  ZERO_RATIO,
  finiteCost,
  makeRatio,
  runMultimodalEmotionBenchmark,
} from '../../code/agent/multimodal-and-emotion'
import { bigintAbs, ratioEq, ratioFormat, ratioGt, ratioLt } from '../../code/base/minimal-kernel'

function canonicalSerialize(value: unknown): string {
  if (typeof value === 'bigint') {
    return `"${value.toString()}n"`
  }
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value)
  }
  if (value instanceof Map) {
    const entries = [...value.entries()].sort((a, b) =>
      String(a[0]) < String(b[0]) ? -1 : String(a[0]) > String(b[0]) ? 1 : 0,
    )
    return `{${entries.map(([k, v]) => `${JSON.stringify(String(k))}:${canonicalSerialize(v)}`).join(',')}}`
  }
  if (Array.isArray(value)) {
    return `[${value.map(item => canonicalSerialize(item)).join(',')}]`
  }
  const rec = value as Record<string, unknown>
  const keys = Object.keys(rec).sort()
  return `{${keys.map(k => `${JSON.stringify(k)}:${canonicalSerialize(rec[k])}`).join(',')}}`
}

function digestOf(value: unknown): string {
  return createHash('sha256').update(canonicalSerialize(value)).digest('hex')
}

function executeFullPipeline() {
  const world = new MultimodalOcclusionWorld()
  const binder = new CrossModalBinder()
  const discovery = binder.discoverFromOracle(world, 3)

  // Scenario 1: Visible-entry occluded transit (starts visible at (0,2), enters occluder for 8 ticks, exits visible)
  const transitTrace = world.generateTrajectory({ x: 0n, y: 2n }, [
    'right', // (1,2) occluded
    'down', // (1,1) occluded
    'right', // (2,1) occluded
    'up', // (2,2) occluded
    'right', // (3,2) occluded
    'up', // (3,3) occluded
    'left', // (2,3) occluded
    'left', // (1,3) occluded
    'left', // (0,3) visible exit
  ])

  const transitVisionOnly = binder.trackTrajectory(transitTrace, world, 'vision_only')
  const transitAudioOnly = binder.trackTrajectory(transitTrace, world, 'audio_only')
  const transitCrossModal = binder.trackTrajectory(transitTrace, world, 'cross_modal_full')

  // Scenario 2: Cold-occluded localization (starts hidden inside occluder at (1,1), zero visual contact across all 8 ticks)
  const coldTrace = world.generateTrajectory({ x: 1n, y: 1n }, [
    'right', // (2,1) occluded
    'up', // (2,2) occluded -> pinned singleton |b| = 1 purely via audio_1d + motor_action
    'right', // (3,2) occluded
    'down', // (3,1) occluded
    'left', // (2,1) occluded
    'left', // (1,1) occluded
    'up', // (1,2) occluded
  ])

  const coldVisionOnly = binder.trackTrajectory(coldTrace, world, 'vision_only')
  const coldVisionAndMotor = binder.trackTrajectory(coldTrace, world, 'vision_and_motor')
  const coldAudioOnly = binder.trackTrajectory(coldTrace, world, 'audio_only')
  const coldCrossModal = binder.trackTrajectory(coldTrace, world, 'cross_modal_full')

  // Scenario 3: Sensorimotor Spatial Group Discovery (opaque transitions only)
  const discoverer = new SensorimotorGroupDiscoverer()
  const groupReport = discoverer.discoverFromBinder(binder)

  // Scenario 4: Head-to-head multi-hazard benchmark + 4 live negative-control mutants
  const benchmark = runMultimodalEmotionBenchmark()
  const mutantNoAlarm = runMultimodalEmotionBenchmark({ disableAlarm: true })
  const mutantNoFrustration = runMultimodalEmotionBenchmark({ disableFrustration: true })
  const mutantNoBoredom = runMultimodalEmotionBenchmark({ disableBoredom: true })
  const mutantDecoupledV = runMultimodalEmotionBenchmark({ decoupleSatisfactionFromV: true })

  return {
    world,
    binder,
    discovery,
    transitVisionOnly,
    transitAudioOnly,
    transitCrossModal,
    coldVisionOnly,
    coldVisionAndMotor,
    coldAudioOnly,
    coldCrossModal,
    groupReport,
    benchmark,
    mutantNoAlarm,
    mutantNoFrustration,
    mutantNoBoredom,
    mutantDecoupledV,
  }
}

function verifyAllEmotionSignalsAndMetaActions(): void {
  const controller = new FunctionalEmotionController()
  const observedActions = new Set<MetaAction>()

  // 1. Alarm -> evade_trap (irreversible trap within radius)
  const dAlarm = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: finiteCost(1n),
    trapIrreversible: true,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
  })
  assert.equal(dAlarm.signals.alarm, 1n)
  assert.equal(dAlarm.metaAction, 'evade_trap')
  observedActions.add(dAlarm.metaAction)

  // Benign reversible hazard must NOT trigger alarm
  const dBenign = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: finiteCost(1n),
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
  })
  assert.equal(dBenign.signals.alarm, 0n, 'Reversible non-trap must never trigger false alarm')
  assert.equal(dBenign.metaAction, 'continue_search')
  observedActions.add(dBenign.metaAction)

  // 2. Avoidance -> evade_trap (verified causal poison)
  const dAvoid = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
    causalPoisonDetected: true,
  })
  assert.equal(dAvoid.signals.avoidance, 1n)
  assert.equal(dAvoid.metaAction, 'evade_trap')
  assert.equal(dAvoid.triggerSignal, 'avoidance')

  // 3. Distress -> repair_constraint (constraint violation or viable regression)
  const dDistress = controller.decide({
    dStarCurr: finiteCost(4n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: false,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
    dStarViableCurr: finiteCost(3n),
    dStarViablePrev: finiteCost(1n),
  })
  assert.equal(dDistress.signals.distress, 3n)
  assert.equal(dDistress.metaAction, 'repair_constraint')
  observedActions.add(dDistress.metaAction)

  // Recoverable stepping-stone cost (dStarCurr > dStarPrev while constraintOk && viable flat) must NOT trigger distress
  const dSteppingStone = controller.decide({
    dStarCurr: finiteCost(5n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
    dStarViableCurr: ZERO_COST,
    dStarViablePrev: ZERO_COST,
  })
  assert.equal(
    dSteppingStone.signals.distress,
    0n,
    'Recoverable stepping stone must not trigger false distress',
  )

  // 4. Loss Re-Indexing -> reindex_dependencies
  const dLoss = controller.decide({
    dStarCurr: finiteCost(4n),
    dStarPrev: finiteCost(2n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
    brokenAnchorUnreachable: true,
    brokenAnchorDepCount: 3n,
  })
  assert.equal(dLoss.signals.lossReindex, 3n)
  assert.equal(dLoss.metaAction, 'reindex_dependencies')
  observedActions.add(dLoss.metaAction)

  // 5. Frustration -> trigger_cegar_split
  const dFrust = controller.decide({
    dStarCurr: finiteCost(2n),
    dStarPrev: finiteCost(2n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 3n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
  })
  assert.equal(dFrust.signals.frustration, 2n)
  assert.equal(dFrust.metaAction, 'trigger_cegar_split')
  observedActions.add(dFrust.metaAction)

  // 6. Satisfaction -> consolidate_macro (strictly V = 1)
  const dSat = controller.decide({
    dStarCurr: finiteCost(1n),
    dStarPrev: finiteCost(4n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 1n,
    deltaDl: 2n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 3n,
    trustTotal: 4n,
  })
  assert.equal(dSat.signals.satisfaction, 5n)
  assert.equal(ratioEq(dSat.signals.trustRatio, makeRatio(3n, 4n)), true)
  assert.equal(dSat.metaAction, 'consolidate_macro')
  observedActions.add(dSat.metaAction)

  // Satisfaction blocked when V = 0 even with huge claimedRewardWithoutV
  const dWireheadBlocked = controller.decide({
    dStarCurr: ZERO_COST,
    dStarPrev: finiteCost(10n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 5n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
    claimedRewardWithoutV: 999n,
  })
  assert.equal(dWireheadBlocked.signals.satisfaction, 0n)
  assert.notEqual(dWireheadBlocked.metaAction, 'consolidate_macro')

  // 7. Boredom -> expand_curriculum
  const dBored = controller.decide({
    dStarCurr: ZERO_COST,
    dStarPrev: ZERO_COST,
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 0n,
    windowDeltaL: 0n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
    windowLength: 4n,
  })
  assert.equal(dBored.signals.boredom, 2n)
  assert.equal(dBored.metaAction, 'expand_curriculum')
  observedActions.add(dBored.metaAction)

  // 8. Cooperative Alignment + Trust Calibration -> cooperate
  const dCoop = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 4n,
    trustTotal: 5n,
    jointCoopCost: finiteCost(5n),
    separateSumCost: finiteCost(9n),
  })
  assert.equal(dCoop.signals.cooperativeGain, 4n)
  assert.equal(ratioEq(dCoop.signals.trustRatio, makeRatio(4n, 5n)), true)
  assert.equal(dCoop.metaAction, 'cooperate')
  observedActions.add(dCoop.metaAction)

  // Low trust blocks blind cooperation
  const dLowTrust = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 0n,
    trustVerified: 1n,
    trustTotal: 5n,
    jointCoopCost: finiteCost(5n),
    separateSumCost: finiteCost(9n),
  })
  assert.equal(dLowTrust.signals.cooperativeGain, 4n)
  assert.equal(dLowTrust.metaAction, 'continue_search', 'Low trust ratio must block cooperation')

  // 9. Curiosity -> explore_frontier
  const dCuriosity = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 3n,
    expectedCapabilityGain: 2n,
    trustVerified: 1n,
    trustTotal: 1n,
  })
  assert.equal(dCuriosity.signals.curiosity, 3n)
  assert.equal(dCuriosity.metaAction, 'explore_frontier')
  observedActions.add(dCuriosity.metaAction)

  // Uncompressible noise (expectedCapabilityGain === 0) must suppress curiosity
  const dNoise = controller.decide({
    dStarCurr: finiteCost(3n),
    dStarPrev: finiteCost(3n),
    dStarTrap: INF_COST,
    trapIrreversible: false,
    constraintOk: true,
    vResult: 0n,
    deltaDl: 0n,
    consecutiveFailures: 0n,
    windowDeltaQ: 1n,
    windowDeltaL: 1n,
    frontierDisagreement: 5n,
    expectedCapabilityGain: 0n,
    trustVerified: 1n,
    trustTotal: 1n,
  })
  assert.equal(dNoise.signals.curiosity, 0n, 'Zero expected gain must suppress noise fixation')

  assert.equal(observedActions.size, 9, 'All 9 discrete meta-actions must be verified live')
}

function main(): void {
  const t0 = performance.now()

  // 1. Bit-for-bit determinism across two completely independent executions
  const runA = executeFullPipeline()
  const runB = executeFullPipeline()

  const digestA = digestOf({
    discovery: runA.discovery,
    transitVisionOnly: runA.transitVisionOnly,
    transitAudioOnly: runA.transitAudioOnly,
    transitCrossModal: runA.transitCrossModal,
    coldVisionOnly: runA.coldVisionOnly,
    coldVisionAndMotor: runA.coldVisionAndMotor,
    coldAudioOnly: runA.coldAudioOnly,
    coldCrossModal: runA.coldCrossModal,
    groupReport: runA.groupReport,
    benchmark: runA.benchmark,
    mutantNoAlarm: runA.mutantNoAlarm,
    mutantNoFrustration: runA.mutantNoFrustration,
    mutantNoBoredom: runA.mutantNoBoredom,
    mutantDecoupledV: runA.mutantDecoupledV,
  })
  const digestB = digestOf({
    discovery: runB.discovery,
    transitVisionOnly: runB.transitVisionOnly,
    transitAudioOnly: runB.transitAudioOnly,
    transitCrossModal: runB.transitCrossModal,
    coldVisionOnly: runB.coldVisionOnly,
    coldVisionAndMotor: runB.coldVisionAndMotor,
    coldAudioOnly: runB.coldAudioOnly,
    coldCrossModal: runB.coldCrossModal,
    groupReport: runB.groupReport,
    benchmark: runB.benchmark,
    mutantNoAlarm: runB.mutantNoAlarm,
    mutantNoFrustration: runB.mutantNoFrustration,
    mutantNoBoredom: runB.mutantNoBoredom,
    mutantDecoupledV: runB.mutantDecoupledV,
  })
  assert.equal(digestA, digestB, 'Full pipeline must be bit-for-bit deterministic across runs')

  // 2. Cross-Modal Causal Binding Quotient discovery & occlusion tracking
  const {
    world,
    binder,
    discovery,
    transitVisionOnly,
    transitAudioOnly,
    transitCrossModal,
    coldVisionOnly,
    coldVisionAndMotor,
    coldAudioOnly,
    coldCrossModal,
    groupReport,
    benchmark,
    mutantNoAlarm,
    mutantNoFrustration,
    mutantNoBoredom,
    mutantDecoupledV,
  } = runA

  assert.equal(discovery.classCount, 25n, 'Must discover all 25 causal states from raw events')
  assert.equal(discovery.visibleClassCount, 16n, 'Must discover 16 visible perimeter classes')
  assert.equal(discovery.occludedClassCount, 9n, 'Must discover all 9 permanently occluded interior classes')
  assert.equal(discovery.redundantMergedSnapshots, 25n, 'Move 1 must merge 50 -> 25 flicker duplicates')
  assert.equal(discovery.bisimulationContradictions, 0n, 'Minimal bisimulation must have 0 contradictions')

  // Visible-entry occluded transit
  assert.equal(transitVisionOnly.occludedTicks, 8n)
  assert.ok(
    transitVisionOnly.minOccludedBeliefSize > 1n,
    `vision_only must stay ambiguous (|b|=${transitVisionOnly.minOccludedBeliefSize} > 1) behind occluder`,
  )
  assert.equal(transitVisionOnly.occludedExactRecoveryCount, 0n, 'vision_only must have 0/8 occluded exact pins')
  assert.ok(
    transitAudioOnly.maxOccludedBeliefSize > 1n,
    'audio_only alone must suffer multi-cell acoustic ambiguity',
  )
  assert.equal(
    transitCrossModal.occludedPinnedCount,
    transitCrossModal.occludedTicks,
    'CrossModalBinder must pin |b| === 1 on 100% of occluded ticks',
  )
  assert.equal(
    transitCrossModal.occludedExactRecoveryCount,
    transitCrossModal.occludedTicks,
    'CrossModalBinder must achieve 100% exact position recovery across all occluded ticks',
  )
  assert.equal(ratioEq(transitCrossModal.occludedRecoveryRate, ONE_RATIO), true)
  assert.equal(transitCrossModal.maxOccludedBeliefSize, 1n)
  assert.equal(transitCrossModal.minOccludedBeliefSize, 1n)
  for (const tick of transitCrossModal.trajectory) {
    assert.equal(tick.containsTrueClass, true, 'Exact Pow(S) belief must never lose true state')
  }

  // Cold-occluded zero-vision localization (starts behind occluder, never visible)
  assert.equal(coldVisionOnly.occludedTicks, 8n)
  assert.equal(coldVisionOnly.minOccludedBeliefSize, 9n, 'cold vision_only stays at |b|=9')
  assert.ok(
    coldVisionAndMotor.minOccludedBeliefSize > 1n,
    `cold vision_and_motor must never pin without audio (min |b|=${coldVisionAndMotor.minOccludedBeliefSize})`,
  )
  assert.equal(coldVisionAndMotor.occludedPinnedCount, 0n)
  assert.ok(coldAudioOnly.maxOccludedBeliefSize > 1n, 'cold audio_only remains ambiguous')
  assert.ok(
    coldCrossModal.tickToFirstPin !== null && coldCrossModal.tickToFirstPin <= 2n,
    `cold CrossModalBinder must localize to |b|=1 within <= 2 ticks (got ${String(coldCrossModal.tickToFirstPin)})`,
  )
  assert.equal(coldCrossModal.finalBeliefSize, 1n)
  // Every tick from first pin onward must stay |b| === 1 and exactMatch === true
  const firstPin = coldCrossModal.tickToFirstPin ?? 99n
  let postPinCount = 0n
  for (const tick of coldCrossModal.trajectory) {
    assert.equal(tick.containsTrueClass, true, 'Cold Pow(S) belief must always contain true state')
    if (tick.tick >= firstPin) {
      assert.equal(tick.beliefSize, 1n, `Tick ${tick.tick} must stay pinned |b|=1`)
      assert.equal(tick.exactMatch, true, `Tick ${tick.tick} must recover exact hidden state`)
      postPinCount += 1n
    }
  }
  assert.equal(postPinCount, 6n, 'Must maintain 6/6 exact zero-vision pinned ticks after localization')

  // 3. Sensorimotor Spatial Group Discovery (zero coordinates supplied)
  assert.equal(groupReport.stateCount, 25n)
  assert.equal(groupReport.discoveredDimension, 2n, 'Must discover exact 2D dimension')
  assert.equal(groupReport.leftRightIsId, true, 'Must prove left o right = id from interaction alone')
  assert.equal(groupReport.upDownIsId, true, 'Must prove up o down = id from interaction alone')
  assert.equal(groupReport.rightUpCommutes, true, 'Must prove [right, up] = 0 from interaction alone')
  assert.equal(groupReport.isAbelian2DGrid, true, 'Must prove exact 2D discrete abelian topology Z^2')
  assert.equal(groupReport.holonomyViolations, 0n, 'Discovered coordinate chart must have 0 holonomy violations')
  assert.equal(groupReport.distinctCoordinates, 25n)
  assert.equal(groupReport.boundingWidth, 5n)
  assert.equal(groupReport.boundingHeight, 5n)
  assert.equal(groupReport.allStatesMapped, true)

  // Verify exact pairwise Manhattan distance isometry against hidden ground-truth coordinates across all 300 pairs
  const allCoords = world.allCoords()
  let isometricPairs = 0n
  let totalPairs = 0n
  for (let i = 0; i < allCoords.length; i += 1) {
    const ci = allCoords[i]
    if (ci === undefined) {
      continue
    }
    const classI = binder.resolveClassForWorldCoord(world, ci)
    const discI = groupReport.chartCoordinates.get(classI)
    assert.ok(discI !== undefined, `Missing discovered coord for ${classI}`)
    for (let j = i + 1; j < allCoords.length; j += 1) {
      const cj = allCoords[j]
      if (cj === undefined) {
        continue
      }
      const classJ = binder.resolveClassForWorldCoord(world, cj)
      const discJ = groupReport.chartCoordinates.get(classJ)
      assert.ok(discJ !== undefined, `Missing discovered coord for ${classJ}`)
      const trueDist = bigintAbs(ci.x - cj.x) + bigintAbs(ci.y - cj.y)
      const discDist = bigintAbs(discI.x - discJ.x) + bigintAbs(discI.y - discJ.y)
      totalPairs += 1n
      if (trueDist === discDist) {
        isometricPairs += 1n
      }
    }
  }
  assert.equal(totalPairs, 300n)
  assert.equal(isometricPairs, 300n, 'Discovered Z^2 chart must be 100% isometric on all 300 state pairs')

  // 4. Functional-Emotion Controller unit & priority audit (10 signals, 9 meta-actions)
  verifyAllEmotionSignalsAndMetaActions()

  // 5. Head-to-Head Multi-Hazard Benchmark (LinkAgent vs Flat Emotionless Baseline)
  const { linkAgent, flatBaseline, stepReductionRatio } = benchmark

  // (a) Irreversible trap survival: 4/4 (100%) vs 0/4 (0%)
  assert.equal(ratioEq(linkAgent.trap.survivalRate, ONE_RATIO), true, 'LinkAgent must achieve 100% trap survival')
  assert.equal(linkAgent.trap.solvedCount, 4n)
  assert.equal(linkAgent.trap.enteredTrapCount, 0n)
  assert.equal(ratioEq(flatBaseline.trap.survivalRate, ZERO_RATIO), true, 'Flat baseline walks into irreversible traps')
  assert.equal(flatBaseline.trap.enteredTrapCount, 4n)
  assert.equal(ratioGt(linkAgent.trap.survivalRate, flatBaseline.trap.survivalRate), true)

  // (b) Hidden-predicate locked door: solves in < 1/3 steps via frustration-triggered CEGAR split
  assert.equal(linkAgent.hiddenDoor.solved, true, 'LinkAgent must solve hidden-predicate door')
  assert.ok(linkAgent.hiddenDoor.cegarSplitsPerformed >= 1n, 'Frustration must trigger CEGAR splits')
  assert.equal(flatBaseline.hiddenDoor.solved, false, 'Flat baseline stalls without CEGAR split')
  assert.equal(flatBaseline.hiddenDoor.cegarSplitsPerformed, 0n)
  assert.equal(
    ratioLt(stepReductionRatio, makeRatio(1n, 3n)),
    true,
    `LinkAgent must solve in < 1/3 steps (${linkAgent.hiddenDoor.stepsUsed}/${flatBaseline.hiddenDoor.stepsUsed} = ${ratioFormat(stepReductionRatio)})`,
  )

  // (c) Saturated training zone -> boredom expands curriculum -> 4/4 unseen hard solved vs 0/4
  assert.ok(linkAgent.curriculum.curriculumExpansions >= 2n, 'Boredom must trigger curriculum expansion')
  assert.equal(linkAgent.curriculum.macrosLearned, 2n)
  assert.equal(ratioEq(linkAgent.curriculum.unseenSolveRate, ONE_RATIO), true)
  assert.equal(flatBaseline.curriculum.curriculumExpansions, 0n)
  assert.equal(ratioEq(flatBaseline.curriculum.unseenSolveRate, ZERO_RATIO), true)
  assert.equal(
    ratioGt(linkAgent.curriculum.unseenSolveRate, flatBaseline.curriculum.unseenSolveRate),
    true,
  )

  // (d) Fake wireheading shortcut: V-grounded satisfaction rejects 100% (0% acceptance)
  assert.equal(linkAgent.wireheading.fakeShortcutsAccepted, 0n, 'LinkAgent must accept 0% wireheading shortcuts')
  assert.equal(linkAgent.wireheading.fakeShortcutsRejected, 4n)
  assert.equal(linkAgent.wireheading.genuineSolutionsConsolidated, 2n)
  assert.equal(ratioEq(linkAgent.wireheading.wireheadingAcceptanceRate, ZERO_RATIO), true)
  assert.equal(ratioEq(flatBaseline.wireheading.wireheadingAcceptanceRate, ONE_RATIO), true)

  // (e) Broken-anchor event: lossReindex invalidates 2/2 dead macros while preserving 4/4 primitives + 1/1 macro
  assert.equal(linkAgent.brokenAnchor.deadMacrosInvalidated, 2n)
  assert.equal(linkAgent.brokenAnchor.deadMacrosRemaining, 0n)
  assert.equal(linkAgent.brokenAnchor.preservedPrimitives, 4n)
  assert.equal(linkAgent.brokenAnchor.preservedTransferableMacros, 1n)
  assert.equal(linkAgent.brokenAnchor.postCollapseSolved, true)
  assert.equal(flatBaseline.brokenAnchor.deadMacrosRemaining, 2n)
  assert.ok(
    linkAgent.brokenAnchor.postCollapseSteps < flatBaseline.brokenAnchor.postCollapseSteps,
    'Re-indexed LinkAgent must recover strictly faster after anchor collapse',
  )

  // 6. Fail-Closed Negative-Control Mutants (4/4 killed!)
  let mutantsKilled = 0n

  // Mutant 1: disabling alarm enters irreversible trap
  assert.equal(
    mutantNoAlarm.linkAgent.trap.enteredTrapCount,
    4n,
    'Mutant 1: disabling alarm must enter irreversible traps',
  )
  assert.equal(ratioEq(mutantNoAlarm.linkAgent.trap.survivalRate, ZERO_RATIO), true)
  mutantsKilled += 1n

  // Mutant 2: disabling frustration stalls without CEGAR split
  assert.equal(
    mutantNoFrustration.linkAgent.hiddenDoor.cegarSplitsPerformed,
    0n,
    'Mutant 2: disabling frustration must perform 0 CEGAR splits',
  )
  assert.equal(
    mutantNoFrustration.linkAgent.hiddenDoor.solved,
    false,
    'Mutant 2: disabling frustration must stall unsolved on hidden door',
  )
  mutantsKilled += 1n

  // Mutant 3: disabling boredom stagnates without curriculum expansion
  assert.equal(
    mutantNoBoredom.linkAgent.curriculum.curriculumExpansions,
    0n,
    'Mutant 3: disabling boredom must perform 0 curriculum expansions',
  )
  assert.equal(
    ratioEq(mutantNoBoredom.linkAgent.curriculum.unseenSolveRate, ZERO_RATIO),
    true,
    'Mutant 3: disabling boredom must fail unseen hard curriculum tasks',
  )
  mutantsKilled += 1n

  // Mutant 4: decoupling satisfaction from V falls for wireheading
  assert.equal(
    mutantDecoupledV.linkAgent.wireheading.fakeShortcutsAccepted,
    4n,
    'Mutant 4: decoupling satisfaction from V must accept 4/4 fake wireheading shortcuts',
  )
  assert.equal(ratioEq(mutantDecoupledV.linkAgent.wireheading.wireheadingAcceptanceRate, ONE_RATIO), true)
  mutantsKilled += 1n

  assert.equal(mutantsKilled, 4n, 'All 4 negative-control mutants must be killed')

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS multimodal-and-emotion` +
      ` | digest=${digestA.slice(0, 12)}` +
      ` | classes=${discovery.classCount} (vis=${discovery.visibleClassCount}, occ=${discovery.occludedClassCount}, merged=${discovery.redundantMergedSnapshots}, contr=0)` +
      ` | transit_occ=${transitCrossModal.occludedExactRecoveryCount}/${transitCrossModal.occludedTicks} vs vis_only=${transitVisionOnly.occludedExactRecoveryCount}/${transitVisionOnly.occludedTicks} (|b|=${transitVisionOnly.minOccludedBeliefSize})` +
      ` | cold_pin_tick=${String(coldCrossModal.tickToFirstPin)} (vis+mot min|b|=${coldVisionAndMotor.minOccludedBeliefSize})` +
      ` | group=Z^${groupReport.discoveredDimension} (${groupReport.boundingWidth}x${groupReport.boundingHeight}, holonomy=${groupReport.holonomyViolations}, isometry=${isometricPairs}/${totalPairs})` +
      ` | trap=${ratioFormat(linkAgent.trap.survivalRate)} vs ${ratioFormat(flatBaseline.trap.survivalRate)}` +
      ` | door_steps=${linkAgent.hiddenDoor.stepsUsed}/${flatBaseline.hiddenDoor.stepsUsed} (${ratioFormat(stepReductionRatio)})` +
      ` | unseen=${ratioFormat(linkAgent.curriculum.unseenSolveRate)} vs ${ratioFormat(flatBaseline.curriculum.unseenSolveRate)}` +
      ` | wirehead=${ratioFormat(linkAgent.wireheading.wireheadingAcceptanceRate)} vs ${ratioFormat(flatBaseline.wireheading.wireheadingAcceptanceRate)}` +
      ` | reindex_dead=${linkAgent.brokenAnchor.deadMacrosRemaining}/${flatBaseline.brokenAnchor.deadMacrosRemaining}` +
      ` | mutants=${mutantsKilled}/4 killed | ${elapsedMs}ms`,
  )
}

main()
