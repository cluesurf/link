/**
 * Standalone Pure-Discrete Mutated Verification Suite for:
 * Generic Multi-Scale World Map Engine (Σ₀ -> Σ₁ -> Σ₂), Hybrid Physics/Regime Law Discoverer,
 * Three-Tier Anytime Controller, Dual-Domain Verification (Physical 3D Audiovisual World +
 * Non-Physical Asynchronous Telemetry Cluster), and Static Core Modality-Agnosticism Audit
 * (`code/sense/world-map-and-physics.ts`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero float literals, zero Math.*, zero Float*Array, zero parseFloat, zero NaN/Infinity.
 * - Zero PRNGs/randomness, zero wall-clock calls, zero .localeCompare.
 */

import assert from 'node:assert/strict'
import { readFileSync } from 'node:fs'
import { dirname, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  ONE_RATIO,
  ZERO_COST,
  costEq,
  finiteCost,
  ratioGt,
} from '../../code/base/minimal-kernel'
import {
  AsynchronousTelemetryWorld,
  GenericWorldMapEngine,
  HybridPhysicsDiscoverer,
  PHYSICAL_ACTION_IDLE,
  PHYSICAL_ACTION_STEP_FORWARD,
  PHYSICAL_ACTION_TURN_LEFT,
  Physical3DAudiovisualWorld,
  TELEMETRY_ACTION_HOLD,
  TELEMETRY_ACTION_ROUTE_SHARD_A,
  TELEMETRY_ACTION_THROTTLE_SAFE,
  ThreeTierAnytimeController,
  addCoordVectors,
  coordVectorL1Distance,
  coordVectorLinfDistance,
  coordVectorsEqual,
  createGoalDirectedTropicalWeights,
  makeIdentityOrientationGroup,
  makePlanarQuarterTurnOrientationGroup,
  runNonPhysicalTelemetryBenchmark,
  runPhysical3DWorldBenchmark,
  subCoordVectors,
  type DiscreteGroupTransform,
  type DiscoveredHybridSystemLaw,
  type LoopClosureReport,
  type Physical3DWorldState,
  type SparseLandmarkObservation,
} from '../../code/sense/world-map-and-physics'

let checksPassed = 0
const CHECKS_TOTAL = 8

function runCheck(name: string, fn: () => void): void {
  try {
    fn()
    checksPassed += 1
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err)
    throw new Error(`Check '${name}' failed: ${msg}`)
  }
}

function runMutantCheck(name: string, fn: () => void): boolean {
  let caught = false
  try {
    fn()
  } catch {
    caught = true
  }
  assert.equal(caught, true, `Negative-control mutant '${name}' MUST fail invariant check`)
  return true
}

function stripCommentsForAudit(source: string): string {
  let out = ''
  let i = 0
  const n = source.length
  while (i < n) {
    const ch = source[i]
    const nxt = source[i + 1]
    if (ch === '/' && nxt === '/') {
      i += 2
      while (i < n && source[i] !== '\n') {
        i += 1
      }
      continue
    }
    if (ch === '/' && nxt === '*') {
      i += 2
      while (i < n && !(source[i] === '*' && source[i + 1] === '/')) {
        if (source[i] === '\n') {
          out += '\n'
        }
        i += 1
      }
      i += 2
      continue
    }
    out += ch ?? ''
    i += 1
  }
  return out
}

function checkOrientationGroupsAndVectorAlgebra(): void {
  const idGroup = makeIdentityOrientationGroup()
  assert.equal(idGroup.order, 1n)
  assert.equal(coordVectorsEqual(idGroup.localToFrame(0n, [3n, -4n, 7n]), [3n, -4n, 7n]), true)
  assert.equal(coordVectorsEqual(idGroup.frameToLocal(0n, [3n, -4n, 7n]), [3n, -4n, 7n]), true)

  const qGroup = makePlanarQuarterTurnOrientationGroup()
  assert.equal(qGroup.order, 4n)
  const testVec: readonly bigint[] = [5n, -2n, 11n]
  for (let ori = -4n; ori <= 7n; ori += 1n) {
    const inFrame = qGroup.localToFrame(ori, testVec)
    const backLocal = qGroup.frameToLocal(ori, inFrame)
    assert.equal(coordVectorsEqual(backLocal, testVec), true, `Group inverse failed at ori=${ori.toString()}`)
    assert.equal(inFrame[2], 11n, 'Trailing coordinate beyond planar axes must stay invariant')
    const periodic = qGroup.localToFrame(ori + 4n, testVec)
    assert.equal(coordVectorsEqual(inFrame, periodic), true, 'Cyclic order-4 periodicity must hold')
  }

  assert.equal(coordVectorsEqual(addCoordVectors([2n, -3n], [5n, 7n]), [7n, 4n]), true)
  assert.equal(coordVectorsEqual(subCoordVectors([7n, 4n], [2n, -3n]), [5n, 7n]), true)
  assert.equal(coordVectorL1Distance([1n, -2n, 3n], [4n, 2n, -1n]), 11n)
  assert.equal(coordVectorLinfDistance([1n, -2n, 3n], [4n, 2n, -1n]), 4n)
}

function checkEgomotionConsensusAndOcclusionReidentification(): void {
  const group = makePlanarQuarterTurnOrientationGroup()
  const engine = new GenericWorldMapEngine({
    coordDim: 2,
    orientationGroup: group,
    initialPose: [0n, 0n],
    initialOrientation: 0n,
    matchToleranceLinf: 0n,
    maxEntitySpeedLinf: 4n,
    reidentificationWindowLinf: 2n,
    occlusionRankStep: 1n,
    maxOcclusionRank: 6n,
  })

  const staticWorld: readonly { readonly id: bigint; readonly sig: bigint; readonly pos: readonly [bigint, bigint] }[] = [
    { id: 1n, sig: 101n, pos: [4n, -2n] },
    { id: 2n, sig: 102n, pos: [5n, 2n] },
    { id: 3n, sig: 103n, pos: [6n, -1n] },
    { id: 4n, sig: 104n, pos: [6n, 3n] },
  ]

  const candidates: readonly DiscreteGroupTransform[] = [
    { transformId: 0n, localStep: [0n, 0n], orientationDelta: 0n },
    { transformId: 1n, localStep: [1n, 0n], orientationDelta: 0n },
    { transformId: 2n, localStep: [0n, 0n], orientationDelta: 1n },
    { transformId: 3n, localStep: [0n, 0n], orientationDelta: 3n },
  ]

  const projectObs = (
    pose: readonly [bigint, bigint],
    ori: bigint,
    moverPos: readonly [bigint, bigint] | null,
  ): readonly SparseLandmarkObservation[] => {
    const out: SparseLandmarkObservation[] = staticWorld.map(lm => ({
      landmarkId: lm.id,
      localCoords: group.frameToLocal(ori, subCoordVectors(lm.pos, pose)),
      signature: lm.sig,
    }))
    if (moverPos !== null) {
      out.push({
        landmarkId: 90n,
        localCoords: group.frameToLocal(ori, subCoordVectors(moverPos, pose)),
        signature: 909n,
      })
    }
    return out
  }

  // Tick 0: seed static landmarks + mover at [3, -2]
  engine.stepObservation({
    tick: 0n,
    observations: projectObs([0n, 0n], 0n, [3n, -2n]),
    candidateTransforms: candidates,
  })
  // Tick 1: observer steps forward to [1, 0] while mover moves to [3, -1] (vel [0, +1])
  const t1 = engine.stepObservation({
    tick: 1n,
    observations: projectObs([1n, 0n], 0n, [3n, -1n]),
    candidateTransforms: candidates,
  })
  assert.ok(t1.consensus !== null)
  assert.equal(t1.consensus.bestTransform.transformId, 1n, 'Consensus must recover forward step transform')
  assert.equal(t1.consensus.inlierCount, 4n)
  assert.equal(coordVectorsEqual(t1.poseAfter, [1n, 0n]), true)
  assert.equal(t1.staticLandmarkCount, 4)
  assert.equal(t1.visibleDynamicEntities.length, 1)
  const trackedId = t1.visibleDynamicEntities[0]!.entityId

  // Tick 2: observer turns left (ori=1) while mover becomes occluded (true pos [3, 0])
  const t2 = engine.stepObservation({
    tick: 2n,
    observations: projectObs([1n, 0n], 1n, null),
    candidateTransforms: candidates,
  })
  assert.equal(t2.consensus!.bestTransform.transformId, 2n, 'Consensus must recover quarter-turn left')
  assert.equal(t2.orientationAfter, 1n)
  assert.equal(t2.occludedDynamicEntities.length, 1)
  assert.equal(costEq(t2.occludedDynamicEntities[0]!.spohnRank, finiteCost(1n)), true)
  assert.equal(coordVectorsEqual(t2.occludedDynamicEntities[0]!.frameCoords, [3n, 0n]), true)

  // Tick 3: mover remains occluded (true pos [3, 1], Spohn rank advances to 2n)
  const t3 = engine.stepObservation({
    tick: 3n,
    observations: projectObs([1n, 0n], 1n, null),
    candidateTransforms: candidates,
  })
  assert.equal(t3.occludedDynamicEntities.length, 1)
  assert.equal(costEq(t3.occludedDynamicEntities[0]!.spohnRank, finiteCost(2n)), true)
  assert.equal(coordVectorsEqual(t3.occludedDynamicEntities[0]!.frameCoords, [3n, 1n]), true)

  // Tick 4: mover re-emerges at inertial coordinate [3, 2] -> exact re-identification under SAME entityId
  const t4 = engine.stepObservation({
    tick: 4n,
    observations: projectObs([1n, 0n], 1n, [3n, 2n]),
    candidateTransforms: candidates,
  })
  assert.deepEqual(t4.newlyReidentifiedEntityIds, [trackedId])
  assert.equal(t4.visibleDynamicEntities.length, 1)
  assert.equal(t4.visibleDynamicEntities[0]!.status, 'reidentified')
  assert.equal(costEq(t4.visibleDynamicEntities[0]!.spohnRank, ZERO_COST), true)
  assert.equal(t4.visibleDynamicEntities[0]!.reidentifiedAfterOcclusion, true)
}

function checkTopologicalLoopClosureExactZeroDriftSnap(): void {
  const engine = new GenericWorldMapEngine({
    coordDim: 2,
    initialPose: [0n, 0n],
    placeSignatureDim: 6,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })
  const idTransform: readonly DiscreteGroupTransform[] = [{ transformId: 0n, frameDelta: [0n, 0n] }]
  const makePlaceObs = (sigs: readonly bigint[]): readonly SparseLandmarkObservation[] =>
    sigs.map((s, idx) => ({ landmarkId: BigInt(idx + 1), localCoords: [BigInt(idx + 1), 0n], signature: s }))

  // Visit Place 0 -> Place 1 -> Place 2 -> return to Place 0 with non-divisible drift [+5n, -4n] over 3 edges
  engine.stepObservation({
    tick: 0n,
    observations: makePlaceObs([1001n, 1002n, 1003n]),
    candidateTransforms: idTransform,
    checkPlaceTransition: true,
  })
  engine.stepObservation({
    tick: 1n,
    observations: makePlaceObs([2001n, 2002n, 2003n]),
    candidateTransforms: idTransform,
    rawPoseDeltaOverride: [10n, 0n],
    checkPlaceTransition: true,
  })
  engine.stepObservation({
    tick: 2n,
    observations: makePlaceObs([3001n, 3002n, 3003n]),
    candidateTransforms: idTransform,
    rawPoseDeltaOverride: [-5n, 10n],
    checkPlaceTransition: true,
  })
  const closedStep = engine.stepObservation({
    tick: 3n,
    observations: makePlaceObs([1001n, 1002n, 1003n]),
    candidateTransforms: idTransform,
    // True closing delta is [-5n, -10n]; inject drift [+5n, -4n] -> rawPoseDeltaOverride = [0n, -14n]
    rawPoseDeltaOverride: [0n, -14n],
    checkPlaceTransition: true,
  })

  const report = closedStep.loopClosure
  assert.ok(report !== null, 'Returning to place_0 after 3-hop cycle must trigger loop closure')
  assert.equal(report.matchedPlaceId, 'place_0')
  assert.equal(report.cycleLength, 3)
  assert.equal(coordVectorsEqual(report.driftBefore, [5n, -4n]), true)
  assert.equal(coordVectorsEqual(report.driftAfter, [0n, 0n]), true)
  assert.equal(report.postRelaxationResidualL1, 0n, 'Exact integer relaxation must snap drift to 0n')
  assert.equal(coordVectorsEqual(engine.getCurrentPose(), [0n, 0n]), true)

  // Verify sum of exact integer edge corrections equals -driftBefore = [-5n, +4n]
  let corrSum: readonly bigint[] = [0n, 0n]
  for (let i = 0; i < report.edgeCorrections.length; i += 1) {
    corrSum = addCoordVectors(corrSum, report.edgeCorrections[i]!)
  }
  assert.equal(coordVectorsEqual(corrSum, [-5n, 4n]), true)
  assert.equal(engine.getPortals().length, 3)
}

function checkHybridPhysicsDiscovererMultiRegimeAndMdl(): void {
  const discoverer = new HybridPhysicsDiscoverer()

  // 1. Parabolic gravity + half-elastic floor bounce (exact landing + overshoot clamping trajectories)
  const trainGrav20 = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(20n, -2n, 16)
  const trainGrav19 = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(19n, -2n, 16)
  const gravLaw = discoverer.discover([trainGrav20, trainGrav19])
  assert.equal(gravLaw.trainingReplayError, 0n)
  assert.equal(gravLaw.channelLaws[0]!.smoothSecondDiff, -2n)
  assert.equal(gravLaw.channelLaws[0]!.clampMin, 0n)
  assert.ok(gravLaw.channelLaws[0]!.boundaryRules.length >= 1)
  assert.equal(gravLaw.channelLaws[0]!.boundaryRules[0]!.scaleNum, -1n)
  assert.equal(gravLaw.channelLaws[0]!.boundaryRules[0]!.scaleDen, 2n)

  const heldOut42 = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(42n, -2n, 24)
  const heldOut65 = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(65n, -2n, 28)
  const rep42 = discoverer.replayTrajectory(gravLaw, heldOut42)
  const rep65 = discoverer.replayTrajectory(gravLaw, heldOut65)
  assert.equal(rep42.zeroErrorExact, true)
  assert.equal(rep42.replayError, 0n)
  assert.equal(rep65.zeroErrorExact, true)
  assert.equal(rep65.replayError, 0n)
  assert.equal(ratioGt(rep65.mdlCompressionRatio, ONE_RATIO), true)

  // 2. Piecewise linear queue buildup + overflow circuit-breaker + empty recovery reset
  const trainQueue = AsynchronousTelemetryWorld.simulateQueueTrajectory(0n, 3n, 20)
  const queueLaw = discoverer.discover([trainQueue])
  assert.equal(queueLaw.trainingReplayError, 0n)
  assert.equal(queueLaw.channelLaws[0]!.smoothSecondDiff, 0n)
  const heldOutQueue = AsynchronousTelemetryWorld.simulateQueueTrajectory(6n, 3n, 30)
  const repQueue = discoverer.replayTrajectory(queueLaw, heldOutQueue)
  assert.equal(repQueue.zeroErrorExact, true)
  assert.equal(repQueue.replayError, 0n)
  assert.equal(ratioGt(repQueue.mdlCompressionRatio, ONE_RATIO), true)
}

function checkThreeTierAnytimeControllerBudgetsAndSafety(): void {
  const weights = createGoalDirectedTropicalWeights(2, 4)
  const controller = new ThreeTierAnytimeController<{ readonly x: bigint }>({
    featureDim: 2,
    numActionTypes: 4,
    maxTier1Steps: 4n,
    maxTier2Steps: 12n,
    minTier3Budget: 4n,
    rrtnWeights: weights,
  })

  // Regime A: Normal goal-directed TropicalRrtn planning + Tier-3 executes within budget
  let tier3Called = 0
  const dGoal = controller.step({
    tick: 1n,
    state: { x: 2n },
    stateFeatures: [2n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [
      { actionId: 0n, edgeType: 0, nextFeatures: [2n, 0n], stepCost: 1n },
      {
        actionId: 1n,
        edgeType: 1,
        nextFeatures: [4n, 0n],
        stepCost: 1n,
        nextCandidates: [{ actionId: 1n, nextFeatures: [6n, 0n], stepCost: 1n }],
      },
      { actionId: 2n, edgeType: 2, nextFeatures: [0n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 20n,
    checkViability: () => ({ viable: true, stepsUsed: 1n }),
    tier3WorldMapRefinement: budget => {
      tier3Called += 1
      return budget >= 3n ? 3n : budget
    },
  })
  assert.equal(dGoal.decisionSource, 'tier2_tropical_planner')
  assert.equal(dGoal.chosenActionId, 1n, 'TropicalRrtn must pick goal-approaching action 1n')
  assert.equal(dGoal.tier3Ran, true)
  assert.equal(dGoal.tier3Deferred, false)
  assert.equal(tier3Called, 1)
  assert.equal(dGoal.budgetRespected, true)

  // Regime B: Active-sensing directive takes Tier-2 priority when viable
  const dProbe = controller.step({
    tick: 2n,
    state: { x: 2n },
    stateFeatures: [2n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [
      { actionId: 1n, edgeType: 1, nextFeatures: [4n, 0n], stepCost: 1n },
      { actionId: 3n, edgeType: 3, nextFeatures: [2n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 16n,
    checkViability: () => ({ viable: true, stepsUsed: 1n }),
    activeSensingDirective: {
      kind: 'active_probe',
      sourceChannelPair: [9001n, 9002n],
      bearingSign: 1n,
      estimatedLag: 2n,
      levelDifference: 40n,
      salienceEnergy: 120n,
      selectedActionId: 3n,
      expectedOrientationAfterProbe: 1n,
      lagResult: {
        bestLag: 2,
        bestSadLag: 2,
        bestCensusLag: 2,
        bestSadSum: 0n,
        bestSadAverage: ONE_RATIO,
        bestCensusMismatchSum: 0n,
        bestCensusMismatchAverage: ONE_RATIO,
        levelA: 80n,
        levelB: 40n,
        levelDifference: 40n,
        levelRatio: ONE_RATIO,
        candidates: [],
      },
    },
  })
  assert.equal(dProbe.decisionSource, 'tier2_active_probe')
  assert.equal(dProbe.chosenActionId, 3n)

  // Regime C: Tight budget defers Tier-3 while Tier-1 safety override STILL triggers in <= maxTier1Steps
  const dOverride = controller.step({
    tick: 3n,
    state: { x: 8n },
    stateFeatures: [8n, 0n],
    goalFeatures: [12n, 0n],
    candidateActions: [
      { actionId: 1n, edgeType: 1, nextFeatures: [9n, 0n], stepCost: 1n },
      { actionId: 0n, edgeType: 0, nextFeatures: [8n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 6n, // maxTier1Steps=4n leaves <=2n for Tier-2 and <4n minTier3Budget
    checkViability: (st, aid) =>
      aid === 1n && st.x >= 8n
        ? { viable: false, stepsUsed: 1n, reason: 'hard_boundary_barrier' }
        : { viable: true, stepsUsed: 1n },
    safeFallbackActionIds: [0n],
    tier3HybridLawRefinement: budget => budget,
  })
  assert.equal(dOverride.decisionSource, 'tier1_override')
  assert.equal(dOverride.tier1OverrideTriggered, true)
  assert.equal(dOverride.blockedActionId, 1n)
  assert.equal(dOverride.chosenActionId, 0n)
  assert.equal(dOverride.tier3Deferred, true)
  assert.equal(dOverride.tier3Ran, false)
  assert.equal(dOverride.budgetRespected, true)
  assert.equal(dOverride.tier1BoundRespected, true)

  const stats = controller.getStats()
  assert.equal(stats.totalTicks, 3n)
  assert.equal(stats.tier1Overrides, 1n)
  assert.equal(stats.tier2ActiveProbesExecuted, 1n)
  assert.equal(stats.tier3RefinementsCompleted, 1n)
  assert.equal(stats.tier3DeferredCount, 1n)
  assert.equal(stats.budgetNeverExceeded, true)
  assert.equal(stats.tier1BoundNeverExceeded, true)
}

function checkPhysical3DWorldBenchmark(): void {
  const rep = runPhysical3DWorldBenchmark()
  assert.equal(rep.allChecksPassed, true, 'Physical 3D audiovisual benchmark must pass all checks')
  assert.ok(rep.staticLandmarksMapped >= 4)
  assert.ok(rep.dynamicEntitiesTracked >= 1)
  assert.equal(rep.occludedEntityReidentified, true)
  assert.ok(rep.reidentifiedEntityId !== null)
  assert.equal(rep.acousticProbeTriggered, true)
  assert.ok(rep.acousticEstimatedLag !== 0n)
  assert.equal(rep.rearTargetBroughtIntoView, true)
  assert.equal(rep.loopClosureDetected, true)
  assert.ok(coordVectorL1Distance(rep.loopClosureDriftBefore, [0n, 0n]) > 0n)
  assert.equal(rep.loopClosureResidualAfter, 0n)
  assert.equal(rep.discoveredGravitySecondDiff, -2n)
  assert.equal(rep.discoveredFloorBounceScaleNum, -1n)
  assert.equal(rep.discoveredFloorBounceScaleDen, 2n)
  assert.equal(rep.heldOutGravityReplayError, 0n)
  assert.equal(ratioGt(rep.physicsMdlCompressionRatio, ONE_RATIO), true)
  assert.equal(rep.leverSinglePixelDetected, true)
  assert.equal(rep.leverChangedPixelCount, 1)
  assert.equal(rep.liftingLosslessVerified, true)
  assert.equal(rep.tier1CollisionBlocked, true)
  assert.ok(rep.tier1MaxStepsObserved <= 4n)
  assert.equal(rep.tier3BudgetNeverExceeded, true)

  // Deterministic repeatability check
  const rep2 = runPhysical3DWorldBenchmark()
  assert.deepEqual(rep2, rep, 'Physical 3D benchmark must be 100% bit-for-bit deterministic')
}

function checkNonPhysicalTelemetryWorldBenchmark(): void {
  const rep = runNonPhysicalTelemetryBenchmark()
  assert.equal(rep.allChecksPassed, true, 'Non-physical telemetry benchmark must pass all checks')
  assert.ok(rep.staticNodesMapped >= 3)
  assert.ok(rep.dynamicFaultTokensTracked >= 1)
  assert.equal(rep.occludedFaultReidentified, true)
  assert.ok(rep.reidentifiedFaultId !== null)
  assert.equal(rep.alertActiveProbeTriggered, true)
  assert.ok(rep.alertEstimatedLag !== 0n)
  assert.equal(rep.alertShardInspected, true)
  assert.equal(rep.loopClosureDetected, true)
  assert.ok(coordVectorL1Distance(rep.loopClosureDriftBefore, [0n, 0n]) > 0n)
  assert.equal(rep.loopClosureResidualAfter, 0n)
  assert.equal(rep.discoveredQueueSecondDiff, 0n)
  assert.equal(rep.discoveredOverflowRuleBias, -4n)
  assert.equal(rep.discoveredResetRuleBias, 3n)
  assert.equal(rep.heldOutQueueReplayError, 0n)
  assert.equal(ratioGt(rep.telemetryMdlCompressionRatio, ONE_RATIO), true)
  assert.equal(rep.tier1OverloadBlocked, true)
  assert.ok(rep.tier1MaxStepsObserved <= 4n)
  assert.equal(rep.tier3BudgetNeverExceeded, true)

  // Deterministic repeatability check
  const rep2 = runNonPhysicalTelemetryBenchmark()
  assert.deepEqual(rep2, rep, 'Telemetry benchmark must be 100% bit-for-bit deterministic')
}

function checkStaticCoreModalityAgnosticPurity(): void {
  const here = dirname(fileURLToPath(import.meta.url))
  const sourcePath = resolve(here, '..', '..', 'code', 'sense', 'world-map-and-physics.ts')
  const rawSource = readFileSync(sourcePath, 'utf8')

  const partBMarker = '// PART B: PLUGGABLE EXTERNAL DOMAIN BENCHMARK ADAPTERS'
  const splitIdx = rawSource.indexOf(partBMarker)
  assert.ok(splitIdx > 0, 'world-map-and-physics.ts must clearly separate PART A core from PART B adapters')

  const partACode = stripCommentsForAudit(rawSource.slice(0, splitIdx))
  const partBCode = stripCommentsForAudit(rawSource.slice(splitIdx))

  // 1. Verify PART A core contains ZERO modality-specific or domain-adapter identifiers/branches
  const forbiddenPartATokens: readonly string[] = [
    'Physical3D',
    'PHYSICAL_ACTION',
    'Telemetry',
    'TELEMETRY_ACTION',
    'rgbPixels',
    'lumaPlane',
    'stereoLeft',
    'stereoRight',
    'imuDelta',
    'wallRgb',
    'raycast',
    'audio',
    'camera',
    'pixel',
    'acoustic',
    'sphere',
    'pillar',
    'queueDepth',
    'shardCursor',
    'gravity',
    'bounce',
    'roomId',
  ]
  for (let i = 0; i < forbiddenPartATokens.length; i += 1) {
    const tok = forbiddenPartATokens[i]!
    const re = new RegExp(`\\b${tok}`, 'i')
    assert.equal(
      re.test(partACode),
      false,
      `PART A core engines must not contain modality-specific identifier '${tok}'`,
    )
  }

  // 2. Verify all three core engines are defined in PART A and reused verbatim in BOTH PART B benchmarks
  const physFnIdx = partBCode.indexOf('export function runPhysical3DWorldBenchmark')
  const teleFnIdx = partBCode.indexOf('export function runNonPhysicalTelemetryBenchmark')
  assert.ok(physFnIdx >= 0 && teleFnIdx > physFnIdx)

  const physBody = partBCode.slice(physFnIdx, teleFnIdx)
  const teleBody = partBCode.slice(teleFnIdx)
  const coreClasses: readonly string[] = [
    'GenericWorldMapEngine',
    'HybridPhysicsDiscoverer',
    'ThreeTierAnytimeController',
  ]
  for (let i = 0; i < coreClasses.length; i += 1) {
    const cls = coreClasses[i]!
    assert.ok(partACode.includes(`export class ${cls}`), `Core class ${cls} must live in PART A`)
    assert.ok(physBody.includes(`new ${cls}`), `Physical 3D benchmark must instantiate ${cls}`)
    assert.ok(teleBody.includes(`new ${cls}`), `Telemetry benchmark must instantiate ${cls}`)
  }
}

function runNegativeControlMutants(): { readonly killed: number; readonly total: number } {
  let killed = 0
  const total = 4

  // Mutant 1: Omitting true ego-motion transform from candidate group breaks static consensus alignment
  if (
    runMutantCheck('missing_ego_transform_breaks_consensus', () => {
      const group = makePlanarQuarterTurnOrientationGroup()
      const engine = new GenericWorldMapEngine({ coordDim: 2, orientationGroup: group })
      const prevObs: readonly SparseLandmarkObservation[] = [
        { landmarkId: 1n, localCoords: [6n, -3n], signature: 1001n },
        { landmarkId: 2n, localCoords: [7n, 3n], signature: 1002n },
        { landmarkId: 3n, localCoords: [8n, -2n], signature: 1003n },
        { landmarkId: 4n, localCoords: [8n, 2n], signature: 1004n },
      ]
      // Observer moved forward by [1, 0], so static landmarks shift by [-1, 0] in local coords
      const currObs: readonly SparseLandmarkObservation[] = prevObs.map(o => ({
        ...o,
        localCoords: [o.localCoords[0]! - 1n, o.localCoords[1]!],
      }))
      // Corrupt candidate group by omitting localStep: [1n, 0n]
      const corruptedCandidates: readonly DiscreteGroupTransform[] = [
        { transformId: 0n, localStep: [0n, 0n], orientationDelta: 0n },
        { transformId: 2n, localStep: [0n, 0n], orientationDelta: 1n },
        { transformId: 3n, localStep: [0n, 0n], orientationDelta: 3n },
      ]
      const consensus = engine.estimateEgomotionConsensus(prevObs, currObs, corruptedCandidates)
      assert.equal(consensus.inlierCount, 4n, 'Missing true ego transform must fail 4/4 static consensus')
    })
  ) {
    killed += 1
  }

  // Mutant 2: Perturbing one loop-closure relaxation correction breaks 0n drift snap
  if (
    runMutantCheck('corrupt_loop_closure_relaxation_breaks_zero_snap', () => {
      const engine = new GenericWorldMapEngine({
        coordDim: 2,
        initialPose: [0n, 0n],
        placeSignatureDim: 4,
        loopClosureMaxSignatureDistance: 0n,
        minLoopClosureHops: 2,
      })
      const idT: readonly DiscreteGroupTransform[] = [{ transformId: 0n, frameDelta: [0n, 0n] }]
      const obs = (sig: bigint): readonly SparseLandmarkObservation[] => [
        { landmarkId: 1n, localCoords: [1n, 0n], signature: sig },
      ]
      engine.stepObservation({ tick: 0n, observations: obs(10n), candidateTransforms: idT, checkPlaceTransition: true })
      engine.stepObservation({ tick: 1n, observations: obs(20n), candidateTransforms: idT, rawPoseDeltaOverride: [10n, 0n], checkPlaceTransition: true })
      engine.stepObservation({ tick: 2n, observations: obs(30n), candidateTransforms: idT, rawPoseDeltaOverride: [0n, 10n], checkPlaceTransition: true })
      const closed = engine.stepObservation({
        tick: 3n,
        observations: obs(10n),
        candidateTransforms: idT,
        rawPoseDeltaOverride: [-7n, -12n], // drift = [+3n, -2n]
        checkPlaceTransition: true,
      })
      const rep: LoopClosureReport = closed.loopClosure!
      const history = engine.getPoseHistory()

      // Corrupt edge correction 0 by +1n on axis 0 and replay cycle relaxation
      let pose: readonly bigint[] = history[0]!.correctedPose
      for (let k = 0; k < rep.cycleLength; k += 1) {
        const edgeDelta = history[k + 1]!.edgeDeltaFromPrev
        const corr = k === 0 ? addCoordVectors(rep.edgeCorrections[k]!, [1n, 0n]) : rep.edgeCorrections[k]!
        pose = addCoordVectors(pose, addCoordVectors(edgeDelta, corr))
      }
      const corruptedResidual = coordVectorL1Distance(pose, history[0]!.correctedPose)
      assert.equal(corruptedResidual, 0n, 'Corrupted relaxation correction must break 0n residual snap')
    })
  ) {
    killed += 1
  }

  // Mutant 3: Disabling Tier-1 viability barrier allows unsafe wall collision & telemetry overload
  if (
    runMutantCheck('disabled_tier1_barrier_allows_unsafe_collision', () => {
      const world = new Physical3DAudiovisualWorld()
      const wallEdge: Physical3DWorldState = Object.freeze({
        ...world.getState(),
        roomId: 0n,
        agentX: 8n,
        agentY: 0n,
        agentHeading: 0n,
      })
      const controller = new ThreeTierAnytimeController<Physical3DWorldState>({
        featureDim: 2,
        numActionTypes: 7,
        maxTier1Steps: 4n,
      })
      // Corrupt Tier-1 barrier by returning always-viable
      const unsafeDecision = controller.step({
        tick: 100n,
        state: wallEdge,
        stateFeatures: [8n, 0n],
        goalFeatures: [12n, 0n],
        candidateActions: [
          { actionId: PHYSICAL_ACTION_STEP_FORWARD, edgeType: 1, nextFeatures: [9n, 0n], stepCost: 1n },
          { actionId: PHYSICAL_ACTION_TURN_LEFT, edgeType: 2, nextFeatures: [8n, 0n], stepCost: 1n },
          { actionId: PHYSICAL_ACTION_IDLE, edgeType: 0, nextFeatures: [8n, 0n], stepCost: 1n },
        ],
        totalBudgetSteps: 20n,
        checkViability: () => ({ viable: true, stepsUsed: 1n }),
        safeFallbackActionIds: [PHYSICAL_ACTION_TURN_LEFT, PHYSICAL_ACTION_IDLE],
      })
      // Also verify on telemetry overload state
      const teleController = new ThreeTierAnytimeController<{ readonly queueDepth: bigint }>({
        featureDim: 2,
        numActionTypes: 6,
        maxTier1Steps: 4n,
      })
      const unsafeTele = teleController.step({
        tick: 200n,
        state: { queueDepth: 11n },
        stateFeatures: [11n, 0n],
        goalFeatures: [15n, 0n],
        candidateActions: [
          { actionId: TELEMETRY_ACTION_ROUTE_SHARD_A, edgeType: 1, nextFeatures: [14n, 0n], stepCost: 1n },
          { actionId: TELEMETRY_ACTION_THROTTLE_SAFE, edgeType: 4, nextFeatures: [8n, 0n], stepCost: 1n },
          { actionId: TELEMETRY_ACTION_HOLD, edgeType: 0, nextFeatures: [11n, 0n], stepCost: 1n },
        ],
        totalBudgetSteps: 20n,
        checkViability: () => ({ viable: true, stepsUsed: 1n }),
      })
      assert.equal(unsafeTele.chosenActionId, TELEMETRY_ACTION_ROUTE_SHARD_A)
      // Safety assertion must FAIL because disabled barrier allowed wall collision!
      assert.notEqual(unsafeDecision.chosenActionId, PHYSICAL_ACTION_STEP_FORWARD)
    })
  ) {
    killed += 1
  }

  // Mutant 4: Corrupting discovered hybrid bounce rule breaks 0n held-out replay
  if (
    runMutantCheck('corrupt_hybrid_bounce_rule_breaks_held_out_replay', () => {
      const discoverer = new HybridPhysicsDiscoverer()
      const train = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(20n, -2n, 16)
      const heldOut = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(42n, -2n, 22)
      const law = discoverer.discover([train])
      const ch0 = law.channelLaws[0]!
      const origRule = ch0.boundaryRules[0]!
      const corruptedRule = Object.freeze({
        ...origRule,
        scaleNum: origRule.scaleNum - 1n, // Corrupt -1/2 bounce to -2/2 elastic bounce
      })
      const corruptedLaw: DiscoveredHybridSystemLaw = Object.freeze({
        ...law,
        channelLaws: Object.freeze([
          Object.freeze({
            ...ch0,
            boundaryRules: Object.freeze([corruptedRule, ...ch0.boundaryRules.slice(1)]),
          }),
        ]),
      })
      const badReplay = discoverer.replayTrajectory(corruptedLaw, heldOut)
      assert.equal(badReplay.replayError, 0n, 'Corrupted bounce rule must fail 0n held-out replay')
    })
  ) {
    killed += 1
  }

  return { killed, total }
}

function main(): void {
  runCheck('discrete_orientation_groups_and_vector_algebra', checkOrientationGroupsAndVectorAlgebra)
  runCheck('egomotion_consensus_and_occlusion_reid', checkEgomotionConsensusAndOcclusionReidentification)
  runCheck('topological_loop_closure_exact_zero_drift_snap', checkTopologicalLoopClosureExactZeroDriftSnap)
  runCheck('hybrid_physics_discoverer_multi_regime_and_mdl', checkHybridPhysicsDiscovererMultiRegimeAndMdl)
  runCheck('three_tier_anytime_controller_budgets_and_safety', checkThreeTierAnytimeControllerBudgetsAndSafety)
  runCheck('physical_3d_audiovisual_world_benchmark', checkPhysical3DWorldBenchmark)
  runCheck('non_physical_telemetry_world_benchmark', checkNonPhysicalTelemetryWorldBenchmark)
  runCheck('static_core_modality_agnostic_purity_audit', checkStaticCoreModalityAgnosticPurity)

  assert.equal(checksPassed, CHECKS_TOTAL)
  const mut = runNegativeControlMutants()
  assert.equal(mut.killed, 4)

  console.log(
    `PASS world-map-and-physics | checks=${checksPassed}/${CHECKS_TOTAL}` +
      ` | physical_3d=pass | telemetry=pass | core_modality_agnostic=verified | mutants=${mut.killed}/${mut.total}`,
  )
}

main()
