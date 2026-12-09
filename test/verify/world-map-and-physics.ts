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
const CHECKS_TOTAL = 13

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

function checkAdversarialTier1FailClosedAndBudgetBounds(): void {
  const ctrl = new ThreeTierAnytimeController<{ readonly s: number }>({
    featureDim: 2,
    numActionTypes: 3,
    maxTier1Steps: 4n,
  })

  // 1. All candidates unsafe -> fail-closed safe halt, NEVER execute blockedActionId
  const dAllUnsafe = ctrl.step({
    tick: 1n,
    state: { s: 0 },
    stateFeatures: [0n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [
      { actionId: 1n, edgeType: 1, nextFeatures: [5n, 0n], stepCost: 1n },
      { actionId: 2n, edgeType: 2, nextFeatures: [1n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 20n,
    checkViability: (_st, aid) => ({
      viable: false,
      stepsUsed: 1n,
      reason: `unsafe_${aid.toString()}`,
    }),
    safeFallbackActionIds: [2n],
  })
  assert.equal(dAllUnsafe.chosenActionId, null)
  assert.notEqual(dAllUnsafe.chosenActionId, dAllUnsafe.blockedActionId)
  assert.equal(dAllUnsafe.decisionSource, 'tier1_safe_halt')
  assert.equal(dAllUnsafe.safetyStatus, 'all_candidates_unsafe')
  assert.equal(dAllUnsafe.viableActionCertified, false)
  assert.equal(dAllUnsafe.abstained, true)
  assert.equal(dAllUnsafe.allCandidatesUnsafe, true)
  assert.equal(dAllUnsafe.tier1OverrideTriggered, true)
  assert.equal(dAllUnsafe.budgetRespected, true)
  assert.equal(dAllUnsafe.tier1BoundRespected, true)

  // 2. totalBudgetSteps === 0n -> fail-closed without throwing RangeError
  const dZeroBudget = ctrl.step({
    tick: 2n,
    state: { s: 0 },
    stateFeatures: [0n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [{ actionId: 1n, edgeType: 1, nextFeatures: [1n, 0n], stepCost: 1n }],
    totalBudgetSteps: 0n,
    checkViability: () => ({ viable: true, stepsUsed: 1n }),
    tier3WorldMapRefinement: budget => budget,
  })
  assert.equal(dZeroBudget.chosenActionId, null)
  assert.equal(dZeroBudget.tier2ProposedActionId, null)
  assert.equal(dZeroBudget.decisionSource, 'tier1_safe_halt')
  assert.equal(dZeroBudget.safetyStatus, 'budget_exhausted')
  assert.equal(dZeroBudget.abstained, true)
  assert.equal(dZeroBudget.viableActionCertified, false)
  assert.equal(dZeroBudget.tier1BudgetExhausted, true)
  assert.equal(dZeroBudget.totalStepsUsed, 0n)
  assert.equal(dZeroBudget.budgetRespected, true)
  assert.equal(dZeroBudget.tier3Deferred, true)
  assert.equal(dZeroBudget.tier3Ran, false)

  // Negative totalBudgetSteps also fails closed without throwing
  const dNegBudget = ctrl.step({
    tick: 3n,
    state: { s: 0 },
    stateFeatures: [0n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [{ actionId: 1n, edgeType: 1, nextFeatures: [1n, 0n], stepCost: 1n }],
    totalBudgetSteps: -2n,
    checkViability: () => ({ viable: true, stepsUsed: 1n }),
  })
  assert.equal(dNegBudget.chosenActionId, null)
  assert.equal(dNegBudget.abstained, true)
  assert.equal(dNegBudget.decisionSource, 'tier1_safe_halt')

  // 3. Partial budget (0n < totalBudgetSteps < maxTier1Steps) does NOT throw and respects totalBudgetSteps
  const dPartial = ctrl.step({
    tick: 4n,
    state: { s: 0 },
    stateFeatures: [0n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [
      { actionId: 1n, edgeType: 1, nextFeatures: [5n, 0n], stepCost: 1n },
      { actionId: 2n, edgeType: 2, nextFeatures: [1n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 2n,
    checkViability: (_st, aid) => ({ viable: aid === 2n, stepsUsed: 1n }),
    safeFallbackActionIds: [2n],
  })
  assert.equal(dPartial.chosenActionId, 2n)
  assert.equal(dPartial.viableActionCertified, true)
  assert.equal(dPartial.totalStepsUsed <= 2n, true)
  assert.equal(dPartial.budgetRespected, true)
  assert.equal(dPartial.tier1BoundRespected, true)

  // 4. maxTier1Steps === 1n with viable designated fallback -> reserves step to certify fallback 0n
  const ctrl1 = new ThreeTierAnytimeController<{ readonly s: number }>({
    featureDim: 2,
    numActionTypes: 3,
    maxTier1Steps: 1n,
  })
  const dMax1Safe = ctrl1.step({
    tick: 5n,
    state: { s: 0 },
    stateFeatures: [0n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [
      { actionId: 1n, edgeType: 1, nextFeatures: [5n, 0n], stepCost: 1n },
      { actionId: 0n, edgeType: 0, nextFeatures: [0n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 10n,
    checkViability: (_st, aid) => ({
      viable: aid === 0n,
      stepsUsed: 1n,
      reason: aid === 1n ? 'crash' : undefined,
    }),
    safeFallbackActionIds: [0n],
  })
  assert.equal(dMax1Safe.chosenActionId, 0n)
  assert.equal(dMax1Safe.blockedActionId, 1n)
  assert.equal(dMax1Safe.viableActionCertified, true)
  assert.equal(dMax1Safe.decisionSource, 'tier1_override')
  assert.equal(dMax1Safe.tier1StepsUsed, 1n)
  assert.equal(dMax1Safe.tier1BoundRespected, true)

  // 5. maxTier1Steps === 1n with unsafe candidate and no viable fallback -> fail-closed safe halt
  const dMax1Halt = ctrl1.step({
    tick: 6n,
    state: { s: 0 },
    stateFeatures: [0n, 0n],
    goalFeatures: [10n, 0n],
    candidateActions: [
      { actionId: 1n, edgeType: 1, nextFeatures: [5n, 0n], stepCost: 1n },
      { actionId: 0n, edgeType: 0, nextFeatures: [0n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 10n,
    checkViability: () => ({ viable: false, stepsUsed: 1n, reason: 'hazard' }),
    safeFallbackActionIds: [0n],
  })
  assert.equal(dMax1Halt.chosenActionId, null)
  assert.equal(dMax1Halt.decisionSource, 'tier1_safe_halt')
  assert.equal(dMax1Halt.abstained, true)
  assert.equal(dMax1Halt.tier1BudgetExhausted, true)
  assert.equal(dMax1Halt.tier1StepsUsed, 1n)
  assert.equal(dMax1Halt.tier1BoundRespected, true)
}

function checkAdversarialRepeatedFigure8AndNestedLoopClosures(): void {
  const idC: readonly DiscreteGroupTransform[] = [{ transformId: 0n, frameDelta: [0n, 0n] }]
  const mk = (sigs: readonly bigint[]): readonly SparseLandmarkObservation[] =>
    sigs.map((s, i) => ({ landmarkId: BigInt(i + 1), localCoords: [BigInt(i + 1), 0n], signature: s }))

  // 1. Walking the exact same 3-place loop twice (Cycle 1 drift [+5, -4], Cycle 2 ZERO drift)
  const engTwo = new GenericWorldMapEngine({
    coordDim: 2,
    initialPose: [0n, 0n],
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })
  engTwo.stepObservation({ tick: 0n, observations: mk([10n]), candidateTransforms: idC, checkPlaceTransition: true })
  engTwo.stepObservation({ tick: 1n, observations: mk([20n]), candidateTransforms: idC, rawPoseDeltaOverride: [10n, 0n], checkPlaceTransition: true })
  engTwo.stepObservation({ tick: 2n, observations: mk([30n]), candidateTransforms: idC, rawPoseDeltaOverride: [-5n, 10n], checkPlaceTransition: true })
  const lc1 = engTwo.stepObservation({ tick: 3n, observations: mk([10n]), candidateTransforms: idC, rawPoseDeltaOverride: [0n, -14n], checkPlaceTransition: true })
  assert.ok(lc1.loopClosure !== null)
  assert.equal(lc1.loopClosure.postRelaxationResidualL1, 0n)
  assert.equal(coordVectorsEqual(lc1.poseAfter, [0n, 0n]), true)

  engTwo.stepObservation({ tick: 4n, observations: mk([20n]), candidateTransforms: idC, rawPoseDeltaOverride: [10n, 0n], checkPlaceTransition: true })
  engTwo.stepObservation({ tick: 5n, observations: mk([30n]), candidateTransforms: idC, rawPoseDeltaOverride: [-5n, 10n], checkPlaceTransition: true })
  const lc2 = engTwo.stepObservation({ tick: 6n, observations: mk([10n]), candidateTransforms: idC, rawPoseDeltaOverride: [-5n, -10n], checkPlaceTransition: true })
  assert.ok(lc2.loopClosure !== null, 'Cycle 2 return to place_0 must close cleanly')
  assert.equal(coordVectorsEqual(lc2.loopClosure.driftBefore, [0n, 0n]), true)
  assert.equal(coordVectorsEqual(lc2.loopClosure.driftAfter, [0n, 0n]), true)
  assert.equal(lc2.loopClosure.postRelaxationResidualL1, 0n)
  assert.equal(coordVectorsEqual(lc2.poseAfter, [0n, 0n]), true)

  // 2. Figure-8 double loop (A -> B -> C -> A(drift [+5, -4]) -> D -> E -> A(ZERO drift))
  const engFig8 = new GenericWorldMapEngine({
    coordDim: 2,
    initialPose: [0n, 0n],
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })
  engFig8.stepObservation({ tick: 0n, observations: mk([10n]), candidateTransforms: idC, checkPlaceTransition: true })
  engFig8.stepObservation({ tick: 1n, observations: mk([20n]), candidateTransforms: idC, rawPoseDeltaOverride: [10n, 0n], checkPlaceTransition: true })
  engFig8.stepObservation({ tick: 2n, observations: mk([30n]), candidateTransforms: idC, rawPoseDeltaOverride: [-5n, 10n], checkPlaceTransition: true })
  const f1 = engFig8.stepObservation({ tick: 3n, observations: mk([10n]), candidateTransforms: idC, rawPoseDeltaOverride: [0n, -14n], checkPlaceTransition: true })
  assert.ok(f1.loopClosure !== null)
  assert.equal(f1.loopClosure.postRelaxationResidualL1, 0n)

  engFig8.stepObservation({ tick: 4n, observations: mk([40n]), candidateTransforms: idC, rawPoseDeltaOverride: [-10n, 0n], checkPlaceTransition: true })
  engFig8.stepObservation({ tick: 5n, observations: mk([50n]), candidateTransforms: idC, rawPoseDeltaOverride: [5n, -10n], checkPlaceTransition: true })
  const f2 = engFig8.stepObservation({ tick: 6n, observations: mk([10n]), candidateTransforms: idC, rawPoseDeltaOverride: [5n, 10n], checkPlaceTransition: true })
  assert.ok(f2.loopClosure !== null, 'Figure-8 second loop must close cleanly')
  assert.equal(coordVectorsEqual(f2.loopClosure.driftBefore, [0n, 0n]), true)
  assert.equal(coordVectorsEqual(f2.loopClosure.driftAfter, [0n, 0n]), true)
  assert.equal(f2.loopClosure.postRelaxationResidualL1, 0n)
  assert.equal(coordVectorsEqual(f2.poseAfter, [0n, 0n]), true)

  // 3. Nested inner + outer loop (A -> B -> C -> B(drift) -> D -> E -> A(drift))
  const engNested = new GenericWorldMapEngine({
    coordDim: 2,
    initialPose: [0n, 0n],
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })
  engNested.stepObservation({ tick: 0n, observations: mk([10n]), candidateTransforms: idC, checkPlaceTransition: true })
  engNested.stepObservation({ tick: 1n, observations: mk([20n]), candidateTransforms: idC, rawPoseDeltaOverride: [10n, 0n], checkPlaceTransition: true })
  engNested.stepObservation({ tick: 2n, observations: mk([30n]), candidateTransforms: idC, rawPoseDeltaOverride: [0n, 10n], checkPlaceTransition: true })
  const inner = engNested.stepObservation({ tick: 3n, observations: mk([20n]), candidateTransforms: idC, rawPoseDeltaOverride: [2n, -9n], checkPlaceTransition: true })
  assert.ok(inner.loopClosure !== null)
  assert.equal(inner.loopClosure.postRelaxationResidualL1, 0n)

  engNested.stepObservation({ tick: 4n, observations: mk([40n]), candidateTransforms: idC, rawPoseDeltaOverride: [0n, -10n], checkPlaceTransition: true })
  engNested.stepObservation({ tick: 5n, observations: mk([50n]), candidateTransforms: idC, rawPoseDeltaOverride: [-10n, 0n], checkPlaceTransition: true })
  const outer = engNested.stepObservation({ tick: 6n, observations: mk([10n]), candidateTransforms: idC, rawPoseDeltaOverride: [-3n, 12n], checkPlaceTransition: true })
  assert.ok(outer.loopClosure !== null)
  assert.equal(outer.loopClosure.postRelaxationResidualL1, 0n)
  assert.equal(coordVectorsEqual(outer.poseAfter, [0n, 0n]), true)
  const hist = engNested.getPoseHistory()
  assert.equal(
    coordVectorsEqual(hist[1]!.correctedPose, hist[3]!.correctedPose),
    true,
    'Inner closed sub-cycle endpoints must remain rigidly aligned after outer loop relaxation',
  )
}

function checkAdversarialLoopCollisionsAmbiguityAndDynamicHijack(): void {
  const idC: readonly DiscreteGroupTransform[] = [{ transformId: 0n, frameDelta: [0n, 0n] }]
  const mk = (sigs: readonly bigint[], spacing: bigint = 1n): readonly SparseLandmarkObservation[] =>
    sigs.map((s, i) => ({
      landmarkId: BigInt(i + 1),
      localCoords: [BigInt(i + 1) * spacing, 0n],
      signature: s,
    }))

  // 1. overflowSum hash-collision rejection ([1,2,3,100,200] vs [1,2,3,140,160]) + legitimate revisit
  const engCol = new GenericWorldMapEngine({
    coordDim: 2,
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })
  engCol.stepObservation({ tick: 0n, observations: mk([1n, 2n, 3n, 100n, 200n]), candidateTransforms: idC, checkPlaceTransition: true })
  engCol.stepObservation({ tick: 1n, observations: mk([50n, 60n, 70n]), candidateTransforms: idC, rawPoseDeltaOverride: [100n, 0n], checkPlaceTransition: true })
  const colRes = engCol.stepObservation({ tick: 2n, observations: mk([1n, 2n, 3n, 140n, 160n]), candidateTransforms: idC, rawPoseDeltaOverride: [100n, 0n], checkPlaceTransition: true })
  assert.equal(colRes.loopClosure, null, 'overflowSum collision must NEVER trigger false loop closure')
  assert.equal(coordVectorsEqual(colRes.poseAfter, [200n, 0n]), true)

  // Now legitimately return to Place 0 ([1,2,3,100,200]) with small drift [+2, -1]
  const realReturn = engCol.stepObservation({ tick: 3n, observations: mk([1n, 2n, 3n, 100n, 200n]), candidateTransforms: idC, rawPoseDeltaOverride: [-198n, -1n], checkPlaceTransition: true })
  assert.ok(realReturn.loopClosure !== null, 'Exact canonical revisit after collision must still close cleanly')
  assert.equal(realReturn.loopClosure.matchedPlaceId, 'place_0')
  assert.equal(realReturn.loopClosure.postRelaxationResidualL1, 0n)
  assert.equal(coordVectorsEqual(realReturn.poseAfter, [0n, 0n]), true)

  // 2. Fuzzy similar-signature distinct place 1000 units away on straight walk rejected
  const engSim = new GenericWorldMapEngine({
    coordDim: 2,
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 1n,
    minLoopClosureHops: 2,
  })
  engSim.stepObservation({ tick: 0n, observations: mk([1000n, 2000n, 3000n]), candidateTransforms: idC, checkPlaceTransition: true })
  engSim.stepObservation({ tick: 1n, observations: mk([5000n, 6000n, 7000n]), candidateTransforms: idC, rawPoseDeltaOverride: [500n, 0n], checkPlaceTransition: true })
  const simRes = engSim.stepObservation({ tick: 2n, observations: mk([1000n, 2000n, 3001n]), candidateTransforms: idC, rawPoseDeltaOverride: [500n, 0n], checkPlaceTransition: true })
  assert.equal(simRes.loopClosure, null)
  assert.equal(coordVectorsEqual(simRes.poseAfter, [1000n, 0n]), true)

  // 3. k = 2 ambiguity gate rejects equidistant tie without snapping pose
  const engAmb = new GenericWorldMapEngine({
    coordDim: 2,
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 1n,
    loopClosureAmbiguityMargin: 1n,
    minLoopClosureHops: 2,
  })
  engAmb.stepObservation({ tick: 0n, observations: mk([1000n, 2000n, 3000n]), candidateTransforms: idC, checkPlaceTransition: true })
  engAmb.stepObservation({ tick: 1n, observations: mk([5000n, 6000n, 7000n]), candidateTransforms: idC, rawPoseDeltaOverride: [5n, 10n], checkPlaceTransition: true })
  engAmb.stepObservation({ tick: 2n, observations: mk([1000n, 2000n, 3002n]), candidateTransforms: idC, rawPoseDeltaOverride: [5n, -10n], checkPlaceTransition: true })
  engAmb.stepObservation({ tick: 3n, observations: mk([8000n, 9000n, 9500n]), candidateTransforms: idC, rawPoseDeltaOverride: [-5n, 10n], checkPlaceTransition: true })
  const ambRes = engAmb.stepObservation({ tick: 4n, observations: mk([1000n, 2000n, 3001n]), candidateTransforms: idC, rawPoseDeltaOverride: [0n, -10n], checkPlaceTransition: true })
  assert.equal(ambRes.loopClosureAmbiguous, true)
  assert.equal(ambRes.loopClosure, null)
  assert.equal(coordVectorsEqual(ambRes.poseAfter, [5n, 0n]), true)

  // 4. Relative landmark geometry spoof rejected even on identical signature set
  const engGeo = new GenericWorldMapEngine({
    coordDim: 2,
    placeSignatureDim: 4,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })
  engGeo.stepObservation({ tick: 0n, observations: mk([1n, 2n, 3n], 1n), candidateTransforms: idC, checkPlaceTransition: true })
  engGeo.stepObservation({ tick: 1n, observations: mk([50n, 60n, 70n], 1n), candidateTransforms: idC, rawPoseDeltaOverride: [10n, 0n], checkPlaceTransition: true })
  const geoSpoof = engGeo.stepObservation({ tick: 2n, observations: mk([1n, 2n, 3n], 10n), candidateTransforms: idC, rawPoseDeltaOverride: [-9n, 0n], checkPlaceTransition: true })
  assert.equal(geoSpoof.loopClosure, null)
  assert.equal(coordVectorsEqual(geoSpoof.poseAfter, [1n, 0n]), true)

  // 5. Known Σ₁ dynamic movers NEVER hijack Σ₀ egomotion consensus
  const moveCands: readonly DiscreteGroupTransform[] = [
    { transformId: 0n, frameDelta: [0n, 0n] },
    { transformId: 1n, frameDelta: [1n, 0n] },
    { transformId: 2n, frameDelta: [-1n, 0n] },
  ]
  const engHijack = new GenericWorldMapEngine({ coordDim: 2 })
  engHijack.stepObservation({
    tick: 0n,
    observations: [
      { landmarkId: 1n, localCoords: [10n, 0n], signature: 101n },
      { landmarkId: 2n, localCoords: [10n, 2n], signature: 102n },
      { landmarkId: 3n, localCoords: [10n, 4n], signature: 103n },
      { landmarkId: 4n, localCoords: [5n, 0n], signature: 501n },
      { landmarkId: 5n, localCoords: [5n, 2n], signature: 502n },
    ],
    candidateTransforms: moveCands,
  })
  const h1 = engHijack.stepObservation({
    tick: 1n,
    observations: [
      { landmarkId: 1n, localCoords: [10n, 0n], signature: 101n },
      { landmarkId: 2n, localCoords: [10n, 2n], signature: 102n },
      { landmarkId: 3n, localCoords: [10n, 4n], signature: 103n },
      { landmarkId: 4n, localCoords: [4n, 0n], signature: 501n },
      { landmarkId: 5n, localCoords: [4n, 2n], signature: 502n },
    ],
    candidateTransforms: moveCands,
  })
  assert.equal(h1.visibleDynamicEntities.length, 2)
  // Now 2 static landmarks leave view; 2 known movers outnumber 1 remaining static landmark
  const h2 = engHijack.stepObservation({
    tick: 2n,
    observations: [
      { landmarkId: 1n, localCoords: [10n, 0n], signature: 101n },
      { landmarkId: 4n, localCoords: [3n, 0n], signature: 501n },
      { landmarkId: 5n, localCoords: [3n, 2n], signature: 502n },
    ],
    candidateTransforms: moveCands,
  })
  assert.equal(h2.consensus!.bestTransform.transformId, 0n)
  assert.equal(coordVectorsEqual(h2.poseAfter, [0n, 0n]), true)
  assert.equal(h2.visibleDynamicEntities.length, 2)

  // 6. 50/50 consensus tie exposes ambiguous === true and runnerUpInlierCount === 2n
  const engTie = new GenericWorldMapEngine({ coordDim: 2 })
  const tieCons = engTie.estimateEgomotionConsensus(
    [
      { landmarkId: 1n, localCoords: [5n, 0n], signature: 101n },
      { landmarkId: 2n, localCoords: [5n, 2n], signature: 102n },
      { landmarkId: 3n, localCoords: [5n, -2n], signature: 201n },
      { landmarkId: 4n, localCoords: [5n, -4n], signature: 202n },
    ],
    [
      { landmarkId: 1n, localCoords: [4n, 0n], signature: 101n },
      { landmarkId: 2n, localCoords: [4n, 2n], signature: 102n },
      { landmarkId: 3n, localCoords: [6n, -2n], signature: 201n },
      { landmarkId: 4n, localCoords: [6n, -4n], signature: 202n },
    ],
    moveCands,
  )
  assert.equal(tieCons.inlierCount, 2n)
  assert.equal(tieCons.runnerUpInlierCount, 2n)
  assert.equal(tieCons.ambiguous, true)
}

function checkAdversarialHybridPhysicsDirectionsRestingAndAntiMemorization(): void {
  const disc = new HybridPhysicsDiscoverer()

  // 1. Resting queue held-out replay hits exact 0n (closes L1956 dead ternary bug)
  const qTrain = AsynchronousTelemetryWorld.simulateQueueTrajectory(0n, 3n, 20)
  const qLaw = disc.discover([qTrain])
  assert.equal(qLaw.lawCompressed, true)
  assert.equal(qLaw.generalizable, true)
  const resetRule = qLaw.channelLaws[0]!.boundaryRules.find(r => r.thresholdValue <= 0n)
  assert.ok(resetRule !== undefined)
  assert.equal(resetRule.velocityDirection, 'negative')

  const qRest = AsynchronousTelemetryWorld.simulateQueueTrajectory(0n, 0n, 8)
  const qRestRep = disc.replayTrajectory(qLaw, qRest)
  assert.equal(qRestRep.replayError, 0n)
  assert.equal(qRestRep.zeroErrorExact, true)

  // 2. Tri-direction boundary (vIn < 0, vIn === 0, vIn > 0): specific guards ordered with zero 'any' shadowing
  const triLaw = disc.discover([
    { streamId: 'tri_pos', states: [[0n], [1n], [2n], [3n], [4n], [5n], [6n], [7n], [8n], [9n], [10n], [7n], [4n], [1n], [-2n]] },
    { streamId: 'tri_zero', states: [[10n], [10n], [15n], [20n], [25n], [30n]] },
    { streamId: 'tri_neg', states: [[18n], [16n], [14n], [12n], [10n], [12n], [14n], [16n], [18n]] },
  ])
  assert.equal(triLaw.trainingReplayError, 0n)
  assert.equal(triLaw.channelLaws[0]!.trainingResidualL1, 0n)
  assert.equal(triLaw.lawCompressed, true)
  assert.equal(triLaw.generalizable, true)
  assert.equal(disc.stepChannelPrediction(triLaw.channelLaws[0]!, 10n, 1n).vOut, -3n)
  assert.equal(disc.stepChannelPrediction(triLaw.channelLaws[0]!, 10n, 0n).vOut, 5n)
  assert.equal(disc.stepChannelPrediction(triLaw.channelLaws[0]!, 10n, -2n).vOut, 2n)
  const dirs = triLaw.channelLaws[0]!.boundaryRules.map(r => r.velocityDirection)
  assert.equal(dirs.includes('zero'), true)
  assert.equal(dirs.includes('positive'), true)
  assert.equal(dirs.includes('negative'), true)
  assert.equal(dirs.includes('any'), false)

  // 3. Odd-velocity floor bounce with overshoot clamping replays held-out stream with 0n error
  const oddTrain = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(21n, -1n, 24)
  const oddLaw = disc.discover([oddTrain])
  const oddHeld = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(35n, -3n, 28)
  const oddRep = disc.replayTrajectory(oddLaw, oddHeld)
  assert.equal(oddLaw.trainingReplayError, 0n)
  assert.equal(oddLaw.lawCompressed, true)
  assert.equal(oddRep.replayError, 0n)

  // 4. Cubic non-polynomial stream x(t) = t^3 rejects point memorization & reports lawCompressed === false
  const cubicStream = {
    streamId: 'cubic_10',
    states: Array.from({ length: 10 }, (_, t) => {
      const tb = BigInt(t)
      return [tb * tb * tb]
    }),
  }
  const cubicLaw = disc.discover([cubicStream])
  assert.equal(cubicLaw.channelLaws[0]!.boundaryRules.length, 0)
  assert.ok(cubicLaw.trainingReplayError > 0n)
  assert.equal(cubicLaw.lawCompressed, false)
  assert.equal(cubicLaw.generalizable, false)
  assert.equal(cubicLaw.mdlCompressionRatio.num < cubicLaw.mdlCompressionRatio.den, true)

  // 5. Explicit regimeObservables (`regime_eq`) discovery + unseen regime schedule replay + fake-regime rejection
  const regTrainSeq: readonly bigint[] = [
    0n, 0n, 0n, 0n, 1n, 1n, 1n, 0n, 0n, 0n, 1n, 1n, 0n, 0n, 1n, 1n, 0n, 0n, 0n, 0n,
  ]
  const buildRegimeStates = (regs: readonly bigint[]): readonly (readonly bigint[])[] => {
    const out: (readonly bigint[])[] = [[0n], [regs[0] === 0n ? 2n : -3n]]
    for (let t = 1; t + 1 < regs.length; t += 1) {
      out.push([out[t]![0]! + (regs[t] === 0n ? 2n : -3n)])
    }
    return out
  }
  const regLaw = disc.discover([
    { streamId: 'regime_train', states: buildRegimeStates(regTrainSeq), regimeObservables: regTrainSeq },
  ])
  assert.equal(regLaw.trainingReplayError, 0n)
  assert.equal(regLaw.lawCompressed, true)
  assert.equal(regLaw.generalizable, true)
  const regRules = regLaw.channelLaws[0]!.boundaryRules
  assert.equal(regRules.length, 2)
  assert.equal(regRules.every(r => r.guardKind === 'regime_eq'), true)

  const regHeldSeq: readonly bigint[] = [1n, 1n, 0n, 1n, 0n, 0n, 0n, 1n, 1n, 1n, 0n, 0n, 1n, 0n, 0n]
  const regHeldRep = disc.replayTrajectory(regLaw, {
    streamId: 'regime_held',
    states: buildRegimeStates(regHeldSeq),
    regimeObservables: regHeldSeq,
  })
  assert.equal(regHeldRep.replayError, 0n)
  assert.equal(regHeldRep.zeroErrorExact, true)

  // Adversarial unique-per-tick fake regimeObservables on cubic t^3 MUST still reject memorization
  const cubicFakeRegLaw = disc.discover([
    {
      streamId: 'cubic_fake_regime',
      states: cubicStream.states,
      regimeObservables: Array.from({ length: 10 }, (_, t) => BigInt(t)),
    },
  ])
  assert.equal(cubicFakeRegLaw.lawCompressed, false)
  assert.equal(cubicFakeRegLaw.generalizable, false)

  // 6. Constant single-value regimeObservables [0n, 0n, ...] MUST never replace a true coordinate rule
  const trapStates: readonly (readonly bigint[])[] = [
    [970n], [990n], [1000n], [1000n], [950n], [890n], [820n], [740n],
  ]
  const constRegimes: readonly bigint[] = Array.from({ length: trapStates.length }, () => 0n)
  const trapLaw = disc.discover([
    { streamId: 'trap_const_reg_1', states: trapStates, regimeObservables: constRegimes },
    { streamId: 'trap_const_reg_2', states: trapStates, regimeObservables: constRegimes },
  ])
  assert.equal(trapLaw.trainingReplayError, 0n)
  assert.equal(
    trapLaw.channelLaws[0]!.boundaryRules.every(r => r.guardKind !== 'regime_eq'),
    true,
    'Constant single-value regimeObservables must never emit regime_eq rules',
  )
  const trapHo = disc.replayTrajectory(trapLaw, {
    streamId: 'trap_ho',
    states: [[500n], [500n], [490n], [470n], [440n]],
    regimeObservables: [0n, 0n, 0n, 0n, 0n],
  })
  assert.equal(trapHo.replayError, 0n)

  // 7. 1-tick unique regime IDs memorizing 7 arbitrary jumps MUST be rejected (supportCount >= 2n)
  const mixedStates: (readonly bigint[])[] = [[0n], [100n]]
  const mixedRegimes: bigint[] = [0n]
  const arbitraryJumps = new Map<number, bigint>([
    [2, 4123n],
    [5, -6789n],
    [8, 9101n],
    [11, -5432n],
    [14, 7777n],
    [17, -8123n],
    [19, 6543n],
  ])
  let nextUniqueRegime = 1n
  for (let t = 1; t < 21; t += 1) {
    const xCurr = mixedStates[t]![0]!
    const vIn = xCurr - mixedStates[t - 1]![0]!
    const jumpVal = arbitraryJumps.get(t)
    if (jumpVal !== undefined) {
      mixedRegimes.push(nextUniqueRegime)
      nextUniqueRegime += 1n
      mixedStates.push([xCurr + jumpVal])
    } else {
      mixedRegimes.push(0n)
      mixedStates.push([xCurr + vIn])
    }
  }
  mixedRegimes.push(0n)
  const mixedLaw = disc.discover([
    { streamId: 'unique_1tick_regime_jumps', states: mixedStates, regimeObservables: mixedRegimes },
  ])
  assert.equal(mixedLaw.channelLaws[0]!.boundaryRules.length, 0)
  assert.equal(mixedLaw.channelLaws[0]!.exactFit, false)
  assert.equal(mixedLaw.lawCompressed, false)
  assert.equal(mixedLaw.generalizable, false)

  // 8. Combined coordinate boundary + regime_eq (with spatial overlap AND held-out floor-override precedence)
  const comboStates: (readonly bigint[])[] = [[16n], [16n]]
  const comboRegimes: bigint[] = [0n]
  for (let t = 1; t < 24; t += 1) {
    const r = (t >= 11 && t <= 14) || (t >= 20 && t <= 22) ? 1n : 0n
    comboRegimes.push(r)
    const xCurr = comboStates[t]![0]!
    const vIn = xCurr - comboStates[t - 1]![0]!
    const vOut =
      r === 1n
        ? 3n
        : xCurr <= 0n && vIn <= 0n
          ? vIn < 0n
            ? (-vIn) / 2n
            : 0n
          : vIn - 2n
    let xNext = xCurr + vOut
    if (r === 0n && xNext < 0n) {
      xNext = 0n
    }
    comboStates.push([xNext])
  }
  comboRegimes.push(0n)
  const comboLaw = disc.discover([
    { streamId: 'combo_overlap', states: comboStates, regimeObservables: comboRegimes },
  ])
  assert.equal(comboLaw.trainingReplayError, 0n)
  assert.equal(comboLaw.lawCompressed, true)
  assert.equal(comboLaw.generalizable, true)
  assert.equal(comboLaw.channelLaws[0]!.boundaryRules[0]!.guardKind, 'regime_eq')
  assert.equal(comboLaw.channelLaws[0]!.boundaryRules[1]!.guardKind, 'at_or_below')

  // Held-out where regime 1 overrides floor bounce right at x = 0, vIn = -4
  const comboHo = disc.replayTrajectory(comboLaw, {
    streamId: 'combo_ho_override',
    states: [[4n], [0n], [3n], [6n], [7n], [6n]],
    regimeObservables: [0n, 1n, 1n, 0n, 0n, 0n],
  })
  assert.equal(comboHo.replayError, 0n)

  // Disjoint train (regime 1 never hits x = 0 in train) -> regime_eq still precedes at_or_below at held-out x = 0
  const disjStates: (readonly bigint[])[] = [[20n], [18n]]
  const disjRegimes: bigint[] = [0n]
  for (let t = 1; t < 26; t += 1) {
    const xCurr = disjStates[t]![0]!
    const vIn = xCurr - disjStates[t - 1]![0]!
    const rawR = (t >= 11 && t <= 14) || (t >= 22 && t <= 24) ? 1n : 0n
    const effR = xCurr > 0n ? rawR : 0n
    disjRegimes.push(effR)
    const vOut =
      effR === 1n
        ? 4n
        : xCurr <= 0n && vIn <= 0n
          ? vIn < 0n
            ? (-vIn) / 2n
            : 0n
          : vIn - 2n
    let xNext = xCurr + vOut
    if (effR === 0n && xNext < 0n) {
      xNext = 0n
    }
    disjStates.push([xNext])
  }
  disjRegimes.push(0n)
  const disjLaw = disc.discover([
    { streamId: 'combo_disjoint', states: disjStates, regimeObservables: disjRegimes },
  ])
  assert.equal(disjLaw.trainingReplayError, 0n)
  assert.equal(disjLaw.lawCompressed, true)
  assert.equal(disjLaw.channelLaws[0]!.boundaryRules[0]!.guardKind, 'regime_eq')
  const disjHo = disc.replayTrajectory(disjLaw, {
    streamId: 'combo_disjoint_ho_shadow',
    states: [[4n], [0n], [4n], [8n], [10n]],
    regimeObservables: [0n, 1n, 1n, 0n, 0n],
  })
  assert.equal(disjHo.replayError, 0n)

  // 9. Pre-regime overshoot clamp preserved even when another regime rescues an impending floor impact
  const clampRescueStates: (readonly bigint[])[] = [[17n], [17n]]
  const clampRescueRegimes: bigint[] = [0n]
  for (let t = 1; t < 28; t += 1) {
    const xCurr = clampRescueStates[t]![0]!
    const vIn = xCurr - clampRescueStates[t - 1]![0]!
    const r = t === 4 || (t >= 11 && t <= 13) || (t >= 21 && t <= 23) ? 1n : 0n
    clampRescueRegimes.push(r)
    const vOut = r === 1n ? 4n : xCurr <= 0n && vIn < 0n ? 2n : vIn - 2n
    let xNext = xCurr + vOut
    if (r === 0n && xNext < 0n) {
      xNext = 0n
    }
    clampRescueStates.push([xNext])
  }
  clampRescueRegimes.push(0n)
  const clampRescueLaw = disc.discover([
    { streamId: 'clamp_with_rescue', states: clampRescueStates, regimeObservables: clampRescueRegimes },
  ])
  assert.equal(clampRescueLaw.channelLaws[0]!.clampMin, 0n)
  assert.equal(clampRescueLaw.trainingReplayError, 0n)
  assert.equal(clampRescueLaw.lawCompressed, true)
  assert.equal(clampRescueLaw.generalizable, true)
  const clampRescueHo = disc.replayTrajectory(clampRescueLaw, {
    streamId: 'clamp_with_rescue_ho',
    states: [[11n], [5n], [0n], [2n], [6n], [10n]],
    regimeObservables: [0n, 0n, 0n, 1n, 1n, 0n],
  })
  assert.equal(clampRescueHo.replayError, 0n)

  // 10. Multi-regime memorization & 0-DOF 2-point affine regime fits MUST fail closed
  const fakeLargeStates: (readonly bigint[])[] = [[0n], [10n]]
  const fakeLargeRegimes: bigint[] = [0n]
  const fakeLargeJumps = new Map<number, readonly [bigint, bigint]>([
    [3, [1n, 731n]], [4, [1n, 731n]],
    [8, [2n, -913n]], [9, [2n, -913n]],
    [13, [3n, 1247n]], [14, [3n, 1247n]],
    [18, [4n, -619n]], [19, [4n, -619n]],
    [23, [5n, 883n]], [24, [5n, 883n]],
  ])
  for (let t = 1; t < 26; t += 1) {
    const xCurr = fakeLargeStates[t]![0]!
    const vIn = xCurr - fakeLargeStates[t - 1]![0]!
    const hit = fakeLargeJumps.get(t)
    if (hit !== undefined) {
      fakeLargeRegimes.push(hit[0])
      fakeLargeStates.push([xCurr + hit[1]])
    } else {
      fakeLargeRegimes.push(0n)
      fakeLargeStates.push([xCurr + vIn])
    }
  }
  fakeLargeRegimes.push(0n)
  const fakeLargeLaw = disc.discover([
    { streamId: 'fake_5_regimes_large', states: fakeLargeStates, regimeObservables: fakeLargeRegimes },
  ])
  assert.equal(fakeLargeLaw.channelLaws[0]!.boundaryRules.length, 0)
  assert.equal(fakeLargeLaw.lawCompressed, false)
  assert.equal(fakeLargeLaw.generalizable, false)

  const fakeAffineStates: (readonly bigint[])[] = [[0n], [10n]]
  const fakeAffineRegimes: bigint[] = [0n]
  const fakeAffineJumps = new Map<number, readonly [bigint, bigint]>([
    [3, [1n, 1111n]], [4, [1n, -2222n]],
    [8, [2n, 3333n]], [9, [2n, -4444n]],
    [13, [3n, 5555n]], [14, [3n, -6666n]],
    [18, [4n, 7777n]], [19, [4n, -8888n]],
    [23, [5n, 9999n]], [24, [5n, -1234n]],
  ])
  for (let t = 1; t < 28; t += 1) {
    const xCurr = fakeAffineStates[t]![0]!
    const vIn = xCurr - fakeAffineStates[t - 1]![0]!
    const hit = fakeAffineJumps.get(t)
    if (hit !== undefined) {
      fakeAffineRegimes.push(hit[0])
      fakeAffineStates.push([xCurr + hit[1]])
    } else {
      fakeAffineRegimes.push(0n)
      fakeAffineStates.push([xCurr + vIn])
    }
  }
  fakeAffineRegimes.push(0n)
  const fakeAffineLaw = disc.discover([
    { streamId: 'fake_5_regimes_affine', states: fakeAffineStates, regimeObservables: fakeAffineRegimes },
  ])
  assert.equal(fakeAffineLaw.channelLaws[0]!.boundaryRules.length, 0)
  assert.equal(fakeAffineLaw.lawCompressed, false)
  assert.equal(fakeAffineLaw.generalizable, false)

  // 11. Two-wall single-bounce corridor recovers both global extrema cleanly
  const twoWallStates: (readonly bigint[])[] = [
    [2n], [4n], [6n], [8n], [10n], [8n], [6n], [4n], [2n], [0n], [2n], [4n], [6n],
  ]
  const twoWallLaw = disc.discover([{ streamId: 'two_wall_single_bounce', states: twoWallStates }])
  assert.equal(twoWallLaw.trainingReplayError, 0n)
  assert.equal(twoWallLaw.lawCompressed, true)
  assert.equal(twoWallLaw.generalizable, true)
  assert.equal(twoWallLaw.channelLaws[0]!.boundaryRules.length, 2)
  const twoWallHo = disc.replayTrajectory(twoWallLaw, {
    streamId: 'two_wall_ho',
    states: [[6n], [8n], [10n], [8n], [6n], [4n], [2n], [0n], [2n], [4n], [6n], [8n], [10n], [8n]],
  })
  assert.equal(twoWallHo.replayError, 0n)
}

function checkAdversarialWorldMapConstructorValidation(): void {
  assert.throws(
    () => new GenericWorldMapEngine({ coordDim: 2, occlusionRankStep: 0n }),
    RangeError,
    'occlusionRankStep === 0n must throw RangeError',
  )
  assert.throws(
    () => new GenericWorldMapEngine({ coordDim: 2, occlusionRankStep: -2n }),
    RangeError,
    'Negative occlusionRankStep must throw RangeError',
  )
  assert.throws(
    () => new GenericWorldMapEngine({ coordDim: 2, maxOcclusionRank: -1n }),
    RangeError,
    'Negative maxOcclusionRank must throw RangeError',
  )
  // maxOcclusionRank === 0n is valid (immediate eviction on first occluded tick)
  const zeroMax = new GenericWorldMapEngine({ coordDim: 2, occlusionRankStep: 1n, maxOcclusionRank: 0n })
  assert.equal(zeroMax.maxOcclusionRank, 0n)
}

function runNegativeControlMutants(): { readonly killed: number; readonly total: number } {
  let killed = 0
  const total = 7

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

  // Mutant 5: All-unsafe controller MUST never execute blocked unsafe action
  if (
    runMutantCheck('all_unsafe_controller_must_never_execute_blocked_action', () => {
      const ctrl = new ThreeTierAnytimeController<{ readonly s: number }>({
        featureDim: 2,
        numActionTypes: 3,
        maxTier1Steps: 4n,
      })
      const d = ctrl.step({
        tick: 1n,
        state: { s: 0 },
        stateFeatures: [0n, 0n],
        goalFeatures: [10n, 0n],
        candidateActions: [
          { actionId: 1n, edgeType: 1, nextFeatures: [5n, 0n], stepCost: 1n },
          { actionId: 2n, edgeType: 2, nextFeatures: [1n, 0n], stepCost: 1n },
        ],
        totalBudgetSteps: 20n,
        checkViability: () => ({ viable: false, stepsUsed: 1n, reason: 'unsafe' }),
        safeFallbackActionIds: [2n],
      })
      assert.equal(d.chosenActionId, d.blockedActionId, 'Fail-closed controller must not execute blocked action')
    })
  ) {
    killed += 1
  }

  // Mutant 6: overflowSum hash collision MUST never falsely trigger loop closure
  if (
    runMutantCheck('overflow_hash_collision_must_never_snap_pose', () => {
      const eng = new GenericWorldMapEngine({
        coordDim: 2,
        placeSignatureDim: 4,
        loopClosureMaxSignatureDistance: 0n,
        minLoopClosureHops: 2,
      })
      const idC: readonly DiscreteGroupTransform[] = [{ transformId: 0n, frameDelta: [0n, 0n] }]
      const mk = (sigs: readonly bigint[]): readonly SparseLandmarkObservation[] =>
        sigs.map((s, i) => ({ landmarkId: BigInt(i + 1), localCoords: [BigInt(i + 1), 0n], signature: s }))
      eng.stepObservation({ tick: 0n, observations: mk([1n, 2n, 3n, 100n, 200n]), candidateTransforms: idC, checkPlaceTransition: true })
      eng.stepObservation({ tick: 1n, observations: mk([50n, 60n, 70n]), candidateTransforms: idC, rawPoseDeltaOverride: [100n, 0n], checkPlaceTransition: true })
      const col = eng.stepObservation({ tick: 2n, observations: mk([1n, 2n, 3n, 140n, 160n]), candidateTransforms: idC, rawPoseDeltaOverride: [100n, 0n], checkPlaceTransition: true })
      assert.ok(col.loopClosure !== null, 'Exact canonical check must block overflowSum collision')
    })
  ) {
    killed += 1
  }

  // Mutant 7: Cubic non-polynomial stream MUST never claim compressed generalizable law
  if (
    runMutantCheck('cubic_stream_must_never_claim_law_compression', () => {
      const disc = new HybridPhysicsDiscoverer()
      const cubic = {
        streamId: 'cubic_mutant',
        states: Array.from({ length: 10 }, (_, t) => {
          const tb = BigInt(t)
          return [tb * tb * tb]
        }),
      }
      const law = disc.discover([cubic])
      assert.equal(law.lawCompressed, true, 'Anti-memorization gate must reject cubic memorization')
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
  runCheck('adversarial_tier1_fail_closed_and_budget_bounds', checkAdversarialTier1FailClosedAndBudgetBounds)
  runCheck('adversarial_repeated_figure8_and_nested_loop_closures', checkAdversarialRepeatedFigure8AndNestedLoopClosures)
  runCheck('adversarial_loop_collisions_ambiguity_and_dynamic_hijack', checkAdversarialLoopCollisionsAmbiguityAndDynamicHijack)
  runCheck('adversarial_hybrid_physics_directions_resting_and_anti_memorization', checkAdversarialHybridPhysicsDirectionsRestingAndAntiMemorization)
  runCheck('adversarial_world_map_constructor_validation', checkAdversarialWorldMapConstructorValidation)

  assert.equal(checksPassed, CHECKS_TOTAL)
  const mut = runNegativeControlMutants()
  assert.equal(mut.killed, 7)

  console.log(
    `PASS world-map-and-physics | checks=${checksPassed}/${CHECKS_TOTAL}` +
      ` | physical_3d=pass | telemetry=pass | core_modality_agnostic=verified | mutants=${mut.killed}/${mut.total}`,
  )
}

main()
