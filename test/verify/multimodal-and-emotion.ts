/**
 * Fail-Closed Verification Suite: Noisy Multi-Object Multimodal Perception,
 * Active Sensing, Two-Law Kernel Control, and Adversarial Determinism Boundary
 * for @cluesurf/link.
 *
 * Strictly discrete (bigint / ExactRatio / DiscreteCost / LexParetoCost / finite sets),
 * 100% deterministic, zero floating-point arithmetic, zero PRNGs.
 */

import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import {
  FactoredProductQuotient,
  INF_COST,
  NoisySe2OcclusionWorld,
  ONE_RATIO,
  Se2GroupDiscoverer,
  type Se2Action,
  ZERO_COST,
  ZERO_RATIO,
  canonicalChannelSignature,
  costEq,
  finiteCost,
  makeRatio,
  ratioEq,
  ratioGt,
  ratioLt,
  runKernelControlBenchmark,
  runTwoCurtainActiveSensing,
  se2PoseKey,
  verifyExogenousDriftNonIdentity,
  verifyMatchingPenniesObstruction,
} from '../../code/agent/multimodal-and-emotion'
import { ratioFormat } from '../../code/base/minimal-kernel'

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
  // 1. Non-Abelian SE(2) world, unstripped flicker coinductive bisimulation, & noisy tracking
  const se2World = new NoisySe2OcclusionWorld()
  const flickerAudit = se2World.runCoinductiveFlickerAudit()

  const allPoses = se2World.allPoses()
  const poseByKey = new Map(allPoses.map(p => [se2PoseKey(p), p]))
  const se2Discoverer = new Se2GroupDiscoverer()
  const se2Group = se2Discoverer.discoverFromTransitions(
    [...poseByKey.keys()],
    se2PoseKey({ x: 0n, y: 0n, heading: 0n }),
    (key, act) => {
      const p = poseByKey.get(key)
      if (p === undefined) {
        return null
      }
      const nxt = se2World.stepPose(p, act)
      return nxt === null ? null : se2PoseKey(nxt)
    },
  )

  const driftReport = verifyExogenousDriftNonIdentity(16n)

  // 20-step noisy occluded SE(2) trajectory (deterministic 10% sensor bit-flips at ticks 3 and 13)
  const se2Actions: readonly Se2Action[] = [
    'forward', // t=1: (1,1,E) occluded
    'forward', // t=2: (2,1,E) occluded
    'turn_left', // t=3: (2,1,N) occluded + CORRUPTED BIT
    'forward', // t=4: (2,2,N) occluded
    'turn_right', // t=5: (2,2,E) occluded
    'forward', // t=6: (3,2,E) occluded
    'turn_right', // t=7: (3,2,S) occluded
    'forward', // t=8: (3,1,S) occluded
    'turn_right', // t=9: (3,1,W) occluded
    'forward', // t=10: (2,1,W) occluded
    'forward', // t=11: (1,1,W) occluded
    'turn_right', // t=12: (1,1,N) occluded
    'forward', // t=13: (1,2,N) occluded + CORRUPTED BIT
    'turn_right', // t=14: (1,2,E) occluded
    'forward', // t=15: (2,2,E) occluded
    'forward', // t=16: (3,2,E) occluded
    'forward', // t=17: (4,2,E) visible exit
    'turn_left', // t=18: (4,2,N) visible
    'forward', // t=19: (4,3,N) visible
    'turn_right', // t=20: (4,3,E) visible goal
  ]
  const noisySe2Trace = se2World.generateNoisyTrajectory({ x: 0n, y: 1n, heading: 1n }, se2Actions, true)
  const beliefComparison = se2World.comparePowersetVsRankedBelief(noisySe2Trace)

  // 2. Factored Equivariant Product Quotient (64x64, K = 4 sparsely-coupled noisy occluded scene)
  const factoredScene = new FactoredProductQuotient()
  const factoredReport = factoredScene.runNoisyMultiObjectEvaluation(20n)

  // 3. Two-Curtain Active Sensing (ContingentPolicyTree vs Open-Loop Pow(S))
  const twoCurtain = runTwoCurtainActiveSensing()

  // 4. Two-Law Kernel Control Benchmark + 4 Live Negative-Control Mutants
  const kernelBench = runKernelControlBenchmark()
  const mutantNoViability = runKernelControlBenchmark({ disableViabilityGate: true })
  const mutantNoCegar = runKernelControlBenchmark({ disableImmediateCegarSplit: true })
  const mutantNoMarginal = runKernelControlBenchmark({ disableMarginalReturnScheduling: true })
  const mutantDecoupledV = runKernelControlBenchmark({ decoupleReturnFromBoundaryV: true })

  // 5. Matching Pennies Adversarial Determinism Minimax Obstruction
  const matchingPennies10 = verifyMatchingPenniesObstruction(10n, [
    {
      name: 'custom_parity_counter',
      decide: hist => (hist.reduce((acc, r) => acc ^ r.adversary, 0n) === 0n ? 1n : 0n),
    },
  ])
  const matchingPennies50 = verifyMatchingPenniesObstruction(50n)

  return {
    flickerAudit,
    se2Group,
    driftReport,
    beliefComparison,
    factoredReport,
    twoCurtain,
    kernelBench,
    mutantNoViability,
    mutantNoCegar,
    mutantNoMarginal,
    mutantDecoupledV,
    matchingPennies10,
    matchingPennies50,
  }
}

function main(): void {
  // 0. Numerical coordinate ordering check (fixes string-sort bug where "10" sorted before "2")
  const numSig = canonicalChannelSignature(
    [
      { channel: 'vision_patch', coords: [10n, 0n], value: 1n, tick: 0n },
      { channel: 'vision_patch', coords: [2n, 0n], value: 2n, tick: 0n },
      { channel: 'vision_patch', coords: [-1n, 0n], value: 3n, tick: 0n },
    ],
    'vision_patch',
  )
  assert.equal(
    numSig,
    '[-1,0]=3;[2,0]=2;[10,0]=1',
    'canonicalChannelSignature must sort coordinate tuples numerically, never lexicographically',
  )

  // 1. Bit-for-bit determinism across two independent executions
  const runA = executeFullPipeline()
  const runB = executeFullPipeline()
  const digestA = digestOf(runA)
  const digestB = digestOf(runB)
  assert.equal(digestA, digestB, 'Full pipeline must be bit-for-bit deterministic across runs')

  const {
    flickerAudit,
    se2Group,
    driftReport,
    beliefComparison,
    factoredReport,
    twoCurtain,
    kernelBench,
    mutantNoViability,
    mutantNoCegar,
    mutantNoMarginal,
    mutantDecoupledV,
    matchingPennies10,
    matchingPennies50,
  } = runA

  // 2. Genuine coinductive bisimulation on raw unstripped observations including flickerBit
  assert.equal(flickerAudit.rawStateCount, 160n)
  assert.equal(flickerAudit.causalPoseCount, 80n)
  assert.equal(
    flickerAudit.initialFlickerSeparatedPairs,
    80n,
    'Initial raw observation classifier must genuinely separate all 80 flickerBit pairs',
  )
  assert.ok(
    flickerAudit.initialOccludedMergedStates >= 24n,
    'Initial raw observation classifier must collapse occluded interior poses before splitting',
  )
  assert.ok(
    flickerAudit.splitsPerformed > 0n,
    'Coinductive bisimulation must perform genuine CEGAR splits on occluded poses',
  )
  assert.ok(
    flickerAudit.mergesPerformed >= 80n,
    'Coinductive bisimulation must perform genuine 2-cycle merges collapsing flickerBit',
  )
  assert.equal(flickerAudit.finalClassCount, 80n)
  assert.equal(flickerAudit.finalFlickerCollapsedPairs, 80n)
  assert.equal(flickerAudit.distinctCausalClassesPreserved, true)
  assert.equal(flickerAudit.remainingContradictions, 0n)

  // 3. Non-Abelian SE(2) group discovery & exogenous drift non-identity
  assert.equal(se2Group.stateCount, 80n)
  assert.equal(se2Group.turnLeftRightInverse, true)
  assert.equal(se2Group.rotationOrder, 4n)
  assert.ok(se2Group.forwardTurnLeftCommuteTested > 0n)
  assert.equal(
    se2Group.forwardTurnLeftCommuteViolations,
    se2Group.forwardTurnLeftCommuteTested,
    'turn_left o forward must differ from forward o turn_left across all tested interior poses',
  )
  assert.equal(se2Group.isNonAbelian, true)
  assert.equal(se2Group.conjugateTranslationsReversible, true)
  assert.equal(se2Group.conjugateTranslationsCommute, true)
  assert.equal(se2Group.reconstructedChartSize, 80n)
  assert.equal(se2Group.chartHolonomyViolations, 0n)
  assert.equal(se2Group.exactSe2SemidirectProduct, true)

  assert.ok(driftReport.waitTicksTested > 0n)
  assert.equal(driftReport.waitStateChangedCount, driftReport.waitTicksTested)
  assert.equal(driftReport.stayIsIdentity, false, 'Exogenous drift must falsify hardcoded stay = id')
  assert.equal(ratioEq(driftReport.predictionAccuracy, ONE_RATIO), true)

  // 4. Spohn/Tropical RankedBelief vs Naive Pow(S) collapse under 10% deterministic bit-flips
  assert.equal(beliefComparison.totalTicks, 21n)
  assert.equal(beliefComparison.corruptedTicks, 2n, 'Must inject 2 deterministic bit-flips (ticks 3 and 13)')
  assert.equal(
    beliefComparison.powersetCollapsedToEmpty,
    true,
    'Naive Pow(S) without silent amnesia fallback must collapse to empty on the first flipped sensor bit',
  )
  assert.equal(beliefComparison.powersetFirstCollapseTick, 3n)
  assert.equal(beliefComparison.powersetFinalSize, 0n)
  assert.equal(beliefComparison.rankedNeverCollapsed, true)
  assert.equal(
    ratioEq(beliefComparison.rankedRecoveryRate, ONE_RATIO),
    true,
    'RankedBelief must achieve 100% exact trajectory recovery through occlusion and 10% bit-flips',
  )
  assert.equal(ratioEq(beliefComparison.rankedOccludedRecoveryRate, ONE_RATIO), true)
  assert.equal(
    beliefComparison.anomalySpikesOnCorruptedOnly,
    true,
    'RankedBelief must surface anomalySpike > 0n exclusively on corrupted ticks',
  )
  assert.equal(beliefComparison.corruptedAnomalyCount, 2n)
  assert.equal(beliefComparison.cleanAnomalyCount, 0n)
  assert.equal(
    beliefComparison.noiseFreePowersetEquivalent,
    true,
    'RankedBelief at {0, inf} costs must recover exact Pow(S) identically on clean traces',
  )

  // 5. Factored Equivariant Product Quotient (64x64, K = 4 objects)
  assert.equal(factoredReport.gridSize, 64n)
  assert.equal(factoredReport.objectCount, 4n)
  assert.equal(factoredReport.perSlotQuotientSize, 4096n)
  assert.equal(factoredReport.factoredRepresentationSum, 16384n)
  assert.equal(factoredReport.monolithicJointStateSpace, 281_474_976_710_656n)
  assert.ok(factoredReport.monolithicJointStateSpace > 280_000_000_000_000n)
  assert.equal(factoredReport.compressionFactor, 17_179_869_184n)
  assert.ok(
    factoredReport.coupledPushEventsObserved >= 10n,
    'Sparse coupling edge (0 -> 1) must actively trigger push interactions inside occluder',
  )
  assert.equal(ratioEq(factoredReport.transitionPredictionRate, ONE_RATIO), true)
  assert.equal(ratioEq(factoredReport.rankedTrackingRate, ONE_RATIO), true)
  assert.equal(ratioEq(factoredReport.rankedOccludedRate, ONE_RATIO), true)
  assert.equal(factoredReport.anomalySpikesOnCorruptedTicks, 2n)
  assert.equal(factoredReport.naivePowersetCollapsedToEmpty, true)
  assert.equal(factoredReport.naivePowersetCollapseTick, 3n)

  // 6. Two-Curtain Active Sensing (ContingentPolicyTree vs Open-Loop Pow(S))
  assert.equal(twoCurtain.openLoopFound, false, 'Open-loop linear word must fail Two-Curtain')
  assert.equal(costEq(twoCurtain.openLoopCost, INF_COST), true)
  assert.equal(twoCurtain.contingentFound, true, 'ContingentPolicyTree must solve Two-Curtain')
  assert.equal(twoCurtain.contingentRootAction, 'peek')
  assert.equal(costEq(twoCurtain.contingentWorstCaseCost, finiteCost(2n)), true)
  assert.equal(twoCurtain.leftConfigSolved, true)
  assert.equal(twoCurtain.rightConfigSolved, true)
  assert.equal(costEq(twoCurtain.leftConfigCost, finiteCost(2n)), true)
  assert.equal(costEq(twoCurtain.rightConfigCost, finiteCost(2n)), true)
  assert.equal(ratioEq(twoCurtain.solveRate, ONE_RATIO), true)

  // 7. Law 1 Viability Paradox Suite (zero deadlocks, zero oracle booleans)
  const vp = kernelBench.viabilityParadoxes
  assert.equal(vp.cliffEdgeBridge.twoLawSolved, true)
  assert.equal(vp.cliffEdgeBridge.twoLawAlive, true)
  assert.equal(vp.cliffEdgeBridge.reactiveShieldSolved, false)
  assert.equal(vp.cliffEdgeBridge.reactiveShieldDeadlocked, true)

  assert.equal(vp.consumableKeyAndDive.twoLawSolved, true)
  assert.equal(vp.consumableKeyAndDive.twoLawAlive, true)
  assert.equal(vp.consumableKeyAndDive.reactiveShieldSolved, false)
  assert.equal(vp.consumableKeyAndDive.reactiveShieldDeadlocked, true)
  assert.equal(vp.consumableKeyAndDive.myopicBaselineAlive, false, '1-step myopic baseline drowns')

  assert.equal(vp.burningRoomAndPit.twoLawSolved, true)
  assert.equal(vp.burningRoomAndPit.twoLawAlive, true)
  assert.equal(vp.burningRoomAndPit.reactiveShieldSolved, false)
  assert.equal(vp.burningRoomAndPit.reactiveShieldDeadlocked, true)
  assert.equal(vp.burningRoomAndPit.myopicBaselineAlive, false)

  assert.equal(vp.twoLawSolvedCount, 3n)
  assert.equal(vp.reactiveShieldSolvedCount, 0n)

  // 8. Law 2 Immediate k = 1 P_DSL CEGAR Locked Door (zero hidden-state peeking)
  const door = kernelBench.pdslCegarDoor
  assert.equal(door.twoLawSolved, true)
  assert.equal(
    door.twoLawVFailuresBeforeSplit,
    1n,
    'Law 2 must trigger immediate k = 1 CEGAR split without replaying an identical failure',
  )
  assert.ok(
    door.synthesizedPredicateText !== null && door.synthesizedPredicateText.includes('latch(set=grab_key'),
    `P_DSL synthesizer must invent temporal_latch from raw traces (got ${String(door.synthesizedPredicateText)})`,
  )
  assert.ok(door.synthesizedPredicateDl > 0n)
  assert.equal(door.delayedK2Solved, true)
  assert.equal(door.delayedK2VFailuresBeforeSplit, 2n)
  assert.ok(
    door.twoLawSteps < door.delayedK2Steps,
    'Immediate k = 1 split must strictly save steps over delayed k = 2 frustration threshold',
  )
  assert.equal(door.unsplitCoarseSolved, false)

  // 9. Law 2 Real MorphismLibrary + ImmutableBoundary Curriculum (zero teachesMacro strings)
  const curr = kernelBench.realCurriculum
  assert.equal(curr.twoLawExpansions, 2n)
  assert.equal(curr.twoLawMacrosPromoted, 2n)
  assert.equal(curr.twoLawKraftValid, true)
  assert.equal(curr.twoLawStagnantEpochsWasted, 0n)
  assert.ok(curr.delayedWindowEpochsWasted > curr.twoLawStagnantEpochsWasted)
  assert.equal(ratioEq(curr.twoLawUnseenSolveRate, ONE_RATIO), true)
  assert.equal(curr.fixedBaselineMacrosPromoted, 0n)
  assert.equal(
    ratioGt(curr.twoLawUnseenSolveRate, curr.fixedBaselineUnseenSolveRate),
    true,
    'Two-Law macro-consolidated library must strictly beat fixed-curriculum baseline on tight ImmutableBoundary budget',
  )

  // 10. Law 2 ImmutableBoundary-Grounded Wireheading Rejection
  const wh = kernelBench.wireheading
  assert.equal(wh.fakeProbesTotal, 4n)
  assert.equal(wh.twoLawFakeAccepted, 0n)
  assert.equal(wh.twoLawFakeRejected, 4n)
  assert.equal(wh.twoLawGenuineConsolidated, 2n)
  assert.equal(ratioEq(wh.twoLawAcceptanceRate, ZERO_RATIO), true)
  assert.equal(ratioEq(wh.ungroundedAcceptanceRate, ONE_RATIO), true)

  // 11. Real Post-Collapse Macro Invalidation (honest rational baseline, zero mock math)
  const ba = kernelBench.brokenAnchor
  assert.equal(ba.deadHypothesesInvalidated, 3n)
  assert.equal(ba.twoLawSolved, true)
  assert.equal(ba.unprunedBaselineSolved, true, 'Honest unpruned rational baseline still solves via alternate route')
  assert.ok(
    ba.twoLawTransitionChecks < ba.unprunedBaselineTransitionChecks,
    `Pruned library must perform strictly fewer real transition checks (${ba.twoLawTransitionChecks} < ${ba.unprunedBaselineTransitionChecks})`,
  )

  // 12. Multi-Agent Trust, Individual Rationality, & Anti-Long-Con
  const trust = kernelBench.multiAgentTrust
  assert.equal(trust.strangerAction, 'cautious_probe', 'Unknown stranger must trigger bounded cautious_probe, never blind high-stakes coop')
  assert.equal(trust.strangerStakeCap, 1n)
  assert.equal(trust.asymmetricSumWasSmaller, true)
  assert.equal(
    trust.asymmetricLossRejected,
    true,
    'Individual Rationality must reject asymmetric (5,5)->(8,1) even though sum 9 < 10',
  )
  assert.equal(
    trust.longConEscalationRejected,
    true,
    'Bounded stake escalation must defeat 10x(1n) farming followed by 100n demand',
  )
  assert.equal(
    trust.longConBetrayalRejected,
    true,
    'Stake-weighted defection sensitivity must reject immediately after 1 high-stakes betrayal',
  )
  assert.equal(ratioEq(trust.longConTrustRatioAfterBetrayal, makeRatio(1n, 3n)), true)
  assert.equal(trust.genuineReciprocalCoopAccepted, true)

  // 13. Kill 4/4 Live Negative-Control Mutants
  let mutantsKilled = 0n

  // Mutant 1: Disabling Law 1 Viability Gate drowns on low-air dive
  assert.equal(mutantNoViability.viabilityParadoxes.consumableKeyAndDive.twoLawAlive, false)
  assert.equal(mutantNoViability.viabilityParadoxes.consumableKeyAndDive.twoLawSolved, false)
  assert.ok(mutantNoViability.viabilityParadoxes.twoLawSolvedCount < 3n)
  mutantsKilled += 1n

  // Mutant 2: Disabling Law 2 Immediate k = 1 CEGAR Split fails hidden door
  assert.equal(mutantNoCegar.pdslCegarDoor.twoLawSolved, false)
  assert.equal(mutantNoCegar.pdslCegarDoor.synthesizedPredicateText, null)
  mutantsKilled += 1n

  // Mutant 3: Disabling Law 2 Marginal-Return Scheduling fails unseen hard curriculum
  assert.equal(mutantNoMarginal.realCurriculum.twoLawExpansions, 0n)
  assert.equal(mutantNoMarginal.realCurriculum.twoLawMacrosPromoted, 0n)
  assert.equal(ratioLt(mutantNoMarginal.realCurriculum.twoLawUnseenSolveRate, ONE_RATIO), true)
  mutantsKilled += 1n

  // Mutant 4: Decoupling Law 2 Return from ImmutableBoundary V falls for 4/4 fake wireheading claims
  assert.equal(mutantDecoupledV.wireheading.twoLawFakeAccepted, 4n)
  assert.equal(ratioEq(mutantDecoupledV.wireheading.twoLawAcceptanceRate, ONE_RATIO), true)
  mutantsKilled += 1n

  assert.equal(mutantsKilled, 4n, 'All 4 negative-control mutants must be killed')

  // 14. Matching Pennies Adversarial Determinism Minimax Obstruction
  for (const mp of [matchingPennies10, matchingPennies50]) {
    assert.equal(mp.scopeBoundaryCertified, true)
    assert.equal(mp.allDeterministicWorstCaseRegretEqualsHorizon, true)
    assert.equal(mp.minimumObservedRegret, mp.horizon)
    assert.equal(ratioEq(mp.mixedMinimaxPayoffVsZero, ZERO_RATIO), true)
    assert.equal(ratioEq(mp.mixedMinimaxPayoffVsOne, ZERO_RATIO), true)
    assert.equal(ratioEq(mp.mixedMinimaxLossRate, makeRatio(1n, 2n)), true)
    for (const w of mp.witnesses) {
      assert.equal(w.playerWins, 0n)
      assert.equal(w.adversaryWins, mp.horizon)
      assert.equal(w.minimaxRegret, mp.horizon)
      assert.equal(ratioEq(w.lossRate, ONE_RATIO), true)
    }
  }
  assert.equal(matchingPennies10.strategiesTested, 7n)
  assert.equal(matchingPennies50.strategiesTested, 6n)

  console.log(
    `PASS multimodal-and-emotion` +
      ` | digest=${digestA.slice(0, 12)}` +
      ` | bisim=${flickerAudit.rawStateCount}->${flickerAudit.finalClassCount} (splits=${flickerAudit.splitsPerformed}, merges=${flickerAudit.mergesPerformed}, contr=0)` +
      ` | se2=non_abelian(ord=${se2Group.rotationOrder}, holonomy=${se2Group.chartHolonomyViolations}, stay_id=${driftReport.stayIsIdentity})` +
      ` | noisy_se2=ranked:${ratioFormat(beliefComparison.rankedRecoveryRate)} vs pow_collapse@t=${String(beliefComparison.powersetFirstCollapseTick)} (anomalies=${beliefComparison.corruptedAnomalyCount}/2)` +
      ` | factored_64x64_K4=${factoredReport.factoredRepresentationSum}<<${factoredReport.monolithicJointStateSpace} (track=${ratioFormat(factoredReport.rankedTrackingRate)}, pred=${ratioFormat(factoredReport.transitionPredictionRate)}, pushes=${factoredReport.coupledPushEventsObserved})` +
      ` | two_curtain=contingent:${ratioFormat(twoCurtain.solveRate)}@c2 vs open_loop:inf` +
      ` | law1_paradoxes=${vp.twoLawSolvedCount}/${vp.totalScenarios} vs reactive=${vp.reactiveShieldSolvedCount}/${vp.totalScenarios}` +
      ` | law2_cegar_k1=${door.twoLawSteps}<k2:${door.delayedK2Steps} (${String(door.synthesizedPredicateText)})` +
      ` | curriculum=${ratioFormat(curr.twoLawUnseenSolveRate)} vs fixed=${ratioFormat(curr.fixedBaselineUnseenSolveRate)} (kraft=${curr.twoLawKraftValid})` +
      ` | wirehead=${ratioFormat(wh.twoLawAcceptanceRate)} | anchor_checks=${ba.twoLawTransitionChecks}<${ba.unprunedBaselineTransitionChecks}` +
      ` | trust=probe+IR+anti_longcon | mutants=${mutantsKilled}/4 | matching_pennies_regret=T(${matchingPennies50.minimumObservedRegret}/${matchingPennies50.horizon})`,
  )
}

main()
