/**
 * Fail-Closed Verification Suite: Noisy Multi-Object Multimodal Perception,
 * Active Sensing, Two-Law Kernel Control, and Adversarial Determinism Boundary
 * for @cluesurf/link.
 *
 * Strictly discrete (bigint / ExactRatio / DiscreteCost / LexParetoCost / finite sets),
 * 100% deterministic, zero floating-point arithmetic, zero randomness.
 */

import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import {
  DiscretePragmaticSignaler,
  FactoredProductQuotient,
  INF_COST,
  NoisySe2OcclusionWorld,
  ONE_RATIO,
  Se2GroupDiscoverer,
  type Se2Action,
  TwoLawKernelController,
  ZERO_COST,
  ZERO_RATIO,
  canonicalChannelSignature,
  costEq,
  extractRawSensorySnapshot,
  finiteCost,
  makeRatio,
  ratioEq,
  ratioGt,
  ratioLt,
  runBoundedRankedToMBenchmark,
  runDiscretePragmaticSignalingBenchmark,
  runKernelControlBenchmark,
  runTwoCurtainActiveSensing,
  se2PoseKey,
  verifyExogenousDriftNonIdentity,
  verifyMatchingPenniesObstruction,
  verifyTwoPlayerGameSaddleSeparation,
} from '../../code/agent/multimodal-and-emotion'
import {
  RankedBelief,
  computeBeliefViabilityKernel,
  computeViabilityKernel,
  ratioFormat,
} from '../../code/base/minimal-kernel'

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
  const se2WaitAudit = se2World.verifyWaitNonIdentity(8n)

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

  // Anonymous scrambled action IDs proving zero reliance on action names (`turn_left`/`forward`)
  const anonMap: Readonly<Record<string, Se2Action>> = Object.freeze({
    op_alpha: 'forward',
    op_beta: 'turn_right',
    op_gamma: 'turn_left',
  })
  const se2GroupAnonymous = se2Discoverer.discoverFromAnonymousTransitions(
    [...poseByKey.keys()],
    se2PoseKey({ x: 0n, y: 0n, heading: 0n }),
    ['op_alpha', 'op_beta', 'op_gamma'],
    (key, anonId) => {
      const p = poseByKey.get(key)
      const act = anonMap[anonId]
      if (p === undefined || act === undefined) {
        return null
      }
      const nxt = se2World.stepPose(p, act)
      return nxt === null ? null : se2PoseKey(nxt)
    },
  )

  const driftReport = verifyExogenousDriftNonIdentity(16n)

  // 20-step noisy occluded SE(2) trajectory (deterministic 10% confusable valid-codeword noise at ticks 3 and 13)
  const se2Actions: readonly Se2Action[] = [
    'forward', // t=1: (1,1,E) occluded
    'forward', // t=2: (2,1,E) occluded
    'turn_left', // t=3: (2,1,N) occluded + CONFUSABLE RIVAL CODEWORD
    'forward', // t=4: (2,2,N) occluded
    'turn_right', // t=5: (2,2,E) occluded
    'forward', // t=6: (3,2,E) occluded
    'turn_right', // t=7: (3,2,S) occluded
    'forward', // t=8: (3,1,S) occluded
    'turn_right', // t=9: (3,1,W) occluded
    'forward', // t=10: (2,1,W) occluded
    'forward', // t=11: (1,1,W) occluded
    'turn_right', // t=12: (1,1,N) occluded
    'forward', // t=13: (1,2,N) occluded + CONFUSABLE RIVAL CODEWORD
    'turn_right', // t=14: (1,2,E) occluded
    'forward', // t=15: (2,2,E) occluded
    'forward', // t=16: (3,2,E) occluded
    'forward', // t=17: (4,2,E) visible exit
    'turn_left', // t=18: (4,2,N) visible
    'forward', // t=19: (4,3,N) visible
    'turn_right', // t=20: (4,3,E) visible goal
  ]
  const noisySe2Trace = se2World.generateNoisyTrajectory({ x: 0n, y: 1n, heading: 1n }, se2Actions, true)
  const waitSe2Trace = se2World.generateNoisyTrajectory(
    { x: 0n, y: 1n, heading: 1n },
    ['wait', 'wait', 'wait'],
    false,
  )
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

  // 6. Compact Verified Multi-Agent Modules: |I|=2 Game, Ranked-Belief ToM, Discrete Lewis/RSA
  const gameSeparation = verifyTwoPlayerGameSaddleSeparation(20n)
  const rankedTom = runBoundedRankedToMBenchmark(12n)
  const pragmaticSignaling = runDiscretePragmaticSignalingBenchmark()

  return {
    flickerAudit,
    se2WaitAudit,
    noisySe2Trace,
    waitSe2Trace,
    se2Group,
    se2GroupAnonymous,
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
    gameSeparation,
    rankedTom,
    pragmaticSignaling,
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
    se2WaitAudit,
    noisySe2Trace,
    waitSe2Trace,
    se2Group,
    se2GroupAnonymous,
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
    gameSeparation,
    rankedTom,
    pragmaticSignaling,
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

  // 3. Non-Abelian SE(2) group discovery (named AND anonymous orbit-based) & live exogenous drift
  assert.equal(se2WaitAudit.waitTicksTested, 8n)
  assert.equal(se2WaitAudit.waitStateChangedCount, 8n)
  assert.equal(se2WaitAudit.waitIsIdentity, false, 'Exogenous belt inside NoisySe2OcclusionWorld must prove wait != id')

  // Verify live beltX stepping & rendering inside generateNoisyTrajectory, localVisionPatch, AND packet stream!
  for (const step of noisySe2Trace) {
    assert.equal(step.beltX, step.tick % 5n, 'Live beltX must advance on every trajectory tick')
    const snap = extractRawSensorySnapshot(step.packet.events)
    assert.equal(
      snap.beltX,
      step.beltX,
      'Emitted packet must carry live exogenous_conveyor sensor channel matching step.beltX',
    )
  }
  assert.equal(waitSe2Trace.length, 4)
  assert.equal(waitSe2Trace[0]!.beltX, 0n)
  assert.equal(waitSe2Trace[1]!.beltX, 1n)
  assert.equal(waitSe2Trace[2]!.beltX, 2n)
  const waitPatch0 = extractRawSensorySnapshot(waitSe2Trace[0]!.packet.events).visionPatch.join(',')
  const waitPatch1 = extractRawSensorySnapshot(waitSe2Trace[1]!.packet.events).visionPatch.join(',')
  const waitPatch2 = extractRawSensorySnapshot(waitSe2Trace[2]!.packet.events).visionPatch.join(',')
  assert.notEqual(
    waitPatch0,
    waitPatch1,
    'Live beltX rendered in localVisionPatch must mutate sensory patch across consecutive wait ticks (wait != id)',
  )
  assert.notEqual(waitPatch1, waitPatch2)

  for (const grp of [se2Group, se2GroupAnonymous]) {
    assert.equal(grp.stateCount, 80n)
    assert.equal(grp.turnLeftRightInverse, true)
    assert.equal(grp.rotationOrder, 4n)
    assert.ok(grp.forwardTurnLeftCommuteTested > 0n)
    assert.equal(
      grp.forwardTurnLeftCommuteViolations,
      grp.forwardTurnLeftCommuteTested,
      'Rotation and translation generators must be non-Abelian across all tested interior poses',
    )
    assert.equal(grp.isNonAbelian, true)
    assert.equal(grp.conjugateTranslationsReversible, true)
    assert.equal(grp.conjugateTranslationsCommute, true)
    assert.equal(grp.reconstructedChartSize, 80n)
    assert.equal(grp.chartHolonomyViolations, 0n)
    assert.equal(grp.exactSe2SemidirectProduct, true)
  }
  assert.equal(
    se2GroupAnonymous.discoveredTranslationId,
    'op_alpha',
    'Anonymous orbit discoverer must identify scrambled translation generator op_alpha',
  )

  assert.ok(driftReport.waitTicksTested > 0n)
  assert.equal(driftReport.waitStateChangedCount, driftReport.waitTicksTested)
  assert.equal(driftReport.stayIsIdentity, false, 'Exogenous drift must falsify hardcoded stay = id')
  assert.equal(driftReport.learnedBeltTransitionsCount, 8n)
  assert.equal(ratioEq(driftReport.predictionAccuracy, ONE_RATIO), true)
  assert.equal(
    ratioLt(driftReport.naiveStayIdAccuracy, ONE_RATIO),
    true,
    'Naive stay = id baseline must strictly underperform empirically learned exogenous drift predictor',
  )

  // 4. Spohn/Tropical RankedBelief vs Naive Pow(S) over coupled coinductive quotient + confusable valid-codeword noise
  assert.equal(beliefComparison.totalTicks, 21n)
  assert.equal(beliefComparison.corruptedTicks, 2n, 'Must inject 2 deterministic confusable rival ticks (3 and 13)')
  assert.equal(beliefComparison.usedCoinductiveQuotient, true)
  assert.equal(beliefComparison.quotientClassCount, 80n)
  assert.equal(
    beliefComparison.confusableRivalZeroObsCostTicks,
    2n,
    'Every corrupted tick must emit a genuinely valid rival codeword with obsCost(rival) === 0n',
  )
  assert.equal(
    beliefComparison.temporaryRivalOverrideRecovered,
    true,
    'Multi-tick Viterbi trellis must recover true state even when a confusable rival temporarily wins rank 0',
  )
  assert.equal(
    beliefComparison.powersetCollapsedToEmpty,
    true,
    'Naive Pow(S) without silent amnesia fallback must collapse to empty on the first corrupted tick',
  )
  assert.equal(beliefComparison.powersetFirstCollapseTick, 3n)
  assert.equal(beliefComparison.powersetFinalSize, 0n)
  assert.equal(beliefComparison.rankedNeverCollapsed, true)
  assert.equal(
    ratioEq(beliefComparison.rankedRecoveryRate, ONE_RATIO),
    true,
    'RankedBelief must achieve 100% exact trajectory recovery through occlusion and confusable noise',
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

  // 5. Factored Equivariant Product Quotient (64x64, K = 4 objects: learned dynamics, live vision, real occlusion dropout)
  assert.equal(factoredReport.gridSize, 64n)
  assert.equal(factoredReport.objectCount, 4n)
  assert.equal(factoredReport.perSlotQuotientSize, 4096n)
  assert.equal(factoredReport.factoredRepresentationSum, 16384n)
  assert.equal(factoredReport.monolithicJointStateSpace, 281_474_976_710_656n)
  assert.ok(factoredReport.monolithicJointStateSpace > 280_000_000_000_000n)
  assert.equal(factoredReport.compressionFactor, 17_179_869_184n)
  assert.equal(factoredReport.learnedFromRawRollout, true)
  assert.equal(factoredReport.sparseCouplingEdges.length, 1)
  assert.equal(factoredReport.sparseCouplingEdges[0]![0], 0)
  assert.equal(factoredReport.sparseCouplingEdges[0]![1], 1)
  assert.ok(
    factoredReport.visionTilesDiscrepancyEvaluations > 0n && factoredReport.visionMaskIncreasesUnoccludedCost,
    'coarseVisionTiles must be live and load-bearing inside slotObsDiscrepancy (zero dead code)',
  )
  assert.ok(
    factoredReport.blindBlackoutObjectTicks >= 20n,
    'Occluder must enforce genuine full blackout ticks (vision blind + acoustic withheld)',
  )
  assert.ok(
    factoredReport.degradedOneMicObjectTicks >= 20n,
    'Occluder odd ticks must degrade acoustics to ambiguous 1-mic rings',
  )
  assert.ok(
    factoredReport.coupledPushEventsObserved >= 10n,
    'Learned sparse coupling edge (0 -> 1) must actively carry push interactions inside occluder',
  )
  assert.equal(ratioEq(factoredReport.transitionPredictionRate, ONE_RATIO), true)
  assert.equal(ratioEq(factoredReport.rankedTrackingRate, ONE_RATIO), true)
  assert.equal(ratioEq(factoredReport.rankedOccludedRate, ONE_RATIO), true)
  assert.equal(factoredReport.anomalySpikesOnCorruptedTicks, 2n)
  assert.equal(
    factoredReport.corruptedAllSlotsAnomalySlotTicks,
    8n,
    'All 4 slots must surface anomalySpike > 0n on both corrupted ticks (4 x 2 = 8)',
  )
  assert.equal(
    factoredReport.cleanSlotAnomalyCount,
    0n,
    'All 4 slots must report zero anomaly spikes on all clean ticks',
  )
  assert.equal(
    factoredReport.confusableRivalZeroObsCostSlotTicks,
    8n,
    'Every corrupted slot-tick must emit a genuinely confusable rival with obsCost === 0n',
  )
  assert.equal(
    factoredReport.confusableRivalOverrideRecovered,
    true,
    'Factored Viterbi trellis must recover from temporary rank-0 rival override across an intervening blackout tick',
  )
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

  // 6b. Belief-Space Viability (`selectViableBeliefAction`), Graceful Degradation, & k=1 Noise-Glitch Guard
  {
    const ctrl = new TwoLawKernelController()
    type MiniS = 'left' | 'right' | 'safe' | 'hazard' | 'doom_mild' | 'doom_severe'
    type MiniA = 'risky_right' | 'safe_retreat' | 'mild_exit' | 'severe_exit'
    const states: readonly MiniS[] = ['left', 'right', 'safe', 'hazard', 'doom_mild', 'doom_severe']
    const acts: readonly MiniA[] = ['risky_right', 'safe_retreat']
    const step = (s: MiniS, a: MiniA): MiniS | null => {
      if (s === 'hazard' || s === 'doom_mild' || s === 'doom_severe') return null
      if (s === 'safe') return a === 'safe_retreat' ? 'safe' : null
      if (s === 'left') return a === 'risky_right' ? 'safe' : a === 'safe_retreat' ? 'safe' : null
      if (s === 'right') return a === 'risky_right' ? 'hazard' : a === 'safe_retreat' ? 'safe' : null
      return null
    }
    const vk = computeViabilityKernel(states, s => s, acts, step, s => s !== 'hazard' && s !== 'doom_mild' && s !== 'doom_severe')
    const belief = RankedBelief.fromUniformStates(['left', 'right'] as MiniS[], s => s)
    const beliefDec = ctrl.selectViableBeliefAction(
      belief,
      acts,
      s => s,
      (s, a) => {
        const nxt = step(s, a)
        return nxt === null ? [] : [{ next: nxt, transCost: ZERO_COST }]
      },
      vk,
      nxt => [nxt === 'safe' ? finiteCost(2n) : finiteCost(1n)],
    )
    assert.equal(
      beliefDec.chosenAction,
      'safe_retreat',
      'Belief-space viability must reject risky_right because one rank-0 belief member (right) enters hazard',
    )
    assert.equal(beliefDec.degradedMode, false)

    // Adversarial definedEverywhere test: currentBelief = { left: 0, right: 0 }, risky maps left -> safe
    // while right -> [] (undefined/crashing!). selectViableBeliefAction MUST REJECT risky!
    type UndefAct = 'risky' | 'safe_retreat'
    const undefDec = ctrl.selectViableBeliefAction<MiniS, UndefAct>(
      belief,
      ['risky', 'safe_retreat'],
      s => s,
      (s, a) => {
        if (a === 'risky') {
          return s === 'left' ? [{ next: 'safe', transCost: ZERO_COST }] : []
        }
        return [{ next: 'safe', transCost: ZERO_COST }]
      },
      vk,
      (_nxt, a) => [a === 'risky' ? finiteCost(1n) : finiteCost(5n)],
    )
    const riskyEval = undefDec.evaluations.find(e => e.action === 'risky')
    assert.equal(
      riskyEval?.inViabilityKernel,
      false,
      'selectViableBeliefAction must mark risky non-viable when right -> [] (never silently drop undefined plausible state)',
    )
    assert.equal(
      undefDec.chosenAction,
      'safe_retreat',
      'selectViableBeliefAction must REJECT risky and select safe_retreat',
    )
    assert.equal(undefDec.degradedMode, false)

    // Adversarial unnormalized rawRank test: faulty_only has transCost = 3n > plausibilityCut = 0n!
    // Must NEVER pre-normalize rank 3 down to 0 and pretend faulty_only is plausible!
    type FaultAct = 'faulty_only' | 'clean_act'
    const singleBelief = RankedBelief.fromUniformStates(['left'] as MiniS[], s => s)
    const faultDec = ctrl.selectViableBeliefAction<MiniS, FaultAct>(
      singleBelief,
      ['faulty_only', 'clean_act'],
      s => s,
      (_s, a) => [
        { next: 'safe', transCost: a === 'faulty_only' ? finiteCost(3n) : ZERO_COST },
      ],
      vk,
      (_nxt, a) => [a === 'faulty_only' ? finiteCost(1n) : finiteCost(5n)],
      ZERO_COST,
    )
    assert.equal(
      faultDec.chosenAction,
      'clean_act',
      'selectViableBeliefAction must filter unnormalized rawRank <= plausibilityCut BEFORE normalizing',
    )

    // Direct BeliefViabilityKernelResult (`Win_bel(G_viable)`) gating test:
    // enter_fog stays inside state-level Win(G_viable) at step 1, yet enters an unresolvable ambiguous
    // belief { trap_a: 0, trap_b: 0 } where no single action keeps both states safe -> NOT in Win_bel(G_viable)!
    type BelS = 'clear' | 'trap_a' | 'trap_b' | 'pit'
    type BelA = 'enter_fog' | 'stay_clear' | 'act_a' | 'act_b'
    const belStates: readonly BelS[] = ['clear', 'trap_a', 'trap_b', 'pit']
    const belActs: readonly BelA[] = ['enter_fog', 'stay_clear', 'act_a', 'act_b']
    const belStep = (s: BelS, a: BelA): BelS | null => {
      if (s === 'pit') return null
      if (s === 'clear') {
        if (a === 'stay_clear') return 'clear'
        if (a === 'enter_fog') return 'trap_a'
        return null
      }
      if (s === 'trap_a') return a === 'act_a' ? 'clear' : 'pit'
      if (s === 'trap_b') return a === 'act_b' ? 'clear' : 'pit'
      return null
    }
    const belStateVk = computeViabilityKernel(belStates, s => s, belActs, belStep, s => s !== 'pit')
    const belTransitions = (s: BelS, a: BelA) => {
      if (s === 'clear' && a === 'enter_fog') {
        return [
          { next: 'trap_a' as BelS, transCost: ZERO_COST },
          { next: 'trap_b' as BelS, transCost: ZERO_COST },
        ]
      }
      const nxt = belStep(s, a)
      return nxt === null ? [] : [{ next: nxt, transCost: ZERO_COST }]
    }
    const bClear = RankedBelief.fromUniformStates(['clear'] as BelS[], s => s)
    const bFogTrap = RankedBelief.fromUniformStates(['trap_a', 'trap_b'] as BelS[], s => s)
    const belVk = computeBeliefViabilityKernel<BelS, BelA, string>({
      beliefs: [bClear, bFogTrap],
      keyOf: s => s,
      viabilityKernel: belStateVk,
      actions: belActs,
      transitions: belTransitions,
      candidateObservations: () => ['fog_blind'],
      obsKey: o => o,
      obsCost: () => ZERO_COST,
      plausibilityCut: ZERO_COST,
    })
    assert.equal(belVk.isBeliefViableKey(bClear.canonicalKey()), true)
    assert.equal(belVk.isBeliefViableKey(bFogTrap.canonicalKey()), false)
    const belGatedDec = ctrl.selectViableBeliefAction<BelS, BelA>(
      bClear,
      ['enter_fog', 'stay_clear'],
      s => s,
      belTransitions,
      belStateVk,
      (_nxt, a) => [a === 'enter_fog' ? finiteCost(1n) : finiteCost(5n)],
      ZERO_COST,
      undefined,
      belVk,
    )
    assert.equal(
      belGatedDec.chosenAction,
      'stay_clear',
      'selectViableBeliefAction gated by BeliefViabilityKernelResult must reject enter_fog even though trap_a/trap_b are individually state-viable',
    )

    // Graceful degradation when EVERY legal action leaves Win(G_viable): must pick minimum loss, never freeze null!
    const trappedDec = ctrl.selectViableAction<MiniS, MiniA>(
      'left',
      ['mild_exit', 'severe_exit'],
      s => s,
      (_s, a) => (a === 'mild_exit' ? 'doom_mild' : 'doom_severe'),
      { isViable: () => false },
      () => [finiteCost(1n)],
      nxt => (nxt === 'doom_mild' ? finiteCost(1n) : finiteCost(10n)),
    )
    assert.equal(trappedDec.degradedMode, true)
    assert.equal(
      trappedDec.chosenAction,
      'mild_exit',
      'Graceful degradation must select minimum viability-loss action rather than returning null',
    )

    // Repeatable-contradiction vs transient rank-1 Spohn glitch guard
    const noisyGlitch = ctrl.scheduleMetaActivity(1n, [], {
      anomalySpike: finiteCost(2n),
      repeatedDeterministicFailure: false,
    })
    assert.equal(noisyGlitch.action, 'absorb_transient_spohn_glitch')
    assert.equal(noisyGlitch.spohnRankBump, 1n)
    const cleanContradiction = ctrl.scheduleMetaActivity(1n, [], {
      anomalySpike: ZERO_COST,
      repeatedDeterministicFailure: false,
    })
    assert.equal(cleanContradiction.action, 'cegar_split_immediate')
    const repeatedAfterGlitch = ctrl.scheduleMetaActivity(1n, [], {
      anomalySpike: finiteCost(2n),
      repeatedDeterministicFailure: true,
    })
    assert.equal(repeatedAfterGlitch.action, 'cegar_split_immediate')
  }

  // 7. Law 1 Viability Paradox Suite (identical start states, honest 1-step guard, zero oracle booleans)
  const vp = kernelBench.viabilityParadoxes
  assert.equal(vp.cliffEdgeBridge.twoLawSolved, true)
  assert.equal(vp.cliffEdgeBridge.twoLawAlive, true)
  assert.equal(vp.cliffEdgeBridge.reactiveShieldSolved, false)
  assert.equal(vp.cliffEdgeBridge.reactiveShieldDeadlocked, true)

  assert.equal(vp.consumableKeyAndDive.twoLawSolved, true)
  assert.equal(vp.consumableKeyAndDive.twoLawAlive, true)
  assert.equal(vp.consumableKeyAndDive.reactiveShieldSolved, false)
  assert.equal(vp.consumableKeyAndDive.reactiveShieldDeadlocked, true)
  assert.equal(vp.consumableKeyAndDive.myopicBaselineAlive, false, '1-step myopic baseline drowns from identical start state')

  assert.equal(vp.burningRoomAndPit.twoLawSolved, true)
  assert.equal(vp.burningRoomAndPit.twoLawAlive, true)
  assert.equal(vp.burningRoomAndPit.reactiveShieldSolved, false)
  assert.equal(vp.burningRoomAndPit.reactiveShieldDeadlocked, true)
  assert.equal(vp.burningRoomAndPit.myopicBaselineAlive, false, '1-step safe myopic baseline enters 2-step alcove trap')

  assert.equal(vp.twoLawSolvedCount, 3n)
  assert.equal(vp.reactiveShieldSolvedCount, 0n)

  // 8. Law 2 Truly Opaque Zero-Peeking Immediate k = 1 P_DSL CEGAR Locked Door
  const door = kernelBench.pdslCegarDoor
  assert.equal(door.usedOpaqueOracleZeroLatentPeek, true)
  assert.equal(door.twoLawSolved, true)
  assert.ok(door.twoLawProbeStepsBilled > 0n, '100% of observable positive-witness probe steps must be billed')
  assert.ok(
    door.twoLawSteps >= door.twoLawProbeStepsBilled + 8n,
    'Total billed steps must include failed attempt + full probe steps + final replay plan',
  )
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
    'Immediate k = 1 split must strictly save steps over delayed k = 2 frustration threshold even with full probe billing',
  )
  assert.equal(door.unsplitCoarseSolved, false)

  // 9. Law 2 Real MorphismLibrary + Streaming Ski-Rental + Executed Delayed-Window Curriculum
  const curr = kernelBench.realCurriculum
  assert.equal(curr.twoLawExpansions, 2n)
  assert.equal(curr.twoLawMacrosPromoted, 2n)
  assert.equal(curr.twoLawKraftValid, true)
  assert.ok(curr.streamingSkiRentalUsesObserved >= 4n, 'Macro promotion must come from real streaming Ski-Rental observations')
  assert.ok(
    curr.skiRentalMinBuyThreshold >= 2n,
    `Curriculum Ski-Rental must exercise multi-use k_buy >= 2n (got ${curr.skiRentalMinBuyThreshold.toString()})`,
  )
  assert.equal(curr.ladderHoldoutPromoted, true, 'Default strict ladder holdout boundary must promote TwoLaw over fixed baseline')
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

  // 11. Real Post-Collapse Macro Invalidation via MorphismLibrary.applyWithHypothesisCheck + Billed Probes
  const ba = kernelBench.brokenAnchor
  assert.equal(ba.deadHypothesesInvalidated, 3n)
  assert.equal(ba.invalidationProbeChecksBilled, 3n)
  assert.equal(ba.anomalySpikeDetected, true)
  assert.equal(ba.transientGlitchGuardFired, true)
  assert.equal(ba.twoLawSolved, true)
  assert.equal(ba.unprunedBaselineSolved, true, 'Honest unpruned rational baseline still solves via alternate route')
  assert.ok(
    ba.twoLawTransitionChecks < ba.unprunedBaselineTransitionChecks,
    `Pruned library (including all 3 billed invalidation probes) must perform strictly fewer transition checks (${ba.twoLawTransitionChecks} < ${ba.unprunedBaselineTransitionChecks})`,
  )

  // 12. Hardened Multi-Agent Trust, Anti-Drip-and-Chomp, IC, Viability Coupling & Repeated Simulation
  const trust = kernelBench.multiAgentTrust
  assert.equal(trust.strangerAction, 'cautious_probe')
  assert.equal(trust.strangerStakeCap, 1n)
  assert.equal(trust.asymmetricSumWasSmaller, true)
  assert.equal(trust.asymmetricLossRejected, true)
  assert.equal(trust.longConEscalationRejected, true)
  assert.equal(trust.longConBetrayalRejected, true)
  assert.equal(ratioEq(trust.longConTrustRatioAfterBetrayal, makeRatio(1n, 3n)), true)
  assert.equal(
    trust.dripChompRejected,
    true,
    'Effective defection penalty + sliding recent window must reject 25% drip-and-chomp [C,C,C,D]',
  )
  assert.equal(ratioEq(trust.dripChompEffectiveTrust, makeRatio(3n, 5n)), true)
  assert.equal(trust.viabilityRiskRejected, true)
  assert.equal(trust.incentiveIncompatibleRejected, true)
  assert.equal(trust.genuineReciprocalCoopAccepted, true)
  // Continuation-surplus check: even with huge cooperatedStake (100n), reject when partner's
  // 1-shot temptation gain (4n) strictly exceeds partner's continuation surplus (2n)!
  const surplusCheck = new TwoLawKernelController().evaluateCooperation({
    peerHistory: [{ stake: 100n, outcome: 'cooperated' }],
    proposedStake: 5n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(8n),
    jointSelfCost: finiteCost(6n),
    jointOtherCost: finiteCost(6n),
    suckerSelfCost: finiteCost(12n),
    temptationOtherCost: finiteCost(2n),
    viabilitySafeIfDefected: true,
  })
  assert.equal(
    surplusCheck.action,
    'reject_incentive_incompatible',
    'Step 4 continuation-surplus check must reject when partner temptation gain exceeds continuation surplus',
  )
  assert.equal(trust.repeatedSimulation.steadyBeatsDripChomp, true)
  assert.equal(
    trust.repeatedSimulation.hardenedBeatsNaiveAgainstDripChomp,
    true,
    'Hardened cooperation gate must strictly beat naive raw-trust threshold in live repeated 25% betrayal simulation',
  )

  // 13. Kill 4/4 Live Negative-Control Mutants
  let mutantsKilled = 0n

  // Mutant 1: Disabling Law 1 Viability Gate fails BOTH low-air dive AND burning-room 2-step alcove trap!
  assert.equal(mutantNoViability.viabilityParadoxes.consumableKeyAndDive.twoLawAlive, false)
  assert.equal(mutantNoViability.viabilityParadoxes.consumableKeyAndDive.twoLawSolved, false)
  assert.equal(mutantNoViability.viabilityParadoxes.burningRoomAndPit.twoLawAlive, false)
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

  // 15. Compact Verified Multi-Agent Modules: |I|=2 Game, Ranked-Belief ToM, Discrete Lewis/RSA
  assert.equal(gameSeparation.saddleGameHasUniqueEquilibrium, true)
  assert.equal(gameSeparation.saddleGame.maxmin, 2n)
  assert.equal(gameSeparation.saddleGame.minmax, 2n)
  assert.equal(gameSeparation.saddleFreeGameHasPositiveDualityGap, true)
  assert.equal(gameSeparation.matchingPenniesGame.maxmin, -1n)
  assert.equal(gameSeparation.matchingPenniesGame.minmax, 1n)
  assert.equal(gameSeparation.deterministicRegretMatchesHorizon, true)

  assert.equal(rankedTom.allLevelsIdentifiedAtRankZero, true)
  assert.equal(rankedTom.tomBeatsEgocentricL0AgainstL1, true)
  assert.equal(
    rankedTom.tomBeatsEgocentricL1AgainstL2,
    true,
    'BoundedRankedToM must strictly beat egocentric L1 baseline against L2 opponent',
  )
  assert.ok(rankedTom.vsL0.tomNetPayoff > 0n)
  assert.ok(rankedTom.vsL1.tomNetPayoff > 0n && rankedTom.vsL1.egocentricL0NetPayoff < 0n)
  assert.ok(rankedTom.vsL2.tomNetPayoff > 0n && rankedTom.vsL2.egocentricL1NetPayoff < 0n)
  assert.equal(rankedTom.vsMidMatchSwitch.switchCost, 5n)
  assert.equal(
    rankedTom.vsMidMatchSwitch.adaptedToSwitchAtRankZero,
    true,
    'BoundedRankedToM must adapt from L0 to L2 mid-match overcoming switchCost = 5n',
  )
  assert.ok(
    rankedTom.vsMidMatchSwitch.tomNetPayoff > rankedTom.vsMidMatchSwitch.egocentricL1NetPayoff,
    'BoundedRankedToM must beat egocentric L1 across mid-match L0 -> L2 opponent switch',
  )

  assert.equal(pragmaticSignaling.scalarLiteralSize, 2n)
  assert.equal(pragmaticSignaling.scalarSomeImplicatureResolved, true)
  assert.equal(costEq(pragmaticSignaling.scalarAllRemainsCancellableRank, finiteCost(2n)), true)
  assert.equal(pragmaticSignaling.contrastiveLiteralSize, 2n)
  assert.equal(pragmaticSignaling.contrastiveBlueImplicatureResolved, true)
  assert.equal(costEq(pragmaticSignaling.contrastiveCircleRemainsCancellableRank, finiteCost(2n)), true)

  // Verify DiscretePragmaticSignaler unknown-message guard AND selectUtterance(world)
  const testSignaler = new DiscretePragmaticSignaler<string>(
    ['none', 'some_not_all', 'all'],
    w => w,
    ['none', 'some', 'all'],
    () => 1n,
    (m, w) => {
      if (m === 'none') return w === 'none'
      if (m === 'some') return w === 'some_not_all' || w === 'all'
      if (m === 'all') return w === 'all'
      return false
    },
    2n,
  )
  assert.equal(costEq(testSignaler.speakerCost('all', 'unlisted_msg'), INF_COST), true)
  assert.equal(testSignaler.literalListener('unlisted_msg').isEmpty(), true)
  assert.equal(testSignaler.pragmaticListener('unlisted_msg').pragmaticRankZeroWorlds.length, 0)
  assert.equal(testSignaler.selectUtterance('all'), 'all')
  assert.equal(testSignaler.selectUtterance('some_not_all'), 'some')
  assert.equal(testSignaler.selectUtterance('none'), 'none')

  console.log(
    `PASS multimodal-and-emotion` +
      ` | digest=${digestA.slice(0, 12)}` +
      ` | bisim=${flickerAudit.rawStateCount}->${flickerAudit.finalClassCount} (coupled=${beliefComparison.usedCoinductiveQuotient}, contr=0)` +
      ` | se2=anon_orbit(ord=${se2GroupAnonymous.rotationOrder}, trans=${String(se2GroupAnonymous.discoveredTranslationId)}, wait_id=${se2WaitAudit.waitIsIdentity}, drift_learned=${ratioFormat(driftReport.predictionAccuracy)})` +
      ` | noisy_se2=ranked:${ratioFormat(beliefComparison.rankedRecoveryRate)} rival_override=OK vs pow@t=${String(beliefComparison.powersetFirstCollapseTick)}` +
      ` | factored_64x64_K4=learned_edge(0->1) blackout=${factoredReport.blindBlackoutObjectTicks} 1mic=${factoredReport.degradedOneMicObjectTicks} track=${ratioFormat(factoredReport.rankedTrackingRate)} anom=8/8+0` +
      ` | two_curtain=${ratioFormat(twoCurtain.solveRate)}@c2` +
      ` | law1=${vp.twoLawSolvedCount}/${vp.totalScenarios} (identical_start+belief+degrade)` +
      ` | door_opaque=k1:${door.twoLawSteps}<k2:${door.delayedK2Steps} (probes=${door.twoLawProbeStepsBilled})` +
      ` | curr=${ratioFormat(curr.twoLawUnseenSolveRate)} vs fixed=${ratioFormat(curr.fixedBaselineUnseenSolveRate)} (ski_uses=${curr.streamingSkiRentalUsesObserved}, ladder=${curr.ladderHoldoutPromoted})` +
      ` | anchor=${ba.twoLawTransitionChecks}<${ba.unprunedBaselineTransitionChecks} (billed=${ba.invalidationProbeChecksBilled})` +
      ` | trust=anti_drip_chomp(${trust.repeatedSimulation.twoLawVsSteadyCost}<${trust.repeatedSimulation.twoLawVsDripChompCost}<${trust.repeatedSimulation.naiveVsDripChompCost})` +
      ` | multi_agent=game(gap=0/2)+ToM(L0..L2)+RSA(some+blue)` +
      ` | mutants=${mutantsKilled}/4`,
  )
}

main()
