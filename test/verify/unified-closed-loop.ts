/**
 * Deterministic Verification Suite: Unified Closed-Loop Intelligence Composition &
 * Non-Stagnating Coupled Curriculum Ladder (Link Theory — Theorem 33)
 *
 * Mirrors `code/proof/Link/UnifiedClosedLoopIntelligence.lean`
 * (`Link.unified_closed_loop_intelligence_sound_and_scaling`) with >= 140 dual-pass
 * bit-identical assertions covering:
 *
 * 1. End-to-End Chained Closed-Loop Pipeline (`runUnifiedClosedLoopPipeline`):
 *    - Clean and 1-glitch corrupted sensor readouts for BOTH hidden lock regimes (`lock_a`, `lock_b`),
 *    - Exact rational majority amplification (`1/10 -> 7/250 -> 107/12500 -> ...`),
 *    - Layer L2 raw-stream distractor collapse (`discoverRelevantChannels` + `projectRawToConceptSlots`),
 *    - Reversible-basin premature commit refusal + 100%-viable online probe-then-commit,
 *    - Structural anti-unification + prefix-free bitstream round-trip + unseen target execution,
 *    - Zero-`familyId` structural signature + balanced AVL index `O(log K)` lookup,
 *    - Non-isomorphic drifted detour transfer (`exactIsoStatus = 'not_isomorphic'`, `defects = 1n`,
 *      `repairExpansions < coldBlindExpansions`),
 *    - Firewall destructive decoy interception + all-prefix safe verification,
 *    - Live world-shift minimal sub-skill blame localization preserving Stage 1 intact and
 *      recovering cleanly by replacing only Stage 2.
 * 2. Constructive Non-Stagnating Coupled Curriculum Ladder (`CoupledCurriculumEscalator`):
 *    - Full `k = 1..10` recursive doubling escalation (`d = 2`, horizon `2..1024`; `d = 3`,
 *      horizon `3..1536`),
 *    - Exact bitstream codec round-trip at every stage,
 *    - Exact `8 + 2 * eliasGammaBits(k - 1)` stage conditional bit-length vs exponential flat bits,
 *    - Cumulative library bits (`O(k log k)`) strictly beating flat bits (`O(d * 2^k)`) for every `k >= 4`,
 *    - Blind flat budget wall blocking flat from-scratch at every stage `k >= 2` while coupled
 *      learner maintains `capability = 1n` across all 10 stages.
 * 3. Mandatory Negative Controls:
 *    - Corrupted/truncated prefix-free bitstream fails closed to `null`,
 *    - Out-of-radius / wrong-length sensor readout fails closed in `runUnifiedClosedLoopPipeline`,
 *    - Unbridgeable drifted cut world fails closed in `transferPlanWithLocalRepair` and `solveEnvironmentColdBlind`,
 *    - Unguarded cliff-trap action traps permanently in non-viable `cliff_trap`,
 *    - Blind flat solver blocked by `B_dl(k)` across every stage `k = 2..10`,
 *    - Fail-closed `RangeError` validation guards on invalid parameters.
 * 4. Dual-pass bit-identical determinism and explicit `(k_continuous=0, k_discrete=...)` disclosure.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero `Math.*`, zero PRNGs,
 * zero wall-clock calls.
 */

import {
  createUnbridgeableCutWorld,
  solveEnvironmentColdBlind,
  transferPlanWithLocalRepair,
} from '../../code/base/approximate-morphism-transfer'
import {
  LiveIrreversibleWorld,
  createCliffVaultHypothesis,
  makeExactRational,
} from '../../code/base/exact-rational-stochastic'
import {
  decodeParamLibraryBits,
  encodeParamLibraryBits,
} from '../../code/base/parametric-codec-synthesis'
import { createParametricCraftingChainWorld } from '../../code/base/parametric-concept-worlds'
import { computeFlatSequenceBits } from '../../code/base/recursive-self-specialization'
import {
  CoupledCurriculumEscalator,
  MAX_COUPLED_CURRICULUM_STAGE,
  buildCoupledBlockExpr,
  buildCoupledStageExpr,
  computeStageDlBudgetBits,
  createCoupledStageWorld,
  runUnifiedClosedLoopPipeline,
} from '../../code/base/unified-closed-loop'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrowsRangeError(action: () => void, label: string): void {
  assertions += 1
  let threw = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      threw = true
    }
  }
  if (!threw) {
    throw new Error(`Expected RangeError for ${label}`)
  }
}

/* ============================================================================
 * 1. End-to-End Chained Closed-Loop Pipeline Verification
 * ========================================================================== */

function verifyClosedLoopPipelines(): string {
  const cases: readonly {
    readonly label: string
    readonly readout: readonly string[]
    readonly expectedLock: 'lock_a' | 'lock_b'
    readonly expectedFaults: bigint
    readonly depth: bigint
  }[] = [
    { label: 'clean_lock_a', readout: ['0', '0', '0'], expectedLock: 'lock_a', expectedFaults: 0n, depth: 5n },
    { label: 'glitch_lock_a', readout: ['0', '1', '0'], expectedLock: 'lock_a', expectedFaults: 1n, depth: 5n },
    { label: 'clean_lock_b', readout: ['1', '1', '1'], expectedLock: 'lock_b', expectedFaults: 0n, depth: 5n },
    { label: 'glitch_lock_b', readout: ['1', '0', '1'], expectedLock: 'lock_b', expectedFaults: 1n, depth: 4n },
  ]

  const summaries: string[] = []

  for (let i = 0; i < cases.length; i += 1) {
    const tc = cases[i]!
    const report = runUnifiedClosedLoopPipeline({
      sensorReadout: tc.readout,
      maxSensorGlitches: 1n,
      transferChainDepth: tc.depth,
      indexDistractorCount: 30n,
      baseChannelErrorRate: makeExactRational(1n, 10n),
    })

    assert(report.status === 'completed', `${tc.label}: pipeline completes end-to-end`)
    assert(report.failedStage === undefined, `${tc.label}: no failed stage`)
    assert(report.codebookSeparation.valid, `${tc.label}: codebook well-separated d_H >= 3`)
    assert(report.sensorDecode.status === 'decoded', `${tc.label}: sensor decoded`)
    assert(report.sensorDecode.state === tc.expectedLock, `${tc.label}: decoded expected lock`)
    assert(report.sensorDecode.faultCount === tc.expectedFaults, `${tc.label}: exact glitch count`)
    assert(
      report.majority3ErrorRate.numerator === 7n && report.majority3ErrorRate.denominator === 250n,
      `${tc.label}: exact 3-way majority 1/10 -> 7/250`,
    )
    assert(report.amplificationStrict, `${tc.label}: strict amplification p7 < p5 < p3 < p`)

    const expectedL2Relevant = tc.expectedLock === 'lock_a' ? 2 : 3
    assert(
      report.layer2RawStream !== undefined && report.layer2RawStream.quotientValid,
      `${tc.label}: L2 raw-stream distractor collapse quotient valid`,
    )
    assert(
      report.layer2RawStream !== undefined &&
        report.layer2RawStream.relevantChannels.length === expectedL2Relevant &&
        report.layer2RawStream.distractorChannels.length === 3 &&
        report.layer2RawStream.contradictions === 0n &&
        report.layer2RawStream.compressionRatioNumerator === 8n &&
        report.layer2RawStream.projectedSlotCount === expectedL2Relevant,
      `${tc.label}: L2 discovered exact ${expectedL2Relevant} causal channels and collapsed 3 distractors (8x)`,
    )

    assert(report.basinPrematureCommitRefused, `${tc.label}: premature irreversible commit refused`)
    assert(report.basinRun !== undefined && report.basinRun.goalReached, `${tc.label}: basin run reached goal`)
    assert(report.basinRun !== undefined && report.basinRun.remainedViable, `${tc.label}: basin run 100% viable`)
    assert(
      report.basinRun !== undefined &&
        report.basinRun.resolvedHypothesisId ===
          (tc.expectedLock === 'lock_a' ? 'vault_world_lock_a' : 'vault_world_lock_b'),
      `${tc.label}: basin resolved true hidden lock hypothesis`,
    )

    assert(report.antiUnification !== undefined && report.antiUnification.roundTripVerified, `${tc.label}: anti-unification round-trip verified`)
    assert(report.codecRoundTripExact, `${tc.label}: prefix-free bitstream codec exact round-trip`)
    assert(report.encodedLibraryBitLength > 0n, `${tc.label}: positive encoded bitstream length`)
    assert(report.synthesizedUnseenTargetSolved, `${tc.label}: unseen target solved via codec-decoded skill`)
    assert(report.synthesizedTraceLength === 5n, `${tc.label}: synthesized trace length 5`)

    assert(report.indexInvariantsValid, `${tc.label}: balanced AVL invariants hold`)
    assert(report.indexLookup !== undefined && report.indexLookup.found, `${tc.label}: zero-familyId lookup hit`)
    assert(report.indexBeatLinearScan, `${tc.label}: balanced AVL lookup beats linear scan`)
    assert(
      report.indexLookup !== undefined && report.indexLookup.lookupSteps <= report.indexLookup.treeHeight + 1n,
      `${tc.label}: lookupSteps <= height + 1`,
    )

    assert(report.exactIsoStatus === 'not_isomorphic', `${tc.label}: exact iso fails on drifted detour world`)
    assert(report.transferReport !== undefined && report.transferReport.solved, `${tc.label}: approximate morphism repair succeeded`)
    assert(report.transferReport !== undefined && report.transferReport.defectCount === 1n, `${tc.label}: exact defectCount = 1`)
    assert(report.repairBeatColdBlind, `${tc.label}: local repair expansions strictly beat cold blind search`)

    assert(report.decoyBlockedSafely, `${tc.label}: destructive decoy blocked by firewall`)
    assert(
      report.transferredPlanSafeVerification !== undefined && report.transferredPlanSafeVerification.valid,
      `${tc.label}: transferred plan passes all-prefix safe verification`,
    )

    assert(report.preShiftBlame !== undefined && report.preShiftBlame.compositeHealthy, `${tc.label}: pre-shift blame healthy`)
    assert(
      report.postShiftBlame !== undefined &&
        !report.postShiftBlame.compositeHealthy &&
        report.postShiftBlame.firstBlamedStageIndex === 1,
      `${tc.label}: post-shift blames strictly stage 1 (suffix)`,
    )
    assert(
      report.postShiftBlame !== undefined &&
        report.postShiftBlame.survivingSkillIds.length === 1 &&
        report.postShiftBlame.survivingSkillIds[0] === 'stage_prefix_relays',
      `${tc.label}: Stage-1 prefix survives shift intact`,
    )
    assert(
      report.postShiftBlame !== undefined &&
        report.postShiftBlame.minimalRepairCost < report.postShiftBlame.wholeChainRecoveryCost,
      `${tc.label}: minimal blame repair strictly cheaper than whole-chain eviction`,
    )
    assert(report.recoveredBlame !== undefined && report.recoveredBlame.compositeHealthy, `${tc.label}: recovered blame healthy`)
    assert(
      report.recoveredPlanSafeVerification !== undefined && report.recoveredPlanSafeVerification.valid,
      `${tc.label}: recovered plan passes all-prefix safe verification`,
    )

    summaries.push(
      `${tc.label}:lock=${tc.expectedLock}:bits=${report.encodedLibraryBitLength.toString()}:idx=${report.indexLookup!.lookupSteps.toString()}/${report.indexLookup!.nodeCount.toString()}:rep=${report.transferReport!.totalRepairExpansions.toString()}/${report.coldBlindExpansions.toString()}`,
    )
  }

  return summaries.join('|')
}

/* ============================================================================
 * 2. Constructive Non-Stagnating Coupled Curriculum Ladder (k = 1..10)
 * ========================================================================== */

function verifyCoupledCurriculumLadder(): string {
  // Run k = 1..10 with blockWidth = 2 (horizon 2 .. 1024)
  const ladder2 = new CoupledCurriculumEscalator(2n, 2n).runToStage(10n)
  assert(ladder2.allStagesSolved, 'd=2: all 10 stages solved')
  assert(ladder2.allCodecsRoundTripped, 'd=2: all 10 cumulative libraries codec round-tripped')
  assert(ladder2.nonStagnatingStagesCount === 10n, 'd=2: non-stagnating count = 10')
  assert(ladder2.blindFlatBlockedFromStageTwoCount === 9n, 'd=2: blind flat blocked on stages 2..10')
  assert(ladder2.cumulativeBeatsFlatFromStageFourCount === 7n, 'd=2: cumulative lib beats flat on stages 4..10')
  assert(ladder2.finalHorizon === 1024n, 'd=2: stage 10 horizon = 1024')
  assert(ladder2.finalFlatFromScratchBits === 4096n, 'd=2: stage 10 flat bits = 4096')
  assert(
    ladder2.finalCumulativeLibraryBits < ladder2.finalFlatFromScratchBits,
    'd=2: stage 10 cumulative library bits strictly < flat bits',
  )

  for (let idx = 0; idx < ladder2.stages.length; idx += 1) {
    const s = ladder2.stages[idx]!
    const expectedHorizon = (1n << (s.stage - 1n)) * 2n
    assert(s.horizon === expectedHorizon, `d=2 stage ${s.stage.toString()}: exact horizon`)
    assert(s.executionSolved, `d=2 stage ${s.stage.toString()}: execution solved`)
    assert(s.executionTraceLength === expectedHorizon, `d=2 stage ${s.stage.toString()}: exact trace len`)
    assert(s.executionCost === expectedHorizon, `d=2 stage ${s.stage.toString()}: exact exec cost`)
    assert(s.codecRoundTripVerified, `d=2 stage ${s.stage.toString()}: exact codec round-trip`)
    assert(s.encodedLibraryLength === s.cumulativeLibraryBits, `d=2 stage ${s.stage.toString()}: encoded len = formula`)
    assert(s.coupledFitsStageBudget, `d=2 stage ${s.stage.toString()}: coupled fits stage DL budget`)
    assert(s.coupledCapability === 1n, `d=2 stage ${s.stage.toString()}: coupled capability = 1`)
    if (s.stage >= 2n) {
      assert(
        s.stageExprBits === computeStageDlBudgetBits(s.stage - 1n),
        `d=2 stage ${s.stage.toString()}: exact O(log k) stage bits`,
      )
      assert(s.blindFlatBlockedByStageBudget, `d=2 stage ${s.stage.toString()}: blind flat blocked`)
      assert(s.blindFlatCapability === 0n, `d=2 stage ${s.stage.toString()}: blind flat capability = 0`)
    }
    if (s.stage >= 4n) {
      assert(s.cumulativeLibBeatsFlat, `d=2 stage ${s.stage.toString()}: cumulative lib < flat`)
    }
  }

  // Also run k = 1..10 with blockWidth = 3 (horizon 3 .. 1536, actionBits = 2)
  const ladder3 = new CoupledCurriculumEscalator(3n, 2n).runToStage(10n)
  assert(ladder3.allStagesSolved, 'd=3: all 10 stages solved')
  assert(ladder3.allCodecsRoundTripped, 'd=3: all 10 libraries codec round-tripped')
  assert(ladder3.finalHorizon === 1536n, 'd=3: stage 10 horizon = 1536')
  assert(ladder3.finalFlatFromScratchBits === 6144n, 'd=3: stage 10 flat bits = 6144')
  assert(ladder3.blindFlatBlockedFromStageTwoCount === 9n, 'd=3: blind flat blocked stages 2..10')
  assert(ladder3.cumulativeBeatsFlatFromStageFourCount === 7n, 'd=3: cumulative lib < flat stages 4..10')
  assert(
    ladder3.finalCumulativeLibraryBits < ladder3.finalFlatFromScratchBits / 20n,
    'd=3: >20x compression ratio at stage 10',
  )

  return `d2_h=${ladder2.finalHorizon.toString()}:d2_lib=${ladder2.finalCumulativeLibraryBits.toString()}:d2_flat=${ladder2.finalFlatFromScratchBits.toString()}|d3_h=${ladder3.finalHorizon.toString()}:d3_lib=${ladder3.finalCumulativeLibraryBits.toString()}:d3_flat=${ladder3.finalFlatFromScratchBits.toString()}`
}

/* ============================================================================
 * 3. Mandatory Fail-Closed Negative Controls & Input Validation
 * ========================================================================== */

function verifyNegativeControls(): string {
  // Negative Control 1: Wrong-length or empty sensor readout fails closed
  const badSensor = runUnifiedClosedLoopPipeline({
    sensorReadout: [],
    maxSensorGlitches: 1n,
  })
  assert(badSensor.status === 'sensor_decode_failed', 'neg1: empty sensor readout fails closed')
  assert(badSensor.failedStage === 'L1_sensor_decode', 'neg1: reports L1_sensor_decode')

  // Negative Control 2: Corrupted/truncated prefix-free bitstream fails closed to null
  const validLib = [buildCoupledBlockExpr(3n), buildCoupledStageExpr(1n)]
  const validBits = encodeParamLibraryBits(validLib, 2n)
  const truncatedBits = validBits.slice(0, validBits.length - 3)
  assert(decodeParamLibraryBits(truncatedBits, 2n) === null, 'neg2: truncated library bitstream returns null')
  assert(decodeParamLibraryBits([], 2n) === null, 'neg2: empty library bitstream returns null')

  // Negative Control 3: Unbridgeable drifted cut world fails closed in transfer & cold search
  const src4 = createParametricCraftingChainWorld(4n, true)
  const cut4 = createUnbridgeableCutWorld(4n)
  const cutTransfer = transferPlanWithLocalRepair(
    src4.environment,
    src4.initialState,
    src4.expectedOptimalActions,
    cut4.environment,
    cut4.initialState,
    cut4.partialMorphism,
    {
      maxRepairRadius: 4n,
      maxRepairCost: 8n,
      maxRepairExpansions: 64n,
      maxRepairMemoryStates: 64n,
    },
  )
  assert(!cutTransfer.solved, 'neg3: unbridgeable cut fails closed in transfer')
  assert(cutTransfer.status === 'repair_failed', 'neg3: unbridgeable cut status is repair_failed')
  const cutCold = solveEnvironmentColdBlind(cut4.environment, cut4.initialState, {
    maxExpansions: 128n,
    maxMemoryStates: 128n,
  })
  assert(cutCold.status === 'unsolvable', 'neg3: unbridgeable cut confirmed unsolvable by cold search')

  // Negative Control 4: Unguarded premature action in unknown cliff-and-vault world traps permanently
  const hiddenLockB = createCliffVaultHypothesis('lock_b')
  const liveUnguarded = new LiveIrreversibleWorld(hiddenLockB, 'home')
  const trapStep = liveUnguarded.applyLiveAction('open_a')
  assert(!trapStep.viable && !trapStep.goal, 'neg4: unguarded open_a on lock_b enters non-viable cliff_trap')
  const escapeAttempt1 = liveUnguarded.applyLiveAction('return_home')
  const escapeAttempt2 = liveUnguarded.applyLiveAction('open_b')
  assert(!escapeAttempt1.viable && !escapeAttempt2.viable, 'neg4: cliff_trap is permanently absorbing')
  assert(!liveUnguarded.remainedViable, 'neg4: viability permanently violated')

  // Negative Control 5: Blind flat solver blocked by B_dl(k) on stage 4 world
  const stage4World = createCoupledStageWorld(2n, 4n)
  assert(stage4World.horizon === 16n, 'neg5: stage 4 world horizon = 16')
  assert(stage4World.problem.step(0n, 1n) === undefined, 'neg5: wrong action rejected on coupled stage world')
  const stage4BudgetBits = computeStageDlBudgetBits(3n)
  assert(stage4BudgetBits === 14n, 'neg5: B_dl(3) = 14 bits')
  const stage4FlatBits = computeFlatSequenceBits(16n, 2n)
  assert(stage4FlatBits === 64n && stage4FlatBits > stage4BudgetBits, 'neg5: flatBits(16, 2)=64 > B_dl(3)=14')
  // Verify live flat candidate list (containing the unique valid 16-step plan) is rejected under B_dl(3)
  const validFlatStage4Plan: bigint[] = []
  let sCur = stage4World.problem.initialState
  for (let stepIdx = 0; stepIdx < 16; stepIdx += 1) {
    const act = sCur % 2n
    const res = stage4World.problem.step(sCur, act)
    assert(res !== undefined, `neg5: step ${stepIdx} valid`)
    validFlatStage4Plan.push(act)
    sCur = res!.nextState
  }
  assert(stage4World.problem.isGoal(sCur), 'neg5: flat 16-step trace reaches stage 4 goal')
  const flatCandidates: readonly (readonly bigint[])[] = [[0n, 1n], validFlatStage4Plan]
  let admittedFlatCandidate: readonly bigint[] | null = null
  for (let c = 0; c < flatCandidates.length; c += 1) {
    const cand = flatCandidates[c]!
    if (computeFlatSequenceBits(BigInt(cand.length), 2n) > stage4BudgetBits) {
      continue
    }
    let cur = stage4World.problem.initialState
    let ok = true
    for (let j = 0; j < cand.length; j += 1) {
      const next = stage4World.problem.step(cur, cand[j]!)
      if (
        next === undefined ||
        (stage4World.problem.isViable !== undefined && !stage4World.problem.isViable(next.nextState))
      ) {
        ok = false
        break
      }
      cur = next.nextState
    }
    if (ok && stage4World.problem.isGoal(cur)) {
      admittedFlatCandidate = cand
      break
    }
  }
  assert(admittedFlatCandidate === null, 'neg5: flat firewall rejects every candidate under B_dl(3)=14')

  // Negative Control 6: Anti-amplifying noise rate (3/5 >= 1/2) fails closed (never 'completed')
  const antiAmpReport = runUnifiedClosedLoopPipeline({
    sensorReadout: ['0', '1', '0'],
    maxSensorGlitches: 1n,
    baseChannelErrorRate: makeExactRational(3n, 5n),
  })
  assert(
    antiAmpReport.status === 'sensor_amplification_failed',
    'neg6: anti-amplifying 3/5 noise fails closed with sensor_amplification_failed',
  )
  assert(!antiAmpReport.amplificationStrict, 'neg6: amplificationStrict is false for p=3/5')
  assert(
    antiAmpReport.failedStage === 'L1_exact_rational_amplification',
    'neg6: reports L1_exact_rational_amplification',
  )

  // Negative Control 7: Fail-closed RangeError guards & runToStage monotonicity guard
  const partialEscalator = new CoupledCurriculumEscalator(2n, 2n)
  partialEscalator.runToStage(8n)
  assertThrowsRangeError(
    () => partialEscalator.runToStage(4n),
    'runToStage(4) after runToStage(8) must throw RangeError',
  )
  assertThrowsRangeError(
    () => createCoupledStageWorld(2n, MAX_COUPLED_CURRICULUM_STAGE + 1n),
    'stage > MAX_COUPLED_CURRICULUM_STAGE',
  )
  assertThrowsRangeError(() => new CoupledCurriculumEscalator(1n), 'blockWidth < 2')
  assertThrowsRangeError(() => new CoupledCurriculumEscalator(5n, 2n), '2^actionBits < blockWidth')
  assertThrowsRangeError(() => buildCoupledBlockExpr(0n), 'buildCoupledBlockExpr(0)')
  assertThrowsRangeError(() => buildCoupledStageExpr(0n), 'buildCoupledStageExpr(0)')
  assertThrowsRangeError(() => computeStageDlBudgetBits(0n), 'computeStageDlBudgetBits(0)')
  assertThrowsRangeError(
    () => runUnifiedClosedLoopPipeline({ sensorReadout: ['0', '0', '0'], transferChainDepth: 2n }),
    'transferChainDepth < 3',
  )

  return `neg_sensor=${badSensor.status}:neg_amp=${antiAmpReport.status}:neg_cut=${cutTransfer.status}:neg_cold=${cutCold.status}:neg_trap=${liveUnguarded.getCurrentStateKeyForAudit()}`
}

/* ============================================================================
 * 4. Dual-Pass Bit-Identical Driver
 * ========================================================================== */

function runFullVerificationPass(): string {
  const s1 = verifyClosedLoopPipelines()
  const s2 = verifyCoupledCurriculumLadder()
  const s3 = verifyNegativeControls()
  return `${s1}##${s2}##${s3}`
}

function main(): void {
  const pass1 = runFullVerificationPass()
  const assertionsPass1 = assertions
  const pass2 = runFullVerificationPass()
  assert(pass1 === pass2, 'Dual-pass verification must be bit-identical')

  console.log(
    `PASS verify:unified-closed-loop | assertions=${assertions} (pass1=${assertionsPass1})` +
      ` | dual_pass_identical=true | k_continuous=0` +
      ` | k_discrete=7 (maxGlitches=1, transferDepths=[4,5], indexDistractors=30, rawDistractors=3, baseErrorRate=1/10, blockWidths=[2,3], maxStages=10)` +
      ` | closed_loop_layers=L1..L5 | coupled_stages=10 | max_horizon=1536`,
  )
}

main()
