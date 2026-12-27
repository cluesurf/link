/**
 * Live End-to-End Hardened Theory Demo (Link Theory — Theorems 29 to 33)
 *
 * Crisp, deterministic showcase printing all five hardened breakthroughs live with
 * zero floating-point numbers, zero `Math.*`, zero PRNGs, and zero wall-clock calls:
 *
 * 1. Prefix-free bitstream codec round-trip + nested call-site arguments + automatic
 *    Plotkin structural anti-unification MDL compression (Theorem 29).
 * 2. Approximate morphism bounded-repair transfer solving a drifted non-isomorphic world
 *    (`exact_iso=not_isomorphic`, `repair_expansions << cold_expansions`) (Theorem 30).
 * 3. Zero-`familyId` balanced AVL skill index (`O(log K)` vs linear-scan bloat) + automatic
 *    2-slot parameter binding + minimal sub-skill blame localization (Theorem 31).
 * 4. Exact rational `Q >= 0` majority amplification (`1/10 -> 7/250`, `3/5 -> 81/125`) +
 *    costly/imperfect verifier refinement + safe reversible-basin exploration (Theorem 32).
 * 5. Unified closed-loop pipeline (L1 -> L5) + non-stagnating coupled curriculum ladder
 *    (`k = 1..8`, `horizon = 3..384`, cumulative library bits strictly sub-exponential
 *    vs flat bits) (Theorem 33).
 */

import {
  createDriftedDetourRelayWorld,
  solveEnvironmentColdBlind,
  transferPlanWithLocalRepair,
} from '../code/base/approximate-morphism-transfer'
import { discoverWorldIsomorphism } from '../code/base/autonomous-isomorphism'
import {
  BalancedSkillIndex,
  bindMultiSlotTemplateArguments,
  buildCompleteBalancedIndex,
  computeHonestMultiSkillBatchCost,
  localizeTwoStageCompositeBlame,
} from '../code/base/autonomous-skill-indexing'
import type { BranchSkillExpr } from '../code/base/branching-parameterized-skills'
import {
  ProxyVerifierRefiner,
  ReversibleBasinExplorer,
  computeCostlyVerifierPlan,
  createCliffAndVaultWorld,
  exactMajority3FailureRate,
  exactMajorityKFailureRate,
  makeExactRational,
} from '../code/base/exact-rational-stochastic'
import {
  DUAL_STAGE_LIBRARY,
  antiUnifyActionTraces,
  createDualStageNestedWorld,
  createTargetPlanNat,
  decodeParamLibraryBits,
  encodeParamLibraryBits,
  executeParamSkill,
  targetFamilyActionBits,
} from '../code/base/parametric-codec-synthesis'
import { createParametricCraftingChainWorld } from '../code/base/parametric-concept-worlds'
import {
  CoupledCurriculumEscalator,
  runUnifiedClosedLoopPipeline,
} from '../code/base/unified-closed-loop'
import type { UniversalDiscreteProblem } from '../code/base/universal-solver'

function formatRat(r: { readonly numerator: bigint; readonly denominator: bigint }): string {
  return `${r.numerator.toString()}/${r.denominator.toString()}`
}

function assertDemo(condition: boolean, message: string): void {
  if (!condition) {
    throw new Error(`Hardened theory demo assertion failed: ${message}`)
  }
}

function demoBreakthrough1CodecAndAntiUnification(): void {
  console.log('=== 1. Prefix-Free Bitstream Codec, Call-Site Args & Structural Anti-Unification (Thm 29) ===')
  const familySize = 6
  const actionBits = targetFamilyActionBits(familySize)
  const traces = [0, 1, 2, 3, 4, 5].map((t) => createTargetPlanNat(familySize, t))
  const synth = antiUnifyActionTraces(traces, actionBits)
  if (synth === null || synth.bitstreamMdl === undefined) {
    throw new Error('Demo 1 anti-unification failed')
  }

  const encoded = encodeParamLibraryBits([synth.template], actionBits)
  const decoded = decodeParamLibraryBits(encoded, actionBits)
  const roundTripOk = decoded !== null && decoded.rest.length === 0 && decoded.value.length === 1

  const dualWorld = createDualStageNestedWorld()
  const dualExec = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [99n],
      maxCallDepth: 3n,
      maxTotalSteps: 12n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )

  assertDemo(roundTripOk, 'Breakthrough 1: prefix-free bitstream round-trip must succeed')
  assertDemo(synth.bitstreamMdl.bitsSaved > 0n, 'Breakthrough 1: MDL bitsSaved must be positive')
  assertDemo(
    dualExec.status === 'ok' && dualExec.reachedGoal,
    'Breakthrough 1: nested call-site argument execution must reach goal',
  )

  console.log(
    `  anti_unify_traces=${traces.length} | param_slots=${synth.parameterCount}` +
      ` | lib_bits=${synth.bitstreamMdl.libraryBits.toString()}` +
      ` | encoded_total_bits=${synth.bitstreamMdl.totalEncodedBits.toString()}` +
      ` | flat_bits=${synth.bitstreamMdl.flatFamilyBits.toString()}` +
      ` | bits_saved=${synth.bitstreamMdl.bitsSaved.toString()}` +
      ` | codec_roundtrip=${roundTripOk}`,
  )
  console.log(
    `  nested_call_args_demo: status=${dualExec.status} | goal=${dualExec.reachedGoal}` +
      ` | trace=[${dualExec.actionsExecuted.map((a) => a.toString()).join(',')}]` +
      ` | cost=${dualExec.totalCost.toString()}`,
  )
}

function demoBreakthrough2ApproximateMorphismTransfer(): void {
  console.log('\n=== 2. Approximate Morphism Bounded-Repair Transfer on Drifted World (Thm 30) ===')
  const depth = 6n
  const src = createParametricCraftingChainWorld(depth, true)
  const drifted = createDriftedDetourRelayWorld(depth, {
    detourAtStage: depth - 1n,
    costDrift: 0n,
    renamedVocabulary: true,
    includeDeadEndBranch: true,
  })
  const iso = discoverWorldIsomorphism(
    src.environment,
    src.initialState,
    drifted.environment,
    drifted.initialState,
    256n,
    64n,
  )
  const repair = transferPlanWithLocalRepair(
    src.environment,
    src.initialState,
    src.expectedOptimalActions,
    drifted.environment,
    drifted.initialState,
    drifted.partialMorphism,
    {
      maxRepairRadius: 4n,
      maxRepairCost: 6n,
      maxRepairExpansions: 128n,
      maxRepairMemoryStates: 128n,
      maxTotalDefects: 2n,
    },
  )
  const cold = solveEnvironmentColdBlind(drifted.environment, drifted.initialState, {
    maxExpansions: 512n,
    maxMemoryStates: 512n,
  })

  assertDemo(iso.status === 'not_isomorphic', 'Breakthrough 2: exact iso must report not_isomorphic')
  assertDemo(repair.solved && repair.defectCount === 1n, 'Breakthrough 2: repair transfer must solve with 1 defect')
  assertDemo(
    cold.status === 'solved' && repair.totalRepairExpansions < cold.expansions,
    'Breakthrough 2: repair expansions must strictly beat cold search',
  )

  console.log(
    `  depth=${depth.toString()} | exact_iso=${iso.status} | transfer_status=${repair.status}` +
      ` | defects=${repair.defectCount.toString()}` +
      ` | plan_len=${repair.transferredPlanLength.toString()}` +
      ` | repair_expansions=${repair.totalRepairExpansions.toString()}` +
      ` | cold_expansions=${cold.expansions.toString()}`,
  )
}

function demoBreakthrough3IndexingBindingAndBlame(): void {
  console.log('\n=== 3. Zero-familyId Balanced Skill Index, 2-Slot Binding & Minimal Blame (Thm 31) ===')
  const balanced: BalancedSkillIndex<string> = buildCompleteBalancedIndex(5n, (k) => `skill_${k.toString()}`)
  const lookup = balanced.lookup(23n)
  const costReport = computeHonestMultiSkillBatchCost({
    weights: { oracleCallWeight: 10n, tokenWeight: 1n, localStepWeight: 1n },
    taskCount: 8n,
    tokensPerCall: 10n,
    planSteps: 5n,
    screenSteps: 4n,
    lookupSteps: lookup.lookupSteps,
    librarySize: balanced.nodeCount,
  })

  // 2-slot automatic parameter binding on a 5-step workflow [prep, param(0), mid, param(1), verify]
  const gridProblem: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `g:${s}`,
    encodeAction: (a) => a,
    actionsFor: () => ['prep', 'svc_auth', 'svc_billing', 'mid', 'env_prod', 'env_stage', 'verify'],
    step: (state, action) => {
      if (state === 0 && action === 'prep') return { nextState: 1, cost: 1n }
      if (state === 1 && action === 'svc_billing') return { nextState: 2, cost: 1n }
      if (state === 2 && action === 'mid') return { nextState: 3, cost: 1n }
      if (state === 3 && action === 'env_prod') return { nextState: 4, cost: 1n }
      if (state === 4 && action === 'verify') return { nextState: 5, cost: 1n }
      return undefined
    },
    isViable: (s) => s >= 0 && s <= 5,
    isGoal: (s) => s === 5,
  }
  const twoSlotTemplate: BranchSkillExpr<string, string> = {
    kind: 'seq',
    left: { kind: 'atom', action: 'prep' },
    right: {
      kind: 'seq',
      left: { kind: 'param', slot: 0 },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: 'mid' },
        right: {
          kind: 'seq',
          left: { kind: 'param', slot: 1 },
          right: { kind: 'atom', action: 'verify' },
        },
      },
    },
  }
  const bound = bindMultiSlotTemplateArguments({
    problem: gridProblem,
    observe: (s) => `s${s}`,
    library: [],
    template: twoSlotTemplate,
    expectedParameterCount: 2,
    maxCallDepth: 2n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 128n,
  })

  // Minimal blame localization on a shifted 2-stage deployment pipeline
  const shiftedDeploy: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `d:${s}`,
    encodeAction: (a) => a,
    actionsFor: () => ['build', 'test', 'deploy_v1', 'health_v1', 'deploy_v2', 'health_v2'],
    step: (state, action) => {
      if (state === 0 && action === 'build') return { nextState: 1, cost: 1n }
      if (state === 1 && action === 'test') return { nextState: 2, cost: 1n }
      if (state === 2 && action === 'deploy_v2') return { nextState: 3, cost: 1n }
      if (state === 3 && action === 'health_v2') return { nextState: 4, cost: 1n }
      return undefined
    },
    isViable: (s) => s >= 0 && s <= 4,
    isGoal: (s) => s === 4,
  }
  const blame = localizeTwoStageCompositeBlame({
    problem: shiftedDeploy,
    midOk: (s) => s === 2,
    subSkillA: ['build', 'test'],
    subSkillB: ['deploy_v1', 'health_v1'],
    rediscoverCostA: 100n,
    rediscoverCostB: 30n,
  })

  assertDemo(lookup.found, 'Breakthrough 3: balanced AVL lookup must hit')
  assertDemo(
    costReport.honestIndexedBatchCost < costReport.rawBatchCost &&
      costReport.rawBatchCost < costReport.linearScanBatchCost,
    'Breakthrough 3: indexed_cost < raw_cost < linear_scan_cost must hold',
  )
  assertDemo(bound.status === 'bound', 'Breakthrough 3: 2-slot parameter binding must succeed')
  assertDemo(
    blame.verdict === 'blame_second' && blame.survivingSkills.length === 1,
    'Breakthrough 3: blame localization must preserve Stage 1 intact',
  )

  console.log(
    `  avl_index: nodes=${balanced.nodeCount.toString()} | height=${balanced.height.toString()}` +
      ` | lookup_steps=${lookup.lookupSteps.toString()}` +
      ` | indexed_cost=${costReport.honestIndexedBatchCost.toString()}` +
      ` < raw_cost=${costReport.rawBatchCost.toString()}` +
      ` < linear_scan_cost=${costReport.linearScanBatchCost.toString()}`,
  )
  console.log(
    `  two_slot_binding: status=${bound.status} | args=[${bound.boundArguments.join(',')}]` +
      ` | cost=${bound.totalCost.toString()} | blame_verdict=${blame.verdict}` +
      ` | surviving_subskills=${blame.survivingSkills.length}` +
      ` | repair_cost=${blame.minimalRepairCost.toString()}/${blame.wholeChainRecoveryCost.toString()}`,
  )
}

function demoBreakthrough4ExactRationalAndSafeBasin(): void {
  console.log('\n=== 4. Exact Rational Q>=0 Majority, Costly/Proxy Verifier & Safe Basin (Thm 32) ===')
  const pLow = makeExactRational(1n, 10n)
  const pLow3 = exactMajority3FailureRate(pLow)
  const pLow5 = exactMajorityKFailureRate(pLow, 5n)
  const pHigh = makeExactRational(3n, 5n)
  const pHigh3 = exactMajority3FailureRate(pHigh)

  const prefilterPlan = computeCostlyVerifierPlan(100n, 5n, 1n, 100n)

  const states = ['s0', 's1', 's2', 's3', 's4'] as const
  const refiner = new ProxyVerifierRefiner(
    states,
    (s) => s,
    (s) => s === 's1' || s === 's2' || s === 's4',
  )
  const trace = refiner.refineUntilExact((s) => s === 's4')

  const vault = createCliffAndVaultWorld('lock_b')
  const explorer = new ReversibleBasinExplorer(vault.liveWorld, vault.hypotheses, vault.home)
  const refused = explorer.attemptAction('open_a')
  const basinRun = explorer.exploreBasinAndCommit(4n)

  assertDemo(
    pLow3.numerator === 7n && pLow3.denominator === 250n,
    'Breakthrough 4: exact maj3(1/10) must equal 7/250',
  )
  assertDemo(
    pHigh3.numerator === 81n && pHigh3.denominator === 125n,
    'Breakthrough 4: exact maj3(3/5) anti-amplification must equal 81/125',
  )
  assertDemo(
    prefilterPlan.filteredVerifyBudget < prefilterPlan.rawVerifyBudget,
    'Breakthrough 4: prefilter budget must beat raw verifier budget',
  )
  assertDemo(trace.exactMatchEverywhere, 'Breakthrough 4: proxy refiner must converge to exact match')
  assertDemo(
    refused.status === 'refused_uncertified_irreversible',
    'Breakthrough 4: premature irreversible move must be refused',
  )
  assertDemo(
    basinRun.goalReached && basinRun.remainedViable,
    'Breakthrough 4: safe basin explorer must reach goal while 100% viable',
  )

  console.log(
    `  exact_majority: ${formatRat(pLow)} -> maj3=${formatRat(pLow3)} -> maj5=${formatRat(pLow5)}` +
      ` | anti_amp: ${formatRat(pHigh)} -> maj3=${formatRat(pHigh3)}`,
  )
  console.log(
    `  costly_verifier: filtered=${prefilterPlan.filteredVerifyBudget.toString()}` +
      ` < raw=${prefilterPlan.rawVerifyBudget.toString()} (saved=${prefilterPlan.netSavings.toString()})` +
      ` | proxy_fp=${trace.initialFalsePositiveCount.toString()}->${trace.finalFalsePositiveCount.toString()}` +
      ` (exact=${trace.exactMatchEverywhere})`,
  )
  console.log(
    `  safe_basin: premature_open_a=${refused.status}` +
      ` | actions=[${basinRun.executedActions.join(',')}]` +
      ` | resolved=${basinRun.resolvedHypothesisId ?? 'none'}` +
      ` | goal=${basinRun.goalReached} | viable=${basinRun.remainedViable}`,
  )
}

function demoBreakthrough5UnifiedClosedLoopAndCurriculum(): void {
  console.log('\n=== 5. Unified Closed-Loop Pipeline & Non-Stagnating Coupled Curriculum (Thm 33) ===')
  const closedLoop = runUnifiedClosedLoopPipeline({
    sensorReadout: ['0', '1', '0'],
    maxSensorGlitches: 1n,
    transferChainDepth: 5n,
    indexDistractorCount: 30n,
  })
  assertDemo(closedLoop.status === 'completed', 'Breakthrough 5: closed-loop pipeline must complete')
  assertDemo(
    closedLoop.layer2RawStream !== undefined && closedLoop.layer2RawStream.quotientValid,
    'Breakthrough 5: L2 raw-stream distractor collapse quotient must be valid',
  )
  assertDemo(
    closedLoop.decoyBlockedSafely && (closedLoop.recoveredBlame?.compositeHealthy ?? false),
    'Breakthrough 5: firewall decoy block and blame recovery must succeed',
  )

  console.log(
    `  closed_loop: status=${closedLoop.status} | decoded=${closedLoop.sensorDecode.state ?? 'none'}` +
      ` (glitches=${closedLoop.sensorDecode.faultCount.toString()})` +
      ` | l2_raw=${closedLoop.layer2RawStream!.relevantChannels.length}/${closedLoop.layer2RawStream!.totalChannels}` +
      ` (collapse=${closedLoop.layer2RawStream!.compressionRatioNumerator.toString()}x)` +
      ` | codec_bits=${closedLoop.encodedLibraryBitLength.toString()}` +
      ` | index_steps=${closedLoop.indexLookup?.lookupSteps.toString() ?? '0'}/${closedLoop.indexLookup?.nodeCount.toString() ?? '0'}` +
      ` | transfer_defects=${closedLoop.transferReport?.defectCount.toString() ?? '0'}` +
      ` | decoy_blocked=${closedLoop.decoyBlockedSafely}` +
      ` | blame_recovered=${closedLoop.recoveredBlame?.compositeHealthy ?? false}`,
  )

  const ladder = new CoupledCurriculumEscalator(3n, 2n).runToStage(8n)
  assertDemo(
    ladder.allStagesSolved && ladder.allCodecsRoundTripped,
    'Breakthrough 5: coupled curriculum ladder must solve and codec round-trip every stage',
  )
  assertDemo(
    ladder.finalCumulativeLibraryBits < ladder.finalFlatFromScratchBits,
    'Breakthrough 5: cumulative library bits must be strictly less than flat bits',
  )
  console.log(
    `  coupled_curriculum (d=${ladder.blockWidth.toString()}, actionBits=${ladder.actionBits.toString()}, k=1..${ladder.maxStage.toString()}):`,
  )
  for (let i = 0; i < ladder.stages.length; i += 1) {
    const s = ladder.stages[i]!
    console.log(
      `    stage=${s.stage.toString()} | horizon=${s.horizon.toString()}` +
        ` | stage_bits=${s.stageExprBits.toString()}` +
        ` | cum_lib_bits=${s.cumulativeLibraryBits.toString()}` +
        ` | flat_bits=${s.flatFromScratchBits.toString()}` +
        ` | codec_ok=${s.codecRoundTripVerified}` +
        ` | solved=${s.executionSolved}` +
        ` | flat_blocked=${s.blindFlatBlockedByStageBudget}`,
    )
  }
  console.log(
    `  summary: all_solved=${ladder.allStagesSolved} | all_codecs_ok=${ladder.allCodecsRoundTripped}` +
      ` | final_horizon=${ladder.finalHorizon.toString()}` +
      ` | final_cum_lib_bits=${ladder.finalCumulativeLibraryBits.toString()}` +
      ` << final_flat_bits=${ladder.finalFlatFromScratchBits.toString()}`,
  )
}

function main(): void {
  demoBreakthrough1CodecAndAntiUnification()
  demoBreakthrough2ApproximateMorphismTransfer()
  demoBreakthrough3IndexingBindingAndBlame()
  demoBreakthrough4ExactRationalAndSafeBasin()
  demoBreakthrough5UnifiedClosedLoopAndCurriculum()
  console.log('\nPASS demo:hardened | all_5_breakthroughs_live=true | zero_floats=true | zero_prng=true')
}

main()
