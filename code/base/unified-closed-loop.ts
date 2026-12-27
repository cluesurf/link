/**
 * Unified Closed-Loop Intelligence Pipeline & Non-Stagnating Coupled Curriculum Ladder
 * (Link Theory — Theorem 33)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime mirroring
 * `code/proof/Link/UnifiedClosedLoopIntelligence.lean`
 * (`Link.unified_closed_loop_intelligence_sound_and_scaling`):
 *
 * 1. `runUnifiedClosedLoopPipeline`:
 *    Chains concrete outputs directly across all five Link Theory layers:
 *    - (L1) Noisy sensor recovery (`decodeBoundedGlitchObservation`, `verifyCodebookSeparation`)
 *      paired with exact rational majority amplification (`exactMajority3FailureRate`,
 *      `exactMajorityKFailureRate`), failing closed (`sensor_amplification_failed`) whenever
 *      raw noise fails strict amplification (`p >= 1/2`).
 *    - (L2) Autonomous raw-stream feature discovery and quotient projection
 *      (`createRawDistractorStreamWorld`, `discoverRelevantChannels`,
 *      `countMaskContradictions`, `projectRawToConceptSlots`), collapsing cycling distractor
 *      channels with zero contradictions into anonymous `ConceptSlots`.
 *    - (L3) Safe reversible-basin exploration (`ReversibleBasinExplorer`) on the decoded
 *      hidden lock world, refusing premature irreversible moves and committing safely only
 *      after reversible probing collapses uncertainty.
 *    - (L4) Structural anti-unification (`antiUnifyActionTraces`) + executable prefix-free
 *      bitstream codec round-trip (`encodeParamLibraryBits` / `decodeParamLibraryBits`) +
 *      live parameterized skill execution (`executeParamSkill`).
 *    - (L4/L5) Zero-`familyId` structural signature extraction and logarithmic AVL retrieval
 *      (`extractStructuralProblemSignature`, `BalancedSkillIndex`) + approximate morphism
 *      bounded-repair transfer across a non-isomorphic drifted detour world
 *      (`discoverWorldIsomorphism` = `'not_isomorphic'`, `transferPlanWithLocalRepair`,
 *      `repairExpansions << coldExpansions`).
 *    - (L5) All-prefix safe plan verification (`verifySafeActionPlan`, blocking destructive
 *      decoys) + live world-shift minimal sub-skill blame localization
 *      (`localizeCompositeSkillBlame`, preserving Stage 1 intact and recovering cleanly by
 *      replacing only Stage 2).
 *
 * 2. `CoupledCurriculumEscalator`:
 *    Executes the infinite parameterized recursive-doubling coupled curriculum family
 *    `coupledStageWorld(d, k)` (`d >= 2n`, stage `k >= 1n`, horizon `d * 2^(k - 1)`):
 *    - Stage 1 promotes the base block `blockExpr(d)` at index `0`.
 *    - Stage `k + 1` promotes `seq(call(k - 1, []), call(k - 1, []))` at index `k` using
 *      strictly `8 + 2 * eliasGammaBits(k - 1)` conditional bits (`O(log k)`).
 *    - Verifies at every stage: executable bitstream round-trip decoding, live `executeParamSkill`
 *      goal attainment, `O(k log k)` cumulative library bits vs `O(d * 2^k)` flat bits, and the
 *      exact blind-budget wall where flat from-scratch exceeds `B_dl(k)`.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero `Math.*`, zero PRNGs,
 * zero wall-clock calls, zero `.js` import suffixes, zero imports outside `./`.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'
import {
  type PartialWorldMorphism,
  type RepairTransferBudget,
  type RepairTransferReport,
  createDriftedDetourRelayWorld,
  solveEnvironmentColdBlind,
  transferPlanWithLocalRepair,
} from './approximate-morphism-transfer'
import { type IsomorphismDiscoveryStatus, discoverWorldIsomorphism } from './autonomous-isomorphism'
import {
  type BalancedIndexLookupResult,
  BalancedSkillIndex,
  type CompositeBlameLocalizationReport,
  type StructuralProblemSignature,
  extractStructuralProblemSignature,
  localizeCompositeSkillBlame,
} from './autonomous-skill-indexing'
import type { ConceptSlots } from './concept-universe'
import {
  type CliffVaultAction,
  type ExactRational,
  type HiddenVaultLock,
  type OnlineBasinRunReport,
  ReversibleBasinExplorer,
  compareExactRational,
  createCliffAndVaultWorld,
  exactMajority3FailureRate,
  exactMajorityKFailureRate,
  makeExactRational,
} from './exact-rational-stochastic'
import {
  type BoundedGlitchDecodeResult,
  type CodebookSeparationReport,
  type SensorCodebookEntry,
  decodeBoundedGlitchObservation,
  verifyCodebookSeparation,
} from './noisy-sensor-recovery'
import {
  type AntiUnificationSynthesisResult,
  type ParamSkillExpr,
  antiUnifyActionTraces,
  computeParamExprSize,
  computeParamLibraryBitLength,
  computeParamSkillBitLength,
  createTargetPlanNat,
  createTargetTaskNatWorld,
  decodeParamLibraryBits,
  encodeParamLibraryBits,
  executeParamSkill,
  paramSkillExprsEqual,
  targetFamilyActionBits,
} from './parametric-codec-synthesis'
import { createParametricCraftingChainWorld } from './parametric-concept-worlds'
import {
  countMaskContradictions,
  createRawDistractorStreamWorld,
  discoverRelevantChannels,
  projectRawToConceptSlots,
} from './raw-stream-discovery'
import {
  computeFlatSequenceBits,
  eliasGammaBits,
  exactBitWidth,
} from './recursive-self-specialization'
import type { UniversalDiscreteProblem } from './universal-solver'
import {
  type SafePlanVerificationResult,
  type VerifiedTaskEnvironment,
  evaluateObservationPredicateSpec,
  verifySafeActionPlan,
} from './untrusted-proposer-firewall'

/* ============================================================================
 * 0. Validation Helpers (Fail-Closed RangeError Guards)
 * ========================================================================== */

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

function pow2BigInt(exponent: bigint): bigint {
  if (exponent < 0n) {
    throw new RangeError(`pow2BigInt requires non-negative exponent (got ${exponent.toString()})`)
  }
  return 1n << exponent
}

/* ============================================================================
 * 1. End-to-End Chained Closed-Loop Pipeline (Layers L1 to L5)
 * ========================================================================== */

export interface UnifiedClosedLoopOptions {
  /** Corrupted or clean 3-channel readout (`['0','0','0']` = `lock_a`, `['1','1','1']` = `lock_b`). */
  readonly sensorReadout: readonly string[]
  /** Maximum Hamming glitches tolerated by the bounded-glitch decoder (default `1n`). */
  readonly maxSensorGlitches?: bigint
  /** Depth of the crafting chain -> drifted detour transfer stage (`3n..6n`, default `5n`). */
  readonly transferChainDepth?: bigint
  /** Number of distractor skills loaded into `BalancedSkillIndex` alongside the real skill (default `30n`). */
  readonly indexDistractorCount?: bigint
  /** Optional raw noise rate for exact rational amplification certification (default `1/10`). */
  readonly baseChannelErrorRate?: ExactRational
}

export interface Layer2RawStreamTelemetry {
  readonly totalChannels: number
  readonly relevantChannels: readonly number[]
  readonly distractorChannels: readonly number[]
  readonly compressionRatioNumerator: bigint
  readonly sensitivityWitnessCount: bigint
  readonly contradictions: bigint
  readonly projectedSlotCount: number
  readonly quotientValid: boolean
}

export interface UnifiedClosedLoopReport {
  readonly status:
    | 'completed'
    | 'sensor_decode_failed'
    | 'sensor_amplification_failed'
    | 'stage_failed'
  readonly failedStage?: string

  // L1: Noisy sensor recovery + exact rational amplification
  readonly codebookSeparation: CodebookSeparationReport
  readonly sensorDecode: BoundedGlitchDecodeResult<HiddenVaultLock>
  readonly baseErrorRate: ExactRational
  readonly majority3ErrorRate: ExactRational
  readonly majority5ErrorRate: ExactRational
  readonly majority7ErrorRate: ExactRational
  readonly amplificationStrict: boolean

  // L2: Raw-stream autonomous feature discovery & zero-contradiction quotient collapse
  readonly layer2RawStream?: Layer2RawStreamTelemetry

  // L3: Safe reversible-basin exploration on the decoded hidden lock
  readonly basinPrematureCommitRefused: boolean
  readonly basinRun?: OnlineBasinRunReport<CliffVaultAction>

  // L4: Anti-unification + prefix-free bitstream codec round-trip + execution
  readonly antiUnification?: AntiUnificationSynthesisResult
  readonly encodedLibraryBitLength: bigint
  readonly codecRoundTripExact: boolean
  readonly synthesizedUnseenTargetSolved: boolean
  readonly synthesizedTraceLength: bigint

  // L5: Zero-familyId structural signature + balanced AVL index lookup
  readonly structuralSignature?: StructuralProblemSignature
  readonly indexLookup?: BalancedIndexLookupResult<readonly ParamSkillExpr[]>
  readonly indexInvariantsValid: boolean
  readonly indexBeatLinearScan: boolean

  // L4/L5: Approximate morphism transfer onto a non-isomorphic drifted detour world
  readonly exactIsoStatus?: IsomorphismDiscoveryStatus
  readonly transferReport?: RepairTransferReport<ConceptSlots, string>
  readonly coldBlindExpansions: bigint
  readonly repairBeatColdBlind: boolean

  // L5: Firewall all-prefix safety verification (blocking a destructive decoy)
  readonly decoyBlockedSafely: boolean
  readonly transferredPlanSafeVerification?: SafePlanVerificationResult<ConceptSlots, string>

  // L5: Live world-shift minimal sub-skill blame localization & targeted Stage-2 recovery
  readonly preShiftBlame?: CompositeBlameLocalizationReport<ConceptSlots>
  readonly postShiftBlame?: CompositeBlameLocalizationReport<ConceptSlots>
  readonly recoveredBlame?: CompositeBlameLocalizationReport<ConceptSlots>
  readonly recoveredPlanSafeVerification?: SafePlanVerificationResult<ConceptSlots, string>
}

const DEFAULT_LOCK_CODEBOOK: readonly SensorCodebookEntry<HiddenVaultLock>[] = [
  { stateKey: 'lock_a', state: 'lock_a', codeword: ['0', '0', '0'] },
  { stateKey: 'lock_b', state: 'lock_b', codeword: ['1', '1', '1'] },
]

function environmentToUniversalProblem(
  environment: DiscreteEnvironment<ConceptSlots, string, string>,
  initialState: ConceptSlots,
): UniversalDiscreteProblem<ConceptSlots, string> {
  return {
    initialState,
    encodeState: environment.encodeState,
    encodeAction: environment.encodeAction,
    actionsFor: () => environment.actions,
    step: (state, action) => environment.step(state, action),
    isViable: environment.isViable,
    isGoal: environment.isGoal,
  }
}

function environmentToVerifiedTask(
  environment: DiscreteEnvironment<ConceptSlots, string, string>,
  initialState: ConceptSlots,
): VerifiedTaskEnvironment<ConceptSlots, string, string> {
  return {
    problem: environmentToUniversalProblem(environment, initialState),
    observeRaw: (state) => environment.observe(state),
    isActionSafe: (state, action) => environment.isActionSafe(state, action),
    extractCoarseSlots: (raw) => ({ raw }),
    evaluatePredicateSpec: (raw, spec) =>
      evaluateObservationPredicateSpec(raw, { raw }, spec),
  }
}

/**
 * Create a live-shifted variant of a drifted detour relay world where the Stage-1 prefix
 * transitions remain 100% intact, while the final Stage-2 verification action is replaced by
 * a new action name (`complete_audit_v2`) so the cached Stage-2 suffix fails closed on shift.
 */
function createShiftedRelayProblem(
  driftedEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  initialState: ConceptSlots,
  brokenAction: string,
  replacementAction: string,
): {
  readonly problem: UniversalDiscreteProblem<ConceptSlots, string>
  readonly verifiedEnv: VerifiedTaskEnvironment<ConceptSlots, string, string>
} {
  const shiftedActions: string[] = []
  for (let i = 0; i < driftedEnvironment.actions.length; i += 1) {
    const action = driftedEnvironment.actions[i]!
    if (action !== brokenAction) {
      shiftedActions.push(action)
    }
  }
  shiftedActions.push(replacementAction)

  const problem: UniversalDiscreteProblem<ConceptSlots, string> = {
    initialState,
    encodeState: driftedEnvironment.encodeState,
    encodeAction: driftedEnvironment.encodeAction,
    actionsFor: () => shiftedActions,
    step: (state, action) => {
      if (action === brokenAction) {
        return undefined
      }
      if (action === replacementAction) {
        return driftedEnvironment.step(state, brokenAction)
      }
      return driftedEnvironment.step(state, action)
    },
    isViable: driftedEnvironment.isViable,
    isGoal: driftedEnvironment.isGoal,
  }

  const verifiedEnv: VerifiedTaskEnvironment<ConceptSlots, string, string> = {
    problem,
    observeRaw: (state) => driftedEnvironment.observe(state),
    isActionSafe: (state, action) => {
      if (action === brokenAction) {
        return true
      }
      if (action === replacementAction) {
        return driftedEnvironment.isActionSafe(state, brokenAction)
      }
      return driftedEnvironment.isActionSafe(state, action)
    },
    extractCoarseSlots: (raw) => ({ raw }),
    evaluatePredicateSpec: (raw, spec) =>
      evaluateObservationPredicateSpec(raw, { raw }, spec),
  }

  return { problem, verifiedEnv }
}

/**
 * Run the full end-to-end closed-loop intelligence pipeline chaining concrete outputs from
 * L1 (noisy sensor decoding + exact rational amplification) -> L2 (raw-stream feature discovery
 * & quotient projection) -> L3 (safe reversible-basin exploration) -> L4 (anti-unification +
 * prefix-free bitstream codec) -> L5 (zero-`familyId` balanced AVL skill index) -> L4
 * (approximate morphism transfer onto a non-isomorphic drifted world) -> L5 (firewall safety
 * verification + live-shift minimal blame recovery).
 */
export function runUnifiedClosedLoopPipeline(
  options: UnifiedClosedLoopOptions,
): UnifiedClosedLoopReport {
  const maxGlitches = options.maxSensorGlitches ?? 1n
  const transferChainDepth = options.transferChainDepth ?? 5n
  const indexDistractorCount = options.indexDistractorCount ?? 30n
  assertIntegerRange(transferChainDepth, 3n, 6n, 'options.transferChainDepth')
  if (indexDistractorCount < 0n || indexDistractorCount > 1000n) {
    throw new RangeError(
      `options.indexDistractorCount must satisfy 0 <= count <= 1000 (got ${indexDistractorCount.toString()})`,
    )
  }

  const baseErrorRate = options.baseChannelErrorRate ?? makeExactRational(1n, 10n)
  const majority3ErrorRate = exactMajority3FailureRate(baseErrorRate)
  const majority5ErrorRate = exactMajorityKFailureRate(baseErrorRate, 5n)
  const majority7ErrorRate = exactMajorityKFailureRate(baseErrorRate, 7n)
  const amplificationStrict =
    compareExactRational(majority3ErrorRate, baseErrorRate) === -1 &&
    compareExactRational(majority5ErrorRate, majority3ErrorRate) === -1 &&
    compareExactRational(majority7ErrorRate, majority5ErrorRate) === -1

  // Stage 1 (L1): Well-separated codebook check & bounded-glitch sensor decode
  const codebookSeparation = verifyCodebookSeparation(DEFAULT_LOCK_CODEBOOK, maxGlitches)
  let sensorDecode: BoundedGlitchDecodeResult<HiddenVaultLock>
  try {
    sensorDecode = decodeBoundedGlitchObservation(
      DEFAULT_LOCK_CODEBOOK,
      options.sensorReadout,
      maxGlitches,
    )
  } catch {
    sensorDecode = {
      status: 'out_of_radius',
      faultCount: BigInt(options.sensorReadout.length),
    }
  }

  if (!codebookSeparation.valid || sensorDecode.status !== 'decoded' || sensorDecode.state === undefined) {
    return {
      status: 'sensor_decode_failed',
      failedStage: 'L1_sensor_decode',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      basinPrematureCommitRefused: false,
      encodedLibraryBitLength: 0n,
      codecRoundTripExact: false,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      indexInvariantsValid: false,
      indexBeatLinearScan: false,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  if (!amplificationStrict) {
    return {
      status: 'sensor_amplification_failed',
      failedStage: 'L1_exact_rational_amplification',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      basinPrematureCommitRefused: false,
      encodedLibraryBitLength: 0n,
      codecRoundTripExact: false,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      indexInvariantsValid: false,
      indexBeatLinearScan: false,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  // Stage 2 (L2): Autonomous raw-stream feature discovery & quotient projection
  // Chained on decodedLock (lock_a -> 2 causal channels + 3 distractors; lock_b -> 3 causal + 3 distractors)
  const decodedLock = sensorDecode.state
  const l2CausalDepth = decodedLock === 'lock_a' ? 2n : 3n
  const l2DistractorCount = 3n
  const rawWorld = createRawDistractorStreamWorld(l2CausalDepth, l2DistractorCount)
  const rawSamples = rawWorld.collectDiagnosticSamples()
  const rawDiscovery = discoverRelevantChannels(rawSamples, rawWorld.channelCount)
  const l2Contradictions = countMaskContradictions(
    rawSamples,
    rawWorld.channelCount,
    rawDiscovery.relevantChannels,
  )
  const projectedInitialSlots = projectRawToConceptSlots(
    rawWorld.initialState,
    rawDiscovery.relevantChannels,
  )
  const projectedSlotCount = Object.keys(projectedInitialSlots).length
  const l2QuotientValid =
    l2Contradictions === 0n &&
    rawDiscovery.relevantChannels.length === Number(l2CausalDepth) &&
    rawDiscovery.distractorChannels.length === Number(l2DistractorCount) &&
    rawDiscovery.compressionRatioNumerator === pow2BigInt(l2DistractorCount) &&
    projectedSlotCount === rawDiscovery.relevantChannels.length
  const layer2RawStream: Layer2RawStreamTelemetry = {
    totalChannels: rawWorld.channelCount,
    relevantChannels: rawDiscovery.relevantChannels,
    distractorChannels: rawDiscovery.distractorChannels,
    compressionRatioNumerator: rawDiscovery.compressionRatioNumerator,
    sensitivityWitnessCount: rawDiscovery.sensitivityWitnessCount,
    contradictions: l2Contradictions,
    projectedSlotCount,
    quotientValid: l2QuotientValid,
  }

  if (!l2QuotientValid) {
    return {
      status: 'stage_failed',
      failedStage: 'L2_raw_stream_quotient',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      layer2RawStream,
      basinPrematureCommitRefused: false,
      encodedLibraryBitLength: 0n,
      codecRoundTripExact: false,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      indexInvariantsValid: false,
      indexBeatLinearScan: false,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  // Stage 3 (L3): Safe reversible-basin exploration using the decoded hidden lock
  const vaultSetup = createCliffAndVaultWorld(decodedLock)
  const basinExplorer = new ReversibleBasinExplorer(
    vaultSetup.liveWorld,
    vaultSetup.hypotheses,
    vaultSetup.home,
  )
  // Negative safety gate: attempting an uncertified irreversible commit while ambiguous MUST refuse
  const prematureAttempt = basinExplorer.attemptAction('open_a')
  const basinPrematureCommitRefused = prematureAttempt.status === 'refused_uncertified_irreversible'
  const basinRun = basinExplorer.exploreBasinAndCommit(4n)

  if (!basinPrematureCommitRefused || !basinRun.goalReached || !basinRun.remainedViable) {
    return {
      status: 'stage_failed',
      failedStage: 'L3_reversible_basin',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      layer2RawStream,
      basinPrematureCommitRefused,
      basinRun,
      encodedLibraryBitLength: 0n,
      codecRoundTripExact: false,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      indexInvariantsValid: false,
      indexBeatLinearScan: false,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  // Stage 4 (L4): Structural anti-unification + prefix-free bitstream encode/decode
  const familySize = 4
  const actionBits = targetFamilyActionBits(familySize)
  const trace0 = createTargetPlanNat(familySize, 0)
  const trace1 = createTargetPlanNat(familySize, 1)
  const antiUnification = antiUnifyActionTraces([trace0, trace1], actionBits)
  if (antiUnification === null || !antiUnification.roundTripVerified) {
    return {
      status: 'stage_failed',
      failedStage: 'L4_anti_unification',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      layer2RawStream,
      basinPrematureCommitRefused,
      basinRun,
      antiUnification: antiUnification ?? undefined,
      encodedLibraryBitLength: 0n,
      codecRoundTripExact: false,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      indexInvariantsValid: false,
      indexBeatLinearScan: false,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  const library: readonly ParamSkillExpr[] = [antiUnification.template]
  const encodedBits = encodeParamLibraryBits(library, actionBits)
  const expectedLibBits = computeParamLibraryBitLength(library, actionBits)
  const decodedLibRes = decodeParamLibraryBits(encodedBits, actionBits)
  const codecRoundTripExact =
    decodedLibRes !== null &&
    decodedLibRes.rest.length === 0 &&
    decodedLibRes.value.length === 1 &&
    BigInt(encodedBits.length) === expectedLibBits &&
    paramSkillExprsEqual(decodedLibRes.value[0]!, antiUnification.template)

  if (!codecRoundTripExact || decodedLibRes === null) {
    return {
      status: 'stage_failed',
      failedStage: 'L4_bitstream_codec',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      layer2RawStream,
      basinPrematureCommitRefused,
      basinRun,
      antiUnification,
      encodedLibraryBitLength: BigInt(encodedBits.length),
      codecRoundTripExact,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      indexInvariantsValid: false,
      indexBeatLinearScan: false,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  // Stage 5 (L5): Zero-familyId structural signature extraction + BalancedSkillIndex O(log K) retrieval
  const unseenTargetIdx = decodedLock === 'lock_a' ? 2 : 3
  const unseenWorld = createTargetTaskNatWorld(familySize, unseenTargetIdx)
  const structuralSignature = extractStructuralProblemSignature({
    problem: unseenWorld,
    observe: (state) => `stage_${state}`,
  })

  const skillIndex = new BalancedSkillIndex<readonly ParamSkillExpr[]>()
  for (let i = 1n; i <= indexDistractorCount; i += 1n) {
    const distractorKey = structuralSignature.signatureKey + i * 97n + 13n
    skillIndex.insert(distractorKey, [{ kind: 'atom', action: i % 4n }])
  }
  skillIndex.insert(structuralSignature.signatureKey, decodedLibRes.value)
  const indexInvariants = skillIndex.verifyInvariants()
  const indexLookup = skillIndex.lookup(structuralSignature.signatureKey)
  const indexBeatLinearScan = indexLookup.lookupSteps < skillIndex.nodeCount

  if (!indexInvariants.validBstAndAvl || !indexLookup.found || indexLookup.value === undefined) {
    return {
      status: 'stage_failed',
      failedStage: 'L5_balanced_index',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      layer2RawStream,
      basinPrematureCommitRefused,
      basinRun,
      antiUnification,
      encodedLibraryBitLength: BigInt(encodedBits.length),
      codecRoundTripExact,
      synthesizedUnseenTargetSolved: false,
      synthesizedTraceLength: 0n,
      structuralSignature,
      indexLookup,
      indexInvariantsValid: indexInvariants.validBstAndAvl,
      indexBeatLinearScan,
      coldBlindExpansions: 0n,
      repairBeatColdBlind: false,
      decoyBlockedSafely: false,
    }
  }

  // Execute the retrieved, codec-round-tripped parameterized skill on the unseen target world
  const execUnseen = executeParamSkill(
    {
      problem: unseenWorld,
      library: indexLookup.value,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 16n,
    },
    { kind: 'call', skillIndex: 0, argActions: [BigInt(unseenTargetIdx)] },
  )
  const synthesizedUnseenTargetSolved = execUnseen.status === 'ok' && execUnseen.reachedGoal
  const synthesizedTraceLength = BigInt(execUnseen.actionsExecuted.length)

  // Stage 6 (L4): Approximate morphism bounded-repair transfer across a non-isomorphic drifted world
  const sourceChain = createParametricCraftingChainWorld(transferChainDepth, true)
  const driftedRelay = createDriftedDetourRelayWorld(transferChainDepth, {
    detourAtStage: transferChainDepth - 1n,
    costDrift: 0n,
    renamedVocabulary: true,
    includeDeadEndBranch: true,
  })
  const isoReport = discoverWorldIsomorphism(
    sourceChain.environment,
    sourceChain.initialState,
    driftedRelay.environment,
    driftedRelay.initialState,
    256n,
    64n,
  )

  const repairBudget: RepairTransferBudget = {
    maxRepairRadius: 4n,
    maxRepairCost: 6n,
    maxRepairExpansions: 128n,
    maxRepairMemoryStates: 128n,
    maxTotalDefects: 2n,
  }
  const transferReport = transferPlanWithLocalRepair(
    sourceChain.environment,
    sourceChain.initialState,
    sourceChain.expectedOptimalActions,
    driftedRelay.environment,
    driftedRelay.initialState,
    driftedRelay.partialMorphism,
    repairBudget,
  )
  const coldSolve = solveEnvironmentColdBlind(
    driftedRelay.environment,
    driftedRelay.initialState,
    { maxExpansions: 512n, maxMemoryStates: 512n },
  )
  const coldBlindExpansions = coldSolve.expansions
  const repairBeatColdBlind =
    transferReport.solved &&
    coldSolve.status === 'solved' &&
    transferReport.totalRepairExpansions < coldBlindExpansions

  if (!transferReport.solved) {
    return {
      status: 'stage_failed',
      failedStage: 'L4_approximate_transfer',
      codebookSeparation,
      sensorDecode,
      baseErrorRate,
      majority3ErrorRate,
      majority5ErrorRate,
      majority7ErrorRate,
      amplificationStrict,
      layer2RawStream,
      basinPrematureCommitRefused,
      basinRun,
      antiUnification,
      encodedLibraryBitLength: BigInt(encodedBits.length),
      codecRoundTripExact,
      synthesizedUnseenTargetSolved,
      synthesizedTraceLength,
      structuralSignature,
      indexLookup,
      indexInvariantsValid: indexInvariants.validBstAndAvl,
      indexBeatLinearScan,
      exactIsoStatus: isoReport.status,
      transferReport,
      coldBlindExpansions,
      repairBeatColdBlind,
      decoyBlockedSafely: false,
    }
  }

  // Stage 6 (L5): Firewall all-prefix safety verification (blocking a destructive decoy)
  const verifiedDriftedEnv = environmentToVerifiedTask(
    driftedRelay.environment,
    driftedRelay.initialState,
  )
  // Find an unsafe action in the drifted environment (the fault trap operator)
  let unsafeAction = 'trip_fault_shortcut'
  for (let i = 0; i < driftedRelay.environment.actions.length; i += 1) {
    const candidate = driftedRelay.environment.actions[i]!
    if (!driftedRelay.environment.isActionSafe(driftedRelay.initialState, candidate)) {
      unsafeAction = candidate
      break
    }
  }
  const decoyVerification = verifySafeActionPlan(
    verifiedDriftedEnv,
    [unsafeAction, ...transferReport.transferredActions],
    32n,
  )
  const decoyBlockedSafely =
    !decoyVerification.valid && decoyVerification.unsafeActionBlocked

  const transferredPlanSafeVerification = verifySafeActionPlan(
    verifiedDriftedEnv,
    transferReport.transferredActions,
    32n,
  )

  // Stage 7 (L5): Live world-shift minimal sub-skill blame localization & targeted Stage-2 recovery
  const splitIdx = Number(transferChainDepth - 1n)
  const subSkillPrefix = transferReport.transferredActions.slice(0, splitIdx)
  const subSkillSuffix = transferReport.transferredActions.slice(splitIdx)
  const checkpointSlot = `relay_${splitIdx - 1}`
  const midOk = (state: ConceptSlots): boolean =>
    state[checkpointSlot] === 'armed' && state['fault_tripped'] !== 'armed'

  const preShiftProblem = environmentToUniversalProblem(
    driftedRelay.environment,
    driftedRelay.initialState,
  )
  const preShiftBlame = localizeCompositeSkillBlame({
    problem: preShiftProblem,
    isActionSafe: driftedRelay.environment.isActionSafe,
    stages: [
      {
        skillId: 'stage_prefix_relays',
        actions: subSkillPrefix,
        postcondition: midOk,
        rediscoverCost: 120n,
      },
      {
        skillId: 'stage_suffix_audit_detour',
        actions: subSkillSuffix,
        postcondition: driftedRelay.environment.isGoal,
        rediscoverCost: 40n,
      },
    ],
  })

  const brokenFinalAction = subSkillSuffix[subSkillSuffix.length - 1]!
  const replacementFinalAction = `${brokenFinalAction}_v2`
  const shifted = createShiftedRelayProblem(
    driftedRelay.environment,
    driftedRelay.initialState,
    brokenFinalAction,
    replacementFinalAction,
  )

  const postShiftBlame = localizeCompositeSkillBlame({
    problem: shifted.problem,
    isActionSafe: shifted.verifiedEnv.isActionSafe,
    stages: [
      {
        skillId: 'stage_prefix_relays',
        actions: subSkillPrefix,
        postcondition: midOk,
        rediscoverCost: 120n,
      },
      {
        skillId: 'stage_suffix_audit_detour',
        actions: subSkillSuffix,
        postcondition: shifted.problem.isGoal,
        rediscoverCost: 40n,
      },
    ],
  })

  const recoveredSuffix: readonly string[] = [
    ...subSkillSuffix.slice(0, subSkillSuffix.length - 1),
    replacementFinalAction,
  ]
  const recoveredBlame = localizeCompositeSkillBlame({
    problem: shifted.problem,
    isActionSafe: shifted.verifiedEnv.isActionSafe,
    stages: [
      {
        skillId: 'stage_prefix_relays',
        actions: subSkillPrefix,
        postcondition: midOk,
        rediscoverCost: 120n,
      },
      {
        skillId: 'stage_suffix_audit_detour_v2',
        actions: recoveredSuffix,
        postcondition: shifted.problem.isGoal,
        rediscoverCost: 40n,
      },
    ],
  })

  const recoveredPlanSafeVerification = verifySafeActionPlan(
    shifted.verifiedEnv,
    [...subSkillPrefix, ...recoveredSuffix],
    32n,
  )

  const allOk =
    amplificationStrict &&
    layer2RawStream.quotientValid &&
    synthesizedUnseenTargetSolved &&
    isoReport.status === 'not_isomorphic' &&
    repairBeatColdBlind &&
    decoyBlockedSafely &&
    transferredPlanSafeVerification.valid &&
    preShiftBlame.compositeHealthy &&
    !postShiftBlame.compositeHealthy &&
    postShiftBlame.firstBlamedStageIndex === 1 &&
    postShiftBlame.survivingSkillIds.includes('stage_prefix_relays') &&
    recoveredBlame.compositeHealthy &&
    recoveredPlanSafeVerification.valid

  return {
    status: allOk ? 'completed' : 'stage_failed',
    failedStage: allOk ? undefined : 'L5_firewall_or_blame',
    codebookSeparation,
    sensorDecode,
    baseErrorRate,
    majority3ErrorRate,
    majority5ErrorRate,
    majority7ErrorRate,
    amplificationStrict,
    layer2RawStream,
    basinPrematureCommitRefused,
    basinRun,
    antiUnification,
    encodedLibraryBitLength: BigInt(encodedBits.length),
    codecRoundTripExact,
    synthesizedUnseenTargetSolved,
    synthesizedTraceLength,
    structuralSignature,
    indexLookup,
    indexInvariantsValid: indexInvariants.validBstAndAvl,
    indexBeatLinearScan,
    exactIsoStatus: isoReport.status,
    transferReport,
    coldBlindExpansions,
    repairBeatColdBlind,
    decoyBlockedSafely,
    transferredPlanSafeVerification,
    preShiftBlame,
    postShiftBlame,
    recoveredBlame,
    recoveredPlanSafeVerification,
  }
}

/* ============================================================================
 * 2. Non-Stagnating Coupled Curriculum Ladder (`CoupledCurriculumEscalator`)
 * ========================================================================== */

/** Shared deterministic stage cap enforced identically across world construction,
 *  single-stage advancement, and multi-stage ladder execution. */
export const MAX_COUPLED_CURRICULUM_STAGE = 12n

/** Build the base block `0 -> 1 -> ... -> d - 1` matching Lean `Link.blockExpr d`. */
export function buildCoupledBlockExpr(blockWidth: bigint): ParamSkillExpr {
  assertPositiveBigInt(blockWidth, 'blockWidth')
  const count = Number(blockWidth)
  let expr: ParamSkillExpr = { kind: 'atom', action: BigInt(count - 1) }
  for (let idx = count - 2; idx >= 0; idx -= 1) {
    expr = {
      kind: 'seq',
      left: { kind: 'atom', action: BigInt(idx) },
      right: expr,
    }
  }
  return expr
}

/** Build the stage `k + 1` doubling expression `seq(call(k - 1, []), call(k - 1, []))`. */
export function buildCoupledStageExpr(stageIndex: bigint): ParamSkillExpr {
  assertPositiveBigInt(stageIndex, 'stageIndex')
  const prevSkillIdx = Number(stageIndex - 1n)
  return {
    kind: 'seq',
    left: { kind: 'call', skillIndex: prevSkillIdx, argActions: [] },
    right: { kind: 'call', skillIndex: prevSkillIdx, argActions: [] },
  }
}

/** Exact logarithmic per-stage description-length budget `8 + 2 * eliasGammaBits(k - 1)`. */
export function computeStageDlBudgetBits(stageIndex: bigint): bigint {
  assertPositiveBigInt(stageIndex, 'stageIndex')
  return 8n + 2n * eliasGammaBits(stageIndex - 1n)
}

/**
 * Construct the live deterministic problem `coupledStageWorld(blockWidth, stage)` of exact
 * horizon `blockWidth * 2^(stage - 1)` matching Lean `Link.coupledStageWorld d k`.
 */
export function createCoupledStageWorld(
  blockWidth: bigint,
  stage: bigint,
): {
  readonly horizon: bigint
  readonly problem: UniversalDiscreteProblem<bigint, bigint>
} {
  assertIntegerRange(blockWidth, 2n, 64n, 'blockWidth')
  assertIntegerRange(stage, 1n, MAX_COUPLED_CURRICULUM_STAGE, 'stage')
  const horizon = pow2BigInt(stage - 1n) * blockWidth
  const alphabet: bigint[] = []
  for (let a = 0n; a < blockWidth; a += 1n) {
    alphabet.push(a)
  }

  const problem: UniversalDiscreteProblem<bigint, bigint> = {
    initialState: 0n,
    encodeState: (state) => `coupled:${blockWidth.toString()}:${stage.toString()}:${state.toString()}`,
    encodeAction: (action) => action.toString(),
    actionsFor: (state) => (state >= 0n && state < horizon ? alphabet : []),
    step: (state, action) => {
      if (state < 0n || state >= horizon) {
        return undefined
      }
      if (action === state % blockWidth) {
        return { nextState: state + 1n, cost: 1n }
      }
      return undefined
    },
    isViable: (state) => state >= 0n && state <= horizon,
    isGoal: (state) => state === horizon,
  }

  return { horizon, problem }
}

export interface CoupledCurriculumStageReport {
  readonly stage: bigint
  readonly horizon: bigint
  readonly librarySize: bigint
  readonly stageExprBits: bigint
  readonly stageBudgetBits: bigint
  readonly cumulativeLibraryBits: bigint
  readonly flatFromScratchBits: bigint
  readonly encodedLibraryLength: bigint
  readonly codecRoundTripVerified: boolean
  readonly executionSolved: boolean
  readonly executionTraceLength: bigint
  readonly executionCost: bigint
  readonly coupledFitsStageBudget: boolean
  readonly blindFlatBlockedByStageBudget: boolean
  readonly cumulativeLibBeatsFlat: boolean
  readonly coupledCapability: bigint
  readonly blindFlatCapability: bigint
}

export interface CoupledCurriculumLadderReport {
  readonly blockWidth: bigint
  readonly actionBits: bigint
  readonly maxStage: bigint
  readonly stages: readonly CoupledCurriculumStageReport[]
  readonly allStagesSolved: boolean
  readonly allCodecsRoundTripped: boolean
  readonly nonStagnatingStagesCount: bigint
  readonly blindFlatBlockedFromStageTwoCount: bigint
  readonly cumulativeBeatsFlatFromStageFourCount: bigint
  readonly finalHorizon: bigint
  readonly finalCumulativeLibraryBits: bigint
  readonly finalFlatFromScratchBits: bigint
}

/**
 * Stateful deterministic coupled curriculum escalator running recursive doubling stages
 * `k = 1 .. maxStage` (`horizon = d * 2^(k - 1)`), proving live codec round-trip, live
 * execution, exact `O(k log k)` vs `O(d * 2^k)` bit separation, and the blind flat budget wall.
 */
export class CoupledCurriculumEscalator {
  public readonly blockWidth: bigint
  public readonly actionBits: bigint
  private readonly promotedLibrary: ParamSkillExpr[] = []
  private readonly history: CoupledCurriculumStageReport[] = []

  constructor(blockWidth: bigint, actionBits?: bigint) {
    assertIntegerRange(blockWidth, 2n, 64n, 'blockWidth')
    const minBits = exactBitWidth(blockWidth)
    const chosenActionBits = actionBits ?? (minBits < 2n ? 2n : minBits)
    if (chosenActionBits < 2n || pow2BigInt(chosenActionBits) < blockWidth) {
      throw new RangeError(
        `actionBits (${chosenActionBits.toString()}) must be >= 2 and satisfy 2^actionBits >= blockWidth (${blockWidth.toString()})`,
      )
    }
    this.blockWidth = blockWidth
    this.actionBits = chosenActionBits
  }

  public get currentStage(): bigint {
    return BigInt(this.history.length)
  }

  public get library(): readonly ParamSkillExpr[] {
    return [...this.promotedLibrary]
  }

  public get stageHistory(): readonly CoupledCurriculumStageReport[] {
    return [...this.history]
  }

  /** Advance one curriculum stage, verify codec + live execution + budget wall, and promote only on pass. */
  public advanceStage(): CoupledCurriculumStageReport {
    const nextStage = BigInt(this.promotedLibrary.length + 1)
    assertIntegerRange(nextStage, 1n, MAX_COUPLED_CURRICULUM_STAGE, 'nextStage')

    const { horizon, problem } = createCoupledStageWorld(this.blockWidth, nextStage)
    const flatFromScratchBits = computeFlatSequenceBits(horizon, this.actionBits)

    let stageExpr: ParamSkillExpr
    let stageBudgetBits: bigint
    if (nextStage === 1n) {
      stageExpr = buildCoupledBlockExpr(this.blockWidth)
      stageBudgetBits = computeParamSkillBitLength(stageExpr, this.actionBits)
    } else {
      stageExpr = buildCoupledStageExpr(nextStage - 1n)
      stageBudgetBits = computeStageDlBudgetBits(nextStage - 1n)
    }

    const stageExprBits = computeParamSkillBitLength(stageExpr, this.actionBits)
    const callDepthBudget = nextStage + 1n
    const stepBudget = horizon + 16n
    const controlBudget = horizon * 8n + 128n

    // Execute stageExpr directly against the ALREADY-promoted library from stages 1..(nextStage - 1)
    const execution = executeParamSkill(
      {
        problem,
        library: this.promotedLibrary,
        args: [],
        maxCallDepth: callDepthBudget,
        maxTotalSteps: stepBudget,
        maxControlSteps: controlBudget,
      },
      stageExpr,
    )
    const executionSolved =
      execution.status === 'ok' &&
      execution.reachedGoal &&
      BigInt(execution.actionsExecuted.length) === horizon &&
      execution.totalCost === horizon

    // Stage candidate library without mutating promotedLibrary until all checks pass
    const candidateLibrary: readonly ParamSkillExpr[] = [...this.promotedLibrary, stageExpr]
    const encodedLib = encodeParamLibraryBits(candidateLibrary, this.actionBits)
    const cumulativeLibraryBits = computeParamLibraryBitLength(
      candidateLibrary,
      this.actionBits,
    )

    let maxExprSize = 3n
    for (let i = 0; i < candidateLibrary.length; i += 1) {
      const sz = computeParamExprSize(candidateLibrary[i]!)
      if (sz > maxExprSize) {
        maxExprSize = sz
      }
    }
    const decodedLib = decodeParamLibraryBits(
      encodedLib,
      this.actionBits,
      maxExprSize * 4n + 32n,
      BigInt(candidateLibrary.length) + 4n,
    )

    let codecRoundTripVerified =
      decodedLib !== null &&
      decodedLib.rest.length === 0 &&
      BigInt(encodedLib.length) === cumulativeLibraryBits &&
      decodedLib.value.length === candidateLibrary.length

    if (codecRoundTripVerified && decodedLib !== null) {
      for (let i = 0; i < candidateLibrary.length; i += 1) {
        if (!paramSkillExprsEqual(decodedLib.value[i]!, candidateLibrary[i]!)) {
          codecRoundTripVerified = false
          break
        }
      }
    }

    const coupledFitsStageBudget = stageExprBits <= stageBudgetBits
    const executedFlatBits = computeFlatSequenceBits(
      BigInt(execution.actionsExecuted.length),
      this.actionBits,
    )
    const blindFlatBlockedByStageBudget =
      flatFromScratchBits > stageBudgetBits && executedFlatBits > stageBudgetBits
    const cumulativeLibBeatsFlat = cumulativeLibraryBits < flatFromScratchBits

    // Promote strictly AFTER live execution, budget check, and codec round-trip all pass
    if (executionSolved && coupledFitsStageBudget && codecRoundTripVerified) {
      this.promotedLibrary.push(stageExpr)
    }

    const report: CoupledCurriculumStageReport = {
      stage: nextStage,
      horizon,
      librarySize: BigInt(this.promotedLibrary.length),
      stageExprBits,
      stageBudgetBits,
      cumulativeLibraryBits,
      flatFromScratchBits,
      encodedLibraryLength: BigInt(encodedLib.length),
      codecRoundTripVerified,
      executionSolved,
      executionTraceLength: BigInt(execution.actionsExecuted.length),
      executionCost: execution.totalCost,
      coupledFitsStageBudget,
      blindFlatBlockedByStageBudget,
      cumulativeLibBeatsFlat,
      coupledCapability: executionSolved && coupledFitsStageBudget ? 1n : 0n,
      blindFlatCapability: blindFlatBlockedByStageBudget ? 0n : 1n,
    }

    this.history.push(report)
    return report
  }

  /** Run stages `1 .. maxStage` and return a complete summary report. */
  public runToStage(maxStage: bigint): CoupledCurriculumLadderReport {
    assertIntegerRange(maxStage, 1n, MAX_COUPLED_CURRICULUM_STAGE, 'maxStage')
    if (maxStage < this.currentStage) {
      throw new RangeError(
        `maxStage (${maxStage.toString()}) cannot be less than currentStage (${this.currentStage.toString()})`,
      )
    }
    while (this.currentStage < maxStage) {
      this.advanceStage()
    }
    const stages = this.stageHistory
    let allStagesSolved = true
    let allCodecsRoundTripped = true
    let nonStagnatingStagesCount = 0n
    let blindFlatBlockedFromStageTwoCount = 0n
    let cumulativeBeatsFlatFromStageFourCount = 0n

    for (let i = 0; i < stages.length; i += 1) {
      const s = stages[i]!
      if (!s.executionSolved || s.coupledCapability !== 1n) {
        allStagesSolved = false
      } else {
        nonStagnatingStagesCount += 1n
      }
      if (!s.codecRoundTripVerified) {
        allCodecsRoundTripped = false
      }
      if (s.stage >= 2n && s.blindFlatBlockedByStageBudget) {
        blindFlatBlockedFromStageTwoCount += 1n
      }
      if (s.stage >= 4n && s.cumulativeLibBeatsFlat) {
        cumulativeBeatsFlatFromStageFourCount += 1n
      }
    }

    const last = stages[stages.length - 1]!
    return {
      blockWidth: this.blockWidth,
      actionBits: this.actionBits,
      maxStage,
      stages,
      allStagesSolved,
      allCodecsRoundTripped,
      nonStagnatingStagesCount,
      blindFlatBlockedFromStageTwoCount,
      cumulativeBeatsFlatFromStageFourCount,
      finalHorizon: last.horizon,
      finalCumulativeLibraryBits: last.cumulativeLibraryBits,
      finalFlatFromScratchBits: last.flatFromScratchBits,
    }
  }
}

export type { PartialWorldMorphism }
