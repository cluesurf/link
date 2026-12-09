/**
 * Standalone Pure-Discrete Mutated Verification Suite for:
 * Discrete Tropical H-JEPA: Generic Multi-Channel Patch Encoder, Exact Discrete Anti-Collapse
 * Certificate, Directed 1-Lipschitz Lawvere Quasimetric Energy, Spohn-Ranked Discrete Cause
 * Branching, Domain-Agnostic Cross-Modal Predictive Binding, and Spohn k = 1 Lazy Unpack Bridge
 * (`code/sense/discrete-tropical-jepa.ts`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero float literals, zero Math.*, zero Float*Array, zero parseFloat, zero NaN/Infinity.
 * - Zero PRNGs/randomness, zero wall-clock calls, zero .localeCompare.
 */

import assert from 'node:assert/strict'
import {
  INF_COST,
  ZERO_COST,
  costEq,
  costLt,
  finiteCost,
  isFiniteCost,
} from '../../code/base/minimal-kernel'
import { createDefaultTropicalRrtnWeights } from '../../code/guide/tropical-rrtn-and-repair'
import {
  compareBigIntTuples,
  makeDiscreteActionEvent,
  type DiscreteActionEvent,
} from '../../code/sense/signal-and-lifting'
import {
  CrossModalPredictiveBinder,
  DiscreteLatentEncoder,
  DiscreteTropicalJepa,
  JepaLazyUnpackBridge,
  compareAgainstPatchAverageJepa,
  createDeterministicBlockMaskSchedule,
  extractSubBlockND,
  l1Distance,
  l1Norm,
  lawvereEnergy,
  maskBlockInLatticeND,
  runNoisyTextureLeverComparison,
  serializeActionEvents,
  symmetricL1Energy,
  verifyCodebookAntiCollapse,
  verifyLawvereEnergyAxioms,
  type ChannelObservationRecord,
  type DiscretePatchFrame,
  type LawvereAsymmetryWeights,
  type ObservedCodeAssignment,
  type SparseCodebookEntry,
} from '../../code/sense/discrete-tropical-jepa'

let checksPassed = 0
const CHECKS_TOTAL = 11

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

/** Deterministic non-periodic 4-symbol latent cause driver (48 ticks). */
const CAUSE_SEQUENCE: readonly number[] = Object.freeze([
  0, 1, 0, 2, 1, 3, 0, 3,
  2, 1, 1, 0, 3, 2, 2, 0,
  1, 3, 3, 1, 2, 0, 0, 3,
  1, 2, 3, 0, 2, 3, 1, 1,
  3, 0, 1, 2, 2, 3, 0, 0,
  2, 1, 3, 2, 0, 1, 3, 0,
])

const CAUSE_PATTERNS_1D: readonly (readonly bigint[])[] = Object.freeze([
  Object.freeze([10n, 10n, 10n, 10n]),
  Object.freeze([90n, 10n, 90n, 10n]),
  Object.freeze([10n, 90n, 10n, 90n]),
  Object.freeze([140n, 140n, 0n, 0n]),
])

const CAUSE_PATTERNS_2D: readonly (readonly bigint[])[] = Object.freeze([
  Object.freeze([5n, 5n, 5n, 5n]),
  Object.freeze([120n, 0n, 0n, 120n]),
  Object.freeze([0n, 120n, 120n, 0n]),
  Object.freeze([200n, 200n, 40n, 40n]),
])

function makeSimpleFrame(
  tick: bigint,
  channelId: bigint,
  shape: readonly bigint[],
  values: readonly bigint[],
  actionVal: bigint = 1n,
): DiscretePatchFrame {
  return Object.freeze({
    tick,
    shape: Object.freeze([...shape]),
    channels: Object.freeze([
      Object.freeze({
        channelId,
        values: Object.freeze([...values]),
      }),
    ]),
    actions: Object.freeze([makeDiscreteActionEvent(1n, actionVal, tick)]),
  })
}

function checkSubBlockMaskingAndScheduleDeterminism(): void {
  const shape: readonly bigint[] = [8n, 8n]
  const grid = new Array<bigint>(64)
  for (let r = 0; r < 8; r += 1) {
    for (let c = 0; c < 8; c += 1) {
      grid[r * 8 + c] = BigInt(r * 10 + c)
    }
  }

  const sub = extractSubBlockND(grid, shape, [2n, 4n], [3n, 2n])
  assert.equal(compareBigIntTuples(sub.blockShape, [3n, 2n]), 0)
  assert.deepEqual(sub.blockValues, [24n, 25n, 34n, 35n, 44n, 45n])

  // Target-site leakage check: mutating target sites inside [2..5, 4..6) must NOT change masked context
  const mutatedGrid = [...grid]
  mutatedGrid[2 * 8 + 4] = 999999n
  mutatedGrid[4 * 8 + 5] = -888888n
  const masked1 = maskBlockInLatticeND(grid, shape, [2n, 4n], [3n, 2n])
  const masked2 = maskBlockInLatticeND(mutatedGrid, shape, [2n, 4n], [3n, 2n])
  assert.deepEqual(masked1, masked2, 'Masked context must have zero leakage from masked target block')
  assert.equal(masked1[0], grid[0], 'Unmasked context sites must remain unchanged')

  // Deterministic block schedule tiling [8n, 8n] by [4n, 4n] produces 4 canonical tiles
  const schedA = createDeterministicBlockMaskSchedule(shape, [4n, 4n], { temporalHorizonSteps: 2n })
  const schedB = createDeterministicBlockMaskSchedule(shape, [4n, 4n], { temporalHorizonSteps: 2n })
  assert.equal(schedA.length, 4)
  assert.deepEqual(schedA, schedB)
  assert.equal(schedA[0]!.maskId, 'blk:0,0+4,4@h2')
  assert.equal(schedA[3]!.maskId, 'blk:4,4+4,4@h2')
  assert.equal(l1Norm([-3n, 4n, -5n]), 12n)
  assert.equal(l1Distance([1n, 5n], [4n, 1n]), 7n)
  assert.equal(serializeActionEvents([]), 'noop')
}

function checkLatentEncoderInvarianceAndAntiCollapse(): void {
  // 1. Census-only encoder is strictly invariant under nonlinear monotone transforms
  const censusEnc = new DiscreteLatentEncoder({
    liftingLevels: 1,
    quantizationStep: 1n,
    includeCoarseAmplitude: false,
    includeCensusFeatures: true,
    censusRadius: 1,
  })
  const basePatch: readonly bigint[] = [
    2n, 5n, 9n, 3n,
    7n, 1n, 8n, 4n,
    6n, 10n, 0n, 11n,
    12n, 3n, 7n, 2n,
  ]
  const nonlinearPatch = basePatch.map(x => x * x * x + 9n * x + 50n)
  const r1 = censusEnc.encodeSingleChannel(basePatch, [4n, 4n], 0n)
  const r2 = censusEnc.encodeSingleChannel(nonlinearPatch, [4n, 4n], 1n)
  assert.equal(r1.codeId, r2.codeId, 'Census-only encoder must map monotone transform to same codeId')
  assert.equal(r2.createdNewCode, false)

  // 2. Structured 4-class stream passes exact discrete anti-collapse certificate
  const encoder = new DiscreteLatentEncoder({
    liftingLevels: 1,
    quantizationStep: 1n,
    includeCoarseAmplitude: true,
    includeCensusFeatures: false,
  })
  const classes: readonly (readonly bigint[])[] = [
    [0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n],
    [120n, 120n, 120n, 120n, 0n, 0n, 0n, 0n],
    [0n, 0n, 0n, 0n, 120n, 120n, 120n, 120n],
    [240n, 0n, 240n, 0n, 240n, 0n, 240n, 0n],
  ]
  for (let rep = 0; rep < 8; rep += 1) {
    for (let c = 0; c < classes.length; c += 1) {
      encoder.encodeSingleChannel(classes[c]!, [8n], BigInt(rep * 4 + c))
    }
  }
  const sizeBeforeLookup = encoder.codebookSize()
  const obsBeforeLookup = encoder.observationCount()
  const probeSig = encoder.extractChannelSignature(classes[2]!, [8n]).signature
  const found = encoder.lookupSignature(probeSig)
  assert.ok(found !== null)
  assert.equal(found.distance, 0n)
  assert.equal(encoder.codebookSize(), sizeBeforeLookup, 'lookupSignature must be read-only')
  assert.equal(encoder.observationCount(), obsBeforeLookup, 'lookupSignature must not record observations')

  const cert = encoder.verifyAntiCollapse({ minDistinctCodes: 4n, minSeparation: 10n })
  assert.equal(cert.collapsed, false, 'Well-separated repeated classes must pass anti-collapse')
  assert.equal(cert.collapseReason, 'none')
  assert.equal(cert.distinctCodes, 4n)
  assert.ok(cert.minPairwiseSeparation >= 10n)
  assert.ok(cert.mdlGainScaled > 0n)
}

function checkLawvereQuasimetricAxiomsAndRrtnProjection(): void {
  const vectors: readonly (readonly bigint[])[] = [
    [0n, 0n, 0n, 0n],
    [4n, 0n, 2n, 0n],
    [4n, 6n, 2n, 1n],
    [10n, 6n, 5n, 3n],
    [2n, 8n, 0n, 7n],
  ]

  // 1. Default scalar asymmetry (up = 1, down = 8)
  const axDefault = verifyLawvereEnergyAxioms(vectors, 8n)
  assert.equal(axDefault.passed, true)
  assert.equal(axDefault.reflexivityViolations, 0n)
  assert.equal(axDefault.triangleViolations, 0n)
  assert.ok(axDefault.strictAsymmetryCount > 0n)

  // 2. Strictly irreversible mode (asymmetryWeight = 0n => down = INF_COST)
  const axIrrev = verifyLawvereEnergyAxioms(vectors, 0n)
  assert.equal(axIrrev.passed, true)
  assert.equal(costEq(lawvereEnergy([0n, 0n], [3n, 2n], 0n), finiteCost(5n)), true)
  assert.equal(costEq(lawvereEnergy([3n, 2n], [0n, 0n], 0n), INF_COST), true)

  // 3. Explicit LawvereAsymmetryWeights with both 'sum' and 'max' aggregation + TropicalRrtnWeights
  const rrtnWeights = createDefaultTropicalRrtnWeights({
    dim: 4,
    numEdgeTypes: 2,
    distChannels: 4,
    distScaleDen: 1n,
  })
  const maxWeights: LawvereAsymmetryWeights = {
    upWeight: finiteCost(1n),
    downWeight: finiteCost(7n),
    aggregation: 'max',
    rrtnWeights,
  }
  const axMax = verifyLawvereEnergyAxioms(vectors, maxWeights)
  assert.equal(axMax.passed, true)
  assert.equal(axMax.reflexivityViolations, 0n)
  assert.equal(axMax.triangleViolations, 0n)

  // Symmetric L1 is strictly zero-curl blind
  const symFwd = symmetricL1Energy([0n, 0n], [5n, 3n])
  const symRev = symmetricL1Energy([5n, 3n], [0n, 0n])
  assert.equal(costEq(symFwd, symRev), true)
  assert.equal(costLt(lawvereEnergy([0n, 0n], [5n, 3n], 8n), lawvereEnergy([5n, 3n], [0n, 0n], 8n)), true)
}

function checkPassiveMaskedTrainingAndSpohnBranching(): void {
  // 1. Passive large-block masked training over structured 2D frames
  const jepaMasked = new DiscreteTropicalJepa({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    shareCodebook: false,
  })
  const maskSpecs = createDeterministicBlockMaskSchedule([4n, 4n], [2n, 2n], {
    temporalHorizonSteps: 1n,
  })
  const frames2d: DiscretePatchFrame[] = []
  for (let t = 0; t < 16; t += 1) {
    const mode = BigInt(t % 4)
    const vals = new Array<bigint>(16)
    for (let i = 0; i < 16; i += 1) {
      vals[i] = (mode + 1n) * 20n + BigInt((i % 4) * 5)
    }
    frames2d.push(makeSimpleFrame(BigInt(t), 10n, [4n, 4n], vals, 1n))
  }
  const trainReport = jepaMasked.trainPassiveMasked(frames2d, maskSpecs)
  assert.equal(trainReport.framesProcessed, 16)
  assert.equal(trainReport.maskCount, 4)
  assert.equal(trainReport.transitionsObserved, 60n)
  assert.equal(trainReport.collapseCertificate.collapsed, false)
  assert.ok(trainReport.directedLatentEdgeCount > 0n)

  // 2. Imbalanced 3-way multi-modal branching: 8x Branch A, 2x Branch B, 1x Branch C
  const jepaBranch = new DiscreteTropicalJepa({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
  })
  const ctxVals: readonly bigint[] = [10n, 10n, 10n, 10n]
  const branchAVals: readonly bigint[] = [100n, 100n, 0n, 0n]
  const branchBVals: readonly bigint[] = [0n, 0n, 100n, 100n]
  const branchCVals: readonly bigint[] = [50n, 0n, 50n, 0n]

  let ctxCode = 0n
  let tick = 0n
  const feedBranch = (vals: readonly bigint[], count: number): void => {
    for (let i = 0; i < count; i += 1) {
      const obs = jepaBranch.observeTransition(
        makeSimpleFrame(tick, 50n, [4n], ctxVals, 7n),
        makeSimpleFrame(tick + 1n, 50n, [4n], vals, 7n),
        '1:7',
      )
      ctxCode = obs.contextCode
      tick += 2n
    }
  }
  feedBranch(branchAVals, 8)
  feedBranch(branchBVals, 2)
  feedBranch(branchCVals, 1)

  const ranked = jepaBranch.predictRankedLatents(ctxCode, '1:7')
  assert.equal(ranked.length, 3)
  assert.equal(ranked[0]!.hitCount, 8n)
  assert.equal(costEq(ranked[0]!.spohnRank, ZERO_COST), true)
  assert.equal(ranked[1]!.hitCount, 2n)
  assert.equal(costEq(ranked[1]!.spohnRank, finiteCost(2n)), true, 'ceil(log2(8/2)) = 2n')
  assert.equal(ranked[2]!.hitCount, 1n)
  assert.equal(costEq(ranked[2]!.spohnRank, finiteCost(3n)), true, 'ceil(log2(8/1)) = 3n')

  for (let i = 0; i < ranked.length; i += 1) {
    const b = ranked[i]!
    const exact = jepaBranch.predictWithCause(ctxCode, '1:7', b.causeZ)
    assert.ok(exact !== null)
    assert.equal(exact.nextCode, b.nextCode)
    assert.equal(costEq(jepaBranch.minBranchLawvereEnergy(ctxCode, '1:7', b.nextSignature), ZERO_COST), true)
  }

  const belief = jepaBranch.predictRankedBelief(ctxCode, '1:7')
  assert.equal(belief.size(), 3n)
  assert.equal(costEq(belief.minRank(), ZERO_COST), true)
  assert.equal(costEq(belief.rankOf(ranked[0]!.nextCode), ZERO_COST), true)
  assert.equal(costEq(belief.rankOf(ranked[1]!.nextCode), finiteCost(2n)), true)
  assert.equal(costEq(belief.rankOf(ranked[2]!.nextCode), finiteCost(3n)), true)
}

function checkCompareAgainstPatchAverageJepa(): void {
  const report = compareAgainstPatchAverageJepa()
  assert.equal(report.allTheoremsHold, true)
  assert.equal(report.antiCollapsePassed, true)
  assert.equal(report.irreversibilityTheoremHolds, true)
  assert.equal(report.multimodalBranchingTheoremHolds, true)

  assert.equal(report.irreversibility.lawvereDistinguishesArrowOfTime, true)
  assert.equal(report.irreversibility.symmetricL1IsZeroCurlBlind, true)
  assert.equal(report.irreversibility.symmetricL1Asymmetry, 0n)
  assert.equal(costLt(report.irreversibility.forwardLawvereEnergy, report.irreversibility.reverseLawvereEnergy), true)
  assert.equal(costEq(report.irreversibility.reverseGraphCost, INF_COST), true)

  assert.equal(report.multimodalBranching.branchCount, 2)
  assert.equal(report.multimodalBranching.rankZeroBranchCount, 2)
  assert.equal(report.multimodalBranching.tropicalJepaTotalError, 0n)
  assert.equal(report.multimodalBranching.naiveMeanIsInvalidMidpoint, true)
  assert.ok(report.multimodalBranching.naiveMeanTotalError > 0n)
  assert.equal(report.multimodalBranching.tropicalJepaEliminatesBlur, true)
}

function buildCrossModalDataset(
  chA: bigint,
  chB: bigint,
  chDistractor: bigint,
): {
  readonly records: readonly ChannelObservationRecord[]
  readonly actions: readonly DiscreteActionEvent[]
} {
  const records: ChannelObservationRecord[] = []
  const actions: DiscreteActionEvent[] = []
  for (let t = 0; t < CAUSE_SEQUENCE.length; t += 1) {
    const tick = BigInt(t)
    const cause = CAUSE_SEQUENCE[t]!
    actions.push(makeDiscreteActionEvent(9n, BigInt(cause), tick))

    // Channel A follows action at lag +1n (1D shape [4n])
    records.push({
      channelId: chA,
      tick: tick + 1n,
      shape: [4n],
      values: CAUSE_PATTERNS_1D[cause]!,
    })

    // Channel B follows Channel A at lag +3n (action lag +4n), heterogeneous 2D shape [2n, 2n]
    records.push({
      channelId: chB,
      tick: tick + 4n,
      shape: [2n, 2n],
      values: CAUSE_PATTERNS_2D[cause]!,
    })

    // Independent distractor channel orthogonal to cause sequence
    const distIdx = (t * 7 + (t >> 2) * 3) % 4
    records.push({
      channelId: chDistractor,
      tick: tick + 1n,
      shape: [4n],
      values: CAUSE_PATTERNS_1D[distIdx]!,
    })
  }
  return { records, actions }
}

function checkCrossModalPredictiveBinderLagAndClusters(): void {
  const binder = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 8n,
    minMatchedSamples: 8,
    minBindingMdlGainScaled: 12n * 65536n,
  })

  const { records, actions } = buildCrossModalDataset(1001n, 2002n, 3003n)
  binder.observeBatch(records, actions)
  const graph = binder.discoverBindings()

  assert.deepEqual(graph.channelIds, [1001n, 2002n, 3003n])
  assert.equal(graph.calibratedActionDelays.get(1001n), 1n)
  assert.equal(graph.calibratedActionDelays.get(2002n), 4n)

  const abEdge = graph.edges.find(e => e.sourceChannelId === 1001n && e.targetChannelId === 2002n)
  assert.ok(abEdge !== undefined, 'Must discover binding edge 1001n -> 2002n')
  assert.equal(abEdge.estimatedLagTicks, 3n, 'Exact lag 1001n -> 2002n must equal 3n')
  assert.equal(abEdge.contradictionCount, 0n)
  assert.equal(abEdge.bidirectionalBound, true)
  assert.ok(abEdge.crossChannelMdlGainScaled > 0n)

  // Verify [1001n, 2002n] form one common-cause cluster while distractor 3003n stays isolated
  const abCluster = graph.commonCauseClusters.find(c => c.includes(1001n))
  const distCluster = graph.commonCauseClusters.find(c => c.includes(3003n))
  assert.deepEqual(abCluster, [1001n, 2002n])
  assert.deepEqual(distCluster, [3003n])

  // Verify learned cross-channel predictive map predicts exact target code at Spohn rank 0n
  const srcEnc = binder.getChannelEncoder(1001n)!
  const tgtEnc = binder.getChannelEncoder(2002n)!
  for (let c = 0; c < 4; c += 1) {
    const srcSig = srcEnc.extractChannelSignature(CAUSE_PATTERNS_1D[c]!, [4n]).signature
    const tgtSig = tgtEnc.extractChannelSignature(CAUSE_PATTERNS_2D[c]!, [2n, 2n]).signature
    const srcLookup = srcEnc.lookupSignature(srcSig)!
    const tgtLookup = tgtEnc.lookupSignature(tgtSig)!
    const preds = binder.predictTargetChannel(1001n, 2002n, srcLookup.codeId)
    assert.equal(preds.length, 1)
    assert.equal(preds[0]!.targetCode, tgtLookup.codeId)
    assert.equal(costEq(preds[0]!.spohnRank, ZERO_COST), true)
  }
}

function checkLazyUnpackBridgeAndDyadicTrace(): void {
  // 1. Default 2D 10x10 noisy texture benchmark (99% unpredictable texture, 1% lever at [7n, 3n])
  const rep2d = runNoisyTextureLeverComparison()
  assert.equal(rep2d.allCriteriaPassed, true)
  assert.equal(rep2d.totalSites, 100n)
  assert.equal(rep2d.stayedCoarseBeforeContradiction, true)
  assert.equal(rep2d.bridgePreFlipUnpackedCount, 0)
  assert.equal(rep2d.exactLeverIsolated, true)
  assert.equal(compareBigIntTuples(rep2d.bridgeIsolatedCoords!, [7n, 3n]), 0)
  assert.equal(rep2d.zeroPostSplitContradictions, true)
  assert.equal(rep2d.bridgePostSplitContradictions, 0n)
  assert.equal(rep2d.compactQuotientBeatsRawMemorizer, true)
  assert.equal(rep2d.naiveCoarseRemainsContradicted, true)
  assert.ok(BigInt(rep2d.bridgeRefinementSteps) <= rep2d.bridgeTheoreticalLog2Bound + 1n)
  assert.ok(rep2d.bridgeRingStats.windowCount <= rep2d.bridgeRingStats.maxRingWindows)
  assert.ok(rep2d.bridgeRingStats.eventCount <= rep2d.bridgeRingStats.maxRingEvents)

  // 2. Generalization to 3D [4n, 4n, 4n] lattice (64 sites, 1-site lever at [3n, 1n, 2n])
  const rep3d = runNoisyTextureLeverComparison({
    shape: [4n, 4n, 4n],
    channelId: 808n,
    leverCoords: [3n, 1n, 2n],
    preFlipSteps: 6,
    postFlipSteps: 20,
  })
  assert.equal(rep3d.allCriteriaPassed, true)
  assert.equal(rep3d.exactLeverIsolated, true)
  assert.equal(compareBigIntTuples(rep3d.bridgeIsolatedCoords!, [3n, 1n, 2n]), 0)
  assert.equal(rep3d.bridgeRefinementSteps, 6, 'Exact log2(64) = 6 dyadic bisections in 3D')
  assert.equal(rep3d.bridgePostSplitContradictions, 0n)
}

function checkModalityAgnosticChannelIdPermutationInvariance(): void {
  // Rename anonymous channel IDs completely across both CrossModalPredictiveBinder and LazyUnpackBridge
  const binderA = new CrossModalPredictiveBinder({
    encoderConfig: { liftingLevels: 1, quantizationStep: 1n, includeCoarseAmplitude: true, includeCensusFeatures: false },
    minLagTicks: 0n,
    maxLagTicks: 8n,
    minMatchedSamples: 8,
    minBindingMdlGainScaled: 12n * 65536n,
  })
  const binderB = new CrossModalPredictiveBinder({
    encoderConfig: { liftingLevels: 1, quantizationStep: 1n, includeCoarseAmplitude: true, includeCensusFeatures: false },
    minLagTicks: 0n,
    maxLagTicks: 8n,
    minMatchedSamples: 8,
    minBindingMdlGainScaled: 12n * 65536n,
  })

  const dsA = buildCrossModalDataset(10n, 20n, 30n)
  const dsB = buildCrossModalDataset(900010n, 900020n, 900030n)
  binderA.observeBatch(dsA.records, dsA.actions)
  binderB.observeBatch(dsB.records, dsB.actions)
  const gA = binderA.discoverBindings()
  const gB = binderB.discoverBindings()

  assert.equal(gA.edges.length, gB.edges.length)
  assert.equal(gA.edges[0]!.estimatedLagTicks, gB.edges[0]!.estimatedLagTicks)
  assert.equal(gA.edges[0]!.crossChannelMdlGainScaled, gB.edges[0]!.crossChannelMdlGainScaled)

  const leverA = runNoisyTextureLeverComparison({ channelId: 404n, preFlipSteps: 6, postFlipSteps: 16 })
  const leverB = runNoisyTextureLeverComparison({ channelId: 777777n, preFlipSteps: 6, postFlipSteps: 16 })
  assert.equal(leverA.exactLeverIsolated, true)
  assert.equal(leverB.exactLeverIsolated, true)
  assert.equal(compareBigIntTuples(leverA.bridgeIsolatedCoords!, leverB.bridgeIsolatedCoords!), 0)
  assert.equal(leverA.bridgeRefinementSteps, leverB.bridgeRefinementSteps)
  assert.equal(leverA.bridgeTotalContradictions, leverB.bridgeTotalContradictions)
  assert.equal(leverA.bridgeRefinedDistinctStates, leverB.bridgeRefinedDistinctStates)
}

function checkAntiCollapseSurpriseAndMergeRadiusHardening(): void {
  // 1. CRITICAL-3(i): 999:1 degenerate collapse MUST be rejected by low_code_entropy
  const entries999: SparseCodebookEntry[] = [
    {
      codeId: 0n,
      coarseSignature: [0n, 0n, 0n, 0n],
      l1Prototype: [0n, 0n, 0n, 0n],
      sampleCount: 999n,
      firstSeenTick: 0n,
      lastSeenTick: 998n,
      prototypeRadiusL1: 0n,
    },
    {
      codeId: 1n,
      coarseSignature: [1_000_000n, 1_000_000n, 1_000_000n, 1_000_000n],
      l1Prototype: [1_000_000n, 1_000_000n, 1_000_000n, 1_000_000n],
      sampleCount: 1n,
      firstSeenTick: 999n,
      lastSeenTick: 999n,
      prototypeRadiusL1: 0n,
    },
  ]
  const obs999: ObservedCodeAssignment[] = []
  for (let i = 0; i < 999; i += 1) {
    obs999.push({
      codeId: 0n,
      rawVector: [
        BigInt(i % 10),
        BigInt((i * 3) % 10),
        BigInt((i * 7) % 10),
        BigInt((i * 11) % 10),
      ],
    })
  }
  obs999.push({ codeId: 1n, rawVector: [10_000_000n, 10_000_000n, 10_000_000n, 10_000_000n] })
  const cert999 = verifyCodebookAntiCollapse(entries999, obs999)
  assert.equal(cert999.collapsed, true)
  assert.equal(cert999.collapseReason, 'low_code_entropy')
  assert.ok(cert999.collapseReasons.includes('low_code_entropy'))

  // 998:2 collapse with duplicated outlier (positive MDL possible, still caught by entropy floor)
  const obs998: ObservedCodeAssignment[] = obs999.slice(0, 998)
  obs998.push({ codeId: 1n, rawVector: [10_000_000n, 10_000_000n, 10_000_000n, 10_000_000n] })
  obs998.push({ codeId: 1n, rawVector: [10_000_000n, 10_000_000n, 10_000_000n, 10_000_000n] })
  const cert998 = verifyCodebookAntiCollapse(entries999, obs998)
  assert.equal(cert998.collapsed, true)
  assert.ok(cert998.collapseReasons.includes('low_code_entropy'))

  // 2. CRITICAL-3(ii): K = N = 20 outlier-exploiting pure memorizer MUST fail with negative MDL
  const memEntries: SparseCodebookEntry[] = Array.from({ length: 20 }, (_, i) => {
    const val = i === 0 ? 1_000_000_000_000n : BigInt(i)
    const vec = Array.from({ length: 16 }, () => val)
    return Object.freeze({
      codeId: BigInt(i),
      coarseSignature: Object.freeze(vec),
      l1Prototype: Object.freeze(vec),
      sampleCount: 1n,
      firstSeenTick: BigInt(i),
      lastSeenTick: BigInt(i),
      prototypeRadiusL1: 0n,
    })
  })
  const memObs: ObservedCodeAssignment[] = memEntries.map(e => ({
    codeId: e.codeId,
    rawVector: e.l1Prototype,
  }))
  const certMem = verifyCodebookAntiCollapse(memEntries, memObs)
  assert.equal(certMem.collapsed, true)
  assert.equal(certMem.collapseReason, 'degenerate_memorizer')
  assert.ok(certMem.collapseReasons.includes('degenerate_memorizer'))
  assert.ok(certMem.collapseReasons.includes('non_positive_mdl_gain'))
  assert.ok(certMem.mdlGainScaled < 0n, 'K=N memorizer must strictly have negative MDL gain')

  // 3. MINOR-1: Unseen surprising branch preserves non-zero predictionErrorEnergy
  const jepaSurprise = new DiscreteTropicalJepa({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
  })
  const fCtx = makeSimpleFrame(0n, 1n, [4n], [10n, 10n, 10n, 10n], 1n)
  const fA = makeSimpleFrame(1n, 1n, [4n], [0n, 0n, 0n, 0n], 1n)
  const fB = makeSimpleFrame(2n, 1n, [4n], [100n, 100n, 100n, 100n], 1n)
  const firstObs = jepaSurprise.observeTransition(fCtx, fA, 'a')
  assert.equal(costEq(firstObs.predictionErrorEnergy, ZERO_COST), true)
  const surpriseObs = jepaSurprise.observeTransition(fCtx, fB, 'a')
  assert.equal(surpriseObs.wasPreviouslySeenBranch, false)
  assert.equal(isFiniteCost(surpriseObs.predictionErrorEnergy), true)
  if (isFiniteCost(surpriseObs.predictionErrorEnergy)) {
    assert.ok(
      surpriseObs.predictionErrorEnergy.value > 0n,
      'Unseen surprising branch must report strictly positive predictionErrorEnergy',
    )
  }

  // 4. MINOR-2: encodeSignature and lookupSignature agree identically when mergeRadiusL1 > 0n
  const mergeEnc = new DiscreteLatentEncoder({
    liftingLevels: 0,
    quantizationStep: 1n,
    mergeRadiusL1: 5n,
    includeCoarseAmplitude: true,
    includeCensusFeatures: false,
  })
  mergeEnc.encodeSignature([0n], 0n)
  mergeEnc.encodeSignature([6n], 1n)
  for (let i = 0; i < 10; i += 1) {
    mergeEnc.encodeSignature([3n], BigInt(2 + i))
  }
  for (let i = 0; i < 10; i += 1) {
    mergeEnc.encodeSignature([2n], BigInt(20 + i))
  }
  // Exact coordinatewise L1 median of [0, 10x 2, 10x 3] (21 items) is 2n
  assert.deepEqual(mergeEnc.getEntry(0n)!.l1Prototype, [2n])
  const lk = mergeEnc.lookupSignature([4n])
  const en = mergeEnc.encodeSignature([4n], 99n, undefined, false)
  assert.ok(lk !== null)
  assert.equal(lk.codeId, en.codeId, 'lookupSignature and encodeSignature must agree on codeId')
  assert.equal(lk.codeId, 1n)
}

function checkCrossModalBinderRejectsPeriodicClocksAndBinaryNoise(): void {
  // 1. Unrelated identical-rate periodic clocks (P = 4 vs P = 4) across maxLag = 8 AND maxLag = 3
  for (const maxLag of [8n, 3n] as const) {
    const binder = new CrossModalPredictiveBinder({
      encoderConfig: {
        liftingLevels: 1,
        quantizationStep: 1n,
        includeCoarseAmplitude: true,
        includeCensusFeatures: false,
      },
      minLagTicks: 0n,
      maxLagTicks: maxLag,
      minMatchedSamples: 8,
    })
    for (let t = 0; t < 40; t += 1) {
      binder.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[t % 4]! })
      binder.observeChannel({ channelId: 2n, tick: BigInt(t), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[(t + 1) % 4]! })
    }
    const g = binder.discoverBindings()
    assert.equal(g.edges.length, 0, `Unrelated P=4 clocks (maxLag=${maxLag.toString()}) must produce 0 edges`)
    assert.deepEqual(g.commonCauseClusters, [[1n], [2n]])
  }

  // 2. Unrelated harmonic-rate periodic clocks (P = 4 vs P = 2)
  const binderP4P2 = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 8n,
    minMatchedSamples: 8,
  })
  for (let t = 0; t < 40; t += 1) {
    binderP4P2.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[t % 4]! })
    binderP4P2.observeChannel({ channelId: 2n, tick: BigInt(t), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[t % 2]! })
  }
  const gP4P2 = binderP4P2.discoverBindings()
  assert.equal(gP4P2.edges.length, 0, 'Unrelated P=4 vs P=2 clocks must produce 0 edges')
  assert.deepEqual(gP4P2.commonCauseClusters, [[1n], [2n]])

  // 3. Completely unrelated noisy binary channels (maxLag = 25n, default minBindingMdlGainScaled = 1n)
  const binderNoisy = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 25n,
    minMatchedSamples: 8,
  })
  for (let t = 0; t < 48; t += 1) {
    const tb = BigInt(t)
    const idxA = (((tb * 1103515245n + 12345n) >> 8n) & 1n) === 1n ? 1 : 0
    const idxB = (((tb * tb * 37n + tb * 19n + 7n) ^ (tb >> 2n)) % 17n) > 8n ? 1 : 0
    binderNoisy.observeChannel({ channelId: 1n, tick: tb, shape: [4n], values: CAUSE_PATTERNS_1D[idxA]! })
    binderNoisy.observeChannel({ channelId: 2n, tick: tb, shape: [2n, 2n], values: CAUSE_PATTERNS_2D[idxB]! })
  }
  const gNoisy = binderNoisy.discoverBindings()
  assert.equal(gNoisy.edges.length, 0, 'Unrelated noisy binary channels must produce 0 edges')
  assert.deepEqual(gNoisy.commonCauseClusters, [[1n], [2n]])

  // 4. Independent non-Markov period-13 & period-17 clocks MUST produce 0 spurious cross-channel edges
  const cyc13: readonly number[] = [0, 0, 1, 0, 0, 2, 0, 1, 1, 2, 1, 3, 2]
  const binderP13 = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 8n,
    minMatchedSamples: 8,
  })
  for (let t = 0; t < 78; t += 1) {
    binderP13.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[cyc13[t % 13]!]! })
    binderP13.observeChannel({ channelId: 2n, tick: BigInt(t), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[cyc13[(t + 3) % 13]!]! })
  }
  const gP13 = binderP13.discoverBindings()
  assert.equal(gP13.edges.length, 0, 'Independent period-13 non-Markov clocks must produce 0 edges')
  assert.deepEqual(gP13.commonCauseClusters, [[1n], [2n]])

  const cyc17: readonly number[] = [0, 0, 1, 0, 0, 2, 0, 1, 1, 2, 1, 3, 2, 3, 3, 1, 2]
  const binderP17 = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 8n,
    minMatchedSamples: 8,
  })
  for (let t = 0; t < 102; t += 1) {
    binderP17.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[cyc17[t % 17]!]! })
    binderP17.observeChannel({ channelId: 2n, tick: BigInt(t), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[cyc17[(t + 4) % 17]!]! })
  }
  const gP17 = binderP17.discoverBindings()
  assert.equal(gP17.edges.length, 0, 'Independent period-17 non-Markov clocks must produce 0 edges')
  assert.deepEqual(gP17.commonCauseClusters, [[1n], [2n]])

  // 5. Positive controls: sparse irregular impulse train & hold-5 step driver MUST bind cleanly
  const pulseTicks = new Set<number>([3, 10, 14, 25, 31, 44])
  const binderPulse = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 10n,
    minMatchedSamples: 8,
  })
  for (let t = 0; t < 55; t += 1) {
    const aIdx = pulseTicks.has(t) ? 1 : 0
    const yIdx = t >= 3 && pulseTicks.has(t - 3) ? 1 : 0
    binderPulse.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[aIdx]! })
    binderPulse.observeChannel({ channelId: 2n, tick: BigInt(t), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[yIdx]! })
  }
  const gPulse = binderPulse.discoverBindings()
  assert.equal(gPulse.edges.length, 1)
  assert.equal(gPulse.edges[0]!.estimatedLagTicks, 3n)
  assert.deepEqual(gPulse.commonCauseClusters, [[1n, 2n]])

  const holdLevels: readonly number[] = [0, 1, 3, 2, 0, 3, 1, 2, 3, 0]
  const binderStep = new CrossModalPredictiveBinder({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    minLagTicks: 0n,
    maxLagTicks: 10n,
    minMatchedSamples: 8,
  })
  for (let t = 0; t < 50; t += 1) {
    const lv = holdLevels[(t - (t % 5)) / 5]!
    binderStep.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[lv]! })
    binderStep.observeChannel({ channelId: 2n, tick: BigInt(t + 3), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[lv]! })
  }
  const gStep = binderStep.discoverBindings()
  assert.equal(gStep.edges.length, 1)
  assert.equal(gStep.edges[0]!.estimatedLagTicks, 3n)
  assert.deepEqual(gStep.commonCauseClusters, [[1n, 2n]])
}

function checkLazyUnpackXorUnsolvableNegativeLargeAndIncremental(): void {
  const trainPairs: readonly (readonly [bigint, bigint])[] = [
    [0n, 0n], [1n, 1n], [0n, 1n], [1n, 0n],
    [0n, 0n], [0n, 1n], [1n, 0n], [1n, 1n],
    [1n, 1n], [0n, 1n], [0n, 0n], [1n, 0n],
  ]
  const testPairs: readonly (readonly [bigint, bigint])[] = [
    [0n, 0n], [0n, 1n], [1n, 0n], [1n, 1n],
  ]

  // 1. 4x4 2-cell XOR (both noise=false and noise=true) -> 0n postSplitContradictions & 4/4 held-out
  for (const withNoise of [false, true] as const) {
    const bridge = new JepaLazyUnpackBridge({
      coarseEncoderConfig: {
        liftingLevels: 2,
        quantizationStep: 128n,
        includeCoarseAmplitude: true,
        includeCensusFeatures: false,
      },
      windowTicks: 1n,
      maxRingWindows: 32,
      maxRingEvents: 4096,
    })
    const mkFrame = (t: number, a: bigint, b: bigint): DiscretePatchFrame => {
      const vals = new Array<bigint>(16).fill(0n)
      if (withNoise) {
        for (let i = 0; i < 16; i += 1) {
          const pol = (i & 1) === 0 ? 1n : -1n
          vals[i] = pol * (((BigInt(t) * 131n + BigInt(i >> 1) * 37n + 19n) % 40n) + 1n)
        }
      }
      vals[3] = a * 2n
      vals[12] = b * 2n
      return makeSimpleFrame(BigInt(t), 1n, [4n, 4n], vals, 1n)
    }
    for (let t = 0; t < trainPairs.length; t += 1) {
      const [a, b] = trainPairs[t]!
      bridge.observeStep(mkFrame(t, a, b), (a ^ b) === 0n ? 10n : 20n, '1:1')
    }
    const st = bridge.getStats()
    assert.equal(st.postSplitContradictions, 0n, `4x4 XOR (noise=${String(withNoise)}) must have 0n post-split contradictions`)
    const ids = st.unpackedCoordinates.map(u => u.featureId).sort()
    assert.deepEqual(ids, ['raw_coord:1:0,3', 'raw_coord:1:3,0'])
    for (let k = 0; k < testPairs.length; k += 1) {
      const [a, b] = testPairs[k]!
      assert.equal(bridge.predictOutcome(mkFrame(100 + k, a, b), '1:1'), (a ^ b) === 0n ? 10n : 20n)
    }
  }

  // 2. 10x10 (100 sites, 98% oscillatory texture noise) + 2-cell XOR at (2,7) & (8,1)
  const b100 = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 2,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 32,
    maxRingEvents: 8192,
  })
  const mk100 = (t: number, a: bigint, b: bigint): DiscretePatchFrame => {
    const vals = new Array<bigint>(100).fill(0n)
    for (let i = 0; i < 100; i += 1) {
      const pairIdx = BigInt(i >> 1)
      const pol = (i & 1) === 0 ? 1n : -1n
      vals[i] = pol * (((BigInt(t) * 131n + pairIdx * 37n + BigInt(t) * pairIdx * 17n + 19n) % 47n) + 1n)
    }
    vals[27] = a * 2n
    vals[81] = b * 2n
    return makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n)
  }
  for (let t = 0; t < trainPairs.length; t += 1) {
    const [a, b] = trainPairs[t]!
    b100.observeStep(mk100(t, a, b), (a ^ b) === 0n ? 10n : 20n, '1:1')
  }
  assert.equal(b100.getStats().postSplitContradictions, 0n)
  assert.deepEqual(
    b100.unpackedCoordinates.map(u => u.featureId).sort(),
    ['raw_coord:7:2,7', 'raw_coord:7:8,1'],
  )
  for (let k = 0; k < testPairs.length; k += 1) {
    const [a, b] = testPairs[k]!
    assert.equal(b100.predictOutcome(mk100(200 + k, a, b), '1:1'), (a ^ b) === 0n ? 10n : 20n)
  }

  // 3. Incremental same-channel unpack (excludes already-unpacked coord instead of skipping channel)
  const incBridge = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 1,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 32,
    maxRingEvents: 4096,
  })
  for (let t = 0; t < 10; t += 1) {
    const c1 = t >= 4 ? (t % 2 === 0 ? 2n : 0n) : 0n
    incBridge.observeStep(makeSimpleFrame(BigInt(t), 1n, [4n], [0n, c1, 0n, 0n], 1n), c1 === 0n ? 10n : 20n, '1:1')
  }
  assert.deepEqual(incBridge.unpackedCoordinates.map(u => u.featureId), ['raw_coord:1:1'])
  for (let t = 10; t < 24; t += 1) {
    const c1 = t % 2 === 0 ? 2n : 0n
    const c3 = t >= 12 && ((t >> 1) % 2 === 0) ? 2n : 0n
    const out = (c1 === 0n ? 10n : 20n) + (c3 === 0n ? 0n : 100n)
    incBridge.observeStep(makeSimpleFrame(BigInt(t), 1n, [4n], [0n, c1, 0n, c3], 1n), out, '1:1')
  }
  assert.deepEqual(incBridge.unpackedCoordinates.map(u => u.featureId), ['raw_coord:1:1', 'raw_coord:1:3'])
  assert.equal(incBridge.predictOutcome(makeSimpleFrame(100n, 1n, [4n], [0n, 0n, 0n, 0n], 1n), '1:1'), 10n)
  assert.equal(incBridge.predictOutcome(makeSimpleFrame(101n, 1n, [4n], [0n, 2n, 0n, 0n], 1n), '1:1'), 20n)
  assert.equal(incBridge.predictOutcome(makeSimpleFrame(102n, 1n, [4n], [0n, 0n, 0n, 2n], 1n), '1:1'), 110n)
  assert.equal(incBridge.predictOutcome(makeSimpleFrame(103n, 1n, [4n], [0n, 2n, 0n, 2n], 1n), '1:1'), 120n)

  // 4. Unsolvable identical frames fail closed without unpacking zero-gain features
  const unsolvBridge = new JepaLazyUnpackBridge({ windowTicks: 1n, maxRingWindows: 8, maxRingEvents: 256 })
  unsolvBridge.observeStep(makeSimpleFrame(0n, 1n, [4n], [0n, 0n, 0n, 0n], 1n), 10n, 'a')
  const rUnsolv = unsolvBridge.observeStep(makeSimpleFrame(1n, 1n, [4n], [0n, 0n, 0n, 0n], 1n), 20n, 'a')
  assert.equal(rUnsolv.contradictionDetected, true)
  assert.equal(rUnsolv.unpackTriggered, false)
  assert.equal(rUnsolv.unsolvableContradiction, true)
  assert.equal(rUnsolv.newlyUnpackedFeature, null)
  assert.equal(unsolvBridge.unpackedCoordinates.length, 0)

  // 5. Negative ticks (-50n..-47n) & huge ticks (10_000_000n) anchor lazily with 0 empty-window evictions
  const negBridge = new JepaLazyUnpackBridge({ windowTicks: 1n, maxRingWindows: 8, maxRingEvents: 256 })
  for (let t = -50; t < -46; t += 1) {
    const vals: readonly bigint[] = [t === -47 ? 2n : 0n, 0n, 0n, 0n]
    negBridge.observeStep(makeSimpleFrame(BigInt(t), 1n, [4n], vals, 1n), t === -47 ? 20n : 10n, 'a')
  }
  assert.equal(negBridge.streamBus.ringWindowCount(), 4)
  assert.equal(negBridge.streamBus.pendingEventCount(), 0)
  assert.equal(negBridge.getStats().unpackCount, 1n)
  assert.deepEqual(negBridge.unpackedCoordinates.map(u => u.featureId), ['raw_coord:1:0'])

  const bigBridge = new JepaLazyUnpackBridge({ windowTicks: 1n, maxRingWindows: 8, maxRingEvents: 256 })
  bigBridge.observeStep(makeSimpleFrame(10_000_000n, 1n, [4n], [0n, 0n, 0n, 0n], 1n), 10n, 'a')
  assert.equal(bigBridge.streamBus.ringWindowCount(), 1)
  assert.equal(bigBridge.streamBus.ringMemoryStats().evictedWindowCount, 0n)

  // 6. Multi-action & multi-coarse-regime non-thrashing (bucket-scoped unpack, 0 ping-pong wipes, 100% held-out)
  const multiActBridge = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 1,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 32,
    maxRingEvents: 4096,
  })
  for (let t = 0; t < 60; t += 1) {
    const isA = t < 6 ? true : t < 12 ? false : t % 2 === 0
    const c0 = t % 3 === 0 ? 2n : 0n
    const c3 = ((t >> 1) % 2) === 0 ? 2n : 0n
    const out = isA ? (c0 === 0n ? 10n : 20n) : (c3 === 0n ? 100n : 200n)
    multiActBridge.observeStep(
      makeSimpleFrame(BigInt(t), 1n, [4n], [c0, 0n, 0n, c3], isA ? 1n : 2n),
      out,
      isA ? 'A' : 'B',
    )
  }
  assert.equal(multiActBridge.getStats().postSplitContradictions, 0n)
  assert.equal(multiActBridge.getStats().unpackCount, 2n)
  assert.deepEqual(multiActBridge.unpackedCoordinates.map(u => u.featureId), ['raw_coord:1:0', 'raw_coord:1:3'])
  assert.equal(multiActBridge.predictOutcome(makeSimpleFrame(200n, 1n, [4n], [0n, 0n, 0n, 9n], 1n), 'A'), 10n)
  assert.equal(multiActBridge.predictOutcome(makeSimpleFrame(201n, 1n, [4n], [2n, 0n, 0n, 9n], 1n), 'A'), 20n)
  assert.equal(multiActBridge.predictOutcome(makeSimpleFrame(202n, 1n, [4n], [9n, 0n, 0n, 0n], 2n), 'B'), 100n)
  assert.equal(multiActBridge.predictOutcome(makeSimpleFrame(203n, 1n, [4n], [9n, 0n, 0n, 2n], 2n), 'B'), 200n)

  const multiRegimeBridge = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 1,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 32,
    maxRingEvents: 4096,
  })
  for (let t = 0; t < 60; t += 1) {
    const dark = t < 6 ? true : t < 12 ? false : t % 2 === 0
    const base = dark ? 0n : 500n
    const c0 = t % 3 === 0 ? 2n : 0n
    const c3 = ((t >> 1) % 2) === 0 ? 2n : 0n
    const out = dark ? (c0 === 0n ? 10n : 20n) : (c3 === 0n ? 100n : 200n)
    multiRegimeBridge.observeStep(
      makeSimpleFrame(BigInt(t), 1n, [4n], [base + c0, base, base, base + c3], 1n),
      out,
      'same_action',
    )
  }
  assert.equal(multiRegimeBridge.getStats().coarseDistinctCodes, 2n)
  assert.equal(multiRegimeBridge.getStats().postSplitContradictions, 0n)
  assert.equal(multiRegimeBridge.getStats().unpackCount, 2n)
  assert.deepEqual(multiRegimeBridge.unpackedCoordinates.map(u => u.featureId), ['raw_coord:1:0', 'raw_coord:1:3'])

  // 7. 10x10 2-cell XOR inside 98% binary noise at high coordinates (8,7) & (9,9)
  const binXorPairs: readonly (readonly [bigint, bigint])[] = [
    [0n, 0n], [1n, 1n], [0n, 1n], [1n, 0n],
    [0n, 0n], [0n, 1n], [1n, 0n], [1n, 1n],
    [1n, 1n], [0n, 1n], [0n, 0n], [1n, 0n],
    [0n, 1n], [1n, 0n], [1n, 1n], [0n, 0n],
  ]
  const bBinXor = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 2,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 32,
    maxRingEvents: 8192,
  })
  const mkBinXor = (t: number, a: bigint, b: bigint): DiscretePatchFrame => {
    const vals = new Array<bigint>(100).fill(0n)
    for (let i = 0; i < 100; i += 1) {
      const bit = ((BigInt(t) * 131n + BigInt(i) * 37n + BigInt(t * i) * 17n + 19n) >> 2n) & 1n
      vals[i] = bit === 0n ? -1n : 1n
    }
    vals[87] = a * 2n
    vals[99] = b * 2n
    return makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n)
  }
  for (let t = 0; t < binXorPairs.length; t += 1) {
    const [a, b] = binXorPairs[t]!
    bBinXor.observeStep(mkBinXor(t, a, b), (a ^ b) === 0n ? 10n : 20n, '1:1')
  }
  assert.equal(bBinXor.getStats().postSplitContradictions, 0n)
  assert.deepEqual(
    bBinXor.unpackedCoordinates.map(u => u.featureId).sort(),
    ['raw_coord:7:8,7', 'raw_coord:7:9,9'],
  )
  for (let k = 0; k < testPairs.length; k += 1) {
    const [a, b] = testPairs[k]!
    assert.equal(bBinXor.predictOutcome(mkBinXor(200 + k, a, b), '1:1'), (a ^ b) === 0n ? 10n : 20n)
  }

  // 8. Multi-valued (3-/4-valued) 10x10 XOR recovery + pure unsolvable 10x10 noise anti-overfit (20/20 streams)
  const mixDiscrete = (seed: bigint, t: bigint, idx: bigint, mod: bigint): bigint => {
    let x =
      (t * 6364136223846793005n +
        idx * 1442695040888963407n +
        seed * 2685821657736338717n) &
      ((1n << 62n) - 1n)
    x = ((x ^ (x >> 17n)) * 2246822519n) & ((1n << 62n) - 1n)
    x = x ^ (x >> 13n)
    return x % mod
  }

  const multiXorPairs: readonly (readonly [bigint, bigint])[] = [
    ...binXorPairs,
    [1n, 0n], [0n, 1n], [1n, 1n], [0n, 0n],
  ]
  for (const card of [3n, 4n] as const) {
    const bCardXor = new JepaLazyUnpackBridge({
      coarseEncoderConfig: {
        liftingLevels: 2,
        quantizationStep: 128n,
        includeCoarseAmplitude: true,
        includeCensusFeatures: false,
      },
      windowTicks: 1n,
      maxRingWindows: 32,
      maxRingEvents: 8192,
    })
    const mkCardXor = (t: number, a: bigint, b: bigint): DiscretePatchFrame => {
      const vals = new Array<bigint>(100)
      for (let i = 0; i < 100; i += 1) {
        vals[i] = mixDiscrete(card * 100n, BigInt(t), BigInt(i), card) - (card >> 1n)
      }
      vals[87] = a * 2n
      vals[99] = b * 2n
      return makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n)
    }
    for (let t = 0; t < multiXorPairs.length; t += 1) {
      const [a, b] = multiXorPairs[t]!
      bCardXor.observeStep(mkCardXor(t, a, b), (a ^ b) === 0n ? 10n : 20n, '1:1')
    }
    assert.equal(bCardXor.getStats().unpackCount, 1n)
    assert.equal(bCardXor.getStats().postSplitContradictions, 0n)
    assert.deepEqual(
      bCardXor.unpackedCoordinates.map(u => u.featureId).sort(),
      ['raw_coord:7:8,7', 'raw_coord:7:9,9'],
    )
    for (let k = 0; k < testPairs.length; k += 1) {
      const [a, b] = testPairs[k]!
      assert.equal(bCardXor.predictOutcome(mkCardXor(300 + k, a, b), '1:1'), (a ^ b) === 0n ? 10n : 20n)
    }
  }

  for (const card of [2n, 3n, 4n] as const) {
    for (let seed = 1; seed <= 5; seed += 1) {
      const bNoise = new JepaLazyUnpackBridge({
        coarseEncoderConfig: {
          liftingLevels: 2,
          quantizationStep: 128n,
          includeCoarseAmplitude: true,
          includeCensusFeatures: false,
        },
        windowTicks: 1n,
        maxRingWindows: 24,
        maxRingEvents: 8192,
      })
      for (let t = 0; t < 32; t += 1) {
        const vals = new Array<bigint>(100)
        for (let i = 0; i < 100; i += 1) {
          vals[i] =
            mixDiscrete(BigInt(seed) * 997n + card * 31n, BigInt(t), BigInt(i), card) -
            (card >> 1n)
        }
        const out =
          mixDiscrete(BigInt(seed) * 7919n + 123n, BigInt(t), 9999n, 2n) === 0n ? 10n : 20n
        bNoise.observeStep(makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n), out, '1:1')
      }
      assert.equal(
        bNoise.getStats().unpackCount,
        0n,
        `Pure unsolvable ${card.toString()}-valued noise (seed=${String(seed)}) must produce 0n false unpacks`,
      )
      assert.equal(bNoise.unpackedCoordinates.length, 0)
    }
  }

  for (let seed = 1; seed <= 5; seed += 1) {
    const bTexNoise = new JepaLazyUnpackBridge({
      coarseEncoderConfig: {
        liftingLevels: 2,
        quantizationStep: 128n,
        includeCoarseAmplitude: true,
        includeCensusFeatures: false,
      },
      windowTicks: 1n,
      maxRingWindows: 24,
      maxRingEvents: 8192,
    })
    for (let t = 0; t < 32; t += 1) {
      const vals = new Array<bigint>(100)
      for (let i = 0; i < 100; i += 1) {
        const pair = BigInt(i >> 1)
        const pol = (i & 1) === 0 ? 1n : -1n
        vals[i] = (mixDiscrete(BigInt(seed) * 997n, BigInt(t), pair, 48n) + 1n) * pol
      }
      const out =
        mixDiscrete(BigInt(seed) * 7919n + 55n, BigInt(t), 9999n, 2n) === 0n ? 10n : 20n
      bTexNoise.observeStep(makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n), out, '1:1')
    }
    assert.equal(
      bTexNoise.getStats().unpackCount,
      0n,
      `Pure unsolvable 48-valued texture noise (seed=${String(seed)}) must produce 0n false unpacks`,
    )
    assert.equal(bTexNoise.unpackedCoordinates.length, 0)
  }

  // 9. Exact upper-bound guard in evaluateFeatureOnGrid (coord === shape[ax] MUST throw RangeError)
  const bBound = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 1,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 16,
    maxRingEvents: 1024,
  })
  for (let t = 0; t < 8; t += 1) {
    const vals = new Array<bigint>(16).fill(0n)
    const lv = t >= 4 && t % 2 === 0 ? 2n : 0n
    vals[15] = lv // coord [3n, 3n] on [4n, 4n]
    bBound.observeStep(makeSimpleFrame(BigInt(t), 1n, [4n, 4n], vals, 1n), lv === 0n ? 10n : 20n, '1:1')
  }
  assert.deepEqual(bBound.unpackedCoordinates.map(u => u.featureId), ['raw_coord:1:3,3'])
  assert.throws(
    () =>
      bBound.predictOutcome(
        makeSimpleFrame(99n, 1n, [3n, 3n], new Array<bigint>(9).fill(0n), 1n),
        '1:1',
      ),
    RangeError,
    'Evaluating feature coord === shape[ax] on smaller grid must throw RangeError',
  )

  // 10. Long-horizon (T = 120) anytime sequential-peeking pure-noise rejection across lattice sizes & outcome cardinalities
  const longNoiseCases: readonly {
    readonly label: string
    readonly shape: readonly bigint[]
    readonly nSites: number
    readonly ring: number
    readonly outCard: bigint
    readonly seeds: readonly bigint[]
  }[] = [
    { label: '10x10_2out_ring24', shape: [10n, 10n], nSites: 100, ring: 24, outCard: 2n, seeds: [101n, 106n] },
    { label: '10x10_3out_ring24', shape: [10n, 10n], nSites: 100, ring: 24, outCard: 3n, seeds: [301n, 305n] },
    { label: '4x4_2out_ring12', shape: [4n, 4n], nSites: 16, ring: 12, outCard: 2n, seeds: [301n, 305n] },
    { label: '3x2_2out_ring24', shape: [3n, 2n], nSites: 6, ring: 24, outCard: 2n, seeds: [301n, 305n] },
  ]
  for (let ci = 0; ci < longNoiseCases.length; ci += 1) {
    const cfg = longNoiseCases[ci]!
    const nSites = cfg.nSites
    for (let si = 0; si < cfg.seeds.length; si += 1) {
      const seed = cfg.seeds[si]!
      const bLong = new JepaLazyUnpackBridge({
        coarseEncoderConfig: {
          liftingLevels: 2,
          quantizationStep: 128n,
          includeCoarseAmplitude: true,
          includeCensusFeatures: false,
        },
        windowTicks: 1n,
        maxRingWindows: cfg.ring,
        maxRingEvents: 8192,
      })
      for (let t = 0; t < 120; t += 1) {
        const vals = new Array<bigint>(nSites)
        for (let i = 0; i < nSites; i += 1) {
          vals[i] = mixDiscrete(seed * 997n + 62n, BigInt(t), BigInt(i), 2n) - 1n
        }
        const outIdx = mixDiscrete(seed * 7919n + 123n, BigInt(t), 9999n, cfg.outCard)
        bLong.observeStep(
          makeSimpleFrame(BigInt(t), 7n, cfg.shape, vals, 1n),
          10n * (outIdx + 1n),
          '1:1',
        )
      }
      assert.equal(
        bLong.getStats().unpackCount,
        0n,
        `Long-horizon pure noise (${cfg.label}, seed=${seed.toString()}) must produce 0n false unpacks`,
      )
      assert.equal(bLong.unpackedCoordinates.length, 0)
    }
  }

  // 11. Skewed-prior 10x10 XOR recovery (3:1 outcome skew on ring = 24 binary noise)
  const skewBridge = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 2,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 24,
    maxRingEvents: 8192,
  })
  const skewSeq: readonly (readonly [bigint, bigint])[] = [
    [0n, 0n], [1n, 1n], [0n, 0n], [0n, 1n], [1n, 1n], [0n, 0n], [1n, 1n], [1n, 0n],
  ]
  const mkSkewGrid = (t: number, a: bigint, b: bigint): DiscretePatchFrame => {
    const vals = new Array<bigint>(100)
    for (let i = 0; i < 100; i += 1) {
      vals[i] = mixDiscrete(482n, BigInt(t), BigInt(i), 2n) - 1n
    }
    vals[87] = a * 2n
    vals[99] = b * 2n
    return makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n)
  }
  for (let t = 0; t < 40; t += 1) {
    const [a, b] = skewSeq[t % skewSeq.length]!
    skewBridge.observeStep(mkSkewGrid(t, a, b), (a ^ b) === 0n ? 10n : 20n, '1:1')
  }
  assert.equal(skewBridge.getStats().unpackCount, 1n)
  assert.equal(skewBridge.getStats().postSplitContradictions, 0n)
  assert.deepEqual(
    skewBridge.unpackedCoordinates.map(u => u.featureId).sort(),
    ['raw_coord:7:8,7', 'raw_coord:7:9,9'],
  )
  for (let k = 0; k < testPairs.length; k += 1) {
    const [a, b] = testPairs[k]!
    assert.equal(skewBridge.predictOutcome(mkSkewGrid(500 + k, a, b), '1:1'), (a ^ b) === 0n ? 10n : 20n)
  }

  // 12. Sequential branch-split k = 1 -> k = 1 inside 48-valued noise (isolates contradicting sub-branch cleanly)
  const branchBridge = new JepaLazyUnpackBridge({
    coarseEncoderConfig: {
      liftingLevels: 2,
      quantizationStep: 128n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    windowTicks: 1n,
    maxRingWindows: 24,
    maxRingEvents: 8192,
  })
  const mkBranchGrid = (t: number, a: bigint, b: bigint): DiscretePatchFrame => {
    const vals = new Array<bigint>(100)
    for (let i = 0; i < 100; i += 1) {
      const pair = BigInt(i >> 1)
      const pol = (i & 1) === 0 ? 1n : -1n
      vals[i] = (mixDiscrete(777n, BigInt(t), pair, 48n) + 1n) * pol
    }
    vals[22] = a * 2n
    vals[77] = b * 2n
    return makeSimpleFrame(BigInt(t), 7n, [10n, 10n], vals, 1n)
  }
  for (let t = 0; t < 24; t += 1) {
    const a = BigInt(t % 2)
    const b = BigInt((t >> 1) % 2)
    branchBridge.observeStep(mkBranchGrid(t, a, b), a === 0n ? 10n : 20n, '1:1')
  }
  assert.deepEqual(branchBridge.unpackedCoordinates.map(u => u.featureId), ['raw_coord:7:2,2'])
  for (let t = 24; t < 60; t += 1) {
    const a = BigInt(t % 2)
    const b = BigInt((t >> 1) % 2)
    const out = a === 0n ? 10n : b === 0n ? 20n : 30n
    branchBridge.observeStep(mkBranchGrid(t, a, b), out, '1:1')
  }
  assert.equal(branchBridge.getStats().unpackCount, 2n)
  assert.deepEqual(
    branchBridge.unpackedCoordinates.map(u => u.featureId),
    ['raw_coord:7:2,2', 'raw_coord:7:7,7'],
  )
  for (let q = 0; q < 20; q += 1) {
    const a = BigInt(q % 2)
    const b = BigInt((q >> 1) % 2)
    const exp = a === 0n ? 10n : b === 0n ? 20n : 30n
    assert.equal(branchBridge.predictOutcome(mkBranchGrid(500 + q, a, b), '1:1'), exp)
  }

  // 13. Aged-out contradiction clears pending-unpack state once ring buffer becomes consistent
  const staleBridge = new JepaLazyUnpackBridge({
    windowTicks: 1n,
    maxRingWindows: 6,
    maxRingEvents: 256,
  })
  staleBridge.observeStep(makeSimpleFrame(0n, 1n, [4n], [0n, 0n, 0n, 0n], 1n), 10n, 'a')
  const firstConflict = staleBridge.observeStep(
    makeSimpleFrame(1n, 1n, [4n], [0n, 0n, 0n, 0n], 1n),
    20n,
    'a',
  )
  assert.equal(firstConflict.unsolvableContradiction, true)
  for (let t = 2; t < 12; t += 1) {
    const stepRes = staleBridge.observeStep(
      makeSimpleFrame(BigInt(t), 1n, [4n], [0n, 0n, 0n, 0n], 1n),
      10n,
      'a',
    )
    if (t >= 8) {
      assert.equal(stepRes.contradictionDetected, false)
      assert.equal(stepRes.unpackTriggered, false)
      assert.equal(stepRes.unsolvableContradiction, false)
    }
  }
  assert.equal(staleBridge.getStats().unpackCount, 0n)
}

function runNegativeControlMutants(): { readonly killed: number; readonly total: number } {
  let killed = 0
  const total = 7

  // Mutant 1: Collapsed constant encoder AND trivial K = N memorizer MUST fail anti-collapse certificate
  if (
    runMutantCheck('collapsed_encoder_fails_anti_collapse', () => {
      const constantEntry: SparseCodebookEntry = Object.freeze({
        codeId: 0n,
        coarseSignature: Object.freeze([0n, 0n]),
        l1Prototype: Object.freeze([0n, 0n]),
        sampleCount: 8n,
        firstSeenTick: 0n,
        lastSeenTick: 7n,
        prototypeRadiusL1: 0n,
      })
      const constantObs: ObservedCodeAssignment[] = Array.from({ length: 8 }, (_, i) => ({
        codeId: 0n,
        rawVector: [BigInt(i * 10), BigInt(i * 5)],
      }))
      const certConst = verifyCodebookAntiCollapse([constantEntry], constantObs)
      assert.equal(certConst.collapseReason, 'constant_encoder')

      // Also verify K = N memorizer fails positive MDL gain
      const memEntries: SparseCodebookEntry[] = Array.from({ length: 6 }, (_, i) =>
        Object.freeze({
          codeId: BigInt(i),
          coarseSignature: Object.freeze([BigInt(i * 10), BigInt(i * 10)]),
          l1Prototype: Object.freeze([BigInt(i * 10), BigInt(i * 10)]),
          sampleCount: 1n,
          firstSeenTick: BigInt(i),
          lastSeenTick: BigInt(i),
          prototypeRadiusL1: 0n,
        }),
      )
      const memObs: ObservedCodeAssignment[] = memEntries.map(e => ({
        codeId: e.codeId,
        rawVector: e.l1Prototype,
      }))
      const certMem = verifyCodebookAntiCollapse(memEntries, memObs)
      assert.equal(certMem.collapsed, true)
      assert.ok(certMem.collapseReasons.includes('non_positive_mdl_gain'))

      // Assert non-collapsed (must throw on collapsed constant encoder!)
      assert.equal(certConst.collapsed, false)
    })
  ) {
    killed += 1
  }

  // Mutant 2: Swapping / flattening directed Lawvere asymmetry breaks arrow-of-time irreversibility
  if (
    runMutantCheck('swapped_lawvere_asymmetry_fails_irreversibility', () => {
      const startSig: readonly bigint[] = [0n, 0n, 0n, 0n]
      const endSig: readonly bigint[] = [16n, 16n, 0n, 0n]
      // Corrupt weights by swapping upWeight=8n, downWeight=1n (reversing arrow of time)
      const swappedWeights: LawvereAsymmetryWeights = {
        upWeight: finiteCost(8n),
        downWeight: finiteCost(1n),
      }
      const fwdCorrupt = lawvereEnergy(startSig, endSig, swappedWeights)
      const revCorrupt = lawvereEnergy(endSig, startSig, swappedWeights)
      assert.equal(costLt(fwdCorrupt, revCorrupt), true, 'Swapped weights must fail forward < reverse')
    })
  ) {
    killed += 1
  }

  // Mutant 3: Breaking lazy k = 1 unpack ring history (maxRingWindows = 1) fails noisy-texture lever isolation
  if (
    runMutantCheck('broken_lazy_unpack_fails_noisy_lever', () => {
      const brokenBridge = new JepaLazyUnpackBridge({
        coarseEncoderConfig: {
          liftingLevels: 2,
          quantizationStep: 128n,
          includeCoarseAmplitude: true,
          includeCensusFeatures: false,
        },
        windowTicks: 1n,
        maxRingWindows: 1, // Corrupt ring capacity: only 1 window retained -> cannot contrast outcomes on k=1!
        maxRingEvents: 256,
      })

      for (let t = 0; t < 16; t += 1) {
        const tick = BigInt(t)
        const leverState = t < 4 ? 0n : (t % 2 === 0 ? 2n : 0n)
        const outcome = leverState === 0n ? 10n : 20n
        const values = new Array<bigint>(16)
        for (let i = 0; i < 16; i += 1) {
          if (i === 11) {
            values[i] = leverState
          } else {
            const pair = BigInt(i >> 1)
            const pol = (i & 1) === 0 ? 1n : -1n
            values[i] = pol * (((tick * 131n + pair * 37n + 19n) % 40n) + 1n)
          }
        }
        brokenBridge.observeStep(makeSimpleFrame(tick, 404n, [4n, 4n], values, 1n), outcome, '1:1')
      }

      const st = brokenBridge.getStats()
      assert.ok(st.unpackCount > 0n, 'Broken 1-window ring cannot trigger lazy unpack')
      assert.equal(st.unpackedCoordinates.length, 1)
    })
  ) {
    killed += 1
  }

  // Mutant 4: Decoupling channel B from channel A's latent cause destroys cross-modal binding
  if (
    runMutantCheck('decoupled_channel_destroys_cross_modal_binding', () => {
      const binder = new CrossModalPredictiveBinder({
        encoderConfig: { liftingLevels: 1, quantizationStep: 1n, includeCoarseAmplitude: true, includeCensusFeatures: false },
        minLagTicks: 0n,
        maxLagTicks: 6n,
        minMatchedSamples: 8,
        minBindingMdlGainScaled: 12n * 65536n,
      })
      for (let t = 0; t < CAUSE_SEQUENCE.length; t += 1) {
        const tick = BigInt(t)
        const causeA = CAUSE_SEQUENCE[t]!
        // Decoupled orthogonal sequence for channel 2002n
        const decoupledB = (t * 7 + (t >> 2) * 3) % 4
        binder.observeChannel({ channelId: 1001n, tick, shape: [4n], values: CAUSE_PATTERNS_1D[causeA]! })
        binder.observeChannel({ channelId: 2002n, tick: tick + 3n, shape: [2n, 2n], values: CAUSE_PATTERNS_2D[decoupledB]! })
      }
      const graph = binder.discoverBindings()
      const boundEdge = graph.edges.find(
        e => e.sourceChannelId === 1001n && e.targetChannelId === 2002n && e.bidirectionalBound,
      )
      assert.ok(boundEdge !== undefined, 'Decoupled channels must NOT form bidirectional binding')
    })
  ) {
    killed += 1
  }

  // Mutant 5: Degenerate 999:1 collapse MUST fail non-collapsed assertion
  if (
    runMutantCheck('degenerate_999_to_1_collapse_fails_anti_collapse', () => {
      const e999: SparseCodebookEntry[] = [
        { codeId: 0n, coarseSignature: [0n], l1Prototype: [0n], sampleCount: 999n, firstSeenTick: 0n, lastSeenTick: 998n, prototypeRadiusL1: 0n },
        { codeId: 1n, coarseSignature: [1_000_000n], l1Prototype: [1_000_000n], sampleCount: 1n, firstSeenTick: 999n, lastSeenTick: 999n, prototypeRadiusL1: 0n },
      ]
      const o999: ObservedCodeAssignment[] = Array.from({ length: 1000 }, (_, i) => ({
        codeId: i === 999 ? 1n : 0n,
        rawVector: [i === 999 ? 10_000_000n : BigInt(i % 10)],
      }))
      const cert = verifyCodebookAntiCollapse(e999, o999)
      assert.equal(cert.collapsed, false)
    })
  ) {
    killed += 1
  }

  // Mutant 6: Outlier-exploiting K = N = 20 pure memorizer MUST fail non-collapsed assertion
  if (
    runMutantCheck('outlier_k_equals_n_memorizer_fails_anti_collapse', () => {
      const memE: SparseCodebookEntry[] = Array.from({ length: 20 }, (_, i) => {
        const v = Array.from({ length: 16 }, () => (i === 0 ? 1_000_000_000_000n : BigInt(i)))
        return { codeId: BigInt(i), coarseSignature: v, l1Prototype: v, sampleCount: 1n, firstSeenTick: BigInt(i), lastSeenTick: BigInt(i), prototypeRadiusL1: 0n }
      })
      const memO: ObservedCodeAssignment[] = memE.map(e => ({ codeId: e.codeId, rawVector: e.l1Prototype }))
      const cert = verifyCodebookAntiCollapse(memE, memO)
      assert.equal(cert.collapsed, false)
    })
  ) {
    killed += 1
  }

  // Mutant 7: Unrelated identical-rate P = 4 periodic clocks MUST NOT bind in CrossModalPredictiveBinder
  if (
    runMutantCheck('unrelated_periodic_clocks_fail_cross_modal_binding', () => {
      const binder = new CrossModalPredictiveBinder({
        encoderConfig: { liftingLevels: 1, quantizationStep: 1n, includeCoarseAmplitude: true, includeCensusFeatures: false },
        minLagTicks: 0n,
        maxLagTicks: 8n,
        minMatchedSamples: 8,
      })
      for (let t = 0; t < 40; t += 1) {
        binder.observeChannel({ channelId: 1n, tick: BigInt(t), shape: [4n], values: CAUSE_PATTERNS_1D[t % 4]! })
        binder.observeChannel({ channelId: 2n, tick: BigInt(t), shape: [2n, 2n], values: CAUSE_PATTERNS_2D[(t + 1) % 4]! })
      }
      const graph = binder.discoverBindings()
      assert.ok(graph.edges.length > 0, 'Unrelated periodic clocks must not produce any binding edge')
    })
  ) {
    killed += 1
  }

  return { killed, total }
}

function main(): void {
  runCheck('subblock_masking_and_schedule_determinism', checkSubBlockMaskingAndScheduleDeterminism)
  runCheck('discrete_latent_encoder_invariance_and_anti_collapse', checkLatentEncoderInvarianceAndAntiCollapse)
  runCheck('lawvere_quasimetric_axioms_and_rrtn_projection', checkLawvereQuasimetricAxiomsAndRrtnProjection)
  runCheck('passive_masked_training_and_spohn_branching', checkPassiveMaskedTrainingAndSpohnBranching)
  runCheck('compare_against_patch_average_jepa_theorems', checkCompareAgainstPatchAverageJepa)
  runCheck('cross_modal_predictive_binder_lag_and_clusters', checkCrossModalPredictiveBinderLagAndClusters)
  runCheck('lazy_unpack_bridge_ring_bounds_and_dyadic_trace', checkLazyUnpackBridgeAndDyadicTrace)
  runCheck('modality_agnostic_channel_id_permutation_invariance', checkModalityAgnosticChannelIdPermutationInvariance)
  runCheck('anti_collapse_surprise_and_merge_radius_hardening', checkAntiCollapseSurpriseAndMergeRadiusHardening)
  runCheck(
    'cross_modal_binder_rejects_periodic_clocks_and_binary_noise',
    checkCrossModalBinderRejectsPeriodicClocksAndBinaryNoise,
  )
  runCheck(
    'lazy_unpack_xor_unsolvable_negative_large_and_incremental',
    checkLazyUnpackXorUnsolvableNegativeLargeAndIncremental,
  )

  assert.equal(checksPassed, CHECKS_TOTAL)
  const mut = runNegativeControlMutants()
  assert.equal(mut.killed, 7)

  console.log(
    `PASS discrete-tropical-jepa | checks=${checksPassed}/${CHECKS_TOTAL}` +
      ` | lawvere=asymmetric | branching=0_blur | cross_modal=lag3 | lazy_unpack=1site_and_xor_ok | mutants=${mut.killed}/${mut.total}`,
  )
}

main()
