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

function runNegativeControlMutants(): { readonly killed: number; readonly total: number } {
  let killed = 0
  const total = 4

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

  assert.equal(checksPassed, CHECKS_TOTAL)
  const mut = runNegativeControlMutants()
  assert.equal(mut.killed, 4)

  console.log(
    `PASS discrete-tropical-jepa | checks=${checksPassed}/${CHECKS_TOTAL}` +
      ` | lawvere=asymmetric | branching=0_blur | cross_modal=lag3 | lazy_unpack=1site_ok | mutants=${mut.killed}/${mut.total}`,
  )
}

main()
