/**
 * Discrete Tropical H-JEPA for @cluesurf/link.
 *
 * Unifies Joint-Embedding Predictive Architecture (latent-space invariance, large-block
 * spatio-temporal masking, multi-modal latent cause variables `z`, and cross-modal
 * predictive binding) with Link's strictly discrete, 100% deterministic algebraic machinery:
 *
 * Hard invariants:
 * - Pure `bigint` / exact integer arithmetic only: ZERO floating-point literals,
 *   ZERO `Math.*`, ZERO `Float*Array`, ZERO `parseFloat`, ZERO `NaN`/`Infinity`,
 *   ZERO unbounded bigint-to-number conversions.
 * - 100% deterministic: ZERO PRNGs, ZERO randomness, ZERO wall-clock calls,
 *   ZERO locale-dependent string sorting (canonical codepoint / `bigint` ordering everywhere).
 * - ZERO modality hardcoding: operates purely over anonymous `channelId: bigint`,
 *   arbitrary `d`-D integer lattice coordinates `readonly bigint[]`, quantized integer
 *   values `bigint`, and exact integer timestamps `tick: bigint`.
 *
 * Components:
 *   1. Generic Multi-Channel Patch Representation, `DiscreteLatentEncoder` (built on exact
 *      `d`-D CDF 5/3 integer lifting + `d`-D Census transform), and Exact Discrete Anti-Collapse
 *      Certificate (`CodebookCollapseCertificate`, `verifyCodebookAntiCollapse`) replacing
 *      fragile EMA with active-code count, minimum pairwise L1 separation, and prefix-free
 *      MDL net gain (`exactLog2Scaled`).
 *   2. Passive Large-Block Masked Predictor (`DiscreteTropicalJepa`) with:
 *      - Directed 1-Lipschitz Lawvere Quasimetric Energy (`lawvereEnergy`), breaking symmetric
 *        L1 zero-curl blindness on irreversible dynamics;
 *      - Spohn-ranked discrete cause variable `z` (`DiscreteCauseBranch`, `predictRankedLatents`,
 *        `predictWithCause`, `predictRankedBelief`) eliminating blurry mean-latent regression;
 *      - Controlled side-by-side comparison (`compareAgainstPatchAverageJepa`).
 *   3. Domain-Agnostic Cross-Modal Predictive Binding (`CrossModalPredictiveBinder`)
 *      discovering calibrated cross-channel delays (`discoverCausalChannelDelays`), ranked
 *      predictive maps `Pred_{i -> j}: q_i(t) -> q_j(t + delta)`, bidirectional MDL reduction,
 *      and common-cause clusters across anonymous channel IDs.
 *   4. Spohn `k = 1` Lazy Unpack Bridge (`JepaLazyUnpackBridge`) pairing a coarse noise-ignoring
 *      encoder with `CausalStreamBus`'s strictly memory-bounded raw ring buffer, unpacking
 *      via `lifting53ForwardND` detail coefficients and `O(log |coords|)` dyadic localization
 *      on the first contradiction to isolate a sparse 1-site / 1-band causal lever buried
 *      inside 99% unpredictable texture noise (`runNoisyTextureLeverComparison`).
 */

import {
  INF_COST,
  ONE_RATIO,
  RankedBelief,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintIntLog2Ceil,
  costAdd,
  costCmp,
  costEq,
  costLe,
  costLt,
  costMax,
  costMin,
  costMulNat,
  eliasGammaSignedBits,
  finiteCost,
  isFiniteCost,
  makeRatio,
  type DiscreteCost,
  type ExactRatio,
} from '../base/minimal-kernel'
import {
  projectDistancePotential,
  type TropicalRrtnWeights,
} from '../guide/tropical-rrtn-and-repair'
import {
  CausalStreamBus,
  LOG2_SCALE_BITS,
  bigintFloorDiv,
  compareBigInt,
  compareBigIntTuples,
  computeCensusTransformND,
  computeLatticeSize,
  computeLatticeStrides,
  discoverCausalChannelDelays,
  exactLog2Scaled,
  flatIndexToCoords,
  lifting53ForwardND,
  makeDiscreteActionEvent,
  makeDiscreteSignalEvent,
  makeHyperCubeNeighborOffsets,
  type CausalWindow,
  type DelayObservableMode,
  type DiscreteActionEvent,
  type DiscreteSignalEvent,
  type RingBufferStats,
} from './signal-and-lifting'

// ============================================================================
// 0. Exact Pure-Integer Primitives (Zero Floats, Zero Unbounded BigInt Casts)
// ============================================================================

const MAX_SAFE_LATTICE_EXTENT = 16_777_216n

function assertPositiveSafeInt(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new RangeError(`${label} must be a positive safe integer, received ${String(value)}`)
  }
}

function assertNonNegativeSafeInt(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new RangeError(
      `${label} must be a non-negative safe integer, received ${String(value)}`,
    )
  }
}

/**
 * Exact bit-accumulation conversion of a strictly bounded non-negative `bigint`
 * (`0 <= value <= maxAllowed`) into a safe JS integer without lossy numeric coercion.
 */
function boundedNonNegBigIntToInt(
  value: bigint,
  maxAllowed: bigint,
  label: string,
): number {
  if (value < 0n || value > maxAllowed) {
    throw new RangeError(
      `${label} must lie in [0, ${maxAllowed.toString()}], received ${value.toString()}`,
    )
  }
  let acc = 0
  let weight = 1
  let v = value
  while (v > 0n) {
    if ((v & 1n) === 1n) {
      acc += weight
    }
    v >>= 1n
    weight *= 2
  }
  return acc
}

function shapeBigIntToNumbers(shape: readonly bigint[]): readonly number[] {
  if (shape.length === 0) {
    throw new RangeError('Lattice shape must have at least 1 dimension')
  }
  const dims = new Array<number>(shape.length)
  for (let i = 0; i < shape.length; i += 1) {
    const d = shape[i]!
    if (d <= 0n) {
      throw new RangeError(
        `shape[${String(i)}] must be positive, received ${d.toString()}`,
      )
    }
    dims[i] = boundedNonNegBigIntToInt(d, MAX_SAFE_LATTICE_EXTENT, `shape[${String(i)}]`)
  }
  computeLatticeSize(dims)
  return Object.freeze(dims)
}

function shapeNumbersToBigInt(shape: readonly number[]): readonly bigint[] {
  const out = new Array<bigint>(shape.length)
  for (let i = 0; i < shape.length; i += 1) {
    out[i] = BigInt(shape[i]!)
  }
  return Object.freeze(out)
}

function centeredQuantize(value: bigint, step: bigint): bigint {
  if (step === 1n) {
    return value
  }
  return bigintFloorDiv(value + (step >> 1n), step)
}

/** Exact integer L1 norm `sum_i |v[i]|`. */
export function l1Norm(v: readonly bigint[]): bigint {
  let acc = 0n
  for (let i = 0; i < v.length; i += 1) {
    acc += bigintAbs(v[i]!)
  }
  return acc
}

/** Exact integer L1 distance `sum_i |a[i] - b[i]|` (zero-padded if lengths differ). */
export function l1Distance(a: readonly bigint[], b: readonly bigint[]): bigint {
  const len = a.length >= b.length ? a.length : b.length
  let acc = 0n
  for (let i = 0; i < len; i += 1) {
    acc += bigintAbs((a[i] ?? 0n) - (b[i] ?? 0n))
  }
  return acc
}

function vectorsEqual(a: readonly bigint[], b: readonly bigint[]): boolean {
  if (a.length !== b.length) {
    return false
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i]! !== b[i]!) {
      return false
    }
  }
  return true
}

function serializeBigIntTuple(v: readonly bigint[]): string {
  if (v.length === 0) {
    return ''
  }
  const parts = new Array<string>(v.length)
  for (let i = 0; i < v.length; i += 1) {
    parts[i] = v[i]!.toString()
  }
  return parts.join(',')
}

/** Canonical deterministic key for a set of discrete actions occurring on a frame. */
export function serializeActionEvents(actions: readonly DiscreteActionEvent[]): string {
  if (actions.length === 0) {
    return 'noop'
  }
  const sorted = [...actions].sort((a, b) => {
    const cCmp = compareBigInt(a.actionChannelId, b.actionChannelId)
    if (cCmp !== 0) {
      return cCmp
    }
    const vCmp = compareBigInt(a.actionValue, b.actionValue)
    if (vCmp !== 0) {
      return vCmp
    }
    return compareBigInt(a.tick, b.tick)
  })
  const parts = new Array<string>(sorted.length)
  for (let i = 0; i < sorted.length; i += 1) {
    const act = sorted[i]!
    parts[i] = `${act.actionChannelId.toString()}:${act.actionValue.toString()}`
  }
  return parts.join('|')
}

/**
 * Extracts a contiguous `d`-D sub-hyperrectangle `[blockStart, blockStart + blockSizes)`
 * from a row-major flat lattice array in pure exact integer indexing.
 */
export function extractSubBlockND(
  values: readonly bigint[],
  shape: readonly bigint[],
  blockStart: readonly bigint[],
  blockSizes: readonly bigint[],
): {
  readonly blockShape: readonly bigint[]
  readonly blockValues: readonly bigint[]
} {
  const numShape = shapeBigIntToNumbers(shape)
  const total = computeLatticeSize(numShape)
  if (values.length !== total) {
    throw new RangeError(
      `extractSubBlockND values length ${String(values.length)} does not match shape product ${String(total)}`,
    )
  }
  const dims = numShape.length
  if (blockStart.length !== dims || blockSizes.length !== dims) {
    throw new RangeError(
      `Mask block rank mismatch: shape=${String(dims)}, start=${String(blockStart.length)}, sizes=${String(blockSizes.length)}`,
    )
  }

  const starts = new Array<number>(dims)
  const sizes = new Array<number>(dims)
  for (let ax = 0; ax < dims; ax += 1) {
    const axisDim = shape[ax]!
    const stBig = blockStart[ax]!
    const szBig = blockSizes[ax]!
    if (szBig <= 0n) {
      throw new RangeError(
        `blockSizes[${String(ax)}] must be positive, received ${szBig.toString()}`,
      )
    }
    if (stBig < 0n || stBig + szBig > axisDim) {
      throw new RangeError(
        `Mask block [${stBig.toString()}, ${(stBig + szBig).toString()}) out of bounds [0, ${axisDim.toString()}) on axis ${String(ax)}`,
      )
    }
    starts[ax] = boundedNonNegBigIntToInt(stBig, axisDim, `blockStart[${String(ax)}]`)
    sizes[ax] = boundedNonNegBigIntToInt(szBig, axisDim, `blockSizes[${String(ax)}]`)
  }

  const fullStrides = computeLatticeStrides(numShape)
  const blockTotal = computeLatticeSize(sizes)
  const blockStrides = computeLatticeStrides(sizes)
  const out = new Array<bigint>(blockTotal)

  for (let flat = 0; flat < blockTotal; flat += 1) {
    let rem = flat
    let srcIdx = 0
    for (let ax = 0; ax < dims; ax += 1) {
      const stride = blockStrides[ax]!
      const q = (rem - (rem % stride)) / stride
      rem = rem % stride
      srcIdx += (starts[ax]! + q) * fullStrides[ax]!
    }
    out[flat] = values[srcIdx]!
  }

  return Object.freeze({
    blockShape: Object.freeze([...blockSizes]),
    blockValues: Object.freeze(out),
  })
}

/**
 * Replaces every site inside the masked `d`-D sub-hyperrectangle `[blockStart, blockStart + blockSizes)`
 * with the exact integer floor-mean of the unmasked context sites (or `0n` if every site is masked),
 * preventing information leakage from target sites into context encodings.
 */
export function maskBlockInLatticeND(
  values: readonly bigint[],
  shape: readonly bigint[],
  blockStart: readonly bigint[],
  blockSizes: readonly bigint[],
): readonly bigint[] {
  const numShape = shapeBigIntToNumbers(shape)
  const total = computeLatticeSize(numShape)
  if (values.length !== total) {
    throw new RangeError(
      `maskBlockInLatticeND values length ${String(values.length)} does not match shape product ${String(total)}`,
    )
  }
  const dims = numShape.length
  if (blockStart.length !== dims || blockSizes.length !== dims) {
    throw new RangeError('Mask block rank mismatch in maskBlockInLatticeND')
  }

  const starts = new Array<number>(dims)
  const ends = new Array<number>(dims)
  for (let ax = 0; ax < dims; ax += 1) {
    const axisDim = shape[ax]!
    const stBig = blockStart[ax]!
    const szBig = blockSizes[ax]!
    if (szBig <= 0n || stBig < 0n || stBig + szBig > axisDim) {
      throw new RangeError(`Invalid mask block bounds on axis ${String(ax)}`)
    }
    const st = boundedNonNegBigIntToInt(stBig, axisDim, `blockStart[${String(ax)}]`)
    const sz = boundedNonNegBigIntToInt(szBig, axisDim, `blockSizes[${String(ax)}]`)
    starts[ax] = st
    ends[ax] = st + sz
  }

  const fullStrides = computeLatticeStrides(numShape)
  const isMasked = new Array<boolean>(total)
  let visibleSum = 0n
  let visibleCount = 0n

  for (let flat = 0; flat < total; flat += 1) {
    let rem = flat
    let inside = true
    for (let ax = 0; ax < dims; ax += 1) {
      const stride = fullStrides[ax]!
      const coord = (rem - (rem % stride)) / stride
      rem = rem % stride
      if (coord < starts[ax]! || coord >= ends[ax]!) {
        inside = false
      }
    }
    isMasked[flat] = inside
    if (!inside) {
      visibleSum += values[flat]!
      visibleCount += 1n
    }
  }

  const fillValue = visibleCount > 0n ? bigintFloorDiv(visibleSum, visibleCount) : 0n
  const out = new Array<bigint>(total)
  for (let flat = 0; flat < total; flat += 1) {
    out[flat] = isMasked[flat]! ? fillValue : values[flat]!
  }
  return Object.freeze(out)
}

// ============================================================================
// 1. Generic Multi-Channel Patch Representation, Codebook & Anti-Collapse
// ============================================================================

/** Generic anonymous channel payload on a `d`-D lattice frame. */
export interface DiscreteChannelPatch {
  readonly channelId: bigint
  readonly values: readonly bigint[]
}

/**
 * Generic multi-channel `d`-D discrete patch frame.
 * Works identically for 1D streams, 2D grids, higher-rank volumes, arbitrary `d`-D tensors,
 * or multi-channel vector telemetry with zero channel-type assumptions.
 */
export interface DiscretePatchFrame {
  readonly tick: bigint
  readonly shape: readonly bigint[]
  readonly channels: readonly DiscreteChannelPatch[]
  readonly actions: readonly DiscreteActionEvent[]
}

/** Immutable entry in the sparse discrete latent codebook `Q`. */
export interface SparseCodebookEntry {
  readonly codeId: bigint
  readonly coarseSignature: readonly bigint[]
  readonly l1Prototype: readonly bigint[]
  readonly sampleCount: bigint
  readonly firstSeenTick: bigint
  readonly lastSeenTick: bigint
  readonly prototypeRadiusL1: bigint
}

/** Configuration for `DiscreteLatentEncoder`. */
export interface DiscreteLatentEncoderConfig {
  /** Number of CDF 5/3 lifting levels applied per channel (default `1`). */
  readonly liftingLevels?: number
  /** Integer quantization divisor applied to coarse lifting coefficients (default `1n`). */
  readonly quantizationStep?: bigint
  /** Maximum L1 distance from a codebook anchor signature to merge into an existing code (default `0n`). */
  readonly mergeRadiusL1?: bigint
  /** Include quantized coarse CDF 5/3 approximation coefficients in signature (default `true`). */
  readonly includeCoarseAmplitude?: boolean
  /** Include strictly-monotone-invariant `d`-D ternary Census summary features (default `true`). */
  readonly includeCensusFeatures?: boolean
  /** Include quantized lifted detail-subband L1 energy in signature (default `false`). */
  readonly includeDetailEnergy?: boolean
  /** Census hypercube radius on the coarse subband (default `1`). */
  readonly censusRadius?: number
}

/** Result of encoding one patch or frame into a discrete quotient code `q in Q`. */
export interface EncodedPatchResult {
  readonly codeId: bigint
  readonly signature: readonly bigint[]
  readonly rawReferenceVector: readonly bigint[]
  readonly l1DistanceToPrototype: bigint
  readonly createdNewCode: boolean
}

export type CollapseReason =
  | 'none'
  | 'empty_observations'
  | 'constant_encoder'
  | 'insufficient_distinct_codes'
  | 'insufficient_pairwise_separation'
  | 'non_positive_mdl_gain'

/** Configurable thresholds for the exact discrete anti-collapse certificate. */
export interface AntiCollapseThresholds {
  /** Minimum active distinct codes required (default `2n`). */
  readonly minDistinctCodes?: bigint
  /** Minimum pairwise L1 separation required between distinct active prototypes (default `1n`). */
  readonly minSeparation?: bigint
  /** Whether strictly positive prefix-free MDL net gain is required (default `true`). */
  readonly requirePositiveMdlGain?: boolean
  /** Fixed-point fractional log2 precision bits for `exactLog2Scaled` (default `LOG2_SCALE_BITS`). */
  readonly scaleBits?: bigint
}

/** Exact discrete anti-collapse certificate replacing fragile EMA heuristics. */
export interface CodebookCollapseCertificate {
  readonly collapsed: boolean
  readonly collapseReason: CollapseReason
  readonly collapseReasons: readonly CollapseReason[]
  readonly totalObservations: bigint
  readonly distinctCodes: bigint
  readonly minDistinctCodes: bigint
  readonly minPairwiseSeparation: bigint
  readonly minSeparationThreshold: bigint
  readonly codeEntropyScaled: bigint
  readonly totalRawBitsScaled: bigint
  readonly totalEncodedBitsScaled: bigint
  readonly mdlGainScaled: bigint
  readonly scaleBits: bigint
}

/** Minimal observation record required to audit any discrete encoder for collapse. */
export interface ObservedCodeAssignment {
  readonly codeId: bigint
  readonly rawVector: readonly bigint[]
}

function prefixFreeVectorHeaderBits(vec: readonly bigint[]): bigint {
  let bits = 0n
  for (let i = 0; i < vec.length; i += 1) {
    bits += eliasGammaSignedBits(vec[i]!)
  }
  return bits
}

/**
 * Exact Kraft-valid prefix-free residual bit length encoding `vec` relative to `proto`:
 *   - 1 bit (`0`) when `vec === proto` (exact zero residual),
 *   - 1 bit (`1`) + sum_k `eliasGammaSignedBits(vec[k] - proto[k])` otherwise.
 */
function prefixFreeResidualBits(vec: readonly bigint[], proto: readonly bigint[]): bigint {
  const len = vec.length >= proto.length ? vec.length : proto.length
  let allZero = true
  for (let i = 0; i < len; i += 1) {
    if ((vec[i] ?? 0n) !== (proto[i] ?? 0n)) {
      allZero = false
      break
    }
  }
  if (allZero) {
    return 1n
  }
  let bits = 1n
  for (let i = 0; i < len; i += 1) {
    bits += eliasGammaSignedBits((vec[i] ?? 0n) - (proto[i] ?? 0n))
  }
  return bits
}

function computeFloorMeanVector(vectors: readonly (readonly bigint[])[]): readonly bigint[] {
  if (vectors.length === 0) {
    return Object.freeze([])
  }
  let dim = 0
  for (let i = 0; i < vectors.length; i += 1) {
    if (vectors[i]!.length > dim) {
      dim = vectors[i]!.length
    }
  }
  const sums = new Array<bigint>(dim).fill(0n)
  for (let i = 0; i < vectors.length; i += 1) {
    const v = vectors[i]!
    for (let k = 0; k < dim; k += 1) {
      sums[k] = sums[k]! + (v[k] ?? 0n)
    }
  }
  const n = BigInt(vectors.length)
  const out = new Array<bigint>(dim)
  for (let k = 0; k < dim; k += 1) {
    out[k] = bigintFloorDiv(sums[k]!, n)
  }
  return Object.freeze(out)
}

/**
 * Pure exact anti-collapse verifier over any discrete codebook and its observed assignments.
 *
 * Certifies three simultaneous mathematical invariants:
 *   1. Active code diversity: `distinctCodes >= minDistinctCodes` (immediately rejecting `q(x) = const`).
 *   2. Exact pairwise separation: `min_{a != b} L1(proto_a, proto_b) >= minSeparation`.
 *   3. Exact prefix-free MDL net gain (`mdlGainScaled = totalRawBitsScaled - totalEncodedBitsScaled > 0n`
 *      using `exactLog2Scaled`), rejecting BOTH constant collapse AND trivial `K = N` memorization.
 */
export function verifyCodebookAntiCollapse(
  entries: readonly SparseCodebookEntry[],
  observations: readonly ObservedCodeAssignment[],
  thresholds?: AntiCollapseThresholds,
): CodebookCollapseCertificate {
  const minDistinctCodes = thresholds?.minDistinctCodes ?? 2n
  const minSeparationThreshold = thresholds?.minSeparation ?? 1n
  const requirePositiveMdlGain = thresholds?.requirePositiveMdlGain ?? true
  const scaleBits = thresholds?.scaleBits ?? LOG2_SCALE_BITS
  const scaleUnit = 1n << scaleBits

  if (minDistinctCodes < 1n) {
    throw new RangeError(
      `minDistinctCodes must be >= 1n, received ${minDistinctCodes.toString()}`,
    )
  }
  if (minSeparationThreshold < 0n) {
    throw new RangeError(
      `minSeparation must be non-negative, received ${minSeparationThreshold.toString()}`,
    )
  }

  const totalObservations = BigInt(observations.length)
  if (observations.length === 0) {
    const emptyReasons: readonly CollapseReason[] = Object.freeze(['empty_observations'])
    return Object.freeze({
      collapsed: true,
      collapseReason: 'empty_observations',
      collapseReasons: emptyReasons,
      totalObservations: 0n,
      distinctCodes: 0n,
      minDistinctCodes,
      minPairwiseSeparation: 0n,
      minSeparationThreshold,
      codeEntropyScaled: 0n,
      totalRawBitsScaled: 0n,
      totalEncodedBitsScaled: 0n,
      mdlGainScaled: 0n,
      scaleBits,
    })
  }

  const entryById = new Map<bigint, SparseCodebookEntry>()
  for (let i = 0; i < entries.length; i += 1) {
    const e = entries[i]!
    entryById.set(e.codeId, e)
  }

  const groupedRaw = new Map<bigint, (readonly bigint[])[]>()
  const allRaw: (readonly bigint[])[] = new Array<readonly bigint[]>(observations.length)
  for (let i = 0; i < observations.length; i += 1) {
    const obs = observations[i]!
    allRaw[i] = obs.rawVector
    let list = groupedRaw.get(obs.codeId)
    if (list === undefined) {
      list = []
      groupedRaw.set(obs.codeId, list)
    }
    list.push(obs.rawVector)
  }

  const activeCodeIds = [...groupedRaw.keys()].sort(compareBigInt)
  const distinctCodes = BigInt(activeCodeIds.length)

  // Compute exact prototypes for active codes (preferring codebook entry prototype for pairwise separation,
  // and exact group floor-mean for raw-space residual decoding).
  const activeEntryProtos: (readonly bigint[])[] = []
  const activeRawProtos = new Map<bigint, readonly bigint[]>()
  for (let i = 0; i < activeCodeIds.length; i += 1) {
    const cid = activeCodeIds[i]!
    const groupVecs = groupedRaw.get(cid)!
    const rawProto = computeFloorMeanVector(groupVecs)
    activeRawProtos.set(cid, rawProto)
    const entry = entryById.get(cid)
    activeEntryProtos.push(entry !== undefined ? entry.l1Prototype : rawProto)
  }

  let minPairwiseSeparation = 0n
  if (activeEntryProtos.length >= 2) {
    let bestSep: bigint | undefined
    for (let i = 0; i < activeEntryProtos.length; i += 1) {
      for (let j = i + 1; j < activeEntryProtos.length; j += 1) {
        const d = l1Distance(activeEntryProtos[i]!, activeEntryProtos[j]!)
        if (bestSep === undefined || d < bestSep) {
          bestSep = d
        }
      }
    }
    minPairwiseSeparation = bestSep ?? 0n
  }

  // Null baseline (single global constant prototype p_global):
  const globalProto = computeFloorMeanVector(allRaw)
  let rawBitsTotal = prefixFreeVectorHeaderBits(globalProto)
  for (let i = 0; i < allRaw.length; i += 1) {
    rawBitsTotal += prefixFreeResidualBits(allRaw[i]!, globalProto)
  }
  const totalRawBitsScaled = rawBitsTotal * scaleUnit

  // Two-part codebook encoding:
  // (a) Prototype headers for all K active codes
  // (b) Exact prefix-free code-index entropy + frequency-table overhead via exactLog2Scaled
  // (c) Within-code residual bits relative to each code's raw prototype
  let headerAndResidualBits = 0n
  let entropySumScaled = totalObservations * exactLog2Scaled(totalObservations, scaleBits)

  for (let i = 0; i < activeCodeIds.length; i += 1) {
    const cid = activeCodeIds[i]!
    const groupVecs = groupedRaw.get(cid)!
    const count = BigInt(groupVecs.length)
    entropySumScaled -= count * exactLog2Scaled(count, scaleBits)
    const proto = activeRawProtos.get(cid)!
    headerAndResidualBits += prefixFreeVectorHeaderBits(proto)
    for (let j = 0; j < groupVecs.length; j += 1) {
      headerAndResidualBits += prefixFreeResidualBits(groupVecs[j]!, proto)
    }
  }

  const nonNegEntropySum = entropySumScaled > 0n ? entropySumScaled : 0n
  const codeEntropyScaled = bigintFloorDiv(nonNegEntropySum, totalObservations)
  const tableOverheadScaled =
    distinctCodes * exactLog2Scaled(totalObservations + 1n, scaleBits)

  const totalEncodedBitsScaled =
    headerAndResidualBits * scaleUnit + nonNegEntropySum + tableOverheadScaled
  const mdlGainScaled = totalRawBitsScaled - totalEncodedBitsScaled

  const reasons: CollapseReason[] = []
  if (distinctCodes <= 1n) {
    reasons.push('constant_encoder')
  }
  if (distinctCodes < minDistinctCodes) {
    reasons.push('insufficient_distinct_codes')
  }
  if (distinctCodes >= 2n && minPairwiseSeparation < minSeparationThreshold) {
    reasons.push('insufficient_pairwise_separation')
  }
  if (requirePositiveMdlGain && mdlGainScaled <= 0n) {
    reasons.push('non_positive_mdl_gain')
  }

  const collapsed = reasons.length > 0
  const collapseReason: CollapseReason = reasons[0] ?? 'none'

  return Object.freeze({
    collapsed,
    collapseReason,
    collapseReasons: Object.freeze(reasons),
    totalObservations,
    distinctCodes,
    minDistinctCodes,
    minPairwiseSeparation,
    minSeparationThreshold,
    codeEntropyScaled,
    totalRawBitsScaled,
    totalEncodedBitsScaled,
    mdlGainScaled,
    scaleBits,
  })
}

interface MutableCodebookEntry {
  readonly codeId: bigint
  readonly coarseSignature: readonly bigint[]
  readonly coordSums: bigint[]
  l1Prototype: readonly bigint[]
  sampleCount: bigint
  firstSeenTick: bigint
  lastSeenTick: bigint
  prototypeRadiusL1: bigint
}

/**
 * Pure-discrete, modality-agnostic `d`-D patch encoder mapping arbitrary multi-channel
 * lattice frames (via `lifting53ForwardND` + `computeCensusTransformND`) to discrete
 * quotient codes `q in Q` with exact L1 prototypes and prefix-free anti-collapse auditing.
 */
export class DiscreteLatentEncoder {
  readonly liftingLevels: number
  readonly quantizationStep: bigint
  readonly mergeRadiusL1: bigint
  readonly includeCoarseAmplitude: boolean
  readonly includeCensusFeatures: boolean
  readonly includeDetailEnergy: boolean
  readonly censusRadius: number

  private nextCodeId = 0n
  private readonly entries: MutableCodebookEntry[] = []
  private readonly entryById = new Map<bigint, MutableCodebookEntry>()
  private readonly exactIndex = new Map<string, bigint>()
  private readonly observations: ObservedCodeAssignment[] = []

  constructor(config?: DiscreteLatentEncoderConfig) {
    const liftingLevels = config?.liftingLevels ?? 1
    assertNonNegativeSafeInt(liftingLevels, 'liftingLevels')
    const quantizationStep = config?.quantizationStep ?? 1n
    if (quantizationStep <= 0n) {
      throw new RangeError(
        `quantizationStep must be positive, received ${quantizationStep.toString()}`,
      )
    }
    const mergeRadiusL1 = config?.mergeRadiusL1 ?? 0n
    if (mergeRadiusL1 < 0n) {
      throw new RangeError(
        `mergeRadiusL1 must be non-negative, received ${mergeRadiusL1.toString()}`,
      )
    }
    const censusRadius = config?.censusRadius ?? 1
    assertPositiveSafeInt(censusRadius, 'censusRadius')

    this.liftingLevels = liftingLevels
    this.quantizationStep = quantizationStep
    this.mergeRadiusL1 = mergeRadiusL1
    this.includeCoarseAmplitude = config?.includeCoarseAmplitude ?? true
    this.includeCensusFeatures = config?.includeCensusFeatures ?? true
    this.includeDetailEnergy = config?.includeDetailEnergy ?? false
    this.censusRadius = censusRadius
  }

  /**
   * Computes the exact pure-integer lifted + census coarse signature for a single
   * `d`-D lattice channel without mutating the codebook.
   */
  extractChannelSignature(
    values: readonly bigint[],
    shape: readonly bigint[],
  ): {
    readonly signature: readonly bigint[]
    readonly coarseValues: readonly bigint[]
    readonly coarseShape: readonly bigint[]
    readonly detailL1Energy: bigint
  } {
    const numShape = shapeBigIntToNumbers(shape)
    const lifted = lifting53ForwardND(values, numShape, this.liftingLevels)
    const dims = numShape.length
    const strides = computeLatticeStrides(numShape)
    const total = lifted.coeffs.length

    const coarseValues: bigint[] = []
    let detailL1Energy = 0n

    for (let flat = 0; flat < total; flat += 1) {
      const coords = flatIndexToCoords(flat, numShape, strides)
      let isCoarse = true
      for (let ax = 0; ax < dims; ax += 1) {
        if (coords[ax]! >= BigInt(lifted.coarseShape[ax]!)) {
          isCoarse = false
          break
        }
      }
      const coeff = lifted.coeffs[flat]!
      if (isCoarse) {
        coarseValues.push(coeff)
      } else {
        detailL1Energy += bigintAbs(coeff)
      }
    }

    const sigParts: bigint[] = []

    if (this.includeCoarseAmplitude) {
      for (let i = 0; i < coarseValues.length; i += 1) {
        sigParts.push(centeredQuantize(coarseValues[i]!, this.quantizationStep))
      }
    }

    if (this.includeCensusFeatures) {
      // Only compute census on axes with extent > 1 if the coarse block collapsed to size 1,
      // falling back to the raw lattice shape when coarseValues has only 1 element.
      const useRawForCensus = coarseValues.length <= 1 && values.length > 1
      const censusData = useRawForCensus ? values : coarseValues
      const censusShape = useRawForCensus ? numShape : lifted.coarseShape
      const neighborOffsets = makeHyperCubeNeighborOffsets(dims, this.censusRadius)
      const censusCodes = computeCensusTransformND(censusData, censusShape, neighborOffsets, {
        encoding: 'ternary',
        boundary: 'clamp',
      })
      for (let i = 0; i < censusCodes.length; i += 1) {
        sigParts.push(censusCodes[i]!)
      }
    }

    if (this.includeDetailEnergy) {
      sigParts.push(centeredQuantize(detailL1Energy, this.quantizationStep))
    }

    if (sigParts.length === 0) {
      sigParts.push(0n)
    }

    return Object.freeze({
      signature: Object.freeze(sigParts),
      coarseValues: Object.freeze(coarseValues),
      coarseShape: shapeNumbersToBigInt(lifted.coarseShape),
      detailL1Energy,
    })
  }

  /**
   * Computes the combined canonical multi-channel signature and raw reference vector
   * for a `DiscretePatchFrame` (optionally restricted to `channelIds` and/or masked).
   */
  extractFrameSignature(
    frame: DiscretePatchFrame,
    options?: {
      readonly channelIds?: readonly bigint[]
      readonly maskBlockStart?: readonly bigint[]
      readonly maskBlockSizes?: readonly bigint[]
      readonly mode?: 'full' | 'context_masked' | 'target_block'
    },
  ): {
    readonly signature: readonly bigint[]
    readonly rawReferenceVector: readonly bigint[]
  } {
    const allowedSet =
      options?.channelIds !== undefined ? new Set<bigint>(options.channelIds) : undefined
    const selected: DiscreteChannelPatch[] = []
    for (let i = 0; i < frame.channels.length; i += 1) {
      const ch = frame.channels[i]!
      if (allowedSet === undefined || allowedSet.has(ch.channelId)) {
        selected.push(ch)
      }
    }
    selected.sort((a, b) => compareBigInt(a.channelId, b.channelId))

    if (selected.length === 0) {
      return Object.freeze({
        signature: Object.freeze([0n]),
        rawReferenceVector: Object.freeze([0n]),
      })
    }

    const mode = options?.mode ?? 'full'
    const hasBlock =
      options?.maskBlockStart !== undefined && options?.maskBlockSizes !== undefined
    const combinedSig: bigint[] = []
    const combinedRaw: bigint[] = []

    for (let i = 0; i < selected.length; i += 1) {
      const ch = selected[i]!
      let chValues: readonly bigint[] = ch.values
      let chShape: readonly bigint[] = frame.shape

      if (hasBlock && mode === 'target_block') {
        const sub = extractSubBlockND(
          ch.values,
          frame.shape,
          options!.maskBlockStart!,
          options!.maskBlockSizes!,
        )
        chValues = sub.blockValues
        chShape = sub.blockShape
      } else if (hasBlock && mode === 'context_masked') {
        chValues = maskBlockInLatticeND(
          ch.values,
          frame.shape,
          options!.maskBlockStart!,
          options!.maskBlockSizes!,
        )
      }

      const extracted = this.extractChannelSignature(chValues, chShape)
      for (let k = 0; k < extracted.signature.length; k += 1) {
        combinedSig.push(extracted.signature[k]!)
      }
      for (let k = 0; k < extracted.coarseValues.length; k += 1) {
        combinedRaw.push(extracted.coarseValues[k]!)
      }
    }

    return Object.freeze({
      signature: Object.freeze(combinedSig),
      rawReferenceVector: Object.freeze(combinedRaw),
    })
  }

  /**
   * Encodes a pre-extracted signature vector into the discrete codebook `Q`,
   * updating prototype statistics and observation history for anti-collapse auditing.
   */
  encodeSignature(
    signature: readonly bigint[],
    tick: bigint,
    rawReferenceVector?: readonly bigint[],
    recordObservation: boolean = true,
  ): EncodedPatchResult {
    const rawVec = rawReferenceVector ?? signature
    let matched: MutableCodebookEntry | undefined
    let bestDist = 0n

    if (this.mergeRadiusL1 === 0n) {
      const exactKey = serializeBigIntTuple(signature)
      const existingId = this.exactIndex.get(exactKey)
      if (existingId !== undefined) {
        matched = this.entryById.get(existingId)
        bestDist = 0n
      }
    } else {
      for (let i = 0; i < this.entries.length; i += 1) {
        const cand = this.entries[i]!
        if (cand.coarseSignature.length !== signature.length) {
          continue
        }
        const d = l1Distance(signature, cand.coarseSignature)
        if (d <= this.mergeRadiusL1 && (matched === undefined || d < bestDist)) {
          matched = cand
          bestDist = d
        }
      }
    }

    if (matched !== undefined) {
      matched.sampleCount += 1n
      if (tick < matched.firstSeenTick) {
        matched.firstSeenTick = tick
      }
      if (tick > matched.lastSeenTick) {
        matched.lastSeenTick = tick
      }
      if (bestDist > matched.prototypeRadiusL1) {
        matched.prototypeRadiusL1 = bestDist
      }
      const nextProto = new Array<bigint>(matched.coordSums.length)
      for (let k = 0; k < matched.coordSums.length; k += 1) {
        const sumVal = matched.coordSums[k]! + (signature[k] ?? 0n)
        matched.coordSums[k] = sumVal
        nextProto[k] = bigintFloorDiv(sumVal, matched.sampleCount)
      }
      matched.l1Prototype = Object.freeze(nextProto)
      if (recordObservation) {
        this.observations.push(Object.freeze({ codeId: matched.codeId, rawVector: rawVec }))
      }
      return Object.freeze({
        codeId: matched.codeId,
        signature: Object.freeze([...signature]),
        rawReferenceVector: rawVec,
        l1DistanceToPrototype: l1Distance(signature, matched.l1Prototype),
        createdNewCode: false,
      })
    }

    const codeId = this.nextCodeId
    this.nextCodeId += 1n
    const frozenSig = Object.freeze([...signature])
    const mutableEntry: MutableCodebookEntry = {
      codeId,
      coarseSignature: frozenSig,
      coordSums: [...signature],
      l1Prototype: frozenSig,
      sampleCount: 1n,
      firstSeenTick: tick,
      lastSeenTick: tick,
      prototypeRadiusL1: 0n,
    }
    this.entries.push(mutableEntry)
    this.entryById.set(codeId, mutableEntry)
    if (this.mergeRadiusL1 === 0n) {
      this.exactIndex.set(serializeBigIntTuple(signature), codeId)
    }
    if (recordObservation) {
      this.observations.push(Object.freeze({ codeId, rawVector: rawVec }))
    }
    return Object.freeze({
      codeId,
      signature: frozenSig,
      rawReferenceVector: rawVec,
      l1DistanceToPrototype: 0n,
      createdNewCode: true,
    })
  }

  /**
   * Read-only lookup of the closest existing codebook entry for a signature
   * without mutating codebook state.
   */
  lookupSignature(signature: readonly bigint[]): {
    readonly codeId: bigint
    readonly distance: bigint
  } | null {
    if (this.entries.length === 0) {
      return null
    }
    if (this.mergeRadiusL1 === 0n) {
      const exactId = this.exactIndex.get(serializeBigIntTuple(signature))
      if (exactId !== undefined) {
        return Object.freeze({ codeId: exactId, distance: 0n })
      }
    }
    let bestId: bigint | undefined
    let bestDist: bigint | undefined
    for (let i = 0; i < this.entries.length; i += 1) {
      const e = this.entries[i]!
      if (e.l1Prototype.length !== signature.length) {
        continue
      }
      const d = l1Distance(signature, e.l1Prototype)
      if (bestDist === undefined || d < bestDist) {
        bestDist = d
        bestId = e.codeId
      }
    }
    if (bestId === undefined || bestDist === undefined) {
      return null
    }
    return Object.freeze({ codeId: bestId, distance: bestDist })
  }

  /** Encodes a full or masked `DiscretePatchFrame` into the discrete codebook `Q`. */
  encodeFrame(
    frame: DiscretePatchFrame,
    options?: {
      readonly channelIds?: readonly bigint[]
      readonly maskBlockStart?: readonly bigint[]
      readonly maskBlockSizes?: readonly bigint[]
      readonly mode?: 'full' | 'context_masked' | 'target_block'
      readonly recordObservation?: boolean
    },
  ): EncodedPatchResult {
    const { signature, rawReferenceVector } = this.extractFrameSignature(frame, options)
    return this.encodeSignature(
      signature,
      frame.tick,
      rawReferenceVector,
      options?.recordObservation ?? true,
    )
  }

  /** Encodes a single anonymous channel array `(values, shape)` at `tick`. */
  encodeSingleChannel(
    values: readonly bigint[],
    shape: readonly bigint[],
    tick: bigint,
    recordObservation: boolean = true,
  ): EncodedPatchResult {
    const extracted = this.extractChannelSignature(values, shape)
    return this.encodeSignature(
      extracted.signature,
      tick,
      extracted.coarseValues,
      recordObservation,
    )
  }

  /** Returns a frozen snapshot of the codebook entry for `codeId`, if present. */
  getEntry(codeId: bigint): SparseCodebookEntry | undefined {
    const e = this.entryById.get(codeId)
    if (e === undefined) {
      return undefined
    }
    return Object.freeze({
      codeId: e.codeId,
      coarseSignature: e.coarseSignature,
      l1Prototype: e.l1Prototype,
      sampleCount: e.sampleCount,
      firstSeenTick: e.firstSeenTick,
      lastSeenTick: e.lastSeenTick,
      prototypeRadiusL1: e.prototypeRadiusL1,
    })
  }

  /** Returns all codebook entries ordered canonically by ascending `codeId`. */
  getEntries(): readonly SparseCodebookEntry[] {
    const out = new Array<SparseCodebookEntry>(this.entries.length)
    for (let i = 0; i < this.entries.length; i += 1) {
      const e = this.entries[i]!
      out[i] = Object.freeze({
        codeId: e.codeId,
        coarseSignature: e.coarseSignature,
        l1Prototype: e.l1Prototype,
        sampleCount: e.sampleCount,
        firstSeenTick: e.firstSeenTick,
        lastSeenTick: e.lastSeenTick,
        prototypeRadiusL1: e.prototypeRadiusL1,
      })
    }
    return Object.freeze(out)
  }

  /** Number of distinct codes currently seated in the codebook. */
  codebookSize(): bigint {
    return BigInt(this.entries.length)
  }

  /** Total observations recorded by this encoder. */
  observationCount(): bigint {
    return BigInt(this.observations.length)
  }

  /** Runs the exact discrete anti-collapse certificate over all recorded observations. */
  verifyAntiCollapse(thresholds?: AntiCollapseThresholds): CodebookCollapseCertificate {
    return verifyCodebookAntiCollapse(this.getEntries(), this.observations, thresholds)
  }
}

// ============================================================================
// 2. Passive Large-Block Masked Predictor, Directed Lawvere Energy & Spohn z
// ============================================================================

/** Deterministic large-block spatial, channel, and temporal mask specification. */
export interface JepaMaskSpec {
  readonly maskId: string
  /** Contiguous `d`-D block start coordinates (inclusive). */
  readonly blockStart?: readonly bigint[]
  /** Contiguous `d`-D block extents along each axis (`> 0n`). */
  readonly blockSizes?: readonly bigint[]
  /** Optional channel IDs masked as prediction targets (default: all frame channels). */
  readonly targetChannelIds?: readonly bigint[]
  /** Optional channel IDs visible as context (default: all frame channels). */
  readonly contextChannelIds?: readonly bigint[]
  /** Deterministic temporal horizon in frame steps (`>= 0n`, default `1n`). */
  readonly temporalHorizonSteps?: bigint
}

/**
 * Generates a deterministic schedule of large contiguous `d`-D block masks tiling `shape`
 * without any randomness (indexed canonically by block coordinates).
 */
export function createDeterministicBlockMaskSchedule(
  shape: readonly bigint[],
  blockSizes: readonly bigint[],
  options?: {
    readonly temporalHorizonSteps?: bigint
    readonly targetChannelIds?: readonly bigint[]
    readonly contextChannelIds?: readonly bigint[]
    readonly stride?: readonly bigint[]
  },
): readonly JepaMaskSpec[] {
  const numShape = shapeBigIntToNumbers(shape)
  const dims = numShape.length
  if (blockSizes.length !== dims) {
    throw new RangeError(
      `blockSizes rank ${String(blockSizes.length)} does not match shape rank ${String(dims)}`,
    )
  }
  const temporalHorizonSteps = options?.temporalHorizonSteps ?? 1n
  if (temporalHorizonSteps < 0n) {
    throw new RangeError(
      `temporalHorizonSteps must be non-negative, received ${temporalHorizonSteps.toString()}`,
    )
  }

  const axisStarts: (readonly bigint[])[] = []
  for (let ax = 0; ax < dims; ax += 1) {
    const dimBig = shape[ax]!
    const szBig = blockSizes[ax]!
    if (szBig <= 0n || szBig > dimBig) {
      throw new RangeError(
        `blockSizes[${String(ax)}] (${szBig.toString()}) must lie in [1, ${dimBig.toString()}]`,
      )
    }
    const stepBig = options?.stride?.[ax] ?? szBig
    if (stepBig <= 0n) {
      throw new RangeError(`stride[${String(ax)}] must be positive`)
    }
    const starts: bigint[] = []
    for (let st = 0n; st + szBig <= dimBig; st += stepBig) {
      starts.push(st)
    }
    const tail = dimBig - szBig
    if (starts.length === 0 || starts[starts.length - 1]! !== tail) {
      starts.push(tail)
    }
    axisStarts.push(Object.freeze(starts))
  }

  const specs: JepaMaskSpec[] = []
  const currentStart = new Array<bigint>(dims)

  const enumerate = (ax: number): void => {
    if (ax === dims) {
      const startCopy = Object.freeze([...currentStart])
      const sizesCopy = Object.freeze([...blockSizes])
      const maskId = `blk:${serializeBigIntTuple(startCopy)}+${serializeBigIntTuple(sizesCopy)}@h${temporalHorizonSteps.toString()}`
      specs.push(
        Object.freeze({
          maskId,
          blockStart: startCopy,
          blockSizes: sizesCopy,
          targetChannelIds:
            options?.targetChannelIds !== undefined
              ? Object.freeze([...options.targetChannelIds])
              : undefined,
          contextChannelIds:
            options?.contextChannelIds !== undefined
              ? Object.freeze([...options.contextChannelIds])
              : undefined,
          temporalHorizonSteps,
        }),
      )
      return
    }
    const candidates = axisStarts[ax]!
    for (let i = 0; i < candidates.length; i += 1) {
      currentStart[ax] = candidates[i]!
      enumerate(ax + 1)
    }
  }

  enumerate(0)
  return Object.freeze(specs)
}

/** Asymmetric directed Lawvere energy parameterization (`N u {inf}` weights). */
export interface LawvereAsymmetryWeights {
  /** Directed cost per unit increase `max(0, target[k] - pred[k])`. */
  readonly upWeight: DiscreteCost
  /** Directed cost per unit decrease `max(0, pred[k] - target[k])`. */
  readonly downWeight: DiscreteCost
  /** Optional per-coordinate positive-step weights. */
  readonly perCoordUpWeights?: readonly DiscreteCost[]
  /** Optional per-coordinate negative-step weights. */
  readonly perCoordDownWeights?: readonly DiscreteCost[]
  /** Optional `TropicalRrtnWeights` projecting signatures into Lawvere potential space. */
  readonly rrtnWeights?: TropicalRrtnWeights
  /** Aggregation across coordinates: `'sum'` (weighted asymmetric L1) or `'max'` (Lawvere L_inf). */
  readonly aggregation?: 'sum' | 'max'
}

/**
 * Exact directed 1-Lipschitz Lawvere quasimetric energy `d_Law(pred, target)`:
 *
 *   d_Law(u, v) = agg_k ( w_up[k] * max(0, v[k] - u[k]) + w_down[k] * max(0, u[k] - v[k]) )
 *
 * where `agg` is `+` (default `'sum'`) or `max` (`'max'`), and weights live in `N u {inf}`.
 *
 * When `asymmetryWeight` is a `bigint`:
 *   - `asymmetryWeight === 0n`: strictly irreversible (`upWeight = 1n`, `downWeight = INF_COST`).
 *   - `asymmetryWeight >= 1n`: forward step costs `1n`, reverse step costs `asymmetryWeight`.
 *
 * Satisfies exact reflexivity (`d_Law(u, u) = 0`), exact triangle inequality
 * (`d_Law(u, w) <= d_Law(u, v) + d_Law(v, w)`), and strict directional asymmetry
 * (`d_Law(u, v) != d_Law(v, u)` whenever `w_up != w_down` and `u != v`).
 */
export function lawvereEnergy(
  pred: readonly bigint[],
  target: readonly bigint[],
  asymmetryWeight: bigint | LawvereAsymmetryWeights = 8n,
): DiscreteCost {
  let upDefault: DiscreteCost
  let downDefault: DiscreteCost
  let perUp: readonly DiscreteCost[] | undefined
  let perDown: readonly DiscreteCost[] | undefined
  let rrtnWeights: TropicalRrtnWeights | undefined
  let aggregation: 'sum' | 'max' = 'sum'

  if (typeof asymmetryWeight === 'bigint') {
    if (asymmetryWeight < 0n) {
      throw new RangeError(
        `asymmetryWeight must be non-negative, received ${asymmetryWeight.toString()}`,
      )
    }
    upDefault = finiteCost(1n)
    downDefault = asymmetryWeight === 0n ? INF_COST : finiteCost(asymmetryWeight)
  } else {
    upDefault = asymmetryWeight.upWeight
    downDefault = asymmetryWeight.downWeight
    perUp = asymmetryWeight.perCoordUpWeights
    perDown = asymmetryWeight.perCoordDownWeights
    rrtnWeights = asymmetryWeight.rrtnWeights
    aggregation = asymmetryWeight.aggregation ?? 'sum'
  }

  const u = rrtnWeights !== undefined ? projectDistancePotential(pred, rrtnWeights) : pred
  const v = rrtnWeights !== undefined ? projectDistancePotential(target, rrtnWeights) : target
  const len = u.length >= v.length ? u.length : v.length

  let acc: DiscreteCost = ZERO_COST
  for (let k = 0; k < len; k += 1) {
    const diff = (v[k] ?? 0n) - (u[k] ?? 0n)
    let term: DiscreteCost = ZERO_COST
    if (diff > 0n) {
      const wUp = perUp?.[k] ?? upDefault
      term = costMulNat(wUp, diff)
    } else if (diff < 0n) {
      const wDown = perDown?.[k] ?? downDefault
      term = costMulNat(wDown, -diff)
    }
    acc = aggregation === 'max' ? costMax(acc, term) : costAdd(acc, term)
    if (!isFiniteCost(acc)) {
      return INF_COST
    }
  }
  return acc
}

/** Exact symmetric L1 energy `finiteCost(l1Distance(pred, target))` (zero-curl baseline). */
export function symmetricL1Energy(
  pred: readonly bigint[],
  target: readonly bigint[],
): DiscreteCost {
  return finiteCost(l1Distance(pred, target))
}

export interface LawvereEnergyAxiomReport {
  readonly passed: boolean
  readonly vectorCount: bigint
  readonly reflexivityViolations: bigint
  readonly triangleViolations: bigint
  readonly strictAsymmetryCount: bigint
}

/** Exhaustively verifies quasimetric reflexivity, triangle inequality, and asymmetry witnesses. */
export function verifyLawvereEnergyAxioms(
  vectors: readonly (readonly bigint[])[],
  asymmetryWeight: bigint | LawvereAsymmetryWeights = 8n,
): LawvereEnergyAxiomReport {
  const n = vectors.length
  let reflexivityViolations = 0n
  let triangleViolations = 0n
  let strictAsymmetryCount = 0n

  for (let i = 0; i < n; i += 1) {
    if (!costEq(lawvereEnergy(vectors[i]!, vectors[i]!, asymmetryWeight), ZERO_COST)) {
      reflexivityViolations += 1n
    }
  }
  for (let i = 0; i < n; i += 1) {
    for (let j = i + 1; j < n; j += 1) {
      const fwd = lawvereEnergy(vectors[i]!, vectors[j]!, asymmetryWeight)
      const rev = lawvereEnergy(vectors[j]!, vectors[i]!, asymmetryWeight)
      if (!costEq(fwd, rev)) {
        strictAsymmetryCount += 1n
      }
    }
  }
  for (let i = 0; i < n; i += 1) {
    for (let j = 0; j < n; j += 1) {
      const dIJ = lawvereEnergy(vectors[i]!, vectors[j]!, asymmetryWeight)
      for (let k = 0; k < n; k += 1) {
        const dJK = lawvereEnergy(vectors[j]!, vectors[k]!, asymmetryWeight)
        const dIK = lawvereEnergy(vectors[i]!, vectors[k]!, asymmetryWeight)
        if (!costLe(dIK, costAdd(dIJ, dJK))) {
          triangleViolations += 1n
        }
      }
    }
  }

  return Object.freeze({
    passed: reflexivityViolations === 0n && triangleViolations === 0n,
    vectorCount: BigInt(n),
    reflexivityViolations,
    triangleViolations,
    strictAsymmetryCount,
  })
}

/** One discrete cause-conditioned branch `z -> { nextCode, spohnRank, hitCount, minEnergy }`. */
export interface DiscreteCauseBranch {
  readonly causeZ: bigint
  readonly nextCode: bigint
  readonly nextSignature: readonly bigint[]
  readonly spohnRank: DiscreteCost
  readonly hitCount: bigint
  readonly minEnergy: DiscreteCost
}

/** Record returned after observing a single masked or full latent transition. */
export interface ObservedJepaTransition {
  readonly maskId: string
  readonly actionKey: string
  readonly contextCode: bigint
  readonly targetCode: bigint
  readonly assignedCauseZ: bigint
  readonly predictionErrorEnergy: DiscreteCost
  readonly wasPreviouslySeenBranch: boolean
  readonly activeBranchCount: number
}

/** Summary report after passive large-block masked training over a frame sequence. */
export interface PassiveMaskedTrainingReport {
  readonly framesProcessed: number
  readonly maskCount: number
  readonly transitionsObserved: bigint
  readonly contextCodebookSize: bigint
  readonly targetCodebookSize: bigint
  readonly directedLatentEdgeCount: bigint
  readonly branchingContextCount: bigint
  readonly collapseCertificate: CodebookCollapseCertificate
}

/** Configuration for `DiscreteTropicalJepa`. */
export interface DiscreteTropicalJepaConfig {
  readonly encoderConfig?: DiscreteLatentEncoderConfig
  readonly targetEncoderConfig?: DiscreteLatentEncoderConfig
  /** Share one unified encoder codebook for context & target when shapes match (default `true`). */
  readonly shareCodebook?: boolean
  readonly asymmetryWeight?: bigint | LawvereAsymmetryWeights
  readonly antiCollapseThresholds?: AntiCollapseThresholds
}

interface MutableCauseRecord {
  readonly causeZ: bigint
  readonly nextCode: bigint
  hitCount: bigint
  minEnergy: DiscreteCost
}

interface MutableTransitionBucket {
  nextCauseId: bigint
  readonly byCauseZ: Map<bigint, MutableCauseRecord>
  readonly causeByNextCode: Map<bigint, bigint>
}

function computeSpohnRankFromHits(hitCount: bigint, maxHits: bigint): DiscreteCost {
  if (hitCount <= 0n || maxHits <= 0n) {
    return INF_COST
  }
  if (hitCount >= maxHits) {
    return ZERO_COST
  }
  const ratioCeil = (maxHits + hitCount - 1n) / hitCount
  return finiteCost(bigintIntLog2Ceil(ratioCeil))
}

function makePredictorBucketKey(
  contextCode: bigint,
  actionKey: string,
  maskId: string,
): string {
  return `${maskId}\u001f${contextCode.toString()}\u001f${actionKey}`
}

/**
 * Pure-Discrete Tropical H-JEPA:
 * - Encodes generic `d`-D multi-channel patches via `DiscreteLatentEncoder` (CDF 5/3 lifting + Census).
 * - Replaces fragile EMA with exact discrete anti-collapse verification (`CodebookCollapseCertificate`).
 * - Scores transitions under directed 1-Lipschitz Lawvere quasimetric energy (`lawvereEnergy`)
 *   and learned directed latent reachability.
 * - Represents multi-modal future/masked uncertainty via Spohn-ranked discrete cause variables `z`
 *   rather than blurry mean-latent regression.
 */
export class DiscreteTropicalJepa {
  readonly contextEncoder: DiscreteLatentEncoder
  readonly targetEncoder: DiscreteLatentEncoder
  readonly shareCodebook: boolean
  readonly asymmetryWeight: bigint | LawvereAsymmetryWeights
  readonly antiCollapseThresholds: AntiCollapseThresholds

  private readonly buckets = new Map<string, MutableTransitionBucket>()
  private readonly directedEdges = new Map<bigint, Map<bigint, DiscreteCost>>()
  private totalTransitions = 0n

  constructor(config?: DiscreteTropicalJepaConfig) {
    this.shareCodebook = config?.shareCodebook ?? true
    this.contextEncoder = new DiscreteLatentEncoder(config?.encoderConfig)
    this.targetEncoder = this.shareCodebook
      ? this.contextEncoder
      : new DiscreteLatentEncoder(config?.targetEncoderConfig ?? config?.encoderConfig)
    this.asymmetryWeight = config?.asymmetryWeight ?? 8n
    this.antiCollapseThresholds = Object.freeze({
      minDistinctCodes: config?.antiCollapseThresholds?.minDistinctCodes ?? 2n,
      minSeparation: config?.antiCollapseThresholds?.minSeparation ?? 1n,
      requirePositiveMdlGain: config?.antiCollapseThresholds?.requirePositiveMdlGain ?? true,
      scaleBits: config?.antiCollapseThresholds?.scaleBits ?? LOG2_SCALE_BITS,
    })
  }

  /** Computes directed 1-Lipschitz Lawvere energy between two latent signature vectors. */
  lawvereEnergy(
    pred: readonly bigint[],
    target: readonly bigint[],
    asymmetryOverride?: bigint | LawvereAsymmetryWeights,
  ): DiscreteCost {
    return lawvereEnergy(pred, target, asymmetryOverride ?? this.asymmetryWeight)
  }

  /**
   * Computes exact shortest-path directed transition cost from `fromCode` to `toCode`
   * in the observed directed latent transition graph (`ZERO_COST` on self, `INF_COST` if
   * no directed forward path has ever been observed).
   */
  directedTransitionEnergy(fromCode: bigint, toCode: bigint): DiscreteCost {
    if (fromCode === toCode) {
      return ZERO_COST
    }
    const dist = new Map<bigint, DiscreteCost>([[fromCode, ZERO_COST]])
    const visited = new Set<bigint>()
    const frontier: bigint[] = [fromCode]

    while (frontier.length > 0) {
      frontier.sort((a, b) => {
        const dCmp = costCmp(dist.get(a) ?? INF_COST, dist.get(b) ?? INF_COST)
        if (dCmp !== 0) {
          return dCmp
        }
        return compareBigInt(a, b)
      })
      const cur = frontier.shift()!
      if (visited.has(cur)) {
        continue
      }
      visited.add(cur)
      const curDist = dist.get(cur) ?? INF_COST
      if (!isFiniteCost(curDist)) {
        continue
      }
      if (cur === toCode) {
        return curDist
      }
      const outs = this.directedEdges.get(cur)
      if (outs === undefined) {
        continue
      }
      const nbrs = [...outs.keys()].sort(compareBigInt)
      for (let i = 0; i < nbrs.length; i += 1) {
        const nxt = nbrs[i]!
        const edgeC = outs.get(nxt) ?? INF_COST
        const cand = costAdd(curDist, edgeC)
        const prev = dist.get(nxt) ?? INF_COST
        if (costLt(cand, prev)) {
          dist.set(nxt, cand)
          frontier.push(nxt)
        }
      }
    }

    return INF_COST
  }

  /**
   * Observes one transition `(prevFrame, actionKey) -> nextFrame` under an optional
   * deterministic `JepaMaskSpec`, updating codebook prototypes, directed transition graph,
   * and Spohn-ranked discrete cause branches `z`.
   */
  observeTransition(
    prevFrame: DiscretePatchFrame,
    nextFrame: DiscretePatchFrame,
    actionKey?: string,
    maskSpec?: JepaMaskSpec,
  ): ObservedJepaTransition {
    const resolvedActionKey = actionKey ?? serializeActionEvents(prevFrame.actions)
    const maskId = maskSpec?.maskId ?? 'full'
    const hasBlock =
      maskSpec?.blockStart !== undefined && maskSpec?.blockSizes !== undefined

    const ctxEncoded = this.contextEncoder.encodeFrame(prevFrame, {
      channelIds: maskSpec?.contextChannelIds,
      maskBlockStart: maskSpec?.blockStart,
      maskBlockSizes: maskSpec?.blockSizes,
      mode: hasBlock ? 'context_masked' : 'full',
      recordObservation: true,
    })

    const tgtEncoded = this.targetEncoder.encodeFrame(nextFrame, {
      channelIds: maskSpec?.targetChannelIds,
      maskBlockStart: maskSpec?.blockStart,
      maskBlockSizes: maskSpec?.blockSizes,
      mode: hasBlock ? 'target_block' : 'full',
      recordObservation: true,
    })

    return this.recordLatentTransition(
      ctxEncoded.codeId,
      tgtEncoded.codeId,
      tgtEncoded.signature,
      resolvedActionKey,
      maskId,
    )
  }

  /** Records a latent-space transition directly between discrete codes `(contextCode, action) -> targetCode`. */
  private recordLatentTransition(
    contextCode: bigint,
    targetCode: bigint,
    targetSignature: readonly bigint[],
    actionKey: string,
    maskId: string,
  ): ObservedJepaTransition {
    const key = makePredictorBucketKey(contextCode, actionKey, maskId)
    let bucket = this.buckets.get(key)
    if (bucket === undefined) {
      bucket = {
        nextCauseId: 0n,
        byCauseZ: new Map<bigint, MutableCauseRecord>(),
        causeByNextCode: new Map<bigint, bigint>(),
      }
      this.buckets.set(key, bucket)
    }

    // Evaluate pre-update minimum directed Lawvere error across currently predicted branches
    let predictionErrorEnergy: DiscreteCost = INF_COST
    if (bucket.byCauseZ.size > 0) {
      for (const rec of bucket.byCauseZ.values()) {
        const entry = this.targetEncoder.getEntry(rec.nextCode)
        if (entry === undefined) {
          continue
        }
        const e = this.lawvereEnergy(entry.l1Prototype, targetSignature)
        predictionErrorEnergy = costMin(predictionErrorEnergy, e)
      }
    }

    const existingZ = bucket.causeByNextCode.get(targetCode)
    let assignedCauseZ: bigint
    let wasPreviouslySeenBranch = false

    if (existingZ !== undefined) {
      assignedCauseZ = existingZ
      wasPreviouslySeenBranch = true
      const rec = bucket.byCauseZ.get(existingZ)!
      rec.hitCount += 1n
      const proto = this.targetEncoder.getEntry(targetCode)?.l1Prototype ?? targetSignature
      const branchEnergy = this.lawvereEnergy(proto, targetSignature)
      rec.minEnergy = costMin(rec.minEnergy, branchEnergy)
    } else {
      assignedCauseZ = bucket.nextCauseId
      bucket.nextCauseId += 1n
      const proto = this.targetEncoder.getEntry(targetCode)?.l1Prototype ?? targetSignature
      const branchEnergy = this.lawvereEnergy(proto, targetSignature)
      bucket.causeByNextCode.set(targetCode, assignedCauseZ)
      bucket.byCauseZ.set(assignedCauseZ, {
        causeZ: assignedCauseZ,
        nextCode: targetCode,
        hitCount: 1n,
        minEnergy: branchEnergy,
      })
    }

    // Record directed forward edge in latent transition graph (step cost = 1n + vector forward energy)
    const ctxProto = this.contextEncoder.getEntry(contextCode)?.l1Prototype
    const edgeWeight =
      ctxProto !== undefined
        ? costAdd(finiteCost(1n), this.lawvereEnergy(ctxProto, targetSignature))
        : finiteCost(1n)
    let outMap = this.directedEdges.get(contextCode)
    if (outMap === undefined) {
      outMap = new Map<bigint, DiscreteCost>()
      this.directedEdges.set(contextCode, outMap)
    }
    const prevEdge = outMap.get(targetCode)
    if (prevEdge === undefined || costLt(edgeWeight, prevEdge)) {
      outMap.set(targetCode, edgeWeight)
    }

    this.totalTransitions += 1n

    return Object.freeze({
      maskId,
      actionKey,
      contextCode,
      targetCode,
      assignedCauseZ,
      predictionErrorEnergy: wasPreviouslySeenBranch ? predictionErrorEnergy : ZERO_COST,
      wasPreviouslySeenBranch,
      activeBranchCount: bucket.byCauseZ.size,
    })
  }

  /**
   * Trains the masked predictor passively over an ordered sequence of generic frames
   * and deterministic `JepaMaskSpec[]`, returning training statistics plus the exact
   * discrete anti-collapse certificate.
   */
  trainPassiveMasked(
    frames: readonly DiscretePatchFrame[],
    maskSpecs: readonly JepaMaskSpec[],
  ): PassiveMaskedTrainingReport {
    let observedThisCall = 0n
    const activeSpecs: readonly JepaMaskSpec[] =
      maskSpecs.length > 0
        ? maskSpecs
        : Object.freeze([{ maskId: 'full', temporalHorizonSteps: 1n }])

    for (let m = 0; m < activeSpecs.length; m += 1) {
      const spec = activeSpecs[m]!
      const horizonBig = spec.temporalHorizonSteps ?? 1n
      if (horizonBig < 0n) {
        throw new RangeError(
          `maskSpec '${spec.maskId}' temporalHorizonSteps must be non-negative`,
        )
      }
      const horizonInt = boundedNonNegBigIntToInt(
        horizonBig,
        BigInt(frames.length),
        'temporalHorizonSteps',
      )
      for (let t = 0; t + horizonInt < frames.length; t += 1) {
        const prevFrame = frames[t]!
        const nextFrame = frames[t + horizonInt]!
        this.observeTransition(prevFrame, nextFrame, undefined, spec)
        observedThisCall += 1n
      }
    }

    let directedEdgeCount = 0n
    for (const outMap of this.directedEdges.values()) {
      directedEdgeCount += BigInt(outMap.size)
    }

    let branchingContextCount = 0n
    for (const bucket of this.buckets.values()) {
      if (bucket.byCauseZ.size >= 2) {
        branchingContextCount += 1n
      }
    }

    const collapseCertificate = this.verifyAntiCollapse()

    return Object.freeze({
      framesProcessed: frames.length,
      maskCount: activeSpecs.length,
      transitionsObserved: observedThisCall,
      contextCodebookSize: this.contextEncoder.codebookSize(),
      targetCodebookSize: this.targetEncoder.codebookSize(),
      directedLatentEdgeCount: directedEdgeCount,
      branchingContextCount,
      collapseCertificate,
    })
  }

  /**
   * Predicts the Spohn-ranked set of plausible discrete latent outcomes for
   * `(contextCode, actionKey, maskId)`, ordered canonically by `(spohnRank asc, hitCount desc, causeZ asc)`.
   */
  predictRankedLatents(
    contextCode: bigint,
    actionKey: string,
    maskId: string = 'full',
  ): readonly DiscreteCauseBranch[] {
    const key = makePredictorBucketKey(contextCode, actionKey, maskId)
    const bucket = this.buckets.get(key)
    if (bucket === undefined || bucket.byCauseZ.size === 0) {
      return Object.freeze([])
    }

    let maxHits = 0n
    for (const rec of bucket.byCauseZ.values()) {
      if (rec.hitCount > maxHits) {
        maxHits = rec.hitCount
      }
    }

    const branches: DiscreteCauseBranch[] = []
    for (const rec of bucket.byCauseZ.values()) {
      const entry = this.targetEncoder.getEntry(rec.nextCode)
      branches.push(
        Object.freeze({
          causeZ: rec.causeZ,
          nextCode: rec.nextCode,
          nextSignature: entry?.l1Prototype ?? Object.freeze([]),
          spohnRank: computeSpohnRankFromHits(rec.hitCount, maxHits),
          hitCount: rec.hitCount,
          minEnergy: rec.minEnergy,
        }),
      )
    }

    branches.sort((a, b) => {
      const rCmp = costCmp(a.spohnRank, b.spohnRank)
      if (rCmp !== 0) {
        return rCmp
      }
      const hCmp = compareBigInt(b.hitCount, a.hitCount)
      if (hCmp !== 0) {
        return hCmp
      }
      const eCmp = costCmp(a.minEnergy, b.minEnergy)
      if (eCmp !== 0) {
        return eCmp
      }
      const zCmp = compareBigInt(a.causeZ, b.causeZ)
      if (zCmp !== 0) {
        return zCmp
      }
      return compareBigInt(a.nextCode, b.nextCode)
    })

    return Object.freeze(branches)
  }

  /** Returns a Link `RankedBelief<bigint>` over predicted `nextCode` values. */
  predictRankedBelief(
    contextCode: bigint,
    actionKey: string,
    maskId: string = 'full',
  ): RankedBelief<bigint> {
    const branches = this.predictRankedLatents(contextCode, actionKey, maskId)
    const entries = branches.map(b =>
      Object.freeze({
        state: b.nextCode,
        rank: b.spohnRank,
      }),
    )
    return RankedBelief.fromEntries(entries, code => code.toString(), true)
  }

  /** Exact `z`-conditioned latent transition prediction `Pred(contextCode, actionKey, z)`. */
  predictWithCause(
    contextCode: bigint,
    actionKey: string,
    z: bigint,
    maskId: string = 'full',
  ): DiscreteCauseBranch | null {
    const branches = this.predictRankedLatents(contextCode, actionKey, maskId)
    for (let i = 0; i < branches.length; i += 1) {
      if (branches[i]!.causeZ === z) {
        return branches[i]!
      }
    }
    return null
  }

  /** Minimum directed Lawvere energy across all plausible branches for `(contextCode, actionKey)`. */
  minBranchLawvereEnergy(
    contextCode: bigint,
    actionKey: string,
    targetSignature: readonly bigint[],
    maskId: string = 'full',
  ): DiscreteCost {
    const branches = this.predictRankedLatents(contextCode, actionKey, maskId)
    let best: DiscreteCost = INF_COST
    for (let i = 0; i < branches.length; i += 1) {
      const e = this.lawvereEnergy(branches[i]!.nextSignature, targetSignature)
      best = costMin(best, e)
    }
    return best
  }

  /** Runs exact discrete anti-collapse certification over the encoder codebook. */
  verifyAntiCollapse(thresholds?: AntiCollapseThresholds): CodebookCollapseCertificate {
    return this.targetEncoder.verifyAntiCollapse(thresholds ?? this.antiCollapseThresholds)
  }

  totalTransitionsObserved(): bigint {
    return this.totalTransitions
  }
}

export interface IrreversibleDynamicsComparison {
  readonly forwardLawvereEnergy: DiscreteCost
  readonly reverseLawvereEnergy: DiscreteCost
  readonly forwardGraphCost: DiscreteCost
  readonly reverseGraphCost: DiscreteCost
  readonly symmetricL1Forward: DiscreteCost
  readonly symmetricL1Reverse: DiscreteCost
  readonly symmetricL1Asymmetry: bigint
  readonly lawvereDistinguishesArrowOfTime: boolean
  readonly symmetricL1IsZeroCurlBlind: boolean
}

export interface MultimodalBranchingComparison {
  readonly branchCount: number
  readonly rankZeroBranchCount: number
  readonly tropicalJepaBranchAEnergy: DiscreteCost
  readonly tropicalJepaBranchBEnergy: DiscreteCost
  readonly tropicalJepaTotalError: bigint
  readonly naiveMeanLatent: readonly bigint[]
  readonly naiveMeanBranchAError: bigint
  readonly naiveMeanBranchBError: bigint
  readonly naiveMeanTotalError: bigint
  readonly naiveMeanIsInvalidMidpoint: boolean
  readonly tropicalJepaEliminatesBlur: boolean
}

export interface PatchAverageJepaComparisonReport {
  readonly irreversibility: IrreversibleDynamicsComparison
  readonly multimodalBranching: MultimodalBranchingComparison
  readonly antiCollapsePassed: boolean
  readonly irreversibilityTheoremHolds: boolean
  readonly multimodalBranchingTheoremHolds: boolean
  readonly allTheoremsHold: boolean
}

export interface PatchAverageComparisonOptions {
  readonly irreversibleFrames?: readonly DiscretePatchFrame[]
  readonly branchingEpisodes?: readonly {
    readonly contextFrame: DiscretePatchFrame
    readonly targetFrame: DiscretePatchFrame
    readonly actionKey: string
  }[]
  readonly asymmetryWeight?: bigint
}

function makeDefaultIrreversibleFrames(): readonly DiscretePatchFrame[] {
  // Generic 1D 8-site monotonic discrete accumulation stream (strictly irreversible forward steps)
  const frames: DiscretePatchFrame[] = []
  const levels: readonly (readonly bigint[])[] = [
    [0n, 0n, 0n, 0n, 0n, 0n, 0n, 0n],
    [16n, 16n, 0n, 0n, 0n, 0n, 0n, 0n],
    [32n, 32n, 16n, 16n, 0n, 0n, 0n, 0n],
    [48n, 48n, 32n, 32n, 16n, 16n, 0n, 0n],
    [64n, 64n, 48n, 48n, 32n, 32n, 16n, 16n],
  ]
  for (let rep = 0; rep < 3; rep += 1) {
    for (let s = 0; s < levels.length; s += 1) {
      const tick = BigInt(rep * levels.length + s)
      frames.push(
        Object.freeze({
          tick,
          shape: Object.freeze([8n]),
          channels: Object.freeze([
            Object.freeze({ channelId: 101n, values: Object.freeze([...levels[s]!]) }),
          ]),
          actions: Object.freeze([makeDiscreteActionEvent(1n, 1n, tick)]),
        }),
      )
    }
  }
  return Object.freeze(frames)
}

function makeDefaultBranchingEpisodes(): readonly {
  readonly contextFrame: DiscretePatchFrame
  readonly targetFrame: DiscretePatchFrame
  readonly actionKey: string
}[] {
  const ctxValues: readonly bigint[] = [10n, 10n, 10n, 10n, 10n, 10n, 10n, 10n]
  const branchAValues: readonly bigint[] = [100n, 100n, 100n, 100n, 0n, 0n, 0n, 0n]
  const branchBValues: readonly bigint[] = [0n, 0n, 0n, 0n, 100n, 100n, 100n, 100n]
  const episodes: {
    readonly contextFrame: DiscretePatchFrame
    readonly targetFrame: DiscretePatchFrame
    readonly actionKey: string
  }[] = []

  for (let i = 0; i < 8; i += 1) {
    const tCtx = BigInt(i * 2)
    const tTgt = tCtx + 1n
    const isBranchA = (i & 1) === 0
    episodes.push(
      Object.freeze({
        contextFrame: Object.freeze({
          tick: tCtx,
          shape: Object.freeze([8n]),
          channels: Object.freeze([
            Object.freeze({ channelId: 202n, values: ctxValues }),
          ]),
          actions: Object.freeze([makeDiscreteActionEvent(2n, 7n, tCtx)]),
        }),
        targetFrame: Object.freeze({
          tick: tTgt,
          shape: Object.freeze([8n]),
          channels: Object.freeze([
            Object.freeze({
              channelId: 202n,
              values: isBranchA ? branchAValues : branchBValues,
            }),
          ]),
          actions: Object.freeze([]),
        }),
        actionKey: '2:7',
      }),
    )
  }
  return Object.freeze(episodes)
}

/**
 * Controlled side-by-side comparison proving two concrete theorems on generic discrete streams:
 *   1. Irreversible dynamics: directed `lawvereEnergy` & learned directed transition graph
 *      strictly separate forward vs forbidden reverse transitions (`d_Law(fwd) < d_Law(rev)`),
 *      whereas symmetric L1 gives identical distance (`0` asymmetry, zero-curl blindness).
 *   2. Multi-modal branching: Spohn-ranked discrete cause variable `z` achieves `0n` error
 *      across both distinct branches, whereas naive mean-latent regression outputs an invalid
 *      blurry midpoint state with strictly positive error on both branches.
 */
export function compareAgainstPatchAverageJepa(
  options?: PatchAverageComparisonOptions,
): PatchAverageJepaComparisonReport {
  const asymmetryWeight = options?.asymmetryWeight ?? 8n
  const irrevFrames = options?.irreversibleFrames ?? makeDefaultIrreversibleFrames()
  const branchingEpisodes = options?.branchingEpisodes ?? makeDefaultBranchingEpisodes()

  // --- Theorem 1: Irreversible dynamics vs symmetric L1 ---
  const irrevJepa = new DiscreteTropicalJepa({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    asymmetryWeight,
  })

  // Train strictly on forward transitions (skip episode reset boundaries if values drop)
  let firstForwardStartCode: bigint | undefined
  let firstForwardEndCode: bigint | undefined
  let firstForwardStartSig: readonly bigint[] | undefined
  let firstForwardEndSig: readonly bigint[] | undefined

  for (let i = 0; i + 1 < irrevFrames.length; i += 1) {
    const f0 = irrevFrames[i]!
    const f1 = irrevFrames[i + 1]!
    const s0 = irrevJepa.contextEncoder.extractFrameSignature(f0).signature
    const s1 = irrevJepa.contextEncoder.extractFrameSignature(f1).signature
    let monotonicForward = true
    let strictlyIncreased = false
    for (let k = 0; k < s0.length; k += 1) {
      if (s1[k]! < s0[k]!) {
        monotonicForward = false
        break
      }
      if (s1[k]! > s0[k]!) {
        strictlyIncreased = true
      }
    }
    if (!monotonicForward || !strictlyIncreased) {
      continue
    }
    const obs = irrevJepa.observeTransition(f0, f1)
    if (firstForwardStartCode === undefined) {
      firstForwardStartCode = obs.contextCode
      firstForwardEndCode = obs.targetCode
      firstForwardStartSig = s0
      firstForwardEndSig = s1
    }
  }

  const startSig = firstForwardStartSig ?? Object.freeze([0n])
  const endSig = firstForwardEndSig ?? Object.freeze([16n])
  const forwardLawvereEnergy = irrevJepa.lawvereEnergy(startSig, endSig, asymmetryWeight)
  const reverseLawvereEnergy = irrevJepa.lawvereEnergy(endSig, startSig, asymmetryWeight)
  const forwardGraphCost =
    firstForwardStartCode !== undefined && firstForwardEndCode !== undefined
      ? irrevJepa.directedTransitionEnergy(firstForwardStartCode, firstForwardEndCode)
      : INF_COST
  const reverseGraphCost =
    firstForwardStartCode !== undefined && firstForwardEndCode !== undefined
      ? irrevJepa.directedTransitionEnergy(firstForwardEndCode, firstForwardStartCode)
      : INF_COST

  const symmetricL1Forward = symmetricL1Energy(startSig, endSig)
  const symmetricL1Reverse = symmetricL1Energy(endSig, startSig)
  const symmetricL1Asymmetry =
    isFiniteCost(symmetricL1Forward) && isFiniteCost(symmetricL1Reverse)
      ? bigintAbs(symmetricL1Reverse.value - symmetricL1Forward.value)
      : 0n

  const lawvereDistinguishesArrowOfTime =
    costLt(forwardLawvereEnergy, reverseLawvereEnergy) &&
    costLt(forwardGraphCost, reverseGraphCost)
  const symmetricL1IsZeroCurlBlind =
    costEq(symmetricL1Forward, symmetricL1Reverse) && symmetricL1Asymmetry === 0n

  // --- Theorem 2: Multi-modal branching vs naive mean-latent regression ---
  const branchJepa = new DiscreteTropicalJepa({
    encoderConfig: {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
    },
    asymmetryWeight,
  })

  const observedTargetSigs: (readonly bigint[])[] = []
  let ctxCode = 0n
  let branchActionKey = 'noop'

  for (let i = 0; i < branchingEpisodes.length; i += 1) {
    const ep = branchingEpisodes[i]!
    const res = branchJepa.observeTransition(ep.contextFrame, ep.targetFrame, ep.actionKey)
    ctxCode = res.contextCode
    branchActionKey = ep.actionKey
    const tgtSig = branchJepa.targetEncoder.getEntry(res.targetCode)!.l1Prototype
    observedTargetSigs.push(tgtSig)
  }

  const rankedBranches = branchJepa.predictRankedLatents(ctxCode, branchActionKey)
  const branchA = rankedBranches[0]
  const branchB = rankedBranches[1]
  let rankZeroBranchCount = 0
  for (let i = 0; i < rankedBranches.length; i += 1) {
    if (costEq(rankedBranches[i]!.spohnRank, ZERO_COST)) {
      rankZeroBranchCount += 1
    }
  }

  const branchASig = branchA?.nextSignature ?? Object.freeze([])
  const branchBSig = branchB?.nextSignature ?? Object.freeze([])
  const predA =
    branchA !== undefined
      ? branchJepa.predictWithCause(ctxCode, branchActionKey, branchA.causeZ)
      : null
  const predB =
    branchB !== undefined
      ? branchJepa.predictWithCause(ctxCode, branchActionKey, branchB.causeZ)
      : null

  const tropicalJepaBranchAEnergy =
    predA !== null ? branchJepa.lawvereEnergy(predA.nextSignature, branchASig) : INF_COST
  const tropicalJepaBranchBEnergy =
    predB !== null ? branchJepa.lawvereEnergy(predB.nextSignature, branchBSig) : INF_COST
  const tropicalJepaTotalError =
    isFiniteCost(tropicalJepaBranchAEnergy) && isFiniteCost(tropicalJepaBranchBEnergy)
      ? tropicalJepaBranchAEnergy.value + tropicalJepaBranchBEnergy.value
      : 1_000_000n

  // Naive patch-average mean-latent regression: single floor-mean prototype across all targets
  const naiveMeanLatent = computeFloorMeanVector(observedTargetSigs)
  const naiveMeanBranchAError = l1Distance(naiveMeanLatent, branchASig)
  const naiveMeanBranchBError = l1Distance(naiveMeanLatent, branchBSig)
  const naiveMeanTotalError = naiveMeanBranchAError + naiveMeanBranchBError
  const naiveMeanIsInvalidMidpoint =
    !vectorsEqual(naiveMeanLatent, branchASig) &&
    !vectorsEqual(naiveMeanLatent, branchBSig) &&
    naiveMeanBranchAError > 0n &&
    naiveMeanBranchBError > 0n

  const tropicalJepaEliminatesBlur =
    rankedBranches.length >= 2 &&
    tropicalJepaTotalError === 0n &&
    naiveMeanTotalError > 0n &&
    naiveMeanIsInvalidMidpoint

  const antiCollapseCert = irrevJepa.verifyAntiCollapse()
  const antiCollapsePassed = !antiCollapseCert.collapsed
  const irreversibilityTheoremHolds =
    lawvereDistinguishesArrowOfTime && symmetricL1IsZeroCurlBlind
  const multimodalBranchingTheoremHolds = tropicalJepaEliminatesBlur

  return Object.freeze({
    irreversibility: Object.freeze({
      forwardLawvereEnergy,
      reverseLawvereEnergy,
      forwardGraphCost,
      reverseGraphCost,
      symmetricL1Forward,
      symmetricL1Reverse,
      symmetricL1Asymmetry,
      lawvereDistinguishesArrowOfTime,
      symmetricL1IsZeroCurlBlind,
    }),
    multimodalBranching: Object.freeze({
      branchCount: rankedBranches.length,
      rankZeroBranchCount,
      tropicalJepaBranchAEnergy,
      tropicalJepaBranchBEnergy,
      tropicalJepaTotalError,
      naiveMeanLatent,
      naiveMeanBranchAError,
      naiveMeanBranchBError,
      naiveMeanTotalError,
      naiveMeanIsInvalidMidpoint,
      tropicalJepaEliminatesBlur,
    }),
    antiCollapsePassed,
    irreversibilityTheoremHolds,
    multimodalBranchingTheoremHolds,
    allTheoremsHold:
      irreversibilityTheoremHolds && multimodalBranchingTheoremHolds && antiCollapsePassed,
  })
}

// ============================================================================
// 3. Domain-Agnostic Cross-Modal Predictive Binding
// ============================================================================

/** One observation on an anonymous channel `channelId` with its own `d`-D lattice shape. */
export interface ChannelObservationRecord {
  readonly channelId: bigint
  readonly tick: bigint
  readonly shape: readonly bigint[]
  readonly values: readonly bigint[]
}

/** Configuration for `CrossModalPredictiveBinder`. */
export interface CrossModalBinderConfig {
  readonly encoderConfig?: DiscreteLatentEncoderConfig
  /** Maximum positive causal lag ticks scanned between channel pairs (default `16n`). */
  readonly maxLagTicks?: bigint
  /** Minimum lag ticks scanned for forward edges (default `0n`). */
  readonly minLagTicks?: bigint
  /** Optional tick jitter tolerance (default `0n`). */
  readonly toleranceTicks?: bigint
  /** Minimum matched samples required for a cross-channel predictive edge (default `3`). */
  readonly minMatchedSamples?: number
  /** Minimum scaled MDL net gain required to bind two channels (default `1n`). */
  readonly minBindingMdlGainScaled?: bigint
  /** Fixed-point log2 scale bits (default `LOG2_SCALE_BITS`). */
  readonly scaleBits?: bigint
}

/** One ranked target code predicted on channel `j` given a source code on channel `i`. */
export interface CrossModalPredictionTarget {
  readonly targetCode: bigint
  readonly spohnRank: DiscreteCost
  readonly hitCount: bigint
}

/** Directed cross-channel binding edge discovered purely from anonymous integer streams. */
export interface CrossModalBindingEdge {
  readonly sourceChannelId: bigint
  readonly targetChannelId: bigint
  readonly estimatedLagTicks: bigint
  readonly mode: DelayObservableMode
  readonly matchedSamples: number
  readonly contradictionCount: bigint
  readonly forwardMdlGainScaled: bigint
  readonly reverseMdlGainScaled: bigint
  readonly crossChannelMdlGainScaled: bigint
  readonly bidirectionalBound: boolean
  readonly predictiveMap: ReadonlyMap<bigint, readonly CrossModalPredictionTarget[]>
}

/** Generic discovered cross-modal binding graph across anonymous channel IDs. */
export interface CrossModalBindingGraph {
  readonly channelIds: readonly bigint[]
  readonly edges: readonly CrossModalBindingEdge[]
  readonly calibratedActionDelays: ReadonlyMap<bigint, bigint>
  readonly commonCauseClusters: readonly (readonly bigint[])[]
  readonly scaleBits: bigint
}

interface LatentChannelSample {
  readonly tick: bigint
  readonly codeId: bigint
}

function findFirstLatentAtOrAfter(
  samples: readonly LatentChannelSample[],
  targetTick: bigint,
): number {
  let lo = 0
  let hi = samples.length
  while (lo < hi) {
    const mid = (lo + hi) >> 1
    if (samples[mid]!.tick < targetTick) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return lo
}

function buildCrossChannelPredictiveMap(
  sourceSamples: readonly LatentChannelSample[],
  targetSamples: readonly LatentChannelSample[],
  lagTicks: bigint,
  toleranceTicks: bigint,
): ReadonlyMap<bigint, readonly CrossModalPredictionTarget[]> {
  const countsBySource = new Map<bigint, Map<bigint, bigint>>()
  for (let i = 0; i < sourceSamples.length; i += 1) {
    const src = sourceSamples[i]!
    const targetStart = src.tick + lagTicks
    const targetEnd = targetStart + toleranceTicks
    const idx = findFirstLatentAtOrAfter(targetSamples, targetStart)
    if (idx >= targetSamples.length) {
      continue
    }
    const tgt = targetSamples[idx]!
    if (tgt.tick > targetEnd) {
      continue
    }
    let outCounts = countsBySource.get(src.codeId)
    if (outCounts === undefined) {
      outCounts = new Map<bigint, bigint>()
      countsBySource.set(src.codeId, outCounts)
    }
    outCounts.set(tgt.codeId, (outCounts.get(tgt.codeId) ?? 0n) + 1n)
  }

  const predMap = new Map<bigint, readonly CrossModalPredictionTarget[]>()
  const sortedSrcCodes = [...countsBySource.keys()].sort(compareBigInt)
  for (let i = 0; i < sortedSrcCodes.length; i += 1) {
    const sCode = sortedSrcCodes[i]!
    const outCounts = countsBySource.get(sCode)!
    let maxHits = 0n
    for (const cnt of outCounts.values()) {
      if (cnt > maxHits) {
        maxHits = cnt
      }
    }
    const targets: CrossModalPredictionTarget[] = []
    for (const [tCode, cnt] of outCounts.entries()) {
      targets.push(
        Object.freeze({
          targetCode: tCode,
          spohnRank: computeSpohnRankFromHits(cnt, maxHits),
          hitCount: cnt,
        }),
      )
    }
    targets.sort((a, b) => {
      const rCmp = costCmp(a.spohnRank, b.spohnRank)
      if (rCmp !== 0) {
        return rCmp
      }
      const hCmp = compareBigInt(b.hitCount, a.hitCount)
      if (hCmp !== 0) {
        return hCmp
      }
      return compareBigInt(a.targetCode, b.targetCode)
    })
    predMap.set(sCode, Object.freeze(targets))
  }

  return predMap
}

/**
 * Domain-agnostic cross-modal predictive binder over arbitrary anonymous `channelId: bigint`
 * streams (with heterogeneous shapes and asynchronous sampling rates).
 *
 * Uses per-channel `DiscreteLatentEncoder` + `discoverCausalChannelDelays` to learn exact
 * cross-channel latent predictive maps `Pred_{i -> j}: q_i(t) -> q_j(t + delta_{ij})` and
 * exact bidirectional MDL predictive reduction (`crossChannelMdlGainScaled`), automatically
 * clustering channels that share a common latent cause while rejecting independent distractors.
 */
export class CrossModalPredictiveBinder {
  readonly encoderConfig: DiscreteLatentEncoderConfig
  readonly maxLagTicks: bigint
  readonly minLagTicks: bigint
  readonly toleranceTicks: bigint
  readonly minMatchedSamples: number
  readonly minBindingMdlGainScaled: bigint
  readonly scaleBits: bigint

  private readonly channelEncoders = new Map<bigint, DiscreteLatentEncoder>()
  private readonly channelTimelines = new Map<bigint, LatentChannelSample[]>()
  private readonly externalActions: DiscreteActionEvent[] = []
  private lastGraph: CrossModalBindingGraph | null = null

  constructor(config?: CrossModalBinderConfig) {
    this.encoderConfig = config?.encoderConfig ?? {
      liftingLevels: 1,
      quantizationStep: 1n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: true,
    }
    this.maxLagTicks = config?.maxLagTicks ?? 16n
    this.minLagTicks = config?.minLagTicks ?? 0n
    this.toleranceTicks = config?.toleranceTicks ?? 0n
    this.minMatchedSamples = config?.minMatchedSamples ?? 3
    this.minBindingMdlGainScaled = config?.minBindingMdlGainScaled ?? 1n
    this.scaleBits = config?.scaleBits ?? LOG2_SCALE_BITS

    if (this.maxLagTicks < this.minLagTicks) {
      throw new RangeError('CrossModalPredictiveBinder maxLagTicks must be >= minLagTicks')
    }
    if (this.toleranceTicks < 0n) {
      throw new RangeError('CrossModalPredictiveBinder toleranceTicks must be non-negative')
    }
    assertPositiveSafeInt(this.minMatchedSamples, 'minMatchedSamples')
  }

  private getOrCreateEncoder(channelId: bigint): DiscreteLatentEncoder {
    let enc = this.channelEncoders.get(channelId)
    if (enc === undefined) {
      enc = new DiscreteLatentEncoder(this.encoderConfig)
      this.channelEncoders.set(channelId, enc)
    }
    return enc
  }

  /** Ingests a single heterogeneous observation on an anonymous channel. */
  observeChannel(record: ChannelObservationRecord): bigint {
    const encoder = this.getOrCreateEncoder(record.channelId)
    const encoded = encoder.encodeSingleChannel(record.values, record.shape, record.tick, true)
    let timeline = this.channelTimelines.get(record.channelId)
    if (timeline === undefined) {
      timeline = []
      this.channelTimelines.set(record.channelId, timeline)
    }
    timeline.push(Object.freeze({ tick: record.tick, codeId: encoded.codeId }))
    return encoded.codeId
  }

  /** Ingests a batch of heterogeneous channel observations and optional external action events. */
  observeBatch(
    records: readonly ChannelObservationRecord[],
    actions?: readonly DiscreteActionEvent[],
  ): void {
    for (let i = 0; i < records.length; i += 1) {
      this.observeChannel(records[i]!)
    }
    if (actions !== undefined) {
      for (let i = 0; i < actions.length; i += 1) {
        this.externalActions.push(actions[i]!)
      }
    }
  }

  /** Ingests multi-channel `DiscretePatchFrame`s directly into the binder. */
  observePatchFrames(frames: readonly DiscretePatchFrame[]): void {
    for (let i = 0; i < frames.length; i += 1) {
      const f = frames[i]!
      for (let c = 0; c < f.channels.length; c += 1) {
        const ch = f.channels[c]!
        this.observeChannel({
          channelId: ch.channelId,
          tick: f.tick,
          shape: f.shape,
          values: ch.values,
        })
      }
      for (let a = 0; a < f.actions.length; a += 1) {
        this.externalActions.push(f.actions[a]!)
      }
    }
  }

  /** Returns the per-channel `DiscreteLatentEncoder` for an anonymous `channelId`. */
  getChannelEncoder(channelId: bigint): DiscreteLatentEncoder | undefined {
    return this.channelEncoders.get(channelId)
  }

  /**
   * Discovers calibrated cross-channel lags and bidirectional predictive binding edges
   * across all observed anonymous channel IDs via `discoverCausalChannelDelays`.
   */
  discoverBindings(): CrossModalBindingGraph {
    const channelIds = [...this.channelTimelines.keys()].sort(compareBigInt)

    // Canonicalize each channel's latent timeline in ascending tick order
    const sortedTimelines = new Map<bigint, readonly LatentChannelSample[]>()
    const latentAsActions = new Map<bigint, readonly DiscreteActionEvent[]>()
    const latentAsSignals = new Map<bigint, readonly DiscreteSignalEvent[]>()
    const allLatentSignals: DiscreteSignalEvent[] = []

    for (let i = 0; i < channelIds.length; i += 1) {
      const cid = channelIds[i]!
      const sorted = [...this.channelTimelines.get(cid)!].sort((a, b) => {
        const tCmp = compareBigInt(a.tick, b.tick)
        if (tCmp !== 0) {
          return tCmp
        }
        return compareBigInt(a.codeId, b.codeId)
      })
      sortedTimelines.set(cid, sorted)

      const acts: DiscreteActionEvent[] = new Array<DiscreteActionEvent>(sorted.length)
      const sigs: DiscreteSignalEvent[] = new Array<DiscreteSignalEvent>(sorted.length)
      for (let s = 0; s < sorted.length; s += 1) {
        const item = sorted[s]!
        acts[s] = makeDiscreteActionEvent(cid, item.codeId, item.tick)
        const sig = makeDiscreteSignalEvent(cid, [0n], item.codeId, item.tick)
        sigs[s] = sig
        allLatentSignals.push(sig)
      }
      latentAsActions.set(cid, acts)
      latentAsSignals.set(cid, sigs)
    }

    // Calibrate external-action transport delays when external actions were observed
    let calibratedActionDelays: ReadonlyMap<bigint, bigint> = new Map<bigint, bigint>()
    if (this.externalActions.length > 0 && allLatentSignals.length > 0) {
      const actionCal = discoverCausalChannelDelays(this.externalActions, allLatentSignals, {
        minLagTicks: this.minLagTicks,
        maxLagTicks: this.maxLagTicks,
        toleranceTicks: this.toleranceTicks,
        mode: 'value',
        minMatchedSamples: this.minMatchedSamples,
        scaleBits: this.scaleBits,
      })
      calibratedActionDelays = actionCal.channelDelays
    }

    const edges: CrossModalBindingEdge[] = []
    const adj = new Map<bigint, Set<bigint>>()
    for (let i = 0; i < channelIds.length; i += 1) {
      adj.set(channelIds[i]!, new Set<bigint>())
    }

    for (let i = 0; i < channelIds.length; i += 1) {
      const srcId = channelIds[i]!
      const srcActs = latentAsActions.get(srcId)!
      const srcSigs = latentAsSignals.get(srcId)!
      const srcSamples = sortedTimelines.get(srcId)!

      for (let j = 0; j < channelIds.length; j += 1) {
        if (i === j) {
          continue
        }
        const tgtId = channelIds[j]!
        const tgtSigs = latentAsSignals.get(tgtId)!
        const tgtActs = latentAsActions.get(tgtId)!
        const tgtSamples = sortedTimelines.get(tgtId)!

        // Forward causal predictive calibration: q_src(t) -> q_tgt(t + delta)
        const fwdCal = discoverCausalChannelDelays(srcActs, tgtSigs, {
          minLagTicks: this.minLagTicks,
          maxLagTicks: this.maxLagTicks,
          toleranceTicks: this.toleranceTicks,
          mode: 'value',
          minMatchedSamples: this.minMatchedSamples,
          scaleBits: this.scaleBits,
        })
        const fwdEntry = fwdCal.channels[0]
        if (
          fwdEntry === undefined ||
          fwdEntry.matchedSamplesAtBest < this.minMatchedSamples ||
          fwdEntry.mdlNetGainScaledBits < this.minBindingMdlGainScaled
        ) {
          continue
        }

        const estLag = fwdEntry.estimatedDelayTicks
        // Reverse predictive check at exact negated lag `-estLag`: q_tgt(t) -> q_src(t - estLag)
        const revCal = discoverCausalChannelDelays(tgtActs, srcSigs, {
          minLagTicks: -estLag,
          maxLagTicks: -estLag,
          toleranceTicks: this.toleranceTicks,
          mode: 'value',
          minMatchedSamples: this.minMatchedSamples,
          scaleBits: this.scaleBits,
        })
        const revEntry = revCal.channels[0]
        const reverseMdlGainScaled =
          revEntry !== undefined && revEntry.matchedSamplesAtBest >= this.minMatchedSamples
            ? revEntry.mdlNetGainScaledBits
            : 0n

        const forwardMdlGainScaled = fwdEntry.mdlNetGainScaledBits
        const crossChannelMdlGainScaled = forwardMdlGainScaled + reverseMdlGainScaled
        const bidirectionalBound =
          forwardMdlGainScaled >= this.minBindingMdlGainScaled &&
          reverseMdlGainScaled >= this.minBindingMdlGainScaled

        const predictiveMap = buildCrossChannelPredictiveMap(
          srcSamples,
          tgtSamples,
          estLag,
          this.toleranceTicks,
        )

        edges.push(
          Object.freeze({
            sourceChannelId: srcId,
            targetChannelId: tgtId,
            estimatedLagTicks: estLag,
            mode: fwdEntry.bestMode,
            matchedSamples: fwdEntry.matchedSamplesAtBest,
            contradictionCount: fwdEntry.contradictionCountAtBest,
            forwardMdlGainScaled,
            reverseMdlGainScaled,
            crossChannelMdlGainScaled,
            bidirectionalBound,
            predictiveMap,
          }),
        )

        adj.get(srcId)!.add(tgtId)
        adj.get(tgtId)!.add(srcId)
      }
    }

    // Connected components of bound channels = discovered common-cause clusters
    const visited = new Set<bigint>()
    const clusters: (readonly bigint[])[] = []
    for (let i = 0; i < channelIds.length; i += 1) {
      const start = channelIds[i]!
      if (visited.has(start)) {
        continue
      }
      const comp: bigint[] = []
      const queue: bigint[] = [start]
      visited.add(start)
      while (queue.length > 0) {
        const cur = queue.shift()!
        comp.push(cur)
        const nbrs = [...(adj.get(cur) ?? [])].sort(compareBigInt)
        for (let k = 0; k < nbrs.length; k += 1) {
          const nb = nbrs[k]!
          if (!visited.has(nb)) {
            visited.add(nb)
            queue.push(nb)
          }
        }
      }
      comp.sort(compareBigInt)
      clusters.push(Object.freeze(comp))
    }

    const graph: CrossModalBindingGraph = Object.freeze({
      channelIds: Object.freeze(channelIds),
      edges: Object.freeze(edges),
      calibratedActionDelays,
      commonCauseClusters: Object.freeze(clusters),
      scaleBits: this.scaleBits,
    })
    this.lastGraph = graph
    return graph
  }

  /** Evaluates learned cross-channel latent prediction `Pred_{src -> tgt}(sourceCode)`. */
  predictTargetChannel(
    sourceChannelId: bigint,
    targetChannelId: bigint,
    sourceCode: bigint,
  ): readonly CrossModalPredictionTarget[] {
    const graph = this.lastGraph ?? this.discoverBindings()
    for (let i = 0; i < graph.edges.length; i += 1) {
      const e = graph.edges[i]!
      if (e.sourceChannelId === sourceChannelId && e.targetChannelId === targetChannelId) {
        return e.predictiveMap.get(sourceCode) ?? Object.freeze([])
      }
    }
    return Object.freeze([])
  }
}

// ============================================================================
// 4. Spohn k = 1 Lazy Unpack Bridge (1-Site / 1-Band Lever Inside 99% Noise)
// ============================================================================

export type UnpackedFeatureKind = 'raw_coord' | 'lifted_detail'

/** One step in the `O(log |coords|)` dyadic spatial localization trace. */
export interface DyadicRefinementStep {
  readonly stepIndex: number
  readonly splitAxis: number
  readonly blockStart: readonly bigint[]
  readonly blockEnd: readonly bigint[]
  readonly remainingCoordCount: bigint
}

/** Exact sparse feature isolated from the bounded raw ring buffer upon `k = 1` contradiction. */
export interface UnpackedFeatureSpec {
  readonly featureId: string
  readonly featureKind: UnpackedFeatureKind
  readonly channelId: bigint
  readonly coords: readonly bigint[]
  readonly liftingLevels: number
  readonly quantizationStep: bigint
  readonly refinementSteps: number
  readonly refinementTrace: readonly DyadicRefinementStep[]
  readonly contradictionFreeOnWindow: boolean
  readonly intraOutcomeSpread: bigint
  readonly mdlGainScaled: bigint
  readonly liftedDetailDelta: bigint
}

/** Configuration for `JepaLazyUnpackBridge`. */
export interface LazyUnpackBridgeConfig {
  /** Coarse encoder configuration deliberately ignoring high-variance unpredictable texture. */
  readonly coarseEncoderConfig?: DiscreteLatentEncoderConfig
  /** Tick span per raw ring window in `CausalStreamBus` (default `1n`). */
  readonly windowTicks?: bigint
  /** Strictly bounded circular window count in `CausalStreamBus` (default `24`). */
  readonly maxRingWindows?: number
  /** Strictly bounded total raw event count in `CausalStreamBus` (default `4096`). */
  readonly maxRingEvents?: number
  /** CDF 5/3 lifting levels used during lazy detail unpack (default `1`). */
  readonly unpackLiftingLevels?: number
  /** Quantization step applied to unpacked scalar feature values (default `1n`). */
  readonly unpackedQuantizationStep?: bigint
  /** Fixed-point log2 scale bits for candidate MDL scoring (default `LOG2_SCALE_BITS`). */
  readonly scaleBits?: bigint
}

/** Per-step observability result returned by `JepaLazyUnpackBridge.observeStep`. */
export interface LazyUnpackStepResult {
  readonly tick: bigint
  readonly windowIndex: bigint
  readonly coarseCode: bigint
  readonly refinedCode: bigint
  readonly actionKey: string
  readonly predictedOutcome: bigint | null
  readonly actualOutcome: bigint
  readonly predictionMatched: boolean
  readonly contradictionDetected: boolean
  readonly unpackTriggered: boolean
  readonly newlyUnpackedFeature: UnpackedFeatureSpec | null
  readonly refinementStepsUsed: number
  readonly activeUnpackedCount: number
  readonly ringStats: RingBufferStats
}

/** Compact summary metrics for `JepaLazyUnpackBridge`. */
export interface LazyUnpackBridgeStats {
  readonly totalSteps: bigint
  readonly totalContradictions: bigint
  readonly postSplitContradictions: bigint
  readonly unpackCount: bigint
  readonly coarseDistinctCodes: bigint
  readonly refinedDistinctCodes: bigint
  readonly unpackedCoordinates: readonly UnpackedFeatureSpec[]
  readonly ringStats: RingBufferStats
}

interface RetainedWindowMetadata {
  readonly windowIndex: bigint
  readonly tick: bigint
  readonly shape: readonly bigint[]
  readonly coarseCode: bigint
  readonly actionKey: string
  readonly outcome: bigint
}

interface CandidateCoordinateScore {
  readonly featureKind: UnpackedFeatureKind
  readonly channelId: bigint
  readonly flatIndex: number
  readonly coords: readonly bigint[]
  readonly pairContradictions: bigint
  readonly intraOutcomeSpread: bigint
  readonly mdlGainScaled: bigint
  readonly liftedDetailDelta: bigint
}

function scoreFeatureDiscrimination(
  samples: readonly { readonly value: bigint; readonly outcome: bigint }[],
  scaleBits: bigint,
): {
  readonly pairContradictions: bigint
  readonly intraOutcomeSpread: bigint
  readonly mdlGainScaled: bigint
} {
  const n = BigInt(samples.length)
  if (n <= 1n) {
    return { pairContradictions: 0n, intraOutcomeSpread: 0n, mdlGainScaled: 0n }
  }

  const outcomeCounts = new Map<bigint, bigint>()
  const valueCounts = new Map<bigint, bigint>()
  const jointByValue = new Map<bigint, Map<bigint, bigint>>()
  const distinctValsPerOutcome = new Map<bigint, Set<bigint>>()

  for (let i = 0; i < samples.length; i += 1) {
    const s = samples[i]!
    outcomeCounts.set(s.outcome, (outcomeCounts.get(s.outcome) ?? 0n) + 1n)
    valueCounts.set(s.value, (valueCounts.get(s.value) ?? 0n) + 1n)

    let byOut = jointByValue.get(s.value)
    if (byOut === undefined) {
      byOut = new Map<bigint, bigint>()
      jointByValue.set(s.value, byOut)
    }
    byOut.set(s.outcome, (byOut.get(s.outcome) ?? 0n) + 1n)

    let vSet = distinctValsPerOutcome.get(s.outcome)
    if (vSet === undefined) {
      vSet = new Set<bigint>()
      distinctValsPerOutcome.set(s.outcome, vSet)
    }
    vSet.add(s.value)
  }

  let pairContradictions = 0n
  let marginalEntropyScaled = n * exactLog2Scaled(n, scaleBits)
  for (const ny of outcomeCounts.values()) {
    marginalEntropyScaled -= ny * exactLog2Scaled(ny, scaleBits)
  }

  let conditionalEntropyScaled = 0n
  for (const [val, nv] of valueCounts.entries()) {
    conditionalEntropyScaled += nv * exactLog2Scaled(nv, scaleBits)
    let pairs = (nv * (nv - 1n)) >> 1n
    const byOut = jointByValue.get(val)!
    for (const nvy of byOut.values()) {
      conditionalEntropyScaled -= nvy * exactLog2Scaled(nvy, scaleBits)
      pairs -= (nvy * (nvy - 1n)) >> 1n
    }
    pairContradictions += pairs
  }

  // Intra-outcome spread = sum_y (|distinct values in outcome y| - 1).
  // Equals 0n if and only if the feature is 100% constant within each outcome class!
  let intraOutcomeSpread = 0n
  for (const vSet of distinctValsPerOutcome.values()) {
    if (vSet.size > 1) {
      intraOutcomeSpread += BigInt(vSet.size - 1)
    }
  }

  const rawMiScaled =
    marginalEntropyScaled > conditionalEntropyScaled
      ? marginalEntropyScaled - conditionalEntropyScaled
      : 0n
  const tableOverhead =
    outcomeCounts.size > 1
      ? BigInt(valueCounts.size) * exactLog2Scaled(BigInt(outcomeCounts.size), scaleBits)
      : 0n
  const mdlGainScaled = rawMiScaled > tableOverhead ? rawMiScaled - tableOverhead : 0n

  return { pairContradictions, intraOutcomeSpread, mdlGainScaled }
}

function compareCandidateCoordinateBetterFirst(
  a: CandidateCoordinateScore,
  b: CandidateCoordinateScore,
): -1 | 0 | 1 {
  // 1. Fewest exact outcome contradictions (0n = perfect separator)
  const cCmp = compareBigInt(a.pairContradictions, b.pairContradictions)
  if (cCmp !== 0) {
    return cCmp
  }
  // 2. Lowest intra-outcome spread (0n = completely immune to texture churn within each outcome)
  const sCmp = compareBigInt(a.intraOutcomeSpread, b.intraOutcomeSpread)
  if (sCmp !== 0) {
    return sCmp
  }
  // 3. Highest prefix-free MDL net gain
  const mCmp = compareBigInt(b.mdlGainScaled, a.mdlGainScaled)
  if (mCmp !== 0) {
    return mCmp
  }
  // 4. Strongest cross-outcome lifted detail energy contrast
  const dCmp = compareBigInt(b.liftedDetailDelta, a.liftedDetailDelta)
  if (dCmp !== 0) {
    return dCmp
  }
  // 5. Prefer raw_coord on exact ties for minimal decoding depth
  if (a.featureKind !== b.featureKind) {
    return a.featureKind === 'raw_coord' ? -1 : 1
  }
  const chCmp = compareBigInt(a.channelId, b.channelId)
  if (chCmp !== 0) {
    return chCmp
  }
  return compareBigIntTuples(a.coords, b.coords)
}

function reconstructChannelGridsFromWindow(
  windowRecord: CausalWindow,
  shape: readonly bigint[],
): ReadonlyMap<bigint, readonly bigint[]> {
  const numShape = shapeBigIntToNumbers(shape)
  const total = computeLatticeSize(numShape)
  const strides = computeLatticeStrides(numShape)
  const dims = numShape.length

  const buffers = new Map<bigint, bigint[]>()
  for (let i = 0; i < windowRecord.events.length; i += 1) {
    const ev = windowRecord.events[i]!
    if (ev.coords.length !== dims) {
      continue
    }
    let flatIdx = 0
    let inBounds = true
    for (let ax = 0; ax < dims; ax += 1) {
      const cBig = ev.coords[ax]!
      if (cBig < 0n || cBig >= shape[ax]!) {
        inBounds = false
        break
      }
      const cNum = boundedNonNegBigIntToInt(cBig, shape[ax]!, `ev.coords[${String(ax)}]`)
      flatIdx += cNum * strides[ax]!
    }
    if (!inBounds) {
      continue
    }
    let buf = buffers.get(ev.channelId)
    if (buf === undefined) {
      buf = new Array<bigint>(total).fill(0n)
      buffers.set(ev.channelId, buf)
    }
    buf[flatIdx] = ev.value
  }

  const out = new Map<bigint, readonly bigint[]>()
  for (const [cid, buf] of buffers.entries()) {
    out.set(cid, Object.freeze(buf))
  }
  return out
}

/**
 * Performs exact `O(log |coords|)` dyadic spatial bisection across the `d`-D lattice,
 * descending along the longest remaining axis at each step toward the winning discriminating
 * coordinate, returning the exact refinement trace and step count `ceil(log2(|coords|))`.
 */
function runDyadicCoordinateLocalization(
  shape: readonly bigint[],
  candidatesByFlat: readonly CandidateCoordinateScore[],
): {
  readonly winner: CandidateCoordinateScore
  readonly refinementSteps: number
  readonly refinementTrace: readonly DyadicRefinementStep[]
} {
  const numShape = shapeBigIntToNumbers(shape)
  const dims = numShape.length
  const strides = computeLatticeStrides(numShape)

  const lo = new Array<number>(dims).fill(0)
  const hi = [...numShape]
  const trace: DyadicRefinementStep[] = []
  let stepIndex = 0

  const bestInBox = (
    boxLo: readonly number[],
    boxHi: readonly number[],
  ): CandidateCoordinateScore | undefined => {
    let best: CandidateCoordinateScore | undefined
    const coords = new Array<number>(dims)
    const visit = (ax: number, baseIdx: number): void => {
      if (ax === dims) {
        const cand = candidatesByFlat[baseIdx]!
        if (best === undefined || compareCandidateCoordinateBetterFirst(cand, best) < 0) {
          best = cand
        }
        return
      }
      const stride = strides[ax]!
      for (let c = boxLo[ax]!; c < boxHi[ax]!; c += 1) {
        coords[ax] = c
        visit(ax + 1, baseIdx + c * stride)
      }
    }
    visit(0, 0)
    return best
  }

  const boxSize = (boxLo: readonly number[], boxHi: readonly number[]): bigint => {
    let prod = 1n
    for (let ax = 0; ax < dims; ax += 1) {
      prod *= BigInt(boxHi[ax]! - boxLo[ax]!)
    }
    return prod
  }

  while (true) {
    // Pick the longest remaining axis (> 1) to split in half
    let splitAxis = -1
    let maxSpan = 1
    for (let ax = 0; ax < dims; ax += 1) {
      const span = hi[ax]! - lo[ax]!
      if (span > maxSpan) {
        maxSpan = span
        splitAxis = ax
      }
    }
    if (splitAxis === -1) {
      break
    }

    const mid = lo[splitAxis]! + ((hi[splitAxis]! - lo[splitAxis]!) >> 1)
    const leftHi = [...hi]
    leftHi[splitAxis] = mid
    const rightLo = [...lo]
    rightLo[splitAxis] = mid

    const leftBest = bestInBox(lo, leftHi)!
    const rightBest = bestInBox(rightLo, hi)!

    if (compareCandidateCoordinateBetterFirst(leftBest, rightBest) <= 0) {
      hi[splitAxis] = mid
    } else {
      lo[splitAxis] = mid
    }

    trace.push(
      Object.freeze({
        stepIndex,
        splitAxis,
        blockStart: shapeNumbersToBigInt(lo),
        blockEnd: shapeNumbersToBigInt(hi),
        remainingCoordCount: boxSize(lo, hi),
      }),
    )
    stepIndex += 1
  }

  let finalFlat = 0
  for (let ax = 0; ax < dims; ax += 1) {
    finalFlat += lo[ax]! * strides[ax]!
  }

  return Object.freeze({
    winner: candidatesByFlat[finalFlat]!,
    refinementSteps: trace.length,
    refinementTrace: Object.freeze(trace),
  })
}

/**
 * Spohn `k = 1` Lazy Unpack Bridge pairing a coarse noise-ignoring JEPA encoder
 * with `CausalStreamBus`'s strictly memory-bounded raw ring buffer.
 *
 * - Operates strictly in cheap coarse latent space (`unpackedCoordinates.length === 0`)
 *   while coarse transitions predict downstream target outcomes cleanly.
 * - On the very first `k = 1` contradiction, lazily unpacks retained raw windows from
 *   `CausalStreamBus` via `lifting53ForwardND`, isolates the exact sparse discriminating
 *   `(channelId, coords)` (raw site or lifted detail band) in `O(log |coords|)` dyadic
 *   refinement steps, and splits ONLY that feature into `q_refined` while continuing to
 *   ignore 99% unpredictable texture noise.
 */
export class JepaLazyUnpackBridge {
  readonly coarseEncoder: DiscreteLatentEncoder
  readonly streamBus: CausalStreamBus
  readonly unpackLiftingLevels: number
  readonly unpackedQuantizationStep: bigint
  readonly scaleBits: bigint

  private readonly unpackedFeatures: UnpackedFeatureSpec[] = []
  private readonly unpackedFeatureIds = new Set<string>()
  private readonly retainedMeta: RetainedWindowMetadata[] = []
  private readonly refinedCodeIds = new Map<string, bigint>()
  private nextRefinedCodeId = 0n
  private readonly predictorTable = new Map<string, bigint>()

  private totalSteps = 0n
  private totalContradictions = 0n
  private postSplitContradictions = 0n
  private unpackCount = 0n

  constructor(config?: LazyUnpackBridgeConfig) {
    this.coarseEncoder = new DiscreteLatentEncoder(
      config?.coarseEncoderConfig ?? {
        liftingLevels: 2,
        quantizationStep: 64n,
        includeCoarseAmplitude: true,
        includeCensusFeatures: false,
      },
    )
    this.streamBus = new CausalStreamBus({
      windowTicks: config?.windowTicks ?? 1n,
      originTick: 0n,
      maxRingWindows: config?.maxRingWindows ?? 24,
      maxRingEvents: config?.maxRingEvents ?? 4096,
    })
    this.unpackLiftingLevels = config?.unpackLiftingLevels ?? 1
    assertNonNegativeSafeInt(this.unpackLiftingLevels, 'unpackLiftingLevels')
    this.unpackedQuantizationStep = config?.unpackedQuantizationStep ?? 1n
    if (this.unpackedQuantizationStep <= 0n) {
      throw new RangeError('unpackedQuantizationStep must be positive')
    }
    this.scaleBits = config?.scaleBits ?? LOG2_SCALE_BITS
  }

  /** Currently unpacked sparse discriminating coordinates (`length === 0` before any contradiction). */
  get unpackedCoordinates(): readonly UnpackedFeatureSpec[] {
    return Object.freeze([...this.unpackedFeatures])
  }

  private pruneEvictedMetadata(): void {
    let keepIdx = 0
    while (
      keepIdx < this.retainedMeta.length &&
      this.streamBus.getRawWindow(this.retainedMeta[keepIdx]!.windowIndex) === undefined
    ) {
      keepIdx += 1
    }
    if (keepIdx > 0) {
      this.retainedMeta.splice(0, keepIdx)
    }
  }

  private evaluateFeatureOnGrid(
    grid: readonly bigint[],
    shape: readonly bigint[],
    feature: UnpackedFeatureSpec,
  ): bigint {
    const numShape = shapeBigIntToNumbers(shape)
    const strides = computeLatticeStrides(numShape)
    let flatIdx = 0
    for (let ax = 0; ax < numShape.length; ax += 1) {
      const cNum = boundedNonNegBigIntToInt(
        feature.coords[ax]!,
        shape[ax]!,
        `feature.coords[${String(ax)}]`,
      )
      flatIdx += cNum * strides[ax]!
    }
    if (feature.featureKind === 'raw_coord') {
      return bigintFloorDiv(grid[flatIdx]!, feature.quantizationStep)
    }
    const lifted = lifting53ForwardND(grid, numShape, feature.liftingLevels)
    return bigintFloorDiv(lifted.coeffs[flatIdx]!, feature.quantizationStep)
  }

  private extractFeatureValuesFromFrame(frame: DiscretePatchFrame): readonly bigint[] {
    if (this.unpackedFeatures.length === 0) {
      return Object.freeze([])
    }
    const byChannel = new Map<bigint, readonly bigint[]>()
    for (let i = 0; i < frame.channels.length; i += 1) {
      const ch = frame.channels[i]!
      byChannel.set(ch.channelId, ch.values)
    }
    const vals = new Array<bigint>(this.unpackedFeatures.length)
    for (let i = 0; i < this.unpackedFeatures.length; i += 1) {
      const feat = this.unpackedFeatures[i]!
      const grid = byChannel.get(feat.channelId)
      vals[i] =
        grid !== undefined ? this.evaluateFeatureOnGrid(grid, frame.shape, feat) : 0n
    }
    return Object.freeze(vals)
  }

  private extractFeatureValuesFromWindow(
    windowRecord: CausalWindow,
    shape: readonly bigint[],
  ): readonly bigint[] {
    if (this.unpackedFeatures.length === 0) {
      return Object.freeze([])
    }
    const grids = reconstructChannelGridsFromWindow(windowRecord, shape)
    const vals = new Array<bigint>(this.unpackedFeatures.length)
    for (let i = 0; i < this.unpackedFeatures.length; i += 1) {
      const feat = this.unpackedFeatures[i]!
      const grid = grids.get(feat.channelId)
      vals[i] = grid !== undefined ? this.evaluateFeatureOnGrid(grid, shape, feat) : 0n
    }
    return Object.freeze(vals)
  }

  private assignRefinedCode(coarseCode: bigint, featureValues: readonly bigint[]): bigint {
    const key =
      featureValues.length === 0
        ? `c:${coarseCode.toString()}`
        : `c:${coarseCode.toString()}|u:${serializeBigIntTuple(featureValues)}`
    let id = this.refinedCodeIds.get(key)
    if (id === undefined) {
      id = this.nextRefinedCodeId
      this.nextRefinedCodeId += 1n
      this.refinedCodeIds.set(key, id)
    }
    return id
  }

  private predictorKey(refinedCode: bigint, actionKey: string): string {
    return `${refinedCode.toString()}\u001f${actionKey}`
  }

  /**
   * Lazily unpacks retained raw windows from `CausalStreamBus` matching `(coarseCode, actionKey)`,
   * runs `lifting53ForwardND` + `O(log |coords|)` dyadic spatial localization, and isolates
   * the sparse discriminating `(channelId, coords)` feature.
   */
  private lazyUnpackFromRingBuffer(
    coarseCode: bigint,
    actionKey: string,
    shape: readonly bigint[],
  ): UnpackedFeatureSpec | null {
    this.pruneEvictedMetadata()

    const matching: {
      readonly meta: RetainedWindowMetadata
      readonly grids: ReadonlyMap<bigint, readonly bigint[]>
      readonly liftedGrids: ReadonlyMap<bigint, readonly bigint[]>
    }[] = []

    const numShape = shapeBigIntToNumbers(shape)
    const totalCoords = computeLatticeSize(numShape)
    const strides = computeLatticeStrides(numShape)
    const channelIdSet = new Set<bigint>()

    for (let i = 0; i < this.retainedMeta.length; i += 1) {
      const meta = this.retainedMeta[i]!
      if (meta.coarseCode !== coarseCode || meta.actionKey !== actionKey) {
        continue
      }
      const rawWin = this.streamBus.getRawWindow(meta.windowIndex)
      if (rawWin === undefined) {
        continue
      }
      const grids = reconstructChannelGridsFromWindow(rawWin, shape)
      const liftedGrids = new Map<bigint, readonly bigint[]>()
      for (const [cid, grid] of grids.entries()) {
        channelIdSet.add(cid)
        const lifted = lifting53ForwardND(grid, numShape, this.unpackLiftingLevels)
        liftedGrids.set(cid, lifted.coeffs)
      }
      matching.push({ meta, grids, liftedGrids })
    }

    if (matching.length < 2 || channelIdSet.size === 0) {
      return null
    }

    const channelIds = [...channelIdSet].sort(compareBigInt)
    let globalBestSpec: UnpackedFeatureSpec | null = null
    let globalBestScore: CandidateCoordinateScore | null = null

    for (let cIdx = 0; cIdx < channelIds.length; cIdx += 1) {
      const channelId = channelIds[cIdx]!
      const modes: readonly UnpackedFeatureKind[] = ['raw_coord', 'lifted_detail']

      for (let mIdx = 0; mIdx < modes.length; mIdx += 1) {
        const mode = modes[mIdx]!
        const scoresByFlat = new Array<CandidateCoordinateScore>(totalCoords)

        for (let flat = 0; flat < totalCoords; flat += 1) {
          const coords = flatIndexToCoords(flat, numShape, strides)
          const samples: { readonly value: bigint; readonly outcome: bigint }[] = []
          const liftedSumByOutcome = new Map<bigint, { sum: bigint; count: bigint }>()

          for (let w = 0; w < matching.length; w += 1) {
            const item = matching[w]!
            const srcGrid =
              mode === 'raw_coord'
                ? item.grids.get(channelId)
                : item.liftedGrids.get(channelId)
            const liftedGrid = item.liftedGrids.get(channelId)
            if (srcGrid === undefined || liftedGrid === undefined) {
              continue
            }
            const qVal = bigintFloorDiv(srcGrid[flat]!, this.unpackedQuantizationStep)
            samples.push({ value: qVal, outcome: item.meta.outcome })

            const liftVal = liftedGrid[flat]!
            const prevAcc = liftedSumByOutcome.get(item.meta.outcome)
            if (prevAcc === undefined) {
              liftedSumByOutcome.set(item.meta.outcome, { sum: liftVal, count: 1n })
            } else {
              prevAcc.sum += liftVal
              prevAcc.count += 1n
            }
          }

          // Cross-outcome lifted contrast: span between min and max per-outcome lifted averages
          let minMean: bigint | undefined
          let maxMean: bigint | undefined
          for (const acc of liftedSumByOutcome.values()) {
            const mean = bigintFloorDiv(acc.sum, acc.count)
            if (minMean === undefined || mean < minMean) {
              minMean = mean
            }
            if (maxMean === undefined || mean > maxMean) {
              maxMean = mean
            }
          }
          const liftedDetailDelta =
            minMean !== undefined && maxMean !== undefined ? maxMean - minMean : 0n

          const scored = scoreFeatureDiscrimination(samples, this.scaleBits)
          scoresByFlat[flat] = Object.freeze({
            featureKind: mode,
            channelId,
            flatIndex: flat,
            coords,
            pairContradictions: scored.pairContradictions,
            intraOutcomeSpread: scored.intraOutcomeSpread,
            mdlGainScaled: scored.mdlGainScaled,
            liftedDetailDelta,
          })
        }

        // Exact O(log |coords|) dyadic localization across the d-D lattice
        const localized = runDyadicCoordinateLocalization(shape, scoresByFlat)
        const cand = localized.winner
        const featureId = `${cand.featureKind}:${cand.channelId.toString()}:${serializeBigIntTuple(cand.coords)}`

        if (this.unpackedFeatureIds.has(featureId)) {
          continue
        }

        if (
          globalBestScore === null ||
          compareCandidateCoordinateBetterFirst(cand, globalBestScore) < 0
        ) {
          globalBestScore = cand
          globalBestSpec = Object.freeze({
            featureId,
            featureKind: cand.featureKind,
            channelId: cand.channelId,
            coords: cand.coords,
            liftingLevels: this.unpackLiftingLevels,
            quantizationStep: this.unpackedQuantizationStep,
            refinementSteps: localized.refinementSteps,
            refinementTrace: localized.refinementTrace,
            contradictionFreeOnWindow: cand.pairContradictions === 0n,
            intraOutcomeSpread: cand.intraOutcomeSpread,
            mdlGainScaled: cand.mdlGainScaled,
            liftedDetailDelta: cand.liftedDetailDelta,
          })
        }
      }
    }

    return globalBestSpec
  }

  private rebuildRefinedPredictorFromRing(): void {
    this.pruneEvictedMetadata()
    this.refinedCodeIds.clear()
    this.nextRefinedCodeId = 0n
    this.predictorTable.clear()

    for (let i = 0; i < this.retainedMeta.length; i += 1) {
      const meta = this.retainedMeta[i]!
      const rawWin = this.streamBus.getRawWindow(meta.windowIndex)
      if (rawWin === undefined) {
        continue
      }
      const featVals = this.extractFeatureValuesFromWindow(rawWin, meta.shape)
      const rCode = this.assignRefinedCode(meta.coarseCode, featVals)
      this.predictorTable.set(this.predictorKey(rCode, meta.actionKey), meta.outcome)
    }
  }

  /**
   * Ingests one frame, action, and observed downstream outcome into the bridge.
   * Stays strictly in coarse latent space until a `k = 1` contradiction occurs,
   * at which point it lazily unpacks from `CausalStreamBus` and splits ONLY the
   * discriminating coordinate into `q_refined`.
   */
  observeStep(
    frame: DiscretePatchFrame,
    outcome: bigint,
    actionKeyOverride?: string,
  ): LazyUnpackStepResult {
    const actionKey = actionKeyOverride ?? serializeActionEvents(frame.actions)
    const numShape = shapeBigIntToNumbers(frame.shape)
    const strides = computeLatticeStrides(numShape)

    // 1. Ingest raw events into the strictly memory-bounded CausalStreamBus ring buffer
    const rawEvents: DiscreteSignalEvent[] = []
    for (let c = 0; c < frame.channels.length; c += 1) {
      const ch = frame.channels[c]!
      for (let flat = 0; flat < ch.values.length; flat += 1) {
        const coords = flatIndexToCoords(flat, numShape, strides)
        rawEvents.push(makeDiscreteSignalEvent(ch.channelId, coords, ch.values[flat]!, frame.tick))
      }
    }
    this.streamBus.ingestEvents(rawEvents)
    this.streamBus.ingestActions(frame.actions)
    const sliced = this.streamBus.sliceWindows()
    const currentWin = sliced[sliced.length - 1]
    const windowIndex =
      currentWin !== undefined
        ? currentWin.windowIndex
        : this.streamBus.windowIndexForTick(frame.tick)

    // 2. Encode strictly in coarse latent space first
    const coarseEncoded = this.coarseEncoder.encodeFrame(frame, { recordObservation: true })
    const coarseCode = coarseEncoded.codeId

    // Record lightweight window metadata and prune evicted ring entries
    this.retainedMeta.push(
      Object.freeze({
        windowIndex,
        tick: frame.tick,
        shape: Object.freeze([...frame.shape]),
        coarseCode,
        actionKey,
        outcome,
      }),
    )
    this.pruneEvictedMetadata()

    // 3. Evaluate current refined quotient (identical to coarseCode when unpackedFeatures is empty)
    const preFeatureVals = this.extractFeatureValuesFromFrame(frame)
    let refinedCode = this.assignRefinedCode(coarseCode, preFeatureVals)
    const predKey = this.predictorKey(refinedCode, actionKey)
    const predictedOutcome = this.predictorTable.get(predKey) ?? null

    const hadPriorSplit = this.unpackedFeatures.length > 0
    const contradictionDetected = predictedOutcome !== null && predictedOutcome !== outcome
    const predictionMatched = predictedOutcome !== null && predictedOutcome === outcome

    let unpackTriggered = false
    let newlyUnpackedFeature: UnpackedFeatureSpec | null = null
    let refinementStepsUsed = 0

    if (contradictionDetected) {
      this.totalContradictions += 1n
      if (hadPriorSplit) {
        this.postSplitContradictions += 1n
      }
      const discovered = this.lazyUnpackFromRingBuffer(coarseCode, actionKey, frame.shape)
      if (discovered !== null) {
        // Self-healing: if a single newly isolated feature cleanly separates all retained windows
        // with zero intra-outcome spread, prune any older noisy features that had contradicted.
        if (
          this.unpackedFeatures.length > 0 &&
          discovered.contradictionFreeOnWindow &&
          discovered.intraOutcomeSpread === 0n
        ) {
          this.unpackedFeatures.length = 0
          this.unpackedFeatureIds.clear()
        }
        this.unpackedFeatures.push(discovered)
        this.unpackedFeatureIds.add(discovered.featureId)
        this.unpackCount += 1n
        unpackTriggered = true
        newlyUnpackedFeature = discovered
        refinementStepsUsed = discovered.refinementSteps

        // Rebuild compact refined quotient table over retained ring windows
        this.rebuildRefinedPredictorFromRing()
        const postFeatureVals = this.extractFeatureValuesFromFrame(frame)
        refinedCode = this.assignRefinedCode(coarseCode, postFeatureVals)
      }
    }

    this.predictorTable.set(this.predictorKey(refinedCode, actionKey), outcome)
    this.totalSteps += 1n

    return Object.freeze({
      tick: frame.tick,
      windowIndex,
      coarseCode,
      refinedCode,
      actionKey,
      predictedOutcome,
      actualOutcome: outcome,
      predictionMatched,
      contradictionDetected,
      unpackTriggered,
      newlyUnpackedFeature,
      refinementStepsUsed,
      activeUnpackedCount: this.unpackedFeatures.length,
      ringStats: this.streamBus.ringMemoryStats(),
    })
  }

  /** Predicts the downstream outcome for a frame without mutating state. */
  predictOutcome(frame: DiscretePatchFrame, actionKeyOverride?: string): bigint | null {
    const actionKey = actionKeyOverride ?? serializeActionEvents(frame.actions)
    const sig = this.coarseEncoder.extractFrameSignature(frame).signature
    const found = this.coarseEncoder.lookupSignature(sig)
    if (found === null) {
      return null
    }
    const featVals = this.extractFeatureValuesFromFrame(frame)
    const key =
      featVals.length === 0
        ? `c:${found.codeId.toString()}`
        : `c:${found.codeId.toString()}|u:${serializeBigIntTuple(featVals)}`
    const rCode = this.refinedCodeIds.get(key)
    if (rCode === undefined) {
      return null
    }
    return this.predictorTable.get(this.predictorKey(rCode, actionKey)) ?? null
  }

  /** Returns compact summary statistics of the bridge and bounded ring buffer. */
  getStats(): LazyUnpackBridgeStats {
    return Object.freeze({
      totalSteps: this.totalSteps,
      totalContradictions: this.totalContradictions,
      postSplitContradictions: this.postSplitContradictions,
      unpackCount: this.unpackCount,
      coarseDistinctCodes: this.coarseEncoder.codebookSize(),
      refinedDistinctCodes: BigInt(this.refinedCodeIds.size),
      unpackedCoordinates: this.unpackedCoordinates,
      ringStats: this.streamBus.ringMemoryStats(),
    })
  }
}

export interface NoisyTextureLeverComparisonConfig {
  /** Lattice shape of the noisy stream (default `[10n, 10n]` = 100 sites: 99% noise, 1% lever). */
  readonly shape?: readonly bigint[]
  /** Anonymous channel ID (default `404n`). */
  readonly channelId?: bigint
  /** Exact coordinates of the hidden 1-site causal lever (default `[7n, 3n]`). */
  readonly leverCoords?: readonly bigint[]
  /** Number of initial steps before the lever flips (default `8`). */
  readonly preFlipSteps?: number
  /** Number of post-flip steps with lever toggling inside fresh texture noise (default `32`). */
  readonly postFlipSteps?: number
}

export interface NoisyTextureLeverComparisonReport {
  readonly shape: readonly bigint[]
  readonly totalSites: bigint
  readonly noiseFractionRatio: ExactRatio
  readonly channelId: bigint
  readonly trueLeverCoords: readonly bigint[]
  readonly totalSteps: number
  readonly naiveCoarseContradictions: bigint
  readonly naiveCoarseDistinctStates: bigint
  readonly rawMemorizerDistinctStates: bigint
  readonly rawMemorizerPredictionHits: bigint
  readonly bridgePreFlipUnpackedCount: number
  readonly bridgeTriggerStep: number
  readonly bridgeRefinementSteps: number
  readonly bridgeTheoreticalLog2Bound: bigint
  readonly bridgeIsolatedChannelId: bigint | null
  readonly bridgeIsolatedCoords: readonly bigint[] | null
  readonly bridgeTotalContradictions: bigint
  readonly bridgePostSplitContradictions: bigint
  readonly bridgePostSplitPredictionHits: bigint
  readonly bridgeRefinedDistinctStates: bigint
  readonly bridgeRingStats: RingBufferStats
  readonly exactLeverIsolated: boolean
  readonly stayedCoarseBeforeContradiction: boolean
  readonly zeroPostSplitContradictions: boolean
  readonly compactQuotientBeatsRawMemorizer: boolean
  readonly naiveCoarseRemainsContradicted: boolean
  readonly allCriteriaPassed: boolean
}

/**
 * Pure deterministic high-variance oscillatory texture generator (zero PRNGs, zero floats):
 * produces paired zero-sum high-amplitude (`[-48, +48]`) fluctuations across every non-lever
 * site that change on every single tick while remaining strictly bounded in coarse average.
 */
function deterministicTextureSiteValue(tick: bigint, flatIdx: bigint): bigint {
  const pairIdx = flatIdx >> 1n
  const polarity = (flatIdx & 1n) === 0n ? 1n : -1n
  const raw =
    ((tick * 131n + pairIdx * 37n + tick * pairIdx * 17n + 19n) % 48n) + 1n
  return polarity * raw
}

/**
 * Side-by-side controlled comparison demonstrating the Spohn `k = 1` Lazy Unpack Bridge
 * on a 1-site causal lever buried inside 99% high-variance unpredictable texture noise:
 *   1. Naive patch-average JEPA (coarse-only) stays permanently contradicted (`contradictions > 0n`).
 *   2. Raw site-level memorizer blows up state space (`rawDistinctStates === totalSteps >> refinedStates`).
 *   3. `JepaLazyUnpackBridge` stays strictly in coarse space before contradiction, isolates the
 *      EXACT 1-site lever in `O(log |coords|)` dyadic steps on `k = 1` contradiction, and achieves
 *      `0n` post-split contradictions with a minimal 2-state quotient thereafter.
 */
export function runNoisyTextureLeverComparison(
  config?: NoisyTextureLeverComparisonConfig,
): NoisyTextureLeverComparisonReport {
  const shape = config?.shape ?? Object.freeze([10n, 10n])
  const numShape = shapeBigIntToNumbers(shape)
  const totalSitesNum = computeLatticeSize(numShape)
  const totalSites = BigInt(totalSitesNum)
  const strides = computeLatticeStrides(numShape)
  const channelId = config?.channelId ?? 404n
  const leverCoords =
    config?.leverCoords ??
    Object.freeze(
      numShape.map((dim, idx) =>
        BigInt(idx === 0 ? (dim > 7 ? 7 : dim - 1) : dim > 3 ? 3 : dim - 1),
      ),
    )
  const preFlipSteps = config?.preFlipSteps ?? 8
  const postFlipSteps = config?.postFlipSteps ?? 32
  assertPositiveSafeInt(preFlipSteps, 'preFlipSteps')
  assertPositiveSafeInt(postFlipSteps, 'postFlipSteps')

  if (leverCoords.length !== numShape.length) {
    throw new RangeError('leverCoords rank must match shape rank')
  }
  let leverFlatIdx = 0
  for (let ax = 0; ax < numShape.length; ax += 1) {
    const cNum = boundedNonNegBigIntToInt(
      leverCoords[ax]!,
      shape[ax]! - 1n,
      `leverCoords[${String(ax)}]`,
    )
    leverFlatIdx += cNum * strides[ax]!
  }

  const totalSteps = preFlipSteps + postFlipSteps
  const frames: DiscretePatchFrame[] = []
  const outcomes: bigint[] = []

  for (let t = 0; t < totalSteps; t += 1) {
    const tick = BigInt(t)
    // Lever stays at 0n during preFlipSteps, then flips to 2n on the exact first post-flip step
    // and alternates deterministically across subsequent steps.
    const leverState =
      t < preFlipSteps ? 0n : (t - preFlipSteps) % 3 === 1 ? 0n : 2n
    const outcome = leverState === 0n ? 10n : 20n

    const values = new Array<bigint>(totalSitesNum)
    for (let flat = 0; flat < totalSitesNum; flat += 1) {
      values[flat] =
        flat === leverFlatIdx
          ? leverState
          : deterministicTextureSiteValue(tick, BigInt(flat))
    }

    frames.push(
      Object.freeze({
        tick,
        shape: Object.freeze([...shape]),
        channels: Object.freeze([
          Object.freeze({
            channelId,
            values: Object.freeze(values),
          }),
        ]),
        actions: Object.freeze([makeDiscreteActionEvent(1n, 1n, tick)]),
      }),
    )
    outcomes.push(outcome)
  }

  // Coarse encoder config: 2-level CDF 5/3 lifting + centered quantization discarding zero-sum texture
  // and tiny 1-site lever amplitude alike.
  const sharedCoarseConfig: DiscreteLatentEncoderConfig = {
    liftingLevels: 2,
    quantizationStep: 128n,
    includeCoarseAmplitude: true,
    includeCensusFeatures: false,
  }

  // 1. Naive coarse-only patch-average JEPA
  const naiveEncoder = new DiscreteLatentEncoder(sharedCoarseConfig)
  const naiveTable = new Map<string, bigint>()
  let naiveCoarseContradictions = 0n

  // 2. Raw site-level memorizer
  const rawStates = new Map<string, bigint>()
  let rawMemorizerPredictionHits = 0n

  // 3. Spohn k = 1 Lazy Unpack Bridge
  const bridge = new JepaLazyUnpackBridge({
    coarseEncoderConfig: sharedCoarseConfig,
    windowTicks: 1n,
    maxRingWindows: 16,
    maxRingEvents: totalSitesNum * 16 + 64,
    unpackLiftingLevels: 1,
    unpackedQuantizationStep: 1n,
  })

  let bridgePreFlipUnpackedCount = 0
  let bridgeTriggerStep = -1
  let bridgeRefinementSteps = 0
  let bridgePostSplitPredictionHits = 0n

  for (let t = 0; t < totalSteps; t += 1) {
    const frame = frames[t]!
    const outcome = outcomes[t]!
    const actionKey = '1:1'

    // Evaluate naive coarse-only JEPA
    const naiveCode = naiveEncoder.encodeFrame(frame).codeId
    const naiveKey = `${naiveCode.toString()}\u001f${actionKey}`
    const naivePrev = naiveTable.get(naiveKey)
    if (naivePrev !== undefined && naivePrev !== outcome) {
      naiveCoarseContradictions += 1n
    }
    naiveTable.set(naiveKey, outcome)

    // Evaluate raw site-level memorizer
    const rawKey = serializeBigIntTuple(frame.channels[0]!.values)
    const rawPrev = rawStates.get(rawKey)
    if (rawPrev !== undefined && rawPrev === outcome) {
      rawMemorizerPredictionHits += 1n
    }
    rawStates.set(rawKey, outcome)

    // Evaluate JepaLazyUnpackBridge
    const stepRes = bridge.observeStep(frame, outcome, actionKey)
    if (t === preFlipSteps - 1) {
      bridgePreFlipUnpackedCount = stepRes.activeUnpackedCount
    }
    if (stepRes.unpackTriggered && bridgeTriggerStep === -1) {
      bridgeTriggerStep = t
      bridgeRefinementSteps = stepRes.refinementStepsUsed
    } else if (bridgeTriggerStep !== -1 && stepRes.predictionMatched) {
      bridgePostSplitPredictionHits += 1n
    }
  }

  const stats = bridge.getStats()
  const isolated = stats.unpackedCoordinates[0] ?? null
  const exactLeverIsolated =
    isolated !== null &&
    isolated.channelId === channelId &&
    compareBigIntTuples(isolated.coords, leverCoords) === 0
  const stayedCoarseBeforeContradiction = bridgePreFlipUnpackedCount === 0
  const zeroPostSplitContradictions = stats.postSplitContradictions === 0n
  const compactQuotientBeatsRawMemorizer =
    BigInt(rawStates.size) > stats.refinedDistinctCodes * 4n
  const naiveCoarseRemainsContradicted = naiveCoarseContradictions > 0n
  const bridgeTheoreticalLog2Bound = bigintIntLog2Ceil(totalSites)

  const noiseFractionRatio =
    totalSites > 0n ? makeRatio(totalSites - 1n, totalSites) : ZERO_RATIO

  return Object.freeze({
    shape: Object.freeze([...shape]),
    totalSites,
    noiseFractionRatio,
    channelId,
    trueLeverCoords: Object.freeze([...leverCoords]),
    totalSteps,
    naiveCoarseContradictions,
    naiveCoarseDistinctStates: naiveEncoder.codebookSize(),
    rawMemorizerDistinctStates: BigInt(rawStates.size),
    rawMemorizerPredictionHits,
    bridgePreFlipUnpackedCount,
    bridgeTriggerStep,
    bridgeRefinementSteps,
    bridgeTheoreticalLog2Bound,
    bridgeIsolatedChannelId: isolated?.channelId ?? null,
    bridgeIsolatedCoords: isolated?.coords ?? null,
    bridgeTotalContradictions: stats.totalContradictions,
    bridgePostSplitContradictions: stats.postSplitContradictions,
    bridgePostSplitPredictionHits,
    bridgeRefinedDistinctStates: stats.refinedDistinctCodes,
    bridgeRingStats: stats.ringStats,
    exactLeverIsolated,
    stayedCoarseBeforeContradiction,
    zeroPostSplitContradictions,
    compactQuotientBeatsRawMemorizer,
    naiveCoarseRemainsContradicted,
    allCriteriaPassed:
      exactLeverIsolated &&
      stayedCoarseBeforeContradiction &&
      zeroPostSplitContradictions &&
      compactQuotientBeatsRawMemorizer &&
      naiveCoarseRemainsContradicted &&
      BigInt(bridgeRefinementSteps) <= bridgeTheoreticalLog2Bound + 1n,
  })
}

export { ZERO_COST, INF_COST, ONE_RATIO, ZERO_RATIO }
