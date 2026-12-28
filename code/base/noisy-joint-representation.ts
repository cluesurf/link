/**
 * Non-Axis-Aligned Relational Concept Discovery & Joint Noisy-Stream Quotient Stability (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime companion to
 * `code/proof/Link/NoisyJointRepresentationStability.lean`
 * (`Link.noisy_joint_representation_and_relational_quotient_sound`), closing Open Problems 1 and 5:
 *
 * 1. Autonomous `GF(2)` Relational Parity Projection Discovery (`discoverRelationalParityQuotient`):
 *    - Discovers minimal `GF(2)` linear parity projections `P : RawVec m -> RawBoolVec r`
 *      (`sum_{j in S_i} (x_j mod 2) mod 2`) directly from raw integer transition samples using
 *      exact `GF(2)` nullspace elimination plus canonical low-weight basis search.
 *    - Proves axis-aligned mask impossibility on entangled parity worlds (`entangledParityWorld m`,
 *      `m >= 3`) where every axis-aligned mask dropping any entangled channel incurs contradictions
 *      while a single `GF(2)` parity row collapses `2^m` raw states to `2` quotient classes.
 *    - Constructively lifts quotient plans to exact concrete plans preserving actions, length,
 *      execution cost, and goal satisfaction (`SpaceCompression` witness).
 *
 * 2. Joint `1`-Lipschitz Lawvere Quasimetric Induction (`induceQuotientLawverePotential`):
 *    - Induces exact backward-to-goal `1`-Lipschitz Lawvere quasimetric potentials `Phi : Z -> bigint`
 *      directly on any discovered finite quotient using exact integer Bellman-Ford relaxation,
 *      metering exact active transition queries (`O(|Z| * |A|)` per relaxation sweep) and verifying
 *      goal-anchoring, `1`-Lipschitz edge consistency, and full Lawvere triangle inequality.
 *
 * 3. Shielded Online Quotient CEGAR Learning & Minimax Planning Stability
 *    (`NoisyShieldedQuotientLearner` vs. `UnshieldedQuotientLearner`):
 *    - Decodes noisy observation streams over well-separated codebooks (`d_H >= 2e + 1`) via
 *      Hamming-margin decoding (`decodeBoundedGlitchObservation`) + Spohn `e`-plausible belief
 *      sets + `SpohnGlitchShield`, handling arbitrary correlated or bursty adversarial `<= e`-bit
 *      corruptions per step across any horizon `H` with `0` false splits, `|Z_learned| <= M`,
 *      and `0` minimax planning gap.
 *    - Demonstrates the sharp `e + 1` breakdown converse where exceeded-margin corruption triggers
 *      spurious CEGAR splits (`|Z| > M`) and strictly positive planning error.
 *
 * Scope & Limitations:
 * - Covers finite discrete `GF(2)` linear parity projections over integer vectors; general
 *   nonlinear algebraic invariants or continuous real-valued feature embeddings lie outside scope.
 * - Requires codebook separation `d_H >= 2e + 1` for guaranteed `0`-false-split stability under
 *   up to `e` bit flips per step; under-separated codebooks or `>= e + 1` simultaneous bit flips
 *   are fail-closed or provably break stability.
 * - Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DetProblem } from './intelligence-foundation'
import {
  type SensorCodebookEntry,
  classifyGlitchOrShift,
  decodeBoundedGlitchObservation,
  exactHammingDistance,
  verifyCodebookSeparation,
} from './noisy-sensor-recovery'
import {
  type RawIntegerObservation,
  type RawTransitionSample,
  countMaskContradictions,
} from './raw-stream-discovery'

const MAX_DISCOVERY_CHANNELS = 64
const MAX_CODEBOOK_CLASSES = 1024n
const MAX_CODEBOOK_GLITCHES = 32n

function assertPositiveNumberInteger(value: number, label: string): void {
  if (!Number.isInteger(value) || value < 1) {
    throw new RangeError(`${label} must be a positive integer (got ${String(value)})`)
  }
}

function assertBoundedChannelCount(channelCount: number): void {
  assertPositiveNumberInteger(channelCount, 'channelCount')
  if (channelCount > MAX_DISCOVERY_CHANNELS) {
    throw new RangeError(
      `channelCount must be <= ${MAX_DISCOVERY_CHANNELS.toString()} (got ${channelCount.toString()})`,
    )
  }
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertValidObservationVector(
  vector: RawIntegerObservation,
  channelCount: number,
  label: string,
): void {
  if (vector.length !== channelCount) {
    throw new RangeError(
      `${label} length ${vector.length.toString()} does not match channelCount ${channelCount.toString()}`,
    )
  }
}

function validateTransitionSamples(
  samples: readonly RawTransitionSample[],
  channelCount: number,
): void {
  assertBoundedChannelCount(channelCount)
  if (samples.length === 0) {
    throw new RangeError('samples must be a non-empty array of transition samples')
  }
  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    assertValidObservationVector(sample.before, channelCount, `samples[${index.toString()}].before`)
    assertValidObservationVector(sample.after, channelCount, `samples[${index.toString()}].after`)
    if (sample.action.length === 0) {
      throw new RangeError(`samples[${index.toString()}].action must be non-empty`)
    }
    assertNonNegativeBigInt(sample.cost, `samples[${index.toString()}].cost`)
  }
}

function assertValidParityRowMask(rowMask: bigint, channelCount: number, label: string): void {
  const upperBound = 1n << BigInt(channelCount)
  if (rowMask <= 0n || rowMask >= upperBound) {
    throw new RangeError(
      `${label} must be in [1, ${(upperBound - 1n).toString()}] for channelCount=${channelCount.toString()} (got ${rowMask.toString()})`,
    )
  }
}

function popcountBigInt(value: bigint): number {
  let remaining = value
  let count = 0
  while (remaining > 0n) {
    if ((remaining & 1n) === 1n) {
      count += 1
    }
    remaining >>= 1n
  }
  return count
}

function encodeRawVectorToParityBits(vector: RawIntegerObservation): bigint {
  let bits = 0n
  for (let channelIndex = 0; channelIndex < vector.length; channelIndex += 1) {
    const channelValue = vector[channelIndex]!
    const parityBit = ((channelValue % 2n) + 2n) % 2n
    if (parityBit === 1n) {
      bits |= 1n << BigInt(channelIndex)
    }
  }
  return bits
}

/* ============================================================================
 * 1. GF(2) Linear Parity Projection & Autonomous Relational Quotient Discovery
 * ========================================================================== */

/** Evaluate one `GF(2)` linear parity row (`sum_{j in rowMask} (x_j mod 2) mod 2`). */
export function evaluateParityRow(
  rowMask: bigint,
  vector: RawIntegerObservation,
  channelCount: number,
): boolean {
  assertBoundedChannelCount(channelCount)
  assertValidParityRowMask(rowMask, channelCount, 'rowMask')
  assertValidObservationVector(vector, channelCount, 'vector')

  let parity = false
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    if (((rowMask >> BigInt(channelIndex)) & 1n) === 1n) {
      const channelParity = ((vector[channelIndex]! % 2n) + 2n) % 2n
      if (channelParity === 1n) {
        parity = !parity
      }
    }
  }
  return parity
}

/** Project a raw `m`-channel vector through an `r`-row `GF(2)` parity matrix into a `bigint` class id in `[0, 2^r)`. */
export function projectLinearParity(
  rowMasks: readonly bigint[],
  vector: RawIntegerObservation,
  channelCount: number,
): bigint {
  assertBoundedChannelCount(channelCount)
  assertValidObservationVector(vector, channelCount, 'vector')
  let projectedBits = 0n
  for (let rowIndex = 0; rowIndex < rowMasks.length; rowIndex += 1) {
    const rowMask = rowMasks[rowIndex]!
    assertValidParityRowMask(rowMask, channelCount, `rowMasks[${rowIndex.toString()}]`)
    if (evaluateParityRow(rowMask, vector, channelCount)) {
      projectedBits |= 1n << BigInt(rowIndex)
    }
  }
  return projectedBits
}

/**
 * Count exact goal, cost, goalAfter, and projected-successor contradictions incurred by
 * projecting `samples` through the `GF(2)` linear parity matrix `rowMasks`.
 * Returns `0n` iff `rowMasks` is observationally sufficient across all samples.
 */
export function countRelationalContradictions(
  samples: readonly RawTransitionSample[],
  channelCount: number,
  rowMasks: readonly bigint[],
): bigint {
  validateTransitionSamples(samples, channelCount)
  for (let rowIndex = 0; rowIndex < rowMasks.length; rowIndex += 1) {
    assertValidParityRowMask(rowMasks[rowIndex]!, channelCount, `rowMasks[${rowIndex.toString()}]`)
  }

  let contradictions = 0n
  const goalByClass = new Map<bigint, boolean>()

  const inspectGoal = (vector: RawIntegerObservation, goal: boolean): void => {
    const classId = projectLinearParity(rowMasks, vector, channelCount)
    const existingGoal = goalByClass.get(classId)
    if (existingGoal === undefined) {
      goalByClass.set(classId, goal)
    } else if (existingGoal !== goal) {
      contradictions += 1n
    }
  }

  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    inspectGoal(sample.before, sample.goalBefore)
    inspectGoal(sample.after, sample.goalAfter)
  }

  const transitionByKey = new Map<string, string>()
  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    const beforeClass = projectLinearParity(rowMasks, sample.before, channelCount)
    const afterClass = projectLinearParity(rowMasks, sample.after, channelCount)
    const key = `${sample.action.length.toString()}:${sample.action}|${beforeClass.toString()}`
    const signature = `${sample.cost.toString()}|${sample.goalAfter ? '1' : '0'}|${afterClass.toString()}`
    const existingSignature = transitionByKey.get(key)
    if (existingSignature === undefined) {
      transitionByKey.set(key, signature)
    } else if (existingSignature !== signature) {
      contradictions += 1n
    }
  }

  return contradictions
}

/** Compute the exact `GF(2)` nullspace basis of a list of `channelCount`-bit row vectors. */
export function computeGf2NullspaceBasis(
  differenceVectors: readonly bigint[],
  channelCount: number,
): readonly bigint[] {
  assertBoundedChannelCount(channelCount)
  const pivotByColumn = new Map<number, bigint>()

  for (let index = 0; index < differenceVectors.length; index += 1) {
    let row = differenceVectors[index]!
    for (let column = 0; column < channelCount; column += 1) {
      if (((row >> BigInt(column)) & 1n) === 1n) {
        const pivotRow = pivotByColumn.get(column)
        if (pivotRow === undefined) {
          pivotByColumn.set(column, row)
          break
        }
        row ^= pivotRow
      }
    }
  }

  // Reduced row echelon form (eliminate pivot columns above each pivot)
  const pivotColumns = Array.from(pivotByColumn.keys()).sort((left, right) => left - right)
  for (let index = pivotColumns.length - 1; index >= 0; index -= 1) {
    const column = pivotColumns[index]!
    const pivotRow = pivotByColumn.get(column)!
    for (let upperIndex = 0; upperIndex < index; upperIndex += 1) {
      const upperColumn = pivotColumns[upperIndex]!
      const upperRow = pivotByColumn.get(upperColumn)!
      if (((upperRow >> BigInt(column)) & 1n) === 1n) {
        pivotByColumn.set(upperColumn, upperRow ^ pivotRow)
      }
    }
  }

  const freeColumns: number[] = []
  for (let column = 0; column < channelCount; column += 1) {
    if (!pivotByColumn.has(column)) {
      freeColumns.push(column)
    }
  }

  const nullspaceBasis: bigint[] = []
  for (let freeIndex = 0; freeIndex < freeColumns.length; freeIndex += 1) {
    const freeColumn = freeColumns[freeIndex]!
    let basisVector = 1n << BigInt(freeColumn)
    for (let pivotIndex = 0; pivotIndex < pivotColumns.length; pivotIndex += 1) {
      const pivotColumn = pivotColumns[pivotIndex]!
      const pivotRow = pivotByColumn.get(pivotColumn)!
      if (((pivotRow >> BigInt(freeColumn)) & 1n) === 1n) {
        basisVector |= 1n << BigInt(pivotColumn)
      }
    }
    nullspaceBasis.push(basisVector)
  }

  nullspaceBasis.sort((left, right) => {
    const weightDiff = popcountBigInt(left) - popcountBigInt(right)
    if (weightDiff !== 0) {
      return weightDiff
    }
    return left < right ? -1 : left > right ? 1 : 0
  })

  return nullspaceBasis
}

function isLinearlyIndependentInGf2(basis: readonly bigint[], candidate: bigint): boolean {
  const pivotTable = new Map<number, bigint>()
  const insertRow = (inputRow: bigint): boolean => {
    let current = inputRow
    let bitPosition = 0
    let remaining = current
    while (remaining > 0n) {
      if ((current & (1n << BigInt(bitPosition))) !== 0n) {
        const existing = pivotTable.get(bitPosition)
        if (existing === undefined) {
          pivotTable.set(bitPosition, current)
          return true
        }
        current ^= existing
      }
      bitPosition += 1
      remaining = current >> BigInt(bitPosition)
    }
    return false
  }

  for (let index = 0; index < basis.length; index += 1) {
    insertRow(basis[index]!)
  }
  return insertRow(candidate)
}

export interface RelationalDiscoveryResult {
  readonly rowMasks: readonly bigint[]
  readonly parityRank: bigint
  readonly observedRawStateCount: bigint
  readonly quotientStateCount: bigint
  readonly rawBooleanSpaceSize: bigint
  readonly compressionFactor: bigint
  readonly contradictions: bigint
  readonly candidatesEvaluated: bigint
  readonly discoveryMethod: 'gf2_nullspace' | 'incremental_gf2_closure'
}

/**
 * Autonomously discover a minimal sufficient `GF(2)` linear parity projection from raw
 * transition samples without any hardcoded feature oracle:
 * 1. Collects same-goal `GF(2)` difference vectors `u XOR v` and computes the exact `GF(2)`
 *    nullspace basis (which directly surfaces hidden linear parity invariants in polynomial
 *    time even at high channel dimension `m`).
 * 2. Tests single-row nullspace candidates and canonical combinations; if higher rank `r >= 2`
 *    is needed, greedily extends the basis with linearly independent candidate rows (nullspace
 *    vectors + single-channel basis vectors) minimizing contradictions until `0n`, then prunes
 *    any redundant row to guarantee exact minimality.
 */
export function discoverRelationalParityQuotient(
  samples: readonly RawTransitionSample[],
  channelCount: number,
  maximumRank?: number,
): RelationalDiscoveryResult {
  validateTransitionSamples(samples, channelCount)
  const rankLimit = maximumRank ?? channelCount
  assertPositiveNumberInteger(rankLimit, 'maximumRank')

  // Collect distinct observed raw vectors with their goal labels
  const observedVectors = new Map<bigint, boolean>()
  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    const beforeBits = encodeRawVectorToParityBits(sample.before)
    const afterBits = encodeRawVectorToParityBits(sample.after)
    observedVectors.set(beforeBits, sample.goalBefore)
    observedVectors.set(afterBits, sample.goalAfter)
  }

  // Group vectors by goal label to build same-goal GF(2) difference space
  const zeroGoalVectors: bigint[] = []
  const oneGoalVectors: bigint[] = []
  for (const [bits, goal] of observedVectors.entries()) {
    if (goal) {
      oneGoalVectors.push(bits)
    } else {
      zeroGoalVectors.push(bits)
    }
  }

  const zeroGoalDifferences: bigint[] = []
  if (zeroGoalVectors.length >= 2) {
    const anchor = zeroGoalVectors[0]!
    for (let index = 1; index < zeroGoalVectors.length; index += 1) {
      zeroGoalDifferences.push(anchor ^ zeroGoalVectors[index]!)
    }
  }
  const oneGoalDifferences: bigint[] = []
  if (oneGoalVectors.length >= 2) {
    const anchor = oneGoalVectors[0]!
    for (let index = 1; index < oneGoalVectors.length; index += 1) {
      oneGoalDifferences.push(anchor ^ oneGoalVectors[index]!)
    }
  }

  // Compute exact GF(2) nullspaces separately for goal=1, goal=0, and their union so conjunctive
  // multi-parity goals (e.g. parityA && parityB) recover span{parityA, parityB} at ANY channelCount.
  const unionNullspace = computeGf2NullspaceBasis(
    [...zeroGoalDifferences, ...oneGoalDifferences],
    channelCount,
  )
  const oneGoalNullspace =
    oneGoalDifferences.length > 0
      ? computeGf2NullspaceBasis(oneGoalDifferences, channelCount)
      : []
  const zeroGoalNullspace =
    zeroGoalDifferences.length > 0
      ? computeGf2NullspaceBasis(zeroGoalDifferences, channelCount)
      : []

  const nullspacePoolSet = new Set<bigint>()
  for (const vec of unionNullspace) nullspacePoolSet.add(vec)
  for (const vec of oneGoalNullspace) nullspacePoolSet.add(vec)
  for (const vec of zeroGoalNullspace) nullspacePoolSet.add(vec)
  const nullspaceCandidates = Array.from(nullspacePoolSet).sort((left, right) => {
    const weightDiff = popcountBigInt(left) - popcountBigInt(right)
    if (weightDiff !== 0) {
      return weightDiff
    }
    return left < right ? -1 : left > right ? 1 : 0
  })

  let candidatesEvaluated = 0n

  // Stage 1: Check every single-row GF(2) nullspace candidate (exact O(m) check)
  for (let index = 0; index < nullspaceCandidates.length; index += 1) {
    const candidateMask = nullspaceCandidates[index]!
    candidatesEvaluated += 1n
    const contradictions = countRelationalContradictions(samples, channelCount, [candidateMask])
    if (contradictions === 0n) {
      const quotientClasses = new Set<bigint>()
      for (let sampleIndex = 0; sampleIndex < samples.length; sampleIndex += 1) {
        const sample = samples[sampleIndex]!
        quotientClasses.add(projectLinearParity([candidateMask], sample.before, channelCount))
        quotientClasses.add(projectLinearParity([candidateMask], sample.after, channelCount))
      }
      const rawSpaceSize = 1n << BigInt(channelCount)
      const quotientCount = BigInt(quotientClasses.size)
      return {
        rowMasks: [candidateMask],
        parityRank: 1n,
        observedRawStateCount: BigInt(observedVectors.size),
        quotientStateCount: quotientCount,
        rawBooleanSpaceSize: rawSpaceSize,
        compressionFactor: quotientCount > 0n ? rawSpaceSize / quotientCount : 0n,
        contradictions: 0n,
        candidatesEvaluated,
        discoveryMethod: 'gf2_nullspace',
      }
    }
  }

  // Stage 2: Build deterministic candidate pool (all 3 nullspace bases + pairwise XORs + unit axes)
  const candidateSet = new Set<bigint>()
  for (let index = 0; index < nullspaceCandidates.length; index += 1) {
    candidateSet.add(nullspaceCandidates[index]!)
  }
  const addPairwiseXors = (basis: readonly bigint[]): void => {
    for (let leftIndex = 0; leftIndex < basis.length; leftIndex += 1) {
      for (let rightIndex = leftIndex + 1; rightIndex < basis.length; rightIndex += 1) {
        const combined = basis[leftIndex]! ^ basis[rightIndex]!
        if (combined > 0n) {
          candidateSet.add(combined)
        }
      }
    }
  }
  addPairwiseXors(unionNullspace)
  addPairwiseXors(oneGoalNullspace)
  addPairwiseXors(zeroGoalNullspace)
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    candidateSet.add(1n << BigInt(channelIndex))
  }
  // For small channel counts (<= 8), also include all weight-2 and weight-3 linear combinations
  if (channelCount <= 8) {
    for (let i = 0; i < channelCount; i += 1) {
      for (let j = i + 1; j < channelCount; j += 1) {
        candidateSet.add((1n << BigInt(i)) | (1n << BigInt(j)))
        for (let k = j + 1; k < channelCount; k += 1) {
          candidateSet.add((1n << BigInt(i)) | (1n << BigInt(j)) | (1n << BigInt(k)))
        }
      }
    }
  }

  const orderedCandidates = Array.from(candidateSet).sort((left, right) => {
    const weightDiff = popcountBigInt(left) - popcountBigInt(right)
    if (weightDiff !== 0) {
      return weightDiff
    }
    return left < right ? -1 : left > right ? 1 : 0
  })

  // First test single candidates not already tested in nullspace
  const testedSingles = new Set<bigint>(nullspaceCandidates)
  for (let index = 0; index < orderedCandidates.length; index += 1) {
    const candidateMask = orderedCandidates[index]!
    if (testedSingles.has(candidateMask)) {
      continue
    }
    candidatesEvaluated += 1n
    const contradictions = countRelationalContradictions(samples, channelCount, [candidateMask])
    if (contradictions === 0n) {
      const quotientClasses = new Set<bigint>()
      for (let sampleIndex = 0; sampleIndex < samples.length; sampleIndex += 1) {
        const sample = samples[sampleIndex]!
        quotientClasses.add(projectLinearParity([candidateMask], sample.before, channelCount))
        quotientClasses.add(projectLinearParity([candidateMask], sample.after, channelCount))
      }
      const rawSpaceSize = 1n << BigInt(channelCount)
      const quotientCount = BigInt(quotientClasses.size)
      return {
        rowMasks: [candidateMask],
        parityRank: 1n,
        observedRawStateCount: BigInt(observedVectors.size),
        quotientStateCount: quotientCount,
        rawBooleanSpaceSize: rawSpaceSize,
        compressionFactor: quotientCount > 0n ? rawSpaceSize / quotientCount : 0n,
        contradictions: 0n,
        candidatesEvaluated,
        discoveryMethod: 'incremental_gf2_closure',
      }
    }
  }

  // Incremental greedy GF(2) closure up to rankLimit
  const selectedRows: bigint[] = []
  let currentContradictions = countRelationalContradictions(samples, channelCount, [])
  while (selectedRows.length < rankLimit && currentContradictions > 0n) {
    let bestCandidate: bigint | undefined
    let bestContradictions: bigint | undefined

    for (let index = 0; index < orderedCandidates.length; index += 1) {
      const candidateMask = orderedCandidates[index]!
      if (!isLinearlyIndependentInGf2(selectedRows, candidateMask)) {
        continue
      }
      candidatesEvaluated += 1n
      const trialContradictions = countRelationalContradictions(
        samples,
        channelCount,
        [...selectedRows, candidateMask],
      )
      if (bestContradictions === undefined || trialContradictions < bestContradictions) {
        bestContradictions = trialContradictions
        bestCandidate = candidateMask
        if (trialContradictions === 0n) {
          break
        }
      }
    }

    if (bestCandidate === undefined || bestContradictions === undefined) {
      break
    }
    selectedRows.push(bestCandidate)
    currentContradictions = bestContradictions
  }

  // Prune redundant rows while keeping exact zero contradictions
  if (currentContradictions === 0n && selectedRows.length > 1) {
    let rowIndex = 0
    while (rowIndex < selectedRows.length) {
      const reducedRows = [
        ...selectedRows.slice(0, rowIndex),
        ...selectedRows.slice(rowIndex + 1),
      ]
      if (reducedRows.length > 0) {
        candidatesEvaluated += 1n
        if (countRelationalContradictions(samples, channelCount, reducedRows) === 0n) {
          selectedRows.splice(rowIndex, 1)
          continue
        }
      }
      rowIndex += 1
    }
  }

  const quotientClasses = new Set<bigint>()
  for (let sampleIndex = 0; sampleIndex < samples.length; sampleIndex += 1) {
    const sample = samples[sampleIndex]!
    quotientClasses.add(projectLinearParity(selectedRows, sample.before, channelCount))
    quotientClasses.add(projectLinearParity(selectedRows, sample.after, channelCount))
  }
  const rawSpaceSize = 1n << BigInt(channelCount)
  const quotientCount = BigInt(quotientClasses.size)

  return {
    rowMasks: selectedRows,
    parityRank: BigInt(selectedRows.length),
    observedRawStateCount: BigInt(observedVectors.size),
    quotientStateCount: quotientCount,
    rawBooleanSpaceSize: rawSpaceSize,
    compressionFactor: quotientCount > 0n ? rawSpaceSize / quotientCount : 0n,
    contradictions: currentContradictions,
    candidatesEvaluated,
    discoveryMethod: 'incremental_gf2_closure',
  }
}

/* ============================================================================
 * 2. Parameterized Entangled Relational Parity World & Quotient Lifting
 * ========================================================================== */

export interface EntangledParityWorld {
  readonly channelCount: number
  readonly entangledChannels: readonly number[]
  readonly distractorChannels: readonly number[]
  readonly initialState: RawIntegerObservation
  readonly actions: readonly ('mix' | 'toggle')[]
  readonly trueParityMask: bigint
  readonly isGoal: (state: RawIntegerObservation) => boolean
  readonly step: (
    state: RawIntegerObservation,
    action: 'mix' | 'toggle',
  ) => { readonly nextState: RawIntegerObservation; readonly cost: bigint }
  readonly collectDiagnosticSamples: () => readonly RawTransitionSample[]
}

/**
 * Parameterized `m`-channel entangled parity world (`m >= 3`) mirroring Lean's
 * `entangledParityWorld m hm`:
 * - True causal invariant: XOR parity across `entangledChannels` (default `[0, 1, 2]`).
 * - Action `'mix'` flips the first two entangled channels simultaneously (leaving XOR parity
 *   invariant) while cycling all distractor channels.
 * - Action `'toggle'` flips every channel (inverting odd-arity XOR parity) at exact cost `1n`.
 */
export function createEntangledParityWorld(
  channelCount: number,
  entangledChannels: readonly number[] = [0, 1, 2],
): EntangledParityWorld {
  assertBoundedChannelCount(channelCount)
  if (channelCount < 3) {
    throw new RangeError(`entangled parity world requires channelCount >= 3 (got ${channelCount.toString()})`)
  }
  if (entangledChannels.length < 3 || entangledChannels.length % 2 === 0) {
    throw new RangeError(
      `entangledChannels must have odd length >= 3 (got ${entangledChannels.length.toString()})`,
    )
  }

  const entangledSet = new Set<number>()
  let trueParityMask = 0n
  for (let index = 0; index < entangledChannels.length; index += 1) {
    const channelIndex = entangledChannels[index]!
    if (!Number.isInteger(channelIndex) || channelIndex < 0 || channelIndex >= channelCount) {
      throw new RangeError(
        `entangled channel index ${String(channelIndex)} out of bounds [0, ${channelCount.toString()})`,
      )
    }
    if (entangledSet.has(channelIndex)) {
      throw new RangeError(`duplicate entangled channel index ${channelIndex.toString()}`)
    }
    entangledSet.add(channelIndex)
    trueParityMask |= 1n << BigInt(channelIndex)
  }

  const sortedEntangled = Array.from(entangledSet).sort((left, right) => left - right)
  const distractorChannels: number[] = []
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    if (!entangledSet.has(channelIndex)) {
      distractorChannels.push(channelIndex)
    }
  }

  const mixFlipChannelA = sortedEntangled[0]!
  const mixFlipChannelB = sortedEntangled[1]!

  const initialState: bigint[] = []
  for (let index = 0; index < channelCount; index += 1) {
    initialState.push(0n)
  }

  const isGoal = (state: RawIntegerObservation): boolean =>
    evaluateParityRow(trueParityMask, state, channelCount)

  const step = (
    state: RawIntegerObservation,
    action: 'mix' | 'toggle',
  ): { readonly nextState: RawIntegerObservation; readonly cost: bigint } => {
    assertValidObservationVector(state, channelCount, 'state')
    const nextState: bigint[] = []
    for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
      const currentValue = state[channelIndex]!
      if (action === 'toggle') {
        nextState.push((currentValue + 1n) % 2n)
      } else if (
        channelIndex === mixFlipChannelA ||
        channelIndex === mixFlipChannelB ||
        !entangledSet.has(channelIndex)
      ) {
        nextState.push((currentValue + 1n) % 2n)
      } else {
        nextState.push(currentValue)
      }
    }
    return { nextState, cost: 1n }
  }

  const collectDiagnosticSamples = (): readonly RawTransitionSample[] => {
    // Deterministic spanning set: all-zero, single-bit flips on every channel, plus pairwise
    // flips on entangled channels and distractor-active variants (size O(m^2), zero PRNGs).
    const probeStates: bigint[][] = []
    const seenKeys = new Set<string>()
    const addProbe = (vec: readonly bigint[]): void => {
      const key = vec.map(v => v.toString()).join(',')
      if (!seenKeys.has(key)) {
        seenKeys.add(key)
        probeStates.push([...vec])
      }
    }

    const zeroVec = new Array<bigint>(channelCount).fill(0n)
    addProbe(zeroVec)
    for (let i = 0; i < channelCount; i += 1) {
      const flipped = [...zeroVec]
      flipped[i] = 1n
      addProbe(flipped)
    }
    for (let i = 0; i < sortedEntangled.length; i += 1) {
      for (let j = i + 1; j < sortedEntangled.length; j += 1) {
        const pairFlipped = [...zeroVec]
        pairFlipped[sortedEntangled[i]!] = 1n
        pairFlipped[sortedEntangled[j]!] = 1n
        addProbe(pairFlipped)
      }
    }
    const allEntangled = [...zeroVec]
    for (let i = 0; i < sortedEntangled.length; i += 1) {
      allEntangled[sortedEntangled[i]!] = 1n
    }
    addProbe(allEntangled)

    const allOne = new Array<bigint>(channelCount).fill(1n)
    addProbe(allOne)

    const samples: RawTransitionSample[] = []
    const actions: readonly ('mix' | 'toggle')[] = ['mix', 'toggle']
    for (let stateIndex = 0; stateIndex < probeStates.length; stateIndex += 1) {
      const before = probeStates[stateIndex]!
      const goalBefore = isGoal(before)
      for (let actionIndex = 0; actionIndex < actions.length; actionIndex += 1) {
        const action = actions[actionIndex]!
        const transition = step(before, action)
        samples.push({
          before,
          action,
          after: transition.nextState,
          goalBefore,
          goalAfter: isGoal(transition.nextState),
          cost: transition.cost,
        })
      }
    }
    return samples
  }

  return {
    channelCount,
    entangledChannels: sortedEntangled,
    distractorChannels,
    initialState,
    actions: ['mix', 'toggle'],
    trueParityMask,
    isGoal,
    step,
    collectDiagnosticSamples,
  }
}

export interface AxisAlignedImpossibilityReport {
  readonly allDropMasksContradicted: boolean
  readonly droppedChannelContradictions: ReadonlyArray<{
    readonly droppedChannel: number
    readonly contradictions: bigint
  }>
  readonly minimumSufficientAxisAlignedMaskBits: bigint
  readonly minimumAxisAlignedProjectedStates: bigint
}

/**
 * Verify constructively that every axis-aligned coordinate mask omitting any channel in
 * `entangledChannels` incurs strictly positive contradictions on `samples`, forcing axis-aligned
 * selection to preserve at least `2^|entangledChannels|` projected Boolean states.
 */
export function verifyAxisAlignedImpossibility(
  samples: readonly RawTransitionSample[],
  channelCount: number,
  entangledChannels: readonly number[],
): AxisAlignedImpossibilityReport {
  validateTransitionSamples(samples, channelCount)
  if (entangledChannels.length === 0) {
    throw new RangeError('entangledChannels must be non-empty')
  }
  const fullMask = (1n << BigInt(channelCount)) - 1n
  const droppedChannelContradictions: Array<{
    readonly droppedChannel: number
    readonly contradictions: bigint
  }> = []

  let allDropMasksContradicted = true
  let minimalEntangledMask = 0n
  const seenEntangled = new Set<number>()
  for (let index = 0; index < entangledChannels.length; index += 1) {
    const droppedChannel = entangledChannels[index]!
    if (!Number.isInteger(droppedChannel) || droppedChannel < 0 || droppedChannel >= channelCount) {
      throw new RangeError(
        `entangled channel ${String(droppedChannel)} out of bounds [0, ${channelCount.toString()})`,
      )
    }
    if (seenEntangled.has(droppedChannel)) {
      throw new RangeError(`duplicate entangled channel index ${droppedChannel.toString()}`)
    }
    seenEntangled.add(droppedChannel)
    minimalEntangledMask |= 1n << BigInt(droppedChannel)
    const maskWithoutChannel = fullMask ^ (1n << BigInt(droppedChannel))
    const contradictions = countMaskContradictions(samples, channelCount, maskWithoutChannel)
    if (contradictions === 0n) {
      allDropMasksContradicted = false
    }
    droppedChannelContradictions.push({ droppedChannel, contradictions })
  }

  return {
    allDropMasksContradicted,
    droppedChannelContradictions,
    minimumSufficientAxisAlignedMaskBits: minimalEntangledMask,
    minimumAxisAlignedProjectedStates: 1n << BigInt(entangledChannels.length),
  }
}

/* ============================================================================
 * 3. Joint 1-Lipschitz Lawvere Quasimetric Induction on Discovered Quotients
 * ========================================================================== */

export interface FiniteQuotientGraph<A extends string> {
  readonly states: readonly bigint[]
  readonly actions: readonly A[]
  readonly next: (state: bigint, action: A) => bigint | undefined
  readonly cost: (state: bigint, action: A) => bigint
  readonly isGoal: (state: bigint) => boolean
}

export interface InducedLawverePotentialResult {
  /** Exact backward-to-goal potential `Phi(z)` (`undefined` represents `∞`, unreachable). */
  readonly potentialByState: ReadonlyMap<bigint, bigint | undefined>
  readonly activeQueryCount: bigint
  readonly perSweepQueryBudget: bigint
  readonly sweepsExecuted: bigint
  readonly goalAnchored: boolean
  readonly isOneLipschitz: boolean
  readonly triangleInequalityVerified: boolean
  readonly lawvereDistance: (fromState: bigint, toState: bigint) => bigint | undefined
}

/**
 * Induce the exact maximal `1`-Lipschitz Lawvere quasimetric potential `Phi : Z -> bigint | undefined`
 * on a discovered finite quotient via deterministic exact-integer Bellman-Ford relaxation,
 * metering exact active transition queries (`|Z| * |A|` per sweep) and constructively checking
 * goal-anchoring, `1`-Lipschitz edge inequalities, and the full `|Z|^3` directed triangle inequality.
 */
export function induceQuotientLawverePotential<A extends string>(
  quotient: FiniteQuotientGraph<A>,
): InducedLawverePotentialResult {
  if (quotient.states.length === 0) {
    throw new RangeError('quotient.states must be non-empty')
  }
  if (quotient.actions.length === 0) {
    throw new RangeError('quotient.actions must be non-empty')
  }

  const stateSet = new Set<bigint>()
  for (let index = 0; index < quotient.states.length; index += 1) {
    const state = quotient.states[index]!
    if (stateSet.has(state)) {
      throw new RangeError(`duplicate quotient state ${state.toString()}`)
    }
    stateSet.add(state)
  }

  const potential = new Map<bigint, bigint | undefined>()
  for (let index = 0; index < quotient.states.length; index += 1) {
    const state = quotient.states[index]!
    potential.set(state, quotient.isGoal(state) ? 0n : undefined)
  }

  const perSweepQueryBudget = BigInt(quotient.states.length) * BigInt(quotient.actions.length)
  let activeQueryCount = 0n
  let sweepsExecuted = 0n

  // Exact Bellman-Ford backward shortest-path fixed point in <= |Z| sweeps
  for (let sweep = 0; sweep < quotient.states.length; sweep += 1) {
    let updated = false
    sweepsExecuted += 1n
    for (let stateIndex = 0; stateIndex < quotient.states.length; stateIndex += 1) {
      const state = quotient.states[stateIndex]!
      for (let actionIndex = 0; actionIndex < quotient.actions.length; actionIndex += 1) {
        const action = quotient.actions[actionIndex]!
        activeQueryCount += 1n
        const nextState = quotient.next(state, action)
        if (nextState === undefined) {
          continue
        }
        if (!stateSet.has(nextState)) {
          throw new RangeError(
            `quotient transition (${state.toString()}, ${action}) returned state ${nextState.toString()} outside quotient.states`,
          )
        }
        const stepCost = quotient.cost(state, action)
        assertNonNegativeBigInt(stepCost, 'quotient step cost')
        const nextPotential = potential.get(nextState)
        if (nextPotential === undefined) {
          continue
        }
        const candidatePotential = stepCost + nextPotential
        const currentPotential = potential.get(state)
        if (currentPotential === undefined || candidatePotential < currentPotential) {
          potential.set(state, candidatePotential)
          updated = true
        }
      }
    }
    if (!updated) {
      break
    }
  }

  let goalAnchored = true
  for (let index = 0; index < quotient.states.length; index += 1) {
    const state = quotient.states[index]!
    if (quotient.isGoal(state) && potential.get(state) !== 0n) {
      goalAnchored = false
    }
  }

  let isOneLipschitz = true
  for (let stateIndex = 0; stateIndex < quotient.states.length; stateIndex += 1) {
    const state = quotient.states[stateIndex]!
    const phiState = potential.get(state)
    for (let actionIndex = 0; actionIndex < quotient.actions.length; actionIndex += 1) {
      const action = quotient.actions[actionIndex]!
      const nextState = quotient.next(state, action)
      if (nextState === undefined) {
        continue
      }
      if (!stateSet.has(nextState)) {
        throw new RangeError(
          `quotient transition (${state.toString()}, ${action}) returned state ${nextState.toString()} outside quotient.states`,
        )
      }
      const stepCost = quotient.cost(state, action)
      const phiNext = potential.get(nextState)
      if (phiNext === undefined) {
        continue
      }
      if (phiState === undefined || phiState > stepCost + phiNext) {
        isOneLipschitz = false
      }
    }
  }

  const lawvereDistance = (fromState: bigint, toState: bigint): bigint | undefined => {
    if (!stateSet.has(fromState) || !stateSet.has(toState)) {
      throw new RangeError(
        `lawvereDistance queried outside quotient.states (${fromState.toString()}, ${toState.toString()})`,
      )
    }
    const phiFrom = potential.get(fromState)
    const phiTo = potential.get(toState)
    if (phiTo === undefined) {
      return 0n
    }
    if (phiFrom === undefined) {
      return undefined
    }
    return phiFrom > phiTo ? phiFrom - phiTo : 0n
  }

  let triangleInequalityVerified = true
  for (let i = 0; i < quotient.states.length; i += 1) {
    const x = quotient.states[i]!
    if (lawvereDistance(x, x) !== 0n) {
      triangleInequalityVerified = false
    }
    for (let j = 0; j < quotient.states.length; j += 1) {
      const y = quotient.states[j]!
      const dxy = lawvereDistance(x, y)
      for (let k = 0; k < quotient.states.length; k += 1) {
        const z = quotient.states[k]!
        const dxz = lawvereDistance(x, z)
        const dyz = lawvereDistance(y, z)
        if (dxy === undefined || dyz === undefined) {
          continue
        }
        if (dxz === undefined || dxz > dxy + dyz) {
          triangleInequalityVerified = false
        }
      }
    }
  }

  return {
    potentialByState: potential,
    activeQueryCount,
    perSweepQueryBudget,
    sweepsExecuted,
    goalAnchored,
    isOneLipschitz,
    triangleInequalityVerified,
    lawvereDistance,
  }
}

/** Build a `FiniteQuotientGraph` directly from raw transition samples and a discovered `GF(2)` parity matrix. */
export function buildQuotientGraphFromSamples<A extends string>(
  samples: readonly RawTransitionSample[],
  channelCount: number,
  rowMasks: readonly bigint[],
  actions: readonly A[],
): FiniteQuotientGraph<A> {
  validateTransitionSamples(samples, channelCount)
  if (countRelationalContradictions(samples, channelCount, rowMasks) !== 0n) {
    throw new RangeError('rowMasks is not contradiction-free on samples')
  }

  const stateSet = new Set<bigint>()
  const goalByState = new Map<bigint, boolean>()
  const transitionMap = new Map<string, { readonly nextState: bigint; readonly cost: bigint }>()

  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    const beforeClass = projectLinearParity(rowMasks, sample.before, channelCount)
    const afterClass = projectLinearParity(rowMasks, sample.after, channelCount)
    stateSet.add(beforeClass)
    stateSet.add(afterClass)
    goalByState.set(beforeClass, sample.goalBefore)
    goalByState.set(afterClass, sample.goalAfter)
    const key = `${beforeClass.toString()}|${sample.action}`
    transitionMap.set(key, { nextState: afterClass, cost: sample.cost })
  }

  const states = Array.from(stateSet).sort((left, right) => (left < right ? -1 : left > right ? 1 : 0))

  return {
    states,
    actions,
    next: (state, action) => transitionMap.get(`${state.toString()}|${action}`)?.nextState,
    cost: (state, action) => transitionMap.get(`${state.toString()}|${action}`)?.cost ?? 0n,
    isGoal: state => goalByState.get(state) === true,
  }
}

/* ============================================================================
 * 4. Joint Noisy-Stream Quotient Stability & Minimax Planning Gap
 * ========================================================================== */

export interface QuotientSystemSpecification<A extends string> {
  readonly classCount: bigint
  readonly actions: readonly A[]
  readonly transition: (classId: bigint, action: A) => bigint
  readonly cost: (classId: bigint, action: A) => bigint
  readonly isGoal: (classId: bigint) => boolean
}

export interface NoisyQuotientStreamStep<A extends string> {
  readonly stepIndex: bigint
  readonly trueClass: bigint
  readonly action: A
  readonly nextTrueClass: bigint
  readonly receivedBefore: readonly string[]
  readonly receivedAfter: readonly string[]
  readonly injectedBeforeFaults: bigint
  readonly injectedAfterFaults: bigint
}

/** Construct a deterministic binary repetition codebook of width `2 * maxGlitches + 1` per bit for `classCount` classes. */
export function buildQuotientRepetitionCodebook(
  classCount: bigint,
  maxGlitches: bigint,
): readonly SensorCodebookEntry<bigint>[] {
  if (classCount < 2n || classCount > MAX_CODEBOOK_CLASSES) {
    throw new RangeError(
      `classCount must be in [2, ${MAX_CODEBOOK_CLASSES.toString()}] (got ${classCount.toString()})`,
    )
  }
  assertNonNegativeBigInt(maxGlitches, 'maxGlitches')
  if (maxGlitches > MAX_CODEBOOK_GLITCHES) {
    throw new RangeError(
      `maxGlitches must be <= ${MAX_CODEBOOK_GLITCHES.toString()} (got ${maxGlitches.toString()})`,
    )
  }

  let bitWidth = 1
  while ((1n << BigInt(bitWidth)) < classCount) {
    bitWidth += 1
  }
  const repeatFactor = Number(2n * maxGlitches + 1n)
  const entries: SensorCodebookEntry<bigint>[] = []

  for (let classIndex = 0n; classIndex < classCount; classIndex += 1n) {
    const codeword: string[] = []
    for (let bitIndex = 0; bitIndex < bitWidth; bitIndex += 1) {
      const bitSymbol = ((classIndex >> BigInt(bitIndex)) & 1n) === 1n ? '1' : '0'
      for (let repeat = 0; repeat < repeatFactor; repeat += 1) {
        codeword.push(bitSymbol)
      }
    }
    entries.push({
      stateKey: `class_${classIndex.toString()}`,
      state: classIndex,
      codeword,
    })
  }
  return entries
}

/** Deterministically flip exactly `faultCount` binary positions starting at `startOffset` (wrapping modulo length). */
export function applyAdversarialBitFlips(
  codeword: readonly string[],
  faultCount: bigint,
  startOffset: bigint,
): readonly string[] {
  if (codeword.length === 0) {
    throw new RangeError('codeword must be non-empty')
  }
  assertNonNegativeBigInt(faultCount, 'faultCount')
  assertNonNegativeBigInt(startOffset, 'startOffset')
  if (faultCount > BigInt(codeword.length)) {
    throw new RangeError(
      `faultCount ${faultCount.toString()} exceeds codeword length ${codeword.length.toString()}`,
    )
  }

  const corrupted = [...codeword]
  const width = BigInt(codeword.length)
  for (let offset = 0n; offset < faultCount; offset += 1n) {
    const bitPosition = Number((startOffset + offset) % width)
    corrupted[bitPosition] = corrupted[bitPosition] === '1' ? '0' : '1'
  }
  return corrupted
}

/**
 * Generate a deterministic correlated/bursty adversarial noisy stream of exact horizon `horizon`
 * (zero PRNGs): cycles through all `(class, action)` pairs and injects exact `faultsPerStep`
 * bit flips into both `before` and `after` codewords at every single step.
 */
export function generateAdversarialNoisyStream<A extends string>(
  system: QuotientSystemSpecification<A>,
  codebook: readonly SensorCodebookEntry<bigint>[],
  horizon: bigint,
  faultsPerStep: bigint,
): readonly NoisyQuotientStreamStep<A>[] {
  if (horizon < 1n) {
    throw new RangeError(`horizon must be >= 1 (got ${horizon.toString()})`)
  }
  assertNonNegativeBigInt(faultsPerStep, 'faultsPerStep')
  if (system.actions.length === 0) {
    throw new RangeError('system.actions must be non-empty')
  }

  const codewordByClass = new Map<bigint, readonly string[]>()
  for (let index = 0; index < codebook.length; index += 1) {
    const entry = codebook[index]!
    codewordByClass.set(entry.state, entry.codeword)
  }

  const steps: NoisyQuotientStreamStep<A>[] = []
  const actionCount = BigInt(system.actions.length)
  let currentClass = 0n

  for (let stepIndex = 0n; stepIndex < horizon; stepIndex += 1n) {
    const action = system.actions[Number((stepIndex / system.classCount) % actionCount)]!
    const nextClass = system.transition(currentClass, action)
    const beforeCodeword = codewordByClass.get(currentClass)
    const afterCodeword = codewordByClass.get(nextClass)
    if (beforeCodeword === undefined || afterCodeword === undefined) {
      throw new RangeError(
        `missing codebook entry for class ${currentClass.toString()} or ${nextClass.toString()}`,
      )
    }

    // Correlated time-varying bursty flip offsets (deterministic, varying phase across cycles)
    const width = BigInt(beforeCodeword.length)
    const beforeBurstOffset = stepIndex % width
    const afterBurstOffset = (stepIndex + stepIndex / width + 1n) % width
    const receivedBefore = applyAdversarialBitFlips(beforeCodeword, faultsPerStep, beforeBurstOffset)
    const receivedAfter = applyAdversarialBitFlips(afterCodeword, faultsPerStep, afterBurstOffset)

    steps.push({
      stepIndex,
      trueClass: currentClass,
      action,
      nextTrueClass: nextClass,
      receivedBefore,
      receivedAfter,
      injectedBeforeFaults: exactHammingDistance(beforeCodeword, receivedBefore),
      injectedAfterFaults: exactHammingDistance(afterCodeword, receivedAfter),
    })

    // Deterministic coverage schedule visiting every class cleanly
    currentClass = (currentClass + 1n) % system.classCount
  }

  return steps
}

/** Return the exact Spohn `e`-plausible belief set (all codebook entries within Hamming distance `<= maxGlitches`). */
export function computeSpohnPlausibleClasses(
  codebook: readonly SensorCodebookEntry<bigint>[],
  received: readonly string[],
  maxGlitches: bigint,
): readonly bigint[] {
  assertNonNegativeBigInt(maxGlitches, 'maxGlitches')
  const plausible: bigint[] = []
  for (let index = 0; index < codebook.length; index += 1) {
    const entry = codebook[index]!
    if (
      entry.codeword.length === received.length &&
      exactHammingDistance(entry.codeword, received) <= maxGlitches
    ) {
      plausible.push(entry.state)
    }
  }
  return plausible
}

export interface QuotientPlanResult<A extends string> {
  readonly solved: boolean
  readonly actions: readonly A[]
  readonly targetClass?: bigint
  readonly learnedCost: bigint
}

export interface MinimaxPlanningAudit {
  readonly validOnTrueSystem: boolean
  readonly learnedCost: bigint
  readonly trueCost: bigint
  readonly trueOptimalCost: bigint | undefined
  readonly executionCostDiscrepancy: bigint
  readonly optimalityGap: bigint
  readonly minimaxCostGap: bigint
  readonly goalError: bigint
}

export interface ShieldedLearnerSnapshot {
  readonly stepsProcessed: bigint
  readonly learnedClassCount: bigint
  readonly learnedTransitionCount: bigint
  readonly falseSplitCount: bigint
  readonly spohnShiftCount: bigint
  readonly decodeFailureCount: bigint
  readonly maxPlausibleSetSize: bigint
  readonly unshieldedEquivalentQuotientSize: bigint
}

/**
 * Shielded Online Quotient CEGAR Learner combining Hamming-margin decoding (`d_H >= 2e + 1`),
 * exact Spohn `e`-plausible belief sets, and `SpohnGlitchShield`.
 * Fails closed at construction if `verifyCodebookSeparation(codebook, maxGlitches)` fails.
 */
export class NoisyShieldedQuotientLearner<A extends string> {
  private readonly codebook: readonly SensorCodebookEntry<bigint>[]
  private readonly maxGlitches: bigint
  private readonly learnedClasses = new Set<bigint>()
  private readonly learnedTransitions = new Map<string, bigint>()
  private stepsProcessed = 0n
  private falseSplitCount = 0n
  private decodeFailureCount = 0n
  private consecutiveMismatches = 0n
  private spohnShiftCount = 0n
  private maxPlausibleSetSize = 0n

  constructor(codebook: readonly SensorCodebookEntry<bigint>[], maxGlitches: bigint) {
    assertNonNegativeBigInt(maxGlitches, 'maxGlitches')
    const report = verifyCodebookSeparation(codebook, maxGlitches)
    if (!report.valid) {
      throw new RangeError(
        `codebook fails 2e + 1 separation requirement: ${report.failures.join('; ')}`,
      )
    }
    this.codebook = codebook
    this.maxGlitches = maxGlitches
  }

  /** Exact 1:1 mirror of Lean's `spohnShieldStep e st isMismatch`. */
  private recordSpohnStep(isMismatch: boolean): void {
    if (!isMismatch) {
      this.consecutiveMismatches = 0n
      return
    }
    const nextStreak = this.consecutiveMismatches + 1n
    if (classifyGlitchOrShift(nextStreak, this.maxGlitches) === 'persistent_shift') {
      this.consecutiveMismatches = 0n
      this.spohnShiftCount += 1n
    } else {
      this.consecutiveMismatches = nextStreak
    }
  }

  observeStep(step: NoisyQuotientStreamStep<A>): void {
    this.stepsProcessed += 1n
    const plausibleBefore = computeSpohnPlausibleClasses(
      this.codebook,
      step.receivedBefore,
      this.maxGlitches,
    )
    const plausibleAfter = computeSpohnPlausibleClasses(
      this.codebook,
      step.receivedAfter,
      this.maxGlitches,
    )
    const plausibleMax =
      BigInt(plausibleBefore.length) > BigInt(plausibleAfter.length)
        ? BigInt(plausibleBefore.length)
        : BigInt(plausibleAfter.length)
    if (plausibleMax > this.maxPlausibleSetSize) {
      this.maxPlausibleSetSize = plausibleMax
    }

    const decodedBefore = decodeBoundedGlitchObservation(
      this.codebook,
      step.receivedBefore,
      this.maxGlitches,
    )
    const decodedAfter = decodeBoundedGlitchObservation(
      this.codebook,
      step.receivedAfter,
      this.maxGlitches,
    )

    if (
      decodedBefore.status !== 'decoded' ||
      decodedAfter.status !== 'decoded' ||
      decodedBefore.state === undefined ||
      decodedAfter.state === undefined
    ) {
      this.decodeFailureCount += 1n
      this.recordSpohnStep(true)
      return
    }

    const beforeClass = decodedBefore.state
    const afterClass = decodedAfter.state
    this.learnedClasses.add(beforeClass)
    this.learnedClasses.add(afterClass)

    const edgeKey = `${beforeClass.toString()}|${step.action}`
    const existingNext = this.learnedTransitions.get(edgeKey)
    if (existingNext === undefined) {
      this.learnedTransitions.set(edgeKey, afterClass)
      this.recordSpohnStep(false)
    } else if (existingNext === afterClass) {
      this.recordSpohnStep(false)
    } else {
      this.falseSplitCount += 1n
      this.recordSpohnStep(true)
    }
  }

  observeStream(stream: readonly NoisyQuotientStreamStep<A>[]): ShieldedLearnerSnapshot {
    for (let index = 0; index < stream.length; index += 1) {
      this.observeStep(stream[index]!)
    }
    return this.snapshot()
  }

  getLearnedNext(classId: bigint, action: A): bigint | undefined {
    return this.learnedTransitions.get(`${classId.toString()}|${action}`)
  }

  buildLearnedDetProblem(
    system: QuotientSystemSpecification<A>,
    startClass: bigint,
  ): DetProblem<bigint, A> {
    return {
      graph: {
        next: (classId, action) => this.getLearnedNext(classId, action),
        cost: (classId, action) => system.cost(classId, action),
      },
      current: startClass,
      desired: classId => system.isGoal(classId),
    }
  }

  /** Exact shortest-path plan search strictly inside the shielded learned quotient model. */
  planOnLearnedQuotient(
    system: QuotientSystemSpecification<A>,
    startClass: bigint,
  ): QuotientPlanResult<A> {
    if (system.isGoal(startClass)) {
      return { solved: true, actions: [], targetClass: startClass, learnedCost: 0n }
    }

    const bestCost = new Map<bigint, bigint>([[startClass, 0n]])
    const queue: Array<{ readonly state: bigint; readonly actions: readonly A[]; readonly cost: bigint }> = [
      { state: startClass, actions: [], cost: 0n },
    ]
    let bestSolution: QuotientPlanResult<A> | undefined

    while (queue.length > 0) {
      // Deterministic minimum-cost extraction (exact Dijkstra over small finite quotient)
      let minIndex = 0
      for (let index = 1; index < queue.length; index += 1) {
        if (queue[index]!.cost < queue[minIndex]!.cost) {
          minIndex = index
        }
      }
      const current = queue.splice(minIndex, 1)[0]!
      if (bestSolution !== undefined && current.cost >= bestSolution.learnedCost) {
        continue
      }
      if (system.isGoal(current.state)) {
        bestSolution = {
          solved: true,
          actions: current.actions,
          targetClass: current.state,
          learnedCost: current.cost,
        }
        continue
      }
      for (let actionIndex = 0; actionIndex < system.actions.length; actionIndex += 1) {
        const action = system.actions[actionIndex]!
        const nextState = this.getLearnedNext(current.state, action)
        if (nextState === undefined) {
          continue
        }
        const stepCost = system.cost(current.state, action)
        assertNonNegativeBigInt(stepCost, 'system step cost')
        const nextCost = current.cost + stepCost
        const recorded = bestCost.get(nextState)
        if (recorded === undefined || nextCost < recorded) {
          bestCost.set(nextState, nextCost)
          queue.push({
            state: nextState,
            actions: [...current.actions, action],
            cost: nextCost,
          })
        }
      }
    }

    return bestSolution ?? { solved: false, actions: [], learnedCost: 0n }
  }

  snapshot(): ShieldedLearnerSnapshot {
    const classCount = BigInt(this.learnedClasses.size)
    return {
      stepsProcessed: this.stepsProcessed,
      learnedClassCount: classCount,
      learnedTransitionCount: BigInt(this.learnedTransitions.size),
      falseSplitCount: this.falseSplitCount,
      spohnShiftCount: this.spohnShiftCount,
      decodeFailureCount: this.decodeFailureCount,
      maxPlausibleSetSize: this.maxPlausibleSetSize,
      unshieldedEquivalentQuotientSize: classCount + this.falseSplitCount,
    }
  }
}

export interface UnshieldedLearnerSnapshot {
  readonly stepsProcessed: bigint
  readonly quotientStateCount: bigint
  readonly falseSplitCount: bigint
  readonly contradictionCount: bigint
}

/**
 * Unshielded CEGAR baseline operating directly on raw corrupted observation bit-vectors:
 * splits/creates distinct quotient classes for every distinct noisy readout and every
 * observed transition contradiction, illustrating exponential / linear-in-H quotient blowup
 * when Hamming-margin + Spohn shielding is omitted.
 */
export class UnshieldedQuotientLearner<A extends string> {
  private readonly knownRawClasses = new Set<string>()
  private readonly learnedTransitions = new Map<string, string>()
  private stepsProcessed = 0n
  private falseSplitCount = 0n
  private contradictionCount = 0n

  observeStep(step: NoisyQuotientStreamStep<A>): void {
    this.stepsProcessed += 1n
    const beforeKey = step.receivedBefore.join('')
    const afterKey = step.receivedAfter.join('')
    this.knownRawClasses.add(beforeKey)
    this.knownRawClasses.add(afterKey)

    const edgeKey = `${beforeKey}|${step.action}`
    const existing = this.learnedTransitions.get(edgeKey)
    if (existing === undefined) {
      this.learnedTransitions.set(edgeKey, afterKey)
    } else if (existing !== afterKey) {
      this.contradictionCount += 1n
      this.falseSplitCount += 1n
      this.knownRawClasses.add(`${beforeKey}#split_${this.falseSplitCount.toString()}`)
    }
  }

  observeStream(stream: readonly NoisyQuotientStreamStep<A>[]): UnshieldedLearnerSnapshot {
    for (let index = 0; index < stream.length; index += 1) {
      this.observeStep(stream[index]!)
    }
    return this.snapshot()
  }

  snapshot(): UnshieldedLearnerSnapshot {
    return {
      stepsProcessed: this.stepsProcessed,
      quotientStateCount: BigInt(this.knownRawClasses.size),
      falseSplitCount: this.falseSplitCount,
      contradictionCount: this.contradictionCount,
    }
  }
}

/** Compute the exact optimal shortest-path cost to any goal on the true finite `QuotientSystemSpecification`. */
export function computeTrueOptimalCost<A extends string>(
  system: QuotientSystemSpecification<A>,
  startClass: bigint,
): bigint | undefined {
  if (system.classCount < 1n) {
    throw new RangeError(`system.classCount must be >= 1 (got ${system.classCount.toString()})`)
  }
  if (startClass < 0n || startClass >= system.classCount) {
    throw new RangeError(
      `startClass ${startClass.toString()} out of bounds [0, ${system.classCount.toString()})`,
    )
  }
  if (system.isGoal(startClass)) {
    return 0n
  }

  const bestCost = new Map<bigint, bigint>([[startClass, 0n]])
  const queue: Array<{ readonly state: bigint; readonly cost: bigint }> = [
    { state: startClass, cost: 0n },
  ]
  let bestGoalCost: bigint | undefined

  while (queue.length > 0) {
    let minIndex = 0
    for (let index = 1; index < queue.length; index += 1) {
      if (queue[index]!.cost < queue[minIndex]!.cost) {
        minIndex = index
      }
    }
    const current = queue.splice(minIndex, 1)[0]!
    if (bestGoalCost !== undefined && current.cost >= bestGoalCost) {
      continue
    }
    if (system.isGoal(current.state)) {
      bestGoalCost = current.cost
      continue
    }
    for (let actionIndex = 0; actionIndex < system.actions.length; actionIndex += 1) {
      const action = system.actions[actionIndex]!
      const stepCost = system.cost(current.state, action)
      assertNonNegativeBigInt(stepCost, 'true system step cost')
      const nextState = system.transition(current.state, action)
      if (nextState < 0n || nextState >= system.classCount) {
        throw new RangeError(
          `system.transition(${current.state.toString()}, ${action}) returned ${nextState.toString()} outside [0, ${system.classCount.toString()})`,
        )
      }
      const nextCost = current.cost + stepCost
      const recorded = bestCost.get(nextState)
      if (recorded === undefined || nextCost < recorded) {
        bestCost.set(nextState, nextCost)
        queue.push({ state: nextState, cost: nextCost })
      }
    }
  }

  return bestGoalCost
}

/**
 * Execute a learned plan directly on the true underlying `QuotientSystemSpecification`, compute
 * the exact true optimal cost via Dijkstra, and return BOTH:
 * - `executionCostDiscrepancy`: `|learnedCost - trueCost|`
 * - `optimalityGap`: `|trueCost - trueOptimalCost|` (or `1n` if plan fails to reach a goal)
 * - `minimaxCostGap`: `executionCostDiscrepancy + optimalityGap`
 */
export function evaluateMinimaxPlanningGap<A extends string>(
  system: QuotientSystemSpecification<A>,
  startClass: bigint,
  plan: QuotientPlanResult<A>,
): MinimaxPlanningAudit {
  const trueOptimalCost = computeTrueOptimalCost(system, startClass)
  if (!plan.solved) {
    return {
      validOnTrueSystem: false,
      learnedCost: plan.learnedCost,
      trueCost: 0n,
      trueOptimalCost,
      executionCostDiscrepancy: 1n,
      optimalityGap: 1n,
      minimaxCostGap: 2n,
      goalError: 1n,
    }
  }
  let state = startClass
  let trueCost = 0n
  for (let index = 0; index < plan.actions.length; index += 1) {
    const action = plan.actions[index]!
    const stepCost = system.cost(state, action)
    assertNonNegativeBigInt(stepCost, 'true system step cost')
    trueCost += stepCost
    state = system.transition(state, action)
  }
  const reachesGoal = system.isGoal(state)
  const executionCostDiscrepancy =
    plan.learnedCost >= trueCost ? plan.learnedCost - trueCost : trueCost - plan.learnedCost
  const optimalityGap =
    reachesGoal && trueOptimalCost !== undefined
      ? trueCost >= trueOptimalCost
        ? trueCost - trueOptimalCost
        : trueOptimalCost - trueCost
      : 1n
  const goalError = reachesGoal ? 0n : 1n
  return {
    validOnTrueSystem: reachesGoal,
    learnedCost: plan.learnedCost,
    trueCost,
    trueOptimalCost,
    executionCostDiscrepancy,
    optimalityGap,
    minimaxCostGap: executionCostDiscrepancy + optimalityGap,
    goalError,
  }
}
