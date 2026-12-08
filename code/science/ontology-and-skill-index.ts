/**
 * From-Scratch Ontology & Type-Schema Invention, Closed-Loop Scientific Invariant Discovery,
 * and Sub-Linear Tropical Metric-Tree Skill Indexing / Global Refactoring / Distribution-Shift Eviction
 * for @cluesurf/link.
 *
 * Strictly discrete and 100% deterministic:
 * - Pure integer / `bigint` mathematics only: zero floats, zero `Math.*`, zero PRNGs,
 *   zero wall-clock calls, zero `.localeCompare` calls.
 * - Canonical codepoint tie-breaking everywhere for bit-identical reproducibility.
 *
 * Three Integrated Engines:
 *   1. From-Scratch Ontology & Type-Schema Invention (`induceOntologyFromRawStreams`):
 *      Recovers channel roles (`constant_structure`, `finite_categorical_enum`,
 *      `monotone_counter_or_coord`, `coupled_relational_block`), cyclic modular domains (`mod m`),
 *      exact pairwise permutation equivariance symmetry groups, and exact two-part MDL schema
 *      compression gain directly from untyped discrete integer streams with zero pre-specified schema.
 *   2. Closed-Loop Scientific Theory Discovery Engine (`ScientificInvariantEngine`,
 *      `discoverAndCompileInvariants`, `falsifyInvariantAdversarially`, `compileInvariantPruner`):
 *      Discovers linear conservation laws (via exact rational Gauss-Jordan nullspace over `ExactRatio`),
 *      modular parity laws (`m in {2, 3, 4}`), bitwise XOR parity laws, and monotone Lyapunov potentials
 *      from opaque transition systems; adversarially falsifies overfit conjectures with minimal-depth
 *      counterexamples; performs `k = 1` conditional action/state-guard refinement; and compiles
 *      verified laws into `O(1)` admissible reachability pruners (`INF_COST` without search).
 *   3. Sub-Linear Tropical Metric-Tree Skill Index, Global Refactoring & Distribution-Shift Eviction
 *      (`TropicalSkillIndex`, `refactorSkillLibraryGlobally`, `OnlineSkillEvictor`):
 *      Solves symbolic skill swamping at `|L| = 1,024+` with exact triangle-inequality + tropical
 *      bounding-box pruning (100% bit-identical to linear scan), collapses redundant specialized
 *      skills into single parameterized families via Plotkin anti-unification with certified strict
 *      two-part MDL reduction + full-alphabet Kraft validity + 100% behavioral preservation, and
 *      adapts across non-stationary regime shifts via exact integer recency-weighted Ski-Rental eviction.
 */

import {
  BinaryMinHeap,
  INF_COST,
  KRAFT_DENOM,
  KRAFT_SCALE_BITS,
  KRAFT_STOP_TOKEN,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintDivCeil,
  bigintGcd,
  bigintIntLog2Ceil,
  bigintIntLog2Floor,
  bigintPow,
  eliasGammaBits,
  eliasGammaNonNegBits,
  eliasGammaSignedBits,
  finiteCost,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioLe,
  ratioMul,
  ratioNeg,
  ratioSub,
  type DiscreteCost,
  type ExactRatio,
  type KraftVerificationReport,
} from '../base/minimal-kernel'

// ============================================================================
// 0. Pure-Integer Utilities, Exact Rational Nullspace & Full-Alphabet Kraft
// ============================================================================

export function compareCodepoint(a: string, b: string): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

export function bigintMin(a: bigint, b: bigint): bigint {
  return a <= b ? a : b
}

export function bigintMax(a: bigint, b: bigint): bigint {
  return a >= b ? a : b
}

export function bigintLcm(a: bigint, b: bigint): bigint {
  const xa = bigintAbs(a)
  const xb = bigintAbs(b)
  if (xa === 0n || xb === 0n) {
    return 0n
  }
  return (xa / bigintGcd(xa, xb)) * xb
}

export function bigintMod(value: bigint, modulus: bigint): bigint {
  if (modulus <= 0n) {
    throw new Error(`bigintMod requires positive modulus, received ${modulus.toString()}`)
  }
  const rem = value % modulus
  return rem < 0n ? rem + modulus : rem
}

export function bigintPopcount(mask: bigint): bigint {
  if (mask < 0n) {
    throw new Error(`bigintPopcount requires non-negative mask, received ${mask.toString()}`)
  }
  let v = mask
  let count = 0n
  while (v > 0n) {
    count += v & 1n
    v >>= 1n
  }
  return count
}

export function vectorKey(vec: readonly bigint[]): string {
  let out = ''
  for (let i = 0; i < vec.length; i += 1) {
    if (i > 0) {
      out += ','
    }
    out += (vec[i] ?? 0n).toString()
  }
  return out
}

export function canonicalizeIntegerVector(vec: readonly bigint[]): readonly bigint[] {
  let g = 0n
  let firstNonZeroSign = 0n
  for (let i = 0; i < vec.length; i += 1) {
    const v = vec[i] ?? 0n
    if (v !== 0n) {
      if (firstNonZeroSign === 0n) {
        firstNonZeroSign = v < 0n ? -1n : 1n
      }
      g = g === 0n ? bigintAbs(v) : bigintGcd(g, v)
    }
  }
  if (g === 0n || firstNonZeroSign === 0n) {
    return Object.freeze(vec.map(() => 0n))
  }
  const out: bigint[] = []
  for (let i = 0; i < vec.length; i += 1) {
    const v = vec[i] ?? 0n
    out.push((v / g) * firstNonZeroSign)
  }
  return Object.freeze(out)
}

export function dotProduct(weights: readonly bigint[], state: readonly bigint[]): bigint {
  let sum = 0n
  const len = weights.length < state.length ? weights.length : state.length
  for (let i = 0; i < len; i += 1) {
    sum += (weights[i] ?? 0n) * (state[i] ?? 0n)
  }
  return sum
}

/**
 * Exact full-alphabet Kraft inequality verifier over arbitrary positive integer bit lengths
 * plus an explicit prefix-free stop token `KRAFT_STOP_TOKEN` (`⊥`):
 *   sum_i 2^{-l_i} + 2^{-l_stop} <= 1
 * Computed exactly over Q (zero precision loss even when l_i > 32) and also reported at KRAFT_DENOM.
 */
export function verifyFullAlphabetKraft(
  bitLengths: readonly bigint[],
  stopTokenBits?: bigint,
): KraftVerificationReport {
  const allLengths: bigint[] = []
  let maxLen = 0n
  for (const len of bitLengths) {
    if (len < 1n) {
      throw new Error(`Kraft bit length must be >= 1, received ${len.toString()}`)
    }
    allLengths.push(len)
    if (len > maxLen) {
      maxLen = len
    }
  }
  const effectiveStopBits =
    stopTokenBits !== undefined
      ? stopTokenBits
      : allLengths.length === 0
        ? 1n
        : bigintIntLog2Ceil(BigInt(allLengths.length + 1))
  if (effectiveStopBits < 1n) {
    throw new Error(`Stop token bit length must be >= 1, received ${effectiveStopBits.toString()}`)
  }
  allLengths.push(effectiveStopBits)
  if (effectiveStopBits > maxLen) {
    maxLen = effectiveStopBits
  }

  const commonDen = 1n << maxLen
  let commonNum = 0n
  let scaledSum = 0n
  for (const len of allLengths) {
    commonNum += 1n << (maxLen - len)
    if (len <= KRAFT_SCALE_BITS) {
      scaledSum += 1n << (KRAFT_SCALE_BITS - len)
    } else {
      scaledSum += 1n
    }
  }
  const exactSum = makeRatio(commonNum, commonDen)
  const valid = ratioLe(exactSum, ONE_RATIO)
  return Object.freeze({
    valid,
    scaledSum,
    scaledDenom: KRAFT_DENOM,
    exactSum,
    entryCount: BigInt(bitLengths.length),
    stopTokenBits: effectiveStopBits,
    includesStopToken: true,
  })
}

/**
 * Computes an exact primitive integer basis for the right nullspace { w in Z^dim | M * w = 0 }
 * using exact rational Gauss-Jordan elimination over `ExactRatio` (zero rounding error).
 */
export function computeExactIntegerNullspace(
  rows: readonly (readonly bigint[])[],
  dim: number,
): readonly (readonly bigint[])[] {
  if (dim <= 0) {
    return Object.freeze([])
  }
  if (rows.length === 0) {
    const stdBasis: (readonly bigint[])[] = []
    for (let i = 0; i < dim; i += 1) {
      const vec: bigint[] = Array.from({ length: dim }, (_, j) => (i === j ? 1n : 0n))
      stdBasis.push(Object.freeze(vec))
    }
    return Object.freeze(stdBasis)
  }

  // Deduplicate identical rows deterministically before RREF
  const uniqueRows: (readonly bigint[])[] = []
  const seen = new Set<string>()
  for (const row of rows) {
    const key = vectorKey(row)
    if (!seen.has(key)) {
      seen.add(key)
      uniqueRows.push(row)
    }
  }

  const m = uniqueRows.length
  const mat: ExactRatio[][] = []
  for (let r = 0; r < m; r += 1) {
    const src = uniqueRows[r]!
    const rowOut: ExactRatio[] = []
    for (let c = 0; c < dim; c += 1) {
      rowOut.push(makeRatio(src[c] ?? 0n, 1n))
    }
    mat.push(rowOut)
  }

  const pivotCols: number[] = []
  const isPivotCol = new Set<number>()
  let pivotRow = 0

  for (let col = 0; col < dim && pivotRow < m; col += 1) {
    let found = -1
    for (let r = pivotRow; r < m; r += 1) {
      const cell = mat[r]?.[col]
      if (cell !== undefined && cell.num !== 0n) {
        found = r
        break
      }
    }
    if (found === -1) {
      continue
    }
    if (found !== pivotRow) {
      const tmp = mat[pivotRow]!
      mat[pivotRow] = mat[found]!
      mat[found] = tmp
    }
    const pRow = mat[pivotRow]!
    const pivotVal = pRow[col]!
    for (let c = col; c < dim; c += 1) {
      pRow[c] = ratioDiv(pRow[c]!, pivotVal)
    }
    for (let r = 0; r < m; r += 1) {
      if (r === pivotRow) {
        continue
      }
      const targetRow = mat[r]!
      const factor = targetRow[col]!
      if (factor.num === 0n) {
        continue
      }
      for (let c = col; c < dim; c += 1) {
        targetRow[c] = ratioSub(targetRow[c]!, ratioMul(factor, pRow[c]!))
      }
    }
    pivotCols.push(col)
    isPivotCol.add(col)
    pivotRow += 1
  }

  const basis: (readonly bigint[])[] = []
  for (let freeCol = 0; freeCol < dim; freeCol += 1) {
    if (isPivotCol.has(freeCol)) {
      continue
    }
    const ratVec: ExactRatio[] = Array.from({ length: dim }, () => ZERO_RATIO)
    ratVec[freeCol] = ONE_RATIO
    for (let i = 0; i < pivotCols.length; i += 1) {
      const pCol = pivotCols[i]!
      const entry = mat[i]?.[freeCol] ?? ZERO_RATIO
      ratVec[pCol] = ratioNeg(entry)
    }
    let commonDen = 1n
    for (const rv of ratVec) {
      commonDen = bigintLcm(commonDen, rv.den)
    }
    const intVec: bigint[] = []
    for (const rv of ratVec) {
      intVec.push(rv.num * (commonDen / rv.den))
    }
    const canon = canonicalizeIntegerVector(intVec)
    // Self-verify exact orthogonality against every unique row
    let valid = true
    for (const row of uniqueRows) {
      if (dotProduct(canon, row) !== 0n) {
        valid = false
        break
      }
    }
    if (valid) {
      basis.push(canon)
    }
  }
  return Object.freeze(basis)
}

// ============================================================================
// 1. Engine 1: From-Scratch Ontology & Type-Schema Invention
// ============================================================================

export type ChannelRole =
  | 'constant_structure'
  | 'finite_categorical_enum'
  | 'monotone_counter_or_coord'
  | 'coupled_relational_block'

export type ChannelDomainKind =
  | 'singleton'
  | 'cyclic_modular'
  | 'categorical_enum'
  | 'monotone_counter'
  | 'bounded_coord'
  | 'unbounded_int'

export interface ModularDomainHypothesis {
  readonly channel: number
  readonly modulus: bigint
  readonly offset: bigint
  readonly wraparoundCount: bigint
  readonly maxModularStep: bigint
  readonly linearDeltaBits: bigint
  readonly modularDeltaBits: bigint
  readonly bitsSaved: bigint
}

export interface InducedChannelSchema {
  readonly channel: number
  readonly role: ChannelRole
  readonly domainKind: ChannelDomainKind
  readonly supportSize: bigint
  readonly distinctValues: readonly bigint[]
  readonly minValue: bigint
  readonly maxValue: bigint
  readonly mutationCount: bigint
  readonly positiveStepCount: bigint
  readonly negativeStepCount: bigint
  readonly maxAbsLinearStep: bigint
  readonly modularDomain: ModularDomainHypothesis | null
  readonly blockId: number | null
  readonly symmetryOrbitId: number | null
  readonly eliminatedByBlockLaw: boolean
  readonly encodingMode:
    | 'constant_omitted'
    | 'block_law_reconstructed'
    | 'modular_delta'
    | 'modular_direct'
    | 'enum_direct'
    | 'enum_change_flag'
    | 'monotone_delta'
    | 'signed_delta'
    | 'raw_signed'
  readonly rawFlatBits: bigint
  readonly schemaHeaderBits: bigint
  readonly encodedStreamBits: bigint
}

export interface BlockLinearLaw {
  readonly channels: readonly number[]
  readonly weights: readonly bigint[]
  readonly constantValue: bigint
  readonly eliminatedChannel: number | null
  readonly formula: string
}

export interface CoupledRelationalBlock {
  readonly blockId: number
  readonly channels: readonly number[]
  readonly minPairCoupling: ExactRatio
  readonly maxPairCoupling: ExactRatio
  readonly exactLinearLaws: readonly BlockLinearLaw[]
}

export interface PermutationEquivariancePair {
  readonly channelA: number
  readonly channelB: number
  readonly supportedTransitions: bigint
  readonly commutingWitnesses: bigint
  readonly violations: bigint
  readonly nonTrivialSwaps: bigint
}

export interface InducedSymmetryGroup {
  readonly certifiedTranspositions: readonly PermutationEquivariancePair[]
  readonly orbits: readonly (readonly number[])[]
  readonly groupOrder: bigint
  readonly quotientBitsSavedPerFrame: bigint
}

export interface InducedOntologySchema {
  readonly episodeCount: bigint
  readonly frameCount: bigint
  readonly transitionCount: bigint
  readonly channelCount: number
  readonly channels: readonly InducedChannelSchema[]
  readonly blocks: readonly CoupledRelationalBlock[]
  readonly symmetryGroup: InducedSymmetryGroup
  readonly rawFlatBits: bigint
  readonly schemaHeaderBits: bigint
  readonly encodedStreamBits: bigint
  readonly totalInducedBits: bigint
  readonly compressionGainBits: bigint
  readonly compressionRatio: ExactRatio
  readonly schemaUpgradeAccepted: boolean
  readonly schemaVersion: bigint
}

export interface OntologyInductionOptions {
  /** Maximum distinct support size considered for finite categorical enum classification (default 8). */
  readonly maxEnumCardinality?: bigint
  /** Minimum exact rational co-mutation Jaccard coupling for block clustering (default 1/2). */
  readonly minBlockCoupling?: ExactRatio
  /** Maximum abs step considered a bounded coordinate when support exceeds enum cardinality (default 3). */
  readonly maxBoundedCoordStep?: bigint
  /** Previous schema version counter (default 0n -> emits schemaVersion = 1n when upgraded). */
  readonly priorSchemaVersion?: bigint
}

function signedModularStep(delta: bigint, modulus: bigint): bigint {
  const r = bigintMod(delta, modulus)
  return r * 2n > modulus ? r - modulus : r
}

function bigintFactorial(n: bigint): bigint {
  let acc = 1n
  for (let k = 2n; k <= n; k += 1n) {
    acc *= k
  }
  return acc
}

function detectCyclicModularDomain(
  channel: number,
  values: readonly bigint[],
  deltas: readonly bigint[],
  minVal: bigint,
  maxVal: bigint,
): ModularDomainHypothesis | null {
  const span = maxVal - minVal + 1n
  if (span < 3n || deltas.length === 0) {
    return null
  }
  // Test natural candidate moduli: [minVal..maxVal] with modulus = span, and [0..maxVal] with modulus = maxVal + 1n
  const candidatePairs: { readonly offset: bigint; readonly modulus: bigint }[] = []
  if (minVal === 0n) {
    candidatePairs.push({ offset: 0n, modulus: maxVal + 1n })
  } else {
    candidatePairs.push({ offset: minVal, modulus: span })
    if (minVal > 0n && maxVal + 1n <= span * 2n) {
      candidatePairs.push({ offset: 0n, modulus: maxVal + 1n })
    }
  }

  let best: ModularDomainHypothesis | null = null
  let linearDeltaBits = 0n
  for (const d of deltas) {
    linearDeltaBits += eliasGammaSignedBits(d)
  }

  for (const cand of candidatePairs) {
    const m = cand.modulus
    const offset = cand.offset
    if (m < 3n) {
      continue
    }
    let allInRange = true
    for (const v of values) {
      if (v < offset || v >= offset + m) {
        allInRange = false
        break
      }
    }
    if (!allInRange) {
      continue
    }
    let wrapCount = 0n
    let maxModStep = 0n
    let modDeltaBits = 0n
    for (const d of deltas) {
      const md = signedModularStep(d, m)
      const absLinear = bigintAbs(d)
      const absMod = bigintAbs(md)
      if (absMod < absLinear) {
        wrapCount += 1n
      }
      if (absMod > maxModStep) {
        maxModStep = absMod
      }
      modDeltaBits += eliasGammaSignedBits(md)
    }
    const headerOverhead = 1n + eliasGammaSignedBits(offset) + eliasGammaBits(m)
    const bitsSaved = linearDeltaBits - (modDeltaBits + headerOverhead)
    // Require at least one genuine wraparound, strict modular compression over linear deltas,
    // and bounded modular steps strictly less than half the modulus.
    if (wrapCount >= 1n && bitsSaved > 0n && maxModStep * 2n < m) {
      if (best === null || bitsSaved > best.bitsSaved) {
        best = Object.freeze({
          channel,
          modulus: m,
          offset,
          wraparoundCount: wrapCount,
          maxModularStep: maxModStep,
          linearDeltaBits,
          modularDeltaBits: modDeltaBits,
          bitsSaved,
        })
      }
    }
  }
  return best
}

function discoverPairwiseSymmetries(
  episodes: readonly (readonly (readonly bigint[])[])[],
  dim: number,
  constantMask: readonly boolean[],
  minValues: readonly bigint[],
  maxValues: readonly bigint[],
): InducedSymmetryGroup {
  // Collect deterministic transition relation E and observed source state map
  const transitionMap = new Map<string, Set<string>>()
  const allTransitions: { readonly from: readonly bigint[]; readonly to: readonly bigint[] }[] = []
  const seenEdges = new Set<string>()

  for (const ep of episodes) {
    for (let t = 0; t + 1 < ep.length; t += 1) {
      const from = ep[t]!
      const to = ep[t + 1]!
      const fk = vectorKey(from)
      const tk = vectorKey(to)
      const ek = `${fk}->${tk}`
      if (!seenEdges.has(ek)) {
        seenEdges.add(ek)
        allTransitions.push({ from, to })
      }
      let targets = transitionMap.get(fk)
      if (targets === undefined) {
        targets = new Set<string>()
        transitionMap.set(fk, targets)
      }
      targets.add(tk)
    }
  }

  const swapVec = (vec: readonly bigint[], i: number, j: number): readonly bigint[] => {
    const out = [...vec]
    const vi = out[i] ?? 0n
    const vj = out[j] ?? 0n
    out[i] = vj
    out[j] = vi
    return out
  }

  const certified: PermutationEquivariancePair[] = []
  // Union-Find over channels for symmetry orbits
  const parent: number[] = Array.from({ length: dim }, (_, i) => i)
  const findRoot = (x: number): number => {
    let cur = x
    while (parent[cur] !== cur) {
      cur = parent[cur]!
    }
    return cur
  }
  const unionNodes = (a: number, b: number): void => {
    const ra = findRoot(a)
    const rb = findRoot(b)
    if (ra === rb) {
      return
    }
    if (ra < rb) {
      parent[rb] = ra
    } else {
      parent[ra] = rb
    }
  }

  for (let i = 0; i < dim; i += 1) {
    for (let j = i + 1; j < dim; j += 1) {
      if (constantMask[i] && constantMask[j]) {
        continue
      }
      if (constantMask[i] !== constantMask[j]) {
        continue
      }
      // Require overlapping value spans
      const minI = minValues[i] ?? 0n
      const maxI = maxValues[i] ?? 0n
      const minJ = minValues[j] ?? 0n
      const maxJ = maxValues[j] ?? 0n
      if (maxI < minJ || maxJ < minI) {
        continue
      }

      let supported = 0n
      let commuting = 0n
      let violations = 0n
      let nonTrivial = 0n

      for (const edge of allTransitions) {
        const fromSwapped = swapVec(edge.from, i, j)
        const toSwapped = swapVec(edge.to, i, j)
        const fsk = vectorKey(fromSwapped)
        const tsk = vectorKey(toSwapped)
        if ((edge.from[i] ?? 0n) !== (edge.from[j] ?? 0n) || (edge.to[i] ?? 0n) !== (edge.to[j] ?? 0n)) {
          nonTrivial += 1n
        }
        const swappedTargets = transitionMap.get(fsk)
        if (swappedTargets !== undefined) {
          supported += 1n
          if (swappedTargets.has(tsk)) {
            commuting += 1n
          } else {
            violations += 1n
          }
        }
      }

      // Certify exact permutation equivariance when witnessed on >= 2 supported non-trivial
      // transitions with ZERO equivariance violations.
      if (supported >= 2n && violations === 0n && commuting === supported && nonTrivial >= 1n) {
        certified.push(
          Object.freeze({
            channelA: i,
            channelB: j,
            supportedTransitions: supported,
            commutingWitnesses: commuting,
            violations,
            nonTrivialSwaps: nonTrivial,
          }),
        )
        unionNodes(i, j)
      }
    }
  }

  const orbitBuckets = new Map<number, number[]>()
  for (let c = 0; c < dim; c += 1) {
    const r = findRoot(c)
    let bucket = orbitBuckets.get(r)
    if (bucket === undefined) {
      bucket = []
      orbitBuckets.set(r, bucket)
    }
    bucket.push(c)
  }

  const orbits: (readonly number[])[] = []
  let groupOrder = 1n
  for (const [, members] of [...orbitBuckets.entries()].sort((a, b) => a[0] - b[0])) {
    if (members.length >= 2) {
      members.sort((a, b) => a - b)
      orbits.push(Object.freeze(members))
      groupOrder *= bigintFactorial(BigInt(members.length))
    }
  }
  const quotientBitsSavedPerFrame = groupOrder > 1n ? bigintIntLog2Floor(groupOrder) : 0n

  return Object.freeze({
    certifiedTranspositions: Object.freeze(certified),
    orbits: Object.freeze(orbits),
    groupOrder,
    quotientBitsSavedPerFrame,
  })
}

/**
 * Multi-episode from-scratch ontology & type-schema invention engine.
 * Recovers channel roles, modular domains, coupled relational blocks, block conservation laws,
 * pairwise permutation symmetry groups, and exact two-part MDL compression gain with ZERO
 * pre-specified type schema.
 */
export function induceOntologyFromRawEpisodes(
  episodes: readonly (readonly (readonly bigint[])[])[],
  options: OntologyInductionOptions = {},
): InducedOntologySchema {
  const nonEmptyEpisodes = episodes.filter(ep => ep.length > 0)
  if (nonEmptyEpisodes.length === 0) {
    throw new Error('induceOntologyFromRawEpisodes requires at least one non-empty frame stream')
  }
  const dim = nonEmptyEpisodes[0]![0]!.length
  if (dim === 0) {
    throw new Error('induceOntologyFromRawEpisodes requires frames with at least one channel')
  }
  for (const ep of nonEmptyEpisodes) {
    for (const frame of ep) {
      if (frame.length !== dim) {
        throw new Error(`Inconsistent channel dimension: expected ${dim}, received ${frame.length}`)
      }
    }
  }

  const maxEnumCardinality = options.maxEnumCardinality ?? 8n
  const minBlockCoupling = options.minBlockCoupling ?? makeRatio(1n, 2n)
  const maxBoundedCoordStep = options.maxBoundedCoordStep ?? 3n
  const priorSchemaVersion = options.priorSchemaVersion ?? 0n

  let frameCount = 0n
  let transitionCount = 0n
  const channelValues: bigint[][] = Array.from({ length: dim }, () => [])
  const channelDeltas: bigint[][] = Array.from({ length: dim }, () => [])
  const deltaFrames: (readonly bigint[])[] = []

  for (const ep of nonEmptyEpisodes) {
    frameCount += BigInt(ep.length)
    for (let t = 0; t < ep.length; t += 1) {
      const f = ep[t]!
      for (let c = 0; c < dim; c += 1) {
        channelValues[c]!.push(f[c] ?? 0n)
      }
      if (t + 1 < ep.length) {
        transitionCount += 1n
        const nextF = ep[t + 1]!
        const dRow: bigint[] = []
        for (let c = 0; c < dim; c += 1) {
          const delta = (nextF[c] ?? 0n) - (f[c] ?? 0n)
          channelDeltas[c]!.push(delta)
          dRow.push(delta)
        }
        deltaFrames.push(Object.freeze(dRow))
      }
    }
  }

  // Per-channel exact integer summaries
  const distinctPerChannel: (readonly bigint[])[] = []
  const minValues: bigint[] = []
  const maxValues: bigint[] = []
  const mutationCounts: bigint[] = []
  const positiveSteps: bigint[] = []
  const negativeSteps: bigint[] = []
  const maxAbsSteps: bigint[] = []
  const constantMask: boolean[] = []
  const modularHypotheses: (ModularDomainHypothesis | null)[] = []

  for (let c = 0; c < dim; c += 1) {
    const vals = channelValues[c]!
    const deltas = channelDeltas[c]!
    const uniq = [...new Set(vals)].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
    distinctPerChannel.push(Object.freeze(uniq))
    const minV = uniq[0] ?? 0n
    const maxV = uniq[uniq.length - 1] ?? 0n
    minValues.push(minV)
    maxValues.push(maxV)

    let mut = 0n
    let pos = 0n
    let neg = 0n
    let maxStep = 0n
    for (const d of deltas) {
      if (d !== 0n) {
        mut += 1n
      }
      if (d > 0n) {
        pos += 1n
      } else if (d < 0n) {
        neg += 1n
      }
      const absD = bigintAbs(d)
      if (absD > maxStep) {
        maxStep = absD
      }
    }
    mutationCounts.push(mut)
    positiveSteps.push(pos)
    negativeSteps.push(neg)
    maxAbsSteps.push(maxStep)
    const isConst = uniq.length === 1
    constantMask.push(isConst)
    modularHypotheses.push(isConst ? null : detectCyclicModularDomain(c, vals, deltas, minV, maxV))
  }

  // Discover exact permutation symmetry group across channels
  const symmetryGroup = discoverPairwiseSymmetries(
    nonEmptyEpisodes,
    dim,
    constantMask,
    minValues,
    maxValues,
  )
  const channelToOrbit = new Map<number, number>()
  for (let oid = 0; oid < symmetryGroup.orbits.length; oid += 1) {
    for (const c of symmetryGroup.orbits[oid]!) {
      channelToOrbit.set(c, oid)
    }
  }

  // Build exact co-mutation coupling graph among non-constant channels
  const pairCouplings = new Map<string, ExactRatio>()
  const blockParent: number[] = Array.from({ length: dim }, (_, i) => i)
  const findBlock = (x: number): number => {
    let cur = x
    while (blockParent[cur] !== cur) {
      cur = blockParent[cur]!
    }
    return cur
  }
  const unionBlock = (a: number, b: number): void => {
    const ra = findBlock(a)
    const rb = findBlock(b)
    if (ra === rb) {
      return
    }
    if (ra < rb) {
      blockParent[rb] = ra
    } else {
      blockParent[ra] = rb
    }
  }

  for (let i = 0; i < dim; i += 1) {
    if (constantMask[i]) {
      continue
    }
    for (let j = i + 1; j < dim; j += 1) {
      if (constantMask[j]) {
        continue
      }
      let both = 0n
      let either = 0n
      let exactZeroSum = true
      const di = channelDeltas[i]!
      const dj = channelDeltas[j]!
      for (let t = 0; t < di.length; t += 1) {
        const a = di[t] ?? 0n
        const b = dj[t] ?? 0n
        const aMut = a !== 0n
        const bMut = b !== 0n
        if (aMut && bMut) {
          both += 1n
        }
        if (aMut || bMut) {
          either += 1n
          if (a + b !== 0n) {
            exactZeroSum = false
          }
        }
      }
      const coupling = either === 0n ? ZERO_RATIO : makeRatio(both, either)
      pairCouplings.set(`${i},${j}`, coupling)
      // Link channels when they co-mutate strongly, exchange conserved flow, or are monotone-excluding
      // coupled pairs (skip linking two unrelated deterministic counters that both tick +1 every step!)
      const bothStrictMonotone =
        (positiveSteps[i] === transitionCount && positiveSteps[j] === transitionCount) ||
        (negativeSteps[i] === transitionCount && negativeSteps[j] === transitionCount)
      const isModularI = modularHypotheses[i] !== null
      const isModularJ = modularHypotheses[j] !== null
      const symmetricPair =
        channelToOrbit.has(i) && channelToOrbit.get(i) === channelToOrbit.get(j)
      const strongCoupling =
        both > 0n &&
        !bothStrictMonotone &&
        !(isModularI && isModularJ && !symmetricPair && !exactZeroSum) &&
        (ratioCmp(coupling, minBlockCoupling) >= 0 || exactZeroSum || symmetricPair)
      if (strongCoupling) {
        unionBlock(i, j)
      }
    }
  }

  // Group multi-channel connected components into CoupledRelationalBlocks
  const blockMap = new Map<number, number[]>()
  for (let c = 0; c < dim; c += 1) {
    if (constantMask[c]) {
      continue
    }
    const r = findBlock(c)
    let arr = blockMap.get(r)
    if (arr === undefined) {
      arr = []
      blockMap.set(r, arr)
    }
    arr.push(c)
  }

  const blocks: CoupledRelationalBlock[] = []
  const channelToBlock = new Map<number, number>()
  const eliminatedByLawSet = new Set<number>()
  let blockLawHeaderBits = 0n

  for (const [, members] of [...blockMap.entries()].sort((a, b) => a[0] - b[0])) {
    if (members.length < 2) {
      continue
    }
    members.sort((a, b) => a - b)
    const blockId = blocks.length
    for (const c of members) {
      channelToBlock.set(c, blockId)
    }
    let minC = ONE_RATIO
    let maxC = ZERO_RATIO
    for (let idxA = 0; idxA < members.length; idxA += 1) {
      for (let idxB = idxA + 1; idxB < members.length; idxB += 1) {
        const key = `${members[idxA]!},${members[idxB]!}`
        const ratio = pairCouplings.get(key) ?? ZERO_RATIO
        if (ratioCmp(ratio, minC) < 0) {
          minC = ratio
        }
        if (ratioCmp(ratio, maxC) > 0) {
          maxC = ratio
        }
      }
    }

    // Extract exact integer conservation laws inside this coupled block using exact rational nullspace
    const projectedDeltas: (readonly bigint[])[] = []
    for (const df of deltaFrames) {
      const sub: bigint[] = []
      for (const c of members) {
        sub.push(df[c] ?? 0n)
      }
      projectedDeltas.push(sub)
    }
    const nullBasis = computeExactIntegerNullspace(projectedDeltas, members.length)
    const blockLaws: BlockLinearLaw[] = []
    for (const w of nullBasis) {
      // Verify exact invariance across ALL episodes (same constant across episode initial frames too)
      const firstFrame = nonEmptyEpisodes[0]![0]!
      let constVal = 0n
      for (let k = 0; k < members.length; k += 1) {
        constVal += (w[k] ?? 0n) * (firstFrame[members[k]!] ?? 0n)
      }
      let holdsAcrossAllEpisodes = true
      for (const ep of nonEmptyEpisodes) {
        const initF = ep[0]!
        let val = 0n
        for (let k = 0; k < members.length; k += 1) {
          val += (w[k] ?? 0n) * (initF[members[k]!] ?? 0n)
        }
        if (val !== constVal) {
          holdsAcrossAllEpisodes = false
          break
        }
      }
      if (!holdsAcrossAllEpisodes) {
        continue
      }
      // If any channel in this law has unit weight |w_k| === 1n and is not yet eliminated,
      // that channel can be reconstructed with 0 bits on every frame!
      let elimChan: number | null = null
      for (let k = members.length - 1; k >= 0; k -= 1) {
        const ch = members[k]!
        if (bigintAbs(w[k] ?? 0n) === 1n && !eliminatedByLawSet.has(ch)) {
          elimChan = ch
          eliminatedByLawSet.add(ch)
          break
        }
      }
      const terms: string[] = []
      for (let k = 0; k < members.length; k += 1) {
        const wk = w[k] ?? 0n
        if (wk === 0n) {
          continue
        }
        const ch = members[k]!
        terms.push(wk === 1n ? `c${ch}` : wk === -1n ? `-c${ch}` : `${wk.toString()}*c${ch}`)
      }
      const formula = `${terms.join(' + ')} = ${constVal.toString()}`
      blockLaws.push(
        Object.freeze({
          channels: Object.freeze([...members]),
          weights: w,
          constantValue: constVal,
          eliminatedChannel: elimChan,
          formula,
        }),
      )
      // Account exact prefix-free header bits for this block conservation law
      blockLawHeaderBits += eliasGammaBits(BigInt(members.length))
      for (let k = 0; k < members.length; k += 1) {
        blockLawHeaderBits += eliasGammaNonNegBits(BigInt(members[k]!)) + eliasGammaSignedBits(w[k] ?? 0n)
      }
      blockLawHeaderBits += eliasGammaSignedBits(constVal)
    }

    blocks.push(
      Object.freeze({
        blockId,
        channels: Object.freeze(members),
        minPairCoupling: minC,
        maxPairCoupling: maxC,
        exactLinearLaws: Object.freeze(blockLaws),
      }),
    )
  }

  // Classify each channel and compute exact two-part MDL bit accounting
  const episodeInitialFrames = nonEmptyEpisodes.map(ep => ep[0]!)
  const channelSchemas: InducedChannelSchema[] = []
  let totalRawFlatBits = eliasGammaBits(BigInt(dim)) + eliasGammaBits(frameCount)
  let totalSchemaHeaderBits = eliasGammaBits(BigInt(dim)) + eliasGammaBits(frameCount) + blockLawHeaderBits
  let totalEncodedStreamBits = 0n

  for (let c = 0; c < dim; c += 1) {
    const vals = channelValues[c]!
    const deltas = channelDeltas[c]!
    const uniq = distinctPerChannel[c]!
    const supportSize = BigInt(uniq.length)
    const minV = minValues[c] ?? 0n
    const maxV = maxValues[c] ?? 0n
    const mut = mutationCounts[c] ?? 0n
    const pos = positiveSteps[c] ?? 0n
    const neg = negativeSteps[c] ?? 0n
    const maxStep = maxAbsSteps[c] ?? 0n
    const modHyp = modularHypotheses[c] ?? null
    const blockId = channelToBlock.get(c) ?? null
    const orbitId = channelToOrbit.get(c) ?? null
    const eliminated = eliminatedByLawSet.has(c)

    let rawChanBits = 0n
    for (const v of vals) {
      rawChanBits += eliasGammaSignedBits(v)
    }
    totalRawFlatBits += rawChanBits

    // Determine domainKind and canonical role
    let domainKind: ChannelDomainKind
    let role: ChannelRole
    const isMonotone = (pos > 0n && neg === 0n) || (neg > 0n && pos === 0n)

    if (constantMask[c]) {
      domainKind = 'singleton'
      role = 'constant_structure'
    } else if (blockId !== null) {
      domainKind = modHyp !== null ? 'cyclic_modular' : supportSize <= maxEnumCardinality ? 'categorical_enum' : isMonotone ? 'monotone_counter' : 'bounded_coord'
      role = 'coupled_relational_block'
    } else if (modHyp !== null) {
      domainKind = 'cyclic_modular'
      role = modHyp.maxModularStep <= maxBoundedCoordStep ? 'monotone_counter_or_coord' : 'finite_categorical_enum'
    } else if (isMonotone) {
      domainKind = 'monotone_counter'
      role = 'monotone_counter_or_coord'
    } else if (supportSize <= maxEnumCardinality && (supportSize * 2n <= frameCount || maxStep > maxBoundedCoordStep)) {
      domainKind = 'categorical_enum'
      role = 'finite_categorical_enum'
    } else if (maxStep <= maxBoundedCoordStep) {
      domainKind = 'bounded_coord'
      role = 'monotone_counter_or_coord'
    } else {
      domainKind = 'unbounded_int'
      role = 'monotone_counter_or_coord'
    }

    // Exact prefix-free two-part encoding for channel c (pick provably shortest valid code among schema options)
    // Role + encoding-mode tag = 4 bits in schema header
    let bestHeader = 4n
    let bestStream = rawChanBits
    let bestMode: InducedChannelSchema['encodingMode'] = 'raw_signed'

    const tryCandidate = (
      mode: InducedChannelSchema['encodingMode'],
      headerBits: bigint,
      streamBits: bigint,
    ): void => {
      if (headerBits + streamBits < bestHeader + bestStream) {
        bestHeader = headerBits
        bestStream = streamBits
        bestMode = mode
      }
    }

    if (role === 'constant_structure') {
      // Constant value encoded once in header -> 0 bits across every frame!
      tryCandidate('constant_omitted', 4n + eliasGammaSignedBits(minV), 0n)
    } else if (eliminated) {
      // Exact algebraic reconstruction from coupled block law -> 0 bits across every frame!
      tryCandidate('block_law_reconstructed', 4n, 0n)
    } else {
      // Option A: Modular coding when cyclic modular domain induced
      if (modHyp !== null) {
        const modHeader = 4n + eliasGammaSignedBits(modHyp.offset) + eliasGammaBits(modHyp.modulus)
        const symbolBits = bigintIntLog2Ceil(modHyp.modulus)
        let initBits = 0n
        for (const f0 of episodeInitialFrames) {
          initBits += symbolBits
          void f0
        }
        tryCandidate('modular_direct', modHeader, frameCount * symbolBits)
        tryCandidate('modular_delta', modHeader, initBits + modHyp.modularDeltaBits)
      }

      // Option B: Finite enum codebook coding
      if (supportSize <= maxEnumCardinality && supportSize >= 2n) {
        let enumHeader = 4n + eliasGammaBits(supportSize)
        for (const v of uniq) {
          enumHeader += eliasGammaSignedBits(v)
        }
        const idxBits = bigintIntLog2Ceil(supportSize)
        tryCandidate('enum_direct', enumHeader, frameCount * idxBits)
        // Change-flag enum coding: 1 bit per transition (0 = unchanged, 1 + idxBits = changed)
        const initEnumBits = BigInt(episodeInitialFrames.length) * idxBits
        const transEnumBits = transitionCount + mut * idxBits
        tryCandidate('enum_change_flag', enumHeader, initEnumBits + transEnumBits)
      }

      // Option C: Monotone delta coding (direction stored as 1 bit in header -> omits sign bit on every frame!)
      if (isMonotone) {
        const monoHeader = 5n
        let initBits = 0n
        for (const f0 of episodeInitialFrames) {
          initBits += eliasGammaSignedBits(f0[c] ?? 0n)
        }
        let deltaBits = 0n
        for (const d of deltas) {
          deltaBits += eliasGammaNonNegBits(bigintAbs(d))
        }
        tryCandidate('monotone_delta', monoHeader, initBits + deltaBits)
      }

      // Option D: Signed delta coding
      {
        let initBits = 0n
        for (const f0 of episodeInitialFrames) {
          initBits += eliasGammaSignedBits(f0[c] ?? 0n)
        }
        let deltaBits = 0n
        for (const d of deltas) {
          deltaBits += eliasGammaSignedBits(d)
        }
        tryCandidate('signed_delta', 4n, initBits + deltaBits)
      }
    }

    totalSchemaHeaderBits += bestHeader
    totalEncodedStreamBits += bestStream

    channelSchemas.push(
      Object.freeze({
        channel: c,
        role,
        domainKind,
        supportSize,
        distinctValues: uniq,
        minValue: minV,
        maxValue: maxV,
        mutationCount: mut,
        positiveStepCount: pos,
        negativeStepCount: neg,
        maxAbsLinearStep: maxStep,
        modularDomain: modHyp,
        blockId,
        symmetryOrbitId: orbitId,
        eliminatedByBlockLaw: eliminated,
        encodingMode: bestMode,
        rawFlatBits: rawChanBits,
        schemaHeaderBits: bestHeader,
        encodedStreamBits: bestStream,
      }),
    )
  }

  // Account symmetry-group header overhead if non-trivial orbits were certified
  if (symmetryGroup.orbits.length > 0) {
    totalSchemaHeaderBits += eliasGammaBits(BigInt(symmetryGroup.orbits.length))
    for (const orb of symmetryGroup.orbits) {
      totalSchemaHeaderBits += eliasGammaBits(BigInt(orb.length))
      for (const c of orb) {
        totalSchemaHeaderBits += eliasGammaNonNegBits(BigInt(c))
      }
    }
  }

  const totalInducedBits = totalSchemaHeaderBits + totalEncodedStreamBits
  const compressionGainBits = totalRawFlatBits - totalInducedBits
  const compressionRatio =
    totalRawFlatBits === 0n ? ONE_RATIO : makeRatio(totalInducedBits, totalRawFlatBits)
  const schemaUpgradeAccepted = totalInducedBits < totalRawFlatBits

  return Object.freeze({
    episodeCount: BigInt(nonEmptyEpisodes.length),
    frameCount,
    transitionCount,
    channelCount: dim,
    channels: Object.freeze(channelSchemas),
    blocks: Object.freeze(blocks),
    symmetryGroup,
    rawFlatBits: totalRawFlatBits,
    schemaHeaderBits: totalSchemaHeaderBits,
    encodedStreamBits: totalEncodedStreamBits,
    totalInducedBits,
    compressionGainBits,
    compressionRatio,
    schemaUpgradeAccepted,
    schemaVersion: schemaUpgradeAccepted ? priorSchemaVersion + 1n : priorSchemaVersion,
  })
}

/**
 * Single-stream convenience entry point for from-scratch ontology & type-schema invention.
 * Accepts a raw untyped discrete integer stream `readonly (readonly bigint[])[]` with ZERO
 * pre-specified type schema.
 */
export function induceOntologyFromRawStreams(
  stream: readonly (readonly bigint[])[],
  options: OntologyInductionOptions = {},
): InducedOntologySchema {
  return induceOntologyFromRawEpisodes([stream], options)
}

// ============================================================================
// 2. Engine 2: Closed-Loop Scientific Theory Discovery Engine
// ============================================================================

export interface OpaqueDiscreteSystem {
  readonly name: string
  readonly dimension: number
  readonly channelNames?: readonly string[]
  readonly actions: readonly string[]
  readonly initialStates: readonly (readonly bigint[])[]
  readonly step: (state: readonly bigint[], action: string) => readonly bigint[] | null
}

export type StateGuard =
  | { readonly kind: 'channel_le'; readonly channel: number; readonly bound: bigint }
  | { readonly kind: 'channel_ge'; readonly channel: number; readonly bound: bigint }
  | { readonly kind: 'channel_eq'; readonly channel: number; readonly value: bigint }
  | { readonly kind: 'channel_neq'; readonly channel: number; readonly value: bigint }
  | { readonly kind: 'channel_mod_eq'; readonly channel: number; readonly modulus: bigint; readonly remainder: bigint }

export type CandidateInvariantSpec =
  | { readonly kind: 'linear_conservation'; readonly weights: readonly bigint[] }
  | { readonly kind: 'modular_parity'; readonly weights: readonly bigint[]; readonly modulus: bigint }
  | { readonly kind: 'bitwise_xor_parity'; readonly mask: bigint; readonly dimension: number }
  | {
      readonly kind: 'monotone_lyapunov'
      readonly weights: readonly bigint[]
      readonly direction: 'non_increasing' | 'non_decreasing'
    }
  | {
      readonly kind: 'conditional_action_law'
      readonly base: CandidateInvariantSpec
      readonly allowedActions: readonly string[]
      readonly guard: StateGuard | null
    }

export interface CandidateInvariant {
  readonly id: string
  readonly spec: CandidateInvariantSpec
  readonly descriptionBits: bigint
  readonly formula: string
  readonly evaluate: (state: readonly bigint[]) => bigint
  readonly holdsOnTransition: (
    from: readonly bigint[],
    action: string,
    to: readonly bigint[],
  ) => boolean
}

export interface InvariantCounterexample {
  readonly invariantId: string
  readonly state: readonly bigint[]
  readonly action: string
  readonly nextState: readonly bigint[]
  readonly depth: bigint
  readonly beforeValue: bigint
  readonly afterValue: bigint
  readonly statesExplored: bigint
  readonly transitionsChecked: bigint
}

export interface FalsificationReport {
  readonly invariant: CandidateInvariant
  readonly falsified: boolean
  readonly exhaustive: boolean
  readonly counterexample: InvariantCounterexample | null
  readonly statesExplored: bigint
  readonly transitionsChecked: bigint
  readonly maxAbsTransitionDelta: bigint
  readonly observedTransitions: readonly ObservedTransition[]
}

export interface ObservedTransition {
  readonly from: readonly bigint[]
  readonly action: string
  readonly to: readonly bigint[]
  readonly depth: bigint
}

export interface VerifiedInvariant {
  readonly invariant: CandidateInvariant
  readonly verificationKind: 'exhaustively_verified' | 'bounded_verified'
  readonly refinedFromId: string | null
  readonly triggeringCounterexample: InvariantCounterexample | null
  readonly statesExplored: bigint
  readonly transitionsChecked: bigint
  readonly maxAbsTransitionDelta: bigint
}

export interface RefutedConjectureRecord {
  readonly invariant: CandidateInvariant
  readonly counterexample: InvariantCounterexample
  readonly refinementsProduced: readonly VerifiedInvariant[]
}

export interface ReachabilityCheckResult {
  readonly reachable: boolean
  readonly costLowerBound: DiscreteCost
  readonly obstructingInvariantId: string | null
  readonly obstructingFormula: string | null
  readonly stepsUsed: bigint
  readonly reason: string
}

export interface CompiledInvariantPruner {
  readonly invariants: readonly VerifiedInvariant[]
  readonly canReachGoal: (start: readonly bigint[], goal: readonly bigint[]) => ReachabilityCheckResult
  readonly lowerBoundCost: (start: readonly bigint[], goal: readonly bigint[]) => DiscreteCost
}

export interface ScientificDiscoveryConfig {
  /** Small initial exploration budget used to sample raw transitions for Phase 1 conjectures (default 20n). */
  readonly initialSampleTransitions?: bigint
  /** Maximum depth during Phase 1 initial sampling (default 2n). */
  readonly initialSampleMaxDepth?: bigint
  /** Fuel budget (max reachable states expanded) for Phase 2 adversarial counterexample search & Phase 3 verification (default 1500n). */
  readonly verificationStateBudget?: bigint
  /** Maximum number of conjectures carried into Phase 2 after sorting by B_dl (default 64). */
  readonly maxConjectures?: number
  /** Enable k = 1 conditional refinement on refuted conjectures (default true). */
  readonly enableConditionalRefinement?: boolean
}

export interface ScientificDiscoveryReport {
  readonly systemName: string
  readonly sampleStatesVisited: bigint
  readonly sampleTransitionsCollected: bigint
  readonly conjecturesGenerated: readonly CandidateInvariant[]
  readonly verifiedGlobalInvariants: readonly VerifiedInvariant[]
  readonly verifiedConditionalInvariants: readonly VerifiedInvariant[]
  readonly refutedConjectures: readonly RefutedConjectureRecord[]
  readonly pruner: CompiledInvariantPruner
}

export function evaluateStateGuard(guard: StateGuard | null, state: readonly bigint[]): boolean {
  if (guard === null) {
    return true
  }
  const v = state[guard.channel] ?? 0n
  switch (guard.kind) {
    case 'channel_le':
      return v <= guard.bound
    case 'channel_ge':
      return v >= guard.bound
    case 'channel_eq':
      return v === guard.value
    case 'channel_neq':
      return v !== guard.value
    case 'channel_mod_eq':
      return bigintMod(v, guard.modulus) === guard.remainder
  }
}

function formatStateGuard(guard: StateGuard, names?: readonly string[]): string {
  const chName = names?.[guard.channel] ?? `x${guard.channel}`
  switch (guard.kind) {
    case 'channel_le':
      return `${chName} <= ${guard.bound.toString()}`
    case 'channel_ge':
      return `${chName} >= ${guard.bound.toString()}`
    case 'channel_eq':
      return `${chName} == ${guard.value.toString()}`
    case 'channel_neq':
      return `${chName} != ${guard.value.toString()}`
    case 'channel_mod_eq':
      return `(${chName} mod ${guard.modulus.toString()}) == ${guard.remainder.toString()}`
  }
}

function stateGuardBits(guard: StateGuard | null): bigint {
  if (guard === null) {
    return 1n
  }
  switch (guard.kind) {
    case 'channel_le':
    case 'channel_ge':
      return 3n + eliasGammaNonNegBits(BigInt(guard.channel)) + eliasGammaSignedBits(guard.bound)
    case 'channel_eq':
    case 'channel_neq':
      return 3n + eliasGammaNonNegBits(BigInt(guard.channel)) + eliasGammaSignedBits(guard.value)
    case 'channel_mod_eq':
      return (
        3n +
        eliasGammaNonNegBits(BigInt(guard.channel)) +
        eliasGammaBits(guard.modulus) +
        eliasGammaNonNegBits(guard.remainder)
      )
  }
}

function formatLinearCombination(weights: readonly bigint[], names?: readonly string[]): string {
  const parts: string[] = []
  for (let i = 0; i < weights.length; i += 1) {
    const w = weights[i] ?? 0n
    if (w === 0n) {
      continue
    }
    const label = names?.[i] ?? `x${i}`
    if (parts.length === 0) {
      parts.push(w === 1n ? label : w === -1n ? `-${label}` : `${w.toString()}*${label}`)
    } else if (w > 0n) {
      parts.push(w === 1n ? `+ ${label}` : `+ ${w.toString()}*${label}`)
    } else {
      const absW = -w
      parts.push(absW === 1n ? `- ${label}` : `- ${absW.toString()}*${label}`)
    }
  }
  return parts.length === 0 ? '0' : parts.join(' ')
}

function invariantSpecBits(spec: CandidateInvariantSpec): bigint {
  switch (spec.kind) {
    case 'linear_conservation': {
      let bits = 3n
      for (const w of spec.weights) {
        bits += w === 0n ? 1n : 1n + eliasGammaSignedBits(w)
      }
      return bits
    }
    case 'modular_parity': {
      let bits = 3n + eliasGammaBits(spec.modulus)
      for (const w of spec.weights) {
        bits += w === 0n ? 1n : 1n + eliasGammaNonNegBits(w)
      }
      return bits
    }
    case 'bitwise_xor_parity':
      return 3n + eliasGammaBits(spec.mask === 0n ? 1n : spec.mask) + bigintPopcount(spec.mask)
    case 'monotone_lyapunov': {
      let bits = 4n
      for (const w of spec.weights) {
        bits += w === 0n ? 1n : 1n + eliasGammaSignedBits(w)
      }
      return bits
    }
    case 'conditional_action_law': {
      let bits = 3n + invariantSpecBits(spec.base) + stateGuardBits(spec.guard)
      bits += eliasGammaNonNegBits(BigInt(spec.allowedActions.length))
      for (const act of spec.allowedActions) {
        bits += eliasGammaBits(BigInt(act.length + 1))
      }
      return bits
    }
  }
}

export function buildCandidateInvariant(
  spec: CandidateInvariantSpec,
  channelNames?: readonly string[],
): CandidateInvariant {
  const descriptionBits = invariantSpecBits(spec)
  switch (spec.kind) {
    case 'linear_conservation': {
      const weights = canonicalizeIntegerVector(spec.weights)
      const id = `lin[${vectorKey(weights)}]`
      const formula = `${formatLinearCombination(weights, channelNames)} = const`
      const evaluate = (s: readonly bigint[]): bigint => dotProduct(weights, s)
      return Object.freeze({
        id,
        spec: Object.freeze({ kind: 'linear_conservation', weights }),
        descriptionBits,
        formula,
        evaluate,
        holdsOnTransition: (from, _action, to) => evaluate(to) === evaluate(from),
      })
    }
    case 'modular_parity': {
      const id = `mod${spec.modulus.toString()}[${vectorKey(spec.weights)}]`
      const formula = `(${formatLinearCombination(spec.weights, channelNames)}) mod ${spec.modulus.toString()} = const`
      const evaluate = (s: readonly bigint[]): bigint => bigintMod(dotProduct(spec.weights, s), spec.modulus)
      return Object.freeze({
        id,
        spec,
        descriptionBits,
        formula,
        evaluate,
        holdsOnTransition: (from, _action, to) => evaluate(to) === evaluate(from),
      })
    }
    case 'bitwise_xor_parity': {
      const id = `xor[${spec.mask.toString(16)}]`
      const terms: string[] = []
      for (let i = 0; i < spec.dimension; i += 1) {
        if (((spec.mask >> BigInt(i)) & 1n) === 1n) {
          terms.push(`(${channelNames?.[i] ?? `x${i}`} & 1)`)
        }
      }
      const formula = `${terms.join(' ^ ')} = const`
      const evaluate = (s: readonly bigint[]): bigint => {
        let acc = 0n
        for (let i = 0; i < spec.dimension; i += 1) {
          if (((spec.mask >> BigInt(i)) & 1n) === 1n) {
            acc ^= (s[i] ?? 0n) & 1n
          }
        }
        return acc
      }
      return Object.freeze({
        id,
        spec,
        descriptionBits,
        formula,
        evaluate,
        holdsOnTransition: (from, _action, to) => evaluate(to) === evaluate(from),
      })
    }
    case 'monotone_lyapunov': {
      const weights = canonicalizeIntegerVector(spec.weights)
      const dirTag = spec.direction === 'non_increasing' ? 'dec' : 'inc'
      const arrow = spec.direction === 'non_increasing' ? '<=' : '>='
      const id = `lyap_${dirTag}[${vectorKey(weights)}]`
      const formula = `Delta(${formatLinearCombination(weights, channelNames)}) ${arrow} 0`
      const evaluate = (s: readonly bigint[]): bigint => dotProduct(weights, s)
      return Object.freeze({
        id,
        spec: Object.freeze({ kind: 'monotone_lyapunov', weights, direction: spec.direction }),
        descriptionBits,
        formula,
        evaluate,
        holdsOnTransition: (from, _action, to) =>
          spec.direction === 'non_increasing'
            ? evaluate(to) <= evaluate(from)
            : evaluate(to) >= evaluate(from),
      })
    }
    case 'conditional_action_law': {
      const baseInv = buildCandidateInvariant(spec.base, channelNames)
      const sortedActions = Object.freeze([...spec.allowedActions].sort(compareCodepoint))
      const actionSet = new Set<string>(sortedActions)
      const guardText = spec.guard === null ? 'true' : formatStateGuard(spec.guard, channelNames)
      const id = `cond(${baseInv.id}|a=[${sortedActions.join(',')}]|g=${guardText})`
      const formula = `if (action in {${sortedActions.join(', ')}} and ${guardText}) then (${baseInv.formula})`
      return Object.freeze({
        id,
        spec: Object.freeze({
          kind: 'conditional_action_law',
          base: baseInv.spec,
          allowedActions: sortedActions,
          guard: spec.guard,
        }),
        descriptionBits,
        formula,
        evaluate: baseInv.evaluate,
        holdsOnTransition: (from, action, to) => {
          if (!actionSet.has(action) || !evaluateStateGuard(spec.guard, from)) {
            return true
          }
          return baseInv.holdsOnTransition(from, action, to)
        },
      })
    }
  }
}

function canonicalizeModWeights(weights: readonly bigint[], modulus: bigint): readonly bigint[] | null {
  const norm = weights.map(w => bigintMod(w, modulus))
  let g = modulus
  let anyNonZero = false
  for (const w of norm) {
    if (w !== 0n) {
      anyNonZero = true
      g = bigintGcd(g, w)
    }
  }
  if (!anyNonZero || g !== 1n) {
    return null
  }
  let best = norm
  let bestKey = vectorKey(norm)
  for (let mult = 2n; mult < modulus; mult += 1n) {
    if (bigintGcd(mult, modulus) !== 1n) {
      continue
    }
    const scaled = norm.map(w => bigintMod(w * mult, modulus))
    const key = vectorKey(scaled)
    if (compareCodepoint(key, bestKey) < 0) {
      best = scaled
      bestKey = key
    }
  }
  return Object.freeze(best)
}

function enumerateBoundedWeightVectors(
  dim: number,
  values: readonly bigint[],
  maxSupport: number,
): readonly (readonly bigint[])[] {
  const out: (readonly bigint[])[] = []
  const current: bigint[] = Array.from({ length: dim }, () => 0n)

  const recurse = (idx: number, usedSupport: number): void => {
    if (idx === dim) {
      if (usedSupport > 0) {
        out.push(Object.freeze([...current]))
      }
      return
    }
    current[idx] = 0n
    recurse(idx + 1, usedSupport)
    if (usedSupport < maxSupport) {
      for (const v of values) {
        if (v === 0n) {
          continue
        }
        current[idx] = v
        recurse(idx + 1, usedSupport + 1)
      }
      current[idx] = 0n
    }
  }

  recurse(0, 0)
  return out
}

/**
 * Phase 2 Adversarial Counterexample Search:
 * Deterministically explores reachable states from `system.initialStates` via breadth-first
 * frontier search up to `stateBudget` expanded states, actively attempting to falsify `invariant`.
 * Returns immediately upon finding a minimal-depth counterexample `(s, a, s')`, or certifies
 * exhaustive / bounded verification if none exists.
 */
export function falsifyInvariantAdversarially(
  system: OpaqueDiscreteSystem,
  invariant: CandidateInvariant,
  stateBudget: bigint = 1500n,
  collectTransitions: boolean = false,
): FalsificationReport {
  const queue: { readonly state: readonly bigint[]; readonly depth: bigint }[] = []
  const visited = new Set<string>()
  const observedTransitions: ObservedTransition[] = []

  for (const init of system.initialStates) {
    const k = vectorKey(init)
    if (!visited.has(k)) {
      visited.add(k)
      queue.push({ state: init, depth: 0n })
    }
  }

  let head = 0
  let statesExplored = 0n
  let transitionsChecked = 0n
  let maxAbsDelta = 0n
  let hitBudget = false

  while (head < queue.length) {
    if (statesExplored >= stateBudget) {
      hitBudget = true
      break
    }
    const item = queue[head]!
    head += 1
    statesExplored += 1n

    for (const action of system.actions) {
      const next = system.step(item.state, action)
      if (next === null) {
        continue
      }
      transitionsChecked += 1n
      const beforeVal = invariant.evaluate(item.state)
      const afterVal = invariant.evaluate(next)
      const absDelta = bigintAbs(afterVal - beforeVal)
      if (absDelta > maxAbsDelta) {
        maxAbsDelta = absDelta
      }

      if (collectTransitions) {
        observedTransitions.push(
          Object.freeze({
            from: item.state,
            action,
            to: next,
            depth: item.depth,
          }),
        )
      }

      if (!invariant.holdsOnTransition(item.state, action, next)) {
        const counterexample: InvariantCounterexample = Object.freeze({
          invariantId: invariant.id,
          state: Object.freeze([...item.state]),
          action,
          nextState: Object.freeze([...next]),
          depth: item.depth,
          beforeValue: beforeVal,
          afterValue: afterVal,
          statesExplored,
          transitionsChecked,
        })
        return Object.freeze({
          invariant,
          falsified: true,
          exhaustive: false,
          counterexample,
          statesExplored,
          transitionsChecked,
          maxAbsTransitionDelta: maxAbsDelta,
          observedTransitions: Object.freeze(observedTransitions),
        })
      }

      const nk = vectorKey(next)
      if (!visited.has(nk)) {
        visited.add(nk)
        queue.push({ state: next, depth: item.depth + 1n })
      }
    }
  }

  return Object.freeze({
    invariant,
    falsified: false,
    exhaustive: !hitBudget,
    counterexample: null,
    statesExplored,
    transitionsChecked,
    maxAbsTransitionDelta: maxAbsDelta,
    observedTransitions: Object.freeze(observedTransitions),
  })
}

/**
 * Compiles verified global invariants into an `O(|laws|)` admissible reachability pruner.
 * Proves unreachable states `INF_COST` in `1` step without expanding any search graph,
 * and computes exact admissible lower bounds from verified monotone Lyapunov potentials.
 */
export function compileInvariantPruner(
  verifiedInvariants: readonly VerifiedInvariant[],
): CompiledInvariantPruner {
  // Only global (unconditional) verified invariants are unconditionally sound reachability obstructions
  const globalLaws = Object.freeze(
    verifiedInvariants.filter(v => v.invariant.spec.kind !== 'conditional_action_law'),
  )

  const canReachGoal = (start: readonly bigint[], goal: readonly bigint[]): ReachabilityCheckResult => {
    let bestLowerBound = 0n

    for (const entry of globalLaws) {
      const inv = entry.invariant
      const sVal = inv.evaluate(start)
      const gVal = inv.evaluate(goal)

      switch (inv.spec.kind) {
        case 'linear_conservation':
        case 'modular_parity':
        case 'bitwise_xor_parity': {
          if (sVal !== gVal) {
            return Object.freeze({
              reachable: false,
              costLowerBound: INF_COST,
              obstructingInvariantId: inv.id,
              obstructingFormula: inv.formula,
              stepsUsed: 1n,
              reason: `Invariant obstruction (${inv.formula}): start=${sVal.toString()} != goal=${gVal.toString()}`,
            })
          }
          break
        }
        case 'monotone_lyapunov': {
          if (inv.spec.direction === 'non_increasing' && gVal > sVal) {
            return Object.freeze({
              reachable: false,
              costLowerBound: INF_COST,
              obstructingInvariantId: inv.id,
              obstructingFormula: inv.formula,
              stepsUsed: 1n,
              reason: `Monotone Lyapunov obstruction (${inv.formula}): goal=${gVal.toString()} > start=${sVal.toString()}`,
            })
          }
          if (inv.spec.direction === 'non_decreasing' && gVal < sVal) {
            return Object.freeze({
              reachable: false,
              costLowerBound: INF_COST,
              obstructingInvariantId: inv.id,
              obstructingFormula: inv.formula,
              stepsUsed: 1n,
              reason: `Monotone Lyapunov obstruction (${inv.formula}): goal=${gVal.toString()} < start=${sVal.toString()}`,
            })
          }
          if (entry.maxAbsTransitionDelta > 0n) {
            const gap = bigintAbs(gVal - sVal)
            const stepsNeeded = bigintDivCeil(gap, entry.maxAbsTransitionDelta)
            if (stepsNeeded > bestLowerBound) {
              bestLowerBound = stepsNeeded
            }
          }
          break
        }
        case 'conditional_action_law':
          break
      }
    }

    return Object.freeze({
      reachable: true,
      costLowerBound: finiteCost(bestLowerBound),
      obstructingInvariantId: null,
      obstructingFormula: null,
      stepsUsed: 1n,
      reason: 'Consistent with all compiled invariants',
    })
  }

  return Object.freeze({
    invariants: globalLaws,
    canReachGoal,
    lowerBoundCost: (start, goal) => canReachGoal(start, goal).costLowerBound,
  })
}

/**
 * Closed-Loop Scientific Theory Discovery Engine:
 *   Phase 1 — Conjecture Generation (exact rational nullspace + low-B_dl modular/XOR/Lyapunov).
 *   Phase 2 — Adversarial Counterexample Search + `k = 1` conditional refinement.
 *   Phase 3 — Bounded Exhaustive / Inductive Verification & `O(1)` Admissible Pruner Compiler.
 */
export class ScientificInvariantEngine {
  private readonly initialSampleTransitions: bigint
  private readonly initialSampleMaxDepth: bigint
  private readonly verificationStateBudget: bigint
  private readonly maxConjectures: number
  private readonly enableConditionalRefinement: boolean

  constructor(config: ScientificDiscoveryConfig = {}) {
    this.initialSampleTransitions = config.initialSampleTransitions ?? 20n
    this.initialSampleMaxDepth = config.initialSampleMaxDepth ?? 2n
    this.verificationStateBudget = config.verificationStateBudget ?? 1500n
    this.maxConjectures = config.maxConjectures ?? 64
    this.enableConditionalRefinement = config.enableConditionalRefinement ?? true
  }

  discoverAndCompile(system: OpaqueDiscreteSystem): ScientificDiscoveryReport {
    // Step 0: Collect small bounded initial sample (no domain knowledge!)
    const sample = this.collectInitialSample(system)

    // Phase 1: Enumerate pure-integer conjectures in ascending B_dl
    const conjectures = this.generateConjectures(system, sample.transitions)

    // Phase 2 & 3: Adversarially falsify conjectures, perform k = 1 refinement on refutations,
    // and promote surviving conjectures with explicit exhaustive vs bounded proof status.
    const verifiedGlobal: VerifiedInvariant[] = []
    const verifiedConditional: VerifiedInvariant[] = []
    const refutedRecords: RefutedConjectureRecord[] = []
    const seenConditionalIds = new Set<string>()
    const verifiedLinearWeightKeys = new Set<string>()

    // Lazily explore a shared full transition trace if any conjecture gets refuted (for k = 1 refinement)
    let fullTraceCache: readonly ObservedTransition[] | null = null
    const getFullTrace = (): readonly ObservedTransition[] => {
      if (fullTraceCache !== null) {
        return fullTraceCache
      }
      fullTraceCache = this.collectFullBoundedTrace(system, this.verificationStateBudget)
      return fullTraceCache
    }

    for (const conjecture of conjectures) {
      const report = falsifyInvariantAdversarially(system, conjecture, this.verificationStateBudget, false)
      if (!report.falsified) {
        // Avoid trivial duplication of a modular law whose exact weights already hold linearly,
        // while keeping ALL genuinely distinct modular/XOR/Lyapunov/linear laws.
        if (conjecture.spec.kind === 'linear_conservation') {
          verifiedLinearWeightKeys.add(vectorKey(conjecture.spec.weights))
        }
        verifiedGlobal.push(
          Object.freeze({
            invariant: conjecture,
            verificationKind: report.exhaustive ? 'exhaustively_verified' : 'bounded_verified',
            refinedFromId: null,
            triggeringCounterexample: null,
            statesExplored: report.statesExplored,
            transitionsChecked: report.transitionsChecked,
            maxAbsTransitionDelta: report.maxAbsTransitionDelta,
          }),
        )
      } else if (report.counterexample !== null) {
        const refinements: VerifiedInvariant[] = []
        if (this.enableConditionalRefinement && conjecture.spec.kind !== 'conditional_action_law') {
          const trace = getFullTrace()
          const candidates = this.proposeConditionalRefinements(system, conjecture, trace)
          for (const cand of candidates) {
            if (seenConditionalIds.has(cand.id)) {
              continue
            }
            const refReport = falsifyInvariantAdversarially(
              system,
              cand,
              this.verificationStateBudget,
              false,
            )
            if (!refReport.falsified) {
              seenConditionalIds.add(cand.id)
              const verifiedRef: VerifiedInvariant = Object.freeze({
                invariant: cand,
                verificationKind: refReport.exhaustive ? 'exhaustively_verified' : 'bounded_verified',
                refinedFromId: conjecture.id,
                triggeringCounterexample: report.counterexample,
                statesExplored: refReport.statesExplored,
                transitionsChecked: refReport.transitionsChecked,
                maxAbsTransitionDelta: refReport.maxAbsTransitionDelta,
              })
              refinements.push(verifiedRef)
              verifiedConditional.push(verifiedRef)
            }
          }
        }
        refutedRecords.push(
          Object.freeze({
            invariant: conjecture,
            counterexample: report.counterexample,
            refinementsProduced: Object.freeze(refinements),
          }),
        )
      }
    }

    void verifiedLinearWeightKeys
    const pruner = compileInvariantPruner(verifiedGlobal)

    return Object.freeze({
      systemName: system.name,
      sampleStatesVisited: sample.statesVisited,
      sampleTransitionsCollected: BigInt(sample.transitions.length),
      conjecturesGenerated: Object.freeze(conjectures),
      verifiedGlobalInvariants: Object.freeze(verifiedGlobal),
      verifiedConditionalInvariants: Object.freeze(verifiedConditional),
      refutedConjectures: Object.freeze(refutedRecords),
      pruner,
    })
  }

  private collectInitialSample(system: OpaqueDiscreteSystem): {
    readonly statesVisited: bigint
    readonly transitions: readonly ObservedTransition[]
  } {
    const queue: { readonly state: readonly bigint[]; readonly depth: bigint }[] = []
    const visited = new Set<string>()
    const transitions: ObservedTransition[] = []

    for (const init of system.initialStates) {
      const k = vectorKey(init)
      if (!visited.has(k)) {
        visited.add(k)
        queue.push({ state: init, depth: 0n })
      }
    }

    let head = 0
    let statesVisited = 0n

    while (head < queue.length && BigInt(transitions.length) < this.initialSampleTransitions) {
      const cur = queue[head]!
      head += 1
      statesVisited += 1n
      if (cur.depth >= this.initialSampleMaxDepth) {
        continue
      }
      for (const action of system.actions) {
        if (BigInt(transitions.length) >= this.initialSampleTransitions) {
          break
        }
        const next = system.step(cur.state, action)
        if (next === null) {
          continue
        }
        transitions.push(
          Object.freeze({
            from: cur.state,
            action,
            to: next,
            depth: cur.depth,
          }),
        )
        const nk = vectorKey(next)
        if (!visited.has(nk)) {
          visited.add(nk)
          queue.push({ state: next, depth: cur.depth + 1n })
        }
      }
    }

    return { statesVisited, transitions }
  }

  private collectFullBoundedTrace(
    system: OpaqueDiscreteSystem,
    budget: bigint,
  ): readonly ObservedTransition[] {
    const queue: { readonly state: readonly bigint[]; readonly depth: bigint }[] = []
    const visited = new Set<string>()
    const transitions: ObservedTransition[] = []

    for (const init of system.initialStates) {
      const k = vectorKey(init)
      if (!visited.has(k)) {
        visited.add(k)
        queue.push({ state: init, depth: 0n })
      }
    }

    let head = 0
    let statesExplored = 0n
    while (head < queue.length && statesExplored < budget) {
      const cur = queue[head]!
      head += 1
      statesExplored += 1n
      for (const action of system.actions) {
        const next = system.step(cur.state, action)
        if (next === null) {
          continue
        }
        transitions.push(
          Object.freeze({
            from: cur.state,
            action,
            to: next,
            depth: cur.depth,
          }),
        )
        const nk = vectorKey(next)
        if (!visited.has(nk)) {
          visited.add(nk)
          queue.push({ state: next, depth: cur.depth + 1n })
        }
      }
    }
    return Object.freeze(transitions)
  }

  private generateConjectures(
    system: OpaqueDiscreteSystem,
    sampleTransitions: readonly ObservedTransition[],
  ): readonly CandidateInvariant[] {
    const dim = system.dimension
    const deltas: (readonly bigint[])[] = sampleTransitions.map(tr =>
      Object.freeze(Array.from({ length: dim }, (_, i) => (tr.to[i] ?? 0n) - (tr.from[i] ?? 0n))),
    )
    const byId = new Map<string, CandidateInvariant>()
    const addCandidate = (spec: CandidateInvariantSpec): void => {
      const inv = buildCandidateInvariant(spec, system.channelNames)
      if (!byId.has(inv.id)) {
        byId.set(inv.id, inv)
      }
    }

    // 1. Exact rational nullspace linear conservation laws (+ sparse pairwise basis combinations)
    const nullBasis = computeExactIntegerNullspace(deltas, dim)
    for (const w of nullBasis) {
      addCandidate({ kind: 'linear_conservation', weights: w })
    }
    for (let i = 0; i < nullBasis.length; i += 1) {
      for (let j = i + 1; j < nullBasis.length; j += 1) {
        const a = nullBasis[i]!
        const b = nullBasis[j]!
        const plus = canonicalizeIntegerVector(a.map((v, k) => v + (b[k] ?? 0n)))
        const minus = canonicalizeIntegerVector(a.map((v, k) => v - (b[k] ?? 0n)))
        if (plus.some(v => v !== 0n)) {
          addCandidate({ kind: 'linear_conservation', weights: plus })
        }
        if (minus.some(v => v !== 0n)) {
          addCandidate({ kind: 'linear_conservation', weights: minus })
        }
      }
    }

    // 2. Modular parity laws for m in {2, 3, 4}
    const maxModSupport = dim <= 5 ? dim : 4
    const moduli: readonly bigint[] = [2n, 3n, 4n]
    for (const m of moduli) {
      const coeffs: bigint[] = []
      for (let c = 1n; c < m; c += 1n) {
        coeffs.push(c)
      }
      const candidates = enumerateBoundedWeightVectors(dim, coeffs, maxModSupport)
      const seenCanon = new Set<string>()
      for (const rawW of candidates) {
        const canon = canonicalizeModWeights(rawW, m)
        if (canon === null) {
          continue
        }
        const ck = vectorKey(canon)
        if (seenCanon.has(ck)) {
          continue
        }
        seenCanon.add(ck)
        let holds = true
        let hasNonZeroLinearDelta = false
        for (const d of deltas) {
          const dp = dotProduct(canon, d)
          if (bigintMod(dp, m) !== 0n) {
            holds = false
            break
          }
          if (dp !== 0n) {
            hasNonZeroLinearDelta = true
          }
        }
        // Keep modular laws that are genuinely modular (or single/pair low-complexity parities
        // even if initial sample had zero linear delta, so they survive if linear later breaks).
        if (holds && (hasNonZeroLinearDelta || m === 2n)) {
          addCandidate({ kind: 'modular_parity', weights: canon, modulus: m })
        }
      }
    }

    // 3. Bitwise XOR parity invariants over channel masks
    const maxXorSupport = dim <= 6 ? dim : 4
    const xorVectors = enumerateBoundedWeightVectors(dim, [1n], maxXorSupport)
    for (const xv of xorVectors) {
      let mask = 0n
      for (let i = 0; i < dim; i += 1) {
        if ((xv[i] ?? 0n) !== 0n) {
          mask |= 1n << BigInt(i)
        }
      }
      let holds = true
      for (const tr of sampleTransitions) {
        let parityDelta = 0n
        for (let i = 0; i < dim; i += 1) {
          if (((mask >> BigInt(i)) & 1n) === 1n) {
            parityDelta ^= ((tr.from[i] ?? 0n) & 1n) ^ ((tr.to[i] ?? 0n) & 1n)
          }
        }
        if (parityDelta !== 0n) {
          holds = false
          break
        }
      }
      if (holds) {
        addCandidate({ kind: 'bitwise_xor_parity', mask, dimension: dim })
      }
    }

    // 4. Monotone Lyapunov potentials (strictly non-trivial: at least one strict step on sample)
    const maxLyapSupport = dim <= 4 ? dim : 3
    const lyapVectors = enumerateBoundedWeightVectors(dim, [1n, -1n], maxLyapSupport)
    const seenLyap = new Set<string>()
    for (const rawW of lyapVectors) {
      const canon = canonicalizeIntegerVector(rawW)
      const ck = vectorKey(canon)
      if (seenLyap.has(ck)) {
        continue
      }
      seenLyap.add(ck)
      let allLe = true
      let allGe = true
      let anyLt = false
      let anyGt = false
      for (const d of deltas) {
        const dp = dotProduct(canon, d)
        if (dp > 0n) {
          allLe = false
          anyGt = true
        } else if (dp < 0n) {
          allGe = false
          anyLt = true
        }
        if (!allLe && !allGe) {
          break
        }
      }
      if (allLe && anyLt) {
        addCandidate({ kind: 'monotone_lyapunov', weights: canon, direction: 'non_increasing' })
      } else if (allGe && anyGt) {
        addCandidate({ kind: 'monotone_lyapunov', weights: canon, direction: 'non_decreasing' })
      }
    }

    // Sort deterministically in ascending B_dl, then canonical id
    const sorted = [...byId.values()].sort((a, b) => {
      if (a.descriptionBits < b.descriptionBits) {
        return -1
      }
      if (a.descriptionBits > b.descriptionBits) {
        return 1
      }
      return compareCodepoint(a.id, b.id)
    })

    return sorted.slice(0, this.maxConjectures)
  }

  /**
   * `k = 1` Conditional Refinement:
   * Given a refuted global conjecture and the explored transitions, synthesizes exact
   * action-scoped and state-guarded conditional laws separating holding transitions
   * from violating transitions.
   */
  private proposeConditionalRefinements(
    system: OpaqueDiscreteSystem,
    refuted: CandidateInvariant,
    trace: readonly ObservedTransition[],
  ): readonly CandidateInvariant[] {
    const holding: ObservedTransition[] = []
    const violating: ObservedTransition[] = []

    for (const tr of trace) {
      if (refuted.holdsOnTransition(tr.from, tr.action, tr.to)) {
        holding.push(tr)
      } else {
        violating.push(tr)
      }
    }

    if (holding.length === 0 || violating.length === 0) {
      return Object.freeze([])
    }

    const refinements: CandidateInvariant[] = []

    // 1. Action-scoped refinement: find maximal strict subset of actions that never violate the law
    const violatingActions = new Set<string>(violating.map(v => v.action))
    const holdingActionsSeen = new Set<string>(holding.map(h => h.action))
    const safeActions = system.actions.filter(a => holdingActionsSeen.has(a) && !violatingActions.has(a))
    if (safeActions.length > 0 && safeActions.length < system.actions.length) {
      refinements.push(
        buildCandidateInvariant(
          {
            kind: 'conditional_action_law',
            base: refuted.spec,
            allowedActions: safeActions,
            guard: null,
          },
          system.channelNames,
        ),
      )
    }

    // 2. Single-channel state-guard refinement (minimal B_dl guard across ALL actions)
    const candidateGuards: StateGuard[] = []
    for (let c = 0; c < system.dimension; c += 1) {
      let minViol = violating[0]!.from[c] ?? 0n
      let maxViol = minViol
      const violVals = new Set<bigint>()
      const violMod2 = new Set<bigint>()
      for (const vt of violating) {
        const val = vt.from[c] ?? 0n
        if (val < minViol) {
          minViol = val
        }
        if (val > maxViol) {
          maxViol = val
        }
        violVals.add(val)
        violMod2.add(bigintMod(val, 2n))
      }

      // Check channel_le: from[c] <= minViol - 1
      if (holding.some(h => (h.from[c] ?? 0n) <= minViol - 1n)) {
        candidateGuards.push({ kind: 'channel_le', channel: c, bound: minViol - 1n })
      }
      // Check channel_ge: from[c] >= maxViol + 1
      if (holding.some(h => (h.from[c] ?? 0n) >= maxViol + 1n)) {
        candidateGuards.push({ kind: 'channel_ge', channel: c, bound: maxViol + 1n })
      }
      // Check channel_neq when all violations share a single value
      if (violVals.size === 1) {
        const badVal = minViol
        if (holding.some(h => (h.from[c] ?? 0n) !== badVal)) {
          candidateGuards.push({ kind: 'channel_neq', channel: c, value: badVal })
        }
      }
      // Check channel_mod_eq when all violations share a single parity mod 2
      if (violMod2.size === 1) {
        const badParity = violMod2.has(0n) ? 0n : 1n
        const safeParity = 1n - badParity
        if (holding.some(h => bigintMod(h.from[c] ?? 0n, 2n) === safeParity)) {
          candidateGuards.push({
            kind: 'channel_mod_eq',
            channel: c,
            modulus: 2n,
            remainder: safeParity,
          })
        }
      }
    }

    // Score guards by coverage of holding transitions (descending) then minimal B_dl (ascending)
    const validGuards = candidateGuards
      .map(guard => {
        let violatesAny = false
        for (const vt of violating) {
          if (evaluateStateGuard(guard, vt.from)) {
            violatesAny = true
            break
          }
        }
        let covered = 0n
        for (const ht of holding) {
          if (evaluateStateGuard(guard, ht.from)) {
            covered += 1n
          }
        }
        return { guard, violatesAny, covered, bits: stateGuardBits(guard) }
      })
      .filter(entry => !entry.violatesAny && entry.covered > 0n)
      .sort((a, b) => {
        if (a.covered !== b.covered) {
          return a.covered > b.covered ? -1 : 1
        }
        if (a.bits !== b.bits) {
          return a.bits < b.bits ? -1 : 1
        }
        return compareCodepoint(formatStateGuard(a.guard), formatStateGuard(b.guard))
      })

    if (validGuards.length > 0) {
      const best = validGuards[0]!
      refinements.push(
        buildCandidateInvariant(
          {
            kind: 'conditional_action_law',
            base: refuted.spec,
            allowedActions: system.actions,
            guard: best.guard,
          },
          system.channelNames,
        ),
      )
    }

    return Object.freeze(refinements)
  }
}

export function discoverAndCompileInvariants(
  system: OpaqueDiscreteSystem,
  config: ScientificDiscoveryConfig = {},
): ScientificDiscoveryReport {
  const engine = new ScientificInvariantEngine(config)
  return engine.discoverAndCompile(system)
}

export interface UnprunedBfsResult {
  readonly found: boolean
  readonly cost: DiscreteCost
  readonly stepsExpanded: bigint
  readonly exhaustedBudget: boolean
}

/**
 * Unpruned baseline BFS reachability check used to directly measure the speedup of the
 * compiled `O(1)` invariant pruner vs blind search exhaustion.
 */
export function runUnprunedBfsReachability(
  system: OpaqueDiscreteSystem,
  start: readonly bigint[],
  goal: readonly bigint[],
  maxExpansions: bigint = 500n,
): UnprunedBfsResult {
  const goalKey = vectorKey(goal)
  const startKey = vectorKey(start)
  if (startKey === goalKey) {
    return Object.freeze({
      found: true,
      cost: ZERO_COST,
      stepsExpanded: 0n,
      exhaustedBudget: false,
    })
  }
  const queue: { readonly state: readonly bigint[]; readonly dist: bigint }[] = [
    { state: start, dist: 0n },
  ]
  const visited = new Set<string>([startKey])
  let head = 0
  let expanded = 0n

  while (head < queue.length) {
    if (expanded >= maxExpansions) {
      return Object.freeze({
        found: false,
        cost: INF_COST,
        stepsExpanded: expanded,
        exhaustedBudget: true,
      })
    }
    const cur = queue[head]!
    head += 1
    expanded += 1n
    for (const action of system.actions) {
      const next = system.step(cur.state, action)
      if (next === null) {
        continue
      }
      const nk = vectorKey(next)
      if (nk === goalKey) {
        return Object.freeze({
          found: true,
          cost: finiteCost(cur.dist + 1n),
          stepsExpanded: expanded,
          exhaustedBudget: false,
        })
      }
      if (!visited.has(nk)) {
        visited.add(nk)
        queue.push({ state: next, dist: cur.dist + 1n })
      }
    }
  }

  return Object.freeze({
    found: false,
    cost: INF_COST,
    stepsExpanded: expanded,
    exhaustedBudget: false,
  })
}

// --- Built-in Scientific Discovery Testbeds ---

/**
 * Testbed 1: Asymmetric 3-Vessel Conservation + Gated Valve World `[v0, v1, v2, gate]`.
 * - Exact linear conservation: `v0 + v1 + v2 = 24` across all `588` reachable states.
 * - Gated valve `toggle_gate` activates only when `v2 >= 4`:
 *   - Phase 1 shallow sampling (`depth <= 2`) sees `gate = 0` everywhere and conjectures `gate = const`.
 *   - Phase 2 adversarial BFS discovers a minimal counterexample at `v2 >= 4`, refuting `gate = const`
 *     and refining it via `k = 1` conditional refinement into BOTH the exact action-scoped law
 *     (holds for all 5 pour actions) and state-guarded law (holds for all actions whenever `v2 <= 3`).
 * - Unreachable goal (e.g. `[10, 10, 5, 0]`, sum = 25 != 24) forces unpruned BFS to exhaust `500`
 *   steps while the compiled pruner proves `INF_COST` in `1` step.
 */
export function createAsymmetricThreeVesselWorld(): OpaqueDiscreteSystem {
  const cap0 = 24n
  const cap1 = 20n
  const cap2 = 18n
  return Object.freeze({
    name: 'asymmetric_three_vessel_valve_world',
    dimension: 4,
    channelNames: Object.freeze(['v0', 'v1', 'v2', 'gate']),
    actions: Object.freeze([
      'pour_0_to_1',
      'pour_1_to_2',
      'pour_2_to_0',
      'pour_0_to_2',
      'pour_1_to_0',
      'toggle_gate',
    ]),
    initialStates: Object.freeze([Object.freeze([24n, 0n, 0n, 0n])]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const v0 = state[0] ?? 0n
      const v1 = state[1] ?? 0n
      const v2 = state[2] ?? 0n
      const gate = state[3] ?? 0n
      switch (action) {
        case 'pour_0_to_1': {
          const amt = bigintMin(v0, bigintMin(cap1 - v1, 2n))
          if (amt <= 0n) {
            return null
          }
          return Object.freeze([v0 - amt, v1 + amt, v2, gate])
        }
        case 'pour_1_to_2': {
          const amt = bigintMin(v1, bigintMin(cap2 - v2, 3n))
          if (amt <= 0n) {
            return null
          }
          return Object.freeze([v0, v1 - amt, v2 + amt, gate])
        }
        case 'pour_2_to_0': {
          const amt = bigintMin(v2, bigintMin(cap0 - v0, 1n))
          if (amt <= 0n) {
            return null
          }
          return Object.freeze([v0 + amt, v1, v2 - amt, gate])
        }
        case 'pour_0_to_2': {
          const amt = bigintMin(v0, bigintMin(cap2 - v2, 1n))
          if (amt <= 0n) {
            return null
          }
          return Object.freeze([v0 - amt, v1, v2 + amt, gate])
        }
        case 'pour_1_to_0': {
          const amt = bigintMin(v1, bigintMin(cap0 - v0, 2n))
          if (amt <= 0n) {
            return null
          }
          return Object.freeze([v0 + amt, v1 - amt, v2, gate])
        }
        case 'toggle_gate': {
          if (v2 < 4n) {
            return null
          }
          return Object.freeze([v0, v1, v2, 1n - gate])
        }
        default:
          return null
      }
    },
  })
}

/**
 * Testbed 2: Parity-Locked Modular Counter/Flip Puzzle `[b0, b1, b2, b3]` (values mod 6, 648 reachable states).
 * - Linear sum is NOT conserved (increments wrap mod 6).
 * - Both `(b0 + b1 + b2 + b3) mod 2 = const` AND bitwise XOR `(b0&1)^(b1&1)^(b2&1)^(b3&1) = const`
 *   are exact global invariants across all `648` reachable states.
 * - Unreachable odd-parity target `[1, 0, 0, 0]` forces unpruned BFS to exhaust `500` steps while
 *   the compiled pruner proves `INF_COST` in `1` step.
 */
export function createParityLockedFlipWorld(): OpaqueDiscreteSystem {
  const m = 6n
  return Object.freeze({
    name: 'parity_locked_flip_world',
    dimension: 4,
    channelNames: Object.freeze(['b0', 'b1', 'b2', 'b3']),
    actions: Object.freeze(['pair_01', 'pair_12', 'pair_23', 'pair_30', 'double_0']),
    initialStates: Object.freeze([Object.freeze([0n, 0n, 0n, 0n])]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const b0 = state[0] ?? 0n
      const b1 = state[1] ?? 0n
      const b2 = state[2] ?? 0n
      const b3 = state[3] ?? 0n
      switch (action) {
        case 'pair_01':
          return Object.freeze([bigintMod(b0 + 1n, m), bigintMod(b1 + 1n, m), b2, b3])
        case 'pair_12':
          return Object.freeze([b0, bigintMod(b1 + 1n, m), bigintMod(b2 + 1n, m), b3])
        case 'pair_23':
          return Object.freeze([b0, b1, bigintMod(b2 + 1n, m), bigintMod(b3 + 1n, m)])
        case 'pair_30':
          return Object.freeze([bigintMod(b0 + 1n, m), b1, b2, bigintMod(b3 + 1n, m)])
        case 'double_0':
          return Object.freeze([bigintMod(b0 + 2n, m), b1, b2, b3])
        default:
          return null
      }
    },
  })
}

/**
 * Testbed 3: Monotone Dissipative Energy World `[potential, heat, tokens]` with strict Lyapunov drift.
 * - `potential` strictly decreases on every transition (`Delta(potential) <= 0`), while
 *   `potential + heat = const` is conserved and `tokens` increases monotonically.
 */
export function createMonotoneEnergyDrainWorld(): OpaqueDiscreteSystem {
  return Object.freeze({
    name: 'monotone_energy_drain_world',
    dimension: 3,
    channelNames: Object.freeze(['potential', 'heat', 'tokens']),
    actions: Object.freeze(['step_1', 'step_2']),
    initialStates: Object.freeze([Object.freeze([12n, 0n, 0n])]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const pot = state[0] ?? 0n
      const heat = state[1] ?? 0n
      const tokens = state[2] ?? 0n
      if (action === 'step_1' && pot >= 1n) {
        return Object.freeze([pot - 1n, heat + 1n, tokens + 1n])
      }
      if (action === 'step_2' && pot >= 2n) {
        return Object.freeze([pot - 2n, heat + 2n, tokens + 1n])
      }
      return null
    },
  })
}

// ============================================================================
// 3A. Engine 3A: Sub-Linear Balanced Vantage-Point / Tropical Metric Skill Index
// ============================================================================

export type TropicalSkillMetricMode = 'symmetric_linf' | 'tropical_asymmetric'

export interface TropicalSkillIndexConfig {
  readonly metric?: TropicalSkillMetricMode
  /** Positive deficit weight for asymmetric tropical metric (default 2n; ignored in symmetric_linf). */
  readonly asymmetricPosWeight?: bigint
  /** Negative excess weight for asymmetric tropical metric (default 1n; ignored in symmetric_linf). */
  readonly asymmetricNegWeight?: bigint
  /** Leaf node capacity (default 8). */
  readonly leafCapacity?: number
}

export interface IndexedSkill<Payload> {
  readonly id: string
  readonly signature: readonly bigint[]
  readonly descriptionLength: bigint
  readonly payload: Payload
}

export interface SkillQueryMatch<Payload> {
  readonly skill: IndexedSkill<Payload>
  readonly distance: bigint
}

export interface SkillQueryResult<Payload> {
  readonly matches: readonly SkillQueryMatch<Payload>[]
  readonly nodesVisited: bigint
  readonly skillsEvaluated: bigint
  readonly subtreesPruned: bigint
  readonly totalSkills: bigint
}

export interface IndexRecallVerificationReport {
  readonly queriesTested: bigint
  readonly exactBitIdenticalMatches: bigint
  readonly recallExact: boolean
  readonly totalTreeNodesVisited: bigint
  readonly totalTreeSkillsEvaluated: bigint
  readonly totalBruteForceEvaluated: bigint
  readonly totalSubtreesPruned: bigint
  readonly evaluationRatio: ExactRatio
}

interface TropicalTreeNode<Payload> {
  readonly kind: 'leaf' | 'internal'
  readonly boxMin: readonly bigint[]
  readonly boxMax: readonly bigint[]
  readonly minId: string
  readonly size: number
  // Leaf payload
  readonly leafItems?: readonly IndexedSkill<Payload>[]
  // Internal node fields
  readonly vantage?: IndexedSkill<Payload>
  readonly left?: TropicalTreeNode<Payload>
  readonly right?: TropicalTreeNode<Payload>
  readonly leftMinFwd?: bigint
  readonly leftMaxFwd?: bigint
  readonly leftMinRev?: bigint
  readonly leftMaxRev?: bigint
  readonly rightMinFwd?: bigint
  readonly rightMaxFwd?: bigint
  readonly rightMinRev?: bigint
  readonly rightMaxRev?: bigint
}

export function computeTropicalSkillDistance(
  from: readonly bigint[],
  to: readonly bigint[],
  metric: TropicalSkillMetricMode,
  wPos: bigint = 2n,
  wNeg: bigint = 1n,
): bigint {
  let maxDist = 0n
  const len = from.length < to.length ? from.length : to.length
  if (metric === 'symmetric_linf') {
    for (let i = 0; i < len; i += 1) {
      const diff = bigintAbs((to[i] ?? 0n) - (from[i] ?? 0n))
      if (diff > maxDist) {
        maxDist = diff
      }
    }
    return maxDist
  }
  for (let i = 0; i < len; i += 1) {
    const delta = (to[i] ?? 0n) - (from[i] ?? 0n)
    const d = delta >= 0n ? wPos * delta : wNeg * -delta
    if (d > maxDist) {
      maxDist = d
    }
  }
  return maxDist
}

/**
 * Exact pure-integer Balanced Vantage-Point / Tropical Metric Tree solving symbolic skill
 * swamping at `|L| = 1,024+` skills.
 *
 * Every internal node maintains BOTH exact vantage-point metric ball shells `[minFwd, maxFwd]`
 * / `[minRev, maxRev]` AND exact `d`-dimensional tropical bounding boxes `[boxMin, boxMax]` plus
 * subtree `minId` for canonical tie-breaking, guaranteeing `100%` bit-identical top-`k` results
 * to `O(|L|)` linear scan while pruning irrelevant subtrees via exact triangle-inequality bounds.
 */
export class TropicalSkillIndex<Payload> {
  readonly metric: TropicalSkillMetricMode
  readonly asymmetricPosWeight: bigint
  readonly asymmetricNegWeight: bigint
  readonly leafCapacity: number
  readonly dimension: number
  private readonly allSkills: readonly IndexedSkill<Payload>[]
  private readonly root: TropicalTreeNode<Payload> | null

  constructor(
    skills: readonly IndexedSkill<Payload>[],
    config: TropicalSkillIndexConfig = {},
  ) {
    this.metric = config.metric ?? 'symmetric_linf'
    this.asymmetricPosWeight = config.asymmetricPosWeight ?? 2n
    this.asymmetricNegWeight = config.asymmetricNegWeight ?? 1n
    if (this.asymmetricPosWeight < 0n || this.asymmetricNegWeight < 0n) {
      throw new Error('Asymmetric tropical metric weights must be non-negative bigints')
    }
    this.leafCapacity = config.leafCapacity ?? 8
    if (this.leafCapacity < 1) {
      throw new Error('leafCapacity must be >= 1')
    }
    const sorted = [...skills].sort((a, b) => compareCodepoint(a.id, b.id))
    this.allSkills = Object.freeze(sorted)
    if (sorted.length === 0) {
      this.dimension = 0
      this.root = null
      return
    }
    this.dimension = sorted[0]!.signature.length
    for (const s of sorted) {
      if (s.signature.length !== this.dimension) {
        throw new Error(
          `Skill '${s.id}' signature dimension ${s.signature.length} != expected ${this.dimension}`,
        )
      }
    }
    this.root = this.buildNode(sorted)
  }

  size(): number {
    return this.allSkills.length
  }

  distance(from: readonly bigint[], to: readonly bigint[]): bigint {
    return computeTropicalSkillDistance(
      from,
      to,
      this.metric,
      this.asymmetricPosWeight,
      this.asymmetricNegWeight,
    )
  }

  private computeBoundingBox(items: readonly IndexedSkill<Payload>[]): {
    readonly boxMin: readonly bigint[]
    readonly boxMax: readonly bigint[]
    readonly minId: string
  } {
    const first = items[0]!
    const bMin = [...first.signature]
    const bMax = [...first.signature]
    let minId = first.id
    for (let i = 1; i < items.length; i += 1) {
      const s = items[i]!
      if (compareCodepoint(s.id, minId) < 0) {
        minId = s.id
      }
      for (let d = 0; d < this.dimension; d += 1) {
        const v = s.signature[d] ?? 0n
        if (v < (bMin[d] ?? 0n)) {
          bMin[d] = v
        }
        if (v > (bMax[d] ?? 0n)) {
          bMax[d] = v
        }
      }
    }
    return {
      boxMin: Object.freeze(bMin),
      boxMax: Object.freeze(bMax),
      minId,
    }
  }

  private boxPerimeter(items: readonly IndexedSkill<Payload>[]): bigint {
    if (items.length === 0) {
      return 0n
    }
    const { boxMin, boxMax } = this.computeBoundingBox(items)
    let sum = 0n
    for (let d = 0; d < this.dimension; d += 1) {
      sum += (boxMax[d] ?? 0n) - (boxMin[d] ?? 0n)
    }
    return sum
  }

  private buildNode(items: readonly IndexedSkill<Payload>[]): TropicalTreeNode<Payload> {
    const { boxMin, boxMax, minId } = this.computeBoundingBox(items)
    if (items.length <= this.leafCapacity) {
      return Object.freeze({
        kind: 'leaf',
        boxMin,
        boxMax,
        minId,
        size: items.length,
        leafItems: Object.freeze([...items]),
      })
    }

    // Find coordinate of maximum span deterministically
    let splitDim = 0
    let maxSpan = -1n
    for (let d = 0; d < this.dimension; d += 1) {
      const span = (boxMax[d] ?? 0n) - (boxMin[d] ?? 0n)
      if (span > maxSpan) {
        maxSpan = span
        splitDim = d
      }
    }

    // Deterministic extreme-point vantage selection: point farthest from items[0]
    const anchor = items[0]!
    let vantageIdx = 0
    let bestAnchorDist = -1n
    for (let i = 0; i < items.length; i += 1) {
      const d = this.distance(anchor.signature, items[i]!.signature)
      if (d > bestAnchorDist) {
        bestAnchorDist = d
        vantageIdx = i
      }
    }
    const vantage = items[vantageIdx]!
    const rest: IndexedSkill<Payload>[] = []
    for (let i = 0; i < items.length; i += 1) {
      if (i !== vantageIdx) {
        rest.push(items[i]!)
      }
    }

    const mid = rest.length >> 1

    // Candidate split 1: Vantage-point distance shell partition
    const vpSorted = [...rest].sort((a, b) => {
      const da = this.distance(vantage.signature, a.signature)
      const db = this.distance(vantage.signature, b.signature)
      if (da !== db) {
        return da < db ? -1 : 1
      }
      return compareCodepoint(a.id, b.id)
    })
    const vpLeft = vpSorted.slice(0, mid)
    const vpRight = vpSorted.slice(mid)
    const vpCost = this.boxPerimeter(vpLeft) + this.boxPerimeter(vpRight)

    // Candidate split 2: Max-spread coordinate hyperplane median partition
    const axisSorted = [...rest].sort((a, b) => {
      const va = a.signature[splitDim] ?? 0n
      const vb = b.signature[splitDim] ?? 0n
      if (va !== vb) {
        return va < vb ? -1 : 1
      }
      return compareCodepoint(a.id, b.id)
    })
    const axisLeft = axisSorted.slice(0, mid)
    const axisRight = axisSorted.slice(mid)
    const axisCost = this.boxPerimeter(axisLeft) + this.boxPerimeter(axisRight)

    const leftItems = axisCost < vpCost ? axisLeft : vpLeft
    const rightItems = axisCost < vpCost ? axisRight : vpRight

    const computeShellBounds = (
      group: readonly IndexedSkill<Payload>[],
    ): {
      readonly minFwd: bigint
      readonly maxFwd: bigint
      readonly minRev: bigint
      readonly maxRev: bigint
    } => {
      if (group.length === 0) {
        return { minFwd: 0n, maxFwd: 0n, minRev: 0n, maxRev: 0n }
      }
      const firstFwd = this.distance(vantage.signature, group[0]!.signature)
      const firstRev =
        this.metric === 'symmetric_linf'
          ? firstFwd
          : this.distance(group[0]!.signature, vantage.signature)
      let minFwd = firstFwd
      let maxFwd = firstFwd
      let minRev = firstRev
      let maxRev = firstRev
      for (let i = 1; i < group.length; i += 1) {
        const s = group[i]!
        const fwd = this.distance(vantage.signature, s.signature)
        const rev =
          this.metric === 'symmetric_linf' ? fwd : this.distance(s.signature, vantage.signature)
        if (fwd < minFwd) {
          minFwd = fwd
        }
        if (fwd > maxFwd) {
          maxFwd = fwd
        }
        if (rev < minRev) {
          minRev = rev
        }
        if (rev > maxRev) {
          maxRev = rev
        }
      }
      return { minFwd, maxFwd, minRev, maxRev }
    }

    const leftBounds = computeShellBounds(leftItems)
    const rightBounds = computeShellBounds(rightItems)

    const leftNode = leftItems.length > 0 ? this.buildNode(leftItems) : undefined
    const rightNode = rightItems.length > 0 ? this.buildNode(rightItems) : undefined

    return Object.freeze({
      kind: 'internal',
      boxMin,
      boxMax,
      minId,
      size: items.length,
      vantage,
      left: leftNode,
      right: rightNode,
      leftMinFwd: leftBounds.minFwd,
      leftMaxFwd: leftBounds.maxFwd,
      leftMinRev: leftBounds.minRev,
      leftMaxRev: leftBounds.maxRev,
      rightMinFwd: rightBounds.minFwd,
      rightMaxFwd: rightBounds.maxFwd,
      rightMinRev: rightBounds.minRev,
      rightMaxRev: rightBounds.maxRev,
    })
  }

  private boxLowerBound(query: readonly bigint[], node: TropicalTreeNode<Payload>): bigint {
    let lb = 0n
    if (this.metric === 'symmetric_linf') {
      for (let d = 0; d < this.dimension; d += 1) {
        const q = query[d] ?? 0n
        const lo = node.boxMin[d] ?? 0n
        const hi = node.boxMax[d] ?? 0n
        const gap = q < lo ? lo - q : q > hi ? q - hi : 0n
        if (gap > lb) {
          lb = gap
        }
      }
      return lb
    }
    for (let d = 0; d < this.dimension; d += 1) {
      const q = query[d] ?? 0n
      const lo = node.boxMin[d] ?? 0n
      const hi = node.boxMax[d] ?? 0n
      let gap = 0n
      if (q < lo) {
        gap = this.asymmetricPosWeight * (lo - q)
      } else if (q > hi) {
        gap = this.asymmetricNegWeight * (q - hi)
      }
      if (gap > lb) {
        lb = gap
      }
    }
    return lb
  }

  private childLowerBound(
    query: readonly bigint[],
    child: TropicalTreeNode<Payload>,
    distQueryToVantage: bigint,
    distVantageToQuery: bigint,
    minFwd: bigint,
    maxRev: bigint,
  ): bigint {
    // 1. Triangle bound from d(q, v) <= d(q, x) + d(x, v) <= d(q, x) + maxRev
    const lb1 = distQueryToVantage > maxRev ? distQueryToVantage - maxRev : 0n
    // 2. Triangle bound from minFwd <= d(v, x) <= d(v, q) + d(q, x)
    const lb2 = minFwd > distVantageToQuery ? minFwd - distVantageToQuery : 0n
    // 3. Exact tropical coordinate-box lower bound
    const lbBox = this.boxLowerBound(query, child)
    return bigintMax(lb1, bigintMax(lb2, lbBox))
  }

  /**
   * Exact sub-linear top-k nearest skill retrieval with certified triangle-inequality +
   * tropical box pruning. Guaranteed 100% bit-identical to `queryNearestBruteForce`.
   */
  queryNearest(querySignature: readonly bigint[], k: number): SkillQueryResult<Payload> {
    if (k <= 0 || this.root === null) {
      return Object.freeze({
        matches: Object.freeze([]),
        nodesVisited: 0n,
        skillsEvaluated: 0n,
        subtreesPruned: 0n,
        totalSkills: BigInt(this.allSkills.length),
      })
    }
    if (querySignature.length !== this.dimension) {
      throw new Error(
        `Query signature dimension ${querySignature.length} != index dimension ${this.dimension}`,
      )
    }

    // Max-heap on worst candidate in top-k: largest distance first, then largest codepoint id first
    const topHeap = new BinaryMinHeap<SkillQueryMatch<Payload>>((a, b) => {
      if (a.distance !== b.distance) {
        return a.distance > b.distance ? -1 : 1
      }
      return compareCodepoint(b.skill.id, a.skill.id)
    })

    const considerSkill = (skill: IndexedSkill<Payload>, dist: bigint): void => {
      if (topHeap.size() < k) {
        topHeap.push({ skill, distance: dist })
        return
      }
      const worst = topHeap.peek()
      if (worst === undefined) {
        topHeap.push({ skill, distance: dist })
        return
      }
      if (
        dist < worst.distance ||
        (dist === worst.distance && compareCodepoint(skill.id, worst.skill.id) < 0)
      ) {
        topHeap.pop()
        topHeap.push({ skill, distance: dist })
      }
    }

    const canPrune = (lb: bigint, childMinId: string): boolean => {
      if (topHeap.size() < k) {
        return false
      }
      const worst = topHeap.peek()
      if (worst === undefined) {
        return false
      }
      if (lb > worst.distance) {
        return true
      }
      if (lb === worst.distance && compareCodepoint(childMinId, worst.skill.id) >= 0) {
        return true
      }
      return false
    }

    let nodesVisited = 0n
    let skillsEvaluated = 0n
    let subtreesPruned = 0n

    const visit = (node: TropicalTreeNode<Payload>): void => {
      nodesVisited += 1n
      if (node.kind === 'leaf') {
        const items = node.leafItems ?? []
        for (const s of items) {
          skillsEvaluated += 1n
          considerSkill(s, this.distance(querySignature, s.signature))
        }
        return
      }

      const vantage = node.vantage!
      skillsEvaluated += 1n
      const dQV = this.distance(querySignature, vantage.signature)
      const dVQ =
        this.metric === 'symmetric_linf' ? dQV : this.distance(vantage.signature, querySignature)
      considerSkill(vantage, dQV)

      const children: { readonly child: TropicalTreeNode<Payload>; readonly lb: bigint }[] = []
      if (node.left !== undefined) {
        const lb = this.childLowerBound(
          querySignature,
          node.left,
          dQV,
          dVQ,
          node.leftMinFwd ?? 0n,
          node.leftMaxRev ?? 0n,
        )
        children.push({ child: node.left, lb })
      }
      if (node.right !== undefined) {
        const lb = this.childLowerBound(
          querySignature,
          node.right,
          dQV,
          dVQ,
          node.rightMinFwd ?? 0n,
          node.rightMaxRev ?? 0n,
        )
        children.push({ child: node.right, lb })
      }

      // Visit tighter lower-bound child first so top-k bound sharpens fastest
      if (children.length === 2 && children[1]!.lb < children[0]!.lb) {
        const tmp = children[0]!
        children[0] = children[1]!
        children[1] = tmp
      }

      for (const entry of children) {
        if (canPrune(entry.lb, entry.child.minId)) {
          subtreesPruned += 1n
        } else {
          visit(entry.child)
        }
      }
    }

    visit(this.root)

    const results = [...topHeap.values()].sort((a, b) => {
      if (a.distance !== b.distance) {
        return a.distance < b.distance ? -1 : 1
      }
      return compareCodepoint(a.skill.id, b.skill.id)
    })

    return Object.freeze({
      matches: Object.freeze(results),
      nodesVisited,
      skillsEvaluated,
      subtreesPruned,
      totalSkills: BigInt(this.allSkills.length),
    })
  }

  /**
   * Exact `O(|L|)` brute-force linear scan reference for 100% recall & bit-identity verification.
   */
  queryNearestBruteForce(querySignature: readonly bigint[], k: number): SkillQueryResult<Payload> {
    if (k <= 0 || this.allSkills.length === 0) {
      return Object.freeze({
        matches: Object.freeze([]),
        nodesVisited: 0n,
        skillsEvaluated: 0n,
        subtreesPruned: 0n,
        totalSkills: BigInt(this.allSkills.length),
      })
    }
    const scored: SkillQueryMatch<Payload>[] = this.allSkills.map(skill => ({
      skill,
      distance: this.distance(querySignature, skill.signature),
    }))
    scored.sort((a, b) => {
      if (a.distance !== b.distance) {
        return a.distance < b.distance ? -1 : 1
      }
      return compareCodepoint(a.skill.id, b.skill.id)
    })
    return Object.freeze({
      matches: Object.freeze(scored.slice(0, k)),
      nodesVisited: BigInt(this.allSkills.length),
      skillsEvaluated: BigInt(this.allSkills.length),
      subtreesPruned: 0n,
      totalSkills: BigInt(this.allSkills.length),
    })
  }

  verifyExactRecallAgainstBruteForce(
    queries: readonly (readonly bigint[])[],
    k: number,
  ): IndexRecallVerificationReport {
    let exactMatches = 0n
    let totalTreeNodes = 0n
    let totalTreeEvals = 0n
    let totalBruteEvals = 0n
    let totalPruned = 0n

    for (const q of queries) {
      const treeRes = this.queryNearest(q, k)
      const bruteRes = this.queryNearestBruteForce(q, k)
      totalTreeNodes += treeRes.nodesVisited
      totalTreeEvals += treeRes.skillsEvaluated
      totalBruteEvals += bruteRes.skillsEvaluated
      totalPruned += treeRes.subtreesPruned

      let same = treeRes.matches.length === bruteRes.matches.length
      if (same) {
        for (let i = 0; i < treeRes.matches.length; i += 1) {
          const tm = treeRes.matches[i]!
          const bm = bruteRes.matches[i]!
          if (tm.skill.id !== bm.skill.id || tm.distance !== bm.distance) {
            same = false
            break
          }
        }
      }
      if (same) {
        exactMatches += 1n
      }
    }

    return Object.freeze({
      queriesTested: BigInt(queries.length),
      exactBitIdenticalMatches: exactMatches,
      recallExact: exactMatches === BigInt(queries.length),
      totalTreeNodesVisited: totalTreeNodes,
      totalTreeSkillsEvaluated: totalTreeEvals,
      totalBruteForceEvaluated: totalBruteEvals,
      totalSubtreesPruned: totalPruned,
      evaluationRatio:
        totalBruteEvals === 0n ? ONE_RATIO : makeRatio(totalTreeEvals, totalBruteEvals),
    })
  }
}

// ============================================================================
// 3B. Engine 3B: Global Library Refactoring via Parametric Anti-Unification
// ============================================================================

export type SkillBinaryOp = 'add' | 'sub' | 'mul' | 'mod' | 'div_floor' | 'max' | 'min' | 'xor'

export type SkillProgram =
  | { readonly kind: 'input'; readonly index: number }
  | { readonly kind: 'const'; readonly value: bigint }
  | { readonly kind: 'param'; readonly slot: number }
  | {
      readonly kind: 'op'
      readonly op: SkillBinaryOp
      readonly left: SkillProgram
      readonly right: SkillProgram
    }
  | { readonly kind: 'seq'; readonly steps: readonly SkillProgram[] }

export interface ConcreteSkillDefinition {
  readonly id: string
  readonly program: SkillProgram
}

export interface ParameterizedSkillTemplate {
  readonly id: string
  readonly arity: number
  readonly template: SkillProgram
  readonly descriptionBits: bigint
  readonly memberIds: readonly string[]
}

export interface SkillInstantiationRecord {
  readonly originalId: string
  readonly templateId: string
  readonly args: readonly bigint[]
  readonly instantiationBits: bigint
}

export interface RefactoredSkillFamily {
  readonly template: ParameterizedSkillTemplate
  readonly instantiations: readonly SkillInstantiationRecord[]
  readonly beforeBits: bigint
  readonly afterBits: bigint
  readonly bitsSaved: bigint
}

export interface GlobalRefactorReport {
  readonly originalSkillCount: bigint
  readonly refactoredTemplateCount: bigint
  readonly singletonSkillCount: bigint
  readonly collapsedFamilies: readonly RefactoredSkillFamily[]
  readonly singletons: readonly ConcreteSkillDefinition[]
  readonly instantiationIndex: ReadonlyMap<string, SkillInstantiationRecord>
  readonly templateIndex: ReadonlyMap<string, ParameterizedSkillTemplate>
  readonly beforeBits: bigint
  readonly afterBits: bigint
  readonly bitsSaved: bigint
  readonly strictMdlReduction: boolean
  readonly kraftBefore: KraftVerificationReport
  readonly kraftAfter: KraftVerificationReport
  readonly behavioralPreservationVerified: boolean
  readonly verifiedChecksCount: bigint
}

export function evalSkillProgram(
  program: SkillProgram,
  inputs: readonly bigint[],
  params: readonly bigint[] = [],
): bigint {
  switch (program.kind) {
    case 'input':
      return inputs[program.index] ?? 0n
    case 'const':
      return program.value
    case 'param':
      return params[program.slot] ?? 0n
    case 'op': {
      const lv = evalSkillProgram(program.left, inputs, params)
      const rv = evalSkillProgram(program.right, inputs, params)
      switch (program.op) {
        case 'add':
          return lv + rv
        case 'sub':
          return lv - rv
        case 'mul':
          return lv * rv
        case 'mod':
          return rv === 0n ? 0n : bigintMod(lv, bigintAbs(rv))
        case 'div_floor': {
          if (rv === 0n) {
            return 0n
          }
          const q = lv / rv
          const r = lv % rv
          if (r !== 0n && (lv < 0n) !== (rv < 0n)) {
            return q - 1n
          }
          return q
        }
        case 'max':
          return lv >= rv ? lv : rv
        case 'min':
          return lv <= rv ? lv : rv
        case 'xor':
          return lv ^ rv
      }
    }
    case 'seq': {
      let curInputs = [...inputs]
      let last = curInputs[0] ?? 0n
      for (const step of program.steps) {
        last = evalSkillProgram(step, curInputs, params)
        curInputs = [last, ...curInputs.slice(1)]
      }
      return last
    }
  }
}

export function skillProgramBits(program: SkillProgram): bigint {
  switch (program.kind) {
    case 'input':
      return 3n + eliasGammaNonNegBits(BigInt(program.index))
    case 'const':
      return 3n + eliasGammaSignedBits(program.value)
    case 'param':
      return 3n + eliasGammaNonNegBits(BigInt(program.slot))
    case 'op':
      return 3n + 3n + skillProgramBits(program.left) + skillProgramBits(program.right)
    case 'seq': {
      let sum = 3n + eliasGammaNonNegBits(BigInt(program.steps.length))
      for (const step of program.steps) {
        sum += skillProgramBits(step)
      }
      return sum
    }
  }
}

export function programSkeletonKey(program: SkillProgram): string {
  switch (program.kind) {
    case 'input':
      return `in(${program.index})`
    case 'const':
      return 'C'
    case 'param':
      return `P(${program.slot})`
    case 'op':
      return `op(${program.op},${programSkeletonKey(program.left)},${programSkeletonKey(program.right)})`
    case 'seq':
      return `seq(${program.steps.map(programSkeletonKey).join(';')})`
  }
}

export interface AntiUnificationResult {
  readonly compatible: boolean
  readonly template: SkillProgram | null
  readonly arity: number
  readonly argTuples: readonly (readonly bigint[])[]
}

/**
 * Exact Plotkin parametric anti-unification over a family of `SkillProgram` ASTs.
 * Identical constant tuples across multiple AST sites collapse cleanly to a SINGLE shared
 * parameter slot `param(slot)`.
 */
export function antiUnifySkillPrograms(programs: readonly SkillProgram[]): AntiUnificationResult {
  if (programs.length === 0) {
    return Object.freeze({ compatible: false, template: null, arity: 0, argTuples: Object.freeze([]) })
  }
  const n = programs.length
  const slotByTupleKey = new Map<string, number>()
  const paramColumns: (readonly bigint[])[] = []
  let compatible = true

  const merge = (nodes: readonly SkillProgram[]): SkillProgram => {
    const first = nodes[0]!
    for (let i = 1; i < n; i += 1) {
      if (nodes[i]!.kind !== first.kind) {
        compatible = false
        return first
      }
    }
    switch (first.kind) {
      case 'input': {
        for (let i = 1; i < n; i += 1) {
          const cur = nodes[i]!
          if (cur.kind !== 'input' || cur.index !== first.index) {
            compatible = false
            return first
          }
        }
        return first
      }
      case 'param': {
        for (let i = 1; i < n; i += 1) {
          const cur = nodes[i]!
          if (cur.kind !== 'param' || cur.slot !== first.slot) {
            compatible = false
            return first
          }
        }
        return first
      }
      case 'const': {
        const vals: bigint[] = []
        let allSame = true
        for (let i = 0; i < n; i += 1) {
          const cur = nodes[i]!
          if (cur.kind !== 'const') {
            compatible = false
            return first
          }
          vals.push(cur.value)
          if (cur.value !== first.value) {
            allSame = false
          }
        }
        if (allSame) {
          return first
        }
        const key = vectorKey(vals)
        let slot = slotByTupleKey.get(key)
        if (slot === undefined) {
          slot = paramColumns.length
          slotByTupleKey.set(key, slot)
          paramColumns.push(Object.freeze(vals))
        }
        return Object.freeze({ kind: 'param', slot })
      }
      case 'op': {
        const lefts: SkillProgram[] = []
        const rights: SkillProgram[] = []
        for (let i = 0; i < n; i += 1) {
          const cur = nodes[i]!
          if (cur.kind !== 'op' || cur.op !== first.op) {
            compatible = false
            return first
          }
          lefts.push(cur.left)
          rights.push(cur.right)
        }
        return Object.freeze({
          kind: 'op',
          op: first.op,
          left: merge(lefts),
          right: merge(rights),
        })
      }
      case 'seq': {
        const len = first.steps.length
        for (let i = 1; i < n; i += 1) {
          const cur = nodes[i]!
          if (cur.kind !== 'seq' || cur.steps.length !== len) {
            compatible = false
            return first
          }
        }
        const mergedSteps: SkillProgram[] = []
        for (let sIdx = 0; sIdx < len; sIdx += 1) {
          const column: SkillProgram[] = []
          for (let i = 0; i < n; i += 1) {
            const cur = nodes[i]!
            if (cur.kind === 'seq') {
              column.push(cur.steps[sIdx]!)
            }
          }
          mergedSteps.push(merge(column))
        }
        return Object.freeze({ kind: 'seq', steps: Object.freeze(mergedSteps) })
      }
    }
  }

  const template = merge(programs)
  if (!compatible) {
    return Object.freeze({ compatible: false, template: null, arity: 0, argTuples: Object.freeze([]) })
  }

  const arity = paramColumns.length
  const argTuples: (readonly bigint[])[] = []
  for (let i = 0; i < n; i += 1) {
    const tuple: bigint[] = []
    for (let p = 0; p < arity; p += 1) {
      tuple.push(paramColumns[p]![i] ?? 0n)
    }
    argTuples.push(Object.freeze(tuple))
  }

  return Object.freeze({
    compatible: true,
    template,
    arity,
    argTuples: Object.freeze(argTuples),
  })
}

/**
 * Global Library Refactoring Engine:
 * Partitions a library of `N` concrete skills into structural equivalence families, applies
 * exact Plotkin parametric anti-unification to collapse redundant specializations into single
 * parameterized general skills + compact instantiations, and certifies:
 *   1. Strict two-part MDL reduction (`afterBits < beforeBits`),
 *   2. Exact full-alphabet Kraft validity (`sum 2^{-l_i} + 2^{-l_stop} <= 1`),
 *   3. 100% behavioral preservation on every original skill across all test inputs.
 */
export function refactorSkillLibraryGlobally(
  skills: readonly ConcreteSkillDefinition[],
  testInputs: readonly (readonly bigint[])[],
): GlobalRefactorReport {
  const sortedSkills = [...skills].sort((a, b) => compareCodepoint(a.id, b.id))
  const n = sortedSkills.length
  const beforeSymbolBits = n === 0 ? 1n : bigintIntLog2Ceil(BigInt(n + 1))
  const beforeBitLengths: bigint[] = Array.from({ length: n }, () => beforeSymbolBits)
  const kraftBefore = verifyFullAlphabetKraft(beforeBitLengths, beforeSymbolBits)

  let beforeBits = eliasGammaNonNegBits(BigInt(n))
  const perSkillBeforeBits = new Map<string, bigint>()
  for (const s of sortedSkills) {
    const bits = beforeSymbolBits + skillProgramBits(s.program)
    perSkillBeforeBits.set(s.id, bits)
    beforeBits += bits
  }

  // Partition into structural skeleton families
  const buckets = new Map<string, ConcreteSkillDefinition[]>()
  for (const s of sortedSkills) {
    const skel = programSkeletonKey(s.program)
    let list = buckets.get(skel)
    if (list === undefined) {
      list = []
      buckets.set(skel, list)
    }
    list.push(s)
  }

  const sortedBucketKeys = [...buckets.keys()].sort(compareCodepoint)
  const preliminaryFamilies: {
    readonly members: readonly ConcreteSkillDefinition[]
    readonly template: SkillProgram
    readonly arity: number
    readonly argTuples: readonly (readonly bigint[])[]
  }[] = []
  const singletons: ConcreteSkillDefinition[] = []

  // First pass: identify candidate families that are anti-unifiable and behaviorally exact
  let verifiedChecks = 0n
  let allBehaviorsExact = true

  for (const key of sortedBucketKeys) {
    const members = buckets.get(key)!
    if (members.length < 2) {
      singletons.push(...members)
      continue
    }
    const au = antiUnifySkillPrograms(members.map(m => m.program))
    if (!au.compatible || au.template === null) {
      singletons.push(...members)
      continue
    }
    // Verify 100% behavioral preservation across ALL test inputs before considering admission
    let familyExact = true
    for (let i = 0; i < members.length; i += 1) {
      const orig = members[i]!
      const args = au.argTuples[i]!
      for (const input of testInputs) {
        verifiedChecks += 1n
        const expected = evalSkillProgram(orig.program, input)
        const actual = evalSkillProgram(au.template, input, args)
        if (actual !== expected) {
          familyExact = false
          allBehaviorsExact = false
          break
        }
      }
      if (!familyExact) {
        break
      }
    }
    if (!familyExact) {
      singletons.push(...members)
      continue
    }
    preliminaryFamilies.push({
      members,
      template: au.template,
      arity: au.arity,
      argTuples: au.argTuples,
    })
  }

  // Compute refactored alphabet size (accepted templates + singletons + KRAFT_STOP_TOKEN)
  // Filter families greedily on exact MDL reduction using the true post-refactor symbol code length
  const acceptedFamilies: RefactoredSkillFamily[] = []
  const finalSingletons: ConcreteSkillDefinition[] = [...singletons]

  // Upper bound symbol bits for exact admission gating
  const tentativeSymbolCount = preliminaryFamilies.length + finalSingletons.length
  const tentativeRefBits = tentativeSymbolCount === 0 ? 1n : bigintIntLog2Ceil(BigInt(tentativeSymbolCount + 1))

  for (let fIdx = 0; fIdx < preliminaryFamilies.length; fIdx += 1) {
    const fam = preliminaryFamilies[fIdx]!
    const templateId = `family_${fIdx}`
    const templateBodyBits = skillProgramBits(fam.template) + eliasGammaNonNegBits(BigInt(fam.arity))
    let familyBeforeBits = 0n
    for (const m of fam.members) {
      familyBeforeBits += perSkillBeforeBits.get(m.id) ?? 0n
    }

    let familyInstBits = 0n
    const instRecords: SkillInstantiationRecord[] = []
    for (let i = 0; i < fam.members.length; i += 1) {
      const m = fam.members[i]!
      const args = fam.argTuples[i]!
      let recBits = tentativeRefBits
      for (const a of args) {
        recBits += eliasGammaSignedBits(a)
      }
      familyInstBits += recBits
      instRecords.push(
        Object.freeze({
          originalId: m.id,
          templateId,
          args,
          instantiationBits: recBits,
        }),
      )
    }

    const familyAfterBits = tentativeRefBits + templateBodyBits + familyInstBits
    if (familyAfterBits < familyBeforeBits) {
      const tpl: ParameterizedSkillTemplate = Object.freeze({
        id: templateId,
        arity: fam.arity,
        template: fam.template,
        descriptionBits: templateBodyBits,
        memberIds: Object.freeze(fam.members.map(m => m.id)),
      })
      acceptedFamilies.push(
        Object.freeze({
          template: tpl,
          instantiations: Object.freeze(instRecords),
          beforeBits: familyBeforeBits,
          afterBits: familyAfterBits,
          bitsSaved: familyBeforeBits - familyAfterBits,
        }),
      )
    } else {
      finalSingletons.push(...fam.members)
    }
  }

  finalSingletons.sort((a, b) => compareCodepoint(a.id, b.id))

  // Compute exact final symbol code lengths and full-alphabet Kraft proof
  const finalAlphabetCount = acceptedFamilies.length + finalSingletons.length
  const finalSymbolBits =
    finalAlphabetCount === 0 ? 1n : bigintIntLog2Ceil(BigInt(finalAlphabetCount + 1))
  const afterBitLengths: bigint[] = Array.from({ length: finalAlphabetCount }, () => finalSymbolBits)
  const kraftAfter = verifyFullAlphabetKraft(afterBitLengths, finalSymbolBits)

  let afterBits =
    eliasGammaNonNegBits(BigInt(acceptedFamilies.length)) +
    eliasGammaNonNegBits(BigInt(finalSingletons.length))
  const instantiationIndex = new Map<string, SkillInstantiationRecord>()
  const templateIndex = new Map<string, ParameterizedSkillTemplate>()

  const finalizedFamilies: RefactoredSkillFamily[] = []
  for (const fam of acceptedFamilies) {
    templateIndex.set(fam.template.id, fam.template)
    let instTotal = 0n
    const updatedInsts: SkillInstantiationRecord[] = []
    for (const rec of fam.instantiations) {
      let rBits = finalSymbolBits
      for (const a of rec.args) {
        rBits += eliasGammaSignedBits(a)
      }
      instTotal += rBits
      const updated = Object.freeze({
        originalId: rec.originalId,
        templateId: rec.templateId,
        args: rec.args,
        instantiationBits: rBits,
      })
      updatedInsts.push(updated)
      instantiationIndex.set(updated.originalId, updated)
    }
    const exactFamAfter = finalSymbolBits + fam.template.descriptionBits + instTotal
    afterBits += exactFamAfter
    finalizedFamilies.push(
      Object.freeze({
        template: fam.template,
        instantiations: Object.freeze(updatedInsts),
        beforeBits: fam.beforeBits,
        afterBits: exactFamAfter,
        bitsSaved: fam.beforeBits - exactFamAfter,
      }),
    )
  }

  for (const s of finalSingletons) {
    afterBits += finalSymbolBits + skillProgramBits(s.program)
    for (const input of testInputs) {
      verifiedChecks += 1n
      void evalSkillProgram(s.program, input)
    }
  }

  // Ensure every original skill is accounted for cleanly
  const totalCovered =
    finalSingletons.length +
    finalizedFamilies.reduce((acc, fam) => acc + fam.instantiations.length, 0)
  const behavioralPreservationVerified = allBehaviorsExact && totalCovered === n

  return Object.freeze({
    originalSkillCount: BigInt(n),
    refactoredTemplateCount: BigInt(finalizedFamilies.length),
    singletonSkillCount: BigInt(finalSingletons.length),
    collapsedFamilies: Object.freeze(finalizedFamilies),
    singletons: Object.freeze(finalSingletons),
    instantiationIndex,
    templateIndex,
    beforeBits,
    afterBits,
    bitsSaved: beforeBits - afterBits,
    strictMdlReduction: afterBits < beforeBits,
    kraftBefore,
    kraftAfter,
    behavioralPreservationVerified,
    verifiedChecksCount: verifiedChecks,
  })
}

// ============================================================================
// 3C. Engine 3C: Online Distribution-Shift Evictor (Pure-Integer Decay + Ski-Rental)
// ============================================================================

export const EVICTOR_UTILITY_SCALE = 1024n

export interface EvictableSkillSpec {
  readonly id: string
  readonly regimeTag: string
  readonly descriptionBits: bigint
  readonly discoveryCost: bigint
}

export interface EvictorTaskEvent {
  readonly step: bigint
  readonly skill: EvictableSkillSpec
  readonly baseCost: bigint
  readonly reuseCost: bigint
}

export interface OnlineSkillEvictorConfig {
  /** Hard active skill capacity cap B_mem_skills. */
  readonly maxSkills: number
  /** Hard active description-length bit cap B_dl_cap. */
  readonly maxDescriptionBits: bigint
  /** Pure-integer multiplicative decay numerator (default 3n for u <- (3 * u) / 4 + savings). */
  readonly decayNum?: bigint
  /** Pure-integer multiplicative decay denominator (default 4n for u <- (3 * u) / 4 + savings). */
  readonly decayDen?: bigint
  /** Strict utility margin required to evict existing skills (default 1n). */
  readonly minEvictionMargin?: bigint
}

export interface ActiveSkillRecord {
  readonly spec: EvictableSkillSpec
  readonly utility: bigint
  readonly uses: bigint
  readonly admittedStep: bigint
  readonly lastUsedStep: bigint
}

export interface EvictionStepResult {
  readonly step: bigint
  readonly skillId: string
  readonly hit: boolean
  readonly promotedNow: boolean
  readonly evictedIds: readonly string[]
  readonly stepCost: bigint
  readonly activeSkillCount: number
  readonly activeDescriptionBits: bigint
}

export interface EvictorSummary {
  readonly totalSteps: bigint
  readonly totalCost: bigint
  readonly totalHits: bigint
  readonly totalPromotions: bigint
  readonly totalEvictions: bigint
  readonly maxActiveSkillsObserved: number
  readonly maxActiveBitsObserved: bigint
  readonly activeSkillIds: readonly string[]
  readonly activeDescriptionBits: bigint
  readonly capacityInvariantsHeld: boolean
}

interface MutableSkillEntry {
  readonly spec: EvictableSkillSpec
  utility: bigint
  rentAccumulated: bigint
  uses: bigint
  admittedStep: bigint
  lastUsedStep: bigint
}

/**
 * Pure-integer Recency-Weighted Ski-Rental Online Skill Evictor for non-stationary streams.
 *
 * Enforces hard `B_mem_skills` and `B_dl_cap` bounds at EVERY step using exact BigInt
 * shift-decay `u <- (decayNum * u) / decayDen + savings * SCALE` (default `3/4` decay)
 * paired with Ski-Rental promotion thresholds so 1-off noise tasks never thrash the library
 * while stale Regime-A skills are cleanly evicted when Regime B arrives.
 */
export class OnlineSkillEvictor {
  readonly maxSkills: number
  readonly maxDescriptionBits: bigint
  readonly decayNum: bigint
  readonly decayDen: bigint
  readonly minEvictionMargin: bigint

  private readonly active = new Map<string, MutableSkillEntry>()
  private readonly shadow = new Map<string, MutableSkillEntry>()
  private activeBits = 0n
  private totalSteps = 0n
  private totalCost = 0n
  private totalHits = 0n
  private totalPromotions = 0n
  private totalEvictions = 0n
  private maxActiveSkillsObserved = 0
  private maxActiveBitsObserved = 0n

  constructor(config: OnlineSkillEvictorConfig) {
    if (config.maxSkills < 1) {
      throw new Error('OnlineSkillEvictor maxSkills must be >= 1')
    }
    if (config.maxDescriptionBits < 1n) {
      throw new Error('OnlineSkillEvictor maxDescriptionBits must be >= 1')
    }
    this.maxSkills = config.maxSkills
    this.maxDescriptionBits = config.maxDescriptionBits
    this.decayNum = config.decayNum ?? 3n
    this.decayDen = config.decayDen ?? 4n
    if (this.decayDen <= 0n || this.decayNum < 0n || this.decayNum >= this.decayDen) {
      throw new Error('OnlineSkillEvictor requires 0 <= decayNum < decayDen')
    }
    this.minEvictionMargin = config.minEvictionMargin ?? 1n
  }

  private decayAll(): void {
    for (const entry of this.active.values()) {
      entry.utility = (entry.utility * this.decayNum) / this.decayDen
    }
    for (const entry of this.shadow.values()) {
      entry.utility = (entry.utility * this.decayNum) / this.decayDen
      entry.rentAccumulated = (entry.rentAccumulated * this.decayNum) / this.decayDen
    }
  }

  observe(event: EvictorTaskEvent): EvictionStepResult {
    this.totalSteps += 1n
    this.decayAll()

    const { step, skill, baseCost, reuseCost } = event
    const savings = baseCost > reuseCost ? baseCost - reuseCost : 0n
    const scaledSavings = savings * EVICTOR_UTILITY_SCALE

    const existing = this.active.get(skill.id)
    if (existing !== undefined) {
      existing.utility += scaledSavings
      existing.uses += 1n
      existing.lastUsedStep = step
      this.totalHits += 1n
      this.totalCost += reuseCost
      return Object.freeze({
        step,
        skillId: skill.id,
        hit: true,
        promotedNow: false,
        evictedIds: Object.freeze([]),
        stepCost: reuseCost,
        activeSkillCount: this.active.size,
        activeDescriptionBits: this.activeBits,
      })
    }

    // Skill not currently active: pay base execution cost (rent) and update shadow tracker
    let stepCost = baseCost
    let promotedNow = false
    const evictedIds: string[] = []

    if (savings > 0n && skill.descriptionBits <= this.maxDescriptionBits) {
      let cand = this.shadow.get(skill.id)
      if (cand === undefined) {
        cand = {
          spec: skill,
          utility: 0n,
          rentAccumulated: 0n,
          uses: 0n,
          admittedStep: -1n,
          lastUsedStep: step,
        }
        this.shadow.set(skill.id, cand)
      }
      cand.utility += scaledSavings
      cand.rentAccumulated += savings
      cand.uses += 1n
      cand.lastUsedStep = step

      // Ski-Rental promotion gate: promote once recency-weighted rent meets discovery cost
      const skiRentalReady =
        cand.rentAccumulated >= skill.discoveryCost ||
        cand.utility >= skill.discoveryCost * EVICTOR_UTILITY_SCALE

      if (skiRentalReady) {
        const fitsDirectly =
          this.active.size + 1 <= this.maxSkills &&
          this.activeBits + skill.descriptionBits <= this.maxDescriptionBits

        if (fitsDirectly) {
          this.shadow.delete(skill.id)
          cand.admittedStep = step
          this.active.set(skill.id, cand)
          this.activeBits += skill.descriptionBits
          stepCost += skill.discoveryCost
          promotedNow = true
          this.totalPromotions += 1n
        } else {
          // Select minimal lowest-utility active prefix freeing required slots and B_dl bits
          const rankedActive = [...this.active.values()].sort((a, b) => {
            if (a.utility !== b.utility) {
              return a.utility < b.utility ? -1 : 1
            }
            if (a.lastUsedStep !== b.lastUsedStep) {
              return a.lastUsedStep < b.lastUsedStep ? -1 : 1
            }
            return compareCodepoint(a.spec.id, b.spec.id)
          })

          const victims: MutableSkillEntry[] = []
          let freedBits = 0n
          let victimsUtility = 0n
          for (const entry of rankedActive) {
            victims.push(entry)
            freedBits += entry.spec.descriptionBits
            victimsUtility += entry.utility
            const nextCount = this.active.size - victims.length + 1
            const nextBits = this.activeBits - freedBits + skill.descriptionBits
            if (nextCount <= this.maxSkills && nextBits <= this.maxDescriptionBits) {
              break
            }
          }

          const canFitAfterEviction =
            this.active.size - victims.length + 1 <= this.maxSkills &&
            this.activeBits - freedBits + skill.descriptionBits <= this.maxDescriptionBits

          if (canFitAfterEviction && cand.utility > victimsUtility + this.minEvictionMargin) {
            for (const v of victims) {
              this.active.delete(v.spec.id)
              this.activeBits -= v.spec.descriptionBits
              evictedIds.push(v.spec.id)
              this.totalEvictions += 1n
            }
            this.shadow.delete(skill.id)
            cand.admittedStep = step
            this.active.set(skill.id, cand)
            this.activeBits += skill.descriptionBits
            stepCost += skill.discoveryCost
            promotedNow = true
            this.totalPromotions += 1n
          }
        }
      }
    }

    this.totalCost += stepCost
    if (this.active.size > this.maxActiveSkillsObserved) {
      this.maxActiveSkillsObserved = this.active.size
    }
    if (this.activeBits > this.maxActiveBitsObserved) {
      this.maxActiveBitsObserved = this.activeBits
    }

    return Object.freeze({
      step,
      skillId: skill.id,
      hit: false,
      promotedNow,
      evictedIds: Object.freeze(evictedIds),
      stepCost,
      activeSkillCount: this.active.size,
      activeDescriptionBits: this.activeBits,
    })
  }

  activeSkills(): readonly ActiveSkillRecord[] {
    return Object.freeze(
      [...this.active.values()]
        .sort((a, b) => compareCodepoint(a.spec.id, b.spec.id))
        .map(e =>
          Object.freeze({
            spec: e.spec,
            utility: e.utility,
            uses: e.uses,
            admittedStep: e.admittedStep,
            lastUsedStep: e.lastUsedStep,
          }),
        ),
    )
  }

  summary(): EvictorSummary {
    const ids = [...this.active.keys()].sort(compareCodepoint)
    return Object.freeze({
      totalSteps: this.totalSteps,
      totalCost: this.totalCost,
      totalHits: this.totalHits,
      totalPromotions: this.totalPromotions,
      totalEvictions: this.totalEvictions,
      maxActiveSkillsObserved: this.maxActiveSkillsObserved,
      maxActiveBitsObserved: this.maxActiveBitsObserved,
      activeSkillIds: Object.freeze(ids),
      activeDescriptionBits: this.activeBits,
      capacityInvariantsHeld:
        this.maxActiveSkillsObserved <= this.maxSkills &&
        this.maxActiveBitsObserved <= this.maxDescriptionBits,
    })
  }
}

export interface DistributionShiftBenchmarkReport {
  readonly totalSteps: bigint
  readonly shiftStep: bigint
  readonly evictor: EvictorSummary
  readonly staticNoEviction: EvictorSummary
  readonly naiveFifo: EvictorSummary
  readonly evictorRegimeBHits: bigint
  readonly staticRegimeBHits: bigint
  readonly fifoRegimeBHits: bigint
  readonly evictorBeatsStatic: boolean
  readonly evictorBeatsFifo: boolean
}

/**
 * Deterministic 100-step non-stationary distribution-shift benchmark:
 * - Steps `0..49` (Regime A): 4 recurring Regime-A skills + periodic 1-off noise tasks.
 * - Steps `50..99` (Regime B): abrupt shift to 4 recurring Regime-B skills + periodic 1-off noise tasks.
 * - Hard capacity `maxSkills = 4`, `maxDescriptionBits = 64n`.
 * Compares `OnlineSkillEvictor` against both `StaticNoEviction` (frozen at cap) and
 * `NaiveFifo` (blind first-in-first-out eviction) on the exact same stream.
 */
export function runDistributionShiftEvictionBenchmark(): DistributionShiftBenchmarkReport {
  const maxSkills = 4
  const maxDescriptionBits = 64n
  const shiftStep = 50n
  const totalSteps = 100n

  const regimeASkills: readonly EvictableSkillSpec[] = Array.from({ length: 4 }, (_, i) =>
    Object.freeze({
      id: `regime_a_skill_${i}`,
      regimeTag: 'regime_a',
      descriptionBits: 16n,
      discoveryCost: 24n,
    }),
  )
  const regimeBSkills: readonly EvictableSkillSpec[] = Array.from({ length: 4 }, (_, i) =>
    Object.freeze({
      id: `regime_b_skill_${i}`,
      regimeTag: 'regime_b',
      descriptionBits: 16n,
      discoveryCost: 24n,
    }),
  )

  const events: EvictorTaskEvent[] = []
  for (let t = 0n; t < totalSteps; t += 1n) {
    // Inject a 1-off non-recurring noise task every 7 steps to stress thrashing resistance
    if (t % 7n === 6n) {
      events.push(
        Object.freeze({
          step: t,
          skill: Object.freeze({
            id: `noise_once_${t.toString()}`,
            regimeTag: 'noise',
            descriptionBits: 16n,
            discoveryCost: 24n,
          }),
          baseCost: 20n,
          reuseCost: 4n,
        }),
      )
      continue
    }
    const idx = Number(t % 4n)
    const spec = t < shiftStep ? regimeASkills[idx]! : regimeBSkills[idx]!
    events.push(
      Object.freeze({
        step: t,
        skill: spec,
        baseCost: 20n,
        reuseCost: 4n,
      }),
    )
  }

  // 1. Run OnlineSkillEvictor
  const evictor = new OnlineSkillEvictor({
    maxSkills,
    maxDescriptionBits,
    decayNum: 3n,
    decayDen: 4n,
    minEvictionMargin: 1n,
  })
  let evictorRegimeBHits = 0n
  for (const ev of events) {
    const res = evictor.observe(ev)
    if (ev.step >= shiftStep && res.hit && ev.skill.regimeTag === 'regime_b') {
      evictorRegimeBHits += 1n
    }
  }

  // 2. Run StaticNoEviction baseline (Ski-Rental admission up to cap, then never evicts)
  const staticActive = new Map<string, EvictableSkillSpec>()
  const staticRent = new Map<string, bigint>()
  let staticBits = 0n
  let staticCost = 0n
  let staticHits = 0n
  let staticPromotions = 0n
  let staticRegimeBHits = 0n
  let staticMaxCount = 0
  let staticMaxBits = 0n

  for (const ev of events) {
    if (staticActive.has(ev.skill.id)) {
      staticCost += ev.reuseCost
      staticHits += 1n
      if (ev.step >= shiftStep && ev.skill.regimeTag === 'regime_b') {
        staticRegimeBHits += 1n
      }
      continue
    }
    staticCost += ev.baseCost
    const savings = ev.baseCost - ev.reuseCost
    const nextRent = (staticRent.get(ev.skill.id) ?? 0n) + savings
    staticRent.set(ev.skill.id, nextRent)
    if (
      nextRent >= ev.skill.discoveryCost &&
      staticActive.size + 1 <= maxSkills &&
      staticBits + ev.skill.descriptionBits <= maxDescriptionBits
    ) {
      staticActive.set(ev.skill.id, ev.skill)
      staticBits += ev.skill.descriptionBits
      staticCost += ev.skill.discoveryCost
      staticPromotions += 1n
      if (staticActive.size > staticMaxCount) {
        staticMaxCount = staticActive.size
      }
      if (staticBits > staticMaxBits) {
        staticMaxBits = staticBits
      }
    }
  }

  const staticSummary: EvictorSummary = Object.freeze({
    totalSteps,
    totalCost: staticCost,
    totalHits: staticHits,
    totalPromotions: staticPromotions,
    totalEvictions: 0n,
    maxActiveSkillsObserved: staticMaxCount,
    maxActiveBitsObserved: staticMaxBits,
    activeSkillIds: Object.freeze([...staticActive.keys()].sort(compareCodepoint)),
    activeDescriptionBits: staticBits,
    capacityInvariantsHeld: staticMaxCount <= maxSkills && staticMaxBits <= maxDescriptionBits,
  })

  // 3. Run NaiveFifo baseline (admits every unseen skill immediately, evicting oldest FIFO)
  const fifoQueue: EvictableSkillSpec[] = []
  const fifoActive = new Map<string, EvictableSkillSpec>()
  let fifoBits = 0n
  let fifoCost = 0n
  let fifoHits = 0n
  let fifoPromotions = 0n
  let fifoEvictions = 0n
  let fifoRegimeBHits = 0n
  let fifoMaxCount = 0
  let fifoMaxBits = 0n

  for (const ev of events) {
    if (fifoActive.has(ev.skill.id)) {
      fifoCost += ev.reuseCost
      fifoHits += 1n
      if (ev.step >= shiftStep && ev.skill.regimeTag === 'regime_b') {
        fifoRegimeBHits += 1n
      }
      continue
    }
    fifoCost += ev.baseCost + ev.skill.discoveryCost
    while (
      fifoQueue.length > 0 &&
      (fifoActive.size + 1 > maxSkills || fifoBits + ev.skill.descriptionBits > maxDescriptionBits)
    ) {
      const oldest = fifoQueue.shift()!
      fifoActive.delete(oldest.id)
      fifoBits -= oldest.descriptionBits
      fifoEvictions += 1n
    }
    if (fifoActive.size + 1 <= maxSkills && fifoBits + ev.skill.descriptionBits <= maxDescriptionBits) {
      fifoQueue.push(ev.skill)
      fifoActive.set(ev.skill.id, ev.skill)
      fifoBits += ev.skill.descriptionBits
      fifoPromotions += 1n
      if (fifoActive.size > fifoMaxCount) {
        fifoMaxCount = fifoActive.size
      }
      if (fifoBits > fifoMaxBits) {
        fifoMaxBits = fifoBits
      }
    }
  }

  const fifoSummary: EvictorSummary = Object.freeze({
    totalSteps,
    totalCost: fifoCost,
    totalHits: fifoHits,
    totalPromotions: fifoPromotions,
    totalEvictions: fifoEvictions,
    maxActiveSkillsObserved: fifoMaxCount,
    maxActiveBitsObserved: fifoMaxBits,
    activeSkillIds: Object.freeze([...fifoActive.keys()].sort(compareCodepoint)),
    activeDescriptionBits: fifoBits,
    capacityInvariantsHeld: fifoMaxCount <= maxSkills && fifoMaxBits <= maxDescriptionBits,
  })

  const evictorSummary = evictor.summary()
  return Object.freeze({
    totalSteps,
    shiftStep,
    evictor: evictorSummary,
    staticNoEviction: staticSummary,
    naiveFifo: fifoSummary,
    evictorRegimeBHits,
    staticRegimeBHits,
    fifoRegimeBHits,
    evictorBeatsStatic:
      evictorSummary.totalCost < staticSummary.totalCost && evictorRegimeBHits > staticRegimeBHits,
    evictorBeatsFifo:
      evictorSummary.totalCost < fifoSummary.totalCost && evictorRegimeBHits >= fifoRegimeBHits,
  })
}
