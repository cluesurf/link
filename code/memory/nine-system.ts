/**
 * Pure-Discrete Ternary VSA, Exact-Integer Associative Memory, and
 * Nine-System Witness Memory Architecture for @cluesurf/link.
 *
 * Strictly discrete, 100% deterministic, zero floating-point arithmetic,
 * zero random numbers, and zero wall-clock gating.
 */

import {
  INF_COST,
  ONE_RATIO,
  StateQuotient,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintPow,
  costEq,
  costLt,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioGe,
  ratioLe,
  ratioLt,
  ratioMax,
  ratioMin,
  ratioMul,
  ratioSub,
  type DiscreteCost,
  type ExactRatio,
} from '../base/minimal-kernel'

export type BalancedTrit = -1n | 0n | 1n

export type MemorySystemKind =
  | 'sensory'
  | 'working'
  | 'episodic'
  | 'semantic'
  | 'procedural'
  | 'predictive'
  | 'problem'
  | 'failure'
  | 'metacognitive'

// ============================================================================
// Pure-BigInt Vector, Rational, and Algebraic Finite-Field Primitives
// ============================================================================

export function dotBigInt(a: readonly bigint[], b: readonly bigint[]): bigint {
  if (a.length !== b.length) {
    throw new Error(`Vector dimension mismatch: ${a.length} vs ${b.length}`)
  }
  let acc = 0n
  for (let i = 0; i < a.length; i += 1) {
    acc += (a[i] ?? 0n) * (b[i] ?? 0n)
  }
  return acc
}

export function squaredNormBigInt(v: readonly bigint[]): bigint {
  return dotBigInt(v, v)
}

export function squaredL2BigInt(a: readonly bigint[], b: readonly bigint[]): bigint {
  if (a.length !== b.length) {
    throw new Error(`Vector dimension mismatch: ${a.length} vs ${b.length}`)
  }
  let acc = 0n
  for (let i = 0; i < a.length; i += 1) {
    const diff = (a[i] ?? 0n) - (b[i] ?? 0n)
    acc += diff * diff
  }
  return acc
}

export function hammingAgreementBigInt(a: readonly bigint[], b: readonly bigint[]): bigint {
  if (a.length !== b.length) {
    throw new Error(`Vector dimension mismatch: ${a.length} vs ${b.length}`)
  }
  let matches = 0n
  for (let i = 0; i < a.length; i += 1) {
    if ((a[i] ?? 0n) === (b[i] ?? 0n)) {
      matches += 1n
    }
  }
  return matches
}

export function hammingDistanceBigInt(a: readonly bigint[], b: readonly bigint[]): bigint {
  return BigInt(a.length) - hammingAgreementBigInt(a, b)
}

/**
 * Exact non-negative squared cosine similarity dot(a, b)^2 / (||a||^2 * ||b||^2) over Q.
 * Eliminates square roots completely while remaining algebraically exact.
 */
export function exactCosineSquaredRatio(a: readonly bigint[], b: readonly bigint[]): ExactRatio {
  if (a.length === 0 || a.length !== b.length) {
    return ZERO_RATIO
  }
  const na = squaredNormBigInt(a)
  const nb = squaredNormBigInt(b)
  if (na === 0n || nb === 0n) {
    return ZERO_RATIO
  }
  const d = dotBigInt(a, b)
  return makeRatio(d * d, na * nb)
}

/**
 * Signed order-preserving cosine-squared similarity:
 *   sign(dot(a, b)) * dot(a, b)^2 / (||a||^2 * ||b||^2) in [-1, 1].
 * Strictly monotonic with continuous cosine similarity on [-1, 1] using zero roots.
 */
export function signedCosineSquaredRatio(a: readonly bigint[], b: readonly bigint[]): ExactRatio {
  if (a.length === 0 || a.length !== b.length) {
    return ZERO_RATIO
  }
  const na = squaredNormBigInt(a)
  const nb = squaredNormBigInt(b)
  if (na === 0n || nb === 0n) {
    return ZERO_RATIO
  }
  const d = dotBigInt(a, b)
  if (d === 0n) {
    return ZERO_RATIO
  }
  const sign = d < 0n ? -1n : 1n
  return makeRatio(sign * d * d, na * nb)
}

/** Deterministic nearest-integer division (ties round away from zero symmetrically). */
function roundNearestBigIntDiv(num: bigint, den: bigint): bigint {
  if (den <= 0n) {
    throw new Error(`Denominator must be positive, received ${den.toString()}`)
  }
  if (num >= 0n) {
    return (num + (den >> 1n)) / den
  }
  return -((-num + (den >> 1n)) / den)
}

function vectorsEqualBigInt(a: readonly bigint[], b: readonly bigint[]): boolean {
  if (a.length !== b.length) {
    return false
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) {
      return false
    }
  }
  return true
}

function canonicalKeyDigestHex(text: string): string {
  let h1 = 17n
  let h2 = 31n
  const mod = 2147483647n
  for (let i = 0; i < text.length; i += 1) {
    const ch = BigInt(text.charCodeAt(i))
    const bi = BigInt(i)
    h1 = (h1 * 131n + ch + bi + 1n) % mod
    h2 = (h2 * 257n + ch * 3n + bi + 7n) % mod
  }
  return `${h1.toString(16)}_${h2.toString(16)}`
}

function isPrimeBigInt(n: bigint): boolean {
  if (n < 2n) {
    return false
  }
  if (n === 2n || n === 3n) {
    return true
  }
  if (n % 2n === 0n || n % 3n === 0n) {
    return false
  }
  for (let f = 5n; f * f <= n; f += 6n) {
    if (n % f === 0n || n % (f + 2n) === 0n) {
      return false
    }
  }
  return true
}

function nextPrimeAtLeastBigInt(n: bigint): bigint {
  let cand = n < 17n ? 17n : n % 2n === 0n ? n + 1n : n
  while (!isPrimeBigInt(cand)) {
    cand += 2n
  }
  return cand
}

function buildLegendreTableBigInt(prime: bigint): readonly BalancedTrit[] {
  const pNum = Number(prime)
  const table: BalancedTrit[] = Array.from({ length: pNum }, () => -1n)
  table[0] = 1n
  const half = (prime - 1n) >> 1n
  for (let x = 1n; x <= half; x += 1n) {
    const sq = Number((x * x) % prime)
    table[sq] = 1n
  }
  return table
}

function maxBigInt(a: bigint, b: bigint): bigint {
  return a >= b ? a : b
}

function minInt(a: number, b: number): number {
  return a <= b ? a : b
}

function maxInt(a: number, b: number): number {
  return a >= b ? a : b
}

// ============================================================================
// 1. Balanced Ternary Vector Symbolic Architecture {-1n, 0n, 1n}^D
// ============================================================================

export interface VsaQueryMatch {
  readonly name: string
  readonly dotBigInt: bigint
  readonly hammingAgreement: bigint
  readonly cosineSquaredRatio: ExactRatio
  readonly signedCosineSquaredRatio: ExactRatio
}

export interface VsaQueryResult {
  readonly bestMatch: VsaQueryMatch | null
  readonly separationMargin: ExactRatio
  readonly dotMargin: bigint
  readonly matches: readonly VsaQueryMatch[]
}

function balancedToMod3(t: BalancedTrit): 0n | 1n | 2n {
  if (t === 1n) {
    return 1n
  }
  if (t === -1n) {
    return 2n
  }
  return 0n
}

function mod3ToBalanced(m: bigint): BalancedTrit {
  const r = ((m % 3n) + 3n) % 3n
  if (r === 1n) {
    return 1n
  }
  if (r === 2n) {
    return -1n
  }
  return 0n
}

/**
 * Pure-BigInt Deterministic Balanced Ternary Vector Symbolic Architecture over {-1n, 0n, 1n}^D:
 * - Atomic symbols generated algebraically via finite-field Legendre cubic characters over F_p.
 * - Exact multiplicative bind / unbind (distributive over bundle, self-inverse on dense roles).
 * - Exact bijective Z_3 modular bindModular / unbindModular (lossless even on sparse vectors).
 * - Unbiased symmetric ternary threshold bundle into {-1n, 0n, 1n}^D.
 * - Exact cyclic permute / unpermute for ordered sequences.
 * - Exact bigint dotBigInt, hammingAgreement, and exactCosineSquaredRatio over Q.
 */
export class TernaryVsa {
  readonly dimension: number
  private readonly seed: bigint
  private readonly fieldPrime: bigint
  private readonly legendreTable: readonly BalancedTrit[]
  private readonly codebook = new Map<string, readonly BalancedTrit[]>()

  constructor(dimension = 1024, seed: bigint = 202607n) {
    if (dimension < 16 || !Number.isInteger(dimension)) {
      throw new Error(`TernaryVsa dimension must be an integer >= 16, received ${dimension}`)
    }
    this.dimension = dimension
    this.seed = bigintAbs(seed)
    this.fieldPrime = nextPrimeAtLeastBigInt(BigInt(dimension))
    this.legendreTable = buildLegendreTableBigInt(this.fieldPrime)
  }

  private symbolPolyCoeffs(tag: string): readonly [bigint, bigint, bigint] {
    const p = this.fieldPrime
    const seedMod = this.seed % p
    let b = (1n + seedMod) % p
    let c = (3n + seedMod * 7n) % p
    let d = (5n + seedMod * 13n) % p
    for (let i = 0; i < tag.length; i += 1) {
      const ch = BigInt(tag.charCodeAt(i))
      const bi = BigInt(i)
      b = (b * 131n + ch + bi + 1n) % p
      c = (c * 257n + ch * (bi + 3n) + 7n) % p
      d = (d * 521n + ch * (bi + 5n) + 19n) % p
    }
    return [b, c, d]
  }

  symbol(name: string): readonly BalancedTrit[] {
    const cached = this.codebook.get(name)
    if (cached !== undefined) {
      return cached
    }
    const p = this.fieldPrime
    const [b, c, d] = this.symbolPolyCoeffs(name)
    const vec: BalancedTrit[] = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const bi = BigInt(i)
      const t1 = (bi + b) % p
      const t2 = (t1 * bi + c) % p
      const val = Number((t2 * bi + d) % p)
      vec[i] = this.legendreTable[val] === 1n ? 1n : -1n
    }
    const frozen = Object.freeze(vec)
    this.codebook.set(name, frozen)
    return frozen
  }

  sparseSymbol(name: string, density: ExactRatio = makeRatio(2n, 3n)): readonly BalancedTrit[] {
    const cached = this.codebook.get(name)
    if (cached !== undefined) {
      return cached
    }
    const minDens = makeRatio(1n, 10n)
    const clamped = ratioMin(ONE_RATIO, ratioMax(minDens, density))
    const p = this.fieldPrime
    const cutoff = (clamped.num * p) / clamped.den
    const [b, c, d] = this.symbolPolyCoeffs(`sparse:${name}`)
    const [sb, sc, sd] = this.symbolPolyCoeffs(`mask:${name}`)
    const maskA = 1n + (sb % (p - 1n))
    const vec: BalancedTrit[] = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const bi = BigInt(i)
      const m1 = (maskA * bi + sc) % p
      const maskVal = (m1 * bi + sd) % p
      if (maskVal >= cutoff) {
        vec[i] = 0n
      } else {
        const t1 = (bi + b) % p
        const t2 = (t1 * bi + c) % p
        const val = Number((t2 * bi + d) % p)
        vec[i] = this.legendreTable[val] === 1n ? 1n : -1n
      }
    }
    const frozen = Object.freeze(vec)
    this.codebook.set(name, frozen)
    return frozen
  }

  registerSymbol(name: string, vector: readonly BalancedTrit[]): void {
    this.assertDim(vector)
    this.codebook.set(name, Object.freeze([...vector]))
  }

  symbolNames(): readonly string[] {
    return [...this.codebook.keys()].sort()
  }

  bind(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): readonly BalancedTrit[] {
    this.assertDim(a)
    this.assertDim(b)
    const out: BalancedTrit[] = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const prod = (a[i] ?? 0n) * (b[i] ?? 0n)
      out[i] = prod > 0n ? 1n : prod < 0n ? -1n : 0n
    }
    return Object.freeze(out)
  }

  unbind(composite: readonly BalancedTrit[], role: readonly BalancedTrit[]): readonly BalancedTrit[] {
    return this.bind(composite, role)
  }

  bindModular(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): readonly BalancedTrit[] {
    this.assertDim(a)
    this.assertDim(b)
    const out: BalancedTrit[] = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const ma = balancedToMod3(a[i] ?? 0n)
      const mb = balancedToMod3(b[i] ?? 0n)
      out[i] = mod3ToBalanced(ma + mb)
    }
    return Object.freeze(out)
  }

  unbindModular(composite: readonly BalancedTrit[], role: readonly BalancedTrit[]): readonly BalancedTrit[] {
    this.assertDim(composite)
    this.assertDim(role)
    const out: BalancedTrit[] = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const mc = balancedToMod3(composite[i] ?? 0n)
      const mr = balancedToMod3(role[i] ?? 0n)
      out[i] = mod3ToBalanced(mc - mr)
    }
    return Object.freeze(out)
  }

  bundle(vectors: readonly (readonly BalancedTrit[])[], threshold: bigint = 0n): readonly BalancedTrit[] {
    if (vectors.length === 0) {
      return Object.freeze(new Array<BalancedTrit>(this.dimension).fill(0n))
    }
    const sums: bigint[] = new Array<bigint>(this.dimension).fill(0n)
    for (const v of vectors) {
      this.assertDim(v)
      for (let i = 0; i < this.dimension; i += 1) {
        sums[i] = (sums[i] ?? 0n) + (v[i] ?? 0n)
      }
    }
    const out: BalancedTrit[] = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const s = sums[i] ?? 0n
      if (s > threshold) {
        out[i] = 1n
      } else if (s < -threshold) {
        out[i] = -1n
      } else {
        out[i] = 0n
      }
    }
    return Object.freeze(out)
  }

  permute(vector: readonly BalancedTrit[], shift = 1): readonly BalancedTrit[] {
    this.assertDim(vector)
    const d = this.dimension
    const k = ((shift % d) + d) % d
    const out: BalancedTrit[] = new Array<BalancedTrit>(d)
    for (let i = 0; i < d; i += 1) {
      out[(i + k) % d] = vector[i] ?? 0n
    }
    return Object.freeze(out)
  }

  unpermute(vector: readonly BalancedTrit[], shift = 1): readonly BalancedTrit[] {
    return this.permute(vector, -shift)
  }

  dotBigInt(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): bigint {
    this.assertDim(a)
    this.assertDim(b)
    return dotBigInt(a, b)
  }

  hammingAgreement(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): bigint {
    this.assertDim(a)
    this.assertDim(b)
    return hammingAgreementBigInt(a, b)
  }

  hammingDistance(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): bigint {
    this.assertDim(a)
    this.assertDim(b)
    return hammingDistanceBigInt(a, b)
  }

  exactCosineSquaredRatio(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): ExactRatio {
    this.assertDim(a)
    this.assertDim(b)
    return exactCosineSquaredRatio(a, b)
  }

  signedCosineSquaredRatio(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): ExactRatio {
    this.assertDim(a)
    this.assertDim(b)
    return signedCosineSquaredRatio(a, b)
  }

  encodeRecord(roleFillerPairs: readonly (readonly [string, string])[]): readonly BalancedTrit[] {
    const bound = roleFillerPairs.map(([role, filler]) => this.bind(this.symbol(role), this.symbol(filler)))
    return this.bundle(bound)
  }

  encodeSequence(itemNames: readonly string[]): readonly BalancedTrit[] {
    const shifted = itemNames.map((name, idx) => this.permute(this.symbol(name), idx))
    return this.bundle(shifted)
  }

  queryCodebook(
    probe: readonly BalancedTrit[],
    options: { readonly candidateNames?: readonly string[]; readonly topK?: number } = {},
  ): VsaQueryResult {
    this.assertDim(probe)
    const names = options.candidateNames ?? this.symbolNames()
    const matches: VsaQueryMatch[] = []
    for (const name of names) {
      const vec = this.codebook.get(name)
      if (vec === undefined) {
        continue
      }
      matches.push({
        name,
        dotBigInt: dotBigInt(probe, vec),
        hammingAgreement: hammingAgreementBigInt(probe, vec),
        cosineSquaredRatio: exactCosineSquaredRatio(probe, vec),
        signedCosineSquaredRatio: signedCosineSquaredRatio(probe, vec),
      })
    }
    matches.sort((x, y) => {
      const cmp = ratioCmp(y.signedCosineSquaredRatio, x.signedCosineSquaredRatio)
      if (cmp !== 0) {
        return cmp
      }
      if (y.dotBigInt !== x.dotBigInt) {
        return y.dotBigInt > x.dotBigInt ? 1 : -1
      }
      return x.name.localeCompare(y.name)
    })
    const topK = options.topK ?? matches.length
    const sliced = matches.slice(0, maxInt(0, topK))
    const best = sliced[0] ?? null
    const second = sliced[1] ?? null
    const separationMargin =
      best !== null
        ? ratioSub(best.signedCosineSquaredRatio, second !== null ? second.signedCosineSquaredRatio : ZERO_RATIO)
        : ZERO_RATIO
    const dotMargin = best !== null ? best.dotBigInt - (second !== null ? second.dotBigInt : 0n) : 0n
    return {
      bestMatch: best,
      separationMargin,
      dotMargin,
      matches: sliced,
    }
  }

  queryRole(
    record: readonly BalancedTrit[],
    roleName: string,
    candidateFillers?: readonly string[],
  ): VsaQueryResult {
    const probe = this.unbind(record, this.symbol(roleName))
    return this.queryCodebook(probe, { candidateNames: candidateFillers })
  }

  querySequencePosition(
    sequenceVector: readonly BalancedTrit[],
    position: number,
    candidateNames?: readonly string[],
  ): VsaQueryResult {
    const probe = this.unpermute(sequenceVector, position)
    return this.queryCodebook(probe, { candidateNames })
  }

  private assertDim(v: readonly BalancedTrit[]): void {
    if (v.length !== this.dimension) {
      throw new Error(`Expected VSA vector of length ${this.dimension}, received ${v.length}`)
    }
  }
}

// ============================================================================
// 2. Pure-Discrete Exact-Integer Associative Memory (Exact Lyapunov Descent)
// ============================================================================

export interface DiscreteStoredPattern {
  readonly id: string
  readonly vector: readonly bigint[]
  readonly label: string
}

export interface DiscreteAssociativeStepResult {
  readonly state: readonly bigint[]
  readonly weights: readonly ExactRatio[]
  readonly margins: readonly bigint[]
  readonly dotProducts: readonly bigint[]
  readonly energy: bigint
  readonly concentration: ExactRatio
  readonly topIndex: number
  readonly topId: string
  readonly topWeight: ExactRatio
}

export interface DiscreteAssociativeRetrievalOptions {
  /** Integer polynomial attention sharpness p >= 1n (higher p concentrates weights toward 1/1). */
  readonly sharpness?: bigint
  readonly maxSteps?: bigint
  /** Optional fixed integer radius squared R for the polynomial Lyapunov potential. */
  readonly radiusSq?: bigint
}

export interface DiscreteAssociativeRetrievalResult {
  readonly retrievedVector: readonly bigint[]
  readonly matchedId: string
  readonly matchedLabel: string
  readonly matchedVector: readonly bigint[]
  readonly weights: readonly ExactRatio[]
  readonly topWeight: ExactRatio
  readonly secondWeight: ExactRatio
  readonly separationMargin: ExactRatio
  readonly concentration: ExactRatio
  readonly matchedDot: bigint
  readonly matchedHammingAgreement: bigint
  readonly squaredL2Error: bigint
  readonly cosineSquaredRatio: ExactRatio
  readonly steps: bigint
  readonly radiusSqUsed: bigint
  readonly energies: readonly bigint[]
  readonly energyMonotonic: boolean
}

/**
 * Pure Exact-Integer Associative Memory:
 * - Stores exact integer patterns x_mu in Z^D.
 * - Uses non-negative clipped proximity/dot margins m_mu(q) = max(0, R - ||q - x_mu||^2)
 *   raised to integer sharpness p >= 1n (for equal-norm bipolar patterns with R = 2D,
 *   m_mu(q) = max(0, 2 * dot(x_mu, q)) identically!).
 * - Exact ExactRatio normalized integer attention weights w_mu = m_mu^p / sum_nu m_nu^p
 *   summing to exact 1/1 with zero transcendental functions.
 * - Exact non-negative BigInt Lyapunov energy:
 *     E(q) = P * R^{p+1} - sum_mu (max(0, R - ||q - x_mu||^2))^{p+1}
 *   Because -(max(0, R - u))^{p+1} is concave in u = ||q - x_mu||^2, its exact quadratic
 *   majorizer is minimized at the attention centroid sum_mu w_mu x_mu, guaranteeing
 *   monotonic non-increasing integer energy descent E(q_{t+1}) <= E(q_t) at every step.
 */
export class DiscreteAssociativeMemory {
  private readonly entries: DiscreteStoredPattern[] = []
  private readonly idToIndex = new Map<string, number>()
  private dimension: number | null = null
  private maxPatternNormSq = 0n

  constructor(private readonly defaultSharpness: bigint = 4n) {
    if (defaultSharpness < 1n) {
      throw new Error(`defaultSharpness must be >= 1n, received ${defaultSharpness.toString()}`)
    }
  }

  get size(): number {
    return this.entries.length
  }

  get patternDimension(): number {
    return this.dimension ?? 0
  }

  patterns(): readonly DiscreteStoredPattern[] {
    return this.entries
  }

  clear(): void {
    this.entries.length = 0
    this.idToIndex.clear()
    this.dimension = null
    this.maxPatternNormSq = 0n
  }

  store(id: string, vector: readonly bigint[], label = id): void {
    if (vector.length === 0) {
      throw new Error('Cannot store empty pattern in DiscreteAssociativeMemory')
    }
    if (this.dimension === null) {
      this.dimension = vector.length
    } else if (vector.length !== this.dimension) {
      throw new Error(`Pattern dimension mismatch: expected ${this.dimension}, received ${vector.length}`)
    }
    const copy = Object.freeze([...vector])
    const normSq = squaredNormBigInt(copy)
    const entry: DiscreteStoredPattern = { id, vector: copy, label }
    const existingIdx = this.idToIndex.get(id)
    if (existingIdx !== undefined) {
      this.entries[existingIdx] = entry
      this.recomputeMaxNormSq()
    } else {
      this.idToIndex.set(id, this.entries.length)
      this.entries.push(entry)
      if (normSq > this.maxPatternNormSq) {
        this.maxPatternNormSq = normSq
      }
    }
  }

  storeMany(items: readonly DiscreteStoredPattern[]): void {
    for (const item of items) {
      this.store(item.id, item.vector, item.label)
    }
  }

  private recomputeMaxNormSq(): void {
    let m = 0n
    for (const e of this.entries) {
      const n = squaredNormBigInt(e.vector)
      if (n > m) {
        m = n
      }
    }
    this.maxPatternNormSq = m
  }

  /**
   * Computes a fixed integer potential radius squared R for a query trajectory.
   * For equal-norm bipolar vectors (||x||^2 = D), 2 * maxPatternNormSq = 2D so
   * R - ||q - x_mu||^2 equals exact 2 * dot(x_mu, q).
   */
  resolveRadiusSq(query: readonly bigint[], explicitRadiusSq?: bigint): bigint {
    if (explicitRadiusSq !== undefined) {
      if (explicitRadiusSq < 1n) {
        throw new Error(`radiusSq must be >= 1n, received ${explicitRadiusSq.toString()}`)
      }
      return explicitRadiusSq
    }
    const baseR = 2n * this.maxPatternNormSq
    let minD2: bigint | null = null
    for (const e of this.entries) {
      const d2 = squaredL2BigInt(query, e.vector)
      if (minD2 === null || d2 < minD2) {
        minD2 = d2
      }
    }
    if (minD2 === null) {
      return maxBigInt(1n, baseR)
    }
    if (baseR > 0n && minD2 < baseR) {
      const localR = 2n * minD2 + this.maxPatternNormSq
      return localR < baseR ? maxBigInt(minD2 + 1n, localR) : baseR
    }
    return minD2 + maxBigInt(1n, this.maxPatternNormSq)
  }

  /**
   * Exact non-negative BigInt Lyapunov energy:
   *   E(q) = P * R^{p+1} - sum_mu (max(0, R - ||q - x_mu||^2))^{p+1}
   */
  energy(
    query: readonly bigint[],
    sharpness: bigint = this.defaultSharpness,
    radiusSq?: bigint,
  ): bigint {
    if (this.entries.length === 0 || this.dimension === null) {
      throw new Error('Cannot evaluate energy on an empty DiscreteAssociativeMemory')
    }
    if (query.length !== this.dimension) {
      throw new Error(`Query dimension ${query.length} does not match stored dimension ${this.dimension}`)
    }
    if (sharpness < 1n) {
      throw new Error(`Sharpness must be >= 1n, received ${sharpness.toString()}`)
    }
    const rSq = this.resolveRadiusSq(query, radiusSq)
    const exp = sharpness + 1n
    const offset = BigInt(this.entries.length) * bigintPow(rSq, exp)
    let attraction = 0n
    for (const e of this.entries) {
      const d2 = squaredL2BigInt(query, e.vector)
      if (d2 < rSq) {
        attraction += bigintPow(rSq - d2, exp)
      }
    }
    return offset - attraction
  }

  step(
    query: readonly bigint[],
    sharpness: bigint = this.defaultSharpness,
    radiusSq?: bigint,
  ): DiscreteAssociativeStepResult {
    if (this.entries.length === 0 || this.dimension === null) {
      throw new Error('Cannot execute update step on an empty DiscreteAssociativeMemory')
    }
    if (query.length !== this.dimension) {
      throw new Error(`Query dimension ${query.length} does not match stored dimension ${this.dimension}`)
    }
    if (sharpness < 1n) {
      throw new Error(`Sharpness must be >= 1n, received ${sharpness.toString()}`)
    }

    const rSq = this.resolveRadiusSq(query, radiusSq)
    const margins: bigint[] = []
    const dotProducts: bigint[] = []
    const rawWeights: bigint[] = []
    let sumRaw = 0n

    for (const e of this.entries) {
      const d2 = squaredL2BigInt(query, e.vector)
      const margin = d2 < rSq ? rSq - d2 : 0n
      margins.push(margin)
      dotProducts.push(dotBigInt(e.vector, query))
      const rw = margin > 0n ? bigintPow(margin, sharpness) : 0n
      rawWeights.push(rw)
      sumRaw += rw
    }

    // Build exact normalized ExactRatio attention weights summing to 1/1
    const weights: ExactRatio[] = []
    if (sumRaw === 0n) {
      const uniform = makeRatio(1n, BigInt(this.entries.length))
      for (let i = 0; i < this.entries.length; i += 1) {
        weights.push(uniform)
      }
    } else {
      for (const rw of rawWeights) {
        weights.push(makeRatio(rw, sumRaw))
      }
    }

    let topIndex = 0
    let topWeight = weights[0] ?? ZERO_RATIO
    let concentration = ZERO_RATIO
    for (let mu = 0; mu < weights.length; mu += 1) {
      const w = weights[mu] ?? ZERO_RATIO
      concentration = ratioAdd(concentration, ratioMul(w, w))
      if (ratioCmp(w, topWeight) > 0) {
        topWeight = w
        topIndex = mu
      }
    }

    // Exact nearest-integer attention centroid
    let candidate: readonly bigint[] = query
    if (sumRaw > 0n) {
      const numAcc: bigint[] = new Array<bigint>(this.dimension).fill(0n)
      for (let mu = 0; mu < this.entries.length; mu += 1) {
        const rw = rawWeights[mu] ?? 0n
        if (rw === 0n) {
          continue
        }
        const vec = this.entries[mu]?.vector
        if (vec === undefined) {
          continue
        }
        for (let j = 0; j < this.dimension; j += 1) {
          numAcc[j] = (numAcc[j] ?? 0n) + rw * (vec[j] ?? 0n)
        }
      }
      candidate = Object.freeze(numAcc.map(num => roundNearestBigIntDiv(num, sumRaw)))
    }

    // Enforce exact integer Lyapunov non-increasing energy guarantee E(next) <= E(query)
    const curEnergy = this.energy(query, sharpness, rSq)
    const candEnergy = this.energy(candidate, sharpness, rSq)
    let nextState = query
    let nextEnergy = curEnergy

    if (candEnergy <= curEnergy) {
      nextState = candidate
      nextEnergy = candEnergy
    } else {
      const topVec = this.entries[topIndex]?.vector
      if (topVec !== undefined) {
        const topEnergy = this.energy(topVec, sharpness, rSq)
        if (topEnergy < curEnergy) {
          nextState = topVec
          nextEnergy = topEnergy
        }
      }
    }

    const topEntry = this.entries[topIndex]
    return {
      state: nextState,
      weights,
      margins,
      dotProducts,
      energy: nextEnergy,
      concentration,
      topIndex,
      topId: topEntry?.id ?? '',
      topWeight,
    }
  }

  retrieve(
    cue: readonly bigint[],
    options: DiscreteAssociativeRetrievalOptions = {},
  ): DiscreteAssociativeRetrievalResult {
    if (this.entries.length === 0 || this.dimension === null) {
      throw new Error('Cannot retrieve from an empty DiscreteAssociativeMemory')
    }
    const sharpness = options.sharpness ?? this.defaultSharpness
    const maxSteps = maxBigInt(1n, options.maxSteps ?? 12n)
    const rSq = this.resolveRadiusSq(cue, options.radiusSq)

    let cur: readonly bigint[] = Object.freeze([...cue])
    const energies: bigint[] = [this.energy(cur, sharpness, rSq)]
    let energyMonotonic = true
    let lastStep = this.step(cur, sharpness, rSq)
    let steps = 0n

    for (let s = 1n; s <= maxSteps; s += 1n) {
      steps = s
      lastStep = this.step(cur, sharpness, rSq)
      const prevE = energies[energies.length - 1]
      if (prevE !== undefined && lastStep.energy > prevE) {
        energyMonotonic = false
      }
      energies.push(lastStep.energy)
      const converged = vectorsEqualBigInt(cur, lastStep.state)
      cur = lastStep.state
      if (converged) {
        break
      }
    }

    // Final exact attention readout at converged state
    const finalReadout = this.step(cur, sharpness, rSq)
    const matched = this.entries[finalReadout.topIndex]
    if (matched === undefined) {
      throw new Error('DiscreteAssociativeMemory retrieval failed to identify a matched pattern')
    }

    const sortedWeights = [...finalReadout.weights].sort((a, b) => ratioCmp(b, a))
    const topWeight = sortedWeights[0] ?? ZERO_RATIO
    const secondWeight = sortedWeights[1] ?? ZERO_RATIO

    return {
      retrievedVector: cur,
      matchedId: matched.id,
      matchedLabel: matched.label,
      matchedVector: matched.vector,
      weights: finalReadout.weights,
      topWeight,
      secondWeight,
      separationMargin: ratioSub(topWeight, secondWeight),
      concentration: finalReadout.concentration,
      matchedDot: dotBigInt(cur, matched.vector),
      matchedHammingAgreement: hammingAgreementBigInt(cur, matched.vector),
      squaredL2Error: squaredL2BigInt(cur, matched.vector),
      cosineSquaredRatio: exactCosineSquaredRatio(cur, matched.vector),
      steps,
      radiusSqUsed: rSq,
      energies,
      energyMonotonic,
    }
  }
}

// ============================================================================
// 3. Complete Pure-Discrete Nine-System Witness Memory Architecture
// ============================================================================

export interface SensoryMemoryEntry {
  readonly id: string
  readonly tick: bigint
  readonly domain: string
  readonly observationChannels: readonly bigint[]
  readonly featureVector: readonly bigint[]
  readonly structuralTags: readonly string[]
  readonly salience: ExactRatio
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export interface WorkingMemorySlot {
  readonly id: string
  readonly label: string
  readonly domain: string
  readonly activeGoal: string
  readonly focusPriority: ExactRatio
  readonly featureVector: readonly bigint[]
  readonly structuralTags: readonly string[]
  readonly vsaBinding?: readonly BalancedTrit[]
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export interface EpisodicMemoryEntry {
  readonly id: string
  readonly problemId: string
  readonly domain: string
  readonly states: readonly string[]
  readonly actions: readonly string[]
  readonly totalCost: DiscreteCost
  readonly succeeded: boolean
  readonly verified: boolean
  readonly tick: bigint
  readonly featureVector: readonly bigint[]
  readonly structuralTags: readonly string[]
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export interface SemanticMemoryEntry {
  readonly id: string
  readonly conceptName: string
  readonly canonicalSignature: string
  readonly predicateDescription: string
  readonly domain: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly bigint[]
  readonly confidence: ExactRatio
  readonly supportCount: bigint
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
  readonly mergedFromIds: readonly string[]
}

export interface ProceduralMemoryEntry {
  readonly id: string
  readonly skillName: string
  readonly actionSequence: readonly string[]
  readonly quotientStateSequence?: readonly string[]
  readonly preconditionTags: readonly string[]
  readonly effectTags: readonly string[]
  readonly domain: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly bigint[]
  readonly successCount: bigint
  readonly attemptCount: bigint
  readonly reliability: ExactRatio
  readonly averageCost: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
  readonly promotedFromEpisodes: readonly string[]
}

export interface PredictiveMemoryEntry {
  readonly id: string
  readonly domain: string
  readonly preStateSignature: string
  readonly action: string
  readonly predictedNextSignature: string
  readonly meanErrorRatio: ExactRatio
  readonly observationCount: bigint
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly bigint[]
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export interface ProblemMemoryEntry {
  readonly id: string
  readonly problemClass: string
  readonly domain: string
  readonly initialSignature: string
  readonly goalSignature: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly bigint[]
  readonly solvedCount: bigint
  readonly attemptCount: bigint
  readonly bestCost: DiscreteCost
  readonly linkedSkillIds: readonly string[]
  readonly linkedFailureIds: readonly string[]
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export interface FailureMemoryEntry {
  readonly id: string
  readonly problemId: string
  readonly domain: string
  readonly violatedPredicate: string
  readonly failingTrace: readonly string[]
  readonly failingStateSignature: string
  readonly attemptedAction: string
  readonly rootCause: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly bigint[]
  readonly occurrenceCount: bigint
  readonly preserved: true
  readonly witnessTraces: readonly (readonly string[])[]
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export interface MetacognitiveMemoryEntry {
  readonly id: string
  readonly solverName: string
  readonly representationName: string
  readonly problemClass: string
  readonly domain: string
  readonly solveSuccessRate: ExactRatio
  readonly meanExpansions: ExactRatio
  readonly meanOperations: ExactRatio
  readonly calibrationError: ExactRatio
  readonly sampleCount: bigint
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly bigint[]
  readonly reliability: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly expectedUtility: ExactRatio
}

export type AnyMemoryEntry =
  | SensoryMemoryEntry
  | WorkingMemorySlot
  | EpisodicMemoryEntry
  | SemanticMemoryEntry
  | ProceduralMemoryEntry
  | PredictiveMemoryEntry
  | ProblemMemoryEntry
  | FailureMemoryEntry
  | MetacognitiveMemoryEntry

export interface RetrievalWeights {
  readonly similarity: ExactRatio
  readonly applicability: ExactRatio
  readonly reliability: ExactRatio
  readonly expectedUtility: ExactRatio
  readonly retrievalCost: ExactRatio
}

export interface RetrievalQuery {
  readonly domain?: string
  readonly featureVector?: readonly bigint[]
  readonly structuralTags: readonly string[]
  readonly requiredTags?: readonly string[]
  readonly systems?: readonly MemorySystemKind[]
  readonly weights?: Partial<RetrievalWeights>
  readonly topK?: number
}

export interface RetrievalScoreBreakdown {
  readonly similarity: ExactRatio
  readonly applicability: ExactRatio
  readonly reliability: ExactRatio
  readonly expectedUtility: ExactRatio
  readonly retrievalCost: ExactRatio
  readonly totalScore: ExactRatio
}

export interface ScoredMemoryResult {
  readonly system: MemorySystemKind
  readonly id: string
  readonly entry: AnyMemoryEntry
  readonly score: RetrievalScoreBreakdown
}

export interface ConsolidationOptions {
  /** Minimum exact signed cosine-squared ratio to merge semantic feature vectors (default 9/10). */
  readonly semanticMergeCosineSquared?: ExactRatio
  readonly minEpisodeSupportForSkill?: bigint
  readonly minSuccessRateForSkill?: ExactRatio
}

export interface ConsolidationReport {
  readonly semanticBefore: bigint
  readonly semanticAfter: bigint
  readonly conceptsMerged: bigint
  readonly quotientSemanticConceptsAdded: bigint
  readonly proceduralBefore: bigint
  readonly proceduralAfter: bigint
  readonly skillsPromoted: bigint
  readonly episodicStatesBeforeQuotient: bigint
  readonly episodicQuotientBlocks: bigint
  readonly failuresBefore: bigint
  readonly failuresAfter: bigint
  readonly distinctFailureKeysBefore: bigint
  readonly distinctFailureKeysAfter: bigint
  readonly allFailureCounterexamplesRetained: boolean
  readonly episodesProcessed: bigint
  readonly associativePatternsIndexed: bigint
}

export interface NineSystemConfig {
  readonly sensoryCapacity?: number
  readonly workingCapacity?: number
  readonly vsaDimension?: number
  readonly vsaSeed?: bigint
  readonly associativeSharpness?: bigint
}

const DEFAULT_RETRIEVAL_WEIGHTS: RetrievalWeights = Object.freeze({
  similarity: makeRatio(3n, 10n),
  applicability: makeRatio(1n, 4n),
  reliability: makeRatio(1n, 5n),
  expectedUtility: makeRatio(1n, 5n),
  retrievalCost: makeRatio(1n, 20n),
})

function jaccardSimilarityExact(a: readonly string[], b: readonly string[]): ExactRatio {
  if (a.length === 0 && b.length === 0) {
    return ZERO_RATIO
  }
  const setA = new Set(a)
  const setB = new Set(b)
  let inter = 0n
  for (const x of setA) {
    if (setB.has(x)) {
      inter += 1n
    }
  }
  const union = BigInt(setA.size + setB.size) - inter
  return union > 0n ? makeRatio(inter, union) : ZERO_RATIO
}

function tagCoverageExact(itemTags: readonly string[], requiredTags: readonly string[]): ExactRatio {
  if (requiredTags.length === 0) {
    return ONE_RATIO
  }
  const set = new Set(itemTags)
  let hit = 0n
  for (const r of requiredTags) {
    if (set.has(r)) {
      hit += 1n
    }
  }
  return makeRatio(hit, BigInt(requiredTags.length))
}

function averageBigIntVectors(vectors: readonly (readonly bigint[])[]): readonly bigint[] {
  const first = vectors[0]
  if (first === undefined) {
    return []
  }
  const d = first.length
  const acc: bigint[] = new Array<bigint>(d).fill(0n)
  let count = 0n
  for (const v of vectors) {
    if (v.length !== d) {
      continue
    }
    count += 1n
    for (let i = 0; i < d; i += 1) {
      acc[i] = (acc[i] ?? 0n) + (v[i] ?? 0n)
    }
  }
  if (count === 0n) {
    return []
  }
  return Object.freeze(acc.map(x => roundNearestBigIntDiv(x, count)))
}

function failureSignatureKey(f: FailureMemoryEntry): string {
  return `${f.domain}|${f.violatedPredicate}|${f.failingStateSignature}|${f.attemptedAction}`
}

/**
 * Pure-Discrete Nine-System Witness Memory Architecture:
 * 1. Sensory (bounded ring buffer), 2. Working (capacity-bounded ExactRatio priority slots),
 * 3. Episodic, 4. Semantic, 5. Procedural, 6. Predictive, 7. Problem,
 * 8. Failure (counterexample-preserving: never evicted by consolidation),
 * 9. Metacognitive, backed by DiscreteAssociativeMemory, TernaryVsa, and
 * StateQuotient wake-sleep consolidation.
 */
export class NineSystemMemory {
  private readonly sensoryCapacity: number
  private readonly workingCapacity: number

  readonly associative: DiscreteAssociativeMemory
  readonly vsa: TernaryVsa

  private readonly sensoryStore: SensoryMemoryEntry[] = []
  private readonly workingStore: WorkingMemorySlot[] = []
  private readonly episodicStore: EpisodicMemoryEntry[] = []
  private semanticStore: SemanticMemoryEntry[] = []
  private readonly proceduralStore: ProceduralMemoryEntry[] = []
  private readonly predictiveStore: PredictiveMemoryEntry[] = []
  private readonly problemStore: ProblemMemoryEntry[] = []
  private failureStore: FailureMemoryEntry[] = []
  private readonly metacognitiveStore: MetacognitiveMemoryEntry[] = []

  constructor(config: NineSystemConfig = {}) {
    this.sensoryCapacity = maxInt(1, config.sensoryCapacity ?? 64)
    this.workingCapacity = maxInt(1, config.workingCapacity ?? 16)
    this.associative = new DiscreteAssociativeMemory(config.associativeSharpness ?? 4n)
    this.vsa = new TernaryVsa(config.vsaDimension ?? 1024, config.vsaSeed ?? 202607n)
  }

  // ---- Write APIs across all 9 systems ----

  recordSensory(entry: SensoryMemoryEntry): void {
    this.sensoryStore.push(entry)
    while (this.sensoryStore.length > this.sensoryCapacity) {
      this.sensoryStore.shift()
    }
  }

  putWorking(slot: WorkingMemorySlot): void {
    const idx = this.workingStore.findIndex(s => s.id === slot.id)
    if (idx >= 0) {
      this.workingStore[idx] = slot
    } else {
      this.workingStore.push(slot)
    }
    this.workingStore.sort((a, b) => {
      const cmp = ratioCmp(b.focusPriority, a.focusPriority)
      return cmp !== 0 ? cmp : a.id.localeCompare(b.id)
    })
    while (this.workingStore.length > this.workingCapacity) {
      this.workingStore.pop()
    }
  }

  recordEpisode(entry: EpisodicMemoryEntry): void {
    this.episodicStore.push(entry)
  }

  addSemanticConcept(entry: SemanticMemoryEntry): void {
    this.semanticStore.push(entry)
  }

  addProceduralSkill(entry: ProceduralMemoryEntry): void {
    const idx = this.proceduralStore.findIndex(p => p.id === entry.id)
    if (idx >= 0) {
      this.proceduralStore[idx] = entry
    } else {
      this.proceduralStore.push(entry)
    }
  }

  recordPredictiveRule(entry: PredictiveMemoryEntry): void {
    const idx = this.predictiveStore.findIndex(p => p.id === entry.id)
    if (idx >= 0) {
      this.predictiveStore[idx] = entry
    } else {
      this.predictiveStore.push(entry)
    }
  }

  registerProblem(entry: ProblemMemoryEntry): void {
    const idx = this.problemStore.findIndex(p => p.id === entry.id)
    if (idx >= 0) {
      this.problemStore[idx] = entry
    } else {
      this.problemStore.push(entry)
    }
  }

  recordFailure(
    entry: Omit<FailureMemoryEntry, 'preserved' | 'occurrenceCount' | 'witnessTraces'> & {
      readonly occurrenceCount?: bigint
      readonly witnessTraces?: readonly (readonly string[])[]
    },
  ): void {
    const normalized: FailureMemoryEntry = {
      ...entry,
      occurrenceCount: entry.occurrenceCount ?? 1n,
      preserved: true,
      witnessTraces: entry.witnessTraces ?? [entry.failingTrace],
    }
    const key = failureSignatureKey(normalized)
    const existingIdx = this.failureStore.findIndex(f => failureSignatureKey(f) === key)
    if (existingIdx >= 0) {
      const existing = this.failureStore[existingIdx]
      if (existing !== undefined) {
        this.failureStore[existingIdx] = {
          ...existing,
          occurrenceCount: existing.occurrenceCount + normalized.occurrenceCount,
          witnessTraces: [...existing.witnessTraces, ...normalized.witnessTraces],
          expectedUtility: ratioMax(existing.expectedUtility, normalized.expectedUtility),
        }
      }
      return
    }
    this.failureStore.push(normalized)
  }

  recordMetacognitive(entry: MetacognitiveMemoryEntry): void {
    const idx = this.metacognitiveStore.findIndex(
      m =>
        m.solverName === entry.solverName &&
        m.representationName === entry.representationName &&
        m.problemClass === entry.problemClass,
    )
    if (idx >= 0) {
      const prev = this.metacognitiveStore[idx]
      if (prev !== undefined) {
        const total = prev.sampleCount + entry.sampleCount
        const wPrev = makeRatio(prev.sampleCount, total)
        const wNew = makeRatio(entry.sampleCount, total)
        const blend = (a: ExactRatio, b: ExactRatio): ExactRatio =>
          ratioAdd(ratioMul(wPrev, a), ratioMul(wNew, b))
        this.metacognitiveStore[idx] = {
          ...entry,
          id: prev.id,
          sampleCount: total,
          solveSuccessRate: blend(prev.solveSuccessRate, entry.solveSuccessRate),
          meanExpansions: blend(prev.meanExpansions, entry.meanExpansions),
          meanOperations: blend(prev.meanOperations, entry.meanOperations),
          calibrationError: blend(prev.calibrationError, entry.calibrationError),
          reliability: ratioMin(ONE_RATIO, ratioMax(ZERO_RATIO, blend(prev.reliability, entry.reliability))),
        }
        return
      }
    }
    this.metacognitiveStore.push(entry)
  }

  // ---- Read-only inspection across all 9 systems ----

  get sensory(): readonly SensoryMemoryEntry[] {
    return this.sensoryStore
  }

  get working(): readonly WorkingMemorySlot[] {
    return this.workingStore
  }

  get episodic(): readonly EpisodicMemoryEntry[] {
    return this.episodicStore
  }

  get semantic(): readonly SemanticMemoryEntry[] {
    return this.semanticStore
  }

  get procedural(): readonly ProceduralMemoryEntry[] {
    return this.proceduralStore
  }

  get predictive(): readonly PredictiveMemoryEntry[] {
    return this.predictiveStore
  }

  get problem(): readonly ProblemMemoryEntry[] {
    return this.problemStore
  }

  get failure(): readonly FailureMemoryEntry[] {
    return this.failureStore
  }

  get metacognitive(): readonly MetacognitiveMemoryEntry[] {
    return this.metacognitiveStore
  }

  countsBySystem(): Readonly<Record<MemorySystemKind, bigint>> {
    return {
      sensory: BigInt(this.sensoryStore.length),
      working: BigInt(this.workingStore.length),
      episodic: BigInt(this.episodicStore.length),
      semantic: BigInt(this.semanticStore.length),
      procedural: BigInt(this.proceduralStore.length),
      predictive: BigInt(this.predictiveStore.length),
      problem: BigInt(this.problemStore.length),
      failure: BigInt(this.failureStore.length),
      metacognitive: BigInt(this.metacognitiveStore.length),
    }
  }

  recommendSolver(problemClass: string): MetacognitiveMemoryEntry | null {
    const matching = this.metacognitiveStore.filter(m => m.problemClass === problemClass)
    if (matching.length === 0) {
      return null
    }
    const expPenaltyWeight = makeRatio(1n, 1000n)
    const calPenaltyWeight = makeRatio(1n, 4n)
    const scoreOf = (m: MetacognitiveMemoryEntry): ExactRatio =>
      ratioSub(
        ratioSub(m.solveSuccessRate, ratioMul(expPenaltyWeight, m.meanExpansions)),
        ratioMul(calPenaltyWeight, m.calibrationError),
      )

    matching.sort((a, b) => {
      const cmp = ratioCmp(scoreOf(b), scoreOf(a))
      return cmp !== 0 ? cmp : a.solverName.localeCompare(b.solverName)
    })
    return matching[0] ?? null
  }

  // ---- Exact-Rational Structural Case-Based Retrieval R(k, P) ----

  retrieveRelevant(query: RetrievalQuery): readonly ScoredMemoryResult[] {
    const weights: RetrievalWeights = {
      similarity: query.weights?.similarity ?? DEFAULT_RETRIEVAL_WEIGHTS.similarity,
      applicability: query.weights?.applicability ?? DEFAULT_RETRIEVAL_WEIGHTS.applicability,
      reliability: query.weights?.reliability ?? DEFAULT_RETRIEVAL_WEIGHTS.reliability,
      expectedUtility: query.weights?.expectedUtility ?? DEFAULT_RETRIEVAL_WEIGHTS.expectedUtility,
      retrievalCost: query.weights?.retrievalCost ?? DEFAULT_RETRIEVAL_WEIGHTS.retrievalCost,
    }

    const activeSystems = new Set<MemorySystemKind>(
      query.systems ?? [
        'sensory',
        'working',
        'episodic',
        'semantic',
        'procedural',
        'predictive',
        'problem',
        'failure',
        'metacognitive',
      ],
    )

    const blockedActions = new Set<string>()
    for (const f of this.failureStore) {
      if (query.domain === undefined || f.domain === query.domain) {
        blockedActions.add(f.attemptedAction)
      }
    }

    const candidates: { system: MemorySystemKind; entry: AnyMemoryEntry }[] = []
    if (activeSystems.has('sensory')) {
      for (const e of this.sensoryStore) {
        candidates.push({ system: 'sensory', entry: e })
      }
    }
    if (activeSystems.has('working')) {
      for (const e of this.workingStore) {
        candidates.push({ system: 'working', entry: e })
      }
    }
    if (activeSystems.has('episodic')) {
      for (const e of this.episodicStore) {
        candidates.push({ system: 'episodic', entry: e })
      }
    }
    if (activeSystems.has('semantic')) {
      for (const e of this.semanticStore) {
        candidates.push({ system: 'semantic', entry: e })
      }
    }
    if (activeSystems.has('procedural')) {
      for (const e of this.proceduralStore) {
        candidates.push({ system: 'procedural', entry: e })
      }
    }
    if (activeSystems.has('predictive')) {
      for (const e of this.predictiveStore) {
        candidates.push({ system: 'predictive', entry: e })
      }
    }
    if (activeSystems.has('problem')) {
      for (const e of this.problemStore) {
        candidates.push({ system: 'problem', entry: e })
      }
    }
    if (activeSystems.has('failure')) {
      for (const e of this.failureStore) {
        candidates.push({ system: 'failure', entry: e })
      }
    }
    if (activeSystems.has('metacognitive')) {
      for (const e of this.metacognitiveStore) {
        candidates.push({ system: 'metacognitive', entry: e })
      }
    }

    const half = makeRatio(1n, 2n)
    const wReq = makeRatio(13n, 20n)
    const wDom = makeRatio(7n, 20n)
    const crossDomainBonus = makeRatio(7n, 20n)
    const failureRelThreshold = makeRatio(7n, 10n)
    const failurePenalty = makeRatio(3n, 5n)

    const scored: ScoredMemoryResult[] = []
    const required = query.requiredTags ?? []

    for (const { system, entry } of candidates) {
      const tagSim = jaccardSimilarityExact(entry.structuralTags, query.structuralTags)
      let vecSim = ZERO_RATIO
      const hasVec =
        query.featureVector !== undefined &&
        query.featureVector.length > 0 &&
        entry.featureVector.length === query.featureVector.length
      if (hasVec && query.featureVector !== undefined) {
        vecSim = ratioMax(ZERO_RATIO, signedCosineSquaredRatio(entry.featureVector, query.featureVector))
      }

      const similarity =
        hasVec && query.structuralTags.length > 0
          ? ratioAdd(ratioMul(half, vecSim), ratioMul(half, tagSim))
          : hasVec
            ? vecSim
            : tagSim

      const reqCov = tagCoverageExact(entry.structuralTags, required)
      const domainBonus =
        query.domain === undefined ? half : entry.domain === query.domain ? ONE_RATIO : crossDomainBonus
      let applicability = ratioAdd(ratioMul(wReq, reqCov), ratioMul(wDom, domainBonus))

      if (system === 'procedural') {
        const proc = entry as ProceduralMemoryEntry
        const preCov = tagCoverageExact(query.structuralTags, proc.preconditionTags)
        applicability = ratioAdd(ratioMul(half, applicability), ratioMul(half, preCov))
        const hitsKnownFailure = proc.actionSequence.some(a => blockedActions.has(a))
        if (hitsKnownFailure && ratioLt(proc.reliability, failureRelThreshold)) {
          applicability = ratioMul(applicability, failurePenalty)
        }
      }

      const reliability =
        system === 'semantic'
          ? (entry as SemanticMemoryEntry).confidence
          : 'reliability' in entry
            ? entry.reliability
            : half

      const expectedUtility = entry.expectedUtility
      const retrievalCost = entry.retrievalCost

      const positive = ratioAdd(
        ratioAdd(ratioMul(weights.similarity, similarity), ratioMul(weights.applicability, applicability)),
        ratioAdd(ratioMul(weights.reliability, reliability), ratioMul(weights.expectedUtility, expectedUtility)),
      )
      const totalScore = ratioSub(positive, ratioMul(weights.retrievalCost, retrievalCost))

      scored.push({
        system,
        id: entry.id,
        entry,
        score: {
          similarity,
          applicability,
          reliability,
          expectedUtility,
          retrievalCost,
          totalScore,
        },
      })
    }

    scored.sort((a, b) => {
      const cmp = ratioCmp(b.score.totalScore, a.score.totalScore)
      return cmp !== 0 ? cmp : a.id.localeCompare(b.id)
    })

    const topK = query.topK ?? scored.length
    return scored.slice(0, maxInt(0, topK))
  }

  // ---- Deterministic Wake-Sleep Consolidation via StateQuotient ----

  /**
   * Builds a per-domain StateQuotient from verified episodic state transitions
   * using StateQuotient.minimalBisimulation from ../base/minimal-kernel so redundant
   * concrete episodic states collapse into canonical behavioral blocks before skill
   * and semantic consolidation.
   */
  private buildEpisodicQuotients(): {
    readonly quotientsByDomain: ReadonlyMap<string, StateQuotient<string>>
    readonly totalConcreteStates: bigint
    readonly totalQuotientBlocks: bigint
  } {
    const domains = new Set<string>()
    for (const ep of this.episodicStore) {
      if (ep.states.length > 0) {
        domains.add(ep.domain)
      }
    }

    const quotientsByDomain = new Map<string, StateQuotient<string>>()
    let totalConcreteStates = 0n
    let totalQuotientBlocks = 0n

    for (const domain of [...domains].sort()) {
      const domainEps = this.episodicStore.filter(e => e.domain === domain)
      const statesSet = new Set<string>()
      const actionsSet = new Set<string>()
      const goalSet = new Set<string>()
      const transitions = new Map<string, string>()

      for (const ep of domainEps) {
        for (const st of ep.states) {
          statesSet.add(st)
        }
        if (ep.succeeded && ep.verified && ep.states.length > 0) {
          const last = ep.states[ep.states.length - 1]
          if (last !== undefined) {
            goalSet.add(last)
          }
        }
        const steps = minInt(ep.actions.length, maxInt(0, ep.states.length - 1))
        for (let i = 0; i < steps; i += 1) {
          const sFrom = ep.states[i]
          const act = ep.actions[i]
          const sTo = ep.states[i + 1]
          if (sFrom !== undefined && act !== undefined && sTo !== undefined) {
            actionsSet.add(act)
            const key = `${sFrom}\u001f${act}`
            if (!transitions.has(key)) {
              transitions.set(key, sTo)
            }
          }
        }
      }

      const states = [...statesSet].sort()
      const actions = [...actionsSet].sort()
      if (states.length === 0) {
        continue
      }

      const q = StateQuotient.minimalBisimulation<string, string>(
        states,
        s => s,
        actions,
        (s, a) => transitions.get(`${s}\u001f${a}`) ?? null,
        s => goalSet.has(s),
      )

      quotientsByDomain.set(domain, q)
      totalConcreteStates += q.stateCount()
      totalQuotientBlocks += q.classCount()
    }

    return {
      quotientsByDomain,
      totalConcreteStates,
      totalQuotientBlocks,
    }
  }

  consolidate(options: ConsolidationOptions = {}): ConsolidationReport {
    const mergeCosineSqThreshold = options.semanticMergeCosineSquared ?? makeRatio(9n, 10n)
    const minEpisodeSupport = options.minEpisodeSupportForSkill ?? 2n
    const minSuccessRate = options.minSuccessRateForSkill ?? makeRatio(3n, 4n)
    const half = makeRatio(1n, 2n)

    const semanticBefore = BigInt(this.semanticStore.length)
    const proceduralBefore = BigInt(this.proceduralStore.length)
    const failuresBefore = BigInt(this.failureStore.length)
    const distinctFailureKeysBefore = BigInt(new Set(this.failureStore.map(failureSignatureKey)).size)

    // 1. Compute canonical StateQuotient per domain over episodic traces
    const episodicQuotients = this.buildEpisodicQuotients()

    // 2. Deduplicate and merge equivalent semantic concepts via exact rational similarity
    const mergedSemantics: SemanticMemoryEntry[] = []
    let conceptsMerged = 0n
    for (const concept of this.semanticStore) {
      let matchIdx = -1
      for (let i = 0; i < mergedSemantics.length; i += 1) {
        const existing = mergedSemantics[i]
        if (existing === undefined) {
          continue
        }
        const sameSig = existing.canonicalSignature === concept.canonicalSignature
        const sameDomainAndNearVec =
          existing.domain === concept.domain &&
          existing.featureVector.length > 0 &&
          existing.featureVector.length === concept.featureVector.length &&
          ratioGe(signedCosineSquaredRatio(existing.featureVector, concept.featureVector), mergeCosineSqThreshold) &&
          ratioGe(jaccardSimilarityExact(existing.structuralTags, concept.structuralTags), half)
        if (sameSig || sameDomainAndNearVec) {
          matchIdx = i
          break
        }
      }

      if (matchIdx < 0) {
        mergedSemantics.push({
          ...concept,
          mergedFromIds: concept.mergedFromIds.length > 0 ? [...concept.mergedFromIds] : [concept.id],
        })
      } else {
        conceptsMerged += 1n
        const existing = mergedSemantics[matchIdx]
        if (existing !== undefined) {
          const totalSupport = existing.supportCount + concept.supportCount
          const wExist = makeRatio(existing.supportCount, totalSupport > 0n ? totalSupport : 1n)
          const wNew = makeRatio(concept.supportCount, totalSupport > 0n ? totalSupport : 1n)
          const weightedConf = ratioAdd(ratioMul(wExist, existing.confidence), ratioMul(wNew, concept.confidence))
          const bonusSteps = totalSupport > 1n ? (totalSupport - 1n < 5n ? totalSupport - 1n : 5n) : 0n
          const supportBonus = makeRatio(bonusSteps, 50n)
          const mergedTags = [...new Set([...existing.structuralTags, ...concept.structuralTags])].sort()
          const mergedIds = [
            ...new Set([
              ...(existing.mergedFromIds.length > 0 ? existing.mergedFromIds : [existing.id]),
              ...(concept.mergedFromIds.length > 0 ? concept.mergedFromIds : [concept.id]),
            ]),
          ].sort()
          const mergedVec =
            existing.featureVector.length === concept.featureVector.length && existing.featureVector.length > 0
              ? averageBigIntVectors([existing.featureVector, concept.featureVector])
              : existing.featureVector

          mergedSemantics[matchIdx] = {
            ...existing,
            structuralTags: mergedTags,
            featureVector: mergedVec,
            supportCount: totalSupport,
            confidence: ratioMin(ONE_RATIO, ratioAdd(weightedConf, supportBonus)),
            expectedUtility: ratioMax(existing.expectedUtility, concept.expectedUtility),
            retrievalCost: ratioMin(existing.retrievalCost, concept.retrievalCost),
            mergedFromIds: mergedIds,
          }
        }
      }
    }

    // 2b. Synthesize one canonical quotient-abstraction semantic concept per domain with collapsed blocks
    let quotientSemanticConceptsAdded = 0n
    for (const [domain, quotient] of [...episodicQuotients.quotientsByDomain.entries()].sort((a, b) =>
      a[0].localeCompare(b[0]),
    )) {
      const nontrivialClasses: string[] = []
      const mergedStates: string[] = []
      for (const cid of quotient.classIds()) {
        const members = quotient.classMembers(cid)
        if (members.length > 1) {
          nontrivialClasses.push(`${cid}={${members.join(',')}}`)
          for (const m of members) {
            mergedStates.push(m)
          }
        }
      }
      if (nontrivialClasses.length === 0) {
        continue
      }
      const canonicalSig = `quotient:${domain}:${quotient.canonicalPartitionSignature()}`
      if (mergedSemantics.some(s => s.canonicalSignature === canonicalSig)) {
        continue
      }
      const domainVectors = this.episodicStore
        .filter(e => e.domain === domain && e.succeeded && e.verified && e.featureVector.length > 0)
        .map(e => e.featureVector)
      const domainTags = [
        ...new Set(this.episodicStore.filter(e => e.domain === domain).flatMap(e => e.structuralTags)),
      ].sort()
      const collapsedCount = BigInt(mergedStates.length)
      mergedSemantics.push({
        id: `sem_quotient_${canonicalKeyDigestHex(canonicalSig)}`,
        conceptName: `quotient_reduction_${domain}`,
        canonicalSignature: canonicalSig,
        predicateDescription: `Minimal bisimulation quotient for ${domain}: ${nontrivialClasses.join('; ')}`,
        domain,
        structuralTags: [...new Set([...domainTags, 'quotient_class'])].sort(),
        featureVector: averageBigIntVectors(domainVectors),
        confidence: makeRatio(collapsedCount, collapsedCount + 1n),
        supportCount: collapsedCount,
        retrievalCost: makeRatio(1n, 20n),
        expectedUtility: makeRatio(4n, 5n),
        mergedFromIds: [...new Set(mergedStates)].sort(),
      })
      quotientSemanticConceptsAdded += 1n
    }
    this.semanticStore = mergedSemantics

    // 3. Project episodic traces through StateQuotient and promote recurring verified macros to procedural skills
    interface TraceStats {
      readonly domain: string
      readonly actions: readonly string[]
      readonly quotientTrace: readonly string[]
      readonly episodeIds: string[]
      readonly vectors: (readonly bigint[])[]
      readonly tags: Set<string>
      successCount: bigint
      attemptCount: bigint
      totalCostSum: bigint
    }

    const traceStats = new Map<string, TraceStats>()
    for (const ep of this.episodicStore) {
      if (ep.actions.length < 2) {
        continue
      }
      const domQ = episodicQuotients.quotientsByDomain.get(ep.domain)
      const qTrace =
        domQ !== undefined
          ? ep.states.map(st => domQ.classOfKey(st) ?? st)
          : [...ep.states]
      const key = `${ep.domain}::${qTrace.join('>')}::${ep.actions.join('>')}`
      let stats = traceStats.get(key)
      if (stats === undefined) {
        stats = {
          domain: ep.domain,
          actions: [...ep.actions],
          quotientTrace: qTrace,
          episodeIds: [],
          vectors: [],
          tags: new Set<string>(),
          successCount: 0n,
          attemptCount: 0n,
          totalCostSum: 0n,
        }
        traceStats.set(key, stats)
      }
      stats.attemptCount += 1n
      if (ep.succeeded && ep.verified && isFiniteCost(ep.totalCost)) {
        stats.successCount += 1n
        stats.totalCostSum += ep.totalCost.value
        stats.episodeIds.push(ep.id)
        if (ep.featureVector.length > 0) {
          stats.vectors.push(ep.featureVector)
        }
        for (const t of ep.structuralTags) {
          stats.tags.add(t)
        }
      }
    }

    let skillsPromoted = 0n
    for (const [key, stats] of [...traceStats.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
      const rate = stats.attemptCount > 0n ? makeRatio(stats.successCount, stats.attemptCount) : ZERO_RATIO
      if (stats.successCount < minEpisodeSupport || ratioLt(rate, minSuccessRate)) {
        continue
      }
      const skillId = `skill_${canonicalKeyDigestHex(key)}`
      const existingIdx = this.proceduralStore.findIndex(
        p => p.id === skillId || (p.domain === stats.domain && p.actionSequence.join('>') === stats.actions.join('>')),
      )
      const avgCost = makeRatio(stats.totalCostSum, maxBigInt(1n, stats.successCount))
      const rel = makeRatio(stats.successCount + 1n, stats.attemptCount + 2n)
      const tags = [...stats.tags].sort()
      const avgVec = averageBigIntVectors(stats.vectors)

      if (existingIdx >= 0) {
        const prev = this.proceduralStore[existingIdx]
        if (prev !== undefined) {
          const allEps = [...new Set([...prev.promotedFromEpisodes, ...stats.episodeIds])].sort()
          this.proceduralStore[existingIdx] = {
            ...prev,
            quotientStateSequence: stats.quotientTrace,
            successCount: maxBigInt(prev.successCount, stats.successCount),
            attemptCount: maxBigInt(prev.attemptCount, stats.attemptCount),
            reliability: ratioMax(prev.reliability, rel),
            averageCost: ratioMin(prev.averageCost, avgCost),
            promotedFromEpisodes: allEps,
          }
        }
      } else {
        skillsPromoted += 1n
        const actLen = BigInt(stats.actions.length)
        this.proceduralStore.push({
          id: skillId,
          skillName: `macro_${stats.domain}_${stats.actions.join('_')}`,
          actionSequence: stats.actions,
          quotientStateSequence: stats.quotientTrace,
          preconditionTags: tags.slice(0, 2),
          effectTags: tags,
          domain: stats.domain,
          structuralTags: tags,
          featureVector: avgVec,
          successCount: stats.successCount,
          attemptCount: stats.attemptCount,
          reliability: rel,
          averageCost: avgCost,
          retrievalCost: makeRatio(5n + actLen, 50n),
          expectedUtility: ratioMin(ONE_RATIO, makeRatio(13n + 2n * actLen, 20n)),
          promotedFromEpisodes: [...stats.episodeIds].sort(),
        })
      }
    }

    // 4. Strictly retain 100% of distinct failure counterexamples (never evicted or pruned)
    const consolidatedFailures = new Map<string, FailureMemoryEntry>()
    for (const f of this.failureStore) {
      const k = failureSignatureKey(f)
      const existing = consolidatedFailures.get(k)
      if (existing === undefined) {
        consolidatedFailures.set(k, { ...f, preserved: true })
      } else {
        consolidatedFailures.set(k, {
          ...existing,
          occurrenceCount: existing.occurrenceCount + f.occurrenceCount,
          witnessTraces: [...existing.witnessTraces, ...f.witnessTraces],
          structuralTags: [...new Set([...existing.structuralTags, ...f.structuralTags])].sort(),
          expectedUtility: ratioMax(existing.expectedUtility, f.expectedUtility),
          preserved: true,
        })
      }
    }
    this.failureStore = [...consolidatedFailures.values()].sort((a, b) => a.id.localeCompare(b.id))

    // 5. Cross-link problems with matching procedural skills and failure counterexamples
    const minSkillTagJaccard = makeRatio(2n, 5n)
    for (let i = 0; i < this.problemStore.length; i += 1) {
      const prob = this.problemStore[i]
      if (prob === undefined) {
        continue
      }
      const matchingSkills = this.proceduralStore
        .filter(
          s =>
            s.domain === prob.domain ||
            ratioGe(jaccardSimilarityExact(s.structuralTags, prob.structuralTags), minSkillTagJaccard),
        )
        .map(s => s.id)
      const matchingFailures = this.failureStore
        .filter(f => f.problemId === prob.id || f.domain === prob.domain)
        .map(f => f.id)
      this.problemStore[i] = {
        ...prob,
        linkedSkillIds: [...new Set([...prob.linkedSkillIds, ...matchingSkills])].sort(),
        linkedFailureIds: [...new Set([...prob.linkedFailureIds, ...matchingFailures])].sort(),
      }
    }

    // 6. Refresh pure-discrete DiscreteAssociativeMemory index across uniformly dimensioned vectors
    const indexable: DiscreteStoredPattern[] = []
    let targetDim = 0
    const tryAdd = (id: string, vector: readonly bigint[], label: string): void => {
      if (vector.length === 0) {
        return
      }
      if (targetDim === 0) {
        targetDim = vector.length
      }
      if (vector.length === targetDim) {
        indexable.push({ id, vector, label })
      }
    }
    for (const s of this.semanticStore) {
      tryAdd(`semantic:${s.id}`, s.featureVector, s.conceptName)
    }
    for (const p of this.proceduralStore) {
      tryAdd(`procedural:${p.id}`, p.featureVector, p.skillName)
    }
    for (const f of this.failureStore) {
      tryAdd(`failure:${f.id}`, f.featureVector, `failure:${f.violatedPredicate}`)
    }
    if (indexable.length > 0) {
      this.associative.clear()
      this.associative.storeMany(indexable)
    }

    const distinctFailureKeysAfter = BigInt(new Set(this.failureStore.map(failureSignatureKey)).size)

    return {
      semanticBefore,
      semanticAfter: BigInt(this.semanticStore.length),
      conceptsMerged,
      quotientSemanticConceptsAdded,
      proceduralBefore,
      proceduralAfter: BigInt(this.proceduralStore.length),
      skillsPromoted,
      episodicStatesBeforeQuotient: episodicQuotients.totalConcreteStates,
      episodicQuotientBlocks: episodicQuotients.totalQuotientBlocks,
      failuresBefore,
      failuresAfter: BigInt(this.failureStore.length),
      distinctFailureKeysBefore,
      distinctFailureKeysAfter,
      allFailureCounterexamplesRetained: distinctFailureKeysAfter === distinctFailureKeysBefore,
      episodesProcessed: BigInt(this.episodicStore.length),
      associativePatternsIndexed: BigInt(this.associative.size),
    }
  }
}

export {
  ZERO_COST,
  INF_COST,
  finiteCost,
  costEq,
  costLt,
  ZERO_RATIO,
  ONE_RATIO,
  makeRatio,
  ratioAdd,
  ratioSub,
  ratioMul,
  ratioDiv,
  ratioCmp,
  ratioGe,
  ratioLe,
}
