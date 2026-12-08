/**
 * Nine-System Associative and Structural Memory Architecture for @cluesurf/link:
 * - ModernHopfieldMemory: exact continuous energy-minimization recall xi_new = X softmax(beta X^T xi)
 * - TernaryVsa: deterministic balanced ternary {-1, 0, +1}^D Vector Symbolic Architecture
 * - NineSystemMemory: sensory, working, episodic, semantic, procedural, predictive,
 *   problem, failure (counterexample-preserving), and metacognitive stores
 * - Structural case-based retrieval R(k, P) and wake-sleep consolidation
 *
 * Zero external dependencies. Strictly deterministic across every execution.
 */

export type BalancedTrit = -1 | 0 | 1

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
// Deterministic Math and Hashing Primitives
// ============================================================================

function dot(a: readonly number[], b: readonly number[]): number {
  if (a.length !== b.length) {
    throw new Error(`Vector dimension mismatch: ${a.length} vs ${b.length}`)
  }
  let acc = 0
  for (let i = 0; i < a.length; i += 1) {
    acc += (a[i] ?? 0) * (b[i] ?? 0)
  }
  return acc
}

function l2Norm(v: readonly number[]): number {
  return Math.sqrt(dot(v, v))
}

function l2Distance(a: readonly number[], b: readonly number[]): number {
  if (a.length !== b.length) {
    throw new Error(`Vector dimension mismatch: ${a.length} vs ${b.length}`)
  }
  let acc = 0
  for (let i = 0; i < a.length; i += 1) {
    const d = (a[i] ?? 0) - (b[i] ?? 0)
    acc += d * d
  }
  return Math.sqrt(acc)
}

function cosineSimilarityVec(a: readonly number[], b: readonly number[]): number {
  if (a.length === 0 || a.length !== b.length) {
    return 0
  }
  const na = l2Norm(a)
  const nb = l2Norm(b)
  if (na <= 1e-12 || nb <= 1e-12) {
    return 0
  }
  return dot(a, b) / (na * nb)
}

function stableSoftmax(logits: readonly number[]): number[] {
  if (logits.length === 0) {
    return []
  }
  let maxVal = Number.NEGATIVE_INFINITY
  for (const x of logits) {
    if (x > maxVal) {
      maxVal = x
    }
  }
  const exps = new Array<number>(logits.length)
  let sum = 0
  for (let i = 0; i < logits.length; i += 1) {
    const e = Math.exp((logits[i] ?? 0) - maxVal)
    exps[i] = e
    sum += e
  }
  const denom = sum > 0 ? sum : 1
  return exps.map(e => e / denom)
}

function canonicalKeyDigestHex(text: string): string {
  let h1 = 17
  let h2 = 31
  for (let i = 0; i < text.length; i += 1) {
    const ch = text.charCodeAt(i)
    h1 = (h1 * 131 + ch + i + 1) % 2147483647
    h2 = (h2 * 257 + ch * 3 + i + 7) % 2147483647
  }
  return `${h1.toString(16)}_${h2.toString(16)}`
}

function isPrimeInt(n: number): boolean {
  if (n < 2) {
    return false
  }
  if (n === 2 || n === 3) {
    return true
  }
  if (n % 2 === 0 || n % 3 === 0) {
    return false
  }
  for (let f = 5; f * f <= n; f += 6) {
    if (n % f === 0 || n % (f + 2) === 0) {
      return false
    }
  }
  return true
}

function nextPrimeAtLeast(n: number): number {
  let cand = Math.max(17, n % 2 === 0 ? n + 1 : n)
  while (!isPrimeInt(cand)) {
    cand += 2
  }
  return cand
}

function buildLegendreTable(prime: number): Int8Array {
  const table = new Int8Array(prime)
  table.fill(-1)
  table[0] = 1
  const half = (prime - 1) >> 1
  const bigP = BigInt(prime)
  for (let x = 1; x <= half; x += 1) {
    const sq = Number((BigInt(x) * BigInt(x)) % bigP)
    table[sq] = 1
  }
  return table
}

// ============================================================================
// Modern Hopfield Network (Ramsauer et al. Continuous Energy Minimization)
// ============================================================================

export interface HopfieldStoredPattern {
  readonly id: string
  readonly vector: readonly number[]
  readonly label: string
}

export interface HopfieldStepResult {
  readonly state: readonly number[]
  readonly weights: readonly number[]
  readonly energy: number
  readonly entropy: number
  readonly topIndex: number
  readonly topId: string
  readonly topWeight: number
}

export interface HopfieldRetrievalOptions {
  readonly beta?: number
  readonly maxSteps?: number
  readonly tolerance?: number
}

export interface HopfieldRetrievalResult {
  readonly retrievedVector: readonly number[]
  readonly matchedId: string
  readonly matchedLabel: string
  readonly matchedVector: readonly number[]
  readonly weights: readonly number[]
  readonly topWeight: number
  readonly secondWeight: number
  readonly separationMargin: number
  readonly cosineSimilarity: number
  readonly l2Error: number
  readonly steps: number
  readonly energies: readonly number[]
  readonly energyMonotonic: boolean
}

/**
 * Continuous Modern Hopfield Memory implementing exact concave-convex energy minimization:
 *   E(xi) = 0.5 ||xi||^2 - (1 / beta) log sum_mu exp(beta x_mu^T xi) + (1 / beta) log P + 0.5 M^2
 *   xi_new = X softmax(beta X^T xi)
 */
export class ModernHopfieldMemory {
  private readonly entries: HopfieldStoredPattern[] = []
  private readonly idToIndex = new Map<string, number>()
  private dimension: number | null = null
  private maxPatternNorm = 0

  constructor(private readonly defaultBeta = 8.0) {
    if (defaultBeta <= 0 || !Number.isFinite(defaultBeta)) {
      throw new Error(`defaultBeta must be positive and finite, received ${defaultBeta}`)
    }
  }

  get size(): number {
    return this.entries.length
  }

  get patternDimension(): number {
    return this.dimension ?? 0
  }

  patterns(): readonly HopfieldStoredPattern[] {
    return this.entries
  }

  clear(): void {
    this.entries.length = 0
    this.idToIndex.clear()
    this.dimension = null
    this.maxPatternNorm = 0
  }

  store(id: string, vector: readonly number[], label = id): void {
    if (vector.length === 0) {
      throw new Error('Cannot store empty pattern in ModernHopfieldMemory')
    }
    if (this.dimension === null) {
      this.dimension = vector.length
    } else if (vector.length !== this.dimension) {
      throw new Error(`Pattern dimension mismatch: expected ${this.dimension}, received ${vector.length}`)
    }
    const copy = [...vector]
    const norm = l2Norm(copy)
    const entry: HopfieldStoredPattern = { id, vector: copy, label }
    const existingIdx = this.idToIndex.get(id)
    if (existingIdx !== undefined) {
      this.entries[existingIdx] = entry
      this.recomputeMaxNorm()
    } else {
      this.idToIndex.set(id, this.entries.length)
      this.entries.push(entry)
      if (norm > this.maxPatternNorm) {
        this.maxPatternNorm = norm
      }
    }
  }

  storeMany(items: readonly HopfieldStoredPattern[]): void {
    for (const item of items) {
      this.store(item.id, item.vector, item.label)
    }
  }

  private recomputeMaxNorm(): void {
    let m = 0
    for (const e of this.entries) {
      const n = l2Norm(e.vector)
      if (n > m) {
        m = n
      }
    }
    this.maxPatternNorm = m
  }

  energy(query: readonly number[], beta = this.defaultBeta): number {
    if (this.entries.length === 0) {
      throw new Error('Cannot evaluate energy on an empty ModernHopfieldMemory')
    }
    if (beta <= 0 || !Number.isFinite(beta)) {
      throw new Error(`Inverse temperature beta must be positive and finite, received ${beta}`)
    }
    const scaled = this.entries.map(e => beta * dot(e.vector, query))
    let maxVal = Number.NEGATIVE_INFINITY
    for (const s of scaled) {
      if (s > maxVal) {
        maxVal = s
      }
    }
    let sumExp = 0
    for (const s of scaled) {
      sumExp += Math.exp(s - maxVal)
    }
    const lse = maxVal + Math.log(sumExp)
    const constantTerm = Math.log(this.entries.length) / beta + 0.5 * this.maxPatternNorm * this.maxPatternNorm
    return 0.5 * dot(query, query) - lse / beta + constantTerm
  }

  step(query: readonly number[], beta = this.defaultBeta): HopfieldStepResult {
    if (this.entries.length === 0 || this.dimension === null) {
      throw new Error('Cannot execute update step on an empty ModernHopfieldMemory')
    }
    if (query.length !== this.dimension) {
      throw new Error(`Query dimension ${query.length} does not match stored dimension ${this.dimension}`)
    }
    const logits = this.entries.map(e => beta * dot(e.vector, query))
    const weights = stableSoftmax(logits)

    const next = new Array<number>(this.dimension).fill(0)
    let entropy = 0
    let topIndex = 0
    let topWeight = -1

    for (let mu = 0; mu < this.entries.length; mu += 1) {
      const w = weights[mu] ?? 0
      if (w > topWeight) {
        topWeight = w
        topIndex = mu
      }
      if (w > 1e-15) {
        entropy -= w * Math.log(w)
      }
      const vec = this.entries[mu]?.vector
      if (vec === undefined) {
        continue
      }
      for (let j = 0; j < this.dimension; j += 1) {
        next[j] = (next[j] ?? 0) + w * (vec[j] ?? 0)
      }
    }

    const topEntry = this.entries[topIndex]
    return {
      state: next,
      weights,
      energy: this.energy(next, beta),
      entropy,
      topIndex,
      topId: topEntry?.id ?? '',
      topWeight,
    }
  }

  retrieve(cue: readonly number[], options: HopfieldRetrievalOptions = {}): HopfieldRetrievalResult {
    if (this.entries.length === 0 || this.dimension === null) {
      throw new Error('Cannot retrieve from an empty ModernHopfieldMemory')
    }
    const beta = options.beta ?? this.defaultBeta
    const maxSteps = Math.max(1, options.maxSteps ?? 12)
    const tolerance = options.tolerance ?? 1e-9

    let cur: readonly number[] = [...cue]
    const energies: number[] = [this.energy(cur, beta)]
    let energyMonotonic = true
    let lastStep = this.step(cur, beta)
    let steps = 0

    for (let s = 1; s <= maxSteps; s += 1) {
      steps = s
      lastStep = this.step(cur, beta)
      const prevE = energies[energies.length - 1] ?? Number.POSITIVE_INFINITY
      if (lastStep.energy > prevE + 1e-10) {
        energyMonotonic = false
      }
      energies.push(lastStep.energy)
      const delta = l2Distance(cur, lastStep.state)
      cur = lastStep.state
      if (delta <= tolerance) {
        break
      }
    }

    const matched = this.entries[lastStep.topIndex]
    if (matched === undefined) {
      throw new Error('Hopfield retrieval failed to identify a matched pattern')
    }

    const sortedWeights = [...lastStep.weights].sort((a, b) => b - a)
    const topWeight = sortedWeights[0] ?? 0
    const secondWeight = sortedWeights[1] ?? 0

    return {
      retrievedVector: cur,
      matchedId: matched.id,
      matchedLabel: matched.label,
      matchedVector: matched.vector,
      weights: lastStep.weights,
      topWeight,
      secondWeight,
      separationMargin: topWeight - secondWeight,
      cosineSimilarity: cosineSimilarityVec(cur, matched.vector),
      l2Error: l2Distance(cur, matched.vector),
      steps,
      energies,
      energyMonotonic,
    }
  }
}

// ============================================================================
// Balanced Ternary Vector Symbolic Architecture {-1, 0, +1}^D
// ============================================================================

export interface VsaQueryMatch {
  readonly name: string
  readonly cosineSimilarity: number
  readonly dotSimilarity: number
}

export interface VsaQueryResult {
  readonly bestMatch: VsaQueryMatch | null
  readonly separationMargin: number
  readonly matches: readonly VsaQueryMatch[]
}

function balancedToMod3(t: BalancedTrit): 0 | 1 | 2 {
  if (t === 1) {
    return 1
  }
  if (t === -1) {
    return 2
  }
  return 0
}

function mod3ToBalanced(m: number): BalancedTrit {
  const r = ((m % 3) + 3) % 3
  if (r === 1) {
    return 1
  }
  if (r === 2) {
    return -1
  }
  return 0
}

/**
 * Deterministic balanced ternary Vector Symbolic Architecture over {-1, 0, +1}^D:
 * - Atomic symbols generated algebraically via finite-field Legendre cubic characters
 *   over F_p (Weil character-sum quasi-orthogonality under dot, bind, and cyclic permute; zero PRNG)
 * - Exact multiplicative bind / unbind (distributing over ternary bundle)
 * - Exact modular Z_3 bindModular / unbindModular (bijective even with zeros)
 * - Unbiased symmetric ternary threshold bundle producing {-1, 0, +1}^D
 * - Exact cyclic permutation permute / inversePermute for ordered sequences
 */
export class TernaryVsa {
  readonly dimension: number
  private readonly seed: number
  private readonly fieldPrime: number
  private readonly legendreTable: Int8Array
  private readonly codebook = new Map<string, readonly BalancedTrit[]>()

  constructor(dimension = 1024, seed = 202607) {
    if (dimension < 16 || !Number.isInteger(dimension)) {
      throw new Error(`TernaryVsa dimension must be an integer >= 16, received ${dimension}`)
    }
    this.dimension = dimension
    this.seed = Math.abs(Math.trunc(seed))
    this.fieldPrime = nextPrimeAtLeast(dimension)
    this.legendreTable = buildLegendreTable(this.fieldPrime)
  }

  private symbolPolyCoeffs(tag: string): readonly [number, number, number] {
    const p = this.fieldPrime
    const seedMod = this.seed % p
    let b = (1 + seedMod) % p
    let c = (3 + seedMod * 7) % p
    let d = (5 + seedMod * 13) % p
    for (let i = 0; i < tag.length; i += 1) {
      const ch = tag.charCodeAt(i)
      b = (b * 131 + ch + i + 1) % p
      c = (c * 257 + ch * (i + 3) + 7) % p
      d = (d * 521 + ch * (i + 5) + 19) % p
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
    const vec = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      // Exact monic cubic f(i) = i^3 + b*i^2 + c*i + d (mod p) evaluated via Horner's rule
      const t1 = (i + b) % p
      const t2 = (t1 * i + c) % p
      const val = (t2 * i + d) % p
      vec[i] = this.legendreTable[val] === 1 ? 1 : -1
    }
    this.codebook.set(name, vec)
    return vec
  }

  sparseSymbol(name: string, density = 0.67): readonly BalancedTrit[] {
    const cached = this.codebook.get(name)
    if (cached !== undefined) {
      return cached
    }
    const clamped = Math.max(0.1, Math.min(1, density))
    const p = this.fieldPrime
    const cutoff = Math.round(clamped * p)
    const [b, c, d] = this.symbolPolyCoeffs(`sparse:${name}`)
    const [sb, sc, sd] = this.symbolPolyCoeffs(`mask:${name}`)
    const maskA = 1 + (sb % (p - 1))
    const vec = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const m1 = (maskA * i + sc) % p
      const maskVal = (m1 * i + sd) % p
      if (maskVal >= cutoff) {
        vec[i] = 0
      } else {
        const t1 = (i + b) % p
        const t2 = (t1 * i + c) % p
        const val = (t2 * i + d) % p
        vec[i] = this.legendreTable[val] === 1 ? 1 : -1
      }
    }
    this.codebook.set(name, vec)
    return vec
  }

  registerSymbol(name: string, vector: readonly BalancedTrit[]): void {
    if (vector.length !== this.dimension) {
      throw new Error(`Vector dimension ${vector.length} does not match VSA dimension ${this.dimension}`)
    }
    this.codebook.set(name, [...vector])
  }

  symbolNames(): readonly string[] {
    return [...this.codebook.keys()].sort()
  }

  /** Elementwise multiplicative binding (self-inverse on dense atomic roles and distributive over bundle). */
  bind(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): readonly BalancedTrit[] {
    this.assertDim(a)
    this.assertDim(b)
    const out = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const prod = (a[i] ?? 0) * (b[i] ?? 0)
      out[i] = prod > 0 ? 1 : prod < 0 ? -1 : 0
    }
    return out
  }

  /** Exact unbinding for multiplicative role-filler pairs. */
  unbind(composite: readonly BalancedTrit[], role: readonly BalancedTrit[]): readonly BalancedTrit[] {
    return this.bind(composite, role)
  }

  /** Bijective modular Z_3 role-filler binding supporting arbitrary sparse balanced ternary vectors. */
  bindModular(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): readonly BalancedTrit[] {
    this.assertDim(a)
    this.assertDim(b)
    const out = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const ma = balancedToMod3(a[i] ?? 0)
      const mb = balancedToMod3(b[i] ?? 0)
      out[i] = mod3ToBalanced(ma + mb)
    }
    return out
  }

  /** Exact inverse of bindModular over Z_3^D. */
  unbindModular(composite: readonly BalancedTrit[], role: readonly BalancedTrit[]): readonly BalancedTrit[] {
    this.assertDim(composite)
    this.assertDim(role)
    const out = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const mc = balancedToMod3(composite[i] ?? 0)
      const mr = balancedToMod3(role[i] ?? 0)
      out[i] = mod3ToBalanced(mc - mr)
    }
    return out
  }

  /** Clipped symmetric threshold superposition producing balanced ternary {-1, 0, +1}^D. */
  bundle(vectors: readonly (readonly BalancedTrit[])[], threshold = 0): readonly BalancedTrit[] {
    if (vectors.length === 0) {
      return new Array<BalancedTrit>(this.dimension).fill(0)
    }
    const sums = new Int32Array(this.dimension)
    for (const v of vectors) {
      this.assertDim(v)
      for (let i = 0; i < this.dimension; i += 1) {
        sums[i] = (sums[i] ?? 0) + (v[i] ?? 0)
      }
    }
    const out = new Array<BalancedTrit>(this.dimension)
    for (let i = 0; i < this.dimension; i += 1) {
      const s = sums[i] ?? 0
      if (s > threshold) {
        out[i] = 1
      } else if (s < -threshold) {
        out[i] = -1
      } else {
        out[i] = 0
      }
    }
    return out
  }

  /** Exact cyclic shift rho^shift(v). */
  permute(vector: readonly BalancedTrit[], shift = 1): readonly BalancedTrit[] {
    this.assertDim(vector)
    const d = this.dimension
    const k = ((shift % d) + d) % d
    const out = new Array<BalancedTrit>(d)
    for (let i = 0; i < d; i += 1) {
      out[(i + k) % d] = vector[i] ?? 0
    }
    return out
  }

  inversePermute(vector: readonly BalancedTrit[], shift = 1): readonly BalancedTrit[] {
    return this.permute(vector, -shift)
  }

  cosineSimilarity(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): number {
    this.assertDim(a)
    this.assertDim(b)
    return cosineSimilarityVec(a, b)
  }

  dotSimilarity(a: readonly BalancedTrit[], b: readonly BalancedTrit[]): number {
    this.assertDim(a)
    this.assertDim(b)
    return dot(a, b) / this.dimension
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
        cosineSimilarity: this.cosineSimilarity(probe, vec),
        dotSimilarity: this.dotSimilarity(probe, vec),
      })
    }
    matches.sort((x, y) => {
      if (Math.abs(y.cosineSimilarity - x.cosineSimilarity) > 1e-12) {
        return y.cosineSimilarity - x.cosineSimilarity
      }
      return x.name.localeCompare(y.name)
    })
    const topK = options.topK ?? matches.length
    const sliced = matches.slice(0, Math.max(0, topK))
    const best = sliced[0] ?? null
    const second = sliced[1] ?? null
    const separationMargin =
      best !== null ? best.cosineSimilarity - (second !== null ? second.cosineSimilarity : 0) : 0
    return {
      bestMatch: best,
      separationMargin,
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
    const probe = this.inversePermute(sequenceVector, position)
    return this.queryCodebook(probe, { candidateNames })
  }

  private assertDim(v: readonly BalancedTrit[]): void {
    if (v.length !== this.dimension) {
      throw new Error(`Expected VSA vector of length ${this.dimension}, received ${v.length}`)
    }
  }
}

// ============================================================================
// Complete Nine-System Memory Architecture
// ============================================================================

export interface SensoryMemoryEntry {
  readonly id: string
  readonly tick: number
  readonly domain: string
  readonly observationChannels: readonly number[]
  readonly featureVector: readonly number[]
  readonly structuralTags: readonly string[]
  readonly salience: number
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
}

export interface WorkingMemorySlot {
  readonly id: string
  readonly label: string
  readonly domain: string
  readonly activeGoal: string
  readonly focusPriority: number
  readonly featureVector: readonly number[]
  readonly structuralTags: readonly string[]
  readonly vsaBinding?: readonly BalancedTrit[]
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
}

export interface EpisodicMemoryEntry {
  readonly id: string
  readonly problemId: string
  readonly domain: string
  readonly states: readonly string[]
  readonly actions: readonly string[]
  readonly totalCost: number
  readonly succeeded: boolean
  readonly verified: boolean
  readonly tick: number
  readonly featureVector: readonly number[]
  readonly structuralTags: readonly string[]
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
}

export interface SemanticMemoryEntry {
  readonly id: string
  readonly conceptName: string
  readonly canonicalSignature: string
  readonly predicateDescription: string
  readonly domain: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly number[]
  readonly confidence: number
  readonly supportCount: number
  readonly retrievalCost: number
  readonly expectedUtility: number
  readonly mergedFromIds: readonly string[]
}

export interface ProceduralMemoryEntry {
  readonly id: string
  readonly skillName: string
  readonly actionSequence: readonly string[]
  readonly preconditionTags: readonly string[]
  readonly effectTags: readonly string[]
  readonly domain: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly number[]
  readonly successCount: number
  readonly attemptCount: number
  readonly reliability: number
  readonly averageCost: number
  readonly retrievalCost: number
  readonly expectedUtility: number
  readonly promotedFromEpisodes: readonly string[]
}

export interface PredictiveMemoryEntry {
  readonly id: string
  readonly domain: string
  readonly preStateSignature: string
  readonly action: string
  readonly predictedNextSignature: string
  readonly meanPredictionError: number
  readonly observationCount: number
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly number[]
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
}

export interface ProblemMemoryEntry {
  readonly id: string
  readonly problemClass: string
  readonly domain: string
  readonly initialSignature: string
  readonly goalSignature: string
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly number[]
  readonly solvedCount: number
  readonly attemptCount: number
  readonly bestCost: number
  readonly linkedSkillIds: readonly string[]
  readonly linkedFailureIds: readonly string[]
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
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
  readonly featureVector: readonly number[]
  readonly occurrenceCount: number
  readonly preserved: true
  readonly witnessTraces: readonly (readonly string[])[]
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
}

export interface MetacognitiveMemoryEntry {
  readonly id: string
  readonly solverName: string
  readonly representationName: string
  readonly problemClass: string
  readonly domain: string
  readonly solveSuccessRate: number
  readonly meanExpansions: number
  readonly meanWallMs: number
  readonly calibrationError: number
  readonly sampleCount: number
  readonly structuralTags: readonly string[]
  readonly featureVector: readonly number[]
  readonly reliability: number
  readonly retrievalCost: number
  readonly expectedUtility: number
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
  readonly similarity: number
  readonly applicability: number
  readonly reliability: number
  readonly expectedUtility: number
  readonly retrievalCost: number
}

export interface RetrievalQuery {
  readonly domain?: string
  readonly featureVector?: readonly number[]
  readonly structuralTags: readonly string[]
  readonly requiredTags?: readonly string[]
  readonly systems?: readonly MemorySystemKind[]
  readonly weights?: Partial<RetrievalWeights>
  readonly topK?: number
}

export interface RetrievalScoreBreakdown {
  readonly similarity: number
  readonly applicability: number
  readonly reliability: number
  readonly expectedUtility: number
  readonly retrievalCost: number
  readonly totalScore: number
}

export interface ScoredMemoryResult {
  readonly system: MemorySystemKind
  readonly id: string
  readonly entry: AnyMemoryEntry
  readonly score: RetrievalScoreBreakdown
}

export interface ConsolidationOptions {
  readonly semanticMergeSimilarity?: number
  readonly minEpisodeSupportForSkill?: number
  readonly minSuccessRateForSkill?: number
}

export interface ConsolidationReport {
  readonly semanticBefore: number
  readonly semanticAfter: number
  readonly conceptsMerged: number
  readonly proceduralBefore: number
  readonly proceduralAfter: number
  readonly skillsPromoted: number
  readonly failuresBefore: number
  readonly failuresAfter: number
  readonly distinctFailureKeysBefore: number
  readonly distinctFailureKeysAfter: number
  readonly allFailureCounterexamplesRetained: boolean
  readonly episodesProcessed: number
  readonly hopfieldPatternsIndexed: number
}

export interface NineSystemConfig {
  readonly sensoryCapacity?: number
  readonly workingCapacity?: number
  readonly vsaDimension?: number
  readonly vsaSeed?: number
  readonly hopfieldBeta?: number
}

const DEFAULT_RETRIEVAL_WEIGHTS: RetrievalWeights = {
  similarity: 0.30,
  applicability: 0.25,
  reliability: 0.20,
  expectedUtility: 0.20,
  retrievalCost: 0.05,
}

function jaccardSimilarity(a: readonly string[], b: readonly string[]): number {
  if (a.length === 0 && b.length === 0) {
    return 0
  }
  const setA = new Set(a)
  const setB = new Set(b)
  let inter = 0
  for (const x of setA) {
    if (setB.has(x)) {
      inter += 1
    }
  }
  const union = setA.size + setB.size - inter
  return union > 0 ? inter / union : 0
}

function tagCoverage(itemTags: readonly string[], requiredTags: readonly string[]): number {
  if (requiredTags.length === 0) {
    return 1
  }
  const set = new Set(itemTags)
  let hit = 0
  for (const r of requiredTags) {
    if (set.has(r)) {
      hit += 1
    }
  }
  return hit / requiredTags.length
}

function normalizeUnit(v: readonly number[]): number[] {
  const n = l2Norm(v)
  if (n <= 1e-12) {
    return [...v]
  }
  return v.map(x => x / n)
}

function averageVectors(vectors: readonly (readonly number[])[]): number[] {
  const first = vectors[0]
  if (first === undefined) {
    return []
  }
  const d = first.length
  const acc = new Array<number>(d).fill(0)
  let count = 0
  for (const v of vectors) {
    if (v.length !== d) {
      continue
    }
    count += 1
    for (let i = 0; i < d; i += 1) {
      acc[i] = (acc[i] ?? 0) + (v[i] ?? 0)
    }
  }
  if (count === 0) {
    return []
  }
  return acc.map(x => x / count)
}

function failureSignatureKey(f: FailureMemoryEntry): string {
  return `${f.domain}|${f.violatedPredicate}|${f.failingStateSignature}|${f.attemptedAction}`
}

/**
 * Complete Nine-System Memory Architecture combining:
 * 1. Sensory (ring buffer), 2. Working (active capacity-bounded slots), 3. Episodic,
 * 4. Semantic, 5. Procedural, 6. Predictive, 7. Problem, 8. Failure (never pruned),
 * 9. Metacognitive, backed by ModernHopfieldMemory and TernaryVsa.
 */
export class NineSystemMemory {
  private readonly sensoryCapacity: number
  private readonly workingCapacity: number

  readonly hopfield: ModernHopfieldMemory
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
    this.sensoryCapacity = Math.max(1, config.sensoryCapacity ?? 64)
    this.workingCapacity = Math.max(1, config.workingCapacity ?? 16)
    this.hopfield = new ModernHopfieldMemory(config.hopfieldBeta ?? 8.0)
    this.vsa = new TernaryVsa(config.vsaDimension ?? 1024, config.vsaSeed ?? 202607)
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
    this.workingStore.sort((a, b) =>
      Math.abs(b.focusPriority - a.focusPriority) > 1e-12
        ? b.focusPriority - a.focusPriority
        : a.id.localeCompare(b.id),
    )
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
      readonly occurrenceCount?: number
      readonly witnessTraces?: readonly (readonly string[])[]
    },
  ): void {
    const normalized: FailureMemoryEntry = {
      ...entry,
      occurrenceCount: entry.occurrenceCount ?? 1,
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
          expectedUtility: Math.max(existing.expectedUtility, normalized.expectedUtility),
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
        const wPrev = prev.sampleCount / total
        const wNew = entry.sampleCount / total
        this.metacognitiveStore[idx] = {
          ...entry,
          id: prev.id,
          sampleCount: total,
          solveSuccessRate: wPrev * prev.solveSuccessRate + wNew * entry.solveSuccessRate,
          meanExpansions: wPrev * prev.meanExpansions + wNew * entry.meanExpansions,
          meanWallMs: wPrev * prev.meanWallMs + wNew * entry.meanWallMs,
          calibrationError: wPrev * prev.calibrationError + wNew * entry.calibrationError,
          reliability: Math.max(0, Math.min(1, wPrev * prev.reliability + wNew * entry.reliability)),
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

  countsBySystem(): Readonly<Record<MemorySystemKind, number>> {
    return {
      sensory: this.sensoryStore.length,
      working: this.workingStore.length,
      episodic: this.episodicStore.length,
      semantic: this.semanticStore.length,
      procedural: this.proceduralStore.length,
      predictive: this.predictiveStore.length,
      problem: this.problemStore.length,
      failure: this.failureStore.length,
      metacognitive: this.metacognitiveStore.length,
    }
  }

  recommendSolver(problemClass: string): MetacognitiveMemoryEntry | null {
    const matching = this.metacognitiveStore.filter(m => m.problemClass === problemClass)
    if (matching.length === 0) {
      return null
    }
    matching.sort((a, b) => {
      const scoreA = a.solveSuccessRate - 0.001 * a.meanExpansions - 0.25 * a.calibrationError
      const scoreB = b.solveSuccessRate - 0.001 * b.meanExpansions - 0.25 * b.calibrationError
      if (Math.abs(scoreB - scoreA) > 1e-12) {
        return scoreB - scoreA
      }
      return a.solverName.localeCompare(b.solverName)
    })
    return matching[0] ?? null
  }

  // ---- Structural Case-Based Retrieval R(k, P) ----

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

    // Pre-index failure actions in the query's domain to down-rank skills blocked by known counterexamples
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

    const scored: ScoredMemoryResult[] = []
    const required = query.requiredTags ?? []

    for (const { system, entry } of candidates) {
      const tagSim = jaccardSimilarity(entry.structuralTags, query.structuralTags)
      let vecSim = 0
      const hasVec =
        query.featureVector !== undefined &&
        query.featureVector.length > 0 &&
        entry.featureVector.length === query.featureVector.length
      if (hasVec && query.featureVector !== undefined) {
        vecSim = Math.max(0, cosineSimilarityVec(entry.featureVector, query.featureVector))
      }

      const similarity =
        hasVec && query.structuralTags.length > 0
          ? 0.5 * vecSim + 0.5 * tagSim
          : hasVec
            ? vecSim
            : tagSim

      // Applicability: required-tag coverage + domain match + cross-domain structural coverage - failure conflict
      const reqCov = tagCoverage(entry.structuralTags, required)
      const domainBonus = query.domain === undefined ? 0.5 : entry.domain === query.domain ? 1.0 : 0.35
      let applicability = 0.65 * reqCov + 0.35 * domainBonus
      if (system === 'procedural') {
        const proc = entry as ProceduralMemoryEntry
        const preCov = tagCoverage(query.structuralTags, proc.preconditionTags)
        applicability = 0.5 * applicability + 0.5 * preCov
        const hitsKnownFailure = proc.actionSequence.some(a => blockedActions.has(a))
        if (hitsKnownFailure && proc.reliability < 0.7) {
          applicability *= 0.6
        }
      }

      const reliability =
        system === 'semantic'
          ? (entry as SemanticMemoryEntry).confidence
          : 'reliability' in entry
            ? entry.reliability
            : 0.5

      const expectedUtility = entry.expectedUtility
      const retrievalCost = entry.retrievalCost

      const totalScore =
        weights.similarity * similarity +
        weights.applicability * applicability +
        weights.reliability * reliability +
        weights.expectedUtility * expectedUtility -
        weights.retrievalCost * retrievalCost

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
      if (Math.abs(b.score.totalScore - a.score.totalScore) > 1e-12) {
        return b.score.totalScore - a.score.totalScore
      }
      return a.id.localeCompare(b.id)
    })

    const topK = query.topK ?? scored.length
    return scored.slice(0, Math.max(0, topK))
  }

  // ---- Wake-Sleep Consolidation ----

  consolidate(options: ConsolidationOptions = {}): ConsolidationReport {
    const mergeSimThreshold = options.semanticMergeSimilarity ?? 0.96
    const minEpisodeSupport = options.minEpisodeSupportForSkill ?? 2
    const minSuccessRate = options.minSuccessRateForSkill ?? 0.75

    const semanticBefore = this.semanticStore.length
    const proceduralBefore = this.proceduralStore.length
    const failuresBefore = this.failureStore.length
    const distinctFailureKeysBefore = new Set(this.failureStore.map(failureSignatureKey)).size

    // 1. Deduplicate and merge equivalent semantic concepts
    const mergedSemantics: SemanticMemoryEntry[] = []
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
          cosineSimilarityVec(existing.featureVector, concept.featureVector) >= mergeSimThreshold &&
          jaccardSimilarity(existing.structuralTags, concept.structuralTags) >= 0.5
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
        const existing = mergedSemantics[matchIdx]
        if (existing !== undefined) {
          const totalSupport = existing.supportCount + concept.supportCount
          const weightedConf =
            (existing.confidence * existing.supportCount + concept.confidence * concept.supportCount) /
            Math.max(1, totalSupport)
          const mergedTags = [...new Set([...existing.structuralTags, ...concept.structuralTags])].sort()
          const mergedIds = [
            ...new Set([
              ...(existing.mergedFromIds.length > 0 ? existing.mergedFromIds : [existing.id]),
              ...(concept.mergedFromIds.length > 0 ? concept.mergedFromIds : [concept.id]),
            ]),
          ].sort()
          const mergedVec =
            existing.featureVector.length === concept.featureVector.length && existing.featureVector.length > 0
              ? averageVectors([existing.featureVector, concept.featureVector])
              : existing.featureVector

          mergedSemantics[matchIdx] = {
            ...existing,
            structuralTags: mergedTags,
            featureVector: mergedVec,
            supportCount: totalSupport,
            confidence: Math.min(1, weightedConf + 0.02 * Math.min(5, totalSupport - 1)),
            expectedUtility: Math.max(existing.expectedUtility, concept.expectedUtility),
            retrievalCost: Math.min(existing.retrievalCost, concept.retrievalCost),
            mergedFromIds: mergedIds,
          }
        }
      }
    }
    this.semanticStore = mergedSemantics

    // 2. Promote high-success recurring procedural traces from episodic memory
    interface TraceStats {
      readonly domain: string
      readonly actions: readonly string[]
      readonly episodeIds: string[]
      readonly vectors: (readonly number[])[]
      readonly tags: Set<string>
      successCount: number
      attemptCount: number
      totalCostSum: number
    }

    const traceStats = new Map<string, TraceStats>()
    for (const ep of this.episodicStore) {
      if (ep.actions.length < 2) {
        continue
      }
      const key = `${ep.domain}::${ep.actions.join('>')}`
      let stats = traceStats.get(key)
      if (stats === undefined) {
        stats = {
          domain: ep.domain,
          actions: [...ep.actions],
          episodeIds: [],
          vectors: [],
          tags: new Set<string>(),
          successCount: 0,
          attemptCount: 0,
          totalCostSum: 0,
        }
        traceStats.set(key, stats)
      }
      stats.attemptCount += 1
      if (ep.succeeded && ep.verified) {
        stats.successCount += 1
        stats.totalCostSum += ep.totalCost
        stats.episodeIds.push(ep.id)
        if (ep.featureVector.length > 0) {
          stats.vectors.push(ep.featureVector)
        }
        for (const t of ep.structuralTags) {
          stats.tags.add(t)
        }
      }
    }

    let skillsPromoted = 0
    for (const [key, stats] of [...traceStats.entries()].sort((a, b) => a[0].localeCompare(b[0]))) {
      const rate = stats.attemptCount > 0 ? stats.successCount / stats.attemptCount : 0
      if (stats.successCount < minEpisodeSupport || rate < minSuccessRate) {
        continue
      }
      const skillId = `skill_${canonicalKeyDigestHex(key)}`
      const existingIdx = this.proceduralStore.findIndex(
        p => p.id === skillId || (p.domain === stats.domain && p.actionSequence.join('>') === stats.actions.join('>')),
      )
      const avgCost = stats.totalCostSum / Math.max(1, stats.successCount)
      const rel = (stats.successCount + 1) / (stats.attemptCount + 2)
      const tags = [...stats.tags].sort()
      const avgVec = averageVectors(stats.vectors)

      if (existingIdx >= 0) {
        const prev = this.proceduralStore[existingIdx]
        if (prev !== undefined) {
          const allEps = [...new Set([...prev.promotedFromEpisodes, ...stats.episodeIds])].sort()
          this.proceduralStore[existingIdx] = {
            ...prev,
            successCount: Math.max(prev.successCount, stats.successCount),
            attemptCount: Math.max(prev.attemptCount, stats.attemptCount),
            reliability: Math.max(prev.reliability, rel),
            averageCost: Math.min(prev.averageCost, avgCost),
            promotedFromEpisodes: allEps,
          }
        }
      } else {
        skillsPromoted += 1
        this.proceduralStore.push({
          id: skillId,
          skillName: `macro_${stats.domain}_${stats.actions.join('_')}`,
          actionSequence: stats.actions,
          preconditionTags: tags.slice(0, 2),
          effectTags: tags,
          domain: stats.domain,
          structuralTags: tags,
          featureVector: avgVec,
          successCount: stats.successCount,
          attemptCount: stats.attemptCount,
          reliability: rel,
          averageCost: avgCost,
          retrievalCost: 0.1 + 0.02 * stats.actions.length,
          expectedUtility: Math.min(1, 0.65 + 0.1 * stats.actions.length),
          promotedFromEpisodes: [...stats.episodeIds].sort(),
        })
      }
    }

    // 3. Strictly retain every distinct failure counterexample (deduplicate exact matches, never drop)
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
          expectedUtility: Math.max(existing.expectedUtility, f.expectedUtility),
          preserved: true,
        })
      }
    }
    this.failureStore = [...consolidatedFailures.values()].sort((a, b) => a.id.localeCompare(b.id))

    // 4. Cross-link problems with matching skills and failure counterexamples
    for (let i = 0; i < this.problemStore.length; i += 1) {
      const prob = this.problemStore[i]
      if (prob === undefined) {
        continue
      }
      const matchingSkills = this.proceduralStore
        .filter(s => s.domain === prob.domain || jaccardSimilarity(s.structuralTags, prob.structuralTags) >= 0.4)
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

    // 5. Refresh ModernHopfieldMemory index across all uniformly dimensioned semantic/procedural/failure vectors
    const indexable: { id: string; vector: readonly number[]; label: string }[] = []
    let targetDim = 0
    const tryAdd = (id: string, vector: readonly number[], label: string): void => {
      if (vector.length === 0) {
        return
      }
      if (targetDim === 0) {
        targetDim = vector.length
      }
      if (vector.length === targetDim) {
        indexable.push({ id, vector: normalizeUnit(vector), label })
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
      this.hopfield.clear()
      this.hopfield.storeMany(indexable)
    }

    const distinctFailureKeysAfter = new Set(this.failureStore.map(failureSignatureKey)).size

    return {
      semanticBefore,
      semanticAfter: this.semanticStore.length,
      conceptsMerged: semanticBefore - this.semanticStore.length,
      proceduralBefore,
      proceduralAfter: this.proceduralStore.length,
      skillsPromoted,
      failuresBefore,
      failuresAfter: this.failureStore.length,
      distinctFailureKeysBefore,
      distinctFailureKeysAfter,
      allFailureCounterexamplesRetained: distinctFailureKeysAfter === distinctFailureKeysBefore,
      episodesProcessed: this.episodicStore.length,
      hopfieldPatternsIndexed: indexable.length,
    }
  }
}
