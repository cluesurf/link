/**
 * Associative memory and reversible computation primitives:
 * - Universal Associative Operator R(q) = V sigma(K^T q)
 * - Modern Hopfield energy descent E(q) and unit gradient update q' = X softmax(beta X^T q)
 * - Exact order-3 reversible ternary associative embedding U_R(x, y) = (x, (y + R(x)) mod 3)
 * - Fixed-law tripartite learning s = (x, m, w) under one immutable global bijection F
 * - Coarse observation projection exposing local branching from globally deterministic dynamics
 *
 * Strictly deterministic (zero Math.random).
 */

export type Trit = 0 | 1 | 2

export interface AssociativeRecallResult {
  readonly output: readonly number[]
  readonly weights: readonly number[]
  readonly weightSum: number
  readonly entropy: number
}

export interface HopfieldTrajectory {
  readonly states: readonly (readonly number[])[]
  readonly energies: readonly number[]
  readonly monotonicNonIncreasing: boolean
}

export interface TripartiteState {
  readonly x: readonly Trit[]
  readonly m: readonly Trit[]
  readonly w: readonly Trit[]
}

export function dotProduct(a: readonly number[], b: readonly number[]): number {
  if (a.length !== b.length) {
    throw new Error(`Dimension mismatch in dotProduct: ${a.length} vs ${b.length}`)
  }
  let acc = 0
  for (let i = 0; i < a.length; i += 1) {
    acc += (a[i] ?? 0) * (b[i] ?? 0)
  }
  return acc
}

export function squaredNorm(v: readonly number[]): number {
  return dotProduct(v, v)
}

export function stableSoftmax(logits: readonly number[]): readonly number[] {
  if (logits.length === 0) {
    return []
  }
  let maxVal = Number.NEGATIVE_INFINITY
  for (const x of logits) {
    if (x > maxVal) {
      maxVal = x
    }
  }
  const exps: number[] = []
  let sum = 0
  for (const x of logits) {
    const e = Math.exp(x - maxVal)
    exps.push(e)
    sum += e
  }
  return exps.map(e => e / sum)
}

/**
 * Universal Associative Operator: R(q) = V softmax(beta K^T q).
 * keys[mu] is the mu-th key column (dimension d_k); values[mu] is the mu-th value column (dimension d_v).
 */
export function universalAssociativeRecall(
  query: readonly number[],
  keys: readonly (readonly number[])[],
  values: readonly (readonly number[])[],
  beta: number,
): AssociativeRecallResult {
  if (keys.length === 0 || keys.length !== values.length) {
    throw new Error(`keys and values must be non-empty with equal count`)
  }
  const firstVal = values[0]
  if (firstVal === undefined) {
    throw new Error('values must be non-empty')
  }
  const logits = keys.map(k => beta * dotProduct(k, query))
  const weights = stableSoftmax(logits)
  const outDim = firstVal.length
  const output = new Array<number>(outDim).fill(0)

  let weightSum = 0
  let entropy = 0
  for (let mu = 0; mu < weights.length; mu += 1) {
    const w = weights[mu] ?? 0
    weightSum += w
    if (w > 0) {
      entropy -= w * Math.log(w)
    }
    const valVec = values[mu]
    if (valVec === undefined || valVec.length !== outDim) {
      throw new Error(`Value vector dimension mismatch at index ${mu}`)
    }
    for (let j = 0; j < outDim; j += 1) {
      output[j] = (output[j] ?? 0) + w * (valVec[j] ?? 0)
    }
  }

  return { output, weights, weightSum, entropy }
}

/**
 * Modern Hopfield energy function:
 * E(q) = 0.5 ||q||^2 - (1 / beta) log sum_mu exp(beta x_mu^T q)
 */
export function modernHopfieldEnergy(
  query: readonly number[],
  patterns: readonly (readonly number[])[],
  beta: number,
): number {
  if (beta <= 0 || patterns.length === 0) {
    throw new Error('beta must be positive and patterns non-empty')
  }
  const scaled = patterns.map(p => beta * dotProduct(p, query))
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
  return 0.5 * squaredNorm(query) - lse / beta
}

export function modernHopfieldStep(
  query: readonly number[],
  patterns: readonly (readonly number[])[],
  beta: number,
): readonly number[] {
  return universalAssociativeRecall(query, patterns, patterns, beta).output
}

export function runModernHopfieldDescent(
  initialQuery: readonly number[],
  patterns: readonly (readonly number[])[],
  beta: number,
  steps: number,
): HopfieldTrajectory {
  const states: (readonly number[])[] = [[...initialQuery]]
  const energies: number[] = [modernHopfieldEnergy(initialQuery, patterns, beta)]
  let cur = initialQuery
  let monotonicNonIncreasing = true

  for (let t = 0; t < steps; t += 1) {
    const next = modernHopfieldStep(cur, patterns, beta)
    const nextE = modernHopfieldEnergy(next, patterns, beta)
    const prevE = energies[energies.length - 1] ?? Number.POSITIVE_INFINITY
    if (nextE > prevE + 1e-11) {
      monotonicNonIncreasing = false
    }
    states.push(next)
    energies.push(nextE)
    cur = next
  }

  return { states, energies, monotonicNonIncreasing }
}

export function toTrit(n: number): Trit {
  const r = ((n % 3) + 3) % 3
  return r as Trit
}

export function mod3Add(a: Trit, b: Trit): Trit {
  return ((a + b) % 3) as Trit
}

export function mod3Sub(a: Trit, b: Trit): Trit {
  return ((a + (3 - b)) % 3) as Trit
}

export function mod3Mul(a: Trit, b: Trit): Trit {
  return ((a * b) % 3) as Trit
}

/**
 * Exact order-3 reversible ternary associative embedding:
 * U_R(x, y) = (x, (y + R(x)) mod 3)
 * U_R^{-1}(x, y) = (x, (y - R(x)) mod 3)
 * U_R^3 = I for ANY (including strictly many-to-one non-injective) retrieval map R.
 */
export class ReversibleTernaryEmbedding {
  constructor(private readonly retrievalMap: (x: readonly Trit[]) => readonly Trit[]) {}

  forward(x: readonly Trit[], y: readonly Trit[]): { x: readonly Trit[]; y: readonly Trit[] } {
    const r = this.retrievalMap(x)
    if (r.length !== y.length) {
      throw new Error(`Target register dimension ${y.length} does not match R(x) dimension ${r.length}`)
    }
    const yNext = y.map((yi, idx) => mod3Add(yi, r[idx] ?? 0))
    return { x: [...x], y: yNext }
  }

  inverse(x: readonly Trit[], y: readonly Trit[]): { x: readonly Trit[]; y: readonly Trit[] } {
    const r = this.retrievalMap(x)
    if (r.length !== y.length) {
      throw new Error(`Target register dimension ${y.length} does not match R(x) dimension ${r.length}`)
    }
    const yPrev = y.map((yi, idx) => mod3Sub(yi, r[idx] ?? 0))
    return { x: [...x], y: yPrev }
  }

  applyPower(x: readonly Trit[], y: readonly Trit[], power: number): { x: readonly Trit[]; y: readonly Trit[] } {
    let cur = { x: [...x] as readonly Trit[], y: [...y] as readonly Trit[] }
    for (let k = 0; k < power; k += 1) {
      cur = this.forward(cur.x, cur.y)
    }
    return cur
  }
}

function slowWeightDeltaTrit(x: Trit, m: Trit): Trit {
  return x === 2 && m === 2 ? 1 : 0
}

/**
 * Single immutable global bijection F(x, m, w) = (x', m', w') over Fin 3^d x Fin 3^d x Fin 3^d:
 * - Fast working compute: x'_i = (x_i + w_i * (m_i + 1)) mod 3
 * - Medium memory register: m'_i = (m_i + w_i * x'_i) mod 3
 * - Slow coupling adaptation: w'_i = (w_i + delta(x'_i, m'_i)) mod 3
 */
export class FixedLawTripartiteSystem {
  step(state: TripartiteState): TripartiteState {
    const d = state.x.length
    if (state.m.length !== d || state.w.length !== d) {
      throw new Error('Tripartite registers x, m, w must share dimension')
    }
    const xNext: Trit[] = []
    const mNext: Trit[] = []
    const wNext: Trit[] = []

    for (let i = 0; i < d; i += 1) {
      const xi = state.x[i] ?? 0
      const mi = state.m[i] ?? 0
      const wi = state.w[i] ?? 0
      const xPrime = mod3Add(xi, mod3Mul(wi, mod3Add(mi, 1)))
      const mPrime = mod3Add(mi, mod3Mul(wi, xPrime))
      const wPrime = mod3Add(wi, slowWeightDeltaTrit(xPrime, mPrime))
      xNext.push(xPrime)
      mNext.push(mPrime)
      wNext.push(wPrime)
    }

    return { x: xNext, m: mNext, w: wNext }
  }

  stepInverse(state: TripartiteState): TripartiteState {
    const d = state.x.length
    if (state.m.length !== d || state.w.length !== d) {
      throw new Error('Tripartite registers x, m, w must share dimension')
    }
    const xPrev: Trit[] = []
    const mPrev: Trit[] = []
    const wPrev: Trit[] = []

    for (let i = 0; i < d; i += 1) {
      const xPrime = state.x[i] ?? 0
      const mPrime = state.m[i] ?? 0
      const wPrime = state.w[i] ?? 0
      const wi = mod3Sub(wPrime, slowWeightDeltaTrit(xPrime, mPrime))
      const mi = mod3Sub(mPrime, mod3Mul(wi, xPrime))
      const xi = mod3Sub(xPrime, mod3Mul(wi, mod3Add(mi, 1)))
      xPrev.push(xi)
      mPrev.push(mi)
      wPrev.push(wi)
    }

    return { x: xPrev, m: mPrev, w: wPrev }
  }

  rollout(initial: TripartiteState, steps: number): TripartiteState {
    let cur = initial
    for (let t = 0; t < steps; t += 1) {
      cur = this.step(cur)
    }
    return cur
  }

  rewind(finalState: TripartiteState, steps: number): TripartiteState {
    let cur = finalState
    for (let t = 0; t < steps; t += 1) {
      cur = this.stepInverse(cur)
    }
    return cur
  }
}

export function statesEqual(a: TripartiteState, b: TripartiteState): boolean {
  if (a.x.length !== b.x.length || a.m.length !== b.m.length || a.w.length !== b.w.length) {
    return false
  }
  for (let i = 0; i < a.x.length; i += 1) {
    if (a.x[i] !== b.x[i] || a.m[i] !== b.m[i] || a.w[i] !== b.w[i]) {
      return false
    }
  }
  return true
}

/**
 * Coarse observation projection O(x, m, w) = x, hiding internal memory m and slow weights w.
 * Proves globally deterministic bijection produces local partial-observation branching.
 */
export function observeCoarseWorkingState(state: TripartiteState): string {
  return state.x.join(',')
}
