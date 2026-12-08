/**
 * Pure-discrete associative memory and reversible ternary computation primitives:
 * - Exact BigInt inner product, squared norm, and Hamming distance
 * - Exact-integer margin-weighted discrete associative recall (ExactRatio simplex weights, zero transcendental math)
 * - Exact-integer discrete associative Lyapunov energy & provably monotonic finite-step descent
 * - Exact order-3 reversible ternary associative embedding U_R(x, y) = (x, (y + R(x)) mod 3)
 * - Fixed-law tripartite learning s = (x, m, w) under one immutable global bijection F
 * - Coarse observation projection exposing local branching from globally deterministic dynamics
 *
 * Strictly discrete and deterministic: zero floating-point math, zero transcendental functions,
 * zero PRNGs, zero wall-clock gating.
 */

import {
  ONE_RATIO,
  ZERO_RATIO,
  bigintPow,
  makeRatio,
  ratioAdd,
  ratioMul,
  type ExactRatio,
} from './minimal-kernel'

export type Trit = 0 | 1 | 2

export interface DiscreteAssociativeRecallResult {
  readonly bestIndex: number
  readonly bestIndices: readonly number[]
  readonly scores: readonly bigint[]
  readonly maxScore: bigint
  readonly margin: bigint
  readonly weights: readonly ExactRatio[]
  readonly weightSum: ExactRatio
  /** Exact Simpson/Herfindahl concentration sum_mu w_mu^2 in (0, 1]; strictly increases with sharpening. */
  readonly concentration: ExactRatio
  readonly exactOutput: readonly bigint[]
  readonly weightedOutput: readonly ExactRatio[]
}

export interface DiscreteAssociativeTrajectory {
  readonly states: readonly (readonly bigint[])[]
  readonly energies: readonly bigint[]
  readonly hammingEnergies: readonly bigint[]
  readonly nearestPatternIndex: number
  readonly converged: boolean
  readonly monotonicNonIncreasing: boolean
}

export interface TripartiteState {
  readonly x: readonly Trit[]
  readonly m: readonly Trit[]
  readonly w: readonly Trit[]
}

export function dotProduct(a: readonly bigint[], b: readonly bigint[]): bigint {
  if (a.length !== b.length) {
    throw new Error(`Dimension mismatch in dotProduct: ${a.length} vs ${b.length}`)
  }
  let acc = 0n
  for (let i = 0; i < a.length; i += 1) {
    acc += (a[i] ?? 0n) * (b[i] ?? 0n)
  }
  return acc
}

export function squaredNorm(v: readonly bigint[]): bigint {
  return dotProduct(v, v)
}

export function squaredDistance(a: readonly bigint[], b: readonly bigint[]): bigint {
  if (a.length !== b.length) {
    throw new Error(`Dimension mismatch in squaredDistance: ${a.length} vs ${b.length}`)
  }
  let acc = 0n
  for (let i = 0; i < a.length; i += 1) {
    const diff = (a[i] ?? 0n) - (b[i] ?? 0n)
    acc += diff * diff
  }
  return acc
}

export function hammingDistance(a: readonly bigint[], b: readonly bigint[]): bigint {
  if (a.length !== b.length) {
    throw new Error(`Dimension mismatch in hammingDistance: ${a.length} vs ${b.length}`)
  }
  let count = 0n
  for (let i = 0; i < a.length; i += 1) {
    if ((a[i] ?? 0n) !== (b[i] ?? 0n)) {
      count += 1n
    }
  }
  return count
}

/**
 * Pure exact-integer associative recall over BigInt keys and values.
 * Computes exact inner-product scores <k_mu, q>, exact margin (top1 - top2),
 * and exact reduced-rational simplex weights w_mu = (s_mu - min_s + 1)^scale / Z
 * summing identically to 1/1 with zero transcendental functions or floats.
 */
export function discreteAssociativeRecall(
  query: readonly bigint[],
  keys: readonly (readonly bigint[])[],
  values: readonly (readonly bigint[])[],
  scale: bigint = 1n,
): DiscreteAssociativeRecallResult {
  if (keys.length === 0 || keys.length !== values.length) {
    throw new Error('keys and values must be non-empty with equal count')
  }
  if (scale < 1n) {
    throw new Error(`scale must be >= 1n, received ${scale.toString()}`)
  }
  const firstVal = values[0]
  if (firstVal === undefined) {
    throw new Error('values must be non-empty')
  }
  const outDim = firstVal.length

  const scores: bigint[] = []
  let maxScore = 0n
  let minScore = 0n
  for (let mu = 0; mu < keys.length; mu += 1) {
    const key = keys[mu]
    if (key === undefined) {
      throw new Error(`Missing key at index ${mu}`)
    }
    const s = dotProduct(key, query)
    scores.push(s)
    if (mu === 0 || s > maxScore) {
      maxScore = s
    }
    if (mu === 0 || s < minScore) {
      minScore = s
    }
  }

  const bestIndices: number[] = []
  let secondBest: bigint | null = null
  for (let mu = 0; mu < scores.length; mu += 1) {
    const s = scores[mu] ?? 0n
    if (s === maxScore) {
      bestIndices.push(mu)
    } else if (secondBest === null || s > secondBest) {
      secondBest = s
    }
  }
  const bestIndex = bestIndices[0] ?? 0
  const margin =
    bestIndices.length > 1
      ? 0n
      : secondBest !== null
        ? maxScore - secondBest
        : maxScore

  const unnormalized: bigint[] = []
  let denom = 0n
  for (const s of scores) {
    const shifted = s - minScore + 1n
    const wNum = bigintPow(shifted, scale)
    unnormalized.push(wNum)
    denom += wNum
  }

  const weights: ExactRatio[] = []
  let weightSum: ExactRatio = ZERO_RATIO
  let concentration: ExactRatio = ZERO_RATIO
  const weightedOutput: ExactRatio[] = Array.from({ length: outDim }, () => ZERO_RATIO)

  for (let mu = 0; mu < unnormalized.length; mu += 1) {
    const wNum = unnormalized[mu] ?? 0n
    const w = makeRatio(wNum, denom)
    weights.push(w)
    weightSum = ratioAdd(weightSum, w)
    concentration = ratioAdd(concentration, ratioMul(w, w))

    const valVec = values[mu]
    if (valVec === undefined || valVec.length !== outDim) {
      throw new Error(`Value vector dimension mismatch at index ${mu}`)
    }
    for (let j = 0; j < outDim; j += 1) {
      const term = ratioMul(w, makeRatio(valVec[j] ?? 0n, 1n))
      weightedOutput[j] = ratioAdd(weightedOutput[j] ?? ZERO_RATIO, term)
    }
  }

  const exactOutput = [...(values[bestIndex] ?? [])]
  return {
    bestIndex,
    bestIndices,
    scores,
    maxScore,
    margin,
    weights,
    weightSum,
    concentration,
    exactOutput,
    weightedOutput,
  }
}

function selectNearestPatternIndex(
  query: readonly bigint[],
  patterns: readonly (readonly bigint[])[],
): number {
  if (patterns.length === 0) {
    throw new Error('patterns must be non-empty')
  }
  let bestIdx = 0
  let bestDist = squaredDistance(query, patterns[0]!)
  let bestDot = dotProduct(query, patterns[0]!)
  for (let i = 1; i < patterns.length; i += 1) {
    const pat = patterns[i]!
    const d = squaredDistance(query, pat)
    const ip = dotProduct(query, pat)
    if (d < bestDist || (d === bestDist && ip > bestDot)) {
      bestDist = d
      bestDot = ip
      bestIdx = i
    }
  }
  return bestIdx
}

/**
 * Exact discrete integer Lyapunov energy:
 * E(q, P) = min_i ||q - p_i||^2 >= 0n.
 * Bounded below by 0n, equals 0n iff q is a stored attractor, and reduces identically
 * to an affine shift of -max_i <p_i, q> on constant-norm bipolar/ternary attractors.
 */
export function discreteAssociativeEnergy(
  query: readonly bigint[],
  patterns: readonly (readonly bigint[])[],
): bigint {
  const idx = selectNearestPatternIndex(query, patterns)
  return squaredDistance(query, patterns[idx]!)
}

/**
 * Exact integer negative inner-product energy -max_i <p_i, q> for bounded ternary/bipolar states.
 */
export function discreteNegativeInnerProductEnergy(
  query: readonly bigint[],
  patterns: readonly (readonly bigint[])[],
): bigint {
  if (patterns.length === 0) {
    throw new Error('patterns must be non-empty')
  }
  let maxDot = dotProduct(patterns[0]!, query)
  for (let i = 1; i < patterns.length; i += 1) {
    const ip = dotProduct(patterns[i]!, query)
    if (ip > maxDot) {
      maxDot = ip
    }
  }
  return -maxDot
}

/**
 * Exact integer Hamming mismatch energy to the nearest stored pattern: min_i d_H(q, p_i).
 */
export function discreteHammingEnergy(
  query: readonly bigint[],
  patterns: readonly (readonly bigint[])[],
): bigint {
  if (patterns.length === 0) {
    throw new Error('patterns must be non-empty')
  }
  let best = hammingDistance(query, patterns[0]!)
  for (let i = 1; i < patterns.length; i += 1) {
    const h = hammingDistance(query, patterns[i]!)
    if (h < best) {
      best = h
    }
  }
  return best
}

/**
 * Single exact integer descent step toward the nearest stored attractor p_{i*}:
 * moves each disagreeing coordinate by sign(p_{i*, j} - q_j) in {-1n, 0n, +1n}.
 * Provably satisfies E(q', P) < E(q, P) strictly whenever q is not already an attractor.
 */
export function discreteAssociativeStep(
  query: readonly bigint[],
  patterns: readonly (readonly bigint[])[],
): { readonly nextState: readonly bigint[]; readonly nearestPatternIndex: number } {
  const idx = selectNearestPatternIndex(query, patterns)
  const target = patterns[idx]!
  const nextState: bigint[] = []
  for (let j = 0; j < query.length; j += 1) {
    const qj = query[j] ?? 0n
    const tj = target[j] ?? 0n
    if (qj < tj) {
      nextState.push(qj + 1n)
    } else if (qj > tj) {
      nextState.push(qj - 1n)
    } else {
      nextState.push(qj)
    }
  }
  return { nextState, nearestPatternIndex: idx }
}

/**
 * Exact integer iterative associative descent with provably monotonic non-increasing
 * Lyapunov energy (energy_{t+1} <= energy_t) converging in finite integer steps.
 */
export function runDiscreteAssociativeDescent(
  initialQuery: readonly bigint[],
  patterns: readonly (readonly bigint[])[],
  maxSteps: bigint = 64n,
): DiscreteAssociativeTrajectory {
  if (patterns.length === 0) {
    throw new Error('patterns must be non-empty')
  }
  if (maxSteps < 0n) {
    throw new Error(`maxSteps must be non-negative, received ${maxSteps.toString()}`)
  }
  const states: (readonly bigint[])[] = [[...initialQuery]]
  const energies: bigint[] = [discreteAssociativeEnergy(initialQuery, patterns)]
  const hammingEnergies: bigint[] = [discreteHammingEnergy(initialQuery, patterns)]
  let cur: readonly bigint[] = initialQuery
  let monotonicNonIncreasing = true
  let nearestIdx = selectNearestPatternIndex(cur, patterns)

  for (let step = 0n; step < maxSteps; step += 1n) {
    const prevE = energies[energies.length - 1] ?? 0n
    if (prevE === 0n) {
      break
    }
    const { nextState, nearestPatternIndex } = discreteAssociativeStep(cur, patterns)
    nearestIdx = nearestPatternIndex
    const nextE = discreteAssociativeEnergy(nextState, patterns)
    const nextH = discreteHammingEnergy(nextState, patterns)
    if (nextE > prevE) {
      monotonicNonIncreasing = false
    }
    states.push(nextState)
    energies.push(nextE)
    hammingEnergies.push(nextH)
    cur = nextState
  }

  const finalE = energies[energies.length - 1] ?? 0n
  return {
    states,
    energies,
    hammingEnergies,
    nearestPatternIndex: nearestIdx,
    converged: finalE === 0n,
    monotonicNonIncreasing,
  }
}

export function toTrit(n: number | bigint): Trit {
  if (typeof n === 'bigint') {
    const r = ((n % 3n) + 3n) % 3n
    if (r === 0n) {
      return 0
    }
    if (r === 1n) {
      return 1
    }
    return 2
  }
  if (!Number.isInteger(n)) {
    throw new Error(`toTrit requires an integer, received ${n}`)
  }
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

  forward(x: readonly Trit[], y: readonly Trit[]): { readonly x: readonly Trit[]; readonly y: readonly Trit[] } {
    const r = this.retrievalMap(x)
    if (r.length !== y.length) {
      throw new Error(
        `Target register dimension ${y.length} does not match R(x) dimension ${r.length}`,
      )
    }
    const yNext = y.map((yi, idx) => mod3Add(yi, r[idx] ?? 0))
    return { x: [...x], y: yNext }
  }

  inverse(x: readonly Trit[], y: readonly Trit[]): { readonly x: readonly Trit[]; readonly y: readonly Trit[] } {
    const r = this.retrievalMap(x)
    if (r.length !== y.length) {
      throw new Error(
        `Target register dimension ${y.length} does not match R(x) dimension ${r.length}`,
      )
    }
    const yPrev = y.map((yi, idx) => mod3Sub(yi, r[idx] ?? 0))
    return { x: [...x], y: yPrev }
  }

  applyPower(
    x: readonly Trit[],
    y: readonly Trit[],
    power: number | bigint,
  ): { readonly x: readonly Trit[]; readonly y: readonly Trit[] } {
    const steps = typeof power === 'bigint' ? power : BigInt(power)
    if (steps < 0n) {
      throw new Error(`Power must be non-negative, received ${steps.toString()}`)
    }
    let cur: { readonly x: readonly Trit[]; readonly y: readonly Trit[] } = {
      x: [...x],
      y: [...y],
    }
    for (let k = 0n; k < steps; k += 1n) {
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

  rollout(initial: TripartiteState, steps: number | bigint): TripartiteState {
    const count = typeof steps === 'bigint' ? steps : BigInt(steps)
    let cur = initial
    for (let t = 0n; t < count; t += 1n) {
      cur = this.step(cur)
    }
    return cur
  }

  rewind(finalState: TripartiteState, steps: number | bigint): TripartiteState {
    const count = typeof steps === 'bigint' ? steps : BigInt(steps)
    let cur = finalState
    for (let t = 0n; t < count; t += 1n) {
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

export { ONE_RATIO }
