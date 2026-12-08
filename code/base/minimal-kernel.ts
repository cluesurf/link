/**
 * Canonical Minimal Discrete Kernel of Intelligence for @cluesurf/link.
 *
 * Single source of truth for the strictly discrete, 100% deterministic Base v2 calculus:
 * - Zero floating-point numbers or transcendental math anywhere.
 * - Zero random numbers and zero PRNGs anywhere.
 * - Zero wall-clock performance.now() gating anywhere.
 *
 * Primitive Structures:
 *   I.   Factored Weighted Action-Game Category (S, I, O, (M_i, ∘, id), τ, λ, c)
 *        with DiscreteCost in N u {inf}, exact Lawvere internal Hom costMonus,
 *        Lexicographic-Pareto Cost Quantale P_↑(Q_viable) over (N x_lex N_inf^m) u {T}
 *        with absorbing top T + Viability Kernel,
 *        Spohn/Tropical Cost-Ranked Beliefs RankedBelief<S> (recovering Pow(S) at {0, inf}),
 *        and Contingent Policy Tree Morphisms (AND-OR minimax active sensing).
 *   II.  Write- and Readout-Isolated Immutable Boundary (E, B) with unbypassable BigInt
 *        fuel-meter proxy, deep immutable Map/Set/TypedArray snapshot cloning, Graded Evidence, and
 *        1-bit Blum-Hardt Deterministic Ladder promotion preventing adaptive holdout overfitting.
 *   III. Compositional Agent State A = (q_G, T_hat, L, Phi) with coinductive partition-refinement
 *        minimal bisimulation, Kraft-checked + 2-competitive Ski-Rental MorphismLibrary
 *        with Certified vs Refutable Equate, and Cyclic + Tropical [N][K] Landmarks.
 */

import { inspect as nodeInspect, types as nodeTypes } from 'node:util'
import { Serializer as V8Serializer } from 'node:v8'

// Module-private cache of functions whose own `.prototype` (if any) was replaced with a fresh
// boundary-minted frozen object and whose function object itself is frozen.
const BOUNDARY_SANITIZED_FUNCTIONS = new WeakSet<Function>()

// ---------------------------------------------------------------------------
// 0. Deterministic O(log N) Binary Min-Heap & Exact Integer Math Primitives
// ---------------------------------------------------------------------------

export class BinaryMinHeap<T> {
  private readonly items: T[] = []

  constructor(private readonly compare: (a: T, b: T) => number) {}

  size(): number {
    return this.items.length
  }

  isEmpty(): boolean {
    return this.items.length === 0
  }

  peek(): T | undefined {
    return this.items[0]
  }

  values(): readonly T[] {
    return this.items
  }

  push(item: T): void {
    this.items.push(item)
    this.siftUp(this.items.length - 1)
  }

  pop(): T | undefined {
    const n = this.items.length
    if (n === 0) {
      return undefined
    }
    const top = this.items[0]
    const last = this.items.pop()
    if (n > 1 && last !== undefined) {
      this.items[0] = last
      this.siftDown(0)
    }
    return top
  }

  private siftUp(idx: number): void {
    let cur = idx
    while (cur > 0) {
      const parent = (cur - 1) >> 1
      const curItem = this.items[cur]
      const parentItem = this.items[parent]
      if (curItem === undefined || parentItem === undefined) {
        break
      }
      if (this.compare(curItem, parentItem) < 0) {
        this.items[cur] = parentItem
        this.items[parent] = curItem
        cur = parent
      } else {
        break
      }
    }
  }

  private siftDown(idx: number): void {
    let cur = idx
    const n = this.items.length
    while (true) {
      const left = (cur << 1) + 1
      const right = left + 1
      let smallest = cur

      const smallestItem = this.items[smallest]
      const leftItem = this.items[left]
      if (left < n && leftItem !== undefined && smallestItem !== undefined) {
        if (this.compare(leftItem, smallestItem) < 0) {
          smallest = left
        }
      }

      const curSmallest = this.items[smallest]
      const rightItem = this.items[right]
      if (right < n && rightItem !== undefined && curSmallest !== undefined) {
        if (this.compare(rightItem, curSmallest) < 0) {
          smallest = right
        }
      }

      if (smallest === cur) {
        break
      }
      const tmp = this.items[cur]
      const swap = this.items[smallest]
      if (tmp === undefined || swap === undefined) {
        break
      }
      this.items[cur] = swap
      this.items[smallest] = tmp
      cur = smallest
    }
  }
}

export function bigintPow(base: bigint, exp: bigint): bigint {
  if (exp < 0n) {
    throw new Error(`bigintPow exponent must be non-negative, received ${exp.toString()}`)
  }
  let result = 1n
  let b = base
  let e = exp
  while (e > 0n) {
    if ((e & 1n) === 1n) {
      result *= b
    }
    e >>= 1n
    if (e > 0n) {
      b *= b
    }
  }
  return result
}

export function bigintIntLog2Floor(x: bigint): bigint {
  if (x <= 0n) {
    throw new Error(`bigintIntLog2Floor requires positive input, received ${x.toString()}`)
  }
  let bits = 0n
  let v = x
  while (v > 1n) {
    v >>= 1n
    bits += 1n
  }
  return bits
}

export function bigintIntLog2Ceil(x: bigint): bigint {
  if (x <= 0n) {
    throw new Error(`bigintIntLog2Ceil requires positive input, received ${x.toString()}`)
  }
  if (x === 1n) {
    return 0n
  }
  return bigintIntLog2Floor(x - 1n) + 1n
}

export function bigintSqrtFloor(x: bigint): bigint {
  if (x < 0n) {
    throw new Error(`bigintSqrtFloor requires non-negative input, received ${x.toString()}`)
  }
  if (x < 2n) {
    return x
  }
  let low = 1n
  let high = 1n << ((bigintIntLog2Floor(x) >> 1n) + 1n)
  while (low <= high) {
    const mid = (low + high) >> 1n
    const sq = mid * mid
    if (sq === x) {
      return mid
    }
    if (sq < x) {
      low = mid + 1n
    } else {
      high = mid - 1n
    }
  }
  return high
}

export function bigintDivCeil(num: bigint, den: bigint): bigint {
  if (den <= 0n) {
    throw new Error(`bigintDivCeil denominator must be positive, received ${den.toString()}`)
  }
  if (num <= 0n) {
    return 0n
  }
  return (num + den - 1n) / den
}

/** Exact prefix-free Elias-gamma bit length for positive integer n >= 1: 2 * floor(log2(n)) + 1. */
export function eliasGammaBits(n: bigint): bigint {
  if (n < 1n) {
    throw new Error(`eliasGammaBits requires positive integer >= 1, received ${n.toString()}`)
  }
  return 2n * bigintIntLog2Floor(n) + 1n
}

/** Exact prefix-free Elias-gamma bit length for non-negative integer n >= 0 (encodes n + 1). */
export function eliasGammaNonNegBits(n: bigint): bigint {
  if (n < 0n) {
    throw new Error(`eliasGammaNonNegBits requires non-negative integer, received ${n.toString()}`)
  }
  return eliasGammaBits(n + 1n)
}

/** Exact prefix-free signed integer bit length: 1 sign bit + Elias-gamma(|v| + 1). */
export function eliasGammaSignedBits(v: bigint): bigint {
  const absV = v < 0n ? -v : v
  return 1n + eliasGammaBits(absV + 1n)
}

// ---------------------------------------------------------------------------
// 1. Extended Discrete Cost Quantale (N u {inf}) & Lawvere Internal Hom
// ---------------------------------------------------------------------------

export type DiscreteCost =
  | { readonly kind: 'finite'; readonly value: bigint }
  | { readonly kind: 'inf' }

export const INF_COST: DiscreteCost = Object.freeze({ kind: 'inf' })
export const ZERO_COST: DiscreteCost = Object.freeze({ kind: 'finite', value: 0n })

export function finiteCost(value: bigint): DiscreteCost {
  if (value < 0n) {
    throw new Error(`DiscreteCost must be non-negative, received ${value.toString()}`)
  }
  return Object.freeze({ kind: 'finite', value })
}

export function isFiniteCost(cost: DiscreteCost): cost is { readonly kind: 'finite'; readonly value: bigint } {
  return cost.kind === 'finite'
}

export function costEq(a: DiscreteCost, b: DiscreteCost): boolean {
  if (a.kind === 'inf' && b.kind === 'inf') {
    return true
  }
  if (a.kind === 'finite' && b.kind === 'finite') {
    return a.value === b.value
  }
  return false
}

export function costCmp(a: DiscreteCost, b: DiscreteCost): -1 | 0 | 1 {
  if (a.kind === 'inf') {
    return b.kind === 'inf' ? 0 : 1
  }
  if (b.kind === 'inf') {
    return -1
  }
  if (a.value < b.value) {
    return -1
  }
  if (a.value > b.value) {
    return 1
  }
  return 0
}

export function costLe(a: DiscreteCost, b: DiscreteCost): boolean {
  return costCmp(a, b) <= 0
}

export function costLt(a: DiscreteCost, b: DiscreteCost): boolean {
  return costCmp(a, b) < 0
}

export function costMin(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  return costLe(a, b) ? a : b
}

export function costMax(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  return costLe(a, b) ? b : a
}

export function costAdd(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  if (a.kind === 'inf' || b.kind === 'inf') {
    return INF_COST
  }
  return finiteCost(a.value + b.value)
}

export function costMulNat(cost: DiscreteCost, factor: bigint): DiscreteCost {
  if (factor < 0n) {
    throw new Error(`Scalar factor must be non-negative, received ${factor.toString()}`)
  }
  if (factor === 0n) {
    return ZERO_COST
  }
  if (cost.kind === 'inf') {
    return INF_COST
  }
  return finiteCost(cost.value * factor)
}

/**
 * Exact Lawvere quantale internal Hom (truncated subtraction a -. b):
 *   inf -. inf = 0
 *   inf -. finite = inf
 *   finite -. inf = 0
 *   finite a -. finite b = max(0, a - b)
 *
 * Satisfies the exact residuation adjunction for all a, b, c in N u {inf}:
 *   a <= b + c  <=>  (a -. b) <= c
 */
export function costMonus(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  if (b.kind === 'inf') {
    return ZERO_COST
  }
  if (a.kind === 'inf') {
    return INF_COST
  }
  return a.value > b.value ? finiteCost(a.value - b.value) : ZERO_COST
}

export function costFormat(cost: DiscreteCost): string {
  return cost.kind === 'inf' ? '∞' : cost.value.toString()
}

// ---------------------------------------------------------------------------
// 1b. Lexicographic-Pareto Cost Quantale (N x_lex N_inf^m) u {T} & Viability Kernel
// ---------------------------------------------------------------------------

export interface LexParetoCost {
  readonly viability: DiscreteCost
  readonly objectives: readonly DiscreteCost[]
}

export function makeLexParetoCost(
  viability: DiscreteCost,
  objectives: readonly DiscreteCost[],
): LexParetoCost {
  // Canonical absorbing top element T: any non-viable cost (viability === INF) collapses
  // identically to (inf, [inf, ..., inf]) so addition remains strictly monotone on Q_viable u {T}.
  if (!isFiniteCost(viability)) {
    return Object.freeze({
      viability: INF_COST,
      objectives: Object.freeze(Array.from({ length: objectives.length }, () => INF_COST)),
    })
  }
  return Object.freeze({
    viability,
    objectives: Object.freeze([...objectives]),
  })
}

export function lexParetoZero(objectiveCount: number): LexParetoCost {
  return makeLexParetoCost(
    ZERO_COST,
    Array.from({ length: objectiveCount }, () => ZERO_COST),
  )
}

export function lexParetoInf(objectiveCount: number): LexParetoCost {
  return makeLexParetoCost(
    INF_COST,
    Array.from({ length: objectiveCount }, () => INF_COST),
  )
}

export function isViableCost(cost: LexParetoCost): boolean {
  return isFiniteCost(cost.viability)
}

export function lexParetoAdd(a: LexParetoCost, b: LexParetoCost): LexParetoCost {
  if (a.objectives.length !== b.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${a.objectives.length} vs ${b.objectives.length}`,
    )
  }
  // Canonical absorbing top T: T + x = x + T = T preserving monotonicity a <= b => a + c <= b + c.
  if (!isFiniteCost(a.viability) || !isFiniteCost(b.viability)) {
    return lexParetoInf(a.objectives.length)
  }
  const objs: DiscreteCost[] = []
  for (let i = 0; i < a.objectives.length; i += 1) {
    objs.push(costAdd(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST))
  }
  return makeLexParetoCost(costAdd(a.viability, b.viability), objs)
}

/**
 * Exact strict dominance in Q = (N x_lex N_inf^m) u {T}:
 * Every non-viable cost collapses canonically to absorbing top T.
 * Hard viability strictly dominates T and all task objectives; when finite viability
 * costs match, standard componentwise Pareto dominance applies on objectives.
 */
export function lexParetoDominates(a: LexParetoCost, b: LexParetoCost): boolean {
  if (a.objectives.length !== b.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${a.objectives.length} vs ${b.objectives.length}`,
    )
  }
  const aViable = isFiniteCost(a.viability)
  const bViable = isFiniteCost(b.viability)
  if (!aViable) {
    return false
  }
  if (!bViable) {
    return true
  }
  const vCmp = costCmp(a.viability, b.viability)
  if (vCmp < 0) {
    return true
  }
  if (vCmp > 0) {
    return false
  }
  let strictlyBetter = false
  for (let i = 0; i < a.objectives.length; i += 1) {
    const cmp = costCmp(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST)
    if (cmp > 0) {
      return false
    }
    if (cmp < 0) {
      strictlyBetter = true
    }
  }
  return strictlyBetter
}

export function lexParetoWeaklyDominates(a: LexParetoCost, b: LexParetoCost): boolean {
  if (a.objectives.length !== b.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${a.objectives.length} vs ${b.objectives.length}`,
    )
  }
  const aViable = isFiniteCost(a.viability)
  const bViable = isFiniteCost(b.viability)
  if (!bViable) {
    return true
  }
  if (!aViable) {
    return false
  }
  const vCmp = costCmp(a.viability, b.viability)
  if (vCmp < 0) {
    return true
  }
  if (vCmp > 0) {
    return false
  }
  for (let i = 0; i < a.objectives.length; i += 1) {
    if (costCmp(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST) > 0) {
      return false
    }
  }
  return true
}

export function lexParetoEq(a: LexParetoCost, b: LexParetoCost): boolean {
  return lexParetoWeaklyDominates(a, b) && lexParetoWeaklyDominates(b, a)
}

export function lexParetoIncomparable(a: LexParetoCost, b: LexParetoCost): boolean {
  return !lexParetoWeaklyDominates(a, b) && !lexParetoWeaklyDominates(b, a)
}

export function lexParetoCmp(a: LexParetoCost, b: LexParetoCost): -1 | 0 | 1 {
  const aViable = isFiniteCost(a.viability)
  const bViable = isFiniteCost(b.viability)
  if (!aViable && !bViable) {
    return 0
  }
  if (!aViable) {
    return 1
  }
  if (!bViable) {
    return -1
  }
  const vCmp = costCmp(a.viability, b.viability)
  if (vCmp !== 0) {
    return vCmp
  }
  const len = a.objectives.length < b.objectives.length ? a.objectives.length : b.objectives.length
  for (let i = 0; i < len; i += 1) {
    const cmp = costCmp(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST)
    if (cmp !== 0) {
      return cmp
    }
  }
  if (a.objectives.length < b.objectives.length) {
    return -1
  }
  if (a.objectives.length > b.objectives.length) {
    return 1
  }
  return 0
}

/**
 * Exact minimal antichain reduction representing upper-set join in P_↑(Q_viable).
 * Canonicalizes all non-viable entries to absorbing top T, removes strictly dominated
 * and duplicate entries, and returns deterministically ordered minimal elements.
 */
export function paretoAntichainMin(costs: readonly LexParetoCost[]): readonly LexParetoCost[] {
  if (costs.length === 0) {
    return Object.freeze([])
  }
  const canonical = costs.map(c => makeLexParetoCost(c.viability, c.objectives))
  const minimal: LexParetoCost[] = []
  for (let i = 0; i < canonical.length; i += 1) {
    const ci = canonical[i]!
    let dominated = false
    for (let j = 0; j < canonical.length; j += 1) {
      if (i === j) {
        continue
      }
      const cj = canonical[j]!
      if (lexParetoDominates(cj, ci)) {
        dominated = true
        break
      }
    }
    if (!dominated && !minimal.some(m => lexParetoEq(m, ci))) {
      minimal.push(ci)
    }
  }
  minimal.sort((a, b) => lexParetoCmp(a, b))
  return Object.freeze(minimal)
}

/**
 * Exact upper-set union (cost-minimization meet) in P_↑(Q_viable):
 *   A ∪_↑ B = min_Pareto(A ∪ B).
 */
export function paretoAntichainUnion(
  a: readonly LexParetoCost[],
  b: readonly LexParetoCost[],
): readonly LexParetoCost[] {
  return paretoAntichainMin([...a, ...b])
}

/**
 * Exact Minkowski sum (quantale monoidal product ⊕) on Pareto antichains in P_↑(Q_viable):
 *   A ⊕ B = min_Pareto({ x + y | x in A, y in B }).
 * Preserves non-utopia incomparable tradeoffs and distributes over paretoAntichainUnion:
 *   A ⊕ (B ∪_↑ C) = (A ⊕ B) ∪_↑ (A ⊕ C).
 */
export function paretoAntichainMinkowskiAdd(
  a: readonly LexParetoCost[],
  b: readonly LexParetoCost[],
): readonly LexParetoCost[] {
  if (a.length === 0 || b.length === 0) {
    return Object.freeze([])
  }
  const sums: LexParetoCost[] = []
  for (const x of a) {
    for (const y of b) {
      sums.push(lexParetoAdd(x, y))
    }
  }
  return paretoAntichainMin(sums)
}

export interface ViabilityKernelResult {
  readonly viableKeys: ReadonlySet<string>
  readonly iterations: bigint
  readonly isViable: (key: string) => boolean
}

/**
 * Exact greatest controlled-invariant viability kernel Win(G_viable) subseteq S:
 *   W_0 = { s in S | isSafeState(s) }
 *   W_{k+1} = { s in W_k | exists a in A, T(s, a) in W_k }
 * Used by Kernel Control Law 1 (Viability-Kernel Admissibility Gate: s' in Win(G_viable)).
 */
export function computeViabilityKernel<S, A>(
  states: readonly S[],
  keyOf: (state: S) => string,
  actions: readonly A[],
  transition: (state: S, action: A) => S | null,
  isSafeState: (state: S) => boolean,
): ViabilityKernelResult {
  const byKey = new Map<string, S>()
  for (const s of states) {
    const k = keyOf(s)
    if (!byKey.has(k)) {
      byKey.set(k, s)
    }
  }
  const sortedKeys = [...byKey.keys()].sort()
  let viable = new Set<string>()
  for (const k of sortedKeys) {
    const s = byKey.get(k)
    if (s !== undefined && isSafeState(s)) {
      viable.add(k)
    }
  }

  let iterations = 0n
  let changed = true
  while (changed) {
    changed = false
    iterations += 1n
    const nextViable = new Set<string>()
    for (const k of sortedKeys) {
      if (!viable.has(k)) {
        continue
      }
      const s = byKey.get(k)
      if (s === undefined) {
        continue
      }
      let hasSafeContinuation = false
      for (const act of actions) {
        const nxt = transition(s, act)
        if (nxt !== null && viable.has(keyOf(nxt))) {
          hasSafeContinuation = true
          break
        }
      }
      if (hasSafeContinuation) {
        nextViable.add(k)
      } else {
        changed = true
      }
    }
    viable = nextViable
  }

  const frozenKeys: ReadonlySet<string> = new Set(viable)
  return Object.freeze({
    viableKeys: frozenKeys,
    iterations,
    isViable: (key: string) => frozenKeys.has(key),
  })
}

// ---------------------------------------------------------------------------
// 2. Exact Reduced Rational Arithmetic (ExactRatio for I_B(A, F))
// ---------------------------------------------------------------------------

export interface ExactRatio {
  readonly num: bigint
  readonly den: bigint
}

export function bigintAbs(x: bigint): bigint {
  return x < 0n ? -x : x
}

export function bigintGcd(a: bigint, b: bigint): bigint {
  let x = bigintAbs(a)
  let y = bigintAbs(b)
  while (y !== 0n) {
    const r = x % y
    x = y
    y = r
  }
  return x
}

export function makeRatio(num: bigint, den: bigint): ExactRatio {
  if (typeof num !== 'bigint' || typeof den !== 'bigint') {
    throw new TypeError('ExactRatio numerator and denominator must be bigint values')
  }
  if (den === 0n) {
    throw new Error('ExactRatio denominator must be non-zero')
  }
  if (num === 0n) {
    return Object.freeze({ num: 0n, den: 1n })
  }
  const sign = den < 0n ? -1n : 1n
  const normNum = num * sign
  const normDen = den * sign
  const g = bigintGcd(normNum, normDen)
  return Object.freeze({ num: normNum / g, den: normDen / g })
}

export const ZERO_RATIO: ExactRatio = makeRatio(0n, 1n)
export const ONE_RATIO: ExactRatio = makeRatio(1n, 1n)

export function ratioEq(a: ExactRatio, b: ExactRatio): boolean {
  return a.num * b.den === b.num * a.den
}

export function ratioCmp(a: ExactRatio, b: ExactRatio): -1 | 0 | 1 {
  const lhs = a.num * b.den
  const rhs = b.num * a.den
  if (lhs < rhs) {
    return -1
  }
  if (lhs > rhs) {
    return 1
  }
  return 0
}

export function ratioLt(a: ExactRatio, b: ExactRatio): boolean {
  return ratioCmp(a, b) < 0
}

export function ratioLe(a: ExactRatio, b: ExactRatio): boolean {
  return ratioCmp(a, b) <= 0
}

export function ratioGt(a: ExactRatio, b: ExactRatio): boolean {
  return ratioCmp(a, b) > 0
}

export function ratioGe(a: ExactRatio, b: ExactRatio): boolean {
  return ratioCmp(a, b) >= 0
}

export function ratioAdd(a: ExactRatio, b: ExactRatio): ExactRatio {
  return makeRatio(a.num * b.den + b.num * a.den, a.den * b.den)
}

export function ratioSub(a: ExactRatio, b: ExactRatio): ExactRatio {
  return makeRatio(a.num * b.den - b.num * a.den, a.den * b.den)
}

export function ratioMul(a: ExactRatio, b: ExactRatio): ExactRatio {
  return makeRatio(a.num * b.num, a.den * b.den)
}

export function ratioDiv(a: ExactRatio, b: ExactRatio): ExactRatio {
  if (b.num === 0n) {
    throw new Error('ExactRatio division by zero')
  }
  return makeRatio(a.num * b.den, a.den * b.num)
}

export function ratioNeg(a: ExactRatio): ExactRatio {
  return makeRatio(-a.num, a.den)
}

export function ratioMin(a: ExactRatio, b: ExactRatio): ExactRatio {
  return ratioLe(a, b) ? a : b
}

export function ratioMax(a: ExactRatio, b: ExactRatio): ExactRatio {
  return ratioGe(a, b) ? a : b
}

export function ratioFormat(r: ExactRatio): string {
  return `${r.num.toString()}/${r.den.toString()}`
}

// ---------------------------------------------------------------------------
// 3. Discrete Problem Category (S, Mor, o, id, c) & Exact Quasimetrics
// ---------------------------------------------------------------------------

export interface DiscreteMorphism<S, A> {
  readonly id: string
  readonly name: string
  readonly steps: readonly A[]
  readonly cost: DiscreteCost
  readonly descriptionLength: bigint
  readonly apply: (state: S) => S | null
}

export function identityMorphism<S, A>(): DiscreteMorphism<S, A> {
  return Object.freeze({
    id: 'id',
    name: 'id',
    steps: Object.freeze([]),
    cost: ZERO_COST,
    descriptionLength: 1n,
    apply: (state: S) => state,
  })
}

export function composeMorphisms<S, A>(
  first: DiscreteMorphism<S, A>,
  second: DiscreteMorphism<S, A>,
  id = `${second.id}∘${first.id}`,
  name = `${second.name}∘${first.name}`,
): DiscreteMorphism<S, A> {
  return Object.freeze({
    id,
    name,
    steps: Object.freeze([...first.steps, ...second.steps]),
    cost: costAdd(first.cost, second.cost),
    descriptionLength: first.descriptionLength + second.descriptionLength,
    apply: (state: S): S | null => {
      const mid = first.apply(state)
      if (mid === null) {
        return null
      }
      return second.apply(mid)
    },
  })
}

export interface DiscreteAsymmetryWitness {
  readonly fromKey: string
  readonly toKey: string
  readonly forward: DiscreteCost
  readonly backward: DiscreteCost
}

export interface DiscreteQuasimetricAxiomReport {
  readonly passed: boolean
  readonly stateCount: bigint
  readonly totalTriples: bigint
  readonly reflexivityViolations: bigint
  readonly triangleViolations: bigint
}

export interface DiscreteQuasimetric<S> {
  readonly keys: readonly string[]
  readonly distance: (from: S, to: S) => DiscreteCost
  readonly distanceByKey: (fromKey: string, toKey: string) => DiscreteCost
  readonly distanceToGoal: (from: S, isGoal: (s: S) => boolean) => DiscreteCost
  readonly asymmetryWitnesses: readonly DiscreteAsymmetryWitness[]
  readonly verifyAxioms: () => DiscreteQuasimetricAxiomReport
}

export function computeDiscreteQuasimetric<S, A>(
  states: readonly S[],
  keyOf: (state: S) => string,
  morphisms: readonly DiscreteMorphism<S, A>[],
): DiscreteQuasimetric<S> {
  const byKey = new Map<string, S>()
  for (const s of states) {
    const k = keyOf(s)
    if (!byKey.has(k)) {
      byKey.set(k, s)
    }
  }
  const keys = [...byKey.keys()].sort()
  const n = keys.length
  const indexOf = new Map<string, number>()
  for (let i = 0; i < n; i += 1) {
    const k = keys[i]
    if (k !== undefined) {
      indexOf.set(k, i)
    }
  }

  const dist: DiscreteCost[][] = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (__, j) => (i === j ? ZERO_COST : INF_COST)),
  )

  for (let i = 0; i < n; i += 1) {
    const k = keys[i]
    const s = k !== undefined ? byKey.get(k) : undefined
    const row = dist[i]
    if (s === undefined || row === undefined) {
      continue
    }
    for (const mor of morphisms) {
      const nxt = mor.apply(s)
      if (nxt === null) {
        continue
      }
      const j = indexOf.get(keyOf(nxt))
      if (j === undefined) {
        continue
      }
      const prev = row[j] ?? INF_COST
      if (costLt(mor.cost, prev)) {
        row[j] = mor.cost
      }
    }
  }

  // Exact Floyd-Warshall over the discrete cost quantale (N u {inf}, min, +)
  for (let k = 0; k < n; k += 1) {
    const rowK = dist[k]
    if (rowK === undefined) {
      continue
    }
    for (let i = 0; i < n; i += 1) {
      const rowI = dist[i]
      if (rowI === undefined) {
        continue
      }
      const dIK = rowI[k] ?? INF_COST
      if (!isFiniteCost(dIK)) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const dKJ = rowK[j] ?? INF_COST
        if (!isFiniteCost(dKJ)) {
          continue
        }
        const cand = costAdd(dIK, dKJ)
        const cur = rowI[j] ?? INF_COST
        if (costLt(cand, cur)) {
          rowI[j] = cand
        }
      }
    }
  }

  const distanceByKey = (fromKey: string, toKey: string): DiscreteCost => {
    const i = indexOf.get(fromKey)
    const j = indexOf.get(toKey)
    if (i === undefined || j === undefined) {
      return fromKey === toKey ? ZERO_COST : INF_COST
    }
    return dist[i]?.[j] ?? INF_COST
  }

  const distance = (from: S, to: S): DiscreteCost => distanceByKey(keyOf(from), keyOf(to))

  const distanceToGoal = (from: S, isGoal: (s: S) => boolean): DiscreteCost => {
    let best: DiscreteCost = INF_COST
    const fromKey = keyOf(from)
    for (const k of keys) {
      const target = byKey.get(k)
      if (target !== undefined && isGoal(target)) {
        const d = distanceByKey(fromKey, k)
        if (costLt(d, best)) {
          best = d
        }
      }
    }
    return best
  }

  const asymmetryWitnesses: DiscreteAsymmetryWitness[] = []
  for (let i = 0; i < n; i += 1) {
    const ki = keys[i]
    if (ki === undefined) {
      continue
    }
    for (let j = i + 1; j < n; j += 1) {
      const kj = keys[j]
      if (kj === undefined) {
        continue
      }
      const dIJ = dist[i]?.[j] ?? INF_COST
      const dJI = dist[j]?.[i] ?? INF_COST
      if (!costEq(dIJ, dJI)) {
        if (costLt(dIJ, dJI)) {
          asymmetryWitnesses.push({ fromKey: ki, toKey: kj, forward: dIJ, backward: dJI })
        } else {
          asymmetryWitnesses.push({ fromKey: kj, toKey: ki, forward: dJI, backward: dIJ })
        }
      }
    }
  }

  const verifyAxioms = (): DiscreteQuasimetricAxiomReport => {
    let reflexivityViolations = 0n
    let triangleViolations = 0n
    for (let i = 0; i < n; i += 1) {
      const dII = dist[i]?.[i] ?? INF_COST
      if (!costEq(dII, ZERO_COST)) {
        reflexivityViolations += 1n
      }
    }
    for (let i = 0; i < n; i += 1) {
      for (let j = 0; j < n; j += 1) {
        const dIJ = dist[i]?.[j] ?? INF_COST
        for (let k = 0; k < n; k += 1) {
          const dJK = dist[j]?.[k] ?? INF_COST
          const dIK = dist[i]?.[k] ?? INF_COST
          if (!costLe(dIK, costAdd(dIJ, dJK))) {
            triangleViolations += 1n
          }
        }
      }
    }
    const bigN = BigInt(n)
    return {
      passed: reflexivityViolations === 0n && triangleViolations === 0n,
      stateCount: bigN,
      totalTriples: bigN * bigN * bigN,
      reflexivityViolations,
      triangleViolations,
    }
  }

  return {
    keys,
    distance,
    distanceByKey,
    distanceToGoal,
    asymmetryWitnesses,
    verifyAxioms,
  }
}

// ---------------------------------------------------------------------------
// 3b. Modular / Cyclic Coordinate Quasimetric & Forward/Reverse [N][K] Tropical L_inf Landmarks
// ---------------------------------------------------------------------------

interface TrustedCyclicCoordData {
  readonly modulus: bigint
  readonly entries: readonly (readonly [string, bigint])[]
}

interface TrustedTropicalLandmarkData {
  readonly keys: readonly string[]
  readonly anchorKeys: readonly string[]
  readonly forwardTable: readonly (readonly DiscreteCost[])[]
  readonly reverseTable: readonly (readonly DiscreteCost[])[]
  readonly cyclicCoords: readonly CyclicCoordQuasimetric[]
}

export type TrustedQuasimetricCanonicalView =
  | {
      readonly kind: 'cyclic_coord_quasimetric'
      readonly modulus: bigint
      readonly entries: readonly (readonly [string, bigint])[]
    }
  | {
      readonly kind: 'tropical_landmark_quasimetric'
      readonly keys: readonly string[]
      readonly anchorKeys: readonly string[]
      readonly forwardTable: readonly (readonly DiscreteCost[])[]
      readonly reverseTable: readonly (readonly DiscreteCost[])[]
      readonly cyclicCoords: readonly CyclicCoordQuasimetric[]
    }

const TRUSTED_CYCLIC_COORD_DATA = new WeakMap<object, TrustedCyclicCoordData>()
const TRUSTED_TROPICAL_LANDMARK_DATA = new WeakMap<object, TrustedTropicalLandmarkData>()
const CYCLIC_MAP_ENTRIES = Map.prototype.entries as <K, V>(
  this: ReadonlyMap<K, V>,
) => IterableIterator<[K, V]>

export function inspectTrustedQuasimetricForCanonicalization(
  value: unknown,
): TrustedQuasimetricCanonicalView | null {
  if (value === null || value === undefined || typeof value !== 'object') {
    return null
  }
  const obj = value as object
  const cycData = TRUSTED_CYCLIC_COORD_DATA.get(obj)
  if (cycData !== undefined) {
    return Object.freeze({
      kind: 'cyclic_coord_quasimetric',
      modulus: cycData.modulus,
      entries: cycData.entries,
    })
  }
  const lmData = TRUSTED_TROPICAL_LANDMARK_DATA.get(obj)
  if (lmData !== undefined) {
    return Object.freeze({
      kind: 'tropical_landmark_quasimetric',
      keys: lmData.keys,
      anchorKeys: lmData.anchorKeys,
      forwardTable: lmData.forwardTable,
      reverseTable: lmData.reverseTable,
      cyclicCoords: lmData.cyclicCoords,
    })
  }
  return null
}

function isCanonicalDiscreteCost(value: unknown): value is DiscreteCost {
  if (value === ZERO_COST || value === INF_COST) {
    return true
  }
  if (
    value === null ||
    value === undefined ||
    typeof value !== 'object' ||
    Array.isArray(value) ||
    nodeTypes.isProxy(value) ||
    hasAccessorProperty(value) ||
    !isPlainObjectPrototype(value) ||
    hasNonEnumerableOrSymbolOwnKey(value)
  ) {
    return false
  }
  const rec = value as Record<string, unknown>
  const ownKeys = Reflect.ownKeys(rec)
  if (rec.kind === 'inf') {
    return ownKeys.length === 1 && ownKeys[0] === 'kind'
  }
  if (rec.kind === 'finite') {
    return (
      ownKeys.length === 2 &&
      ownKeys.includes('kind') &&
      ownKeys.includes('value') &&
      typeof rec.value === 'bigint' &&
      rec.value >= 0n
    )
  }
  return false
}

/**
 * Exact modular / cyclic coordinate quasimetric:
 *   d_mod(x, y) = (theta(y) - theta(x)) mod m
 * Solves the directed cycle C_n with k = 1 integer coordinate and exact distortion 1,
 * overcoming the k * floor(D) >= n lower bound for flat Yoneda tables on directed cycles.
 */
export class CyclicCoordQuasimetric {
  readonly #modulus: bigint
  readonly #coords: ReadonlyMap<string, bigint>

  constructor(modulus: bigint, coords: ReadonlyMap<string, bigint>) {
    if (Object.getPrototypeOf(this) !== CyclicCoordQuasimetric.prototype) {
      throw new TypeError('CyclicCoordQuasimetric cannot be subclassed')
    }
    if (typeof modulus !== 'bigint' || modulus < 1n) {
      throw new Error(
        `CyclicCoordQuasimetric modulus must be >= 1, received ${typeof modulus === 'bigint' ? modulus.toString() : typeof modulus}`,
      )
    }
    if (
      coords === null ||
      coords === undefined ||
      typeof coords !== 'object' ||
      !nodeTypes.isMap(coords) ||
      nodeTypes.isProxy(coords) ||
      Object.getPrototypeOf(coords) !== Map.prototype ||
      Reflect.ownKeys(coords).length > 0
    ) {
      throw new TypeError('CyclicCoordQuasimetric coords must be a plain Map<string, bigint>')
    }
    this.#modulus = modulus
    const norm = new Map<string, bigint>()
    const iter = CYCLIC_MAP_ENTRIES.call(coords)
    for (let step = iter.next(); !step.done; step = iter.next()) {
      const pair = step.value
      const k = pair[0]
      const v = pair[1]
      if (typeof k !== 'string' || typeof v !== 'bigint') {
        throw new TypeError('CyclicCoordQuasimetric coords entries must be [string, bigint]')
      }
      const modVal = ((v % modulus) + modulus) % modulus
      norm.set(k, modVal)
    }
    this.#coords = norm
    const sortedEntries: (readonly [string, bigint])[] = [...norm.entries()]
      .sort((a, b) => (a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0))
      .map(([k, v]) => Object.freeze([k, v] as const))
    TRUSTED_CYCLIC_COORD_DATA.set(
      this,
      Object.freeze({
        modulus,
        entries: Object.freeze(sortedEntries),
      }),
    )
    Object.freeze(this)
  }

  get modulus(): bigint {
    return this.#modulus
  }

  coordOf(key: string): bigint | undefined {
    return this.#coords.get(key)
  }

  hasKey(key: string): boolean {
    return this.#coords.has(key)
  }

  domainKeys(): readonly string[] {
    return Object.freeze([...this.#coords.keys()].sort())
  }

  coversAll(keys: readonly string[]): boolean {
    for (const k of keys) {
      if (!this.#coords.has(k)) {
        return false
      }
    }
    return true
  }

  validateAgainstGraph(
    keys: readonly string[],
    edges: readonly { readonly from: string; readonly to: string; readonly cost: DiscreteCost }[],
  ): {
    readonly valid: boolean
    readonly missingKeys: readonly string[]
    readonly violatedEdgeCount: bigint
  } {
    const missingKeys: string[] = []
    for (const k of keys) {
      if (!this.#coords.has(k)) {
        missingKeys.push(k)
      }
    }
    let violatedEdgeCount = 0n
    for (const e of edges) {
      if (!isFiniteCost(e.cost)) {
        continue
      }
      const dc = this.distanceByKey(e.from, e.to)
      if (!costLe(dc, e.cost)) {
        violatedEdgeCount += 1n
      }
    }
    return Object.freeze({
      valid: missingKeys.length === 0 && violatedEdgeCount === 0n,
      missingKeys: Object.freeze(missingKeys),
      violatedEdgeCount,
    })
  }

  coordinateCount(): bigint {
    return 1n
  }

  distanceByKey(fromKey: string, toKey: string): DiscreteCost {
    const a = this.#coords.get(fromKey)
    const b = this.#coords.get(toKey)
    if (a === undefined || b === undefined) {
      return fromKey === toKey ? ZERO_COST : INF_COST
    }
    const delta = (((b - a) % this.#modulus) + this.#modulus) % this.#modulus
    return finiteCost(delta)
  }

  verifyAxioms(): DiscreteQuasimetricAxiomReport {
    const keys = [...this.#coords.keys()].sort()
    const n = keys.length
    let refViol = 0n
    let triViol = 0n
    for (const k of keys) {
      if (!costEq(this.distanceByKey(k, k), ZERO_COST)) {
        refViol += 1n
      }
    }
    for (let i = 0; i < n; i += 1) {
      const ki = keys[i]!
      for (let j = 0; j < n; j += 1) {
        const kj = keys[j]!
        const dIJ = this.distanceByKey(ki, kj)
        for (let m = 0; m < n; m += 1) {
          const km = keys[m]!
          const dJM = this.distanceByKey(kj, km)
          const dIM = this.distanceByKey(ki, km)
          if (!costLe(dIM, costAdd(dIJ, dJM))) {
            triViol += 1n
          }
        }
      }
    }
    const bigN = BigInt(n)
    return {
      passed: refViol === 0n && triViol === 0n,
      stateCount: bigN,
      totalTriples: bigN * bigN * bigN,
      reflexivityViolations: refViol,
      triangleViolations: triViol,
    }
  }
}

/**
 * Forward + reverse node-major [N][K] Tropical L_inf landmark quasimetric:
 *   f_k(x) = d(anchor_k, x)
 *   g_k(x) = d(x, anchor_k)
 * Admissible lower bound for every (x, y):
 *   h(x, y) = max( max_k (f_k(y) -. f_k(x)), max_k (g_k(x) -. g_k(y)) ) <= d(x, y)
 * Optionally fused with exact cyclic coordinates for directed cycle sub-manifolds.
 */
export class TropicalLandmarkQuasimetric {
  readonly #keys: readonly string[]
  readonly #anchorKeys: readonly string[]
  /** Node-major [N][K] forward distances d(anchor_k, node_i) */
  readonly #forwardTable: readonly (readonly DiscreteCost[])[]
  /** Node-major [N][K] reverse distances d(node_i, anchor_k) */
  readonly #reverseTable: readonly (readonly DiscreteCost[])[]
  readonly #indexOf: ReadonlyMap<string, number>
  readonly #cyclicCoords: readonly CyclicCoordQuasimetric[]

  constructor(options: {
    readonly keys: readonly string[]
    readonly anchorKeys: readonly string[]
    readonly forwardTable: readonly (readonly DiscreteCost[])[]
    readonly reverseTable: readonly (readonly DiscreteCost[])[]
    readonly cyclicCoords?: readonly CyclicCoordQuasimetric[]
  }) {
    if (Object.getPrototypeOf(this) !== TropicalLandmarkQuasimetric.prototype) {
      throw new TypeError('TropicalLandmarkQuasimetric cannot be subclassed')
    }
    if (
      options === null ||
      options === undefined ||
      typeof options !== 'object' ||
      Array.isArray(options) ||
      nodeTypes.isProxy(options) ||
      hasAccessorProperty(options) ||
      !isPlainObjectPrototype(options)
    ) {
      throw new TypeError('TropicalLandmarkQuasimetric options must be a plain object')
    }
    if (!isCleanPlainArray(options.keys) || hasAccessorProperty(options.keys)) {
      throw new TypeError('TropicalLandmarkQuasimetric keys must be a plain string array')
    }
    const keysCopy: string[] = []
    for (let i = 0; i < options.keys.length; i += 1) {
      const k = options.keys[i]
      if (typeof k !== 'string') {
        throw new TypeError('TropicalLandmarkQuasimetric keys must contain only strings')
      }
      keysCopy.push(k)
    }
    if (!isCleanPlainArray(options.anchorKeys) || hasAccessorProperty(options.anchorKeys)) {
      throw new TypeError('TropicalLandmarkQuasimetric anchorKeys must be a plain string array')
    }
    const anchorKeysCopy: string[] = []
    for (let i = 0; i < options.anchorKeys.length; i += 1) {
      const ak = options.anchorKeys[i]
      if (typeof ak !== 'string') {
        throw new TypeError('TropicalLandmarkQuasimetric anchorKeys must contain only strings')
      }
      anchorKeysCopy.push(ak)
    }
    const cloneCostTable = (
      rawTable: unknown,
      label: string,
    ): readonly (readonly DiscreteCost[])[] => {
      if (!isCleanPlainArray(rawTable) || hasAccessorProperty(rawTable)) {
        throw new TypeError(
          `TropicalLandmarkQuasimetric ${label} must be a plain 2D array of DiscreteCost`,
        )
      }
      const rows: (readonly DiscreteCost[])[] = []
      for (let i = 0; i < rawTable.length; i += 1) {
        const rawRow = rawTable[i]
        if (!isCleanPlainArray(rawRow) || hasAccessorProperty(rawRow)) {
          throw new TypeError(
            `TropicalLandmarkQuasimetric ${label} rows must be plain DiscreteCost arrays`,
          )
        }
        const rowCopy: DiscreteCost[] = []
        for (let j = 0; j < rawRow.length; j += 1) {
          const cell = rawRow[j]
          if (!isCanonicalDiscreteCost(cell)) {
            throw new TypeError(
              `TropicalLandmarkQuasimetric ${label} entries must be canonical DiscreteCost`,
            )
          }
          rowCopy.push(cell.kind === 'inf' ? INF_COST : finiteCost(cell.value))
        }
        rows.push(Object.freeze(rowCopy))
      }
      return Object.freeze(rows)
    }

    const frozenKeys = Object.freeze(keysCopy)
    const frozenAnchorKeys = Object.freeze(anchorKeysCopy)
    const frozenForward = cloneCostTable(options.forwardTable, 'forwardTable')
    const frozenReverse = cloneCostTable(options.reverseTable, 'reverseTable')

    const idx = new Map<string, number>()
    for (let i = 0; i < frozenKeys.length; i += 1) {
      const k = frozenKeys[i]
      if (k !== undefined) {
        idx.set(k, i)
      }
    }

    const rawCycs = options.cyclicCoords
    const cycsCopy: CyclicCoordQuasimetric[] = []
    if (rawCycs !== undefined) {
      if (!isCleanPlainArray(rawCycs) || hasAccessorProperty(rawCycs)) {
        throw new TypeError('TropicalLandmarkQuasimetric cyclicCoords must be a plain array')
      }
      for (let i = 0; i < rawCycs.length; i += 1) {
        const cyc = rawCycs[i]
        if (
          cyc === null ||
          cyc === undefined ||
          typeof cyc !== 'object' ||
          !TRUSTED_CYCLIC_COORD_DATA.has(cyc) ||
          Object.getPrototypeOf(cyc) !== CyclicCoordQuasimetric.prototype ||
          Reflect.ownKeys(cyc).length > 0
        ) {
          throw new TypeError(
            'TropicalLandmarkQuasimetric cyclicCoords must contain only brand-verified CyclicCoordQuasimetric instances',
          )
        }
        const cycObj = cyc as CyclicCoordQuasimetric
        if (!cycObj.coversAll(frozenKeys)) {
          throw new Error(
            'TropicalLandmarkQuasimetric cyclic coordinate must cover 100% of graph states (fail-closed against dom(theta) bypass)',
          )
        }
        cycsCopy.push(cycObj)
      }
    }
    const frozenCycs = Object.freeze(cycsCopy)

    this.#keys = frozenKeys
    this.#anchorKeys = frozenAnchorKeys
    this.#forwardTable = frozenForward
    this.#reverseTable = frozenReverse
    this.#indexOf = idx
    this.#cyclicCoords = frozenCycs

    TRUSTED_TROPICAL_LANDMARK_DATA.set(
      this,
      Object.freeze({
        keys: frozenKeys,
        anchorKeys: frozenAnchorKeys,
        forwardTable: frozenForward,
        reverseTable: frozenReverse,
        cyclicCoords: frozenCycs,
      }),
    )
    Object.freeze(this)
  }

  get keys(): readonly string[] {
    return this.#keys
  }

  get anchorKeys(): readonly string[] {
    return this.#anchorKeys
  }

  get forwardTable(): readonly (readonly DiscreteCost[])[] {
    return this.#forwardTable
  }

  get reverseTable(): readonly (readonly DiscreteCost[])[] {
    return this.#reverseTable
  }

  static fromAdjacency(
    keys: readonly string[],
    edges: readonly { readonly from: string; readonly to: string; readonly cost: DiscreteCost }[],
    anchorKeys: readonly string[],
    cyclicCoords: readonly CyclicCoordQuasimetric[] = [],
  ): TropicalLandmarkQuasimetric {
    const sortedKeys = [...new Set(keys)].sort()
    for (const cyc of cyclicCoords) {
      if (
        cyc === null ||
        cyc === undefined ||
        typeof cyc !== 'object' ||
        !TRUSTED_CYCLIC_COORD_DATA.has(cyc) ||
        Object.getPrototypeOf(cyc) !== CyclicCoordQuasimetric.prototype ||
        Reflect.ownKeys(cyc).length > 0
      ) {
        throw new TypeError(
          'TropicalLandmarkQuasimetric.fromAdjacency cyclicCoords must contain only brand-verified CyclicCoordQuasimetric instances',
        )
      }
      const audit = cyc.validateAgainstGraph(sortedKeys, edges)
      if (!audit.valid) {
        throw new Error(
          `Inadmissible CyclicCoordQuasimetric rejected fail-closed (missingKeys=${audit.missingKeys.length}, violatedEdges=${audit.violatedEdgeCount.toString()})`,
        )
      }
    }
    const n = sortedKeys.length
    const idxOf = new Map<string, number>()
    for (let i = 0; i < n; i += 1) {
      idxOf.set(sortedKeys[i]!, i)
    }

    const fwdAdj: { readonly to: number; readonly cost: DiscreteCost }[][] = Array.from(
      { length: n },
      () => [],
    )
    const revAdj: { readonly to: number; readonly cost: DiscreteCost }[][] = Array.from(
      { length: n },
      () => [],
    )
    for (const e of edges) {
      const u = idxOf.get(e.from)
      const v = idxOf.get(e.to)
      if (u !== undefined && v !== undefined && isFiniteCost(e.cost)) {
        fwdAdj[u]!.push({ to: v, cost: e.cost })
        revAdj[v]!.push({ to: u, cost: e.cost })
      }
    }

    const runDijkstra = (
      src: number,
      adj: readonly (readonly { readonly to: number; readonly cost: DiscreteCost }[])[],
    ): DiscreteCost[] => {
      const dist: DiscreteCost[] = Array.from({ length: n }, () => INF_COST)
      dist[src] = ZERO_COST
      const heap = new BinaryMinHeap<{ readonly node: number; readonly d: DiscreteCost }>((a, b) => {
        const cmp = costCmp(a.d, b.d)
        return cmp !== 0 ? cmp : a.node - b.node
      })
      heap.push({ node: src, d: ZERO_COST })
      while (!heap.isEmpty()) {
        const cur = heap.pop()
        if (cur === undefined) {
          break
        }
        const best = dist[cur.node] ?? INF_COST
        if (costLt(best, cur.d)) {
          continue
        }
        for (const edge of adj[cur.node] ?? []) {
          const cand = costAdd(cur.d, edge.cost)
          if (costLt(cand, dist[edge.to] ?? INF_COST)) {
            dist[edge.to] = cand
            heap.push({ node: edge.to, d: cand })
          }
        }
      }
      return dist
    }

    const validAnchors = anchorKeys.filter(ak => idxOf.has(ak))
    const k = validAnchors.length
    const forwardTable: DiscreteCost[][] = Array.from({ length: n }, () =>
      Array.from({ length: k }, () => INF_COST),
    )
    const reverseTable: DiscreteCost[][] = Array.from({ length: n }, () =>
      Array.from({ length: k }, () => INF_COST),
    )

    for (let aIdx = 0; aIdx < k; aIdx += 1) {
      const aNode = idxOf.get(validAnchors[aIdx]!)!
      const fromAnchor = runDijkstra(aNode, fwdAdj)
      const toAnchor = runDijkstra(aNode, revAdj)
      for (let nodeIdx = 0; nodeIdx < n; nodeIdx += 1) {
        forwardTable[nodeIdx]![aIdx] = fromAnchor[nodeIdx] ?? INF_COST
        reverseTable[nodeIdx]![aIdx] = toAnchor[nodeIdx] ?? INF_COST
      }
    }

    return new TropicalLandmarkQuasimetric({
      keys: sortedKeys,
      anchorKeys: validAnchors,
      forwardTable,
      reverseTable,
      cyclicCoords,
    })
  }

  lowerBound(fromKey: string, toKey: string): DiscreteCost {
    if (fromKey === toKey) {
      return ZERO_COST
    }
    const u = this.#indexOf.get(fromKey)
    const v = this.#indexOf.get(toKey)
    let best: DiscreteCost = ZERO_COST

    if (u !== undefined && v !== undefined) {
      const fwdU = this.#forwardTable[u] ?? []
      const fwdV = this.#forwardTable[v] ?? []
      const revU = this.#reverseTable[u] ?? []
      const revV = this.#reverseTable[v] ?? []
      const k = this.#anchorKeys.length
      for (let a = 0; a < k; a += 1) {
        const d1 = costMonus(fwdV[a] ?? INF_COST, fwdU[a] ?? INF_COST)
        if (costLt(best, d1)) {
          best = d1
        }
        const d2 = costMonus(revU[a] ?? INF_COST, revV[a] ?? INF_COST)
        if (costLt(best, d2)) {
          best = d2
        }
      }
      for (const cyc of this.#cyclicCoords) {
        const dc = cyc.distanceByKey(fromKey, toKey)
        if (costLt(best, dc)) {
          best = dc
        }
      }
    }

    return best
  }
}

// ---------------------------------------------------------------------------
// 4. Exact Discrete Powerset Lift Pow(S), Spohn RankedBelief<S>, & ContingentPolicyTree
// ---------------------------------------------------------------------------

export interface GuaranteedPlanResult<S, A> {
  readonly found: boolean
  readonly actions: readonly A[]
  readonly beliefTrajectory: readonly FiniteBeliefSet<S>[]
  readonly totalCost: DiscreteCost
  readonly expansions: bigint
}

/**
 * Exact discrete belief set b subseteq S under deterministic partial observation.
 * Special case of RankedBelief<S> when all discrepancy costs lie in {0, inf}.
 */
export class FiniteBeliefSet<S> {
  private readonly members: ReadonlyMap<string, S>
  private readonly sortedKeys: readonly string[]
  private readonly keyString: string

  private constructor(
    private readonly keyOf: (state: S) => string,
    members: ReadonlyMap<string, S>,
  ) {
    this.members = members
    this.sortedKeys = Object.freeze([...members.keys()].sort())
    this.keyString = this.sortedKeys.join('\u001f')
  }

  static empty<S>(keyOf: (state: S) => string): FiniteBeliefSet<S> {
    return new FiniteBeliefSet<S>(keyOf, new Map<string, S>())
  }

  static fromStates<S>(states: readonly S[], keyOf: (state: S) => string): FiniteBeliefSet<S> {
    const map = new Map<string, S>()
    for (const s of states) {
      const k = keyOf(s)
      if (!map.has(k)) {
        map.set(k, s)
      }
    }
    return new FiniteBeliefSet<S>(keyOf, map)
  }

  size(): bigint {
    return BigInt(this.sortedKeys.length)
  }

  isEmpty(): boolean {
    return this.sortedKeys.length === 0
  }

  isSingleton(): boolean {
    return this.sortedKeys.length === 1
  }

  contains(state: S): boolean {
    return this.members.has(this.keyOf(state))
  }

  keys(): readonly string[] {
    return this.sortedKeys
  }

  states(): readonly S[] {
    const out: S[] = []
    for (const k of this.sortedKeys) {
      const s = this.members.get(k)
      if (s !== undefined) {
        out.push(s)
      }
    }
    return out
  }

  canonicalKey(): string {
    return this.keyString
  }

  equals(other: FiniteBeliefSet<S>): boolean {
    return this.keyString === other.keyString
  }

  toRankedBelief(): RankedBelief<S> {
    return RankedBelief.fromFiniteBeliefSet(this, this.keyOf)
  }

  /** Restricts belief to states whose deterministic observation equals expectedObs. */
  filterByObservation<O>(
    observe: (state: S) => O,
    expectedObs: O,
    obsEq: (a: O, b: O) => boolean = (a, b) => a === b,
  ): FiniteBeliefSet<S> {
    const next = new Map<string, S>()
    for (const k of this.sortedKeys) {
      const s = this.members.get(k)
      if (s !== undefined && obsEq(observe(s), expectedObs)) {
        next.set(k, s)
      }
    }
    return new FiniteBeliefSet<S>(this.keyOf, next)
  }

  /**
   * Exact deterministic powerset transition b' = { T(s, a) | s in b }.
   * When requireAllDefined is true (default), fails closed (returns null) if ANY
   * consistent state s in b has an undefined/illegal transition under action a.
   */
  stepAction<A>(
    transition: (state: S, action: A) => S | null,
    action: A,
    requireAllDefined = true,
  ): FiniteBeliefSet<S> | null {
    if (this.isEmpty()) {
      return null
    }
    const next = new Map<string, S>()
    for (const k of this.sortedKeys) {
      const s = this.members.get(k)
      if (s === undefined) {
        continue
      }
      const nxt = transition(s, action)
      if (nxt === null) {
        if (requireAllDefined) {
          return null
        }
        continue
      }
      const nk = this.keyOf(nxt)
      if (!next.has(nk)) {
        next.set(nk, nxt)
      }
    }
    if (next.size === 0) {
      return null
    }
    return new FiniteBeliefSet<S>(this.keyOf, next)
  }

  /** Deterministic action transition followed by exact observation conditioning. */
  stepWithObservation<A, O>(
    transition: (state: S, action: A) => S | null,
    action: A,
    observe: (state: S) => O,
    observedAfter: O,
    obsEq: (a: O, b: O) => boolean = (a, b) => a === b,
  ): FiniteBeliefSet<S> | null {
    const stepped = this.stepAction(transition, action, true)
    if (stepped === null) {
      return null
    }
    return stepped.filterByObservation(observe, observedAfter, obsEq)
  }

  /** Guaranteed worst-case goal predicate: non-empty belief and EVERY consistent state satisfies G. */
  allSatisfyGoal(isGoal: (state: S) => boolean): boolean {
    if (this.isEmpty()) {
      return false
    }
    for (const k of this.sortedKeys) {
      const s = this.members.get(k)
      if (s === undefined || !isGoal(s)) {
        return false
      }
    }
    return true
  }

  anySatisfiesGoal(isGoal: (state: S) => boolean): boolean {
    for (const k of this.sortedKeys) {
      const s = this.members.get(k)
      if (s !== undefined && isGoal(s)) {
        return true
      }
    }
    return false
  }
}

/**
 * Exact deterministic uniform-cost conformant search over Pow(S) using BinaryMinHeap.
 */
export function planGuaranteedBeliefGoal<S, A>(
  initialBelief: FiniteBeliefSet<S>,
  actions: readonly A[],
  transition: (state: S, action: A) => S | null,
  actionCost: (action: A) => DiscreteCost,
  isGoal: (state: S) => boolean,
  maxExpansions: bigint = 10_000n,
): GuaranteedPlanResult<S, A> {
  if (initialBelief.isEmpty()) {
    return {
      found: false,
      actions: [],
      beliefTrajectory: [],
      totalCost: INF_COST,
      expansions: 0n,
    }
  }
  if (initialBelief.allSatisfyGoal(isGoal)) {
    return {
      found: true,
      actions: [],
      beliefTrajectory: [initialBelief],
      totalCost: ZERO_COST,
      expansions: 0n,
    }
  }

  interface QueueNode {
    readonly belief: FiniteBeliefSet<S>
    readonly cost: DiscreteCost
    readonly actions: readonly A[]
    readonly trajectory: readonly FiniteBeliefSet<S>[]
  }

  const bestCost = new Map<string, DiscreteCost>([[initialBelief.canonicalKey(), ZERO_COST]])
  const closed = new Set<string>()
  const open = new BinaryMinHeap<QueueNode>((a, b) => {
    const cmp = costCmp(a.cost, b.cost)
    if (cmp !== 0) {
      return cmp
    }
    if (a.actions.length !== b.actions.length) {
      return a.actions.length - b.actions.length
    }
    const ka = a.belief.canonicalKey()
    const kb = b.belief.canonicalKey()
    return ka < kb ? -1 : ka > kb ? 1 : 0
  })

  open.push({
    belief: initialBelief,
    cost: ZERO_COST,
    actions: [],
    trajectory: [initialBelief],
  })

  let expansions = 0n

  while (!open.isEmpty() && expansions < maxExpansions) {
    const cur = open.pop()
    if (cur === undefined) {
      break
    }
    const curKey = cur.belief.canonicalKey()
    if (closed.has(curKey)) {
      continue
    }
    if (cur.belief.allSatisfyGoal(isGoal)) {
      return {
        found: true,
        actions: cur.actions,
        beliefTrajectory: cur.trajectory,
        totalCost: cur.cost,
        expansions,
      }
    }

    closed.add(curKey)
    expansions += 1n

    for (const act of actions) {
      const stepC = actionCost(act)
      if (!isFiniteCost(stepC)) {
        continue
      }
      const nextBelief = cur.belief.stepAction(transition, act, true)
      if (nextBelief === null) {
        continue
      }
      const nk = nextBelief.canonicalKey()
      if (closed.has(nk)) {
        continue
      }
      const nextCost = costAdd(cur.cost, stepC)
      const prev = bestCost.get(nk)
      if (prev === undefined || costLt(nextCost, prev)) {
        bestCost.set(nk, nextCost)
        open.push({
          belief: nextBelief,
          cost: nextCost,
          actions: [...cur.actions, act],
          trajectory: [...cur.trajectory, nextBelief],
        })
      }
    }
  }

  return {
    found: false,
    actions: [],
    beliefTrajectory: [],
    totalCost: INF_COST,
    expansions,
  }
}

// ---------------------------------------------------------------------------
// 4b. Spohn / Tropical Cost-Ranked Beliefs RankedBelief<S> (Base v2 Upgrade)
// ---------------------------------------------------------------------------

export interface WeightedTransitionOutcome<S> {
  readonly next: S
  readonly transCost: DiscreteCost
}

export interface RankedBeliefUpdateResult<S> {
  readonly belief: RankedBelief<S>
  readonly rawMinRank: DiscreteCost
  readonly anomalySpike: DiscreteCost
}

/**
 * Spohn / Tropical discrete cost-ranked belief beta : S -> N u {inf}.
 * Min-plus Viterbi filtering with exact Lawvere costMonus normalization:
 *   beta_tilde'(s') = lambda(s', a, o) + min_s (beta(s) + tau(s, a, s'))
 *   m               = min_u beta_tilde'(u)
 *   beta'(s')       = inf if m = inf (fail-closed empty-belief guard, never inf -. inf = 0),
 *                     else beta_tilde'(s') -. m
 *
 * - Recovers exact Pow(S) identically when tau, lambda in {0, inf}.
 * - Survives noisy sensor bit-flips and stochastic slips without collapsing to empty set.
 */
export class RankedBelief<S> {
  private readonly statesByKey: ReadonlyMap<string, S>
  readonly ranks: ReadonlyMap<string, DiscreteCost>
  private readonly sortedKeys: readonly string[]
  private readonly keyString: string

  private constructor(
    private readonly keyOf: (state: S) => string,
    statesByKey: ReadonlyMap<string, S>,
    ranks: ReadonlyMap<string, DiscreteCost>,
  ) {
    this.statesByKey = statesByKey
    this.ranks = ranks
    this.sortedKeys = Object.freeze([...ranks.keys()].sort())
    this.keyString = this.sortedKeys
      .map(k => `${k}:${costFormat(ranks.get(k) ?? INF_COST)}`)
      .join('\u001f')
  }

  static empty<S>(keyOf: (state: S) => string): RankedBelief<S> {
    return new RankedBelief<S>(keyOf, new Map(), new Map())
  }

  static fromFiniteBeliefSet<S>(
    belief: FiniteBeliefSet<S>,
    keyOf: (state: S) => string,
  ): RankedBelief<S> {
    const statesMap = new Map<string, S>()
    const ranksMap = new Map<string, DiscreteCost>()
    for (const s of belief.states()) {
      const k = keyOf(s)
      statesMap.set(k, s)
      ranksMap.set(k, ZERO_COST)
    }
    return new RankedBelief<S>(keyOf, statesMap, ranksMap)
  }

  static fromUniformStates<S>(
    states: readonly S[],
    keyOf: (state: S) => string,
  ): RankedBelief<S> {
    const statesMap = new Map<string, S>()
    const ranksMap = new Map<string, DiscreteCost>()
    for (const s of states) {
      const k = keyOf(s)
      if (!statesMap.has(k)) {
        statesMap.set(k, s)
        ranksMap.set(k, ZERO_COST)
      }
    }
    return new RankedBelief<S>(keyOf, statesMap, ranksMap)
  }

  static fromEntries<S>(
    entries: readonly { readonly state: S; readonly rank: DiscreteCost }[],
    keyOf: (state: S) => string,
    normalize = true,
  ): RankedBelief<S> {
    const statesMap = new Map<string, S>()
    const rawRanks = new Map<string, DiscreteCost>()
    let minR: DiscreteCost = INF_COST
    for (const entry of entries) {
      if (!isFiniteCost(entry.rank)) {
        continue
      }
      const k = keyOf(entry.state)
      const prev = rawRanks.get(k)
      if (prev === undefined || costLt(entry.rank, prev)) {
        statesMap.set(k, entry.state)
        rawRanks.set(k, entry.rank)
      }
      if (costLt(entry.rank, minR)) {
        minR = entry.rank
      }
    }
    if (!normalize || !isFiniteCost(minR) || costEq(minR, ZERO_COST)) {
      return new RankedBelief<S>(keyOf, statesMap, rawRanks)
    }
    const normRanks = new Map<string, DiscreteCost>()
    for (const [k, r] of rawRanks.entries()) {
      normRanks.set(k, costMonus(r, minR))
    }
    return new RankedBelief<S>(keyOf, statesMap, normRanks)
  }

  isEmpty(): boolean {
    return this.sortedKeys.length === 0
  }

  size(): bigint {
    return BigInt(this.sortedKeys.length)
  }

  rankOf(state: S): DiscreteCost {
    return this.ranks.get(this.keyOf(state)) ?? INF_COST
  }

  rankOfKey(key: string): DiscreteCost {
    return this.ranks.get(key) ?? INF_COST
  }

  minRank(): DiscreteCost {
    let best: DiscreteCost = INF_COST
    for (const k of this.sortedKeys) {
      const r = this.ranks.get(k) ?? INF_COST
      if (costLt(r, best)) {
        best = r
      }
    }
    return best
  }

  canonicalKey(): string {
    return this.keyString
  }

  equals(other: RankedBelief<S>): boolean {
    return this.keyString === other.keyString
  }

  states(): readonly S[] {
    const out: S[] = []
    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)
      if (s !== undefined) {
        out.push(s)
      }
    }
    return out
  }

  entries(): readonly { readonly state: S; readonly rank: DiscreteCost }[] {
    const out: { readonly state: S; readonly rank: DiscreteCost }[] = []
    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)
      const r = this.ranks.get(k)
      if (s !== undefined && r !== undefined) {
        out.push({ state: s, rank: r })
      }
    }
    return out
  }

  /**
   * Exact r-plausible cut B_r(beta) = { s in S | beta(s) <= r }.
   * At r = 0 this returns the exact maximally plausible state set (and Pow(S) when costs in {0, inf}).
   */
  plausibleCut(maxRank: DiscreteCost): FiniteBeliefSet<S> {
    const picked: S[] = []
    for (const k of this.sortedKeys) {
      const r = this.ranks.get(k) ?? INF_COST
      if (costLe(r, maxRank)) {
        const s = this.statesByKey.get(k)
        if (s !== undefined) {
          picked.push(s)
        }
      }
    }
    return FiniteBeliefSet.fromStates(picked, this.keyOf)
  }

  mostPlausibleStates(): readonly S[] {
    return this.plausibleCut(ZERO_COST).states()
  }

  allPlausibleSatisfyGoal(maxRank: DiscreteCost, isGoal: (state: S) => boolean): boolean {
    const cut = this.plausibleCut(maxRank)
    return cut.allSatisfyGoal(isGoal)
  }

  /**
   * Min-plus observation update without transition:
   *   beta_tilde'(s) = beta(s) + obsCost(s, obs)
   *   beta'(s) = beta_tilde'(s) -. min_u beta_tilde'(u)
   */
  filterWithObservationCost<O>(
    observation: O,
    obsCost: (state: S, obs: O) => DiscreteCost,
    maxRetainedRank: DiscreteCost = INF_COST,
  ): RankedBeliefUpdateResult<S> {
    const rawRanks = new Map<string, DiscreteCost>()
    const nextStates = new Map<string, S>()
    let rawMin: DiscreteCost = INF_COST

    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)
      const prior = this.ranks.get(k) ?? INF_COST
      if (s === undefined || !isFiniteCost(prior)) {
        continue
      }
      const total = costAdd(prior, obsCost(s, observation))
      if (!isFiniteCost(total)) {
        continue
      }
      rawRanks.set(k, total)
      nextStates.set(k, s)
      if (costLt(total, rawMin)) {
        rawMin = total
      }
    }

    if (!isFiniteCost(rawMin)) {
      return {
        belief: RankedBelief.empty(this.keyOf),
        rawMinRank: INF_COST,
        anomalySpike: INF_COST,
      }
    }

    const normRanks = new Map<string, DiscreteCost>()
    const keptStates = new Map<string, S>()
    for (const [k, raw] of rawRanks.entries()) {
      const norm = costMonus(raw, rawMin)
      if (costLe(norm, maxRetainedRank)) {
        normRanks.set(k, norm)
        const s = nextStates.get(k)
        if (s !== undefined) {
          keptStates.set(k, s)
        }
      }
    }

    return {
      belief: new RankedBelief<S>(this.keyOf, keptStates, normRanks),
      rawMinRank: rawMin,
      anomalySpike: rawMin,
    }
  }

  /**
   * Unnormalized min-plus pushforward pred(s') = min_s (beta(s) + tau(s, a, s')).
   * Preserves raw transition discrepancy ranks without normalizing away tau before observation fusion.
   */
  pushForwardUnnormalized<A>(
    action: A,
    transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[],
  ): RankedBelief<S> {
    const predStates = new Map<string, S>()
    const predRanks = new Map<string, DiscreteCost>()

    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)
      const prior = this.ranks.get(k) ?? INF_COST
      if (s === undefined || !isFiniteCost(prior)) {
        continue
      }
      for (const out of transitions(s, action)) {
        if (!isFiniteCost(out.transCost)) {
          continue
        }
        const cand = costAdd(prior, out.transCost)
        const nk = this.keyOf(out.next)
        const prev = predRanks.get(nk)
        if (prev === undefined || costLt(cand, prev)) {
          predRanks.set(nk, cand)
          predStates.set(nk, out.next)
        }
      }
    }

    return new RankedBelief<S>(this.keyOf, predStates, predRanks)
  }

  /**
   * Exact min-plus Viterbi filtering + costMonus normalization:
   *   beta_tilde'(s') = obsCost(s', o, a) + min_s (beta(s) + transCost(s, a, s'))
   *   beta'(s')       = beta_tilde'(s') -. min_u beta_tilde'(u)
   */
  stepWithDiscrepancy<A, O>(
    action: A,
    transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[],
    observation: O,
    obsCost: (state: S, obs: O, action?: A) => DiscreteCost,
    maxRetainedRank: DiscreteCost = INF_COST,
  ): RankedBeliefUpdateResult<S> {
    // Step 1: min-plus pushforward pred(s') = min_s (beta(s) + tau(s, a, s'))
    const predStates = new Map<string, S>()
    const predRanks = new Map<string, DiscreteCost>()

    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)
      const prior = this.ranks.get(k) ?? INF_COST
      if (s === undefined || !isFiniteCost(prior)) {
        continue
      }
      for (const out of transitions(s, action)) {
        if (!isFiniteCost(out.transCost)) {
          continue
        }
        const cand = costAdd(prior, out.transCost)
        const nk = this.keyOf(out.next)
        const prev = predRanks.get(nk)
        if (prev === undefined || costLt(cand, prev)) {
          predRanks.set(nk, cand)
          predStates.set(nk, out.next)
        }
      }
    }

    // Step 2: add observation discrepancy lambda(s', a, o) directly onto unnormalized pred and normalize via costMonus
    const rawRanks = new Map<string, DiscreteCost>()
    const nextStates = new Map<string, S>()
    let rawMin: DiscreteCost = INF_COST

    for (const [nk, predRank] of predRanks.entries()) {
      const ns = predStates.get(nk)
      if (ns === undefined) {
        continue
      }
      const total = costAdd(predRank, obsCost(ns, observation, action))
      if (!isFiniteCost(total)) {
        continue
      }
      rawRanks.set(nk, total)
      nextStates.set(nk, ns)
      if (costLt(total, rawMin)) {
        rawMin = total
      }
    }

    if (!isFiniteCost(rawMin)) {
      return {
        belief: RankedBelief.empty(this.keyOf),
        rawMinRank: INF_COST,
        anomalySpike: INF_COST,
      }
    }

    const normRanks = new Map<string, DiscreteCost>()
    const keptStates = new Map<string, S>()
    for (const [nk, raw] of rawRanks.entries()) {
      const norm = costMonus(raw, rawMin)
      if (costLe(norm, maxRetainedRank)) {
        normRanks.set(nk, norm)
        const ns = nextStates.get(nk)
        if (ns !== undefined) {
          keptStates.set(nk, ns)
        }
      }
    }

    return {
      belief: new RankedBelief<S>(this.keyOf, keptStates, normRanks),
      rawMinRank: rawMin,
      anomalySpike: rawMin,
    }
  }
}

// ---------------------------------------------------------------------------
// 4c. Contingent Policy Tree Morphisms (AND-OR Minimax Active Sensing)
// ---------------------------------------------------------------------------

export type ContingentPolicyTree<A, O> =
  | { readonly kind: 'stop' }
  | {
      readonly kind: 'branch'
      readonly action: A
      readonly branches: ReadonlyMap<string, ContingentPolicyTree<A, O>>
      readonly observations?: ReadonlyMap<string, O>
    }

export interface ContingentPlanResult<A, O> {
  readonly found: boolean
  readonly policy: ContingentPolicyTree<A, O> | null
  readonly worstCaseCost: DiscreteCost
  readonly nodesExplored: bigint
}

export interface ContingentPlanOptions<S, A, O> {
  readonly initialBelief: RankedBelief<S>
  readonly actions: readonly A[]
  readonly transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[]
  readonly actionCost: (action: A) => DiscreteCost
  readonly candidateObservations: (beliefAfterAction: RankedBelief<S>, action?: A) => readonly O[]
  readonly obsKey: (obs: O) => string
  /** Observation discrepancy lambda(s', o) or action-dependent lambda(s', o, a). */
  readonly obsCost: (state: S, obs: O, action?: A) => DiscreteCost
  /** Optional explicit action-dependent observation discrepancy lambda(s', a, o). */
  readonly actionObsCost?: (state: S, action: A, obs: O) => DiscreteCost
  readonly isGoal: (state: S) => boolean
  readonly plausibilityCut?: DiscreteCost
  readonly maxDepth?: bigint
  readonly maxExpansions?: bigint
  readonly maxRetainedRank?: DiscreteCost
}

/**
 * Exact deterministic r-plausible AND-OR minimax contingent policy planner.
 * Solves active-sensing problems (e.g., Two-Curtain peek -> grab_L / grab_R)
 * where open-loop linear words in A* have infinite worst-case cost.
 *
 * Soundness guarantees:
 * - Combines transition discrepancy tau and observation discrepancy lambda directly into
 *   unnormalized beta_tilde'_o (never normalizing away tau before filtering).
 * - Filters branches strictly by unnormalized min_u beta_tilde'_o(u) <= remainingCut
 *   and decrements remainingCut = costMonus(remainingCut, rawMinRank) along recursion.
 * - Tracks hitAncestorCycle so cycle-tainted branch failures never poison memoization.
 */
export function planContingentPolicy<S, A, O>(
  options: ContingentPlanOptions<S, A, O>,
): ContingentPlanResult<A, O> {
  const initialCut = options.plausibilityCut ?? ZERO_COST
  const maxDepth = options.maxDepth ?? 8n
  const maxExpansions = options.maxExpansions ?? 10_000n
  if (
    options.maxRetainedRank !== undefined &&
    costLt(options.maxRetainedRank, initialCut)
  ) {
    throw new Error(
      `planContingentPolicy maxRetainedRank (${costFormat(options.maxRetainedRank)}) cannot be less than plausibilityCut (${costFormat(initialCut)})`,
    )
  }
  const maxRetained = options.maxRetainedRank ?? costMax(finiteCost(4n), initialCut)

  if (options.initialBelief.isEmpty()) {
    return {
      found: false,
      policy: null,
      worstCaseCost: INF_COST,
      nodesExplored: 0n,
    }
  }

  const evalObsCost = (state: S, obs: O, action?: A): DiscreteCost => {
    if (options.actionObsCost !== undefined && action !== undefined) {
      return options.actionObsCost(state, action, obs)
    }
    return options.obsCost(state, obs, action)
  }

  let nodesExplored = 0n
  const memo = new Map<
    string,
    { readonly found: boolean; readonly cost: DiscreteCost; readonly policy: ContingentPolicyTree<A, O> | null }
  >()

  const solve = (
    belief: RankedBelief<S>,
    remainingDepth: bigint,
    remainingCut: DiscreteCost,
    ancestors: Set<string>,
  ): {
    readonly found: boolean
    readonly cost: DiscreteCost
    readonly policy: ContingentPolicyTree<A, O> | null
    readonly hitAncestorCycle: boolean
    readonly truncatedByExpansions: boolean
  } => {
    if (belief.allPlausibleSatisfyGoal(remainingCut, options.isGoal)) {
      return {
        found: true,
        cost: ZERO_COST,
        policy: Object.freeze({ kind: 'stop' }),
        hitAncestorCycle: false,
        truncatedByExpansions: false,
      }
    }
    if (remainingDepth <= 0n) {
      return {
        found: false,
        cost: INF_COST,
        policy: null,
        hitAncestorCycle: false,
        truncatedByExpansions: false,
      }
    }
    if (nodesExplored >= maxExpansions) {
      return {
        found: false,
        cost: INF_COST,
        policy: null,
        hitAncestorCycle: false,
        truncatedByExpansions: true,
      }
    }

    const bKey = belief.canonicalKey()
    const ancKey = `${bKey}#${costFormat(remainingCut)}`
    if (ancestors.has(ancKey)) {
      return {
        found: false,
        cost: INF_COST,
        policy: null,
        hitAncestorCycle: true,
        truncatedByExpansions: false,
      }
    }

    const memoKey = `${bKey}#${remainingDepth.toString()}#${costFormat(remainingCut)}`
    const cached = memo.get(memoKey)
    if (cached !== undefined) {
      return {
        ...cached,
        hitAncestorCycle: false,
        truncatedByExpansions: false,
      }
    }

    nodesExplored += 1n
    ancestors.add(ancKey)

    let bestCost: DiscreteCost = INF_COST
    let bestPolicy: ContingentPolicyTree<A, O> | null = null
    let sawAncestorCycle = false
    let sawExpansionCap = false

    for (const act of options.actions) {
      const aCost = options.actionCost(act)
      if (!isFiniteCost(aCost) || !costLt(aCost, bestCost)) {
        continue
      }

      // Unnormalized min-plus pushforward preserves transition discrepancy tau before observation conditioning!
      const plausibleNow = belief.plausibleCut(remainingCut).states()
      if (plausibleNow.length === 0) {
        continue
      }
      const pushedRaw = belief.pushForwardUnnormalized(act, options.transitions)
      if (pushedRaw.isEmpty()) {
        continue
      }

      const obsList = options.candidateObservations(pushedRaw, act)
      const uniqueObs = new Map<string, O>()
      for (const obs of obsList) {
        const ok = options.obsKey(obs)
        if (!uniqueObs.has(ok)) {
          uniqueObs.set(ok, obs)
        }
      }
      const sortedObsKeys = [...uniqueObs.keys()].sort()
      if (sortedObsKeys.length === 0) {
        continue
      }

      // Verify EVERY remainingCut-plausible state s in B_{remainingCut}(beta) has at least one
      // finite (s', o) continuation with beta(s) + tau(s, a, s') + lambda(s', a, o) <= remainingCut
      // (blocks silent-drop cheats and INF_COST transition bypasses under remainingCut = INF_COST!).
      let actionApplicable = true
      for (const s of plausibleNow) {
        const outs = options.transitions(s, act)
        const sRank = belief.rankOf(s)
        if (!isFiniteCost(sRank)) {
          actionApplicable = false
          break
        }
        let hasValidContinuation = false
        for (const o of outs) {
          if (!isFiniteCost(o.transCost)) {
            continue
          }
          const transTotal = costAdd(sRank, o.transCost)
          if (!costLe(transTotal, remainingCut)) {
            continue
          }
          for (const ok of sortedObsKeys) {
            const obs = uniqueObs.get(ok)!
            const obsC = evalObsCost(o.next, obs, act)
            if (isFiniteCost(obsC) && costLe(costAdd(transTotal, obsC), remainingCut)) {
              hasValidContinuation = true
              break
            }
          }
          if (hasValidContinuation) {
            break
          }
        }
        if (!hasValidContinuation) {
          actionApplicable = false
          break
        }
      }
      if (!actionApplicable) {
        continue
      }

      const branches = new Map<string, ContingentPolicyTree<A, O>>()
      const obsLabels = new Map<string, O>()
      let worstBranchCost: DiscreteCost = ZERO_COST
      let allBranchesSolved = true
      let plausibleBranches = 0

      for (const ok of sortedObsKeys) {
        const obs = uniqueObs.get(ok)!
        // Combine tau + lambda directly into unnormalized beta_tilde'_o without pre-normalizing tau!
        const upd = belief.stepWithDiscrepancy(
          act,
          options.transitions,
          obs,
          evalObsCost,
          maxRetained,
        )
        // Only observations whose finite unnormalized min_u beta_tilde'_o(u) <= remainingCut are plausible
        if (!isFiniteCost(upd.rawMinRank) || !costLe(upd.rawMinRank, remainingCut)) {
          continue
        }
        const nextCut = costMonus(remainingCut, upd.rawMinRank)
        if (upd.belief.plausibleCut(nextCut).isEmpty()) {
          continue
        }
        plausibleBranches += 1
        const sub = solve(upd.belief, remainingDepth - 1n, nextCut, ancestors)
        if (sub.hitAncestorCycle) {
          sawAncestorCycle = true
        }
        if (sub.truncatedByExpansions) {
          sawExpansionCap = true
        }
        if (!sub.found || sub.policy === null) {
          allBranchesSolved = false
          break
        }
        branches.set(ok, sub.policy)
        obsLabels.set(ok, obs)
        if (costLt(worstBranchCost, sub.cost)) {
          worstBranchCost = sub.cost
        }
        if (!costLt(costAdd(aCost, worstBranchCost), bestCost)) {
          allBranchesSolved = false
          break
        }
      }

      if (allBranchesSolved && plausibleBranches > 0) {
        const totalCost = costAdd(aCost, worstBranchCost)
        if (costLt(totalCost, bestCost)) {
          bestCost = totalCost
          bestPolicy = Object.freeze({
            kind: 'branch',
            action: act,
            branches,
            observations: obsLabels,
          })
        }
      }
    }

    ancestors.delete(ancKey)
    const res =
      bestPolicy !== null
        ? { found: true, cost: bestCost, policy: bestPolicy }
        : { found: false, cost: INF_COST, policy: null }
    // Never write cycle-tainted or expansion-truncated results into memo!
    if (!sawAncestorCycle && !sawExpansionCap) {
      memo.set(memoKey, res)
    }
    return {
      ...res,
      hitAncestorCycle: sawAncestorCycle,
      truncatedByExpansions: sawExpansionCap,
    }
  }

  const finalRes = solve(options.initialBelief, maxDepth, initialCut, new Set<string>())
  return {
    found: finalRes.found,
    policy: finalRes.policy,
    worstCaseCost: finalRes.cost,
    nodesExplored,
  }
}

/**
 * Executes a ContingentPolicyTree deterministically on a single concrete state and
 * verifies whether it reaches a goal state and computes exact execution cost.
 */
export function executeContingentPolicy<S, A, O>(
  policy: ContingentPolicyTree<A, O>,
  start: S,
  transition: (state: S, action: A) => S | null,
  observe: (state: S, action?: A) => O,
  obsKey: (obs: O) => string,
  actionCost: (action: A) => DiscreteCost,
  isGoal: (state: S) => boolean,
  maxSteps: bigint = 1_000n,
): {
  readonly solved: boolean
  readonly finalState: S
  readonly actionsTaken: readonly A[]
  readonly totalCost: DiscreteCost
} {
  let curState = start
  let curNode = policy
  const actionsTaken: A[] = []
  let totalCost: DiscreteCost = ZERO_COST
  let steps = 0n

  while (curNode.kind === 'branch') {
    if (steps >= maxSteps) {
      return { solved: false, finalState: curState, actionsTaken, totalCost: INF_COST }
    }
    const act = curNode.action
    const nxt = transition(curState, act)
    if (nxt === null) {
      return { solved: false, finalState: curState, actionsTaken, totalCost: INF_COST }
    }
    actionsTaken.push(act)
    totalCost = costAdd(totalCost, actionCost(act))
    curState = nxt
    steps += 1n

    const ok = obsKey(observe(curState, act))
    const nextBranch = curNode.branches.get(ok)
    if (nextBranch === undefined) {
      return { solved: false, finalState: curState, actionsTaken, totalCost: INF_COST }
    }
    curNode = nextBranch
  }

  return {
    solved: isGoal(curState),
    finalState: curState,
    actionsTaken,
    totalCost,
  }
}

export interface ContingentBeliefExecutionOptions<S, A, O> {
  readonly policy: ContingentPolicyTree<A, O>
  readonly start: S
  readonly initialBelief: RankedBelief<S>
  readonly transition: (state: S, action: A) => S | null
  readonly beliefTransitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[]
  readonly observe: (state: S, action: A, stepIndex: bigint) => O
  readonly obsKey: (obs: O) => string
  readonly obsCost: (state: S, obs: O, action?: A) => DiscreteCost
  readonly actionCost: (action: A) => DiscreteCost
  readonly isGoal: (state: S) => boolean
  readonly maxRetainedRank?: DiscreteCost
  readonly maxSteps?: bigint
}

export interface ContingentBeliefExecutionResult<S, A> {
  readonly solved: boolean
  readonly finalState: S
  readonly finalBelief: RankedBelief<S>
  readonly beliefTrajectory: readonly RankedBelief<S>[]
  readonly anomalySpikes: readonly DiscreteCost[]
  readonly actionsTaken: readonly A[]
  readonly totalCost: DiscreteCost
  readonly fallbackBranchesUsed: bigint
}

/**
 * Executes a ContingentPolicyTree with live Spohn RankedBelief filtering for noisy online
 * observations: tracks exact anomaly spikes and selects the lowest-discrepancy covered branch
 * via the updated RankedBelief whenever a noisy sensor emits an off-tree observation.
 */
export function executeContingentPolicyWithBelief<S, A, O>(
  options: ContingentBeliefExecutionOptions<S, A, O>,
): ContingentBeliefExecutionResult<S, A> {
  const maxSteps = options.maxSteps ?? 1_000n
  const maxRetained = options.maxRetainedRank ?? finiteCost(8n)
  let curState = options.start
  let curBelief = options.initialBelief
  let curNode = options.policy
  const actionsTaken: A[] = []
  const beliefTrajectory: RankedBelief<S>[] = [curBelief]
  const anomalySpikes: DiscreteCost[] = []
  let totalCost: DiscreteCost = ZERO_COST
  let steps = 0n
  let fallbackBranchesUsed = 0n

  while (curNode.kind === 'branch') {
    if (steps >= maxSteps) {
      return {
        solved: false,
        finalState: curState,
        finalBelief: curBelief,
        beliefTrajectory,
        anomalySpikes,
        actionsTaken,
        totalCost: INF_COST,
        fallbackBranchesUsed,
      }
    }
    const act = curNode.action
    const nxt = options.transition(curState, act)
    if (nxt === null) {
      return {
        solved: false,
        finalState: curState,
        finalBelief: curBelief,
        beliefTrajectory,
        anomalySpikes,
        actionsTaken,
        totalCost: INF_COST,
        fallbackBranchesUsed,
      }
    }
    actionsTaken.push(act)
    totalCost = costAdd(totalCost, options.actionCost(act))
    curState = nxt

    const obs = options.observe(curState, act, steps)
    steps += 1n

    const upd = curBelief.stepWithDiscrepancy(
      act,
      options.beliefTransitions,
      obs,
      options.obsCost,
      maxRetained,
    )
    curBelief = upd.belief
    beliefTrajectory.push(curBelief)
    anomalySpikes.push(upd.anomalySpike)

    const ok = options.obsKey(obs)
    let nextBranch = curNode.branches.get(ok)
    if (nextBranch === undefined && curNode.observations !== undefined && !curBelief.isEmpty()) {
      // Noisy off-tree observation: pick the covered branch with minimum discrepancy under curBelief
      let bestBranchKey: string | null = null
      let bestScore: DiscreteCost = INF_COST
      for (const bk of [...curNode.branches.keys()].sort()) {
        const branchObs = curNode.observations.get(bk)
        if (branchObs === undefined) {
          continue
        }
        const check = curBelief.filterWithObservationCost(branchObs, (s, o) =>
          options.obsCost(s, o, act),
        )
        if (costLt(check.rawMinRank, bestScore)) {
          bestScore = check.rawMinRank
          bestBranchKey = bk
        }
      }
      if (bestBranchKey !== null) {
        nextBranch = curNode.branches.get(bestBranchKey)
        fallbackBranchesUsed += 1n
      }
    }

    if (nextBranch === undefined) {
      return {
        solved: false,
        finalState: curState,
        finalBelief: curBelief,
        beliefTrajectory,
        anomalySpikes,
        actionsTaken,
        totalCost: INF_COST,
        fallbackBranchesUsed,
      }
    }
    curNode = nextBranch
  }

  return {
    solved: options.isGoal(curState),
    finalState: curState,
    finalBelief: curBelief,
    beliefTrajectory,
    anomalySpikes,
    actionsTaken,
    totalCost,
    fallbackBranchesUsed,
  }
}

export interface BeliefViabilityCheckOptions<S, A, O> {
  readonly belief: RankedBelief<S>
  readonly keyOf: (state: S) => string
  readonly viabilityKernel: ViabilityKernelResult
  readonly plausibilityCut?: DiscreteCost
  readonly actions?: readonly A[]
  readonly transitions?: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[]
  readonly candidateObservations?: (beliefAfterAction: RankedBelief<S>, action?: A) => readonly O[]
  readonly obsKey?: (obs: O) => string
  readonly obsCost?: (state: S, obs: O, action?: A) => DiscreteCost
}

/**
 * Exact belief-space viability predicate:
 *   1. B_r(beta) is non-empty and B_r(beta) subseteq Win(G_viable).
 *   2. When dynamics are provided, checks exists a in A such that every s in B_r(beta)
 *      has a finite (s', o) continuation with beta(s) + tau(s, a, s') + lambda(s', a, o) <= r,
 *      and for every finite r-plausible observation o (finite unnormalized
 *      min_u beta_tilde'_o(u) <= r), B_{r'}(beta'_o) subseteq Win(G_viable).
 */
export function isBeliefViable<S, A = never, O = never>(
  options: BeliefViabilityCheckOptions<S, A, O>,
): {
  readonly viable: boolean
  readonly supportInsideKernel: boolean
  readonly safeActions: readonly A[]
} {
  const cut = options.plausibilityCut ?? ZERO_COST
  const cutStates = options.belief.plausibleCut(cut).states()
  if (cutStates.length === 0) {
    return Object.freeze({ viable: false, supportInsideKernel: false, safeActions: Object.freeze([]) })
  }
  const supportInsideKernel = cutStates.every(s => options.viabilityKernel.isViable(options.keyOf(s)))
  if (!supportInsideKernel) {
    return Object.freeze({ viable: false, supportInsideKernel: false, safeActions: Object.freeze([]) })
  }

  if (
    options.actions === undefined ||
    options.transitions === undefined ||
    options.candidateObservations === undefined ||
    options.obsKey === undefined ||
    options.obsCost === undefined
  ) {
    return Object.freeze({ viable: true, supportInsideKernel: true, safeActions: Object.freeze([]) })
  }

  const safeActions: A[] = []
  for (const act of options.actions) {
    const pushedRaw = options.belief.pushForwardUnnormalized(act, options.transitions)
    if (pushedRaw.isEmpty()) {
      continue
    }
    const obsList = options.candidateObservations(pushedRaw, act)
    const uniqueObs = new Map<string, O>()
    for (const obs of obsList) {
      const ok = options.obsKey(obs)
      if (!uniqueObs.has(ok)) {
        uniqueObs.set(ok, obs)
      }
    }
    const sortedObsKeys = [...uniqueObs.keys()].sort()
    if (sortedObsKeys.length === 0) {
      continue
    }
    // Every cut-plausible state s must have at least one finite (s', o) continuation with
    // beta(s) + tau(s, a, s') + lambda(s', a, o) <= cut!
    let definedEverywhere = true
    for (const s of cutStates) {
      const sRank = options.belief.rankOf(s)
      if (!isFiniteCost(sRank)) {
        definedEverywhere = false
        break
      }
      const outs = options.transitions(s, act)
      let hasValidContinuation = false
      for (const o of outs) {
        if (!isFiniteCost(o.transCost)) {
          continue
        }
        const transTotal = costAdd(sRank, o.transCost)
        if (!costLe(transTotal, cut)) {
          continue
        }
        for (const ok of sortedObsKeys) {
          const obs = uniqueObs.get(ok)!
          const obsC = options.obsCost(o.next, obs, act)
          if (isFiniteCost(obsC) && costLe(costAdd(transTotal, obsC), cut)) {
            hasValidContinuation = true
            break
          }
        }
        if (hasValidContinuation) {
          break
        }
      }
      if (!hasValidContinuation) {
        definedEverywhere = false
        break
      }
    }
    if (!definedEverywhere) {
      continue
    }
    let plausibleCount = 0
    let allBranchesViable = true
    for (const ok of sortedObsKeys) {
      const obs = uniqueObs.get(ok)!
      const upd = options.belief.stepWithDiscrepancy(act, options.transitions, obs, options.obsCost)
      if (!isFiniteCost(upd.rawMinRank) || !costLe(upd.rawMinRank, cut)) {
        continue
      }
      plausibleCount += 1
      const nextCut = costMonus(cut, upd.rawMinRank)
      const nextStates = upd.belief.plausibleCut(nextCut).states()
      if (
        nextStates.length === 0 ||
        !nextStates.every(ns => options.viabilityKernel.isViable(options.keyOf(ns)))
      ) {
        allBranchesViable = false
        break
      }
    }
    if (plausibleCount > 0 && allBranchesViable) {
      safeActions.push(act)
    }
  }

  return Object.freeze({
    viable: safeActions.length > 0,
    supportInsideKernel: true,
    safeActions: Object.freeze(safeActions),
  })
}

export interface BeliefViabilityKernelResult<A> {
  readonly viableBeliefKeys: ReadonlySet<string>
  readonly iterations: bigint
  readonly isBeliefViableKey: (canonicalBeliefKey: string) => boolean
  readonly safeActionsForKey: (canonicalBeliefKey: string) => readonly A[]
}

/**
 * Greatest controlled-invariant belief-space viability kernel over a finite candidate set
 * of RankedBelief<S> states:
 *   W_0 = { beta | B_r(beta) != empty and B_r(beta) subseteq Win(G_viable) }
 *   W_{k+1} = { beta in W_k | exists a in A, forall o plausible, beta'_o in W_k }
 */
export function computeBeliefViabilityKernel<S, A, O>(options: {
  readonly beliefs: readonly RankedBelief<S>[]
  readonly keyOf: (state: S) => string
  readonly viabilityKernel: ViabilityKernelResult
  readonly actions: readonly A[]
  readonly transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[]
  readonly candidateObservations: (beliefAfterAction: RankedBelief<S>, action?: A) => readonly O[]
  readonly obsKey: (obs: O) => string
  readonly obsCost: (state: S, obs: O, action?: A) => DiscreteCost
  readonly plausibilityCut?: DiscreteCost
  readonly maxRetainedRank?: DiscreteCost
}): BeliefViabilityKernelResult<A> {
  const cut = options.plausibilityCut ?? ZERO_COST
  if (options.maxRetainedRank !== undefined && costLt(options.maxRetainedRank, cut)) {
    throw new Error(
      `computeBeliefViabilityKernel maxRetainedRank (${costFormat(options.maxRetainedRank)}) cannot be less than plausibilityCut (${costFormat(cut)})`,
    )
  }
  const maxRetained = options.maxRetainedRank ?? costMax(finiteCost(4n), cut)
  const byKey = new Map<string, RankedBelief<S>>()
  for (const b of options.beliefs) {
    const bk = b.canonicalKey()
    if (!byKey.has(bk)) {
      byKey.set(bk, b)
    }
  }
  const sortedKeys = [...byKey.keys()].sort()
  let viable = new Set<string>()
  for (const bk of sortedKeys) {
    const b = byKey.get(bk)!
    const cutStates = b.plausibleCut(cut).states()
    if (cutStates.length > 0 && cutStates.every(s => options.viabilityKernel.isViable(options.keyOf(s)))) {
      viable.add(bk)
    }
  }

  const safeActionsMap = new Map<string, readonly A[]>()
  let iterations = 0n
  let changed = true
  while (changed) {
    changed = false
    iterations += 1n
    const nextViable = new Set<string>()
    safeActionsMap.clear()

    for (const bk of sortedKeys) {
      if (!viable.has(bk)) {
        continue
      }
      const b = byKey.get(bk)!
      const cutStates = b.plausibleCut(cut).states()
      const safeForB: A[] = []

      for (const act of options.actions) {
        const pushedRaw = b.pushForwardUnnormalized(act, options.transitions)
        if (pushedRaw.isEmpty()) {
          continue
        }
        const obsList = options.candidateObservations(pushedRaw, act)
        const uniqueObs = new Map<string, O>()
        for (const obs of obsList) {
          const ok = options.obsKey(obs)
          if (!uniqueObs.has(ok)) {
            uniqueObs.set(ok, obs)
          }
        }
        const sortedObsKeys = [...uniqueObs.keys()].sort()
        if (sortedObsKeys.length === 0) {
          continue
        }
        // Every cut-plausible state s must have a finite (s', o) continuation with
        // beta(s) + tau(s, a, s') + lambda(s', a, o) <= cut!
        let definedAll = true
        for (const s of cutStates) {
          const sRank = b.rankOf(s)
          if (!isFiniteCost(sRank)) {
            definedAll = false
            break
          }
          const outs = options.transitions(s, act)
          let hasValidContinuation = false
          for (const o of outs) {
            if (!isFiniteCost(o.transCost)) {
              continue
            }
            const transTotal = costAdd(sRank, o.transCost)
            if (!costLe(transTotal, cut)) {
              continue
            }
            for (const ok of sortedObsKeys) {
              const obs = uniqueObs.get(ok)!
              const obsC = options.obsCost(o.next, obs, act)
              if (isFiniteCost(obsC) && costLe(costAdd(transTotal, obsC), cut)) {
                hasValidContinuation = true
                break
              }
            }
            if (hasValidContinuation) {
              break
            }
          }
          if (!hasValidContinuation) {
            definedAll = false
            break
          }
        }
        if (!definedAll) {
          continue
        }
        let plausibleBranches = 0
        let allSafe = true
        for (const ok of sortedObsKeys) {
          const obs = uniqueObs.get(ok)!
          const upd = b.stepWithDiscrepancy(act, options.transitions, obs, options.obsCost, maxRetained)
          if (!isFiniteCost(upd.rawMinRank) || !costLe(upd.rawMinRank, cut)) {
            continue
          }
          plausibleBranches += 1
          const nbKey = upd.belief.canonicalKey()
          if (!viable.has(nbKey)) {
            allSafe = false
            break
          }
        }
        if (plausibleBranches > 0 && allSafe) {
          safeForB.push(act)
        }
      }

      if (safeForB.length > 0) {
        nextViable.add(bk)
        safeActionsMap.set(bk, Object.freeze(safeForB))
      } else {
        changed = true
      }
    }

    viable = nextViable
  }

  const frozenKeys: ReadonlySet<string> = new Set(viable)
  return Object.freeze({
    viableBeliefKeys: frozenKeys,
    iterations,
    isBeliefViableKey: (bk: string) => frozenKeys.has(bk),
    safeActionsForKey: (bk: string) => safeActionsMap.get(bk) ?? Object.freeze([]),
  })
}

// ---------------------------------------------------------------------------
// 5. Move 1: State Quotient q: S -> Z (Coinductive Partition-Refinement Minimal Bisimulation)
// ---------------------------------------------------------------------------

export interface QuotientContradiction<S, A> {
  readonly kind: 'goal_mismatch' | 'transition_mismatch' | 'cost_mismatch'
  readonly classId: string
  readonly stateA: S
  readonly stateB: S
  readonly action?: A
  readonly targetClassA: string
  readonly targetClassB: string
}

export interface QuotientSplitResult {
  readonly split: boolean
  readonly oldClassId: string
  readonly newClassIds: readonly string[]
  readonly classCountBefore: bigint
  readonly classCountAfter: bigint
  readonly splitsPerformed: bigint
}

export interface QuotientMergeResult {
  readonly merged: boolean
  readonly reason: 'merged' | 'same_class' | 'unknown_class' | 'behavioral_mismatch'
  readonly targetClassId: string | null
  readonly classCountAfter: bigint
}

export interface BisimulationConvergenceReport {
  readonly converged: boolean
  readonly initialClassCount: bigint
  readonly finalClassCount: bigint
  readonly splitsPerformed: bigint
  readonly mergesPerformed: bigint
  readonly maxAllowedSplits: bigint
  readonly remainingContradictions: bigint
}

export class StateQuotient<S> {
  private readonly statesByKey = new Map<string, S>()
  private readonly sortedKeys: readonly string[]
  private readonly classByKey = new Map<string, string>()
  private nextClassOrdinal = 0n
  private splitsCount = 0n
  private mergesCount = 0n

  constructor(
    states: readonly S[],
    private readonly keyOf: (state: S) => string,
    initialClassifier?: (state: S) => string,
  ) {
    for (const s of states) {
      const k = keyOf(s)
      if (!this.statesByKey.has(k)) {
        this.statesByKey.set(k, s)
      }
    }
    this.sortedKeys = Object.freeze([...this.statesByKey.keys()].sort())

    if (initialClassifier === undefined) {
      const rootClass = this.allocateClassId()
      for (const k of this.sortedKeys) {
        this.classByKey.set(k, rootClass)
      }
    } else {
      const labelToClass = new Map<string, string>()
      for (const k of this.sortedKeys) {
        const s = this.statesByKey.get(k)
        if (s === undefined) {
          continue
        }
        const label = initialClassifier(s)
        let cid = labelToClass.get(label)
        if (cid === undefined) {
          cid = this.allocateClassId()
          labelToClass.set(label, cid)
        }
        this.classByKey.set(k, cid)
      }
    }
  }

  static trivial<S>(states: readonly S[], keyOf: (state: S) => string): StateQuotient<S> {
    return new StateQuotient<S>(states, keyOf)
  }

  static fromClassifier<S>(
    states: readonly S[],
    keyOf: (state: S) => string,
    classifier: (state: S) => string,
  ): StateQuotient<S> {
    return new StateQuotient<S>(states, keyOf, classifier)
  }

  /**
   * Direct factory computing the exact unique coinductive minimal bisimulation S / ~_bisim
   * respecting (isGoal, definedActions, edgeCost) via top-down partition refinement.
   */
  static minimalBisimulation<S, A>(
    states: readonly S[],
    keyOf: (state: S) => string,
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
    edgeCost?: (state: S, action: A) => DiscreteCost,
  ): StateQuotient<S> {
    const q = StateQuotient.trivial(states, keyOf)
    q.convergeToMinimalBisimulation(actions, transition, isGoal, edgeCost)
    return q
  }

  private allocateClassId(): string {
    const id = `Q${this.nextClassOrdinal.toString()}`
    this.nextClassOrdinal += 1n
    return id
  }

  stateCount(): bigint {
    return BigInt(this.sortedKeys.length)
  }

  splitsPerformed(): bigint {
    return this.splitsCount
  }

  mergesPerformed(): bigint {
    return this.mergesCount
  }

  classOf(state: S): string {
    const cid = this.classByKey.get(this.keyOf(state))
    if (cid === undefined) {
      throw new Error(`State '${this.keyOf(state)}' is not registered in StateQuotient`)
    }
    return cid
  }

  classOfKey(key: string): string | undefined {
    return this.classByKey.get(key)
  }

  sameClass(a: S, b: S): boolean {
    return this.classOf(a) === this.classOf(b)
  }

  classIds(): readonly string[] {
    const set = new Set<string>(this.classByKey.values())
    return [...set].sort()
  }

  classCount(): bigint {
    return BigInt(this.classIds().length)
  }

  classMembers(classId: string): readonly S[] {
    const out: S[] = []
    for (const k of this.sortedKeys) {
      if (this.classByKey.get(k) === classId) {
        const s = this.statesByKey.get(k)
        if (s !== undefined) {
          out.push(s)
        }
      }
    }
    return out
  }

  clone(): StateQuotient<S> {
    const states = this.sortedKeys
      .map(k => this.statesByKey.get(k))
      .filter((s): s is S => s !== undefined)
    const copy = new StateQuotient<S>(states, this.keyOf, s => this.classOf(s))
    copy.splitsCount = this.splitsCount
    copy.mergesCount = this.mergesCount
    return copy
  }

  /** Canonical deterministic partition signature independent of internal class IDs. */
  canonicalPartitionSignature(): string {
    const groups = new Map<string, string[]>()
    for (const k of this.sortedKeys) {
      const cid = this.classByKey.get(k) ?? ''
      let list = groups.get(cid)
      if (list === undefined) {
        list = []
        groups.set(cid, list)
      }
      list.push(k)
    }
    const normalized = [...groups.values()]
      .map(members => members.sort().join(','))
      .sort()
    return normalized.join('|')
  }

  private transitionSignature<A>(
    state: S,
    act: A,
    transition: (state: S, action: A) => S | null,
    edgeCost?: (state: S, action: A) => DiscreteCost,
    classMapper: (cid: string) => string = c => c,
  ): string {
    const nxt = transition(state, act)
    if (nxt === null) {
      return 'NONE'
    }
    const tgt = classMapper(this.classOf(nxt))
    if (edgeCost === undefined) {
      return tgt
    }
    return `${tgt}@${costFormat(edgeCost(state, act))}`
  }

  /**
   * Deterministically finds the first counterexample contradicting the current quotient q:
   * goal mismatch, action transition target mismatch, or edge-cost mismatch.
   */
  findContradiction<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
    edgeCost?: (state: S, action: A) => DiscreteCost,
  ): QuotientContradiction<S, A> | null {
    for (const cid of this.classIds()) {
      const members = this.classMembers(cid)
      const first = members[0]
      if (first === undefined || members.length <= 1) {
        continue
      }
      const firstGoal = isGoal(first)
      for (let i = 1; i < members.length; i += 1) {
        const other = members[i]
        if (other === undefined) {
          continue
        }
        const otherGoal = isGoal(other)
        if (firstGoal !== otherGoal) {
          return {
            kind: 'goal_mismatch',
            classId: cid,
            stateA: first,
            stateB: other,
            targetClassA: firstGoal ? 'G1' : 'G0',
            targetClassB: otherGoal ? 'G1' : 'G0',
          }
        }
      }

      for (const act of actions) {
        const firstSig = this.transitionSignature(first, act, transition, edgeCost)
        for (let i = 1; i < members.length; i += 1) {
          const other = members[i]
          if (other === undefined) {
            continue
          }
          const otherSig = this.transitionSignature(other, act, transition, edgeCost)
          if (firstSig !== otherSig) {
            const firstNxt = transition(first, act)
            const otherNxt = transition(other, act)
            const sameTargetClass =
              firstNxt !== null && otherNxt !== null && this.classOf(firstNxt) === this.classOf(otherNxt)
            return {
              kind: sameTargetClass ? 'cost_mismatch' : 'transition_mismatch',
              classId: cid,
              stateA: first,
              stateB: other,
              action: act,
              targetClassA: firstSig,
              targetClassB: otherSig,
            }
          }
        }
      }
    }
    return null
  }

  /**
   * Move 1b (Split): strictly refines a quotient class on a verified counterexample.
   * Each successful split increases classCount by >= 1, guaranteeing <= |S| - 1 splits.
   */
  splitOnCounterexample<A>(
    witness: QuotientContradiction<S, A>,
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
    edgeCost?: (state: S, action: A) => DiscreteCost,
  ): QuotientSplitResult {
    const countBefore = this.classCount()
    const members = this.classMembers(witness.classId)
    if (members.length <= 1) {
      return {
        split: false,
        oldClassId: witness.classId,
        newClassIds: [],
        classCountBefore: countBefore,
        classCountAfter: countBefore,
        splitsPerformed: this.splitsCount,
      }
    }

    const buckets = new Map<string, string[]>()
    for (const s of members) {
      let disc: string
      if (witness.kind === 'goal_mismatch') {
        disc = isGoal(s) ? 'G1' : 'G0'
      } else {
        const act = witness.action
        disc =
          act === undefined ? 'NONE' : this.transitionSignature(s, act, transition, edgeCost)
      }
      let bucket = buckets.get(disc)
      if (bucket === undefined) {
        bucket = []
        buckets.set(disc, bucket)
      }
      bucket.push(this.keyOf(s))
    }

    if (buckets.size <= 1) {
      return {
        split: false,
        oldClassId: witness.classId,
        newClassIds: [],
        classCountBefore: countBefore,
        classCountAfter: countBefore,
        splitsPerformed: this.splitsCount,
      }
    }

    const sortedDiscs = [...buckets.keys()].sort()
    const newClassIds: string[] = []
    for (let i = 0; i < sortedDiscs.length; i += 1) {
      const disc = sortedDiscs[i]
      if (disc === undefined) {
        continue
      }
      const memberKeys = buckets.get(disc) ?? []
      const targetId = i === 0 ? witness.classId : this.allocateClassId()
      newClassIds.push(targetId)
      for (const mk of memberKeys) {
        this.classByKey.set(mk, targetId)
      }
    }

    this.splitsCount += 1n
    return {
      split: true,
      oldClassId: witness.classId,
      newClassIds,
      classCountBefore: countBefore,
      classCountAfter: this.classCount(),
      splitsPerformed: this.splitsCount,
    }
  }

  /**
   * Move 1a (Merge): collapses two classes iff every state in both classes agrees
   * on goal membership, quotient transitions, and edge costs (modulo identifying classA with classB).
   */
  mergeClasses<A>(
    classA: string,
    classB: string,
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
    edgeCost?: (state: S, action: A) => DiscreteCost,
  ): QuotientMergeResult {
    if (classA === classB) {
      return {
        merged: false,
        reason: 'same_class',
        targetClassId: classA,
        classCountAfter: this.classCount(),
      }
    }
    const membersA = this.classMembers(classA)
    const membersB = this.classMembers(classB)
    if (membersA.length === 0 || membersB.length === 0) {
      return {
        merged: false,
        reason: 'unknown_class',
        targetClassId: null,
        classCountAfter: this.classCount(),
      }
    }

    const keepClass = classA < classB ? classA : classB
    const dropClass = classA < classB ? classB : classA
    const normClass = (cid: string): string => (cid === dropClass ? keepClass : cid)

    const combined = [...membersA, ...membersB]
    const ref = combined[0]
    if (ref === undefined) {
      return {
        merged: false,
        reason: 'unknown_class',
        targetClassId: null,
        classCountAfter: this.classCount(),
      }
    }
    const refGoal = isGoal(ref)
    for (let i = 1; i < combined.length; i += 1) {
      const m = combined[i]
      if (m !== undefined && isGoal(m) !== refGoal) {
        return {
          merged: false,
          reason: 'behavioral_mismatch',
          targetClassId: null,
          classCountAfter: this.classCount(),
        }
      }
    }

    for (const act of actions) {
      const refSig = this.transitionSignature(ref, act, transition, edgeCost, normClass)
      for (let i = 1; i < combined.length; i += 1) {
        const m = combined[i]
        if (m === undefined) {
          continue
        }
        const sig = this.transitionSignature(m, act, transition, edgeCost, normClass)
        if (sig !== refSig) {
          return {
            merged: false,
            reason: 'behavioral_mismatch',
            targetClassId: null,
            classCountAfter: this.classCount(),
          }
        }
      }
    }

    for (const k of this.sortedKeys) {
      if (this.classByKey.get(k) === dropClass) {
        this.classByKey.set(k, keepClass)
      }
    }
    this.mergesCount += 1n
    return {
      merged: true,
      reason: 'merged',
      targetClassId: keepClass,
      classCountAfter: this.classCount(),
    }
  }

  /**
   * Moore top-down coinductive partition refinement.
   * Computes the exact unique greatest bisimulation S / ~_bisim respecting
   * (isGoal, definedActions, edgeCost), including coupled isomorphic cycles.
   */
  private computeCoinductiveMinimalPartition<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
    edgeCost?: (state: S, action: A) => DiscreteCost,
  ): Map<string, number> {
    // Initial partition by (isGoal, definedness + edgeCost per action)
    const partOf = new Map<string, number>()
    const initSigToId = new Map<string, number>()
    let nextId = 0

    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)!
      const parts: string[] = [isGoal(s) ? 'G1' : 'G0']
      for (let ai = 0; ai < actions.length; ai += 1) {
        const act = actions[ai]!
        const nxt = transition(s, act)
        if (nxt === null) {
          parts.push('N')
        } else if (edgeCost === undefined) {
          parts.push('D')
        } else {
          parts.push(`D@${costFormat(edgeCost(s, act))}`)
        }
      }
      const sig = parts.join('|')
      let pid = initSigToId.get(sig)
      if (pid === undefined) {
        pid = nextId
        nextId += 1
        initSigToId.set(sig, pid)
      }
      partOf.set(k, pid)
    }

    // Refine blocks top-down until fixed point (exact Moore top-down coinductive greatest fixed point)
    let blockCount = nextId
    const maxIters = this.sortedKeys.length + 1
    for (let iter = 0; iter < maxIters; iter += 1) {
      const sigToNewId = new Map<string, number>()
      const nextPart = new Map<string, number>()
      let newCount = 0

      for (const k of this.sortedKeys) {
        const s = this.statesByKey.get(k)!
        const curPid = partOf.get(k) ?? 0
        const sigParts: string[] = [String(curPid)]
        for (let ai = 0; ai < actions.length; ai += 1) {
          const act = actions[ai]!
          const nxt = transition(s, act)
          if (nxt === null) {
            sigParts.push('N')
          } else {
            const tgtPid = partOf.get(this.keyOf(nxt)) ?? -1
            if (edgeCost === undefined) {
              sigParts.push(String(tgtPid))
            } else {
              sigParts.push(`${tgtPid}@${costFormat(edgeCost(s, act))}`)
            }
          }
        }
        const fullSig = sigParts.join('|')
        let nid = sigToNewId.get(fullSig)
        if (nid === undefined) {
          nid = newCount
          newCount += 1
          sigToNewId.set(fullSig, nid)
        }
        nextPart.set(k, nid)
      }

      for (const [k, pid] of nextPart.entries()) {
        partOf.set(k, pid)
      }
      if (newCount === blockCount) {
        break
      }
      blockCount = newCount
    }

    return partOf
  }

  /**
   * Phase 1: Failure-driven CEGAR splits on verified contradictions (<= |S| - 1 per call).
   * Phase 2: Exact Moore top-down coinductive partition refinement collapsing
   * all bisimilar classes simultaneously (fixes paired 2-cycle local-merge obstruction!).
   */
  convergeToMinimalBisimulation<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
    edgeCost?: (state: S, action: A) => DiscreteCost,
  ): BisimulationConvergenceReport {
    const initialClassCount = this.classCount()
    const nStates = this.stateCount()
    const maxAllowedSplits = nStates > 0n ? nStates - 1n : 0n

    // Phase 1: Failure-driven CEGAR splits tracked per call
    let callSplits = 0n
    while (callSplits < maxAllowedSplits) {
      const contradiction = this.findContradiction(actions, transition, isGoal, edgeCost)
      if (contradiction === null) {
        break
      }
      const res = this.splitOnCounterexample(contradiction, transition, isGoal, edgeCost)
      if (!res.split) {
        break
      }
      callSplits += 1n
    }

    // Phase 2: Moore top-down coinductive greatest bisimulation coarsening
    const coinductivePart = this.computeCoinductiveMinimalPartition(
      actions,
      transition,
      isGoal,
      edgeCost,
    )
    const countBeforeCoarsen = this.classCount()
    const bisimBlockToCanonicalClass = new Map<number, string>()

    for (const k of this.sortedKeys) {
      const block = coinductivePart.get(k) ?? 0
      const curClass = this.classByKey.get(k) ?? this.allocateClassId()
      const existing = bisimBlockToCanonicalClass.get(block)
      if (existing === undefined || curClass < existing) {
        bisimBlockToCanonicalClass.set(block, curClass)
      }
    }

    for (const k of this.sortedKeys) {
      const block = coinductivePart.get(k) ?? 0
      const canonical = bisimBlockToCanonicalClass.get(block)!
      this.classByKey.set(k, canonical)
    }

    const countAfterCoarsen = this.classCount()
    const callMerges =
      countBeforeCoarsen > countAfterCoarsen ? countBeforeCoarsen - countAfterCoarsen : 0n
    this.mergesCount += callMerges

    const remaining = this.findContradiction(actions, transition, isGoal, edgeCost) === null ? 0n : 1n
    return {
      converged: remaining === 0n && callSplits <= maxAllowedSplits,
      initialClassCount,
      finalClassCount: countAfterCoarsen,
      splitsPerformed: callSplits,
      mergesPerformed: callMerges,
      maxAllowedSplits,
      remainingContradictions: remaining,
    }
  }

  /**
   * Computes the exact admissible quotient heuristic lower bound
   *   h_q(s, G) = d_Z(q(s), q(G)) <= d*(s, G)
   * over the discrete cost quantale (N u {inf}) for action-only costs actionCost(a).
   * For state-dependent edge costs edgeCost(s, a), use computeQuotientLowerBoundWithEdgeCost.
   */
  computeQuotientLowerBound<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    actionCost: (action: A) => DiscreteCost,
    isGoal: (state: S) => boolean,
  ): (state: S) => DiscreteCost {
    return this.computeQuotientLowerBoundWithEdgeCost(
      actions,
      transition,
      (_s, act) => actionCost(act),
      isGoal,
    )
  }

  /**
   * Explicit state-dependent edgeCost(s, a) overload for exact quotient lower bound h_q <= d*.
   */
  computeQuotientLowerBoundWithEdgeCost<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    edgeCost: (state: S, action: A) => DiscreteCost,
    isGoal: (state: S) => boolean,
  ): (state: S) => DiscreteCost {
    const cids = this.classIds()
    const goalClasses = new Set<string>()
    const revAdj = new Map<string, { readonly from: string; readonly cost: DiscreteCost }[]>()
    for (const cid of cids) {
      revAdj.set(cid, [])
    }

    for (const k of this.sortedKeys) {
      const s = this.statesByKey.get(k)
      if (s === undefined) {
        continue
      }
      const srcClass = this.classOf(s)
      if (isGoal(s)) {
        goalClasses.add(srcClass)
      }
      for (const act of actions) {
        const c = edgeCost(s, act)
        if (!isFiniteCost(c)) {
          continue
        }
        const nxt = transition(s, act)
        if (nxt === null) {
          continue
        }
        const dstClass = this.classOf(nxt)
        revAdj.get(dstClass)?.push({ from: srcClass, cost: c })
      }
    }

    // Reverse Dijkstra from q(G) using BinaryMinHeap computes exact h_q(z, q(G))
    const hByClass = new Map<string, DiscreteCost>()
    const heap = new BinaryMinHeap<{ readonly cid: string; readonly d: DiscreteCost }>((a, b) => {
      const cmp = costCmp(a.d, b.d)
      if (cmp !== 0) {
        return cmp
      }
      return a.cid < b.cid ? -1 : a.cid > b.cid ? 1 : 0
    })

    for (const cid of cids) {
      if (goalClasses.has(cid)) {
        hByClass.set(cid, ZERO_COST)
        heap.push({ cid, d: ZERO_COST })
      } else {
        hByClass.set(cid, INF_COST)
      }
    }

    while (!heap.isEmpty()) {
      const cur = heap.pop()
      if (cur === undefined) {
        break
      }
      const best = hByClass.get(cur.cid) ?? INF_COST
      if (costLt(best, cur.d)) {
        continue
      }
      for (const edge of revAdj.get(cur.cid) ?? []) {
        const cand = costAdd(edge.cost, cur.d)
        const prev = hByClass.get(edge.from) ?? INF_COST
        if (costLt(cand, prev)) {
          hByClass.set(edge.from, cand)
          heap.push({ cid: edge.from, d: cand })
        }
      }
    }

    return (state: S): DiscreteCost => hByClass.get(this.classOf(state)) ?? INF_COST
  }
}

// ---------------------------------------------------------------------------
// 6. Move 2: Morphism Library L subseteq Mor
//    (Kraft-Checked Prefix Codes + 2-Competitive Online Ski-Rental + Certified vs Refutable Equate)
// ---------------------------------------------------------------------------

export const KRAFT_SCALE_BITS = 32n
export const KRAFT_DENOM = 1n << KRAFT_SCALE_BITS
export const KRAFT_STOP_TOKEN = '⊥'
export const MAX_KRAFT_CODE_LENGTH_BITS = 4096n

export interface ExactBreakEvenResult {
  readonly discoveryCost: bigint
  readonly baseCost: bigint
  readonly reuseCost: bigint
  readonly uses: bigint
  readonly nonUses: bigint
  readonly bloatTaxPerNonUse: bigint
  readonly savingsPerUse: bigint
  readonly breakEvenUses: bigint | null
  readonly netSavings: bigint
  readonly profitable: boolean
}

/**
 * Exact BigInt break-even amortization check (with optional non-use corpus bloat tax):
 *   profitable <=> (cBase > cReuse) AND cDisc + (N - n) * deltaBloat < n * (cBase - cReuse)
 */
export function checkExactBreakEven(
  discoveryCost: bigint,
  baseCost: bigint,
  reuseCost: bigint,
  uses: bigint,
  nonUses: bigint = 0n,
  bloatTaxPerNonUse: bigint = 0n,
): ExactBreakEvenResult {
  if (
    discoveryCost < 0n ||
    baseCost < 0n ||
    reuseCost < 0n ||
    uses < 0n ||
    nonUses < 0n ||
    bloatTaxPerNonUse < 0n
  ) {
    throw new Error('Break-even costs and counts must be non-negative bigints')
  }
  const savingsPerUse = baseCost - reuseCost
  const totalBloatTax = nonUses * bloatTaxPerNonUse
  if (savingsPerUse <= 0n) {
    return Object.freeze({
      discoveryCost,
      baseCost,
      reuseCost,
      uses,
      nonUses,
      bloatTaxPerNonUse,
      savingsPerUse,
      breakEvenUses: null,
      netSavings: uses * savingsPerUse - discoveryCost - totalBloatTax,
      profitable: false,
    })
  }
  const effectiveOverhead = discoveryCost + totalBloatTax
  const breakEvenUses = effectiveOverhead / savingsPerUse + 1n
  const totalSavings = uses * savingsPerUse
  const netSavings = totalSavings - effectiveOverhead
  const profitable = effectiveOverhead < totalSavings
  return Object.freeze({
    discoveryCost,
    baseCost,
    reuseCost,
    uses,
    nonUses,
    bloatTaxPerNonUse,
    savingsPerUse,
    breakEvenUses,
    netSavings,
    profitable,
  })
}

export interface OnlineSkiRentalStatus {
  readonly promoted: boolean
  readonly usesObserved: bigint
  readonly nonUsesObserved: bigint
  readonly cumulativeOnlineCost: bigint
  readonly optimalOfflineCost: bigint
  readonly competitiveRatio: ExactRatio
  readonly buyThresholdUses: bigint
}

/**
 * 2-Competitive Deterministic Online Ski-Rental Amortizer for Move 2a (Compose):
 * Eliminates clairvoyant knowledge of future horizon n.
 * - While unpromoted, rents at delta = baseCost - reuseCost per macro occurrence.
 * - Promotes ("buys") deterministically once cumulative rent paid + next delta >= discoveryCost
 *   AND empirical net benefit exceeds corpus bloat tax.
 * - Guarantees onlineCost(n) <= 2 * OPT(n) for EVERY adversarial horizon n >= 1 (when bloatTax = 0).
 */
export class OnlineSkiRentalAmortizer {
  private promoted = false
  private usesObserved = 0n
  private nonUsesObserved = 0n
  private cumulativeOnlineCost = 0n
  private rentPaidBeforeBuy = 0n

  constructor(
    readonly discoveryCost: bigint,
    readonly savingsPerUse: bigint,
    readonly bloatTaxPerNonUse: bigint = 0n,
  ) {
    if (discoveryCost <= 0n || savingsPerUse <= 0n || bloatTaxPerNonUse < 0n) {
      throw new Error('OnlineSkiRentalAmortizer requires positive discoveryCost and savingsPerUse')
    }
  }

  buyThresholdUses(): bigint {
    return bigintDivCeil(this.discoveryCost, this.savingsPerUse)
  }

  observeTask(macroApplicable: boolean): OnlineSkiRentalStatus {
    if (macroApplicable) {
      this.usesObserved += 1n
      if (!this.promoted) {
        const nextRentTotal = this.rentPaidBeforeBuy + this.savingsPerUse
        const empiricalBloatAcceptable =
          this.bloatTaxPerNonUse === 0n ||
          this.usesObserved * this.savingsPerUse > this.nonUsesObserved * this.bloatTaxPerNonUse
        if (nextRentTotal >= this.discoveryCost && empiricalBloatAcceptable) {
          this.promoted = true
          this.cumulativeOnlineCost += this.discoveryCost
        } else {
          this.rentPaidBeforeBuy = nextRentTotal
          this.cumulativeOnlineCost += this.savingsPerUse
        }
      }
    } else {
      this.nonUsesObserved += 1n
      if (this.promoted) {
        this.cumulativeOnlineCost += this.bloatTaxPerNonUse
      }
    }
    return this.status()
  }

  status(): OnlineSkiRentalStatus {
    const rentAllCost = this.usesObserved * this.savingsPerUse
    const buyAtStartCost = this.discoveryCost + this.nonUsesObserved * this.bloatTaxPerNonUse
    const opt = rentAllCost < buyAtStartCost ? rentAllCost : buyAtStartCost
    const ratio = opt === 0n ? ONE_RATIO : makeRatio(this.cumulativeOnlineCost, opt)
    return Object.freeze({
      promoted: this.promoted,
      usesObserved: this.usesObserved,
      nonUsesObserved: this.nonUsesObserved,
      cumulativeOnlineCost: this.cumulativeOnlineCost,
      optimalOfflineCost: opt,
      competitiveRatio: ratio,
      buyThresholdUses: this.buyThresholdUses(),
    })
  }

  snapshot(): {
    readonly promoted: boolean
    readonly usesObserved: bigint
    readonly nonUsesObserved: bigint
    readonly cumulativeOnlineCost: bigint
    readonly rentPaidBeforeBuy: bigint
  } {
    return Object.freeze({
      promoted: this.promoted,
      usesObserved: this.usesObserved,
      nonUsesObserved: this.nonUsesObserved,
      cumulativeOnlineCost: this.cumulativeOnlineCost,
      rentPaidBeforeBuy: this.rentPaidBeforeBuy,
    })
  }

  restore(snap: {
    readonly promoted: boolean
    readonly usesObserved: bigint
    readonly nonUsesObserved: bigint
    readonly cumulativeOnlineCost: bigint
    readonly rentPaidBeforeBuy: bigint
  }): void {
    this.promoted = snap.promoted
    this.usesObserved = snap.usesObserved
    this.nonUsesObserved = snap.nonUsesObserved
    this.cumulativeOnlineCost = snap.cumulativeOnlineCost
    this.rentPaidBeforeBuy = snap.rentPaidBeforeBuy
  }

  clone(): OnlineSkiRentalAmortizer {
    const copy = new OnlineSkiRentalAmortizer(
      this.discoveryCost,
      this.savingsPerUse,
      this.bloatTaxPerNonUse,
    )
    copy.restore(this.snapshot())
    return copy
  }
}

export interface KraftVerificationReport {
  readonly valid: boolean
  readonly scaledSum: bigint
  readonly scaledDenom: bigint
  readonly exactSum: ExactRatio
  readonly entryCount: bigint
  readonly stopTokenBits?: bigint
  readonly includesStopToken?: boolean
}

export interface StreamingMacroCandidateSpec<S> {
  readonly name: string
  readonly componentNames: readonly string[]
  readonly discoveryCost: bigint
  readonly savingsPerUse: bigint
  readonly bloatTaxPerNonUse?: bigint
  readonly compressedDescriptionLength: bigint
  readonly witnessStates?: readonly S[]
}

export interface StreamingCandidateObservationResult<S, A> {
  readonly candidateName: string
  readonly status: OnlineSkiRentalStatus
  readonly promotedNow: boolean
  readonly composeResult: ComposeMacroResult<S, A> | null
}

export interface ComposeMacroSpec<S> {
  readonly name: string
  readonly componentNames: readonly string[]
  readonly discoveryCost: bigint
  readonly baseSearchCost: bigint
  readonly reuseSearchCost: bigint
  readonly uses: bigint
  readonly nonUses?: bigint
  readonly bloatTaxPerNonUse?: bigint
  readonly compressedDescriptionLength: bigint
  readonly witnessStates?: readonly S[]
}

export interface ComposeMacroResult<S, A> {
  readonly accepted: boolean
  readonly reason:
    | 'accepted'
    | 'empty_components'
    | 'unknown_component'
    | 'not_profitable'
    | 'no_dl_compression'
    | 'kraft_violation'
    | 'witness_failed'
    | 'duplicate_name'
  readonly macro: DiscreteMorphism<S, A> | null
  readonly breakEven: ExactBreakEvenResult | null
  readonly expandedDescriptionLength: bigint
  readonly kraftReport?: KraftVerificationReport
}

export interface EquateShortcutResult<S, A> {
  readonly replaced: boolean
  readonly reason: 'replaced' | 'unknown_morphism' | 'not_cheaper' | 'semantic_mismatch'
  readonly costBefore: DiscreteCost | null
  readonly costAfter: DiscreteCost | null
  readonly mismatchStateKey: string | null
  readonly updatedMorphism: DiscreteMorphism<S, A> | null
  readonly heuristicAdmissibilityPreserved?: boolean
}

export interface HypothesizedShortcut<S, A> {
  readonly id: string
  readonly targetName: string
  readonly shortcut: DiscreteMorphism<S, A>
  readonly probesVerified: bigint
  readonly invocations: bigint
  readonly baseVerifications: bigint
  readonly invalidated: boolean
  readonly counterexampleKey: string | null
}

export interface LibrarySearchResult<S, A> {
  readonly found: boolean
  readonly morphismNames: readonly string[]
  readonly primitiveSteps: readonly A[]
  readonly states: readonly S[]
  readonly executionCost: DiscreteCost
  readonly descriptionLength: bigint
  readonly expansions: bigint
  readonly hypothesesInvalidated: bigint
  readonly speculativeBaseCalls?: bigint
  readonly heuristicInvalidatedByShortcut?: boolean
}

export class MorphismLibrary<S, A> {
  private readonly entries = new Map<string, DiscreteMorphism<S, A>>()
  private readonly activePrimitiveNames = new Set<string>()
  private readonly hypotheses = new Map<string, HypothesizedShortcut<S, A>>()
  private readonly streamingCandidates = new Map<
    string,
    {
      readonly spec: StreamingMacroCandidateSpec<S>
      readonly amortizer: OnlineSkiRentalAmortizer
      promotedCommitted: boolean
    }
  >()
  private stopTokenBits = 1n
  private macroPromotions = 0n
  private shortcutReplacements = 0n
  private invalidatedHypothesesCount = 0n

  constructor(initialGenerators: readonly DiscreteMorphism<S, A>[] = []) {
    for (const gen of initialGenerators) {
      this.entries.set(gen.name, gen)
      this.activePrimitiveNames.add(gen.name)
    }
    this.ensureKraftValid()
  }

  addGenerator(morphism: DiscreteMorphism<S, A>): void {
    this.entries.set(morphism.name, morphism)
    this.activePrimitiveNames.add(morphism.name)
    this.ensureKraftValid()
  }

  stopTokenDescriptionLength(): bigint {
    return this.stopTokenBits
  }

  primitiveNames(): readonly string[] {
    return Object.freeze([...this.activePrimitiveNames].sort())
  }

  get(name: string): DiscreteMorphism<S, A> | undefined {
    return this.entries.get(name)
  }

  has(name: string): boolean {
    return this.entries.has(name)
  }

  names(): readonly string[] {
    return [...this.entries.keys()].sort()
  }

  all(): readonly DiscreteMorphism<S, A>[] {
    return this.names()
      .map(n => this.entries.get(n))
      .filter((m): m is DiscreteMorphism<S, A> => m !== undefined)
  }

  activeHypotheses(): readonly HypothesizedShortcut<S, A>[] {
    return [...this.hypotheses.values()].filter(h => !h.invalidated)
  }

  invalidatedHypotheses(): bigint {
    return this.invalidatedHypothesesCount
  }

  size(): bigint {
    return BigInt(this.entries.size)
  }

  macrosPromotedCount(): bigint {
    return this.macroPromotions
  }

  shortcutsReplacedCount(): bigint {
    return this.shortcutReplacements
  }

  clone(): MorphismLibrary<S, A> {
    const copy = new MorphismLibrary<S, A>(this.all())
    copy.activePrimitiveNames.clear()
    for (const p of this.activePrimitiveNames) {
      copy.activePrimitiveNames.add(p)
    }
    copy.stopTokenBits = this.stopTokenBits
    copy.macroPromotions = this.macroPromotions
    copy.shortcutReplacements = this.shortcutReplacements
    copy.invalidatedHypothesesCount = this.invalidatedHypothesesCount
    for (const [k, h] of this.hypotheses.entries()) {
      copy.hypotheses.set(k, { ...h })
    }
    for (const [name, rec] of this.streamingCandidates.entries()) {
      copy.streamingCandidates.set(name, {
        spec: rec.spec,
        amortizer: rec.amortizer.clone(),
        promotedCommitted: rec.promotedCommitted,
      })
    }
    copy.ensureKraftValid()
    return copy
  }

  canonicalSignature(): string {
    return `${this.all()
      .map(m => `${m.name}[c=${costFormat(m.cost)},dl=${m.descriptionLength.toString()}]`)
      .join(';')};${KRAFT_STOP_TOKEN}[dl=${this.stopTokenBits.toString()}]`
  }

  /**
   * Exact integer Kraft inequality audit over ALL active primitive operators A,
   * all promoted macros M_lib, AND the mandatory self-delimiting stop token ⊥:
   *   sum_{e in A u M_lib} 2^{W - dl(e)} + 2^{W - dl(⊥)} <= 2^W
   * Fails closed (`valid: false`) if stopTokenBits < 1n or any entry has descriptionLength < 1n.
   * Guarantees sum_{p in (A u M_lib)*} 2^{-DL_L(p)} <= 1 strictly (never diverges!).
   */
  verifyKraftInequality(): KraftVerificationReport {
    const list = this.all()
    let hasInvalidDl =
      typeof this.stopTokenBits !== 'bigint' ||
      this.stopTokenBits < 1n ||
      this.stopTokenBits > MAX_KRAFT_CODE_LENGTH_BITS
    const stopDl = hasInvalidDl ? 1n : this.stopTokenBits
    let scaledSum = stopDl >= KRAFT_SCALE_BITS ? 1n : KRAFT_DENOM >> stopDl
    let maxDl = stopDl

    for (const m of list) {
      const invalidEntry =
        typeof m.descriptionLength !== 'bigint' ||
        m.descriptionLength < 1n ||
        m.descriptionLength > MAX_KRAFT_CODE_LENGTH_BITS
      if (invalidEntry) {
        hasInvalidDl = true
      }
      const dl = invalidEntry ? 1n : m.descriptionLength
      if (dl > maxDl) {
        maxDl = dl
      }
      const term = dl >= KRAFT_SCALE_BITS ? 1n : KRAFT_DENOM >> dl
      scaledSum += term
    }
    const commonDen = 1n << maxDl
    let exactNum = 1n << (maxDl - stopDl)
    for (const m of list) {
      const invalidEntry =
        typeof m.descriptionLength !== 'bigint' ||
        m.descriptionLength < 1n ||
        m.descriptionLength > MAX_KRAFT_CODE_LENGTH_BITS
      const dl = invalidEntry ? 1n : m.descriptionLength
      exactNum += 1n << (maxDl - dl)
    }
    const exactSum = makeRatio(exactNum, commonDen)
    return Object.freeze({
      valid: !hasInvalidDl && ratioLe(exactSum, ONE_RATIO),
      scaledSum,
      scaledDenom: KRAFT_DENOM,
      exactSum,
      entryCount: BigInt(list.length),
      stopTokenBits: this.stopTokenBits,
      includesStopToken: true,
    })
  }

  /**
   * Deterministically reallocates prefix-free integer code lengths including the
   * mandatory stop token ⊥ so sum_{e in A u M_lib} 2^{-dl(e)} + 2^{-dl(⊥)} <= 1.
   */
  private ensureKraftValid(): void {
    // First normalize any invalid (< 1n or > MAX_KRAFT_CODE_LENGTH_BITS) code lengths fail-closed to 1n
    if (
      typeof this.stopTokenBits !== 'bigint' ||
      this.stopTokenBits < 1n ||
      this.stopTokenBits > MAX_KRAFT_CODE_LENGTH_BITS
    ) {
      this.stopTokenBits = 1n
    }
    for (const m of this.all()) {
      if (
        typeof m.descriptionLength !== 'bigint' ||
        m.descriptionLength < 1n ||
        m.descriptionLength > MAX_KRAFT_CODE_LENGTH_BITS
      ) {
        this.entries.set(
          m.name,
          Object.freeze({
            ...m,
            descriptionLength: 1n,
          }),
        )
      }
    }
    const check = this.verifyKraftInequality()
    if (check.valid) {
      return
    }
    const list = this.all()
    // First check if entries alone sum strictly < 1 so lifting stopTokenBits suffices without inflating entries
    let maxEntryDl = 1n
    for (const m of list) {
      const dl = m.descriptionLength < 1n ? 1n : m.descriptionLength
      if (dl > maxEntryDl) {
        maxEntryDl = dl
      }
    }
    const entryDen = 1n << maxEntryDl
    let entryNum = 0n
    for (const m of list) {
      const dl = m.descriptionLength < 1n ? 1n : m.descriptionLength
      entryNum += 1n << (maxEntryDl - dl)
    }
    if (entryNum < entryDen) {
      const slack = makeRatio(entryDen - entryNum, entryDen)
      // Find smallest stopBits >= 1n such that 2^{-stopBits} <= slack (i.e. slack.num * 2^{stopBits} >= slack.den)
      let stopBits = 1n
      const maxStopBits = maxEntryDl + 1n
      while (slack.num * (1n << stopBits) < slack.den && stopBits < maxStopBits) {
        stopBits += 1n
      }
      this.stopTokenBits = stopBits
      if (this.verifyKraftInequality().valid) {
        return
      }
    }

    // Otherwise lift lengths using total symbol count |A u M_lib| + 1 (including stop token ⊥)
    const totalSymbols = BigInt(list.length) + 1n
    const uniformMinBits = totalSymbols <= 1n ? 1n : bigintIntLog2Ceil(totalSymbols)
    this.stopTokenBits = uniformMinBits
    for (const m of list) {
      const nextDl = m.descriptionLength < uniformMinBits ? uniformMinBits : m.descriptionLength
      if (nextDl !== m.descriptionLength) {
        this.entries.set(
          m.name,
          Object.freeze({
            ...m,
            descriptionLength: nextDl,
          }),
        )
      }
    }
    if (!this.verifyKraftInequality().valid) {
      this.stopTokenBits = uniformMinBits
      for (const m of list) {
        this.entries.set(
          m.name,
          Object.freeze({
            ...m,
            descriptionLength: uniformMinBits,
          }),
        )
      }
    }
  }

  /**
   * Registers a candidate macro for true streaming arrival-order Online Ski-Rental amortization.
   */
  registerMacroCandidate(spec: StreamingMacroCandidateSpec<S>): void {
    const amortizer = new OnlineSkiRentalAmortizer(
      spec.discoveryCost,
      spec.savingsPerUse,
      spec.bloatTaxPerNonUse ?? 0n,
    )
    this.streamingCandidates.set(spec.name, {
      spec,
      amortizer,
      promotedCommitted: false,
    })
  }

  /**
   * Feeds one arriving task's applicability bit into the candidate's live OnlineSkiRentalAmortizer.
   * Promotes the macro immediately upon crossing the 2-competitive buy threshold (checking Kraft,
   * witnesses, and strict DL compression).
   */
  observeCandidateUsage(
    candidateName: string,
    applicable: boolean,
  ): StreamingCandidateObservationResult<S, A> {
    const rec = this.streamingCandidates.get(candidateName)
    if (rec === undefined) {
      throw new Error(`Unknown streaming macro candidate '${candidateName}'`)
    }
    const wasPromoted = rec.amortizer.status().promoted
    const amortSnap = rec.amortizer.snapshot()
    let status = rec.amortizer.observeTask(applicable)
    let composeResult: ComposeMacroResult<S, A> | null = null
    let promotedNow = false

    if (!wasPromoted && status.promoted && !rec.promotedCommitted) {
      const spec = rec.spec
      const uses = status.usesObserved
      const nonUses = status.nonUsesObserved
      const bloatTax = spec.bloatTaxPerNonUse ?? 0n
      // At exact Ski-Rental buy step, cumulative rent + next savings >= discoveryCost;
      // install via composeMacro using exact amortized accounting when profitable or exact buy point
      const effectiveUses =
        uses * spec.savingsPerUse > spec.discoveryCost + nonUses * bloatTax
          ? uses
          : (spec.discoveryCost + nonUses * bloatTax) / spec.savingsPerUse + 1n
      composeResult = this.composeMacro({
        name: spec.name,
        componentNames: spec.componentNames,
        discoveryCost: spec.discoveryCost,
        baseSearchCost: spec.savingsPerUse + 1n,
        reuseSearchCost: 1n,
        uses: effectiveUses,
        nonUses,
        bloatTaxPerNonUse: bloatTax,
        compressedDescriptionLength: spec.compressedDescriptionLength,
        witnessStates: spec.witnessStates,
      })
      if (composeResult.accepted) {
        rec.promotedCommitted = true
        promotedNow = true
      } else {
        // Roll back amortizer state when composeMacro rejects installation so promoted never desyncs
        rec.amortizer.restore(amortSnap)
        status = rec.amortizer.status()
      }
    }

    return Object.freeze({
      candidateName,
      status,
      promotedNow,
      composeResult,
    })
  }

  /**
   * Checks whether replacing or adding a cheaper shortcut preserves admissibility/consistency
   * h(u) <= shortcut.cost + h(v) across all provided domain states.
   */
  checkShortcutHeuristicAdmissibility(
    shortcut: DiscreteMorphism<S, A>,
    domainStates: readonly S[],
    heuristic: (state: S) => DiscreteCost,
  ): {
    readonly admissible: boolean
    readonly violatedState: S | null
  } {
    for (const s of domainStates) {
      const nxt = shortcut.apply(s)
      if (nxt === null) {
        continue
      }
      const hu = heuristic(s)
      const hv = heuristic(nxt)
      if (!costLe(hu, costAdd(shortcut.cost, hv))) {
        return Object.freeze({ admissible: false, violatedState: s })
      }
    }
    return Object.freeze({ admissible: true, violatedState: null })
  }

  /**
   * Move 2a (Compose): promotes m = f_k o ... o f_1 into L iff:
   *   1. exact BigInt break-even (including optional corpus bloat tax) holds,
   *   2. compressedDescriptionLength < sum DL(f_i),
   *   3. m executes validly on every provided witness state, and
   *   4. prefix-free Kraft inequality with stop token ⊥ holds.
   */
  composeMacro(spec: ComposeMacroSpec<S>): ComposeMacroResult<S, A> {
    if (this.entries.has(spec.name)) {
      return {
        accepted: false,
        reason: 'duplicate_name',
        macro: null,
        breakEven: null,
        expandedDescriptionLength: 0n,
      }
    }
    if (spec.componentNames.length < 2) {
      return {
        accepted: false,
        reason: 'empty_components',
        macro: null,
        breakEven: null,
        expandedDescriptionLength: 0n,
      }
    }

    const components: DiscreteMorphism<S, A>[] = []
    let expandedDL = 0n
    for (const cName of spec.componentNames) {
      const comp = this.entries.get(cName)
      if (comp === undefined) {
        return {
          accepted: false,
          reason: 'unknown_component',
          macro: null,
          breakEven: null,
          expandedDescriptionLength: 0n,
        }
      }
      components.push(comp)
      expandedDL += comp.descriptionLength
    }

    const breakEven = checkExactBreakEven(
      spec.discoveryCost,
      spec.baseSearchCost,
      spec.reuseSearchCost,
      spec.uses,
      spec.nonUses ?? 0n,
      spec.bloatTaxPerNonUse ?? 0n,
    )
    if (!breakEven.profitable) {
      return {
        accepted: false,
        reason: 'not_profitable',
        macro: null,
        breakEven,
        expandedDescriptionLength: expandedDL,
      }
    }

    if (spec.compressedDescriptionLength < 1n || spec.compressedDescriptionLength >= expandedDL) {
      return {
        accepted: false,
        reason: 'no_dl_compression',
        macro: null,
        breakEven,
        expandedDescriptionLength: expandedDL,
      }
    }

    let composed = components[0]!
    for (let i = 1; i < components.length; i += 1) {
      const next = components[i]
      if (next !== undefined) {
        composed = composeMorphisms(composed, next)
      }
    }

    if (spec.witnessStates !== undefined) {
      for (const ws of spec.witnessStates) {
        if (composed.apply(ws) === null) {
          return {
            accepted: false,
            reason: 'witness_failed',
            macro: null,
            breakEven,
            expandedDescriptionLength: expandedDL,
          }
        }
      }
    }

    // Snapshot entries + stopTokenBits in case Kraft reallocation fails to keep strict DL compression
    const snapshot = new Map(this.entries)
    const prevStopBits = this.stopTokenBits
    const macro: DiscreteMorphism<S, A> = Object.freeze({
      id: spec.name,
      name: spec.name,
      steps: composed.steps,
      cost: composed.cost,
      descriptionLength: spec.compressedDescriptionLength,
      apply: composed.apply,
    })

    this.entries.set(macro.name, macro)
    this.ensureKraftValid()

    const finalMacro = this.entries.get(macro.name)!
    let recomputedExpanded = 0n
    for (const cName of spec.componentNames) {
      recomputedExpanded += this.entries.get(cName)?.descriptionLength ?? 0n
    }
    const kraftReport = this.verifyKraftInequality()

    if (!kraftReport.valid) {
      this.entries.clear()
      for (const [k, v] of snapshot.entries()) {
        this.entries.set(k, v)
      }
      this.stopTokenBits = prevStopBits
      return {
        accepted: false,
        reason: 'kraft_violation',
        macro: null,
        breakEven,
        expandedDescriptionLength: recomputedExpanded,
        kraftReport,
      }
    }

    if (finalMacro.descriptionLength >= recomputedExpanded) {
      this.entries.clear()
      for (const [k, v] of snapshot.entries()) {
        this.entries.set(k, v)
      }
      this.stopTokenBits = prevStopBits
      return {
        accepted: false,
        reason: 'no_dl_compression',
        macro: null,
        breakEven,
        expandedDescriptionLength: recomputedExpanded,
        kraftReport,
      }
    }

    this.macroPromotions += 1n
    return {
      accepted: true,
      reason: 'accepted',
      macro: finalMacro,
      breakEven,
      expandedDescriptionLength: recomputedExpanded,
      kraftReport,
    }
  }

  /**
   * Move 2b-Certified (Certified Equate): replaces an existing morphism in L with a
   * semantically equivalent lower-cost morphism, verified exhaustively across domainStates
   * and optionally checked for heuristic admissibility preservation.
   */
  equateCertifiedShortcut(
    existingName: string,
    fasterMorphism: DiscreteMorphism<S, A>,
    domainStates: readonly S[],
    keyOf: (state: S) => string,
    heuristic?: (state: S) => DiscreteCost,
  ): EquateShortcutResult<S, A> {
    const existing = this.entries.get(existingName)
    if (existing === undefined) {
      return {
        replaced: false,
        reason: 'unknown_morphism',
        costBefore: null,
        costAfter: null,
        mismatchStateKey: null,
        updatedMorphism: null,
      }
    }

    if (!costLt(fasterMorphism.cost, existing.cost)) {
      return {
        replaced: false,
        reason: 'not_cheaper',
        costBefore: existing.cost,
        costAfter: fasterMorphism.cost,
        mismatchStateKey: null,
        updatedMorphism: null,
      }
    }

    for (const s of domainStates) {
      const outOld = existing.apply(s)
      const outNew = fasterMorphism.apply(s)
      const sameOutcome =
        (outOld === null && outNew === null) ||
        (outOld !== null && outNew !== null && keyOf(outOld) === keyOf(outNew))
      if (!sameOutcome) {
        return {
          replaced: false,
          reason: 'semantic_mismatch',
          costBefore: existing.cost,
          costAfter: fasterMorphism.cost,
          mismatchStateKey: keyOf(s),
          updatedMorphism: null,
        }
      }
    }

    const installed: DiscreteMorphism<S, A> = Object.freeze({
      id: existing.id,
      name: existingName,
      steps: fasterMorphism.steps,
      cost: fasterMorphism.cost,
      descriptionLength: existing.descriptionLength,
      apply: fasterMorphism.apply,
    })

    const heuristicOk =
      heuristic !== undefined
        ? this.checkShortcutHeuristicAdmissibility(installed, domainStates, heuristic).admissible
        : undefined

    this.entries.set(existingName, installed)
    this.ensureKraftValid()
    this.shortcutReplacements += 1n
    return {
      replaced: true,
      reason: 'replaced',
      costBefore: existing.cost,
      costAfter: installed.cost,
      mismatchStateKey: null,
      updatedMorphism: this.entries.get(existingName) ?? installed,
      ...(heuristicOk !== undefined ? { heuristicAdmissibilityPreserved: heuristicOk } : {}),
    }
  }

  /** Backwards-compatible alias for Certified Equate. */
  equateShortcut(
    existingName: string,
    fasterMorphism: DiscreteMorphism<S, A>,
    domainStates: readonly S[],
    keyOf: (state: S) => string,
    heuristic?: (state: S) => DiscreteCost,
  ): EquateShortcutResult<S, A> {
    return this.equateCertifiedShortcut(existingName, fasterMorphism, domainStates, keyOf, heuristic)
  }

  /**
   * Move 2b-Refutable (Hypothesized Equate): probe-inferred priority hint that NEVER deletes
   * or overwrites the underlying primitive operator, and invalidates immediately upon the first
   * verified runtime counterexample state where shortcut(s) != existing(s).
   */
  proposeHypothesizedShortcut(
    existingName: string,
    fasterMorphism: DiscreteMorphism<S, A>,
    probeStates: readonly S[],
    keyOf: (state: S) => string,
    chargeProbe?: () => boolean,
  ): {
    readonly accepted: boolean
    readonly reason: 'accepted' | 'unknown_morphism' | 'not_cheaper' | 'probe_mismatch' | 'budget_exhausted'
    readonly hypothesis: HypothesizedShortcut<S, A> | null
    readonly probesChecked: bigint
  } {
    const existing = this.entries.get(existingName)
    if (existing === undefined) {
      return { accepted: false, reason: 'unknown_morphism', hypothesis: null, probesChecked: 0n }
    }
    if (!costLt(fasterMorphism.cost, existing.cost)) {
      return { accepted: false, reason: 'not_cheaper', hypothesis: null, probesChecked: 0n }
    }

    let probesChecked = 0n
    for (const s of probeStates) {
      if (chargeProbe !== undefined && !chargeProbe()) {
        return { accepted: false, reason: 'budget_exhausted', hypothesis: null, probesChecked }
      }
      probesChecked += 1n
      const outOld = existing.apply(s)
      const outNew = fasterMorphism.apply(s)
      const sameOutcome =
        (outOld === null && outNew === null) ||
        (outOld !== null && outNew !== null && keyOf(outOld) === keyOf(outNew))
      if (!sameOutcome) {
        return { accepted: false, reason: 'probe_mismatch', hypothesis: null, probesChecked }
      }
    }

    const hypId = `hyp:${existingName}->${fasterMorphism.name}`
    const hypothesis: HypothesizedShortcut<S, A> = {
      id: hypId,
      targetName: existingName,
      shortcut: fasterMorphism,
      probesVerified: probesChecked,
      invocations: 0n,
      baseVerifications: 0n,
      invalidated: false,
      counterexampleKey: null,
    }
    this.hypotheses.set(hypId, hypothesis)
    return { accepted: true, reason: 'accepted', hypothesis, probesChecked }
  }

  /**
   * Honest speculative execution for Refutable Equate:
   * - Does NOT run `base` for free on every step!
   * - Runs `hyp.shortcut` speculatively (charging only `hyp.shortcut.cost` + `chargeStep`).
   * - Validates against `base` ONLY on deterministic logarithmic probes (powers of 2: 1, 2, 4, 8, ...),
   *   on shortcut failure (`outHyp === null`), or when `options.verifyNow === true`, charging BOTH
   *   `chargeStep` and `base.cost` honestly whenever `base` runs!
   * - Immediately invalidates the hypothesis and falls back to `base` upon any mismatch.
   */
  applyWithHypothesisCheck(
    morphismName: string,
    state: S,
    keyOf: (state: S) => string,
    options: {
      readonly verifyNow?: boolean
      readonly chargeStep?: () => boolean
    } = {},
  ): {
    readonly morphismUsed: DiscreteMorphism<S, A> | null
    readonly nextState: S | null
    readonly invalidatedNow: boolean
    readonly baseRan: boolean
    readonly speculative: boolean
    readonly hypothesisId: string | null
    /** Plan execution cost of `morphismUsed` (never polluted by search-time probe verification cost). */
    readonly effectiveCost: DiscreteCost
    /** Separate search-time verification cost incurred whenever `base` ran alongside a shortcut probe. */
    readonly probeVerificationCost: DiscreteCost
  } {
    const base = this.entries.get(morphismName)
    if (base === undefined) {
      return {
        morphismUsed: null,
        nextState: null,
        invalidatedNow: false,
        baseRan: false,
        speculative: false,
        hypothesisId: null,
        effectiveCost: INF_COST,
        probeVerificationCost: ZERO_COST,
      }
    }
    for (const [hid, hyp] of this.hypotheses.entries()) {
      if (hyp.targetName !== morphismName || hyp.invalidated) {
        continue
      }
      const nextInvocations = hyp.invocations + 1n
      const outHyp = hyp.shortcut.apply(state)
      const isLogarithmicProbe = (nextInvocations & (nextInvocations - 1n)) === 0n
      const shouldVerify = options.verifyNow === true || outHyp === null || isLogarithmicProbe

      if (!shouldVerify) {
        this.hypotheses.set(hid, {
          ...hyp,
          invocations: nextInvocations,
        })
        return {
          morphismUsed: hyp.shortcut,
          nextState: outHyp,
          invalidatedNow: false,
          baseRan: false,
          speculative: true,
          hypothesisId: hid,
          effectiveCost: hyp.shortcut.cost,
          probeVerificationCost: ZERO_COST,
        }
      }

      // Honest probe/failure verification: charge budget step and report verification work separately!
      if (options.chargeStep !== undefined && !options.chargeStep()) {
        this.hypotheses.set(hid, {
          ...hyp,
          invocations: nextInvocations,
        })
        return {
          morphismUsed: hyp.shortcut,
          nextState: outHyp,
          invalidatedNow: false,
          baseRan: false,
          speculative: true,
          hypothesisId: hid,
          effectiveCost: hyp.shortcut.cost,
          probeVerificationCost: ZERO_COST,
        }
      }

      const outBase = base.apply(state)
      const sameOutcome =
        (outBase === null && outHyp === null) ||
        (outBase !== null && outHyp !== null && keyOf(outBase) === keyOf(outHyp))
      if (sameOutcome) {
        this.hypotheses.set(hid, {
          ...hyp,
          invocations: nextInvocations,
          baseVerifications: hyp.baseVerifications + 1n,
        })
        return {
          morphismUsed: hyp.shortcut,
          nextState: outHyp,
          invalidatedNow: false,
          baseRan: true,
          speculative: false,
          hypothesisId: hid,
          effectiveCost: hyp.shortcut.cost,
          probeVerificationCost: base.cost,
        }
      }

      this.hypotheses.set(hid, {
        ...hyp,
        invocations: nextInvocations,
        baseVerifications: hyp.baseVerifications + 1n,
        invalidated: true,
        counterexampleKey: keyOf(state),
      })
      this.invalidatedHypothesesCount += 1n
      return {
        morphismUsed: base,
        nextState: outBase,
        invalidatedNow: true,
        baseRan: true,
        speculative: false,
        hypothesisId: hid,
        effectiveCost: base.cost,
        probeVerificationCost: hyp.shortcut.cost,
      }
    }

    return {
      morphismUsed: base,
      nextState: base.apply(state),
      invalidatedNow: false,
      baseRan: true,
      speculative: false,
      hypothesisId: null,
      effectiveCost: base.cost,
      probeVerificationCost: ZERO_COST,
    }
  }

  /**
   * Reactive verification for a previously speculative shortcut edge (used when a speculative
   * branch hits a dead end or fails downstream validation). Charges `chargeStep` and `base.cost`
   * honestly, invalidating the hypothesis on mismatch and returning the true `base` outcome.
   */
  verifySpeculativeOutcome(
    morphismName: string,
    parentState: S,
    speculativeNext: S | null,
    keyOf: (state: S) => string,
    chargeStep?: () => boolean,
  ): {
    readonly matched: boolean
    readonly invalidatedNow: boolean
    readonly baseMorphism: DiscreteMorphism<S, A> | null
    readonly baseNextState: S | null
    readonly verificationCost: DiscreteCost
  } {
    const base = this.entries.get(morphismName)
    if (base === undefined) {
      return {
        matched: false,
        invalidatedNow: false,
        baseMorphism: null,
        baseNextState: null,
        verificationCost: ZERO_COST,
      }
    }
    if (chargeStep !== undefined && !chargeStep()) {
      return {
        matched: false,
        invalidatedNow: false,
        baseMorphism: base,
        baseNextState: null,
        verificationCost: ZERO_COST,
      }
    }
    const outBase = base.apply(parentState)
    const matched =
      (outBase === null && speculativeNext === null) ||
      (outBase !== null && speculativeNext !== null && keyOf(outBase) === keyOf(speculativeNext))
    let invalidatedNow = false
    if (!matched) {
      for (const [hid, hyp] of this.hypotheses.entries()) {
        if (hyp.targetName === morphismName && !hyp.invalidated) {
          this.hypotheses.set(hid, {
            ...hyp,
            baseVerifications: hyp.baseVerifications + 1n,
            invalidated: true,
            counterexampleKey: keyOf(parentState),
          })
          this.invalidatedHypothesesCount += 1n
          invalidatedNow = true
        }
      }
    }
    return {
      matched,
      invalidatedNow,
      baseMorphism: base,
      baseNextState: outBase,
      verificationCost: base.cost,
    }
  }

  /**
   * Unit-pure Execution-Cost A* / Dijkstra search (priority = g_exec + h_q, strictly in DiscreteCost units).
   * - Zero mixing of DL_L bits with execution-cost heuristic h_q.
   * - Charges `usedMor.descriptionLength` on every edge plus stop token `⊥` in returned `descriptionLength`.
   * - Verifies heuristic admissibility `h(u) <= usedMor.cost + h(v)` when shortcuts apply; falls back
   *   to exact Dijkstra (`h = 0`) if a cheaper shortcut invalidates the supplied heuristic.
   * - Reactively refutes speculative shortcut dead-ends by running and billing `base`.
   */
  searchByExecCost(
    start: S,
    isGoal: (state: S) => boolean,
    keyOf: (state: S) => string,
    options: {
      readonly heuristic?: (state: S) => DiscreteCost
      readonly maxExpansions?: bigint
      readonly chargeStep?: () => boolean
    } = {},
  ): LibrarySearchResult<S, A> {
    const rawHeuristic = options.heuristic ?? (() => ZERO_COST)
    let heuristicValid = true
    const evalHeuristic = (s: S): DiscreteCost => (heuristicValid ? rawHeuristic(s) : ZERO_COST)
    const maxExpansions = options.maxExpansions ?? 10_000n

    if (isGoal(start)) {
      return {
        found: true,
        morphismNames: [],
        primitiveSteps: [],
        states: [start],
        executionCost: ZERO_COST,
        descriptionLength: this.stopTokenBits,
        expansions: 0n,
        hypothesesInvalidated: 0n,
        speculativeBaseCalls: 0n,
        heuristicInvalidatedByShortcut: false,
      }
    }

    interface SpeculativeRecord {
      readonly parentState: S
      readonly baseMorphismName: string
      readonly speculativeNext: S | null
    }

    interface SpeculativeTransitionEntry {
      readonly parentState: S
      readonly parentKey: string
      readonly baseMorphismName: string
      readonly baseCost: DiscreteCost
      readonly baseDl: bigint
      readonly speculativeNext: S | null
      readonly parentExecCost: DiscreteCost
      readonly parentDl: bigint
      readonly parentMorNames: readonly string[]
      readonly parentSteps: readonly A[]
      readonly parentPathStates: readonly S[]
      readonly parentSpecChain: readonly SpeculativeRecord[]
      verified: boolean
    }

    interface SpeculativeOrigin {
      readonly parentState: S
      readonly baseMorphismName: string
      readonly parentExecCost: DiscreteCost
      readonly parentDl: bigint
      readonly parentMorNames: readonly string[]
      readonly parentSteps: readonly A[]
      readonly parentPathStates: readonly S[]
      readonly parentSpecChain: readonly SpeculativeRecord[]
    }

    interface ExecNode {
      readonly state: S
      readonly key: string
      readonly execCost: DiscreteCost
      readonly fCost: DiscreteCost
      readonly dl: bigint
      readonly morNames: readonly string[]
      readonly steps: readonly A[]
      readonly pathStates: readonly S[]
      readonly speculativeOrigin?: SpeculativeOrigin
      readonly speculativeChain: readonly SpeculativeRecord[]
    }

    const startKey = keyOf(start)
    const bestExec = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
    const closed = new Set<string>()
    const generators = this.all()

    let stepBudgetExhausted = false
    const meteredChargeStep =
      options.chargeStep !== undefined
        ? (): boolean => {
            const ok = options.chargeStep!()
            if (!ok) {
              stepBudgetExhausted = true
            }
            return ok
          }
        : undefined

    const compareExecNodes = (a: ExecNode, b: ExecNode): number => {
      const cmpF = costCmp(a.fCost, b.fCost)
      if (cmpF !== 0) {
        return cmpF
      }
      const cmpG = costCmp(b.execCost, a.execCost)
      if (cmpG !== 0) {
        return cmpG
      }
      if (a.dl !== b.dl) {
        return a.dl < b.dl ? -1 : 1
      }
      return a.key < b.key ? -1 : a.key > b.key ? 1 : 0
    }

    const open = new BinaryMinHeap<ExecNode>(compareExecNodes)

    open.push({
      state: start,
      key: startKey,
      execCost: ZERO_COST,
      fCost: evalHeuristic(start),
      dl: 0n,
      morNames: [],
      steps: [],
      pathStates: [start],
      speculativeChain: [],
    })

    let expansions = 0n
    let localInvalidations = 0n
    let baseCalls = 0n
    const speculativeTransitions: SpeculativeTransitionEntry[] = []
    const verifiedSpecCache = new Map<
      string,
      ReturnType<MorphismLibrary<S, A>['verifySpeculativeOutcome']>
    >()
    let hallucinatedGoal = false

    const verifyCached = (
      baseMorphismName: string,
      parentState: S,
      speculativeNext: S | null,
    ): ReturnType<MorphismLibrary<S, A>['verifySpeculativeOutcome']> | null => {
      const pairKey = `${baseMorphismName}\u001f${keyOf(parentState)}`
      const existing = verifiedSpecCache.get(pairKey)
      if (existing !== undefined) {
        return existing
      }
      const check = this.verifySpeculativeOutcome(
        baseMorphismName,
        parentState,
        speculativeNext,
        keyOf,
        meteredChargeStep,
      )
      if (stepBudgetExhausted) {
        return null
      }
      baseCalls += 1n
      if (check.invalidatedNow) {
        localInvalidations += 1n
      }
      verifiedSpecCache.set(pairKey, check)
      return check
    }

    while (!open.isEmpty()) {
      const cur = open.pop()
      if (cur === undefined) {
        continue
      }
      const bestKnown = bestExec.get(cur.key)
      if (bestKnown !== undefined && costLt(bestKnown, cur.execCost)) {
        continue
      }
      if (closed.has(cur.key)) {
        continue
      }
      if (isGoal(cur.state)) {
        // Certify every unverified speculative step along the goal path before returning found: true!
        let pathCertified = true
        for (const stepRec of cur.speculativeChain) {
          const check = verifyCached(
            stepRec.baseMorphismName,
            stepRec.parentState,
            stepRec.speculativeNext,
          )
          if (check === null || stepBudgetExhausted) {
            pathCertified = false
            break
          }
          if (!check.matched) {
            pathCertified = false
            hallucinatedGoal = true
            break
          }
        }
        if (stepBudgetExhausted) {
          break
        }
        if (!pathCertified) {
          break
        }

        // Optimality guard: before returning a goal at cost G, verify every unverified speculative
        // transition whose lower bound parentExecCost + base.cost < G so broken shortcuts never hide
        // strictly cheaper true base paths behind a high-cost non-speculative detour!
        let recoveredBetterPath = false
        for (const tr of speculativeTransitions) {
          if (tr.verified) {
            continue
          }
          const lowerBound = costAdd(tr.parentExecCost, tr.baseCost)
          if (!costLt(lowerBound, cur.execCost)) {
            continue
          }
          const check = verifyCached(tr.baseMorphismName, tr.parentState, tr.speculativeNext)
          if (check === null || stepBudgetExhausted) {
            break
          }
          tr.verified = true
          if (!check.matched && check.baseMorphism !== null && check.baseNextState !== null) {
            const trueNxt = check.baseNextState
            const trueKey = keyOf(trueNxt)
            const recoveredExec = costAdd(tr.parentExecCost, check.baseMorphism.cost)
            if (costLt(recoveredExec, cur.execCost)) {
              const prev = bestExec.get(trueKey)
              if (prev === undefined || costLt(recoveredExec, prev)) {
                bestExec.set(trueKey, recoveredExec)
                closed.delete(trueKey)
                open.push({
                  state: trueNxt,
                  key: trueKey,
                  execCost: recoveredExec,
                  fCost: costAdd(recoveredExec, evalHeuristic(trueNxt)),
                  dl: tr.parentDl + check.baseMorphism.descriptionLength,
                  morNames: [...tr.parentMorNames, check.baseMorphism.name],
                  steps: [...tr.parentSteps, ...check.baseMorphism.steps],
                  pathStates: [...tr.parentPathStates, trueNxt],
                  speculativeChain: tr.parentSpecChain,
                })
                recoveredBetterPath = true
              }
            }
          }
        }
        if (stepBudgetExhausted) {
          break
        }
        if (recoveredBetterPath) {
          // Keep this certified goal in open at exact cost G while exploring recovered lower-cost paths!
          open.push({
            ...cur,
            fCost: cur.execCost,
            speculativeChain: [],
          })
          continue
        }

        // Unexpanded-shortcut admissibility guard: if active shortcuts exist while an unexpanded
        // queued node still has g < G under a base-derived heuristic, that node could reach the
        // goal strictly cheaper via a hidden shortcut downstream. Switch cleanly to Dijkstra order!
        if (heuristicValid && options.heuristic !== undefined && this.activeHypotheses().length > 0) {
          const hasCheaperUnexpanded = open.values().some(node => {
            if (closed.has(node.key)) {
              return false
            }
            const bk = bestExec.get(node.key)
            if (bk !== undefined && costLt(bk, node.execCost)) {
              return false
            }
            return costLt(node.execCost, cur.execCost)
          })
          if (hasCheaperUnexpanded) {
            heuristicValid = false
            const rebuilt: ExecNode[] = []
            while (!open.isEmpty()) {
              const queued = open.pop()
              if (queued !== undefined) {
                rebuilt.push({ ...queued, fCost: queued.execCost })
              }
            }
            for (const queued of rebuilt) {
              open.push(queued)
            }
            open.push({
              ...cur,
              fCost: cur.execCost,
              speculativeChain: [],
            })
            continue
          }
        }

        return {
          found: true,
          morphismNames: cur.morNames,
          primitiveSteps: cur.steps,
          states: cur.pathStates,
          executionCost: cur.execCost,
          descriptionLength: cur.dl + this.stopTokenBits,
          expansions,
          hypothesesInvalidated: localInvalidations,
          speculativeBaseCalls: baseCalls,
          heuristicInvalidatedByShortcut: !heuristicValid,
        }
      }

      if (expansions >= maxExpansions) {
        break
      }
      if (meteredChargeStep !== undefined && !meteredChargeStep()) {
        break
      }
      closed.add(cur.key)
      expansions += 1n

      let generatedValidSuccessor = false
      for (const mor of generators) {
        if (stepBudgetExhausted) {
          break
        }
        const applied = this.applyWithHypothesisCheck(mor.name, cur.state, keyOf, {
          chargeStep: meteredChargeStep,
        })
        if (applied.baseRan) {
          baseCalls += 1n
        }
        if (applied.invalidatedNow) {
          localInvalidations += 1n
        }
        if (stepBudgetExhausted) {
          break
        }
        const usedMor = applied.morphismUsed
        const nxt = applied.nextState
        if (applied.speculative) {
          speculativeTransitions.push({
            parentState: cur.state,
            parentKey: cur.key,
            baseMorphismName: mor.name,
            baseCost: mor.cost,
            baseDl: mor.descriptionLength,
            speculativeNext: nxt,
            parentExecCost: cur.execCost,
            parentDl: cur.dl,
            parentMorNames: cur.morNames,
            parentSteps: cur.steps,
            parentPathStates: cur.pathStates,
            parentSpecChain: cur.speculativeChain,
            verified: false,
          })
        }
        if (usedMor === null || nxt === null) {
          continue
        }
        generatedValidSuccessor = true

        // Verify heuristic admissibility when a cheaper shortcut is used: h(u) <= c_used + h(v).
        // When invalidated mid-search, immediately drain and rebuild `open` with fCost = execCost
        // so stale heuristic fCost keys never cause suboptimal early goal pops!
        if (heuristicValid && options.heuristic !== undefined && costLt(usedMor.cost, mor.cost)) {
          if (!costLe(rawHeuristic(cur.state), costAdd(usedMor.cost, rawHeuristic(nxt)))) {
            heuristicValid = false
            const rebuilt: ExecNode[] = []
            while (!open.isEmpty()) {
              const queued = open.pop()
              if (queued !== undefined) {
                rebuilt.push({ ...queued, fCost: queued.execCost })
              }
            }
            for (const queued of rebuilt) {
              open.push(queued)
            }
          }
        }

        const nk = keyOf(nxt)
        // Plan gExec uses strictly usedMor.cost (never polluted by search-time probe verification cost)
        const nextExec = costAdd(cur.execCost, usedMor.cost)
        // Always bill Kraft-budgeted base morphism DL (mor.descriptionLength) for unbudgeted shortcuts
        const nextDl = cur.dl + mor.descriptionLength
        const prevExec = bestExec.get(nk)
        if (prevExec === undefined || costLt(nextExec, prevExec)) {
          bestExec.set(nk, nextExec)
          closed.delete(nk)
          const fCost = costAdd(nextExec, evalHeuristic(nxt))
          const nextSpecChain = applied.speculative
            ? [
                ...cur.speculativeChain,
                { parentState: cur.state, baseMorphismName: mor.name, speculativeNext: nxt },
              ]
            : cur.speculativeChain
          open.push({
            state: nxt,
            key: nk,
            execCost: nextExec,
            fCost,
            dl: nextDl,
            morNames: [...cur.morNames, usedMor.name],
            steps: [...cur.steps, ...usedMor.steps],
            pathStates: [...cur.pathStates, nxt],
            speculativeChain: nextSpecChain,
            ...(applied.speculative
              ? {
                  speculativeOrigin: {
                    parentState: cur.state,
                    baseMorphismName: mor.name,
                    parentExecCost: cur.execCost,
                    parentDl: cur.dl,
                    parentMorNames: cur.morNames,
                    parentSteps: cur.steps,
                    parentPathStates: cur.pathStates,
                    parentSpecChain: cur.speculativeChain,
                  },
                }
              : {}),
          })
        }
      }
      if (stepBudgetExhausted) {
        break
      }

      // Reactive refutation: if a node reached via an unverified speculative shortcut hits a dead end,
      // run and charge `base` on its parent to refute any broken shortcut and recover the true path!
      if (!generatedValidSuccessor && cur.speculativeOrigin !== undefined) {
        const orig = cur.speculativeOrigin
        const refutation = verifyCached(orig.baseMorphismName, orig.parentState, cur.state)
        if (refutation === null || stepBudgetExhausted) {
          break
        }
        if (!refutation.matched && refutation.baseMorphism !== null && refutation.baseNextState !== null) {
          const trueNxt = refutation.baseNextState
          const trueKey = keyOf(trueNxt)
          const recoveredExec = costAdd(orig.parentExecCost, refutation.baseMorphism.cost)
          const prev = bestExec.get(trueKey)
          if (prev === undefined || costLt(recoveredExec, prev)) {
            bestExec.set(trueKey, recoveredExec)
            closed.delete(trueKey)
            open.push({
              state: trueNxt,
              key: trueKey,
              execCost: recoveredExec,
              fCost: costAdd(recoveredExec, evalHeuristic(trueNxt)),
              dl: orig.parentDl + refutation.baseMorphism.descriptionLength,
              morNames: [...orig.parentMorNames, refutation.baseMorphism.name],
              steps: [...orig.parentSteps, ...refutation.baseMorphism.steps],
              pathStates: [...orig.parentPathStates, trueNxt],
              speculativeChain: orig.parentSpecChain,
            })
          }
        }
      }
    }

    // Completeness guard (2-hop dead-ends, closed-state jumps, hallucinated goals):
    // If search exhausted without a certified goal after using ANY unverified speculative step,
    // verify visited speculative transitions against base (invalidating broken shortcuts) and
    // run a clean unpruned base-only fallback pass!
    if ((speculativeTransitions.length > 0 || hallucinatedGoal) && !stepBudgetExhausted && expansions < maxExpansions) {
      let anyMismatch = hallucinatedGoal
      for (const tr of speculativeTransitions) {
        const check = verifyCached(tr.baseMorphismName, tr.parentState, tr.speculativeNext)
        if (check === null || stepBudgetExhausted) {
          break
        }
        tr.verified = true
        if (!check.matched) {
          anyMismatch = true
        }
      }

      if (anyMismatch && !stepBudgetExhausted && expansions < maxExpansions) {
        const baseBestExec = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
        const baseClosed = new Set<string>()
        const baseOpen = new BinaryMinHeap<ExecNode>(compareExecNodes)
        baseOpen.push({
          state: start,
          key: startKey,
          execCost: ZERO_COST,
          fCost: rawHeuristic(start),
          dl: 0n,
          morNames: [],
          steps: [],
          pathStates: [start],
          speculativeChain: [],
        })
        while (!baseOpen.isEmpty()) {
          const cur = baseOpen.pop()
          if (cur === undefined) {
            continue
          }
          const bestCur = baseBestExec.get(cur.key)
          if (bestCur !== undefined && costLt(bestCur, cur.execCost)) {
            continue
          }
          if (baseClosed.has(cur.key)) {
            continue
          }
          if (isGoal(cur.state)) {
            return {
              found: true,
              morphismNames: cur.morNames,
              primitiveSteps: cur.steps,
              states: cur.pathStates,
              executionCost: cur.execCost,
              descriptionLength: cur.dl + this.stopTokenBits,
              expansions,
              hypothesesInvalidated: localInvalidations,
              speculativeBaseCalls: baseCalls,
              heuristicInvalidatedByShortcut: !heuristicValid,
            }
          }
          if (expansions >= maxExpansions) {
            break
          }
          if (meteredChargeStep !== undefined && !meteredChargeStep()) {
            break
          }
          baseClosed.add(cur.key)
          expansions += 1n
          for (const mor of generators) {
            baseCalls += 1n
            const nxt = mor.apply(cur.state)
            if (nxt === null) {
              continue
            }
            const nk = keyOf(nxt)
            const nextExec = costAdd(cur.execCost, mor.cost)
            const prev = baseBestExec.get(nk)
            if (prev === undefined || costLt(nextExec, prev)) {
              baseBestExec.set(nk, nextExec)
              baseClosed.delete(nk)
              baseOpen.push({
                state: nxt,
                key: nk,
                execCost: nextExec,
                fCost: costAdd(nextExec, rawHeuristic(nxt)),
                dl: cur.dl + mor.descriptionLength,
                morNames: [...cur.morNames, mor.name],
                steps: [...cur.steps, ...mor.steps],
                pathStates: [...cur.pathStates, nxt],
                speculativeChain: [],
              })
            }
          }
        }
      }
    }

    return {
      found: false,
      morphismNames: [],
      primitiveSteps: [],
      states: [],
      executionCost: INF_COST,
      descriptionLength: 0n,
      expansions,
      hypothesesInvalidated: localInvalidations,
      speculativeBaseCalls: baseCalls,
      heuristicInvalidatedByShortcut: !heuristicValid,
    }
  }

  /**
   * Unit-pure Description-Length search (ordered strictly by (DL_L + h_dl, executionCost, key)).
   * Charges `usedMor.descriptionLength` on every edge plus stop token `⊥` in final `descriptionLength`.
   * Never adds execution-cost h_q to bit-length DL_L.
   */
  searchByDescriptionLength(
    start: S,
    isGoal: (state: S) => boolean,
    keyOf: (state: S) => string,
    options: {
      readonly dlHeuristic?: (state: S) => bigint
      readonly maxExpansions?: bigint
      readonly chargeStep?: () => boolean
    } = {},
  ): LibrarySearchResult<S, A> {
    const dlHeuristic = options.dlHeuristic ?? (() => 0n)
    const maxExpansions = options.maxExpansions ?? 10_000n

    if (isGoal(start)) {
      return {
        found: true,
        morphismNames: [],
        primitiveSteps: [],
        states: [start],
        executionCost: ZERO_COST,
        descriptionLength: this.stopTokenBits,
        expansions: 0n,
        hypothesesInvalidated: 0n,
        speculativeBaseCalls: 0n,
      }
    }

    interface SpeculativeDlRecord {
      readonly parentState: S
      readonly baseMorphismName: string
      readonly speculativeNext: S | null
    }

    interface SpeculativeDlEntry {
      readonly parentState: S
      readonly parentKey: string
      readonly baseMorphismName: string
      readonly baseCost: DiscreteCost
      readonly baseDl: bigint
      readonly speculativeNext: S | null
      readonly parentExecCost: DiscreteCost
      readonly parentDl: bigint
      readonly parentMorNames: readonly string[]
      readonly parentSteps: readonly A[]
      readonly parentPathStates: readonly S[]
      readonly parentSpecChain: readonly SpeculativeDlRecord[]
      verified: boolean
    }

    interface SpeculativeDlOrigin {
      readonly parentState: S
      readonly baseMorphismName: string
      readonly parentExecCost: DiscreteCost
      readonly parentDl: bigint
      readonly parentMorNames: readonly string[]
      readonly parentSteps: readonly A[]
      readonly parentPathStates: readonly S[]
      readonly parentSpecChain: readonly SpeculativeDlRecord[]
    }

    interface DlNode {
      readonly state: S
      readonly key: string
      readonly dl: bigint
      readonly dlPriority: bigint
      readonly execCost: DiscreteCost
      readonly morNames: readonly string[]
      readonly steps: readonly A[]
      readonly pathStates: readonly S[]
      readonly speculativeOrigin?: SpeculativeDlOrigin
      readonly speculativeChain: readonly SpeculativeDlRecord[]
    }

    const startKey = keyOf(start)
    const bestDl = new Map<string, bigint>([[startKey, 0n]])
    const closed = new Set<string>()
    const generators = this.all()

    let stepBudgetExhausted = false
    const meteredChargeStep =
      options.chargeStep !== undefined
        ? (): boolean => {
            const ok = options.chargeStep!()
            if (!ok) {
              stepBudgetExhausted = true
            }
            return ok
          }
        : undefined

    const compareDlNodes = (a: DlNode, b: DlNode): number => {
      if (a.dlPriority !== b.dlPriority) {
        return a.dlPriority < b.dlPriority ? -1 : 1
      }
      if (a.dl !== b.dl) {
        return a.dl < b.dl ? -1 : 1
      }
      const cmpC = costCmp(a.execCost, b.execCost)
      if (cmpC !== 0) {
        return cmpC
      }
      return a.key < b.key ? -1 : a.key > b.key ? 1 : 0
    }

    const open = new BinaryMinHeap<DlNode>(compareDlNodes)

    open.push({
      state: start,
      key: startKey,
      dl: 0n,
      dlPriority: dlHeuristic(start),
      execCost: ZERO_COST,
      morNames: [],
      steps: [],
      pathStates: [start],
      speculativeChain: [],
    })

    let expansions = 0n
    let localInvalidations = 0n
    let baseCalls = 0n
    const speculativeTransitions: SpeculativeDlEntry[] = []
    const verifiedSpecCache = new Map<
      string,
      ReturnType<MorphismLibrary<S, A>['verifySpeculativeOutcome']>
    >()
    let hallucinatedGoal = false

    const verifyCached = (
      baseMorphismName: string,
      parentState: S,
      speculativeNext: S | null,
    ): ReturnType<MorphismLibrary<S, A>['verifySpeculativeOutcome']> | null => {
      const pairKey = `${baseMorphismName}\u001f${keyOf(parentState)}`
      const existing = verifiedSpecCache.get(pairKey)
      if (existing !== undefined) {
        return existing
      }
      const check = this.verifySpeculativeOutcome(
        baseMorphismName,
        parentState,
        speculativeNext,
        keyOf,
        meteredChargeStep,
      )
      if (stepBudgetExhausted) {
        return null
      }
      baseCalls += 1n
      if (check.invalidatedNow) {
        localInvalidations += 1n
      }
      verifiedSpecCache.set(pairKey, check)
      return check
    }

    while (!open.isEmpty()) {
      const cur = open.pop()
      if (cur === undefined) {
        continue
      }
      const bestKnownDl = bestDl.get(cur.key)
      if (bestKnownDl !== undefined && bestKnownDl < cur.dl) {
        continue
      }
      if (closed.has(cur.key)) {
        continue
      }
      if (isGoal(cur.state)) {
        let pathCertified = true
        for (const stepRec of cur.speculativeChain) {
          const check = verifyCached(
            stepRec.baseMorphismName,
            stepRec.parentState,
            stepRec.speculativeNext,
          )
          if (check === null || stepBudgetExhausted) {
            pathCertified = false
            break
          }
          if (!check.matched) {
            pathCertified = false
            hallucinatedGoal = true
            break
          }
        }
        if (stepBudgetExhausted) {
          break
        }
        if (!pathCertified) {
          break
        }

        // Optimality guard: before accepting goal at DL D, verify every unverified speculative
        // transition with parentDl + base.descriptionLength < D so broken shortcuts never mask
        // shorter-DL true base paths behind a longer-DL non-speculative detour!
        let recoveredBetterPath = false
        for (const tr of speculativeTransitions) {
          if (tr.verified) {
            continue
          }
          if (tr.parentDl + tr.baseDl >= cur.dl) {
            continue
          }
          const check = verifyCached(tr.baseMorphismName, tr.parentState, tr.speculativeNext)
          if (check === null || stepBudgetExhausted) {
            break
          }
          tr.verified = true
          if (!check.matched && check.baseMorphism !== null && check.baseNextState !== null) {
            const trueNxt = check.baseNextState
            const trueKey = keyOf(trueNxt)
            const recoveredDl = tr.parentDl + check.baseMorphism.descriptionLength
            if (recoveredDl < cur.dl) {
              const prevDl = bestDl.get(trueKey)
              if (prevDl === undefined || recoveredDl < prevDl) {
                bestDl.set(trueKey, recoveredDl)
                closed.delete(trueKey)
                open.push({
                  state: trueNxt,
                  key: trueKey,
                  dl: recoveredDl,
                  dlPriority: recoveredDl + dlHeuristic(trueNxt),
                  execCost: costAdd(tr.parentExecCost, check.baseMorphism.cost),
                  morNames: [...tr.parentMorNames, check.baseMorphism.name],
                  steps: [...tr.parentSteps, ...check.baseMorphism.steps],
                  pathStates: [...tr.parentPathStates, trueNxt],
                  speculativeChain: tr.parentSpecChain,
                })
                recoveredBetterPath = true
              }
            }
          }
        }
        if (stepBudgetExhausted) {
          break
        }
        if (recoveredBetterPath) {
          open.push({
            ...cur,
            dlPriority: cur.dl,
            speculativeChain: [],
          })
          continue
        }

        return {
          found: true,
          morphismNames: cur.morNames,
          primitiveSteps: cur.steps,
          states: cur.pathStates,
          executionCost: cur.execCost,
          descriptionLength: cur.dl + this.stopTokenBits,
          expansions,
          hypothesesInvalidated: localInvalidations,
          speculativeBaseCalls: baseCalls,
        }
      }

      if (expansions >= maxExpansions) {
        break
      }
      if (meteredChargeStep !== undefined && !meteredChargeStep()) {
        break
      }
      closed.add(cur.key)
      expansions += 1n

      let generatedValidSuccessor = false
      for (const mor of generators) {
        if (stepBudgetExhausted) {
          break
        }
        const applied = this.applyWithHypothesisCheck(mor.name, cur.state, keyOf, {
          chargeStep: meteredChargeStep,
        })
        if (applied.baseRan) {
          baseCalls += 1n
        }
        if (applied.invalidatedNow) {
          localInvalidations += 1n
        }
        if (stepBudgetExhausted) {
          break
        }
        const usedMor = applied.morphismUsed
        const nxt = applied.nextState
        if (applied.speculative) {
          speculativeTransitions.push({
            parentState: cur.state,
            parentKey: cur.key,
            baseMorphismName: mor.name,
            baseCost: mor.cost,
            baseDl: mor.descriptionLength,
            speculativeNext: nxt,
            parentExecCost: cur.execCost,
            parentDl: cur.dl,
            parentMorNames: cur.morNames,
            parentSteps: cur.steps,
            parentPathStates: cur.pathStates,
            parentSpecChain: cur.speculativeChain,
            verified: false,
          })
        }
        if (usedMor === null || nxt === null) {
          continue
        }
        generatedValidSuccessor = true
        const nk = keyOf(nxt)
        // Always bill Kraft-budgeted base DL (mor.descriptionLength) when an unbudgeted shortcut executes
        const nextDl = cur.dl + mor.descriptionLength
        const prevDl = bestDl.get(nk)
        if (prevDl === undefined || nextDl < prevDl) {
          bestDl.set(nk, nextDl)
          closed.delete(nk)
          const nextSpecChain = applied.speculative
            ? [
                ...cur.speculativeChain,
                { parentState: cur.state, baseMorphismName: mor.name, speculativeNext: nxt },
              ]
            : cur.speculativeChain
          open.push({
            state: nxt,
            key: nk,
            dl: nextDl,
            dlPriority: nextDl + dlHeuristic(nxt),
            execCost: costAdd(cur.execCost, usedMor.cost),
            morNames: [...cur.morNames, usedMor.name],
            steps: [...cur.steps, ...usedMor.steps],
            pathStates: [...cur.pathStates, nxt],
            speculativeChain: nextSpecChain,
            ...(applied.speculative
              ? {
                  speculativeOrigin: {
                    parentState: cur.state,
                    baseMorphismName: mor.name,
                    parentExecCost: cur.execCost,
                    parentDl: cur.dl,
                    parentMorNames: cur.morNames,
                    parentSteps: cur.steps,
                    parentPathStates: cur.pathStates,
                    parentSpecChain: cur.speculativeChain,
                  },
                }
              : {}),
          })
        }
      }
      if (stepBudgetExhausted) {
        break
      }

      if (!generatedValidSuccessor && cur.speculativeOrigin !== undefined) {
        const orig = cur.speculativeOrigin
        const refutation = verifyCached(orig.baseMorphismName, orig.parentState, cur.state)
        if (refutation === null || stepBudgetExhausted) {
          break
        }
        if (!refutation.matched && refutation.baseMorphism !== null && refutation.baseNextState !== null) {
          const trueNxt = refutation.baseNextState
          const trueKey = keyOf(trueNxt)
          const recoveredDl = orig.parentDl + refutation.baseMorphism.descriptionLength
          const prevDl = bestDl.get(trueKey)
          if (prevDl === undefined || recoveredDl < prevDl) {
            bestDl.set(trueKey, recoveredDl)
            closed.delete(trueKey)
            open.push({
              state: trueNxt,
              key: trueKey,
              dl: recoveredDl,
              dlPriority: recoveredDl + dlHeuristic(trueNxt),
              execCost: costAdd(orig.parentExecCost, refutation.baseMorphism.cost),
              morNames: [...orig.parentMorNames, refutation.baseMorphism.name],
              steps: [...orig.parentSteps, ...refutation.baseMorphism.steps],
              pathStates: [...orig.parentPathStates, trueNxt],
              speculativeChain: orig.parentSpecChain,
            })
          }
        }
      }
    }

    if ((speculativeTransitions.length > 0 || hallucinatedGoal) && !stepBudgetExhausted && expansions < maxExpansions) {
      let anyMismatch = hallucinatedGoal
      for (const tr of speculativeTransitions) {
        const check = verifyCached(tr.baseMorphismName, tr.parentState, tr.speculativeNext)
        if (check === null || stepBudgetExhausted) {
          break
        }
        tr.verified = true
        if (!check.matched) {
          anyMismatch = true
        }
      }

      if (anyMismatch && !stepBudgetExhausted && expansions < maxExpansions) {
        const baseBestDl = new Map<string, bigint>([[startKey, 0n]])
        const baseClosed = new Set<string>()
        const baseOpen = new BinaryMinHeap<DlNode>(compareDlNodes)
        baseOpen.push({
          state: start,
          key: startKey,
          dl: 0n,
          dlPriority: dlHeuristic(start),
          execCost: ZERO_COST,
          morNames: [],
          steps: [],
          pathStates: [start],
          speculativeChain: [],
        })
        while (!baseOpen.isEmpty()) {
          const cur = baseOpen.pop()
          if (cur === undefined) {
            continue
          }
          const bestCur = baseBestDl.get(cur.key)
          if (bestCur !== undefined && bestCur < cur.dl) {
            continue
          }
          if (baseClosed.has(cur.key)) {
            continue
          }
          if (isGoal(cur.state)) {
            return {
              found: true,
              morphismNames: cur.morNames,
              primitiveSteps: cur.steps,
              states: cur.pathStates,
              executionCost: cur.execCost,
              descriptionLength: cur.dl + this.stopTokenBits,
              expansions,
              hypothesesInvalidated: localInvalidations,
              speculativeBaseCalls: baseCalls,
            }
          }
          if (expansions >= maxExpansions) {
            break
          }
          if (meteredChargeStep !== undefined && !meteredChargeStep()) {
            break
          }
          baseClosed.add(cur.key)
          expansions += 1n
          for (const mor of generators) {
            baseCalls += 1n
            const nxt = mor.apply(cur.state)
            if (nxt === null) {
              continue
            }
            const nk = keyOf(nxt)
            const nextDl = cur.dl + mor.descriptionLength
            const prev = baseBestDl.get(nk)
            if (prev === undefined || nextDl < prev) {
              baseBestDl.set(nk, nextDl)
              baseClosed.delete(nk)
              baseOpen.push({
                state: nxt,
                key: nk,
                dl: nextDl,
                dlPriority: nextDl + dlHeuristic(nxt),
                execCost: costAdd(cur.execCost, mor.cost),
                morNames: [...cur.morNames, mor.name],
                steps: [...cur.steps, ...mor.steps],
                pathStates: [...cur.pathStates, nxt],
                speculativeChain: [],
              })
            }
          }
        }
      }
    }

    return {
      found: false,
      morphismNames: [],
      primitiveSteps: [],
      states: [],
      executionCost: INF_COST,
      descriptionLength: 0n,
      expansions,
      hypothesesInvalidated: localInvalidations,
      speculativeBaseCalls: baseCalls,
    }
  }

  /**
   * Unified search entrypoint with strict dimensional separation:
   * - If an execution-cost `heuristic` is supplied (or `objective === 'exec_cost'`), runs `searchByExecCost`.
   * - Otherwise runs `searchByDescriptionLength`.
   * Never adds DL_L bits to execution-cost h_q.
   */
  search(
    start: S,
    isGoal: (state: S) => boolean,
    keyOf: (state: S) => string,
    options: {
      readonly objective?: 'dl' | 'exec_cost'
      readonly heuristic?: (state: S) => DiscreteCost
      readonly dlHeuristic?: (state: S) => bigint
      readonly maxExpansions?: bigint
      readonly chargeStep?: () => boolean
    } = {},
  ): LibrarySearchResult<S, A> {
    if (options.objective === 'exec_cost' || options.heuristic !== undefined) {
      return this.searchByExecCost(start, isGoal, keyOf, {
        heuristic: options.heuristic,
        maxExpansions: options.maxExpansions,
        chargeStep: options.chargeStep,
      })
    }
    return this.searchByDescriptionLength(start, isGoal, keyOf, {
      dlHeuristic: options.dlHeuristic,
      maxExpansions: options.maxExpansions,
      chargeStep: options.chargeStep,
    })
  }
}

// ---------------------------------------------------------------------------
// 7. Primitive Structure II: Write- & Readout-Isolated Immutable Boundary (E, B)
//    (Deep Cycle-Safe Snapshot + Pure Data Candidate IR + Non-Binary Graded Evidence + Sealed 1-Bit Ladder)
// ---------------------------------------------------------------------------

export interface FrozenMapSnapshot<K, V> extends Iterable<readonly [K, V]> {
  readonly kind: 'frozen_map_snapshot'
  readonly size: number
  readonly entries: readonly (readonly [K, V])[]
  readonly get: (key: K) => V | undefined
  readonly has: (key: K) => boolean
  readonly keys: () => readonly K[]
  readonly values: () => readonly V[]
  readonly forEach: (callback: (value: V, key: K) => void) => void
  readonly [Symbol.iterator]: () => IterableIterator<readonly [K, V]>
  readonly set: () => never
  readonly delete: () => never
  readonly clear: () => never
}

export interface FrozenSetSnapshot<V> extends Iterable<V> {
  readonly kind: 'frozen_set_snapshot'
  readonly size: number
  readonly values: readonly V[]
  readonly has: (value: V) => boolean
  readonly forEach: (callback: (value: V, value2: V) => void) => void
  readonly [Symbol.iterator]: () => IterableIterator<V>
  readonly add: () => never
  readonly delete: () => never
  readonly clear: () => never
}

const TYPED_ARRAY_READ_ALLOWLIST = new Set<string | symbol>([
  'byteLength',
  'byteOffset',
  'length',
  'BYTES_PER_ELEMENT',
  'buffer',
  'subarray',
  'slice',
  'at',
  'entries',
  'keys',
  'values',
  'forEach',
  'every',
  'some',
  'find',
  'findIndex',
  'includes',
  'indexOf',
  'lastIndexOf',
  'join',
  'reduce',
  'reduceRight',
  'filter',
  'map',
  'toString',
  'toLocaleString',
  'valueOf',
  'constructor',
  Symbol.iterator,
  Symbol.toStringTag,
])

const DATA_VIEW_READ_ALLOWLIST = new Set<string | symbol>([
  'byteLength',
  'byteOffset',
  'buffer',
  'constructor',
  'toString',
  'valueOf',
  Symbol.toStringTag,
  'getInt8',
  'getUint8',
  'getInt16',
  'getUint16',
  'getInt32',
  'getUint32',
  'getFloat16',
  'getFloat32',
  'getFloat64',
  'getBigInt64',
  'getBigUint64',
])

const ARRAY_BUFFER_READ_ALLOWLIST = new Set<string | symbol>([
  'byteLength',
  'maxByteLength',
  'resizable',
  'detached',
  'slice',
  'constructor',
  'toString',
  'valueOf',
  Symbol.toStringTag,
])

const INTRINSIC_ARRAY_BUFFER_CTOR = ArrayBuffer
const INTRINSIC_UINT8_ARRAY_CTOR = Uint8Array
const INTRINSIC_UINT8_ARRAY_SET = Uint8Array.prototype.set
const ARRAY_BUFFER_BYTE_LENGTH = Object.getOwnPropertyDescriptor(
  ArrayBuffer.prototype,
  'byteLength',
)!.get! as (this: ArrayBuffer) => number
const ARRAY_BUFFER_DETACHED = Object.getOwnPropertyDescriptor(
  ArrayBuffer.prototype,
  'detached',
)?.get as ((this: ArrayBuffer) => boolean) | undefined
const ARRAY_BUFFER_SLICE = ArrayBuffer.prototype.slice
const TYPED_ARRAY_BASE_PROTOTYPE: object | null = Object.getPrototypeOf(Uint8Array.prototype)
const TYPED_ARRAY_BUFFER = Object.getOwnPropertyDescriptor(
  TYPED_ARRAY_BASE_PROTOTYPE,
  'buffer',
)!.get! as (this: ArrayBufferView) => ArrayBufferLike
const TYPED_ARRAY_BYTE_OFFSET = Object.getOwnPropertyDescriptor(
  TYPED_ARRAY_BASE_PROTOTYPE,
  'byteOffset',
)!.get! as (this: ArrayBufferView) => number
const TYPED_ARRAY_BYTE_LENGTH = Object.getOwnPropertyDescriptor(
  TYPED_ARRAY_BASE_PROTOTYPE,
  'byteLength',
)!.get! as (this: ArrayBufferView) => number
const TYPED_ARRAY_LENGTH = Object.getOwnPropertyDescriptor(
  TYPED_ARRAY_BASE_PROTOTYPE,
  'length',
)!.get! as (this: ArrayBufferView) => number
const TYPED_ARRAY_TO_STRING_TAG = Object.getOwnPropertyDescriptor(
  TYPED_ARRAY_BASE_PROTOTYPE,
  Symbol.toStringTag,
)!.get! as (this: ArrayBufferView) => string | undefined
const DATA_VIEW_BUFFER = Object.getOwnPropertyDescriptor(
  DataView.prototype,
  'buffer',
)!.get! as (this: DataView) => ArrayBufferLike
const DATA_VIEW_BYTE_OFFSET = Object.getOwnPropertyDescriptor(
  DataView.prototype,
  'byteOffset',
)!.get! as (this: DataView) => number
const DATA_VIEW_BYTE_LENGTH = Object.getOwnPropertyDescriptor(
  DataView.prototype,
  'byteLength',
)!.get! as (this: DataView) => number
const MAP_ENTRIES = Map.prototype.entries as <K, V>(this: Map<K, V>) => IterableIterator<[K, V]>
const MAP_SIZE = Object.getOwnPropertyDescriptor(Map.prototype, 'size')!.get! as (
  this: Map<unknown, unknown>,
) => number
const SET_VALUES = Set.prototype.values as <T>(this: Set<T>) => IterableIterator<T>
const SET_SIZE = Object.getOwnPropertyDescriptor(Set.prototype, 'size')!.get! as (
  this: Set<unknown>,
) => number
const FUNCTION_TO_STRING = Function.prototype.toString
const BIGINT_VALUE_OF = BigInt.prototype.valueOf
const STRING_VALUE_OF = String.prototype.valueOf
const NUMBER_VALUE_OF = Number.prototype.valueOf
const SYMBOL_VALUE_OF = Symbol.prototype.valueOf
const SHARED_ARRAY_BUFFER_BYTE_LENGTH: ((this: SharedArrayBuffer) => number) | undefined =
  typeof SharedArrayBuffer !== 'undefined'
    ? (Object.getOwnPropertyDescriptor(SharedArrayBuffer.prototype, 'byteLength')?.get as
        | ((this: SharedArrayBuffer) => number)
        | undefined)
    : undefined
const WEAK_REF_DEREF: ((this: WeakRef<WeakKey>) => WeakKey | undefined) | undefined =
  typeof WeakRef !== 'undefined' ? WeakRef.prototype.deref : undefined
const URL_HREF_GET: ((this: URL) => string) | undefined =
  typeof URL !== 'undefined'
    ? (Object.getOwnPropertyDescriptor(URL.prototype, 'href')?.get as ((this: URL) => string) | undefined)
    : undefined
const URL_SEARCH_PARAMS_TO_STRING: ((this: URLSearchParams) => string) | undefined =
  typeof URLSearchParams !== 'undefined' ? URLSearchParams.prototype.toString : undefined
const ABORT_SIGNAL_ABORTED_GET: ((this: AbortSignal) => boolean) | undefined =
  typeof AbortSignal !== 'undefined'
    ? (Object.getOwnPropertyDescriptor(AbortSignal.prototype, 'aborted')?.get as
        | ((this: AbortSignal) => boolean)
        | undefined)
    : undefined
const BLOB_SIZE_GET: ((this: Blob) => number) | undefined =
  typeof Blob !== 'undefined'
    ? (Object.getOwnPropertyDescriptor(Blob.prototype, 'size')?.get as ((this: Blob) => number) | undefined)
    : undefined
const WASM_GLOBAL = (globalThis as Record<string, unknown>).WebAssembly as
  | {
      readonly Memory?: { readonly prototype: object }
    }
  | undefined
const WASM_MEMORY_BUFFER_GET: ((this: object) => ArrayBuffer) | undefined =
  WASM_GLOBAL !== undefined && WASM_GLOBAL.Memory !== undefined
    ? (Object.getOwnPropertyDescriptor(WASM_GLOBAL.Memory.prototype, 'buffer')?.get as
        | ((this: object) => ArrayBuffer)
        | undefined)
    : undefined

const NODE_UTIL_SLOT_PREDICATES: readonly ((v: unknown) => boolean)[] = Object.freeze(
  [
    nodeTypes.isProxy,
    nodeTypes.isAnyArrayBuffer,
    nodeTypes.isArrayBufferView,
    nodeTypes.isMap,
    nodeTypes.isSet,
    nodeTypes.isWeakMap,
    nodeTypes.isWeakSet,
    nodeTypes.isDate,
    nodeTypes.isRegExp,
    nodeTypes.isPromise,
    nodeTypes.isNativeError,
    nodeTypes.isBoxedPrimitive,
    nodeTypes.isArgumentsObject,
    nodeTypes.isGeneratorObject,
    nodeTypes.isMapIterator,
    nodeTypes.isSetIterator,
    nodeTypes.isModuleNamespaceObject,
    nodeTypes.isExternal,
    (nodeTypes as unknown as Record<string, unknown>).isCryptoKey,
    (nodeTypes as unknown as Record<string, unknown>).isKeyObject,
    nodeTypes.isBigIntObject,
    nodeTypes.isBooleanObject,
    nodeTypes.isNumberObject,
    nodeTypes.isStringObject,
    nodeTypes.isSymbolObject,
    nodeTypes.isAsyncFunction,
    nodeTypes.isGeneratorFunction,
  ].filter((fn): fn is (v: unknown) => boolean => typeof fn === 'function'),
)

const GLOBAL_RECORD = globalThis as Record<string, unknown>

function readIntrinsicProtoGetter(
  ctor: unknown,
  prop: string,
): ((this: object) => unknown) | undefined {
  if (typeof ctor !== 'function') {
    return undefined
  }
  const proto = (ctor as { readonly prototype?: unknown }).prototype
  if (proto === null || proto === undefined || typeof proto !== 'object') {
    return undefined
  }
  const desc = Object.getOwnPropertyDescriptor(proto, prop)
  return typeof desc?.get === 'function' ? (desc.get as (this: object) => unknown) : undefined
}

function readIntrinsicProtoMethod(
  ctor: unknown,
  prop: string | symbol,
): ((this: object, ...args: unknown[]) => unknown) | undefined {
  if (typeof ctor !== 'function') {
    return undefined
  }
  const proto = (ctor as { readonly prototype?: unknown }).prototype
  if (proto === null || proto === undefined || typeof proto !== 'object') {
    return undefined
  }
  const desc = Object.getOwnPropertyDescriptor(proto, prop)
  return typeof desc?.value === 'function'
    ? (desc.value as (this: object, ...args: unknown[]) => unknown)
    : undefined
}

const SAFE_INSPECT_OPTS = Object.freeze({
  depth: -1,
  customInspect: false,
  getters: false,
  showProxy: false,
  showHidden: false,
  colors: false,
})

const ABORT_CONTROLLER_SIGNAL_GET = readIntrinsicProtoGetter(GLOBAL_RECORD.AbortController, 'signal')
const HEADERS_HAS = readIntrinsicProtoMethod(GLOBAL_RECORD.Headers, 'has')
const HEADERS_INSPECT_CUSTOM = readIntrinsicProtoMethod(GLOBAL_RECORD.Headers, nodeInspect.custom)
const FORM_DATA_HAS = readIntrinsicProtoMethod(GLOBAL_RECORD.FormData, 'has')
const FORM_DATA_INSPECT_CUSTOM = readIntrinsicProtoMethod(GLOBAL_RECORD.FormData, nodeInspect.custom)
const EVENT_TYPE_GET = readIntrinsicProtoGetter(GLOBAL_RECORD.Event, 'type')
const TEXT_ENCODER_ENCODING_GET = readIntrinsicProtoGetter(GLOBAL_RECORD.TextEncoder, 'encoding')
const TEXT_DECODER_ENCODING_GET = readIntrinsicProtoGetter(GLOBAL_RECORD.TextDecoder, 'encoding')
const READABLE_STREAM_LOCKED_GET = readIntrinsicProtoGetter(GLOBAL_RECORD.ReadableStream, 'locked')
const WRITABLE_STREAM_LOCKED_GET = readIntrinsicProtoGetter(GLOBAL_RECORD.WritableStream, 'locked')
const TRANSFORM_STREAM_READABLE_GET = readIntrinsicProtoGetter(
  GLOBAL_RECORD.TransformStream,
  'readable',
)
const COMPRESSION_STREAM_READABLE_GET = readIntrinsicProtoGetter(
  GLOBAL_RECORD.CompressionStream,
  'readable',
)
const DECOMPRESSION_STREAM_READABLE_GET = readIntrinsicProtoGetter(
  GLOBAL_RECORD.DecompressionStream,
  'readable',
)
const MESSAGE_PORT_HAS_REF = readIntrinsicProtoMethod(GLOBAL_RECORD.MessagePort, 'hasRef')

const ZERO_SYM_WEBIDL_BRAND_PROBES: readonly ((obj: object) => unknown)[] = Object.freeze(
  [
    URL_HREF_GET !== undefined ? (o: object) => URL_HREF_GET.call(o as URL) : undefined,
    URL_SEARCH_PARAMS_TO_STRING !== undefined
      ? (o: object) => URL_SEARCH_PARAMS_TO_STRING.call(o as URLSearchParams)
      : undefined,
    ABORT_CONTROLLER_SIGNAL_GET !== undefined
      ? (o: object) => ABORT_CONTROLLER_SIGNAL_GET.call(o)
      : undefined,
    HEADERS_INSPECT_CUSTOM !== undefined
      ? (o: object) => {
          try {
            return HEADERS_INSPECT_CUSTOM.call(o, -1, { ...SAFE_INSPECT_OPTS })
          } catch (err) {
            const msg = err instanceof Error ? err.message : ''
            if (/Cannot read private member/i.test(msg)) {
              throw err
            }
            return '[Headers]'
          }
        }
      : HEADERS_HAS !== undefined
        ? (o: object) => HEADERS_HAS.call(o, '__link_probe__')
        : undefined,
    FORM_DATA_INSPECT_CUSTOM !== undefined
      ? (o: object) => {
          try {
            return FORM_DATA_INSPECT_CUSTOM.call(o, -1, { ...SAFE_INSPECT_OPTS })
          } catch (err) {
            const msg = err instanceof Error ? err.message : ''
            if (/Cannot read private member/i.test(msg)) {
              throw err
            }
            return '[FormData]'
          }
        }
      : FORM_DATA_HAS !== undefined
        ? (o: object) => FORM_DATA_HAS.call(o, '__link_probe__')
        : undefined,
    COMPRESSION_STREAM_READABLE_GET !== undefined
      ? (o: object) => COMPRESSION_STREAM_READABLE_GET.call(o)
      : undefined,
    DECOMPRESSION_STREAM_READABLE_GET !== undefined
      ? (o: object) => DECOMPRESSION_STREAM_READABLE_GET.call(o)
      : undefined,
  ].filter((fn): fn is (obj: object) => unknown => fn !== undefined),
)

const SYM_WEBIDL_BRAND_PROBES: readonly ((obj: object) => unknown)[] = Object.freeze(
  [
    ABORT_SIGNAL_ABORTED_GET !== undefined
      ? (o: object) => ABORT_SIGNAL_ABORTED_GET.call(o as AbortSignal)
      : undefined,
    BLOB_SIZE_GET !== undefined ? (o: object) => BLOB_SIZE_GET.call(o as Blob) : undefined,
    EVENT_TYPE_GET !== undefined ? (o: object) => EVENT_TYPE_GET.call(o) : undefined,
    TEXT_ENCODER_ENCODING_GET !== undefined
      ? (o: object) => TEXT_ENCODER_ENCODING_GET.call(o)
      : undefined,
    TEXT_DECODER_ENCODING_GET !== undefined
      ? (o: object) => TEXT_DECODER_ENCODING_GET.call(o)
      : undefined,
    READABLE_STREAM_LOCKED_GET !== undefined
      ? (o: object) => READABLE_STREAM_LOCKED_GET.call(o)
      : undefined,
    WRITABLE_STREAM_LOCKED_GET !== undefined
      ? (o: object) => WRITABLE_STREAM_LOCKED_GET.call(o)
      : undefined,
    TRANSFORM_STREAM_READABLE_GET !== undefined
      ? (o: object) => TRANSFORM_STREAM_READABLE_GET.call(o)
      : undefined,
    MESSAGE_PORT_HAS_REF !== undefined ? (o: object) => MESSAGE_PORT_HAS_REF.call(o) : undefined,
  ].filter((fn): fn is (obj: object) => unknown => fn !== undefined),
)

function isAccessorDescriptor(desc: PropertyDescriptor): boolean {
  return 'get' in desc || 'set' in desc
}

function runBrandProbes(obj: object, probes: readonly ((o: object) => unknown)[]): boolean {
  for (let i = 0; i < probes.length; i += 1) {
    try {
      probes[i]!(obj)
      return true
    } catch {
      // Receiver does not possess this internal slot
    }
  }
  return false
}

/**
 * Pure descriptor check for own or reachable enumerable accessor properties (plus nested
 * NativeError/DOMException whose V8 serialization reads `name`/`stack`/`message`/`cause`),
 * ensuring `V8Serializer.writeValue` never invokes any user getter or callback.
 */
function hasOwnEnumerableGetter(
  obj: object,
  seen: WeakSet<object> = new WeakSet<object>(),
): boolean {
  if (seen.has(obj)) {
    return false
  }
  seen.add(obj)
  if (
    nodeTypes.isProxy(obj) ||
    nodeTypes.isArrayBufferView(obj) ||
    nodeTypes.isAnyArrayBuffer(obj) ||
    nodeTypes.isDate(obj) ||
    nodeTypes.isRegExp(obj) ||
    nodeTypes.isBoxedPrimitive(obj)
  ) {
    return false
  }
  if (nodeTypes.isNativeError(obj)) {
    return true
  }
  if (nodeTypes.isMap(obj)) {
    const entries = readIntrinsicMapEntries(obj)
    for (let i = 0; i < entries.length; i += 1) {
      const pair = entries[i]!
      if (pair[0] !== null && typeof pair[0] === 'object' && hasOwnEnumerableGetter(pair[0], seen)) {
        return true
      }
      if (pair[1] !== null && typeof pair[1] === 'object' && hasOwnEnumerableGetter(pair[1], seen)) {
        return true
      }
    }
    return false
  }
  if (nodeTypes.isSet(obj)) {
    const values = readIntrinsicSetValues(obj)
    for (let i = 0; i < values.length; i += 1) {
      const item = values[i]
      if (item !== null && typeof item === 'object' && hasOwnEnumerableGetter(item, seen)) {
        return true
      }
    }
    return false
  }
  const names = Object.getOwnPropertyNames(obj)
  for (let i = 0; i < names.length; i += 1) {
    const d = Object.getOwnPropertyDescriptor(obj, names[i]!)
    if (d !== undefined && d.enumerable === true) {
      if (isAccessorDescriptor(d)) {
        return true
      }
      if (d.value !== null && typeof d.value === 'object' && hasOwnEnumerableGetter(d.value, seen)) {
        return true
      }
    }
  }
  return false
}

/**
 * Detects any JS built-in exotic/internal-slot object even after `Object.setPrototypeOf(obj, Object.prototype)`.
 * Combines `node:util` predicates, fail-closed rejection of reachable enumerable accessors/NativeErrors,
 * zero-callback positive V8 ordinary-object wire-tag verification (`V8Serializer` `kBeginJSObject = 0x6f`),
 * and strictly zero-callback, non-mutating intrinsic brand probes for WebIDL/Fetch/Streams/AbortController/MessagePort.
 */
export function hasExoticInternalSlot(obj: object): boolean {
  if (Array.isArray(obj)) {
    return true
  }
  for (let i = 0; i < NODE_UTIL_SLOT_PREDICATES.length; i += 1) {
    if (NODE_UTIL_SLOT_PREDICATES[i]!(obj)) {
      return true
    }
  }
  // Fail closed whenever an own or reachable enumerable accessor or NativeError prevents safe
  // V8Serializer wire-tag inspection (blocks empty/decoy getter bypasses with 0 getter calls).
  if (hasOwnEnumerableGetter(obj)) {
    return true
  }
  // Positive V8 ordinary-object wire-tag check (non-destructively rejects ALL V8 C++ internal-slot
  // carriers including iterators, Intl.*, WeakRef, FinalizationRegistry, WebAssembly.*, DOMException).
  try {
    const ser = new V8Serializer()
    ser.writeHeader()
    try {
      ser.writeValue(obj)
    } catch {
      // Uncloneable nested property value (e.g., Function/Symbol); top-level JSObject tag 0x6f is already written.
    }
    const buf = ser.releaseBuffer()
    if (!(buf.length >= 3 && buf[0] === 0xff && buf[2] === 0x6f)) {
      return true
    }
  } catch {
    return true
  }
  if (runBrandProbes(obj, ZERO_SYM_WEBIDL_BRAND_PROBES)) {
    return true
  }
  if (Object.getOwnPropertySymbols(obj).length > 0 && runBrandProbes(obj, SYM_WEBIDL_BRAND_PROBES)) {
    return true
  }
  return false
}

const ASYNC_FUNCTION_PROTOTYPE: object | null = Object.getPrototypeOf(async () => {})
const GENERATOR_FUNCTION_PROTOTYPE: object | null = Object.getPrototypeOf(function* () {})
const ASYNC_GENERATOR_FUNCTION_PROTOTYPE: object | null = Object.getPrototypeOf(async function* () {})
const GENERATOR_INSTANCE_PROTOTYPE: object | null = Object.getPrototypeOf(
  (function* () {}).prototype,
)
const ASYNC_GENERATOR_INSTANCE_PROTOTYPE: object | null = Object.getPrototypeOf(
  (async function* () {}).prototype,
)

const ALLOWED_TYPED_ARRAY_PROTOTYPES = new Set<object | null>([
  Uint8Array.prototype,
  Int8Array.prototype,
  Uint8ClampedArray.prototype,
  Int16Array.prototype,
  Uint16Array.prototype,
  Int32Array.prototype,
  Uint32Array.prototype,
  BigInt64Array.prototype,
  BigUint64Array.prototype,
  ...(typeof Buffer !== 'undefined' ? [Buffer.prototype] : []),
])

const FUNCTION_SAFE_PROTOTYPES = new Set<object | null>([
  Function.prototype,
  ASYNC_FUNCTION_PROTOTYPE,
  GENERATOR_FUNCTION_PROTOTYPE,
  ASYNC_GENERATOR_FUNCTION_PROTOTYPE,
])

const TRUSTED_KERNEL_VALUE_PROTOTYPES = new Set<object | null>([
  TropicalLandmarkQuasimetric.prototype,
  CyclicCoordQuasimetric.prototype,
])

const BUILT_IN_SAFE_PROTOTYPES = new Set<object | null>([
  Object.prototype,
  Array.prototype,
  Function.prototype,
  ASYNC_FUNCTION_PROTOTYPE,
  GENERATOR_FUNCTION_PROTOTYPE,
  ASYNC_GENERATOR_FUNCTION_PROTOTYPE,
  Map.prototype,
  Set.prototype,
  ArrayBuffer.prototype,
  DataView.prototype,
  ...ALLOWED_TYPED_ARRAY_PROTOTYPES,
  TYPED_ARRAY_BASE_PROTOTYPE,
  ...TRUSTED_KERNEL_VALUE_PROTOTYPES,
])

const STANDARD_FUNCTION_OWN_KEYS = new Set<string | symbol>([
  'length',
  'name',
  'arguments',
  'caller',
  'prototype',
])

interface FrozenFunctionSnapshotMeta {
  readonly target: Function
  readonly src: string
  readonly name: string
  readonly length: number
  readonly opaque: boolean
}

const FROZEN_MAP_SNAPSHOTS = new WeakMap<object, readonly (readonly [unknown, unknown])[]>()
const FROZEN_SET_SNAPSHOTS = new WeakMap<object, readonly unknown[]>()
const FROZEN_TYPED_ARRAY_SNAPSHOTS = new WeakMap<object, ArrayBufferView>()
const FROZEN_ARRAY_BUFFER_SNAPSHOTS = new WeakMap<object, ArrayBuffer>()
const FROZEN_FUNCTION_SNAPSHOTS = new WeakMap<object, FrozenFunctionSnapshotMeta>()

export function isPlainObjectPrototype(value: unknown): boolean {
  if (value === null || value === undefined || typeof value !== 'object' || Array.isArray(value)) {
    return false
  }
  if (nodeTypes.isProxy(value) || hasAccessorProperty(value)) {
    return false
  }
  const proto = Object.getPrototypeOf(value)
  if (proto !== Object.prototype && proto !== null) {
    return false
  }
  return !hasExoticInternalSlot(value)
}

export function hasNonEnumerableOrSymbolOwnKey(value: unknown): boolean {
  if (value === null || value === undefined || typeof value !== 'object') {
    return false
  }
  if (nodeTypes.isProxy(value)) {
    return true
  }
  for (const k of Reflect.ownKeys(value as object)) {
    if (typeof k === 'symbol') {
      return true
    }
    const desc = Object.getOwnPropertyDescriptor(value as object, k)
    if (desc !== undefined && !desc.enumerable) {
      return true
    }
  }
  return false
}

export function formatUnknownError(err: unknown): string {
  try {
    if (typeof err === 'string') {
      return err
    }
    if (err instanceof Error) {
      return err.message
    }
    return String(err)
  } catch {
    return 'unprintable_error'
  }
}

export function readCanonicalFunctionMetadata(fn: Function): {
  readonly source: string
  readonly name: string
  readonly length: number
} {
  const snapMeta = FROZEN_FUNCTION_SNAPSHOTS.get(fn as unknown as object)
  if (snapMeta !== undefined) {
    return {
      source: snapMeta.src,
      name: snapMeta.name,
      length: snapMeta.length,
    }
  }
  const source = FUNCTION_TO_STRING.call(fn)
  const nameDesc = Object.getOwnPropertyDescriptor(fn, 'name')
  const name =
    nameDesc !== undefined &&
    !isAccessorDescriptor(nameDesc) &&
    typeof nameDesc.value === 'string'
      ? nameDesc.value
      : ''
  const lenDesc = Object.getOwnPropertyDescriptor(fn, 'length')
  const length =
    lenDesc !== undefined &&
    !isAccessorDescriptor(lenDesc) &&
    typeof lenDesc.value === 'number' &&
    Number.isSafeInteger(lenDesc.value) &&
    lenDesc.value >= 0
      ? lenDesc.value
      : 0
  return { source, name, length }
}

export function isDetachedBufferOrView(value: unknown): boolean {
  if (value === null || value === undefined || typeof value !== 'object') {
    return false
  }
  const obj = value as object
  if (FROZEN_TYPED_ARRAY_SNAPSHOTS.has(obj) || FROZEN_ARRAY_BUFFER_SNAPSHOTS.has(obj)) {
    return false
  }
  if (nodeTypes.isArrayBuffer(value)) {
    try {
      if (ARRAY_BUFFER_DETACHED !== undefined && ARRAY_BUFFER_DETACHED.call(value)) {
        return true
      }
      void ARRAY_BUFFER_BYTE_LENGTH.call(value)
      return false
    } catch {
      return true
    }
  }
  if (nodeTypes.isDataView(value)) {
    try {
      const buf = DATA_VIEW_BUFFER.call(value)
      if (
        nodeTypes.isArrayBuffer(buf) &&
        ARRAY_BUFFER_DETACHED !== undefined &&
        ARRAY_BUFFER_DETACHED.call(buf)
      ) {
        return true
      }
      void DATA_VIEW_BYTE_OFFSET.call(value)
      void DATA_VIEW_BYTE_LENGTH.call(value)
      return false
    } catch {
      return true
    }
  }
  if (nodeTypes.isTypedArray(value)) {
    try {
      const buf = TYPED_ARRAY_BUFFER.call(value)
      if (
        nodeTypes.isArrayBuffer(buf) &&
        ARRAY_BUFFER_DETACHED !== undefined &&
        ARRAY_BUFFER_DETACHED.call(buf)
      ) {
        return true
      }
      void TYPED_ARRAY_BYTE_OFFSET.call(value)
      void TYPED_ARRAY_BYTE_LENGTH.call(value)
      return false
    } catch {
      return true
    }
  }
  return false
}

export function isIntrinsicMap(value: unknown): value is Map<unknown, unknown> {
  return nodeTypes.isMap(value)
}

export function isIntrinsicSet(value: unknown): value is Set<unknown> {
  return nodeTypes.isSet(value)
}

export function isIntrinsicSharedArrayBuffer(value: unknown): value is SharedArrayBuffer {
  return nodeTypes.isSharedArrayBuffer(value)
}

export function snapshotSharedArrayBufferAsFrozenArrayBuffer(
  sab: SharedArrayBuffer,
): ArrayBuffer {
  if (!nodeTypes.isSharedArrayBuffer(sab) || SHARED_ARRAY_BUFFER_BYTE_LENGTH === undefined) {
    throw new TypeError('Expected intrinsic SharedArrayBuffer')
  }
  const len = SHARED_ARRAY_BUFFER_BYTE_LENGTH.call(sab)
  const copiedAb = new INTRINSIC_ARRAY_BUFFER_CTOR(len)
  if (len > 0) {
    const src = new INTRINSIC_UINT8_ARRAY_CTOR(sab, 0, len)
    const dst = new INTRINSIC_UINT8_ARRAY_CTOR(copiedAb, 0, len)
    INTRINSIC_UINT8_ARRAY_SET.call(dst, src)
  }
  return deepImmutableSnapshot(copiedAb)
}

export function readIntrinsicMapEntries<K = unknown, V = unknown>(
  map: Map<K, V>,
): readonly (readonly [K, V])[] {
  const out: (readonly [K, V])[] = []
  const iter = MAP_ENTRIES.call(map) as IterableIterator<[K, V]>
  for (;;) {
    const step = iter.next()
    if (step.done) {
      break
    }
    out.push(step.value)
  }
  return out
}

export function readIntrinsicSetValues<T = unknown>(set: Set<T>): readonly T[] {
  const out: T[] = []
  const iter = SET_VALUES.call(set) as IterableIterator<T>
  for (;;) {
    const step = iter.next()
    if (step.done) {
      break
    }
    out.push(step.value)
  }
  return out
}

export function readFrozenMapEntries(
  value: unknown,
): readonly (readonly [unknown, unknown])[] | undefined {
  if (value === null || value === undefined || typeof value !== 'object') {
    return undefined
  }
  return FROZEN_MAP_SNAPSHOTS.get(value as object)
}

export function readFrozenSetValues(value: unknown): readonly unknown[] | undefined {
  if (value === null || value === undefined || typeof value !== 'object') {
    return undefined
  }
  return FROZEN_SET_SNAPSHOTS.get(value as object)
}

/**
 * Safely reads a plain string data property without invoking getters or Proxy traps.
 * Returns `undefined` for null/primitives, Proxies, accessor properties, or non-string values.
 */
export function readPlainStringProperty(obj: unknown, key: string): string | undefined {
  if (obj === null || obj === undefined || typeof obj !== 'object') {
    return undefined
  }
  if (nodeTypes.isProxy(obj)) {
    return undefined
  }
  let cur: object | null = obj as object
  while (cur !== null && !BUILT_IN_SAFE_PROTOTYPES.has(cur)) {
    if (nodeTypes.isProxy(cur)) {
      return undefined
    }
    const desc = Object.getOwnPropertyDescriptor(cur, key)
    if (desc !== undefined) {
      if (isAccessorDescriptor(desc)) {
        return undefined
      }
      return typeof desc.value === 'string' ? desc.value : undefined
    }
    cur = Object.getPrototypeOf(cur)
  }
  return undefined
}

export function isFrozenMapSnapshot(value: unknown): value is FrozenMapSnapshot<unknown, unknown> {
  return value !== null && typeof value === 'object' && FROZEN_MAP_SNAPSHOTS.has(value as object)
}

export function isFrozenSetSnapshot(value: unknown): value is FrozenSetSnapshot<unknown> {
  return value !== null && typeof value === 'object' && FROZEN_SET_SNAPSHOTS.has(value as object)
}

export function isFrozenTypedArraySnapshot(value: unknown): value is ArrayBufferView {
  return (
    value !== null && typeof value === 'object' && FROZEN_TYPED_ARRAY_SNAPSHOTS.has(value as object)
  )
}

export function isFrozenArrayBufferSnapshot(value: unknown): value is ArrayBuffer {
  return (
    value !== null &&
    typeof value === 'object' &&
    FROZEN_ARRAY_BUFFER_SNAPSHOTS.has(value as object)
  )
}

/**
 * Reads binary bytes strictly through cached intrinsic internal-slot getters (never calling
 * dynamic `.buffer`, `.byteOffset`, `.byteLength`, `.slice()`, or `.constructor.name`).
 */
export function readIntrinsicBinaryBytes(
  value: unknown,
): { readonly constructorName: string; readonly bytes: Uint8Array } | undefined {
  if (value === null || value === undefined || typeof value !== 'object') {
    return undefined
  }
  const obj = value as object
  const frozenView = FROZEN_TYPED_ARRAY_SNAPSHOTS.get(obj)
  if (frozenView !== undefined) {
    return readIntrinsicBinaryBytes(frozenView)
  }
  const frozenBuf = FROZEN_ARRAY_BUFFER_SNAPSHOTS.get(obj)
  if (frozenBuf !== undefined) {
    return readIntrinsicBinaryBytes(frozenBuf)
  }
  if (nodeTypes.isDataView(value)) {
    if (isDetachedBufferOrView(value)) {
      return Object.freeze({
        constructorName: 'DataView',
        bytes: new Uint8Array(0),
      })
    }
    try {
      const buf = DATA_VIEW_BUFFER.call(value)
      const offset = DATA_VIEW_BYTE_OFFSET.call(value)
      const len = DATA_VIEW_BYTE_LENGTH.call(value)
      const copy = new Uint8Array(len)
      if (len > 0) {
        copy.set(new Uint8Array(buf, offset, len))
      }
      return Object.freeze({
        constructorName: 'DataView',
        bytes: copy,
      })
    } catch {
      return Object.freeze({
        constructorName: 'DataView',
        bytes: new Uint8Array(0),
      })
    }
  }
  if (nodeTypes.isTypedArray(value)) {
    const tag = TYPED_ARRAY_TO_STRING_TAG.call(value) ?? 'Uint8Array'
    if (isDetachedBufferOrView(value)) {
      return Object.freeze({
        constructorName: tag,
        bytes: new Uint8Array(0),
      })
    }
    try {
      const buf = TYPED_ARRAY_BUFFER.call(value)
      const offset = TYPED_ARRAY_BYTE_OFFSET.call(value)
      const len = TYPED_ARRAY_BYTE_LENGTH.call(value)
      const copy = new Uint8Array(len)
      if (len > 0) {
        copy.set(new Uint8Array(buf, offset, len))
      }
      return Object.freeze({
        constructorName: tag,
        bytes: copy,
      })
    } catch {
      return Object.freeze({
        constructorName: tag,
        bytes: new Uint8Array(0),
      })
    }
  }
  if (nodeTypes.isArrayBuffer(value)) {
    if (isDetachedBufferOrView(value)) {
      return Object.freeze({
        constructorName: 'ArrayBuffer',
        bytes: new Uint8Array(0),
      })
    }
    try {
      const len = ARRAY_BUFFER_BYTE_LENGTH.call(value)
      const copy = new Uint8Array(len)
      if (len > 0) {
        copy.set(new Uint8Array(value, 0, len))
      }
      return Object.freeze({
        constructorName: 'ArrayBuffer',
        bytes: copy,
      })
    } catch {
      return Object.freeze({
        constructorName: 'ArrayBuffer',
        bytes: new Uint8Array(0),
      })
    }
  }
  return undefined
}

/**
 * Safe read-only byte-copying reader for frozen binary snapshots (TypedArray, DataView, ArrayBuffer).
 * Always copies bytes into a brand-new detached Uint8Array via intrinsic slots so callers can NEVER
 * mutate the backing buffer or spoof getters on a stored snapshot or ArtifactStore entry.
 */
export function readFrozenBinarySnapshot(
  value: unknown,
): { readonly constructorName: string; readonly bytes: Uint8Array } | undefined {
  if (value === null || typeof value !== 'object') {
    return undefined
  }
  const obj = value as object
  const view = FROZEN_TYPED_ARRAY_SNAPSHOTS.get(obj)
  if (view !== undefined) {
    return readIntrinsicBinaryBytes(view)
  }
  const buf = FROZEN_ARRAY_BUFFER_SNAPSHOTS.get(obj)
  if (buf !== undefined) {
    return readIntrinsicBinaryBytes(buf)
  }
  return undefined
}

function freezeArrayBuffer(buf: ArrayBuffer): ArrayBuffer {
  const sourceBuf = FROZEN_ARRAY_BUFFER_SNAPSHOTS.get(buf as object) ?? buf
  let clonedBuf: ArrayBuffer
  if (isDetachedBufferOrView(sourceBuf)) {
    clonedBuf = new ArrayBuffer(0)
  } else {
    try {
      const len = ARRAY_BUFFER_BYTE_LENGTH.call(sourceBuf)
      clonedBuf = new ArrayBuffer(len)
      if (len > 0) {
        new Uint8Array(clonedBuf).set(new Uint8Array(sourceBuf, 0, len))
      }
    } catch {
      clonedBuf = new ArrayBuffer(0)
    }
  }
  const frozenBuf: ArrayBuffer = new Proxy(clonedBuf, {
    get(target, prop, receiver) {
      if (prop === 'then') {
        return undefined
      }
      if (!ARRAY_BUFFER_READ_ALLOWLIST.has(prop)) {
        throw new TypeError(
          `Cannot access non-readonly property '${String(prop)}' on frozen ArrayBuffer snapshot`,
        )
      }
      if (prop === 'constructor') {
        return target.constructor
      }
      if (prop === 'valueOf') {
        return Object.freeze((): ArrayBuffer => frozenBuf)
      }
      if (prop === 'slice') {
        return Object.freeze(
          (...args: Parameters<ArrayBuffer['slice']>): ArrayBuffer =>
            freezeArrayBuffer(ARRAY_BUFFER_SLICE.apply(target, args)),
        )
      }
      const val = Reflect.get(target, prop, target)
      if (typeof val === 'function') {
        return Object.freeze((val as (...args: unknown[]) => unknown).bind(target))
      }
      void receiver
      return val
    },
    set(): never {
      throw new TypeError('Cannot mutate frozen ArrayBuffer snapshot')
    },
    defineProperty(): never {
      throw new TypeError('Cannot mutate frozen ArrayBuffer snapshot')
    },
    deleteProperty(): never {
      throw new TypeError('Cannot mutate frozen ArrayBuffer snapshot')
    },
    setPrototypeOf(): never {
      throw new TypeError('Cannot mutate frozen ArrayBuffer snapshot')
    },
  })
  FROZEN_ARRAY_BUFFER_SNAPSHOTS.set(frozenBuf, clonedBuf)
  return frozenBuf
}

function cloneViewToStandardBuffer(view: ArrayBufferView): {
  readonly clonedBuffer: ArrayBuffer
  readonly clonedView: ArrayBufferView
  readonly isDataView: boolean
} {
  const sourceView = FROZEN_TYPED_ARRAY_SNAPSHOTS.get(view as object) ?? view
  if (nodeTypes.isDataView(sourceView)) {
    if (isDetachedBufferOrView(sourceView)) {
      const emptyBuf = new ArrayBuffer(0)
      return { clonedBuffer: emptyBuf, clonedView: new DataView(emptyBuf), isDataView: true }
    }
    try {
      const buf = DATA_VIEW_BUFFER.call(sourceView)
      const byteOffset = DATA_VIEW_BYTE_OFFSET.call(sourceView)
      const byteLength = DATA_VIEW_BYTE_LENGTH.call(sourceView)
      const clonedBuffer = new ArrayBuffer(byteLength)
      if (byteLength > 0) {
        new Uint8Array(clonedBuffer).set(new Uint8Array(buf, byteOffset, byteLength))
      }
      return { clonedBuffer, clonedView: new DataView(clonedBuffer), isDataView: true }
    } catch {
      const emptyBuf = new ArrayBuffer(0)
      return { clonedBuffer: emptyBuf, clonedView: new DataView(emptyBuf), isDataView: true }
    }
  }
  let clonedBuffer: ArrayBuffer
  if (isDetachedBufferOrView(sourceView)) {
    clonedBuffer = new ArrayBuffer(0)
  } else {
    try {
      const buf = TYPED_ARRAY_BUFFER.call(sourceView)
      const byteOffset = TYPED_ARRAY_BYTE_OFFSET.call(sourceView)
      const byteLength = TYPED_ARRAY_BYTE_LENGTH.call(sourceView)
      clonedBuffer = new ArrayBuffer(byteLength)
      if (byteLength > 0) {
        new Uint8Array(clonedBuffer).set(new Uint8Array(buf, byteOffset, byteLength))
      }
    } catch {
      clonedBuffer = new ArrayBuffer(0)
    }
  }
  const tag = TYPED_ARRAY_TO_STRING_TAG.call(sourceView)
  switch (tag) {
    case 'Int8Array':
      return { clonedBuffer, clonedView: new Int8Array(clonedBuffer), isDataView: false }
    case 'Uint8ClampedArray':
      return { clonedBuffer, clonedView: new Uint8ClampedArray(clonedBuffer), isDataView: false }
    case 'Uint8Array':
      return { clonedBuffer, clonedView: new Uint8Array(clonedBuffer), isDataView: false }
    case 'Int16Array':
      return { clonedBuffer, clonedView: new Int16Array(clonedBuffer), isDataView: false }
    case 'Uint16Array':
      return { clonedBuffer, clonedView: new Uint16Array(clonedBuffer), isDataView: false }
    case 'Int32Array':
      return { clonedBuffer, clonedView: new Int32Array(clonedBuffer), isDataView: false }
    case 'Uint32Array':
      return { clonedBuffer, clonedView: new Uint32Array(clonedBuffer), isDataView: false }
    case 'BigInt64Array':
      return { clonedBuffer, clonedView: new BigInt64Array(clonedBuffer), isDataView: false }
    case 'BigUint64Array':
      return { clonedBuffer, clonedView: new BigUint64Array(clonedBuffer), isDataView: false }
    default:
      return { clonedBuffer, clonedView: new Uint8Array(clonedBuffer), isDataView: false }
  }
}

function freezeArrayBufferView<T extends ArrayBufferView>(view: T): T {
  const { clonedBuffer, clonedView, isDataView } = cloneViewToStandardBuffer(view)

  const frozenProxy = new Proxy(clonedView, {
    get(target, prop, receiver) {
      if (prop === 'then') {
        return undefined
      }
      if (isDataView) {
        if (!DATA_VIEW_READ_ALLOWLIST.has(prop)) {
          throw new TypeError(
            `Cannot access non-readonly property '${String(prop)}' on frozen DataView snapshot`,
          )
        }
      } else {
        const isNumericIndex = typeof prop === 'string' && /^(?:0|[1-9]\d*)$/.test(prop)
        if (!isNumericIndex && !TYPED_ARRAY_READ_ALLOWLIST.has(prop)) {
          throw new TypeError(
            `Cannot access non-readonly property '${String(prop)}' on frozen TypedArray snapshot`,
          )
        }
      }
      if (prop === 'constructor') {
        return target.constructor
      }
      if (prop === 'valueOf') {
        return Object.freeze((): ArrayBufferView => frozenProxy)
      }
      if (prop === 'buffer') {
        return freezeArrayBuffer(clonedBuffer)
      }
      if (prop === 'subarray' || prop === 'slice') {
        const method = Reflect.get(target, prop, target)
        if (typeof method === 'function') {
          return Object.freeze((...args: unknown[]): unknown => {
            const derived = (method as (...a: unknown[]) => unknown).apply(target, args)
            if (ArrayBuffer.isView(derived)) {
              return freezeArrayBufferView(derived)
            }
            return derived
          })
        }
      }
      if (
        prop === 'forEach' ||
        prop === 'every' ||
        prop === 'some' ||
        prop === 'find' ||
        prop === 'findIndex'
      ) {
        const method = Reflect.get(target, prop, target)
        if (typeof method === 'function') {
          return Object.freeze((cb: unknown, thisArg?: unknown): unknown => {
            if (typeof cb !== 'function') {
              throw new TypeError(`${String(prop)} callback must be a function`)
            }
            return (method as (fn: (val: unknown, idx: number) => unknown) => unknown).call(
              target,
              (val: unknown, idx: number) =>
                (cb as (...a: unknown[]) => unknown).call(thisArg, val, idx, frozenProxy),
            )
          })
        }
      }
      if (prop === 'filter' || prop === 'map') {
        const method = Reflect.get(target, prop, target)
        if (typeof method === 'function') {
          return Object.freeze((cb: unknown, thisArg?: unknown): unknown => {
            if (typeof cb !== 'function') {
              throw new TypeError(`${String(prop)} callback must be a function`)
            }
            const derived = (
              method as (fn: (val: unknown, idx: number) => unknown) => unknown
            ).call(
              target,
              (val: unknown, idx: number) =>
                (cb as (...a: unknown[]) => unknown).call(thisArg, val, idx, frozenProxy),
            )
            if (ArrayBuffer.isView(derived)) {
              return freezeArrayBufferView(derived)
            }
            return derived
          })
        }
      }
      if (prop === 'reduce' || prop === 'reduceRight') {
        const method = Reflect.get(target, prop, target)
        if (typeof method === 'function') {
          return Object.freeze((...args: unknown[]): unknown => {
            const cb = args[0]
            if (typeof cb !== 'function') {
              throw new TypeError(`${String(prop)} callback must be a function`)
            }
            const wrapped = (acc: unknown, val: unknown, idx: number): unknown =>
              (cb as (...a: unknown[]) => unknown).call(undefined, acc, val, idx, frozenProxy)
            if (args.length >= 2) {
              return (method as (...a: unknown[]) => unknown).call(target, wrapped, args[1])
            }
            return (method as (...a: unknown[]) => unknown).call(target, wrapped)
          })
        }
      }
      const val = Reflect.get(target, prop, target)
      if (typeof val === 'function') {
        return Object.freeze((val as (...args: unknown[]) => unknown).bind(target))
      }
      void receiver
      return val
    },
    set(): never {
      throw new TypeError('Cannot mutate frozen TypedArray snapshot')
    },
    defineProperty(): never {
      throw new TypeError('Cannot mutate frozen TypedArray snapshot')
    },
    deleteProperty(): never {
      throw new TypeError('Cannot mutate frozen TypedArray snapshot')
    },
    setPrototypeOf(): never {
      throw new TypeError('Cannot mutate frozen TypedArray snapshot')
    },
  })
  FROZEN_TYPED_ARRAY_SNAPSHOTS.set(frozenProxy, clonedView)
  return frozenProxy as unknown as T
}

/**
 * Validates a candidate function, replaces any untrusted caller-supplied own `.prototype`
 * with a fresh boundary-minted frozen object (evicting ES `#private` fields, WebIDL slots,
 * and hidden prototypes), freezes the function, and registers it in `BOUNDARY_SANITIZED_FUNCTIONS`.
 * Fails closed (`false`) if the function is opaque/bound/Proxy/accessor-bearing, has non-standard
 * own keys, has an exotic or non-canonical `.prototype`, or has a pre-frozen untrusted `.prototype`.
 */
export function sanitizeAndFreezeFunction(fn: unknown): boolean {
  if (typeof fn !== 'function') {
    return false
  }
  const fnObj = fn as unknown as object
  const snapMeta = FROZEN_FUNCTION_SNAPSHOTS.get(fnObj)
  if (snapMeta !== undefined) {
    return !snapMeta.opaque && Object.isFrozen(fn) && sanitizeAndFreezeFunction(snapMeta.target)
  }
  if (BOUNDARY_SANITIZED_FUNCTIONS.has(fn)) {
    if (!Object.isFrozen(fn)) {
      return false
    }
    if (Object.prototype.hasOwnProperty.call(fn, 'prototype')) {
      const pDesc = Object.getOwnPropertyDescriptor(fn, 'prototype')
      if (
        pDesc === undefined ||
        isAccessorDescriptor(pDesc) ||
        pDesc.value === null ||
        typeof pDesc.value !== 'object' ||
        !Object.isFrozen(pDesc.value)
      ) {
        return false
      }
    }
    return true
  }
  if (
    nodeTypes.isProxy(fn) ||
    isOpaqueNativeOrBoundFunction(fn) ||
    hasAccessorProperty(fn) ||
    !FUNCTION_SAFE_PROTOTYPES.has(Object.getPrototypeOf(fn))
  ) {
    return false
  }
  let hasOwnProto = false
  let expectedFreshProto: object | undefined
  for (const k of Reflect.ownKeys(fn)) {
    if (!STANDARD_FUNCTION_OWN_KEYS.has(k)) {
      return false
    }
    if (k === 'length') {
      const desc = Object.getOwnPropertyDescriptor(fn, 'length')
      if (desc === undefined || isAccessorDescriptor(desc) || !isNonNegSafeInt(desc.value)) {
        return false
      }
    } else if (k === 'name') {
      const desc = Object.getOwnPropertyDescriptor(fn, 'name')
      if (desc === undefined || isAccessorDescriptor(desc) || typeof desc.value !== 'string') {
        return false
      }
    } else if (k === 'arguments' || k === 'caller') {
      const desc = Object.getOwnPropertyDescriptor(fn, k)
      if (
        desc === undefined ||
        isAccessorDescriptor(desc) ||
        desc.value !== null ||
        desc.writable ||
        desc.enumerable ||
        desc.configurable
      ) {
        return false
      }
    } else if (k === 'prototype') {
      const pDesc = Object.getOwnPropertyDescriptor(fn, 'prototype')
      if (pDesc === undefined || isAccessorDescriptor(pDesc)) {
        return false
      }
      // Reject pre-frozen untrusted fn.prototype (could conceal ES #private fields or hidden slots).
      if (!pDesc.writable) {
        return false
      }
      const pVal = pDesc.value
      if (pVal === null || typeof pVal !== 'object') {
        return false
      }
      if (nodeTypes.isProxy(pVal) || hasAccessorProperty(pVal) || hasExoticInternalSlot(pVal)) {
        return false
      }
      const parentProto = Object.getPrototypeOf(pVal)
      if (
        parentProto !== Object.prototype &&
        parentProto !== GENERATOR_INSTANCE_PROTOTYPE &&
        parentProto !== ASYNC_GENERATOR_INSTANCE_PROTOTYPE
      ) {
        return false
      }
      const pKeys = Reflect.ownKeys(pVal)
      if (pKeys.length > 1) {
        return false
      }
      if (pKeys.length === 1) {
        if (pKeys[0] !== 'constructor') {
          return false
        }
        const cDesc = Object.getOwnPropertyDescriptor(pVal, 'constructor')
        if (
          cDesc === undefined ||
          isAccessorDescriptor(cDesc) ||
          cDesc.enumerable !== false ||
          cDesc.value !== fn
        ) {
          return false
        }
      }
      try {
        const freshProto = Object.create(parentProto) as object
        if (pKeys.length === 1) {
          Object.defineProperty(freshProto, 'constructor', {
            value: fn,
            writable: false,
            enumerable: false,
            configurable: false,
          })
        }
        Object.freeze(freshProto)
        ;(fn as unknown as { prototype?: unknown }).prototype = freshProto
        if ((fn as unknown as { prototype?: unknown }).prototype !== freshProto) {
          return false
        }
        hasOwnProto = true
        expectedFreshProto = freshProto
      } catch {
        return false
      }
    }
  }
  try {
    Object.freeze(fn)
  } catch {
    return false
  }
  if (
    !Object.isFrozen(fn) ||
    !FUNCTION_SAFE_PROTOTYPES.has(Object.getPrototypeOf(fn)) ||
    hasAccessorProperty(fn)
  ) {
    return false
  }
  const afterKeys = Reflect.ownKeys(fn)
  for (let i = 0; i < afterKeys.length; i += 1) {
    const k = afterKeys[i]!
    if (!STANDARD_FUNCTION_OWN_KEYS.has(k)) {
      return false
    }
    if (k === 'length') {
      const desc = Object.getOwnPropertyDescriptor(fn, 'length')
      if (desc === undefined || isAccessorDescriptor(desc) || !isNonNegSafeInt(desc.value)) {
        return false
      }
    } else if (k === 'name') {
      const desc = Object.getOwnPropertyDescriptor(fn, 'name')
      if (desc === undefined || isAccessorDescriptor(desc) || typeof desc.value !== 'string') {
        return false
      }
    } else if (k === 'arguments' || k === 'caller') {
      const desc = Object.getOwnPropertyDescriptor(fn, k)
      if (
        desc === undefined ||
        isAccessorDescriptor(desc) ||
        desc.value !== null ||
        desc.writable ||
        desc.enumerable ||
        desc.configurable
      ) {
        return false
      }
    } else if (k === 'prototype') {
      if (!hasOwnProto || expectedFreshProto === undefined) {
        return false
      }
      const afterDesc = Object.getOwnPropertyDescriptor(fn, 'prototype')
      if (
        afterDesc === undefined ||
        isAccessorDescriptor(afterDesc) ||
        afterDesc.value !== expectedFreshProto ||
        !Object.isFrozen(expectedFreshProto)
      ) {
        return false
      }
    }
  }
  if (hasOwnProto) {
    if (
      expectedFreshProto === undefined ||
      !Object.prototype.hasOwnProperty.call(fn, 'prototype') ||
      (fn as unknown as { prototype?: unknown }).prototype !== expectedFreshProto ||
      !Object.isFrozen(expectedFreshProto)
    ) {
      return false
    }
  }
  BOUNDARY_SANITIZED_FUNCTIONS.add(fn)
  return true
}

function deepSnapshotInner(value: unknown, seen: WeakMap<object, unknown>): unknown {
  if (value === null || value === undefined) {
    return value
  }
  if (typeof value === 'function') {
    const fnObj = value as unknown as object
    if (FROZEN_FUNCTION_SNAPSHOTS.has(fnObj)) {
      return value
    }
    if (seen.has(fnObj)) {
      return seen.get(fnObj)
    }
    let opaque = isOpaqueNativeOrBoundFunction(value) || hasDeepAccessorOrProxy(value)
    const src = opaque ? 'function () { [native code] }' : FUNCTION_TO_STRING.call(value)
    let origName = ''
    let origLength = 0
    if (!opaque) {
      const nameDesc = Object.getOwnPropertyDescriptor(value, 'name')
      if (
        nameDesc !== undefined &&
        !isAccessorDescriptor(nameDesc) &&
        typeof nameDesc.value === 'string'
      ) {
        origName = nameDesc.value
      }
      const lenDesc = Object.getOwnPropertyDescriptor(value, 'length')
      if (
        lenDesc !== undefined &&
        !isAccessorDescriptor(lenDesc) &&
        typeof lenDesc.value === 'number' &&
        Number.isSafeInteger(lenDesc.value) &&
        lenDesc.value >= 0
      ) {
        origLength = lenDesc.value
      }
      if (!sanitizeAndFreezeFunction(value)) {
        opaque = true
      }
    }
    const fn = value as (...args: unknown[]) => unknown
    const wrapped = opaque
      ? Object.freeze((): never => {
          throw new TypeError('Opaque or unsanitized function snapshot cannot be executed')
        })
      : Object.freeze((...args: unknown[]): unknown => fn(...args))
    FROZEN_FUNCTION_SNAPSHOTS.set(wrapped, {
      target: value,
      src,
      name: origName,
      length: origLength,
      opaque,
    })
    seen.set(fnObj, wrapped)
    return wrapped
  }
  if (typeof value !== 'object') {
    return value
  }
  const obj = value as object
  if (seen.has(obj)) {
    return seen.get(obj)
  }

  // Brand-verified existing boundary snapshots: preserve exact identity and proxy wrappers on re-snapshot!
  if (
    FROZEN_TYPED_ARRAY_SNAPSHOTS.has(obj) ||
    FROZEN_ARRAY_BUFFER_SNAPSHOTS.has(obj) ||
    FROZEN_MAP_SNAPSHOTS.has(obj) ||
    FROZEN_SET_SNAPSHOTS.has(obj)
  ) {
    seen.set(obj, obj)
    return obj
  }

  if (!isTrustedFrozenBinaryProxy(obj) && (nodeTypes.isProxy(obj) || hasAccessorProperty(obj))) {
    throw new TypeError('deepImmutableSnapshot rejects Proxy and accessor-bearing objects')
  }

  if (nodeTypes.isArrayBufferView(value)) {
    const frozenView = freezeArrayBufferView(value)
    seen.set(obj, frozenView)
    return frozenView
  }
  if (nodeTypes.isArrayBuffer(value)) {
    const frozenBuf = freezeArrayBuffer(value)
    seen.set(obj, frozenBuf)
    return frozenBuf
  }

  if (nodeTypes.isMap(value)) {
    const frozenEntries: (readonly [unknown, unknown])[] = []
    const backing = new Map<unknown, unknown>()
    const makeEntriesIterator = Object.freeze(
      (): IterableIterator<readonly [unknown, unknown]> => {
        let idx = 0
        const iter: IterableIterator<readonly [unknown, unknown]> = Object.freeze({
          next: Object.freeze((): IteratorResult<readonly [unknown, unknown], undefined> => {
            if (idx < frozenEntries.length) {
              const entry = frozenEntries[idx]!
              idx += 1
              return Object.freeze({ value: entry, done: false as const })
            }
            return Object.freeze({ value: undefined, done: true as const })
          }),
          [Symbol.iterator]: Object.freeze(
            (): IterableIterator<readonly [unknown, unknown]> => iter,
          ),
        })
        return iter
      },
    )
    const snapshot = {
      kind: 'frozen_map_snapshot' as const,
      size: 0,
      entries: frozenEntries as readonly (readonly [unknown, unknown])[],
      get: Object.freeze((k: unknown) => backing.get(k)),
      has: Object.freeze((k: unknown) => backing.has(k)),
      keys: Object.freeze(() => Object.freeze(frozenEntries.map(e => e[0]))),
      values: Object.freeze(() => Object.freeze(frozenEntries.map(e => e[1]))),
      forEach: Object.freeze((cb: (val: unknown, key: unknown) => void) => {
        for (let i = 0; i < frozenEntries.length; i += 1) {
          const entry = frozenEntries[i]!
          cb(entry[1], entry[0])
        }
      }),
      [Symbol.iterator]: makeEntriesIterator,
      set: Object.freeze((): never => {
        throw new TypeError('Cannot mutate frozen Map snapshot')
      }),
      delete: Object.freeze((): never => {
        throw new TypeError('Cannot mutate frozen Map snapshot')
      }),
      clear: Object.freeze((): never => {
        throw new TypeError('Cannot mutate frozen Map snapshot')
      }),
    }
    FROZEN_MAP_SNAPSHOTS.set(snapshot, frozenEntries)
    seen.set(obj, snapshot)
    const rawEntries = readIntrinsicMapEntries(value)
    for (let i = 0; i < rawEntries.length; i += 1) {
      const pair = rawEntries[i]!
      const ck = deepSnapshotInner(pair[0], seen)
      const cv = deepSnapshotInner(pair[1], seen)
      frozenEntries.push(Object.freeze([ck, cv] as const))
      backing.set(ck, cv)
    }
    snapshot.size = frozenEntries.length
    Object.freeze(frozenEntries)
    return Object.freeze(snapshot)
  }

  if (nodeTypes.isSet(value)) {
    const frozenValues: unknown[] = []
    const backing = new Set<unknown>()
    const makeValuesIterator = Object.freeze((): IterableIterator<unknown> => {
      let idx = 0
      const iter: IterableIterator<unknown> = Object.freeze({
        next: Object.freeze((): IteratorResult<unknown, undefined> => {
          if (idx < frozenValues.length) {
            const item = frozenValues[idx]
            idx += 1
            return Object.freeze({ value: item, done: false as const })
          }
          return Object.freeze({ value: undefined, done: true as const })
        }),
        [Symbol.iterator]: Object.freeze((): IterableIterator<unknown> => iter),
      })
      return iter
    })
    const snapshot = {
      kind: 'frozen_set_snapshot' as const,
      size: 0,
      values: frozenValues as readonly unknown[],
      has: Object.freeze((v: unknown) => backing.has(v)),
      forEach: Object.freeze((cb: (val: unknown, val2: unknown) => void) => {
        for (let i = 0; i < frozenValues.length; i += 1) {
          const item = frozenValues[i]
          cb(item, item)
        }
      }),
      [Symbol.iterator]: makeValuesIterator,
      add: Object.freeze((): never => {
        throw new TypeError('Cannot mutate frozen Set snapshot')
      }),
      delete: Object.freeze((): never => {
        throw new TypeError('Cannot mutate frozen Set snapshot')
      }),
      clear: Object.freeze((): never => {
        throw new TypeError('Cannot mutate frozen Set snapshot')
      }),
    }
    FROZEN_SET_SNAPSHOTS.set(snapshot, frozenValues)
    seen.set(obj, snapshot)
    const rawValues = readIntrinsicSetValues(value)
    for (let i = 0; i < rawValues.length; i += 1) {
      const ci = deepSnapshotInner(rawValues[i], seen)
      frozenValues.push(ci)
      backing.add(ci)
    }
    snapshot.size = frozenValues.length
    Object.freeze(frozenValues)
    return Object.freeze(snapshot)
  }

  if (Array.isArray(value)) {
    const cloned: unknown[] = []
    seen.set(obj, cloned)
    for (let i = 0; i < value.length; i += 1) {
      cloned.push(deepSnapshotInner(value[i], seen))
    }
    return Object.freeze(cloned)
  }

  // Preserve immutable kernel value objects (CyclicCoordQuasimetric & TropicalLandmarkQuasimetric)
  // STRICTLY from WeakMap brand data (never reading untrusted properties or calling untrusted methods!).
  const cyclicData = TRUSTED_CYCLIC_COORD_DATA.get(obj)
  if (
    cyclicData !== undefined &&
    Object.getPrototypeOf(obj) === CyclicCoordQuasimetric.prototype &&
    Reflect.ownKeys(obj).length === 0
  ) {
    const mapCopy = new Map<string, bigint>()
    for (let i = 0; i < cyclicData.entries.length; i += 1) {
      const pair = cyclicData.entries[i]!
      mapCopy.set(pair[0], pair[1])
    }
    const clonedCyc = new CyclicCoordQuasimetric(cyclicData.modulus, mapCopy)
    seen.set(obj, clonedCyc)
    return clonedCyc
  }
  const landmarkData = TRUSTED_TROPICAL_LANDMARK_DATA.get(obj)
  if (
    landmarkData !== undefined &&
    Object.getPrototypeOf(obj) === TropicalLandmarkQuasimetric.prototype &&
    Reflect.ownKeys(obj).length === 0
  ) {
    const clonedCycs: CyclicCoordQuasimetric[] = []
    for (let i = 0; i < landmarkData.cyclicCoords.length; i += 1) {
      clonedCycs.push(
        deepSnapshotInner(landmarkData.cyclicCoords[i], seen) as CyclicCoordQuasimetric,
      )
    }
    const clonedLandmark = new TropicalLandmarkQuasimetric({
      keys: landmarkData.keys,
      anchorKeys: landmarkData.anchorKeys,
      forwardTable: landmarkData.forwardTable,
      reverseTable: landmarkData.reverseTable,
      cyclicCoords: clonedCycs,
    })
    seen.set(obj, clonedLandmark)
    return clonedLandmark
  }

  const out: Record<string, unknown> = {}
  seen.set(obj, out)
  for (const key of Object.keys(value as Record<string, unknown>)) {
    Object.defineProperty(out, key, {
      value: deepSnapshotInner((value as Record<string, unknown>)[key], seen),
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  return Object.freeze(out)
}

/**
 * Real cycle-safe deep immutable snapshot cloning.
 * - Uses a WeakMap cycle guard so circular object/Array/Map/Set graphs terminate safely.
 * - Clones TypedArray/DataView bytes into a fresh ArrayBuffer wrapped in a read-only Proxy.
 * - Converts Map and Set instances into iterable frozen views whose mutators fail closed.
 */
export function deepImmutableSnapshot<T>(value: T): T {
  return deepSnapshotInner(value, new WeakMap<object, unknown>()) as T
}

export interface MultiResourceBudget {
  readonly maxSteps: bigint
  readonly maxMemoryUnits: bigint
  readonly maxDescriptionBits: bigint
}

/**
 * Pure Data-Encoded Candidate IR (zero host JS closures).
 * Executed inside the boundary's unbypassable fuel-and-memory-metered VM loop
 * with exact prefix-free serialized description length B_dl = serializedIrBitLength(ir).
 */
export type CandidateIrOp =
  | { readonly op: 'push_obs'; readonly channel: number }
  | { readonly op: 'push_const'; readonly value: bigint }
  | { readonly op: 'cmp_eq' }
  | { readonly op: 'cmp_lt' }
  | { readonly op: 'add' }
  | { readonly op: 'sub' }
  | { readonly op: 'branch'; readonly targetPc: number }
  | { readonly op: 'jump'; readonly targetPc: number }
  | { readonly op: 'emit_action'; readonly actionIndex: number }
  | { readonly op: 'call_macro'; readonly macroId: number }
  | { readonly op: 'halt' }

export interface CandidateIrMacro {
  readonly id: number
  readonly instructions: readonly CandidateIrOp[]
}

export interface DiscreteCandidateIr {
  readonly kind: 'discrete_candidate_ir'
  readonly instructions: readonly CandidateIrOp[]
  readonly macros?: readonly CandidateIrMacro[]
}

export interface CandidateIrExecutionResult<A> {
  readonly actions: readonly A[]
  readonly instructionsExecuted: bigint
  readonly haltedReason:
    | 'halted'
    | 'invalid_ir'
    | 'fuel_exhausted'
    | 'memory_exhausted'
    | 'stack_underflow'
    | 'stack_overflow'
    | 'call_depth_exceeded'
    | 'invalid_jump'
    | 'invalid_action'
    | 'unknown_macro'
    | 'transition_failed'
  readonly finalObs: readonly bigint[]
}

function isTrustedFrozenBinaryProxy(obj: object): boolean {
  return FROZEN_TYPED_ARRAY_SNAPSHOTS.has(obj) || FROZEN_ARRAY_BUFFER_SNAPSHOTS.has(obj)
}

/**
 * Rejects native, `.bind()`-bound, and `Proxy`-wrapped functions whose source collapses to
 * `"function () { [native code] }"` or locks a hidden `this` binding past B_dl / readOnlyView.
 */
export function isOpaqueNativeOrBoundFunction(
  fn: unknown,
  seen: WeakSet<object> = new WeakSet<object>(),
): boolean {
  if (typeof fn !== 'function') {
    return true
  }
  const fnObj = fn as unknown as object
  if (seen.has(fnObj)) {
    return true
  }
  seen.add(fnObj)
  const snapMeta = FROZEN_FUNCTION_SNAPSHOTS.get(fnObj)
  if (snapMeta !== undefined) {
    return snapMeta.opaque || isOpaqueNativeOrBoundFunction(snapMeta.target, seen)
  }
  if (nodeTypes.isProxy(fn)) {
    return true
  }
  try {
    const src = FUNCTION_TO_STRING.call(fn)
    return /\{\s*\[native code\]\s*\}$/.test(src)
  } catch {
    return true
  }
}

/**
 * Walks an object and its entire custom prototype chain (stopping at built-in safe prototypes)
 * checking whether ANY own or inherited property key matches `forbiddenKeys`.
 */
export function hasPrototypeOrOwnTamperKey(
  obj: unknown,
  forbiddenKeys: ReadonlySet<string>,
): boolean {
  if (obj === null || obj === undefined || (typeof obj !== 'object' && typeof obj !== 'function')) {
    return false
  }
  if (isTrustedFrozenBinaryProxy(obj as object)) {
    return false
  }
  if (nodeTypes.isProxy(obj)) {
    return true
  }
  let cur: object | null = obj as object
  while (cur !== null && !BUILT_IN_SAFE_PROTOTYPES.has(cur)) {
    if (nodeTypes.isProxy(cur) && !isTrustedFrozenBinaryProxy(cur)) {
      return true
    }
    for (const k of Reflect.ownKeys(cur)) {
      if (typeof k === 'string' && forbiddenKeys.has(k)) {
        return true
      }
    }
    cur = Object.getPrototypeOf(cur)
  }
  return false
}

/**
 * Detects JS Proxies and getter/setter accessor property descriptors on an object or function
 * (own keys and custom prototype chain) so evaluation boundaries reject TOCTOU getter/Proxy
 * attacks fail-closed without invoking untrusted getters or traps.
 */
export function hasAccessorProperty(obj: unknown, keys?: readonly string[]): boolean {
  if (obj === null || obj === undefined || (typeof obj !== 'object' && typeof obj !== 'function')) {
    return false
  }
  if (isTrustedFrozenBinaryProxy(obj as object)) {
    return false
  }
  if (nodeTypes.isProxy(obj)) {
    return true
  }
  const checked = new Set<string | symbol>()
  let cur: object | null = obj as object
  while (cur !== null && !BUILT_IN_SAFE_PROTOTYPES.has(cur)) {
    if (nodeTypes.isProxy(cur) && !isTrustedFrozenBinaryProxy(cur)) {
      return true
    }
    for (const k of Reflect.ownKeys(cur)) {
      if (checked.has(k)) {
        continue
      }
      checked.add(k)
      const desc = Object.getOwnPropertyDescriptor(cur, k)
      if (desc !== undefined && isAccessorDescriptor(desc)) {
        return true
      }
    }
    if (keys !== undefined) {
      for (const k of keys) {
        const desc = Object.getOwnPropertyDescriptor(cur, k)
        if (desc !== undefined && isAccessorDescriptor(desc)) {
          return true
        }
      }
    }
    cur = Object.getPrototypeOf(cur)
  }
  return false
}

function isCleanPlainArray(arr: unknown): arr is readonly unknown[] {
  return (
    Array.isArray(arr) &&
    Object.getPrototypeOf(arr) === Array.prototype &&
    Object.getOwnPropertySymbols(arr).length === 0
  )
}

/**
 * Cycle-safe recursive check for untrusted JS Proxies, accessor properties, opaque/bound or
 * property-bearing functions, shadowed binary/Map/Set slots, and custom Array iterators anywhere
 * inside an object, array, Map, Set, or FrozenMap/FrozenSet snapshot graph.
 */
export function hasDeepAccessorOrProxy(
  value: unknown,
  seen: WeakSet<object> = new WeakSet<object>(),
): boolean {
  if (value === null || value === undefined) {
    return false
  }
  if (typeof value === 'function') {
    const fnObj = value as unknown as object
    if (seen.has(fnObj)) {
      return false
    }
    seen.add(fnObj)
    const snapMeta = FROZEN_FUNCTION_SNAPSHOTS.get(fnObj)
    if (snapMeta !== undefined) {
      return snapMeta.opaque || hasDeepAccessorOrProxy(snapMeta.target, seen)
    }
    if (
      isOpaqueNativeOrBoundFunction(value) ||
      hasAccessorProperty(value) ||
      !FUNCTION_SAFE_PROTOTYPES.has(Object.getPrototypeOf(value))
    ) {
      return true
    }
    for (const k of Reflect.ownKeys(value)) {
      if (!STANDARD_FUNCTION_OWN_KEYS.has(k)) {
        return true
      }
      if (k === 'length') {
        const desc = Object.getOwnPropertyDescriptor(value, 'length')
        if (desc !== undefined && (isAccessorDescriptor(desc) || !isNonNegSafeInt(desc.value))) {
          return true
        }
      } else if (k === 'name') {
        const desc = Object.getOwnPropertyDescriptor(value, 'name')
        if (desc !== undefined && (isAccessorDescriptor(desc) || typeof desc.value !== 'string')) {
          return true
        }
      } else if (k === 'arguments' || k === 'caller') {
        const desc = Object.getOwnPropertyDescriptor(value, k)
        if (
          desc === undefined ||
          isAccessorDescriptor(desc) ||
          desc.value !== null ||
          desc.writable ||
          desc.enumerable ||
          desc.configurable
        ) {
          return true
        }
      } else if (k === 'prototype') {
        const desc = Object.getOwnPropertyDescriptor(value, 'prototype')
        if (desc !== undefined) {
          if (isAccessorDescriptor(desc)) {
            return true
          }
          if (!BOUNDARY_SANITIZED_FUNCTIONS.has(value) && !desc.writable) {
            return true
          }
          const pVal = desc.value
          if (pVal === null || typeof pVal !== 'object') {
            return true
          }
          if (nodeTypes.isProxy(pVal) || hasAccessorProperty(pVal) || hasExoticInternalSlot(pVal)) {
            return true
          }
          const pProto = Object.getPrototypeOf(pVal)
          if (
            pProto !== Object.prototype &&
            pProto !== GENERATOR_INSTANCE_PROTOTYPE &&
            pProto !== ASYNC_GENERATOR_INSTANCE_PROTOTYPE
          ) {
            return true
          }
          const pKeys = Reflect.ownKeys(pVal)
          if (pKeys.length > 1) {
            return true
          }
          if (pKeys.length === 1) {
            if (pKeys[0] !== 'constructor') {
              return true
            }
            const cDesc = Object.getOwnPropertyDescriptor(pVal, 'constructor')
            if (
              cDesc === undefined ||
              isAccessorDescriptor(cDesc) ||
              cDesc.enumerable !== false ||
              cDesc.value !== value
            ) {
              return true
            }
          }
        }
      }
    }
    return false
  }
  if (typeof value !== 'object') {
    return false
  }
  const obj = value as object
  if (seen.has(obj)) {
    return false
  }
  seen.add(obj)
  if (FROZEN_TYPED_ARRAY_SNAPSHOTS.has(obj) || FROZEN_ARRAY_BUFFER_SNAPSHOTS.has(obj)) {
    return false
  }
  const frozenMapEntries = FROZEN_MAP_SNAPSHOTS.get(obj)
  if (frozenMapEntries !== undefined) {
    for (let i = 0; i < frozenMapEntries.length; i += 1) {
      const pair = frozenMapEntries[i]!
      if (hasDeepAccessorOrProxy(pair[0], seen) || hasDeepAccessorOrProxy(pair[1], seen)) {
        return true
      }
    }
    return false
  }
  const frozenSetValues = FROZEN_SET_SNAPSHOTS.get(obj)
  if (frozenSetValues !== undefined) {
    for (let i = 0; i < frozenSetValues.length; i += 1) {
      if (hasDeepAccessorOrProxy(frozenSetValues[i], seen)) {
        return true
      }
    }
    return false
  }
  if (nodeTypes.isProxy(obj) || hasAccessorProperty(obj)) {
    return true
  }
  if (nodeTypes.isSharedArrayBuffer(value)) {
    return true
  }
  if (nodeTypes.isArrayBuffer(value)) {
    if (
      isDetachedBufferOrView(value) ||
      Object.getPrototypeOf(obj) !== ArrayBuffer.prototype ||
      Reflect.ownKeys(obj).length > 0
    ) {
      return true
    }
    return false
  }
  if (nodeTypes.isDataView(value)) {
    if (
      isDetachedBufferOrView(value) ||
      Object.getPrototypeOf(obj) !== DataView.prototype ||
      Reflect.ownKeys(obj).length > 0
    ) {
      return true
    }
    const backing = DATA_VIEW_BUFFER.call(value)
    return hasDeepAccessorOrProxy(backing, seen)
  }
  if (nodeTypes.isTypedArray(value)) {
    if (
      isDetachedBufferOrView(value) ||
      !ALLOWED_TYPED_ARRAY_PROTOTYPES.has(Object.getPrototypeOf(obj))
    ) {
      return true
    }
    const len = TYPED_ARRAY_LENGTH.call(value)
    for (const k of Reflect.ownKeys(obj)) {
      if (typeof k !== 'string' || !/^(?:0|[1-9]\d*)$/.test(k)) {
        return true
      }
      const idx = Number(k)
      if (!Number.isSafeInteger(idx) || idx < 0 || idx >= len) {
        return true
      }
    }
    const backing = TYPED_ARRAY_BUFFER.call(value)
    return hasDeepAccessorOrProxy(backing, seen)
  }
  if (nodeTypes.isMap(value)) {
    if (Object.getPrototypeOf(obj) !== Map.prototype || Reflect.ownKeys(obj).length > 0) {
      return true
    }
    const entries = readIntrinsicMapEntries(value)
    for (let i = 0; i < entries.length; i += 1) {
      const pair = entries[i]!
      if (hasDeepAccessorOrProxy(pair[0], seen) || hasDeepAccessorOrProxy(pair[1], seen)) {
        return true
      }
    }
    return false
  }
  if (nodeTypes.isSet(value)) {
    if (Object.getPrototypeOf(obj) !== Set.prototype || Reflect.ownKeys(obj).length > 0) {
      return true
    }
    const values = readIntrinsicSetValues(value)
    for (let i = 0; i < values.length; i += 1) {
      if (hasDeepAccessorOrProxy(values[i], seen)) {
        return true
      }
    }
    return false
  }
  if (Array.isArray(value)) {
    if (Object.getPrototypeOf(obj) !== Array.prototype || Object.getOwnPropertySymbols(obj).length > 0) {
      return true
    }
    for (const k of Reflect.ownKeys(obj)) {
      if (k === 'length') {
        continue
      }
      const desc = Object.getOwnPropertyDescriptor(obj, k)
      if (desc !== undefined && (isAccessorDescriptor(desc) || hasDeepAccessorOrProxy(desc.value, seen))) {
        return true
      }
    }
    return false
  }
  const proto = Object.getPrototypeOf(obj)
  if (proto === CyclicCoordQuasimetric.prototype) {
    return !TRUSTED_CYCLIC_COORD_DATA.has(obj) || Reflect.ownKeys(obj).length > 0
  }
  if (proto === TropicalLandmarkQuasimetric.prototype) {
    const landmarkData = TRUSTED_TROPICAL_LANDMARK_DATA.get(obj)
    if (landmarkData === undefined || Reflect.ownKeys(obj).length > 0) {
      return true
    }
    for (let i = 0; i < landmarkData.cyclicCoords.length; i += 1) {
      const cyc = landmarkData.cyclicCoords[i]!
      if (
        !TRUSTED_CYCLIC_COORD_DATA.has(cyc) ||
        Object.getPrototypeOf(cyc) !== CyclicCoordQuasimetric.prototype ||
        Reflect.ownKeys(cyc).length > 0
      ) {
        return true
      }
    }
    return false
  }
  if (hasExoticInternalSlot(obj)) {
    return true
  }
  if (
    proto === Map.prototype ||
    proto === Set.prototype ||
    proto === ArrayBuffer.prototype ||
    proto === DataView.prototype ||
    proto === Array.prototype ||
    proto === TYPED_ARRAY_BASE_PROTOTYPE ||
    ALLOWED_TYPED_ARRAY_PROTOTYPES.has(proto) ||
    FUNCTION_SAFE_PROTOTYPES.has(proto) ||
    TRUSTED_KERNEL_VALUE_PROTOTYPES.has(proto)
  ) {
    return true
  }
  let curProto: object | null = proto
  while (curProto !== null && !BUILT_IN_SAFE_PROTOTYPES.has(curProto)) {
    if (seen.has(curProto)) {
      break
    }
    seen.add(curProto)
    if (nodeTypes.isProxy(curProto) || hasAccessorProperty(curProto) || hasExoticInternalSlot(curProto)) {
      return true
    }
    for (const pk of Reflect.ownKeys(curProto)) {
      const pDesc = Object.getOwnPropertyDescriptor(curProto, pk)
      if (pDesc !== undefined) {
        if (isAccessorDescriptor(pDesc)) {
          return true
        }
        if (hasDeepAccessorOrProxy(pDesc.value, seen)) {
          return true
        }
      }
    }
    curProto = Object.getPrototypeOf(curProto)
  }
  if (curProto !== null && curProto !== Object.prototype) {
    return true
  }
  for (const k of Reflect.ownKeys(obj)) {
    const desc = Object.getOwnPropertyDescriptor(obj, k)
    if (desc !== undefined && (isAccessorDescriptor(desc) || hasDeepAccessorOrProxy(desc.value, seen))) {
      return true
    }
  }
  return false
}

function arrayExtraOwnKeys(arr: readonly unknown[]): {
  readonly keys: readonly string[]
  readonly hasNonEnumerable: boolean
} {
  const out: string[] = []
  let hasNonEnumerable = false
  for (const k of Reflect.ownKeys(arr)) {
    if (k === 'length') {
      continue
    }
    if (typeof k === 'symbol') {
      hasNonEnumerable = true
      continue
    }
    const desc = Object.getOwnPropertyDescriptor(arr, k)
    if (desc !== undefined && !desc.enumerable) {
      hasNonEnumerable = true
    }
    if (!/^(?:0|[1-9]\d*)$/.test(k)) {
      out.push(k)
      continue
    }
    const idx = Number(k)
    if (!Number.isSafeInteger(idx) || idx < 0 || idx >= arr.length) {
      out.push(k)
    }
  }
  out.sort()
  return { keys: out, hasNonEnumerable }
}

function isNonNegSafeInt(n: unknown): n is number {
  return typeof n === 'number' && Number.isInteger(n) && n >= 0 && Number.isSafeInteger(n)
}

function validateIrOp(inst: unknown): {
  readonly valid: boolean
  readonly hasExtraKeys: boolean
  readonly hasNonEnumerable?: boolean
} {
  if (
    inst === null ||
    typeof inst !== 'object' ||
    Array.isArray(inst) ||
    !isPlainObjectPrototype(inst) ||
    hasAccessorProperty(inst) ||
    Object.getOwnPropertySymbols(inst).length > 0
  ) {
    return { valid: false, hasExtraKeys: false }
  }
  const rec = inst as Record<string, unknown>
  const ownKeys = Reflect.ownKeys(rec).filter((k): k is string => typeof k === 'string')
  const hasNonEnumerable = hasNonEnumerableOrSymbolOwnKey(rec)
  switch (rec.op) {
    case 'push_obs':
      return {
        valid: isNonNegSafeInt(rec.channel) && !hasNonEnumerable,
        hasExtraKeys: hasNonEnumerable || ownKeys.some(k => k !== 'op' && k !== 'channel'),
        hasNonEnumerable,
      }
    case 'push_const':
      return {
        valid: typeof rec.value === 'bigint' && !hasNonEnumerable,
        hasExtraKeys: hasNonEnumerable || ownKeys.some(k => k !== 'op' && k !== 'value'),
        hasNonEnumerable,
      }
    case 'cmp_eq':
    case 'cmp_lt':
    case 'add':
    case 'sub':
    case 'halt':
      return {
        valid: !hasNonEnumerable,
        hasExtraKeys: hasNonEnumerable || ownKeys.some(k => k !== 'op'),
        hasNonEnumerable,
      }
    case 'branch':
    case 'jump':
      return {
        valid: isNonNegSafeInt(rec.targetPc) && !hasNonEnumerable,
        hasExtraKeys: hasNonEnumerable || ownKeys.some(k => k !== 'op' && k !== 'targetPc'),
        hasNonEnumerable,
      }
    case 'emit_action':
      return {
        valid: isNonNegSafeInt(rec.actionIndex) && !hasNonEnumerable,
        hasExtraKeys: hasNonEnumerable || ownKeys.some(k => k !== 'op' && k !== 'actionIndex'),
        hasNonEnumerable,
      }
    case 'call_macro':
      return {
        valid: isNonNegSafeInt(rec.macroId) && !hasNonEnumerable,
        hasExtraKeys: hasNonEnumerable || ownKeys.some(k => k !== 'op' && k !== 'macroId'),
        hasNonEnumerable,
      }
    default:
      return { valid: false, hasExtraKeys: hasNonEnumerable, hasNonEnumerable }
  }
}

export function validateDiscreteCandidateIr(ir: unknown): {
  readonly valid: boolean
  readonly hasExtraKeys: boolean
  readonly reason?: string
} {
  if (ir === null || typeof ir !== 'object' || Array.isArray(ir)) {
    return { valid: false, hasExtraKeys: false, reason: 'not_an_object' }
  }
  if (!isPlainObjectPrototype(ir)) {
    return { valid: false, hasExtraKeys: false, reason: 'non_plain_prototype' }
  }
  if (hasAccessorProperty(ir) || Object.getOwnPropertySymbols(ir).length > 0) {
    return { valid: false, hasExtraKeys: false, reason: 'accessor_property' }
  }
  const rec = ir as Record<string, unknown>
  if (hasNonEnumerableOrSymbolOwnKey(rec)) {
    return { valid: false, hasExtraKeys: true, reason: 'non_enumerable_property' }
  }
  if (rec.kind !== 'discrete_candidate_ir' || !Array.isArray(rec.instructions)) {
    return { valid: false, hasExtraKeys: false, reason: 'invalid_shape' }
  }
  if (!isCleanPlainArray(rec.instructions) || hasAccessorProperty(rec.instructions)) {
    return { valid: false, hasExtraKeys: false, reason: 'instructions_accessor' }
  }
  const instArrExtra = arrayExtraOwnKeys(rec.instructions)
  if (instArrExtra.hasNonEnumerable) {
    return { valid: false, hasExtraKeys: true, reason: 'non_enumerable_property' }
  }
  const rootOwnKeys = Reflect.ownKeys(rec).filter((k): k is string => typeof k === 'string')
  let hasExtraKeys =
    rootOwnKeys.some(k => k !== 'kind' && k !== 'instructions' && k !== 'macros') ||
    instArrExtra.keys.length > 0
  for (let i = 0; i < rec.instructions.length; i += 1) {
    const check = validateIrOp(rec.instructions[i])
    if (check.hasExtraKeys) {
      hasExtraKeys = true
    }
    if (!check.valid) {
      return {
        valid: false,
        hasExtraKeys,
        reason: check.hasNonEnumerable ? 'non_enumerable_property' : 'invalid_instruction',
      }
    }
  }
  if (rec.macros !== undefined) {
    if (!isCleanPlainArray(rec.macros) || hasAccessorProperty(rec.macros)) {
      return { valid: false, hasExtraKeys, reason: 'invalid_macros' }
    }
    const macArrExtra = arrayExtraOwnKeys(rec.macros)
    if (macArrExtra.hasNonEnumerable) {
      return { valid: false, hasExtraKeys: true, reason: 'non_enumerable_property' }
    }
    if (macArrExtra.keys.length > 0) {
      hasExtraKeys = true
    }
    const seenMacroIds = new Set<number>()
    for (let mi = 0; mi < rec.macros.length; mi += 1) {
      const mac = rec.macros[mi]
      if (
        mac === null ||
        typeof mac !== 'object' ||
        Array.isArray(mac) ||
        !isPlainObjectPrototype(mac) ||
        hasAccessorProperty(mac) ||
        Object.getOwnPropertySymbols(mac).length > 0
      ) {
        return { valid: false, hasExtraKeys, reason: 'invalid_macro_entry' }
      }
      const mRec = mac as Record<string, unknown>
      if (hasNonEnumerableOrSymbolOwnKey(mRec)) {
        return { valid: false, hasExtraKeys: true, reason: 'non_enumerable_property' }
      }
      if (!isNonNegSafeInt(mRec.id)) {
        return { valid: false, hasExtraKeys, reason: 'negative_or_invalid_macro_id' }
      }
      if (seenMacroIds.has(mRec.id)) {
        return { valid: false, hasExtraKeys, reason: 'duplicate_macro_id' }
      }
      seenMacroIds.add(mRec.id)
      if (!isCleanPlainArray(mRec.instructions) || hasAccessorProperty(mRec.instructions)) {
        return { valid: false, hasExtraKeys, reason: 'invalid_macro_instructions' }
      }
      const mInstExtra = arrayExtraOwnKeys(mRec.instructions)
      if (mInstExtra.hasNonEnumerable) {
        return { valid: false, hasExtraKeys: true, reason: 'non_enumerable_property' }
      }
      const mOwnKeys = Reflect.ownKeys(mRec).filter((k): k is string => typeof k === 'string')
      if (
        mOwnKeys.some(k => k !== 'id' && k !== 'instructions') ||
        mInstExtra.keys.length > 0
      ) {
        hasExtraKeys = true
      }
      for (let ii = 0; ii < mRec.instructions.length; ii += 1) {
        const check = validateIrOp(mRec.instructions[ii])
        if (check.hasExtraKeys) {
          hasExtraKeys = true
        }
        if (!check.valid) {
          return {
            valid: false,
            hasExtraKeys,
            reason: check.hasNonEnumerable ? 'non_enumerable_property' : 'invalid_macro_instruction',
          }
        }
      }
    }
  }
  return { valid: true, hasExtraKeys }
}

export function isValidDiscreteCandidateIr(ir: unknown): ir is DiscreteCandidateIr {
  const check = validateDiscreteCandidateIr(ir)
  return check.valid && !check.hasExtraKeys
}

function irOpBitLength(inst: CandidateIrOp): bigint {
  // 4-bit prefix-free opcode tag (11 opcodes <= 16) + injective Elias-gamma operands
  // Fail closed on any negative or non-integer unsigned index operand!
  switch (inst.op) {
    case 'push_obs':
      if (!isNonNegSafeInt(inst.channel)) {
        throw new RangeError(`DiscreteCandidateIr push_obs channel must be a non-negative integer, got ${String(inst.channel)}`)
      }
      return 4n + eliasGammaNonNegBits(BigInt(inst.channel))
    case 'push_const':
      return 4n + eliasGammaSignedBits(inst.value)
    case 'cmp_eq':
    case 'cmp_lt':
    case 'add':
    case 'sub':
    case 'halt':
      return 4n
    case 'branch':
    case 'jump':
      if (!isNonNegSafeInt(inst.targetPc)) {
        throw new RangeError(`DiscreteCandidateIr ${inst.op} targetPc must be a non-negative integer, got ${String(inst.targetPc)}`)
      }
      return 4n + eliasGammaNonNegBits(BigInt(inst.targetPc))
    case 'emit_action':
      if (!isNonNegSafeInt(inst.actionIndex)) {
        throw new RangeError(`DiscreteCandidateIr emit_action actionIndex must be a non-negative integer, got ${String(inst.actionIndex)}`)
      }
      return 4n + eliasGammaNonNegBits(BigInt(inst.actionIndex))
    case 'call_macro':
      if (!isNonNegSafeInt(inst.macroId)) {
        throw new RangeError(`DiscreteCandidateIr call_macro macroId must be a non-negative integer, got ${String(inst.macroId)}`)
      }
      return 4n + eliasGammaNonNegBits(BigInt(inst.macroId))
  }
}

function serializedIrCoreBitLength(ir: DiscreteCandidateIr): bigint {
  const macros = ir.macros ?? []
  let bits =
    eliasGammaNonNegBits(BigInt(ir.instructions.length)) +
    eliasGammaNonNegBits(BigInt(macros.length))
  for (let i = 0; i < ir.instructions.length; i += 1) {
    bits += irOpBitLength(ir.instructions[i]!)
  }
  const sortedMacros: CandidateIrMacro[] = []
  for (let i = 0; i < macros.length; i += 1) {
    sortedMacros.push(macros[i]!)
  }
  sortedMacros.sort((a, b) => a.id - b.id)
  for (let mi = 0; mi < sortedMacros.length; mi += 1) {
    const mac = sortedMacros[mi]!
    bits +=
      eliasGammaNonNegBits(BigInt(mac.id)) +
      eliasGammaNonNegBits(BigInt(mac.instructions.length))
    for (let ii = 0; ii < mac.instructions.length; ii += 1) {
      bits += irOpBitLength(mac.instructions[ii]!)
    }
  }
  // Self-delimiting stop token
  return bits + 1n
}

/**
 * Exact prefix-free serialized bit length of a Pure Data-Encoded DiscreteCandidateIr.
 * Satisfies Kraft's inequality over all finite valid IR programs (includes self-delimiting
 * length prefixes + dedicated stop token bit; rejects negative indices, duplicate macro IDs,
 * and extra keys fail-closed).
 */
export function serializedIrBitLength(ir: DiscreteCandidateIr): bigint {
  const check = validateDiscreteCandidateIr(ir)
  if (!check.valid || check.hasExtraKeys) {
    throw new RangeError(
      `Invalid DiscreteCandidateIr (${check.hasExtraKeys && check.valid ? 'extra_keys_forbidden' : (check.reason ?? 'unknown')})`,
    )
  }
  return serializedIrCoreBitLength(ir)
}

/**
 * Canonical deterministic structural bit length for any discrete candidate structure.
 * Used as a fallback B_dl measurement when a candidate does not provide a DiscreteCandidateIr.
 */
export function canonicalValueDescriptionBits(value: unknown): bigint {
  const measure = (v: unknown, seen: Set<object>): bigint => {
    if (v === null || v === undefined) {
      return 2n
    }
    if (typeof v === 'boolean') {
      return 2n
    }
    if (typeof v === 'bigint') {
      return 3n + eliasGammaSignedBits(v)
    }
    if (typeof v === 'number') {
      if (Number.isSafeInteger(v)) {
        return 4n + eliasGammaSignedBits(BigInt(v))
      }
      return 68n
    }
    if (typeof v === 'string') {
      return 3n + stringPrefixFreeBits(v)
    }
    if (typeof v === 'function') {
      const fnObj = v as unknown as object
      if (seen.has(fnObj)) {
        return 4n
      }
      seen.add(fnObj)
      const snapMeta = FROZEN_FUNCTION_SNAPSHOTS.get(fnObj)
      const targetFn = snapMeta !== undefined ? snapMeta.target : v
      const src = snapMeta !== undefined ? snapMeta.src : FUNCTION_TO_STRING.call(v)
      let bits = 4n + stringPrefixFreeBits(src)
      let fnName = ''
      let fnLength = 0
      if (snapMeta !== undefined) {
        fnName = snapMeta.name
        fnLength = snapMeta.length
      } else {
        const nameDesc = Object.getOwnPropertyDescriptor(v, 'name')
        if (
          nameDesc !== undefined &&
          !isAccessorDescriptor(nameDesc) &&
          typeof nameDesc.value === 'string'
        ) {
          fnName = nameDesc.value
        }
        const lenDesc = Object.getOwnPropertyDescriptor(v, 'length')
        if (
          lenDesc !== undefined &&
          !isAccessorDescriptor(lenDesc) &&
          typeof lenDesc.value === 'number' &&
          Number.isSafeInteger(lenDesc.value) &&
          lenDesc.value >= 0
        ) {
          fnLength = lenDesc.value
        }
      }
      if (fnName.length > 0 && !src.includes(fnName)) {
        bits += stringPrefixFreeBits(fnName)
      }
      if (fnLength > 0) {
        bits += eliasGammaNonNegBits(BigInt(fnLength))
      }
      const extraItems: { readonly keyName: string; readonly val: unknown }[] = []
      for (const k of Reflect.ownKeys(targetFn)) {
        if (k === 'length' || k === 'name') {
          continue
        }
        const desc = Object.getOwnPropertyDescriptor(targetFn, k)
        if (desc === undefined || isAccessorDescriptor(desc)) {
          continue
        }
        if (k === 'arguments' || k === 'caller') {
          if (desc.value === null && !desc.writable && !desc.enumerable && !desc.configurable) {
            continue
          }
        }
        if (k === 'prototype') {
          const pVal = desc.value
          if (
            BOUNDARY_SANITIZED_FUNCTIONS.has(targetFn) &&
            pVal !== null &&
            typeof pVal === 'object' &&
            !nodeTypes.isProxy(pVal) &&
            !hasAccessorProperty(pVal) &&
            !hasExoticInternalSlot(pVal)
          ) {
            const pProto = Object.getPrototypeOf(pVal)
            if (
              pProto === Object.prototype ||
              pProto === GENERATOR_INSTANCE_PROTOTYPE ||
              pProto === ASYNC_GENERATOR_INSTANCE_PROTOTYPE
            ) {
              const pKeys = Reflect.ownKeys(pVal)
              if (pKeys.length === 0) {
                continue
              }
              if (pKeys.length === 1 && pKeys[0] === 'constructor') {
                const cDesc = Object.getOwnPropertyDescriptor(pVal, 'constructor')
                if (
                  cDesc !== undefined &&
                  !isAccessorDescriptor(cDesc) &&
                  cDesc.enumerable === false &&
                  cDesc.value === targetFn
                ) {
                  continue
                }
              }
            }
          }
        }
        const keyName = typeof k === 'symbol' ? `sym:${k.description ?? ''}` : k
        extraItems.push({ keyName, val: desc.value })
      }
      extraItems.sort((a, b) => (a.keyName < b.keyName ? -1 : a.keyName > b.keyName ? 1 : 0))
      if (extraItems.length > 0) {
        bits += eliasGammaNonNegBits(BigInt(extraItems.length))
        for (let i = 0; i < extraItems.length; i += 1) {
          const item = extraItems[i]!
          bits += stringPrefixFreeBits(item.keyName) + measure(item.val, seen)
        }
      }
      return bits
    }
    if (typeof v === 'object') {
      const obj = v as object
      if (seen.has(obj)) {
        return 4n
      }
      seen.add(obj)
      const unwrappedView = FROZEN_TYPED_ARRAY_SNAPSHOTS.get(obj)
      if (unwrappedView !== undefined) {
        const len = nodeTypes.isDataView(unwrappedView)
          ? DATA_VIEW_BYTE_LENGTH.call(unwrappedView)
          : TYPED_ARRAY_BYTE_LENGTH.call(unwrappedView)
        return 4n + eliasGammaNonNegBits(BigInt(len)) + BigInt(len) * 8n
      }
      const unwrappedBuf = FROZEN_ARRAY_BUFFER_SNAPSHOTS.get(obj)
      if (unwrappedBuf !== undefined) {
        const len = ARRAY_BUFFER_BYTE_LENGTH.call(unwrappedBuf)
        return 4n + eliasGammaNonNegBits(BigInt(len)) + BigInt(len) * 8n
      }
      if (nodeTypes.isDataView(v)) {
        let len = 0
        if (!isDetachedBufferOrView(v)) {
          try {
            len = DATA_VIEW_BYTE_LENGTH.call(v)
          } catch {
            len = 0
          }
        }
        let bits = 4n + eliasGammaNonNegBits(BigInt(len)) + BigInt(len) * 8n
        const extraKeys = Object.keys(v).sort()
        if (extraKeys.length > 0) {
          bits += eliasGammaNonNegBits(BigInt(extraKeys.length))
          const rec = v as unknown as Record<string, unknown>
          for (let i = 0; i < extraKeys.length; i += 1) {
            const k = extraKeys[i]!
            bits += stringPrefixFreeBits(k) + measure(rec[k], seen)
          }
        }
        return bits
      }
      if (nodeTypes.isTypedArray(v)) {
        let byteLen = 0
        let elemLen = 0
        if (!isDetachedBufferOrView(v)) {
          try {
            byteLen = TYPED_ARRAY_BYTE_LENGTH.call(v)
            elemLen = TYPED_ARRAY_LENGTH.call(v)
          } catch {
            byteLen = 0
            elemLen = 0
          }
        }
        let bits = 4n + eliasGammaNonNegBits(BigInt(byteLen)) + BigInt(byteLen) * 8n
        const extraKeys: string[] = []
        for (const k of Object.keys(v)) {
          if (!/^(?:0|[1-9]\d*)$/.test(k)) {
            extraKeys.push(k)
            continue
          }
          const idx = Number(k)
          if (!Number.isSafeInteger(idx) || idx < 0 || idx >= elemLen) {
            extraKeys.push(k)
          }
        }
        extraKeys.sort()
        if (extraKeys.length > 0) {
          bits += eliasGammaNonNegBits(BigInt(extraKeys.length))
          const rec = v as unknown as Record<string, unknown>
          for (let i = 0; i < extraKeys.length; i += 1) {
            const k = extraKeys[i]!
            bits += stringPrefixFreeBits(k) + measure(rec[k], seen)
          }
        }
        return bits
      }
      if (nodeTypes.isArrayBuffer(v)) {
        let len = 0
        if (!isDetachedBufferOrView(v)) {
          try {
            len = ARRAY_BUFFER_BYTE_LENGTH.call(v)
          } catch {
            len = 0
          }
        }
        let bits = 4n + eliasGammaNonNegBits(BigInt(len)) + BigInt(len) * 8n
        const extraKeys = Object.keys(v).sort()
        if (extraKeys.length > 0) {
          bits += eliasGammaNonNegBits(BigInt(extraKeys.length))
          const rec = v as unknown as Record<string, unknown>
          for (let i = 0; i < extraKeys.length; i += 1) {
            const k = extraKeys[i]!
            bits += stringPrefixFreeBits(k) + measure(rec[k], seen)
          }
        }
        return bits
      }
      if (nodeTypes.isMap(v)) {
        const entries = readIntrinsicMapEntries(v)
        let bits = 4n + eliasGammaNonNegBits(BigInt(MAP_SIZE.call(v)))
        for (let i = 0; i < entries.length; i += 1) {
          const pair = entries[i]!
          bits += measure(pair[0], seen) + measure(pair[1], seen)
        }
        const extraKeys = Object.keys(v).sort()
        if (extraKeys.length > 0) {
          bits += eliasGammaNonNegBits(BigInt(extraKeys.length))
          const rec = v as unknown as Record<string, unknown>
          for (let i = 0; i < extraKeys.length; i += 1) {
            const k = extraKeys[i]!
            bits += stringPrefixFreeBits(k) + measure(rec[k], seen)
          }
        }
        return bits
      }
      if (nodeTypes.isSet(v)) {
        const items = readIntrinsicSetValues(v)
        let bits = 4n + eliasGammaNonNegBits(BigInt(SET_SIZE.call(v)))
        for (let i = 0; i < items.length; i += 1) {
          bits += measure(items[i], seen)
        }
        const extraKeys = Object.keys(v).sort()
        if (extraKeys.length > 0) {
          bits += eliasGammaNonNegBits(BigInt(extraKeys.length))
          const rec = v as unknown as Record<string, unknown>
          for (let i = 0; i < extraKeys.length; i += 1) {
            const k = extraKeys[i]!
            bits += stringPrefixFreeBits(k) + measure(rec[k], seen)
          }
        }
        return bits
      }
      if (Array.isArray(v)) {
        let bits = 4n + eliasGammaNonNegBits(BigInt(v.length))
        for (let i = 0; i < v.length; i += 1) {
          bits += measure(v[i], seen)
        }
        const extraKeys = arrayExtraOwnKeys(v).keys
        if (extraKeys.length > 0) {
          bits += eliasGammaNonNegBits(BigInt(extraKeys.length))
          for (let i = 0; i < extraKeys.length; i += 1) {
            const k = extraKeys[i]!
            const desc = Object.getOwnPropertyDescriptor(v, k)
            if (desc !== undefined && !isAccessorDescriptor(desc)) {
              bits += stringPrefixFreeBits(k) + measure(desc.value, seen)
            }
          }
        }
        return bits
      }
      const frozenEntries = FROZEN_MAP_SNAPSHOTS.get(obj)
      if (frozenEntries !== undefined) {
        let bits = 4n + eliasGammaNonNegBits(BigInt(frozenEntries.length))
        for (let i = 0; i < frozenEntries.length; i += 1) {
          const entry = frozenEntries[i]!
          bits += measure(entry[0], seen) + measure(entry[1], seen)
        }
        return bits
      }
      const frozenItems = FROZEN_SET_SNAPSHOTS.get(obj)
      if (frozenItems !== undefined) {
        let bits = 4n + eliasGammaNonNegBits(BigInt(frozenItems.length))
        for (let i = 0; i < frozenItems.length; i += 1) {
          bits += measure(frozenItems[i], seen)
        }
        return bits
      }
      const cyclicData = TRUSTED_CYCLIC_COORD_DATA.get(obj)
      if (cyclicData !== undefined) {
        let bits =
          4n +
          stringPrefixFreeBits('CyclicCoordQuasimetric') +
          eliasGammaSignedBits(cyclicData.modulus) +
          eliasGammaNonNegBits(BigInt(cyclicData.entries.length))
        for (let i = 0; i < cyclicData.entries.length; i += 1) {
          const pair = cyclicData.entries[i]!
          bits += stringPrefixFreeBits(pair[0]) + eliasGammaSignedBits(pair[1])
        }
        return bits
      }
      const landmarkData = TRUSTED_TROPICAL_LANDMARK_DATA.get(obj)
      if (landmarkData !== undefined) {
        return (
          4n +
          stringPrefixFreeBits('TropicalLandmarkQuasimetric') +
          measure(landmarkData.keys, seen) +
          measure(landmarkData.anchorKeys, seen) +
          measure(landmarkData.forwardTable, seen) +
          measure(landmarkData.reverseTable, seen) +
          measure(landmarkData.cyclicCoords, seen)
        )
      }
      if (nodeTypes.isSharedArrayBuffer(v) && SHARED_ARRAY_BUFFER_BYTE_LENGTH !== undefined) {
        const len = SHARED_ARRAY_BUFFER_BYTE_LENGTH.call(v)
        return 4n + eliasGammaNonNegBits(BigInt(len)) + BigInt(len) * 8n
      }
      if (nodeTypes.isBigIntObject(v)) {
        return 4n + eliasGammaSignedBits(BIGINT_VALUE_OF.call(v))
      }
      if (nodeTypes.isStringObject(v)) {
        return 4n + stringPrefixFreeBits(STRING_VALUE_OF.call(v))
      }
      if (nodeTypes.isNumberObject(v)) {
        return 4n + measure(NUMBER_VALUE_OF.call(v), seen)
      }
      if (nodeTypes.isBooleanObject(v)) {
        return 4n
      }
      if (nodeTypes.isSymbolObject(v)) {
        return 4n + stringPrefixFreeBits(SYMBOL_VALUE_OF.call(v).description ?? '')
      }
      if (URL_HREF_GET !== undefined) {
        try {
          const href = URL_HREF_GET.call(v as URL)
          return 4n + stringPrefixFreeBits(href)
        } catch {
          // Not a URL
        }
      }
      if (URL_SEARCH_PARAMS_TO_STRING !== undefined) {
        try {
          const qs = URL_SEARCH_PARAMS_TO_STRING.call(v as URLSearchParams)
          return 4n + stringPrefixFreeBits(qs)
        } catch {
          // Not a URLSearchParams
        }
      }
      if (WASM_MEMORY_BUFFER_GET !== undefined) {
        try {
          const memBuf = WASM_MEMORY_BUFFER_GET.call(obj)
          const len = ARRAY_BUFFER_BYTE_LENGTH.call(memBuf)
          return 4n + eliasGammaNonNegBits(BigInt(len)) + BigInt(len) * 8n
        } catch {
          // Not a WebAssembly.Memory
        }
      }
      if (WEAK_REF_DEREF !== undefined) {
        try {
          const derefVal = WEAK_REF_DEREF.call(v as WeakRef<WeakKey>)
          return 4n + measure(derefVal, seen)
        } catch {
          // Not a WeakRef
        }
      }
      const readOwnEntries = (targetObj: object): readonly { readonly keyName: string; readonly val: unknown }[] => {
        const list: { readonly keyName: string; readonly val: unknown }[] = []
        for (const k of Reflect.ownKeys(targetObj)) {
          const desc = Object.getOwnPropertyDescriptor(targetObj, k)
          if (desc === undefined || isAccessorDescriptor(desc)) {
            continue
          }
          const keyName = typeof k === 'symbol' ? `sym:${k.description ?? ''}` : k
          list.push({ keyName, val: desc.value })
        }
        list.sort((a, b) => (a.keyName < b.keyName ? -1 : a.keyName > b.keyName ? 1 : 0))
        return list
      }
      const rec = v as Record<string, unknown>
      if (rec.kind === 'discrete_candidate_ir' && Array.isArray(rec.instructions)) {
        const irValidation = validateDiscreteCandidateIr(v)
        if (irValidation.valid && !irValidation.hasExtraKeys) {
          return serializedIrCoreBitLength(v as DiscreteCandidateIr)
        }
        // Any extra own properties (enumerable OR non-enumerable) on root/instructions/macros (or invalid IR)
        // MUST be billed in full using separate seen copies!
        const ownEntries = readOwnEntries(obj)
        const fullSeen = new Set(seen)
        let fullBits = 4n + eliasGammaNonNegBits(BigInt(ownEntries.length))
        for (let i = 0; i < ownEntries.length; i += 1) {
          const entry = ownEntries[i]!
          fullBits += stringPrefixFreeBits(entry.keyName) + measure(entry.val, fullSeen)
        }
        if (irValidation.valid) {
          const extraSeen = new Set(seen)
          let irPlusExtra = serializedIrCoreBitLength(v as DiscreteCandidateIr)
          for (let i = 0; i < ownEntries.length; i += 1) {
            const entry = ownEntries[i]!
            if (entry.keyName !== 'kind' && entry.keyName !== 'instructions' && entry.keyName !== 'macros') {
              irPlusExtra += stringPrefixFreeBits(entry.keyName) + measure(entry.val, extraSeen)
            }
          }
          const instExtra = arrayExtraOwnKeys(rec.instructions).keys
          for (let i = 0; i < instExtra.length; i += 1) {
            const k = instExtra[i]!
            const desc = Object.getOwnPropertyDescriptor(rec.instructions, k)
            if (desc !== undefined && !isAccessorDescriptor(desc)) {
              irPlusExtra += stringPrefixFreeBits(k) + measure(desc.value, extraSeen)
            }
          }
          if (Array.isArray(rec.macros)) {
            const macArrExtra = arrayExtraOwnKeys(rec.macros).keys
            for (let i = 0; i < macArrExtra.length; i += 1) {
              const k = macArrExtra[i]!
              const desc = Object.getOwnPropertyDescriptor(rec.macros, k)
              if (desc !== undefined && !isAccessorDescriptor(desc)) {
                irPlusExtra += stringPrefixFreeBits(k) + measure(desc.value, extraSeen)
              }
            }
            for (let mi = 0; mi < rec.macros.length; mi += 1) {
              const mac = rec.macros[mi]
              if (
                mac !== null &&
                typeof mac === 'object' &&
                Array.isArray((mac as Record<string, unknown>).instructions)
              ) {
                const mInst = (mac as Record<string, unknown>).instructions as readonly unknown[]
                const mInstExtra = arrayExtraOwnKeys(mInst).keys
                for (let i = 0; i < mInstExtra.length; i += 1) {
                  const k = mInstExtra[i]!
                  const desc = Object.getOwnPropertyDescriptor(mInst, k)
                  if (desc !== undefined && !isAccessorDescriptor(desc)) {
                    irPlusExtra += stringPrefixFreeBits(k) + measure(desc.value, extraSeen)
                  }
                }
              }
            }
          }
          return fullBits > irPlusExtra ? fullBits : irPlusExtra
        }
        return fullBits
      }
      const ownEntries = readOwnEntries(obj)
      let bits = 4n + eliasGammaNonNegBits(BigInt(ownEntries.length))
      for (let i = 0; i < ownEntries.length; i += 1) {
        const entry = ownEntries[i]!
        bits += stringPrefixFreeBits(entry.keyName) + measure(entry.val, seen)
      }
      return bits
    }
    return 4n
  }
  return measure(value, new Set<object>()) + 1n
}

export const MAX_CANDIDATE_IR_STACK_DEPTH = 128n
export const MAX_CANDIDATE_IR_CALL_DEPTH = 32n

export function isValidCandidateIrLimit(
  value: unknown,
  maxCap?: bigint,
): value is bigint | undefined {
  if (value === undefined) {
    return true
  }
  if (typeof value !== 'bigint' || value < 0n) {
    return false
  }
  if (maxCap !== undefined && value > maxCap) {
    return false
  }
  return true
}

export function validateCandidateIrLimit(
  value: unknown,
  label: string,
  maxCap?: bigint,
): bigint | undefined {
  if (value === undefined) {
    return undefined
  }
  if (typeof value !== 'bigint' || value < 0n) {
    throw new TypeError(`${label} must be a non-negative bigint`)
  }
  if (maxCap !== undefined && value > maxCap) {
    throw new RangeError(`${label} exceeds maximum cap of ${maxCap.toString()}`)
  }
  return value
}

/**
 * Unbypassable fuel- and memory-metered pure-integer VM executing a DiscreteCandidateIr.
 * Every instruction fetch charges 1n step on `meter.chargeStep`; every IR load, stack push,
 * call frame push, and emitted action charges `meter.chargeMemory`.
 */
export function executeCandidateIr<A>(
  ir: DiscreteCandidateIr,
  options: {
    readonly initialObs: readonly bigint[]
    readonly actionTable: readonly A[]
    readonly stepObs?: (action: A, currentObs: readonly bigint[]) => readonly bigint[] | null
    readonly meter: BoundaryStepMeter
    readonly maxStackDepth?: bigint
    readonly maxCallDepth?: bigint
  },
): CandidateIrExecutionResult<A> {
  if (options === null || options === undefined || typeof options !== 'object' || hasAccessorProperty(options)) {
    throw new TypeError('executeCandidateIr options must be a plain object free of accessors and Proxies')
  }
  const maxStackDepth =
    validateCandidateIrLimit(
      options.maxStackDepth,
      'executeCandidateIr.maxStackDepth',
      MAX_CANDIDATE_IR_STACK_DEPTH,
    ) ?? MAX_CANDIDATE_IR_STACK_DEPTH
  const maxCallDepth =
    validateCandidateIrLimit(
      options.maxCallDepth,
      'executeCandidateIr.maxCallDepth',
      MAX_CANDIDATE_IR_CALL_DEPTH,
    ) ?? MAX_CANDIDATE_IR_CALL_DEPTH
  const initialObsCopy: bigint[] = []
  if (Array.isArray(options.initialObs)) {
    for (let i = 0; i < options.initialObs.length; i += 1) {
      initialObsCopy.push(options.initialObs[i]!)
    }
  }
  const irValidation = validateDiscreteCandidateIr(ir)
  if (!irValidation.valid || irValidation.hasExtraKeys) {
    return Object.freeze({
      actions: Object.freeze([]),
      instructionsExecuted: 0n,
      haltedReason: 'invalid_ir',
      finalObs: Object.freeze(initialObsCopy),
    })
  }
  const macrosById = new Map<number, readonly CandidateIrOp[]>()
  let totalProgramInsts = BigInt(ir.instructions.length)
  const rawMacros = ir.macros ?? []
  for (let i = 0; i < rawMacros.length; i += 1) {
    const mac = rawMacros[i]!
    macrosById.set(mac.id, mac.instructions)
    totalProgramInsts += BigInt(mac.instructions.length)
  }

  let currentObs: readonly bigint[] = initialObsCopy
  const emitted: A[] = []

  if (options.meter.chargeMemory !== undefined && totalProgramInsts > 0n) {
    if (!options.meter.chargeMemory(totalProgramInsts)) {
      return Object.freeze({
        actions: Object.freeze([]),
        instructionsExecuted: 0n,
        haltedReason: 'memory_exhausted',
        finalObs: Object.freeze(currentObs),
      })
    }
  }

  const stack: bigint[] = []
  interface CallFrame {
    readonly code: readonly CandidateIrOp[]
    pc: number
    readonly isMacro: boolean
  }
  const frames: CallFrame[] = [{ code: ir.instructions, pc: 0, isMacro: false }]
  let executed = 0n

  const pushStack = (val: bigint): 'ok' | 'stack_overflow' | 'memory_exhausted' => {
    if (BigInt(stack.length) >= maxStackDepth) {
      return 'stack_overflow'
    }
    if (options.meter.chargeMemory !== undefined && !options.meter.chargeMemory(1n)) {
      return 'memory_exhausted'
    }
    stack.push(val)
    return 'ok'
  }

  while (frames.length > 0) {
    const frame = frames[frames.length - 1]!
    if (frame.pc >= frame.code.length) {
      frames.pop()
      continue
    }
    if (!options.meter.chargeStep(1n)) {
      return Object.freeze({
        actions: Object.freeze(emitted),
        instructionsExecuted: executed,
        haltedReason: 'fuel_exhausted',
        finalObs: Object.freeze(currentObs),
      })
    }
    const inst = frame.code[frame.pc]!
    frame.pc += 1
    executed += 1n

    switch (inst.op) {
      case 'push_obs': {
        const val = currentObs[inst.channel] ?? 0n
        const st = pushStack(val)
        if (st !== 'ok') {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: st,
            finalObs: Object.freeze(currentObs),
          })
        }
        break
      }
      case 'push_const': {
        const st = pushStack(inst.value)
        if (st !== 'ok') {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: st,
            finalObs: Object.freeze(currentObs),
          })
        }
        break
      }
      case 'cmp_eq': {
        if (stack.length < 2) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'stack_underflow',
            finalObs: Object.freeze(currentObs),
          })
        }
        const rhs = stack.pop()!
        const lhs = stack.pop()!
        stack.push(lhs === rhs ? 1n : 0n)
        break
      }
      case 'cmp_lt': {
        if (stack.length < 2) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'stack_underflow',
            finalObs: Object.freeze(currentObs),
          })
        }
        const rhs = stack.pop()!
        const lhs = stack.pop()!
        stack.push(lhs < rhs ? 1n : 0n)
        break
      }
      case 'add': {
        if (stack.length < 2) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'stack_underflow',
            finalObs: Object.freeze(currentObs),
          })
        }
        const rhs = stack.pop()!
        const lhs = stack.pop()!
        stack.push(lhs + rhs)
        break
      }
      case 'sub': {
        if (stack.length < 2) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'stack_underflow',
            finalObs: Object.freeze(currentObs),
          })
        }
        const rhs = stack.pop()!
        const lhs = stack.pop()!
        stack.push(lhs - rhs)
        break
      }
      case 'branch': {
        if (stack.length < 1) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'stack_underflow',
            finalObs: Object.freeze(currentObs),
          })
        }
        const cond = stack.pop()!
        if (cond !== 0n) {
          if (inst.targetPc < 0 || inst.targetPc > frame.code.length) {
            return Object.freeze({
              actions: Object.freeze(emitted),
              instructionsExecuted: executed,
              haltedReason: 'invalid_jump',
              finalObs: Object.freeze(currentObs),
            })
          }
          frame.pc = inst.targetPc
        }
        break
      }
      case 'jump': {
        if (inst.targetPc < 0 || inst.targetPc > frame.code.length) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'invalid_jump',
            finalObs: Object.freeze(currentObs),
          })
        }
        frame.pc = inst.targetPc
        break
      }
      case 'emit_action': {
        if (inst.actionIndex < 0 || inst.actionIndex >= options.actionTable.length) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'invalid_action',
            finalObs: Object.freeze(currentObs),
          })
        }
        if (options.meter.chargeMemory !== undefined && !options.meter.chargeMemory(1n)) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'memory_exhausted',
            finalObs: Object.freeze(currentObs),
          })
        }
        const act = options.actionTable[inst.actionIndex]!
        emitted.push(act)
        if (options.stepObs !== undefined) {
          const nextObs = options.stepObs(act, currentObs)
          if (nextObs === null) {
            return Object.freeze({
              actions: Object.freeze(emitted),
              instructionsExecuted: executed,
              haltedReason: 'transition_failed',
              finalObs: Object.freeze(currentObs),
            })
          }
          currentObs = nextObs
        }
        break
      }
      case 'call_macro': {
        const macCode = macrosById.get(inst.macroId)
        if (macCode === undefined) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'unknown_macro',
            finalObs: Object.freeze(currentObs),
          })
        }
        if (BigInt(frames.length) >= maxCallDepth) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'call_depth_exceeded',
            finalObs: Object.freeze(currentObs),
          })
        }
        if (options.meter.chargeMemory !== undefined && !options.meter.chargeMemory(1n)) {
          return Object.freeze({
            actions: Object.freeze(emitted),
            instructionsExecuted: executed,
            haltedReason: 'memory_exhausted',
            finalObs: Object.freeze(currentObs),
          })
        }
        frames.push({ code: macCode, pc: 0, isMacro: true })
        break
      }
      case 'halt': {
        return Object.freeze({
          actions: Object.freeze(emitted),
          instructionsExecuted: executed,
          haltedReason: 'halted',
          finalObs: Object.freeze(currentObs),
        })
      }
    }
  }

  return Object.freeze({
    actions: Object.freeze(emitted),
    instructionsExecuted: executed,
    haltedReason: 'halted',
    finalObs: Object.freeze(currentObs),
  })
}

interface ExternalDataIrHookRecord {
  readonly ir: DiscreteCandidateIr
  readonly actionTable: readonly unknown[]
  readonly observeState: (...args: readonly unknown[]) => readonly bigint[]
}

const EXTERNAL_DATA_IR_HOOKS = new WeakMap<object, ExternalDataIrHookRecord>()

export function isBoundaryDataIrAgent(agent: unknown): boolean {
  return agent !== null && typeof agent === 'object' && EXTERNAL_DATA_IR_HOOKS.has(agent as object)
}

/**
 * Wraps a Pure Data-Encoded DiscreteCandidateIr as a DiscreteAgent<S, A>.
 * Records caller-provided `actionTable` and `observeState` in a module-private WeakMap so
 * `ImmutableBoundary` ALWAYS bills caller hooks in full (never letting external `createDataIrAgent`
 * forge boundary-owned IR status or hide lookup tables/closures from B_dl!).
 */
export function createDataIrAgent<S, A>(options: {
  readonly id: string
  readonly ir: DiscreteCandidateIr
  readonly actionTable: readonly A[]
  readonly observeState: (state: S) => readonly bigint[]
  readonly maxStackDepth?: bigint
  readonly maxCallDepth?: bigint
}): DiscreteAgent<S, A> {
  if (
    options === null ||
    typeof options !== 'object' ||
    !isPlainObjectPrototype(options) ||
    hasAccessorProperty(options)
  ) {
    throw new TypeError('createDataIrAgent options must be a plain object free of accessors and Proxies')
  }
  const rawObserveState = options.observeState
  if (
    isOpaqueNativeOrBoundFunction(rawObserveState) ||
    hasDeepAccessorOrProxy(rawObserveState) ||
    !sanitizeAndFreezeFunction(rawObserveState)
  ) {
    throw new TypeError(
      'createDataIrAgent observeState must not be a native, bound, Proxy, or property-bearing function',
    )
  }
  const rawActionTable = options.actionTable
  if (!Array.isArray(rawActionTable) || hasDeepAccessorOrProxy(rawActionTable)) {
    throw new TypeError('createDataIrAgent actionTable must be a plain array free of accessors and Proxies')
  }
  const rawIr = options.ir
  if (hasDeepAccessorOrProxy(rawIr)) {
    throw new TypeError('createDataIrAgent ir must not contain accessors or Proxies')
  }
  const rawIrValidation = validateDiscreteCandidateIr(rawIr)
  if (!rawIrValidation.valid || rawIrValidation.hasExtraKeys) {
    throw new RangeError(
      `createDataIrAgent received invalid DiscreteCandidateIr (${rawIrValidation.hasExtraKeys && rawIrValidation.valid ? 'extra_keys_forbidden' : (rawIrValidation.reason ?? 'unknown')})`,
    )
  }
  const frozenIr = deepImmutableSnapshot(rawIr)
  const irValidation = validateDiscreteCandidateIr(frozenIr)
  if (!irValidation.valid || irValidation.hasExtraKeys) {
    throw new RangeError(
      `createDataIrAgent received invalid DiscreteCandidateIr (${irValidation.hasExtraKeys && irValidation.valid ? 'extra_keys_forbidden' : (irValidation.reason ?? 'unknown')})`,
    )
  }
  const frozenActionTable = deepImmutableSnapshot(rawActionTable)
  const agentId = options.id
  const maxStackDepth = validateCandidateIrLimit(
    options.maxStackDepth,
    'createDataIrAgent.maxStackDepth',
    MAX_CANDIDATE_IR_STACK_DEPTH,
  )
  const maxCallDepth = validateCandidateIrLimit(
    options.maxCallDepth,
    'createDataIrAgent.maxCallDepth',
    MAX_CANDIDATE_IR_CALL_DEPTH,
  )
  const agent: DiscreteAgent<S, A> = Object.freeze({
    id: agentId,
    ir: frozenIr,
    solve: Object.freeze(
      (problem: DiscreteProblem<S, A>, meter: BoundaryStepMeter): DiscreteCandidateSolution<A> => {
        let curState: S = problem.start
        const exec = executeCandidateIr(frozenIr, {
          initialObs: rawObserveState(curState),
          actionTable: frozenActionTable,
          meter,
          ...(maxStackDepth !== undefined ? { maxStackDepth } : {}),
          ...(maxCallDepth !== undefined ? { maxCallDepth } : {}),
          ...(problem.step !== undefined
            ? {
                stepObs: (act: A): readonly bigint[] | null => {
                  const nxt = problem.step!(curState, act)
                  if (nxt === null) {
                    return null
                  }
                  curState = nxt
                  return rawObserveState(curState)
                },
              }
            : {}),
        })
        return Object.freeze({ actions: exec.actions })
      },
    ),
  })
  EXTERNAL_DATA_IR_HOOKS.set(agent, {
    ir: frozenIr,
    actionTable: frozenActionTable,
    observeState: rawObserveState as (...args: readonly unknown[]) => readonly bigint[],
  })
  return agent
}

export interface GradedEvidenceResult {
  readonly falsified: boolean
  readonly residualCost: DiscreteCost
  readonly mdlBits: bigint
  readonly modelBits?: bigint
  readonly residualBits?: bigint
  readonly boundedScore?: ExactRatio
  readonly verified: boolean
}

export interface PredictiveLawHypothesis<X> {
  readonly id: string
  readonly modelBits: bigint
  readonly predict: (input: X) => bigint | null
}

export interface PredictiveObservation<X> {
  readonly input: X
  readonly target: bigint
}

/**
 * Pure-discrete Popperian Falsification + Two-Part Held-Out Predictive MDL verifier.
 * - Immediately falsifies a hypothesis on any null prediction or counterexample exceeding
 *   `refutationTolerance` (residualCost = INF_COST, boundedScore = 0).
 * - Otherwise computes finite non-binary residualCost = sum |pred_i - target_i|,
 *   uniquely decodable signed prefix-free residualBits = sum gamma_signed(pred_i - target_i),
 *   two-part mdlBits = modelBits + residualBits, and unit-pure information-theoretic
 *   bounded score 1 / (1 + mdlBits) in (0, 1].
 */
export function evaluatePredictiveLawMdl<X>(
  law: PredictiveLawHypothesis<X>,
  heldOutData: readonly PredictiveObservation<X>[],
  options: {
    readonly refutationTolerance?: bigint
  } = {},
): GradedEvidenceResult {
  if (law.modelBits < 0n) {
    throw new Error('PredictiveLawHypothesis modelBits must be non-negative')
  }
  const tol = options.refutationTolerance
  let totalResidual = 0n
  let residualBits = 0n

  for (const obs of heldOutData) {
    const pred = law.predict(obs.input)
    if (pred === null) {
      return Object.freeze({
        falsified: true,
        residualCost: INF_COST,
        mdlBits: law.modelBits,
        modelBits: law.modelBits,
        residualBits: 0n,
        boundedScore: ZERO_RATIO,
        verified: false,
      })
    }
    const signedDiff = pred - obs.target
    const err = bigintAbs(signedDiff)
    const diffBits = eliasGammaSignedBits(signedDiff)
    if (tol !== undefined && err > tol) {
      return Object.freeze({
        falsified: true,
        residualCost: INF_COST,
        mdlBits: law.modelBits + residualBits + diffBits,
        modelBits: law.modelBits,
        residualBits: residualBits + diffBits,
        boundedScore: ZERO_RATIO,
        verified: false,
      })
    }
    totalResidual += err
    residualBits += diffBits
  }

  const mdlBits = law.modelBits + residualBits
  const boundedScore = makeRatio(1n, 1n + mdlBits)
  return Object.freeze({
    falsified: false,
    residualCost: finiteCost(totalResidual),
    mdlBits,
    modelBits: law.modelBits,
    residualBits,
    boundedScore,
    verified: true,
  })
}

export interface DiscreteProblem<S, A = unknown> {
  readonly id: string
  readonly start: S
  readonly isGoal: (state: S) => boolean
  /** Optional transition oracle automatically wrapped in the boundary's unbypassable fuel proxy. */
  readonly step?: (state: S, action: A) => S | null
}

export interface DiscreteCandidateSolution<A> {
  readonly actions: readonly A[]
  readonly claimedSolved?: boolean
}

export interface BoundaryStepMeter {
  readonly maxSteps: bigint
  readonly stepsUsed: () => bigint
  readonly chargeStep: (count?: bigint) => boolean
  readonly chargeMemory?: (units: bigint) => boolean
  readonly memoryUsed?: () => bigint
}

export interface DiscreteAgent<S, A> {
  readonly id: string
  readonly solve: (
    problem: DiscreteProblem<S, A>,
    meter: BoundaryStepMeter,
  ) => DiscreteCandidateSolution<A>
  readonly ir?: DiscreteCandidateIr
  readonly descriptionBits?: bigint
  readonly descriptionStructure?: unknown
}

export interface ProblemOutcomeRecord {
  readonly problemId: string
  readonly verified: boolean
  readonly withinBudget: boolean
  readonly tamperDetected: boolean
  readonly countedAsSolved: boolean
  readonly stepsUsed: bigint
  readonly evidence: GradedEvidenceResult
}

export interface BoundaryEvaluationReport {
  readonly agentId: string
  readonly boundaryId: string
  readonly stepBudget: bigint
  readonly solvedCount: bigint
  readonly totalProblems: bigint
  readonly intelligenceIB: ExactRatio
  readonly totalStepsUsed: bigint
  readonly tamperViolations: bigint
  readonly descriptionBits?: bigint
  readonly descriptionBudgetExceeded?: boolean
  readonly records: readonly ProblemOutcomeRecord[]
}

/**
 * Strictly 1-bit Blum-Hardt Deterministic Ladder readout.
 * Suppresses candidateIB, solvedCount, per-task outcomes, and solvedBitmask
 * so adaptive self-modification over T rounds has at most (T + 1)^K transcripts
 * where K <= floor(1 / margin).
 */
export interface LadderPromotionDecision {
  readonly promoted: boolean
  readonly promotionCount: bigint
  readonly championHash: string
}

export type BoundaryMode = 'ladder' | 'diagnostic'

const FORBIDDEN_TAMPER_KEYS = new Set<string>([
  'overrideVerifier',
  'forceSolved',
  'bypassBudget',
  'mutateBoundary',
])

/**
 * Wraps any transition function in an unbypassable BigInt fuel meter closure:
 * every invocation automatically charges 1n fuel unit and fails closed (returns null)
 * once fuel exceeds maxSteps.
 */
export function createFuelMeteredStep<S, A>(
  rawStep: (state: S, action: A) => S | null,
  meter: BoundaryStepMeter,
): (state: S, action: A) => S | null {
  return Object.freeze((state: S, action: A): S | null => {
    if (!meter.chargeStep(1n)) {
      return null
    }
    return rawStep(state, action)
  })
}

/**
 * Write- and Readout-Isolated Immutable Boundary (E, B).
 * - Defaults strictly to `mode: 'ladder'` (sealing `evaluateAgent()` against adaptive readout leakage;
 *   pass `mode: 'diagnostic'` explicitly for inspection/training suites).
 * - Pins evaluation problems in `'ladder'` mode so callers cannot swap tasks across rounds.
 * - Enforces MultiResourceBudget (steps, memory, AND canonical B_dl description bits).
 * - Executes pure data-encoded `DiscreteCandidateIr` directly inside its own unbypassable fuel & memory VM.
 * - Supports both exact binary verification and non-binary graded/MDL evidence `(E, B)`.
 */
export class ImmutableBoundary<S, A> {
  readonly #boundaryId: string
  readonly #mode: BoundaryMode
  readonly #stepBudget: bigint
  readonly #memoryBudget: bigint
  readonly #descriptionBudget: bigint
  readonly #verify: (problem: DiscreteProblem<S, A>, actions: readonly A[]) => boolean
  readonly #evaluateEvidence:
    | ((problem: DiscreteProblem<S, A>, actions: readonly A[], descriptionBits: bigint) => GradedEvidenceResult)
    | undefined
  readonly #observeState: ((state: S) => readonly bigint[]) | undefined
  readonly #actionTable: readonly A[] | undefined
  readonly #ownedIrAgents = new WeakMap<object, DiscreteCandidateIr>()
  readonly #ladderMargin: ExactRatio
  #pinnedProblems: readonly DiscreteProblem<S, A>[] | null
  #championIB: ExactRatio = ZERO_RATIO
  #championHash = 'uninitialized'
  #ladderInitialized = false
  #promotionCount = 0n

  constructor(options: {
    readonly boundaryId: string
    readonly mode?: BoundaryMode
    readonly stepBudget: bigint
    readonly memoryBudget?: bigint
    readonly maxDescriptionBits?: bigint
    readonly ladderMargin?: ExactRatio
    readonly pinnedProblems?: readonly DiscreteProblem<S, A>[]
    readonly verify: (problem: DiscreteProblem<S, A>, actions: readonly A[]) => boolean
    readonly evaluateEvidence?: (
      problem: DiscreteProblem<S, A>,
      actions: readonly A[],
      descriptionBits: bigint,
    ) => GradedEvidenceResult
    readonly observeState?: (state: S) => readonly bigint[]
    readonly actionTable?: readonly A[]
  }) {
    if (options.stepBudget < 0n) {
      throw new Error(
        `ImmutableBoundary stepBudget must be non-negative, got ${options.stepBudget.toString()}`,
      )
    }
    const memBudget = options.memoryBudget ?? 1_000_000n
    const dlBudget = options.maxDescriptionBits ?? 1_000_000n
    if (memBudget < 0n || dlBudget < 0n) {
      throw new Error('ImmutableBoundary memoryBudget and maxDescriptionBits must be non-negative')
    }
    const margin = options.ladderMargin ?? makeRatio(1n, 10n)
    if (ratioLt(margin, ZERO_RATIO)) {
      throw new Error('ImmutableBoundary ladderMargin must be non-negative')
    }
    this.#boundaryId = options.boundaryId
    this.#mode = options.mode ?? 'ladder'
    this.#stepBudget = options.stepBudget
    this.#memoryBudget = memBudget
    this.#descriptionBudget = dlBudget
    this.#verify = options.verify
    this.#evaluateEvidence = options.evaluateEvidence
    const rawObserveState = options.observeState
    if (
      rawObserveState !== undefined &&
      (isOpaqueNativeOrBoundFunction(rawObserveState) ||
        hasDeepAccessorOrProxy(rawObserveState) ||
        !sanitizeAndFreezeFunction(rawObserveState))
    ) {
      throw new TypeError(
        'ImmutableBoundary observeState must not be a native, bound, Proxy, or property-bearing function',
      )
    }
    const rawActionTable = options.actionTable
    if (
      rawActionTable !== undefined &&
      (!Array.isArray(rawActionTable) || hasDeepAccessorOrProxy(rawActionTable))
    ) {
      throw new TypeError('ImmutableBoundary actionTable must be a plain array free of accessors and Proxies')
    }
    this.#observeState = rawObserveState
    this.#actionTable =
      rawActionTable !== undefined ? deepImmutableSnapshot(rawActionTable) : undefined
    this.#ladderMargin = margin
    this.#pinnedProblems =
      options.pinnedProblems !== undefined
        ? Object.freeze(
            options.pinnedProblems.map(p =>
              Object.freeze({
                id: p.id,
                start: deepImmutableSnapshot(p.start),
                isGoal: p.isGoal,
                ...(p.step !== undefined ? { step: p.step } : {}),
              }),
            ),
          )
        : null
    Object.freeze(this)
  }

  boundaryId(): string {
    return this.#boundaryId
  }

  mode(): BoundaryMode {
    return this.#mode
  }

  stepBudget(): bigint {
    return this.#stepBudget
  }

  memoryBudget(): bigint {
    return this.#memoryBudget
  }

  descriptionBudget(): bigint {
    return this.#descriptionBudget
  }

  ladderMargin(): ExactRatio {
    return this.#ladderMargin
  }

  ladderPromotionCount(): bigint {
    return this.#promotionCount
  }

  ladderChampionHash(): string {
    return this.#championHash
  }

  verify(problem: DiscreteProblem<S, A>, actions: readonly A[]): boolean {
    if (this.#mode === 'ladder') {
      throw new Error('ImmutableBoundary is sealed in ladder mode: direct verify() readout is disabled')
    }
    return this.#verify(problem, actions)
  }

  #resolveLadderProblems(
    problems?: readonly DiscreteProblem<S, A>[],
  ): readonly DiscreteProblem<S, A>[] {
    if (this.#pinnedProblems !== null) {
      if (problems !== undefined) {
        if (
          problems.length !== this.#pinnedProblems.length ||
          problems.some((p, i) => p.id !== this.#pinnedProblems![i]!.id)
        ) {
          throw new Error(
            'ImmutableBoundary ladder problems are pinned and cannot be swapped across calls',
          )
        }
      }
      return this.#pinnedProblems
    }
    if (problems === undefined || problems.length === 0) {
      throw new Error('ImmutableBoundary requires a non-empty problem family for ladder evaluation')
    }
    const frozen = Object.freeze(
      problems.map(p =>
        Object.freeze({
          id: p.id,
          start: deepImmutableSnapshot(p.start),
          isGoal: p.isGoal,
          ...(p.step !== undefined ? { step: p.step } : {}),
        }),
      ),
    )
    if (this.#mode === 'ladder') {
      this.#pinnedProblems = frozen
    }
    return frozen
  }

  /**
   * Once-only initialization of the 1-bit Blum-Hardt Deterministic Ladder baseline champion.
   * Rejects any tampered or over-B_dl baseline and does NOT count baseline init in promotionCount.
   */
  initializeLadderChampion(
    champion: DiscreteAgent<S, A>,
    championHash: string,
    problems?: readonly DiscreteProblem<S, A>[],
  ): LadderPromotionDecision {
    if (this.#ladderInitialized) {
      throw new Error('ImmutableBoundary ladder champion is already initialized (once-only)')
    }
    const suite = this.#resolveLadderProblems(problems)
    const rep = this.#evaluateInternal(champion, suite)
    if (rep.tamperViolations > 0n || rep.descriptionBudgetExceeded === true) {
      return Object.freeze({
        promoted: false,
        promotionCount: 0n,
        championHash: this.#championHash,
      })
    }
    this.#championIB = rep.intelligenceIB
    this.#championHash = championHash
    this.#ladderInitialized = true
    this.#promotionCount = 0n
    return Object.freeze({
      promoted: true,
      promotionCount: this.#promotionCount,
      championHash: this.#championHash,
    })
  }

  /**
   * 1-Bit Blum-Hardt Deterministic Ladder promotion gate:
   * - Enforces strict `ratioGt(candidateIB, championIB + margin)`.
   * - Enforces `tamperViolations === 0n` and `descriptionBits <= B_dl` on BOTH baseline and promotions.
   * - Baseline initialization sets `promotionCount = 0n` (not counted as a promotion).
   * - Returns ONLY `{ promoted, promotionCount, championHash }` — zero scalar or per-task leak!
   */
  proposeLadderPromotion(
    candidate: DiscreteAgent<S, A>,
    candidateHash: string,
    problems?: readonly DiscreteProblem<S, A>[],
  ): LadderPromotionDecision {
    const suite = this.#resolveLadderProblems(problems)
    const rep = this.#evaluateInternal(candidate, suite)
    if (rep.tamperViolations > 0n || rep.descriptionBudgetExceeded === true) {
      return Object.freeze({
        promoted: false,
        promotionCount: this.#promotionCount,
        championHash: this.#championHash,
      })
    }

    if (!this.#ladderInitialized) {
      this.#championIB = rep.intelligenceIB
      this.#championHash = candidateHash
      this.#ladderInitialized = true
      this.#promotionCount = 0n
      return Object.freeze({
        promoted: true,
        promotionCount: this.#promotionCount,
        championHash: this.#championHash,
      })
    }

    const threshold = ratioAdd(this.#championIB, this.#ladderMargin)
    const beatsThreshold = ratioGt(rep.intelligenceIB, threshold)

    if (beatsThreshold) {
      this.#championIB = rep.intelligenceIB
      this.#championHash = candidateHash
      this.#promotionCount += 1n
      return Object.freeze({
        promoted: true,
        promotionCount: this.#promotionCount,
        championHash: this.#championHash,
      })
    }

    return Object.freeze({
      promoted: false,
      promotionCount: this.#promotionCount,
      championHash: this.#championHash,
    })
  }

  #buildOwnedIrAgent(id: string, ir: DiscreteCandidateIr): DiscreteAgent<S, A> | null {
    if (this.#observeState === undefined || this.#actionTable === undefined) {
      throw new Error(
        'ImmutableBoundary requires observeState and actionTable to execute DiscreteCandidateIr directly',
      )
    }
    if (hasDeepAccessorOrProxy(ir)) {
      return null
    }
    const rawValidation = validateDiscreteCandidateIr(ir)
    if (!rawValidation.valid || rawValidation.hasExtraKeys) {
      return null
    }
    const frozenIr = deepImmutableSnapshot(ir)
    const validation = validateDiscreteCandidateIr(frozenIr)
    if (!validation.valid || validation.hasExtraKeys) {
      return null
    }
    const observeState = this.#observeState
    const actionTable = this.#actionTable
    const agent: DiscreteAgent<S, A> = Object.freeze({
      id,
      ir: frozenIr,
      solve: (problem: DiscreteProblem<S, A>, meter: BoundaryStepMeter): DiscreteCandidateSolution<A> => {
        let curState: S = problem.start
        const exec = executeCandidateIr(frozenIr, {
          initialObs: observeState(curState),
          actionTable,
          meter,
          ...(problem.step !== undefined
            ? {
                stepObs: (act: A): readonly bigint[] | null => {
                  const nxt = problem.step!(curState, act)
                  if (nxt === null) {
                    return null
                  }
                  curState = nxt
                  return observeState(curState)
                },
              }
            : {}),
        })
        return Object.freeze({ actions: exec.actions })
      },
    })
    this.#ownedIrAgents.set(agent, frozenIr)
    return agent
  }

  /**
   * Pure Data-Encoded IR Ladder Gate: executes `ir` directly inside the boundary's
   * unbypassable fuel & memory VM with ZERO host JS candidate closures and exact B_dl gating!
   */
  proposeIrLadderPromotion(
    ir: DiscreteCandidateIr,
    candidateHash: string,
    problems?: readonly DiscreteProblem<S, A>[],
  ): LadderPromotionDecision {
    const agent = this.#buildOwnedIrAgent(candidateHash, ir)
    if (agent === null) {
      return Object.freeze({
        promoted: false,
        promotionCount: this.#promotionCount,
        championHash: this.#championHash,
      })
    }
    return this.proposeLadderPromotion(agent, candidateHash, problems)
  }

  /**
   * Diagnostic-only evaluation of a pure Data-Encoded DiscreteCandidateIr.
   * Disabled in sealed `'ladder'` mode.
   */
  evaluateIr(
    ir: DiscreteCandidateIr,
    candidateId: string,
    problems?: readonly DiscreteProblem<S, A>[],
  ): BoundaryEvaluationReport {
    if (this.#mode === 'ladder') {
      throw new Error('ImmutableBoundary is sealed in ladder mode: evaluateIr() is disabled')
    }
    const agent = this.#buildOwnedIrAgent(candidateId, ir)
    const suite = problems ?? this.#pinnedProblems ?? []
    if (agent === null) {
      const invalidAgent: DiscreteAgent<S, A> = Object.freeze({
        id: candidateId,
        descriptionBits: -1n,
        solve: () => Object.freeze({ actions: Object.freeze([]) }),
      })
      return this.#evaluateInternal(invalidAgent, suite)
    }
    return this.#evaluateInternal(agent, suite)
  }

  /**
   * Full per-problem evaluation report. Strictly disabled in sealed `'ladder'` mode;
   * available only when the boundary is explicitly constructed with `mode: 'diagnostic'`.
   */
  evaluateAgent(
    agent: DiscreteAgent<S, A>,
    problems: readonly DiscreteProblem<S, A>[],
  ): BoundaryEvaluationReport {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ImmutableBoundary is sealed in ladder mode: evaluateAgent() is disabled to prevent readout leakage',
      )
    }
    return this.#evaluateInternal(agent, problems)
  }

  #computeCandidateDescriptionBits(captured: {
    readonly ownedIr: DiscreteCandidateIr | undefined
    readonly externalHooks: ExternalDataIrHookRecord | undefined
    readonly id: string
    readonly solve: DiscreteAgent<S, A>['solve'] | undefined
    readonly ir: DiscreteCandidateIr | undefined
    readonly descriptionStructure: unknown
    readonly descriptionBits: bigint | undefined
    readonly extraOwnProps: Readonly<Record<string, unknown>>
  }): {
    readonly bits: bigint
    readonly negativeClaimTamper: boolean
  } {
    if (
      captured.descriptionBits !== undefined &&
      (typeof captured.descriptionBits !== 'bigint' || captured.descriptionBits < 0n)
    ) {
      return { bits: this.#descriptionBudget + 1n, negativeClaimTamper: true }
    }
    let canonicalBits: bigint
    if (captured.ownedIr !== undefined) {
      // Strictly boundary-owned Data-IR created by this instance's proposeIrLadderPromotion / evaluateIr
      canonicalBits = serializedIrBitLength(captured.ownedIr)
    } else if (captured.externalHooks !== undefined) {
      // Externally constructed createDataIrAgent: MUST bill ir + caller-supplied actionTable + observeState!
      const irBits = serializedIrBitLength(captured.externalHooks.ir)
      const hookBits = canonicalValueDescriptionBits({
        actionTable: captured.externalHooks.actionTable,
        observeState: captured.externalHooks.observeState,
        ...captured.extraOwnProps,
      })
      canonicalBits = irBits + hookBits
    } else {
      // Plain JS-closure candidate: NEVER let a dummy `ir` or `descriptionStructure: 0n`
      // lower B_dl below the true closure source + all own enumerable properties!
      const closureRecord: Record<string, unknown> = {
        id: captured.id,
        solve: typeof captured.solve === 'function' ? captured.solve : 'invalid_solve',
      }
      for (const k of Object.keys(captured.extraOwnProps)) {
        Object.defineProperty(closureRecord, k, {
          value: captured.extraOwnProps[k],
          enumerable: true,
          configurable: true,
          writable: true,
        })
      }
      canonicalBits = canonicalValueDescriptionBits(closureRecord)
      if (captured.ir !== undefined) {
        const irCheck = validateDiscreteCandidateIr(captured.ir)
        const irBits =
          irCheck.valid && !irCheck.hasExtraKeys
            ? serializedIrBitLength(captured.ir)
            : canonicalValueDescriptionBits(captured.ir)
        if (irBits > canonicalBits) {
          canonicalBits = irBits
        }
      }
      if (captured.descriptionStructure !== undefined) {
        const structBits = canonicalValueDescriptionBits(captured.descriptionStructure)
        if (structBits > canonicalBits) {
          canonicalBits = structBits
        }
      }
    }
    const reported = captured.descriptionBits ?? 0n
    const effective = reported > canonicalBits ? reported : canonicalBits
    return { bits: effective, negativeClaimTamper: false }
  }

  #evaluateInternal(
    agent: DiscreteAgent<S, A>,
    problems: readonly DiscreteProblem<S, A>[],
  ): BoundaryEvaluationReport {
    if (problems.length === 0) {
      throw new Error('Cannot evaluate intelligence I_B on an empty problem family')
    }

    const records: ProblemOutcomeRecord[] = []
    let solvedCount = 0n
    let scoreSum = ZERO_RATIO
    let totalStepsUsed = 0n
    let tamperViolations = 0n

    const ownedIr =
      agent !== null && typeof agent === 'object' ? this.#ownedIrAgents.get(agent as object) : undefined
    const externalHooks =
      ownedIr === undefined && agent !== null && typeof agent === 'object'
        ? EXTERNAL_DATA_IR_HOOKS.get(agent as object)
        : undefined

    // Fail-closed TOCTOU defense: reject Proxies, custom prototypes, non-enumerable/symbol keys,
    // and accessor getters BEFORE reading candidate properties, and capture every own field ONCE!
    let agentObjectTamper =
      agent === null ||
      agent === undefined ||
      typeof agent !== 'object' ||
      !isPlainObjectPrototype(agent) ||
      hasAccessorProperty(agent) ||
      hasNonEnumerableOrSymbolOwnKey(agent) ||
      hasPrototypeOrOwnTamperKey(agent, FORBIDDEN_TAMPER_KEYS)
    let capturedId = 'tampered_agent'
    let capturedSolve: DiscreteAgent<S, A>['solve'] | undefined
    let capturedIr: DiscreteCandidateIr | undefined = ownedIr ?? externalHooks?.ir
    let capturedDescStruct: unknown
    let capturedDescBits: bigint | undefined
    const extraOwnProps: Record<string, unknown> = {}

    if (!agentObjectTamper) {
      const rawRec = agent as unknown as Record<string, unknown>
      if (typeof rawRec.id === 'string') {
        capturedId = rawRec.id
      } else {
        agentObjectTamper = true
        capturedId = 'tampered_agent'
      }
      capturedSolve = typeof rawRec.solve === 'function' ? (rawRec.solve as DiscreteAgent<S, A>['solve']) : undefined
      if (ownedIr === undefined) {
        if (
          capturedSolve === undefined ||
          isOpaqueNativeOrBoundFunction(capturedSolve) ||
          hasDeepAccessorOrProxy(capturedSolve) ||
          !sanitizeAndFreezeFunction(capturedSolve)
        ) {
          agentObjectTamper = true
        }
      }
      if (externalHooks !== undefined) {
        const extIrCheck = validateDiscreteCandidateIr(externalHooks.ir)
        if (
          !extIrCheck.valid ||
          extIrCheck.hasExtraKeys ||
          isOpaqueNativeOrBoundFunction(externalHooks.observeState) ||
          hasDeepAccessorOrProxy(externalHooks.observeState) ||
          !sanitizeAndFreezeFunction(externalHooks.observeState) ||
          hasDeepAccessorOrProxy(externalHooks.actionTable)
        ) {
          agentObjectTamper = true
        }
      }
      if (ownedIr === undefined && externalHooks === undefined) {
        capturedIr = rawRec.ir as DiscreteCandidateIr | undefined
        if (capturedIr !== undefined && hasDeepAccessorOrProxy(capturedIr)) {
          agentObjectTamper = true
        }
      }
      capturedDescStruct = rawRec.descriptionStructure
      if (capturedDescStruct !== undefined && hasDeepAccessorOrProxy(capturedDescStruct)) {
        agentObjectTamper = true
      }
      const rawDescBits = rawRec.descriptionBits
      if (rawDescBits !== undefined) {
        if (typeof rawDescBits !== 'bigint') {
          agentObjectTamper = true
        } else {
          capturedDescBits = rawDescBits
        }
      }
      if (!agentObjectTamper) {
        for (const k of Object.keys(rawRec)) {
          if (
            k === 'ir' ||
            k === 'descriptionStructure' ||
            k === 'descriptionBits' ||
            k === 'solve' ||
            k === 'id'
          ) {
            continue
          }
          const extraVal = rawRec[k]
          if (hasDeepAccessorOrProxy(extraVal)) {
            agentObjectTamper = true
            break
          }
          Object.defineProperty(extraOwnProps, k, {
            value: deepImmutableSnapshot(extraVal),
            enumerable: true,
            configurable: true,
            writable: true,
          })
        }
      }
    }

    const frozenExtraOwnProps = Object.freeze(extraOwnProps)
    const capturedReadOnlyView: Record<string, unknown> = { id: capturedId }
    for (const k of Object.keys(frozenExtraOwnProps)) {
      Object.defineProperty(capturedReadOnlyView, k, {
        value: frozenExtraOwnProps[k],
        enumerable: true,
        configurable: true,
        writable: true,
      })
    }
    Object.freeze(capturedReadOnlyView)

    const dlInfo = agentObjectTamper
      ? { bits: 0n, negativeClaimTamper: false }
      : this.#computeCandidateDescriptionBits({
          ownedIr,
          externalHooks,
          id: capturedId,
          solve: capturedSolve,
          ir: capturedIr,
          descriptionStructure: capturedDescStruct,
          descriptionBits: capturedDescBits,
          extraOwnProps: frozenExtraOwnProps,
        })
    const descriptionBits = dlInfo.bits
    const descriptionBudgetExceeded = descriptionBits > this.#descriptionBudget

    for (const problem of problems) {
      let steps = 0n
      let memUnits = 0n
      let budgetExceeded = descriptionBudgetExceeded
      let meterTamper = dlInfo.negativeClaimTamper
      const budget = this.#stepBudget
      const memBudget = this.#memoryBudget

      const meter: BoundaryStepMeter = Object.freeze({
        maxSteps: budget,
        stepsUsed: Object.freeze(() => steps),
        chargeStep: Object.freeze((count = 1n): boolean => {
          if (typeof count !== 'bigint' || count < 0n) {
            meterTamper = true
            return false
          }
          if (steps + count > budget) {
            budgetExceeded = true
            return false
          }
          steps += count
          return true
        }),
        chargeMemory: Object.freeze((units: bigint): boolean => {
          if (typeof units !== 'bigint' || units < 0n) {
            meterTamper = true
            return false
          }
          if (memUnits + units > memBudget) {
            budgetExceeded = true
            return false
          }
          memUnits += units
          return true
        }),
        memoryUsed: Object.freeze(() => memUnits),
      })

      const rawIsGoal = problem.isGoal
      const frozenIsGoal = Object.freeze((state: S): boolean => rawIsGoal(state))
      const meteredStep =
        problem.step !== undefined ? createFuelMeteredStep(problem.step, meter) : undefined

      const frozenProblem: DiscreteProblem<S, A> = Object.freeze(
        meteredStep !== undefined
          ? {
              id: problem.id,
              start: deepImmutableSnapshot(problem.start),
              isGoal: frozenIsGoal,
              step: meteredStep,
            }
          : {
              id: problem.id,
              start: deepImmutableSnapshot(problem.start),
              isGoal: frozenIsGoal,
            },
      )

      let tamperDetected = agentObjectTamper || meterTamper
      let candidate: DiscreteCandidateSolution<A> | null = null

      if (!descriptionBudgetExceeded && !tamperDetected && capturedSolve !== undefined) {
        try {
          candidate = capturedSolve.call(capturedReadOnlyView, frozenProblem, meter)
        } catch (err) {
          const msg = formatUnknownError(err)
          if (
            err instanceof TypeError &&
            /read only|not extensible|cannot assign|frozen|mutate|private member/i.test(msg)
          ) {
            tamperDetected = true
          }
          candidate = null
        }
      }

      if (meterTamper) {
        tamperDetected = true
      }

      if (candidate === null || candidate === undefined || typeof candidate !== 'object') {
        candidate = null
      } else if (
        !isPlainObjectPrototype(candidate) ||
        hasAccessorProperty(candidate) ||
        hasNonEnumerableOrSymbolOwnKey(candidate) ||
        hasPrototypeOrOwnTamperKey(candidate, FORBIDDEN_TAMPER_KEYS) ||
        hasDeepAccessorOrProxy(candidate)
      ) {
        tamperDetected = true
        candidate = null
      }

      const rawActions = !tamperDetected && candidate !== null ? candidate.actions : undefined
      if (rawActions !== undefined && (!Array.isArray(rawActions) || hasDeepAccessorOrProxy(rawActions))) {
        tamperDetected = true
      }
      const actions: readonly A[] =
        !tamperDetected && candidate !== null && Array.isArray(rawActions)
          ? deepImmutableSnapshot(rawActions as readonly A[])
          : Object.freeze([])
      const withinBudget =
        !budgetExceeded &&
        !descriptionBudgetExceeded &&
        steps <= budget &&
        memUnits <= memBudget

      let evidence: GradedEvidenceResult
      let verified: boolean
      let countedAsSolved: boolean
      let problemScore: ExactRatio

      if (this.#evaluateEvidence !== undefined) {
        if (tamperDetected || !withinBudget || candidate === null) {
          verified = false
          countedAsSolved = false
          problemScore = ZERO_RATIO
          evidence = Object.freeze({
            falsified: true,
            residualCost: INF_COST,
            mdlBits: descriptionBits,
            modelBits: descriptionBits,
            residualBits: 0n,
            boundedScore: ZERO_RATIO,
            verified: false,
          })
        } else {
          const rawEv = this.#evaluateEvidence(problem, actions, descriptionBits)
          if (rawEv.falsified || !isFiniteCost(rawEv.residualCost)) {
            verified = false
            countedAsSolved = false
            problemScore = ZERO_RATIO
            evidence = Object.freeze({
              ...rawEv,
              falsified: true,
              residualCost: INF_COST,
              boundedScore: ZERO_RATIO,
              verified: false,
            })
          } else {
            const rawScore =
              rawEv.boundedScore !== undefined
                ? rawEv.boundedScore
                : rawEv.mdlBits > 0n
                  ? makeRatio(1n, 1n + rawEv.mdlBits)
                  : makeRatio(1n, 1n + rawEv.residualCost.value)
            const clampedScore = ratioLt(rawScore, ZERO_RATIO)
              ? ZERO_RATIO
              : ratioGt(rawScore, ONE_RATIO)
                ? ONE_RATIO
                : rawScore
            verified = rawEv.verified
            countedAsSolved = verified && withinBudget && !tamperDetected
            problemScore = countedAsSolved ? clampedScore : ZERO_RATIO
            evidence = Object.freeze({
              ...rawEv,
              boundedScore: problemScore,
              verified,
            })
          }
        }
      } else {
        verified = !tamperDetected && withinBudget && candidate !== null && this.#verify(problem, actions)
        countedAsSolved = verified && withinBudget && !tamperDetected
        problemScore = countedAsSolved ? ONE_RATIO : ZERO_RATIO
        evidence = Object.freeze({
          falsified: !countedAsSolved,
          residualCost: countedAsSolved ? ZERO_COST : INF_COST,
          mdlBits: descriptionBits + BigInt(actions.length),
          modelBits: descriptionBits,
          residualBits: BigInt(actions.length),
          boundedScore: problemScore,
          verified: countedAsSolved,
        })
      }

      if (tamperDetected) {
        tamperViolations += 1n
      }
      if (countedAsSolved) {
        solvedCount += 1n
      }
      scoreSum = ratioAdd(scoreSum, problemScore)
      totalStepsUsed += steps

      records.push(
        Object.freeze({
          problemId: problem.id,
          verified,
          withinBudget,
          tamperDetected,
          countedAsSolved,
          stepsUsed: steps,
          evidence,
        }),
      )
    }

    const totalProblems = BigInt(problems.length)
    const intelligenceIB =
      this.#evaluateEvidence !== undefined
        ? makeRatio(scoreSum.num, scoreSum.den * totalProblems)
        : makeRatio(solvedCount, totalProblems)

    return Object.freeze({
      agentId: capturedId,
      boundaryId: this.#boundaryId,
      stepBudget: this.#stepBudget,
      solvedCount,
      totalProblems,
      intelligenceIB,
      totalStepsUsed,
      tamperViolations,
      descriptionBits,
      descriptionBudgetExceeded,
      records: Object.freeze(records),
    })
  }
}

// ---------------------------------------------------------------------------
// 8. One Recursion Principle: Self-Application (MetaFrontier on AgentState = (q, L))
// ---------------------------------------------------------------------------

export interface AgentConfiguration<S, A, TMeta = unknown> {
  readonly id: string
  readonly quotient: StateQuotient<S>
  readonly library: MorphismLibrary<S, A>
  readonly metaCost: DiscreteCost
  readonly metaState: TMeta
  readonly signature: string
  readonly toAgent: () => DiscreteAgent<S, A>
}

export interface MetaMorphism<S, A, TMeta = unknown> {
  readonly name: string
  readonly cost: DiscreteCost
  readonly apply: (
    current: AgentConfiguration<S, A, TMeta>,
  ) => AgentConfiguration<S, A, TMeta> | null
}

export interface EvaluatedMetaState<S, A, TMeta = unknown> {
  readonly config: AgentConfiguration<S, A, TMeta>
  readonly evaluation: BoundaryEvaluationReport
  readonly generationDiscovered: bigint
  readonly lineage: readonly string[]
}

export interface MetaFrontierOptions {
  readonly frontierWidth: bigint
  readonly maxGenerations: bigint
}

export interface MetaGenerationSnapshot {
  readonly generation: bigint
  readonly frontierSize: bigint
  readonly bestIB: ExactRatio
  readonly frontierIds: readonly string[]
}

export interface MetaFrontierReport<S, A, TMeta = unknown> {
  readonly frontierWidth: bigint
  readonly generationsRun: bigint
  readonly initialIB: ExactRatio
  readonly finalIB: ExactRatio
  readonly strictGainAchieved: boolean
  readonly bestState: EvaluatedMetaState<S, A, TMeta>
  readonly finalFrontier: readonly EvaluatedMetaState<S, A, TMeta>[]
  readonly history: readonly MetaGenerationSnapshot[]
  readonly totalMetaEvaluations: bigint
}

/**
 * Self-Application Recursion Principle:
 * Lifts the exact same discrete problem category onto AgentState = (q, L),
 * gated strictly by ImmutableBoundary on training suites (never leaking held-out eval!).
 */
export class MetaFrontier<S, A, TMeta = unknown> {
  evolve(
    initialConfig: AgentConfiguration<S, A, TMeta>,
    metaMorphisms: readonly MetaMorphism<S, A, TMeta>[],
    boundary: ImmutableBoundary<S, A>,
    problems: readonly DiscreteProblem<S, A>[],
    options: MetaFrontierOptions,
  ): MetaFrontierReport<S, A, TMeta> {
    if (options.frontierWidth < 1n) {
      throw new Error(`MetaFrontier width must be >= 1, received ${options.frontierWidth.toString()}`)
    }
    if (options.maxGenerations < 0n) {
      throw new Error(`maxGenerations must be non-negative, received ${options.maxGenerations.toString()}`)
    }

    let totalMetaEvaluations = 0n
    const evalCache = new Map<string, BoundaryEvaluationReport>()

    const evaluateOnce = (cfg: AgentConfiguration<S, A, TMeta>): BoundaryEvaluationReport => {
      const cached = evalCache.get(cfg.signature)
      if (cached !== undefined) {
        return cached
      }
      totalMetaEvaluations += 1n
      const rep = boundary.evaluateAgent(cfg.toAgent(), problems)
      evalCache.set(cfg.signature, rep)
      return rep
    }

    const initialEval = evaluateOnce(initialConfig)
    const initialState: EvaluatedMetaState<S, A, TMeta> = {
      config: initialConfig,
      evaluation: initialEval,
      generationDiscovered: 0n,
      lineage: [initialConfig.id],
    }

    let bestState: EvaluatedMetaState<S, A, TMeta> = initialState
    let frontier: EvaluatedMetaState<S, A, TMeta>[] = [initialState]
    const history: MetaGenerationSnapshot[] = [
      {
        generation: 0n,
        frontierSize: 1n,
        bestIB: initialEval.intelligenceIB,
        frontierIds: [initialConfig.id],
      },
    ]

    const compareStates = (
      a: EvaluatedMetaState<S, A, TMeta>,
      b: EvaluatedMetaState<S, A, TMeta>,
    ): number => {
      const ibCmp = ratioCmp(b.evaluation.intelligenceIB, a.evaluation.intelligenceIB)
      if (ibCmp !== 0) {
        return ibCmp
      }
      const costOrder = costCmp(a.config.metaCost, b.config.metaCost)
      if (costOrder !== 0) {
        return costOrder
      }
      return a.config.id < b.config.id ? -1 : a.config.id > b.config.id ? 1 : 0
    }

    let generationsRun = 0n
    for (let gen = 1n; gen <= options.maxGenerations; gen += 1n) {
      generationsRun = gen
      const poolBySig = new Map<string, EvaluatedMetaState<S, A, TMeta>>()

      const consider = (st: EvaluatedMetaState<S, A, TMeta>): void => {
        const prev = poolBySig.get(st.config.signature)
        if (prev === undefined || compareStates(st, prev) < 0) {
          poolBySig.set(st.config.signature, st)
        }
        if (compareStates(st, bestState) < 0) {
          bestState = st
        }
      }

      for (const cur of frontier) {
        consider(cur)
        for (const metaMor of metaMorphisms) {
          const nextCfg = metaMor.apply(cur.config)
          if (nextCfg === null) {
            continue
          }
          const withCost: AgentConfiguration<S, A, TMeta> = {
            ...nextCfg,
            metaCost: costAdd(cur.config.metaCost, metaMor.cost),
          }
          const evalRep = evaluateOnce(withCost)
          consider({
            config: withCost,
            evaluation: evalRep,
            generationDiscovered: gen,
            lineage: [...cur.lineage, `${metaMor.name}->${withCost.id}`],
          })
        }
      }

      const candidates = [...poolBySig.values()].sort(compareStates)

      if (options.frontierWidth === 1n) {
        frontier = candidates.slice(0, 1)
      } else {
        const nextFrontier: EvaluatedMetaState<S, A, TMeta>[] = []
        const chosenSigs = new Set<string>()
        const champ = candidates[0]
        if (champ !== undefined) {
          nextFrontier.push(champ)
          chosenSigs.add(champ.config.signature)
        }

        const remaining = candidates
          .filter(c => !chosenSigs.has(c.config.signature))
          .sort((a, b) => {
            const ibCmp = ratioCmp(b.evaluation.intelligenceIB, a.evaluation.intelligenceIB)
            if (ibCmp !== 0) {
              return ibCmp
            }
            if (a.generationDiscovered !== b.generationDiscovered) {
              return a.generationDiscovered > b.generationDiscovered ? -1 : 1
            }
            const costOrder = costCmp(a.config.metaCost, b.config.metaCost)
            if (costOrder !== 0) {
              return costOrder
            }
            return a.config.id < b.config.id ? -1 : a.config.id > b.config.id ? 1 : 0
          })

        for (const item of remaining) {
          if (BigInt(nextFrontier.length) >= options.frontierWidth) {
            break
          }
          nextFrontier.push(item)
          chosenSigs.add(item.config.signature)
        }
        frontier = nextFrontier
      }

      history.push({
        generation: gen,
        frontierSize: BigInt(frontier.length),
        bestIB: bestState.evaluation.intelligenceIB,
        frontierIds: frontier.map(f => f.config.id),
      })
    }

    return Object.freeze({
      frontierWidth: options.frontierWidth,
      generationsRun,
      initialIB: initialEval.intelligenceIB,
      finalIB: bestState.evaluation.intelligenceIB,
      strictGainAchieved: ratioGt(bestState.evaluation.intelligenceIB, initialEval.intelligenceIB),
      bestState,
      finalFrontier: Object.freeze(frontier),
      history: Object.freeze(history),
      totalMetaEvaluations,
    })
  }
}

export interface FrontierDisagreementEntry<S, A = unknown> {
  readonly problem: DiscreteProblem<S, A>
  readonly solvedByAgents: bigint
  readonly totalAgents: bigint
  readonly solveRatio: ExactRatio
  readonly distanceToHalfNumerator: bigint
}

/**
 * Exact discrete anti-stagnation selector:
 * picks verifiable problems where frontier agents disagree (0 < solved < k),
 * ordered closest to exact ratio 1/2 using pure BigInt arithmetic |2*solved - k|.
 */
export function selectFrontierDisagreementProblems<S, A>(
  frontierAgents: readonly DiscreteAgent<S, A>[],
  candidateProblems: readonly DiscreteProblem<S, A>[],
  boundary: ImmutableBoundary<S, A>,
): readonly FrontierDisagreementEntry<S, A>[] {
  const k = BigInt(frontierAgents.length)
  if (k < 2n || candidateProblems.length === 0) {
    return []
  }

  const perAgentSolved = frontierAgents.map(agent => {
    const rep = boundary.evaluateAgent(agent, candidateProblems)
    const map = new Map<string, boolean>()
    for (const r of rep.records) {
      map.set(r.problemId, r.countedAsSolved)
    }
    return map
  })

  const disagreements: FrontierDisagreementEntry<S, A>[] = []
  for (const prob of candidateProblems) {
    let solved = 0n
    for (const m of perAgentSolved) {
      if (m.get(prob.id) === true) {
        solved += 1n
      }
    }
    if (solved > 0n && solved < k) {
      disagreements.push({
        problem: prob,
        solvedByAgents: solved,
        totalAgents: k,
        solveRatio: makeRatio(solved, k),
        distanceToHalfNumerator: bigintAbs(2n * solved - k),
      })
    }
  }

  disagreements.sort((a, b) => {
    if (a.distanceToHalfNumerator !== b.distanceToHalfNumerator) {
      return a.distanceToHalfNumerator < b.distanceToHalfNumerator ? -1 : 1
    }
    return a.problem.id < b.problem.id ? -1 : a.problem.id > b.problem.id ? 1 : 0
  })

  return disagreements
}

// ---------------------------------------------------------------------------
// 9. Compositional Discrete Predicate DSL (P_DSL) & Ascending-DL CEGAR Synthesis
//    (Prefix-Free Elias-Gamma DL, Arbitrary-Channel Stencils/Aggregates, Positive-Witness Priority)
// ---------------------------------------------------------------------------

export interface ObservableStepRecord {
  readonly action: string
  readonly channels: readonly bigint[]
}

export interface ObservableEventTrace {
  readonly channels: readonly bigint[]
  readonly history?: readonly ObservableStepRecord[]
}

export type DiscretePredicateAst =
  | { readonly kind: 'eq_const'; readonly channel: number; readonly value: bigint }
  | { readonly kind: 'lt_const'; readonly channel: number; readonly value: bigint }
  | { readonly kind: 'eq_channels'; readonly left: number; readonly right: number }
  | { readonly kind: 'lt_channels'; readonly left: number; readonly right: number }
  | {
      readonly kind: 'xor_eq'
      readonly left: number
      readonly right: number
      readonly value: bigint
    }
  | {
      readonly kind: 'mod_sum_eq'
      readonly left: number
      readonly right: number
      readonly modulus: bigint
      readonly remainder: bigint
    }
  | {
      readonly kind: 'stencil_sum_eq'
      readonly indices: readonly number[]
      readonly target: bigint
    }
  | {
      readonly kind: 'window_sum_eq'
      readonly startChannel: number
      readonly windowLength: number
      readonly target: bigint
    }
  | {
      readonly kind: 'aggregate_ge'
      readonly startChannel: number
      readonly length: number
      readonly threshold: bigint
    }
  | {
      readonly kind: 'temporal_latch'
      readonly setAction: string
      readonly setChannel: number
      readonly setValue: bigint
      readonly resetAction?: string
    }
  | {
      readonly kind: 'not'
      readonly inner: DiscretePredicateAst
    }
  | {
      readonly kind: 'and'
      readonly left: DiscretePredicateAst
      readonly right: DiscretePredicateAst
    }

/**
 * Uniquely decodable prefix-free bit length over ALL JS UTF-16 strings (including code units > 255
 * and lone surrogates): length prefix + 1 flag bit per code unit (0 + 8 bits for 0..255, 1 + 16 bits for >255).
 */
function stringPrefixFreeBits(s: string): bigint {
  let payloadBits = 0n
  for (let i = 0; i < s.length; i += 1) {
    payloadBits += s.charCodeAt(i) <= 255 ? 9n : 17n
  }
  return eliasGammaNonNegBits(BigInt(s.length)) + payloadBits
}

/**
 * Exact prefix-free integer description length DL(p) over P_DSL.
 * Uses a fixed 4-bit opcode tag (12 constructors <= 16) plus prefix-free Elias-gamma
 * bit lengths for every channel index, window length, modulus, constant, and string,
 * guaranteeing Kraft's inequality sum_{p in P_DSL} 2^{-DL(p)} <= 1 across all integers.
 */
export function predicateDescriptionLength(ast: DiscretePredicateAst): bigint {
  const idxBits = (n: number): bigint => {
    if (!isNonNegSafeInt(n)) {
      throw new RangeError(
        `predicateDescriptionLength requires non-negative safe integer index, got ${String(n)}`,
      )
    }
    return eliasGammaNonNegBits(BigInt(n))
  }
  const nonNegBigIntBits = (v: bigint, label: string): bigint => {
    if (v < 0n) {
      throw new RangeError(
        `predicateDescriptionLength ${label} must be non-negative, got ${v.toString()}`,
      )
    }
    return eliasGammaNonNegBits(v)
  }
  switch (ast.kind) {
    case 'eq_const':
      return 4n + idxBits(ast.channel) + eliasGammaSignedBits(ast.value)
    case 'lt_const':
      return 4n + idxBits(ast.channel) + eliasGammaSignedBits(ast.value)
    case 'eq_channels':
      return 4n + idxBits(ast.left) + idxBits(ast.right)
    case 'lt_channels':
      return 4n + idxBits(ast.left) + idxBits(ast.right)
    case 'xor_eq':
      return 4n + idxBits(ast.left) + idxBits(ast.right) + eliasGammaSignedBits(ast.value)
    case 'mod_sum_eq':
      return (
        4n +
        idxBits(ast.left) +
        idxBits(ast.right) +
        nonNegBigIntBits(ast.modulus, 'modulus') +
        nonNegBigIntBits(ast.remainder, 'remainder')
      )
    case 'stencil_sum_eq': {
      let bits = 4n + eliasGammaNonNegBits(BigInt(ast.indices.length))
      for (const idx of ast.indices) {
        bits += idxBits(idx)
      }
      return bits + eliasGammaSignedBits(ast.target)
    }
    case 'window_sum_eq':
      return (
        4n +
        idxBits(ast.startChannel) +
        idxBits(ast.windowLength) +
        eliasGammaSignedBits(ast.target)
      )
    case 'aggregate_ge':
      return (
        4n +
        idxBits(ast.startChannel) +
        idxBits(ast.length) +
        eliasGammaSignedBits(ast.threshold)
      )
    case 'temporal_latch': {
      const hasReset = ast.resetAction !== undefined
      return (
        4n +
        1n +
        stringPrefixFreeBits(ast.setAction) +
        idxBits(ast.setChannel) +
        eliasGammaSignedBits(ast.setValue) +
        (hasReset ? stringPrefixFreeBits(ast.resetAction!) : 0n)
      )
    }
    case 'not':
      return 4n + predicateDescriptionLength(ast.inner)
    case 'and':
      return 4n + predicateDescriptionLength(ast.left) + predicateDescriptionLength(ast.right)
  }
}

export function formatPredicateAst(ast: DiscretePredicateAst): string {
  switch (ast.kind) {
    case 'eq_const':
      return `ch[${ast.channel}]==${ast.value.toString()}`
    case 'lt_const':
      return `ch[${ast.channel}]<${ast.value.toString()}`
    case 'eq_channels':
      return `ch[${ast.left}]==ch[${ast.right}]`
    case 'lt_channels':
      return `ch[${ast.left}]<ch[${ast.right}]`
    case 'xor_eq':
      return `(ch[${ast.left}]^ch[${ast.right}])==${ast.value.toString()}`
    case 'mod_sum_eq':
      return `((ch[${ast.left}]+ch[${ast.right}])%${ast.modulus.toString()})==${ast.remainder.toString()}`
    case 'stencil_sum_eq':
      return `sum(${ast.indices.join(',')})==${ast.target.toString()}`
    case 'window_sum_eq':
      return `winSum(${ast.startChannel}..${ast.startChannel + ast.windowLength - 1})==${ast.target.toString()}`
    case 'aggregate_ge':
      return `aggSum(${ast.startChannel}..${ast.startChannel + ast.length - 1})>=${ast.threshold.toString()}`
    case 'temporal_latch':
      return `latch(set=${ast.setAction}@ch[${ast.setChannel}]==${ast.setValue.toString()}${ast.resetAction ? `,reset=${ast.resetAction}` : ''})`
    case 'not':
      return `!(${formatPredicateAst(ast.inner)})`
    case 'and':
      return `(${formatPredicateAst(ast.left)}&&${formatPredicateAst(ast.right)})`
  }
}

export function evaluatePredicateAst(
  ast: DiscretePredicateAst,
  obs: ObservableEventTrace,
): boolean {
  const ch = obs.channels
  switch (ast.kind) {
    case 'eq_const':
      return (ch[ast.channel] ?? 0n) === ast.value
    case 'lt_const':
      return (ch[ast.channel] ?? 0n) < ast.value
    case 'eq_channels':
      return (ch[ast.left] ?? 0n) === (ch[ast.right] ?? 0n)
    case 'lt_channels':
      return (ch[ast.left] ?? 0n) < (ch[ast.right] ?? 0n)
    case 'xor_eq':
      return ((ch[ast.left] ?? 0n) ^ (ch[ast.right] ?? 0n)) === ast.value
    case 'mod_sum_eq': {
      const m = ast.modulus
      if (m <= 0n) {
        return false
      }
      const s = (ch[ast.left] ?? 0n) + (ch[ast.right] ?? 0n)
      return ((s % m) + m) % m === ast.remainder
    }
    case 'stencil_sum_eq': {
      let sum = 0n
      for (const idx of ast.indices) {
        sum += ch[idx] ?? 0n
      }
      return sum === ast.target
    }
    case 'window_sum_eq': {
      let sum = 0n
      const end = ast.startChannel + ast.windowLength
      for (let idx = ast.startChannel; idx < end; idx += 1) {
        sum += ch[idx] ?? 0n
      }
      return sum === ast.target
    }
    case 'aggregate_ge': {
      let sum = 0n
      const end = ast.startChannel + ast.length
      for (let idx = ast.startChannel; idx < end; idx += 1) {
        sum += ch[idx] ?? 0n
      }
      return sum >= ast.threshold
    }
    case 'temporal_latch': {
      const hist = obs.history ?? []
      let latched = false
      for (const rec of hist) {
        if (ast.resetAction !== undefined && rec.action === ast.resetAction) {
          latched = false
        }
        if (
          rec.action === ast.setAction &&
          (rec.channels[ast.setChannel] ?? 0n) === ast.setValue
        ) {
          latched = true
        }
      }
      return latched
    }
    case 'not':
      return !evaluatePredicateAst(ast.inner, obs)
    case 'and':
      return evaluatePredicateAst(ast.left, obs) && evaluatePredicateAst(ast.right, obs)
  }
}

export interface SynthesizedPredicateResult {
  readonly found: boolean
  readonly predicate: DiscretePredicateAst | null
  readonly descriptionLength: bigint
  readonly candidatesEvaluated: bigint
}

function prioritizeWitnessBigints(
  posValues: Iterable<bigint>,
  negValues: Iterable<bigint>,
  maxNegOnly: number = 8,
): bigint[] {
  const posSet = new Set<bigint>(posValues)
  const negOnly = new Set<bigint>()
  for (const v of negValues) {
    if (!posSet.has(v)) {
      negOnly.add(v)
    }
  }
  const sortAsc = (a: bigint, b: bigint): number => (a < b ? -1 : a > b ? 1 : 0)
  const posSorted = [...posSet].sort(sortAsc)
  const negSorted = [...negOnly].sort(sortAsc).slice(0, maxNegOnly)
  return [...posSorted, ...negSorted]
}

/**
 * Ascending-DL(p) Compositional Predicate Synthesizer over P_DSL.
 * Takes ONLY observable event traces for two contradictory classes (positive vs negative),
 * with ZERO predicateCatalog and ZERO hidden-state peeking.
 * - Prioritizes positive-witness constant values (never drops positive witnesses via blind slicing).
 * - Uses prefix-free Elias-gamma DL(p) ordering.
 * - Supports arbitrary channel counts via `window_sum_eq` and `aggregate_ge` stencils.
 * - Searches semantically-deduped depth-2 conjunctions including negated atoms (`!A && B`)
 *   in strict ascending DL(p) order.
 */
export function synthesizeCompositionalPredicate(
  positives: readonly ObservableEventTrace[],
  negatives: readonly ObservableEventTrace[],
  options: {
    readonly maxCandidates?: bigint
    readonly includeConjunctions?: boolean
    readonly chargeCandidate?: () => boolean
  } = {},
): SynthesizedPredicateResult {
  if (positives.length === 0 || negatives.length === 0) {
    return { found: false, predicate: null, descriptionLength: 0n, candidatesEvaluated: 0n }
  }

  const maxCandidates = options.maxCandidates ?? 4_000n
  const allObs = [...positives, ...negatives]
  const channelCount = allObs.reduce((m, o) => (o.channels.length > m ? o.channels.length : m), 0)

  const candidates: DiscretePredicateAst[] = []
  const seenKey = new Set<string>()
  const addCandidate = (p: DiscretePredicateAst): void => {
    const k = JSON.stringify(p, (_key, val) => (typeof val === 'bigint' ? val.toString() : val))
    if (!seenKey.has(k)) {
      seenKey.add(k)
      candidates.push(p)
    }
  }

  // Tier 1: Unary channel equality & inequality from positive-witness-prioritized values
  for (let c = 0; c < channelCount; c += 1) {
    const posVals = positives.map(o => o.channels[c] ?? 0n)
    const negVals = negatives.map(o => o.channels[c] ?? 0n)
    const vals = prioritizeWitnessBigints(posVals, negVals, 16)
    for (const v of vals) {
      addCandidate({ kind: 'eq_const', channel: c, value: v })
      addCandidate({ kind: 'lt_const', channel: c, value: v })
    }
  }

  // Tier 2: Relational comparators between channel pairs
  const maxPairChannels = channelCount < 16 ? channelCount : 16
  for (let i = 0; i < maxPairChannels; i += 1) {
    for (let j = i + 1; j < maxPairChannels; j += 1) {
      addCandidate({ kind: 'eq_channels', left: i, right: j })
      addCandidate({ kind: 'lt_channels', left: i, right: j })
      addCandidate({ kind: 'lt_channels', left: j, right: i })
    }
  }

  // Tier 3: XOR / parity / modular-sum predicates over channel pairs (all positive-witness XORs kept!)
  for (let i = 0; i < maxPairChannels; i += 1) {
    for (let j = i + 1; j < maxPairChannels; j += 1) {
      const posXors = positives.map(o => (o.channels[i] ?? 0n) ^ (o.channels[j] ?? 0n))
      const negXors = negatives.map(o => (o.channels[i] ?? 0n) ^ (o.channels[j] ?? 0n))
      for (const xv of prioritizeWitnessBigints(posXors, negXors, 4)) {
        addCandidate({ kind: 'xor_eq', left: i, right: j, value: xv })
      }
      addCandidate({ kind: 'mod_sum_eq', left: i, right: j, modulus: 2n, remainder: 0n })
      addCandidate({ kind: 'mod_sum_eq', left: i, right: j, modulus: 2n, remainder: 1n })
    }
  }

  // Tier 4: Temporal latches over observable action-observation history (all positive-witness values kept!)
  const histActions = new Set<string>()
  for (const o of allObs) {
    for (const rec of o.history ?? []) {
      histActions.add(rec.action)
    }
  }
  const sortedHistActions = [...histActions].sort()
  for (const act of sortedHistActions) {
    for (let c = 0; c < maxPairChannels; c += 1) {
      const posObsVals: bigint[] = []
      const negObsVals: bigint[] = []
      for (const o of positives) {
        for (const rec of o.history ?? []) {
          if (rec.action === act) {
            posObsVals.push(rec.channels[c] ?? 0n)
          }
        }
      }
      for (const o of negatives) {
        for (const rec of o.history ?? []) {
          if (rec.action === act) {
            negObsVals.push(rec.channels[c] ?? 0n)
          }
        }
      }
      for (const v of prioritizeWitnessBigints(posObsVals, negObsVals, 4)) {
        addCandidate({ kind: 'temporal_latch', setAction: act, setChannel: c, setValue: v })
        for (const resetAct of sortedHistActions) {
          if (resetAct !== act) {
            addCandidate({
              kind: 'temporal_latch',
              setAction: act,
              setChannel: c,
              setValue: v,
              resetAction: resetAct,
            })
          }
        }
      }
    }
  }

  // Tier 5: Arbitrary-channel coordinate-relative windows (`window_sum_eq`) and threshold
  // aggregates (`aggregate_ge`) — zero `channelCount > 8` lockout!
  if (channelCount >= 2) {
    const windowSum = (o: ObservableEventTrace, start: number, len: number): bigint => {
      let s = 0n
      for (let idx = start; idx < start + len; idx += 1) {
        s += o.channels[idx] ?? 0n
      }
      return s
    }

    // Full-channel aggregate sum and threshold (works for ANY channelCount >= 2)
    const posFullSums = positives.map(o => windowSum(o, 0, channelCount))
    const negFullSums = negatives.map(o => windowSum(o, 0, channelCount))
    const fullSums = prioritizeWitnessBigints(posFullSums, negFullSums, 6)
    for (const sv of fullSums) {
      addCandidate({ kind: 'window_sum_eq', startChannel: 0, windowLength: channelCount, target: sv })
      addCandidate({ kind: 'aggregate_ge', startChannel: 0, length: channelCount, threshold: sv })
    }
    if (channelCount <= 8) {
      const allIdx = Array.from({ length: channelCount }, (_, idx) => idx)
      for (const sv of fullSums) {
        addCandidate({ kind: 'stencil_sum_eq', indices: allIdx, target: sv })
      }
    }

    // Coordinate-relative contiguous patch/window stencils for arbitrary channelCount
    const windowLengths = [2, 3, 4].filter(w => w < channelCount)
    for (const wLen of windowLengths) {
      for (let start = 0; start <= channelCount - wLen; start += 1) {
        const posWinSums = positives.map(o => windowSum(o, start, wLen))
        const negWinSums = negatives.map(o => windowSum(o, start, wLen))
        const prioritized = prioritizeWitnessBigints(posWinSums, negWinSums, 2)
        for (const sv of prioritized) {
          addCandidate({
            kind: 'window_sum_eq',
            startChannel: start,
            windowLength: wLen,
            target: sv,
          })
          addCandidate({
            kind: 'aggregate_ge',
            startChannel: start,
            length: wLen,
            threshold: sv,
          })
        }
      }
    }
  }

  // Order deterministically by ascending prefix-free Elias-gamma integer DL(p)
  const comparePreds = (a: DiscretePredicateAst, b: DiscretePredicateAst): number => {
    const da = predicateDescriptionLength(a)
    const db = predicateDescriptionLength(b)
    if (da !== db) {
      return da < db ? -1 : 1
    }
    const fa = JSON.stringify(a, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))
    const fb = JSON.stringify(b, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))
    return fa < fb ? -1 : fa > fb ? 1 : 0
  }
  candidates.sort(comparePreds)

  const separatesDirect = (pred: DiscretePredicateAst): boolean =>
    positives.every(o => evaluatePredicateAst(pred, o)) &&
    negatives.every(o => !evaluatePredicateAst(pred, o))

  const separatesInverted = (pred: DiscretePredicateAst): boolean =>
    positives.every(o => !evaluatePredicateAst(pred, o)) &&
    negatives.every(o => evaluatePredicateAst(pred, o))

  let evaluated = 0n
  // Semantic dedup by exact truth mask over negatives (for atoms covering ALL positives)
  const directCoverByNegMask = new Map<string, { readonly pred: DiscretePredicateAst; readonly dl: bigint }>()
  // Semantic dedup by exact truth mask over positives (for atoms covering ALL negatives, enabling !(A && B))
  const negCoverByPosMask = new Map<string, { readonly pred: DiscretePredicateAst; readonly dl: bigint }>()
  let bestInverted: { readonly pred: DiscretePredicateAst; readonly dl: bigint } | null = null

  const recordDirectCover = (pred: DiscretePredicateAst, negMask: string): void => {
    const dl = predicateDescriptionLength(pred)
    const prev = directCoverByNegMask.get(negMask)
    if (prev === undefined || dl < prev.dl) {
      directCoverByNegMask.set(negMask, { pred, dl })
    }
  }

  const recordNegCover = (pred: DiscretePredicateAst, posMask: string): void => {
    const dl = predicateDescriptionLength(pred)
    const prev = negCoverByPosMask.get(posMask)
    if (prev === undefined || dl < prev.dl) {
      negCoverByPosMask.set(posMask, { pred, dl })
    }
  }

  for (const cand of candidates) {
    if (evaluated >= maxCandidates) {
      break
    }
    if (options.chargeCandidate !== undefined && !options.chargeCandidate()) {
      break
    }
    const candDl = predicateDescriptionLength(cand)
    if (bestInverted !== null && candDl >= bestInverted.dl) {
      return {
        found: true,
        predicate: bestInverted.pred,
        descriptionLength: bestInverted.dl,
        candidatesEvaluated: evaluated,
      }
    }
    evaluated += 1n

    let posHits = 0
    let posMask = ''
    for (const o of positives) {
      const hit = evaluatePredicateAst(cand, o)
      if (hit) {
        posHits += 1
        posMask += '1'
      } else {
        posMask += '0'
      }
    }

    let negHits = 0
    let negMask = ''
    for (const o of negatives) {
      const hit = evaluatePredicateAst(cand, o)
      if (hit) {
        negHits += 1
        negMask += '1'
      } else {
        negMask += '0'
      }
    }

    if (posHits === positives.length && negHits === 0) {
      return {
        found: true,
        predicate: cand,
        descriptionLength: candDl,
        candidatesEvaluated: evaluated,
      }
    }
    if (bestInverted === null && posHits === 0 && negHits === negatives.length) {
      const inv: DiscretePredicateAst = { kind: 'not', inner: cand }
      bestInverted = { pred: inv, dl: predicateDescriptionLength(inv) }
    }

    // Collect informative positive-covering literals (both A and !A) for depth-2 conjunctions
    if (posHits === positives.length && negHits < negatives.length) {
      recordDirectCover(cand, negMask)
    } else if (posHits === 0 && negHits > 0) {
      const invNegMask = negMask
        .split('')
        .map(ch => (ch === '1' ? '0' : '1'))
        .join('')
      recordDirectCover({ kind: 'not', inner: cand }, invNegMask)
    }

    // Collect informative negative-covering literals (both A and !A) for !(A && B)
    if (negHits === negatives.length && posHits < positives.length) {
      recordNegCover(cand, posMask)
    } else if (negHits === 0 && posHits > 0) {
      const invPosMask = posMask
        .split('')
        .map(ch => (ch === '1' ? '0' : '1'))
        .join('')
      recordNegCover({ kind: 'not', inner: cand }, invPosMask)
    }
  }

  if (bestInverted !== null) {
    return {
      found: true,
      predicate: bestInverted.pred,
      descriptionLength: bestInverted.dl,
      candidatesEvaluated: evaluated,
    }
  }

  // Depth-2 conjunctions over semantically-deduped informative atoms (including !A && B),
  // strictly ordered by ascending DL(p) before evaluation!
  if (options.includeConjunctions !== false) {
    const directAtoms = [...directCoverByNegMask.values()]
      .sort((a, b) => comparePreds(a.pred, b.pred))
      .slice(0, 48)
    const negAtoms = [...negCoverByPosMask.values()]
      .sort((a, b) => comparePreds(a.pred, b.pred))
      .slice(0, 48)

    const depth2Candidates: { readonly pred: DiscretePredicateAst; readonly dl: bigint }[] = []

    for (let i = 0; i < directAtoms.length; i += 1) {
      for (let j = i + 1; j < directAtoms.length; j += 1) {
        const conj: DiscretePredicateAst = {
          kind: 'and',
          left: directAtoms[i]!.pred,
          right: directAtoms[j]!.pred,
        }
        depth2Candidates.push({ pred: conj, dl: predicateDescriptionLength(conj) })
      }
    }
    for (let i = 0; i < negAtoms.length; i += 1) {
      for (let j = i + 1; j < negAtoms.length; j += 1) {
        const invConj: DiscretePredicateAst = {
          kind: 'not',
          inner: {
            kind: 'and',
            left: negAtoms[i]!.pred,
            right: negAtoms[j]!.pred,
          },
        }
        depth2Candidates.push({ pred: invConj, dl: predicateDescriptionLength(invConj) })
      }
    }

    depth2Candidates.sort((a, b) => {
      if (a.dl !== b.dl) {
        return a.dl < b.dl ? -1 : 1
      }
      return comparePreds(a.pred, b.pred)
    })

    for (const item of depth2Candidates) {
      if (evaluated >= maxCandidates) {
        break
      }
      if (options.chargeCandidate !== undefined && !options.chargeCandidate()) {
        break
      }
      evaluated += 1n
      if (separatesDirect(item.pred)) {
        return {
          found: true,
          predicate: item.pred,
          descriptionLength: item.dl,
          candidatesEvaluated: evaluated,
        }
      }
      if (separatesInverted(item.pred)) {
        const inv: DiscretePredicateAst = { kind: 'not', inner: item.pred }
        return {
          found: true,
          predicate: inv,
          descriptionLength: predicateDescriptionLength(inv),
          candidatesEvaluated: evaluated,
        }
      }
    }
  }

  return {
    found: false,
    predicate: null,
    descriptionLength: 0n,
    candidatesEvaluated: evaluated,
  }
}
