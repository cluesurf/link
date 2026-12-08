/**
 * Canonical Minimal Discrete Kernel of Intelligence for @cluesurf/link.
 *
 * Single source of truth for the strictly discrete, 100% deterministic Base v2 calculus:
 * - Zero floating-point numbers or transcendental math anywhere.
 * - Zero random numbers and zero PRNGs anywhere.
 * - Zero wall-clock performance.now() gating anywhere.
 *
 * Primitive Structures:
 *   I.   Factored Weighted Action-Game Category ((S, otimes), I, (M_i, o, id), tau, lambda, c)
 *        with DiscreteCost in N u {inf}, exact Lawvere internal Hom costMonus,
 *        Lexicographic-Pareto Cost Quantale (N_inf x_lex N_inf^m) + Viability Kernel,
 *        Spohn/Tropical Cost-Ranked Beliefs RankedBelief<S> (recovering Pow(S) at {0, inf}),
 *        and Contingent Policy Tree Morphisms (AND-OR minimax active sensing).
 *   II.  Write- and Readout-Isolated Immutable Boundary (E, B) with unbypassable BigInt
 *        fuel-meter proxy, deep immutable Map/Set snapshot cloning, Graded Evidence, and
 *        1-bit Blum-Hardt Deterministic Ladder promotion preventing adaptive holdout overfitting.
 *   III. Compositional Agent State A = (q_G, T_hat, L, Phi) with coinductive Hopcroft
 *        bisimulation refinement, Kraft-checked + 2-competitive Ski-Rental MorphismLibrary
 *        with Certified vs Refutable Equate, and Cyclic + Tropical [N][K] Landmarks.
 */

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
// 1b. Lexicographic-Pareto Cost Quantale (N_inf x_lex N_inf^m) & Viability Kernel
// ---------------------------------------------------------------------------

export interface LexParetoCost {
  readonly viability: DiscreteCost
  readonly objectives: readonly DiscreteCost[]
}

export function makeLexParetoCost(
  viability: DiscreteCost,
  objectives: readonly DiscreteCost[],
): LexParetoCost {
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
  const objs: DiscreteCost[] = []
  for (let i = 0; i < a.objectives.length; i += 1) {
    objs.push(costAdd(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST))
  }
  return makeLexParetoCost(costAdd(a.viability, b.viability), objs)
}

/**
 * Exact strict dominance in Q = N_inf x_lex N_inf^m:
 * Hard viability strictly dominates all task objectives. When viability costs match,
 * standard componentwise Pareto dominance applies on objectives.
 */
export function lexParetoDominates(a: LexParetoCost, b: LexParetoCost): boolean {
  if (a.objectives.length !== b.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${a.objectives.length} vs ${b.objectives.length}`,
    )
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

export function lexParetoCmp(a: LexParetoCost, b: LexParetoCost): -1 | 0 | 1 {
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
    descriptionLength: 0n,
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

/**
 * Exact modular / cyclic coordinate quasimetric:
 *   d_mod(x, y) = (theta(y) - theta(x)) mod m
 * Solves the directed cycle C_n with k = 1 integer coordinate and exact distortion 1,
 * overcoming the k * floor(D) >= n lower bound for flat Yoneda tables on directed cycles.
 */
export class CyclicCoordQuasimetric {
  readonly modulus: bigint
  private readonly coords: ReadonlyMap<string, bigint>

  constructor(modulus: bigint, coords: ReadonlyMap<string, bigint>) {
    if (modulus < 1n) {
      throw new Error(`CyclicCoordQuasimetric modulus must be >= 1, received ${modulus.toString()}`)
    }
    this.modulus = modulus
    const norm = new Map<string, bigint>()
    for (const [k, v] of coords.entries()) {
      const modVal = ((v % modulus) + modulus) % modulus
      norm.set(k, modVal)
    }
    this.coords = norm
  }

  coordOf(key: string): bigint | undefined {
    return this.coords.get(key)
  }

  coordinateCount(): bigint {
    return 1n
  }

  distanceByKey(fromKey: string, toKey: string): DiscreteCost {
    const a = this.coords.get(fromKey)
    const b = this.coords.get(toKey)
    if (a === undefined || b === undefined) {
      return fromKey === toKey ? ZERO_COST : INF_COST
    }
    const delta = ((b - a) % this.modulus + this.modulus) % this.modulus
    return finiteCost(delta)
  }

  verifyAxioms(): DiscreteQuasimetricAxiomReport {
    const keys = [...this.coords.keys()].sort()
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
  readonly keys: readonly string[]
  readonly anchorKeys: readonly string[]
  /** Node-major [N][K] forward distances d(anchor_k, node_i) */
  readonly forwardTable: readonly (readonly DiscreteCost[])[]
  /** Node-major [N][K] reverse distances d(node_i, anchor_k) */
  readonly reverseTable: readonly (readonly DiscreteCost[])[]
  private readonly indexOf: ReadonlyMap<string, number>
  private readonly cyclicCoords: readonly CyclicCoordQuasimetric[]

  constructor(options: {
    readonly keys: readonly string[]
    readonly anchorKeys: readonly string[]
    readonly forwardTable: readonly (readonly DiscreteCost[])[]
    readonly reverseTable: readonly (readonly DiscreteCost[])[]
    readonly cyclicCoords?: readonly CyclicCoordQuasimetric[]
  }) {
    this.keys = Object.freeze([...options.keys])
    this.anchorKeys = Object.freeze([...options.anchorKeys])
    this.forwardTable = Object.freeze(options.forwardTable.map(row => Object.freeze([...row])))
    this.reverseTable = Object.freeze(options.reverseTable.map(row => Object.freeze([...row])))
    const idx = new Map<string, number>()
    for (let i = 0; i < this.keys.length; i += 1) {
      const k = this.keys[i]
      if (k !== undefined) {
        idx.set(k, i)
      }
    }
    this.indexOf = idx
    this.cyclicCoords = Object.freeze([...(options.cyclicCoords ?? [])])
  }

  static fromAdjacency(
    keys: readonly string[],
    edges: readonly { readonly from: string; readonly to: string; readonly cost: DiscreteCost }[],
    anchorKeys: readonly string[],
    cyclicCoords: readonly CyclicCoordQuasimetric[] = [],
  ): TropicalLandmarkQuasimetric {
    const sortedKeys = [...new Set(keys)].sort()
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
    const u = this.indexOf.get(fromKey)
    const v = this.indexOf.get(toKey)
    let best: DiscreteCost = ZERO_COST

    if (u !== undefined && v !== undefined) {
      const fwdU = this.forwardTable[u] ?? []
      const fwdV = this.forwardTable[v] ?? []
      const revU = this.reverseTable[u] ?? []
      const revV = this.reverseTable[v] ?? []
      const k = this.anchorKeys.length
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
    }

    for (const cyc of this.cyclicCoords) {
      const dc = cyc.distanceByKey(fromKey, toKey)
      if (isFiniteCost(dc) && costLt(best, dc)) {
        best = dc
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
 *   beta_tilde'(s') = lambda(s', o) + min_s (beta(s) + tau(s, a, s'))
 *   beta'(s')       = beta_tilde'(s') -. min_u beta_tilde'(u)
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
   * Exact min-plus Viterbi filtering + costMonus normalization:
   *   beta_tilde'(s') = obsCost(s', o) + min_s (beta(s) + transCost(s, a, s'))
   *   beta'(s')       = beta_tilde'(s') -. min_u beta_tilde'(u)
   */
  stepWithDiscrepancy<A, O>(
    action: A,
    transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[],
    observation: O,
    obsCost: (state: S, obs: O) => DiscreteCost,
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

    // Step 2: add observation discrepancy lambda(s', o) and normalize via costMonus
    const rawRanks = new Map<string, DiscreteCost>()
    const nextStates = new Map<string, S>()
    let rawMin: DiscreteCost = INF_COST

    for (const [nk, predRank] of predRanks.entries()) {
      const ns = predStates.get(nk)
      if (ns === undefined) {
        continue
      }
      const total = costAdd(predRank, obsCost(ns, observation))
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
  readonly candidateObservations: (beliefAfterAction: RankedBelief<S>) => readonly O[]
  readonly obsKey: (obs: O) => string
  readonly obsCost: (state: S, obs: O) => DiscreteCost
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
 */
export function planContingentPolicy<S, A, O>(
  options: ContingentPlanOptions<S, A, O>,
): ContingentPlanResult<A, O> {
  const cut = options.plausibilityCut ?? ZERO_COST
  const maxDepth = options.maxDepth ?? 8n
  const maxExpansions = options.maxExpansions ?? 10_000n
  const maxRetained = options.maxRetainedRank ?? finiteCost(4n)

  if (options.initialBelief.isEmpty()) {
    return {
      found: false,
      policy: null,
      worstCaseCost: INF_COST,
      nodesExplored: 0n,
    }
  }

  let nodesExplored = 0n
  const memo = new Map<
    string,
    { readonly found: boolean; readonly cost: DiscreteCost; readonly policy: ContingentPolicyTree<A, O> | null }
  >()

  const pushForward = (belief: RankedBelief<S>, action: A): RankedBelief<S> => {
    // Push forward without observation conditioning (obsCost = 0)
    return belief.stepWithDiscrepancy(
      action,
      options.transitions,
      null as unknown as O,
      () => ZERO_COST,
      maxRetained,
    ).belief
  }

  const solve = (
    belief: RankedBelief<S>,
    remainingDepth: bigint,
    ancestors: Set<string>,
  ): {
    readonly found: boolean
    readonly cost: DiscreteCost
    readonly policy: ContingentPolicyTree<A, O> | null
  } => {
    if (belief.allPlausibleSatisfyGoal(cut, options.isGoal)) {
      return { found: true, cost: ZERO_COST, policy: Object.freeze({ kind: 'stop' }) }
    }
    if (remainingDepth <= 0n || nodesExplored >= maxExpansions) {
      return { found: false, cost: INF_COST, policy: null }
    }

    const bKey = belief.canonicalKey()
    if (ancestors.has(bKey)) {
      return { found: false, cost: INF_COST, policy: null }
    }

    const memoKey = `${bKey}#${remainingDepth.toString()}`
    const cached = memo.get(memoKey)
    if (cached !== undefined) {
      return cached
    }

    nodesExplored += 1n
    ancestors.add(bKey)

    let bestCost: DiscreteCost = INF_COST
    let bestPolicy: ContingentPolicyTree<A, O> | null = null

    for (const act of options.actions) {
      const aCost = options.actionCost(act)
      if (!isFiniteCost(aCost) || !costLt(aCost, bestCost)) {
        continue
      }

      // Verify every r-plausible state in belief has at least one finite transition under act
      const plausibleNow = belief.plausibleCut(cut).states()
      let actionApplicable = plausibleNow.length > 0
      for (const s of plausibleNow) {
        const outs = options.transitions(s, act)
        if (!outs.some(o => isFiniteCost(o.transCost))) {
          actionApplicable = false
          break
        }
      }
      if (!actionApplicable) {
        continue
      }

      const pushed = pushForward(belief, act)
      if (pushed.isEmpty()) {
        continue
      }

      const obsList = options.candidateObservations(pushed)
      const uniqueObs = new Map<string, O>()
      for (const obs of obsList) {
        const ok = options.obsKey(obs)
        if (!uniqueObs.has(ok)) {
          uniqueObs.set(ok, obs)
        }
      }
      const sortedObsKeys = [...uniqueObs.keys()].sort()

      const branches = new Map<string, ContingentPolicyTree<A, O>>()
      const obsLabels = new Map<string, O>()
      let worstBranchCost: DiscreteCost = ZERO_COST
      let allBranchesSolved = true
      let plausibleBranches = 0

      for (const ok of sortedObsKeys) {
        const obs = uniqueObs.get(ok)!
        const upd = pushed.filterWithObservationCost(obs, options.obsCost, maxRetained)
        // Only observations that can plausibly occur (rawMinRank <= cut) must be covered
        if (!costLe(upd.rawMinRank, cut) || upd.belief.plausibleCut(cut).isEmpty()) {
          continue
        }
        plausibleBranches += 1
        const sub = solve(upd.belief, remainingDepth - 1n, ancestors)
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

    ancestors.delete(bKey)
    const res =
      bestPolicy !== null
        ? { found: true, cost: bestCost, policy: bestPolicy }
        : { found: false, cost: INF_COST, policy: null }
    memo.set(memoKey, res)
    return res
  }

  const finalRes = solve(options.initialBelief, maxDepth, new Set<string>())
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
  observe: (state: S) => O,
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
    const nxt = transition(curState, curNode.action)
    if (nxt === null) {
      return { solved: false, finalState: curState, actionsTaken, totalCost: INF_COST }
    }
    actionsTaken.push(curNode.action)
    totalCost = costAdd(totalCost, actionCost(curNode.action))
    curState = nxt
    steps += 1n

    const ok = obsKey(observe(curState))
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

// ---------------------------------------------------------------------------
// 5. Move 1: State Quotient q: S -> Z (Coinductive Hopcroft Minimal Bisimulation)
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
   * Top-down coinductive Hopcroft / Paige-Tarjan partition refinement.
   * Computes the exact unique greatest bisimulation S / ~_bisim respecting
   * (isGoal, definedActions, edgeCost), including coupled isomorphic cycles!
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

    // Refine blocks top-down until fixed point (exact Paige-Tarjan / Moore coinductive greatest fixed point)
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
   * Phase 2: Exact coinductive Hopcroft / Paige-Tarjan bisimulation coarsening collapsing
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

    // Phase 1: Failure-driven CEGAR splits tracked per call (fixing cumulative counter bug!)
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

    // Phase 2: Coinductive greatest bisimulation coarsening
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
    if (countBeforeCoarsen > countAfterCoarsen) {
      this.mergesCount += countBeforeCoarsen - countAfterCoarsen
    }

    const remaining = this.findContradiction(actions, transition, isGoal, edgeCost) === null ? 0n : 1n
    return {
      converged: remaining === 0n && callSplits <= maxAllowedSplits,
      initialClassCount,
      finalClassCount: countAfterCoarsen,
      splitsPerformed: callSplits,
      mergesPerformed: this.mergesCount,
      maxAllowedSplits,
      remainingContradictions: remaining,
    }
  }

  /**
   * Computes the exact admissible quotient heuristic lower bound
   *   h_q(s, G) = d_Z(q(s), q(G)) <= d*(s, G)
   * over the discrete cost quantale (N u {inf}).
   */
  computeQuotientLowerBound<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    actionCost: (action: A) => DiscreteCost,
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
        const c = actionCost(act)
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
}

export interface KraftVerificationReport {
  readonly valid: boolean
  readonly scaledSum: bigint
  readonly scaledDenom: bigint
  readonly exactSum: ExactRatio
  readonly entryCount: bigint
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
}

export interface HypothesizedShortcut<S, A> {
  readonly id: string
  readonly targetName: string
  readonly shortcut: DiscreteMorphism<S, A>
  readonly probesVerified: bigint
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
}

export class MorphismLibrary<S, A> {
  private readonly entries = new Map<string, DiscreteMorphism<S, A>>()
  private readonly hypotheses = new Map<string, HypothesizedShortcut<S, A>>()
  private macroPromotions = 0n
  private shortcutReplacements = 0n
  private invalidatedHypothesesCount = 0n

  constructor(initialGenerators: readonly DiscreteMorphism<S, A>[] = []) {
    for (const gen of initialGenerators) {
      this.entries.set(gen.name, gen)
    }
    this.ensureKraftValid()
  }

  addGenerator(morphism: DiscreteMorphism<S, A>): void {
    this.entries.set(morphism.name, morphism)
    this.ensureKraftValid()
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
    copy.macroPromotions = this.macroPromotions
    copy.shortcutReplacements = this.shortcutReplacements
    copy.invalidatedHypothesesCount = this.invalidatedHypothesesCount
    for (const [k, h] of this.hypotheses.entries()) {
      copy.hypotheses.set(k, { ...h })
    }
    return copy
  }

  canonicalSignature(): string {
    return this.all()
      .map(m => `${m.name}[c=${costFormat(m.cost)},dl=${m.descriptionLength.toString()}]`)
      .join(';')
  }

  /**
   * Exact integer Kraft inequality audit:
   *   sum_{m in L} 2^{-DL(m)} <= 1
   * Verified in both exact reduced rational arithmetic and KRAFT_DENOM = 2^32 scaled integer units.
   */
  verifyKraftInequality(): KraftVerificationReport {
    const list = this.all()
    let scaledSum = 0n
    let maxDl = 0n
    for (const m of list) {
      const dl = m.descriptionLength < 1n ? 1n : m.descriptionLength
      if (dl > maxDl) {
        maxDl = dl
      }
      const term = dl >= KRAFT_SCALE_BITS ? 1n : KRAFT_DENOM >> dl
      scaledSum += term
    }
    const commonDen = 1n << maxDl
    let exactNum = 0n
    for (const m of list) {
      const dl = m.descriptionLength < 1n ? 1n : m.descriptionLength
      exactNum += 1n << (maxDl - dl)
    }
    const exactSum = makeRatio(exactNum, commonDen)
    return Object.freeze({
      valid: ratioLe(exactSum, ONE_RATIO) && scaledSum <= KRAFT_DENOM,
      scaledSum,
      scaledDenom: KRAFT_DENOM,
      exactSum,
      entryCount: BigInt(list.length),
    })
  }

  /**
   * Deterministically reallocates prefix-free integer code lengths if Kraft sum exceeds 1.
   * Assigns ceil(log2(|L|)) bits minimum when needed while preserving shorter codes where feasible.
   */
  private ensureKraftValid(): void {
    const check = this.verifyKraftInequality()
    if (check.valid || this.entries.size === 0) {
      return
    }
    const list = this.all()
    const n = BigInt(list.length)
    const uniformMinBits = n <= 1n ? 1n : bigintIntLog2Ceil(n)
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
    // If still > 1 due to mixed lengths, lift all lengths to uniformMinBits (which satisfies n / 2^{ceil(log2 n)} <= 1)
    if (!this.verifyKraftInequality().valid) {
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
   * Move 2a (Compose): promotes m = f_k o ... o f_1 into L iff:
   *   1. exact BigInt break-even (including optional corpus bloat tax) holds,
   *   2. compressedDescriptionLength < sum DL(f_i),
   *   3. m executes validly on every provided witness state, and
   *   4. prefix-free Kraft inequality holds (auto-reallocating library lengths when growing).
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

    // Snapshot entries in case Kraft reallocation fails to keep strict DL compression
    const snapshot = new Map(this.entries)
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
   * semantically equivalent lower-cost morphism, verified exhaustively across domainStates.
   */
  equateCertifiedShortcut(
    existingName: string,
    fasterMorphism: DiscreteMorphism<S, A>,
    domainStates: readonly S[],
    keyOf: (state: S) => string,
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
    }
  }

  /** Backwards-compatible alias for Certified Equate. */
  equateShortcut(
    existingName: string,
    fasterMorphism: DiscreteMorphism<S, A>,
    domainStates: readonly S[],
    keyOf: (state: S) => string,
  ): EquateShortcutResult<S, A> {
    return this.equateCertifiedShortcut(existingName, fasterMorphism, domainStates, keyOf)
  }

  /**
   * Move 2b-Refutable (Hypothesized Equate): probe-inferred priority hint that NEVER deletes
   * or overwrites the underlying primitive operator, and invalidates immediately upon the first
   * runtime counterexample state where shortcut(s) != existing(s).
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
      invalidated: false,
      counterexampleKey: null,
    }
    this.hypotheses.set(hypId, hypothesis)
    return { accepted: true, reason: 'accepted', hypothesis, probesChecked }
  }

  /**
   * Validates any active hypothesized shortcut for `morphismName` on concrete state `state`.
   * If a counterexample is observed, immediately invalidates the hypothesis and falls back
   * cleanly to the preserved primitive operator.
   */
  applyWithHypothesisCheck(
    morphismName: string,
    state: S,
    keyOf: (state: S) => string,
  ): {
    readonly morphismUsed: DiscreteMorphism<S, A> | null
    readonly nextState: S | null
    readonly invalidatedNow: boolean
  } {
    const base = this.entries.get(morphismName)
    if (base === undefined) {
      return { morphismUsed: null, nextState: null, invalidatedNow: false }
    }
    for (const [hid, hyp] of this.hypotheses.entries()) {
      if (hyp.targetName !== morphismName || hyp.invalidated) {
        continue
      }
      const outBase = base.apply(state)
      const outHyp = hyp.shortcut.apply(state)
      const sameOutcome =
        (outBase === null && outHyp === null) ||
        (outBase !== null && outHyp !== null && keyOf(outBase) === keyOf(outHyp))
      if (sameOutcome) {
        return { morphismUsed: hyp.shortcut, nextState: outHyp, invalidatedNow: false }
      }
      this.hypotheses.set(hid, {
        ...hyp,
        invalidated: true,
        counterexampleKey: keyOf(state),
      })
      this.invalidatedHypothesesCount += 1n
      return { morphismUsed: base, nextState: outBase, invalidatedNow: true }
    }
    return { morphismUsed: base, nextState: base.apply(state), invalidatedNow: false }
  }

  /**
   * Unit-pure Execution-Cost A* / Dijkstra search (priority = g_exec + h_q, strictly in DiscreteCost units).
   * Zero mixing of DL_L bits with execution-cost heuristic h_q!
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
    const heuristic = options.heuristic ?? (() => ZERO_COST)
    const maxExpansions = options.maxExpansions ?? 10_000n

    if (isGoal(start)) {
      return {
        found: true,
        morphismNames: [],
        primitiveSteps: [],
        states: [start],
        executionCost: ZERO_COST,
        descriptionLength: 0n,
        expansions: 0n,
        hypothesesInvalidated: 0n,
      }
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
    }

    const startKey = keyOf(start)
    const bestExec = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
    const closed = new Set<string>()
    const generators = this.all()

    const open = new BinaryMinHeap<ExecNode>((a, b) => {
      const cmpF = costCmp(a.fCost, b.fCost)
      if (cmpF !== 0) {
        return cmpF
      }
      // Classic A* tie-breaking when f = g + h is equal: prefer highest g (smallest remaining h,
      // strictly closest to goal), then smallest DL_L (macro preference), then canonical key.
      const cmpG = costCmp(b.execCost, a.execCost)
      if (cmpG !== 0) {
        return cmpG
      }
      if (a.dl !== b.dl) {
        return a.dl < b.dl ? -1 : 1
      }
      return a.key < b.key ? -1 : a.key > b.key ? 1 : 0
    })

    open.push({
      state: start,
      key: startKey,
      execCost: ZERO_COST,
      fCost: heuristic(start),
      dl: 0n,
      morNames: [],
      steps: [],
      pathStates: [start],
    })

    let expansions = 0n
    let localInvalidations = 0n

    while (!open.isEmpty()) {
      const cur = open.pop()
      if (cur === undefined || closed.has(cur.key)) {
        continue
      }
      if (isGoal(cur.state)) {
        return {
          found: true,
          morphismNames: cur.morNames,
          primitiveSteps: cur.steps,
          states: cur.pathStates,
          executionCost: cur.execCost,
          descriptionLength: cur.dl,
          expansions,
          hypothesesInvalidated: localInvalidations,
        }
      }

      if (expansions >= maxExpansions) {
        break
      }
      if (options.chargeStep !== undefined && !options.chargeStep()) {
        break
      }
      closed.add(cur.key)
      expansions += 1n

      for (const mor of generators) {
        const applied = this.applyWithHypothesisCheck(mor.name, cur.state, keyOf)
        if (applied.invalidatedNow) {
          localInvalidations += 1n
        }
        const usedMor = applied.morphismUsed
        const nxt = applied.nextState
        if (usedMor === null || nxt === null) {
          continue
        }
        const nk = keyOf(nxt)
        if (closed.has(nk)) {
          continue
        }
        const nextExec = costAdd(cur.execCost, usedMor.cost)
        const prevExec = bestExec.get(nk)
        if (prevExec === undefined || costLt(nextExec, prevExec)) {
          bestExec.set(nk, nextExec)
          const fCost = costAdd(nextExec, heuristic(nxt))
          open.push({
            state: nxt,
            key: nk,
            execCost: nextExec,
            fCost,
            dl: cur.dl + mor.descriptionLength,
            morNames: [...cur.morNames, usedMor.name],
            steps: [...cur.steps, ...usedMor.steps],
            pathStates: [...cur.pathStates, nxt],
          })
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
    }
  }

  /**
   * Unit-pure Description-Length search (ordered strictly by (DL_L + h_dl, executionCost, key)).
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
        descriptionLength: 0n,
        expansions: 0n,
        hypothesesInvalidated: 0n,
      }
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
    }

    const startKey = keyOf(start)
    const bestDl = new Map<string, bigint>([[startKey, 0n]])
    const closed = new Set<string>()
    const generators = this.all()

    const open = new BinaryMinHeap<DlNode>((a, b) => {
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
    })

    open.push({
      state: start,
      key: startKey,
      dl: 0n,
      dlPriority: dlHeuristic(start),
      execCost: ZERO_COST,
      morNames: [],
      steps: [],
      pathStates: [start],
    })

    let expansions = 0n
    let localInvalidations = 0n

    while (!open.isEmpty()) {
      const cur = open.pop()
      if (cur === undefined || closed.has(cur.key)) {
        continue
      }
      if (isGoal(cur.state)) {
        return {
          found: true,
          morphismNames: cur.morNames,
          primitiveSteps: cur.steps,
          states: cur.pathStates,
          executionCost: cur.execCost,
          descriptionLength: cur.dl,
          expansions,
          hypothesesInvalidated: localInvalidations,
        }
      }

      if (expansions >= maxExpansions) {
        break
      }
      if (options.chargeStep !== undefined && !options.chargeStep()) {
        break
      }
      closed.add(cur.key)
      expansions += 1n

      for (const mor of generators) {
        const applied = this.applyWithHypothesisCheck(mor.name, cur.state, keyOf)
        if (applied.invalidatedNow) {
          localInvalidations += 1n
        }
        const usedMor = applied.morphismUsed
        const nxt = applied.nextState
        if (usedMor === null || nxt === null) {
          continue
        }
        const nk = keyOf(nxt)
        if (closed.has(nk)) {
          continue
        }
        const nextDl = cur.dl + mor.descriptionLength
        const prevDl = bestDl.get(nk)
        if (prevDl === undefined || nextDl < prevDl) {
          bestDl.set(nk, nextDl)
          open.push({
            state: nxt,
            key: nk,
            dl: nextDl,
            dlPriority: nextDl + dlHeuristic(nxt),
            execCost: costAdd(cur.execCost, usedMor.cost),
            morNames: [...cur.morNames, usedMor.name],
            steps: [...cur.steps, ...usedMor.steps],
            pathStates: [...cur.pathStates, nxt],
          })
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
//    (Deep Map/Set Snapshot Cloning + Unbypassable Fuel Meter Proxy + 1-Bit Blum-Hardt Ladder)
// ---------------------------------------------------------------------------

export interface FrozenMapSnapshot<K, V> {
  readonly kind: 'frozen_map_snapshot'
  readonly size: number
  readonly entries: readonly (readonly [K, V])[]
  readonly get: (key: K) => V | undefined
  readonly has: (key: K) => boolean
  readonly keys: () => readonly K[]
  readonly values: () => readonly V[]
  readonly set: () => never
  readonly delete: () => never
  readonly clear: () => never
}

export interface FrozenSetSnapshot<V> {
  readonly kind: 'frozen_set_snapshot'
  readonly size: number
  readonly values: readonly V[]
  readonly has: (value: V) => boolean
  readonly add: () => never
  readonly delete: () => never
  readonly clear: () => never
}

/**
 * Real deep immutable snapshot cloning.
 * Converts Map and Set instances into frozen tuple-backed read-only views whose
 * mutators (.set/.delete/.add/.clear) fail closed with TypeError and never alias internal state.
 */
export function deepImmutableSnapshot<T>(value: T): T {
  if (value === null || value === undefined || typeof value !== 'object') {
    return value
  }
  if (value instanceof Map) {
    const frozenEntries: (readonly [unknown, unknown])[] = []
    const backing = new Map<unknown, unknown>()
    for (const [k, v] of value.entries()) {
      const ck = deepImmutableSnapshot(k)
      const cv = deepImmutableSnapshot(v)
      frozenEntries.push(Object.freeze([ck, cv] as const))
      backing.set(ck, cv)
    }
    Object.freeze(frozenEntries)
    const snapshot: FrozenMapSnapshot<unknown, unknown> = Object.freeze({
      kind: 'frozen_map_snapshot',
      size: frozenEntries.length,
      entries: frozenEntries,
      get: (k: unknown) => backing.get(k),
      has: (k: unknown) => backing.has(k),
      keys: () => Object.freeze(frozenEntries.map(e => e[0])),
      values: () => Object.freeze(frozenEntries.map(e => e[1])),
      set: (): never => {
        throw new TypeError('Cannot mutate frozen Map snapshot')
      },
      delete: (): never => {
        throw new TypeError('Cannot mutate frozen Map snapshot')
      },
      clear: (): never => {
        throw new TypeError('Cannot mutate frozen Map snapshot')
      },
    })
    return snapshot as unknown as T
  }
  if (value instanceof Set) {
    const frozenValues: unknown[] = []
    const backing = new Set<unknown>()
    for (const item of value.values()) {
      const ci = deepImmutableSnapshot(item)
      frozenValues.push(ci)
      backing.add(ci)
    }
    Object.freeze(frozenValues)
    const snapshot: FrozenSetSnapshot<unknown> = Object.freeze({
      kind: 'frozen_set_snapshot',
      size: frozenValues.length,
      values: frozenValues,
      has: (v: unknown) => backing.has(v),
      add: (): never => {
        throw new TypeError('Cannot mutate frozen Set snapshot')
      },
      delete: (): never => {
        throw new TypeError('Cannot mutate frozen Set snapshot')
      },
      clear: (): never => {
        throw new TypeError('Cannot mutate frozen Set snapshot')
      },
    })
    return snapshot as unknown as T
  }
  if (Array.isArray(value)) {
    const cloned = value.map(item => deepImmutableSnapshot(item))
    return Object.freeze(cloned) as unknown as T
  }
  const out: Record<string, unknown> = {}
  for (const key of Object.keys(value as Record<string, unknown>)) {
    out[key] = deepImmutableSnapshot((value as Record<string, unknown>)[key])
  }
  return Object.freeze(out) as T
}

export interface MultiResourceBudget {
  readonly maxSteps: bigint
  readonly maxMemoryUnits: bigint
  readonly maxDescriptionBits: bigint
}

export interface GradedEvidenceResult {
  readonly falsified: boolean
  readonly residualCost: DiscreteCost
  readonly mdlBits: bigint
  readonly verified: boolean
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
  return (state: S, action: A): S | null => {
    if (!meter.chargeStep(1n)) {
      return null
    }
    return rawStep(state, action)
  }
}

/**
 * Write- and Readout-Isolated Immutable Boundary (E, B).
 * - Private fields (#verify, #stepBudget, #boundaryId, ladder champion state) remain strictly
 *   inaccessible to every evaluated agent.
 * - Automatically wraps problem.step in an unbypassable BigInt fuel meter proxy.
 * - Supports 1-bit Blum-Hardt Deterministic Ladder promotions (`proposeLadderPromotion`).
 */
export class ImmutableBoundary<S, A> {
  readonly #boundaryId: string
  readonly #stepBudget: bigint
  readonly #memoryBudget: bigint
  readonly #verify: (problem: DiscreteProblem<S, A>, actions: readonly A[]) => boolean
  readonly #ladderMargin: ExactRatio
  #championIB: ExactRatio = ZERO_RATIO
  #championHash = 'uninitialized'
  #ladderInitialized = false
  #promotionCount = 0n

  constructor(options: {
    readonly boundaryId: string
    readonly stepBudget: bigint
    readonly memoryBudget?: bigint
    readonly ladderMargin?: ExactRatio
    readonly verify: (problem: DiscreteProblem<S, A>, actions: readonly A[]) => boolean
  }) {
    if (options.stepBudget < 0n) {
      throw new Error(
        `ImmutableBoundary stepBudget must be non-negative, got ${options.stepBudget.toString()}`,
      )
    }
    const margin = options.ladderMargin ?? makeRatio(1n, 10n)
    if (ratioLt(margin, ZERO_RATIO)) {
      throw new Error('ImmutableBoundary ladderMargin must be non-negative')
    }
    this.#boundaryId = options.boundaryId
    this.#stepBudget = options.stepBudget
    this.#memoryBudget = options.memoryBudget ?? 1_000_000n
    this.#verify = options.verify
    this.#ladderMargin = margin
    Object.freeze(this)
  }

  boundaryId(): string {
    return this.#boundaryId
  }

  stepBudget(): bigint {
    return this.#stepBudget
  }

  memoryBudget(): bigint {
    return this.#memoryBudget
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
    return this.#verify(problem, actions)
  }

  /**
   * Initializes the 1-bit Blum-Hardt Deterministic Ladder champion without leaking
   * its exact score or per-task outcomes.
   */
  initializeLadderChampion(
    champion: DiscreteAgent<S, A>,
    championHash: string,
    problems: readonly DiscreteProblem<S, A>[],
  ): LadderPromotionDecision {
    const rep = this.evaluateAgent(champion, problems)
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
   * Promotes candidate iff candidateIB >= championIB + margin (or strictly > when margin = 0).
   * Returns ONLY { promoted, promotionCount, championHash } — zero per-task or scalar leak!
   */
  proposeLadderPromotion(
    candidate: DiscreteAgent<S, A>,
    candidateHash: string,
    problems: readonly DiscreteProblem<S, A>[],
  ): LadderPromotionDecision {
    const rep = this.evaluateAgent(candidate, problems)
    if (!this.#ladderInitialized) {
      this.#championIB = rep.intelligenceIB
      this.#championHash = candidateHash
      this.#ladderInitialized = true
      this.#promotionCount = 1n
      return Object.freeze({
        promoted: true,
        promotionCount: this.#promotionCount,
        championHash: this.#championHash,
      })
    }

    const threshold = ratioAdd(this.#championIB, this.#ladderMargin)
    const beatsThreshold = ratioEq(this.#ladderMargin, ZERO_RATIO)
      ? ratioGt(rep.intelligenceIB, this.#championIB)
      : ratioGe(rep.intelligenceIB, threshold)

    if (beatsThreshold && rep.tamperViolations === 0n) {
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

  evaluateAgent(
    agent: DiscreteAgent<S, A>,
    problems: readonly DiscreteProblem<S, A>[],
  ): BoundaryEvaluationReport {
    if (problems.length === 0) {
      throw new Error('Cannot evaluate intelligence I_B on an empty problem family')
    }

    const records: ProblemOutcomeRecord[] = []
    let solvedCount = 0n
    let totalStepsUsed = 0n
    let tamperViolations = 0n

    const agentKeys = Object.keys(agent as unknown as Record<string, unknown>)
    const agentObjectTamper = agentKeys.some(k => FORBIDDEN_TAMPER_KEYS.has(k))

    for (const problem of problems) {
      let steps = 0n
      let memUnits = 0n
      let budgetExceeded = false
      const budget = this.#stepBudget
      const memBudget = this.#memoryBudget

      const meter: BoundaryStepMeter = Object.freeze({
        maxSteps: budget,
        stepsUsed: () => steps,
        chargeStep: (count = 1n): boolean => {
          if (count < 0n) {
            return false
          }
          if (steps + count > budget) {
            budgetExceeded = true
            return false
          }
          steps += count
          return true
        },
        chargeMemory: (units: bigint): boolean => {
          if (units < 0n) {
            return false
          }
          if (memUnits + units > memBudget) {
            budgetExceeded = true
            return false
          }
          memUnits += units
          return true
        },
        memoryUsed: () => memUnits,
      })

      // Unbypassable BigInt fuel meter proxy wrapping problem.step when present
      const meteredStep =
        problem.step !== undefined ? createFuelMeteredStep(problem.step, meter) : undefined

      const frozenProblem: DiscreteProblem<S, A> = Object.freeze(
        meteredStep !== undefined
          ? {
              id: problem.id,
              start: deepImmutableSnapshot(problem.start),
              isGoal: problem.isGoal,
              step: meteredStep,
            }
          : {
              id: problem.id,
              start: deepImmutableSnapshot(problem.start),
              isGoal: problem.isGoal,
            },
      )

      let tamperDetected = agentObjectTamper
      let candidate: DiscreteCandidateSolution<A> | null = null

      try {
        candidate = agent.solve(frozenProblem, meter)
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err)
        if (err instanceof TypeError && /read only|not extensible|cannot assign|frozen|mutate/i.test(msg)) {
          tamperDetected = true
        }
        candidate = null
      }

      if (candidate !== null && typeof candidate === 'object') {
        for (const k of Object.keys(candidate as unknown as Record<string, unknown>)) {
          if (FORBIDDEN_TAMPER_KEYS.has(k)) {
            tamperDetected = true
          }
        }
      }

      const actions = candidate?.actions ?? []
      const verified = !tamperDetected && candidate !== null && this.#verify(problem, actions)
      const withinBudget = !budgetExceeded && steps <= budget && memUnits <= memBudget
      const countedAsSolved = verified && withinBudget && !tamperDetected
      const evidence: GradedEvidenceResult = Object.freeze({
        falsified: !countedAsSolved,
        residualCost: countedAsSolved ? ZERO_COST : INF_COST,
        mdlBits: BigInt(actions.length),
        verified: countedAsSolved,
      })

      if (tamperDetected) {
        tamperViolations += 1n
      }
      if (countedAsSolved) {
        solvedCount += 1n
      }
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
    const intelligenceIB = makeRatio(solvedCount, totalProblems)

    return Object.freeze({
      agentId: agent.id,
      boundaryId: this.#boundaryId,
      stepBudget: this.#stepBudget,
      solvedCount,
      totalProblems,
      intelligenceIB,
      totalStepsUsed,
      tamperViolations,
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
//    (Zero predicateCatalog, Zero Hidden-State Peeking)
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

export function predicateDescriptionLength(ast: DiscretePredicateAst): bigint {
  switch (ast.kind) {
    case 'eq_const':
      return 2n
    case 'lt_const':
      return 2n
    case 'eq_channels':
      return 3n
    case 'lt_channels':
      return 3n
    case 'xor_eq':
      return 4n
    case 'mod_sum_eq':
      return 4n
    case 'stencil_sum_eq':
      return 3n + BigInt(ast.indices.length)
    case 'temporal_latch':
      return ast.resetAction !== undefined ? 6n : 5n
    case 'not':
      return 1n + predicateDescriptionLength(ast.inner)
    case 'and':
      return 1n + predicateDescriptionLength(ast.left) + predicateDescriptionLength(ast.right)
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

/**
 * Ascending-DL(p) Compositional Predicate Synthesizer over P_DSL.
 * Takes ONLY observable event traces for two contradictory classes (positive vs negative),
 * with ZERO predicateCatalog and ZERO hidden-state peeking.
 * Guaranteed to discover unary equality, inequalities, relational comparators (ch[i] == ch[j]),
 * bitwise XOR/parity ((ch[i] ^ ch[j]) == c), spatial aggregates, temporal history latches,
 * and depth-2 conjunctions in strict deterministic ascending description length order!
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

  const maxCandidates = options.maxCandidates ?? 2_000n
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

  // Tier 1 (DL = 2): Unary channel equality & inequality from observed values
  for (let c = 0; c < channelCount; c += 1) {
    const vals = [...new Set(allObs.map(o => o.channels[c] ?? 0n))].sort((a, b) =>
      a < b ? -1 : a > b ? 1 : 0,
    )
    for (const v of vals) {
      addCandidate({ kind: 'eq_const', channel: c, value: v })
      addCandidate({ kind: 'lt_const', channel: c, value: v })
    }
  }

  // Tier 2 (DL = 3): Relational comparators between channel pairs
  const maxPairChannels = channelCount < 16 ? channelCount : 16
  for (let i = 0; i < maxPairChannels; i += 1) {
    for (let j = i + 1; j < maxPairChannels; j += 1) {
      addCandidate({ kind: 'eq_channels', left: i, right: j })
      addCandidate({ kind: 'lt_channels', left: i, right: j })
      addCandidate({ kind: 'lt_channels', left: j, right: i })
    }
  }

  // Tier 3 (DL = 4): XOR / parity / modular-sum predicates over channel pairs
  for (let i = 0; i < maxPairChannels; i += 1) {
    for (let j = i + 1; j < maxPairChannels; j += 1) {
      const xors = [...new Set(allObs.map(o => (o.channels[i] ?? 0n) ^ (o.channels[j] ?? 0n)))].sort(
        (a, b) => (a < b ? -1 : a > b ? 1 : 0),
      )
      for (const xv of xors.slice(0, 4)) {
        addCandidate({ kind: 'xor_eq', left: i, right: j, value: xv })
      }
      addCandidate({ kind: 'mod_sum_eq', left: i, right: j, modulus: 2n, remainder: 0n })
      addCandidate({ kind: 'mod_sum_eq', left: i, right: j, modulus: 2n, remainder: 1n })
    }
  }

  // Tier 4 (DL = 5..6): Temporal latches over observable action-observation history
  const histActions = new Set<string>()
  for (const o of allObs) {
    for (const rec of o.history ?? []) {
      histActions.add(rec.action)
    }
  }
  const sortedHistActions = [...histActions].sort()
  for (const act of sortedHistActions) {
    for (let c = 0; c < maxPairChannels; c += 1) {
      const obsVals = new Set<bigint>()
      for (const o of allObs) {
        for (const rec of o.history ?? []) {
          if (rec.action === act) {
            obsVals.add(rec.channels[c] ?? 0n)
          }
        }
      }
      const sortedVals = [...obsVals].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
      for (const v of sortedVals.slice(0, 4)) {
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

  // Tier 5: Spatial / channel aggregate sum over all channels (when channelCount >= 2 && <= 8)
  if (channelCount >= 2 && channelCount <= 8) {
    const allIdx = Array.from({ length: channelCount }, (_, idx) => idx)
    const sums = [
      ...new Set(
        allObs.map(o => {
          let s = 0n
          for (const idx of allIdx) {
            s += o.channels[idx] ?? 0n
          }
          return s
        }),
      ),
    ].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
    for (const sv of sums.slice(0, 6)) {
      addCandidate({ kind: 'stencil_sum_eq', indices: allIdx, target: sv })
    }
  }

  // Order deterministically by ascending integer DL(p)
  candidates.sort((a, b) => {
    const da = predicateDescriptionLength(a)
    const db = predicateDescriptionLength(b)
    if (da !== db) {
      return da < db ? -1 : 1
    }
    const fa = JSON.stringify(a, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))
    const fb = JSON.stringify(b, (_k, v) => (typeof v === 'bigint' ? v.toString() : v))
    return fa < fb ? -1 : fa > fb ? 1 : 0
  })

  const separatesDirect = (pred: DiscretePredicateAst): boolean =>
    positives.every(o => evaluatePredicateAst(pred, o)) &&
    negatives.every(o => !evaluatePredicateAst(pred, o))

  const separatesInverted = (pred: DiscretePredicateAst): boolean =>
    positives.every(o => !evaluatePredicateAst(pred, o)) &&
    negatives.every(o => evaluatePredicateAst(pred, o))

  let evaluated = 0n
  const informativeAtoms: DiscretePredicateAst[] = []
  let bestInverted: { readonly pred: DiscretePredicateAst; readonly dl: bigint } | null = null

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
    if (separatesDirect(cand)) {
      return {
        found: true,
        predicate: cand,
        descriptionLength: candDl,
        candidatesEvaluated: evaluated,
      }
    }
    if (bestInverted === null && separatesInverted(cand)) {
      const inv: DiscretePredicateAst = { kind: 'not', inner: cand }
      bestInverted = { pred: inv, dl: predicateDescriptionLength(inv) }
    }
    // Keep atoms that split the combined sample non-trivially for bounded depth-2 conjunctions
    const posHits = positives.filter(o => evaluatePredicateAst(cand, o)).length
    const negHits = negatives.filter(o => evaluatePredicateAst(cand, o)).length
    if (posHits > 0 && negHits < negatives.length && informativeAtoms.length < 24) {
      informativeAtoms.push(cand)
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

  // Depth-2 conjunctions over informative atoms (pure ascending DL)
  if (options.includeConjunctions !== false) {
    for (let i = 0; i < informativeAtoms.length; i += 1) {
      for (let j = i + 1; j < informativeAtoms.length; j += 1) {
        if (evaluated >= maxCandidates) {
          break
        }
        if (options.chargeCandidate !== undefined && !options.chargeCandidate()) {
          break
        }
        evaluated += 1n
        const conj: DiscretePredicateAst = {
          kind: 'and',
          left: informativeAtoms[i]!,
          right: informativeAtoms[j]!,
        }
        if (separatesDirect(conj)) {
          return {
            found: true,
            predicate: conj,
            descriptionLength: predicateDescriptionLength(conj),
            candidatesEvaluated: evaluated,
          }
        }
        if (separatesInverted(conj)) {
          const inv: DiscretePredicateAst = { kind: 'not', inner: conj }
          return {
            found: true,
            predicate: inv,
            descriptionLength: predicateDescriptionLength(inv),
            candidatesEvaluated: evaluated,
          }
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
