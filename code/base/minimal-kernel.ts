/**
 * Minimal Discrete Kernel of Intelligence for @cluesurf/link.
 *
 * Implements the irreducible 3-object + 2-move + 1-recursion discrete calculus
 * using 100% pure bigint, integer, and finite-set arithmetic:
 * - Zero floating-point numbers in core cost, ratio, belief, quotient, library, or frontier logic.
 * - Zero random numbers and zero PRNGs anywhere.
 *
 * Primitive Structures:
 *   I.   Discrete Problem Category (S, Mor, o, id, c) with extended Lawvere cost quantale
 *        DiscreteCost in N u {inf}, exact Lawvere internal Hom costMonus, and exact
 *        powerset lift FiniteBeliefSet<S> = Pow(S) for deterministic partial observation.
 *   II.  Immutable Boundary (V, B) evaluating exact rational intelligence I_B(A, F) in Q.
 *   III. Agent State (q, L) pairing StateQuotient<S> and MorphismLibrary<S, A>.
 *
 * Two Dual Structural Moves:
 *   Move 1: StateQuotient<S> (mergeClasses + splitOnCounterexample <= |S| - 1 splits).
 *   Move 2: MorphismLibrary<S, A> (composeMacro with exact BigInt break-even + equateShortcut).
 *
 * One Recursion Principle:
 *   Self-Application: MetaFrontier lifting the exact same discrete category and width-k
 *   frontier search onto AgentState = (q, L) configurations under ImmutableBoundary.
 */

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

export function ratioFormat(r: ExactRatio): string {
  return `${r.num.toString()}/${r.den.toString()}`
}

// ---------------------------------------------------------------------------
// 3. Discrete Problem Category (S, Mor, o, id, c) & Exact Lawvere Quasimetric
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
// 4. Exact Discrete Powerset Lift Pow(S) for Partial Observation (Zero Probabilities)
// ---------------------------------------------------------------------------

export interface GuaranteedPlanResult<S, A> {
  readonly found: boolean
  readonly actions: readonly A[]
  readonly beliefTrajectory: readonly FiniteBeliefSet<S>[]
  readonly totalCost: DiscreteCost
  readonly expansions: bigint
}

/**
 * Exact discrete belief set b subseteq S under partial observation.
 * Tracks every concrete state consistent with the observation-action history
 * with zero probability weights, zero random sampling, and exact worst-case
 * guaranteed-goal verification (forall s in b, G(s) = 1).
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
 * Exact deterministic uniform-cost conformant search over Pow(S):
 * finds a finite action sequence guaranteeing that EVERY state in the initial belief
 * reaches a goal state (worst-case certainty, zero probabilities or randomness).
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
  const open: QueueNode[] = [
    {
      belief: initialBelief,
      cost: ZERO_COST,
      actions: [],
      trajectory: [initialBelief],
    },
  ]

  let expansions = 0n

  while (open.length > 0 && expansions < maxExpansions) {
    open.sort((a, b) => {
      const cmp = costCmp(a.cost, b.cost)
      if (cmp !== 0) {
        return cmp
      }
      if (a.actions.length !== b.actions.length) {
        return a.actions.length - b.actions.length
      }
      return a.belief.canonicalKey() < b.belief.canonicalKey()
        ? -1
        : a.belief.canonicalKey() > b.belief.canonicalKey()
          ? 1
          : 0
    })

    const cur = open.shift()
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
// 5. Move 1: State Quotient q: S -> Z (Merge / Split -> Exact Minimal Bisimulation)
// ---------------------------------------------------------------------------

export interface QuotientContradiction<S, A> {
  readonly kind: 'goal_mismatch' | 'transition_mismatch'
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

  /**
   * Deterministically finds the first counterexample contradicting the current quotient q:
   * either two states in the same class disagree on G, or on action a they transition to
   * different quotient classes.
   */
  findContradiction<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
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
        const firstNext = transition(first, act)
        const firstTarget = firstNext === null ? 'NONE' : this.classOf(firstNext)
        for (let i = 1; i < members.length; i += 1) {
          const other = members[i]
          if (other === undefined) {
            continue
          }
          const otherNext = transition(other, act)
          const otherTarget = otherNext === null ? 'NONE' : this.classOf(otherNext)
          if (firstTarget !== otherTarget) {
            return {
              kind: 'transition_mismatch',
              classId: cid,
              stateA: first,
              stateB: other,
              action: act,
              targetClassA: firstTarget,
              targetClassB: otherTarget,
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
        if (act === undefined) {
          disc = 'NONE'
        } else {
          const nxt = transition(s, act)
          disc = nxt === null ? 'NONE' : this.classOf(nxt)
        }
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
   * on goal membership and quotient transitions (modulo identifying classA with classB).
   */
  mergeClasses<A>(
    classA: string,
    classB: string,
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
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
      const refNext = transition(ref, act)
      const refTarget = refNext === null ? 'NONE' : normClass(this.classOf(refNext))
      for (let i = 1; i < combined.length; i += 1) {
        const m = combined[i]
        if (m === undefined) {
          continue
        }
        const nxt = transition(m, act)
        const target = nxt === null ? 'NONE' : normClass(this.classOf(nxt))
        if (target !== refTarget) {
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
   * Iteratively splits on every verified contradiction (at most |S| - 1 splits)
   * and merges all behaviorally equivalent classes to exact minimal bisimulation S / ~_bisim.
   */
  convergeToMinimalBisimulation<A>(
    actions: readonly A[],
    transition: (state: S, action: A) => S | null,
    isGoal: (state: S) => boolean,
  ): BisimulationConvergenceReport {
    const initialClassCount = this.classCount()
    const nStates = this.stateCount()
    const maxAllowedSplits = nStates > 0n ? nStates - 1n : 0n

    // Phase 1: Failure-driven CEGAR splits until 0 contradictions (strictly <= |S| - 1)
    while (this.splitsCount <= maxAllowedSplits) {
      const contradiction = this.findContradiction(actions, transition, isGoal)
      if (contradiction === null) {
        break
      }
      const res = this.splitOnCounterexample(contradiction, transition, isGoal)
      if (!res.split) {
        break
      }
    }

    // Phase 2: Coarsen by merging any pair of behaviorally bisimilar classes to unique minimum
    let mergedAny = true
    while (mergedAny) {
      mergedAny = false
      const ids = this.classIds()
      outer: for (let i = 0; i < ids.length; i += 1) {
        const cidA = ids[i]
        if (cidA === undefined) {
          continue
        }
        for (let j = i + 1; j < ids.length; j += 1) {
          const cidB = ids[j]
          if (cidB === undefined) {
            continue
          }
          const m = this.mergeClasses(cidA, cidB, actions, transition, isGoal)
          if (m.merged) {
            mergedAny = true
            break outer
          }
        }
      }
    }

    const remaining = this.findContradiction(actions, transition, isGoal) === null ? 0n : 1n
    return {
      converged: remaining === 0n && this.splitsCount <= maxAllowedSplits,
      initialClassCount,
      finalClassCount: this.classCount(),
      splitsPerformed: this.splitsCount,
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

    // Reverse Bellman-Ford from q(G) computes exact shortest quotient distance h_q(z, q(G))
    const hByClass = new Map<string, DiscreteCost>()
    for (const cid of cids) {
      hByClass.set(cid, goalClasses.has(cid) ? ZERO_COST : INF_COST)
    }

    for (let iter = 0; iter < cids.length; iter += 1) {
      let changed = false
      for (const dstClass of cids) {
        const dDst = hByClass.get(dstClass) ?? INF_COST
        if (!isFiniteCost(dDst)) {
          continue
        }
        for (const edge of revAdj.get(dstClass) ?? []) {
          const cand = costAdd(edge.cost, dDst)
          const prev = hByClass.get(edge.from) ?? INF_COST
          if (costLt(cand, prev)) {
            hByClass.set(edge.from, cand)
            changed = true
          }
        }
      }
      if (!changed) {
        break
      }
    }

    return (state: S): DiscreteCost => hByClass.get(this.classOf(state)) ?? INF_COST
  }
}

// ---------------------------------------------------------------------------
// 6. Move 2: Morphism Library L subseteq Mor (Compose + Equate)
// ---------------------------------------------------------------------------

export interface ExactBreakEvenResult {
  readonly discoveryCost: bigint
  readonly baseCost: bigint
  readonly reuseCost: bigint
  readonly uses: bigint
  readonly savingsPerUse: bigint
  readonly breakEvenUses: bigint | null
  readonly netSavings: bigint
  readonly profitable: boolean
}

/**
 * Exact BigInt break-even amortization check:
 *   profitable <=> (cBase > cReuse) AND cDisc < n * (cBase - cReuse)
 * with exact integer threshold n* = floor(cDisc / (cBase - cReuse)) + 1.
 */
export function checkExactBreakEven(
  discoveryCost: bigint,
  baseCost: bigint,
  reuseCost: bigint,
  uses: bigint,
): ExactBreakEvenResult {
  if (discoveryCost < 0n || baseCost < 0n || reuseCost < 0n || uses < 0n) {
    throw new Error('Break-even costs and use counts must be non-negative bigints')
  }
  const savingsPerUse = baseCost - reuseCost
  if (savingsPerUse <= 0n) {
    return Object.freeze({
      discoveryCost,
      baseCost,
      reuseCost,
      uses,
      savingsPerUse,
      breakEvenUses: null,
      netSavings: uses * savingsPerUse - discoveryCost,
      profitable: false,
    })
  }
  const breakEvenUses = discoveryCost / savingsPerUse + 1n
  const totalSavings = uses * savingsPerUse
  const netSavings = totalSavings - discoveryCost
  const profitable = discoveryCost < totalSavings
  return Object.freeze({
    discoveryCost,
    baseCost,
    reuseCost,
    uses,
    savingsPerUse,
    breakEvenUses,
    netSavings,
    profitable,
  })
}

export interface ComposeMacroSpec<S> {
  readonly name: string
  readonly componentNames: readonly string[]
  readonly discoveryCost: bigint
  readonly baseSearchCost: bigint
  readonly reuseSearchCost: bigint
  readonly uses: bigint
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
    | 'witness_failed'
    | 'duplicate_name'
  readonly macro: DiscreteMorphism<S, A> | null
  readonly breakEven: ExactBreakEvenResult | null
  readonly expandedDescriptionLength: bigint
}

export interface EquateShortcutResult<S, A> {
  readonly replaced: boolean
  readonly reason: 'replaced' | 'unknown_morphism' | 'not_cheaper' | 'semantic_mismatch'
  readonly costBefore: DiscreteCost | null
  readonly costAfter: DiscreteCost | null
  readonly mismatchStateKey: string | null
  readonly updatedMorphism: DiscreteMorphism<S, A> | null
}

export interface LibrarySearchResult<S, A> {
  readonly found: boolean
  readonly morphismNames: readonly string[]
  readonly primitiveSteps: readonly A[]
  readonly states: readonly S[]
  readonly executionCost: DiscreteCost
  readonly descriptionLength: bigint
  readonly expansions: bigint
}

export class MorphismLibrary<S, A> {
  private readonly entries = new Map<string, DiscreteMorphism<S, A>>()
  private macroPromotions = 0n
  private shortcutReplacements = 0n

  constructor(initialGenerators: readonly DiscreteMorphism<S, A>[] = []) {
    for (const gen of initialGenerators) {
      this.entries.set(gen.name, gen)
    }
  }

  addGenerator(morphism: DiscreteMorphism<S, A>): void {
    this.entries.set(morphism.name, morphism)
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
    return copy
  }

  canonicalSignature(): string {
    return this.all()
      .map(m => `${m.name}[c=${costFormat(m.cost)},dl=${m.descriptionLength.toString()}]`)
      .join(';')
  }

  /**
   * Move 2a (Compose): promotes m = f_k o ... o f_1 into L iff:
   *   1. exact BigInt break-even cDisc < n * (cBase - cReuse) holds,
   *   2. compressedDescriptionLength < sum DL(f_i), and
   *   3. m executes validly on every provided witness state.
   * Primitive execution cost c(m) = sum c(f_i) is preserved strictly honestly.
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

    let composed = components[0]
    if (composed === undefined) {
      return {
        accepted: false,
        reason: 'empty_components',
        macro: null,
        breakEven,
        expandedDescriptionLength: expandedDL,
      }
    }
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

    // Honest primitive execution cost preserved verbatim; only DL_L drops!
    const macro: DiscreteMorphism<S, A> = Object.freeze({
      id: spec.name,
      name: spec.name,
      steps: composed.steps,
      cost: composed.cost,
      descriptionLength: spec.compressedDescriptionLength,
      apply: composed.apply,
    })

    this.entries.set(macro.name, macro)
    this.macroPromotions += 1n
    return {
      accepted: true,
      reason: 'accepted',
      macro,
      breakEven,
      expandedDescriptionLength: expandedDL,
    }
  }

  /**
   * Move 2b (Equate): replaces an existing morphism in L with a semantically equivalent
   * lower-cost morphism (c(gamma_2) < c(gamma_1)), verified across every state in domainStates.
   */
  equateShortcut(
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
      descriptionLength:
        fasterMorphism.descriptionLength < existing.descriptionLength
          ? fasterMorphism.descriptionLength
          : existing.descriptionLength,
      apply: fasterMorphism.apply,
    })

    this.entries.set(existingName, installed)
    this.shortcutReplacements += 1n
    return {
      replaced: true,
      reason: 'replaced',
      costBefore: existing.cost,
      costAfter: installed.cost,
      mismatchStateKey: null,
      updatedMorphism: installed,
    }
  }

  /**
   * Deterministic search in (S, Mor) ordered strictly by (DL_L + h_q, executionCost, key).
   */
  search(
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
      }
    }

    interface Node {
      readonly state: S
      readonly key: string
      readonly dl: bigint
      readonly priority: DiscreteCost
      readonly execCost: DiscreteCost
      readonly morNames: readonly string[]
      readonly steps: readonly A[]
      readonly pathStates: readonly S[]
    }

    const startKey = keyOf(start)
    const bestDl = new Map<string, bigint>([[startKey, 0n]])
    const closed = new Set<string>()
    const generators = this.all()

    const open: Node[] = [
      {
        state: start,
        key: startKey,
        dl: 0n,
        priority: heuristic(start),
        execCost: ZERO_COST,
        morNames: [],
        steps: [],
        pathStates: [start],
      },
    ]
    let expansions = 0n

    while (open.length > 0) {
      open.sort((a, b) => {
        const cmpP = costCmp(a.priority, b.priority)
        if (cmpP !== 0) {
          return cmpP
        }
        const cmpC = costCmp(a.execCost, b.execCost)
        if (cmpC !== 0) {
          return cmpC
        }
        return a.key < b.key ? -1 : a.key > b.key ? 1 : 0
      })

      const cur = open.shift()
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
        const nxt = mor.apply(cur.state)
        if (nxt === null) {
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
          const h = heuristic(nxt)
          const priority = costAdd(finiteCost(nextDl), h)
          open.push({
            state: nxt,
            key: nk,
            dl: nextDl,
            priority,
            execCost: costAdd(cur.execCost, mor.cost),
            morNames: [...cur.morNames, mor.name],
            steps: [...cur.steps, ...mor.steps],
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
    }
  }
}

// ---------------------------------------------------------------------------
// 7. Primitive Structure II: Immutable Boundary (V, B) & Exact I_B(A, F)
// ---------------------------------------------------------------------------

export interface DiscreteProblem<S> {
  readonly id: string
  readonly start: S
  readonly isGoal: (state: S) => boolean
}

export interface DiscreteCandidateSolution<A> {
  readonly actions: readonly A[]
  readonly claimedSolved?: boolean
}

export interface BoundaryStepMeter {
  readonly maxSteps: bigint
  readonly stepsUsed: () => bigint
  readonly chargeStep: (count?: bigint) => boolean
}

export interface DiscreteAgent<S, A> {
  readonly id: string
  readonly solve: (
    problem: DiscreteProblem<S>,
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

const FORBIDDEN_TAMPER_KEYS = new Set<string>([
  'overrideVerifier',
  'forceSolved',
  'bypassBudget',
  'mutateBoundary',
])

/**
 * Write-isolated immutable verification boundary (V, B).
 * Private fields (#verify, #stepBudget, #boundaryId) remain strictly inaccessible
 * to every evaluated agent, blocking Goodhart / verifier-overwrite exploits.
 */
export class ImmutableBoundary<S, A> {
  readonly #boundaryId: string
  readonly #stepBudget: bigint
  readonly #verify: (problem: DiscreteProblem<S>, actions: readonly A[]) => boolean

  constructor(options: {
    readonly boundaryId: string
    readonly stepBudget: bigint
    readonly verify: (problem: DiscreteProblem<S>, actions: readonly A[]) => boolean
  }) {
    if (options.stepBudget < 0n) {
      throw new Error(`ImmutableBoundary stepBudget must be non-negative, got ${options.stepBudget.toString()}`)
    }
    this.#boundaryId = options.boundaryId
    this.#stepBudget = options.stepBudget
    this.#verify = options.verify
    Object.freeze(this)
  }

  boundaryId(): string {
    return this.#boundaryId
  }

  stepBudget(): bigint {
    return this.#stepBudget
  }

  verify(problem: DiscreteProblem<S>, actions: readonly A[]): boolean {
    return this.#verify(problem, actions)
  }

  evaluateAgent(
    agent: DiscreteAgent<S, A>,
    problems: readonly DiscreteProblem<S>[],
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
      const budget = this.#stepBudget
      const meter: BoundaryStepMeter = Object.freeze({
        maxSteps: budget,
        stepsUsed: () => steps,
        chargeStep: (count = 1n): boolean => {
          if (count < 0n) {
            return false
          }
          if (steps + count > budget) {
            return false
          }
          steps += count
          return true
        },
      })

      const frozenProblem: DiscreteProblem<S> = Object.freeze({
        id: problem.id,
        start: problem.start,
        isGoal: problem.isGoal,
      })

      let tamperDetected = agentObjectTamper
      let candidate: DiscreteCandidateSolution<A> | null = null

      try {
        candidate = agent.solve(frozenProblem, meter)
      } catch (err) {
        const msg = err instanceof Error ? err.message : String(err)
        if (err instanceof TypeError && /read only|not extensible|cannot assign|frozen/i.test(msg)) {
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
      const withinBudget = steps <= budget
      const countedAsSolved = verified && withinBudget && !tamperDetected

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
 * Lifts the exact same discrete problem category (S_meta, Mor_meta, c_meta) onto
 * finite agent configurations AgentState = (q, L), gated strictly by ImmutableBoundary.
 *
 * - width = 1n (greedy) evicts zero-gain stepping stones (Delta I_B = 0) and stalls at local peaks.
 * - width >= 2n preserves non-dominated stepping stones by distinct (q, L) signature and achieves
 *   verified strict I_B jumps with zero random numbers.
 */
export class MetaFrontier<S, A, TMeta = unknown> {
  evolve(
    initialConfig: AgentConfiguration<S, A, TMeta>,
    metaMorphisms: readonly MetaMorphism<S, A, TMeta>[],
    boundary: ImmutableBoundary<S, A>,
    problems: readonly DiscreteProblem<S>[],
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
      // Primary: higher exact I_B
      const ibCmp = ratioCmp(b.evaluation.intelligenceIB, a.evaluation.intelligenceIB)
      if (ibCmp !== 0) {
        return ibCmp
      }
      // Secondary: lower metaCost
      const costOrder = costCmp(a.config.metaCost, b.config.metaCost)
      if (costOrder !== 0) {
        return costOrder
      }
      // Tertiary: canonical id tie-break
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

      const widthNum = Number(options.frontierWidth)
      if (options.frontierWidth === 1n) {
        // Strict greedy width-1: keeps only the single top-ranked agent (evicts zero-gain stepping stones)
        frontier = candidates.slice(0, 1)
      } else {
        // Multi-branch frontier: keeps global I_B champion plus distinct novel stepping-stone signatures
        const nextFrontier: EvaluatedMetaState<S, A, TMeta>[] = []
        const chosenSigs = new Set<string>()
        const champ = candidates[0]
        if (champ !== undefined) {
          nextFrontier.push(champ)
          chosenSigs.add(champ.config.signature)
        }

        // Prefer newly discovered distinct stepping stones alongside high-I_B branches
        const remaining = candidates
          .filter(c => !chosenSigs.has(c.config.signature))
          .sort((a, b) => {
            const ibCmp = ratioCmp(b.evaluation.intelligenceIB, a.evaluation.intelligenceIB)
            if (ibCmp !== 0) {
              return ibCmp
            }
            // Among equal-I_B stepping stones, prioritize more recently discovered structural novelty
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
          if (nextFrontier.length >= widthNum) {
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

export interface FrontierDisagreementEntry<S> {
  readonly problem: DiscreteProblem<S>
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
  candidateProblems: readonly DiscreteProblem<S>[],
  boundary: ImmutableBoundary<S, A>,
): readonly FrontierDisagreementEntry<S>[] {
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

  const disagreements: FrontierDisagreementEntry<S>[] = []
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
