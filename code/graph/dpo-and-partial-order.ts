/**
 * Link Base v3 Engine 1:
 *   1. Unified Discrete Quantale / Semiring Typeclass (`DiscreteQuantale<Q>`)
 *      with 5 exact verified instances (Boolean, Tropical Cost, Lex-Pareto,
 *      Pareto Antichains, and PosBool Why-Provenance) plus generic Bellman-Ford
 *      shortest paths over any discrete quantale.
 *   2. Adhesive Typed Attributed Directed Multigraphs (`TypedGraph`, `TypeSchema`),
 *      pure-integer 1-WL Weisfeiler-Leman color refinement, exact multigraph
 *      isomorphism, canonical serialization, and exact flat-tuple embedding.
 *   3. Double-Pushout (DPO) Typed Graph Rewriting (`DpoRule`, `DpoMatch`,
 *      strict gluing condition checker for dangling edges & identification,
 *      pushout complement D and pushout H construction, adhesive parallel
 *      independence, and Local Church-Rosser commutation verification).
 *   4. Partial-Order `(W, D)` Execution Plans (`PartialOrderPlan`, minimal
 *      Hasse causal DAG derivation from traces, exact total work W and
 *      critical-path depth D, ASAP parallel waves, multi-order topological
 *      executors, and sleep-set symmetry-reduced partial-order DPO planner).
 *   5. Structured Cospans & Hierarchical Composition (`GraphCospan`, exact
 *      pushout gluing `composeCospans`, commuting cospan isomorphism, and
 *      cospan-lifted DPO problem decomposition with D = max(D_1, D_2)).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point numbers, zero `Math.*`, zero `Float*Array`.
 * - Zero random numbers and zero PRNGs.
 * - Zero wall-clock queries and zero locale-dependent sorting.
 */

import {
  BinaryMinHeap,
  INF_COST,
  ZERO_COST,
  costAdd,
  costCmp,
  costEq,
  costLe,
  costMax,
  costMin,
  costMonus,
  finiteCost,
  isFiniteCost,
  lexParetoAdd,
  lexParetoCmp,
  lexParetoEq,
  lexParetoInf,
  lexParetoWeaklyDominates,
  lexParetoZero,
  makeLexParetoCost,
  paretoAntichainMin,
  paretoAntichainMinkowskiAdd,
  paretoAntichainUnion,
  type DiscreteCost,
  type LexParetoCost,
} from '../base/minimal-kernel'

// ---------------------------------------------------------------------------
// 0. Canonical Deterministic Comparison & Length-Prefixed Encoding Primitives
// ---------------------------------------------------------------------------

export type GraphAttrValue = bigint | string
export type GraphAttrMap = Readonly<Record<string, GraphAttrValue>>

export const ATTR_WILDCARD = '*' as const

export function compareStrings(a: string, b: string): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

export function compareBigInts(a: bigint, b: bigint): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

export function compareAttrValues(a: GraphAttrValue, b: GraphAttrValue): -1 | 0 | 1 {
  const aIsBig = typeof a === 'bigint'
  const bIsBig = typeof b === 'bigint'
  if (aIsBig && !bIsBig) {
    return -1
  }
  if (!aIsBig && bIsBig) {
    return 1
  }
  if (aIsBig && bIsBig) {
    return compareBigInts(a, b)
  }
  return compareStrings(a as string, b as string)
}

function encodeString(value: string): string {
  return `${value.length}:${value}`
}

function encodeAttrValue(value: GraphAttrValue): string {
  if (typeof value === 'bigint') {
    return `i:${value.toString()}`
  }
  return `s:${value.length}:${value}`
}

function canonicalAttrsSignature(attrs: GraphAttrMap): string {
  const keys = Object.keys(attrs).sort(compareStrings)
  const parts: string[] = []
  for (const key of keys) {
    const val = attrs[key]
    if (val !== undefined) {
      parts.push(`${encodeString(key)}=${encodeAttrValue(val)}`)
    }
  }
  return `{${parts.join(',')}}`
}

function freezeAttrs(attrs: GraphAttrMap): GraphAttrMap {
  const keys = Object.keys(attrs).sort(compareStrings)
  const out: Record<string, GraphAttrValue> = {}
  for (const key of keys) {
    const val = attrs[key]
    if (val !== undefined) {
      out[key] = val
    }
  }
  return Object.freeze(out)
}

function attrMapsEqual(a: GraphAttrMap, b: GraphAttrMap): boolean {
  const keysA = Object.keys(a)
  const keysB = Object.keys(b)
  if (keysA.length !== keysB.length) {
    return false
  }
  for (const key of keysA) {
    if (!Object.prototype.hasOwnProperty.call(b, key)) {
      return false
    }
    if (a[key] !== b[key]) {
      return false
    }
  }
  return true
}

function sortedUniqueStrings(items: readonly string[]): readonly string[] {
  if (items.length <= 1) {
    return Object.freeze([...items])
  }
  const copy = [...items].sort(compareStrings)
  const out: string[] = []
  for (const item of copy) {
    if (out.length === 0 || out[out.length - 1] !== item) {
      out.push(item)
    }
  }
  return Object.freeze(out)
}

// ---------------------------------------------------------------------------
// 1. Unified Discrete Quantale / Semiring Typeclass & 5 Verified Instances
// ---------------------------------------------------------------------------

/**
 * Unital Discrete Quantale / Idempotent Semiring `(Q, join, zero, tensor, one)`.
 *
 * Conventions (unified across Boolean, Tropical Cost, Lex-Pareto, Pareto Antichains,
 * and PosBool Why-Provenance):
 * - `zero`: absorbing bottom (impossible / no derivation), identity for `join`.
 * - `one`: sequential / monoidal identity for `tensor`.
 * - `join(a, b)`: choice / combination of alternative derivations (meet-infimum in cost order).
 * - `tensor(a, b)`: sequential composition of derivations.
 * - `le(a, b)`: quantale order `a ⊑ b` induced by `join`: `le(a, b) <=> eq(join(a, b), b)`.
 *   In cost quantales, `a ⊑ b` corresponds to `b <=_cost a` (lower cost = stronger/better).
 * - `residuatedLeft(target, step)`: exact Lawvere left residuation satisfying:
 *     `le(tensor(step, x), target)  <=>  le(x, residuatedLeft(target, step))`
 *   for all `x` in `Q`.
 */
export interface DiscreteQuantale<Q> {
  readonly name: string
  readonly zero: Q
  readonly one: Q
  readonly join: (a: Q, b: Q) => Q
  readonly tensor: (a: Q, b: Q) => Q
  readonly le: (a: Q, b: Q) => boolean
  readonly eq: (a: Q, b: Q) => boolean
  readonly residuatedLeft?: (target: Q, step: Q) => Q
}

/**
 * Instance 1: Boolean Reachability Quantale `({false, true}, ||, false, &&, true)`.
 * Residuation is exact Heyting implication: `step -> target` (`!step || target`).
 */
export const BOOLEAN_QUANTALE: DiscreteQuantale<boolean> = Object.freeze({
  name: 'boolean_reachability',
  zero: false,
  one: true,
  join: (a: boolean, b: boolean): boolean => a || b,
  tensor: (a: boolean, b: boolean): boolean => a && b,
  le: (a: boolean, b: boolean): boolean => !a || b,
  eq: (a: boolean, b: boolean): boolean => a === b,
  residuatedLeft: (target: boolean, step: boolean): boolean => !step || target,
})

/**
 * Instance 2: Lawvere Tropical Cost Quantale `(N u {inf}, min, inf, +, 0)`.
 * Quantale order `a ⊑ b` is `costLe(b, a)` (`inf ⊑ ... ⊑ 1 ⊑ 0`).
 * Residuation is exact truncated subtraction `costMonus(target, step)`:
 *   `costLe(target, costAdd(step, x))  <=>  costLe(costMonus(target, step), x)`.
 */
export const TROPICAL_COST_QUANTALE: DiscreteQuantale<DiscreteCost> = Object.freeze({
  name: 'tropical_cost',
  zero: INF_COST,
  one: ZERO_COST,
  join: (a: DiscreteCost, b: DiscreteCost): DiscreteCost => costMin(a, b),
  tensor: (a: DiscreteCost, b: DiscreteCost): DiscreteCost => costAdd(a, b),
  le: (a: DiscreteCost, b: DiscreteCost): boolean => costLe(b, a),
  eq: (a: DiscreteCost, b: DiscreteCost): boolean => costEq(a, b),
  residuatedLeft: (target: DiscreteCost, step: DiscreteCost): DiscreteCost =>
    costMonus(target, step),
})

/**
 * Exact cost-order infimum (quantale join) on `Q_viable = (N x_lex N_inf^m) u {T}`.
 */
export function lexParetoJoin(a: LexParetoCost, b: LexParetoCost): LexParetoCost {
  if (a.objectives.length !== b.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${a.objectives.length} vs ${b.objectives.length}`,
    )
  }
  const aViable = isFiniteCost(a.viability)
  const bViable = isFiniteCost(b.viability)
  if (!aViable) {
    return makeLexParetoCost(b.viability, b.objectives)
  }
  if (!bViable) {
    return makeLexParetoCost(a.viability, a.objectives)
  }
  const vCmp = costCmp(a.viability, b.viability)
  if (vCmp < 0) {
    return makeLexParetoCost(a.viability, a.objectives)
  }
  if (vCmp > 0) {
    return makeLexParetoCost(b.viability, b.objectives)
  }
  const objs: DiscreteCost[] = []
  for (let i = 0; i < a.objectives.length; i += 1) {
    objs.push(costMin(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST))
  }
  return makeLexParetoCost(a.viability, objs)
}

/**
 * Exact cost-order supremum (quantale meet) on `Q_viable = (N x_lex N_inf^m) u {T}`.
 */
export function lexParetoCostSup(a: LexParetoCost, b: LexParetoCost): LexParetoCost {
  if (a.objectives.length !== b.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${a.objectives.length} vs ${b.objectives.length}`,
    )
  }
  if (!isFiniteCost(a.viability) || !isFiniteCost(b.viability)) {
    return lexParetoInf(a.objectives.length)
  }
  const vCmp = costCmp(a.viability, b.viability)
  if (vCmp > 0) {
    return makeLexParetoCost(a.viability, a.objectives)
  }
  if (vCmp < 0) {
    return makeLexParetoCost(b.viability, b.objectives)
  }
  const objs: DiscreteCost[] = []
  for (let i = 0; i < a.objectives.length; i += 1) {
    objs.push(costMax(a.objectives[i] ?? INF_COST, b.objectives[i] ?? INF_COST))
  }
  return makeLexParetoCost(a.viability, objs)
}

/**
 * Exact Lawvere left residuation on `Q_viable = (N x_lex N_inf^m) u {T}`:
 *   `lexParetoWeaklyDominates(target, lexParetoAdd(step, x))`
 *     `<=>  lexParetoWeaklyDominates(lexParetoResiduatedLeft(target, step), x)`.
 */
export function lexParetoResiduatedLeft(
  target: LexParetoCost,
  step: LexParetoCost,
): LexParetoCost {
  if (target.objectives.length !== step.objectives.length) {
    throw new Error(
      `LexParetoCost dimension mismatch: ${target.objectives.length} vs ${step.objectives.length}`,
    )
  }
  const dim = target.objectives.length
  if (!isFiniteCost(step.viability)) {
    return lexParetoZero(dim)
  }
  if (!isFiniteCost(target.viability)) {
    return lexParetoInf(dim)
  }
  const vCmp = costCmp(target.viability, step.viability)
  if (vCmp < 0) {
    return lexParetoZero(dim)
  }
  const diffViability = costMonus(target.viability, step.viability)
  const diffObjs: DiscreteCost[] = []
  for (let i = 0; i < dim; i += 1) {
    diffObjs.push(costMonus(target.objectives[i] ?? INF_COST, step.objectives[i] ?? INF_COST))
  }
  return makeLexParetoCost(diffViability, diffObjs)
}

/**
 * Instance 3 factory: Lexicographic-Pareto Quantale over `Q_viable = (N x_lex N_inf^m) u {T}`.
 */
export function makeLexParetoQuantale(objectiveCount: number): DiscreteQuantale<LexParetoCost> {
  if (!Number.isInteger(objectiveCount) || objectiveCount < 0) {
    throw new Error(`objectiveCount must be a non-negative integer, received ${objectiveCount}`)
  }
  const zero = lexParetoInf(objectiveCount)
  const one = lexParetoZero(objectiveCount)
  return Object.freeze({
    name: `lex_pareto_${objectiveCount}`,
    zero,
    one,
    join: lexParetoJoin,
    tensor: lexParetoAdd,
    le: (a: LexParetoCost, b: LexParetoCost): boolean => lexParetoWeaklyDominates(b, a),
    eq: lexParetoEq,
    residuatedLeft: lexParetoResiduatedLeft,
  })
}

/** Default 2-objective Lexicographic-Pareto Quantale instance (`m = 2`). */
export const LEX_PARETO_QUANTALE: DiscreteQuantale<LexParetoCost> = makeLexParetoQuantale(2)

export function paretoAntichainEq(
  a: readonly LexParetoCost[],
  b: readonly LexParetoCost[],
): boolean {
  const ca = paretoAntichainMin(a)
  const cb = paretoAntichainMin(b)
  if (ca.length !== cb.length) {
    return false
  }
  for (let i = 0; i < ca.length; i += 1) {
    const xa = ca[i]
    const xb = cb[i]
    if (xa === undefined || xb === undefined || !lexParetoEq(xa, xb)) {
      return false
    }
  }
  return true
}

/**
 * Quantale order on `P_↑(Q_viable)`: `A ⊑ B` iff `↑A ⊆ ↑B` iff every `a in A` is
 * weakly dominated by some `b in B` (equivalently `paretoAntichainUnion(A, B) == B`).
 */
export function paretoAntichainLe(
  a: readonly LexParetoCost[],
  b: readonly LexParetoCost[],
): boolean {
  for (const xa of a) {
    let covered = false
    for (const xb of b) {
      if (lexParetoWeaklyDominates(xb, xa)) {
        covered = true
        break
      }
    }
    if (!covered) {
      return false
    }
  }
  return true
}

/** Exact upper-set intersection (quantale meet) on `P_↑(Q_viable)`. */
export function paretoAntichainMeet(
  a: readonly LexParetoCost[],
  b: readonly LexParetoCost[],
): readonly LexParetoCost[] {
  if (a.length === 0 || b.length === 0) {
    return Object.freeze([])
  }
  const combined: LexParetoCost[] = []
  for (const xa of a) {
    for (const xb of b) {
      combined.push(lexParetoCostSup(xa, xb))
    }
  }
  return paretoAntichainMin(combined)
}

/**
 * Exact Lawvere left residuation on `P_↑(Q_viable)`:
 *   `paretoAntichainLe(paretoAntichainMinkowskiAdd(step, x), target)`
 *     `<=>  paretoAntichainLe(x, paretoAntichainResiduatedLeft(target, step, objectiveCount))`.
 */
export function paretoAntichainResiduatedLeft(
  target: readonly LexParetoCost[],
  step: readonly LexParetoCost[],
  objectiveCount: number,
): readonly LexParetoCost[] {
  const top: readonly LexParetoCost[] = Object.freeze([lexParetoZero(objectiveCount)])
  if (step.length === 0) {
    return top
  }
  if (target.length === 0) {
    return Object.freeze([])
  }
  let acc: readonly LexParetoCost[] = top
  for (const s of step) {
    const residualsForStep: LexParetoCost[] = []
    for (const t of target) {
      residualsForStep.push(lexParetoResiduatedLeft(t, s))
    }
    const uStep = paretoAntichainMin(residualsForStep)
    acc = paretoAntichainMeet(acc, uStep)
    if (acc.length === 0) {
      return acc
    }
  }
  return acc
}

/**
 * Instance 4 factory: Upward-Closed Pareto Antichain Quantale `P_↑(Q_viable)`.
 */
export function makeParetoAntichainQuantale(
  objectiveCount: number,
): DiscreteQuantale<readonly LexParetoCost[]> {
  if (!Number.isInteger(objectiveCount) || objectiveCount < 0) {
    throw new Error(`objectiveCount must be a non-negative integer, received ${objectiveCount}`)
  }
  const zero: readonly LexParetoCost[] = Object.freeze([])
  const one: readonly LexParetoCost[] = Object.freeze([lexParetoZero(objectiveCount)])
  return Object.freeze({
    name: `pareto_antichain_${objectiveCount}`,
    zero,
    one,
    join: paretoAntichainUnion,
    tensor: paretoAntichainMinkowskiAdd,
    le: paretoAntichainLe,
    eq: paretoAntichainEq,
    residuatedLeft: (
      target: readonly LexParetoCost[],
      step: readonly LexParetoCost[],
    ): readonly LexParetoCost[] => paretoAntichainResiduatedLeft(target, step, objectiveCount),
  })
}

/** Default 2-objective Pareto Antichain Quantale instance (`m = 2`). */
export const PARETO_ANTICHAIN_QUANTALE: DiscreteQuantale<readonly LexParetoCost[]> =
  makeParetoAntichainQuantale(2)

/**
 * Instance 5: Exact PosBool Why-Provenance Quantale over finite sorted unique witness-tag sets.
 *
 * Each element is a canonical minimal antichain of sorted unique witness-tag sets:
 * - `zero = []` (no derivation).
 * - `one = [[]]` (trivial derivation requiring zero witnesses).
 * - `join(A, B)`: union of alternative derivations, absorbing strictly weaker supersets.
 * - `tensor(A, B)`: pairwise union of witness sets `{ W_a u W_b | W_a in A, W_b in B }`.
 * - `le(A, B)`: every witness set in `A` is subsumed by some witness set in `B`.
 * - `residuatedLeft(T, S)`: exact greatest provenance `R` with `tensor(S, C) ⊑ T <=> C ⊑ R`.
 */
export type ProvenanceWitnessSet = readonly string[]
export type ProvenanceValue = readonly ProvenanceWitnessSet[]

function compareWitnessSets(a: ProvenanceWitnessSet, b: ProvenanceWitnessSet): -1 | 0 | 1 {
  if (a.length !== b.length) {
    return a.length < b.length ? -1 : 1
  }
  for (let i = 0; i < a.length; i += 1) {
    const cmp = compareStrings(a[i] ?? '', b[i] ?? '')
    if (cmp !== 0) {
      return cmp
    }
  }
  return 0
}

function isSubsetWitnessSet(sub: ProvenanceWitnessSet, sup: ProvenanceWitnessSet): boolean {
  if (sub.length > sup.length) {
    return false
  }
  let j = 0
  for (let i = 0; i < sub.length; i += 1) {
    const target = sub[i]!
    while (j < sup.length && sup[j]! < target) {
      j += 1
    }
    if (j >= sup.length || sup[j] !== target) {
      return false
    }
    j += 1
  }
  return true
}

function unionWitnessSets(
  a: ProvenanceWitnessSet,
  b: ProvenanceWitnessSet,
): ProvenanceWitnessSet {
  const out: string[] = []
  let i = 0
  let j = 0
  while (i < a.length && j < b.length) {
    const va = a[i]!
    const vb = b[j]!
    if (va < vb) {
      out.push(va)
      i += 1
    } else if (vb < va) {
      out.push(vb)
      j += 1
    } else {
      out.push(va)
      i += 1
      j += 1
    }
  }
  while (i < a.length) {
    out.push(a[i]!)
    i += 1
  }
  while (j < b.length) {
    out.push(b[j]!)
    j += 1
  }
  return Object.freeze(out)
}

function diffWitnessSets(
  target: ProvenanceWitnessSet,
  step: ProvenanceWitnessSet,
): ProvenanceWitnessSet {
  const out: string[] = []
  let j = 0
  for (let i = 0; i < target.length; i += 1) {
    const vt = target[i]!
    while (j < step.length && step[j]! < vt) {
      j += 1
    }
    if (j >= step.length || step[j] !== vt) {
      out.push(vt)
    }
  }
  return Object.freeze(out)
}

export function canonicalizeProvenance(
  sets: readonly (readonly string[])[],
): ProvenanceValue {
  if (sets.length === 0) {
    return Object.freeze([])
  }
  const normalized: ProvenanceWitnessSet[] = sets.map(s => sortedUniqueStrings(s))
  normalized.sort(compareWitnessSets)
  const minimal: ProvenanceWitnessSet[] = []
  for (const candidate of normalized) {
    let subsumed = false
    for (const existing of minimal) {
      if (isSubsetWitnessSet(existing, candidate)) {
        subsumed = true
        break
      }
    }
    if (!subsumed) {
      minimal.push(candidate)
    }
  }
  return Object.freeze(minimal)
}

export function provenanceTag(tag: string): ProvenanceValue {
  return Object.freeze([Object.freeze([tag])])
}

export function provenanceFromTags(tags: readonly string[]): ProvenanceValue {
  return canonicalizeProvenance([tags])
}

export function provenanceTagsUsed(value: ProvenanceValue): readonly string[] {
  const all: string[] = []
  for (const witness of value) {
    for (const tag of witness) {
      all.push(tag)
    }
  }
  return sortedUniqueStrings(all)
}

function provenanceJoin(a: ProvenanceValue, b: ProvenanceValue): ProvenanceValue {
  return canonicalizeProvenance([...a, ...b])
}

function provenanceTensor(a: ProvenanceValue, b: ProvenanceValue): ProvenanceValue {
  if (a.length === 0 || b.length === 0) {
    return Object.freeze([])
  }
  const products: ProvenanceWitnessSet[] = []
  for (const wa of a) {
    for (const wb of b) {
      products.push(unionWitnessSets(wa, wb))
    }
  }
  return canonicalizeProvenance(products)
}

function provenanceLe(a: ProvenanceValue, b: ProvenanceValue): boolean {
  for (const wa of a) {
    let covered = false
    for (const wb of b) {
      if (isSubsetWitnessSet(wb, wa)) {
        covered = true
        break
      }
    }
    if (!covered) {
      return false
    }
  }
  return true
}

function provenanceEq(a: ProvenanceValue, b: ProvenanceValue): boolean {
  const ca = canonicalizeProvenance(a)
  const cb = canonicalizeProvenance(b)
  if (ca.length !== cb.length) {
    return false
  }
  for (let i = 0; i < ca.length; i += 1) {
    if (compareWitnessSets(ca[i]!, cb[i]!) !== 0) {
      return false
    }
  }
  return true
}

function provenanceResiduatedLeft(
  target: ProvenanceValue,
  step: ProvenanceValue,
): ProvenanceValue {
  const oneVal: ProvenanceValue = Object.freeze([Object.freeze([])])
  if (step.length === 0) {
    return oneVal
  }
  if (target.length === 0) {
    return Object.freeze([])
  }
  let acc: ProvenanceValue = oneVal
  for (const s of step) {
    const diffs: ProvenanceWitnessSet[] = []
    for (const t of target) {
      diffs.push(diffWitnessSets(t, s))
    }
    const uStep = canonicalizeProvenance(diffs)
    acc = provenanceTensor(acc, uStep)
    if (acc.length === 0) {
      return acc
    }
  }
  return acc
}

export const PROVENANCE_SET_QUANTALE: DiscreteQuantale<ProvenanceValue> = Object.freeze({
  name: 'provenance_set',
  zero: Object.freeze([]),
  one: Object.freeze([Object.freeze([])]),
  join: provenanceJoin,
  tensor: provenanceTensor,
  le: provenanceLe,
  eq: provenanceEq,
  residuatedLeft: provenanceResiduatedLeft,
})

export interface QuantaleLawCheckReport {
  readonly quantaleName: string
  readonly passed: boolean
  readonly failures: readonly string[]
  readonly triplesChecked: bigint
}

/**
 * Exhaustively verifies all unital discrete quantale laws over a finite sample set:
 * join monoid (identity, commutativity, associativity, idempotence),
 * tensor monoid (identity, associativity, zero absorption),
 * left/right distributivity of tensor over join,
 * order consistency (`le(a, b) <=> eq(join(a, b), b)`),
 * and Lawvere residuation adjunction when `residuatedLeft` is defined.
 */
export function verifyQuantaleLaws<Q>(
  q: DiscreteQuantale<Q>,
  samples: readonly Q[],
): QuantaleLawCheckReport {
  const failures: string[] = []
  let triplesChecked = 0n

  for (let i = 0; i < samples.length; i += 1) {
    const a = samples[i]!
    if (!q.eq(q.join(a, q.zero), a) || !q.eq(q.join(q.zero, a), a)) {
      failures.push(`join zero identity failed at sample[${i}]`)
    }
    if (!q.eq(q.join(a, a), a)) {
      failures.push(`join idempotence failed at sample[${i}]`)
    }
    if (!q.eq(q.tensor(a, q.one), a) || !q.eq(q.tensor(q.one, a), a)) {
      failures.push(`tensor one identity failed at sample[${i}]`)
    }
    if (!q.eq(q.tensor(a, q.zero), q.zero) || !q.eq(q.tensor(q.zero, a), q.zero)) {
      failures.push(`tensor zero absorption failed at sample[${i}]`)
    }
    if (!q.le(q.zero, a)) {
      failures.push(`zero is not bottom at sample[${i}]`)
    }
    for (let j = 0; j < samples.length; j += 1) {
      const b = samples[j]!
      if (!q.eq(q.join(a, b), q.join(b, a))) {
        failures.push(`join commutativity failed at (${i}, ${j})`)
      }
      const orderConsistent = q.le(a, b) === q.eq(q.join(a, b), b)
      if (!orderConsistent) {
        failures.push(`order consistency le(a,b) <=> join(a,b)==b failed at (${i}, ${j})`)
      }
      for (let k = 0; k < samples.length; k += 1) {
        const c = samples[k]!
        triplesChecked += 1n
        if (!q.eq(q.join(q.join(a, b), c), q.join(a, q.join(b, c)))) {
          failures.push(`join associativity failed at (${i}, ${j}, ${k})`)
        }
        if (!q.eq(q.tensor(q.tensor(a, b), c), q.tensor(a, q.tensor(b, c)))) {
          failures.push(`tensor associativity failed at (${i}, ${j}, ${k})`)
        }
        if (
          !q.eq(
            q.tensor(a, q.join(b, c)),
            q.join(q.tensor(a, b), q.tensor(a, c)),
          )
        ) {
          failures.push(`left distributivity failed at (${i}, ${j}, ${k})`)
        }
        if (
          !q.eq(
            q.tensor(q.join(a, b), c),
            q.join(q.tensor(a, c), q.tensor(b, c)),
          )
        ) {
          failures.push(`right distributivity failed at (${i}, ${j}, ${k})`)
        }
        if (q.residuatedLeft !== undefined) {
          const lhs = q.le(q.tensor(b, c), a)
          const rhs = q.le(c, q.residuatedLeft(a, b))
          if (lhs !== rhs) {
            failures.push(`Lawvere residuation failed at target=${i}, step=${j}, x=${k}`)
          }
        }
        if (failures.length >= 16) {
          return Object.freeze({
            quantaleName: q.name,
            passed: false,
            failures: Object.freeze(failures),
            triplesChecked,
          })
        }
      }
    }
  }

  return Object.freeze({
    quantaleName: q.name,
    passed: failures.length === 0,
    failures: Object.freeze(failures),
    triplesChecked,
  })
}

export interface QuantaleEdge<S, A, Q> {
  readonly from: S
  readonly to: S
  readonly action: A
  readonly weight: Q
}

export interface QuantaleShortestPathsInput<S, A, Q> {
  readonly quantale: DiscreteQuantale<Q>
  readonly states: readonly S[]
  readonly stateKey: (state: S) => string
  readonly start: S
  readonly edges: readonly QuantaleEdge<S, A, Q>[]
  readonly actionKey?: (action: A) => string
  readonly maxIterations?: bigint
}

export interface QuantalePredecessor<A> {
  readonly fromKey: string
  readonly action: A
}

export interface QuantaleShortestPathsResult<A, Q> {
  readonly distances: ReadonlyMap<string, Q>
  readonly predecessors: ReadonlyMap<string, QuantalePredecessor<A>>
  readonly iterations: bigint
  readonly converged: boolean
}

/**
 * Deterministic Bellman-Ford / Kleene fixed-point shortest-paths relaxation over
 * ANY `DiscreteQuantale<Q>`.
 *
 * Computes the join over all paths `start ->* v` of the sequential tensor product
 * of edge weights, terminating early upon exact convergence (`quantale.eq`).
 */
export function quantaleShortestPaths<S, A, Q>(
  input: QuantaleShortestPathsInput<S, A, Q>,
): QuantaleShortestPathsResult<A, Q> {
  const { quantale, states, stateKey, start, edges, actionKey } = input
  const distances = new Map<string, Q>()
  const predecessors = new Map<string, QuantalePredecessor<A>>()

  const allKeys = new Set<string>()
  for (const st of states) {
    allKeys.add(stateKey(st))
  }
  const startKey = stateKey(start)
  allKeys.add(startKey)

  interface IndexedEdge {
    readonly fromKey: string
    readonly toKey: string
    readonly actKey: string
    readonly action: A
    readonly weight: Q
  }

  const indexedEdges: IndexedEdge[] = []
  for (let i = 0; i < edges.length; i += 1) {
    const e = edges[i]!
    const fk = stateKey(e.from)
    const tk = stateKey(e.to)
    allKeys.add(fk)
    allKeys.add(tk)
    indexedEdges.push({
      fromKey: fk,
      toKey: tk,
      actKey: actionKey !== undefined ? actionKey(e.action) : `${i}`,
      action: e.action,
      weight: e.weight,
    })
  }

  indexedEdges.sort((a, b) => {
    const c1 = compareStrings(a.fromKey, b.fromKey)
    if (c1 !== 0) {
      return c1
    }
    const c2 = compareStrings(a.toKey, b.toKey)
    if (c2 !== 0) {
      return c2
    }
    return compareStrings(a.actKey, b.actKey)
  })

  const sortedKeys = [...allKeys].sort(compareStrings)
  for (const key of sortedKeys) {
    distances.set(key, quantale.zero)
  }
  distances.set(startKey, quantale.one)

  const maxIter =
    input.maxIterations !== undefined
      ? input.maxIterations
      : BigInt(sortedKeys.length > 0 ? sortedKeys.length : 1)

  let iterations = 0n
  let converged = false

  while (iterations < maxIter) {
    iterations += 1n
    let changed = false
    for (const edge of indexedEdges) {
      const distU = distances.get(edge.fromKey)
      if (distU === undefined || quantale.eq(distU, quantale.zero)) {
        continue
      }
      const candidate = quantale.tensor(distU, edge.weight)
      const distV = distances.get(edge.toKey) ?? quantale.zero
      const next = quantale.join(distV, candidate)
      if (!quantale.eq(next, distV)) {
        distances.set(edge.toKey, next)
        predecessors.set(edge.toKey, { fromKey: edge.fromKey, action: edge.action })
        changed = true
      }
    }
    if (!changed) {
      converged = true
      break
    }
  }

  if (!converged) {
    let anyPending = false
    for (const edge of indexedEdges) {
      const distU = distances.get(edge.fromKey)
      if (distU === undefined || quantale.eq(distU, quantale.zero)) {
        continue
      }
      const candidate = quantale.tensor(distU, edge.weight)
      const distV = distances.get(edge.toKey) ?? quantale.zero
      if (!quantale.eq(quantale.join(distV, candidate), distV)) {
        anyPending = true
        break
      }
    }
    converged = !anyPending
  }

  return Object.freeze({
    distances,
    predecessors,
    iterations,
    converged,
  })
}

// ---------------------------------------------------------------------------
// 2. Adhesive Typed Attributed Graphs, 1-WL Refinement & Exact Isomorphism
// ---------------------------------------------------------------------------

export interface GraphNode {
  readonly id: string
  readonly type: string
  readonly attrs: GraphAttrMap
}

export interface GraphEdge {
  readonly id: string
  readonly type: string
  readonly src: string
  readonly dst: string
  readonly attrs: GraphAttrMap
}

export interface TypedGraph {
  readonly nodes: ReadonlyMap<string, GraphNode>
  readonly edges: ReadonlyMap<string, GraphEdge>
}

export type AttrKind = 'bigint' | 'string'

export interface NodeTypeSpec {
  readonly attrs: Readonly<Record<string, AttrKind>>
  readonly allowExtraAttrs?: boolean
}

export interface EdgeTypeSpec {
  readonly srcType: string
  readonly dstType: string
  readonly attrs: Readonly<Record<string, AttrKind>>
  readonly allowExtraAttrs?: boolean
}

export interface TypeSchema {
  readonly nodeTypes: Readonly<Record<string, NodeTypeSpec>>
  readonly edgeTypes: Readonly<Record<string, EdgeTypeSpec>>
}

export interface GraphValidationResult {
  readonly valid: boolean
  readonly errors: readonly string[]
}

export function emptyTypedGraph(): TypedGraph {
  return Object.freeze({
    nodes: new Map<string, GraphNode>(),
    edges: new Map<string, GraphEdge>(),
  })
}

export function makeTypedGraph(
  nodes: readonly GraphNode[],
  edges: readonly GraphEdge[],
): TypedGraph {
  const sortedNodes = [...nodes].sort((a, b) => compareStrings(a.id, b.id))
  const nodeMap = new Map<string, GraphNode>()
  for (const node of sortedNodes) {
    if (nodeMap.has(node.id)) {
      throw new Error(`Duplicate node id in TypedGraph: '${node.id}'`)
    }
    nodeMap.set(
      node.id,
      Object.freeze({
        id: node.id,
        type: node.type,
        attrs: freezeAttrs(node.attrs),
      }),
    )
  }

  const sortedEdges = [...edges].sort((a, b) => compareStrings(a.id, b.id))
  const edgeMap = new Map<string, GraphEdge>()
  for (const edge of sortedEdges) {
    if (edgeMap.has(edge.id)) {
      throw new Error(`Duplicate edge id in TypedGraph: '${edge.id}'`)
    }
    if (!nodeMap.has(edge.src)) {
      throw new Error(
        `Dangling edge '${edge.id}': missing src node '${edge.src}'`,
      )
    }
    if (!nodeMap.has(edge.dst)) {
      throw new Error(
        `Dangling edge '${edge.id}': missing dst node '${edge.dst}'`,
      )
    }
    edgeMap.set(
      edge.id,
      Object.freeze({
        id: edge.id,
        type: edge.type,
        src: edge.src,
        dst: edge.dst,
        attrs: freezeAttrs(edge.attrs),
      }),
    )
  }

  return Object.freeze({
    nodes: nodeMap,
    edges: edgeMap,
  })
}

export function validateTypedGraph(
  graph: TypedGraph,
  schema: TypeSchema,
  options?: { readonly allowWildcards?: boolean },
): GraphValidationResult {
  const errors: string[] = []
  const allowWildcards = options?.allowWildcards === true

  const nodeKeys = [...graph.nodes.keys()].sort(compareStrings)
  for (const key of nodeKeys) {
    const node = graph.nodes.get(key)!
    if (node.id !== key) {
      errors.push(`Node map key '${key}' disagrees with node.id '${node.id}'`)
    }
    const spec = schema.nodeTypes[node.type]
    if (spec === undefined) {
      errors.push(`Node '${node.id}' has unknown type '${node.type}'`)
      continue
    }
    for (const reqKey of Object.keys(spec.attrs).sort(compareStrings)) {
      const expectedKind = spec.attrs[reqKey]!
      if (!Object.prototype.hasOwnProperty.call(node.attrs, reqKey)) {
        if (!allowWildcards) {
          errors.push(`Node '${node.id}' missing required attr '${reqKey}'`)
        }
        continue
      }
      const val = node.attrs[reqKey]!
      if (allowWildcards && val === ATTR_WILDCARD) {
        continue
      }
      const actualKind: AttrKind = typeof val === 'bigint' ? 'bigint' : 'string'
      if (actualKind !== expectedKind) {
        errors.push(
          `Node '${node.id}' attr '${reqKey}' expected ${expectedKind}, got ${actualKind}`,
        )
      }
    }
    if (spec.allowExtraAttrs !== true) {
      for (const attrKey of Object.keys(node.attrs).sort(compareStrings)) {
        if (!Object.prototype.hasOwnProperty.call(spec.attrs, attrKey)) {
          errors.push(
            `Node '${node.id}' has disallowed extra attr '${attrKey}' for type '${node.type}'`,
          )
        }
      }
    }
  }

  const edgeKeys = [...graph.edges.keys()].sort(compareStrings)
  for (const key of edgeKeys) {
    const edge = graph.edges.get(key)!
    if (edge.id !== key) {
      errors.push(`Edge map key '${key}' disagrees with edge.id '${edge.id}'`)
    }
    const srcNode = graph.nodes.get(edge.src)
    const dstNode = graph.nodes.get(edge.dst)
    if (srcNode === undefined) {
      errors.push(`Edge '${edge.id}' has dangling src '${edge.src}'`)
    }
    if (dstNode === undefined) {
      errors.push(`Edge '${edge.id}' has dangling dst '${edge.dst}'`)
    }
    const spec = schema.edgeTypes[edge.type]
    if (spec === undefined) {
      errors.push(`Edge '${edge.id}' has unknown type '${edge.type}'`)
      continue
    }
    if (srcNode !== undefined && srcNode.type !== spec.srcType) {
      errors.push(
        `Edge '${edge.id}' (${edge.type}) src '${edge.src}' has type '${srcNode.type}', expected '${spec.srcType}'`,
      )
    }
    if (dstNode !== undefined && dstNode.type !== spec.dstType) {
      errors.push(
        `Edge '${edge.id}' (${edge.type}) dst '${edge.dst}' has type '${dstNode.type}', expected '${spec.dstType}'`,
      )
    }
    for (const reqKey of Object.keys(spec.attrs).sort(compareStrings)) {
      const expectedKind = spec.attrs[reqKey]!
      if (!Object.prototype.hasOwnProperty.call(edge.attrs, reqKey)) {
        if (!allowWildcards) {
          errors.push(`Edge '${edge.id}' missing required attr '${reqKey}'`)
        }
        continue
      }
      const val = edge.attrs[reqKey]!
      if (allowWildcards && val === ATTR_WILDCARD) {
        continue
      }
      const actualKind: AttrKind = typeof val === 'bigint' ? 'bigint' : 'string'
      if (actualKind !== expectedKind) {
        errors.push(
          `Edge '${edge.id}' attr '${reqKey}' expected ${expectedKind}, got ${actualKind}`,
        )
      }
    }
    if (spec.allowExtraAttrs !== true) {
      for (const attrKey of Object.keys(edge.attrs).sort(compareStrings)) {
        if (!Object.prototype.hasOwnProperty.call(spec.attrs, attrKey)) {
          errors.push(
            `Edge '${edge.id}' has disallowed extra attr '${attrKey}' for type '${edge.type}'`,
          )
        }
      }
    }
  }

  return Object.freeze({
    valid: errors.length === 0,
    errors: Object.freeze(errors),
  })
}

/**
 * Deterministic injective canonical serialization of a labeled `TypedGraph`.
 * Independent of Map insertion order; uses length-prefixed encoding to avoid
 * delimiter collisions.
 */
export function canonicalGraphSignature(graph: TypedGraph): string {
  const nodeIds = [...graph.nodes.keys()].sort(compareStrings)
  const edgeIds = [...graph.edges.keys()].sort(compareStrings)

  const nodeParts: string[] = []
  for (const id of nodeIds) {
    const n = graph.nodes.get(id)!
    nodeParts.push(`N(${encodeString(n.id)},${encodeString(n.type)},${canonicalAttrsSignature(n.attrs)})`)
  }

  const edgeParts: string[] = []
  for (const id of edgeIds) {
    const e = graph.edges.get(id)!
    edgeParts.push(
      `E(${encodeString(e.id)},${encodeString(e.type)},${encodeString(e.src)},${encodeString(e.dst)},${canonicalAttrsSignature(e.attrs)})`,
    )
  }

  return `G[${nodeParts.join(';')}|${edgeParts.join(';')}]`
}

export interface WlColorResult {
  readonly nodeColors: ReadonlyMap<string, bigint>
  readonly colorHistogram: ReadonlyMap<bigint, bigint>
  readonly roundsExecuted: bigint
  readonly canonicalColorSignature: string
}

/**
 * Deterministic pure-integer 1-WL (Weisfeiler-Leman) color refinement for typed
 * attributed directed multigraphs.
 *
 * Strictly invariant under arbitrary node and edge ID relabeling: two isomorphic
 * graphs always produce identical `canonicalColorSignature` and identical color
 * class partitions.
 */
export function computeWlColors(graph: TypedGraph, rounds: number | bigint = 8n): WlColorResult {
  const maxRounds = typeof rounds === 'bigint' ? rounds : BigInt(rounds)
  if (maxRounds < 0n) {
    throw new Error(`WL rounds must be non-negative, received ${maxRounds.toString()}`)
  }

  const nodeIds = [...graph.nodes.keys()].sort(compareStrings)
  if (nodeIds.length === 0) {
    return Object.freeze({
      nodeColors: new Map<string, bigint>(),
      colorHistogram: new Map<bigint, bigint>(),
      roundsExecuted: 0n,
      canonicalColorSignature: 'WL[empty]',
    })
  }

  const outEdges = new Map<string, GraphEdge[]>()
  const inEdges = new Map<string, GraphEdge[]>()
  const selfEdges = new Map<string, GraphEdge[]>()
  for (const id of nodeIds) {
    outEdges.set(id, [])
    inEdges.set(id, [])
    selfEdges.set(id, [])
  }
  for (const edge of graph.edges.values()) {
    if (edge.src === edge.dst) {
      selfEdges.get(edge.src)?.push(edge)
    } else {
      outEdges.get(edge.src)?.push(edge)
      inEdges.get(edge.dst)?.push(edge)
    }
  }

  // Round 0: exact structural key from (node.type, node.attrs)
  let colors = new Map<string, bigint>()
  let uniqueKeyList: string[] = []
  const assignCompressedColors = (
    rawKeys: ReadonlyMap<string, string>,
  ): { readonly nextColors: Map<string, bigint>; readonly sortedUnique: string[] } => {
    const distinct = new Set<string>()
    for (const k of rawKeys.values()) {
      distinct.add(k)
    }
    const sortedUnique = [...distinct].sort(compareStrings)
    const keyToColor = new Map<string, bigint>()
    for (let i = 0; i < sortedUnique.length; i += 1) {
      keyToColor.set(sortedUnique[i]!, BigInt(i))
    }
    const nextColors = new Map<string, bigint>()
    for (const id of nodeIds) {
      nextColors.set(id, keyToColor.get(rawKeys.get(id)!)!)
    }
    return { nextColors, sortedUnique }
  }

  const initKeys = new Map<string, string>()
  for (const id of nodeIds) {
    const node = graph.nodes.get(id)!
    initKeys.set(id, `0:${encodeString(node.type)}:${canonicalAttrsSignature(node.attrs)}`)
  }
  const initAssigned = assignCompressedColors(initKeys)
  colors = initAssigned.nextColors
  uniqueKeyList = initAssigned.sortedUnique

  let roundsExecuted = 0n
  let prevNumColors = uniqueKeyList.length

  for (let r = 1n; r <= maxRounds; r += 1n) {
    const roundKeys = new Map<string, string>()
    for (const id of nodeIds) {
      const curColor = colors.get(id)!
      const selfSigs: string[] = []
      for (const e of selfEdges.get(id) ?? []) {
        selfSigs.push(`S(${encodeString(e.type)},${canonicalAttrsSignature(e.attrs)})`)
      }
      selfSigs.sort(compareStrings)

      const outSigs: string[] = []
      for (const e of outEdges.get(id) ?? []) {
        const dstColor = colors.get(e.dst)!
        outSigs.push(
          `O(${encodeString(e.type)},${canonicalAttrsSignature(e.attrs)},${dstColor.toString()})`,
        )
      }
      outSigs.sort(compareStrings)

      const inSigs: string[] = []
      for (const e of inEdges.get(id) ?? []) {
        const srcColor = colors.get(e.src)!
        inSigs.push(
          `I(${encodeString(e.type)},${canonicalAttrsSignature(e.attrs)},${srcColor.toString()})`,
        )
      }
      inSigs.sort(compareStrings)

      roundKeys.set(
        id,
        `C(${curColor.toString()})[${selfSigs.join(',')}|${outSigs.join(',')}|${inSigs.join(',')}]`,
      )
    }

    const assigned = assignCompressedColors(roundKeys)
    colors = assigned.nextColors
    uniqueKeyList = assigned.sortedUnique
    roundsExecuted = r

    if (uniqueKeyList.length === prevNumColors) {
      // One final stabilization pass recorded; partition cannot refine further.
      break
    }
    prevNumColors = uniqueKeyList.length
  }

  const histogram = new Map<bigint, bigint>()
  for (const id of nodeIds) {
    const c = colors.get(id)!
    histogram.set(c, (histogram.get(c) ?? 0n) + 1n)
  }

  // Canonical isomorphism-invariant signature combines exact node/edge counts,
  // final canonical key vocabulary, and color multiplicity histogram.
  const histParts: string[] = []
  for (let i = 0; i < uniqueKeyList.length; i += 1) {
    const c = BigInt(i)
    const count = histogram.get(c) ?? 0n
    histParts.push(`${c.toString()}x${count.toString()}=${uniqueKeyList[i]!}`)
  }

  // Also include global sorted edge signature multiset (type, attrs, srcColor, dstColor)
  // so edges between equal-color nodes are captured cleanly.
  const globalEdgeSigs: string[] = []
  for (const e of graph.edges.values()) {
    const sc = colors.get(e.src)!
    const dc = colors.get(e.dst)!
    globalEdgeSigs.push(
      `E(${encodeString(e.type)},${canonicalAttrsSignature(e.attrs)},${sc.toString()}->${dc.toString()})`,
    )
  }
  globalEdgeSigs.sort(compareStrings)

  const canonicalColorSignature =
    `WL[V=${nodeIds.length},E=${graph.edges.size}|${histParts.join(';')}|${globalEdgeSigs.join(';')}]`

  return Object.freeze({
    nodeColors: colors,
    colorHistogram: histogram,
    roundsExecuted,
    canonicalColorSignature,
  })
}

export interface GraphIsomorphism {
  readonly nodeMap: ReadonlyMap<string, string>
  readonly edgeMap: ReadonlyMap<string, string>
}

interface AdjacencyMultisets {
  readonly byPair: ReadonlyMap<string, readonly GraphEdge[]>
  readonly sigByPair: ReadonlyMap<string, readonly string[]>
}

function edgeLabelSignature(edge: GraphEdge): string {
  return `${encodeString(edge.type)}:${canonicalAttrsSignature(edge.attrs)}`
}

function buildAdjacencyMultisets(graph: TypedGraph): AdjacencyMultisets {
  const byPair = new Map<string, GraphEdge[]>()
  const edgeIds = [...graph.edges.keys()].sort(compareStrings)
  for (const eid of edgeIds) {
    const e = graph.edges.get(eid)!
    const key = `${encodeString(e.src)}->${encodeString(e.dst)}`
    let list = byPair.get(key)
    if (list === undefined) {
      list = []
      byPair.set(key, list)
    }
    list.push(e)
  }
  const sigByPair = new Map<string, readonly string[]>()
  for (const [pairKey, list] of byPair.entries()) {
    const sigs = list.map(edgeLabelSignature).sort(compareStrings)
    sigByPair.set(pairKey, Object.freeze(sigs))
  }
  return { byPair, sigByPair }
}

function stringArraysEqual(a: readonly string[] | undefined, b: readonly string[] | undefined): boolean {
  const lenA = a === undefined ? 0 : a.length
  const lenB = b === undefined ? 0 : b.length
  if (lenA !== lenB) {
    return false
  }
  for (let i = 0; i < lenA; i += 1) {
    if (a![i] !== b![i]) {
      return false
    }
  }
  return true
}

/**
 * Exact deterministic isomorphism finder between two typed attributed directed multigraphs,
 * optionally constrained by pre-pinned node/edge correspondences (used by cospan isomorphism).
 */
export function findGraphIsomorphism(
  g1: TypedGraph,
  g2: TypedGraph,
  fixedNodeMap?: ReadonlyMap<string, string>,
  fixedEdgeMap?: ReadonlyMap<string, string>,
): GraphIsomorphism | null {
  if (g1.nodes.size !== g2.nodes.size || g1.edges.size !== g2.edges.size) {
    return null
  }
  if (g1.nodes.size === 0) {
    return Object.freeze({
      nodeMap: new Map<string, string>(),
      edgeMap: new Map<string, string>(),
    })
  }

  const rounds = BigInt(g1.nodes.size + 1)
  const wl1 = computeWlColors(g1, rounds)
  const wl2 = computeWlColors(g2, rounds)
  if (wl1.canonicalColorSignature !== wl2.canonicalColorSignature) {
    return null
  }

  const adj1 = buildAdjacencyMultisets(g1)
  const adj2 = buildAdjacencyMultisets(g2)

  // Group g2 nodes by WL color (sorted canonically)
  const g2ByColor = new Map<bigint, string[]>()
  const g2NodeIds = [...g2.nodes.keys()].sort(compareStrings)
  for (const v of g2NodeIds) {
    const color = wl2.nodeColors.get(v)!
    let bucket = g2ByColor.get(color)
    if (bucket === undefined) {
      bucket = []
      g2ByColor.set(color, bucket)
    }
    bucket.push(v)
  }

  const assigned = new Map<string, string>()
  const usedInG2 = new Set<string>()
  const assignedList: string[] = []

  const isNodePairConsistent = (u: string, v: string): boolean => {
    const n1 = g1.nodes.get(u)
    const n2 = g2.nodes.get(v)
    if (n1 === undefined || n2 === undefined) {
      return false
    }
    if (n1.type !== n2.type || !attrMapsEqual(n1.attrs, n2.attrs)) {
      return false
    }
    if (wl1.nodeColors.get(u) !== wl2.nodeColors.get(v)) {
      return false
    }
    // Check self-loops
    const self1 = adj1.sigByPair.get(`${encodeString(u)}->${encodeString(u)}`)
    const self2 = adj2.sigByPair.get(`${encodeString(v)}->${encodeString(v)}`)
    if (!stringArraysEqual(self1, self2)) {
      return false
    }
    // Check edges to/from all already-assigned nodes
    for (const uPrev of assignedList) {
      const vPrev = assigned.get(uPrev)!
      const out1 = adj1.sigByPair.get(`${encodeString(u)}->${encodeString(uPrev)}`)
      const out2 = adj2.sigByPair.get(`${encodeString(v)}->${encodeString(vPrev)}`)
      if (!stringArraysEqual(out1, out2)) {
        return false
      }
      const in1 = adj1.sigByPair.get(`${encodeString(uPrev)}->${encodeString(u)}`)
      const in2 = adj2.sigByPair.get(`${encodeString(vPrev)}->${encodeString(v)}`)
      if (!stringArraysEqual(in1, in2)) {
        return false
      }
    }
    return true
  }

  // Apply pre-pinned node constraints first
  if (fixedNodeMap !== undefined) {
    const fixedKeys = [...fixedNodeMap.keys()].sort(compareStrings)
    for (const u of fixedKeys) {
      const v = fixedNodeMap.get(u)!
      if (assigned.has(u)) {
        if (assigned.get(u) !== v) {
          return null
        }
        continue
      }
      if (usedInG2.has(v) || !isNodePairConsistent(u, v)) {
        return null
      }
      assigned.set(u, v)
      usedInG2.add(v)
      assignedList.push(u)
    }
  }

  // Order remaining g1 nodes by smallest WL color-class size first (MRV), then color, then ID
  const remaining = [...g1.nodes.keys()]
    .filter(u => !assigned.has(u))
    .sort((a, b) => {
      const ca = wl1.nodeColors.get(a)!
      const cb = wl1.nodeColors.get(b)!
      const sizeA = g2ByColor.get(ca)?.length ?? 0
      const sizeB = g2ByColor.get(cb)?.length ?? 0
      if (sizeA !== sizeB) {
        return sizeA - sizeB
      }
      const cCmp = compareBigInts(ca, cb)
      if (cCmp !== 0) {
        return cCmp
      }
      return compareStrings(a, b)
    })

  const buildVerifiedEdgeMap = (): ReadonlyMap<string, string> | null => {
    const edgeMap = new Map<string, string>()
    const usedEdgesG2 = new Set<string>()

    if (fixedEdgeMap !== undefined) {
      for (const [e1Id, e2Id] of fixedEdgeMap.entries()) {
        const e1 = g1.edges.get(e1Id)
        const e2 = g2.edges.get(e2Id)
        if (e1 === undefined || e2 === undefined) {
          return null
        }
        if (
          e1.type !== e2.type ||
          assigned.get(e1.src) !== e2.src ||
          assigned.get(e1.dst) !== e2.dst ||
          !attrMapsEqual(e1.attrs, e2.attrs)
        ) {
          return null
        }
        if (usedEdgesG2.has(e2Id)) {
          return null
        }
        edgeMap.set(e1Id, e2Id)
        usedEdgesG2.add(e2Id)
      }
    }

    const pairKeys = [...adj1.byPair.keys()].sort(compareStrings)
    for (const pairKey of pairKeys) {
      const edges1 = adj1.byPair.get(pairKey)!
      const sample = edges1[0]!
      const mappedPairKey = `${encodeString(assigned.get(sample.src)!)}->${encodeString(assigned.get(sample.dst)!)}`
      const edges2 = adj2.byPair.get(mappedPairKey) ?? []

      for (const e1 of edges1) {
        if (edgeMap.has(e1.id)) {
          continue
        }
        const sig1 = edgeLabelSignature(e1)
        let matchedId: string | undefined
        for (const e2 of edges2) {
          if (!usedEdgesG2.has(e2.id) && edgeLabelSignature(e2) === sig1) {
            matchedId = e2.id
            break
          }
        }
        if (matchedId === undefined) {
          return null
        }
        edgeMap.set(e1.id, matchedId)
        usedEdgesG2.add(matchedId)
      }
    }

    return edgeMap
  }

  let foundEdgeMap: ReadonlyMap<string, string> | null = null

  const search = (idx: number): boolean => {
    if (idx === remaining.length) {
      const edgeMap = buildVerifiedEdgeMap()
      if (edgeMap !== null) {
        foundEdgeMap = edgeMap
        return true
      }
      return false
    }
    const u = remaining[idx]!
    const color = wl1.nodeColors.get(u)!
    const candidates = g2ByColor.get(color) ?? []
    for (const v of candidates) {
      if (usedInG2.has(v)) {
        continue
      }
      if (!isNodePairConsistent(u, v)) {
        continue
      }
      assigned.set(u, v)
      usedInG2.add(v)
      assignedList.push(u)
      if (search(idx + 1)) {
        return true
      }
      assignedList.pop()
      usedInG2.delete(v)
      assigned.delete(u)
    }
    return false
  }

  if (!search(0) || foundEdgeMap === null) {
    return null
  }

  return Object.freeze({
    nodeMap: new Map(assigned),
    edgeMap: foundEdgeMap,
  })
}

export function areGraphsIsomorphic(g1: TypedGraph, g2: TypedGraph): boolean {
  return findGraphIsomorphism(g1, g2) !== null
}

// Flat-Tuple Embedding: Base v2 factored states S subseteq X_1 x ... x X_m as edgeless TypedGraphs

export type FactoredTuple = Readonly<Record<string, GraphAttrValue>>

export const FACTORED_VAR_NODE_TYPE = 'factored_var'

export function fromFactoredTuple(tuple: FactoredTuple): TypedGraph {
  const keys = Object.keys(tuple).sort(compareStrings)
  const nodes: GraphNode[] = []
  for (const key of keys) {
    const val = tuple[key]
    if (val !== undefined) {
      nodes.push({
        id: key,
        type: FACTORED_VAR_NODE_TYPE,
        attrs: { value: val },
      })
    }
  }
  return makeTypedGraph(nodes, [])
}

export function toFactoredTuple(graph: TypedGraph): FactoredTuple {
  if (graph.edges.size > 0) {
    throw new Error(
      `Cannot project TypedGraph with ${graph.edges.size} edges to an edgeless FactoredTuple`,
    )
  }
  const out: Record<string, GraphAttrValue> = {}
  const keys = [...graph.nodes.keys()].sort(compareStrings)
  for (const key of keys) {
    const node = graph.nodes.get(key)!
    if (node.type !== FACTORED_VAR_NODE_TYPE) {
      throw new Error(
        `Node '${node.id}' has type '${node.type}', expected '${FACTORED_VAR_NODE_TYPE}'`,
      )
    }
    const val = node.attrs['value']
    if (val === undefined) {
      throw new Error(`Factored variable node '${node.id}' missing 'value' attribute`)
    }
    out[node.id] = val
  }
  return Object.freeze(out)
}

// ---------------------------------------------------------------------------
// 3. Double-Pushout (DPO) Typed Graph Rewriting & Local Church-Rosser Theorem
// ---------------------------------------------------------------------------

export interface DpoMatch {
  readonly nodeMap: ReadonlyMap<string, string>
  readonly edgeMap: ReadonlyMap<string, string>
}

export interface DpoAttrUpdateOutput {
  readonly nodeAttrs?: ReadonlyMap<string, GraphAttrMap>
  readonly edgeAttrs?: ReadonlyMap<string, GraphAttrMap>
}

export type DpoAttrUpdateFn = (
  host: TypedGraph,
  match: DpoMatch,
  createdNodeMap: ReadonlyMap<string, string>,
  createdEdgeMap: ReadonlyMap<string, string>,
) => DpoAttrUpdateOutput

export interface DpoRule {
  readonly name: string
  readonly lhs: TypedGraph
  readonly interfaceGraph: TypedGraph
  readonly rhs: TypedGraph
  /** Injective homomorphism l : K -> L (nodes, and edges when lhsEdgeInclusion is omitted) */
  readonly lhsInclusion: ReadonlyMap<string, string>
  /** Injective homomorphism r : K -> R (nodes, and edges when rhsEdgeInclusion is omitted) */
  readonly rhsInclusion: ReadonlyMap<string, string>
  /** Optional separate edge inclusion l_E : E_K -> E_L (when V_K and E_K overlap) */
  readonly lhsEdgeInclusion?: ReadonlyMap<string, string>
  /** Optional separate edge inclusion r_E : E_K -> E_R (when V_K and E_K overlap) */
  readonly rhsEdgeInclusion?: ReadonlyMap<string, string>
  readonly cost: DiscreteCost
  /** Optional deterministic attribute update hook applied to preserved/created elements */
  readonly attrUpdate?: DpoAttrUpdateFn
  /** Optional deterministic match precondition guard */
  readonly guard?: (match: DpoMatch, host: TypedGraph) => boolean
}

export interface DpoRuleValidationResult {
  readonly valid: boolean
  readonly errors: readonly string[]
}

function resolveLhsEdgeTarget(rule: DpoRule, kEdgeId: string): string | undefined {
  if (rule.lhsEdgeInclusion !== undefined) {
    return rule.lhsEdgeInclusion.get(kEdgeId)
  }
  return rule.lhsInclusion.get(kEdgeId)
}

function resolveRhsEdgeTarget(rule: DpoRule, kEdgeId: string): string | undefined {
  if (rule.rhsEdgeInclusion !== undefined) {
    return rule.rhsEdgeInclusion.get(kEdgeId)
  }
  return rule.rhsInclusion.get(kEdgeId)
}

function patternAttrMatchesHost(patternAttrs: GraphAttrMap, hostAttrs: GraphAttrMap): boolean {
  for (const key of Object.keys(patternAttrs)) {
    const patVal = patternAttrs[key]!
    if (!Object.prototype.hasOwnProperty.call(hostAttrs, key)) {
      return false
    }
    if (patVal === ATTR_WILDCARD) {
      continue
    }
    if (hostAttrs[key] !== patVal) {
      return false
    }
  }
  return true
}

/**
 * Convenience builder for DPO rules where `K` uses identical IDs to `L` and `R`
 * (or custom inclusion maps are supplied).
 */
export function makeDpoRule(spec: {
  readonly name: string
  readonly lhs: TypedGraph
  readonly interfaceGraph: TypedGraph
  readonly rhs: TypedGraph
  readonly lhsInclusion?: ReadonlyMap<string, string>
  readonly rhsInclusion?: ReadonlyMap<string, string>
  readonly lhsEdgeInclusion?: ReadonlyMap<string, string>
  readonly rhsEdgeInclusion?: ReadonlyMap<string, string>
  readonly cost?: DiscreteCost
  readonly attrUpdate?: DpoAttrUpdateFn
  readonly guard?: (match: DpoMatch, host: TypedGraph) => boolean
}): DpoRule {
  const buildIdentity = (k: TypedGraph): {
    readonly nodesAndEdges: Map<string, string>
    readonly edges: Map<string, string>
  } => {
    const nodesAndEdges = new Map<string, string>()
    const edges = new Map<string, string>()
    for (const nid of [...k.nodes.keys()].sort(compareStrings)) {
      nodesAndEdges.set(nid, nid)
    }
    for (const eid of [...k.edges.keys()].sort(compareStrings)) {
      edges.set(eid, eid)
      if (!nodesAndEdges.has(eid)) {
        nodesAndEdges.set(eid, eid)
      }
    }
    return { nodesAndEdges, edges }
  }

  const idMaps = buildIdentity(spec.interfaceGraph)
  return Object.freeze({
    name: spec.name,
    lhs: spec.lhs,
    interfaceGraph: spec.interfaceGraph,
    rhs: spec.rhs,
    lhsInclusion: spec.lhsInclusion ?? idMaps.nodesAndEdges,
    rhsInclusion: spec.rhsInclusion ?? idMaps.nodesAndEdges,
    lhsEdgeInclusion: spec.lhsEdgeInclusion ?? (spec.lhsInclusion === undefined ? idMaps.edges : undefined),
    rhsEdgeInclusion: spec.rhsEdgeInclusion ?? (spec.rhsInclusion === undefined ? idMaps.edges : undefined),
    cost: spec.cost ?? finiteCost(1n),
    attrUpdate: spec.attrUpdate,
    guard: spec.guard,
  })
}

/**
 * Fail-closed structural validator for a DPO rule `L <- K -> R`.
 * Verifies injective graph homomorphisms `K -> L` and `K -> R` preserving
 * node types, edge types, endpoints, and concrete interface attributes.
 */
export function validateDpoRule(
  rule: DpoRule,
  schema?: TypeSchema,
): DpoRuleValidationResult {
  const errors: string[] = []
  const kGraph = rule.interfaceGraph

  if (schema !== undefined) {
    const vL = validateTypedGraph(rule.lhs, schema, { allowWildcards: true })
    if (!vL.valid) {
      for (const err of vL.errors) {
        errors.push(`LHS schema error: ${err}`)
      }
    }
    const vK = validateTypedGraph(kGraph, schema, { allowWildcards: true })
    if (!vK.valid) {
      for (const err of vK.errors) {
        errors.push(`Interface K schema error: ${err}`)
      }
    }
    const vR = validateTypedGraph(rule.rhs, schema, { allowWildcards: true })
    if (!vR.valid) {
      for (const err of vR.errors) {
        errors.push(`RHS schema error: ${err}`)
      }
    }
  }

  const checkInclusion = (
    sideName: 'L' | 'R',
    target: TypedGraph,
    nodeInc: ReadonlyMap<string, string>,
    edgeResolver: (kEdgeId: string) => string | undefined,
  ): void => {
    const seenTargetNodes = new Set<string>()
    for (const kNode of kGraph.nodes.values()) {
      const tNodeId = nodeInc.get(kNode.id)
      if (tNodeId === undefined) {
        errors.push(`Missing ${sideName} node inclusion for K node '${kNode.id}'`)
        continue
      }
      if (seenTargetNodes.has(tNodeId)) {
        errors.push(`Non-injective ${sideName} node inclusion: '${tNodeId}' hit twice`)
      }
      seenTargetNodes.add(tNodeId)
      const tNode = target.nodes.get(tNodeId)
      if (tNode === undefined) {
        errors.push(`K node '${kNode.id}' maps to missing ${sideName} node '${tNodeId}'`)
        continue
      }
      if (kNode.type !== tNode.type) {
        errors.push(
          `K node '${kNode.id}' type '${kNode.type}' disagrees with ${sideName} node '${tNodeId}' type '${tNode.type}'`,
        )
      }
      for (const key of Object.keys(kNode.attrs).sort(compareStrings)) {
        const kVal = kNode.attrs[key]!
        if (kVal === ATTR_WILDCARD) {
          continue
        }
        const tVal = tNode.attrs[key]
        if (tVal !== undefined && tVal !== ATTR_WILDCARD && tVal !== kVal) {
          errors.push(
            `K node '${kNode.id}' attr '${key}' conflicts with ${sideName} node '${tNodeId}'`,
          )
        }
      }
    }

    const seenTargetEdges = new Set<string>()
    for (const kEdge of kGraph.edges.values()) {
      const tEdgeId = edgeResolver(kEdge.id)
      if (tEdgeId === undefined) {
        errors.push(`Missing ${sideName} edge inclusion for K edge '${kEdge.id}'`)
        continue
      }
      if (seenTargetEdges.has(tEdgeId)) {
        errors.push(`Non-injective ${sideName} edge inclusion: '${tEdgeId}' hit twice`)
      }
      seenTargetEdges.add(tEdgeId)
      const tEdge = target.edges.get(tEdgeId)
      if (tEdge === undefined) {
        errors.push(`K edge '${kEdge.id}' maps to missing ${sideName} edge '${tEdgeId}'`)
        continue
      }
      if (kEdge.type !== tEdge.type) {
        errors.push(
          `K edge '${kEdge.id}' type '${kEdge.type}' disagrees with ${sideName} edge '${tEdgeId}' type '${tEdge.type}'`,
        )
      }
      const expectedSrc = nodeInc.get(kEdge.src)
      const expectedDst = nodeInc.get(kEdge.dst)
      if (expectedSrc !== tEdge.src || expectedDst !== tEdge.dst) {
        errors.push(
          `K edge '${kEdge.id}' endpoints (${expectedSrc ?? '?'} -> ${expectedDst ?? '?'}) disagree with ${sideName} edge '${tEdgeId}' (${tEdge.src} -> ${tEdge.dst})`,
        )
      }
    }
  }

  checkInclusion('L', rule.lhs, rule.lhsInclusion, id => resolveLhsEdgeTarget(rule, id))
  checkInclusion('R', rule.rhs, rule.rhsInclusion, id => resolveRhsEdgeTarget(rule, id))

  return Object.freeze({
    valid: errors.length === 0,
    errors: Object.freeze(errors),
  })
}

export function canonicalMatchSignature(match: DpoMatch): string {
  const nKeys = [...match.nodeMap.keys()].sort(compareStrings)
  const eKeys = [...match.edgeMap.keys()].sort(compareStrings)
  const nParts = nKeys.map(k => `${encodeString(k)}=>${encodeString(match.nodeMap.get(k)!)}`)
  const eParts = eKeys.map(k => `${encodeString(k)}=>${encodeString(match.edgeMap.get(k)!)}`)
  return `M[${nParts.join(',')}|${eParts.join(',')}]`
}

export interface GluingConditionResult {
  readonly satisfied: boolean
  readonly danglingEdges: readonly string[]
  readonly identificationViolations: readonly string[]
  readonly morphismViolations: readonly string[]
}

/**
 * Strict DPO Gluing Condition checker for match `m : L -> G`:
 * 1. Morphism validity: every L node/edge maps to an existing type/endpoint/attr-compatible G element.
 * 2. Identification condition: no two distinct elements of L map to the same element of G
 *    when at least one of them is deleted (`L \ K`).
 * 3. Dangling-edge condition: no edge in `G \ m(E_L)` is incident to any deleted node `m(V_L \ l(V_K))`.
 */
export function checkDpoGluingCondition(
  host: TypedGraph,
  rule: DpoRule,
  match: DpoMatch,
): GluingConditionResult {
  const morphismViolations: string[] = []
  const identificationViolations: string[] = []
  const danglingEdges: string[] = []

  const preservedLhsNodes = new Set<string>()
  for (const kNodeId of rule.interfaceGraph.nodes.keys()) {
    const lNodeId = rule.lhsInclusion.get(kNodeId)
    if (lNodeId !== undefined) {
      preservedLhsNodes.add(lNodeId)
    }
  }
  const preservedLhsEdges = new Set<string>()
  for (const kEdgeId of rule.interfaceGraph.edges.keys()) {
    const lEdgeId = resolveLhsEdgeTarget(rule, kEdgeId)
    if (lEdgeId !== undefined) {
      preservedLhsEdges.add(lEdgeId)
    }
  }

  // 1. Validate node morphism + collect preimages for identification check
  const hostNodePreimages = new Map<string, string[]>()
  const deletedHostNodes = new Set<string>()
  for (const lNodeId of [...rule.lhs.nodes.keys()].sort(compareStrings)) {
    const lNode = rule.lhs.nodes.get(lNodeId)!
    const hNodeId = match.nodeMap.get(lNodeId)
    if (hNodeId === undefined) {
      morphismViolations.push(`Match missing LHS node '${lNodeId}'`)
      continue
    }
    const hNode = host.nodes.get(hNodeId)
    if (hNode === undefined) {
      morphismViolations.push(`Match maps LHS node '${lNodeId}' to missing host node '${hNodeId}'`)
      continue
    }
    if (hNode.type !== lNode.type) {
      morphismViolations.push(
        `Match node type mismatch: LHS '${lNodeId}' (${lNode.type}) -> host '${hNodeId}' (${hNode.type})`,
      )
    }
    if (!patternAttrMatchesHost(lNode.attrs, hNode.attrs)) {
      morphismViolations.push(
        `Match node attribute mismatch: LHS '${lNodeId}' -> host '${hNodeId}'`,
      )
    }
    let pre = hostNodePreimages.get(hNodeId)
    if (pre === undefined) {
      pre = []
      hostNodePreimages.set(hNodeId, pre)
    }
    pre.push(lNodeId)
    if (!preservedLhsNodes.has(lNodeId)) {
      deletedHostNodes.add(hNodeId)
    }
  }

  // 2. Validate edge morphism + collect preimages for identification check
  const hostEdgePreimages = new Map<string, string[]>()
  const matchedHostEdges = new Set<string>()
  for (const lEdgeId of [...rule.lhs.edges.keys()].sort(compareStrings)) {
    const lEdge = rule.lhs.edges.get(lEdgeId)!
    const hEdgeId = match.edgeMap.get(lEdgeId)
    if (hEdgeId === undefined) {
      morphismViolations.push(`Match missing LHS edge '${lEdgeId}'`)
      continue
    }
    const hEdge = host.edges.get(hEdgeId)
    if (hEdge === undefined) {
      morphismViolations.push(`Match maps LHS edge '${lEdgeId}' to missing host edge '${hEdgeId}'`)
      continue
    }
    if (hEdge.type !== lEdge.type) {
      morphismViolations.push(
        `Match edge type mismatch: LHS '${lEdgeId}' (${lEdge.type}) -> host '${hEdgeId}' (${hEdge.type})`,
      )
    }
    const mappedSrc = match.nodeMap.get(lEdge.src)
    const mappedDst = match.nodeMap.get(lEdge.dst)
    if (mappedSrc !== hEdge.src || mappedDst !== hEdge.dst) {
      morphismViolations.push(
        `Match edge endpoints mismatch for LHS edge '${lEdgeId}': expected (${mappedSrc ?? '?'} -> ${mappedDst ?? '?'}), host has (${hEdge.src} -> ${hEdge.dst})`,
      )
    }
    if (!patternAttrMatchesHost(lEdge.attrs, hEdge.attrs)) {
      morphismViolations.push(
        `Match edge attribute mismatch: LHS '${lEdgeId}' -> host '${hEdgeId}'`,
      )
    }
    let pre = hostEdgePreimages.get(hEdgeId)
    if (pre === undefined) {
      pre = []
      hostEdgePreimages.set(hEdgeId, pre)
    }
    pre.push(lEdgeId)
    matchedHostEdges.add(hEdgeId)
  }

  // 3. Identification condition: any host element hit by >= 2 distinct LHS elements
  //    where at least one of those LHS elements is deleted fails closed!
  for (const hNodeId of [...hostNodePreimages.keys()].sort(compareStrings)) {
    const pre = hostNodePreimages.get(hNodeId)!
    if (pre.length > 1) {
      const anyDeleted = pre.some(lId => !preservedLhsNodes.has(lId))
      if (anyDeleted) {
        identificationViolations.push(
          `Node identification violation at host '${hNodeId}' from LHS nodes [${pre.join(', ')}]`,
        )
      }
    }
  }
  for (const hEdgeId of [...hostEdgePreimages.keys()].sort(compareStrings)) {
    const pre = hostEdgePreimages.get(hEdgeId)!
    if (pre.length > 1) {
      const anyDeleted = pre.some(lId => !preservedLhsEdges.has(lId))
      if (anyDeleted) {
        identificationViolations.push(
          `Edge identification violation at host '${hEdgeId}' from LHS edges [${pre.join(', ')}]`,
        )
      }
    }
  }

  // 4. Dangling-edge condition: no unmatched host edge may touch any deleted host node
  for (const hEdgeId of [...host.edges.keys()].sort(compareStrings)) {
    if (matchedHostEdges.has(hEdgeId)) {
      continue
    }
    const hEdge = host.edges.get(hEdgeId)!
    if (deletedHostNodes.has(hEdge.src) || deletedHostNodes.has(hEdge.dst)) {
      danglingEdges.push(hEdgeId)
    }
  }

  return Object.freeze({
    satisfied:
      morphismViolations.length === 0 &&
      identificationViolations.length === 0 &&
      danglingEdges.length === 0,
    danglingEdges: Object.freeze(danglingEdges),
    identificationViolations: Object.freeze(identificationViolations),
    morphismViolations: Object.freeze(morphismViolations),
  })
}

/**
 * Exact deterministic injective subgraph matcher `m : L -> G`.
 * Returns injective homomorphisms respecting node types, edge types, endpoints,
 * and attribute constraints (including `'*'` wildcards), sorted canonically.
 */
export function findDpoMatches(
  host: TypedGraph,
  rule: DpoRule,
  maxMatches?: number,
): readonly DpoMatch[] {
  const limit = maxMatches !== undefined ? maxMatches : -1
  if (limit === 0) {
    return Object.freeze([])
  }

  const ruleCheck = validateDpoRule(rule)
  if (!ruleCheck.valid) {
    throw new Error(`Invalid DPO rule '${rule.name}': ${ruleCheck.errors.join('; ')}`)
  }

  const lNodeIds = [...rule.lhs.nodes.keys()].sort(compareStrings)
  const lEdgeIds = [...rule.lhs.edges.keys()].sort(compareStrings)

  if (lNodeIds.length > host.nodes.size || lEdgeIds.length > host.edges.size) {
    return Object.freeze([])
  }

  if (lNodeIds.length === 0) {
    const emptyMatch: DpoMatch = Object.freeze({
      nodeMap: new Map<string, string>(),
      edgeMap: new Map<string, string>(),
    })
    if (rule.guard !== undefined && !rule.guard(emptyMatch, host)) {
      return Object.freeze([])
    }
    return Object.freeze([emptyMatch])
  }

  // Precompute host degrees by edge type for sound necessary-condition pruning
  const hostOutByType = new Map<string, Map<string, number>>()
  const hostInByType = new Map<string, Map<string, number>>()
  const hostEdgesByEndpoints = new Map<string, GraphEdge[]>()
  for (const hEdgeId of [...host.edges.keys()].sort(compareStrings)) {
    const e = host.edges.get(hEdgeId)!
    let om = hostOutByType.get(e.src)
    if (om === undefined) {
      om = new Map<string, number>()
      hostOutByType.set(e.src, om)
    }
    om.set(e.type, (om.get(e.type) ?? 0) + 1)

    let im = hostInByType.get(e.dst)
    if (im === undefined) {
      im = new Map<string, number>()
      hostInByType.set(e.dst, im)
    }
    im.set(e.type, (im.get(e.type) ?? 0) + 1)

    const epKey = `${encodeString(e.src)}->${encodeString(e.dst)}:${encodeString(e.type)}`
    let epList = hostEdgesByEndpoints.get(epKey)
    if (epList === undefined) {
      epList = []
      hostEdgesByEndpoints.set(epKey, epList)
    }
    epList.push(e)
  }

  const lhsOutByType = new Map<string, Map<string, number>>()
  const lhsInByType = new Map<string, Map<string, number>>()
  for (const lEdgeId of lEdgeIds) {
    const e = rule.lhs.edges.get(lEdgeId)!
    let om = lhsOutByType.get(e.src)
    if (om === undefined) {
      om = new Map<string, number>()
      lhsOutByType.set(e.src, om)
    }
    om.set(e.type, (om.get(e.type) ?? 0) + 1)

    let im = lhsInByType.get(e.dst)
    if (im === undefined) {
      im = new Map<string, number>()
      lhsInByType.set(e.dst, im)
    }
    im.set(e.type, (im.get(e.type) ?? 0) + 1)
  }

  const hostNodeIds = [...host.nodes.keys()].sort(compareStrings)
  const candidatesByLNode = new Map<string, readonly string[]>()
  for (const lId of lNodeIds) {
    const lNode = rule.lhs.nodes.get(lId)!
    const reqOut = lhsOutByType.get(lId)
    const reqIn = lhsInByType.get(lId)
    const cands: string[] = []
    for (const hId of hostNodeIds) {
      const hNode = host.nodes.get(hId)!
      if (hNode.type !== lNode.type) {
        continue
      }
      if (!patternAttrMatchesHost(lNode.attrs, hNode.attrs)) {
        continue
      }
      let degOk = true
      if (reqOut !== undefined) {
        const hOut = hostOutByType.get(hId)
        for (const [et, count] of reqOut.entries()) {
          if ((hOut?.get(et) ?? 0) < count) {
            degOk = false
            break
          }
        }
      }
      if (!degOk) {
        continue
      }
      if (reqIn !== undefined) {
        const hIn = hostInByType.get(hId)
        for (const [et, count] of reqIn.entries()) {
          if ((hIn?.get(et) ?? 0) < count) {
            degOk = false
            break
          }
        }
      }
      if (degOk) {
        cands.push(hId)
      }
    }
    if (cands.length === 0) {
      return Object.freeze([])
    }
    candidatesByLNode.set(lId, Object.freeze(cands))
  }

  // Precompute LHS edges triggered as soon as each LHS node index is bound
  const nodeIndex = new Map<string, number>()
  for (let i = 0; i < lNodeIds.length; i += 1) {
    nodeIndex.set(lNodeIds[i]!, i)
  }
  const edgesCheckedAtNode: GraphEdge[][] = Array.from({ length: lNodeIds.length }, () => [])
  for (const lEdgeId of lEdgeIds) {
    const e = rule.lhs.edges.get(lEdgeId)!
    const sIdx = nodeIndex.get(e.src)!
    const dIdx = nodeIndex.get(e.dst)!
    const trigger = sIdx > dIdx ? sIdx : dIdx
    edgesCheckedAtNode[trigger]!.push(e)
  }

  const results: DpoMatch[] = []
  const nodeMap = new Map<string, string>()
  const usedHostNodes = new Set<string>()
  const edgeMap = new Map<string, string>()
  const usedHostEdges = new Set<string>()

  const matchEdgesRecursive = (edgeIdx: number): void => {
    if (limit > 0 && results.length >= limit) {
      return
    }
    if (edgeIdx === lEdgeIds.length) {
      const candidate: DpoMatch = Object.freeze({
        nodeMap: new Map(nodeMap),
        edgeMap: new Map(edgeMap),
      })
      if (rule.guard === undefined || rule.guard(candidate, host)) {
        results.push(candidate)
      }
      return
    }
    const lEdgeId = lEdgeIds[edgeIdx]!
    const lEdge = rule.lhs.edges.get(lEdgeId)!
    const hSrc = nodeMap.get(lEdge.src)!
    const hDst = nodeMap.get(lEdge.dst)!
    const epKey = `${encodeString(hSrc)}->${encodeString(hDst)}:${encodeString(lEdge.type)}`
    const hostCandidates = hostEdgesByEndpoints.get(epKey) ?? []
    for (const hEdge of hostCandidates) {
      if (usedHostEdges.has(hEdge.id)) {
        continue
      }
      if (!patternAttrMatchesHost(lEdge.attrs, hEdge.attrs)) {
        continue
      }
      edgeMap.set(lEdgeId, hEdge.id)
      usedHostEdges.add(hEdge.id)
      matchEdgesRecursive(edgeIdx + 1)
      usedHostEdges.delete(hEdge.id)
      edgeMap.delete(lEdgeId)
      if (limit > 0 && results.length >= limit) {
        return
      }
    }
  }

  const matchNodesRecursive = (idx: number): void => {
    if (limit > 0 && results.length >= limit) {
      return
    }
    if (idx === lNodeIds.length) {
      matchEdgesRecursive(0)
      return
    }
    const lId = lNodeIds[idx]!
    const cands = candidatesByLNode.get(lId)!
    const checkEdges = edgesCheckedAtNode[idx]!
    for (const hId of cands) {
      if (usedHostNodes.has(hId)) {
        continue
      }
      nodeMap.set(lId, hId)
      usedHostNodes.add(hId)

      // Fast edge feasibility check for every LHS edge now having both endpoints bound
      let feasible = true
      for (const lEdge of checkEdges) {
        const hSrc = nodeMap.get(lEdge.src)!
        const hDst = nodeMap.get(lEdge.dst)!
        const epKey = `${encodeString(hSrc)}->${encodeString(hDst)}:${encodeString(lEdge.type)}`
        const hostCandidates = hostEdgesByEndpoints.get(epKey)
        if (hostCandidates === undefined || hostCandidates.length === 0) {
          feasible = false
          break
        }
        let hasOne = false
        for (const hEdge of hostCandidates) {
          if (patternAttrMatchesHost(lEdge.attrs, hEdge.attrs)) {
            hasOne = true
            break
          }
        }
        if (!hasOne) {
          feasible = false
          break
        }
      }

      if (feasible) {
        matchNodesRecursive(idx + 1)
      }

      usedHostNodes.delete(hId)
      nodeMap.delete(lId)
      if (limit > 0 && results.length >= limit) {
        return
      }
    }
  }

  matchNodesRecursive(0)
  return Object.freeze(results)
}

/**
 * Returns deterministic injective matches that also satisfy the strict DPO gluing condition.
 */
export function findApplicableDpoMatches(
  host: TypedGraph,
  rule: DpoRule,
  maxMatches?: number,
): readonly DpoMatch[] {
  const all = findDpoMatches(host, rule)
  const out: DpoMatch[] = []
  for (const m of all) {
    if (checkDpoGluingCondition(host, rule, m).satisfied) {
      out.push(m)
      if (maxMatches !== undefined && maxMatches >= 0 && out.length >= maxMatches) {
        break
      }
    }
  }
  return Object.freeze(out)
}

export type DpoApplyResult =
  | {
      readonly applied: true
      readonly result: TypedGraph
      readonly complement: TypedGraph
      readonly createdNodeMap: ReadonlyMap<string, string>
      readonly createdEdgeMap: ReadonlyMap<string, string>
      readonly preservedNodeMap: ReadonlyMap<string, string>
      readonly preservedEdgeMap: ReadonlyMap<string, string>
      readonly deletedHostNodes: readonly string[]
      readonly deletedHostEdges: readonly string[]
    }
  | {
      readonly applied: false
      readonly reason: string
      readonly gluing: GluingConditionResult
    }

function allocateFreshId(prefix: string, used: Set<string>): string {
  let idx = 0n
  while (true) {
    const candidate = `${prefix}#${idx.toString()}`
    if (!used.has(candidate)) {
      used.add(candidate)
      return candidate
    }
    idx += 1n
  }
}

function mergePreservedAttrs(hostAttrs: GraphAttrMap, rhsAttrs: GraphAttrMap): GraphAttrMap {
  const merged: Record<string, GraphAttrValue> = {}
  for (const key of Object.keys(hostAttrs)) {
    const val = hostAttrs[key]
    if (val !== undefined) {
      merged[key] = val
    }
  }
  for (const key of Object.keys(rhsAttrs)) {
    const val = rhsAttrs[key]
    if (val !== undefined && val !== ATTR_WILDCARD) {
      merged[key] = val
    }
  }
  return freezeAttrs(merged)
}

function extractConcreteAttrs(rhsAttrs: GraphAttrMap): GraphAttrMap {
  const out: Record<string, GraphAttrValue> = {}
  for (const key of Object.keys(rhsAttrs)) {
    const val = rhsAttrs[key]
    if (val !== undefined && val !== ATTR_WILDCARD) {
      out[key] = val
    }
  }
  return freezeAttrs(out)
}

/**
 * Exact Double-Pushout (DPO) rewrite execution:
 * 1. Validates rule homomorphisms `K -> L` and `K -> R`.
 * 2. Verifies strict gluing condition (morphism, identification, dangling edges).
 * 3. Constructs exact Pushout Complement `D = G \ m(L \ K)`.
 * 4. Constructs exact Pushout `H = D +_K R` with deterministic collision-free fresh IDs.
 */
export function applyDpoRule(
  host: TypedGraph,
  rule: DpoRule,
  match: DpoMatch,
): DpoApplyResult {
  const ruleValidation = validateDpoRule(rule)
  if (!ruleValidation.valid) {
    const emptyGluing: GluingConditionResult = Object.freeze({
      satisfied: false,
      danglingEdges: Object.freeze([]),
      identificationViolations: Object.freeze([]),
      morphismViolations: ruleValidation.errors,
    })
    return Object.freeze({
      applied: false,
      reason: `invalid_rule: ${ruleValidation.errors.join('; ')}`,
      gluing: emptyGluing,
    })
  }

  const gluing = checkDpoGluingCondition(host, rule, match)
  if (!gluing.satisfied) {
    return Object.freeze({
      applied: false,
      reason: 'gluing_condition_violated',
      gluing,
    })
  }

  if (rule.guard !== undefined && !rule.guard(match, host)) {
    return Object.freeze({
      applied: false,
      reason: 'guard_rejected',
      gluing,
    })
  }

  // Preserved sets in L and R
  const preservedLhsNodes = new Set<string>()
  const preservedRhsNodeToHost = new Map<string, string>()
  for (const kNodeId of [...rule.interfaceGraph.nodes.keys()].sort(compareStrings)) {
    const lId = rule.lhsInclusion.get(kNodeId)!
    const rId = rule.rhsInclusion.get(kNodeId)!
    preservedLhsNodes.add(lId)
    preservedRhsNodeToHost.set(rId, match.nodeMap.get(lId)!)
  }

  const preservedLhsEdges = new Set<string>()
  const preservedRhsEdgeToHost = new Map<string, string>()
  for (const kEdgeId of [...rule.interfaceGraph.edges.keys()].sort(compareStrings)) {
    const lId = resolveLhsEdgeTarget(rule, kEdgeId)!
    const rId = resolveRhsEdgeTarget(rule, kEdgeId)!
    preservedLhsEdges.add(lId)
    preservedRhsEdgeToHost.set(rId, match.edgeMap.get(lId)!)
  }

  const deletedHostNodeSet = new Set<string>()
  for (const lId of [...rule.lhs.nodes.keys()].sort(compareStrings)) {
    if (!preservedLhsNodes.has(lId)) {
      deletedHostNodeSet.add(match.nodeMap.get(lId)!)
    }
  }
  const deletedHostEdgeSet = new Set<string>()
  for (const lId of [...rule.lhs.edges.keys()].sort(compareStrings)) {
    if (!preservedLhsEdges.has(lId)) {
      deletedHostEdgeSet.add(match.edgeMap.get(lId)!)
    }
  }

  // Step 1: Pushout Complement D = G \ m(L \ K)
  const dNodes: GraphNode[] = []
  for (const hNode of host.nodes.values()) {
    if (!deletedHostNodeSet.has(hNode.id)) {
      dNodes.push(hNode)
    }
  }
  const dEdges: GraphEdge[] = []
  for (const hEdge of host.edges.values()) {
    if (!deletedHostEdgeSet.has(hEdge.id)) {
      dEdges.push(hEdge)
    }
  }
  const complement = makeTypedGraph(dNodes, dEdges)

  // Step 2: Pushout H = D +_K R
  const usedNodeIds = new Set<string>(host.nodes.keys())
  const usedEdgeIds = new Set<string>(host.edges.keys())
  const matchTag = [...match.nodeMap.keys()]
    .sort(compareStrings)
    .map(k => match.nodeMap.get(k)!)
    .join('_')
  const scopeTag = matchTag.length > 0 ? `${rule.name}_${matchTag}` : rule.name

  const createdNodeMap = new Map<string, string>()
  const createdEdgeMap = new Map<string, string>()

  const hNodeMap = new Map<string, GraphNode>()
  for (const dNode of complement.nodes.values()) {
    hNodeMap.set(dNode.id, dNode)
  }

  // Apply preserved RHS node attribute updates and allocate created RHS nodes
  for (const rNodeId of [...rule.rhs.nodes.keys()].sort(compareStrings)) {
    const rNode = rule.rhs.nodes.get(rNodeId)!
    const existingHostId = preservedRhsNodeToHost.get(rNodeId)
    if (existingHostId !== undefined) {
      const existingNode = hNodeMap.get(existingHostId)!
      hNodeMap.set(
        existingHostId,
        Object.freeze({
          id: existingHostId,
          type: existingNode.type,
          attrs: mergePreservedAttrs(existingNode.attrs, rNode.attrs),
        }),
      )
    } else {
      const freshId = allocateFreshId(`n_${scopeTag}_${rNodeId}`, usedNodeIds)
      createdNodeMap.set(rNodeId, freshId)
      hNodeMap.set(
        freshId,
        Object.freeze({
          id: freshId,
          type: rNode.type,
          attrs: extractConcreteAttrs(rNode.attrs),
        }),
      )
    }
  }

  const resolveRhsNode = (rNodeId: string): string => {
    const id = preservedRhsNodeToHost.get(rNodeId) ?? createdNodeMap.get(rNodeId)
    if (id === undefined) {
      throw new Error(`Internal DPO error: unresolved RHS node '${rNodeId}'`)
    }
    return id
  }

  const hEdgeMap = new Map<string, GraphEdge>()
  for (const dEdge of complement.edges.values()) {
    hEdgeMap.set(dEdge.id, dEdge)
  }

  for (const rEdgeId of [...rule.rhs.edges.keys()].sort(compareStrings)) {
    const rEdge = rule.rhs.edges.get(rEdgeId)!
    const existingHostId = preservedRhsEdgeToHost.get(rEdgeId)
    if (existingHostId !== undefined) {
      const existingEdge = hEdgeMap.get(existingHostId)!
      hEdgeMap.set(
        existingHostId,
        Object.freeze({
          id: existingHostId,
          type: existingEdge.type,
          src: existingEdge.src,
          dst: existingEdge.dst,
          attrs: mergePreservedAttrs(existingEdge.attrs, rEdge.attrs),
        }),
      )
    } else {
      const freshId = allocateFreshId(`e_${scopeTag}_${rEdgeId}`, usedEdgeIds)
      createdEdgeMap.set(rEdgeId, freshId)
      hEdgeMap.set(
        freshId,
        Object.freeze({
          id: freshId,
          type: rEdge.type,
          src: resolveRhsNode(rEdge.src),
          dst: resolveRhsNode(rEdge.dst),
          attrs: extractConcreteAttrs(rEdge.attrs),
        }),
      )
    }
  }

  // Optional deterministic dynamic attribute update hook
  if (rule.attrUpdate !== undefined) {
    const updates = rule.attrUpdate(host, match, createdNodeMap, createdEdgeMap)
    if (updates.nodeAttrs !== undefined) {
      for (const [targetId, extraAttrs] of updates.nodeAttrs.entries()) {
        const hostId =
          preservedRhsNodeToHost.get(targetId) ?? createdNodeMap.get(targetId) ?? targetId
        const existing = hNodeMap.get(hostId)
        if (existing === undefined) {
          throw new Error(
            `attrUpdate referenced unknown node '${targetId}' (resolved '${hostId}')`,
          )
        }
        hNodeMap.set(
          hostId,
          Object.freeze({
            id: existing.id,
            type: existing.type,
            attrs: mergePreservedAttrs(existing.attrs, extraAttrs),
          }),
        )
      }
    }
    if (updates.edgeAttrs !== undefined) {
      for (const [targetId, extraAttrs] of updates.edgeAttrs.entries()) {
        const hostId =
          preservedRhsEdgeToHost.get(targetId) ?? createdEdgeMap.get(targetId) ?? targetId
        const existing = hEdgeMap.get(hostId)
        if (existing === undefined) {
          throw new Error(
            `attrUpdate referenced unknown edge '${targetId}' (resolved '${hostId}')`,
          )
        }
        hEdgeMap.set(
          hostId,
          Object.freeze({
            id: existing.id,
            type: existing.type,
            src: existing.src,
            dst: existing.dst,
            attrs: mergePreservedAttrs(existing.attrs, extraAttrs),
          }),
        )
      }
    }
  }

  const result = makeTypedGraph([...hNodeMap.values()], [...hEdgeMap.values()])

  return Object.freeze({
    applied: true,
    result,
    complement,
    createdNodeMap,
    createdEdgeMap,
    preservedNodeMap: preservedRhsNodeToHost,
    preservedEdgeMap: preservedRhsEdgeToHost,
    deletedHostNodes: Object.freeze([...deletedHostNodeSet].sort(compareStrings)),
    deletedHostEdges: Object.freeze([...deletedHostEdgeSet].sort(compareStrings)),
  })
}

export interface ParallelIndependenceResult {
  readonly independent: boolean
  readonly sharedDeletedNodes: readonly string[]
  readonly sharedDeletedEdges: readonly string[]
  readonly attributeConflicts: readonly string[]
}

function collectRuleMatchAttrFootprint(
  host: TypedGraph,
  rule: DpoRule,
  match: DpoMatch,
): {
  readonly readAttrKeys: ReadonlySet<string>
  readonly writeAttrKeys: ReadonlySet<string>
} {
  const readAttrKeys = new Set<string>()
  const writeAttrKeys = new Set<string>()

  for (const [lNodeId, hNodeId] of match.nodeMap.entries()) {
    const lNode = rule.lhs.nodes.get(lNodeId)
    if (lNode !== undefined) {
      for (const key of Object.keys(lNode.attrs)) {
        readAttrKeys.add(`node:${hNodeId}.${key}`)
      }
    }
  }
  for (const [lEdgeId, hEdgeId] of match.edgeMap.entries()) {
    const lEdge = rule.lhs.edges.get(lEdgeId)
    if (lEdge !== undefined) {
      for (const key of Object.keys(lEdge.attrs)) {
        readAttrKeys.add(`edge:${hEdgeId}.${key}`)
      }
    }
  }

  // Static RHS concrete attribute writes on preserved K elements
  for (const kNodeId of rule.interfaceGraph.nodes.keys()) {
    const lId = rule.lhsInclusion.get(kNodeId)
    const rId = rule.rhsInclusion.get(kNodeId)
    if (lId === undefined || rId === undefined) {
      continue
    }
    const hId = match.nodeMap.get(lId)
    const rNode = rule.rhs.nodes.get(rId)
    const hNode = hId !== undefined ? host.nodes.get(hId) : undefined
    if (hId !== undefined && rNode !== undefined && hNode !== undefined) {
      for (const key of Object.keys(rNode.attrs)) {
        const val = rNode.attrs[key]!
        if (val !== ATTR_WILDCARD && hNode.attrs[key] !== val) {
          writeAttrKeys.add(`node:${hId}.${key}`)
        }
      }
    }
  }
  for (const kEdgeId of rule.interfaceGraph.edges.keys()) {
    const lId = resolveLhsEdgeTarget(rule, kEdgeId)
    const rId = resolveRhsEdgeTarget(rule, kEdgeId)
    if (lId === undefined || rId === undefined) {
      continue
    }
    const hId = match.edgeMap.get(lId)
    const rEdge = rule.rhs.edges.get(rId)
    const hEdge = hId !== undefined ? host.edges.get(hId) : undefined
    if (hId !== undefined && rEdge !== undefined && hEdge !== undefined) {
      for (const key of Object.keys(rEdge.attrs)) {
        const val = rEdge.attrs[key]!
        if (val !== ATTR_WILDCARD && hEdge.attrs[key] !== val) {
          writeAttrKeys.add(`edge:${hId}.${key}`)
        }
      }
    }
  }

  // If dynamic attrUpdate exists, compute exact diff on host via dry application
  if (rule.attrUpdate !== undefined) {
    const dry = applyDpoRule(host, rule, match)
    if (dry.applied) {
      for (const [hId, before] of host.nodes.entries()) {
        const after = dry.result.nodes.get(hId)
        if (after === undefined) {
          continue
        }
        const allKeys = new Set([...Object.keys(before.attrs), ...Object.keys(after.attrs)])
        for (const key of allKeys) {
          if (before.attrs[key] !== after.attrs[key]) {
            writeAttrKeys.add(`node:${hId}.${key}`)
          }
        }
      }
      for (const [hId, before] of host.edges.entries()) {
        const after = dry.result.edges.get(hId)
        if (after === undefined) {
          continue
        }
        const allKeys = new Set([...Object.keys(before.attrs), ...Object.keys(after.attrs)])
        for (const key of allKeys) {
          if (before.attrs[key] !== after.attrs[key]) {
            writeAttrKeys.add(`edge:${hId}.${key}`)
          }
        }
      }
    }
  }

  return { readAttrKeys, writeAttrKeys }
}

/**
 * Exact Adhesive DPO Parallel Independence checker:
 *   `m1(L1) n m2(L2) subseteq m1(K1) n m2(K2)` (for both nodes and edges)
 *   AND no conflicting attribute read/write on shared preserved elements.
 */
export function checkParallelIndependence(
  host: TypedGraph,
  r1: DpoRule,
  m1: DpoMatch,
  r2: DpoRule,
  m2: DpoMatch,
): ParallelIndependenceResult {
  const m1Nodes = new Set<string>(m1.nodeMap.values())
  const m2Nodes = new Set<string>(m2.nodeMap.values())
  const k1Nodes = new Set<string>()
  for (const kId of r1.interfaceGraph.nodes.keys()) {
    const lId = r1.lhsInclusion.get(kId)
    const hId = lId !== undefined ? m1.nodeMap.get(lId) : undefined
    if (hId !== undefined) {
      k1Nodes.add(hId)
    }
  }
  const k2Nodes = new Set<string>()
  for (const kId of r2.interfaceGraph.nodes.keys()) {
    const lId = r2.lhsInclusion.get(kId)
    const hId = lId !== undefined ? m2.nodeMap.get(lId) : undefined
    if (hId !== undefined) {
      k2Nodes.add(hId)
    }
  }

  const sharedDeletedNodes: string[] = []
  for (const hNode of [...m1Nodes].sort(compareStrings)) {
    if (m2Nodes.has(hNode) && (!k1Nodes.has(hNode) || !k2Nodes.has(hNode))) {
      sharedDeletedNodes.push(hNode)
    }
  }

  const m1Edges = new Set<string>(m1.edgeMap.values())
  const m2Edges = new Set<string>(m2.edgeMap.values())
  const k1Edges = new Set<string>()
  for (const kId of r1.interfaceGraph.edges.keys()) {
    const lId = resolveLhsEdgeTarget(r1, kId)
    const hId = lId !== undefined ? m1.edgeMap.get(lId) : undefined
    if (hId !== undefined) {
      k1Edges.add(hId)
    }
  }
  const k2Edges = new Set<string>()
  for (const kId of r2.interfaceGraph.edges.keys()) {
    const lId = resolveLhsEdgeTarget(r2, kId)
    const hId = lId !== undefined ? m2.edgeMap.get(lId) : undefined
    if (hId !== undefined) {
      k2Edges.add(hId)
    }
  }

  const sharedDeletedEdges: string[] = []
  for (const hEdge of [...m1Edges].sort(compareStrings)) {
    if (m2Edges.has(hEdge) && (!k1Edges.has(hEdge) || !k2Edges.has(hEdge))) {
      sharedDeletedEdges.push(hEdge)
    }
  }

  const fp1 = collectRuleMatchAttrFootprint(host, r1, m1)
  const fp2 = collectRuleMatchAttrFootprint(host, r2, m2)
  const attrConflictSet = new Set<string>()
  for (const w1 of fp1.writeAttrKeys) {
    if (fp2.readAttrKeys.has(w1) || fp2.writeAttrKeys.has(w1)) {
      attrConflictSet.add(w1)
    }
  }
  for (const w2 of fp2.writeAttrKeys) {
    if (fp1.readAttrKeys.has(w2) || fp1.writeAttrKeys.has(w2)) {
      attrConflictSet.add(w2)
    }
  }
  const attributeConflicts = [...attrConflictSet].sort(compareStrings)

  return Object.freeze({
    independent:
      sharedDeletedNodes.length === 0 &&
      sharedDeletedEdges.length === 0 &&
      attributeConflicts.length === 0,
    sharedDeletedNodes: Object.freeze(sharedDeletedNodes),
    sharedDeletedEdges: Object.freeze(sharedDeletedEdges),
    attributeConflicts: Object.freeze(attributeConflicts),
  })
}

export interface IndependentCompositionsResult {
  readonly independence: ParallelIndependenceResult
  readonly order12Applied: boolean
  readonly order21Applied: boolean
  readonly graph12: TypedGraph | null
  readonly graph21: TypedGraph | null
  readonly isomorphic: boolean
  readonly reason?: string
}

/**
 * Executable verification of the Local Church-Rosser Theorem for DPO rewriting:
 * computes both sequential compositions `r2(r1(G))` and `r1(r2(G))` and checks
 * exact isomorphism (`areGraphsIsomorphic`).
 */
export function computeIndependentCompositions(
  host: TypedGraph,
  r1: DpoRule,
  m1: DpoMatch,
  r2: DpoRule,
  m2: DpoMatch,
): IndependentCompositionsResult {
  const independence = checkParallelIndependence(host, r1, m1, r2, m2)

  let graph12: TypedGraph | null = null
  let order12Applied = false
  const step1 = applyDpoRule(host, r1, m1)
  if (step1.applied) {
    const step12 = applyDpoRule(step1.result, r2, m2)
    if (step12.applied) {
      order12Applied = true
      graph12 = step12.result
    }
  }

  let graph21: TypedGraph | null = null
  let order21Applied = false
  const step2 = applyDpoRule(host, r2, m2)
  if (step2.applied) {
    const step21 = applyDpoRule(step2.result, r1, m1)
    if (step21.applied) {
      order21Applied = true
      graph21 = step21.result
    }
  }

  const isomorphic =
    graph12 !== null && graph21 !== null && areGraphsIsomorphic(graph12, graph21)

  let reason: string | undefined
  if (!independence.independent) {
    reason = 'not_parallel_independent'
  } else if (!order12Applied || !order21Applied) {
    reason = 'sequential_composition_failed'
  } else if (!isomorphic) {
    reason = 'compositions_not_isomorphic'
  }

  return Object.freeze({
    independence,
    order12Applied,
    order21Applied,
    graph12,
    graph21,
    isomorphic,
    reason,
  })
}

// ---------------------------------------------------------------------------
// 4. Partial-Order `(W, D)` Execution Plans & Symmetry-Reduced DPO Planner
// ---------------------------------------------------------------------------

export interface DpoTraceEntry {
  readonly rule: DpoRule
  readonly match: DpoMatch
}

export interface PlanStep {
  readonly id: number
  readonly rule: DpoRule
  readonly match: DpoMatch
  readonly cost: DiscreteCost
  readonly readsNodes: readonly string[]
  readonly deletesNodes: readonly string[]
  readonly createsNodes: readonly string[]
  readonly readsEdges: readonly string[]
  readonly deletesEdges: readonly string[]
  readonly createsEdges: readonly string[]
  readonly readAttrKeys: readonly string[]
  readonly writeAttrKeys: readonly string[]
  readonly expectedCreatedNodeMap: ReadonlyMap<string, string>
  readonly expectedCreatedEdgeMap: ReadonlyMap<string, string>
}

export interface CausalEdge {
  readonly from: number
  readonly to: number
}

export interface PartialOrderPlan {
  readonly steps: readonly PlanStep[]
  readonly predecessors: ReadonlyMap<number, readonly number[]>
  readonly successors: ReadonlyMap<number, readonly number[]>
  readonly causalEdges: readonly CausalEdge[]
}

function setsIntersect(a: readonly string[], b: ReadonlySet<string>): boolean {
  for (const x of a) {
    if (b.has(x)) {
      return true
    }
  }
  return false
}

/**
 * Converts a valid sequential DPO rewrite trace into its exact minimal causal
 * partial-order DAG `Π = (A, ≺)` (transitive-reduced Hasse diagram).
 */
export function derivePartialOrderFromTrace(
  initialGraph: TypedGraph,
  trace: readonly DpoTraceEntry[],
): { readonly plan: PartialOrderPlan; readonly finalGraph: TypedGraph } {
  const steps: PlanStep[] = []
  let current = initialGraph

  for (let i = 0; i < trace.length; i += 1) {
    const entry = trace[i]!
    const applied = applyDpoRule(current, entry.rule, entry.match)
    if (!applied.applied) {
      throw new Error(
        `Invalid trace at step ${i} (rule '${entry.rule.name}'): ${applied.reason}`,
      )
    }

    const readsNodes = sortedUniqueStrings([...entry.match.nodeMap.values()])
    const readsEdges = sortedUniqueStrings([...entry.match.edgeMap.values()])
    const createsNodes = sortedUniqueStrings([...applied.createdNodeMap.values()])
    const createsEdges = sortedUniqueStrings([...applied.createdEdgeMap.values()])

    // Also include endpoints of deleted/created edges as touched nodes so dangling-edge
    // dependencies are strictly captured even if an endpoint was matched only via edge!
    const touchedEndpointNodes = new Set<string>(readsNodes)
    for (const delEdgeId of applied.deletedHostEdges) {
      const e = current.edges.get(delEdgeId)
      if (e !== undefined) {
        touchedEndpointNodes.add(e.src)
        touchedEndpointNodes.add(e.dst)
      }
    }
    for (const crEdgeId of createsEdges) {
      const e = applied.result.edges.get(crEdgeId)
      if (e !== undefined) {
        touchedEndpointNodes.add(e.src)
        touchedEndpointNodes.add(e.dst)
      }
    }

    const attrFp = collectRuleMatchAttrFootprint(current, entry.rule, entry.match)

    steps.push(
      Object.freeze({
        id: i,
        rule: entry.rule,
        match: entry.match,
        cost: entry.rule.cost,
        readsNodes: sortedUniqueStrings([...touchedEndpointNodes]),
        deletesNodes: applied.deletedHostNodes,
        createsNodes,
        readsEdges,
        deletesEdges: applied.deletedHostEdges,
        createsEdges,
        readAttrKeys: sortedUniqueStrings([...attrFp.readAttrKeys]),
        writeAttrKeys: sortedUniqueStrings([...attrFp.writeAttrKeys]),
        expectedCreatedNodeMap: applied.createdNodeMap,
        expectedCreatedEdgeMap: applied.createdEdgeMap,
      }),
    )
    current = applied.result
  }

  const n = steps.length
  const rawSucc: Set<number>[] = Array.from({ length: n }, () => new Set<number>())

  for (let i = 0; i < n; i += 1) {
    const si = steps[i]!
    const siCreatesNodes = new Set<string>(si.createsNodes)
    const siCreatesEdges = new Set<string>(si.createsEdges)
    const siDeletesNodes = new Set<string>(si.deletesNodes)
    const siDeletesEdges = new Set<string>(si.deletesEdges)
    const siReadsNodes = new Set<string>(si.readsNodes)
    const siReadsEdges = new Set<string>(si.readsEdges)
    const siReadsAttrs = new Set<string>(si.readAttrKeys)
    const siWritesAttrs = new Set<string>(si.writeAttrKeys)
    const siHasOpaqueGuard = si.rule.guard !== undefined

    for (let j = i + 1; j < n; j += 1) {
      const sj = steps[j]!
      const sjHasOpaqueGuard = sj.rule.guard !== undefined

      let dependent = false
      // Guard barrier when opaque host-level guards are present
      if (siHasOpaqueGuard || sjHasOpaqueGuard) {
        dependent = true
      }
      // Create -> Use (RAW) on nodes or edges
      if (
        !dependent &&
        (setsIntersect(sj.readsNodes, siCreatesNodes) ||
          setsIntersect(sj.deletesNodes, siCreatesNodes) ||
          setsIntersect(sj.readsEdges, siCreatesEdges) ||
          setsIntersect(sj.deletesEdges, siCreatesEdges))
      ) {
        dependent = true
      }
      // Use -> Delete (WAR) on nodes or edges (includes dangling-edge safety)
      if (
        !dependent &&
        (setsIntersect(sj.deletesNodes, siReadsNodes) ||
          setsIntersect(sj.deletesEdges, siReadsEdges))
      ) {
        dependent = true
      }
      // Delete -> Any touch
      if (
        !dependent &&
        (setsIntersect(sj.readsNodes, siDeletesNodes) ||
          setsIntersect(sj.deletesNodes, siDeletesNodes) ||
          setsIntersect(sj.readsEdges, siDeletesEdges) ||
          setsIntersect(sj.deletesEdges, siDeletesEdges))
      ) {
        dependent = true
      }
      // Attribute RAW / WAR / WAW
      if (
        !dependent &&
        (setsIntersect(sj.readAttrKeys, siWritesAttrs) ||
          setsIntersect(sj.writeAttrKeys, siWritesAttrs) ||
          setsIntersect(sj.writeAttrKeys, siReadsAttrs))
      ) {
        dependent = true
      }

      if (dependent) {
        rawSucc[i]!.add(j)
      }
    }
  }

  // Exact reachability matrix on the topological order 0..n-1
  const reach: Set<number>[] = Array.from({ length: n }, () => new Set<number>())
  for (let i = n - 1; i >= 0; i -= 1) {
    const rSet = reach[i]!
    for (const j of rawSucc[i]!) {
      rSet.add(j)
      for (const k of reach[j]!) {
        rSet.add(k)
      }
    }
  }

  // Transitive reduction (exact minimal Hasse diagram)
  const predecessors = new Map<number, number[]>()
  const successors = new Map<number, number[]>()
  const causalEdges: CausalEdge[] = []
  for (let i = 0; i < n; i += 1) {
    predecessors.set(i, [])
    successors.set(i, [])
  }

  for (let i = 0; i < n; i += 1) {
    const directTargets = [...rawSucc[i]!].sort((a, b) => a - b)
    for (const j of directTargets) {
      let redundant = false
      for (const mid of directTargets) {
        if (mid !== j && reach[mid]!.has(j)) {
          redundant = true
          break
        }
      }
      if (!redundant) {
        successors.get(i)!.push(j)
        predecessors.get(j)!.push(i)
        causalEdges.push(Object.freeze({ from: i, to: j }))
      }
    }
  }

  const frozenPreds = new Map<number, readonly number[]>()
  const frozenSuccs = new Map<number, readonly number[]>()
  for (let i = 0; i < n; i += 1) {
    frozenPreds.set(i, Object.freeze(predecessors.get(i)!.sort((a, b) => a - b)))
    frozenSuccs.set(i, Object.freeze(successors.get(i)!.sort((a, b) => a - b)))
  }

  return Object.freeze({
    plan: Object.freeze({
      steps: Object.freeze(steps),
      predecessors: frozenPreds,
      successors: frozenSuccs,
      causalEdges: Object.freeze(causalEdges),
    }),
    finalGraph: current,
  })
}

function computeTopologicalOrder(
  plan: PartialOrderPlan,
  pickLargest: boolean,
): readonly number[] {
  const inDegree = new Map<number, number>()
  const stepById = new Map<number, PlanStep>()
  for (const step of plan.steps) {
    stepById.set(step.id, step)
    inDegree.set(step.id, (plan.predecessors.get(step.id) ?? []).length)
  }

  const heap = new BinaryMinHeap<number>((a, b) => (pickLargest ? b - a : a - b))
  for (const step of plan.steps) {
    if ((inDegree.get(step.id) ?? 0) === 0) {
      heap.push(step.id)
    }
  }

  const order: number[] = []
  while (!heap.isEmpty()) {
    const u = heap.pop()!
    order.push(u)
    for (const v of plan.successors.get(u) ?? []) {
      const nextDeg = (inDegree.get(v) ?? 0) - 1
      inDegree.set(v, nextDeg)
      if (nextDeg === 0) {
        heap.push(v)
      }
    }
  }

  if (order.length !== plan.steps.length) {
    throw new Error(
      `PartialOrderPlan contains a causal cycle (sorted ${order.length} of ${plan.steps.length} steps)`,
    )
  }

  return Object.freeze(order)
}

export interface WorkAndDepthResult {
  readonly totalWork: DiscreteCost
  readonly criticalPathDepth: DiscreteCost
  readonly criticalPath: readonly number[]
  readonly stepFinishCost: ReadonlyMap<number, DiscreteCost>
  readonly parallelismFactorNumerator: bigint
  readonly parallelismFactorDenominator: bigint
  readonly depthLeWork: boolean
}

/**
 * Computes exact integer Total Work `W(Π) = sum_{a in A} c(a)` and
 * Critical-Path Depth `D(Π) = max_{gamma in Paths(Π)} sum_{a in gamma} c(a)`
 * via longest-path DP over topological waves, verifying `D(Π) <= W(Π)`.
 */
export function computeWorkAndDepth(plan: PartialOrderPlan): WorkAndDepthResult {
  const topo = computeTopologicalOrder(plan, false)
  const stepById = new Map<number, PlanStep>()
  for (const step of plan.steps) {
    stepById.set(step.id, step)
  }

  let totalWork: DiscreteCost = ZERO_COST
  const finishCost = new Map<number, DiscreteCost>()
  const bestPred = new Map<number, number | null>()

  for (const u of topo) {
    const step = stepById.get(u)!
    totalWork = costAdd(totalWork, step.cost)

    let maxPredFinish: DiscreteCost = ZERO_COST
    let chosenPred: number | null = null
    for (const p of plan.predecessors.get(u) ?? []) {
      const pf = finishCost.get(p) ?? ZERO_COST
      if (chosenPred === null || costCmp(pf, maxPredFinish) > 0) {
        maxPredFinish = pf
        chosenPred = p
      }
    }
    finishCost.set(u, costAdd(maxPredFinish, step.cost))
    bestPred.set(u, chosenPred)
  }

  let criticalPathDepth: DiscreteCost = ZERO_COST
  let criticalEnd: number | null = null
  for (const u of topo) {
    const f = finishCost.get(u) ?? ZERO_COST
    if (criticalEnd === null || costCmp(f, criticalPathDepth) > 0) {
      criticalPathDepth = f
      criticalEnd = u
    }
  }

  const criticalPathRev: number[] = []
  let cursor = criticalEnd
  while (cursor !== null) {
    criticalPathRev.push(cursor)
    cursor = bestPred.get(cursor) ?? null
  }
  criticalPathRev.reverse()

  let num = 1n
  let den = 1n
  if (isFiniteCost(totalWork) && isFiniteCost(criticalPathDepth)) {
    if (criticalPathDepth.value > 0n) {
      num = totalWork.value
      den = criticalPathDepth.value
    } else {
      num = totalWork.value === 0n ? 1n : totalWork.value
      den = 1n
    }
  }

  return Object.freeze({
    totalWork,
    criticalPathDepth,
    criticalPath: Object.freeze(criticalPathRev),
    stepFinishCost: finishCost,
    parallelismFactorNumerator: num,
    parallelismFactorDenominator: den,
    depthLeWork: costLe(criticalPathDepth, totalWork),
  })
}

export interface ParallelWave {
  readonly waveIndex: number
  readonly stepIds: readonly number[]
  readonly waveWork: DiscreteCost
  readonly waveDepth: DiscreteCost
}

/**
 * Computes deterministic ASAP parallel execution waves for a `PartialOrderPlan`.
 * Every pair of steps in the same wave has zero causal dependency between them.
 */
export function computeParallelWaves(plan: PartialOrderPlan): readonly ParallelWave[] {
  const topo = computeTopologicalOrder(plan, false)
  const stepById = new Map<number, PlanStep>()
  for (const step of plan.steps) {
    stepById.set(step.id, step)
  }

  const waveOf = new Map<number, number>()
  let maxWave = -1
  for (const u of topo) {
    let w = 0
    for (const p of plan.predecessors.get(u) ?? []) {
      const pw = (waveOf.get(p) ?? 0) + 1
      if (pw > w) {
        w = pw
      }
    }
    waveOf.set(u, w)
    if (w > maxWave) {
      maxWave = w
    }
  }

  const buckets: number[][] = Array.from({ length: maxWave + 1 }, () => [])
  for (const u of topo) {
    buckets[waveOf.get(u)!]!.push(u)
  }

  const waves: ParallelWave[] = []
  for (let i = 0; i < buckets.length; i += 1) {
    const ids = buckets[i]!.sort((a, b) => a - b)
    let waveWork: DiscreteCost = ZERO_COST
    let waveDepth: DiscreteCost = ZERO_COST
    for (const id of ids) {
      const c = stepById.get(id)!.cost
      waveWork = costAdd(waveWork, c)
      waveDepth = costMax(waveDepth, c)
    }
    waves.push(
      Object.freeze({
        waveIndex: i,
        stepIds: Object.freeze(ids),
        waveWork,
        waveDepth,
      }),
    )
  }

  return Object.freeze(waves)
}

export type PlanExecutionMode = 'wave_parallel' | 'lexicographic_min' | 'lexicographic_max'

export interface PlanExecutionResult {
  readonly mode: PlanExecutionMode
  readonly executionOrder: readonly number[]
  readonly wavesExecuted: number
  readonly finalGraph: TypedGraph
  readonly totalWork: DiscreteCost
  readonly criticalPathDepth: DiscreteCost
}

function remapMatchIds(
  match: DpoMatch,
  nodeRemap: ReadonlyMap<string, string>,
  edgeRemap: ReadonlyMap<string, string>,
): DpoMatch {
  const newNodeMap = new Map<string, string>()
  for (const [lId, hId] of match.nodeMap.entries()) {
    newNodeMap.set(lId, nodeRemap.get(hId) ?? hId)
  }
  const newEdgeMap = new Map<string, string>()
  for (const [lId, hId] of match.edgeMap.entries()) {
    newEdgeMap.set(lId, edgeRemap.get(hId) ?? hId)
  }
  return Object.freeze({
    nodeMap: newNodeMap,
    edgeMap: newEdgeMap,
  })
}

/**
 * Deterministic executor for a `PartialOrderPlan` supporting wave-parallel,
 * lexicographic-min, and lexicographic-max topological linearizations.
 *
 * Automatically tracks created-element ID remappings across arbitrary valid
 * topological orders so every valid linearization yields an isomorphic final graph.
 */
export function executePartialOrderPlan(
  initialGraph: TypedGraph,
  plan: PartialOrderPlan,
  mode: PlanExecutionMode = 'wave_parallel',
): PlanExecutionResult {
  const stepById = new Map<number, PlanStep>()
  for (const step of plan.steps) {
    stepById.set(step.id, step)
  }

  const wd = computeWorkAndDepth(plan)
  const waves = computeParallelWaves(plan)

  let executionOrder: readonly number[]
  if (mode === 'wave_parallel') {
    const flat: number[] = []
    for (const wave of waves) {
      for (const id of wave.stepIds) {
        flat.push(id)
      }
    }
    executionOrder = Object.freeze(flat)
  } else if (mode === 'lexicographic_min') {
    executionOrder = computeTopologicalOrder(plan, false)
  } else {
    executionOrder = computeTopologicalOrder(plan, true)
  }

  const nodeRemap = new Map<string, string>()
  const edgeRemap = new Map<string, string>()
  let current = initialGraph

  if (mode === 'wave_parallel') {
    for (const wave of waves) {
      // Verify pairwise parallel independence among remapped steps within the wave
      const waveSteps = wave.stepIds.map(id => stepById.get(id)!)
      const remappedMatches = waveSteps.map(s => remapMatchIds(s.match, nodeRemap, edgeRemap))
      for (let i = 0; i < waveSteps.length; i += 1) {
        for (let j = i + 1; j < waveSteps.length; j += 1) {
          const ind = checkParallelIndependence(
            current,
            waveSteps[i]!.rule,
            remappedMatches[i]!,
            waveSteps[j]!.rule,
            remappedMatches[j]!,
          )
          if (!ind.independent) {
            throw new Error(
              `Wave ${wave.waveIndex} steps (${waveSteps[i]!.id}, ${waveSteps[j]!.id}) are not parallel-independent`,
            )
          }
        }
      }
      for (let i = 0; i < waveSteps.length; i += 1) {
        const step = waveSteps[i]!
        const m = remappedMatches[i]!
        const res = applyDpoRule(current, step.rule, m)
        if (!res.applied) {
          throw new Error(
            `Wave ${wave.waveIndex} step ${step.id} ('${step.rule.name}') failed: ${res.reason}`,
          )
        }
        for (const [rhsId, recordedHostId] of step.expectedCreatedNodeMap.entries()) {
          const actualHostId = res.createdNodeMap.get(rhsId)
          if (actualHostId !== undefined) {
            nodeRemap.set(recordedHostId, actualHostId)
          }
        }
        for (const [rhsId, recordedHostId] of step.expectedCreatedEdgeMap.entries()) {
          const actualHostId = res.createdEdgeMap.get(rhsId)
          if (actualHostId !== undefined) {
            edgeRemap.set(recordedHostId, actualHostId)
          }
        }
        current = res.result
      }
    }
  } else {
    for (const stepId of executionOrder) {
      const step = stepById.get(stepId)!
      const m = remapMatchIds(step.match, nodeRemap, edgeRemap)
      const res = applyDpoRule(current, step.rule, m)
      if (!res.applied) {
        throw new Error(
          `Step ${step.id} ('${step.rule.name}') failed under ${mode}: ${res.reason}`,
        )
      }
      for (const [rhsId, recordedHostId] of step.expectedCreatedNodeMap.entries()) {
        const actualHostId = res.createdNodeMap.get(rhsId)
        if (actualHostId !== undefined) {
          nodeRemap.set(recordedHostId, actualHostId)
        }
      }
      for (const [rhsId, recordedHostId] of step.expectedCreatedEdgeMap.entries()) {
        const actualHostId = res.createdEdgeMap.get(rhsId)
        if (actualHostId !== undefined) {
          edgeRemap.set(recordedHostId, actualHostId)
        }
      }
      current = res.result
    }
  }

  return Object.freeze({
    mode,
    executionOrder,
    wavesExecuted: waves.length,
    finalGraph: current,
    totalWork: wd.totalWork,
    criticalPathDepth: wd.criticalPathDepth,
  })
}

export interface DpoPlanProblem {
  readonly initialGraph: TypedGraph
  readonly rules: readonly DpoRule[]
  readonly isGoal: (graph: TypedGraph) => boolean
  readonly heuristic?: (graph: TypedGraph) => DiscreteCost
  readonly maxExpansions: bigint
  readonly maxMatchesPerRule?: number
  readonly enableSymmetryReduction?: boolean
  /** Optional host node IDs that rules may read/preserve but must not delete or mutate */
  readonly protectedNodes?: ReadonlySet<string>
  /** Optional host edge IDs that rules may read/preserve but must not delete or mutate */
  readonly protectedEdges?: ReadonlySet<string>
}

function matchPreservesProtectedBoundary(
  host: TypedGraph,
  rule: DpoRule,
  match: DpoMatch,
  protectedNodes: ReadonlySet<string> | undefined,
  protectedEdges: ReadonlySet<string> | undefined,
): boolean {
  const hasNodes = protectedNodes !== undefined && protectedNodes.size > 0
  const hasEdges = protectedEdges !== undefined && protectedEdges.size > 0
  if (!hasNodes && !hasEdges) {
    return true
  }
  if (hasNodes) {
    const preservedLhsNodes = new Set<string>()
    for (const kId of rule.interfaceGraph.nodes.keys()) {
      const lId = rule.lhsInclusion.get(kId)
      if (lId !== undefined) {
        preservedLhsNodes.add(lId)
      }
    }
    for (const [lId, hId] of match.nodeMap.entries()) {
      if (protectedNodes.has(hId) && !preservedLhsNodes.has(lId)) {
        return false
      }
    }
  }
  if (hasEdges) {
    const preservedLhsEdges = new Set<string>()
    for (const kId of rule.interfaceGraph.edges.keys()) {
      const lId = resolveLhsEdgeTarget(rule, kId)
      if (lId !== undefined) {
        preservedLhsEdges.add(lId)
      }
    }
    for (const [lId, hId] of match.edgeMap.entries()) {
      if (protectedEdges.has(hId) && !preservedLhsEdges.has(lId)) {
        return false
      }
    }
  }
  const fp = collectRuleMatchAttrFootprint(host, rule, match)
  for (const wKey of fp.writeAttrKeys) {
    if (hasNodes && wKey.startsWith('node:')) {
      const dotIdx = wKey.indexOf('.')
      const hId = dotIdx >= 0 ? wKey.slice(5, dotIdx) : ''
      if (protectedNodes.has(hId)) {
        return false
      }
    } else if (hasEdges && wKey.startsWith('edge:')) {
      const dotIdx = wKey.indexOf('.')
      const hId = dotIdx >= 0 ? wKey.slice(5, dotIdx) : ''
      if (protectedEdges.has(hId)) {
        return false
      }
    }
  }
  return true
}

export interface DpoPlanResult {
  readonly solved: boolean
  readonly finalGraph: TypedGraph | null
  readonly plan: PartialOrderPlan | null
  readonly totalWork: DiscreteCost
  readonly criticalPathDepth: DiscreteCost
  readonly expansions: bigint
  readonly prunedBySymmetry: bigint
  readonly transitionsApplied: bigint
  readonly statesGenerated: bigint
}

interface ConcreteDpoAction {
  readonly ruleIndex: number
  readonly rule: DpoRule
  readonly match: DpoMatch
  readonly key: string
}

interface SearchNode {
  readonly id: bigint
  readonly graph: TypedGraph
  readonly gCost: DiscreteCost
  readonly fCost: DiscreteCost
  readonly depth: number
  readonly parent: SearchNode | null
  readonly incomingAction: DpoTraceEntry | null
  readonly sleep: readonly ConcreteDpoAction[]
  readonly sleepKeys: ReadonlySet<string>
}

interface VisitedBucketEntry {
  readonly graph: TypedGraph
  bestG: DiscreteCost
  sleepKeys: ReadonlySet<string>
}

function isSubsetKeySet(sub: ReadonlySet<string>, sup: ReadonlySet<string>): boolean {
  if (sub.size > sup.size) {
    return false
  }
  for (const key of sub) {
    if (!sup.has(key)) {
      return false
    }
  }
  return true
}

function intersectKeySets(a: ReadonlySet<string>, b: ReadonlySet<string>): ReadonlySet<string> {
  const out = new Set<string>()
  for (const key of a) {
    if (b.has(key)) {
      out.add(key)
    }
  }
  return out
}

/**
 * Deterministic fuel-metered A* / best-first partial-order DPO planner with
 * Godefroid sleep-set independent-commutation symmetry reduction and exact
 * graph-isomorphism closed-set deduplication.
 *
 * Collapses `k!` permutations of parallel-independent DPO matches into one
 * canonical spanning order and compresses the winning trace into its minimal
 * `(W, D)` `PartialOrderPlan`.
 */
export function planDpoPartialOrder(problem: DpoPlanProblem): DpoPlanResult {
  if (problem.maxExpansions < 0n) {
    throw new Error(
      `maxExpansions must be non-negative, received ${problem.maxExpansions.toString()}`,
    )
  }

  for (const rule of problem.rules) {
    const check = validateDpoRule(rule)
    if (!check.valid) {
      throw new Error(`Invalid rule '${rule.name}' in DpoPlanProblem: ${check.errors.join('; ')}`)
    }
  }

  const useSymmetry = problem.enableSymmetryReduction !== false
  const evalH = (g: TypedGraph): DiscreteCost =>
    problem.heuristic !== undefined ? problem.heuristic(g) : ZERO_COST

  if (problem.isGoal(problem.initialGraph)) {
    const emptyDerived = derivePartialOrderFromTrace(problem.initialGraph, [])
    return Object.freeze({
      solved: true,
      finalGraph: problem.initialGraph,
      plan: emptyDerived.plan,
      totalWork: ZERO_COST,
      criticalPathDepth: ZERO_COST,
      expansions: 0n,
      prunedBySymmetry: 0n,
      transitionsApplied: 0n,
      statesGenerated: 1n,
    })
  }

  const heap = new BinaryMinHeap<SearchNode>((a, b) => {
    const fCmp = costCmp(a.fCost, b.fCost)
    if (fCmp !== 0) {
      return fCmp
    }
    const gCmp = costCmp(a.gCost, b.gCost)
    if (gCmp !== 0) {
      return gCmp
    }
    if (a.depth !== b.depth) {
      return a.depth - b.depth
    }
    return compareBigInts(a.id, b.id)
  })

  const visitedBuckets = new Map<string, VisitedBucketEntry[]>()
  const isoBucketKey = (g: TypedGraph): string =>
    computeWlColors(g, BigInt(g.nodes.size + 1)).canonicalColorSignature

  const findVisitedEntry = (g: TypedGraph): VisitedBucketEntry | null => {
    const bKey = isoBucketKey(g)
    const bucket = visitedBuckets.get(bKey)
    if (bucket === undefined) {
      return null
    }
    for (const entry of bucket) {
      if (areGraphsIsomorphic(entry.graph, g)) {
        return entry
      }
    }
    return null
  }

  const recordVisited = (
    g: TypedGraph,
    gCost: DiscreteCost,
    sleepKeys: ReadonlySet<string>,
  ): { readonly shouldPush: boolean; readonly effectiveSleepKeys: ReadonlySet<string> } => {
    const bKey = isoBucketKey(g)
    let bucket = visitedBuckets.get(bKey)
    if (bucket === undefined) {
      bucket = []
      visitedBuckets.set(bKey, bucket)
    }
    for (const entry of bucket) {
      if (areGraphsIsomorphic(entry.graph, g)) {
        const cmp = costCmp(gCost, entry.bestG)
        if (cmp > 0) {
          return { shouldPush: false, effectiveSleepKeys: sleepKeys }
        }
        if (cmp === 0) {
          if (!useSymmetry || isSubsetKeySet(entry.sleepKeys, sleepKeys)) {
            return { shouldPush: false, effectiveSleepKeys: sleepKeys }
          }
          const intersected = intersectKeySets(entry.sleepKeys, sleepKeys)
          entry.sleepKeys = intersected
          return { shouldPush: true, effectiveSleepKeys: intersected }
        }
        entry.bestG = gCost
        entry.sleepKeys = sleepKeys
        return { shouldPush: true, effectiveSleepKeys: sleepKeys }
      }
    }
    bucket.push({ graph: g, bestG: gCost, sleepKeys })
    return { shouldPush: true, effectiveSleepKeys: sleepKeys }
  }

  let nextNodeId = 1n
  const emptySleepKeys = new Set<string>()
  const rootH = evalH(problem.initialGraph)
  const rootNode: SearchNode = {
    id: 0n,
    graph: problem.initialGraph,
    gCost: ZERO_COST,
    fCost: rootH,
    depth: 0,
    parent: null,
    incomingAction: null,
    sleep: Object.freeze([]),
    sleepKeys: emptySleepKeys,
  }
  recordVisited(problem.initialGraph, ZERO_COST, emptySleepKeys)
  heap.push(rootNode)

  let expansions = 0n
  let prunedBySymmetry = 0n
  let transitionsApplied = 0n
  let statesGenerated = 1n

  const reconstructTrace = (goalNode: SearchNode): readonly DpoTraceEntry[] => {
    const rev: DpoTraceEntry[] = []
    let cur: SearchNode | null = goalNode
    while (cur !== null && cur.incomingAction !== null) {
      rev.push(cur.incomingAction)
      cur = cur.parent
    }
    rev.reverse()
    return Object.freeze(rev)
  }

  while (!heap.isEmpty() && expansions < problem.maxExpansions) {
    const node = heap.pop()!

    // Skip stale queue entries dominated by a better g-cost path
    const curVisited = findVisitedEntry(node.graph)
    if (curVisited !== null && costCmp(node.gCost, curVisited.bestG) > 0) {
      continue
    }

    if (problem.isGoal(node.graph)) {
      const trace = reconstructTrace(node)
      const derived = derivePartialOrderFromTrace(problem.initialGraph, trace)
      const wd = computeWorkAndDepth(derived.plan)
      return Object.freeze({
        solved: true,
        finalGraph: derived.finalGraph,
        plan: derived.plan,
        totalWork: wd.totalWork,
        criticalPathDepth: wd.criticalPathDepth,
        expansions,
        prunedBySymmetry,
        transitionsApplied,
        statesGenerated,
      })
    }

    expansions += 1n

    // Enumerate all applicable DPO actions in canonical deterministic order
    const enabledActions: ConcreteDpoAction[] = []
    for (let rIdx = 0; rIdx < problem.rules.length; rIdx += 1) {
      const rule = problem.rules[rIdx]!
      const matches = findApplicableDpoMatches(
        node.graph,
        rule,
        problem.maxMatchesPerRule,
      )
      for (const match of matches) {
        if (
          !matchPreservesProtectedBoundary(
            node.graph,
            rule,
            match,
            problem.protectedNodes,
            problem.protectedEdges,
          )
        ) {
          continue
        }
        const key = `${rIdx}:${encodeString(rule.name)}:${canonicalMatchSignature(match)}`
        enabledActions.push({
          ruleIndex: rIdx,
          rule,
          match,
          key,
        })
      }
    }
    enabledActions.sort((a, b) => compareStrings(a.key, b.key))

    // Sleep-set accumulation across sibling expansions at `node.graph`
    const exploredSoFar: ConcreteDpoAction[] = useSymmetry ? [...node.sleep] : []

    for (const act of enabledActions) {
      if (useSymmetry && node.sleepKeys.has(act.key)) {
        prunedBySymmetry += 1n
        continue
      }

      const applied = applyDpoRule(node.graph, act.rule, act.match)
      if (!applied.applied) {
        continue
      }
      transitionsApplied += 1n

      const nextG = costAdd(node.gCost, act.rule.cost)
      if (!isFiniteCost(nextG)) {
        continue
      }
      const nextH = evalH(applied.result)
      const nextF = costAdd(nextG, nextH)
      if (!isFiniteCost(nextF)) {
        continue
      }

      const childSleep: ConcreteDpoAction[] = []
      const childSleepKeys = new Set<string>()
      if (useSymmetry && act.rule.guard === undefined) {
        for (const prior of exploredSoFar) {
          if (prior.rule.guard !== undefined) {
            continue
          }
          const ind = checkParallelIndependence(
            node.graph,
            act.rule,
            act.match,
            prior.rule,
            prior.match,
          )
          if (ind.independent && !childSleepKeys.has(prior.key)) {
            childSleep.push(prior)
            childSleepKeys.add(prior.key)
          }
        }
      }

      if (useSymmetry) {
        exploredSoFar.push(act)
      }

      const visitDecision = recordVisited(applied.result, nextG, childSleepKeys)
      if (!visitDecision.shouldPush) {
        continue
      }

      const filteredSleep =
        visitDecision.effectiveSleepKeys.size === childSleepKeys.size
          ? childSleep
          : childSleep.filter(s => visitDecision.effectiveSleepKeys.has(s.key))

      const childNode: SearchNode = {
        id: nextNodeId,
        graph: applied.result,
        gCost: nextG,
        fCost: nextF,
        depth: node.depth + 1,
        parent: node,
        incomingAction: Object.freeze({ rule: act.rule, match: act.match }),
        sleep: Object.freeze(filteredSleep),
        sleepKeys: visitDecision.effectiveSleepKeys,
      }
      nextNodeId += 1n
      statesGenerated += 1n
      heap.push(childNode)
    }
  }

  return Object.freeze({
    solved: false,
    finalGraph: null,
    plan: null,
    totalWork: INF_COST,
    criticalPathDepth: INF_COST,
    expansions,
    prunedBySymmetry,
    transitionsApplied,
    statesGenerated,
  })
}

// ---------------------------------------------------------------------------
// 5. Structured Cospans & Hierarchical Decomposition (`GraphCospan`)
// ---------------------------------------------------------------------------

export interface GraphCospan {
  readonly name: string
  readonly leftBoundary: TypedGraph
  readonly apex: TypedGraph
  readonly rightBoundary: TypedGraph
  /** Boundary morphism I -> G (node IDs, and edge IDs when leftEdgeMap is omitted) */
  readonly leftMap: ReadonlyMap<string, string>
  readonly leftEdgeMap?: ReadonlyMap<string, string>
  /** Boundary morphism O -> G (node IDs, and edge IDs when rightEdgeMap is omitted) */
  readonly rightMap: ReadonlyMap<string, string>
  readonly rightEdgeMap?: ReadonlyMap<string, string>
}

export interface CospanValidationResult {
  readonly valid: boolean
  readonly errors: readonly string[]
}

function resolveCospanLeftEdge(c: GraphCospan, edgeId: string): string | undefined {
  return c.leftEdgeMap !== undefined ? c.leftEdgeMap.get(edgeId) : c.leftMap.get(edgeId)
}

function resolveCospanRightEdge(c: GraphCospan, edgeId: string): string | undefined {
  return c.rightEdgeMap !== undefined ? c.rightEdgeMap.get(edgeId) : c.rightMap.get(edgeId)
}

export function validateCospan(cospan: GraphCospan): CospanValidationResult {
  const errors: string[] = []

  const checkLeg = (
    legName: 'left' | 'right',
    boundary: TypedGraph,
    nodeMap: ReadonlyMap<string, string>,
    edgeResolver: (eid: string) => string | undefined,
  ): void => {
    for (const bNode of boundary.nodes.values()) {
      const aNodeId = nodeMap.get(bNode.id)
      if (aNodeId === undefined) {
        errors.push(`Cospan '${cospan.name}' ${legName}Map missing boundary node '${bNode.id}'`)
        continue
      }
      const aNode = cospan.apex.nodes.get(aNodeId)
      if (aNode === undefined) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map maps '${bNode.id}' to missing apex node '${aNodeId}'`,
        )
        continue
      }
      if (aNode.type !== bNode.type) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map node type mismatch: '${bNode.id}' (${bNode.type}) -> '${aNodeId}' (${aNode.type})`,
        )
      }
      if (!patternAttrMatchesHost(bNode.attrs, aNode.attrs)) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map node attr mismatch on '${bNode.id}' -> '${aNodeId}'`,
        )
      }
    }

    for (const bEdge of boundary.edges.values()) {
      const aEdgeId = edgeResolver(bEdge.id)
      if (aEdgeId === undefined) {
        errors.push(`Cospan '${cospan.name}' ${legName}Map missing boundary edge '${bEdge.id}'`)
        continue
      }
      const aEdge = cospan.apex.edges.get(aEdgeId)
      if (aEdge === undefined) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map maps '${bEdge.id}' to missing apex edge '${aEdgeId}'`,
        )
        continue
      }
      if (aEdge.type !== bEdge.type) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map edge type mismatch: '${bEdge.id}' (${bEdge.type}) -> '${aEdgeId}' (${aEdge.type})`,
        )
      }
      const expectedSrc = nodeMap.get(bEdge.src)
      const expectedDst = nodeMap.get(bEdge.dst)
      if (expectedSrc !== aEdge.src || expectedDst !== aEdge.dst) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map edge endpoints mismatch on '${bEdge.id}'`,
        )
      }
      if (!patternAttrMatchesHost(bEdge.attrs, aEdge.attrs)) {
        errors.push(
          `Cospan '${cospan.name}' ${legName}Map edge attr mismatch on '${bEdge.id}' -> '${aEdgeId}'`,
        )
      }
    }
  }

  checkLeg('left', cospan.leftBoundary, cospan.leftMap, eid =>
    resolveCospanLeftEdge(cospan, eid),
  )
  checkLeg('right', cospan.rightBoundary, cospan.rightMap, eid =>
    resolveCospanRightEdge(cospan, eid),
  )

  return Object.freeze({
    valid: errors.length === 0,
    errors: Object.freeze(errors),
  })
}

class StringUnionFind {
  private readonly parent = new Map<string, string>()

  add(x: string): void {
    if (!this.parent.has(x)) {
      this.parent.set(x, x)
    }
  }

  find(x: string): string {
    let cur = x
    while (true) {
      const p = this.parent.get(cur)
      if (p === undefined || p === cur) {
        break
      }
      cur = p
    }
    let walk = x
    while (walk !== cur) {
      const nxt = this.parent.get(walk)!
      this.parent.set(walk, cur)
      walk = nxt
    }
    return cur
  }

  union(a: string, b: string): void {
    const ra = this.find(a)
    const rb = this.find(b)
    if (ra === rb) {
      return
    }
    if (compareStrings(ra, rb) <= 0) {
      this.parent.set(rb, ra)
    } else {
      this.parent.set(ra, rb)
    }
  }
}

function findIdentityOrGeneralBoundaryIso(
  b1: TypedGraph,
  b2: TypedGraph,
): GraphIsomorphism | null {
  if (b1.nodes.size !== b2.nodes.size || b1.edges.size !== b2.edges.size) {
    return null
  }
  // Prefer exact identity isomorphism when boundary IDs coincide cleanly
  let identityValid = true
  for (const [id, n1] of b1.nodes.entries()) {
    const n2 = b2.nodes.get(id)
    if (n2 === undefined || n1.type !== n2.type || !attrMapsEqual(n1.attrs, n2.attrs)) {
      identityValid = false
      break
    }
  }
  if (identityValid) {
    for (const [id, e1] of b1.edges.entries()) {
      const e2 = b2.edges.get(id)
      if (
        e2 === undefined ||
        e1.type !== e2.type ||
        e1.src !== e2.src ||
        e1.dst !== e2.dst ||
        !attrMapsEqual(e1.attrs, e2.attrs)
      ) {
        identityValid = false
        break
      }
    }
  }
  if (identityValid) {
    const nodeMap = new Map<string, string>()
    for (const id of [...b1.nodes.keys()].sort(compareStrings)) {
      nodeMap.set(id, id)
    }
    const edgeMap = new Map<string, string>()
    for (const id of [...b1.edges.keys()].sort(compareStrings)) {
      edgeMap.set(id, id)
    }
    return Object.freeze({ nodeMap, edgeMap })
  }
  return findGraphIsomorphism(b1, b2)
}

export interface CospanCompositionWithInjections {
  readonly cospan: GraphCospan
  readonly leftNodeInjection: ReadonlyMap<string, string>
  readonly leftEdgeInjection: ReadonlyMap<string, string>
  readonly rightNodeInjection: ReadonlyMap<string, string>
  readonly rightEdgeInjection: ReadonlyMap<string, string>
}

/**
 * Exact categorical pushout composition `c1 ; c2` gluing `c1.apex` and `c2.apex`
 * along their shared separator interface `c1.rightBoundary ≅ c2.leftBoundary`.
 *
 * Returns the composed cospan together with exact pushout injections from
 * `c1.apex` and `c2.apex` into the glued apex.
 */
export function composeCospansWithInjections(
  c1: GraphCospan,
  c2: GraphCospan,
): CospanCompositionWithInjections {
  const v1 = validateCospan(c1)
  if (!v1.valid) {
    throw new Error(`Invalid left cospan '${c1.name}': ${v1.errors.join('; ')}`)
  }
  const v2 = validateCospan(c2)
  if (!v2.valid) {
    throw new Error(`Invalid right cospan '${c2.name}': ${v2.errors.join('; ')}`)
  }

  const boundaryIso = findIdentityOrGeneralBoundaryIso(c1.rightBoundary, c2.leftBoundary)
  if (boundaryIso === null) {
    throw new Error(
      `Incompatible cospan separator boundaries: '${c1.name}'.rightBoundary is not isomorphic to '${c2.name}'.leftBoundary`,
    )
  }

  const nodeUf = new StringUnionFind()
  const taggedNodes = new Map<string, GraphNode>()
  for (const id of [...c1.apex.nodes.keys()].sort(compareStrings)) {
    const key = `L:${id}`
    nodeUf.add(key)
    taggedNodes.set(key, c1.apex.nodes.get(id)!)
  }
  for (const id of [...c2.apex.nodes.keys()].sort(compareStrings)) {
    const key = `R:${id}`
    nodeUf.add(key)
    taggedNodes.set(key, c2.apex.nodes.get(id)!)
  }

  const edgeUf = new StringUnionFind()
  const taggedEdges = new Map<string, { readonly side: 'L' | 'R'; readonly edge: GraphEdge }>()
  for (const id of [...c1.apex.edges.keys()].sort(compareStrings)) {
    const key = `L:${id}`
    edgeUf.add(key)
    taggedEdges.set(key, { side: 'L', edge: c1.apex.edges.get(id)! })
  }
  for (const id of [...c2.apex.edges.keys()].sort(compareStrings)) {
    const key = `R:${id}`
    edgeUf.add(key)
    taggedEdges.set(key, { side: 'R', edge: c2.apex.edges.get(id)! })
  }

  // Glue along separator boundary isomorphism
  for (const bNodeId of [...c1.rightBoundary.nodes.keys()].sort(compareStrings)) {
    const b2NodeId = boundaryIso.nodeMap.get(bNodeId)!
    const k1 = `L:${c1.rightMap.get(bNodeId)!}`
    const k2 = `R:${c2.leftMap.get(b2NodeId)!}`
    nodeUf.union(k1, k2)
  }
  for (const bEdgeId of [...c1.rightBoundary.edges.keys()].sort(compareStrings)) {
    const b2EdgeId = boundaryIso.edgeMap.get(bEdgeId)!
    const k1 = `L:${resolveCospanRightEdge(c1, bEdgeId)!}`
    const k2 = `R:${resolveCospanLeftEdge(c2, b2EdgeId)!}`
    edgeUf.union(k1, k2)
  }

  // Materialize canonical pushout nodes
  const nodeGroups = new Map<string, string[]>()
  for (const key of [...taggedNodes.keys()].sort(compareStrings)) {
    const rep = nodeUf.find(key)
    let grp = nodeGroups.get(rep)
    if (grp === undefined) {
      grp = []
      nodeGroups.set(rep, grp)
    }
    grp.push(key)
  }

  const sortedNodeReps = [...nodeGroups.keys()].sort(compareStrings)
  const repToGluedNodeId = new Map<string, string>()
  const gluedNodes: GraphNode[] = []
  for (let i = 0; i < sortedNodeReps.length; i += 1) {
    const rep = sortedNodeReps[i]!
    const members = nodeGroups.get(rep)!
    const gluedId = `cn_${i}`
    repToGluedNodeId.set(rep, gluedId)

    let mergedType: string | null = null
    const mergedAttrs: Record<string, GraphAttrValue> = {}
    for (const mKey of members) {
      const node = taggedNodes.get(mKey)!
      if (mergedType === null) {
        mergedType = node.type
      } else if (mergedType !== node.type) {
        throw new Error(
          `Pushout node type conflict gluing '${mKey}' (${node.type} vs ${mergedType})`,
        )
      }
      for (const aKey of Object.keys(node.attrs).sort(compareStrings)) {
        const val = node.attrs[aKey]!
        if (Object.prototype.hasOwnProperty.call(mergedAttrs, aKey) && mergedAttrs[aKey] !== val) {
          throw new Error(
            `Pushout node attr conflict on '${aKey}' gluing '${mKey}'`,
          )
        }
        mergedAttrs[aKey] = val
      }
    }
    gluedNodes.push({
      id: gluedId,
      type: mergedType!,
      attrs: freezeAttrs(mergedAttrs),
    })
  }

  const leftNodeInjection = new Map<string, string>()
  for (const id of [...c1.apex.nodes.keys()].sort(compareStrings)) {
    leftNodeInjection.set(id, repToGluedNodeId.get(nodeUf.find(`L:${id}`))!)
  }
  const rightNodeInjection = new Map<string, string>()
  for (const id of [...c2.apex.nodes.keys()].sort(compareStrings)) {
    rightNodeInjection.set(id, repToGluedNodeId.get(nodeUf.find(`R:${id}`))!)
  }

  // Materialize canonical pushout edges
  const edgeGroups = new Map<string, string[]>()
  for (const key of [...taggedEdges.keys()].sort(compareStrings)) {
    const rep = edgeUf.find(key)
    let grp = edgeGroups.get(rep)
    if (grp === undefined) {
      grp = []
      edgeGroups.set(rep, grp)
    }
    grp.push(key)
  }

  const sortedEdgeReps = [...edgeGroups.keys()].sort(compareStrings)
  const repToGluedEdgeId = new Map<string, string>()
  const gluedEdges: GraphEdge[] = []
  for (let i = 0; i < sortedEdgeReps.length; i += 1) {
    const rep = sortedEdgeReps[i]!
    const members = edgeGroups.get(rep)!
    const gluedId = `ce_${i}`
    repToGluedEdgeId.set(rep, gluedId)

    let mergedType: string | null = null
    let mergedSrc: string | null = null
    let mergedDst: string | null = null
    const mergedAttrs: Record<string, GraphAttrValue> = {}

    for (const mKey of members) {
      const entry = taggedEdges.get(mKey)!
      const e = entry.edge
      const srcGlued =
        entry.side === 'L' ? leftNodeInjection.get(e.src)! : rightNodeInjection.get(e.src)!
      const dstGlued =
        entry.side === 'L' ? leftNodeInjection.get(e.dst)! : rightNodeInjection.get(e.dst)!
      if (mergedType === null) {
        mergedType = e.type
        mergedSrc = srcGlued
        mergedDst = dstGlued
      } else {
        if (mergedType !== e.type) {
          throw new Error(
            `Pushout edge type conflict gluing '${mKey}' (${e.type} vs ${mergedType})`,
          )
        }
        if (mergedSrc !== srcGlued || mergedDst !== dstGlued) {
          throw new Error(`Pushout edge endpoint conflict gluing '${mKey}'`)
        }
      }
      for (const aKey of Object.keys(e.attrs).sort(compareStrings)) {
        const val = e.attrs[aKey]!
        if (Object.prototype.hasOwnProperty.call(mergedAttrs, aKey) && mergedAttrs[aKey] !== val) {
          throw new Error(
            `Pushout edge attr conflict on '${aKey}' gluing '${mKey}'`,
          )
        }
        mergedAttrs[aKey] = val
      }
    }

    gluedEdges.push({
      id: gluedId,
      type: mergedType!,
      src: mergedSrc!,
      dst: mergedDst!,
      attrs: freezeAttrs(mergedAttrs),
    })
  }

  const leftEdgeInjection = new Map<string, string>()
  for (const id of [...c1.apex.edges.keys()].sort(compareStrings)) {
    leftEdgeInjection.set(id, repToGluedEdgeId.get(edgeUf.find(`L:${id}`))!)
  }
  const rightEdgeInjection = new Map<string, string>()
  for (const id of [...c2.apex.edges.keys()].sort(compareStrings)) {
    rightEdgeInjection.set(id, repToGluedEdgeId.get(edgeUf.find(`R:${id}`))!)
  }

  // Composed outer boundary maps I -> (G1 +_M G2) <- O
  const composedLeftMap = new Map<string, string>()
  const composedLeftEdgeMap = new Map<string, string>()
  for (const bNodeId of [...c1.leftBoundary.nodes.keys()].sort(compareStrings)) {
    composedLeftMap.set(bNodeId, leftNodeInjection.get(c1.leftMap.get(bNodeId)!)!)
  }
  for (const bEdgeId of [...c1.leftBoundary.edges.keys()].sort(compareStrings)) {
    const gluedEdgeId = leftEdgeInjection.get(resolveCospanLeftEdge(c1, bEdgeId)!)!
    composedLeftEdgeMap.set(bEdgeId, gluedEdgeId)
    if (!composedLeftMap.has(bEdgeId)) {
      composedLeftMap.set(bEdgeId, gluedEdgeId)
    }
  }

  const composedRightMap = new Map<string, string>()
  const composedRightEdgeMap = new Map<string, string>()
  for (const bNodeId of [...c2.rightBoundary.nodes.keys()].sort(compareStrings)) {
    composedRightMap.set(bNodeId, rightNodeInjection.get(c2.rightMap.get(bNodeId)!)!)
  }
  for (const bEdgeId of [...c2.rightBoundary.edges.keys()].sort(compareStrings)) {
    const gluedEdgeId = rightEdgeInjection.get(resolveCospanRightEdge(c2, bEdgeId)!)!
    composedRightEdgeMap.set(bEdgeId, gluedEdgeId)
    if (!composedRightMap.has(bEdgeId)) {
      composedRightMap.set(bEdgeId, gluedEdgeId)
    }
  }

  const apex = makeTypedGraph(gluedNodes, gluedEdges)
  const cospan: GraphCospan = Object.freeze({
    name: `(${c1.name};${c2.name})`,
    leftBoundary: c1.leftBoundary,
    apex,
    rightBoundary: c2.rightBoundary,
    leftMap: composedLeftMap,
    leftEdgeMap: composedLeftEdgeMap,
    rightMap: composedRightMap,
    rightEdgeMap: composedRightEdgeMap,
  })

  return Object.freeze({
    cospan,
    leftNodeInjection,
    leftEdgeInjection,
    rightNodeInjection,
    rightEdgeInjection,
  })
}

export function composeCospans(c1: GraphCospan, c2: GraphCospan): GraphCospan {
  return composeCospansWithInjections(c1, c2).cospan
}

/**
 * Exact structured cospan isomorphism check: verifies that `a` and `b` share
 * compatible left/right boundaries AND there exists an apex graph isomorphism
 * `phi : a.apex ~= b.apex` commuting strictly with both left and right legs!
 */
export function areCospansIsomorphic(a: GraphCospan, b: GraphCospan): boolean {
  const leftIso = findIdentityOrGeneralBoundaryIso(a.leftBoundary, b.leftBoundary)
  if (leftIso === null) {
    return false
  }
  const rightIso = findIdentityOrGeneralBoundaryIso(a.rightBoundary, b.rightBoundary)
  if (rightIso === null) {
    return false
  }

  const fixedNodeMap = new Map<string, string>()
  const fixedEdgeMap = new Map<string, string>()

  const pinNode = (aApexId: string, bApexId: string): boolean => {
    const prev = fixedNodeMap.get(aApexId)
    if (prev !== undefined && prev !== bApexId) {
      return false
    }
    fixedNodeMap.set(aApexId, bApexId)
    return true
  }
  const pinEdge = (aApexId: string, bApexId: string): boolean => {
    const prev = fixedEdgeMap.get(aApexId)
    if (prev !== undefined && prev !== bApexId) {
      return false
    }
    fixedEdgeMap.set(aApexId, bApexId)
    return true
  }

  for (const [b1NodeId, b2NodeId] of leftIso.nodeMap.entries()) {
    const aApexId = a.leftMap.get(b1NodeId)
    const bApexId = b.leftMap.get(b2NodeId)
    if (aApexId === undefined || bApexId === undefined || !pinNode(aApexId, bApexId)) {
      return false
    }
  }
  for (const [b1EdgeId, b2EdgeId] of leftIso.edgeMap.entries()) {
    const aApexId = resolveCospanLeftEdge(a, b1EdgeId)
    const bApexId = resolveCospanLeftEdge(b, b2EdgeId)
    if (aApexId === undefined || bApexId === undefined || !pinEdge(aApexId, bApexId)) {
      return false
    }
  }
  for (const [b1NodeId, b2NodeId] of rightIso.nodeMap.entries()) {
    const aApexId = a.rightMap.get(b1NodeId)
    const bApexId = b.rightMap.get(b2NodeId)
    if (aApexId === undefined || bApexId === undefined || !pinNode(aApexId, bApexId)) {
      return false
    }
  }
  for (const [b1EdgeId, b2EdgeId] of rightIso.edgeMap.entries()) {
    const aApexId = resolveCospanRightEdge(a, b1EdgeId)
    const bApexId = resolveCospanRightEdge(b, b2EdgeId)
    if (aApexId === undefined || bApexId === undefined || !pinEdge(aApexId, bApexId)) {
      return false
    }
  }

  return findGraphIsomorphism(a.apex, b.apex, fixedNodeMap, fixedEdgeMap) !== null
}

export interface CospanSubproblemSpec {
  readonly cospan: GraphCospan
  readonly rules: readonly DpoRule[]
  readonly isGoal: (graph: TypedGraph) => boolean
  readonly heuristic?: (graph: TypedGraph) => DiscreteCost
  readonly maxExpansions: bigint
  readonly maxMatchesPerRule?: number
}

export interface DecomposedCospanSolution {
  readonly solved: boolean
  readonly leftResult: DpoPlanResult
  readonly rightResult: DpoPlanResult
  readonly gluedInitialCospan: GraphCospan
  readonly gluedFinalCospan: GraphCospan | null
  readonly gluedPlan: PartialOrderPlan | null
  readonly combinedWork: DiscreteCost
  readonly combinedDepth: DiscreteCost
  readonly executedGluedGraph: TypedGraph | null
  readonly executionMatchesGluedFinal: boolean
  readonly reason?: string
}

/**
 * Cospan-lifted DPO problem decomposition:
 * 1. Verifies and glues initial cospans `c1 ; c2` along their separator interface `M`.
 * 2. Solves the left and right boundary-preserving sub-problems independently on
 *    `c1.apex` and `c2.apex` (with full internal partial-order parallelism and sleep sets).
 * 3. Glues both the resulting solved cospans AND lifts their partial-order `(W, D)`
 *    plans into the glued apex `G_1 +_M G_2`, achieving `W = W_1 + W_2` and
 *    `D = max(D_1, D_2)`, and verifies that executing the lifted wave-parallel plan
 *    yields a graph isomorphic to the glued solved apex!
 */
export function solveDecomposedCospanProblem(
  leftSpec: CospanSubproblemSpec,
  rightSpec: CospanSubproblemSpec,
): DecomposedCospanSolution {
  const gluedInit = composeCospansWithInjections(leftSpec.cospan, rightSpec.cospan)

  // Separator elements in leftSpec.cospan (image of rightBoundary) and rightSpec.cospan (image of leftBoundary)
  const leftProtectedNodes = new Set<string>()
  const leftProtectedEdges = new Set<string>()
  for (const bNodeId of leftSpec.cospan.rightBoundary.nodes.keys()) {
    const hId = leftSpec.cospan.rightMap.get(bNodeId)
    if (hId !== undefined) {
      leftProtectedNodes.add(hId)
    }
  }
  for (const bEdgeId of leftSpec.cospan.rightBoundary.edges.keys()) {
    const hId = resolveCospanRightEdge(leftSpec.cospan, bEdgeId)
    if (hId !== undefined) {
      leftProtectedEdges.add(hId)
    }
  }

  const rightProtectedNodes = new Set<string>()
  const rightProtectedEdges = new Set<string>()
  for (const bNodeId of rightSpec.cospan.leftBoundary.nodes.keys()) {
    const hId = rightSpec.cospan.leftMap.get(bNodeId)
    if (hId !== undefined) {
      rightProtectedNodes.add(hId)
    }
  }
  for (const bEdgeId of rightSpec.cospan.leftBoundary.edges.keys()) {
    const hId = resolveCospanLeftEdge(rightSpec.cospan, bEdgeId)
    if (hId !== undefined) {
      rightProtectedEdges.add(hId)
    }
  }

  const leftResult = planDpoPartialOrder({
    initialGraph: leftSpec.cospan.apex,
    rules: leftSpec.rules,
    isGoal: leftSpec.isGoal,
    heuristic: leftSpec.heuristic,
    maxExpansions: leftSpec.maxExpansions,
    maxMatchesPerRule: leftSpec.maxMatchesPerRule,
    enableSymmetryReduction: true,
    protectedNodes: leftProtectedNodes,
    protectedEdges: leftProtectedEdges,
  })

  const rightResult = planDpoPartialOrder({
    initialGraph: rightSpec.cospan.apex,
    rules: rightSpec.rules,
    isGoal: rightSpec.isGoal,
    heuristic: rightSpec.heuristic,
    maxExpansions: rightSpec.maxExpansions,
    maxMatchesPerRule: rightSpec.maxMatchesPerRule,
    enableSymmetryReduction: true,
    protectedNodes: rightProtectedNodes,
    protectedEdges: rightProtectedEdges,
  })

  if (
    !leftResult.solved ||
    !rightResult.solved ||
    leftResult.finalGraph === null ||
    rightResult.finalGraph === null ||
    leftResult.plan === null ||
    rightResult.plan === null
  ) {
    return Object.freeze({
      solved: false,
      leftResult,
      rightResult,
      gluedInitialCospan: gluedInit.cospan,
      gluedFinalCospan: null,
      gluedPlan: null,
      combinedWork: INF_COST,
      combinedDepth: INF_COST,
      executedGluedGraph: null,
      executionMatchesGluedFinal: false,
      reason: !leftResult.solved
        ? 'left_subproblem_unsolved'
        : 'right_subproblem_unsolved',
    })
  }

  const leftSolvedCospan: GraphCospan = Object.freeze({
    ...leftSpec.cospan,
    apex: leftResult.finalGraph,
  })
  const rightSolvedCospan: GraphCospan = Object.freeze({
    ...rightSpec.cospan,
    apex: rightResult.finalGraph,
  })
  const gluedFinalCospan = composeCospans(leftSolvedCospan, rightSolvedCospan)

  // Lift both local partial-order plans into the glued apex via pushout injections
  const liftedTrace: DpoTraceEntry[] = []
  let simGraph = gluedInit.cospan.apex

  const liftSide = (
    localPlan: PartialOrderPlan,
    nodeInj: ReadonlyMap<string, string>,
    edgeInj: ReadonlyMap<string, string>,
  ): void => {
    const localNodeMap = new Map<string, string>(nodeInj)
    const localEdgeMap = new Map<string, string>(edgeInj)
    const topo = computeTopologicalOrder(localPlan, false)
    const byId = new Map<number, PlanStep>()
    for (const s of localPlan.steps) {
      byId.set(s.id, s)
    }

    for (const stepId of topo) {
      const step = byId.get(stepId)!
      const liftedMatch = remapMatchIds(step.match, localNodeMap, localEdgeMap)
      const applied = applyDpoRule(simGraph, step.rule, liftedMatch)
      if (!applied.applied) {
        throw new Error(
          `Failed to lift step ${stepId} ('${step.rule.name}') into glued cospan apex: ${applied.reason}`,
        )
      }
      for (const [rhsId, localCreatedId] of step.expectedCreatedNodeMap.entries()) {
        const gluedCreatedId = applied.createdNodeMap.get(rhsId)
        if (gluedCreatedId !== undefined) {
          localNodeMap.set(localCreatedId, gluedCreatedId)
        }
      }
      for (const [rhsId, localCreatedId] of step.expectedCreatedEdgeMap.entries()) {
        const gluedCreatedId = applied.createdEdgeMap.get(rhsId)
        if (gluedCreatedId !== undefined) {
          localEdgeMap.set(localCreatedId, gluedCreatedId)
        }
      }
      liftedTrace.push(Object.freeze({ rule: step.rule, match: liftedMatch }))
      simGraph = applied.result
    }
  }

  liftSide(leftResult.plan, gluedInit.leftNodeInjection, gluedInit.leftEdgeInjection)
  liftSide(rightResult.plan, gluedInit.rightNodeInjection, gluedInit.rightEdgeInjection)

  const derivedGlued = derivePartialOrderFromTrace(gluedInit.cospan.apex, liftedTrace)
  const executed = executePartialOrderPlan(
    gluedInit.cospan.apex,
    derivedGlued.plan,
    'wave_parallel',
  )
  const executionMatchesGluedFinal = areGraphsIsomorphic(
    executed.finalGraph,
    gluedFinalCospan.apex,
  )

  return Object.freeze({
    solved: true,
    leftResult,
    rightResult,
    gluedInitialCospan: gluedInit.cospan,
    gluedFinalCospan,
    gluedPlan: derivedGlued.plan,
    combinedWork: executed.totalWork,
    combinedDepth: executed.criticalPathDepth,
    executedGluedGraph: executed.finalGraph,
    executionMatchesGluedFinal,
  })
}
