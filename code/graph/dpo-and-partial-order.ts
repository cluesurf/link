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
  const ca = canonicalizeProvenance(a)
  const cb = canonicalizeProvenance(b)
  if (ca.length === 0 || cb.length === 0) {
    return Object.freeze([])
  }
  const products: ProvenanceWitnessSet[] = []
  for (const wa of ca) {
    for (const wb of cb) {
      products.push(unionWitnessSets(wa, wb))
    }
  }
  return canonicalizeProvenance(products)
}

function provenanceLe(a: ProvenanceValue, b: ProvenanceValue): boolean {
  const ca = canonicalizeProvenance(a)
  const cb = canonicalizeProvenance(b)
  for (const wa of ca) {
    let covered = false
    for (const wb of cb) {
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
  const cTarget = canonicalizeProvenance(target)
  const cStep = canonicalizeProvenance(step)
  const oneVal: ProvenanceValue = Object.freeze([Object.freeze([])])
  if (cStep.length === 0) {
    return oneVal
  }
  if (cTarget.length === 0) {
    return Object.freeze([])
  }
  let acc: ProvenanceValue = oneVal
  for (const s of cStep) {
    const diffs: ProvenanceWitnessSet[] = []
    for (const t of cTarget) {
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
  if (g1.nodes.size === 0 && g1.edges.size === 0) {
    if ((fixedNodeMap?.size ?? 0) > 0 || (fixedEdgeMap?.size ?? 0) > 0) {
      return null
    }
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

function isValidGraphIsomorphism(
  g1: TypedGraph,
  g2: TypedGraph,
  iso: GraphIsomorphism,
): boolean {
  if (
    g1.nodes.size !== g2.nodes.size ||
    g1.edges.size !== g2.edges.size ||
    iso.nodeMap.size !== g1.nodes.size ||
    iso.edgeMap.size !== g1.edges.size
  ) {
    return false
  }
  const usedNodes = new Set<string>()
  for (const [u, n1] of g1.nodes.entries()) {
    const v = iso.nodeMap.get(u)
    if (v === undefined || usedNodes.has(v)) {
      return false
    }
    const n2 = g2.nodes.get(v)
    if (n2 === undefined || n1.type !== n2.type || !attrMapsEqual(n1.attrs, n2.attrs)) {
      return false
    }
    usedNodes.add(v)
  }
  const usedEdges = new Set<string>()
  for (const [e1Id, e1] of g1.edges.entries()) {
    const e2Id = iso.edgeMap.get(e1Id)
    if (e2Id === undefined || usedEdges.has(e2Id)) {
      return false
    }
    const e2 = g2.edges.get(e2Id)
    if (
      e2 === undefined ||
      e1.type !== e2.type ||
      iso.nodeMap.get(e1.src) !== e2.src ||
      iso.nodeMap.get(e1.dst) !== e2.dst ||
      !attrMapsEqual(e1.attrs, e2.attrs)
    ) {
      return false
    }
    usedEdges.add(e2Id)
  }
  return true
}

function enumerateGraphIsomorphisms(
  g1: TypedGraph,
  g2: TypedGraph,
  onIso: (iso: GraphIsomorphism) => boolean,
  options?: {
    readonly fixedNodeMap?: ReadonlyMap<string, string>
    readonly fixedEdgeMap?: ReadonlyMap<string, string>
    readonly nodeCompatibility?: (u: string, v: string) => boolean
    readonly edgeCompatibility?: (e1Id: string, e2Id: string) => boolean
  },
): void {
  const fixedNodeMap = options?.fixedNodeMap
  const fixedEdgeMap = options?.fixedEdgeMap
  const nodeCompatibility = options?.nodeCompatibility
  const edgeCompatibility = options?.edgeCompatibility

  if (g1.nodes.size !== g2.nodes.size || g1.edges.size !== g2.edges.size) {
    return
  }
  if (g1.nodes.size === 0 && g1.edges.size === 0) {
    if ((fixedNodeMap?.size ?? 0) > 0 || (fixedEdgeMap?.size ?? 0) > 0) {
      return
    }
    onIso(
      Object.freeze({
        nodeMap: new Map<string, string>(),
        edgeMap: new Map<string, string>(),
      }),
    )
    return
  }

  const rounds = BigInt(g1.nodes.size + 1)
  const wl1 = computeWlColors(g1, rounds)
  const wl2 = computeWlColors(g2, rounds)
  if (wl1.canonicalColorSignature !== wl2.canonicalColorSignature) {
    return
  }

  const adj1 = buildAdjacencyMultisets(g1)
  const adj2 = buildAdjacencyMultisets(g2)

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
    if (nodeCompatibility !== undefined && !nodeCompatibility(u, v)) {
      return false
    }
    const self1 = adj1.sigByPair.get(`${encodeString(u)}->${encodeString(u)}`)
    const self2 = adj2.sigByPair.get(`${encodeString(v)}->${encodeString(v)}`)
    if (!stringArraysEqual(self1, self2)) {
      return false
    }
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

  if (fixedNodeMap !== undefined) {
    const fixedKeys = [...fixedNodeMap.keys()].sort(compareStrings)
    for (const u of fixedKeys) {
      const v = fixedNodeMap.get(u)!
      if (assigned.has(u)) {
        if (assigned.get(u) !== v) {
          return
        }
        continue
      }
      if (usedInG2.has(v) || !isNodePairConsistent(u, v)) {
        return
      }
      assigned.set(u, v)
      usedInG2.add(v)
      assignedList.push(u)
    }
  }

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

  const sortedG1EdgeIds = [...g1.edges.keys()].sort(compareStrings)
  let stopped = false

  const enumerateEdges = (): void => {
    const edgeMap = new Map<string, string>()
    const usedEdgesG2 = new Set<string>()

    if (fixedEdgeMap !== undefined) {
      for (const e1Id of [...fixedEdgeMap.keys()].sort(compareStrings)) {
        const e2Id = fixedEdgeMap.get(e1Id)!
        const e1 = g1.edges.get(e1Id)
        const e2 = g2.edges.get(e2Id)
        if (e1 === undefined || e2 === undefined) {
          return
        }
        if (
          e1.type !== e2.type ||
          assigned.get(e1.src) !== e2.src ||
          assigned.get(e1.dst) !== e2.dst ||
          !attrMapsEqual(e1.attrs, e2.attrs) ||
          (edgeCompatibility !== undefined && !edgeCompatibility(e1Id, e2Id))
        ) {
          return
        }
        if (usedEdgesG2.has(e2Id)) {
          return
        }
        edgeMap.set(e1Id, e2Id)
        usedEdgesG2.add(e2Id)
      }
    }

    const remainingEdges = sortedG1EdgeIds.filter(eid => !edgeMap.has(eid))

    const matchEdge = (eIdx: number): void => {
      if (stopped) {
        return
      }
      if (eIdx === remainingEdges.length) {
        const done = onIso(
          Object.freeze({
            nodeMap: new Map(assigned),
            edgeMap: new Map(edgeMap),
          }),
        )
        if (done) {
          stopped = true
        }
        return
      }
      const e1Id = remainingEdges[eIdx]!
      const e1 = g1.edges.get(e1Id)!
      const mappedPairKey = `${encodeString(assigned.get(e1.src)!)}->${encodeString(assigned.get(e1.dst)!)}`
      const candidates = adj2.byPair.get(mappedPairKey) ?? []
      const sig1 = edgeLabelSignature(e1)
      for (const e2 of candidates) {
        if (usedEdgesG2.has(e2.id) || edgeLabelSignature(e2) !== sig1) {
          continue
        }
        if (edgeCompatibility !== undefined && !edgeCompatibility(e1Id, e2.id)) {
          continue
        }
        edgeMap.set(e1Id, e2.id)
        usedEdgesG2.add(e2.id)
        matchEdge(eIdx + 1)
        usedEdgesG2.delete(e2.id)
        edgeMap.delete(e1Id)
        if (stopped) {
          return
        }
      }
    }

    matchEdge(0)
  }

  const search = (idx: number): void => {
    if (stopped) {
      return
    }
    if (idx === remaining.length) {
      enumerateEdges()
      return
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
      search(idx + 1)
      assignedList.pop()
      usedInG2.delete(v)
      assigned.delete(u)
      if (stopped) {
        return
      }
    }
  }

  search(0)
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

  // 3. Identification condition:
  //    (a) any host element hit by >= 2 distinct LHS elements where at least one is deleted fails closed;
  //    (b) any host element hit by >= 2 distinct preserved K elements with conflicting concrete RHS/K
  //        attribute values fails closed (attributed adhesive pushout identification condition).
  const hostNodeKPreimages = new Map<
    string,
    Array<{ readonly kId: string; readonly lId: string; readonly rId: string }>
  >()
  for (const kNodeId of [...rule.interfaceGraph.nodes.keys()].sort(compareStrings)) {
    const lId = rule.lhsInclusion.get(kNodeId)
    const rId = rule.rhsInclusion.get(kNodeId)
    if (lId === undefined || rId === undefined) {
      continue
    }
    const hNodeId = match.nodeMap.get(lId)
    if (hNodeId === undefined) {
      continue
    }
    let list = hostNodeKPreimages.get(hNodeId)
    if (list === undefined) {
      list = []
      hostNodeKPreimages.set(hNodeId, list)
    }
    list.push({ kId: kNodeId, lId, rId })
  }

  const hostEdgeKPreimages = new Map<
    string,
    Array<{ readonly kId: string; readonly lId: string; readonly rId: string }>
  >()
  for (const kEdgeId of [...rule.interfaceGraph.edges.keys()].sort(compareStrings)) {
    const lId = resolveLhsEdgeTarget(rule, kEdgeId)
    const rId = resolveRhsEdgeTarget(rule, kEdgeId)
    if (lId === undefined || rId === undefined) {
      continue
    }
    const hEdgeId = match.edgeMap.get(lId)
    if (hEdgeId === undefined) {
      continue
    }
    let list = hostEdgeKPreimages.get(hEdgeId)
    if (list === undefined) {
      list = []
      hostEdgeKPreimages.set(hEdgeId, list)
    }
    list.push({ kId: kEdgeId, lId, rId })
  }

  for (const hNodeId of [...hostNodePreimages.keys()].sort(compareStrings)) {
    const pre = hostNodePreimages.get(hNodeId)!
    if (pre.length > 1) {
      const anyDeleted = pre.some(lId => !preservedLhsNodes.has(lId))
      if (anyDeleted) {
        identificationViolations.push(
          `Node identification violation at host '${hNodeId}' from LHS nodes [${pre.join(', ')}]`,
        )
      } else {
        const kPre = hostNodeKPreimages.get(hNodeId) ?? []
        if (kPre.length > 1) {
          const concreteAttrByKey = new Map<string, { readonly val: GraphAttrValue; readonly kId: string }>()
          for (const entry of kPre) {
            const kNode = rule.interfaceGraph.nodes.get(entry.kId)
            const rNode = rule.rhs.nodes.get(entry.rId)
            const checkAttrSource = (attrs: GraphAttrMap | undefined): void => {
              if (attrs === undefined) {
                return
              }
              for (const aKey of Object.keys(attrs).sort(compareStrings)) {
                const val = attrs[aKey]
                if (val === undefined || val === ATTR_WILDCARD) {
                  continue
                }
                const prev = concreteAttrByKey.get(aKey)
                if (prev !== undefined && prev.val !== val) {
                  identificationViolations.push(
                    `Node attribute identification conflict at host '${hNodeId}' attr '${aKey}': K '${prev.kId}' (${encodeAttrValue(prev.val)}) vs K '${entry.kId}' (${encodeAttrValue(val)})`,
                  )
                } else if (prev === undefined) {
                  concreteAttrByKey.set(aKey, { val, kId: entry.kId })
                }
              }
            }
            checkAttrSource(kNode?.attrs)
            checkAttrSource(rNode?.attrs)
          }
        }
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
      } else {
        const kPre = hostEdgeKPreimages.get(hEdgeId) ?? []
        if (kPre.length > 1) {
          const concreteAttrByKey = new Map<string, { readonly val: GraphAttrValue; readonly kId: string }>()
          for (const entry of kPre) {
            const kEdge = rule.interfaceGraph.edges.get(entry.kId)
            const rEdge = rule.rhs.edges.get(entry.rId)
            const checkAttrSource = (attrs: GraphAttrMap | undefined): void => {
              if (attrs === undefined) {
                return
              }
              for (const aKey of Object.keys(attrs).sort(compareStrings)) {
                const val = attrs[aKey]
                if (val === undefined || val === ATTR_WILDCARD) {
                  continue
                }
                const prev = concreteAttrByKey.get(aKey)
                if (prev !== undefined && prev.val !== val) {
                  identificationViolations.push(
                    `Edge attribute identification conflict at host '${hEdgeId}' attr '${aKey}': K '${prev.kId}' (${encodeAttrValue(prev.val)}) vs K '${entry.kId}' (${encodeAttrValue(val)})`,
                  )
                } else if (prev === undefined) {
                  concreteAttrByKey.set(aKey, { val, kId: entry.kId })
                }
              }
            }
            checkAttrSource(kEdge?.attrs)
            checkAttrSource(rEdge?.attrs)
          }
        }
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

interface AttrKeyEntry {
  readonly kind: 'node' | 'edge'
  readonly id: string
  readonly key: string
  readonly fullKey: string
}

interface RuleMatchAttrFootprint {
  readonly readAttrKeys: ReadonlySet<string>
  readonly writeAttrKeys: ReadonlySet<string>
  readonly readAttrEntries: readonly AttrKeyEntry[]
  readonly writeAttrEntries: readonly AttrKeyEntry[]
  readonly readAllAttrsNodeIds: ReadonlySet<string>
  readonly readAllAttrsEdgeIds: ReadonlySet<string>
  readonly readNodeIds: ReadonlySet<string>
  readonly readEdgeIds: ReadonlySet<string>
  readonly writeNodeIds: ReadonlySet<string>
  readonly writeEdgeIds: ReadonlySet<string>
  readonly queriedMissingNodeIds: ReadonlySet<string>
  readonly queriedMissingEdgeIds: ReadonlySet<string>
  readonly readsWholeGraph: boolean
  readonly mutatesStructure: boolean
  readonly hookThrew: boolean
}

function collectRuleMatchAttrFootprint(
  host: TypedGraph,
  rule: DpoRule,
  match: DpoMatch,
): RuleMatchAttrFootprint {
  const readAttrKeys = new Set<string>()
  const writeAttrKeys = new Set<string>()
  const readAttrEntries: AttrKeyEntry[] = []
  const writeAttrEntries: AttrKeyEntry[] = []
  const readAllAttrsNodeIds = new Set<string>()
  const readAllAttrsEdgeIds = new Set<string>()
  const readNodeIds = new Set<string>()
  const readEdgeIds = new Set<string>()
  const writeNodeIds = new Set<string>()
  const writeEdgeIds = new Set<string>()
  const queriedMissingNodeIds = new Set<string>()
  const queriedMissingEdgeIds = new Set<string>()
  let readsWholeGraph = false
  let hookThrew = false

  const recordReadAttr = (kind: 'node' | 'edge', id: string, key: string): void => {
    const fullKey = `${kind}:${id}.${key}`
    if (!readAttrKeys.has(fullKey)) {
      readAttrKeys.add(fullKey)
      readAttrEntries.push({ kind, id, key, fullKey })
    }
  }

  const recordWriteAttr = (kind: 'node' | 'edge', id: string, key: string): void => {
    const fullKey = `${kind}:${id}.${key}`
    if (!writeAttrKeys.has(fullKey)) {
      writeAttrKeys.add(fullKey)
      writeAttrEntries.push({ kind, id, key, fullKey })
    }
    if (kind === 'node') {
      writeNodeIds.add(id)
    } else {
      writeEdgeIds.add(id)
    }
  }

  for (const [lNodeId, hNodeId] of match.nodeMap.entries()) {
    readNodeIds.add(hNodeId)
    const lNode = rule.lhs.nodes.get(lNodeId)
    if (lNode !== undefined) {
      for (const key of Object.keys(lNode.attrs)) {
        recordReadAttr('node', hNodeId, key)
      }
    }
  }
  for (const [lEdgeId, hEdgeId] of match.edgeMap.entries()) {
    readEdgeIds.add(hEdgeId)
    const lEdge = rule.lhs.edges.get(lEdgeId)
    if (lEdge !== undefined) {
      for (const key of Object.keys(lEdge.attrs)) {
        recordReadAttr('edge', hEdgeId, key)
      }
    }
  }

  // Static RHS concrete attribute writes on preserved K elements:
  // Record EVERY concrete (non-wildcard) RHS attribute unconditionally unless L
  // already requires that exact same concrete value (pure read-preservation).
  for (const kNodeId of rule.interfaceGraph.nodes.keys()) {
    const lId = rule.lhsInclusion.get(kNodeId)
    const rId = rule.rhsInclusion.get(kNodeId)
    if (lId === undefined || rId === undefined) {
      continue
    }
    const hId = match.nodeMap.get(lId)
    const lNode = rule.lhs.nodes.get(lId)
    const rNode = rule.rhs.nodes.get(rId)
    const hNode = hId !== undefined ? host.nodes.get(hId) : undefined
    if (hId !== undefined && rNode !== undefined && hNode !== undefined) {
      for (const key of Object.keys(rNode.attrs)) {
        const val = rNode.attrs[key]!
        if (val === ATTR_WILDCARD) {
          continue
        }
        const lVal = lNode?.attrs[key]
        const isPureReadPreserve =
          lVal !== undefined && lVal !== ATTR_WILDCARD && lVal === val && hNode.attrs[key] === val
        if (!isPureReadPreserve) {
          recordWriteAttr('node', hId, key)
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
    const lEdge = rule.lhs.edges.get(lId)
    const rEdge = rule.rhs.edges.get(rId)
    const hEdge = hId !== undefined ? host.edges.get(hId) : undefined
    if (hId !== undefined && rEdge !== undefined && hEdge !== undefined) {
      for (const key of Object.keys(rEdge.attrs)) {
        const val = rEdge.attrs[key]!
        if (val === ATTR_WILDCARD) {
          continue
        }
        const lVal = lEdge?.attrs[key]
        const isPureReadPreserve =
          lVal !== undefined && lVal !== ATTR_WILDCARD && lVal === val && hEdge.attrs[key] === val
        if (!isPureReadPreserve) {
          recordWriteAttr('edge', hId, key)
        }
      }
    }
  }

  // Proxy-tracked read-only host view to capture exact reads inside opaque guard / attrUpdate hooks
  const buildTrackedHost = (): TypedGraph => {
    const wrapAttrs = (
      kind: 'node' | 'edge',
      elemId: string,
      attrs: GraphAttrMap,
    ): GraphAttrMap =>
      new Proxy(attrs, {
        get(target, prop, receiver) {
          if (
            typeof prop === 'string' &&
            (Object.prototype.hasOwnProperty.call(target, prop) || !(prop in Object.prototype))
          ) {
            recordReadAttr(kind, elemId, prop)
          }
          return Reflect.get(target, prop, receiver)
        },
        has(target, prop) {
          if (typeof prop === 'string') {
            recordReadAttr(kind, elemId, prop)
          }
          return Reflect.has(target, prop)
        },
        ownKeys(target) {
          if (kind === 'node') {
            readAllAttrsNodeIds.add(elemId)
          } else {
            readAllAttrsEdgeIds.add(elemId)
          }
          recordReadAttr(kind, elemId, '*')
          return Reflect.ownKeys(target)
        },
        getOwnPropertyDescriptor(target, prop) {
          if (typeof prop === 'string') {
            recordReadAttr(kind, elemId, prop)
          }
          return Reflect.getOwnPropertyDescriptor(target, prop)
        },
      })

    const wrapNode = (n: GraphNode): GraphNode =>
      Object.freeze({
        id: n.id,
        type: n.type,
        attrs: wrapAttrs('node', n.id, n.attrs),
      })

    const wrapEdge = (e: GraphEdge): GraphEdge =>
      Object.freeze({
        id: e.id,
        type: e.type,
        src: e.src,
        dst: e.dst,
        attrs: wrapAttrs('edge', e.id, e.attrs),
      })

    const nodesProxy = new Proxy(host.nodes, {
      get(target, prop) {
        if (prop === 'get') {
          return (id: string): GraphNode | undefined => {
            readNodeIds.add(id)
            const n = target.get(id)
            if (n === undefined) {
              queriedMissingNodeIds.add(id)
              return undefined
            }
            return wrapNode(n)
          }
        }
        if (prop === 'has') {
          return (id: string): boolean => {
            readNodeIds.add(id)
            const present = target.has(id)
            if (!present) {
              queriedMissingNodeIds.add(id)
            }
            return present
          }
        }
        if (
          prop === 'size' ||
          prop === 'keys' ||
          prop === 'values' ||
          prop === 'entries' ||
          prop === 'forEach' ||
          prop === Symbol.iterator
        ) {
          readsWholeGraph = true
        }
        const val = Reflect.get(target, prop)
        return typeof val === 'function' ? val.bind(target) : val
      },
    })

    const edgesProxy = new Proxy(host.edges, {
      get(target, prop) {
        if (prop === 'get') {
          return (id: string): GraphEdge | undefined => {
            readEdgeIds.add(id)
            const e = target.get(id)
            if (e === undefined) {
              queriedMissingEdgeIds.add(id)
              return undefined
            }
            return wrapEdge(e)
          }
        }
        if (prop === 'has') {
          return (id: string): boolean => {
            readEdgeIds.add(id)
            const present = target.has(id)
            if (!present) {
              queriedMissingEdgeIds.add(id)
            }
            return present
          }
        }
        if (
          prop === 'size' ||
          prop === 'keys' ||
          prop === 'values' ||
          prop === 'entries' ||
          prop === 'forEach' ||
          prop === Symbol.iterator
        ) {
          readsWholeGraph = true
        }
        const val = Reflect.get(target, prop)
        return typeof val === 'function' ? val.bind(target) : val
      },
    })

    return Object.freeze({
      nodes: nodesProxy,
      edges: edgesProxy,
    })
  }

  if (rule.guard !== undefined) {
    const tracked = buildTrackedHost()
    try {
      rule.guard(match, tracked)
    } catch {
      readsWholeGraph = true
      hookThrew = true
    }
  }

  // If dynamic attrUpdate exists, capture BOTH proxy-traced reads AND every written key unconditionally
  if (rule.attrUpdate !== undefined) {
    try {
      const dry = applyDpoRule(host, rule, match)
      if (dry.applied) {
        const tracked = buildTrackedHost()
        const updates = rule.attrUpdate(tracked, match, dry.createdNodeMap, dry.createdEdgeMap)
        if (updates.nodeAttrs !== undefined) {
          for (const [targetId, extraAttrs] of updates.nodeAttrs.entries()) {
            const hostId =
              dry.preservedNodeMap.get(targetId) ?? dry.createdNodeMap.get(targetId) ?? targetId
            if (host.nodes.has(hostId)) {
              writeNodeIds.add(hostId)
            }
            for (const key of Object.keys(extraAttrs)) {
              const val = extraAttrs[key]
              if (val !== undefined && val !== ATTR_WILDCARD) {
                recordWriteAttr('node', hostId, key)
              }
            }
          }
        }
        if (updates.edgeAttrs !== undefined) {
          for (const [targetId, extraAttrs] of updates.edgeAttrs.entries()) {
            const hostId =
              dry.preservedEdgeMap.get(targetId) ?? dry.createdEdgeMap.get(targetId) ?? targetId
            if (host.edges.has(hostId)) {
              writeEdgeIds.add(hostId)
            }
            for (const key of Object.keys(extraAttrs)) {
              const val = extraAttrs[key]
              if (val !== undefined && val !== ATTR_WILDCARD) {
                recordWriteAttr('edge', hostId, key)
              }
            }
          }
        }
        for (const [hId, before] of host.nodes.entries()) {
          const after = dry.result.nodes.get(hId)
          if (after === undefined) {
            continue
          }
          const allKeys = new Set([...Object.keys(before.attrs), ...Object.keys(after.attrs)])
          for (const key of allKeys) {
            if (before.attrs[key] !== after.attrs[key]) {
              recordWriteAttr('node', hId, key)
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
              recordWriteAttr('edge', hId, key)
            }
          }
        }
      }
    } catch {
      readsWholeGraph = true
      hookThrew = true
    }
  }

  const mutatesStructure =
    rule.lhs.nodes.size !== rule.interfaceGraph.nodes.size ||
    rule.rhs.nodes.size !== rule.interfaceGraph.nodes.size ||
    rule.lhs.edges.size !== rule.interfaceGraph.edges.size ||
    rule.rhs.edges.size !== rule.interfaceGraph.edges.size

  return {
    readAttrKeys,
    writeAttrKeys,
    readAttrEntries,
    writeAttrEntries,
    readAllAttrsNodeIds,
    readAllAttrsEdgeIds,
    readNodeIds,
    readEdgeIds,
    writeNodeIds,
    writeEdgeIds,
    queriedMissingNodeIds,
    queriedMissingEdgeIds,
    readsWholeGraph,
    mutatesStructure,
    hookThrew,
  }
}

/**
 * Exact Adhesive DPO Parallel Independence checker:
 *   `m1(L1) n m2(L2) subseteq m1(K1) n m2(K2)` (for both nodes and edges)
 *   AND no conflicting attribute/hook read/write on shared preserved elements
 *   AND direct both-order commutation & applicability verification whenever
 *   either rule carries an opaque `guard` or `attrUpdate`.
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

  const del1Nodes = new Set<string>()
  for (const hNode of m1Nodes) {
    if (!k1Nodes.has(hNode)) {
      del1Nodes.add(hNode)
    }
  }
  const del2Nodes = new Set<string>()
  for (const hNode of m2Nodes) {
    if (!k2Nodes.has(hNode)) {
      del2Nodes.add(hNode)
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

  const del1Edges = new Set<string>()
  for (const hEdge of m1Edges) {
    if (!k1Edges.has(hEdge)) {
      del1Edges.add(hEdge)
    }
  }
  const del2Edges = new Set<string>()
  for (const hEdge of m2Edges) {
    if (!k2Edges.has(hEdge)) {
      del2Edges.add(hEdge)
    }
  }

  const fp1 = collectRuleMatchAttrFootprint(host, r1, m1)
  const fp2 = collectRuleMatchAttrFootprint(host, r2, m2)

  const sharedDeletedNodeSet = new Set<string>()
  for (const hNode of m1Nodes) {
    if (m2Nodes.has(hNode) && (!k1Nodes.has(hNode) || !k2Nodes.has(hNode))) {
      sharedDeletedNodeSet.add(hNode)
    }
  }
  for (const hNode of del1Nodes) {
    if (fp2.readNodeIds.has(hNode) || fp2.writeNodeIds.has(hNode)) {
      sharedDeletedNodeSet.add(hNode)
    }
  }
  for (const hNode of del2Nodes) {
    if (fp1.readNodeIds.has(hNode) || fp1.writeNodeIds.has(hNode)) {
      sharedDeletedNodeSet.add(hNode)
    }
  }
  const sharedDeletedNodes = [...sharedDeletedNodeSet].sort(compareStrings)

  const sharedDeletedEdgeSet = new Set<string>()
  for (const hEdge of m1Edges) {
    if (m2Edges.has(hEdge) && (!k1Edges.has(hEdge) || !k2Edges.has(hEdge))) {
      sharedDeletedEdgeSet.add(hEdge)
    }
  }
  for (const hEdge of del1Edges) {
    if (fp2.readEdgeIds.has(hEdge) || fp2.writeEdgeIds.has(hEdge)) {
      sharedDeletedEdgeSet.add(hEdge)
    }
  }
  for (const hEdge of del2Edges) {
    if (fp1.readEdgeIds.has(hEdge) || fp1.writeEdgeIds.has(hEdge)) {
      sharedDeletedEdgeSet.add(hEdge)
    }
  }
  const sharedDeletedEdges = [...sharedDeletedEdgeSet].sort(compareStrings)

  const attrConflictSet = new Set<string>()
  for (const w1 of fp1.writeAttrEntries) {
    if (
      fp2.readAttrKeys.has(w1.fullKey) ||
      fp2.writeAttrKeys.has(w1.fullKey) ||
      (w1.kind === 'node'
        ? fp2.readAllAttrsNodeIds.has(w1.id)
        : fp2.readAllAttrsEdgeIds.has(w1.id))
    ) {
      attrConflictSet.add(w1.fullKey)
    }
  }
  for (const w2 of fp2.writeAttrEntries) {
    if (
      fp1.readAttrKeys.has(w2.fullKey) ||
      fp1.writeAttrKeys.has(w2.fullKey) ||
      (w2.kind === 'node'
        ? fp1.readAllAttrsNodeIds.has(w2.id)
        : fp1.readAllAttrsEdgeIds.has(w2.id))
    ) {
      attrConflictSet.add(w2.fullKey)
    }
  }

  if (fp1.hookThrew || fp2.hookThrew) {
    attrConflictSet.add('opaque_hook_threw')
  }

  const r1MutatesAny = fp1.mutatesStructure || fp1.writeAttrKeys.size > 0
  const r2MutatesAny = fp2.mutatesStructure || fp2.writeAttrKeys.size > 0
  if ((fp1.readsWholeGraph && r2MutatesAny) || (fp2.readsWholeGraph && r1MutatesAny)) {
    attrConflictSet.add('whole_graph_read_conflict')
  }

  // Whenever either rule carries an opaque guard or attrUpdate, directly verify
  // both-order applicability and surviving-host-pinned isomorphism on `host`.
  const hasOpaqueHook =
    r1.guard !== undefined ||
    r2.guard !== undefined ||
    r1.attrUpdate !== undefined ||
    r2.attrUpdate !== undefined
  if (
    hasOpaqueHook &&
    sharedDeletedNodes.length === 0 &&
    sharedDeletedEdges.length === 0 &&
    attrConflictSet.size === 0
  ) {
    try {
      const s1 = applyDpoRule(host, r1, m1)
      const s12 = s1.applied ? applyDpoRule(s1.result, r2, m2) : null
      const s2 = applyDpoRule(host, r2, m2)
      const s21 = s2.applied ? applyDpoRule(s2.result, r1, m1) : null

      if (
        !s1.applied ||
        s12 === null ||
        !s12.applied ||
        !s2.applied ||
        s21 === null ||
        !s21.applied
      ) {
        attrConflictSet.add('opaque_hook_composition_failed')
      } else {
        const deletedNodesAll = new Set<string>([
          ...s1.deletedHostNodes,
          ...s2.deletedHostNodes,
        ])
        const deletedEdgesAll = new Set<string>([
          ...s1.deletedHostEdges,
          ...s2.deletedHostEdges,
        ])
        const survivingNodes = new Map<string, string>()
        for (const hId of host.nodes.keys()) {
          if (
            !deletedNodesAll.has(hId) &&
            s12.result.nodes.has(hId) &&
            s21.result.nodes.has(hId)
          ) {
            survivingNodes.set(hId, hId)
          }
        }
        const survivingEdges = new Map<string, string>()
        for (const eId of host.edges.keys()) {
          if (
            !deletedEdgesAll.has(eId) &&
            s12.result.edges.has(eId) &&
            s21.result.edges.has(eId)
          ) {
            survivingEdges.set(eId, eId)
          }
        }
        const commIso = findGraphIsomorphism(
          s12.result,
          s21.result,
          survivingNodes,
          survivingEdges,
        )
        if (commIso === null) {
          attrConflictSet.add('opaque_hook_non_commuting')
        }
      }
    } catch {
      attrConflictSet.add('opaque_hook_threw')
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
  readonly matchNodeIncarnations?: ReadonlyMap<string, string>
  readonly matchEdgeIncarnations?: ReadonlyMap<string, string>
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

function setPairIntersects(a: ReadonlySet<string>, b: ReadonlySet<string>): boolean {
  for (const x of a) {
    if (b.has(x)) {
      return true
    }
  }
  return false
}

interface InternalStepDeps {
  readonly readNodeIncs: ReadonlySet<string>
  readonly deleteNodeIncs: ReadonlySet<string>
  readonly createNodeIncs: ReadonlySet<string>
  readonly readEdgeIncs: ReadonlySet<string>
  readonly deleteEdgeIncs: ReadonlySet<string>
  readonly createEdgeIncs: ReadonlySet<string>
  readonly readAttrIncKeys: ReadonlySet<string>
  readonly writeAttrIncKeys: ReadonlySet<string>
  readonly writeAttrIncOwners: ReadonlySet<string>
  readonly readAllAttrIncOwners: ReadonlySet<string>
  readonly queriedMissingNodes: ReadonlySet<string>
  readonly queriedMissingEdges: ReadonlySet<string>
  readonly readsWholeGraph: boolean
  readonly mutatesAny: boolean
  readonly hookThrew: boolean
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
  const stepDeps: InternalStepDeps[] = []
  let current = initialGraph

  const liveNodeInc = new Map<string, string>()
  for (const nid of initialGraph.nodes.keys()) {
    liveNodeInc.set(nid, `init:${nid}`)
  }
  const liveEdgeInc = new Map<string, string>()
  for (const eid of initialGraph.edges.keys()) {
    liveEdgeInc.set(eid, `init:${eid}`)
  }

  for (let i = 0; i < trace.length; i += 1) {
    const entry = trace[i]!
    const attrFp = collectRuleMatchAttrFootprint(current, entry.rule, entry.match)
    const applied = applyDpoRule(current, entry.rule, entry.match)
    if (!applied.applied) {
      throw new Error(
        `Invalid trace at step ${i} (rule '${entry.rule.name}'): ${applied.reason}`,
      )
    }

    const matchNodeIncarnations = new Map<string, string>()
    for (const [lId, hId] of entry.match.nodeMap.entries()) {
      matchNodeIncarnations.set(lId, liveNodeInc.get(hId) ?? `init:${hId}`)
    }
    const matchEdgeIncarnations = new Map<string, string>()
    for (const [lId, hId] of entry.match.edgeMap.entries()) {
      matchEdgeIncarnations.set(lId, liveEdgeInc.get(hId) ?? `init:${hId}`)
    }

    const readsNodesBase = sortedUniqueStrings([
      ...entry.match.nodeMap.values(),
      ...attrFp.readNodeIds,
      ...attrFp.writeNodeIds,
    ])
    const readsEdges = sortedUniqueStrings([
      ...entry.match.edgeMap.values(),
      ...attrFp.readEdgeIds,
      ...attrFp.writeEdgeIds,
    ])
    const createsNodes = sortedUniqueStrings([...applied.createdNodeMap.values()])
    const createsEdges = sortedUniqueStrings([...applied.createdEdgeMap.values()])

    // Also include endpoints of deleted/created edges as touched nodes so dangling-edge
    // dependencies are strictly captured even if an endpoint was matched only via edge!
    const touchedEndpointNodes = new Set<string>(readsNodesBase)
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

    const readNodeIncs = new Set<string>()
    for (const nid of touchedEndpointNodes) {
      const inc = liveNodeInc.get(nid)
      if (inc !== undefined) {
        readNodeIncs.add(inc)
      }
    }
    const readEdgeIncs = new Set<string>()
    for (const eid of readsEdges) {
      const inc = liveEdgeInc.get(eid)
      if (inc !== undefined) {
        readEdgeIncs.add(inc)
      }
    }

    const deleteNodeIncs = new Set<string>()
    for (const nid of applied.deletedHostNodes) {
      const inc = liveNodeInc.get(nid)
      if (inc !== undefined) {
        deleteNodeIncs.add(inc)
      }
    }
    const deleteEdgeIncs = new Set<string>()
    for (const eid of applied.deletedHostEdges) {
      const inc = liveEdgeInc.get(eid)
      if (inc !== undefined) {
        deleteEdgeIncs.add(inc)
      }
    }

    const readAttrIncKeys = new Set<string>()
    for (const a of attrFp.readAttrEntries) {
      const inc = a.kind === 'node' ? liveNodeInc.get(a.id) : liveEdgeInc.get(a.id)
      if (inc !== undefined) {
        readAttrIncKeys.add(`${a.kind}:${encodeString(inc)}:${encodeString(a.key)}`)
      }
    }
    const readAllAttrIncOwners = new Set<string>()
    for (const nid of attrFp.readAllAttrsNodeIds) {
      const inc = liveNodeInc.get(nid)
      if (inc !== undefined) {
        readAllAttrIncOwners.add(`node:${encodeString(inc)}`)
      }
    }
    for (const eid of attrFp.readAllAttrsEdgeIds) {
      const inc = liveEdgeInc.get(eid)
      if (inc !== undefined) {
        readAllAttrIncOwners.add(`edge:${encodeString(inc)}`)
      }
    }

    const writeAttrIncKeys = new Set<string>()
    const writeAttrIncOwners = new Set<string>()
    for (const a of attrFp.writeAttrEntries) {
      const inc = a.kind === 'node' ? liveNodeInc.get(a.id) : liveEdgeInc.get(a.id)
      if (inc !== undefined) {
        writeAttrIncKeys.add(`${a.kind}:${encodeString(inc)}:${encodeString(a.key)}`)
        writeAttrIncOwners.add(`${a.kind}:${encodeString(inc)}`)
      }
    }

    // Advance live incarnation maps after deletions and creations
    for (const nid of applied.deletedHostNodes) {
      liveNodeInc.delete(nid)
    }
    for (const eid of applied.deletedHostEdges) {
      liveEdgeInc.delete(eid)
    }
    const createNodeIncs = new Set<string>()
    for (const [rhsId, createdHostId] of applied.createdNodeMap.entries()) {
      const inc = `step:${i}:${rhsId}`
      liveNodeInc.set(createdHostId, inc)
      createNodeIncs.add(inc)
    }
    const createEdgeIncs = new Set<string>()
    for (const [rhsId, createdHostId] of applied.createdEdgeMap.entries()) {
      const inc = `step:${i}:${rhsId}`
      liveEdgeInc.set(createdHostId, inc)
      createEdgeIncs.add(inc)
    }

    // Also include newly created elements if attrUpdate wrote to them
    for (const a of attrFp.writeAttrEntries) {
      const inc = a.kind === 'node' ? liveNodeInc.get(a.id) : liveEdgeInc.get(a.id)
      if (inc !== undefined) {
        writeAttrIncKeys.add(`${a.kind}:${encodeString(inc)}:${encodeString(a.key)}`)
        writeAttrIncOwners.add(`${a.kind}:${encodeString(inc)}`)
      }
    }

    stepDeps.push({
      readNodeIncs,
      deleteNodeIncs,
      createNodeIncs,
      readEdgeIncs,
      deleteEdgeIncs,
      createEdgeIncs,
      readAttrIncKeys,
      writeAttrIncKeys,
      writeAttrIncOwners,
      readAllAttrIncOwners,
      queriedMissingNodes: attrFp.queriedMissingNodeIds,
      queriedMissingEdges: attrFp.queriedMissingEdgeIds,
      readsWholeGraph: attrFp.readsWholeGraph,
      mutatesAny: attrFp.mutatesStructure || attrFp.writeAttrKeys.size > 0,
      hookThrew: attrFp.hookThrew,
    })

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
        matchNodeIncarnations,
        matchEdgeIncarnations,
      }),
    )
    current = applied.result
  }

  const n = steps.length
  const rawSucc: Set<number>[] = Array.from({ length: n }, () => new Set<number>())

  for (let i = 0; i < n; i += 1) {
    const si = steps[i]!
    const di = stepDeps[i]!
    const siDeletesNodes = new Set<string>(si.deletesNodes)
    const siDeletesEdges = new Set<string>(si.deletesEdges)
    const siHasOpaqueGuard = si.rule.guard !== undefined

    for (let j = i + 1; j < n; j += 1) {
      const sj = steps[j]!
      const dj = stepDeps[j]!
      const sjHasOpaqueGuard = sj.rule.guard !== undefined

      let dependent = false
      // Guard barrier, hook exception barrier, or whole-graph read barrier
      if (
        siHasOpaqueGuard ||
        sjHasOpaqueGuard ||
        di.hookThrew ||
        dj.hookThrew ||
        (di.readsWholeGraph && dj.mutatesAny) ||
        (dj.readsWholeGraph && di.mutatesAny)
      ) {
        dependent = true
      }
      // Create -> Use/Delete (RAW) on exact node/edge incarnations
      if (
        !dependent &&
        (setPairIntersects(dj.readNodeIncs, di.createNodeIncs) ||
          setPairIntersects(dj.deleteNodeIncs, di.createNodeIncs) ||
          setPairIntersects(dj.readEdgeIncs, di.createEdgeIncs) ||
          setPairIntersects(dj.deleteEdgeIncs, di.createEdgeIncs))
      ) {
        dependent = true
      }
      // Use -> Delete (WAR) on exact node/edge incarnations (includes dangling-edge safety)
      if (
        !dependent &&
        (setPairIntersects(dj.deleteNodeIncs, di.readNodeIncs) ||
          setPairIntersects(dj.deleteEdgeIncs, di.readEdgeIncs))
      ) {
        dependent = true
      }
      // Delete -> Any touch on incarnations, Delete -> Create / Create-after-queriedMissing,
      // and Delete -> queriedMissing anti-dependencies on raw IDs
      if (
        !dependent &&
        (setPairIntersects(dj.readNodeIncs, di.deleteNodeIncs) ||
          setPairIntersects(dj.deleteNodeIncs, di.deleteNodeIncs) ||
          setPairIntersects(dj.readEdgeIncs, di.deleteEdgeIncs) ||
          setPairIntersects(dj.deleteEdgeIncs, di.deleteEdgeIncs) ||
          setsIntersect(sj.createsNodes, siDeletesNodes) ||
          setsIntersect(sj.createsEdges, siDeletesEdges) ||
          setsIntersect(sj.createsNodes, di.queriedMissingNodes) ||
          setsIntersect(sj.createsEdges, di.queriedMissingEdges) ||
          setsIntersect(si.deletesNodes, dj.queriedMissingNodes) ||
          setsIntersect(si.deletesEdges, dj.queriedMissingEdges))
      ) {
        dependent = true
      }
      // Attribute RAW / WAR / WAW on exact incarnation-scoped keys (plus readAllAttrs wildcards)
      if (
        !dependent &&
        (setPairIntersects(dj.readAttrIncKeys, di.writeAttrIncKeys) ||
          setPairIntersects(dj.writeAttrIncKeys, di.writeAttrIncKeys) ||
          setPairIntersects(dj.writeAttrIncKeys, di.readAttrIncKeys) ||
          setPairIntersects(dj.readAllAttrIncOwners, di.writeAttrIncOwners) ||
          setPairIntersects(dj.writeAttrIncOwners, di.readAllAttrIncOwners))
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

  const incarnationToHostNode = new Map<string, string>()
  for (const nid of initialGraph.nodes.keys()) {
    incarnationToHostNode.set(`init:${nid}`, nid)
  }
  const incarnationToHostEdge = new Map<string, string>()
  for (const eid of initialGraph.edges.keys()) {
    incarnationToHostEdge.set(`init:${eid}`, eid)
  }
  const nodeRemap = new Map<string, string>()
  const edgeRemap = new Map<string, string>()
  let current = initialGraph

  const resolveStepMatch = (step: PlanStep): DpoMatch => {
    if (
      step.matchNodeIncarnations !== undefined &&
      step.matchEdgeIncarnations !== undefined
    ) {
      const newNodeMap = new Map<string, string>()
      for (const [lId, hId] of step.match.nodeMap.entries()) {
        const inc = step.matchNodeIncarnations.get(lId)
        const resolved =
          inc !== undefined
            ? (incarnationToHostNode.get(inc) ?? hId)
            : (nodeRemap.get(hId) ?? hId)
        newNodeMap.set(lId, resolved)
      }
      const newEdgeMap = new Map<string, string>()
      for (const [lId, hId] of step.match.edgeMap.entries()) {
        const inc = step.matchEdgeIncarnations.get(lId)
        const resolved =
          inc !== undefined
            ? (incarnationToHostEdge.get(inc) ?? hId)
            : (edgeRemap.get(hId) ?? hId)
        newEdgeMap.set(lId, resolved)
      }
      return Object.freeze({ nodeMap: newNodeMap, edgeMap: newEdgeMap })
    }
    return remapMatchIds(step.match, nodeRemap, edgeRemap)
  }

  const recordStepCreations = (
    step: PlanStep,
    createdNodeMap: ReadonlyMap<string, string>,
    createdEdgeMap: ReadonlyMap<string, string>,
  ): void => {
    for (const [rhsId, actualHostId] of createdNodeMap.entries()) {
      incarnationToHostNode.set(`step:${step.id}:${rhsId}`, actualHostId)
    }
    for (const [rhsId, actualHostId] of createdEdgeMap.entries()) {
      incarnationToHostEdge.set(`step:${step.id}:${rhsId}`, actualHostId)
    }
    for (const [rhsId, recordedHostId] of step.expectedCreatedNodeMap.entries()) {
      const actualHostId = createdNodeMap.get(rhsId)
      if (actualHostId !== undefined) {
        nodeRemap.set(recordedHostId, actualHostId)
      }
    }
    for (const [rhsId, recordedHostId] of step.expectedCreatedEdgeMap.entries()) {
      const actualHostId = createdEdgeMap.get(rhsId)
      if (actualHostId !== undefined) {
        edgeRemap.set(recordedHostId, actualHostId)
      }
    }
  }

  if (mode === 'wave_parallel') {
    for (const wave of waves) {
      // Verify pairwise parallel independence among remapped steps within the wave
      const waveSteps = wave.stepIds.map(id => stepById.get(id)!)
      const remappedMatches = waveSteps.map(s => resolveStepMatch(s))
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
        recordStepCreations(step, res.createdNodeMap, res.createdEdgeMap)
        current = res.result
      }
    }
  } else {
    for (const stepId of executionOrder) {
      const step = stepById.get(stepId)!
      const m = resolveStepMatch(step)
      const res = applyDpoRule(current, step.rule, m)
      if (!res.applied) {
        throw new Error(
          `Step ${step.id} ('${step.rule.name}') failed under ${mode}: ${res.reason}`,
        )
      }
      recordStepCreations(step, res.createdNodeMap, res.createdEdgeMap)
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
  /** Optional host node IDs allowed to mutate while remaining fixed in isomorphism deduplication */
  readonly pinnedNodes?: ReadonlySet<string>
  /** Optional host edge IDs allowed to mutate while remaining fixed in isomorphism deduplication */
  readonly pinnedEdges?: ReadonlySet<string>
}

export type PartialOrderPlannerOptions = DpoPlanProblem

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
  if (fp.hookThrew) {
    return false
  }
  if (hasNodes) {
    for (const hId of fp.writeNodeIds) {
      if (protectedNodes.has(hId)) {
        return false
      }
    }
  }
  if (hasEdges) {
    for (const hId of fp.writeEdgeIds) {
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
  readonly isGoal: boolean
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
    if (a.isGoal !== b.isGoal) {
      return a.isGoal ? -1 : 1
    }
    if (a.depth !== b.depth) {
      return a.depth - b.depth
    }
    return compareBigInts(a.id, b.id)
  })

  const isoPinnedNodeSet = new Set<string>()
  if (problem.protectedNodes !== undefined) {
    for (const nid of problem.protectedNodes) {
      isoPinnedNodeSet.add(nid)
    }
  }
  if (problem.pinnedNodes !== undefined) {
    for (const nid of problem.pinnedNodes) {
      isoPinnedNodeSet.add(nid)
    }
  }
  const isoPinnedEdgeSet = new Set<string>()
  if (problem.protectedEdges !== undefined) {
    for (const eid of problem.protectedEdges) {
      isoPinnedEdgeSet.add(eid)
    }
  }
  if (problem.pinnedEdges !== undefined) {
    for (const eid of problem.pinnedEdges) {
      isoPinnedEdgeSet.add(eid)
    }
  }
  const isoPinnedNodeList =
    isoPinnedNodeSet.size > 0 ? [...isoPinnedNodeSet].sort(compareStrings) : []
  const isoPinnedEdgeList =
    isoPinnedEdgeSet.size > 0 ? [...isoPinnedEdgeSet].sort(compareStrings) : []
  const hasIsoPins = isoPinnedNodeList.length > 0 || isoPinnedEdgeList.length > 0

  const buildIsoPinMaps = (
    g: TypedGraph,
  ): {
    readonly fixedNodeMap: ReadonlyMap<string, string> | undefined
    readonly fixedEdgeMap: ReadonlyMap<string, string> | undefined
  } => {
    if (!hasIsoPins) {
      return { fixedNodeMap: undefined, fixedEdgeMap: undefined }
    }
    const fixedNodeMap = new Map<string, string>()
    for (const nid of isoPinnedNodeList) {
      if (g.nodes.has(nid)) {
        fixedNodeMap.set(nid, nid)
      }
    }
    const fixedEdgeMap = new Map<string, string>()
    for (const eid of isoPinnedEdgeList) {
      if (g.edges.has(eid)) {
        fixedEdgeMap.set(eid, eid)
      }
    }
    return {
      fixedNodeMap: fixedNodeMap.size > 0 ? fixedNodeMap : undefined,
      fixedEdgeMap: fixedEdgeMap.size > 0 ? fixedEdgeMap : undefined,
    }
  }

  const visitedExact = new Map<string, VisitedBucketEntry>()
  const visitedBuckets = new Map<string, VisitedBucketEntry[]>()
  const isoBucketKey = (g: TypedGraph): string => {
    const wl = computeWlColors(g, BigInt(g.nodes.size + 1))
    if (!hasIsoPins) {
      return wl.canonicalColorSignature
    }
    const pnParts: string[] = []
    for (const nid of isoPinnedNodeList) {
      if (g.nodes.has(nid)) {
        pnParts.push(`PN(${encodeString(nid)}=${wl.nodeColors.get(nid)!.toString()})`)
      }
    }
    const peParts: string[] = []
    for (const eid of isoPinnedEdgeList) {
      const e = g.edges.get(eid)
      if (e !== undefined) {
        const srcPin = isoPinnedNodeSet.has(e.src) ? encodeString(e.src) : '*'
        const dstPin = isoPinnedNodeSet.has(e.dst) ? encodeString(e.dst) : '*'
        peParts.push(
          `PE(${encodeString(eid)}=${encodeString(e.type)},${srcPin}->${dstPin},${wl.nodeColors.get(e.src)!.toString()}->${wl.nodeColors.get(e.dst)!.toString()},${canonicalAttrsSignature(e.attrs)})`,
        )
      }
    }
    return `${wl.canonicalColorSignature}|P[${pnParts.join(',')}|${peParts.join(',')}]`
  }

  const makeActionKey = (ruleIndex: number, ruleName: string, match: DpoMatch): string =>
    `${ruleIndex}:${encodeString(ruleName)}:${canonicalMatchSignature(match)}`

  const transportActionKey = (
    act: ConcreteDpoAction,
    nodeMap: ReadonlyMap<string, string>,
    edgeMap: ReadonlyMap<string, string>,
  ): string => {
    const mappedNodes = new Map<string, string>()
    for (const [lId, gId] of act.match.nodeMap.entries()) {
      mappedNodes.set(lId, nodeMap.get(gId) ?? gId)
    }
    const mappedEdges = new Map<string, string>()
    for (const [lId, gId] of act.match.edgeMap.entries()) {
      mappedEdges.set(lId, edgeMap.get(gId) ?? gId)
    }
    return makeActionKey(
      act.ruleIndex,
      act.rule.name,
      Object.freeze({ nodeMap: mappedNodes, edgeMap: mappedEdges }),
    )
  }

  const findVisitedEntry = (g: TypedGraph): VisitedBucketEntry | null => {
    if (!useSymmetry) {
      return visitedExact.get(canonicalGraphSignature(g)) ?? null
    }
    const bKey = isoBucketKey(g)
    const bucket = visitedBuckets.get(bKey)
    if (bucket === undefined) {
      return null
    }
    const { fixedNodeMap, fixedEdgeMap } = buildIsoPinMaps(g)
    for (const entry of bucket) {
      const iso = findGraphIsomorphism(g, entry.graph, fixedNodeMap, fixedEdgeMap)
      if (iso !== null) {
        return entry
      }
    }
    return null
  }

  const recordVisited = (
    g: TypedGraph,
    gCost: DiscreteCost,
    sleep: readonly ConcreteDpoAction[],
  ): {
    readonly shouldPush: boolean
    readonly effectiveSleep: readonly ConcreteDpoAction[]
    readonly effectiveSleepKeys: ReadonlySet<string>
  } => {
    if (!useSymmetry) {
      const sig = canonicalGraphSignature(g)
      const existing = visitedExact.get(sig)
      if (existing !== undefined) {
        if (costCmp(gCost, existing.bestG) >= 0) {
          return {
            shouldPush: false,
            effectiveSleep: Object.freeze([]),
            effectiveSleepKeys: emptySleepKeys,
          }
        }
        existing.bestG = gCost
        return {
          shouldPush: true,
          effectiveSleep: Object.freeze([]),
          effectiveSleepKeys: emptySleepKeys,
        }
      }
      visitedExact.set(sig, { graph: g, bestG: gCost, sleepKeys: emptySleepKeys })
      return {
        shouldPush: true,
        effectiveSleep: Object.freeze([]),
        effectiveSleepKeys: emptySleepKeys,
      }
    }

    const bKey = isoBucketKey(g)
    let bucket = visitedBuckets.get(bKey)
    if (bucket === undefined) {
      bucket = []
      visitedBuckets.set(bKey, bucket)
    }
    const { fixedNodeMap, fixedEdgeMap } = buildIsoPinMaps(g)
    for (const entry of bucket) {
      const iso = findGraphIsomorphism(g, entry.graph, fixedNodeMap, fixedEdgeMap)
      if (iso !== null) {
        const cmp = costCmp(gCost, entry.bestG)
        if (cmp > 0) {
          return {
            shouldPush: false,
            effectiveSleep: Object.freeze([]),
            effectiveSleepKeys: emptySleepKeys,
          }
        }
        const transportedByOrigKey = new Map<string, string>()
        const transportedKeys = new Set<string>()
        for (const s of sleep) {
          const tk = transportActionKey(s, iso.nodeMap, iso.edgeMap)
          transportedByOrigKey.set(s.key, tk)
          transportedKeys.add(tk)
        }
        if (cmp === 0) {
          if (isSubsetKeySet(entry.sleepKeys, transportedKeys)) {
            return {
              shouldPush: false,
              effectiveSleep: Object.freeze([]),
              effectiveSleepKeys: emptySleepKeys,
            }
          }
          const intersectedInEntry = intersectKeySets(entry.sleepKeys, transportedKeys)
          entry.sleepKeys = intersectedInEntry
          const effectiveSleep = sleep.filter(s =>
            intersectedInEntry.has(transportedByOrigKey.get(s.key)!),
          )
          const effectiveSleepKeys = new Set<string>(effectiveSleep.map(s => s.key))
          return {
            shouldPush: true,
            effectiveSleep: Object.freeze(effectiveSleep),
            effectiveSleepKeys,
          }
        }
        entry.bestG = gCost
        entry.sleepKeys = transportedKeys
        const ownSleepKeys = new Set<string>(sleep.map(s => s.key))
        return {
          shouldPush: true,
          effectiveSleep: Object.freeze([...sleep]),
          effectiveSleepKeys: ownSleepKeys,
        }
      }
    }
    const ownSleepKeys = new Set<string>(sleep.map(s => s.key))
    bucket.push({ graph: g, bestG: gCost, sleepKeys: ownSleepKeys })
    return {
      shouldPush: true,
      effectiveSleep: Object.freeze([...sleep]),
      effectiveSleepKeys: ownSleepKeys,
    }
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
    isGoal: false,
  }
  recordVisited(problem.initialGraph, ZERO_COST, Object.freeze([]))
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

  while (!heap.isEmpty()) {
    const node = heap.pop()!

    if (node.isGoal) {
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

    // Skip stale queue entries dominated by a better g-cost path
    const curVisited = findVisitedEntry(node.graph)
    if (curVisited !== null && costCmp(node.gCost, curVisited.bestG) > 0) {
      continue
    }

    if (expansions >= problem.maxExpansions) {
      break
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
        const key = makeActionKey(rIdx, rule.name, match)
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

      // Check isGoal BEFORE recordVisited so a direct goal reached on an
      // otherwise-symmetric child state is never dropped by closed-set dedup.
      const childIsGoal = problem.isGoal(applied.result)
      let effectiveSleep: readonly ConcreteDpoAction[]
      let effectiveSleepKeys: ReadonlySet<string>
      if (childIsGoal) {
        effectiveSleep = Object.freeze([...childSleep])
        effectiveSleepKeys = new Set<string>(childSleep.map(s => s.key))
      } else {
        const visitDecision = recordVisited(applied.result, nextG, childSleep)
        if (!visitDecision.shouldPush) {
          continue
        }
        effectiveSleep = visitDecision.effectiveSleep
        effectiveSleepKeys = visitDecision.effectiveSleepKeys
      }

      const childNode: SearchNode = {
        id: nextNodeId,
        graph: applied.result,
        gCost: nextG,
        fCost: nextF,
        depth: node.depth + 1,
        parent: node,
        incomingAction: Object.freeze({ rule: act.rule, match: act.match }),
        sleep: effectiveSleep,
        sleepKeys: effectiveSleepKeys,
        isGoal: childIsGoal,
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

function isExactIdentityBoundary(b1: TypedGraph, b2: TypedGraph): boolean {
  if (b1.nodes.size !== b2.nodes.size || b1.edges.size !== b2.edges.size) {
    return false
  }
  for (const [id, n1] of b1.nodes.entries()) {
    const n2 = b2.nodes.get(id)
    if (n2 === undefined || n1.type !== n2.type || !attrMapsEqual(n1.attrs, n2.attrs)) {
      return false
    }
  }
  for (const [id, e1] of b1.edges.entries()) {
    const e2 = b2.edges.get(id)
    if (
      e2 === undefined ||
      e1.type !== e2.type ||
      e1.src !== e2.src ||
      e1.dst !== e2.dst ||
      !attrMapsEqual(e1.attrs, e2.attrs)
    ) {
      return false
    }
  }
  return true
}

function buildIdentityIsomorphism(b: TypedGraph): GraphIsomorphism {
  const nodeMap = new Map<string, string>()
  for (const id of [...b.nodes.keys()].sort(compareStrings)) {
    nodeMap.set(id, id)
  }
  const edgeMap = new Map<string, string>()
  for (const id of [...b.edges.keys()].sort(compareStrings)) {
    edgeMap.set(id, id)
  }
  return Object.freeze({ nodeMap, edgeMap })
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
 * Uses exact identity alignment when boundary IDs match, an explicit `boundaryIso`
 * when supplied, or the unique isomorphism for asymmetric renamed boundaries;
 * fails closed if renamed symmetric boundaries have multiple ambiguous alignments.
 */
export function composeCospansWithInjections(
  c1: GraphCospan,
  c2: GraphCospan,
  explicitBoundaryIso?: GraphIsomorphism,
): CospanCompositionWithInjections {
  const v1 = validateCospan(c1)
  if (!v1.valid) {
    throw new Error(`Invalid left cospan '${c1.name}': ${v1.errors.join('; ')}`)
  }
  const v2 = validateCospan(c2)
  if (!v2.valid) {
    throw new Error(`Invalid right cospan '${c2.name}': ${v2.errors.join('; ')}`)
  }

  let boundaryIso: GraphIsomorphism | null = null
  if (explicitBoundaryIso !== undefined) {
    if (!isValidGraphIsomorphism(c1.rightBoundary, c2.leftBoundary, explicitBoundaryIso)) {
      throw new Error(
        `Invalid explicit boundaryIso between '${c1.name}'.rightBoundary and '${c2.name}'.leftBoundary`,
      )
    }
    boundaryIso = explicitBoundaryIso
  } else if (isExactIdentityBoundary(c1.rightBoundary, c2.leftBoundary)) {
    boundaryIso = buildIdentityIsomorphism(c1.rightBoundary)
  } else {
    const foundIsos: GraphIsomorphism[] = []
    enumerateGraphIsomorphisms(c1.rightBoundary, c2.leftBoundary, iso => {
      foundIsos.push(iso)
      return foundIsos.length >= 2
    })
    if (foundIsos.length === 0) {
      throw new Error(
        `Incompatible cospan separator boundaries: '${c1.name}'.rightBoundary is not isomorphic to '${c2.name}'.leftBoundary`,
      )
    }
    if (foundIsos.length > 1) {
      throw new Error(
        `Ambiguous cospan composition: '${c1.name}'.rightBoundary and '${c2.name}'.leftBoundary have renamed symmetric boundaries with multiple isomorphisms; pass an explicit boundaryIso or use matching boundary IDs`,
      )
    }
    boundaryIso = foundIsos[0]!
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

export function composeCospans(
  c1: GraphCospan,
  c2: GraphCospan,
  explicitBoundaryIso?: GraphIsomorphism,
): GraphCospan {
  return composeCospansWithInjections(c1, c2, explicitBoundaryIso).cospan
}

export interface CospanIsomorphismOptions {
  readonly leftBoundaryIso?: GraphIsomorphism
  readonly rightBoundaryIso?: GraphIsomorphism
  readonly allowBoundaryRelabeling?: boolean
}

/**
 * Exact structured cospan isomorphism check: verifies that `a` and `b` share
 * compatible left/right boundaries AND there exists an apex graph isomorphism
 * `phi : a.apex ~= b.apex` commuting strictly with both left and right legs.
 *
 * When left/right boundary IDs coincide identically (and `allowBoundaryRelabeling`
 * is not forced `true`), enforces strict categorical identity boundary commutation;
 * when boundaries are renamed (or `allowBoundaryRelabeling === true`), backtracks
 * over all apex-WL-compatible boundary isomorphisms!
 */
export function areCospansIsomorphic(
  a: GraphCospan,
  b: GraphCospan,
  options?: CospanIsomorphismOptions,
): boolean {
  if (!validateCospan(a).valid || !validateCospan(b).valid) {
    return false
  }
  if (
    a.leftBoundary.nodes.size !== b.leftBoundary.nodes.size ||
    a.leftBoundary.edges.size !== b.leftBoundary.edges.size ||
    a.rightBoundary.nodes.size !== b.rightBoundary.nodes.size ||
    a.rightBoundary.edges.size !== b.rightBoundary.edges.size ||
    a.apex.nodes.size !== b.apex.nodes.size ||
    a.apex.edges.size !== b.apex.edges.size
  ) {
    return false
  }

  const wlApexA = computeWlColors(a.apex, BigInt(a.apex.nodes.size + 1))
  const wlApexB = computeWlColors(b.apex, BigInt(b.apex.nodes.size + 1))
  if (wlApexA.canonicalColorSignature !== wlApexB.canonicalColorSignature) {
    return false
  }

  const leftNodeCompat = (b1NodeId: string, b2NodeId: string): boolean => {
    const aApexId = a.leftMap.get(b1NodeId)
    const bApexId = b.leftMap.get(b2NodeId)
    if (aApexId === undefined || bApexId === undefined) {
      return false
    }
    const aNode = a.apex.nodes.get(aApexId)
    const bNode = b.apex.nodes.get(bApexId)
    if (aNode === undefined || bNode === undefined) {
      return false
    }
    return (
      wlApexA.nodeColors.get(aApexId) === wlApexB.nodeColors.get(bApexId) &&
      aNode.type === bNode.type &&
      attrMapsEqual(aNode.attrs, bNode.attrs)
    )
  }

  const leftEdgeCompat = (b1EdgeId: string, b2EdgeId: string): boolean => {
    const aApexId = resolveCospanLeftEdge(a, b1EdgeId)
    const bApexId = resolveCospanLeftEdge(b, b2EdgeId)
    if (aApexId === undefined || bApexId === undefined) {
      return false
    }
    const aEdge = a.apex.edges.get(aApexId)
    const bEdge = b.apex.edges.get(bApexId)
    if (aEdge === undefined || bEdge === undefined) {
      return false
    }
    return (
      edgeLabelSignature(aEdge) === edgeLabelSignature(bEdge) &&
      wlApexA.nodeColors.get(aEdge.src) === wlApexB.nodeColors.get(bEdge.src) &&
      wlApexA.nodeColors.get(aEdge.dst) === wlApexB.nodeColors.get(bEdge.dst)
    )
  }

  const rightNodeCompat = (b1NodeId: string, b2NodeId: string): boolean => {
    const aApexId = a.rightMap.get(b1NodeId)
    const bApexId = b.rightMap.get(b2NodeId)
    if (aApexId === undefined || bApexId === undefined) {
      return false
    }
    const aNode = a.apex.nodes.get(aApexId)
    const bNode = b.apex.nodes.get(bApexId)
    if (aNode === undefined || bNode === undefined) {
      return false
    }
    return (
      wlApexA.nodeColors.get(aApexId) === wlApexB.nodeColors.get(bApexId) &&
      aNode.type === bNode.type &&
      attrMapsEqual(aNode.attrs, bNode.attrs)
    )
  }

  const rightEdgeCompat = (b1EdgeId: string, b2EdgeId: string): boolean => {
    const aApexId = resolveCospanRightEdge(a, b1EdgeId)
    const bApexId = resolveCospanRightEdge(b, b2EdgeId)
    if (aApexId === undefined || bApexId === undefined) {
      return false
    }
    const aEdge = a.apex.edges.get(aApexId)
    const bEdge = b.apex.edges.get(bApexId)
    if (aEdge === undefined || bEdge === undefined) {
      return false
    }
    return (
      edgeLabelSignature(aEdge) === edgeLabelSignature(bEdge) &&
      wlApexA.nodeColors.get(aEdge.src) === wlApexB.nodeColors.get(bEdge.src) &&
      wlApexA.nodeColors.get(aEdge.dst) === wlApexB.nodeColors.get(bEdge.dst)
    )
  }

  const testPair = (leftIso: GraphIsomorphism, rightIso: GraphIsomorphism): boolean => {
    const fixedNodeMap = new Map<string, string>()
    const usedBApexNodes = new Map<string, string>()
    const fixedEdgeMap = new Map<string, string>()
    const usedBApexEdges = new Map<string, string>()

    const pinNode = (aApexId: string, bApexId: string): boolean => {
      const prev = fixedNodeMap.get(aApexId)
      if (prev !== undefined) {
        return prev === bApexId
      }
      const prevRev = usedBApexNodes.get(bApexId)
      if (prevRev !== undefined && prevRev !== aApexId) {
        return false
      }
      fixedNodeMap.set(aApexId, bApexId)
      usedBApexNodes.set(bApexId, aApexId)
      return true
    }
    const pinEdge = (aApexId: string, bApexId: string): boolean => {
      const prev = fixedEdgeMap.get(aApexId)
      if (prev !== undefined) {
        return prev === bApexId
      }
      const prevRev = usedBApexEdges.get(bApexId)
      if (prevRev !== undefined && prevRev !== aApexId) {
        return false
      }
      fixedEdgeMap.set(aApexId, bApexId)
      usedBApexEdges.set(bApexId, aApexId)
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

  const visitBoundaryIsos = (
    b1: TypedGraph,
    b2: TypedGraph,
    explicitIso: GraphIsomorphism | undefined,
    nodeCompat: (u: string, v: string) => boolean,
    edgeCompat: (e1: string, e2: string) => boolean,
    onIso: (iso: GraphIsomorphism) => boolean,
  ): void => {
    if (explicitIso !== undefined) {
      if (isValidGraphIsomorphism(b1, b2, explicitIso)) {
        onIso(explicitIso)
      }
      return
    }
    const exactId = isExactIdentityBoundary(b1, b2)
    if (options?.allowBoundaryRelabeling === false) {
      if (exactId) {
        onIso(buildIdentityIsomorphism(b1))
      }
      return
    }
    if (options?.allowBoundaryRelabeling !== true && exactId) {
      onIso(buildIdentityIsomorphism(b1))
      return
    }
    enumerateGraphIsomorphisms(b1, b2, onIso, {
      nodeCompatibility: nodeCompat,
      edgeCompatibility: edgeCompat,
    })
  }

  let matched = false
  visitBoundaryIsos(
    a.leftBoundary,
    b.leftBoundary,
    options?.leftBoundaryIso,
    leftNodeCompat,
    leftEdgeCompat,
    leftIso => {
      visitBoundaryIsos(
        a.rightBoundary,
        b.rightBoundary,
        options?.rightBoundaryIso,
        rightNodeCompat,
        rightEdgeCompat,
        rightIso => {
          if (testPair(leftIso, rightIso)) {
            matched = true
            return true
          }
          return false
        },
      )
      return matched
    },
  )

  return matched
}

export interface CospanSubproblemSpec {
  readonly cospan: GraphCospan
  readonly rules: readonly DpoRule[]
  readonly isGoal: (graph: TypedGraph) => boolean
  readonly heuristic?: (graph: TypedGraph) => DiscreteCost
  readonly maxExpansions: bigint
  readonly maxMatchesPerRule?: number
}

export interface DecomposedCospanOptions {
  readonly totalMaxExpansions?: bigint
  readonly boundaryIso?: GraphIsomorphism
}

export interface DecomposedCospanSolution {
  readonly solved: boolean
  readonly leftResult: DpoPlanResult
  readonly rightResult: DpoPlanResult
  readonly totalExpansions: bigint
  readonly gluedInitialCospan: GraphCospan
  readonly gluedFinalCospan: GraphCospan | null
  readonly gluedPlan: PartialOrderPlan | null
  readonly combinedWork: DiscreteCost
  readonly combinedDepth: DiscreteCost
  readonly executedGluedGraph: TypedGraph | null
  readonly executionMatchesGluedFinal: boolean
  readonly reason?: string
}

function collectCospanBoundaryProtection(cospan: GraphCospan): {
  readonly nodes: Set<string>
  readonly edges: Set<string>
} {
  const nodes = new Set<string>()
  const edges = new Set<string>()
  for (const bNodeId of cospan.leftBoundary.nodes.keys()) {
    const hId = cospan.leftMap.get(bNodeId)
    if (hId !== undefined) {
      nodes.add(hId)
    }
  }
  for (const bEdgeId of cospan.leftBoundary.edges.keys()) {
    const hId = resolveCospanLeftEdge(cospan, bEdgeId)
    if (hId !== undefined) {
      edges.add(hId)
    }
  }
  for (const bNodeId of cospan.rightBoundary.nodes.keys()) {
    const hId = cospan.rightMap.get(bNodeId)
    if (hId !== undefined) {
      nodes.add(hId)
    }
  }
  for (const bEdgeId of cospan.rightBoundary.edges.keys()) {
    const hId = resolveCospanRightEdge(cospan, bEdgeId)
    if (hId !== undefined) {
      edges.add(hId)
    }
  }
  return { nodes, edges }
}

/**
 * Cospan-lifted DPO problem decomposition:
 * 1. Verifies and glues initial cospans `c1 ; c2` along their separator interface `M`.
 * 2. Solves the left and right boundary-preserving sub-problems independently on
 *    `c1.apex` and `c2.apex` (protecting BOTH inner separator and outer boundaries,
 *    with full internal partial-order parallelism, pinned isomorphism, and optional
 *    shared cumulative expansion budget `totalMaxExpansions`).
 * 3. Glues both the resulting solved cospans AND lifts their partial-order `(W, D)`
 *    plans into the glued apex `G_1 +_M G_2`, achieving `W = W_1 + W_2` and
 *    `D = max(D_1, D_2)`, and verifies that executing the lifted wave-parallel plan
 *    yields a graph isomorphic to the glued solved apex!
 */
export function solveDecomposedCospanProblem(
  leftSpec: CospanSubproblemSpec,
  rightSpec: CospanSubproblemSpec,
  options?: DecomposedCospanOptions,
): DecomposedCospanSolution {
  if (options?.totalMaxExpansions !== undefined && options.totalMaxExpansions < 0n) {
    throw new Error(
      `totalMaxExpansions must be non-negative, received ${options.totalMaxExpansions.toString()}`,
    )
  }

  const gluedInit = composeCospansWithInjections(
    leftSpec.cospan,
    rightSpec.cospan,
    options?.boundaryIso,
  )

  // Protect BOTH leftBoundary and rightBoundary images in each sub-cospan so neither
  // the shared separator M nor outer cospan boundaries I, O can ever be deleted/mutated.
  const leftProtected = collectCospanBoundaryProtection(leftSpec.cospan)
  const rightProtected = collectCospanBoundaryProtection(rightSpec.cospan)

  const sharedBudget = options?.totalMaxExpansions
  const leftBudget =
    sharedBudget !== undefined && sharedBudget < leftSpec.maxExpansions
      ? sharedBudget
      : leftSpec.maxExpansions

  const leftResult = planDpoPartialOrder({
    initialGraph: leftSpec.cospan.apex,
    rules: leftSpec.rules,
    isGoal: leftSpec.isGoal,
    heuristic: leftSpec.heuristic,
    maxExpansions: leftBudget,
    maxMatchesPerRule: leftSpec.maxMatchesPerRule,
    enableSymmetryReduction: true,
    protectedNodes: leftProtected.nodes,
    protectedEdges: leftProtected.edges,
  })

  let rightBudget = rightSpec.maxExpansions
  if (sharedBudget !== undefined) {
    const remaining =
      sharedBudget > leftResult.expansions ? sharedBudget - leftResult.expansions : 0n
    rightBudget = remaining < rightBudget ? remaining : rightBudget
  }

  const rightResult = planDpoPartialOrder({
    initialGraph: rightSpec.cospan.apex,
    rules: rightSpec.rules,
    isGoal: rightSpec.isGoal,
    heuristic: rightSpec.heuristic,
    maxExpansions: rightBudget,
    maxMatchesPerRule: rightSpec.maxMatchesPerRule,
    enableSymmetryReduction: true,
    protectedNodes: rightProtected.nodes,
    protectedEdges: rightProtected.edges,
  })

  const totalExpansions = leftResult.expansions + rightResult.expansions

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
      totalExpansions,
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
  const gluedFinalCospan = composeCospans(
    leftSolvedCospan,
    rightSolvedCospan,
    options?.boundaryIso,
  )

  // Lift both local partial-order plans into the glued apex via pushout injections
  const liftedTrace: DpoTraceEntry[] = []
  let simGraph = gluedInit.cospan.apex

  const liftSide = (
    localPlan: PartialOrderPlan,
    nodeInj: ReadonlyMap<string, string>,
    edgeInj: ReadonlyMap<string, string>,
  ): void => {
    const incNodeMap = new Map<string, string>()
    for (const [localId, gluedId] of nodeInj.entries()) {
      incNodeMap.set(`init:${localId}`, gluedId)
    }
    const incEdgeMap = new Map<string, string>()
    for (const [localId, gluedId] of edgeInj.entries()) {
      incEdgeMap.set(`init:${localId}`, gluedId)
    }
    const localNodeMap = new Map<string, string>(nodeInj)
    const localEdgeMap = new Map<string, string>(edgeInj)
    const topo = computeTopologicalOrder(localPlan, false)
    const byId = new Map<number, PlanStep>()
    for (const s of localPlan.steps) {
      byId.set(s.id, s)
    }

    for (const stepId of topo) {
      const step = byId.get(stepId)!
      let liftedMatch: DpoMatch
      if (
        step.matchNodeIncarnations !== undefined &&
        step.matchEdgeIncarnations !== undefined
      ) {
        const nm = new Map<string, string>()
        for (const [lId, hId] of step.match.nodeMap.entries()) {
          const inc = step.matchNodeIncarnations.get(lId)
          nm.set(
            lId,
            inc !== undefined ? (incNodeMap.get(inc) ?? hId) : (localNodeMap.get(hId) ?? hId),
          )
        }
        const em = new Map<string, string>()
        for (const [lId, hId] of step.match.edgeMap.entries()) {
          const inc = step.matchEdgeIncarnations.get(lId)
          em.set(
            lId,
            inc !== undefined ? (incEdgeMap.get(inc) ?? hId) : (localEdgeMap.get(hId) ?? hId),
          )
        }
        liftedMatch = Object.freeze({ nodeMap: nm, edgeMap: em })
      } else {
        liftedMatch = remapMatchIds(step.match, localNodeMap, localEdgeMap)
      }
      const applied = applyDpoRule(simGraph, step.rule, liftedMatch)
      if (!applied.applied) {
        throw new Error(
          `Failed to lift step ${stepId} ('${step.rule.name}') into glued cospan apex: ${applied.reason}`,
        )
      }
      for (const [rhsId, gluedCreatedId] of applied.createdNodeMap.entries()) {
        incNodeMap.set(`step:${step.id}:${rhsId}`, gluedCreatedId)
      }
      for (const [rhsId, gluedCreatedId] of applied.createdEdgeMap.entries()) {
        incEdgeMap.set(`step:${step.id}:${rhsId}`, gluedCreatedId)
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
    totalExpansions,
    gluedInitialCospan: gluedInit.cospan,
    gluedFinalCospan,
    gluedPlan: derivedGlued.plan,
    combinedWork: executed.totalWork,
    combinedDepth: executed.criticalPathDepth,
    executedGluedGraph: executed.finalGraph,
    executionMatchesGluedFinal,
  })
}

export interface DiscoverCospanSeparatorOptions {
  readonly maxSeparatorSize?: number
  readonly forbiddenSeparatorNodes?: ReadonlySet<string>
  readonly preferredSeparatorNodes?: ReadonlySet<string>
}

export interface DiscoveredCospanSplit {
  readonly found: boolean
  readonly separatorNodeIds: readonly string[]
  readonly separatorEdgeIds: readonly string[]
  readonly leftInteriorNodeIds: readonly string[]
  readonly rightInteriorNodeIds: readonly string[]
  readonly leftCospan: GraphCospan | null
  readonly rightCospan: GraphCospan | null
  readonly separatorSize: bigint
  readonly balanceDifference: bigint
  readonly compositionVerified: boolean
  readonly reason?: string
}

function absInt(x: number): number {
  return x < 0 ? -x : x
}

function compareStringArraysLex(a: readonly string[], b: readonly string[]): -1 | 0 | 1 {
  const minLen = a.length < b.length ? a.length : b.length
  for (let i = 0; i < minLen; i += 1) {
    const cmp = compareStrings(a[i]!, b[i]!)
    if (cmp !== 0) {
      return cmp
    }
  }
  if (a.length < b.length) {
    return -1
  }
  if (a.length > b.length) {
    return 1
  }
  return 0
}

/**
 * Pure-discrete automatic minimum-vertex-separator & cospan decomposition discovery
 * (`G ≅ (∅ -> G_L <- M) ; (M -> G_R <- ∅)`).
 *
 * Eliminates the need for hand-precomputed `cospanSplit` oracles:
 * - Detects disconnected components (`|M| = 0`).
 * - Computes exact minimum vertex separators via deterministic pure-integer
 *   vertex-split Edmonds-Karp max-flow / min-cut across terminal pairs,
 *   prioritizing separators that avoid `goalNodes`, split `goalNodes` across
 *   both halves, minimize `|M|`, and balance both halves cleanly.
 * - Preserves induced separator edges (and self-loops) inside `M` and self-verifies
 *   `areGraphsIsomorphic(composeCospans(leftCospan, rightCospan).apex, graph)` fail-closed!
 */
export function discoverGraphCospanSeparator(
  graph: TypedGraph,
  goalNodes?: ReadonlySet<string> | readonly string[],
  options?: DiscoverCospanSeparatorOptions,
): DiscoveredCospanSplit {
  const fail = (reason: string): DiscoveredCospanSplit =>
    Object.freeze({
      found: false,
      separatorNodeIds: Object.freeze([]),
      separatorEdgeIds: Object.freeze([]),
      leftInteriorNodeIds: Object.freeze([]),
      rightInteriorNodeIds: Object.freeze([]),
      leftCospan: null,
      rightCospan: null,
      separatorSize: 0n,
      balanceDifference: 0n,
      compositionVerified: false,
      reason,
    })

  const nodeIds = [...graph.nodes.keys()].sort(compareStrings)
  const n = nodeIds.length
  if (n <= 1) {
    return fail('graph_too_small_for_separator')
  }

  const nodeIdx = new Map<string, number>()
  for (let i = 0; i < n; i += 1) {
    nodeIdx.set(nodeIds[i]!, i)
  }

  const goalSet = new Set<string>()
  if (goalNodes !== undefined) {
    for (const gid of goalNodes) {
      if (graph.nodes.has(gid)) {
        goalSet.add(gid)
      }
    }
  }
  const forbiddenSet = options?.forbiddenSeparatorNodes ?? new Set<string>()
  const preferredSet = options?.preferredSeparatorNodes ?? new Set<string>()
  const maxSepSize = options?.maxSeparatorSize

  // Build undirected simple adjacency (ignoring self-loops, collapsing multiedges)
  const adjSet: Set<number>[] = Array.from({ length: n }, () => new Set<number>())
  for (const edge of graph.edges.values()) {
    const u = nodeIdx.get(edge.src)
    const v = nodeIdx.get(edge.dst)
    if (u !== undefined && v !== undefined && u !== v) {
      adjSet[u]!.add(v)
      adjSet[v]!.add(u)
    }
  }
  const adj: readonly number[][] = adjSet.map(s => [...s].sort((a, b) => a - b))

  const connectedComponentsExcluding = (excluded: ReadonlySet<number>): number[][] => {
    const visited = new Uint8Array(n)
    for (const ex of excluded) {
      visited[ex] = 1
    }
    const comps: number[][] = []
    for (let i = 0; i < n; i += 1) {
      if (visited[i] === 1) {
        continue
      }
      const comp: number[] = []
      const queue: number[] = [i]
      visited[i] = 1
      let qHead = 0
      while (qHead < queue.length) {
        const cur = queue[qHead]!
        qHead += 1
        comp.push(cur)
        for (const nxt of adj[cur]!) {
          if (visited[nxt] === 0) {
            visited[nxt] = 1
            queue.push(nxt)
          }
        }
      }
      comp.sort((a, b) => a - b)
      comps.push(comp)
    }
    return comps
  }

  const countGoals = (indices: readonly number[]): number => {
    let count = 0
    for (const idx of indices) {
      if (goalSet.has(nodeIds[idx]!)) {
        count += 1
      }
    }
    return count
  }

  const partitionComponentsBalanced = (
    comps: readonly (readonly number[])[],
    seedLeftCompIdx?: number,
    seedRightCompIdx?: number,
  ): { readonly left: number[]; readonly right: number[] } => {
    const left: number[] = []
    const right: number[] = []
    let leftGoals = 0
    let rightGoals = 0

    const remainingIndices: number[] = []
    for (let c = 0; c < comps.length; c += 1) {
      if (c === seedLeftCompIdx) {
        for (const v of comps[c]!) {
          left.push(v)
        }
        leftGoals += countGoals(comps[c]!)
      } else if (c === seedRightCompIdx) {
        for (const v of comps[c]!) {
          right.push(v)
        }
        rightGoals += countGoals(comps[c]!)
      } else {
        remainingIndices.push(c)
      }
    }

    // Sort remaining components largest-first (by goal count, then vertex count, then min node index)
    remainingIndices.sort((ca, cb) => {
      const ga = countGoals(comps[ca]!)
      const gb = countGoals(comps[cb]!)
      if (ga !== gb) {
        return gb - ga
      }
      const sa = comps[ca]!.length
      const sb = comps[cb]!.length
      if (sa !== sb) {
        return sb - sa
      }
      return comps[ca]![0]! - comps[cb]![0]!
    })

    for (const cIdx of remainingIndices) {
      const comp = comps[cIdx]!
      const compGoals = countGoals(comp)
      let assignLeft: boolean
      if (left.length === 0) {
        assignLeft = true
      } else if (right.length === 0) {
        assignLeft = false
      } else if (goalSet.size >= 2 && leftGoals !== rightGoals) {
        assignLeft = leftGoals < rightGoals
      } else {
        assignLeft = left.length <= right.length
      }
      if (assignLeft) {
        for (const v of comp) {
          left.push(v)
        }
        leftGoals += compGoals
      } else {
        for (const v of comp) {
          right.push(v)
        }
        rightGoals += compGoals
      }
    }

    left.sort((a, b) => a - b)
    right.sort((a, b) => a - b)
    return { left, right }
  }

  interface CandidateSplit {
    readonly sepIds: readonly string[]
    readonly leftIds: readonly string[]
    readonly rightIds: readonly string[]
    readonly splitsGoals: boolean
    readonly goalsInSep: number
    readonly sepSize: number
    readonly preferredHits: number
    readonly goalBalanceDiff: number
    readonly nodeBalanceDiff: number
  }

  const makeCandidate = (
    sepIdx: readonly number[],
    leftIdx: readonly number[],
    rightIdx: readonly number[],
  ): CandidateSplit => {
    const sepIds = sepIdx.map(i => nodeIds[i]!).sort(compareStrings)
    let leftIds = leftIdx.map(i => nodeIds[i]!).sort(compareStrings)
    let rightIds = rightIdx.map(i => nodeIds[i]!).sort(compareStrings)
    // Canonicalize left/right orientation so leftIds[0] < rightIds[0]
    if (
      leftIds.length > 0 &&
      rightIds.length > 0 &&
      compareStrings(leftIds[0]!, rightIds[0]!) > 0
    ) {
      const tmp = leftIds
      leftIds = rightIds
      rightIds = tmp
    }
    let goalL = 0
    for (const id of leftIds) {
      if (goalSet.has(id)) {
        goalL += 1
      }
    }
    let goalR = 0
    for (const id of rightIds) {
      if (goalSet.has(id)) {
        goalR += 1
      }
    }
    let goalsInSep = 0
    let preferredHits = 0
    for (const id of sepIds) {
      if (goalSet.has(id)) {
        goalsInSep += 1
      }
      if (preferredSet.has(id)) {
        preferredHits += 1
      }
    }
    return {
      sepIds,
      leftIds,
      rightIds,
      splitsGoals: goalL > 0 && goalR > 0,
      goalsInSep,
      sepSize: sepIds.length,
      preferredHits,
      goalBalanceDiff: absInt(goalL - goalR),
      nodeBalanceDiff: absInt(leftIds.length - rightIds.length),
    }
  }

  const isBetterCandidate = (cand: CandidateSplit, best: CandidateSplit | null): boolean => {
    if (best === null) {
      return true
    }
    if (goalSet.size >= 2 && cand.splitsGoals !== best.splitsGoals) {
      return cand.splitsGoals
    }
    if (cand.goalsInSep !== best.goalsInSep) {
      return cand.goalsInSep < best.goalsInSep
    }
    if (cand.sepSize !== best.sepSize) {
      return cand.sepSize < best.sepSize
    }
    if (cand.preferredHits !== best.preferredHits) {
      return cand.preferredHits > best.preferredHits
    }
    if (goalSet.size >= 2 && cand.goalBalanceDiff !== best.goalBalanceDiff) {
      return cand.goalBalanceDiff < best.goalBalanceDiff
    }
    if (cand.nodeBalanceDiff !== best.nodeBalanceDiff) {
      return cand.nodeBalanceDiff < best.nodeBalanceDiff
    }
    const sepCmp = compareStringArraysLex(cand.sepIds, best.sepIds)
    if (sepCmp !== 0) {
      return sepCmp < 0
    }
    return compareStringArraysLex(cand.leftIds, best.leftIds) < 0
  }

  let bestCandidate: CandidateSplit | null = null

  // Case 0: Already disconnected graph -> empty separator M = ∅!
  const initialComps = connectedComponentsExcluding(new Set<number>())
  if (initialComps.length >= 2) {
    const part = partitionComponentsBalanced(initialComps)
    if (part.left.length > 0 && part.right.length > 0) {
      bestCandidate = makeCandidate([], part.left, part.right)
    }
  } else {
    // Connected graph: need at least 3 vertices and at least one non-adjacent pair
    if (n <= 2) {
      return fail('complete_graph_no_separator')
    }

    // Exact vertex-split Edmonds-Karp min vertex cut between non-adjacent terminal sets (srcSet, sinkSet)
    const computeMinVertexCutBetweenSets = (
      srcSet: ReadonlySet<number>,
      sinkSet: ReadonlySet<number>,
      avoidGoalsInCut: boolean,
    ): readonly number[] | null => {
      if (srcSet.size === 0 || sinkSet.size === 0) {
        return null
      }
      for (const s of srcSet) {
        if (sinkSet.has(s)) {
          return null
        }
        for (const nb of adj[s]!) {
          if (sinkSet.has(nb)) {
            return null
          }
        }
      }

      const superSrc = 2 * n
      const superSink = 2 * n + 1
      const totalNodes = 2 * n + 2
      const INF_CAP = n + 2
      interface FlowEdge {
        readonly to: number
        readonly rev: number
        cap: number
      }
      const net: FlowEdge[][] = Array.from({ length: totalNodes }, () => [])
      const addEdge = (u: number, v: number, cap: number): void => {
        const uIdx = net[u]!.length
        const vIdx = net[v]!.length
        net[u]!.push({ to: v, rev: vIdx, cap })
        net[v]!.push({ to: u, rev: uIdx, cap: 0 })
      }

      for (let i = 0; i < n; i += 1) {
        const nid = nodeIds[i]!
        const pinned =
          srcSet.has(i) ||
          sinkSet.has(i) ||
          forbiddenSet.has(nid) ||
          (avoidGoalsInCut && goalSet.has(nid))
        addEdge(2 * i, 2 * i + 1, pinned ? INF_CAP : 1)
      }
      for (const s of srcSet) {
        addEdge(superSrc, 2 * s + 1, INF_CAP)
      }
      for (const t of sinkSet) {
        addEdge(2 * t, superSink, INF_CAP)
      }
      for (let u = 0; u < n; u += 1) {
        for (const v of adj[u]!) {
          addEdge(2 * u + 1, 2 * v, INF_CAP)
        }
      }

      let flow = 0
      const capLimit = maxSepSize !== undefined ? maxSepSize : n - 2

      while (true) {
        const parentNode = new Int32Array(totalNodes).fill(-1)
        const parentEdge = new Int32Array(totalNodes).fill(-1)
        const queue: number[] = [superSrc]
        parentNode[superSrc] = superSrc
        let qHead = 0
        while (qHead < queue.length && parentNode[superSink] === -1) {
          const u = queue[qHead]!
          qHead += 1
          const edges = net[u]!
          for (let ei = 0; ei < edges.length; ei += 1) {
            const e = edges[ei]!
            if (e.cap > 0 && parentNode[e.to] === -1) {
              parentNode[e.to] = u
              parentEdge[e.to] = ei
              queue.push(e.to)
            }
          }
        }
        if (parentNode[superSink] === -1) {
          break
        }
        let aug = INF_CAP
        let cur = superSink
        while (cur !== superSrc) {
          const p = parentNode[cur]!
          const ei = parentEdge[cur]!
          const e = net[p]![ei]!
          if (e.cap < aug) {
            aug = e.cap
          }
          cur = p
        }
        if (aug >= INF_CAP || flow + aug > capLimit) {
          return null
        }
        flow += aug
        cur = superSink
        while (cur !== superSrc) {
          const p = parentNode[cur]!
          const ei = parentEdge[cur]!
          const e = net[p]![ei]!
          e.cap -= aug
          net[cur]![e.rev]!.cap += aug
          cur = p
        }
      }

      if (flow === 0 || flow >= INF_CAP || flow > capLimit) {
        return null
      }

      // Residual BFS from superSrc to extract exact minimum vertex cut
      const reachable = new Uint8Array(totalNodes)
      const q: number[] = [superSrc]
      reachable[superSrc] = 1
      let qHead = 0
      while (qHead < q.length) {
        const u = q[qHead]!
        qHead += 1
        for (const e of net[u]!) {
          if (e.cap > 0 && reachable[e.to] === 0) {
            reachable[e.to] = 1
            q.push(e.to)
          }
        }
      }

      const sep: number[] = []
      for (let i = 0; i < n; i += 1) {
        if (
          !srcSet.has(i) &&
          !sinkSet.has(i) &&
          reachable[2 * i] === 1 &&
          reachable[2 * i + 1] === 0
        ) {
          sep.push(i)
        }
      }
      if (sep.length !== flow) {
        return null
      }
      return sep
    }

    const evaluateSeparatorCut = (
      sep: readonly number[],
      srcAnchor: number,
      sinkAnchor: number,
    ): void => {
      const sepSet = new Set<number>(sep)
      const comps = connectedComponentsExcluding(sepSet)
      if (comps.length < 2) {
        return
      }
      let sComp = -1
      let tComp = -1
      for (let ci = 0; ci < comps.length; ci += 1) {
        for (const v of comps[ci]!) {
          if (v === srcAnchor) {
            sComp = ci
          }
          if (v === sinkAnchor) {
            tComp = ci
          }
        }
      }
      if (sComp === -1 || tComp === -1 || sComp === tComp) {
        return
      }
      const part = partitionComponentsBalanced(comps, sComp, tComp)
      if (part.left.length === 0 || part.right.length === 0) {
        return
      }
      const cand = makeCandidate(sep, part.left, part.right)
      if (isBetterCandidate(cand, bestCandidate)) {
        bestCandidate = cand
      }
    }

    // Build deterministic terminal set (all vertices if n <= 40, else deterministic spread + goals)
    const selectTerminalIndices = (): readonly number[] => {
      if (n <= 40) {
        const all: number[] = []
        for (let i = 0; i < n; i += 1) {
          all.push(i)
        }
        return all
      }
      const selected = new Set<number>()
      for (const gid of [...goalSet].sort(compareStrings)) {
        const idx = nodeIdx.get(gid)
        if (idx !== undefined && selected.size < 24) {
          selected.add(idx)
        }
      }
      if (selected.size === 0) {
        selected.add(0)
      }
      // Deterministic furthest-point sampling by unweighted BFS distance
      while (selected.size < 24 && selected.size < n) {
        const dist = new Int32Array(n).fill(-1)
        const q: number[] = []
        for (const startIdx of selected) {
          dist[startIdx] = 0
          q.push(startIdx)
        }
        let qHead = 0
        while (qHead < q.length) {
          const u = q[qHead]!
          qHead += 1
          for (const v of adj[u]!) {
            if (dist[v] === -1) {
              dist[v] = dist[u]! + 1
              q.push(v)
            }
          }
        }
        let bestIdx = -1
        let bestDist = -1
        for (let i = 0; i < n; i += 1) {
          if (!selected.has(i) && dist[i]! > bestDist) {
            bestDist = dist[i]!
            bestIdx = i
          }
        }
        if (bestIdx === -1) {
          break
        }
        selected.add(bestIdx)
      }
      return [...selected].sort((a, b) => a - b)
    }

    const terminals = selectTerminalIndices()
    const goalTerminals = terminals.filter(i => goalSet.has(nodeIds[i]!))

    const tryTerminalPairs = (
      pairSource: readonly number[],
      avoidGoalsInCut: boolean,
    ): void => {
      for (let a = 0; a < pairSource.length; a += 1) {
        const s = pairSource[a]!
        for (let b = a + 1; b < pairSource.length; b += 1) {
          const t = pairSource[b]!
          if (adjSet[s]!.has(t)) {
            continue
          }
          const sep = computeMinVertexCutBetweenSets(
            new Set<number>([s]),
            new Set<number>([t]),
            avoidGoalsInCut,
          )
          if (sep !== null) {
            evaluateSeparatorCut(sep, s, t)
          }
        }
      }
    }

    // Balanced BFS ball/shell min-vertex-cuts seeded from vertices and edges (discovers balanced 2-cuts on cycles/grids/ladders)
    const tryBalancedBfsBallCuts = (
      seedNodes: readonly number[],
      avoidGoalsInCut: boolean,
    ): void => {
      const testSeedSet = (seeds: readonly number[]): void => {
        const dist = new Int32Array(n).fill(-1)
        const q: number[] = []
        for (const sv of seeds) {
          if (dist[sv] === -1) {
            dist[sv] = 0
            q.push(sv)
          }
        }
        let qHead = 0
        let maxD = 0
        while (qHead < q.length) {
          const u = q[qHead]!
          qHead += 1
          if (dist[u]! > maxD) {
            maxD = dist[u]!
          }
          for (const v of adj[u]!) {
            if (dist[v] === -1) {
              dist[v] = dist[u]! + 1
              q.push(v)
            }
          }
        }
        if (maxD < 2) {
          return
        }
        for (let r = 0; r <= maxD - 2; r += 1) {
          const srcSet = new Set<number>()
          const sinkSet = new Set<number>()
          let srcAnchor = -1
          let sinkAnchor = -1
          for (let i = 0; i < n; i += 1) {
            const d = dist[i]!
            if (d >= 0 && d <= r) {
              srcSet.add(i)
              if (srcAnchor === -1) {
                srcAnchor = i
              }
            } else if (d >= r + 2) {
              sinkSet.add(i)
              if (sinkAnchor === -1) {
                sinkAnchor = i
              }
            }
          }
          if (srcAnchor !== -1 && sinkAnchor !== -1) {
            const sep = computeMinVertexCutBetweenSets(srcSet, sinkSet, avoidGoalsInCut)
            if (sep !== null) {
              evaluateSeparatorCut(sep, srcAnchor, sinkAnchor)
            }
          }
        }
      }

      for (const s of seedNodes) {
        testSeedSet([s])
        for (const nb of adj[s]!) {
          if (nb > s) {
            testSeedSet([s, nb])
          }
        }
      }
    }

    // Pass 1: if goalNodes has >= 2 vertices, prioritize goal-disjoint separators splitting goals
    if (goalTerminals.length >= 2) {
      tryTerminalPairs(goalTerminals, true)
      tryBalancedBfsBallCuts(goalTerminals, true)
    }
    // Pass 2: general vertex pairs & balanced BFS balls avoiding goalNodes in separator when possible
    if (bestCandidate === null && goalSet.size > 0) {
      tryTerminalPairs(terminals, true)
      tryBalancedBfsBallCuts(terminals, true)
    }
    // Pass 3: allow any non-forbidden separator across all terminal pairs & balanced BFS balls
    if (bestCandidate === null) {
      tryTerminalPairs(terminals, false)
      tryBalancedBfsBallCuts(terminals, false)
    }

    if (bestCandidate === null) {
      // Distinguish complete graph from maxSeparatorSize / forbidden rejection
      let hasNonEdge = false
      for (let i = 0; i < n && !hasNonEdge; i += 1) {
        for (let j = i + 1; j < n; j += 1) {
          if (!adjSet[i]!.has(j)) {
            hasNonEdge = true
            break
          }
        }
      }
      return fail(hasNonEdge ? 'no_separator_within_constraints' : 'complete_graph_no_separator')
    }
  }

  if (bestCandidate === null) {
    return fail('no_separator_found')
  }

  const sepNodeSet = new Set<string>(bestCandidate.sepIds)
  const leftNodeSet = new Set<string>(bestCandidate.leftIds)
  const rightNodeSet = new Set<string>(bestCandidate.rightIds)

  const sepNodes: GraphNode[] = []
  const leftApexNodes: GraphNode[] = []
  const rightApexNodes: GraphNode[] = []
  for (const id of nodeIds) {
    const node = graph.nodes.get(id)!
    if (sepNodeSet.has(id)) {
      sepNodes.push(node)
      leftApexNodes.push(node)
      rightApexNodes.push(node)
    } else if (leftNodeSet.has(id)) {
      leftApexNodes.push(node)
    } else if (rightNodeSet.has(id)) {
      rightApexNodes.push(node)
    }
  }

  const sepEdges: GraphEdge[] = []
  const leftApexEdges: GraphEdge[] = []
  const rightApexEdges: GraphEdge[] = []
  for (const eid of [...graph.edges.keys()].sort(compareStrings)) {
    const edge = graph.edges.get(eid)!
    const srcInSep = sepNodeSet.has(edge.src)
    const dstInSep = sepNodeSet.has(edge.dst)
    const srcInLeft = leftNodeSet.has(edge.src)
    const dstInLeft = leftNodeSet.has(edge.dst)
    const srcInRight = rightNodeSet.has(edge.src)
    const dstInRight = rightNodeSet.has(edge.dst)

    if (srcInSep && dstInSep) {
      sepEdges.push(edge)
      leftApexEdges.push(edge)
      rightApexEdges.push(edge)
    } else if ((srcInLeft || srcInSep) && (dstInLeft || dstInSep)) {
      leftApexEdges.push(edge)
    } else if ((srcInRight || srcInSep) && (dstInRight || dstInSep)) {
      rightApexEdges.push(edge)
    } else {
      return fail('crossing_edge_detected')
    }
  }

  const emptyBoundary = emptyTypedGraph()
  const sepBoundary = makeTypedGraph(sepNodes, sepEdges)
  const leftApex = makeTypedGraph(leftApexNodes, leftApexEdges)
  const rightApex = makeTypedGraph(rightApexNodes, rightApexEdges)

  const sepNodeMap = new Map<string, string>()
  for (const id of bestCandidate.sepIds) {
    sepNodeMap.set(id, id)
  }
  const sepEdgeMap = new Map<string, string>()
  const sepEdgeIds: string[] = []
  for (const e of sepEdges) {
    sepEdgeMap.set(e.id, e.id)
    sepEdgeIds.push(e.id)
  }
  sepEdgeIds.sort(compareStrings)

  const leftCospan: GraphCospan = Object.freeze({
    name: 'discovered_left',
    leftBoundary: emptyBoundary,
    apex: leftApex,
    rightBoundary: sepBoundary,
    leftMap: new Map<string, string>(),
    leftEdgeMap: new Map<string, string>(),
    rightMap: sepNodeMap,
    rightEdgeMap: sepEdgeMap,
  })
  const rightCospan: GraphCospan = Object.freeze({
    name: 'discovered_right',
    leftBoundary: sepBoundary,
    apex: rightApex,
    rightBoundary: emptyBoundary,
    leftMap: sepNodeMap,
    leftEdgeMap: sepEdgeMap,
    rightMap: new Map<string, string>(),
    rightEdgeMap: new Map<string, string>(),
  })

  const glued = composeCospans(leftCospan, rightCospan)
  const compositionVerified = areGraphsIsomorphic(glued.apex, graph)
  if (!compositionVerified) {
    return fail('pushout_reconstruction_mismatch')
  }

  return Object.freeze({
    found: true,
    separatorNodeIds: Object.freeze(bestCandidate.sepIds),
    separatorEdgeIds: Object.freeze(sepEdgeIds),
    leftInteriorNodeIds: Object.freeze(bestCandidate.leftIds),
    rightInteriorNodeIds: Object.freeze(bestCandidate.rightIds),
    leftCospan,
    rightCospan,
    separatorSize: BigInt(bestCandidate.sepIds.length),
    balanceDifference: BigInt(bestCandidate.nodeBalanceDiff),
    compositionVerified,
  })
}
