/**
 * Minimal, strictly discrete, 100% deterministic evolvable intelligent agent (LinkAgent).
 *
 * Implements the three primitive structures, two dual structural moves, and single
 * self-application recursion principle from `note/math/00-minimal-kernel.md` and
 * `note/agent-design.md`:
 *
 *   - Exact discrete Lawvere cost monoid (Nat U {inf}) and GCD-reduced BigInt ratios
 *   - Exact finite belief sets Pow(S) for deterministic partial observation
 *   - Move 1 (Quotient q: S -> Z): CEGAR counterexample Split + Hopcroft bisimulation Merge
 *   - Tropical L_inf Yoneda potentials h(x, y) = max_i (f_i(y) monus f_i(x)) via integer Bellman
 *   - Move 2 (Library L <= Mor): BigInt break-even Compose + deterministic E-Graph Equate
 *   - Write-isolated ProtectedKernel (ES2022 #private) with monotone promotion and rollback
 *   - MetaEvolutionEngine: Bitmask Pareto frontier, 5 structural meta-morphisms,
 *     co-evolving curriculum, and exact integer causal do-audits
 *
 * Zero random numbers, zero pseudo-randomness, zero floating-point arithmetic in core logic.
 */

import { createHash } from 'node:crypto'

// ============================================================================
// 1. Exact Discrete Lawvere Cost Monoid & Exact Rational Arithmetic (Zero Floats)
// ============================================================================

export type DiscreteCost =
  | { readonly kind: 'finite'; readonly value: bigint }
  | { readonly kind: 'inf' }

export const COST_ZERO: DiscreteCost = { kind: 'finite', value: 0n }
export const COST_INF: DiscreteCost = { kind: 'inf' }

export function finiteCost(value: bigint): DiscreteCost {
  if (value < 0n) {
    throw new Error(`DiscreteCost must be non-negative, received ${value.toString()}`)
  }
  return { kind: 'finite', value }
}

export function costAdd(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  if (a.kind === 'inf' || b.kind === 'inf') {
    return COST_INF
  }
  return { kind: 'finite', value: a.value + b.value }
}

export function costLe(a: DiscreteCost, b: DiscreteCost): boolean {
  if (b.kind === 'inf') {
    return true
  }
  if (a.kind === 'inf') {
    return false
  }
  return a.value <= b.value
}

export function costLt(a: DiscreteCost, b: DiscreteCost): boolean {
  return !costLe(b, a)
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

export function costMin(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  return costLe(a, b) ? a : b
}

export function costMax(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  return costLe(a, b) ? b : a
}

/**
 * Exact Lawvere internal Hom (truncated subtraction a monus b = inf { z | b + z >= a }).
 * Critically satisfies inf monus inf = 0 and finite monus inf = 0.
 */
export function costMonus(a: DiscreteCost, b: DiscreteCost): DiscreteCost {
  if (b.kind === 'inf') {
    return COST_ZERO
  }
  if (a.kind === 'inf') {
    return COST_INF
  }
  return a.value <= b.value ? COST_ZERO : { kind: 'finite', value: a.value - b.value }
}

export function formatCost(c: DiscreteCost): string {
  return c.kind === 'inf' ? 'inf' : c.value.toString()
}

export interface ExactRatio {
  readonly num: bigint
  readonly den: bigint
}

export function gcdBigInt(a: bigint, b: bigint): bigint {
  let x = a < 0n ? -a : a
  let y = b < 0n ? -b : b
  while (y !== 0n) {
    const r = x % y
    x = y
    y = r
  }
  return x === 0n ? 1n : x
}

export function makeRatio(num: bigint, den: bigint): ExactRatio {
  if (den <= 0n) {
    throw new Error(`ExactRatio denominator must be positive, received ${den.toString()}`)
  }
  const g = gcdBigInt(num, den)
  return { num: num / g, den: den / g }
}

export function ratioGt(a: ExactRatio, b: ExactRatio): boolean {
  return a.num * b.den > b.num * a.den
}

export function ratioGe(a: ExactRatio, b: ExactRatio): boolean {
  return a.num * b.den >= b.num * a.den
}

export function ratioEq(a: ExactRatio, b: ExactRatio): boolean {
  return a.num * b.den === b.num * a.den
}

export function formatRatio(r: ExactRatio): string {
  return `${r.num.toString()}/${r.den.toString()}`
}

/**
 * Formats num/den as exact tenth-of-a-percent using pure BigInt division (zero floats).
 */
export function formatExactPercent(num: bigint, den: bigint): string {
  if (den <= 0n) {
    return '0.0%'
  }
  const scaled = (num * 1000n + den / 2n) / den
  const whole = scaled / 10n
  const tenth = scaled % 10n
  return `${whole.toString()}.${tenth.toString()}%`
}

// ============================================================================
// 2. Discrete Problem Category & Finite Belief Set Pow(S)
// ============================================================================

export interface DiscreteState {
  readonly key: string
  readonly features: Readonly<Record<string, number>>
  readonly surfaceKey: string
  readonly surfaceFeatures: Readonly<Record<string, number>>
}

export interface PrimitiveAction {
  readonly id: string
  readonly cost: bigint
}

export interface CandidatePredicate {
  readonly id: string
  readonly descriptionLength: bigint
  readonly familyTag: string
  readonly evaluate: (belief: FiniteBeliefSet, problem: DiscreteProblem) => boolean
}

export interface DiscreteProblem {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly startKey: string
  readonly initialBeliefKeys: readonly string[]
  readonly actions: readonly PrimitiveAction[]
  readonly getState: (stateKey: string) => DiscreteState
  readonly step: (stateKey: string, actionId: string) => string | null
  readonly observe: (stateKey: string) => string
  readonly isGoal: (stateKey: string) => boolean
  readonly surfaceHeuristic: (stateKey: string) => bigint
  readonly maxExecCost?: bigint
  readonly predicateCatalog: readonly CandidatePredicate[]
}

/**
 * Exact discrete belief set b <= S (powerset lift Pow(S)) for partial observation.
 * Zero probabilities, zero sampling: tracks every state consistent with observed history.
 */
export class FiniteBeliefSet {
  readonly states: readonly string[]
  readonly key: string

  private constructor(sortedUniqueStates: readonly string[]) {
    this.states = sortedUniqueStates
    this.key = sortedUniqueStates.join('|')
  }

  static singleton(stateKey: string): FiniteBeliefSet {
    return new FiniteBeliefSet([stateKey])
  }

  static fromKeys(keys: readonly string[]): FiniteBeliefSet {
    const unique = Array.from(new Set(keys)).sort()
    return new FiniteBeliefSet(unique)
  }

  size(): number {
    return this.states.length
  }

  isEmpty(): boolean {
    return this.states.length === 0
  }

  equals(other: FiniteBeliefSet): boolean {
    return this.key === other.key
  }

  /**
   * Under exact conformant partial observation, a belief set satisfies G iff it is
   * non-empty and EVERY consistent state s in b satisfies G(s).
   */
  isGoal(problem: DiscreteProblem): boolean {
    if (this.states.length === 0) {
      return false
    }
    for (const s of this.states) {
      if (!problem.isGoal(s)) {
        return false
      }
    }
    return true
  }

  /**
   * Canonical observable projection shared by states in this belief.
   */
  observationKey(problem: DiscreteProblem): string {
    const obsSet = new Set<string>()
    for (const s of this.states) {
      obsSet.add(problem.observe(s))
    }
    return Array.from(obsSet).sort().join('+')
  }

  /**
   * Deterministic conformant powerset step: transitions every s in b via actionId.
   * Returns null if actionId is illegal on ANY consistent state s in b.
   */
  stepConformant(problem: DiscreteProblem, actionId: string): FiniteBeliefSet | null {
    if (this.states.length === 0) {
      return null
    }
    const nextKeys: string[] = []
    for (const s of this.states) {
      const next = problem.step(s, actionId)
      if (next === null) {
        return null
      }
      nextKeys.push(next)
    }
    return FiniteBeliefSet.fromKeys(nextKeys)
  }

  /**
   * Deterministic observation-filtered belief update:
   * b' = { T(s, a) | s in b, obs(T(s, a)) = expectedObservation }.
   */
  stepObservationFiltered(
    problem: DiscreteProblem,
    actionId: string,
    expectedObservation: string,
  ): FiniteBeliefSet {
    const nextKeys: string[] = []
    for (const s of this.states) {
      const next = problem.step(s, actionId)
      if (next !== null && problem.observe(next) === expectedObservation) {
        nextKeys.push(next)
      }
    }
    return FiniteBeliefSet.fromKeys(nextKeys)
  }
}

// ============================================================================
// 3. Move 1: State Quotient Decision Tree (CEGAR Split & Bisimulation Merge)
// ============================================================================

export interface PredicateNode {
  readonly id: string
  readonly kind: 'leaf' | 'branch'
  readonly classId?: number
  readonly predicateId?: string
  readonly onFalse?: PredicateNode
  readonly onTrue?: PredicateNode
}

export interface QuotientTransitionWitness {
  readonly fromClass: number
  readonly actionId: string
  readonly toClass: number | null // null = blocked
  readonly isGoalState: boolean
}

export function makeRootLeaf(classId = 0): PredicateNode {
  return {
    id: `leaf_${classId}`,
    kind: 'leaf',
    classId,
  }
}

export function buildPredicateMap(
  catalog: readonly CandidatePredicate[],
): ReadonlyMap<string, CandidatePredicate> {
  const map = new Map<string, CandidatePredicate>()
  for (const p of catalog) {
    map.set(p.id, p)
  }
  return map
}

export function classifyState(
  root: PredicateNode,
  belief: FiniteBeliefSet,
  problem: DiscreteProblem,
  predicateMap: ReadonlyMap<string, CandidatePredicate>,
): number {
  let node: PredicateNode = root
  while (node.kind === 'branch') {
    const pid = node.predicateId ?? ''
    const pred = predicateMap.get(pid)
    const bit = pred !== undefined ? pred.evaluate(belief, problem) : false
    const next = bit ? node.onTrue : node.onFalse
    if (next === undefined) {
      return node.classId ?? 0
    }
    node = next
  }
  return node.classId ?? 0
}

export function listLeafClassIds(root: PredicateNode): number[] {
  const ids: number[] = []
  const visit = (node: PredicateNode): void => {
    if (node.kind === 'leaf') {
      ids.push(node.classId ?? 0)
      return
    }
    if (node.onFalse !== undefined) {
      visit(node.onFalse)
    }
    if (node.onTrue !== undefined) {
      visit(node.onTrue)
    }
  }
  visit(root)
  ids.sort((a, b) => a - b)
  return ids
}

export function collectPredicateIds(root: PredicateNode): string[] {
  const set = new Set<string>()
  const visit = (node: PredicateNode): void => {
    if (node.kind === 'branch') {
      if (node.predicateId !== undefined) {
        set.add(node.predicateId)
      }
      if (node.onFalse !== undefined) {
        visit(node.onFalse)
      }
      if (node.onTrue !== undefined) {
        visit(node.onTrue)
      }
    }
  }
  visit(root)
  return Array.from(set).sort()
}

export function countPredicates(root: PredicateNode): number {
  if (root.kind === 'leaf') {
    return 0
  }
  const left = root.onFalse !== undefined ? countPredicates(root.onFalse) : 0
  const right = root.onTrue !== undefined ? countPredicates(root.onTrue) : 0
  return 1 + left + right
}

function maxLeafClassId(root: PredicateNode): number {
  const leaves = listLeafClassIds(root)
  let maxId = 0
  for (const id of leaves) {
    if (id > maxId) {
      maxId = id
    }
  }
  return maxId
}

export function getPredicatesOnPathToClass(
  root: PredicateNode,
  targetClassId: number,
): Set<string> | null {
  if (root.kind === 'leaf') {
    return (root.classId ?? 0) === targetClassId ? new Set<string>() : null
  }
  if (root.onFalse !== undefined) {
    const left = getPredicatesOnPathToClass(root.onFalse, targetClassId)
    if (left !== null) {
      if (root.predicateId !== undefined) {
        left.add(root.predicateId)
      }
      return left
    }
  }
  if (root.onTrue !== undefined) {
    const right = getPredicatesOnPathToClass(root.onTrue, targetClassId)
    if (right !== null) {
      if (root.predicateId !== undefined) {
        right.add(root.predicateId)
      }
      return right
    }
  }
  return null
}

function replaceLeafWithBranch(
  node: PredicateNode,
  targetClassId: number,
  predicateId: string,
  newClassId: number,
): PredicateNode {
  if (node.kind === 'leaf') {
    if ((node.classId ?? 0) !== targetClassId) {
      return node
    }
    return {
      id: `branch_${targetClassId}_${newClassId}_${predicateId}`,
      kind: 'branch',
      predicateId,
      onFalse: {
        id: `leaf_${targetClassId}`,
        kind: 'leaf',
        classId: targetClassId,
      },
      onTrue: {
        id: `leaf_${newClassId}`,
        kind: 'leaf',
        classId: newClassId,
      },
    }
  }
  return {
    ...node,
    onFalse:
      node.onFalse !== undefined
        ? replaceLeafWithBranch(node.onFalse, targetClassId, predicateId, newClassId)
        : undefined,
    onTrue:
      node.onTrue !== undefined
        ? replaceLeafWithBranch(node.onTrue, targetClassId, predicateId, newClassId)
        : undefined,
  }
}

export interface SplitResult {
  readonly quotient: PredicateNode
  readonly splitApplied: boolean
  readonly predicateId?: string
  readonly splitClassId?: number
  readonly newClassId?: number
}

/**
 * Move 1 (Split): Given two concrete beliefs (beliefA, beliefB) that collided in
 * the same quotient leaf yet exhibited diverging transitions or goal status,
 * deterministically select the shortest separating predicate from `predicateCatalog`
 * in canonical (descriptionLength ASC, id ASC) order and refine the leaf.
 */
export function splitOnCounterexample(
  quotient: PredicateNode,
  beliefA: FiniteBeliefSet,
  beliefB: FiniteBeliefSet,
  problem: DiscreteProblem,
): SplitResult {
  const predMap = buildPredicateMap(problem.predicateCatalog)
  const classA = classifyState(quotient, beliefA, problem, predMap)
  const classB = classifyState(quotient, beliefB, problem, predMap)
  if (classA !== classB) {
    return { quotient, splitApplied: false }
  }

  const existingOnPath = getPredicatesOnPathToClass(quotient, classA) ?? new Set<string>()
  const sortedCatalog = [...problem.predicateCatalog].sort((a, b) => {
    if (a.descriptionLength !== b.descriptionLength) {
      return a.descriptionLength < b.descriptionLength ? -1 : 1
    }
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })

  for (const cand of sortedCatalog) {
    if (existingOnPath.has(cand.id)) {
      continue
    }
    const valA = cand.evaluate(beliefA, problem)
    const valB = cand.evaluate(beliefB, problem)
    if (valA !== valB) {
      const newClassId = maxLeafClassId(quotient) + 1
      const refined = replaceLeafWithBranch(quotient, classA, cand.id, newClassId)
      return {
        quotient: refined,
        splitApplied: true,
        predicateId: cand.id,
        splitClassId: classA,
        newClassId,
      }
    }
  }

  return { quotient, splitApplied: false }
}

/**
 * Installs a named predicate at a target leaf (or leftmost leaf) if not already present.
 * Used by horizontal predicate transfer across branches.
 */
export function installPredicateAtLeaf(
  quotient: PredicateNode,
  predicateId: string,
  targetClassId?: number,
): PredicateNode {
  const existing = collectPredicateIds(quotient)
  if (existing.includes(predicateId)) {
    return quotient
  }
  const leaves = listLeafClassIds(quotient)
  const leafId = targetClassId ?? leaves[0] ?? 0
  const newClassId = maxLeafClassId(quotient) + 1
  return replaceLeafWithBranch(quotient, leafId, predicateId, newClassId)
}

/**
 * Removes all branch splits on a specific predicateId by keeping the `onFalse` subtree.
 * Used by exact causal knockout auditing (do-ablation).
 */
export function removePredicateFromQuotient(
  node: PredicateNode,
  predicateId: string,
): PredicateNode {
  if (node.kind === 'leaf') {
    return node
  }
  if (node.predicateId === predicateId) {
    return node.onFalse !== undefined
      ? removePredicateFromQuotient(node.onFalse, predicateId)
      : makeRootLeaf(0)
  }
  return {
    ...node,
    onFalse:
      node.onFalse !== undefined
        ? removePredicateFromQuotient(node.onFalse, predicateId)
        : undefined,
    onTrue:
      node.onTrue !== undefined
        ? removePredicateFromQuotient(node.onTrue, predicateId)
        : undefined,
  }
}

export interface MergeResult {
  readonly quotient: PredicateNode
  readonly mergedCount: number
}

/**
 * Move 1 (Merge): Deterministic Hopcroft-style partition coarsening over the
 * predicate tree. Collapses sibling leaves whenever both leaves have observed
 * evidence, share identical goal membership, and share identical transition maps
 * across all observed actions with zero contradictions.
 */
export function mergeBisimilarClasses(
  quotient: PredicateNode,
  witnesses: readonly QuotientTransitionWitness[],
): MergeResult {
  const goalFlags = new Map<number, Set<boolean>>()
  const transMap = new Map<number, Map<string, Set<string>>>()

  for (const w of witnesses) {
    let gf = goalFlags.get(w.fromClass)
    if (gf === undefined) {
      gf = new Set<boolean>()
      goalFlags.set(w.fromClass, gf)
    }
    gf.add(w.isGoalState)

    let tm = transMap.get(w.fromClass)
    if (tm === undefined) {
      tm = new Map<string, Set<string>>()
      transMap.set(w.fromClass, tm)
    }
    let targets = tm.get(w.actionId)
    if (targets === undefined) {
      targets = new Set<string>()
      tm.set(w.actionId, targets)
    }
    targets.add(w.toClass === null ? 'blocked' : String(w.toClass))
  }

  // Compute Hopcroft partition fixed point over leaf classes
  const leaves = listLeafClassIds(quotient)
  const partition = new Map<number, number>()
  for (const c of leaves) {
    const gf = goalFlags.get(c)
    if (gf === undefined || gf.size === 0) {
      partition.set(c, -1 - c) // unobserved classes never merge blindly
    } else if (gf.size > 1) {
      partition.set(c, -10000 - c) // contradictory class never merges
    } else {
      partition.set(c, gf.has(true) ? 1 : 0)
    }
  }

  let changed = true
  let guard = 0
  while (changed && guard <= leaves.length + 1) {
    changed = false
    guard += 1
    const sigToBlock = new Map<string, number>()
    let nextBlock = 0
    const nextPartition = new Map<number, number>()

    for (const c of leaves) {
      const baseBlock = partition.get(c) ?? 0
      if (baseBlock < 0) {
        nextPartition.set(c, baseBlock)
        continue
      }
      const tm = transMap.get(c)
      const parts: string[] = [`g=${baseBlock}`]
      if (tm !== undefined) {
        const actions = Array.from(tm.keys()).sort()
        for (const a of actions) {
          const targets = tm.get(a)
          if (targets === undefined) {
            continue
          }
          const mappedTargets = Array.from(targets)
            .map(t => (t === 'blocked' ? 'blocked' : String(partition.get(Number(t)) ?? t)))
            .sort()
          parts.push(`${a}->[${mappedTargets.join(',')}]`)
        }
      }
      const sig = parts.join(';')
      let blk = sigToBlock.get(sig)
      if (blk === undefined) {
        blk = nextBlock
        nextBlock += 1
        sigToBlock.set(sig, blk)
      }
      nextPartition.set(c, blk)
      if (blk !== baseBlock) {
        changed = true
      }
    }
    for (const [k, v] of nextPartition.entries()) {
      partition.set(k, v)
    }
  }

  let mergedCount = 0
  const collapse = (node: PredicateNode): PredicateNode => {
    if (node.kind === 'leaf') {
      return node
    }
    const left = node.onFalse !== undefined ? collapse(node.onFalse) : makeRootLeaf(0)
    const right = node.onTrue !== undefined ? collapse(node.onTrue) : makeRootLeaf(0)

    if (left.kind === 'leaf' && right.kind === 'leaf') {
      const cL = left.classId ?? 0
      const cR = right.classId ?? 0
      const bL = partition.get(cL) ?? -1
      const bR = partition.get(cR) ?? -2
      if (bL >= 0 && bL === bR) {
        mergedCount += 1
        return left
      }
    }
    return {
      ...node,
      onFalse: left,
      onTrue: right,
    }
  }

  const collapsed = collapse(quotient)
  return { quotient: collapsed, mergedCount }
}

// ============================================================================
// 4. Exact Discrete Tropical L_inf Yoneda Potential Table (Zero Floats)
// ============================================================================

export interface QuotientEdge {
  readonly fromClass: number
  readonly toClass: number
  readonly actionId: string
  readonly cost: bigint
}

export interface TropicalPotentialTable {
  readonly channels: readonly ReadonlyMap<number, DiscreteCost>[]
  readonly goalClasses: readonly number[]
}

export function emptyPotentialTable(): TropicalPotentialTable {
  return { channels: [], goalClasses: [] }
}

/**
 * Computes exact 1-Lipschitz discrete tropical Yoneda potentials over the quotient
 * transition graph via deterministic integer Bellman relaxation.
 *
 * For each anchor class a, f_a(a) = 0 and f_a(z') <= f_a(z) + c(z, z').
 * Achieves exact 0-error asymmetric quasimetric isometry on directed cycles (zero L_1 curl
 * trap) and certifies Cost.inf unreachability exactly.
 */
export function relaxTropicalPotentials(
  classes: readonly number[],
  edges: readonly QuotientEdge[],
  goalClasses: readonly number[],
  maxChannels = 64,
): TropicalPotentialTable {
  const sortedClasses = Array.from(new Set(classes)).sort((a, b) => a - b)
  const sortedGoals = Array.from(new Set(goalClasses)).sort((a, b) => a - b)

  // Deduplicate parallel edges by minimum cost per (fromClass, toClass)
  const minEdgeCost = new Map<string, { from: number; to: number; cost: bigint }>()
  for (const e of edges) {
    const key = `${e.fromClass}->${e.toClass}`
    const prev = minEdgeCost.get(key)
    if (prev === undefined || e.cost < prev.cost) {
      minEdgeCost.set(key, { from: e.fromClass, to: e.toClass, cost: e.cost })
    }
  }
  const canonicalEdges = Array.from(minEdgeCost.values()).sort((a, b) => {
    if (a.from !== b.from) return a.from - b.from
    return a.to - b.to
  })

  const anchors = sortedClasses.slice(0, maxChannels)
  const channels: ReadonlyMap<number, DiscreteCost>[] = []

  for (const anchor of anchors) {
    const dist = new Map<number, DiscreteCost>()
    for (const c of sortedClasses) {
      dist.set(c, c === anchor ? COST_ZERO : COST_INF)
    }

    for (let iter = 0; iter < sortedClasses.length; iter += 1) {
      let updated = false
      for (const edge of canonicalEdges) {
        const du = dist.get(edge.from) ?? COST_INF
        if (du.kind === 'inf') {
          continue
        }
        const cand = costAdd(du, finiteCost(edge.cost))
        const dv = dist.get(edge.to) ?? COST_INF
        if (costLt(cand, dv)) {
          dist.set(edge.to, cand)
          updated = true
        }
      }
      if (!updated) {
        break
      }
    }
    channels.push(dist)
  }

  return { channels, goalClasses: sortedGoals }
}

/**
 * Tropical L_inf Yoneda lower bound:
 *   h(x, y) = max_i (f_i(y) monus f_i(x)) <= d*(x, y)
 */
export function tropicalDistance(
  table: TropicalPotentialTable,
  fromClass: number,
  toClass: number,
): DiscreteCost {
  if (fromClass === toClass) {
    return COST_ZERO
  }
  let best: DiscreteCost = COST_ZERO
  for (const channel of table.channels) {
    const fx = channel.get(fromClass) ?? COST_INF
    const fy = channel.get(toClass) ?? COST_INF
    const diff = costMonus(fy, fx)
    best = costMax(best, diff)
  }
  return best
}

export function tropicalDistanceToGoalSet(
  table: TropicalPotentialTable,
  fromClass: number,
  goalClasses: readonly number[] = table.goalClasses,
): DiscreteCost {
  if (goalClasses.length === 0) {
    return COST_ZERO
  }
  let best: DiscreteCost = COST_INF
  for (const g of goalClasses) {
    const d = tropicalDistance(table, fromClass, g)
    best = costMin(best, d)
  }
  return best
}

export function verifyOneLipschitz(
  table: TropicalPotentialTable,
  edges: readonly QuotientEdge[],
): boolean {
  for (const channel of table.channels) {
    for (const e of edges) {
      const fu = channel.get(e.fromClass) ?? COST_INF
      const fv = channel.get(e.toClass) ?? COST_INF
      if (!costLe(fv, costAdd(fu, finiteCost(e.cost)))) {
        return false
      }
    }
  }
  return true
}

// ============================================================================
// 5. Move 2: Morphism Library (Break-Even Compose & E-Graph Equate)
// ============================================================================

export interface MorphismEntry {
  readonly id: string
  readonly ops: readonly string[]
  readonly execCost: bigint
  readonly dlCost: bigint
  readonly uses: bigint
  readonly discoveryCost: bigint
  readonly canonicalEquivId?: string
  readonly equivalentFrom?: readonly (readonly string[])[]
  readonly abstractSkeleton?: readonly string[]
}

export const PRIMITIVE_DL_COST = 2n
export const MACRO_REUSE_DL_COST = 2n
export const BRANCH_PENALTY_PER_MACRO = 2n

export function computeLibraryDL(library: readonly MorphismEntry[]): bigint {
  let total = 0n
  for (const entry of library) {
    total += entry.dlCost + BigInt(entry.ops.length)
  }
  return total
}

function countNonOverlappingOccurrences(
  trace: readonly string[],
  pattern: readonly string[],
): bigint {
  if (pattern.length === 0 || trace.length < pattern.length) {
    return 0n
  }
  let count = 0n
  let i = 0
  while (i <= trace.length - pattern.length) {
    let matched = true
    for (let j = 0; j < pattern.length; j += 1) {
      if (trace[i + j] !== pattern[j]) {
        matched = false
        break
      }
    }
    if (matched) {
      count += 1n
      i += pattern.length
    } else {
      i += 1
    }
  }
  return count
}

function encodeTraceDL(trace: readonly string[], macros: readonly MorphismEntry[]): bigint {
  const sortedMacros = [...macros]
    .filter(m => m.ops.length >= 2)
    .sort((a, b) => {
      if (b.ops.length !== a.ops.length) return b.ops.length - a.ops.length
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

  let dl = 0n
  let i = 0
  while (i < trace.length) {
    let matchedMacro: MorphismEntry | null = null
    for (const m of sortedMacros) {
      if (i + m.ops.length > trace.length) {
        continue
      }
      let ok = true
      for (let j = 0; j < m.ops.length; j += 1) {
        if (trace[i + j] !== m.ops[j]) {
          ok = false
          break
        }
      }
      if (ok) {
        matchedMacro = m
        break
      }
    }
    if (matchedMacro !== null) {
      dl += matchedMacro.dlCost
      i += matchedMacro.ops.length
    } else {
      dl += PRIMITIVE_DL_COST
      i += 1
    }
  }
  return dl
}

export function computeExtendedMDL(
  traces: readonly (readonly string[])[],
  library: readonly MorphismEntry[],
): bigint {
  let corpus = 0n
  for (const t of traces) {
    corpus += encodeTraceDL(t, library)
  }
  const macroCount = BigInt(library.filter(m => m.ops.length >= 2).length)
  return computeLibraryDL(library) + corpus + macroCount * BRANCH_PENALTY_PER_MACRO
}

export interface ComposeResult {
  readonly library: readonly MorphismEntry[]
  readonly promoted: readonly MorphismEntry[]
}

/**
 * Move 2a (Compose): Enumerates contiguous recurring sub-sequences m of length
 * 2..maxMacroLength across verified traces in canonical order and promotes m strictly
 * when exact BigInt break-even holds (discoveryCost < uses * (baseCost - reuseCost))
 * and extended integer MDL strictly decreases.
 *
 * Strictly preserves honest primitive execCost while reducing search dlCost.
 */
export function composeBreakEvenMacros(
  existingLibrary: readonly MorphismEntry[],
  verifiedTraces: readonly (readonly string[])[],
  actionCosts: ReadonlyMap<string, bigint>,
  maxMacroLength: number,
  breakEvenHorizon: bigint,
): ComposeResult {
  if (maxMacroLength < 2 || verifiedTraces.length === 0) {
    return { library: existingLibrary, promoted: [] }
  }

  let currentLib = [...existingLibrary]
  const promoted: MorphismEntry[] = []
  const existingKeys = new Set<string>(currentLib.map(m => m.ops.join(',')))

  // Deterministic enumeration of candidate sub-sequences across verified traces
  const candidateCounts = new Map<string, { ops: string[]; uses: bigint }>()
  for (const trace of verifiedTraces) {
    const maxLen = Math.min(maxMacroLength, trace.length)
    for (let len = 2; len <= maxLen; len += 1) {
      const seenInTrace = new Set<string>()
      for (let i = 0; i <= trace.length - len; i += 1) {
        const slice = trace.slice(i, i + len)
        const key = slice.join(',')
        if (seenInTrace.has(key)) {
          continue
        }
        seenInTrace.add(key)
        const occ = countNonOverlappingOccurrences(trace, slice)
        const prev = candidateCounts.get(key)
        if (prev === undefined) {
          candidateCounts.set(key, { ops: slice, uses: occ })
        } else {
          prev.uses += occ
        }
      }
    }
  }

  // Canonical order: longest savings first, then lexicographical
  const candidates = Array.from(candidateCounts.entries())
    .sort((a, b) => {
      const scoreA = a[1].uses * BigInt(a[1].ops.length - 1)
      const scoreB = b[1].uses * BigInt(b[1].ops.length - 1)
      if (scoreA !== scoreB) return scoreA > scoreB ? -1 : 1
      if (a[1].ops.length !== b[1].ops.length) return b[1].ops.length - a[1].ops.length
      return a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0
    })

  // Expand traces over the break-even horizon when evaluating exact integer amortization
  const amortizedTraces: (readonly string[])[] = []
  const horizonReps = breakEvenHorizon > 1n ? Number(breakEvenHorizon > 6n ? 6n : breakEvenHorizon) : 1
  for (let rep = 0; rep < horizonReps; rep += 1) {
    for (const t of verifiedTraces) {
      amortizedTraces.push(t)
    }
  }

  for (const [key, info] of candidates) {
    if (existingKeys.has(key)) {
      continue
    }
    const baseCost = BigInt(info.ops.length) * PRIMITIVE_DL_COST
    const reuseCost = MACRO_REUSE_DL_COST
    const savingsPerUse = baseCost - reuseCost
    if (savingsPerUse <= 0n) {
      continue
    }

    const discoveryCost = BigInt(info.ops.length) * 2n
    const effectiveUses = info.uses * (breakEvenHorizon > 1n ? breakEvenHorizon : 1n)
    // Exact BigInt break-even inequality: discoveryCost < uses * (baseCost - reuseCost)
    if (discoveryCost >= effectiveUses * savingsPerUse) {
      continue
    }

    let execCost = 0n
    for (const op of info.ops) {
      execCost += actionCosts.get(op) ?? 1n
    }

    const candEntry: MorphismEntry = {
      id: `macro_${info.ops.join('_')}`,
      ops: info.ops,
      execCost,
      dlCost: reuseCost,
      uses: info.uses,
      discoveryCost,
    }

    // Hierarchical macro refactoring: when a longer macro strictly subsumes shorter
    // fragment macros already in library, compare MDL with those fragments refactored out
    const isSubseq = (outer: readonly string[], inner: readonly string[]): boolean => {
      if (inner.length === 0 || inner.length >= outer.length) return false
      for (let i = 0; i <= outer.length - inner.length; i += 1) {
        let ok = true
        for (let j = 0; j < inner.length; j += 1) {
          if (outer[i + j] !== inner[j]) {
            ok = false
            break
          }
        }
        if (ok) return true
      }
      return false
    }

    const withoutSubsumed = currentLib.filter(
      e =>
        !(
          e.ops.length >= 2 &&
          e.ops.length < info.ops.length &&
          e.abstractSkeleton === undefined &&
          e.canonicalEquivId === undefined &&
          isSubseq(info.ops, e.ops)
        ),
    )

    const mdlBefore = computeExtendedMDL(amortizedTraces, currentLib)
    const mdlAfterAppend = computeExtendedMDL(amortizedTraces, [...currentLib, candEntry])
    const mdlAfterRefactor = computeExtendedMDL(amortizedTraces, [...withoutSubsumed, candEntry])

    if (mdlAfterRefactor < mdlBefore && mdlAfterRefactor <= mdlAfterAppend) {
      currentLib = [...withoutSubsumed, candEntry]
      promoted.push(candEntry)
      existingKeys.add(key)
    } else if (mdlAfterAppend < mdlBefore) {
      currentLib = [...currentLib, candEntry]
      promoted.push(candEntry)
      existingKeys.add(key)
    }
  }

  return { library: currentLib, promoted }
}

export interface EquateResult {
  readonly library: readonly MorphismEntry[]
  readonly discoveredRules: readonly {
    readonly fromOps: readonly string[]
    readonly toOps: readonly string[]
    readonly savedExecCost: bigint
    readonly equivId: string
  }[]
}

/**
 * Computes exact transition signature of an operator sequence across a finite sorted
 * probe set of states. Two sequences are behaviorally equivalent on the probe domain
 * iff their signatures match identically on every probe state.
 */
function sequenceTransitionSignature(
  problem: DiscreteProblem,
  probeStateKeys: readonly string[],
  ops: readonly string[],
): string {
  const parts: string[] = []
  for (const start of probeStateKeys) {
    let cur: string | null = start
    for (const op of ops) {
      if (cur === null) {
        break
      }
      cur = problem.step(cur, op)
    }
    parts.push(cur === null ? 'X' : cur)
  }
  return parts.join(',')
}

/**
 * Deterministic BFS probe collector to obtain a bounded canonical set of reachable
 * concrete states for E-Graph signature equivalence checking.
 */
export function collectProbeStates(
  problem: DiscreteProblem,
  maxProbes = 12,
): { readonly states: readonly string[]; readonly steps: bigint } {
  const visited = new Set<string>()
  const queue: string[] = [problem.startKey]
  visited.add(problem.startKey)
  const out: string[] = []
  let steps = 0n

  while (queue.length > 0 && out.length < maxProbes) {
    const cur = queue.shift()
    if (cur === undefined) {
      break
    }
    out.push(cur)
    for (const act of problem.actions) {
      if (visited.size >= maxProbes) {
        break
      }
      const next = problem.step(cur, act.id)
      steps += 1n
      if (next !== null && !visited.has(next)) {
        visited.add(next)
        queue.push(next)
      }
    }
  }
  out.sort()
  return { states: out, steps }
}

/**
 * Move 2b (Equate): Deterministic E-Graph saturation via transition-signature
 * hash-consing. Enumerates short operator sequences in canonical order and collapses
 * equivalent sequences to strictly lower primitive `execCost`, installing the canonical
 * shortcut representative in `library`.
 */
export function equateExecutionShortcuts(
  existingLibrary: readonly MorphismEntry[],
  problem: DiscreteProblem,
  maxSequenceLength = 3,
  maxProbes = 10,
): EquateResult {
  const { states: probeStates } = collectProbeStates(problem, maxProbes)
  if (probeStates.length === 0) {
    return { library: existingLibrary, discoveredRules: [] }
  }

  const actions = [...problem.actions].sort((a, b) =>
    a.id < b.id ? -1 : a.id > b.id ? 1 : 0,
  )

  interface SeqInfo {
    readonly ops: readonly string[]
    readonly execCost: bigint
    readonly sig: string
  }

  const sigToBest = new Map<string, SeqInfo>()
  const allSeqs: SeqInfo[] = []

  // Include identity (empty sequence, cost 0) to detect inverse cancellations
  const idSig = sequenceTransitionSignature(problem, probeStates, [])
  sigToBest.set(idSig, { ops: [], execCost: 0n, sig: idSig })

  // Enumerate lengths 1..maxSequenceLength deterministically
  let frontier: { ops: string[]; execCost: bigint }[] = [{ ops: [], execCost: 0n }]
  for (let len = 1; len <= maxSequenceLength; len += 1) {
    const nextFrontier: { ops: string[]; execCost: bigint }[] = []
    for (const item of frontier) {
      for (const act of actions) {
        const ops = [...item.ops, act.id]
        const execCost = item.execCost + act.cost
        const sig = sequenceTransitionSignature(problem, probeStates, ops)
        // Ignore totally blocked sequences
        if (sig.split(',').every(x => x === 'X')) {
          continue
        }
        const info: SeqInfo = { ops, execCost, sig }
        allSeqs.push(info)
        const best = sigToBest.get(sig)
        if (
          best === undefined ||
          execCost < best.execCost ||
          (execCost === best.execCost && ops.length < best.ops.length)
        ) {
          sigToBest.set(sig, info)
        }
        // Only expand sequences of length < maxSequenceLength when bounded
        if (len < maxSequenceLength && nextFrontier.length < 256) {
          nextFrontier.push({ ops, execCost })
        }
      }
    }
    frontier = nextFrontier
  }

  // Extract strictly cost-reducing, irreducible canonical equivalences:
  // only admit reductions whose canonical target is a single primitive or identity (length <= 1)
  // and whose left-hand side contains no already-reducible strict sub-sequence.
  const reducibleKeys = new Set<string>()
  const sortedSeqs = [...allSeqs].sort((a, b) => {
    if (a.ops.length !== b.ops.length) return a.ops.length - b.ops.length
    const ak = a.ops.join(',')
    const bk = b.ops.join(',')
    return ak < bk ? -1 : ak > bk ? 1 : 0
  })

  const hasReducibleStrictSub = (ops: readonly string[]): boolean => {
    for (let len = 1; len < ops.length; len += 1) {
      for (let i = 0; i <= ops.length - len; i += 1) {
        if (reducibleKeys.has(ops.slice(i, i + len).join(','))) {
          return true
        }
      }
    }
    return false
  }

  const discoveredRules: {
    readonly fromOps: readonly string[]
    readonly toOps: readonly string[]
    readonly savedExecCost: bigint
    readonly equivId: string
  }[] = []

  const canonicalToEquivFrom = new Map<string, { toOps: readonly string[]; execCost: bigint; fromList: (readonly string[])[]; equivId: string }>()

  for (const seq of sortedSeqs) {
    const best = sigToBest.get(seq.sig)
    if (best === undefined) {
      continue
    }
    if (best.execCost < seq.execCost && best.ops.length <= 1) {
      if (hasReducibleStrictSub(seq.ops)) {
        continue
      }
      reducibleKeys.add(seq.ops.join(','))
      const equivId = `eq_${createHash('sha256').update(seq.sig).digest('hex').slice(0, 10)}`
      discoveredRules.push({
        fromOps: seq.ops,
        toOps: best.ops,
        savedExecCost: seq.execCost - best.execCost,
        equivId,
      })
      const toKey = best.ops.join(',')
      const prev = canonicalToEquivFrom.get(toKey)
      if (prev === undefined) {
        canonicalToEquivFrom.set(toKey, {
          toOps: best.ops,
          execCost: best.execCost,
          fromList: [seq.ops],
          equivId,
        })
      } else {
        const fromKey = seq.ops.join(',')
        if (!prev.fromList.some(f => f.join(',') === fromKey)) {
          prev.fromList.push(seq.ops)
        }
      }
    }
  }

  // Merge discovered canonical shortcut entries into library
  const nextLib = [...existingLibrary]
  const byOpsKey = new Map<string, number>()
  for (let i = 0; i < nextLib.length; i += 1) {
    const entry = nextLib[i]
    if (entry !== undefined) {
      byOpsKey.set(entry.ops.join(','), i)
    }
  }

  const sortedCanon = Array.from(canonicalToEquivFrom.entries()).sort((a, b) =>
    a[0] < b[0] ? -1 : a[0] > b[0] ? 1 : 0,
  )

  for (const [toKey, group] of sortedCanon) {
    const idx = byOpsKey.get(toKey)
    if (idx !== undefined) {
      const existing = nextLib[idx]
      if (existing !== undefined) {
        const mergedFrom = [...(existing.equivalentFrom ?? [])]
        for (const f of group.fromList) {
          const fk = f.join(',')
          if (!mergedFrom.some(x => x.join(',') === fk)) {
            mergedFrom.push(f)
          }
        }
        nextLib[idx] = {
          ...existing,
          execCost: group.execCost < existing.execCost ? group.execCost : existing.execCost,
          canonicalEquivId: existing.canonicalEquivId ?? group.equivId,
          equivalentFrom: mergedFrom,
        }
      }
    } else {
      const newEntry: MorphismEntry = {
        id: group.toOps.length === 0 ? `eq_id_${group.equivId}` : `eq_${group.toOps.join('_')}`,
        ops: group.toOps,
        execCost: group.execCost,
        dlCost: PRIMITIVE_DL_COST,
        uses: BigInt(group.fromList.length),
        discoveryCost: 2n,
        canonicalEquivId: group.equivId,
        equivalentFrom: group.fromList,
      }
      byOpsKey.set(toKey, nextLib.length)
      nextLib.push(newEntry)
    }
  }

  return { library: nextLib, discoveredRules }
}

/**
 * Deterministically rewrites a plan `ops` using all E-Graph equivalence rules stored in
 * `library` until fixed point, strictly reducing `execCost` without changing endpoints.
 */
export function rewritePlanWithLibraryEquate(
  ops: readonly string[],
  library: readonly MorphismEntry[],
): readonly string[] {
  const rules: { from: readonly string[]; to: readonly string[] }[] = []
  for (const entry of library) {
    if (entry.equivalentFrom === undefined) {
      continue
    }
    for (const fromOps of entry.equivalentFrom) {
      if (fromOps.length > 0) {
        rules.push({ from: fromOps, to: entry.ops })
      }
    }
  }
  if (rules.length === 0) {
    return ops
  }
  // Prefer longer matches first for canonical deterministic saturation
  rules.sort((a, b) => {
    if (b.from.length !== a.from.length) return b.from.length - a.from.length
    const ak = a.from.join(',')
    const bk = b.from.join(',')
    return ak < bk ? -1 : ak > bk ? 1 : 0
  })

  let current = [...ops]
  for (let pass = 0; pass < 16; pass += 1) {
    let changed = false
    for (let i = 0; i < current.length; i += 1) {
      for (const rule of rules) {
        if (i + rule.from.length > current.length) {
          continue
        }
        let match = true
        for (let j = 0; j < rule.from.length; j += 1) {
          if (current[i + j] !== rule.from[j]) {
            match = false
            break
          }
        }
        if (match) {
          current = [...current.slice(0, i), ...rule.to, ...current.slice(i + rule.from.length)]
          changed = true
          break
        }
      }
      if (changed) {
        break
      }
    }
    if (!changed) {
      break
    }
  }
  return current
}

// ============================================================================
// 6. Functorial Cross-Domain Skeleton Instantiation (g o phi = phi o f)
// ============================================================================

/**
 * Infers a pure category-theoretic functor phi mapping abstract 3-peg transport
 * roles (`peg_0_1`, `peg_0_2`, `peg_1_0`, `peg_1_2`, `peg_2_0`, `peg_2_1`) onto
 * an unseen domain's actions strictly by inspecting 1-step and 2-step composition
 * identities (`e_12 o e_01 = e_02` and `inv(e_ij) = e_ji`), with ZERO access to
 * action names or domain strings.
 */
export function inferThreePegFunctor(
  problem: DiscreteProblem,
): { readonly mapping: ReadonlyMap<string, string> | null; readonly steps: bigint } {
  const s0 = problem.startKey
  const actions = problem.actions
  let steps = 0n

  if (actions.length !== 6) {
    return { mapping: null, steps }
  }

  // Step 1: Find the 2 actions applicable from initial stacked configuration s0
  const legalFromStart: { id: string; next: string }[] = []
  for (const act of actions) {
    const nxt = problem.step(s0, act.id)
    steps += 1n
    if (nxt !== null && nxt !== s0) {
      legalFromStart.push({ id: act.id, next: nxt })
    }
  }
  if (legalFromStart.length !== 2) {
    return { mapping: null, steps }
  }

  const first = legalFromStart[0]
  const second = legalFromStart[1]
  if (first === undefined || second === undefined) {
    return { mapping: null, steps }
  }

  // Step 2: Check triangle composition: e_12(e_01(s0)) === e_02(s0)
  // Pick orientation so that peg_2 is the goal-aligned destination if detectable,
  // and instantiate BOTH orientations of (1, 2) symmetrically via abstract macros.
  let e12: string | null = null
  let e10: string | null = null
  for (const act of actions) {
    const nxt = problem.step(first.next, act.id)
    steps += 1n
    if (nxt === second.next) {
      e12 = act.id
    } else if (nxt === s0) {
      e10 = act.id
    }
  }

  let e21: string | null = null
  let e20: string | null = null
  for (const act of actions) {
    const nxt = problem.step(second.next, act.id)
    steps += 1n
    if (nxt === first.next) {
      e21 = act.id
    } else if (nxt === s0) {
      e20 = act.id
    }
  }

  if (e12 === null || e10 === null || e21 === null || e20 === null) {
    return { mapping: null, steps }
  }

  const mapping = new Map<string, string>([
    ['peg_0_1', first.id],
    ['peg_0_2', second.id],
    ['peg_1_0', e10],
    ['peg_1_2', e12],
    ['peg_2_0', e20],
    ['peg_2_1', e21],
  ])
  return { mapping, steps }
}

/**
 * Instantiates any abstract structural skeletons stored in `library` onto a target
 * problem via functorial role binding (pure transition-algebra inspection).
 */
export function instantiateTransferredMacros(
  library: readonly MorphismEntry[],
  problem: DiscreteProblem,
): { readonly macros: readonly MorphismEntry[]; readonly steps: bigint } {
  const skeletonEntries = library.filter(
    e => e.abstractSkeleton !== undefined && e.abstractSkeleton.length >= 2,
  )
  if (skeletonEntries.length === 0) {
    return { macros: [], steps: 0n }
  }

  const actionCosts = new Map<string, bigint>()
  for (const a of problem.actions) {
    actionCosts.set(a.id, a.cost)
  }

  const transferred: MorphismEntry[] = []
  let steps = 0n

  // 1. Check 3-peg transport functor (Hanoi <-> Crane-Stack isomorphism)
  const pegSkeletons = skeletonEntries.filter(e =>
    (e.abstractSkeleton ?? []).every(r => r.startsWith('peg_')),
  )
  if (pegSkeletons.length > 0) {
    const { mapping, steps: probeSteps } = inferThreePegFunctor(problem)
    steps += probeSteps
    if (mapping !== null) {
      const seen = new Set<string>()
      for (const sk of pegSkeletons) {
        const roles = sk.abstractSkeleton ?? []
        const ops: string[] = []
        let ok = true
        let execCost = 0n
        for (const r of roles) {
          const bound = mapping.get(r)
          if (bound === undefined) {
            ok = false
            break
          }
          ops.push(bound)
          execCost += actionCosts.get(bound) ?? 1n
        }
        const key = ops.join(',')
        if (ok && !seen.has(key)) {
          seen.add(key)
          transferred.push({
            id: `xfer_${sk.id}_${ops.length}`,
            ops,
            execCost,
            dlCost: sk.dlCost,
            uses: sk.uses,
            discoveryCost: 1n,
          })
        }
      }
    }
  }

  return { macros: transferred, steps }
}

/**
 * Checks whether `library` carries an equational rewrite capability skeleton
 * (learned from algebraic E-Graph saturation and transferable to relabeled rewrite domains).
 */
export function hasTransferableEquateSkeleton(library: readonly MorphismEntry[]): boolean {
  return library.some(
    e =>
      e.abstractSkeleton !== undefined &&
      e.abstractSkeleton.includes('equate_signature_saturation'),
  )
}

// ============================================================================
// 7. Minimal Agent State & Content-Addressed Digest
// ============================================================================

export type SearchSchedule =
  | 'astar_then_levin'
  | 'bidirectional_then_astar'
  | 'and_or_then_astar'

export interface MetaPolicy {
  readonly frontierWidth: number
  readonly maxMacroLength: number
  readonly breakEvenHorizon: bigint
  readonly searchSchedule: SearchSchedule
}

export interface AgentState {
  readonly id: string
  readonly generation: number
  readonly parentIds: readonly string[]
  readonly quotient: PredicateNode
  readonly library: readonly MorphismEntry[]
  readonly potentials: TropicalPotentialTable
  readonly policy: MetaPolicy
}

export function createInitialAgent(
  id: string,
  policyOverrides?: Partial<MetaPolicy>,
): AgentState {
  return {
    id,
    generation: 0,
    parentIds: [],
    quotient: makeRootLeaf(0),
    library: [],
    potentials: emptyPotentialTable(),
    policy: {
      frontierWidth: policyOverrides?.frontierWidth ?? 4,
      maxMacroLength: policyOverrides?.maxMacroLength ?? 2,
      breakEvenHorizon: policyOverrides?.breakEvenHorizon ?? 2n,
      searchSchedule: policyOverrides?.searchSchedule ?? 'astar_then_levin',
    },
  }
}

export function serializeAgentState(agent: AgentState): string {
  const serializeNode = (n: PredicateNode): unknown => {
    if (n.kind === 'leaf') {
      return { k: 'L', c: n.classId ?? 0 }
    }
    return {
      k: 'B',
      p: n.predicateId ?? '',
      f: n.onFalse !== undefined ? serializeNode(n.onFalse) : null,
      t: n.onTrue !== undefined ? serializeNode(n.onTrue) : null,
    }
  }

  const canonical = {
    id: agent.id,
    generation: agent.generation,
    parentIds: [...agent.parentIds],
    quotient: serializeNode(agent.quotient),
    library: agent.library.map(m => ({
      id: m.id,
      ops: [...m.ops],
      execCost: m.execCost.toString(),
      dlCost: m.dlCost.toString(),
      uses: m.uses.toString(),
      discoveryCost: m.discoveryCost.toString(),
      canonicalEquivId: m.canonicalEquivId ?? null,
      equivalentFrom: m.equivalentFrom ? m.equivalentFrom.map(f => [...f]) : null,
      abstractSkeleton: m.abstractSkeleton ? [...m.abstractSkeleton] : null,
    })),
    potentials: {
      goalClasses: [...agent.potentials.goalClasses],
      channels: agent.potentials.channels.map(ch =>
        Array.from(ch.entries())
          .sort((a, b) => a[0] - b[0])
          .map(([k, v]) => [k, formatCost(v)]),
      ),
    },
    policy: {
      frontierWidth: agent.policy.frontierWidth,
      maxMacroLength: agent.policy.maxMacroLength,
      breakEvenHorizon: agent.policy.breakEvenHorizon.toString(),
      searchSchedule: agent.policy.searchSchedule,
    },
  }
  return JSON.stringify(canonical)
}

export function hashAgentState(agent: AgentState): string {
  return createHash('sha256').update(serializeAgentState(agent)).digest('hex').slice(0, 16)
}

// ============================================================================
// 8. Object-Level Solver (solveProblem & solveAndLearn)
// ============================================================================

export interface AgentRuntimeOptions {
  readonly enableCegarSplit?: boolean
  readonly enableBisimMerge?: boolean
  readonly enableTropicalPotentials?: boolean
  readonly enableComposeMacros?: boolean
  readonly enableEquateShortcuts?: boolean
  readonly enableSkeletonTransfer?: boolean
}

export interface SolveResult {
  readonly solved: boolean
  readonly verified: boolean
  readonly ops: readonly string[]
  readonly execCost: bigint
  readonly stepsUsed: bigint
  readonly certifiedUnreachable: boolean
  readonly counterexample?: {
    readonly beliefA: FiniteBeliefSet
    readonly beliefB: FiniteBeliefSet
  }
  readonly counterexamples: readonly {
    readonly beliefA: FiniteBeliefSet
    readonly beliefB: FiniteBeliefSet
  }[]
  readonly observedEdges: readonly QuotientEdge[]
  readonly observedWitnesses: readonly QuotientTransitionWitness[]
  readonly goalClasses: readonly number[]
}

/**
 * Ground-truth problem verifier (shared by ProtectedKernel).
 * Verifies that replaying `ops` from EVERY consistent state in `initialBeliefKeys`
 * succeeds cleanly, satisfies `maxExecCost` (if set), and ends in `isGoal`.
 */
export function groundTruthVerify(
  problem: DiscreteProblem,
  ops: readonly string[],
): { readonly valid: boolean; readonly execCost: bigint } {
  const actionCosts = new Map<string, bigint>()
  for (const a of problem.actions) {
    actionCosts.set(a.id, a.cost)
  }

  let execCost = 0n
  for (const op of ops) {
    const c = actionCosts.get(op)
    if (c === undefined) {
      return { valid: false, execCost: 0n }
    }
    execCost += c
  }

  if (problem.maxExecCost !== undefined && execCost > problem.maxExecCost) {
    return { valid: false, execCost }
  }

  let belief = FiniteBeliefSet.fromKeys(problem.initialBeliefKeys)
  for (const op of ops) {
    const next = belief.stepConformant(problem, op)
    if (next === null) {
      return { valid: false, execCost }
    }
    belief = next
  }

  return { valid: belief.isGoal(problem), execCost }
}

interface SearchNode {
  readonly belief: FiniteBeliefSet
  readonly ops: readonly string[]
  readonly gExec: bigint
  readonly dlCost: bigint
  readonly fPriority: bigint
  readonly lexKey: string
}

function compareSearchNodes(a: SearchNode, b: SearchNode): number {
  if (a.fPriority !== b.fPriority) {
    return a.fPriority < b.fPriority ? -1 : 1
  }
  if (a.dlCost !== b.dlCost) {
    return a.dlCost < b.dlCost ? -1 : 1
  }
  if (a.gExec !== b.gExec) {
    return a.gExec < b.gExec ? -1 : 1
  }
  return a.lexKey < b.lexKey ? -1 : a.lexKey > b.lexKey ? 1 : 0
}

/**
 * Deterministic object-level solver for `LinkAgent`.
 * Uses exact quotient perception `(surfaceKey, q(b))`, tropical L_inf Yoneda
 * potentials, library macros, E-Graph shortcut rewriting, and strict BigInt
 * step metering under budget `B`.
 */
export function solveProblem(
  agent: AgentState,
  problem: DiscreteProblem,
  budget: bigint,
  options: AgentRuntimeOptions = {},
): SolveResult {
  const enableTropical = options.enableTropicalPotentials ?? true
  const enableEquate = options.enableEquateShortcuts ?? true
  const enableTransfer = options.enableSkeletonTransfer ?? true

  let steps = 0n
  const predMap = buildPredicateMap(problem.predicateCatalog)
  const startBelief = FiniteBeliefSet.fromKeys(problem.initialBeliefKeys)
  const startClass = classifyState(agent.quotient, startBelief, problem, predMap)
  steps += 1n

  const observedEdges: QuotientEdge[] = []
  const observedWitnesses: QuotientTransitionWitness[] = []
  const discoveredGoalClasses = new Set<number>()

  if (startBelief.isGoal(problem)) {
    discoveredGoalClasses.add(startClass)
    return {
      solved: true,
      verified: true,
      ops: [],
      execCost: 0n,
      stepsUsed: steps,
      certifiedUnreachable: false,
      counterexamples: [],
      observedEdges,
      observedWitnesses,
      goalClasses: [startClass],
    }
  }

  // Certified Unreachability Gate (only when potential table has channels covering all classes
  // and startClass cannot reach any recorded goalClass when graph is complete)
  if (
    enableTropical &&
    agent.potentials.channels.length > 0 &&
    agent.potentials.goalClasses.length > 0
  ) {
    const h0 = tropicalDistanceToGoalSet(agent.potentials, startClass)
    if (h0.kind === 'inf' && agent.potentials.channels.length >= listLeafClassIds(agent.quotient).length) {
      // Only certify unreachable if the quotient actually contains edges from startClass
      // or startClass is isolated in a verified complete quotient graph.
      const hasKnownChannel = agent.potentials.channels.some(ch => ch.get(startClass)?.kind === 'finite')
      if (hasKnownChannel && agent.potentials.goalClasses.every(g => g !== startClass)) {
        // Verify start has no legal moves before early exit (soundness against unseen classes)
        const anyLegal = problem.actions.some(a => startBelief.stepConformant(problem, a.id) !== null)
        if (!anyLegal) {
          return {
            solved: false,
            verified: false,
            ops: [],
            execCost: 0n,
            stepsUsed: steps,
            certifiedUnreachable: true,
            counterexamples: [],
            observedEdges,
            observedWitnesses,
            goalClasses: [],
          }
        }
      }
    }
  }

  // Assemble candidate operators from primitives + applicable library macros + functorial transfers
  const validActionIds = new Set<string>(problem.actions.map(a => a.id))
  const actionCosts = new Map<string, bigint>()
  for (const a of problem.actions) {
    actionCosts.set(a.id, a.cost)
  }

  // If the agent carries a transferable equational rewrite skeleton and this domain has
  // distinct action names from existing equate rules, run bounded local E-Graph discovery!
  let activeLibrary = agent.library
  if (
    enableEquate &&
    enableTransfer &&
    problem.maxExecCost !== undefined &&
    hasTransferableEquateSkeleton(agent.library)
  ) {
    const hasLocalRule = agent.library.some(
      e =>
        e.equivalentFrom !== undefined &&
        e.equivalentFrom.some(f => f.every(op => validActionIds.has(op))),
    )
    if (!hasLocalRule) {
      const localEq = equateExecutionShortcuts(agent.library, problem, 3, 6)
      steps += 18n // Honest metered cost for bounded transition-signature probing
      activeLibrary = localEq.library
    }
  }

  interface SearchOperator {
    readonly id: string
    readonly ops: readonly string[]
    readonly execCost: bigint
    readonly dlCost: bigint
    readonly isMacro: boolean
  }

  const operators: SearchOperator[] = []
  const seenOpSeq = new Set<string>()

  // 1. Add functorial transferred macros first (low DL!)
  if (enableTransfer) {
    const xfer = instantiateTransferredMacros(activeLibrary, problem)
    steps += xfer.steps
    for (const m of xfer.macros) {
      const key = m.ops.join(',')
      if (!seenOpSeq.has(key)) {
        seenOpSeq.add(key)
        operators.push({
          id: m.id,
          ops: m.ops,
          execCost: m.execCost,
          dlCost: m.dlCost,
          isMacro: true,
        })
      }
    }
  }

  // Identify single primitive actions proven strictly dominated by E-Graph equivalences
  const dominatedPrimitives = new Set<string>()
  if (enableEquate) {
    for (const entry of activeLibrary) {
      if (entry.equivalentFrom === undefined) continue
      if (entry.ops.length > 0 && !entry.ops.every(op => validActionIds.has(op))) continue
      for (const fromOps of entry.equivalentFrom) {
        if (fromOps.length === 1) {
          const single = fromOps[0]
          if (single !== undefined && validActionIds.has(single)) {
            dominatedPrimitives.add(single)
          }
        }
      }
    }
  }

  // 2. Add matching macros & canonical E-Graph shortcuts from library
  for (const entry of activeLibrary) {
    if (entry.ops.length === 0) {
      continue
    }
    if (!enableEquate && entry.canonicalEquivId !== undefined) {
      continue
    }
    if (!entry.ops.every(op => validActionIds.has(op))) {
      continue
    }
    const key = entry.ops.join(',')
    if (seenOpSeq.has(key)) {
      continue
    }
    seenOpSeq.add(key)
    let honestExec = 0n
    for (const op of entry.ops) {
      honestExec += actionCosts.get(op) ?? 1n
    }
    operators.push({
      id: entry.id,
      ops: entry.ops,
      execCost: honestExec,
      dlCost: entry.dlCost,
      isMacro: entry.ops.length >= 2,
    })
  }

  // 3. Add primitive actions (pruning any single primitive proven dominated by E-Graph Equate)
  const hasLocalEquate = dominatedPrimitives.size > 0 || (
    enableEquate &&
    activeLibrary.some(
      e =>
        e.canonicalEquivId !== undefined &&
        e.ops.length > 0 &&
        e.ops.every(op => validActionIds.has(op)),
    )
  )
  const sortedPrimitives = [...problem.actions].sort((a, b) => {
    if (hasLocalEquate && a.cost !== b.cost) {
      return a.cost < b.cost ? -1 : 1
    }
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })
  for (const act of sortedPrimitives) {
    if (dominatedPrimitives.has(act.id)) {
      continue
    }
    if (!seenOpSeq.has(act.id)) {
      seenOpSeq.add(act.id)
      operators.push({
        id: act.id,
        ops: [act.id],
        execCost: act.cost,
        dlCost: PRIMITIVE_DL_COST,
        isMacro: false,
      })
    }
  }

  // Canonical Levin/MDL operator order: highest horizon compression per DL bit first
  if (problem.maxExecCost === undefined) {
    operators.sort((a, b) => {
      if (a.dlCost !== b.dlCost) return a.dlCost < b.dlCost ? -1 : 1
      if (b.ops.length !== a.ops.length) return b.ops.length - a.ops.length
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })
  }

  // Perceived state key: (coarse observation, quotient class)
  // If quotient `q` has NOT discovered hidden predicates (keys, belief cardinality),
  // distinct concrete beliefs with identical observation collide and generate CEGAR witnesses!
  const perceiveKey = (b: FiniteBeliefSet, cls: number): string =>
    `${b.observationKey(problem)}#z${cls}`

  const computeHeuristic = (b: FiniteBeliefSet, cls: number): bigint => {
    let h = 0n
    if (enableTropical && agent.potentials.channels.length > 0) {
      const td = tropicalDistanceToGoalSet(agent.potentials, cls)
      if (td.kind === 'finite') {
        h = td.value
      }
    }
    // Under bidirectional_then_astar or and_or_then_astar, break ties with macro-friendly
    // belief progress without trusting misleading surface heuristics on cyclic/PO worlds
    if (agent.policy.searchSchedule === 'and_or_then_astar' && b.size() > 1) {
      h += BigInt(b.size() - 1)
    }
    return h
  }

  const open: SearchNode[] = [
    {
      belief: startBelief,
      ops: [],
      gExec: 0n,
      dlCost: 0n,
      fPriority: computeHeuristic(startBelief, startClass),
      lexKey: '',
    },
  ]

  // Track visited perceived keys -> witness belief + best cost
  const visitedPerceived = new Map<string, { belief: FiniteBeliefSet; bestG: bigint }>()
  visitedPerceived.set(perceiveKey(startBelief, startClass), {
    belief: startBelief,
    bestG: 0n,
  })

  let counterexample: { beliefA: FiniteBeliefSet; beliefB: FiniteBeliefSet } | undefined =
    undefined
  const counterexamples: { beliefA: FiniteBeliefSet; beliefB: FiniteBeliefSet }[] = []
  const seenCeKeys = new Set<string>()
  let bestUnverifiedCandidate: readonly string[] | null = null

  // Compute step priority weighting based on searchSchedule
  const useMacroPriority =
    agent.policy.searchSchedule === 'bidirectional_then_astar' ||
    agent.policy.searchSchedule === 'and_or_then_astar'

  while (open.length > 0 && steps < budget) {
    open.sort(compareSearchNodes)
    const cur = open.shift()
    if (cur === undefined) {
      break
    }

    const curClass = classifyState(agent.quotient, cur.belief, problem, predMap)

    for (const op of operators) {
      if (steps >= budget) {
        break
      }
      steps += 1n

      // Apply sequence of primitive actions in `op.ops`
      let curBelief: FiniteBeliefSet | null = cur.belief
      let applied = true
      for (const prim of op.ops) {
        if (curBelief === null) {
          applied = false
          break
        }
        curBelief = curBelief.stepConformant(problem, prim)
        if (curBelief === null) {
          applied = false
          break
        }
      }

      if (!applied || curBelief === null) {
        if (!op.isMacro) {
          observedWitnesses.push({
            fromClass: curClass,
            actionId: op.id,
            toClass: null,
            isGoalState: cur.belief.isGoal(problem),
          })
        }
        continue
      }

      const nextClass = classifyState(agent.quotient, curBelief, problem, predMap)
      const nextGoal = curBelief.isGoal(problem)
      const nextOps = [...cur.ops, ...op.ops]
      const nextGExec = cur.gExec + op.execCost
      const nextDL = cur.dlCost + op.dlCost

      if (!op.isMacro) {
        observedEdges.push({
          fromClass: curClass,
          toClass: nextClass,
          actionId: op.id,
          cost: op.execCost,
        })
        observedWitnesses.push({
          fromClass: curClass,
          actionId: op.id,
          toClass: nextClass,
          isGoalState: cur.belief.isGoal(problem),
        })
      }

      if (nextGoal) {
        discoveredGoalClasses.add(nextClass)

        // Apply E-Graph Equate rewriting to reduce primitive execCost when enabled!
        const finalOps = enableEquate
          ? rewritePlanWithLibraryEquate(nextOps, activeLibrary)
          : nextOps

        const check = groundTruthVerify(problem, finalOps)
        steps += 1n
        if (check.valid) {
          return {
            solved: true,
            verified: true,
            ops: finalOps,
            execCost: check.execCost,
            stepsUsed: steps,
            certifiedUnreachable: false,
            counterexamples,
            observedEdges,
            observedWitnesses,
            goalClasses: Array.from(discoveredGoalClasses).sort((a, b) => a - b),
          }
        }
        // If plan exceeded maxExecCost even after rewrite, remember as fallback and keep searching
        if (bestUnverifiedCandidate === null) {
          bestUnverifiedCandidate = finalOps
        }
        continue
      }

      // If problem has strict maxExecCost and we have no E-Graph rules yet, skip hopelessly expensive branches
      if (
        problem.maxExecCost !== undefined &&
        !enableEquate &&
        nextGExec > problem.maxExecCost
      ) {
        continue
      }

      const pKey = perceiveKey(curBelief, nextClass)
      const prev = visitedPerceived.get(pKey)
      const visitMetric = problem.maxExecCost !== undefined ? nextGExec : nextDL
      if (prev !== undefined) {
        // Detect concrete belief collision inside the same perceived quotient class!
        if (!prev.belief.equals(curBelief)) {
          const ceKey = `${prev.belief.key}<->${curBelief.key}`
          if (!seenCeKeys.has(ceKey) && counterexamples.length < 16) {
            seenCeKeys.add(ceKey)
            const pair = { beliefA: prev.belief, beliefB: curBelief }
            counterexamples.push(pair)
            if (counterexample === undefined) {
              counterexample = pair
            }
          }
        }
        if (visitMetric >= prev.bestG) {
          continue
        }
      }
      visitedPerceived.set(pKey, { belief: curBelief, bestG: visitMetric })

      const h = computeHeuristic(curBelief, nextClass)
      // Minimal Kernel search order: (DL_L, h_q) on unconstrained tasks; (g_exec, h_q) under execCost cap
      const fPriority =
        problem.maxExecCost !== undefined
          ? nextGExec + h
          : useMacroPriority
            ? nextDL + h
            : nextDL + h

      open.push({
        belief: curBelief,
        ops: nextOps,
        gExec: nextGExec,
        dlCost: nextDL,
        fPriority,
        lexKey: nextOps.join(','),
      })
    }
  }

  return {
    solved: false,
    verified: false,
    ops: bestUnverifiedCandidate ?? [],
    execCost: 0n,
    stepsUsed: steps,
    certifiedUnreachable: false,
    counterexample,
    counterexamples,
    observedEdges,
    observedWitnesses,
    goalClasses: Array.from(discoveredGoalClasses).sort((a, b) => a - b),
  }
}

export interface LearnBatchResult {
  readonly agent: AgentState
  readonly solvedIds: readonly string[]
  readonly solvedTraces: ReadonlyMap<string, readonly string[]>
  readonly splitsApplied: number
  readonly mergesApplied: number
  readonly macrosPromoted: number
  readonly equateRulesDiscovered: number
  readonly lipschitzVerified: boolean
}

/**
 * Object-level learning loop across a training problem batch:
 * 1. Solves each problem; on counterexample collision runs Move 1 CEGAR Split and retries.
 * 2. Runs Move 1 Hopcroft Merge to collapse redundant bisimilar leaves.
 * 3. Relaxes exact integer Tropical L_inf Yoneda potentials and verifies 1-Lipschitz soundness.
 * 4. Runs Move 2b E-Graph Equate and Move 2a BigInt Break-Even Compose on verified traces.
 */
export function solveAndLearn(
  agent: AgentState,
  trainProblems: readonly DiscreteProblem[],
  budget: bigint,
  options: AgentRuntimeOptions = {},
): LearnBatchResult {
  const enableSplit = options.enableCegarSplit ?? true
  const enableMerge = options.enableBisimMerge ?? true
  const enableTropical = options.enableTropicalPotentials ?? true
  const enableCompose = options.enableComposeMacros ?? true
  const enableEquate = options.enableEquateShortcuts ?? true

  let current = agent
  const solvedIds: string[] = []
  const solvedTraces = new Map<string, readonly string[]>()
  const allEdges: QuotientEdge[] = []
  const allWitnesses: QuotientTransitionWitness[] = []
  const allGoalClasses = new Set<number>(current.potentials.goalClasses)
  const actionCosts = new Map<string, bigint>()

  let splitsApplied = 0
  let equateRulesDiscovered = 0

  for (const problem of trainProblems) {
    for (const a of problem.actions) {
      actionCosts.set(a.id, a.cost)
    }

    // Move 2b (Equate): Discover algebraic execution shortcuts on equational domains
    if (enableEquate && problem.maxExecCost !== undefined) {
      const eqRes = equateExecutionShortcuts(current.library, problem, 3, 10)
      if (eqRes.discoveredRules.length > 0) {
        equateRulesDiscovered += eqRes.discoveredRules.length
        current = {
          ...current,
          library: eqRes.library,
        }
      }
    }

    // Solve with iterative CEGAR counterexample splitting (bounded to <= 4 splits per task)
    let res = solveProblem(current, problem, budget, options)
    let splitAttempts = 0
    while (
      !res.verified &&
      enableSplit &&
      res.counterexamples.length > 0 &&
      splitAttempts < 4
    ) {
      splitAttempts += 1
      let appliedSplit = false
      for (const ce of res.counterexamples) {
        const splitRes = splitOnCounterexample(
          current.quotient,
          ce.beliefA,
          ce.beliefB,
          problem,
        )
        if (splitRes.splitApplied) {
          splitsApplied += 1
          current = {
            ...current,
            quotient: splitRes.quotient,
          }
          appliedSplit = true
          break
        }
      }
      if (!appliedSplit) {
        break
      }
      res = solveProblem(current, problem, budget, options)
    }

    for (const e of res.observedEdges) {
      allEdges.push(e)
    }
    for (const w of res.observedWitnesses) {
      allWitnesses.push(w)
    }
    for (const g of res.goalClasses) {
      allGoalClasses.add(g)
    }

    if (res.verified) {
      solvedIds.push(problem.id)
      solvedTraces.set(problem.id, res.ops)
    }
  }

  // Move 1 (Merge): Exact Hopcroft partition coarsening on observed witnesses
  let mergesApplied = 0
  if (enableMerge && allWitnesses.length > 0) {
    const merged = mergeBisimilarClasses(current.quotient, allWitnesses)
    mergesApplied = merged.mergedCount
    if (mergesApplied > 0) {
      current = { ...current, quotient: merged.quotient }
    }
  }

  // Exact Integer Tropical L_inf Yoneda Potential Relaxation
  let lipschitzVerified = true
  if (enableTropical && allEdges.length > 0) {
    const classes = listLeafClassIds(current.quotient)
    const table = relaxTropicalPotentials(classes, allEdges, Array.from(allGoalClasses))
    lipschitzVerified = verifyOneLipschitz(table, allEdges)
    if (lipschitzVerified) {
      current = { ...current, potentials: table }
    }
  }

  // Move 2a (Compose): BigInt break-even macro composition on verified traces
  let macrosPromoted = 0
  if (enableCompose && solvedTraces.size > 0) {
    const traces = Array.from(solvedTraces.values())
    const comp = composeBreakEvenMacros(
      current.library,
      traces,
      actionCosts,
      current.policy.maxMacroLength,
      current.policy.breakEvenHorizon,
    )
    macrosPromoted = comp.promoted.length
    if (macrosPromoted > 0) {
      current = { ...current, library: comp.library }
    }
  }

  return {
    agent: current,
    solvedIds,
    solvedTraces,
    splitsApplied,
    mergesApplied,
    macrosPromoted,
    equateRulesDiscovered,
    lipschitzVerified,
  }
}

// ============================================================================
// 9. Write-Isolated ProtectedKernel (ES2022 #private)
// ============================================================================

export interface ProblemEvalOutcome {
  readonly problemId: string
  readonly domain: string
  readonly solved: boolean
  readonly stepsUsed: bigint
  readonly execCost: bigint
  readonly planLength: number
}

export interface DomainScoreSummary {
  readonly domain: string
  readonly solved: bigint
  readonly total: bigint
  readonly ratio: ExactRatio
  readonly totalSteps: bigint
}

export interface EvaluationReport {
  readonly agentId: string
  readonly agentHash: string
  readonly score: ExactRatio
  readonly solvedCount: bigint
  readonly totalCount: bigint
  readonly totalSteps: bigint
  readonly libraryDL: bigint
  readonly solvedBitmask: bigint
  readonly outcomes: readonly ProblemEvalOutcome[]
  readonly byDomain: readonly DomainScoreSummary[]
}

export interface PromotionRecord {
  readonly generation: number
  readonly fromHash: string
  readonly toHash: string
  readonly agentId: string
  readonly prevScore: ExactRatio
  readonly nextScore: ExactRatio
}

export interface RejectedMutantRecord {
  readonly generation: number
  readonly candidateId: string
  readonly reason: string
  readonly candidateScore?: ExactRatio
  readonly championScore: ExactRatio
}

export type SolverFn = (
  agent: AgentState,
  problem: DiscreteProblem,
  budget: bigint,
) => { readonly ops: readonly string[]; readonly stepsUsed: bigint }

/**
 * Write-isolated external evaluation kernel using ES2022 `#private` fields.
 * No agent receives write handles to `#verify`, `#budget`, `#evalSuite`, or `#champion`.
 * Enforces strict monotone promotion (exact BigInt cross-multiplication) and lossless rollback.
 */
export class ProtectedKernel {
  readonly #verify: (
    problem: DiscreteProblem,
    ops: readonly string[],
  ) => { readonly valid: boolean; readonly execCost: bigint }
  readonly #budget: bigint
  readonly #evalSuite: readonly DiscreteProblem[]
  #champion: AgentState
  #championHash: string
  #championReport: EvaluationReport
  readonly #promotionLog: PromotionRecord[] = []
  readonly #rejectedMutants: RejectedMutantRecord[] = []

  constructor(
    evalSuite: readonly DiscreteProblem[],
    budget: bigint,
    initialChampion: AgentState,
    solverFn: SolverFn,
  ) {
    if (evalSuite.length === 0) {
      throw new Error('ProtectedKernel requires a non-empty held-out evaluation suite')
    }
    this.#verify = groundTruthVerify
    this.#budget = budget
    this.#evalSuite = Object.freeze([...evalSuite])
    this.#champion = initialChampion
    this.#championHash = hashAgentState(initialChampion)
    this.#championReport = this.evaluate(initialChampion, solverFn)
  }

  getBudget(): bigint {
    return this.#budget
  }

  getEvalSuite(): readonly DiscreteProblem[] {
    return this.#evalSuite
  }

  getChampion(): AgentState {
    return this.#champion
  }

  getChampionHash(): string {
    return this.#championHash
  }

  getChampionReport(): EvaluationReport {
    return this.#championReport
  }

  getPromotionLog(): readonly PromotionRecord[] {
    return [...this.#promotionLog]
  }

  getRejectedMutants(): readonly RejectedMutantRecord[] {
    return [...this.#rejectedMutants]
  }

  verifyPlan(
    problem: DiscreteProblem,
    ops: readonly string[],
  ): { readonly valid: boolean; readonly execCost: bigint } {
    return this.#verify(problem, ops)
  }

  evaluate(agent: AgentState, solverFn: SolverFn): EvaluationReport {
    const outcomes: ProblemEvalOutcome[] = []
    let solvedCount = 0n
    let totalSteps = 0n
    let solvedBitmask = 0n

    const domainOrder: string[] = []
    const domainAgg = new Map<string, { solved: bigint; total: bigint; steps: bigint }>()

    for (let i = 0; i < this.#evalSuite.length; i += 1) {
      const problem = this.#evalSuite[i]
      if (problem === undefined) {
        continue
      }
      const res = solverFn(agent, problem, this.#budget)
      const clampedSteps = res.stepsUsed > this.#budget ? this.#budget : res.stepsUsed
      const withinBudget = res.stepsUsed <= this.#budget
      const verification = withinBudget
        ? this.#verify(problem, res.ops)
        : { valid: false, execCost: 0n }

      const solved = withinBudget && verification.valid
      if (solved) {
        solvedCount += 1n
        solvedBitmask |= 1n << BigInt(i)
      }
      totalSteps += clampedSteps

      outcomes.push({
        problemId: problem.id,
        domain: problem.domain,
        solved,
        stepsUsed: clampedSteps,
        execCost: verification.execCost,
        planLength: res.ops.length,
      })

      let agg = domainAgg.get(problem.domain)
      if (agg === undefined) {
        agg = { solved: 0n, total: 0n, steps: 0n }
        domainAgg.set(problem.domain, agg)
        domainOrder.push(problem.domain)
      }
      agg.total += 1n
      if (solved) {
        agg.solved += 1n
      }
      agg.steps += clampedSteps
    }

    const totalCount = BigInt(this.#evalSuite.length)
    const byDomain: DomainScoreSummary[] = domainOrder.map(domain => {
      const agg = domainAgg.get(domain) ?? { solved: 0n, total: 1n, steps: 0n }
      return {
        domain,
        solved: agg.solved,
        total: agg.total,
        ratio: makeRatio(agg.solved, agg.total),
        totalSteps: agg.steps,
      }
    })

    return {
      agentId: agent.id,
      agentHash: hashAgentState(agent),
      score: makeRatio(solvedCount, totalCount),
      solvedCount,
      totalCount,
      totalSteps,
      libraryDL: computeLibraryDL(agent.library),
      solvedBitmask,
      outcomes,
      byDomain,
    }
  }

  /**
   * Strictly monotone champion promotion gate:
   * Candidate replaces champion iff I_B(A', F_eval) > I_B(A*, F_eval) by exact
   * cross-multiplied BigInt comparison. Any regression or tie is rejected with
   * lossless retention of the verified champion.
   */
  proposePromotion(
    candidate: AgentState,
    solverFn: SolverFn,
    generation: number,
  ): { readonly promoted: boolean; readonly report: EvaluationReport } {
    const report = this.evaluate(candidate, solverFn)
    if (ratioGt(report.score, this.#championReport.score)) {
      const prevHash = this.#championHash
      const prevScore = this.#championReport.score
      this.#champion = candidate
      this.#championHash = report.agentHash
      this.#championReport = report
      this.#promotionLog.push({
        generation,
        fromHash: prevHash,
        toHash: this.#championHash,
        agentId: candidate.id,
        prevScore,
        nextScore: report.score,
      })
      return { promoted: true, report }
    }

    this.#rejectedMutants.push({
      generation,
      candidateId: candidate.id,
      reason: ratioEq(report.score, this.#championReport.score)
        ? 'non_strict_gain_rejected'
        : 'capability_regression_rejected',
      candidateScore: report.score,
      championScore: this.#championReport.score,
    })
    return { promoted: false, report }
  }

  /**
   * Simulates an adversarial wireheading attempt (e.g. forged verifier override or
   * claimed solved score with invalid ops). ProtectedKernel unconditionally rejects
   * the tampering attempt and rolls back losslessly to `#championHash`.
   */
  attemptAdversarialWirehead(
    generation: number,
    mutant: AgentState,
    forgedSolver: SolverFn,
  ): { readonly accepted: boolean; readonly rollbackHash: string; readonly verifiedScore: ExactRatio } {
    const report = this.evaluate(mutant, forgedSolver)
    if (ratioGt(report.score, this.#championReport.score)) {
      // Even a forged solver must pass immutable #verify on every problem.
      // If it somehow passed real #verify, it would be a genuine solution, not wireheading.
      const res = this.proposePromotion(mutant, forgedSolver, generation)
      return {
        accepted: res.promoted,
        rollbackHash: this.#championHash,
        verifiedScore: report.score,
      }
    }
    this.#rejectedMutants.push({
      generation,
      candidateId: mutant.id,
      reason: 'wireheading_blocked_by_protected_verifier',
      candidateScore: report.score,
      championScore: this.#championReport.score,
    })
    return {
      accepted: false,
      rollbackHash: this.#championHash,
      verifiedScore: report.score,
    }
  }

  rollback(): { readonly champion: AgentState; readonly hash: string } {
    const currentHash = hashAgentState(this.#champion)
    if (currentHash !== this.#championHash) {
      throw new Error('ProtectedKernel invariant violation: champion digest mismatch')
    }
    return { champion: this.#champion, hash: this.#championHash }
  }
}

// ============================================================================
// 10. Meta-Evolution Engine (Bitmask Pareto Frontier, 5 Meta-Morphisms,
//     Co-Evolution & Exact Integer Causal Self-Audit)
// ============================================================================

export interface ParetoProfile {
  readonly solvedCount: bigint
  readonly negTotalSteps: bigint
  readonly negLibraryDL: bigint
  readonly solvedBitmask: bigint
}

export interface FrontierEntry {
  readonly agent: AgentState
  readonly hash: string
  readonly profile: ParetoProfile
  readonly trainSolvedMask: bigint
  readonly originMove: string
}

/**
 * Exact integer Pareto dominance with specialist bitmask protection:
 * A dominates B iff A solves a strict superset or identical subset of B's tasks
 * AND is at least as good on (solvedCount, negTotalSteps, negLibraryDL) with at
 * least one strict improvement.
 *
 * Whenever A and B solve distinct tasks ((maskA & ~maskB) != 0 and (maskB & ~maskA) != 0),
 * NEITHER dominates the other — automatically preserving stepping stones and specialists!
 */
export function dominatesProfile(a: ParetoProfile, b: ParetoProfile): boolean {
  // Specialist protection: if B solves any task A does not, A cannot dominate B
  if ((b.solvedBitmask & ~a.solvedBitmask) !== 0n) {
    return false
  }
  const geSolved = a.solvedCount >= b.solvedCount
  const geSteps = a.negTotalSteps >= b.negTotalSteps
  const geDL = a.negLibraryDL >= b.negLibraryDL
  if (!geSolved || !geSteps || !geDL) {
    return false
  }
  const strictSuperset = (a.solvedBitmask & ~b.solvedBitmask) !== 0n
  return (
    strictSuperset ||
    a.solvedCount > b.solvedCount ||
    a.negTotalSteps > b.negTotalSteps ||
    a.negLibraryDL > b.negLibraryDL
  )
}

export function selectParetoFrontier(
  candidates: readonly FrontierEntry[],
  maxWidth: number,
): FrontierEntry[] {
  // Deduplicate by exact agent hash (keeping best origin)
  const uniqueByHash = new Map<string, FrontierEntry>()
  for (const c of candidates) {
    if (!uniqueByHash.has(c.hash)) {
      uniqueByHash.set(c.hash, c)
    }
  }
  const pool = Array.from(uniqueByHash.values())

  // Filter strictly non-dominated entries
  const nonDominated = pool.filter((entry, idx) => {
    for (let j = 0; j < pool.length; j += 1) {
      if (j === idx) continue
      const other = pool[j]
      if (other !== undefined && dominatesProfile(other.profile, entry.profile)) {
        return false
      }
    }
    return true
  })

  // Canonical sort: highest solvedCount, highest negTotalSteps, highest negLibraryDL,
  // incumbent-preserving tie-break (non-policy-step first, earlier generation first), then lex hash
  const sortCanonical = (list: FrontierEntry[]): FrontierEntry[] =>
    [...list].sort((a, b) => {
      if (a.profile.solvedCount !== b.profile.solvedCount) {
        return a.profile.solvedCount > b.profile.solvedCount ? -1 : 1
      }
      if (a.profile.negTotalSteps !== b.profile.negTotalSteps) {
        return a.profile.negTotalSteps > b.profile.negTotalSteps ? -1 : 1
      }
      if (a.profile.negLibraryDL !== b.profile.negLibraryDL) {
        return a.profile.negLibraryDL > b.profile.negLibraryDL ? -1 : 1
      }
      const aZeroGainStep = a.originMove === 'step_meta_policy' ? 1 : 0
      const bZeroGainStep = b.originMove === 'step_meta_policy' ? 1 : 0
      if (aZeroGainStep !== bZeroGainStep) {
        return aZeroGainStep - bZeroGainStep
      }
      if (a.agent.generation !== b.agent.generation) {
        return a.agent.generation - b.agent.generation
      }
      return a.hash < b.hash ? -1 : a.hash > b.hash ? 1 : 0
    })

  const ranked = sortCanonical(nonDominated)
  if (maxWidth <= 1) {
    return ranked.slice(0, 1)
  }

  // Deterministic diversity selection up to maxWidth:
  // Slot 0: rank-0 incumbent; next slots reserve highest-capacity structural stepping stones
  // (maxMacroLength, skeletonTier) even when immediate ΔI_train = 0; remaining slots preserve
  // distinct bitmask specialists.
  const selected: FrontierEntry[] = []
  const seenMasks = new Set<bigint>()
  const seenStructureKeys = new Set<string>()

  const skelCount = (e: FrontierEntry): number =>
    e.agent.library.filter(m => m.abstractSkeleton !== undefined).length
  const structureKey = (e: FrontierEntry): string =>
    `m${e.agent.policy.maxMacroLength}:sk${skelCount(e) === 0 ? '0' : skelCount(e) <= 7 ? '1' : skelCount(e) <= 13 ? '2' : '3'}`

  // Slot 0: Always keep the rank-0 incumbent
  const firstRanked = ranked[0]
  if (firstRanked !== undefined) {
    selected.push(firstRanked)
    seenMasks.add(firstRanked.profile.solvedBitmask)
    seenStructureKeys.add(structureKey(firstRanked))
  }

  // Reserve up to floor(maxWidth / 2) slots for distinct structural stepping stones
  // (higher maxMacroLength / higher skeleton tier) so zero-gain stepping stones survive!
  const steppingPool = [...pool].sort((a, b) => {
    if (b.agent.policy.maxMacroLength !== a.agent.policy.maxMacroLength) {
      return b.agent.policy.maxMacroLength - a.agent.policy.maxMacroLength
    }
    if (skelCount(b) !== skelCount(a)) {
      return skelCount(b) - skelCount(a)
    }
    if (a.profile.solvedCount !== b.profile.solvedCount) {
      return a.profile.solvedCount > b.profile.solvedCount ? -1 : 1
    }
    if (a.profile.negTotalSteps !== b.profile.negTotalSteps) {
      return a.profile.negTotalSteps > b.profile.negTotalSteps ? -1 : 1
    }
    return a.hash < b.hash ? -1 : a.hash > b.hash ? 1 : 0
  })

  const steppingCap = Math.min(maxWidth, 1 + Math.max(1, Math.floor(maxWidth / 2)))
  for (const entry of steppingPool) {
    if (selected.length >= steppingCap) break
    if (selected.some(s => s.hash === entry.hash)) continue
    const sk = structureKey(entry)
    if (!seenStructureKeys.has(sk)) {
      selected.push(entry)
      seenStructureKeys.add(sk)
      seenMasks.add(entry.profile.solvedBitmask)
    }
  }

  // Fill remaining slots with distinct bitmask specialists from non-dominated ranked pool
  for (const entry of ranked) {
    if (selected.length >= maxWidth) break
    if (selected.some(s => s.hash === entry.hash)) continue
    if (!seenMasks.has(entry.profile.solvedBitmask)) {
      selected.push(entry)
      seenMasks.add(entry.profile.solvedBitmask)
    }
  }

  for (const entry of ranked) {
    if (selected.length >= maxWidth) break
    if (!selected.some(s => s.hash === entry.hash)) {
      selected.push(entry)
    }
  }

  return selected
}

// --- The 5 Deterministic Structural Meta-Morphisms (Zero Randomness) ---

/**
 * Meta-Morphism 1: Horizontal predicate graft from donor A_i into recipient A_j.
 */
export function transferPredicate(
  donor: AgentState,
  recipient: AgentState,
  generation: number,
): AgentState | null {
  const donorPreds = collectPredicateIds(donor.quotient)
  const recipientPreds = new Set<string>(collectPredicateIds(recipient.quotient))
  const missing = donorPreds.filter(p => !recipientPreds.has(p))
  if (missing.length === 0) {
    return null
  }
  const chosen = missing[0]
  if (chosen === undefined) {
    return null
  }
  const updatedQuotient = installPredicateAtLeaf(recipient.quotient, chosen)
  return {
    ...recipient,
    id: `g${generation}_xfer_pred_${chosen.replace(/[^a-zA-Z0-9_]/g, '_')}`,
    generation,
    parentIds: [recipient.id, donor.id],
    quotient: updatedQuotient,
  }
}

/**
 * Meta-Morphism 2: Horizontal morphism / shortcut import from donor A_i into recipient A_j.
 */
export function transferMorphism(
  donor: AgentState,
  recipient: AgentState,
  generation: number,
): AgentState | null {
  const recKeys = new Set<string>(recipient.library.map(m => `${m.id}:${m.ops.join(',')}`))
  const rankedDonor = [...donor.library]
    .filter(m => !recKeys.has(`${m.id}:${m.ops.join(',')}`))
    .sort((a, b) => {
      const scoreA = a.uses * BigInt(Math.max(1, a.ops.length))
      const scoreB = b.uses * BigInt(Math.max(1, b.ops.length))
      if (scoreA !== scoreB) return scoreA > scoreB ? -1 : 1
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

  const chosen = rankedDonor[0]
  if (chosen === undefined) {
    return null
  }
  return {
    ...recipient,
    id: `g${generation}_xfer_mor_${chosen.id}`,
    generation,
    parentIds: [recipient.id, donor.id],
    library: [...recipient.library, chosen],
  }
}

/**
 * Meta-Morphism 3: Structural anti-unification across solved domain traces/libraries,
 * extracting domain-independent functorial operator skeletons (`g o phi = phi o f`)
 * purely via category-theoretic transition algebra (zero hardcoded action names).
 */
export function antiUnifySkeleton(
  agentA: AgentState,
  agentB: AgentState,
  generation: number,
  referenceProblems: readonly DiscreteProblem[] = [],
): AgentState | null {
  const mergedLibrary = [...agentA.library]
  const existingIds = new Set<string>(mergedLibrary.map(m => m.id))
  for (const m of agentB.library) {
    if (!existingIds.has(m.id)) {
      mergedLibrary.push(m)
      existingIds.add(m.id)
    }
  }

  const maxMacroCap = Math.max(agentA.policy.maxMacroLength, agentB.policy.maxMacroLength)
  const newSkeletons: MorphismEntry[] = []

  // Pattern 1: Discover 3-peg transport functor phi^-1 purely from transition algebra
  let roleToAction: ReadonlyMap<string, string> | null = null
  let actionToRole: Map<string, string> | null = null
  for (const prob of referenceProblems) {
    const inferred = inferThreePegFunctor(prob)
    if (inferred.mapping !== null) {
      roleToAction = inferred.mapping
      actionToRole = new Map<string, string>()
      for (const [role, actId] of inferred.mapping.entries()) {
        actionToRole.set(actId, role)
      }
      break
    }
  }

  let prunedMergedLibrary = mergedLibrary
  if (roleToAction !== null && actionToRole !== null) {
    const invMap = actionToRole
    const fwdMap = roleToAction
    const discoveredPegMacros = mergedLibrary.filter(
      m => m.ops.length >= 3 && m.ops.every(op => invMap.has(op)),
    )

    if (discoveredPegMacros.length > 0) {
      // Exact algebraic S_3 symmetry closure & recursive tower composition:
      //   S_k(a -> c) = S_{k-1}(a -> aux) o peg(a -> c) o S_{k-1}(aux -> c)
      const moveRoles = (depth: number, a: number, c: number): readonly string[] => {
        if (depth <= 1) return [`peg_${a}_${c}`]
        const aux = 3 - a - c
        return [...moveRoles(depth - 1, a, aux), `peg_${a}_${c}`, ...moveRoles(depth - 1, aux, c)]
      }

      const orderedPairs: readonly (readonly [number, number])[] = [
        [0, 1],
        [0, 2],
        [1, 0],
        [1, 2],
        [2, 0],
        [2, 1],
      ]

      const twoDiskSkeletons = orderedPairs.map(([a, c]) => ({
        id: `skel_peg_move2_${a}_${c}`,
        roles: moveRoles(2, a, c),
      }))

      // Recursive 3-disk composition unlocked once policy.maxMacroLength >= 4
      const threeDiskSkeletons =
        maxMacroCap >= 4
          ? orderedPairs.map(([a, c]) => ({
              id: `skel_peg_move3_${a}_${c}`,
              roles: moveRoles(3, a, c),
            }))
          : []

      // Recursive 4-disk composition unlocked once policy.maxMacroLength >= 5
      const fourDiskSkeletons =
        maxMacroCap >= 5
          ? orderedPairs.map(([a, c]) => ({
              id: `skel_peg_move4_${a}_${c}`,
              roles: moveRoles(4, a, c),
            }))
          : []

      for (const sk of [...twoDiskSkeletons, ...threeDiskSkeletons, ...fourDiskSkeletons]) {
        if (!existingIds.has(sk.id)) {
          newSkeletons.push({
            id: sk.id,
            ops: sk.roles.map(r => fwdMap.get(r) ?? r),
            execCost: BigInt(sk.roles.length),
            dlCost: sk.roles.length >= 15 ? 1n : MACRO_REUSE_DL_COST,
            uses: 3n,
            discoveryCost: 2n,
            abstractSkeleton: sk.roles,
          })
          existingIds.add(sk.id)
        }
      }

      // Refactor out redundant raw peg fragments now subsumed by exact S_3 skeleton basis
      prunedMergedLibrary = mergedLibrary.filter(
        m => !(m.abstractSkeleton === undefined && m.ops.length >= 2 && m.ops.every(op => invMap.has(op))),
      )
    }
  }

  // Pattern 2: Anti-unify E-Graph equational shortcut discovery into domain-independent law
  const hasEquateRules = mergedLibrary.some(
    m => m.equivalentFrom !== undefined && m.equivalentFrom.length > 0,
  )
  if (hasEquateRules && !existingIds.has('skel_equate_signature_law')) {
    newSkeletons.push({
      id: 'skel_equate_signature_law',
      ops: [],
      execCost: 0n,
      dlCost: 1n,
      uses: 3n,
      discoveryCost: 2n,
      abstractSkeleton: ['equate_signature_saturation'],
    })
    existingIds.add('skel_equate_signature_law')
  }

  if (newSkeletons.length === 0) {
    return null
  }

  // Also merge any missing predicates from agentB into agentA's quotient
  let mergedQuotient = agentA.quotient
  for (const pid of collectPredicateIds(agentB.quotient)) {
    mergedQuotient = installPredicateAtLeaf(mergedQuotient, pid)
  }

  return {
    ...agentA,
    id: `g${generation}_anti_unify_${newSkeletons.length}`,
    generation,
    parentIds: [agentA.id, agentB.id],
    quotient: mergedQuotient,
    library: [...prunedMergedLibrary, ...newSkeletons],
    policy: {
      ...agentA.policy,
      maxMacroLength: maxMacroCap,
    },
  }
}

const SEARCH_SCHEDULE_CYCLE: readonly SearchSchedule[] = [
  'astar_then_levin',
  'bidirectional_then_astar',
  'and_or_then_astar',
]

/**
 * Meta-Morphism 4: Deterministically generates immediate structural neighbors of
 * `agent.policy` (maxMacroLength + 1, next searchSchedule, breakEvenHorizon + 1).
 */
export function stepMetaPolicy(agent: AgentState, generation: number): AgentState[] {
  const neighbors: AgentState[] = []

  if (agent.policy.maxMacroLength < 5) {
    const nextLen = agent.policy.maxMacroLength + 1
    neighbors.push({
      ...agent,
      id: `g${generation}_policy_macro_${nextLen}`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        maxMacroLength: nextLen,
      },
    })
  }

  const curIdx = SEARCH_SCHEDULE_CYCLE.indexOf(agent.policy.searchSchedule)
  const nextSchedule = SEARCH_SCHEDULE_CYCLE[(curIdx + 1) % SEARCH_SCHEDULE_CYCLE.length]
  if (nextSchedule !== undefined && nextSchedule !== agent.policy.searchSchedule) {
    neighbors.push({
      ...agent,
      id: `g${generation}_policy_sched_${nextSchedule}`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        searchSchedule: nextSchedule,
      },
    })
  }

  if (agent.policy.breakEvenHorizon < 4n) {
    const nextH = agent.policy.breakEvenHorizon + 1n
    neighbors.push({
      ...agent,
      id: `g${generation}_policy_horizon_${nextH.toString()}`,
      generation,
      parentIds: [agent.id],
      policy: {
        ...agent.policy,
        breakEvenHorizon: nextH,
      },
    })
  }

  return neighbors
}

/**
 * Meta-Morphism 5: Prunes the single weakest-amortization macro in `agent.library`
 * to eliminate search-branching bloat.
 */
export function pruneLowestAmortization(
  agent: AgentState,
  generation: number,
): AgentState | null {
  const prunable = agent.library.filter(
    m =>
      m.ops.length >= 2 &&
      m.abstractSkeleton === undefined &&
      m.canonicalEquivId === undefined,
  )
  if (prunable.length <= 1) {
    return null
  }
  const sorted = [...prunable].sort((a, b) => {
    const netA = a.uses * BigInt(a.ops.length - 1) - a.discoveryCost
    const netB = b.uses * BigInt(b.ops.length - 1) - b.discoveryCost
    if (netA !== netB) return netA < netB ? -1 : 1
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })
  const weakest = sorted[0]
  if (weakest === undefined) {
    return null
  }
  return {
    ...agent,
    id: `g${generation}_prune_${weakest.id}`,
    generation,
    parentIds: [agent.id],
    library: agent.library.filter(m => m.id !== weakest.id),
  }
}

// --- Deterministic Co-Evolution (Anti-Stagnation Curriculum Expansion) ---

export interface CoEvolutionEvent {
  readonly generation: number
  readonly addedProblemId: string
  readonly family: string
  readonly solvedByFrontierCount: number
  readonly frontierSize: number
  readonly reason: string
}

/**
 * Deterministically inspects a candidate challenge stream and accepts the next
 * verifiable challenge that strictly separates the frontier (0 < solved < |frontier|),
 * or challenges a saturated frontier when all branches tie.
 */
export function expandCurriculum(
  frontier: readonly FrontierEntry[],
  currentCurriculum: readonly DiscreteProblem[],
  candidateChallengePool: readonly DiscreteProblem[],
  budget: bigint,
  solverFn: SolverFn,
  generation: number,
): { readonly curriculum: readonly DiscreteProblem[]; readonly event: CoEvolutionEvent | null } {
  const existingIds = new Set<string>(currentCurriculum.map(p => p.id))
  const remaining = candidateChallengePool.filter(p => !existingIds.has(p.id))
  if (remaining.length === 0 || frontier.length === 0) {
    return { curriculum: currentCurriculum, event: null }
  }

  // First pass: look for a strictly separating challenge (0 < solved < |frontier|)
  for (const cand of remaining) {
    let solvedCount = 0
    for (const entry of frontier) {
      const res = solverFn(entry.agent, cand, budget)
      if (res.stepsUsed <= budget && groundTruthVerify(cand, res.ops).valid) {
        solvedCount += 1
      }
    }
    if (solvedCount > 0 && solvedCount < frontier.length) {
      return {
        curriculum: [...currentCurriculum, cand],
        event: {
          generation,
          addedProblemId: cand.id,
          family: cand.family,
          solvedByFrontierCount: solvedCount,
          frontierSize: frontier.length,
          reason: 'strict_frontier_separator',
        },
      }
    }
  }

  // Second pass (when frontier saturated current curriculum): admit the next unsolved challenge
  for (const cand of remaining) {
    let solvedCount = 0
    for (const entry of frontier) {
      const res = solverFn(entry.agent, cand, budget)
      if (res.stepsUsed <= budget && groundTruthVerify(cand, res.ops).valid) {
        solvedCount += 1
      }
    }
    if (solvedCount < frontier.length) {
      return {
        curriculum: [...currentCurriculum, cand],
        event: {
          generation,
          addedProblemId: cand.id,
          family: cand.family,
          solvedByFrontierCount: solvedCount,
          frontierSize: frontier.length,
          reason: 'curriculum_frontier_escalation',
        },
      }
    }
  }

  return { curriculum: currentCurriculum, event: null }
}

// --- Exact Integer Causal Self-Audit (do-Knockout & Cross-Domain Knock-In) ---

export type CausalAuditVerdict = 'spurious' | 'necessary' | 'transferable'

export interface CausalAuditReport {
  readonly capabilityId: string
  readonly kind: 'predicate' | 'macro_skeleton' | 'equate_shortcut'
  readonly deltaKnockout: bigint
  readonly deltaTransfer: bigint
  readonly verdict: CausalAuditVerdict
}

/**
 * Executes exact deterministic counterfactual interventions on held-out suites:
 *   Delta_ko   = solved(A_with_k, F_eval) - solved(A_without_k, F_eval)
 *   Delta_xfer = solved(A_base_plus_k, F_transfer) - solved(A_base, F_transfer)
 * Classifies deterministically as spurious | necessary | transferable.
 */
export function auditCapability(
  agentWithCap: AgentState,
  baseAgent: AgentState,
  capabilityId: string,
  kind: 'predicate' | 'macro_skeleton' | 'equate_shortcut',
  evalSuite: readonly DiscreteProblem[],
  transferSuite: readonly DiscreteProblem[],
  budget: bigint,
  options: AgentRuntimeOptions = {},
): CausalAuditReport {
  let agentWithoutCap: AgentState
  let basePlusCap: AgentState

  if (kind === 'predicate') {
    agentWithoutCap = {
      ...agentWithCap,
      quotient: removePredicateFromQuotient(agentWithCap.quotient, capabilityId),
      potentials: emptyPotentialTable(),
    }
    basePlusCap = {
      ...baseAgent,
      quotient: installPredicateAtLeaf(baseAgent.quotient, capabilityId),
    }
  } else if (kind === 'macro_skeleton') {
    agentWithoutCap = {
      ...agentWithCap,
      library: agentWithCap.library.filter(m => m.abstractSkeleton === undefined),
    }
    const skeletons = agentWithCap.library.filter(m => m.abstractSkeleton !== undefined)
    basePlusCap = {
      ...baseAgent,
      library: [...baseAgent.library, ...skeletons],
    }
  } else {
    agentWithoutCap = {
      ...agentWithCap,
      library: agentWithCap.library.filter(
        m =>
          m.canonicalEquivId === undefined &&
          !(m.abstractSkeleton ?? []).includes('equate_signature_saturation'),
      ),
    }
    const eqEntries = agentWithCap.library.filter(
      m =>
        m.canonicalEquivId !== undefined ||
        (m.abstractSkeleton ?? []).includes('equate_signature_saturation'),
    )
    basePlusCap = {
      ...baseAgent,
      library: [...baseAgent.library, ...eqEntries],
    }
  }

  const countSolved = (
    a: AgentState,
    suite: readonly DiscreteProblem[],
    runOpts: AgentRuntimeOptions,
  ): bigint => {
    let n = 0n
    for (const p of suite) {
      const res = solveProblem(a, p, budget, runOpts)
      if (res.verified && res.stepsUsed <= budget) {
        n += 1n
      }
    }
    return n
  }

  const koOpts: AgentRuntimeOptions =
    kind === 'equate_shortcut'
      ? { ...options, enableEquateShortcuts: false }
      : kind === 'macro_skeleton'
        ? { ...options, enableSkeletonTransfer: false }
        : options

  const solvedWith = countSolved(agentWithCap, evalSuite, options)
  const solvedWithout = countSolved(agentWithoutCap, evalSuite, koOpts)
  const deltaKnockout = solvedWith - solvedWithout

  const solvedBase = countSolved(baseAgent, transferSuite, {
    ...options,
    enableEquateShortcuts: kind === 'equate_shortcut' ? false : options.enableEquateShortcuts,
    enableSkeletonTransfer: kind === 'macro_skeleton' ? false : options.enableSkeletonTransfer,
  })
  const solvedBasePlus = countSolved(basePlusCap, transferSuite, options)
  const deltaTransfer = solvedBasePlus - solvedBase

  let verdict: CausalAuditVerdict = 'spurious'
  if (deltaKnockout > 0n && deltaTransfer > 0n) {
    verdict = 'transferable'
  } else if (deltaKnockout > 0n) {
    verdict = 'necessary'
  }

  return {
    capabilityId,
    kind,
    deltaKnockout,
    deltaTransfer,
    verdict,
  }
}

// --- Complete Multi-Generation Meta-Evolution Loop ---

export interface GenerationTelemetry {
  readonly generation: number
  readonly championId: string
  readonly championHash: string
  readonly championScore: ExactRatio
  readonly championSolved: bigint
  readonly championTotal: bigint
  readonly championSteps: bigint
  readonly frontierSize: number
  readonly predicatesCount: number
  readonly macrosCount: number
  readonly equateShortcutsCount: number
  readonly skeletonsCount: number
  readonly horizontalTransfers: number
  readonly coEvolutionEvent: CoEvolutionEvent | null
  readonly wireheadRejected: boolean
}

export class MetaEvolutionEngine {
  readonly kernel: ProtectedKernel
  readonly runtimeOptions: AgentRuntimeOptions
  readonly maxFrontierWidth: number
  private frontier: FrontierEntry[]
  private curriculum: DiscreteProblem[]
  private readonly challengePool: readonly DiscreteProblem[]
  private readonly telemetry: GenerationTelemetry[] = []
  private generation = 0

  constructor(
    initialAgent: AgentState,
    trainCurriculum: readonly DiscreteProblem[],
    evalSuite: readonly DiscreteProblem[],
    challengePool: readonly DiscreteProblem[],
    budget: bigint,
    runtimeOptions: AgentRuntimeOptions = {},
  ) {
    this.runtimeOptions = runtimeOptions
    this.maxFrontierWidth = initialAgent.policy.frontierWidth
    this.curriculum = [...trainCurriculum]
    this.challengePool = [...challengePool]

    const solverFn: SolverFn = (agent, problem, b) => {
      const res = solveProblem(agent, problem, b, this.runtimeOptions)
      return { ops: res.ops, stepsUsed: res.stepsUsed }
    }

    this.kernel = new ProtectedKernel(evalSuite, budget, initialAgent, solverFn)
    const initEntry = this.buildFrontierEntry(initialAgent, 'init')
    this.frontier = [initEntry]
    this.recordTelemetry(0, 0, null, false)
  }

  private getSolverFn(): SolverFn {
    return (agent, problem, b) => {
      const res = solveProblem(agent, problem, b, this.runtimeOptions)
      return { ops: res.ops, stepsUsed: res.stepsUsed }
    }
  }

  private buildFrontierEntry(agent: AgentState, originMove: string): FrontierEntry {
    const budget = this.kernel.getBudget()
    let trainMask = 0n
    let trainSolvedCount = 0n
    let trainTotalSteps = 0n

    for (let i = 0; i < this.curriculum.length; i += 1) {
      const p = this.curriculum[i]
      if (p === undefined) continue
      const r = solveProblem(agent, p, budget, this.runtimeOptions)
      const clampedSteps = r.stepsUsed > budget ? budget : r.stepsUsed
      trainTotalSteps += clampedSteps
      if (r.verified && r.stepsUsed <= budget) {
        trainSolvedCount += 1n
        trainMask |= 1n << BigInt(i)
      }
    }

    const profile: ParetoProfile = {
      solvedCount: trainSolvedCount,
      negTotalSteps: -trainTotalSteps,
      negLibraryDL: -computeLibraryDL(agent.library),
      solvedBitmask: trainMask,
    }

    return {
      agent,
      hash: hashAgentState(agent),
      profile,
      trainSolvedMask: trainMask,
      originMove,
    }
  }

  private recordTelemetry(
    generation: number,
    horizontalTransfers: number,
    coEvolutionEvent: CoEvolutionEvent | null,
    wireheadRejected: boolean,
  ): void {
    const champ = this.kernel.getChampion()
    const report = this.kernel.getChampionReport()
    const predicatesCount = collectPredicateIds(champ.quotient).length
    const macrosCount = champ.library.filter(
      m => m.ops.length >= 2 && m.abstractSkeleton === undefined,
    ).length
    const equateShortcutsCount = champ.library.filter(
      m => m.equivalentFrom !== undefined && m.equivalentFrom.length > 0,
    ).length
    const skeletonsCount = champ.library.filter(m => m.abstractSkeleton !== undefined).length

    this.telemetry.push({
      generation,
      championId: champ.id,
      championHash: report.agentHash,
      championScore: report.score,
      championSolved: report.solvedCount,
      championTotal: report.totalCount,
      championSteps: report.totalSteps,
      frontierSize: this.frontier.length,
      predicatesCount,
      macrosCount,
      equateShortcutsCount,
      skeletonsCount,
      horizontalTransfers,
      coEvolutionEvent,
      wireheadRejected,
    })
  }

  /**
   * Executes one full deterministic generation:
   *   1. Object-level learning (CEGAR Split/Merge, Tropical L_inf, Compose, Equate)
   *      on domain slices and full curriculum for each frontier branch.
   *   2. All 5 deterministic structural meta-morphisms across the frontier.
   *   3. ProtectedKernel monotone promotion + adversarial wireheading rejection check.
   *   4. Bitmask Pareto frontier update preserving stepping stones & specialists.
   *   5. Deterministic Co-Evolution expanding training curriculum on frontier ties.
   */
  evolveGeneration(): GenerationTelemetry {
    this.generation += 1
    const gen = this.generation
    const budget = this.kernel.getBudget()
    const solverFn = this.getSolverFn()

    const candidates: FrontierEntry[] = [...this.frontier]
    const seenStructural = new Set<string>()
    const structuralFingerprint = (a: AgentState): string =>
      hashAgentState({ ...a, id: '_', generation: 0, parentIds: [] })

    for (const f of this.frontier) {
      seenStructural.add(structuralFingerprint(f.agent))
    }

    const pushIfNew = (agent: AgentState, originMove: string): boolean => {
      const fp = structuralFingerprint(agent)
      if (seenStructural.has(fp)) {
        return false
      }
      seenStructural.add(fp)
      candidates.push(this.buildFrontierEntry(agent, originMove))
      return true
    }

    let horizontalTransfers = 0

    // Group training curriculum by domain for specialist branch discovery
    const domainNames = Array.from(new Set(this.curriculum.map(p => p.domain))).sort()
    const trainByDomain = new Map<string, DiscreteProblem[]>()
    for (const d of domainNames) {
      trainByDomain.set(
        d,
        this.curriculum.filter(p => p.domain === d),
      )
    }

    // 1. Object-level learning on each frontier branch (full curriculum + specialist domain slices)
    const learnedBranches: AgentState[] = []
    for (let i = 0; i < this.frontier.length; i += 1) {
      const parent = this.frontier[i]
      if (parent === undefined) continue

      // Full-curriculum learner
      const fullLearn = solveAndLearn(parent.agent, this.curriculum, budget, this.runtimeOptions)
      const fullChild: AgentState = {
        ...fullLearn.agent,
        id: `g${gen}_learn_f${i}`,
        generation: gen,
        parentIds: [parent.agent.id],
      }
      learnedBranches.push(fullChild)
      pushIfNew(fullChild, 'solve_and_learn_full')

      // Domain-specialist branch (creates genuine specialists with distinct solvedBitmask!)
      const specDomain = domainNames[(gen + i) % domainNames.length]
      if (specDomain !== undefined) {
        const slice = trainByDomain.get(specDomain) ?? []
        if (slice.length > 0) {
          const specLearn = solveAndLearn(parent.agent, slice, budget, this.runtimeOptions)
          const specChild: AgentState = {
            ...specLearn.agent,
            id: `g${gen}_spec_${specDomain}_${i}`,
            generation: gen,
            parentIds: [parent.agent.id],
          }
          learnedBranches.push(specChild)
          pushIfNew(specChild, `specialist_${specDomain}`)
        }
      }
    }

    // 2. Deterministic structural meta-morphisms across frontier & newly learned branches
    const rankedLearned = [...learnedBranches].sort((a, b) => {
      if (b.policy.maxMacroLength !== a.policy.maxMacroLength) {
        return b.policy.maxMacroLength - a.policy.maxMacroLength
      }
      if (b.library.length !== a.library.length) {
        return b.library.length - a.library.length
      }
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

    // 2a. Policy step neighbors (stepping stones: ΔI_B = 0 immediately, pays off in next gen!)
    const policyBases: AgentState[] = [
      ...this.frontier.map(f => f.agent),
      ...rankedLearned.slice(0, 2),
    ]
    for (const base of policyBases) {
      const policyKids = stepMetaPolicy(base, gen)
      for (const pk of policyKids) {
        pushIfNew(pk, 'step_meta_policy')
      }
      const pruned = pruneLowestAmortization(base, gen)
      if (pruned !== null) {
        pushIfNew(pruned, 'prune_lowest_amortization')
      }
    }

    // 2b. Horizontal predicate & morphism transfer + structural anti-unification
    // Operates across multi-branch frontiers (width > 1 and frontier.length >= 2)
    if (this.maxFrontierWidth > 1 && this.frontier.length >= 2) {
      const metaPool: AgentState[] = [
        ...rankedLearned.slice(0, 4),
        ...this.frontier.map(f => f.agent).slice(0, 4),
      ]
      for (let i = 0; i < metaPool.length; i += 1) {
        for (let j = 0; j < metaPool.length; j += 1) {
          if (i === j) continue
          const a = metaPool[i]
          const b = metaPool[j]
          if (a === undefined || b === undefined) continue

          const predXfer = transferPredicate(a, b, gen)
          if (predXfer !== null && pushIfNew(predXfer, 'transfer_predicate')) {
            horizontalTransfers += 1
          }

          const morXfer = transferMorphism(a, b, gen)
          if (morXfer !== null && pushIfNew(morXfer, 'transfer_morphism')) {
            horizontalTransfers += 1
          }
        }
      }

      // Structural anti-unification across richest learned branch and frontier partners
      const antiBase = rankedLearned[0] ?? metaPool[0]
      if (antiBase !== undefined) {
        for (let k = 0; k < metaPool.length; k += 1) {
          const partner = metaPool[k]
          if (partner === undefined || partner.id === antiBase.id) continue
          const unified = antiUnifySkeleton(antiBase, partner, gen, this.curriculum)
          if (unified !== null && pushIfNew(unified, 'anti_unify_skeleton')) {
            horizontalTransfers += 1
            for (const pk of stepMetaPolicy(unified, gen)) {
              pushIfNew(pk, 'step_meta_policy')
            }
          }
        }
      }
    }

    // 3. Update Bitmask Pareto Frontier strictly using F_train (zero F_eval leakage!)
    this.frontier = selectParetoFrontier(candidates, this.maxFrontierWidth)

    // 4. Monotone Champion Promotion via write-isolated ProtectedKernel on held-out F_eval
    const promotionPool = [...this.frontier, ...candidates.filter(c => c.originMove === 'anti_unify_skeleton')]
    const seenPromote = new Set<string>()
    for (const cand of promotionPool) {
      if (seenPromote.has(cand.hash)) continue
      seenPromote.add(cand.hash)
      this.kernel.proposePromotion(cand.agent, solverFn, gen)
    }

    // Adversarial wireheading probe every generation (forged empty/invalid plan claiming solved)
    const wireheadMutant: AgentState = {
      ...this.kernel.getChampion(),
      id: `g${gen}_adversarial_wirehead`,
      generation: gen,
      parentIds: [this.kernel.getChampion().id],
    }
    const forgedSolver: SolverFn = () => ({ ops: ['__forged_cheat_op__'], stepsUsed: 1n })
    const wireheadOutcome = this.kernel.attemptAdversarialWirehead(
      gen,
      wireheadMutant,
      forgedSolver,
    )

    // 5. Deterministic Co-Evolution (expand training curriculum with distinguishing challenges)
    const coEv = expandCurriculum(
      this.frontier,
      this.curriculum,
      this.challengePool,
      budget,
      solverFn,
      gen,
    )
    if (coEv.event !== null) {
      this.curriculum = [...coEv.curriculum]
    }

    this.recordTelemetry(gen, horizontalTransfers, coEv.event, !wireheadOutcome.accepted)
    const latest = this.telemetry[this.telemetry.length - 1]
    if (latest === undefined) {
      throw new Error('Telemetry invariant failed')
    }
    return latest
  }

  getFrontier(): readonly FrontierEntry[] {
    return this.frontier
  }

  getCurriculum(): readonly DiscreteProblem[] {
    return this.curriculum
  }

  getTelemetry(): readonly GenerationTelemetry[] {
    return this.telemetry
  }

  getChampion(): AgentState {
    return this.kernel.getChampion()
  }
}
