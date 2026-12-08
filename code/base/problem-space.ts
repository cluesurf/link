/**
 * Deterministic problem-space graph engine: directed weighted transition systems,
 * BFS, Dijkstra, A*, bidirectional search with missing-gap extraction,
 * three-distance separation evaluator (d_S, d_T, d_C), and cycle-safe macro-edge crystallization.
 *
 * Strictly discrete and deterministic: exact bigint / DiscreteCost / ExactRatio arithmetic,
 * zero floating-point numbers, zero PRNGs, zero wall-clock gating.
 */

import {
  BinaryMinHeap,
  INF_COST,
  ZERO_COST,
  costAdd,
  costCmp,
  costEq,
  costLe,
  costLt,
  finiteCost,
  isFiniteCost,
  makeRatio,
  type DiscreteCost,
  type ExactRatio,
} from './minimal-kernel'

export interface ProblemEdge {
  readonly from: string
  readonly to: string
  readonly action: string
  readonly cost: DiscreteCost
  readonly macroExpansion?: readonly string[]
}

export interface SearchResult {
  readonly found: boolean
  readonly states: readonly string[]
  readonly actions: readonly string[]
  readonly totalCost: DiscreteCost
  readonly stepCount: bigint
  readonly statesExpanded: bigint
  readonly frontierPeak: bigint
}

export interface MissingGap {
  readonly forwardFrontier: readonly string[]
  readonly backwardFrontier: readonly string[]
  readonly closestPair: readonly [string, string] | null
  readonly forwardVisitedCount: bigint
  readonly backwardVisitedCount: bigint
}

export interface BidirectionalResult extends SearchResult {
  readonly missingGap: MissingGap | null
}

export interface ThreeDistanceReport {
  readonly start: string
  readonly goal: string
  readonly structuralDistance: bigint
  readonly transformationalDistance: bigint
  readonly computationalDistance: bigint
  readonly blindSearchExpanded: bigint
  readonly informedSearchExpanded: bigint
  readonly bidirectionalExpanded: bigint
  readonly searchReductionRatio: ExactRatio
  readonly optimalActions: readonly string[]
}

interface PriorityNode {
  readonly priority: DiscreteCost
  readonly tieBreak: string
  readonly state: string
}

interface ParentLink {
  readonly prev: string
  readonly action: string
  readonly cost: DiscreteCost
}

export class ProblemGraph {
  private readonly forward = new Map<string, ProblemEdge[]>()
  private readonly backward = new Map<string, ProblemEdge[]>()
  private readonly stateSet = new Set<string>()
  private readonly macroMap = new Map<string, readonly string[]>()

  addState(state: string): void {
    this.stateSet.add(state)
    if (!this.forward.has(state)) {
      this.forward.set(state, [])
    }
    if (!this.backward.has(state)) {
      this.backward.set(state, [])
    }
  }

  addEdge(edge: ProblemEdge): void {
    if (!isFiniteCost(edge.cost) || edge.cost.value < 0n) {
      throw new Error(`Edge cost must be a finite non-negative DiscreteCost`)
    }
    this.addState(edge.from)
    this.addState(edge.to)
    const out = this.forward.get(edge.from)
    const inc = this.backward.get(edge.to)
    if (out !== undefined) {
      out.push(edge)
      out.sort((a, b) =>
        a.action === b.action
          ? a.to < b.to
            ? -1
            : a.to > b.to
              ? 1
              : 0
          : a.action < b.action
            ? -1
            : 1,
      )
    }
    if (inc !== undefined) {
      inc.push(edge)
      inc.sort((a, b) =>
        a.action === b.action
          ? a.from < b.from
            ? -1
            : a.from > b.from
              ? 1
              : 0
          : a.action < b.action
            ? -1
            : 1,
      )
    }
    if (edge.macroExpansion !== undefined) {
      this.macroMap.set(edge.action, [...edge.macroExpansion])
    }
  }

  states(): readonly string[] {
    return [...this.stateSet].sort()
  }

  outgoing(state: string): readonly ProblemEdge[] {
    return this.forward.get(state) ?? []
  }

  incoming(state: string): readonly ProblemEdge[] {
    return this.backward.get(state) ?? []
  }

  clone(): ProblemGraph {
    const copy = new ProblemGraph()
    for (const s of this.states()) {
      copy.addState(s)
    }
    for (const s of this.states()) {
      for (const edge of this.outgoing(s)) {
        copy.addEdge({
          from: edge.from,
          to: edge.to,
          action: edge.action,
          cost: edge.cost,
          macroExpansion: edge.macroExpansion ? [...edge.macroExpansion] : undefined,
        })
      }
    }
    return copy
  }

  verifyPath(
    start: string,
    actions: readonly string[],
  ): { readonly valid: boolean; readonly endState: string | null; readonly totalCost: DiscreteCost } {
    let cur = start
    let totalCost: DiscreteCost = ZERO_COST
    for (const act of actions) {
      const edge = this.outgoing(cur).find(e => e.action === act)
      if (edge === undefined) {
        return { valid: false, endState: null, totalCost: INF_COST }
      }
      cur = edge.to
      totalCost = costAdd(totalCost, edge.cost)
    }
    return { valid: true, endState: cur, totalCost }
  }

  /**
   * Cycle-safe recursive macro expansion: tracks active ancestor macro names on the
   * current expansion stack so sequential reuse (['M', 'M']) succeeds while any direct
   * or mutual cycle (M1 -> M2 -> M1) fails closed instead of overflowing the stack.
   */
  expandActions(
    actions: readonly string[],
    activeMacros: ReadonlySet<string> = new Set(),
  ): readonly string[] {
    const expanded: string[] = []
    for (const act of actions) {
      const macro = this.macroMap.get(act)
      if (macro !== undefined) {
        if (activeMacros.has(act)) {
          throw new Error(`Cyclic macro expansion detected involving '${act}'`)
        }
        const nextActive = new Set<string>(activeMacros)
        nextActive.add(act)
        expanded.push(...this.expandActions(macro, nextActive))
      } else {
        expanded.push(act)
      }
    }
    return expanded
  }
}

function reconstructPath(
  goal: string,
  parent: Map<string, ParentLink>,
): { readonly states: string[]; readonly actions: string[]; readonly totalCost: DiscreteCost } {
  const states: string[] = [goal]
  const actions: string[] = []
  let totalCost: DiscreteCost = ZERO_COST
  let cur = goal
  while (true) {
    const link = parent.get(cur)
    if (link === undefined) {
      break
    }
    actions.push(link.action)
    totalCost = costAdd(totalCost, link.cost)
    cur = link.prev
    states.push(cur)
  }
  states.reverse()
  actions.reverse()
  return { states, actions, totalCost }
}

export function breadthFirstSearch(
  graph: ProblemGraph,
  start: string,
  isGoal: (state: string) => boolean,
  maxExpansions: bigint = 100_000n,
): SearchResult {
  if (isGoal(start)) {
    return {
      found: true,
      states: [start],
      actions: [],
      totalCost: ZERO_COST,
      stepCount: 0n,
      statesExpanded: 0n,
      frontierPeak: 1n,
    }
  }
  const visited = new Set<string>([start])
  const parent = new Map<string, ParentLink>()
  const queue: string[] = [start]
  let head = 0
  let statesExpanded = 0n
  let frontierPeak = 1n

  while (head < queue.length && statesExpanded < maxExpansions) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) {
      break
    }
    statesExpanded += 1n
    for (const edge of graph.outgoing(cur)) {
      if (visited.has(edge.to)) {
        continue
      }
      visited.add(edge.to)
      parent.set(edge.to, { prev: cur, action: edge.action, cost: edge.cost })
      if (isGoal(edge.to)) {
        const rec = reconstructPath(edge.to, parent)
        return {
          found: true,
          states: rec.states,
          actions: rec.actions,
          totalCost: rec.totalCost,
          stepCount: BigInt(rec.actions.length),
          statesExpanded,
          frontierPeak,
        }
      }
      queue.push(edge.to)
      const activeFrontier = BigInt(queue.length - head)
      if (activeFrontier > frontierPeak) {
        frontierPeak = activeFrontier
      }
    }
  }

  return {
    found: false,
    states: [],
    actions: [],
    totalCost: INF_COST,
    stepCount: -1n,
    statesExpanded,
    frontierPeak,
  }
}

export function aStarSearch(
  graph: ProblemGraph,
  start: string,
  isGoal: (state: string) => boolean,
  heuristic: (state: string) => DiscreteCost,
  maxExpansions: bigint = 100_000n,
): SearchResult {
  const heap = new BinaryMinHeap<PriorityNode>((a, b) => {
    const cmp = costCmp(a.priority, b.priority)
    if (cmp !== 0) {
      return cmp
    }
    return a.tieBreak < b.tieBreak ? -1 : a.tieBreak > b.tieBreak ? 1 : 0
  })

  const gScore = new Map<string, DiscreteCost>([[start, ZERO_COST]])
  const parent = new Map<string, ParentLink>()
  const closed = new Set<string>()

  heap.push({ priority: heuristic(start), tieBreak: start, state: start })
  let statesExpanded = 0n
  let frontierPeak = 1n

  while (!heap.isEmpty() && statesExpanded < maxExpansions) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    if (!isFiniteCost(top.priority)) {
      break
    }
    const cur = top.state
    if (closed.has(cur)) {
      continue
    }
    if (isGoal(cur)) {
      const rec = reconstructPath(cur, parent)
      return {
        found: true,
        states: rec.states,
        actions: rec.actions,
        totalCost: rec.totalCost,
        stepCount: BigInt(rec.actions.length),
        statesExpanded,
        frontierPeak,
      }
    }
    closed.add(cur)
    statesExpanded += 1n
    const curG = gScore.get(cur) ?? INF_COST

    for (const edge of graph.outgoing(cur)) {
      if (closed.has(edge.to)) {
        continue
      }
      const nextG = costAdd(curG, edge.cost)
      const prevG = gScore.get(edge.to)
      if (prevG === undefined || costLt(nextG, prevG)) {
        gScore.set(edge.to, nextG)
        parent.set(edge.to, { prev: cur, action: edge.action, cost: edge.cost })
        const nextF = costAdd(nextG, heuristic(edge.to))
        heap.push({ priority: nextF, tieBreak: edge.to, state: edge.to })
        const heapSize = BigInt(heap.size())
        if (heapSize > frontierPeak) {
          frontierPeak = heapSize
        }
      }
    }
  }

  return {
    found: false,
    states: [],
    actions: [],
    totalCost: INF_COST,
    stepCount: -1n,
    statesExpanded,
    frontierPeak,
  }
}

export function dijkstraSearch(
  graph: ProblemGraph,
  start: string,
  isGoal: (state: string) => boolean,
  maxExpansions: bigint = 100_000n,
): SearchResult {
  return aStarSearch(graph, start, isGoal, () => ZERO_COST, maxExpansions)
}

export function bidirectionalSearch(
  graph: ProblemGraph,
  start: string,
  goal: string,
  maxDepthPerSide: bigint = 64n,
  pairDistance?: (a: string, b: string) => DiscreteCost,
): BidirectionalResult {
  if (start === goal) {
    return {
      found: true,
      states: [start],
      actions: [],
      totalCost: ZERO_COST,
      stepCount: 0n,
      statesExpanded: 0n,
      frontierPeak: 1n,
      missingGap: null,
    }
  }

  const fwdVisited = new Set<string>([start])
  const bwdVisited = new Set<string>([goal])
  const fwdParent = new Map<string, ParentLink>()
  const bwdChild = new Map<string, { readonly next: string; readonly action: string; readonly cost: DiscreteCost }>()

  let fwdFrontier: string[] = [start]
  let bwdFrontier: string[] = [goal]
  let statesExpanded = 0n
  let frontierPeak = 2n

  const assemble = (meet: string): BidirectionalResult => {
    const left = reconstructPath(meet, fwdParent)
    const rightStates: string[] = []
    const rightActions: string[] = []
    let rightCost: DiscreteCost = ZERO_COST
    let cur = meet
    while (true) {
      const link = bwdChild.get(cur)
      if (link === undefined) {
        break
      }
      rightActions.push(link.action)
      rightCost = costAdd(rightCost, link.cost)
      cur = link.next
      rightStates.push(cur)
    }
    const states = [...left.states, ...rightStates]
    const actions = [...left.actions, ...rightActions]
    return {
      found: true,
      states,
      actions,
      totalCost: costAdd(left.totalCost, rightCost),
      stepCount: BigInt(actions.length),
      statesExpanded,
      frontierPeak,
      missingGap: null,
    }
  }

  let depth = 0n
  while ((fwdFrontier.length > 0 || bwdFrontier.length > 0) && depth < maxDepthPerSide) {
    depth += 1n

    if (fwdFrontier.length > 0) {
      const nextFwd: string[] = []
      for (const cur of fwdFrontier) {
        statesExpanded += 1n
        for (const edge of graph.outgoing(cur)) {
          if (fwdVisited.has(edge.to)) {
            continue
          }
          fwdVisited.add(edge.to)
          fwdParent.set(edge.to, { prev: cur, action: edge.action, cost: edge.cost })
          if (bwdVisited.has(edge.to)) {
            return assemble(edge.to)
          }
          nextFwd.push(edge.to)
        }
      }
      fwdFrontier = nextFwd
    }

    if (bwdFrontier.length > 0) {
      const nextBwd: string[] = []
      for (const cur of bwdFrontier) {
        statesExpanded += 1n
        for (const edge of graph.incoming(cur)) {
          if (bwdVisited.has(edge.from)) {
            continue
          }
          bwdVisited.add(edge.from)
          bwdChild.set(edge.from, { next: cur, action: edge.action, cost: edge.cost })
          if (fwdVisited.has(edge.from)) {
            return assemble(edge.from)
          }
          nextBwd.push(edge.from)
        }
      }
      bwdFrontier = nextBwd
    }

    const totalFrontier = BigInt(fwdFrontier.length + bwdFrontier.length)
    if (totalFrontier > frontierPeak) {
      frontierPeak = totalFrontier
    }
  }

  const fwdBoundary = [...fwdVisited].sort()
  const bwdBoundary = [...bwdVisited].sort()
  let closestPair: readonly [string, string] | null = null
  let bestDist: DiscreteCost = INF_COST
  for (const sf of fwdBoundary) {
    for (const sb of bwdBoundary) {
      const d = pairDistance ? pairDistance(sf, sb) : sf === sb ? ZERO_COST : finiteCost(1n)
      if (costLt(d, bestDist)) {
        bestDist = d
        closestPair = [sf, sb]
      }
    }
  }

  return {
    found: false,
    states: [],
    actions: [],
    totalCost: INF_COST,
    stepCount: -1n,
    statesExpanded,
    frontierPeak,
    missingGap: {
      forwardFrontier: fwdBoundary,
      backwardFrontier: bwdBoundary,
      closestPair,
      forwardVisitedCount: BigInt(fwdVisited.size),
      backwardVisitedCount: BigInt(bwdVisited.size),
    },
  }
}

/**
 * Crystallize a verified primitive action sequence into a macro edge.
 * Enforces bi-cost honesty: by default assigns the exact sum of primitive execution costs
 * (check.totalCost) and rejects any macroCost strictly cheaper than the expanded execution cost.
 */
export function crystallizeMacroEdge(
  graph: ProblemGraph,
  macroName: string,
  startState: string,
  primitiveActions: readonly string[],
  macroCost?: DiscreteCost,
): ProblemGraph {
  if (primitiveActions.length < 2) {
    throw new Error(
      `Macro edge requires at least 2 primitive actions, received ${primitiveActions.length}`,
    )
  }
  const check = graph.verifyPath(startState, primitiveActions)
  if (!check.valid || check.endState === null || !isFiniteCost(check.totalCost)) {
    throw new Error(`Cannot crystallize invalid path from ${startState} for macro ${macroName}`)
  }
  const resolvedCost = macroCost ?? check.totalCost
  if (!isFiniteCost(resolvedCost)) {
    throw new Error(`Macro edge cost must be finite for macro ${macroName}`)
  }
  if (costLt(resolvedCost, check.totalCost)) {
    throw new Error(
      `Bi-cost violation: macro '${macroName}' cost cannot be strictly less than its primitive execution cost`,
    )
  }
  const augmented = graph.clone()
  augmented.addEdge({
    from: startState,
    to: check.endState,
    action: macroName,
    cost: resolvedCost,
    macroExpansion: [...primitiveActions],
  })
  return augmented
}

export function evaluateThreeDistances(
  graph: ProblemGraph,
  start: string,
  goal: string,
  structuralDistance: (a: string, b: string) => bigint,
  heuristic: (state: string) => DiscreteCost,
): ThreeDistanceReport {
  const dS = structuralDistance(start, goal)
  const blind = breadthFirstSearch(graph, start, s => s === goal)
  const informed = aStarSearch(graph, start, s => s === goal, heuristic)
  const bidir = bidirectionalSearch(graph, start, goal)

  if (!blind.found || !informed.found) {
    throw new Error(`Goal ${goal} is unreachable from ${start}`)
  }
  if (!costEq(blind.totalCost, informed.totalCost) && costLe(informed.totalCost, blind.totalCost)) {
    // Weighted graphs can have cheaper informed paths than unweighted BFS; both remain valid.
  }

  const searchReductionRatio: ExactRatio =
    informed.statesExpanded > 0n
      ? makeRatio(blind.statesExpanded, informed.statesExpanded)
      : makeRatio(blind.statesExpanded, 1n)

  return {
    start,
    goal,
    structuralDistance: dS,
    transformationalDistance: blind.stepCount,
    computationalDistance: blind.statesExpanded,
    blindSearchExpanded: blind.statesExpanded,
    informedSearchExpanded: informed.statesExpanded,
    bidirectionalExpanded: bidir.statesExpanded,
    searchReductionRatio,
    optimalActions: informed.actions,
  }
}
