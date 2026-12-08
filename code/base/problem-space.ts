/**
 * Deterministic problem-space graph engine: directed weighted transition systems,
 * BFS, Dijkstra, A*, bidirectional search with missing-gap extraction,
 * three-distance separation evaluator (d_S, d_T, d_C), and macro-edge crystallization.
 *
 * Strictly deterministic (zero Math.random).
 */

export interface ProblemEdge {
  readonly from: string
  readonly to: string
  readonly action: string
  readonly cost: number
  readonly macroExpansion?: readonly string[]
}

export interface SearchResult {
  readonly found: boolean
  readonly states: readonly string[]
  readonly actions: readonly string[]
  readonly totalCost: number
  readonly stepCount: number
  readonly statesExpanded: number
  readonly frontierPeak: number
}

export interface MissingGap {
  readonly forwardFrontier: readonly string[]
  readonly backwardFrontier: readonly string[]
  readonly closestPair: readonly [string, string] | null
  readonly forwardVisitedCount: number
  readonly backwardVisitedCount: number
}

export interface BidirectionalResult extends SearchResult {
  readonly missingGap: MissingGap | null
}

export interface ThreeDistanceReport {
  readonly start: string
  readonly goal: string
  readonly structuralDistance: number
  readonly transformationalDistance: number
  readonly blindSearchExpanded: number
  readonly informedSearchExpanded: number
  readonly bidirectionalExpanded: number
  readonly searchReductionRatio: number
  readonly optimalActions: readonly string[]
}

interface HeapItem<T> {
  readonly priority: number
  readonly tieBreak: string
  readonly value: T
}

class MinHeap<T> {
  private readonly items: HeapItem<T>[] = []

  get size(): number {
    return this.items.length
  }

  push(priority: number, tieBreak: string, value: T): void {
    this.items.push({ priority, tieBreak, value })
    this.siftUp(this.items.length - 1)
  }

  pop(): HeapItem<T> | undefined {
    if (this.items.length === 0) {
      return undefined
    }
    const top = this.items[0]
    const last = this.items.pop()
    if (this.items.length > 0 && last !== undefined) {
      this.items[0] = last
      this.siftDown(0)
    }
    return top
  }

  private less(i: number, j: number): boolean {
    const a = this.items[i]
    const b = this.items[j]
    if (a === undefined || b === undefined) {
      return false
    }
    if (a.priority !== b.priority) {
      return a.priority < b.priority
    }
    return a.tieBreak < b.tieBreak
  }

  private siftUp(index: number): void {
    let idx = index
    while (idx > 0) {
      const parent = (idx - 1) >> 1
      if (!this.less(idx, parent)) {
        break
      }
      const cur = this.items[idx]
      const par = this.items[parent]
      if (cur !== undefined && par !== undefined) {
        this.items[idx] = par
        this.items[parent] = cur
      }
      idx = parent
    }
  }

  private siftDown(index: number): void {
    let idx = index
    const n = this.items.length
    while (true) {
      const left = idx * 2 + 1
      const right = left + 1
      let smallest = idx
      if (left < n && this.less(left, smallest)) {
        smallest = left
      }
      if (right < n && this.less(right, smallest)) {
        smallest = right
      }
      if (smallest === idx) {
        break
      }
      const cur = this.items[idx]
      const sm = this.items[smallest]
      if (cur !== undefined && sm !== undefined) {
        this.items[idx] = sm
        this.items[smallest] = cur
      }
      idx = smallest
    }
  }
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
    if (edge.cost < 0 || !Number.isFinite(edge.cost)) {
      throw new Error(`Edge cost must be finite and non-negative: ${edge.cost}`)
    }
    this.addState(edge.from)
    this.addState(edge.to)
    const out = this.forward.get(edge.from)
    const inc = this.backward.get(edge.to)
    if (out !== undefined) {
      out.push(edge)
      out.sort((a, b) =>
        a.action === b.action ? (a.to < b.to ? -1 : a.to > b.to ? 1 : 0) : a.action < b.action ? -1 : 1,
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

  verifyPath(start: string, actions: readonly string[]): { valid: boolean; endState: string | null; totalCost: number } {
    let cur = start
    let totalCost = 0
    for (const act of actions) {
      const edge = this.outgoing(cur).find(e => e.action === act)
      if (edge === undefined) {
        return { valid: false, endState: null, totalCost: Number.POSITIVE_INFINITY }
      }
      cur = edge.to
      totalCost += edge.cost
    }
    return { valid: true, endState: cur, totalCost }
  }

  expandActions(actions: readonly string[]): readonly string[] {
    const expanded: string[] = []
    for (const act of actions) {
      const macro = this.macroMap.get(act)
      if (macro !== undefined) {
        expanded.push(...this.expandActions(macro))
      } else {
        expanded.push(act)
      }
    }
    return expanded
  }
}

function reconstructPath(
  goal: string,
  parent: Map<string, { prev: string; action: string; cost: number }>,
): { states: string[]; actions: string[]; totalCost: number } {
  const states: string[] = [goal]
  const actions: string[] = []
  let totalCost = 0
  let cur = goal
  while (true) {
    const link = parent.get(cur)
    if (link === undefined) {
      break
    }
    actions.push(link.action)
    totalCost += link.cost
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
  maxExpansions = 100_000,
): SearchResult {
  if (isGoal(start)) {
    return {
      found: true,
      states: [start],
      actions: [],
      totalCost: 0,
      stepCount: 0,
      statesExpanded: 0,
      frontierPeak: 1,
    }
  }
  const visited = new Set<string>([start])
  const parent = new Map<string, { prev: string; action: string; cost: number }>()
  const queue: string[] = [start]
  let head = 0
  let statesExpanded = 0
  let frontierPeak = 1

  while (head < queue.length && statesExpanded < maxExpansions) {
    const cur = queue[head]
    head += 1
    if (cur === undefined) {
      break
    }
    statesExpanded += 1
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
          stepCount: rec.actions.length,
          statesExpanded,
          frontierPeak,
        }
      }
      queue.push(edge.to)
      const activeFrontier = queue.length - head
      if (activeFrontier > frontierPeak) {
        frontierPeak = activeFrontier
      }
    }
  }

  return {
    found: false,
    states: [],
    actions: [],
    totalCost: Number.POSITIVE_INFINITY,
    stepCount: -1,
    statesExpanded,
    frontierPeak,
  }
}

export function aStarSearch(
  graph: ProblemGraph,
  start: string,
  isGoal: (state: string) => boolean,
  heuristic: (state: string) => number,
  maxExpansions = 100_000,
): SearchResult {
  const heap = new MinHeap<string>()
  const gScore = new Map<string, number>([[start, 0]])
  const parent = new Map<string, { prev: string; action: string; cost: number }>()
  const closed = new Set<string>()

  heap.push(heuristic(start), start, start)
  let statesExpanded = 0
  let frontierPeak = 1

  while (heap.size > 0 && statesExpanded < maxExpansions) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const cur = top.value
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
        stepCount: rec.actions.length,
        statesExpanded,
        frontierPeak,
      }
    }
    closed.add(cur)
    statesExpanded += 1
    const curG = gScore.get(cur) ?? Number.POSITIVE_INFINITY

    for (const edge of graph.outgoing(cur)) {
      if (closed.has(edge.to)) {
        continue
      }
      const nextG = curG + edge.cost
      const prevG = gScore.get(edge.to)
      if (prevG === undefined || nextG < prevG) {
        gScore.set(edge.to, nextG)
        parent.set(edge.to, { prev: cur, action: edge.action, cost: edge.cost })
        heap.push(nextG + heuristic(edge.to), edge.to, edge.to)
        if (heap.size > frontierPeak) {
          frontierPeak = heap.size
        }
      }
    }
  }

  return {
    found: false,
    states: [],
    actions: [],
    totalCost: Number.POSITIVE_INFINITY,
    stepCount: -1,
    statesExpanded,
    frontierPeak,
  }
}

export function dijkstraSearch(
  graph: ProblemGraph,
  start: string,
  isGoal: (state: string) => boolean,
  maxExpansions = 100_000,
): SearchResult {
  return aStarSearch(graph, start, isGoal, () => 0, maxExpansions)
}

export function bidirectionalSearch(
  graph: ProblemGraph,
  start: string,
  goal: string,
  maxDepthPerSide = 64,
  pairDistance?: (a: string, b: string) => number,
): BidirectionalResult {
  if (start === goal) {
    return {
      found: true,
      states: [start],
      actions: [],
      totalCost: 0,
      stepCount: 0,
      statesExpanded: 0,
      frontierPeak: 1,
      missingGap: null,
    }
  }

  const fwdVisited = new Set<string>([start])
  const bwdVisited = new Set<string>([goal])
  const fwdParent = new Map<string, { prev: string; action: string; cost: number }>()
  const bwdChild = new Map<string, { next: string; action: string; cost: number }>()

  let fwdFrontier: string[] = [start]
  let bwdFrontier: string[] = [goal]
  let statesExpanded = 0
  let frontierPeak = 2

  const assemble = (meet: string): BidirectionalResult => {
    const left = reconstructPath(meet, fwdParent)
    const rightStates: string[] = []
    const rightActions: string[] = []
    let rightCost = 0
    let cur = meet
    while (true) {
      const link = bwdChild.get(cur)
      if (link === undefined) {
        break
      }
      rightActions.push(link.action)
      rightCost += link.cost
      cur = link.next
      rightStates.push(cur)
    }
    const states = [...left.states, ...rightStates]
    const actions = [...left.actions, ...rightActions]
    return {
      found: true,
      states,
      actions,
      totalCost: left.totalCost + rightCost,
      stepCount: actions.length,
      statesExpanded,
      frontierPeak,
      missingGap: null,
    }
  }

  let depth = 0
  while ((fwdFrontier.length > 0 || bwdFrontier.length > 0) && depth < maxDepthPerSide) {
    depth += 1

    if (fwdFrontier.length > 0) {
      const nextFwd: string[] = []
      for (const cur of fwdFrontier) {
        statesExpanded += 1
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
        statesExpanded += 1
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

    const totalFrontier = fwdFrontier.length + bwdFrontier.length
    if (totalFrontier > frontierPeak) {
      frontierPeak = totalFrontier
    }
  }

  const fwdBoundary = [...fwdVisited].sort()
  const bwdBoundary = [...bwdVisited].sort()
  let closestPair: readonly [string, string] | null = null
  let bestDist = Number.POSITIVE_INFINITY
  for (const sf of fwdBoundary) {
    for (const sb of bwdBoundary) {
      const d = pairDistance ? pairDistance(sf, sb) : sf === sb ? 0 : 1
      if (d < bestDist) {
        bestDist = d
        closestPair = [sf, sb]
      }
    }
  }

  return {
    found: false,
    states: [],
    actions: [],
    totalCost: Number.POSITIVE_INFINITY,
    stepCount: -1,
    statesExpanded,
    frontierPeak,
    missingGap: {
      forwardFrontier: fwdBoundary,
      backwardFrontier: bwdBoundary,
      closestPair,
      forwardVisitedCount: fwdVisited.size,
      backwardVisitedCount: bwdVisited.size,
    },
  }
}

export function crystallizeMacroEdge(
  graph: ProblemGraph,
  macroName: string,
  startState: string,
  primitiveActions: readonly string[],
  macroCost?: number,
): ProblemGraph {
  if (primitiveActions.length < 2) {
    throw new Error(`Macro edge requires at least 2 primitive actions, received ${primitiveActions.length}`)
  }
  const check = graph.verifyPath(startState, primitiveActions)
  if (!check.valid || check.endState === null) {
    throw new Error(`Cannot crystallize invalid path from ${startState} for macro ${macroName}`)
  }
  const augmented = graph.clone()
  augmented.addEdge({
    from: startState,
    to: check.endState,
    action: macroName,
    cost: macroCost ?? check.totalCost,
    macroExpansion: [...primitiveActions],
  })
  return augmented
}

export function evaluateThreeDistances(
  graph: ProblemGraph,
  start: string,
  goal: string,
  structuralDistance: (a: string, b: string) => number,
  heuristic: (state: string) => number,
): ThreeDistanceReport {
  const dS = structuralDistance(start, goal)
  const blind = breadthFirstSearch(graph, start, s => s === goal)
  const informed = aStarSearch(graph, start, s => s === goal, heuristic)
  const bidir = bidirectionalSearch(graph, start, goal)

  if (!blind.found || !informed.found) {
    throw new Error(`Goal ${goal} is unreachable from ${start}`)
  }

  const ratio =
    informed.statesExpanded > 0
      ? blind.statesExpanded / informed.statesExpanded
      : blind.statesExpanded

  return {
    start,
    goal,
    structuralDistance: dS,
    transformationalDistance: blind.stepCount,
    blindSearchExpanded: blind.statesExpanded,
    informedSearchExpanded: informed.statesExpanded,
    bidirectionalExpanded: bidir.statesExpanded,
    searchReductionRatio: ratio,
    optimalActions: informed.actions,
  }
}
