/**
 * Deterministic verification suite: Problem Space Ontology, Three Distances (d_S, d_T, d_C),
 * BFS, Dijkstra, A*, and Bidirectional Search, Macro-Edge Crystallization, and Negative-Control Mutants.
 *
 * Strictly deterministic (zero Math.random).
 */

import assert from 'node:assert/strict'
import {
  ProblemGraph,
  aStarSearch,
  bidirectionalSearch,
  breadthFirstSearch,
  crystallizeMacroEdge,
  dijkstraSearch,
  evaluateThreeDistances,
} from '../../code/base/problem-space'

function buildChainWitness(): {
  graph: ProblemGraph
  bits: Map<string, readonly [number, number, number]>
} {
  const graph = new ProblemGraph()
  const bits = new Map<string, readonly [number, number, number]>([
    ['s0', [0, 0, 0]],
    ['s1', [0, 0, 1]],
    ['s2', [0, 1, 1]],
    ['s3', [1, 1, 1]],
    ['s4', [1, 1, 0]],
    ['s5', [1, 0, 0]],
  ])
  for (let i = 0; i < 5; i += 1) {
    graph.addEdge({ from: `s${i}`, to: `s${i + 1}`, action: `step_${i}`, cost: 1 })
  }
  return { graph, bits }
}

function buildGridCorridorGraph(): {
  graph: ProblemGraph
  coords: Map<string, readonly [number, number]>
} {
  // 8x6 grid with a long U-turn barrier separating (1, 1) and (3, 1) (d_S = 2)
  // while forcing a detour around x=2, y=0..4 (d_T >> d_S).
  const width = 8
  const height = 6
  const walls = new Set<string>(['2,0', '2,1', '2,2', '2,3', '2,4'])
  const graph = new ProblemGraph()
  const coords = new Map<string, readonly [number, number]>()

  for (let y = 0; y < height; y += 1) {
    for (let x = 0; x < width; x += 1) {
      const k = `${x},${y}`
      if (walls.has(k)) {
        continue
      }
      coords.set(k, [x, y])
      graph.addState(k)
    }
  }

  const dirs: readonly (readonly [number, number, string])[] = [
    [0, -1, 'up'],
    [0, 1, 'down'],
    [-1, 0, 'left'],
    [1, 0, 'right'],
  ]

  for (const [k, [x, y]] of coords.entries()) {
    for (const [dx, dy, name] of dirs) {
      const nk = `${x + dx},${y + dy}`
      if (coords.has(nk)) {
        graph.addEdge({ from: k, to: nk, action: name, cost: 1 })
      }
    }
  }

  return { graph, coords }
}

function main(): void {
  const t0 = performance.now()

  // 1. Exact 6-state chain witness matching Lean theorem Link.three_distance_strict_separation
  const { graph: chain, bits } = buildChainWitness()
  const hamming = (a: string, b: string): number => {
    const ba = bits.get(a)
    const bb = bits.get(b)
    if (ba === undefined || bb === undefined) {
      return 99
    }
    return (ba[0] !== bb[0] ? 1 : 0) + (ba[1] !== bb[1] ? 1 : 0) + (ba[2] !== bb[2] ? 1 : 0)
  }
  const chainReport = evaluateThreeDistances(chain, 's0', 's5', hamming, s => 5 - Number(s.slice(1)))
  assert.equal(chainReport.structuralDistance, 1, 'Chain structural Hamming distance d_S must be 1')
  assert.equal(chainReport.transformationalDistance, 5, 'Chain transformational distance d_T must be 5')
  assert.ok(chainReport.structuralDistance < chainReport.transformationalDistance, 'Strict d_S < d_T must hold')

  // 2. Weighted Dijkstra optimality & A* search reduction on barrier grid
  const { graph: maze, coords } = buildGridCorridorGraph()
  const manhattan = (a: string, b: string): number => {
    const ca = coords.get(a)
    const cb = coords.get(b)
    if (ca === undefined || cb === undefined) {
      return 0
    }
    return Math.abs(ca[0] - cb[0]) + Math.abs(ca[1] - cb[1])
  }

  // Exact admissible barrier-aware heuristic (lower bound on detour distance)
  const admissibleDetourH = (s: string): number => {
    const c = coords.get(s)
    if (c === undefined) {
      return 0
    }
    const [x, y] = c
    if (x < 2) {
      // Must pass through (2, 5) to reach (3, 1)
      return Math.abs(x - 2) + Math.abs(y - 5) + Math.abs(2 - 3) + Math.abs(5 - 1)
    }
    return Math.abs(x - 3) + Math.abs(y - 1)
  }

  const mazeReport = evaluateThreeDistances(maze, '1,1', '3,1', manhattan, admissibleDetourH)
  assert.equal(mazeReport.structuralDistance, 2, 'Grid structural Manhattan distance d_S must be 2')
  assert.equal(mazeReport.transformationalDistance, 10, 'Grid barrier transformational distance d_T must be 10')
  assert.ok(
    mazeReport.informedSearchExpanded < mazeReport.blindSearchExpanded,
    `Informed A* (${mazeReport.informedSearchExpanded}) must expand strictly fewer states than blind BFS (${mazeReport.blindSearchExpanded})`,
  )

  // Symmetric 12x12 open lattice: bidirectional search expands O(b^{d/2}) vs blind BFS O(b^d)
  const openGrid = new ProblemGraph()
  const openDirs: readonly (readonly [number, number, string])[] = [
    [0, -1, 'u'],
    [0, 1, 'd'],
    [-1, 0, 'l'],
    [1, 0, 'r'],
  ]
  for (let y = 0; y < 12; y += 1) {
    for (let x = 0; x < 12; x += 1) {
      for (const [dx, dy, name] of openDirs) {
        const nx = x + dx
        const ny = y + dy
        if (nx >= 0 && nx < 12 && ny >= 0 && ny < 12) {
          openGrid.addEdge({ from: `${x},${y}`, to: `${nx},${ny}`, action: name, cost: 1 })
        }
      }
    }
  }
  const openBfs = breadthFirstSearch(openGrid, '1,1', s => s === '10,10')
  const openBidir = bidirectionalSearch(openGrid, '1,1', '10,10')
  assert.equal(openBfs.found, true)
  assert.equal(openBidir.found, true)
  assert.equal(openBfs.stepCount, 18)
  assert.equal(openBidir.stepCount, 18)
  assert.ok(
    openBidir.statesExpanded < openBfs.statesExpanded,
    `Bidirectional search (${openBidir.statesExpanded}) must expand strictly fewer states than blind BFS (${openBfs.statesExpanded}) on 12x12 open grid`,
  )

  // Weighted graph check: Dijkstra finds lower-cost 3-hop path over higher-cost 1-hop edge
  const weighted = new ProblemGraph()
  weighted.addEdge({ from: 'A', to: 'D', action: 'expensive_jump', cost: 10 })
  weighted.addEdge({ from: 'A', to: 'B', action: 'e1', cost: 2 })
  weighted.addEdge({ from: 'B', to: 'C', action: 'e2', cost: 2 })
  weighted.addEdge({ from: 'C', to: 'D', action: 'e3', cost: 2 })
  const bfsW = breadthFirstSearch(weighted, 'A', s => s === 'D')
  const dijW = dijkstraSearch(weighted, 'A', s => s === 'D')
  assert.equal(bfsW.stepCount, 1)
  assert.equal(dijW.totalCost, 6)
  assert.equal(dijW.stepCount, 3)

  // 3. Macro-edge crystallization: k -> 1 depth compression + exact reachability & expansion
  const augmented = crystallizeMacroEdge(maze, 'macro_around_wall', '1,1', mazeReport.optimalActions, 1)
  const macroPlan = aStarSearch(
    augmented,
    '1,1',
    s => s === '3,1',
    s => (s === '3,1' ? 0 : 1),
  )
  assert.equal(macroPlan.found, true)
  assert.equal(macroPlan.stepCount, 1, 'Macro edge must compress 10-step solution to depth 1')
  const expanded = augmented.expandActions(macroPlan.actions)
  assert.equal(expanded.length, mazeReport.transformationalDistance)
  const verifiedBase = maze.verifyPath('1,1', expanded)
  assert.equal(verifiedBase.valid, true)
  assert.equal(verifiedBase.endState, '3,1')

  // 4. Negative-control mutants (fail-closed)
  let invalidMacroRejected = false
  try {
    crystallizeMacroEdge(maze, 'bogus_macro', '1,1', ['right', 'right'], 1)
  } catch {
    invalidMacroRejected = true
  }
  assert.equal(invalidMacroRejected, true, 'Mutant 1: invalid macro path through wall must be rejected')

  // Mutant 2: cut bottleneck (2,5) and confirm bidirectional search exposes missingGap P_missing = (s_f, s_b)
  const cutGraph = new ProblemGraph()
  for (const s of maze.states()) {
    if (s === '2,5') {
      continue
    }
    for (const e of maze.outgoing(s)) {
      if (e.to !== '2,5') {
        cutGraph.addEdge(e)
      }
    }
  }
  const gapRes = bidirectionalSearch(cutGraph, '1,1', '3,1', 20, manhattan)
  assert.equal(gapRes.found, false, 'Mutant 2: severed bottleneck must be unreachable')
  assert.ok(gapRes.missingGap !== null, 'Mutant 2: bidirectional failure must return non-null missingGap')
  assert.ok(gapRes.missingGap.closestPair !== null, 'Mutant 2: closest unbridged gap pair must be identified')
  const [sf, sb] = gapRes.missingGap.closestPair
  assert.equal(manhattan(sf, sb), 2, 'Closest unbridged gap across the wall must have Manhattan distance 2')

  // Mutant 3: grossly inadmissible heuristic produces strictly suboptimal solution on weighted graph
  const badWeighted = new ProblemGraph()
  badWeighted.addEdge({ from: 'S', to: 'M', action: 'cheap_1', cost: 1 })
  badWeighted.addEdge({ from: 'M', to: 'G', action: 'cheap_2', cost: 1 })
  badWeighted.addEdge({ from: 'S', to: 'G', action: 'direct_expensive', cost: 5 })
  const optRes = dijkstraSearch(badWeighted, 'S', s => s === 'G')
  const badHRes = aStarSearch(badWeighted, 'S', s => s === 'G', s => (s === 'M' ? 100 : 0))
  assert.equal(optRes.totalCost, 2)
  assert.ok(badHRes.totalCost > optRes.totalCost, 'Mutant 3: inadmissible heuristic must break optimality')

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS problem-space-three-distances | chain d_S=${chainReport.structuralDistance}<d_T=${chainReport.transformationalDistance}` +
      ` | maze d_S=${mazeReport.structuralDistance}<d_T=${mazeReport.transformationalDistance}` +
      ` | blind=${mazeReport.blindSearchExpanded} vs A*=${mazeReport.informedSearchExpanded}` +
      ` | macro 10->1 | mutants=3/3 killed | ${elapsedMs}ms`,
  )
}

main()
