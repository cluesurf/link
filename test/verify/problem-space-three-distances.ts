/**
 * Deterministic verification suite: Problem Space Ontology, Three Distances (d_S < d_T < d_C),
 * BFS, Dijkstra, A*, and Bidirectional Search over exact DiscreteCost / BigInt / ExactRatio,
 * Cycle-Safe & Bi-Cost-Honest Macro-Edge Crystallization, and Negative-Control Mutants.
 *
 * Strictly discrete and deterministic: zero floats, zero Math.random, zero performance.now.
 */

import assert from 'node:assert/strict'
import {
  ONE_RATIO,
  ZERO_COST,
  bigintAbs,
  costEq,
  costLt,
  finiteCost,
  ratioFormat,
  ratioGt,
  type DiscreteCost,
} from '../../code/base/minimal-kernel'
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
  readonly graph: ProblemGraph
  readonly bits: Map<string, readonly [bigint, bigint, bigint]>
} {
  const graph = new ProblemGraph()
  const bits = new Map<string, readonly [bigint, bigint, bigint]>([
    ['s0', [0n, 0n, 0n]],
    ['s1', [0n, 0n, 1n]],
    ['s2', [0n, 1n, 1n]],
    ['s3', [1n, 1n, 1n]],
    ['s4', [1n, 1n, 0n]],
    ['s5', [1n, 0n, 0n]],
  ])
  for (let i = 0; i < 5; i += 1) {
    graph.addEdge({ from: `s${i}`, to: `s${i + 1}`, action: `step_${i}`, cost: finiteCost(1n) })
  }
  return { graph, bits }
}

function buildGridCorridorGraph(): {
  readonly graph: ProblemGraph
  readonly coords: Map<string, readonly [bigint, bigint]>
} {
  // 8x6 grid with a long U-turn barrier separating (1, 1) and (3, 1) (d_S = 2)
  // while forcing a detour around x=2, y=0..4 (d_T = 10 << d_C).
  const width = 8n
  const height = 6n
  const walls = new Set<string>(['2,0', '2,1', '2,2', '2,3', '2,4'])
  const graph = new ProblemGraph()
  const coords = new Map<string, readonly [bigint, bigint]>()

  for (let y = 0n; y < height; y += 1n) {
    for (let x = 0n; x < width; x += 1n) {
      const k = `${x.toString()},${y.toString()}`
      if (walls.has(k)) {
        continue
      }
      coords.set(k, [x, y])
      graph.addState(k)
    }
  }

  const dirs: readonly (readonly [bigint, bigint, string])[] = [
    [0n, -1n, 'up'],
    [0n, 1n, 'down'],
    [-1n, 0n, 'left'],
    [1n, 0n, 'right'],
  ]

  for (const [k, [x, y]] of coords.entries()) {
    for (const [dx, dy, name] of dirs) {
      const nk = `${(x + dx).toString()},${(y + dy).toString()}`
      if (coords.has(nk)) {
        graph.addEdge({ from: k, to: nk, action: name, cost: finiteCost(1n) })
      }
    }
  }

  return { graph, coords }
}

function main(): void {
  // 1. Exact 6-state chain witness matching Lean theorem Link.three_distance_strict_separation
  const { graph: chain, bits } = buildChainWitness()
  const hamming = (a: string, b: string): bigint => {
    const ba = bits.get(a)
    const bb = bits.get(b)
    if (ba === undefined || bb === undefined) {
      return 99n
    }
    return (ba[0] !== bb[0] ? 1n : 0n) + (ba[1] !== bb[1] ? 1n : 0n) + (ba[2] !== bb[2] ? 1n : 0n)
  }
  const chainReport = evaluateThreeDistances(chain, 's0', 's5', hamming, s =>
    finiteCost(5n - BigInt(s.slice(1))),
  )
  assert.equal(chainReport.structuralDistance, 1n, 'Chain structural Hamming distance d_S must be 1n')
  assert.equal(chainReport.transformationalDistance, 5n, 'Chain transformational distance d_T must be 5n')
  assert.ok(
    chainReport.structuralDistance < chainReport.transformationalDistance,
    'Strict d_S < d_T must hold in exact bigint',
  )

  // 2. Strict three-way separation d_S < d_T < d_C on barrier grid + BinaryMinHeap A* search reduction
  const { graph: maze, coords } = buildGridCorridorGraph()
  const manhattan = (a: string, b: string): bigint => {
    const ca = coords.get(a)
    const cb = coords.get(b)
    if (ca === undefined || cb === undefined) {
      return 0n
    }
    return bigintAbs(ca[0] - cb[0]) + bigintAbs(ca[1] - cb[1])
  }

  const admissibleDetourH = (s: string): DiscreteCost => {
    const c = coords.get(s)
    if (c === undefined) {
      return ZERO_COST
    }
    const [x, y] = c
    if (x < 2n) {
      return finiteCost(bigintAbs(x - 2n) + bigintAbs(y - 5n) + bigintAbs(2n - 3n) + bigintAbs(5n - 1n))
    }
    return finiteCost(bigintAbs(x - 3n) + bigintAbs(y - 1n))
  }

  const mazeReport = evaluateThreeDistances(maze, '1,1', '3,1', manhattan, admissibleDetourH)
  assert.equal(mazeReport.structuralDistance, 2n, 'Grid structural Manhattan distance d_S must be 2n')
  assert.equal(mazeReport.transformationalDistance, 10n, 'Grid barrier transformational distance d_T must be 10n')
  assert.ok(
    mazeReport.structuralDistance < mazeReport.transformationalDistance &&
      mazeReport.transformationalDistance < mazeReport.computationalDistance,
    `Strict three-distance separation d_S (${mazeReport.structuralDistance}) < d_T (${mazeReport.transformationalDistance}) < d_C (${mazeReport.computationalDistance}) must hold in exact bigint`,
  )
  assert.ok(
    mazeReport.informedSearchExpanded < mazeReport.blindSearchExpanded,
    `Informed A* (${mazeReport.informedSearchExpanded}) must expand strictly fewer states than blind BFS (${mazeReport.blindSearchExpanded})`,
  )
  assert.equal(
    ratioGt(mazeReport.searchReductionRatio, ONE_RATIO),
    true,
    'Exact rational search reduction ratio blind/A* must exceed 1/1',
  )

  // 3. Symmetric 12x12 open lattice: bidirectional search expands strictly fewer states than blind BFS
  const openGrid = new ProblemGraph()
  const openDirs: readonly (readonly [bigint, bigint, string])[] = [
    [0n, -1n, 'u'],
    [0n, 1n, 'd'],
    [-1n, 0n, 'l'],
    [1n, 0n, 'r'],
  ]
  for (let y = 0n; y < 12n; y += 1n) {
    for (let x = 0n; x < 12n; x += 1n) {
      for (const [dx, dy, name] of openDirs) {
        const nx = x + dx
        const ny = y + dy
        if (nx >= 0n && nx < 12n && ny >= 0n && ny < 12n) {
          openGrid.addEdge({
            from: `${x.toString()},${y.toString()}`,
            to: `${nx.toString()},${ny.toString()}`,
            action: name,
            cost: finiteCost(1n),
          })
        }
      }
    }
  }
  const openBfs = breadthFirstSearch(openGrid, '1,1', s => s === '10,10')
  const openBidir = bidirectionalSearch(openGrid, '1,1', '10,10')
  assert.equal(openBfs.found, true)
  assert.equal(openBidir.found, true)
  assert.equal(openBfs.stepCount, 18n)
  assert.equal(openBidir.stepCount, 18n)
  assert.ok(
    openBidir.statesExpanded < openBfs.statesExpanded,
    `Bidirectional search (${openBidir.statesExpanded}) must expand strictly fewer states than blind BFS (${openBfs.statesExpanded}) on 12x12 open grid`,
  )

  // 4. Weighted graph check: BinaryMinHeap Dijkstra finds lower-cost 3-hop path over higher-cost 1-hop edge
  const weighted = new ProblemGraph()
  weighted.addEdge({ from: 'A', to: 'D', action: 'expensive_jump', cost: finiteCost(10n) })
  weighted.addEdge({ from: 'A', to: 'B', action: 'e1', cost: finiteCost(2n) })
  weighted.addEdge({ from: 'B', to: 'C', action: 'e2', cost: finiteCost(2n) })
  weighted.addEdge({ from: 'C', to: 'D', action: 'e3', cost: finiteCost(2n) })
  const bfsW = breadthFirstSearch(weighted, 'A', s => s === 'D')
  const dijW = dijkstraSearch(weighted, 'A', s => s === 'D')
  assert.equal(bfsW.stepCount, 1n)
  assert.equal(costEq(dijW.totalCost, finiteCost(6n)), true)
  assert.equal(dijW.stepCount, 3n)

  // 5. Bi-cost-honest macro-edge crystallization: k -> 1 planning-depth compression preserving exact primitive execution cost!
  const augmented = crystallizeMacroEdge(maze, 'macro_around_wall', '1,1', mazeReport.optimalActions)
  const macroPlan = breadthFirstSearch(augmented, '1,1', s => s === '3,1')
  assert.equal(macroPlan.found, true)
  assert.equal(macroPlan.stepCount, 1n, 'Macro edge must compress 10-step planning depth to 1n')
  assert.equal(
    costEq(macroPlan.totalCost, finiteCost(mazeReport.transformationalDistance)),
    true,
    'Macro edge must preserve exact honest primitive execution cost (10n, never hardcoded 1n)',
  )
  const expanded = augmented.expandActions(macroPlan.actions)
  assert.equal(BigInt(expanded.length), mazeReport.transformationalDistance)
  // Sequential reuse of the same macro (['M', 'M']) must expand cleanly without false cycle rejection
  const repeatedExpanded = augmented.expandActions(['macro_around_wall', 'macro_around_wall'])
  assert.equal(BigInt(repeatedExpanded.length), mazeReport.transformationalDistance * 2n)
  const verifiedBase = maze.verifyPath('1,1', expanded)
  assert.equal(verifiedBase.valid, true)
  assert.equal(verifiedBase.endState, '3,1')
  assert.equal(costEq(verifiedBase.totalCost, macroPlan.totalCost), true)

  // 6. Negative-control mutants (fail-closed)
  // Mutant 1: invalid macro path through wall must be rejected
  let invalidMacroRejected = false
  try {
    crystallizeMacroEdge(maze, 'bogus_macro', '1,1', ['right', 'right'])
  } catch {
    invalidMacroRejected = true
  }
  assert.equal(invalidMacroRejected, true, 'Mutant 1: invalid macro path through wall must be rejected')

  // Mutant 2: bi-cost-cheating macro (cost < primitive execution cost) must be rejected
  let cheatingMacroRejected = false
  try {
    crystallizeMacroEdge(maze, 'cheat_macro', '1,1', mazeReport.optimalActions, finiteCost(1n))
  } catch {
    cheatingMacroRejected = true
  }
  assert.equal(cheatingMacroRejected, true, 'Mutant 2: bi-cost-cheating macro cost < primitive cost must be rejected')

  // Mutant 3: cyclic macro expansion (M1 -> M2 -> M1) must fail closed instead of infinite recursion
  const cyclicGraph = new ProblemGraph()
  cyclicGraph.addEdge({ from: 'X', to: 'Y', action: 'M1', cost: finiteCost(1n), macroExpansion: ['M2'] })
  cyclicGraph.addEdge({ from: 'Y', to: 'X', action: 'M2', cost: finiteCost(1n), macroExpansion: ['M1'] })
  let cyclicMacroRejected = false
  try {
    cyclicGraph.expandActions(['M1'])
  } catch {
    cyclicMacroRejected = true
  }
  assert.equal(cyclicMacroRejected, true, 'Mutant 3: cyclic macro expansion M1 -> M2 -> M1 must fail closed')

  // Mutant 4: cut bottleneck (2,5) and confirm bidirectional search exposes missingGap P_missing = (s_f, s_b)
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
  const gapRes = bidirectionalSearch(cutGraph, '1,1', '3,1', 20n, (a, b) => finiteCost(manhattan(a, b)))
  assert.equal(gapRes.found, false, 'Mutant 4: severed bottleneck must be unreachable')
  assert.ok(gapRes.missingGap !== null, 'Mutant 4: bidirectional failure must return non-null missingGap')
  assert.ok(gapRes.missingGap.closestPair !== null, 'Mutant 4: closest unbridged gap pair must be identified')
  const [sf, sb] = gapRes.missingGap.closestPair
  assert.equal(manhattan(sf, sb), 2n, 'Closest unbridged gap across the wall must have Manhattan distance 2n')

  // Mutant 5: grossly inadmissible heuristic produces strictly suboptimal solution on weighted graph
  const badWeighted = new ProblemGraph()
  badWeighted.addEdge({ from: 'S', to: 'M', action: 'cheap_1', cost: finiteCost(1n) })
  badWeighted.addEdge({ from: 'M', to: 'G', action: 'cheap_2', cost: finiteCost(1n) })
  badWeighted.addEdge({ from: 'S', to: 'G', action: 'direct_expensive', cost: finiteCost(5n) })
  const optRes = dijkstraSearch(badWeighted, 'S', s => s === 'G')
  const badHRes = aStarSearch(badWeighted, 'S', s => s === 'G', s => (s === 'M' ? finiteCost(100n) : ZERO_COST))
  assert.equal(costEq(optRes.totalCost, finiteCost(2n)), true)
  assert.equal(costLt(optRes.totalCost, badHRes.totalCost), true, 'Mutant 5: inadmissible heuristic must break optimality')

  console.log(
    `PASS problem-space-three-distances | chain d_S=${chainReport.structuralDistance}<d_T=${chainReport.transformationalDistance}` +
      ` | maze d_S=${mazeReport.structuralDistance}<d_T=${mazeReport.transformationalDistance}<d_C=${mazeReport.computationalDistance}` +
      ` | blind/A*=${ratioFormat(mazeReport.searchReductionRatio)}` +
      ` | macro depth=10->1 execCost=10 | mutants=5/5 killed`,
  )
}

main()
