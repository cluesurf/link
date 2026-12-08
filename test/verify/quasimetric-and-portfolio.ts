/**
 * Deterministic fail-closed verification suite:
 *   1. Exact directed shortest-path quasimetric on one-way door graphs (d(A,B)=1 vs d(B,A)=50).
 *   2. Parametric AsymmetricQuasimetric axioms across 100% of triples + Bellman/HER
 *      training achieving > 60% error reduction on strictly held-out asymmetric pairs.
 *   3. Exact analytical Successor Representation M^pi = (I - gamma P^pi)^{-1} (residual < 1e-12)
 *      and incremental TD(0) convergence (< 1e-3 error).
 *   4. All 7 deterministic solvers (BFS, Dijkstra, A*, Bidirectional, Beam, AND-OR Recursive,
 *      Levin Enumeration) on asymmetric weighted graphs and Towers of Hanoi, with hard
 *      resource budgets, cycle guards, and SolverScheduler learning q(solver | featureKey).
 *   5. Live negative-control mutants (corrupted transition rejected by independent verifier,
 *      inadmissible heuristic triggering explicit admissibility violations, tight budget guards,
 *      unreachable goals, and invalid mathematical inputs).
 *
 * Strictly deterministic (zero Math.random).
 */

import assert from 'node:assert/strict'
import {
  AsymmetricQuasimetric,
  type DirectedWeightedGraph,
  type QuasimetricTrajectory,
  type QuasimetricTransition,
  computeExactQuasimetric,
  computeSuccessorRepresentation,
  createZeroSuccessorMatrix,
  trainQuasimetricFromTrajectories,
  updateSuccessorTD,
} from '../../code/metric/quasimetric'
import {
  type CandidateSolution,
  type PredecessorStep,
  type ResourceBudget,
  type SolverName,
  SolverScheduler,
  type UniversalProblem,
  createQuasimetricHeuristic,
  solveAStar,
  solveAndOrRecursive,
  solveBeam,
  solveBfs,
  solveBidirectional,
  solveDijkstra,
  solveLevinEnumeration,
} from '../../code/search/portfolio'

function buildOneWayDoorGraph(): DirectedWeightedGraph {
  return {
    states: ['A', 'B', 'R1', 'R2', 'R3', 'R4', 'C', 'X'],
    edges: [
      // One-way door A -> B costs 1
      { from: 'A', to: 'B', action: 'one_way_door', cost: 1 },
      // Multi-hop return corridor B -> R1 -> R2 -> R3 -> R4 -> A costs 50
      { from: 'B', to: 'R1', action: 'ret_1', cost: 10 },
      { from: 'R1', to: 'R2', action: 'ret_2', cost: 10 },
      { from: 'R2', to: 'R3', action: 'ret_3', cost: 10 },
      { from: 'R3', to: 'R4', action: 'ret_4', cost: 10 },
      { from: 'R4', to: 'A', action: 'ret_5', cost: 10 },
      // Alternative route through C also costs 50 total (2 + 48)
      { from: 'B', to: 'C', action: 'side_branch', cost: 2 },
      { from: 'C', to: 'A', action: 'long_climb', cost: 48 },
      // Absorbing trap state X: reachable from A (cost 4), cannot return to A (Infinity)
      { from: 'C', to: 'X', action: 'drop_trap', cost: 1 },
    ],
  }
}

function buildAsymmetricCorridorGraph(): DirectedWeightedGraph {
  // 10-state tree/corridor with strict asymmetric directional costs:
  // forward steps cost 1, reverse steps cost 7, plus a steep one-way lock n0 <-> n1 (1 vs 50)
  // and a side wing n4 -> w1 -> w2 (forward 2, reverse 9).
  const states = ['n0', 'n1', 'n2', 'n3', 'n4', 'n5', 'n6', 'n7', 'w1', 'w2']
  const edges: { from: string; to: string; action: string; cost: number }[] = [
    { from: 'n0', to: 'n1', action: 'door_fwd', cost: 1 },
    { from: 'n1', to: 'n0', action: 'door_rev', cost: 50 },
  ]
  for (let i = 1; i < 7; i += 1) {
    edges.push({ from: `n${i}`, to: `n${i + 1}`, action: `fwd_${i}`, cost: 1 })
    edges.push({ from: `n${i + 1}`, to: `n${i}`, action: `rev_${i}`, cost: 7 })
  }
  edges.push(
    { from: 'n4', to: 'w1', action: 'wing_fwd_1', cost: 2 },
    { from: 'w1', to: 'n4', action: 'wing_rev_1', cost: 9 },
    { from: 'w1', to: 'w2', action: 'wing_fwd_2', cost: 2 },
    { from: 'w2', to: 'w1', action: 'wing_rev_2', cost: 9 },
  )
  return { states, edges }
}

function buildAnisotropicGrid(width: number, height: number): DirectedWeightedGraph {
  const states: string[] = []
  const edges: { from: string; to: string; action: string; cost: number }[] = []
  for (let y = 0; y < height; y += 1) {
    for (let x = 0; x < width; x += 1) {
      const u = `${x},${y}`
      states.push(u)
      if (x + 1 < width) {
        edges.push({ from: u, to: `${x + 1},${y}`, action: 'east', cost: 1 })
      }
      if (x - 1 >= 0) {
        edges.push({ from: u, to: `${x - 1},${y}`, action: 'west', cost: 6 })
      }
      if (y + 1 < height) {
        edges.push({ from: u, to: `${x},${y + 1}`, action: 'south', cost: 1 })
      }
      if (y - 1 >= 0) {
        edges.push({ from: u, to: `${x},${y - 1}`, action: 'north', cost: 9 })
      }
    }
  }
  return { states, edges }
}

function makeTrajectory(
  graph: DirectedWeightedGraph,
  stateSequence: readonly string[],
): QuasimetricTrajectory {
  const edgeMap = new Map<string, { action: string; cost: number }>()
  for (const e of graph.edges) {
    edgeMap.set(`${e.from}->${e.to}`, { action: e.action ?? `${e.from}_${e.to}`, cost: e.cost })
  }
  const transitions: QuasimetricTransition[] = []
  for (let i = 0; i + 1 < stateSequence.length; i += 1) {
    const u = stateSequence[i]
    const v = stateSequence[i + 1]
    if (u === undefined || v === undefined) {
      continue
    }
    const edge = edgeMap.get(`${u}->${v}`)
    if (edge === undefined) {
      throw new Error(`Missing edge in trajectory: ${u} -> ${v}`)
    }
    transitions.push({ from: u, to: v, action: edge.action, cost: edge.cost })
  }
  return { transitions }
}

function vanDerCorput(index: number, base: number): number {
  let result = 0
  let f = 1 / base
  let i = index
  while (i > 0) {
    result += f * (i % base)
    i = Math.floor(i / base)
    f /= base
  }
  return result
}

function sampleFromRow(row: readonly number[], u: number): number {
  let cum = 0
  for (let j = 0; j < row.length; j += 1) {
    cum += row[j] ?? 0
    if (u < cum) {
      return j
    }
  }
  return row.length - 1
}

type HanoiState = readonly number[]

interface HanoiAction {
  readonly disk: number
  readonly fromPeg: number
  readonly toPeg: number
}

function hanoiKey(state: HanoiState): string {
  return state.join('')
}

function hanoiTopDisks(state: HanoiState): readonly [number, number, number] {
  let p0 = Number.POSITIVE_INFINITY
  let p1 = Number.POSITIVE_INFINITY
  let p2 = Number.POSITIVE_INFINITY
  for (let disk = 0; disk < state.length; disk += 1) {
    const peg = state[disk]
    if (peg === 0 && disk < p0) {
      p0 = disk
    } else if (peg === 1 && disk < p1) {
      p1 = disk
    } else if (peg === 2 && disk < p2) {
      p2 = disk
    }
  }
  return [p0, p1, p2]
}

function isLegalHanoiMove(state: HanoiState, action: HanoiAction): boolean {
  if (action.fromPeg === action.toPeg || action.fromPeg < 0 || action.fromPeg > 2 || action.toPeg < 0 || action.toPeg > 2) {
    return false
  }
  if (action.disk < 0 || action.disk >= state.length) {
    return false
  }
  if (state[action.disk] !== action.fromPeg) {
    return false
  }
  const tops = hanoiTopDisks(state)
  const fromTop = tops[action.fromPeg] ?? Number.POSITIVE_INFINITY
  const toTop = tops[action.toPeg] ?? Number.POSITIVE_INFINITY
  return fromTop === action.disk && action.disk < toTop
}

function applyHanoiMove(state: HanoiState, action: HanoiAction): HanoiState | null {
  if (!isLegalHanoiMove(state, action)) {
    return null
  }
  const next = [...state]
  next[action.disk] = action.toPeg
  return next
}

function hanoiOperators(state: HanoiState): readonly HanoiAction[] {
  const tops = hanoiTopDisks(state)
  const actions: HanoiAction[] = []
  for (let fromPeg = 0; fromPeg < 3; fromPeg += 1) {
    const disk = tops[fromPeg]
    if (disk === undefined || !Number.isFinite(disk)) {
      continue
    }
    for (let toPeg = 0; toPeg < 3; toPeg += 1) {
      if (toPeg === fromPeg) {
        continue
      }
      const destTop = tops[toPeg] ?? Number.POSITIVE_INFINITY
      if (disk < destTop) {
        actions.push({ disk, fromPeg, toPeg })
      }
    }
  }
  return actions
}

function hanoiPredecessors(state: HanoiState): readonly PredecessorStep<HanoiState, HanoiAction>[] {
  // Hanoi transitions are exact involutions: moving disk d from p -> q is inverted by q -> p
  const ops = hanoiOperators(state)
  const preds: PredecessorStep<HanoiState, HanoiAction>[] = []
  for (const revOp of ops) {
    const prev = applyHanoiMove(state, revOp)
    if (prev !== null) {
      preds.push({
        prevState: prev,
        action: { disk: revOp.disk, fromPeg: revOp.toPeg, toPeg: revOp.fromPeg },
        cost: 1,
      })
    }
  }
  return preds
}

function verifyHanoiSolution(
  numDisks: number,
  initial: HanoiState,
  goal: HanoiState,
  solution: CandidateSolution<HanoiState, HanoiAction>,
): { readonly valid: boolean; readonly reason?: string } {
  if (solution.states.length !== solution.actions.length + 1) {
    return { valid: false, reason: 'State and action sequence lengths disagree' }
  }
  const first = solution.states[0]
  if (first === undefined || hanoiKey(first) !== hanoiKey(initial)) {
    return { valid: false, reason: 'Solution does not start at initial Hanoi state' }
  }
  let cur: HanoiState = initial
  let cost = 0
  for (let i = 0; i < solution.actions.length; i += 1) {
    const act = solution.actions[i]
    const claimedNext = solution.states[i + 1]
    if (act === undefined || claimedNext === undefined) {
      return { valid: false, reason: `Missing step at index ${i}` }
    }
    const trueNext = applyHanoiMove(cur, act)
    if (trueNext === null) {
      return { valid: false, reason: `Illegal Hanoi move at step ${i}: disk ${act.disk} ${act.fromPeg}->${act.toPeg}` }
    }
    if (trueNext.length !== numDisks || hanoiKey(trueNext) !== hanoiKey(claimedNext)) {
      return { valid: false, reason: `Transition mismatch at step ${i}: expected ${hanoiKey(trueNext)}, got ${hanoiKey(claimedNext)}` }
    }
    cur = trueNext
    cost += 1
  }
  if (hanoiKey(cur) !== hanoiKey(goal)) {
    return { valid: false, reason: `Solution ends at ${hanoiKey(cur)} instead of goal ${hanoiKey(goal)}` }
  }
  if (Math.abs(cost - solution.totalCost) > 1e-9) {
    return { valid: false, reason: `Cost mismatch: true=${cost}, claimed=${solution.totalCost}` }
  }
  return { valid: true }
}

function buildHanoiProblem(
  numDisks: number,
  budget: ResourceBudget,
  corruptTransition = false,
): UniversalProblem<HanoiState, HanoiAction> {
  const initial: HanoiState = Array.from({ length: numDisks }, () => 0)
  const goal: HanoiState = Array.from({ length: numDisks }, () => 2)
  const goalKey = hanoiKey(goal)

  return {
    states: {
      keyOf: hanoiKey,
      estimateBytes: s => s.length * 8 + 64,
    },
    initial,
    goalStates: [goal],
    isGoal: s => hanoiKey(s) === goalKey,
    operators: hanoiOperators,
    transition: (s, a) => {
      if (corruptTransition) {
        // Mutant: illegally teleports directly to the goal state in 1 move
        return goal
      }
      return applyHanoiMove(s, a)
    },
    constraints: [
      s => s.length === numDisks && s.every(p => p === 0 || p === 1 || p === 2),
    ],
    cost: () => 1,
    budget,
    predecessors: hanoiPredecessors,
    actionKey: a => `d${a.disk}:${a.fromPeg}->${a.toPeg}`,
    actionWeight: () => 1,
    verify: sol => verifyHanoiSolution(numDisks, initial, goal, sol),
  }
}

/** Exact binary recursive subgoal generator H(s, g) -> m for Towers of Hanoi. */
function hanoiDecompose(start: HanoiState, goal: HanoiState): HanoiState | null {
  let largestDiff = -1
  for (let d = start.length - 1; d >= 0; d -= 1) {
    if (start[d] !== goal[d]) {
      largestDiff = d
      break
    }
  }
  if (largestDiff === -1) {
    return null
  }
  const src = start[largestDiff] ?? 0
  const dst = goal[largestDiff] ?? 2
  const aux = 3 - src - dst

  let smallerClearOnAux = true
  for (let d = 0; d < largestDiff; d += 1) {
    if (start[d] !== aux) {
      smallerClearOnAux = false
      break
    }
  }

  if (smallerClearOnAux) {
    // Largest differing disk is free to move to dst in 1 step
    const afterMove = [...start]
    afterMove[largestDiff] = dst
    if (hanoiKey(afterMove) === hanoiKey(goal)) {
      return null
    }
    return afterMove
  }

  // First stage: stack all smaller disks 0..largestDiff-1 onto aux peg
  const stageMid = [...start]
  for (let d = 0; d < largestDiff; d += 1) {
    stageMid[d] = aux
  }
  return stageMid
}

/** Exact admissible Hanoi heuristic (exact remaining optimal moves to target peg). */
function hanoiExactMovesToGoal(state: HanoiState, targetPeg = 2): number {
  let target = targetPeg
  let moves = 0
  for (let d = state.length - 1; d >= 0; d -= 1) {
    const peg = state[d] ?? 0
    if (peg !== target) {
      moves += 1 << d
      target = 3 - peg - target
    }
  }
  return moves
}

function buildGraphUniversalProblem(
  graph: DirectedWeightedGraph,
  start: string,
  goal: string,
  budget: ResourceBudget,
): UniversalProblem<string, string> {
  const outMap = new Map<string, { to: string; action: string; cost: number }[]>()
  const inMap = new Map<string, PredecessorStep<string, string>[]>()
  const edgeLookup = new Map<string, { to: string; cost: number }>()
  const validStates = new Set<string>(graph.states)

  for (const s of graph.states) {
    outMap.set(s, [])
    inMap.set(s, [])
  }
  for (const e of graph.edges) {
    const act = e.action ?? `${e.from}_${e.to}`
    validStates.add(e.from)
    validStates.add(e.to)
    if (!outMap.has(e.from)) {
      outMap.set(e.from, [])
    }
    if (!inMap.has(e.to)) {
      inMap.set(e.to, [])
    }
    outMap.get(e.from)?.push({ to: e.to, action: act, cost: e.cost })
    inMap.get(e.to)?.push({ prevState: e.from, action: act, cost: e.cost })
    edgeLookup.set(`${e.from}|${act}`, { to: e.to, cost: e.cost })
  }
  for (const list of outMap.values()) {
    list.sort((a, b) => (a.action < b.action ? -1 : a.action > b.action ? 1 : 0))
  }
  for (const list of inMap.values()) {
    list.sort((a, b) => (a.action < b.action ? -1 : a.action > b.action ? 1 : 0))
  }

  return {
    states: {
      keyOf: s => s,
      enumerate: () => [...validStates].sort(),
    },
    initial: start,
    goalStates: [goal],
    isGoal: s => s === goal,
    operators: s => (outMap.get(s) ?? []).map(e => e.action),
    transition: (s, a) => edgeLookup.get(`${s}|${a}`)?.to ?? null,
    constraints: [s => validStates.has(s)],
    cost: (s, a) => edgeLookup.get(`${s}|${a}`)?.cost ?? Number.POSITIVE_INFINITY,
    budget,
    predecessors: s => inMap.get(s) ?? [],
    actionKey: a => a,
    verify: sol => {
      if (sol.states.length !== sol.actions.length + 1) {
        return { valid: false, reason: 'Length mismatch' }
      }
      if (sol.states[0] !== start) {
        return { valid: false, reason: 'Invalid start state' }
      }
      let cur = start
      let sum = 0
      for (let i = 0; i < sol.actions.length; i += 1) {
        const act = sol.actions[i]
        const nextClaim = sol.states[i + 1]
        if (act === undefined || nextClaim === undefined) {
          return { valid: false, reason: `Missing element at ${i}` }
        }
        const edge = edgeLookup.get(`${cur}|${act}`)
        if (edge === undefined || edge.to !== nextClaim) {
          return { valid: false, reason: `Invalid edge ${cur} --${act}--> ${nextClaim}` }
        }
        cur = edge.to
        sum += edge.cost
      }
      if (cur !== goal) {
        return { valid: false, reason: `Ended at ${cur} != ${goal}` }
      }
      if (Math.abs(sum - sol.totalCost) > 1e-9) {
        return { valid: false, reason: `Cost mismatch: ${sum} vs ${sol.totalCost}` }
      }
      return { valid: true }
    },
  }
}

function main(): void {
  const t0 = performance.now()

  // =========================================================================
  // 1. Exact Finite Directed Quasimetric on One-Way Door Graph
  // =========================================================================
  const doorGraph = buildOneWayDoorGraph()
  const exactDoor = computeExactQuasimetric(doorGraph)
  assert.equal(exactDoor.distance('A', 'B'), 1, 'One-way door d(A,B) must equal 1')
  assert.equal(exactDoor.distance('B', 'A'), 50, 'Return detour d(B,A) must equal 50')
  assert.equal(exactDoor.distance('A', 'A'), 0, 'Reflexivity d(A,A) === 0')
  assert.equal(exactDoor.distance('A', 'X'), 4, 'Trap room d(A,X) must equal 4')
  assert.equal(exactDoor.distance('X', 'A'), Number.POSITIVE_INFINITY, 'Unreachable return d(X,A) must be Infinity')
  assert.equal(exactDoor.isSymmetric, false, 'One-way door graph must be detected as asymmetric')
  assert.ok(exactDoor.firstAsymmetryWitness !== null, 'Explicit asymmetry witness must be present')
  const abWitness = exactDoor.asymmetryWitnesses.find(w => w.from === 'A' && w.to === 'B')
  assert.ok(abWitness !== undefined, 'Witness for (A, B) asymmetry must be recorded')
  assert.equal(abWitness.forward, 1)
  assert.equal(abWitness.backward, 50)
  assert.equal(abWitness.ratio, 50)

  const doorAxioms = exactDoor.verifyAxioms()
  assert.equal(doorAxioms.passed, true, 'Exact quasimetric must satisfy all axioms on 100% of triples')
  assert.equal(doorAxioms.totalTriples, 8 * 8 * 8)

  // =========================================================================
  // 2. Parametric AsymmetricQuasimetric Axioms + Bellman/HER Training (>60% Drop)
  // =========================================================================
  const corridorGraph = buildAsymmetricCorridorGraph()
  const exactCorridor = computeExactQuasimetric(corridorGraph)
  assert.equal(exactCorridor.distance('n0', 'n1'), 1)
  assert.equal(exactCorridor.distance('n1', 'n0'), 50)
  assert.equal(exactCorridor.distance('n0', 'n7'), 7)
  assert.equal(exactCorridor.distance('n7', 'n0'), 92)

  // Strictly held-out asymmetric ordered pairs excluded from all training updates
  const heldOutPairs: readonly (readonly [string, string])[] = [
    ['n0', 'n5'],
    ['n5', 'n0'],
    ['n0', 'n7'],
    ['n7', 'n0'],
    ['n1', 'n6'],
    ['n6', 'n1'],
    ['n2', 'w2'],
    ['w2', 'n2'],
    ['n0', 'w2'],
    ['w2', 'n0'],
    ['n3', 'n7'],
    ['n7', 'n3'],
    ['n1', 'w1'],
    ['w1', 'n1'],
  ]
  const excludeSet = new Set<string>(heldOutPairs.map(([u, v]) => `${u}->${v}`))

  // Diverse deterministic trajectories traversing overlapping forward & reverse segments
  const corridorTrajectories: QuasimetricTrajectory[] = [
    makeTrajectory(corridorGraph, ['n0', 'n1', 'n2', 'n3', 'n4']),
    makeTrajectory(corridorGraph, ['n4', 'n3', 'n2', 'n1', 'n0']),
    makeTrajectory(corridorGraph, ['n2', 'n3', 'n4', 'n5', 'n6', 'n7']),
    makeTrajectory(corridorGraph, ['n7', 'n6', 'n5', 'n4', 'n3', 'n2']),
    makeTrajectory(corridorGraph, ['n3', 'n4', 'w1', 'w2']),
    makeTrajectory(corridorGraph, ['w2', 'w1', 'n4', 'n3']),
    makeTrajectory(corridorGraph, ['n0', 'n1', 'n2', 'n3', 'n4', 'w1']),
    makeTrajectory(corridorGraph, ['w1', 'n4', 'n3', 'n2', 'n1']),
    makeTrajectory(corridorGraph, ['n5', 'n4', 'w1', 'w2']),
    makeTrajectory(corridorGraph, ['w2', 'w1', 'n4', 'n5', 'n6', 'n7']),
    makeTrajectory(corridorGraph, ['n7', 'n6', 'n5', 'n4', 'n3', 'n2', 'n1']),
    makeTrajectory(corridorGraph, ['n1', 'n2', 'n3', 'n4', 'n5', 'n6']),
  ]

  const baselineTabular = new AsymmetricQuasimetric({ embeddingDim: 20, initScale: 0.2, seed: 42 })
  const preAxioms = baselineTabular.verifyAxioms(corridorGraph.states)
  assert.equal(preAxioms.passed, true, 'Untrained AsymmetricQuasimetric must satisfy axioms on 100% of triples')
  assert.equal(preAxioms.totalTriples, 1000)

  const evalHeldOutMae = (model: AsymmetricQuasimetric): number => {
    let total = 0
    for (const [u, v] of heldOutPairs) {
      total += Math.abs(model.distance(u, v) - exactCorridor.distance(u, v))
    }
    return total / heldOutPairs.length
  }

  const baselineTabularMae = evalHeldOutMae(baselineTabular)
  const trainReport = trainQuasimetricFromTrajectories(corridorTrajectories, {
    model: baselineTabular.clone(),
    epochs: 220,
    learningRate: 0.12,
    herMaxHorizon: 10,
    bellmanWarmupEpochs: 10,
    bellmanTargetSyncInterval: 5,
    excludePairs: excludeSet,
  })
  const trainedTabular = trainReport.model
  const postAxioms = trainedTabular.verifyAxioms(corridorGraph.states)
  assert.equal(postAxioms.passed, true, 'Trained AsymmetricQuasimetric must satisfy axioms on 100% of triples')
  assert.equal(postAxioms.reflexivityViolations, 0)
  assert.equal(postAxioms.nonNegativityViolations, 0)
  assert.equal(postAxioms.triangleViolations, 0)

  const trainedTabularMae = evalHeldOutMae(trainedTabular)
  const tabularErrorDrop = (baselineTabularMae - trainedTabularMae) / baselineTabularMae
  assert.ok(
    tabularErrorDrop > 0.6,
    `Tabular HER held-out error drop must exceed 60%, got ${(tabularErrorDrop * 100).toFixed(1)}% (baseline=${baselineTabularMae.toFixed(3)}, trained=${trainedTabularMae.toFixed(3)})`,
  )
  // Verify learned asymmetry direction on held-out pairs
  assert.ok(
    trainedTabular.distance('n0', 'n7') < trainedTabular.distance('n7', 'n0'),
    'Learned tabular quasimetric must preserve forward < backward asymmetry on held-out (n0, n7)',
  )
  assert.ok(
    trainedTabular.distance('n0', 'w2') < trainedTabular.distance('w2', 'n0'),
    'Learned tabular quasimetric must preserve forward < backward asymmetry on held-out (n0, w2)',
  )

  // Featurized AsymmetricQuasimetric on 5x4 anisotropic grid generalizing to completely unseen boundary states
  const grid = buildAnisotropicGrid(5, 4)
  const exactGrid = computeExactQuasimetric(grid)
  const gridFeatures = (s: string): readonly number[] => {
    const parts = s.split(',')
    return [Number(parts[0] ?? 0), Number(parts[1] ?? 0)]
  }
  const gridTrajectories: QuasimetricTrajectory[] = [
    makeTrajectory(grid, ['0,0', '1,0', '2,0', '3,0', '3,1', '3,2']),
    makeTrajectory(grid, ['3,2', '2,2', '1,2', '0,2', '0,1', '0,0']),
    makeTrajectory(grid, ['0,1', '1,1', '2,1', '2,2', '1,2']),
    makeTrajectory(grid, ['2,0', '2,1', '1,1', '1,0', '0,0']),
  ]
  const unseenGridPairs: readonly (readonly [string, string])[] = [
    ['0,0', '4,3'],
    ['4,3', '0,0'],
    ['1,0', '4,2'],
    ['4,2', '1,0'],
    ['0,3', '4,0'],
    ['4,0', '0,3'],
  ]
  const baseFeat = new AsymmetricQuasimetric({
    embeddingDim: 8,
    initScale: 0.2,
    seed: 7,
    featureExtractor: gridFeatures,
    featureDim: 2,
  })
  const baseFeatMae =
    unseenGridPairs.reduce((acc, [u, v]) => acc + Math.abs(baseFeat.distance(u, v) - exactGrid.distance(u, v)), 0) /
    unseenGridPairs.length
  const featTrain = trainQuasimetricFromTrajectories(gridTrajectories, {
    model: baseFeat.clone(),
    epochs: 220,
    learningRate: 0.12,
    herMaxHorizon: 4,
  })
  const featAxioms = featTrain.model.verifyAxioms(grid.states)
  assert.equal(featAxioms.passed, true, 'Featurized AsymmetricQuasimetric must satisfy axioms on all 8,000 grid triples')
  assert.equal(featAxioms.totalTriples, 20 * 20 * 20)
  const trainedFeatMae =
    unseenGridPairs.reduce(
      (acc, [u, v]) => acc + Math.abs(featTrain.model.distance(u, v) - exactGrid.distance(u, v)),
      0,
    ) / unseenGridPairs.length
  const featErrorDrop = (baseFeatMae - trainedFeatMae) / baseFeatMae
  assert.ok(
    featErrorDrop > 0.9,
    `Featurized grid held-out unseen-state error drop must exceed 90%, got ${(featErrorDrop * 100).toFixed(1)}%`,
  )

  // =========================================================================
  // 3. Analytical Successor Representation M^pi = (I - gamma P^pi)^{-1} + TD(0)
  // =========================================================================
  const transitionP: readonly (readonly number[])[] = [
    [0.1, 0.7, 0.2, 0.0, 0.0],
    [0.0, 0.2, 0.6, 0.2, 0.0],
    [0.1, 0.0, 0.1, 0.5, 0.3],
    [0.2, 0.1, 0.0, 0.2, 0.5],
    [0.6, 0.1, 0.1, 0.0, 0.2],
  ]
  const gamma = 0.8
  const sr = computeSuccessorRepresentation(transitionP, gamma)
  assert.ok(sr.maxResidual < 1e-12, `Analytical SR residual must be < 1e-12, got ${sr.maxResidual}`)

  // Verify Bellman value identity V = r + gamma * P * V
  const rewards = [0, 1, -0.5, 2, 5]
  const values = sr.valueUnderRewards(rewards)
  let maxValResidual = 0
  for (let i = 0; i < 5; i += 1) {
    const row = transitionP[i]
    let nextVal = 0
    for (let j = 0; j < 5; j += 1) {
      nextVal += (row?.[j] ?? 0) * (values[j] ?? 0)
    }
    const rhs = (rewards[i] ?? 0) + gamma * nextVal
    const diff = Math.abs((values[i] ?? 0) - rhs)
    if (diff > maxValResidual) {
      maxValResidual = diff
    }
  }
  assert.ok(maxValResidual < 1e-12, `SR Bellman value residual must be < 1e-12, got ${maxValResidual}`)

  // Online incremental TD(0) convergence to analytical inverse using deterministic
  // low-discrepancy Van der Corput transitions per state (strictly single-step TD(0))
  const mTd = createZeroSuccessorMatrix(5)
  const primes = [2, 3, 5, 7, 11]
  const visitCount = [0, 0, 0, 0, 0]
  const totalTdSweeps = 60_000
  for (let sweep = 0; sweep < totalTdSweeps; sweep += 1) {
    const lr = 0.4 / (1 + 0.05 * sweep)
    for (let s = 0; s < 5; s += 1) {
      const vc = (visitCount[s] ?? 0) + 1
      visitCount[s] = vc
      const u = vanDerCorput(vc, primes[s] ?? 2)
      const row = transitionP[s]
      if (row === undefined) {
        continue
      }
      const nextS = sampleFromRow(row, u)
      updateSuccessorTD(mTd, s, nextS, gamma, lr)
    }
  }

  let maxTdError = 0
  for (let i = 0; i < 5; i += 1) {
    for (let j = 0; j < 5; j += 1) {
      const err = Math.abs((mTd[i]?.[j] ?? 0) - sr.expectedOccupancy(i, j))
      if (err > maxTdError) {
        maxTdError = err
      }
    }
  }
  assert.ok(maxTdError < 1e-3, `TD(0) Successor Representation max error must be < 1e-3, got ${maxTdError}`)

  // =========================================================================
  // 4. All 7 Deterministic Solvers on Asymmetric Weighted Graph + Towers of Hanoi
  // =========================================================================
  const asymSearchGraph: DirectedWeightedGraph = {
    states: ['S', 'A', 'B', 'C', 'D', 'G'],
    edges: [
      // Expensive 1-hop shortcut S -> G (cost 12)
      { from: 'S', to: 'G', action: 'expensive_direct', cost: 12 },
      // Optimal cheap 3-hop path S -> A -> B -> G (cost 3)
      { from: 'S', to: 'A', action: 's_to_a', cost: 1 },
      { from: 'A', to: 'B', action: 'a_to_b', cost: 1 },
      { from: 'B', to: 'G', action: 'b_to_g', cost: 1 },
      // Asymmetric reverse return B -> A (cost 50) + cycle A -> C -> S
      { from: 'B', to: 'A', action: 'b_to_a_steep', cost: 50 },
      { from: 'A', to: 'C', action: 'a_to_c', cost: 1 },
      { from: 'C', to: 'S', action: 'c_to_s', cost: 1 },
      // Mid-cost alternate branch S -> D -> G (cost 6)
      { from: 'S', to: 'D', action: 's_to_d', cost: 3 },
      { from: 'D', to: 'G', action: 'd_to_g', cost: 3 },
    ],
  }
  const exactAsym = computeExactQuasimetric(asymSearchGraph)
  const generousBudget: ResourceBudget = {
    operations: 5000,
    memoryBytes: 4 * 1024 * 1024,
    wallTimeMs: 5000,
    interactions: 20_000,
  }
  const asymProblem = buildGraphUniversalProblem(asymSearchGraph, 'S', 'G', generousBudget)

  const asymBfs = solveBfs(asymProblem)
  const asymDijkstra = solveDijkstra(asymProblem)
  const asymAStarExact = solveAStar(asymProblem, {
    heuristic: s => exactAsym.distance(s, 'G'),
    exactCostToGoal: s => exactAsym.distance(s, 'G'),
  })
  // Also test A* with a learned AsymmetricQuasimetric trained from trajectories on the corridor graph
  const corridorProblem = buildGraphUniversalProblem(corridorGraph, 'n0', 'n7', generousBudget)
  const corridorAStarLearned = solveAStar(corridorProblem, {
    heuristic: createQuasimetricHeuristic(trainedTabular, s => s, 'n7'),
  })
  const asymBidir = solveBidirectional(asymProblem)
  const asymBeam = solveBeam(asymProblem, { beamWidth: 4, heuristic: s => exactAsym.distance(s, 'G') })
  const asymAndOr = solveAndOrRecursive(asymProblem, {
    decomposeSingle: (s, g) => {
      if (s === 'S' && g === 'G') {
        return 'B'
      }
      if (s === 'S' && g === 'B') {
        return 'A'
      }
      return null
    },
  })
  const asymLevin = solveLevinEnumeration(asymProblem)

  for (const res of [
    asymBfs,
    asymDijkstra,
    asymAStarExact,
    corridorAStarLearned,
    asymBidir,
    asymBeam,
    asymAndOr,
    asymLevin,
  ]) {
    assert.equal(res.status, 'solved', `Asymmetric graph solver ${res.solver} must succeed`)
    assert.equal(res.unresolvedReason, null)
    assert.ok(res.usage.operations <= generousBudget.operations)
  }
  assert.equal(asymBfs.stepCount, 1, 'BFS finds 1-hop path on asymmetric graph')
  assert.equal(asymDijkstra.totalCost, 3, 'Dijkstra must find optimal cost 3')
  assert.equal(asymAStarExact.totalCost, 3, 'A* with exact quasimetric must find optimal cost 3')
  assert.equal(asymAStarExact.admissibilityViolations?.length ?? 0, 0, 'Exact quasimetric has 0 admissibility violations')
  assert.equal(asymBidir.totalCost, 3, 'Bidirectional Dijkstra must find optimal cost 3')
  assert.equal(asymAndOr.totalCost, 3, 'AND-OR decomposition must find optimal cost 3')
  assert.equal(corridorAStarLearned.totalCost, 7, 'A* with learned AsymmetricQuasimetric solves corridor optimally')

  // Towers of Hanoi (3 disks: optimal 7 moves) across ALL 7 solvers
  const hanoi3 = buildHanoiProblem(3, generousBudget)
  const h3Bfs = solveBfs(hanoi3)
  const h3Dijkstra = solveDijkstra(hanoi3)
  const h3AStar = solveAStar(hanoi3, {
    heuristic: s => hanoiExactMovesToGoal(s, 2),
    exactCostToGoal: s => hanoiExactMovesToGoal(s, 2),
  })
  const h3Bidir = solveBidirectional(hanoi3)
  const h3Beam = solveBeam(hanoi3, { beamWidth: 8, heuristic: s => hanoiExactMovesToGoal(s, 2) })
  const h3AndOr = solveAndOrRecursive(hanoi3, { decomposeSingle: hanoiDecompose })
  const h3Levin = solveLevinEnumeration(hanoi3)

  const allSevenHanoi3 = [h3Bfs, h3Dijkstra, h3AStar, h3Bidir, h3Beam, h3AndOr, h3Levin]
  for (const res of allSevenHanoi3) {
    assert.equal(res.status, 'solved', `3-disk Hanoi solver ${res.solver} must succeed`)
    assert.equal(res.unresolvedReason, null)
    assert.equal(res.stepCount, 7, `3-disk Hanoi solver ${res.solver} must produce exact 7-move solution`)
    assert.equal(res.totalCost, 7)
    assert.ok(res.usage.operations <= generousBudget.operations)
  }
  assert.equal(h3AStar.admissibilityViolations?.length ?? 0, 0, 'Exact Hanoi heuristic has 0 admissibility violations')
  assert.ok(
    (h3AndOr.childBudgetAllocations?.length ?? 0) > 0,
    'AND-OR recursive solver must record child budget allocations',
  )
  for (const alloc of h3AndOr.childBudgetAllocations ?? []) {
    assert.ok(
      alloc.childOperations < alloc.parentOperations,
      `Child operations budget (${alloc.childOperations}) must strictly decrease below parent (${alloc.parentOperations})`,
    )
    assert.ok(
      alloc.childInteractions < alloc.parentInteractions,
      `Child interactions budget (${alloc.childInteractions}) must strictly decrease below parent (${alloc.parentInteractions})`,
    )
  }

  // 4-disk Hanoi (optimal 15 moves): verify AND-OR recursion scales with far fewer operations than BFS
  const hanoi4 = buildHanoiProblem(4, generousBudget)
  const h4Bfs = solveBfs(hanoi4)
  const h4AndOr = solveAndOrRecursive(hanoi4, { decomposeSingle: hanoiDecompose })
  assert.equal(h4Bfs.status, 'solved')
  assert.equal(h4Bfs.stepCount, 15)
  assert.equal(h4AndOr.status, 'solved')
  assert.equal(h4AndOr.stepCount, 15)
  assert.ok(
    h4AndOr.usage.operations < h4Bfs.usage.operations,
    `AND-OR recursive (${h4AndOr.usage.operations} ops) must use fewer ops than BFS (${h4Bfs.usage.operations} ops) on 4-disk Hanoi`,
  )

  // Cycle guard verification on AND-OR recursive solver
  const cyclicAndOr = solveAndOrRecursive(hanoi3, {
    decompose: (s, g, depth) => {
      const realMid = hanoiDecompose(s, g)
      if (depth === 0) {
        // Propose trivial self-cycle, goal-cycle, AND an oscillation pair before the real midpoint
        return realMid !== null ? [s, g, realMid] : [s, g]
      }
      return realMid !== null ? [realMid] : []
    },
  })
  assert.equal(cyclicAndOr.status, 'solved', 'AND-OR cycle guard must skip cyclic midpoints and still solve')
  assert.ok(cyclicAndOr.cyclesSkipped >= 2, `AND-OR cycle guard must record skipped cycles, got ${cyclicAndOr.cyclesSkipped}`)

  // =========================================================================
  // 5. SolverScheduler Learning q(solver | featureKey)
  // =========================================================================
  const scheduler = new SolverScheduler({
    solvers: ['bfs', 'dijkstra', 'a_star', 'bidirectional', 'and_or_recursive'],
    explorationWeight: 0.25,
    temperature: 8.0,
  })

  // Feed empirical runs for two distinct problem classes
  const hanoi4Tight = buildHanoiProblem(4, {
    operations: 55,
    memoryBytes: 2 * 1024 * 1024,
    wallTimeMs: 5000,
    interactions: 500,
  })
  const hanoiRunners: Partial<Record<SolverName, (p: UniversalProblem<HanoiState, HanoiAction>) => ReturnType<typeof solveBfs<HanoiState, HanoiAction>>>> = {
    bfs: p => solveBfs(p),
    dijkstra: p => solveDijkstra(p),
    a_star: p => solveAStar(p, { heuristic: s => hanoiExactMovesToGoal(s, 2) }),
    bidirectional: p => solveBidirectional(p),
    and_or_recursive: p => solveAndOrRecursive(p, { decomposeSingle: hanoiDecompose }),
  }
  for (let round = 0; round < 15; round += 1) {
    scheduler.runSelected('hanoi_4_tight', hanoi4Tight, hanoiRunners)
  }

  const asymRunners: Partial<Record<SolverName, (p: UniversalProblem<string, string>) => ReturnType<typeof solveBfs<string, string>>>> = {
    bfs: p => solveBfs(p),
    dijkstra: p => solveDijkstra(p),
    a_star: p => solveAStar(p, { heuristic: s => exactAsym.distance(s, 'G') }),
    bidirectional: p => solveBidirectional(p),
    and_or_recursive: p =>
      solveAndOrRecursive(p, {
        decomposeSingle: (s, g) => (s === 'S' && g === 'G' ? 'B' : s === 'S' && g === 'B' ? 'A' : null),
      }),
  }
  for (let round = 0; round < 15; round += 1) {
    scheduler.runSelected('asymmetric_weighted', asymProblem, asymRunners)
  }

  const hanoiDist = scheduler.getDistribution('hanoi_4_tight', ['bfs', 'dijkstra', 'a_star', 'bidirectional', 'and_or_recursive'])
  const hanoiDistSum = Object.values(hanoiDist).reduce((a, b) => a + b, 0)
  assert.ok(Math.abs(hanoiDistSum - 1) < 1e-12, `Scheduler distribution must sum to 1, got ${hanoiDistSum}`)
  const bestHanoiSolver = scheduler.bestSolver('hanoi_4_tight', ['bfs', 'dijkstra', 'a_star', 'bidirectional', 'and_or_recursive'])
  assert.ok(
    bestHanoiSolver === 'a_star' || bestHanoiSolver === 'and_or_recursive' || bestHanoiSolver === 'bidirectional',
    `Scheduler must prefer a successful efficient solver on tight 4-disk Hanoi over failing BFS/Dijkstra, got ${bestHanoiSolver}`,
  )
  assert.ok(
    hanoiDist[bestHanoiSolver] > hanoiDist.bfs,
    'Scheduler must assign strictly higher probability to winning solver than budget-exhausted BFS',
  )

  const asymDist = scheduler.getDistribution('asymmetric_weighted', ['bfs', 'dijkstra', 'a_star', 'bidirectional', 'and_or_recursive'])
  const asymDistSum = Object.values(asymDist).reduce((a, b) => a + b, 0)
  assert.ok(Math.abs(asymDistSum - 1) < 1e-12, `Asymmetric scheduler distribution must sum to 1, got ${asymDistSum}`)
  assert.ok(
    asymDist.a_star > asymDist.bfs,
    `Scheduler must prefer optimal A* (${asymDist.a_star.toFixed(3)}) over suboptimal high-cost BFS (${asymDist.bfs.toFixed(3)})`,
  )

  // =========================================================================
  // 6. Live Negative-Control Mutants (Fail-Closed)
  // =========================================================================

  // Mutant 1: Corrupted transition teleports illegally -> independent verifier MUST reject
  const corruptHanoi = buildHanoiProblem(3, generousBudget, true)
  const mutant1Solvers = [
    solveBfs(corruptHanoi),
    solveDijkstra(corruptHanoi),
    solveAStar(corruptHanoi, { heuristic: () => 0 }),
    solveBeam(corruptHanoi, { beamWidth: 4 }),
    solveLevinEnumeration(corruptHanoi),
  ]
  for (const res of mutant1Solvers) {
    assert.equal(res.status, 'unresolved', `Mutant 1: ${res.solver} must reject corrupted transition via independent verifier`)
    assert.equal(res.unresolvedReason, 'verification_failed', `Mutant 1: ${res.solver} must report verification_failed`)
    assert.ok(
      (res.verificationFailureReason?.length ?? 0) > 0,
      `Mutant 1: ${res.solver} must surface verifier failure reason`,
    )
  }

  // Mutant 2a: Non-admissible heuristic causes suboptimal path AND triggers explicit admissibility violation
  const trapGraph: DirectedWeightedGraph = {
    states: ['S', 'M', 'G'],
    edges: [
      { from: 'S', to: 'M', action: 'cheap_1', cost: 1 },
      { from: 'M', to: 'G', action: 'cheap_2', cost: 1 },
      { from: 'S', to: 'G', action: 'expensive_direct', cost: 5 },
    ],
  }
  const exactTrap = computeExactQuasimetric(trapGraph)
  const trapProblem = buildGraphUniversalProblem(trapGraph, 'S', 'G', generousBudget)
  const badHWithOracle = solveAStar(trapProblem, {
    heuristic: s => (s === 'M' ? 100 : 0),
    exactCostToGoal: s => exactTrap.distance(s, 'G'),
  })
  assert.equal(badHWithOracle.status, 'solved')
  assert.equal(badHWithOracle.totalCost, 5, 'Mutant 2a: inadmissible h(M)=100 forces suboptimal cost 5 instead of 2')
  assert.ok(
    (badHWithOracle.admissibilityViolations?.length ?? 0) >= 1,
    'Mutant 2a: inadmissible heuristic must be reported in admissibilityViolations',
  )
  const mViol = badHWithOracle.admissibilityViolations?.find(v => v.stateKey === 'M')
  assert.ok(mViol !== undefined && Math.abs(mViol.excess - 99) < 1e-9, 'Mutant 2a: exact excess for M must equal 99')

  // Mutant 2b: Inadmissible heuristic on solution path caught AUTOMATICALLY without any external oracle
  const badHNoOracle = solveAStar(trapProblem, {
    heuristic: s => (s === 'S' ? 25 : 0),
  })
  assert.equal(badHNoOracle.status, 'solved')
  assert.ok(
    (badHNoOracle.admissibilityViolations?.length ?? 0) >= 1,
    'Mutant 2b: path-realized admissibility violation must be detected with zero external oracle',
  )
  const sViol = badHNoOracle.admissibilityViolations?.find(v => v.stateKey === 'S')
  assert.ok(sViol !== undefined && sViol.excess >= 20, 'Mutant 2b: S heuristic excess must be >= 20')

  // Mutant 3: Tight budget.operations guard enforced strictly across all 7 solvers,
  // verified against relaxed budget negative control
  const tightBudget: ResourceBudget = {
    operations: 3,
    memoryBytes: 4 * 1024 * 1024,
    wallTimeMs: 5000,
    interactions: 20_000,
  }
  const tightHanoi3 = buildHanoiProblem(3, tightBudget)
  const tightResults = [
    solveBfs(tightHanoi3),
    solveDijkstra(tightHanoi3),
    solveAStar(tightHanoi3, { heuristic: s => hanoiExactMovesToGoal(s, 2) }),
    solveBidirectional(tightHanoi3),
    solveBeam(tightHanoi3, { beamWidth: 4, heuristic: s => hanoiExactMovesToGoal(s, 2) }),
    solveAndOrRecursive(tightHanoi3, { decomposeSingle: hanoiDecompose }),
    solveLevinEnumeration(tightHanoi3),
  ]
  for (let i = 0; i < tightResults.length; i += 1) {
    const tightRes = tightResults[i]
    const relaxedRes = allSevenHanoi3[i]
    assert.ok(tightRes !== undefined && relaxedRes !== undefined)
    assert.equal(tightRes.status, 'unresolved', `Mutant 3: ${tightRes.solver} must stop under budget.operations=3`)
    assert.equal(tightRes.unresolvedReason, 'budget_exhausted', `Mutant 3: ${tightRes.solver} must report budget_exhausted`)
    assert.equal(tightRes.budgetExhaustedBy, 'operations')
    assert.ok(
      tightRes.usage.operations <= tightBudget.operations,
      `Mutant 3: ${tightRes.solver} exceeded operations budget (${tightRes.usage.operations} > ${tightBudget.operations})`,
    )
    assert.ok(
      relaxedRes.usage.operations > tightBudget.operations,
      `Mutant 3 control: ${relaxedRes.solver} needed ${relaxedRes.usage.operations} > 3 ops when budget was relaxed`,
    )
  }

  // Mutant 4: Unreachable goal reports exact 'unreachable' reason, and invalid math inputs fail closed
  const disconnectedGraph: DirectedWeightedGraph = {
    states: ['U0', 'U1', 'G_ISOLATED'],
    edges: [
      { from: 'U0', to: 'U1', action: 'hop', cost: 1 },
      { from: 'U1', to: 'U0', action: 'back', cost: 1 },
    ],
  }
  const unreachableProblem = buildGraphUniversalProblem(disconnectedGraph, 'U0', 'G_ISOLATED', generousBudget)
  const unreachBfs = solveBfs(unreachableProblem)
  assert.equal(unreachBfs.status, 'unresolved')
  assert.equal(unreachBfs.unresolvedReason, 'unreachable')
  assert.ok(unreachBfs.cyclesSkipped >= 1, 'Cycle detection must skip back-edge cycle on unreachable graph')

  assert.throws(
    () =>
      computeExactQuasimetric({
        states: ['A', 'B'],
        edges: [{ from: 'A', to: 'B', cost: -1 }],
      }),
    'Negative edge cost must throw',
  )
  assert.throws(
    () => computeSuccessorRepresentation(transitionP, 1.0),
    'Discount gamma=1.0 must throw',
  )
  assert.throws(
    () =>
      computeSuccessorRepresentation(
        [
          [0.5, 0.5],
          [0.5, 0.5],
        ],
        1.0,
      ),
    'Singular/invalid gamma must throw',
  )

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS quasimetric-and-portfolio` +
      ` | door d(A,B)=1 vs d(B,A)=50` +
      ` | tabular_her_drop=${(tabularErrorDrop * 100).toFixed(1)}%` +
      ` | feat_grid_drop=${(featErrorDrop * 100).toFixed(1)}%` +
      ` | sr_res=${sr.maxResidual.toExponential(2)} td_err=${maxTdError.toExponential(2)}` +
      ` | solvers=7/7 (hanoi3=7, hanoi4_and_or=${h4AndOr.usage.operations}ops vs bfs=${h4Bfs.usage.operations}ops)` +
      ` | mutants=4/4 killed` +
      ` | ${elapsedMs}ms`,
  )
}

main()
