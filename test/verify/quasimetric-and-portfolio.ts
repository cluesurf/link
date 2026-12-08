/**
 * Deterministic fail-closed verification suite for pure-discrete quasimetric geometry
 * and the 100% step-metered 7-solver search portfolio:
 *   1. ExactDiscreteQuasimetric axioms & asymmetry on one-way door graphs (d(A,B)=1 vs d(B,A)=50).
 *   2. Additive L_1 Zero-Curl Obstruction proof on directed cycles C_n vs exact k=1
 *      CyclicCoordQuasimetric.
 *   3. TropicalPotentialQuasimetric: exact integer Bellman-Ford fixed-point relaxation,
 *      strict admissibility (d_hat <= d*), anchor/full exactness, trajectory learning,
 *      TropicalLandmarkQuasimetric interop, and cyclic coordinate fusion on C_12.
 *   4. DiscreteSuccessorMatrix: exact rational (I - gamma * P)^{-1} via BigInt Gauss-Jordan
 *      (literal 0/1 residual) AND exact BigInt finite-horizon path occupancy sum_{t=0}^H A^t.
 *   5. All 7 step-metered BigInt solvers (BFS, Dijkstra, A*, Bidirectional + Missing-Gap,
 *      Beam, AND-OR Decomposition, and genuine Phase-Resumed Levin Universal Search
 *      beating blind BFS on periodic branching corridors + Kraft check + Levin wall +
 *      library-macro conditional-complexity bridge).
 *   6. Pure ExactRatio SolverScheduler (exact sum === 1/1, integer UCB bonus).
 *   7. Live negative-control mutants (corrupt transition, inadmissible heuristics,
 *      tight operation/interaction/memory budgets, unreachable goals, invalid inputs).
 *
 * Strictly discrete and 100% deterministic: zero floats, zero random numbers, zero wall-clock gating.
 */

import assert from 'node:assert/strict'
import {
  type DiscreteCost,
  type ExactRatio,
  CyclicCoordQuasimetric,
  INF_COST,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  costEq,
  costLt,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioAdd,
  ratioEq,
  ratioFormat,
  ratioGt,
  ratioMul,
} from '../../code/base/minimal-kernel'
import {
  type DirectedWeightedGraph,
  type DiscreteQuasimetricTrajectory,
  type DiscreteQuasimetricTransition,
  DiscreteSuccessorMatrix,
  TropicalPotentialQuasimetric,
  buildCyclicCoordForCycle,
  computeExactDiscreteQuasimetric,
  selectDeterministicAnchors,
  trainTropicalPotentialFromTrajectories,
  verifyL1ZeroCurlObstruction,
} from '../../code/metric/quasimetric'
import {
  type CandidateSolution,
  type LevinLibraryMacro,
  type PredecessorStep,
  type ResourceBudget,
  type SolverName,
  type SolverResult,
  SolverScheduler,
  type UniversalProblem,
  createQuasimetricHeuristic,
  enumerateLevinProgramsByDl,
  levinMaxDescriptionLength,
  solveAStar,
  solveAndOrDecomposition,
  solveBeam,
  solveBfs,
  solveBidirectional,
  solveDijkstra,
  solveLevinEnumeration,
  verifyLevinGrammarKraft,
} from '../../code/search/portfolio'

function c(v: bigint): DiscreteCost {
  return finiteCost(v)
}

function buildOneWayDoorGraph(): DirectedWeightedGraph {
  return {
    states: ['A', 'B', 'R1', 'R2', 'R3', 'R4', 'C', 'X'],
    edges: [
      { from: 'A', to: 'B', action: 'one_way_door', cost: c(1n) },
      { from: 'B', to: 'R1', action: 'ret_1', cost: c(10n) },
      { from: 'R1', to: 'R2', action: 'ret_2', cost: c(10n) },
      { from: 'R2', to: 'R3', action: 'ret_3', cost: c(10n) },
      { from: 'R3', to: 'R4', action: 'ret_4', cost: c(10n) },
      { from: 'R4', to: 'A', action: 'ret_5', cost: c(10n) },
      { from: 'B', to: 'C', action: 'side_branch', cost: c(2n) },
      { from: 'C', to: 'A', action: 'long_climb', cost: c(48n) },
      { from: 'C', to: 'X', action: 'drop_trap', cost: c(1n) },
    ],
  }
}

function buildAsymmetricCorridorGraph(): DirectedWeightedGraph {
  const states = ['n0', 'n1', 'n2', 'n3', 'n4', 'n5', 'n6', 'n7', 'w1', 'w2']
  const edges: { from: string; to: string; action: string; cost: DiscreteCost }[] = [
    { from: 'n0', to: 'n1', action: 'door_fwd', cost: c(1n) },
    { from: 'n1', to: 'n0', action: 'door_rev', cost: c(50n) },
  ]
  for (let i = 1; i < 7; i += 1) {
    edges.push({ from: `n${i}`, to: `n${i + 1}`, action: `fwd_${i}`, cost: c(1n) })
    edges.push({ from: `n${i + 1}`, to: `n${i}`, action: `rev_${i}`, cost: c(7n) })
  }
  edges.push(
    { from: 'n4', to: 'w1', action: 'wing_fwd_1', cost: c(2n) },
    { from: 'w1', to: 'n4', action: 'wing_rev_1', cost: c(9n) },
    { from: 'w1', to: 'w2', action: 'wing_fwd_2', cost: c(2n) },
    { from: 'w2', to: 'w1', action: 'wing_rev_2', cost: c(9n) },
  )
  return { states, edges }
}

function buildAnisotropicGrid(width: number, height: number): DirectedWeightedGraph {
  const states: string[] = []
  const edges: { from: string; to: string; action: string; cost: DiscreteCost }[] = []
  for (let y = 0; y < height; y += 1) {
    for (let x = 0; x < width; x += 1) {
      const u = `${x},${y}`
      states.push(u)
      if (x + 1 < width) {
        edges.push({ from: u, to: `${x + 1},${y}`, action: 'east', cost: c(1n) })
      }
      if (x - 1 >= 0) {
        edges.push({ from: u, to: `${x - 1},${y}`, action: 'west', cost: c(6n) })
      }
      if (y + 1 < height) {
        edges.push({ from: u, to: `${x},${y + 1}`, action: 'south', cost: c(1n) })
      }
      if (y - 1 >= 0) {
        edges.push({ from: u, to: `${x},${y - 1}`, action: 'north', cost: c(9n) })
      }
    }
  }
  return { states, edges }
}

function makeTrajectory(
  graph: DirectedWeightedGraph,
  stateSequence: readonly string[],
): DiscreteQuasimetricTrajectory {
  const edgeMap = new Map<string, { action: string; cost: DiscreteCost }>()
  for (const e of graph.edges) {
    edgeMap.set(`${e.from}->${e.to}`, { action: e.action ?? `${e.from}_${e.to}`, cost: e.cost })
  }
  const transitions: DiscreteQuasimetricTransition[] = []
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
  const sentinel = state.length + 1
  let p0 = sentinel
  let p1 = sentinel
  let p2 = sentinel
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
  if (
    action.fromPeg === action.toPeg ||
    action.fromPeg < 0 ||
    action.fromPeg > 2 ||
    action.toPeg < 0 ||
    action.toPeg > 2
  ) {
    return false
  }
  if (action.disk < 0 || action.disk >= state.length) {
    return false
  }
  if (state[action.disk] !== action.fromPeg) {
    return false
  }
  const tops = hanoiTopDisks(state)
  const sentinel = state.length + 1
  const fromTop = tops[action.fromPeg] ?? sentinel
  const toTop = tops[action.toPeg] ?? sentinel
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
  const sentinel = state.length + 1
  const tops = hanoiTopDisks(state)
  const actions: HanoiAction[] = []
  for (let fromPeg = 0; fromPeg < 3; fromPeg += 1) {
    const disk = tops[fromPeg]
    if (disk === undefined || disk >= sentinel) {
      continue
    }
    for (let toPeg = 0; toPeg < 3; toPeg += 1) {
      if (toPeg === fromPeg) {
        continue
      }
      const destTop = tops[toPeg] ?? sentinel
      if (disk < destTop) {
        actions.push({ disk, fromPeg, toPeg })
      }
    }
  }
  return actions
}

function hanoiPredecessors(state: HanoiState): readonly PredecessorStep<HanoiState, HanoiAction>[] {
  const ops = hanoiOperators(state)
  const preds: PredecessorStep<HanoiState, HanoiAction>[] = []
  for (const revOp of ops) {
    const prev = applyHanoiMove(state, revOp)
    if (prev !== null) {
      preds.push({
        prevState: prev,
        action: { disk: revOp.disk, fromPeg: revOp.toPeg, toPeg: revOp.fromPeg },
        cost: c(1n),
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
  let costVal = 0n
  for (let i = 0; i < solution.actions.length; i += 1) {
    const act = solution.actions[i]
    const claimedNext = solution.states[i + 1]
    if (act === undefined || claimedNext === undefined) {
      return { valid: false, reason: `Missing step at index ${i}` }
    }
    const trueNext = applyHanoiMove(cur, act)
    if (trueNext === null) {
      return {
        valid: false,
        reason: `Illegal Hanoi move at step ${i}: disk ${act.disk} ${act.fromPeg}->${act.toPeg}`,
      }
    }
    if (trueNext.length !== numDisks || hanoiKey(trueNext) !== hanoiKey(claimedNext)) {
      return {
        valid: false,
        reason: `Transition mismatch at step ${i}: expected ${hanoiKey(trueNext)}, got ${hanoiKey(claimedNext)}`,
      }
    }
    cur = trueNext
    costVal += 1n
  }
  if (hanoiKey(cur) !== hanoiKey(goal)) {
    return { valid: false, reason: `Solution ends at ${hanoiKey(cur)} instead of goal ${hanoiKey(goal)}` }
  }
  if (!costEq(solution.totalCost, c(costVal))) {
    return { valid: false, reason: `Cost mismatch: true=${costVal.toString()}` }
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
      estimateMemoryUnits: s => BigInt(s.length) + 8n,
    },
    initial,
    goalStates: [goal],
    isGoal: s => hanoiKey(s) === goalKey,
    operators: hanoiOperators,
    transition: (s, a) => {
      if (corruptTransition) {
        return goal
      }
      return applyHanoiMove(s, a)
    },
    constraints: [s => s.length === numDisks && s.every(p => p === 0 || p === 1 || p === 2)],
    cost: () => c(1n),
    budget,
    predecessors: hanoiPredecessors,
    actionKey: a => `d${a.disk}:${a.fromPeg}->${a.toPeg}`,
    verify: sol => verifyHanoiSolution(numDisks, initial, goal, sol),
  }
}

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
    const afterMove = [...start]
    afterMove[largestDiff] = dst
    if (hanoiKey(afterMove) === hanoiKey(goal)) {
      return null
    }
    return afterMove
  }

  const stageMid = [...start]
  for (let d = 0; d < largestDiff; d += 1) {
    stageMid[d] = aux
  }
  return stageMid
}

function hanoiExactMovesToGoal(state: HanoiState, targetPeg = 2): DiscreteCost {
  let target = targetPeg
  let moves = 0n
  for (let d = state.length - 1; d >= 0; d -= 1) {
    const peg = state[d] ?? 0
    if (peg !== target) {
      moves += 1n << BigInt(d)
      target = 3 - peg - target
    }
  }
  return c(moves)
}

function buildGraphUniversalProblem(
  graph: DirectedWeightedGraph,
  start: string,
  goal: string,
  budget: ResourceBudget,
): UniversalProblem<string, string> {
  const outMap = new Map<string, { to: string; action: string; cost: DiscreteCost }[]>()
  const inMap = new Map<string, PredecessorStep<string, string>[]>()
  const edgeLookup = new Map<string, { to: string; cost: DiscreteCost }>()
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
    cost: (s, a) => edgeLookup.get(`${s}|${a}`)?.cost ?? INF_COST,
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
      let sum: DiscreteCost = ZERO_COST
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
        sum = isFiniteCost(sum) && isFiniteCost(edge.cost) ? c(sum.value + edge.cost.value) : INF_COST
      }
      if (cur !== goal) {
        return { valid: false, reason: `Ended at ${cur} != ${goal}` }
      }
      if (!costEq(sum, sol.totalCost)) {
        return { valid: false, reason: 'Cost mismatch' }
      }
      return { valid: true }
    },
  }
}

/**
 * Builds a long periodic branching corridor where:
 *   - Advancing along the true corridor requires repeating a short periodic pattern
 *     (e.g. [2] for 1-step period or [1, 2] for 2-step period, intentionally NOT op 0).
 *   - Every non-advancing action branches into a deep finite binary decoy tree (depth 8),
 *     causing blind flat BFS to explode exponentially across decoy branches while
 *     genuine phase-resumed Levin Universal Search finds the short loop program fast!
 */
interface CorridorState {
  readonly kind: 'spine' | 'decoy'
  readonly step: number
  readonly decoyDepth: number
  readonly decoyId: number
}

function buildPeriodicBranchingCorridor(
  length: number,
  periodPattern: readonly number[],
  branchingFactor: number,
  decoyMaxDepth: number,
  budget: ResourceBudget,
): UniversalProblem<CorridorState, number> {
  const ops = Array.from({ length: branchingFactor }, (_, i) => i)
  const keyOf = (s: CorridorState): string =>
    s.kind === 'spine' ? `S:${s.step}` : `D:${s.step}:${s.decoyDepth}:${s.decoyId}`

  const stepFn = (s: CorridorState, action: number): CorridorState | null => {
    if (action < 0 || action >= branchingFactor) {
      return null
    }
    if (s.kind === 'spine') {
      if (s.step >= length) {
        return null
      }
      const expected = periodPattern[s.step % periodPattern.length]
      if (action === expected) {
        return { kind: 'spine', step: s.step + 1, decoyDepth: 0, decoyId: 0 }
      }
      return { kind: 'decoy', step: s.step, decoyDepth: 1, decoyId: action }
    }
    // Inside decoy binary/b-ary tree up to decoyMaxDepth
    if (s.decoyDepth >= decoyMaxDepth) {
      return null
    }
    return {
      kind: 'decoy',
      step: s.step,
      decoyDepth: s.decoyDepth + 1,
      decoyId: s.decoyId * branchingFactor + action,
    }
  }

  const initial: CorridorState = { kind: 'spine', step: 0, decoyDepth: 0, decoyId: 0 }
  return {
    states: { keyOf, estimateMemoryUnits: () => 4n },
    initial,
    isGoal: s => s.kind === 'spine' && s.step === length,
    operators: () => ops,
    transition: stepFn,
    constraints: [s => s.step >= 0 && s.step <= length],
    cost: () => c(1n),
    budget,
    actionKey: a => `a${a}`,
    verify: sol => {
      if (sol.states.length !== sol.actions.length + 1) {
        return { valid: false, reason: 'Length mismatch' }
      }
      let cur = initial
      if (sol.states[0] === undefined || keyOf(sol.states[0]) !== keyOf(initial)) {
        return { valid: false, reason: 'Wrong initial state' }
      }
      for (let i = 0; i < sol.actions.length; i += 1) {
        const act = sol.actions[i]
        const claim = sol.states[i + 1]
        if (act === undefined || claim === undefined) {
          return { valid: false, reason: 'Missing step' }
        }
        const nxt = stepFn(cur, act)
        if (nxt === null || keyOf(nxt) !== keyOf(claim)) {
          return { valid: false, reason: `Transition mismatch at ${i}` }
        }
        cur = nxt
      }
      if (!(cur.kind === 'spine' && cur.step === length)) {
        return { valid: false, reason: 'Did not reach corridor goal' }
      }
      if (!costEq(sol.totalCost, c(BigInt(sol.actions.length)))) {
        return { valid: false, reason: 'Cost mismatch' }
      }
      return { valid: true }
    },
  }
}

/**
 * Builds an alcove corridor requiring exact bounded repetition `repeat(k, op(1))`
 * followed by `op(2)`: looping `op(1)` overshoots into an unrecoverable dead end.
 */
function buildRepeatThenTurnCorridor(
  runLength: number,
  budget: ResourceBudget,
): UniversalProblem<string, number> {
  const ops = [0, 1, 2]
  const stepFn = (s: string, act: number): string | null => {
    if (s === 'GOAL') {
      return null
    }
    if (s.startsWith('X:')) {
      const pos = Number(s.slice(2))
      if (act === 1 && pos < runLength + 10) {
        return `X:${pos + 1}`
      }
      if (act === 2 && pos === runLength) {
        return 'GOAL'
      }
      if (act === 0) {
        return `DEAD:${pos}`
      }
      return null
    }
    return null
  }

  return {
    states: { keyOf: s => s },
    initial: 'X:0',
    isGoal: s => s === 'GOAL',
    operators: () => ops,
    transition: stepFn,
    constraints: [() => true],
    cost: () => c(1n),
    budget,
    actionKey: a => `a${a}`,
    verify: sol => {
      if (sol.states.length !== sol.actions.length + 1 || sol.states[0] !== 'X:0') {
        return { valid: false, reason: 'Bad header' }
      }
      let cur = 'X:0'
      for (let i = 0; i < sol.actions.length; i += 1) {
        const nxt = stepFn(cur, sol.actions[i]!)
        if (nxt === null || nxt !== sol.states[i + 1]) {
          return { valid: false, reason: `Bad transition at ${i}` }
        }
        cur = nxt
      }
      return cur === 'GOAL' && costEq(sol.totalCost, c(BigInt(sol.actions.length)))
        ? { valid: true }
        : { valid: false, reason: 'Wrong goal or cost' }
    },
  }
}

function naiveMatrixPowSum(a: readonly (readonly bigint[])[], horizon: bigint): bigint[][] {
  const n = a.length
  const sum: bigint[][] = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (__, j) => (i === j ? 1n : 0n)),
  )
  let cur: bigint[][] = Array.from({ length: n }, (_, i) =>
    Array.from({ length: n }, (__, j) => (i === j ? 1n : 0n)),
  )
  for (let t = 1n; t <= horizon; t += 1n) {
    const next: bigint[][] = Array.from({ length: n }, () => Array.from({ length: n }, () => 0n))
    for (let i = 0; i < n; i += 1) {
      for (let k = 0; k < n; k += 1) {
        const cik = cur[i]?.[k] ?? 0n
        if (cik === 0n) {
          continue
        }
        for (let j = 0; j < n; j += 1) {
          next[i]![j] = (next[i]?.[j] ?? 0n) + cik * (a[k]?.[j] ?? 0n)
        }
      }
    }
    cur = next
    for (let i = 0; i < n; i += 1) {
      for (let j = 0; j < n; j += 1) {
        sum[i]![j] = (sum[i]?.[j] ?? 0n) + (cur[i]?.[j] ?? 0n)
      }
    }
  }
  return sum
}

function main(): void {
  // =========================================================================
  // 1. ExactDiscreteQuasimetric on One-Way Door Graph
  // =========================================================================
  const doorGraph = buildOneWayDoorGraph()
  const exactDoor = computeExactDiscreteQuasimetric(doorGraph)
  assert.equal(costEq(exactDoor.distance('A', 'B'), c(1n)), true, 'd(A,B) === 1')
  assert.equal(costEq(exactDoor.distance('B', 'A'), c(50n)), true, 'd(B,A) === 50')
  assert.equal(costEq(exactDoor.distance('A', 'A'), ZERO_COST), true, 'd(A,A) === 0')
  assert.equal(costEq(exactDoor.distance('A', 'X'), c(4n)), true, 'd(A,X) === 4')
  assert.equal(costEq(exactDoor.distance('X', 'A'), INF_COST), true, 'd(X,A) === inf')
  assert.equal(exactDoor.isSymmetric, false, 'One-way door graph must be asymmetric')
  assert.ok(exactDoor.firstAsymmetryWitness !== null, 'First asymmetry witness must exist')

  const abWitness = exactDoor.asymmetryWitnesses.find(w => w.from === 'A' && w.to === 'B')
  assert.ok(abWitness !== undefined, 'Witness for (A, B) asymmetry must exist')
  assert.equal(costEq(abWitness.forward, c(1n)), true)
  assert.equal(costEq(abWitness.backward, c(50n)), true)
  assert.equal(costEq(abWitness.difference, c(49n)), true)
  assert.ok(abWitness.ratio !== null && ratioEq(abWitness.ratio, makeRatio(50n, 1n)))

  const doorAxioms = exactDoor.verifyAxioms()
  assert.equal(doorAxioms.passed, true, 'ExactDiscreteQuasimetric must satisfy 100% of axioms')
  assert.equal(doorAxioms.totalTriples, 512n)
  assert.equal(doorAxioms.reflexivityViolations, 0n)
  assert.equal(doorAxioms.nonNegativityViolations, 0n)
  assert.equal(doorAxioms.triangleViolations, 0n)

  // =========================================================================
  // 2. L_1 Zero-Curl Obstruction Proof on C_n vs k = 1 CyclicCoordQuasimetric
  // =========================================================================
  const curl7 = verifyL1ZeroCurlObstruction(7n, [
    {
      label: 'adversarial_custom_2d',
      channels: [
        [0n, 100n, 2n, 99n, 3n, 50n, 1n],
        [17n, 0n, 42n, 13n, 0n, 88n, 5n],
      ],
    },
  ])
  assert.equal(curl7.trueForwardCycleSum, 7n)
  assert.equal(curl7.trueBackwardCycleSum, 42n)
  assert.equal(ratioEq(curl7.theoreticalMinAdditiveError, makeRatio(5n, 2n)), true)
  assert.equal(ratioEq(curl7.theoreticalMinMultiplicativeDistortion, makeRatio(6n, 1n)), true)
  assert.equal(curl7.allTestedPotentialsZeroCurl, true, 'Every L_1 potential on C_7 has sum_fwd === sum_bwd')
  assert.equal(curl7.allTestedPotentialsViolateErrorBound, true, 'Every L_1 potential hits >= (n-2)/2 error')
  assert.equal(curl7.cyclicCoordinateCount, 1n, 'CyclicCoordQuasimetric uses k = 1 integer coordinate')
  assert.equal(curl7.cyclicForwardCycleSum, 7n)
  assert.equal(curl7.cyclicBackwardCycleSum, 42n)
  assert.equal(curl7.cyclicExactAllPairs, true, 'CyclicCoordQuasimetric exact on all 49 pairs of C_7')
  assert.equal(curl7.tropicalFusedExactAllPairs, true, 'Fused Tropical + Cyclic exact on all 49 pairs of C_7')

  const curl12 = verifyL1ZeroCurlObstruction(12n)
  assert.equal(curl12.trueForwardCycleSum, 12n)
  assert.equal(curl12.trueBackwardCycleSum, 132n)
  assert.equal(curl12.allTestedPotentialsZeroCurl, true)
  assert.equal(curl12.cyclicCoordinateCount, 1n)
  assert.equal(curl12.cyclicExactAllPairs, true, 'CyclicCoordQuasimetric exact on all 144 pairs of C_12')
  assert.equal(curl12.tropicalFusedExactAllPairs, true)

  const cyc12States = Array.from({ length: 12 }, (_, i) => `c${i}`)
  const cyc12 = buildCyclicCoordForCycle(cyc12States)
  const cyc12Axioms = cyc12.verifyAxioms()
  assert.equal(cyc12Axioms.passed, true, 'CyclicCoordQuasimetric C_12 satisfies 100% of 1,728 triples')
  assert.equal(cyc12Axioms.totalTriples, 1728n)
  assert.equal(costEq(cyc12.distanceByKey('c0', 'c1'), c(1n)), true)
  assert.equal(costEq(cyc12.distanceByKey('c1', 'c0'), c(11n)), true)

  // =========================================================================
  // 3. TropicalPotentialQuasimetric: Integer Bellman-Ford + Admissibility + Exactness
  // =========================================================================
  const corridorGraph = buildAsymmetricCorridorGraph()
  const exactCorridor = computeExactDiscreteQuasimetric(corridorGraph)
  assert.equal(costEq(exactCorridor.distance('n0', 'n1'), c(1n)), true)
  assert.equal(costEq(exactCorridor.distance('n1', 'n0'), c(50n)), true)
  assert.equal(costEq(exactCorridor.distance('n0', 'n7'), c(7n)), true)
  assert.equal(costEq(exactCorridor.distance('n7', 'n0'), c(92n)), true)

  // Subset landmarks (K = 3 deterministic farthest-point anchors) -> strictly admissible + exact on anchors
  const subsetAnchors = selectDeterministicAnchors(corridorGraph, 3)
  assert.equal(subsetAnchors.length, 3)
  const { model: tropicalSub, relaxation: subRelax } = TropicalPotentialQuasimetric.fromGraph(
    corridorGraph,
    { anchorKeys: subsetAnchors },
  )
  assert.equal(subRelax.converged, true, 'Bellman-Ford relaxation must converge')
  assert.equal(subRelax.isBellmanFixedPoint, true, 'Potentials must satisfy exact Bellman fixed-point')
  assert.equal(subRelax.edgeViolations, 0n)
  assert.equal(tropicalSub.verifyAxioms().passed, true, 'TropicalPotentialQuasimetric satisfies 100% of 1,000 triples')

  const subAudit = tropicalSub.verifyAdmissibility(exactCorridor)
  assert.equal(subAudit.admissible, true, 'TropicalPotentialQuasimetric must be 100% admissible (h <= d*)')
  assert.equal(subAudit.violations, 0n)
  for (const a of subsetAnchors) {
    for (const s of corridorGraph.states) {
      assert.equal(
        costEq(tropicalSub.distance(a, s), exactCorridor.distance(a, s)),
        true,
        `Exact match required from anchor ${a} to ${s}`,
      )
      assert.equal(
        costEq(tropicalSub.distance(s, a), exactCorridor.distance(s, a)),
        true,
        `Exact match required from ${s} to anchor ${a}`,
      )
    }
  }
  // Interop with minimal-kernel TropicalLandmarkQuasimetric
  const kernelLandmark = tropicalSub.toLandmarkQuasimetric()
  for (const u of corridorGraph.states) {
    for (const v of corridorGraph.states) {
      assert.equal(
        costEq(kernelLandmark.lowerBound(u, v), tropicalSub.distance(u, v)),
        true,
        'toLandmarkQuasimetric must preserve exact lowerBound values',
      )
    }
  }

  // Full landmarks (K = N) -> exact Yoneda isometry across all 100 ordered pairs
  const { model: tropicalFull, relaxation: fullRelax } = TropicalPotentialQuasimetric.fromGraph(corridorGraph)
  assert.equal(fullRelax.converged, true)
  const fullAudit = tropicalFull.verifyAdmissibility(exactCorridor)
  assert.equal(fullAudit.admissible, true)
  assert.equal(fullAudit.exactMatches, 100n, 'Full-anchor Tropical L_inf must be exact on all 100 pairs')
  assert.equal(costEq(fullAudit.maxGap, ZERO_COST), true)

  // Trajectory-trained TropicalPotentialQuasimetric (zero Adam, pure integer Bellman-Ford)
  const corridorTrajectories: DiscreteQuasimetricTrajectory[] = [
    makeTrajectory(corridorGraph, ['n0', 'n1', 'n2', 'n3', 'n4']),
    makeTrajectory(corridorGraph, ['n4', 'n3', 'n2', 'n1', 'n0']),
    makeTrajectory(corridorGraph, ['n2', 'n3', 'n4', 'n5', 'n6', 'n7']),
    makeTrajectory(corridorGraph, ['n7', 'n6', 'n5', 'n4', 'n3', 'n2']),
    makeTrajectory(corridorGraph, ['n3', 'n4', 'w1', 'w2']),
    makeTrajectory(corridorGraph, ['w2', 'w1', 'n4', 'n3']),
  ]
  const trajReport = trainTropicalPotentialFromTrajectories(corridorTrajectories, {
    anchorKeys: ['n0', 'n4', 'n7', 'w2'],
  })
  assert.equal(trajReport.relaxation.converged, true)
  assert.equal(trajReport.relaxation.isBellmanFixedPoint, true)
  assert.equal(trajReport.model.verifyAxioms().passed, true)
  const trajAudit = trajReport.model.verifyAdmissibility(exactCorridor)
  assert.equal(trajAudit.admissible, true, 'Trajectory-trained TropicalPotentialQuasimetric must be strictly admissible')
  // Held-out cross-trajectory stitching (no single trajectory connects n0..n7 or n0..w2)
  assert.equal(
    costEq(trajReport.model.distance('n0', 'n7'), c(7n)),
    true,
    'Bellman-Ford stitches overlapping trajectories to exact held-out d(n0, n7) = 7',
  )
  assert.equal(
    costEq(trajReport.model.distance('n7', 'n0'), c(92n)),
    true,
    'Bellman-Ford stitches overlapping trajectories to exact held-out d(n7, n0) = 92',
  )
  assert.equal(
    costEq(trajReport.model.distance('n0', 'w2'), c(8n)),
    true,
    'Bellman-Ford stitches overlapping trajectories to exact held-out d(n0, w2) = 8',
  )
  assert.equal(
    costEq(trajReport.model.distance('w2', 'n0'), c(89n)),
    true,
    'Bellman-Ford stitches overlapping trajectories to exact held-out d(w2, n0) = 89',
  )
  assert.equal(
    costLt(trajReport.model.distance('n0', 'n7'), trajReport.model.distance('n7', 'n0')),
    true,
    'Trajectory-trained TropicalPotentialQuasimetric preserves d(n0,n7) < d(n7,n0)',
  )
  assert.equal(
    costLt(trajReport.model.distance('n0', 'w2'), trajReport.model.distance('w2', 'n0')),
    true,
    'Trajectory-trained TropicalPotentialQuasimetric preserves d(n0,w2) < d(w2,n0)',
  )

  // 5x4 anisotropic grid: Bellman-Ford landmark admissibility across 8,000 triples
  const grid = buildAnisotropicGrid(5, 4)
  const exactGrid = computeExactDiscreteQuasimetric(grid)
  const { model: gridTropical, relaxation: gridRelax } = TropicalPotentialQuasimetric.fromGraph(
    grid,
    { anchorKeys: ['0,0', '4,0', '0,3', '4,3'] },
  )
  assert.equal(gridRelax.converged, true)
  assert.equal(gridRelax.isBellmanFixedPoint, true)
  const gridAxioms = gridTropical.verifyAxioms()
  assert.equal(gridAxioms.passed, true)
  assert.equal(gridAxioms.totalTriples, 8000n)
  const gridAudit = gridTropical.verifyAdmissibility(exactGrid)
  assert.equal(gridAudit.admissible, true)
  assert.equal(gridAudit.violations, 0n)
  assert.equal(costEq(gridTropical.distance('0,0', '4,3'), c(7n)), true, 'Corner-to-corner grid distance exact (7)')
  assert.equal(costEq(gridTropical.distance('4,3', '0,0'), c(51n)), true, 'Reverse corner-to-corner exact (51)')

  // =========================================================================
  // 4. DiscreteSuccessorMatrix: Exact Rational (I - gamma P)^{-1} & BigInt sum_{t=0}^H A^t
  // =========================================================================
  const r = (num: bigint, den: bigint): ExactRatio => makeRatio(num, den)
  const transitionP: readonly (readonly ExactRatio[])[] = [
    [r(1n, 10n), r(7n, 10n), r(2n, 10n), ZERO_RATIO, ZERO_RATIO],
    [ZERO_RATIO, r(2n, 10n), r(6n, 10n), r(2n, 10n), ZERO_RATIO],
    [r(1n, 10n), ZERO_RATIO, r(1n, 10n), r(5n, 10n), r(3n, 10n)],
    [r(2n, 10n), r(1n, 10n), ZERO_RATIO, r(2n, 10n), r(5n, 10n)],
    [r(6n, 10n), r(1n, 10n), r(1n, 10n), ZERO_RATIO, r(2n, 10n)],
  ]
  const gamma = r(4n, 5n)
  const sr = DiscreteSuccessorMatrix.fromRationalKernel(transitionP, gamma)
  assert.equal(sr.exactIdentityVerified, true, 'Exact rational SR must achieve exact identity')
  assert.equal(ratioEq(sr.maxResidual, ZERO_RATIO), true, `SR residual must be literal 0/1, got ${ratioFormat(sr.maxResidual)}`)

  // Verify exact rational Bellman equation V === r + gamma * P * V with literal 0/1 residual
  const rewards: readonly ExactRatio[] = [
    ZERO_RATIO,
    ONE_RATIO,
    r(-1n, 2n),
    r(2n, 1n),
    r(5n, 1n),
  ]
  const values = sr.valueUnderRewards(rewards)
  for (let i = 0; i < 5; i += 1) {
    const row = transitionP[i]!
    let nextVal: ExactRatio = ZERO_RATIO
    for (let j = 0; j < 5; j += 1) {
      nextVal = ratioAdd(nextVal, ratioMul(row[j]!, values[j]!))
    }
    const rhs = ratioAdd(rewards[i]!, ratioMul(gamma, nextVal))
    assert.equal(
      ratioEq(values[i]!, rhs),
      true,
      `Exact rational Bellman value mismatch at state ${i}: ${ratioFormat(values[i]!)} vs ${ratioFormat(rhs)}`,
    )
  }

  // Exact BigInt finite-horizon path-count occupancy sum_{t=0}^H A^t vs naive reference
  const adjCounts: readonly (readonly bigint[])[] = [
    [0n, 1n, 1n, 0n],
    [0n, 0n, 2n, 1n],
    [1n, 0n, 0n, 1n],
    [0n, 1n, 0n, 1n],
  ]
  for (const h of [0n, 1n, 2n, 5n, 8n, 13n]) {
    const fast = DiscreteSuccessorMatrix.computeFiniteHorizonOccupancy(adjCounts, h)
    const ref = naiveMatrixPowSum(adjCounts, h)
    for (let i = 0; i < 4; i += 1) {
      for (let j = 0; j < 4; j += 1) {
        assert.equal(
          fast.pathCount(i, j),
          ref[i]![j]!,
          `Finite-horizon occupancy mismatch at H=${h.toString()} (${i},${j})`,
        )
      }
    }
  }
  const occ5 = DiscreteSuccessorMatrix.computeFiniteHorizonOccupancy(adjCounts, 5n)
  const intVals = occ5.valueUnderIntegerRewards([1n, 2n, 3n, 5n])
  assert.equal(intVals.length, 4)
  assert.ok((intVals[0] ?? 0n) > 0n)
  assert.equal(
    occ5.totalPathsFrom(0),
    occ5.pathCount(0, 0) + occ5.pathCount(0, 1) + occ5.pathCount(0, 2) + occ5.pathCount(0, 3),
  )

  // =========================================================================
  // 5. All 7 Step-Metered Solvers on Asymmetric Graph, Hanoi, & Periodic Corridors
  // =========================================================================
  const asymSearchGraph: DirectedWeightedGraph = {
    states: ['S', 'A', 'B', 'C', 'D', 'G'],
    edges: [
      { from: 'S', to: 'G', action: 'expensive_direct', cost: c(12n) },
      { from: 'S', to: 'A', action: 's_to_a', cost: c(1n) },
      { from: 'A', to: 'B', action: 'a_to_b', cost: c(1n) },
      { from: 'B', to: 'G', action: 'b_to_g', cost: c(1n) },
      { from: 'B', to: 'A', action: 'b_to_a_steep', cost: c(50n) },
      { from: 'A', to: 'C', action: 'a_to_c', cost: c(1n) },
      { from: 'C', to: 'S', action: 'c_to_s', cost: c(1n) },
      { from: 'S', to: 'D', action: 's_to_d', cost: c(3n) },
      { from: 'D', to: 'G', action: 'd_to_g', cost: c(3n) },
    ],
  }
  const exactAsym = computeExactDiscreteQuasimetric(asymSearchGraph)
  const generousBudget: ResourceBudget = {
    operations: 5000n,
    memoryUnits: 500_000n,
    interactions: 20_000n,
  }
  const asymProblem = buildGraphUniversalProblem(asymSearchGraph, 'S', 'G', generousBudget)

  const asymBfs = solveBfs(asymProblem)
  const asymDijkstra = solveDijkstra(asymProblem)
  const asymAStarExact = solveAStar(asymProblem, {
    heuristic: createQuasimetricHeuristic(exactAsym, s => s, 'G'),
    exactCostToGoal: s => exactAsym.distance(s, 'G'),
  })
  const corridorProblem = buildGraphUniversalProblem(corridorGraph, 'n0', 'n7', generousBudget)
  const corridorAStarTropical = solveAStar(corridorProblem, {
    heuristic: createQuasimetricHeuristic(trajReport.model, s => s, 'n7'),
    exactCostToGoal: s => exactCorridor.distance(s, 'n7'),
  })
  const asymBidir = solveBidirectional(asymProblem)
  const asymBeam = solveBeam(asymProblem, {
    beamWidth: 4n,
    heuristic: s => exactAsym.distance(s, 'G'),
  })
  const asymAndOr = solveAndOrDecomposition(asymProblem, {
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
    corridorAStarTropical,
    asymBidir,
    asymBeam,
    asymAndOr,
    asymLevin,
  ]) {
    assert.equal(res.status, 'solved', `Asymmetric graph solver ${res.solver} must succeed`)
    assert.equal(res.unresolvedReason, null)
    assert.ok(res.usage.operations <= generousBudget.operations)
  }
  assert.equal(asymBfs.stepCount, 1n)
  assert.equal(costEq(asymDijkstra.totalCost, c(3n)), true)
  assert.equal(costEq(asymAStarExact.totalCost, c(3n)), true)
  assert.equal(asymAStarExact.admissibilityViolations?.length ?? 0, 0)
  assert.equal(costEq(asymBidir.totalCost, c(3n)), true)
  assert.equal(costEq(asymAndOr.totalCost, c(3n)), true)
  assert.equal(costEq(corridorAStarTropical.totalCost, c(7n)), true)
  assert.equal(
    corridorAStarTropical.admissibilityViolations?.length ?? 0,
    0,
    'TropicalPotentialQuasimetric heuristic must trigger 0 admissibility violations in A*',
  )

  // Bidirectional missing-gap extraction on disconnected graph + budget-truncated corridor
  const disconnectedGraph: DirectedWeightedGraph = {
    states: ['U0', 'U1', 'G_ISOLATED', 'G_PREV'],
    edges: [
      { from: 'U0', to: 'U1', action: 'hop', cost: c(1n) },
      { from: 'U1', to: 'U0', action: 'back', cost: c(1n) },
      { from: 'G_PREV', to: 'G_ISOLATED', action: 'into_g', cost: c(2n) },
    ],
  }
  const disconnectedProblem = buildGraphUniversalProblem(
    disconnectedGraph,
    'U0',
    'G_ISOLATED',
    generousBudget,
  )
  const bidirGap = solveBidirectional(disconnectedProblem, {
    gapDistance: (f, b) => (f === 'U1' && b === 'G_PREV' ? c(3n) : c(99n)),
  })
  assert.equal(bidirGap.status, 'unresolved')
  assert.equal(bidirGap.unresolvedReason, 'unreachable')
  assert.ok(bidirGap.missingGap !== undefined, 'Bidirectional search must extract missingGap on failure')
  assert.ok(bidirGap.missingGap.forwardVisitedCount >= 2n)
  assert.ok(bidirGap.missingGap.backwardVisitedCount >= 2n)
  assert.deepEqual(bidirGap.missingGap.closestPair, ['U1', 'G_PREV'])
  assert.ok(
    bidirGap.missingGap.closestPairDistance !== null &&
      costEq(bidirGap.missingGap.closestPairDistance, c(3n)),
  )

  // Towers of Hanoi (3 disks: optimal 7 moves) across BFS, Dijkstra, A*, Bidirectional, Beam, AND-OR
  const hanoi3 = buildHanoiProblem(3, generousBudget)
  const h3Bfs = solveBfs(hanoi3)
  const h3Dijkstra = solveDijkstra(hanoi3)
  const h3AStar = solveAStar(hanoi3, {
    heuristic: s => hanoiExactMovesToGoal(s, 2),
    exactCostToGoal: s => hanoiExactMovesToGoal(s, 2),
  })
  const h3Bidir = solveBidirectional(hanoi3)
  const h3Beam = solveBeam(hanoi3, {
    beamWidth: 8n,
    heuristic: s => hanoiExactMovesToGoal(s, 2),
  })
  const h3AndOr = solveAndOrDecomposition(hanoi3, { decomposeSingle: hanoiDecompose })

  const sixHanoi3 = [h3Bfs, h3Dijkstra, h3AStar, h3Bidir, h3Beam, h3AndOr]
  for (const res of sixHanoi3) {
    assert.equal(res.status, 'solved', `3-disk Hanoi solver ${res.solver} must succeed`)
    assert.equal(res.stepCount, 7n)
    assert.equal(costEq(res.totalCost, c(7n)), true)
  }
  assert.equal(h3AStar.admissibilityViolations?.length ?? 0, 0)
  assert.ok((h3AndOr.childBudgetAllocations?.length ?? 0) > 0)
  for (const alloc of h3AndOr.childBudgetAllocations ?? []) {
    assert.ok(alloc.childOperations < alloc.parentOperations)
    assert.ok(alloc.childInteractions < alloc.parentInteractions)
  }

  // 4-disk Hanoi (optimal 15 moves): AND-OR decomposition uses strictly fewer ops than BFS
  const hanoi4 = buildHanoiProblem(4, generousBudget)
  const h4Bfs = solveBfs(hanoi4)
  const h4AndOr = solveAndOrDecomposition(hanoi4, { decomposeSingle: hanoiDecompose })
  assert.equal(h4Bfs.status, 'solved')
  assert.equal(h4Bfs.stepCount, 15n)
  assert.equal(h4AndOr.status, 'solved')
  assert.equal(h4AndOr.stepCount, 15n)
  assert.ok(h4AndOr.usage.operations < h4Bfs.usage.operations)

  // Cycle guard verification on AND-OR solver
  const cyclicAndOr = solveAndOrDecomposition(hanoi3, {
    decompose: (s, g, depth) => {
      const realMid = hanoiDecompose(s, g)
      if (depth === 0n) {
        return realMid !== null ? [s, g, realMid] : [s, g]
      }
      return realMid !== null ? [realMid] : []
    },
  })
  assert.equal(cyclicAndOr.status, 'solved')
  assert.ok(cyclicAndOr.cyclesSkipped >= 2n)

  // =========================================================================
  // 5b. Real Phase-Resumed Discrete Levin Universal Search + Kraft + Levin Wall
  // =========================================================================
  // Verify Kraft's inequality on enumerated grammar programs up to DL = 13
  const dlBuckets = enumerateLevinProgramsByDl(13n, 3)
  const allEnumProgs = [...dlBuckets.values()].flat()
  const kraft = verifyLevinGrammarKraft(allEnumProgs, 3)
  assert.equal(kraft.passed, true, `Levin prefix-free grammar must satisfy Kraft <= 1, got ${ratioFormat(kraft.kraftSum)}`)
  assert.ok(kraft.programCount > 50n)

  // Test A: Long 28-step periodic branching corridor (pattern [2], NOT op 0!)
  // Blind BFS blows past the 8,000-op budget on decoy branches while Levin finds loop(op(2))
  // cleanly within the exact strict bound DL(p*) <= floor(log2(B / t_ops(p*))) - 1!
  const corridorBudget: ResourceBudget = {
    operations: 8000n,
    memoryUnits: 100_000n,
    interactions: 10_000n,
  }
  const periodic1Corridor = buildPeriodicBranchingCorridor(28, [2], 3, 8, corridorBudget)
  const bfsPeriodic1 = solveBfs(periodic1Corridor)
  const levinPeriodic1 = solveLevinEnumeration(periodic1Corridor)
  assert.equal(
    bfsPeriodic1.status,
    'unresolved',
    'Blind flat BFS must exhaust 8,000-op budget on 28-step branching decoy corridor',
  )
  assert.equal(bfsPeriodic1.unresolvedReason, 'budget_exhausted')
  assert.equal(
    levinPeriodic1.status,
    'solved',
    'Genuine phase-resumed Levin search must solve 28-step periodic corridor via loop(op(2))',
  )
  assert.equal(levinPeriodic1.stepCount, 28n)
  assert.ok(levinPeriodic1.levinTrace !== undefined)
  assert.equal(levinPeriodic1.levinTrace.programSummary, 'loop(op(2))')
  assert.equal(levinPeriodic1.levinTrace.descriptionLength, 6n)
  assert.equal(levinPeriodic1.levinTrace.phase, 12n)
  assert.equal(levinPeriodic1.levinTrace.stepQuota, 64n)
  assert.equal(levinPeriodic1.levinTrace.stepsExecuted, 28n)
  assert.equal(levinPeriodic1.levinTrace.opsExecuted, 56n)
  assert.ok(
    levinPeriodic1.levinTrace.opsExecuted <= levinPeriodic1.levinTrace.stepQuota,
    'Winning Levin VM opsExecuted must stay strictly within its AST operation stepQuota',
  )
  assert.ok(
    levinPeriodic1.levinTrace.opsExecuted <= levinPeriodic1.usage.operations,
    'Winning Levin VM opsExecuted must not exceed total tracker operations',
  )
  assert.ok(
    levinPeriodic1.usage.operations > levinPeriodic1.levinTrace.stepsExecuted,
    'Metered Levin VM must bill AST frame pops (loop/seq/repeat/macro) beyond primitive step count',
  )
  assert.ok(
    levinPeriodic1.usage.operations < bfsPeriodic1.usage.operations,
    `Levin (${levinPeriodic1.usage.operations.toString()} ops) must drastically beat blind BFS (${bfsPeriodic1.usage.operations.toString()} ops)`,
  )
  assert.equal(
    levinPeriodic1.levinTrace.maxBudgetDlAtRuntime,
    levinMaxDescriptionLength(corridorBudget.operations, levinPeriodic1.levinTrace.opsExecuted),
    'maxBudgetDlAtRuntime must be computed in consistent AST operation units (vm.opsExecuted)',
  )
  assert.ok(
    levinPeriodic1.levinTrace.descriptionLength <= levinPeriodic1.levinTrace.maxBudgetDlAtRuntime,
    'Solved Levin program must satisfy strict DL(p*) <= floor(log2(B / t_ops(p*))) - 1',
  )
  assert.equal(levinMaxDescriptionLength(100n, 50n), 0n)
  assert.equal(levinMaxDescriptionLength(99n, 50n), -1n)

  // Unit consistency check: single-symbol 1-step primitive matches tracker operations 1-to-1
  const singleStepGraph: DirectedWeightedGraph = {
    states: ['S0', 'S1'],
    edges: [{ from: 'S0', to: 'S1', action: 'step', cost: c(1n) }],
  }
  const singleStepBudget: ResourceBudget = {
    operations: 16n,
    memoryUnits: 1000n,
    interactions: 16n,
  }
  const singleStepProblem = buildGraphUniversalProblem(singleStepGraph, 'S0', 'S1', singleStepBudget)
  const levinSingleStep = solveLevinEnumeration(singleStepProblem)
  assert.equal(levinSingleStep.status, 'solved')
  assert.ok(levinSingleStep.levinTrace !== undefined)
  assert.equal(levinSingleStep.levinTrace.stepsExecuted, 1n)
  assert.equal(levinSingleStep.levinTrace.opsExecuted, 1n)
  assert.equal(
    levinSingleStep.usage.operations,
    levinSingleStep.levinTrace.opsExecuted,
    'Single-VM Levin execution must match tracker.usage.operations 1-to-1 with vm.opsExecuted',
  )
  assert.equal(
    levinSingleStep.levinTrace.maxBudgetDlAtRuntime,
    levinMaxDescriptionLength(singleStepBudget.operations, levinSingleStep.levinTrace.opsExecuted),
  )

  // Verify cyclic Levin library macros are rejected fail-closed (direct & mutual cycles)
  assert.throws(
    () =>
      solveLevinEnumeration(periodic1Corridor, {
        libraryMacros: [{ name: 'self_cycle', program: { kind: 'prim', opIndex: 3 } }],
      }),
    /Cyclic Levin library macro/i,
    'Direct self-cyclic Levin macro must throw fail-closed',
  )
  assert.throws(
    () =>
      solveLevinEnumeration(periodic1Corridor, {
        libraryMacros: [
          { name: 'mut_a', program: { kind: 'prim', opIndex: 4 } },
          { name: 'mut_b', program: { kind: 'prim', opIndex: 3 } },
        ],
      }),
    /Cyclic Levin library macro/i,
    'Mutual cyclic Levin macros must throw fail-closed',
  )

  // Verify Chair 1 MAJ-1 4-state CyclicCoordQuasimetric bypass counterexample fails closed on TropicalPotentialQuasimetric!
  const bypassStates = ['c0', 'c1', 'c2', 'b'] as const
  const bypassEdges = [
    { from: 'c0', to: 'c1', cost: c(1n) },
    { from: 'c1', to: 'c2', cost: c(1n) },
    { from: 'c2', to: 'c0', cost: c(1n) },
    { from: 'c0', to: 'b', cost: ZERO_COST },
    { from: 'b', to: 'c2', cost: ZERO_COST },
  ]
  const partialBypassCyc = new CyclicCoordQuasimetric(
    3n,
    new Map<string, bigint>([
      ['c0', 0n],
      ['c1', 1n],
      ['c2', 2n],
    ]),
  )
  const partialPot = new TropicalPotentialQuasimetric({
    states: bypassStates,
    anchorKeys: ['c0'],
    cyclicCoords: [partialBypassCyc],
  })
  const partialRelax = partialPot.relaxBellmanFixedPoint(bypassEdges)
  assert.equal(
    partialRelax.isBellmanFixedPoint,
    false,
    'Partial-domain CyclicCoordQuasimetric missing bypass state MUST fail Bellman fixed-point verification',
  )
  assert.equal(partialRelax.converged, false)
  assert.ok(partialRelax.edgeViolations > 0n)
  assert.equal(
    costEq(partialPot.distance('c0', 'b'), INF_COST),
    true,
    'distance() must NOT skip INF_COST from out-of-domain cyclic coordinate',
  )

  const badLipschitzCyc = new CyclicCoordQuasimetric(
    3n,
    new Map<string, bigint>([
      ['c0', 0n],
      ['c1', 1n],
      ['c2', 2n],
      ['b', 0n],
    ]),
  )
  const badLipPot = new TropicalPotentialQuasimetric({
    states: bypassStates,
    anchorKeys: ['c0'],
    cyclicCoords: [badLipschitzCyc],
  })
  const badLipRelax = badLipPot.relaxBellmanFixedPoint(bypassEdges)
  assert.equal(
    badLipRelax.isBellmanFixedPoint,
    false,
    'Full-domain CyclicCoordQuasimetric violating d_mod(b, c2) <= 0 MUST fail closed',
  )
  assert.equal(badLipRelax.converged, false)
  assert.ok(badLipRelax.edgeViolations > 0n)

  // Chair 1 CRIT-5 regression tests (all 3 counterexamples):
  // 1. TropicalPotentialQuasimetric.fromGraph & trainTropicalPotentialFromTrajectories MUST throw fail-closed
  //    on partial-domain OR non-1-Lipschitz CyclicCoordQuasimetric!
  assert.throws(
    () =>
      TropicalPotentialQuasimetric.fromGraph(
        { states: bypassStates, edges: bypassEdges },
        { anchorKeys: ['c0'], cyclicCoords: [partialBypassCyc] },
      ),
    /Inadmissible CyclicCoordQuasimetric/i,
    'fromGraph must throw fail-closed on partial-domain CyclicCoordQuasimetric',
  )
  assert.throws(
    () =>
      TropicalPotentialQuasimetric.fromGraph(
        { states: bypassStates, edges: bypassEdges },
        { anchorKeys: ['c0'], cyclicCoords: [badLipschitzCyc] },
      ),
    /Inadmissible CyclicCoordQuasimetric/i,
    'fromGraph must throw fail-closed on non-1-Lipschitz CyclicCoordQuasimetric',
  )
  const bypassTrajs: readonly DiscreteQuasimetricTrajectory[] = [
    {
      transitions: bypassEdges.map((e, idx) => ({
        from: e.from,
        to: e.to,
        action: `edge_${idx}`,
        cost: e.cost,
      })),
    },
  ]
  assert.throws(
    () =>
      trainTropicalPotentialFromTrajectories(bypassTrajs, {
        anchorKeys: ['c0'],
        cyclicCoords: [badLipschitzCyc],
      }),
    /Inadmissible CyclicCoordQuasimetric/i,
    'trainTropicalPotentialFromTrajectories must throw fail-closed on inadmissible CyclicCoordQuasimetric',
  )
  // 2. toLandmarkQuasimetric() MUST throw fail-closed on uncertified / violated cyclic coordinates!
  assert.throws(
    () => partialPot.toLandmarkQuasimetric(),
    /uncertified CyclicCoordQuasimetric/i,
    'toLandmarkQuasimetric must reject partial-domain uncertified CyclicCoordQuasimetric',
  )
  assert.throws(
    () => badLipPot.toLandmarkQuasimetric(),
    /uncertified CyclicCoordQuasimetric/i,
    'toLandmarkQuasimetric must reject non-1-Lipschitz uncertified CyclicCoordQuasimetric',
  )
  // Chair 1 MIN-4: unrelaxed OR truncated-sweep TropicalPotentialQuasimetric with cyclicCoords=[] MUST throw!
  const unrelaxedNoCyclicPot = new TropicalPotentialQuasimetric({
    states: ['p0', 'p1', 'p2', 'p3'],
    anchorKeys: ['p0'],
  })
  assert.throws(
    () => unrelaxedNoCyclicPot.toLandmarkQuasimetric(),
    /uncertified potentials/i,
    'Chair 1 MIN-4: toLandmarkQuasimetric must reject unrelaxed TropicalPotentialQuasimetric even when cyclicCoords=[]',
  )
  const chainEdges = [
    { from: 'p0', to: 'p1', cost: c(1n) },
    { from: 'p1', to: 'p2', cost: c(1n) },
    { from: 'p2', to: 'p3', cost: c(1n) },
  ]
  const truncRelax = unrelaxedNoCyclicPot.relaxBellmanFixedPoint(chainEdges, 1n)
  assert.equal(truncRelax.converged, false)
  assert.throws(
    () => unrelaxedNoCyclicPot.toLandmarkQuasimetric(),
    /uncertified potentials/i,
    'Chair 1 MIN-4: toLandmarkQuasimetric must reject non-convergent truncated Bellman relaxation',
  )
  const fullChainRelax = unrelaxedNoCyclicPot.relaxBellmanFixedPoint(chainEdges)
  assert.equal(fullChainRelax.converged, true)
  assert.equal(fullChainRelax.edgeViolations, 0n)
  const certifiedChainLm = unrelaxedNoCyclicPot.toLandmarkQuasimetric()
  assert.equal(costEq(certifiedChainLm.lowerBound('p0', 'p3'), c(3n)), true)
  // 3. Unseen out-of-table keys on certified cyclic TropicalPotentialQuasimetric & TropicalLandmarkQuasimetric
  //    MUST return safe admissible ZERO_COST (NEVER inadmissible INF_COST)!
  const validCycleStates = ['c0', 'c1', 'c2'] as const
  const validCycleEdges = [
    { from: 'c0', to: 'c1', cost: c(1n) },
    { from: 'c1', to: 'c2', cost: c(1n) },
    { from: 'c2', to: 'c0', cost: c(1n) },
  ]
  const validCyc = buildCyclicCoordForCycle(validCycleStates)
  const { model: certifiedCyclicPot } = TropicalPotentialQuasimetric.fromGraph(
    { states: validCycleStates, edges: validCycleEdges },
    { anchorKeys: ['c0'], cyclicCoords: [validCyc] },
  )
  const certifiedCyclicLm = certifiedCyclicPot.toLandmarkQuasimetric()
  assert.equal(
    costEq(certifiedCyclicPot.distance('c0', 'unseen_external'), ZERO_COST),
    true,
    'TropicalPotentialQuasimetric.distance must return admissible ZERO_COST on unseen out-of-table keys',
  )
  assert.equal(
    costEq(certifiedCyclicPot.distance('unseen_external', 'c2'), ZERO_COST),
    true,
    'TropicalPotentialQuasimetric.distance must return admissible ZERO_COST when source is unseen',
  )
  assert.equal(
    costEq(certifiedCyclicLm.lowerBound('c0', 'unseen_external'), ZERO_COST),
    true,
    'TropicalLandmarkQuasimetric.lowerBound must return admissible ZERO_COST on unseen out-of-table keys',
  )
  assert.equal(
    costEq(certifiedCyclicLm.lowerBound('unseen_external', 'c2'), ZERO_COST),
    true,
    'TropicalLandmarkQuasimetric.lowerBound must return admissible ZERO_COST when source is unseen',
  )
  // Chair 5 MIN-5 regression: Levin VM executeOneVmStep charges memory and fails cleanly under tight memoryUnits
  const tightMemCorridor = buildPeriodicBranchingCorridor(10, [1], 2, 4, {
    operations: 20_000n,
    memoryUnits: 12n,
    interactions: 20_000n,
  })
  const levinTightMem = solveLevinEnumeration(tightMemCorridor, { maxPhase: 16n })
  assert.equal(levinTightMem.status, 'unresolved', 'Levin VM must enforce memoryUnits inside executeOneVmStep')
  assert.equal(levinTightMem.unresolvedReason, 'budget_exhausted')

  // Test B: 2-step alternating periodic corridor (pattern [1, 2], length 20, branching 3)
  const periodic2Budget: ResourceBudget = {
    operations: 12_000n,
    memoryUnits: 200_000n,
    interactions: 40_000n,
  }
  const periodic2Corridor = buildPeriodicBranchingCorridor(20, [1, 2], 3, 8, periodic2Budget)
  const bfsPeriodic2 = solveBfs(periodic2Corridor)
  const levinPeriodic2 = solveLevinEnumeration(periodic2Corridor, { maxPhase: 18n })
  assert.equal(bfsPeriodic2.status, 'unresolved', 'Blind BFS exhausts 12,000-op budget on 20-step alternating branching corridor')
  assert.equal(levinPeriodic2.status, 'solved', 'Levin solves 2-step periodic corridor via loop(seq(op(1), op(2)))')
  assert.equal(levinPeriodic2.stepCount, 20n)
  assert.equal(levinPeriodic2.levinTrace?.programSummary, 'loop(seq(op(1), op(2)))')
  assert.equal(levinPeriodic2.levinTrace?.descriptionLength, 11n)
  assert.ok(levinPeriodic2.levinTrace !== undefined)
  assert.equal(levinPeriodic2.levinTrace.stepsExecuted, 20n)
  assert.equal(levinPeriodic2.levinTrace.opsExecuted, 40n)
  assert.ok(levinPeriodic2.levinTrace.opsExecuted <= levinPeriodic2.levinTrace.stepQuota)
  assert.ok(levinPeriodic2.levinTrace.opsExecuted <= levinPeriodic2.usage.operations)
  assert.equal(
    levinPeriodic2.levinTrace.maxBudgetDlAtRuntime,
    levinMaxDescriptionLength(periodic2Budget.operations, levinPeriodic2.levinTrace.opsExecuted),
  )

  // Test C: Bounded repeat(4, op(1)) followed by turn op(2) where loop(op(1)) overshoots
  const repeatAlcoveBudget: ResourceBudget = {
    operations: 30_000n,
    memoryUnits: 200_000n,
    interactions: 60_000n,
  }
  const repeatAlcove = buildRepeatThenTurnCorridor(4, repeatAlcoveBudget)
  const levinRepeat = solveLevinEnumeration(repeatAlcove, { maxPhase: 18n })
  assert.equal(levinRepeat.status, 'solved', 'Levin must synthesize bounded repeat(4, op(1)) + turn op(2)')
  assert.equal(levinRepeat.stepCount, 5n)
  assert.equal(levinRepeat.levinTrace?.programSummary, 'seq(repeat(4, op(1)), op(2))')
  assert.ok(levinRepeat.levinTrace !== undefined)
  assert.equal(levinRepeat.levinTrace.stepsExecuted, 5n)
  assert.ok(levinRepeat.levinTrace.opsExecuted > levinRepeat.levinTrace.stepsExecuted)
  assert.ok(levinRepeat.levinTrace.opsExecuted <= levinRepeat.levinTrace.stepQuota)
  assert.ok(levinRepeat.levinTrace.opsExecuted <= levinRepeat.usage.operations)
  assert.equal(
    levinRepeat.levinTrace.maxBudgetDlAtRuntime,
    levinMaxDescriptionLength(repeatAlcoveBudget.operations, levinRepeat.levinTrace.opsExecuted),
  )

  // Test D: Honest DL(p*) <= floor(log2(B / t(p*))) Wall + Library Macro Conditional-Complexity Bridge
  // On 3-disk Hanoi (7-step irregular sequence [1,0,2,0,0,2,1], M=3) under B=600 ops:
  // Raw Levin has no short loop and MUST honestly exhaust budget (no disguised Dijkstra cheat!).
  const hanoiLevinTight = buildHanoiProblem(3, {
    operations: 600n,
    memoryUnits: 100_000n,
    interactions: 2000n,
  })
  const rawLevinHanoi3 = solveLevinEnumeration(hanoiLevinTight, { maxBranching: 3 })
  assert.equal(
    rawLevinHanoi3.status,
    'unresolved',
    'Raw Levin without macros must honestly hit 2^{DL} wall on 7-step irregular Hanoi under 600 ops',
  )
  assert.equal(rawLevinHanoi3.unresolvedReason, 'budget_exhausted')

  // Supplying reusable Hanoi sub-macros in L drops conditional DL_L(p*) below floor(log2(B / 7))
  const hanoiLibrary: readonly LevinLibraryMacro[] = [
    {
      name: 'stack2_to_aux',
      program: {
        kind: 'seq',
        first: { kind: 'prim', opIndex: 1 },
        second: {
          kind: 'seq',
          first: { kind: 'prim', opIndex: 0 },
          second: { kind: 'prim', opIndex: 2 },
        },
      },
    },
    {
      name: 'move_base_and_restack',
      program: {
        kind: 'seq',
        first: { kind: 'repeat', count: 2n, body: { kind: 'prim', opIndex: 0 } },
        second: {
          kind: 'seq',
          first: { kind: 'prim', opIndex: 2 },
          second: { kind: 'prim', opIndex: 1 },
        },
      },
    },
  ]
  const bridgedLevinHanoi3 = solveLevinEnumeration(hanoiLevinTight, {
    maxBranching: 3,
    libraryMacros: hanoiLibrary,
  })
  assert.equal(
    bridgedLevinHanoi3.status,
    'solved',
    'Levin with library macros L lowering DL_L(p*) must solve 3-disk Hanoi within the exact same 600-op budget',
  )
  assert.equal(bridgedLevinHanoi3.stepCount, 7n)
  assert.equal(costEq(bridgedLevinHanoi3.totalCost, c(7n)), true)
  assert.ok(bridgedLevinHanoi3.levinTrace !== undefined)
  assert.equal(bridgedLevinHanoi3.levinTrace.stepsExecuted, 7n)
  assert.ok(bridgedLevinHanoi3.levinTrace.opsExecuted > bridgedLevinHanoi3.levinTrace.stepsExecuted)
  assert.ok(bridgedLevinHanoi3.levinTrace.opsExecuted <= bridgedLevinHanoi3.levinTrace.stepQuota)
  assert.ok(bridgedLevinHanoi3.levinTrace.opsExecuted <= bridgedLevinHanoi3.usage.operations)
  assert.equal(
    bridgedLevinHanoi3.levinTrace.maxBudgetDlAtRuntime,
    levinMaxDescriptionLength(hanoiLevinTight.budget.operations, bridgedLevinHanoi3.levinTrace.opsExecuted),
  )

  // =========================================================================
  // 6. Pure ExactRatio SolverScheduler Learning q(solver | featureKey)
  // =========================================================================
  const scheduler = new SolverScheduler({
    solvers: ['bfs', 'dijkstra', 'a_star', 'bidirectional', 'and_or_recursive'],
    explorationWeight: makeRatio(1n, 4n),
  })

  const hanoi4Tight = buildHanoiProblem(4, {
    operations: 55n,
    memoryUnits: 100_000n,
    interactions: 500n,
  })
  const hanoiRunners: Partial<
    Record<SolverName, (p: UniversalProblem<HanoiState, HanoiAction>) => SolverResult<HanoiState, HanoiAction>>
  > = {
    bfs: p => solveBfs(p),
    dijkstra: p => solveDijkstra(p),
    a_star: p => solveAStar(p, { heuristic: s => hanoiExactMovesToGoal(s, 2) }),
    bidirectional: p => solveBidirectional(p),
    and_or_recursive: p => solveAndOrDecomposition(p, { decomposeSingle: hanoiDecompose }),
  }
  const seenReasons: string[] = []
  for (let round = 0; round < 15; round += 1) {
    const out = scheduler.runSelected('hanoi_4_tight', hanoi4Tight, hanoiRunners)
    seenReasons.push(out.selection.reason)
  }
  assert.equal(seenReasons[0], 'explored_unseen', 'First 5 rounds must explore unseen solvers')
  assert.equal(seenReasons[5], 'ucb_empirical', 'Post-exploration rounds must use deterministic integer UCB')

  const asymRunners: Partial<
    Record<SolverName, (p: UniversalProblem<string, string>) => SolverResult<string, string>>
  > = {
    bfs: p => solveBfs(p),
    dijkstra: p => solveDijkstra(p),
    a_star: p => solveAStar(p, { heuristic: s => exactAsym.distance(s, 'G') }),
    bidirectional: p => solveBidirectional(p),
    and_or_recursive: p =>
      solveAndOrDecomposition(p, {
        decomposeSingle: (s, g) => (s === 'S' && g === 'G' ? 'B' : s === 'S' && g === 'B' ? 'A' : null),
      }),
  }
  for (let round = 0; round < 15; round += 1) {
    scheduler.runSelected('asymmetric_weighted', asymProblem, asymRunners)
  }

  const activeFive: readonly SolverName[] = ['bfs', 'dijkstra', 'a_star', 'bidirectional', 'and_or_recursive']
  const hanoiDist = scheduler.getDistribution('hanoi_4_tight', activeFive)
  let hanoiDistSum: ExactRatio = ZERO_RATIO
  for (const s of activeFive) {
    hanoiDistSum = ratioAdd(hanoiDistSum, hanoiDist[s])
  }
  assert.equal(ratioEq(hanoiDistSum, ONE_RATIO), true, `Exact rational scheduler distribution must sum to literal 1/1, got ${ratioFormat(hanoiDistSum)}`)

  const bestHanoiSolver = scheduler.bestSolver('hanoi_4_tight', activeFive)
  assert.ok(
    bestHanoiSolver === 'a_star' || bestHanoiSolver === 'and_or_recursive' || bestHanoiSolver === 'bidirectional',
    `Scheduler must prefer a successful efficient solver over failing BFS/Dijkstra, got ${bestHanoiSolver}`,
  )
  assert.equal(ratioGt(hanoiDist[bestHanoiSolver], hanoiDist.bfs), true)

  const asymDist = scheduler.getDistribution('asymmetric_weighted', activeFive)
  let asymDistSum: ExactRatio = ZERO_RATIO
  for (const s of activeFive) {
    asymDistSum = ratioAdd(asymDistSum, asymDist[s])
  }
  assert.equal(ratioEq(asymDistSum, ONE_RATIO), true)
  assert.equal(
    ratioGt(asymDist.a_star, asymDist.bfs),
    true,
    `Scheduler must prefer optimal A* (${ratioFormat(asymDist.a_star)}) over high-cost BFS (${ratioFormat(asymDist.bfs)})`,
  )

  // =========================================================================
  // 7. Live Negative-Control Mutants (Fail-Closed)
  // =========================================================================

  // Mutant 1: Corrupted transition teleports illegally -> independent verifier MUST reject
  const corruptHanoi = buildHanoiProblem(3, generousBudget, true)
  const mutant1Solvers = [
    solveBfs(corruptHanoi),
    solveDijkstra(corruptHanoi),
    solveAStar(corruptHanoi, { heuristic: () => ZERO_COST }),
    solveBeam(corruptHanoi, { beamWidth: 4n }),
    solveLevinEnumeration(corruptHanoi),
  ]
  for (const res of mutant1Solvers) {
    assert.equal(res.status, 'unresolved', `Mutant 1: ${res.solver} must reject corrupted transition`)
    assert.equal(res.unresolvedReason, 'verification_failed')
    assert.ok((res.verificationFailureReason?.length ?? 0) > 0)
  }

  // Mutant 2a & 2b: Inadmissible heuristic triggers exact DiscreteCost admissibility violations
  const trapGraph: DirectedWeightedGraph = {
    states: ['S', 'M', 'G'],
    edges: [
      { from: 'S', to: 'M', action: 'cheap_1', cost: c(1n) },
      { from: 'M', to: 'G', action: 'cheap_2', cost: c(1n) },
      { from: 'S', to: 'G', action: 'expensive_direct', cost: c(5n) },
    ],
  }
  const exactTrap = computeExactDiscreteQuasimetric(trapGraph)
  const trapProblem = buildGraphUniversalProblem(trapGraph, 'S', 'G', generousBudget)
  const badHWithOracle = solveAStar(trapProblem, {
    heuristic: s => (s === 'M' ? c(100n) : ZERO_COST),
    exactCostToGoal: s => exactTrap.distance(s, 'G'),
  })
  assert.equal(badHWithOracle.status, 'solved')
  assert.equal(costEq(badHWithOracle.totalCost, c(5n)), true)
  const mViol = badHWithOracle.admissibilityViolations?.find(v => v.stateKey === 'M')
  assert.ok(mViol !== undefined && costEq(mViol.excess, c(99n)), 'Exact admissibility excess for M must be 99')

  const badHNoOracle = solveAStar(trapProblem, {
    heuristic: s => (s === 'S' ? c(25n) : ZERO_COST),
  })
  assert.equal(badHNoOracle.status, 'solved')
  const sViol = badHNoOracle.admissibilityViolations?.find(v => v.stateKey === 'S')
  assert.ok(
    sViol !== undefined && isFiniteCost(sViol.excess) && sViol.excess.value >= 20n,
    'Path-realized admissibility violation caught without external oracle',
  )

  // Mutant 3: Tight operations, interactions, and memoryUnits budgets enforced across all 7 solvers
  const tightOpsBudget: ResourceBudget = {
    operations: 3n,
    memoryUnits: 100_000n,
    interactions: 20_000n,
  }
  const tightHanoi3 = buildHanoiProblem(3, tightOpsBudget)
  const tightResults = [
    solveBfs(tightHanoi3),
    solveDijkstra(tightHanoi3),
    solveAStar(tightHanoi3, { heuristic: s => hanoiExactMovesToGoal(s, 2) }),
    solveBidirectional(tightHanoi3),
    solveBeam(tightHanoi3, { beamWidth: 4n, heuristic: s => hanoiExactMovesToGoal(s, 2) }),
    solveAndOrDecomposition(tightHanoi3, { decomposeSingle: hanoiDecompose }),
    solveLevinEnumeration(tightHanoi3, { maxBranching: 3 }),
  ]
  for (const tightRes of tightResults) {
    assert.equal(tightRes.status, 'unresolved', `Mutant 3: ${tightRes.solver} must stop under ops=3`)
    assert.equal(tightRes.unresolvedReason, 'budget_exhausted')
    assert.equal(tightRes.budgetExhaustedBy, 'operations')
    assert.ok(tightRes.usage.operations <= tightOpsBudget.operations)
  }

  const tightMemHanoi = buildHanoiProblem(3, {
    operations: 5000n,
    memoryUnits: 15n,
    interactions: 5000n,
  })
  const memStopped = solveBfs(tightMemHanoi)
  assert.equal(memStopped.status, 'unresolved')
  assert.equal(memStopped.unresolvedReason, 'budget_exhausted')
  assert.equal(memStopped.budgetExhaustedBy, 'memoryUnits')

  const tightIntHanoi = buildHanoiProblem(3, {
    operations: 5000n,
    memoryUnits: 100_000n,
    interactions: 2n,
  })
  const intStopped = solveDijkstra(tightIntHanoi)
  assert.equal(intStopped.status, 'unresolved')
  assert.equal(intStopped.unresolvedReason, 'budget_exhausted')
  assert.equal(intStopped.budgetExhaustedBy, 'interactions')

  // Mutant 4: Unreachable goal + invalid discrete math inputs fail closed
  const unreachBfs = solveBfs(disconnectedProblem)
  assert.equal(unreachBfs.status, 'unresolved')
  assert.equal(unreachBfs.unresolvedReason, 'unreachable')
  assert.ok(unreachBfs.cyclesSkipped >= 1n)

  assert.throws(
    () =>
      computeExactDiscreteQuasimetric({
        states: ['A', 'B'],
        edges: [{ from: 'A', to: 'B', cost: { kind: 'finite', value: -1n } }],
      }),
    'Negative DiscreteCost must throw',
  )
  assert.throws(() => verifyL1ZeroCurlObstruction(2n), 'cycleLength < 3 must throw')
  assert.throws(
    () => DiscreteSuccessorMatrix.fromRationalKernel(transitionP, ONE_RATIO),
    'Discount gamma = 1/1 must throw',
  )
  assert.throws(
    () => DiscreteSuccessorMatrix.fromRationalKernel(transitionP, makeRatio(-1n, 5n)),
    'Negative gamma must throw',
  )
  assert.throws(
    () =>
      DiscreteSuccessorMatrix.fromRationalKernel(
        [
          [r(3n, 4n), r(1n, 2n)],
          [ZERO_RATIO, ONE_RATIO],
        ],
        r(1n, 2n),
      ),
    'Row sum > 1 must throw',
  )
  assert.throws(
    () => DiscreteSuccessorMatrix.computeFiniteHorizonOccupancy([[1n, -1n], [0n, 1n]], 3n),
    'Negative occupancy entry must throw',
  )

  console.log(
    `PASS quasimetric-and-portfolio` +
      ` | door d(A,B)=1 vs d(B,A)=50` +
      ` | L1_curl_C12=0 vs cyc_k=1 exact=144/144` +
      ` | tropical_admissible=100% full_exact=100/100` +
      ` | rational_SR_res=${ratioFormat(sr.maxResidual)} occ_H=0..13_exact` +
      ` | levin_periodic28=${levinPeriodic1.usage.operations.toString()}ops_vs_bfs_exhausted` +
      ` | kraft=${ratioFormat(kraft.kraftSum)}<=1` +
      ` | solvers=7/7 scheduler_sum=1/1 mutants=4/4`,
  )
}

main()
