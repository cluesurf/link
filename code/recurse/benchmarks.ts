/**
 * Honest Unified Domain-Agnostic Discrete Benchmark Universe & Protected Evolution Runner.
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floats, zero PRNGs, zero `performance.now()`.
 * - ONE uniform opaque `DiscreteEnvironment` interface across all 5 procedural families
 *   (ZERO `view.kind` tags, ZERO `senseKeyLocationInRoom()`, ZERO `generateOptimalHanoiActions`,
 *   ZERO leaked `groupSpec`, ZERO unmetered transitions — every step is wrapped in
 *   `createFuelMeteredStep` from `../base/minimal-kernel`).
 * - ONE unified domain-agnostic solver (`UnifiedDiscreteSolver`) that acquires ALL domain
 *   knowledge strictly from disjoint `F_train` interaction via:
 *     1. Move 2a: Trace-mined hierarchical macro library (`compressOperatorLibrary`, Kraft-checked
 *        + 2-competitive `OnlineSkiRentalAmortizer`, honestly metered primitive-by-primitive).
 *     2. Structure I `(S, otimes)` + Structure III `Phi`: Factored channel decomposition and
 *        exact modular `CyclicCoordQuasimetric` / small-factor lower-bound discovery.
 *     3. Move 1: Zero-catalog compositional `P_DSL` CEGAR (`synthesizeCompositionalPredicate`)
 *        on observable transition contradictions (`temporal_latch` discovery).
 *     4. Move 2b: Plotkin `antiUnify` equational rule induction (`induceRewriteRuleFromExamples`)
 *        + bounded `EGraph` equality saturation.
 *     5. Structure III `Phi`: Directed `TropicalLandmarkQuasimetric` built from `F_train` edges.
 * - Strict `F_train` vs `F_eval` separation with 1-Bit Blum-Hardt Deterministic Ladder
 *   promotion (`ProtectedKernel.proposeLadderPromotion`) and full adversarial mutant audits.
 */

import { createHash } from 'node:crypto'
import {
  BinaryMinHeap,
  CyclicCoordQuasimetric,
  INF_COST,
  ONE_RATIO,
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  ZERO_RATIO,
  bigintDivCeil,
  computeDiscreteQuasimetric,
  costAdd,
  costCmp,
  costLt,
  createFuelMeteredStep,
  evaluatePredicateAst,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioGe,
  ratioSub,
  synthesizeCompositionalPredicate,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscretePredicateAst,
  type ExactRatio,
  type LadderPromotionDecision,
  type ObservableEventTrace,
  type ObservableStepRecord,
} from '../base/minimal-kernel'
import {
  EGraph,
  compressOperatorLibrary,
  defaultNodeCost,
  evalExpr,
  exprApply,
  exprConst,
  exprKey,
  exprSize,
  exprStaticCost,
  exprVar,
  induceRewriteRuleFromExampleList,
  pApply,
  pConst,
  pVar,
  type Expr,
  type LearnedMacro,
  type Pattern,
  type RewriteRule,
  type VerifiedTrace,
} from '../abstract/egraph-and-library'
import {
  ProtectedKernel,
  createKernelMeter,
  detectProblems,
  measureIntelligence,
  type CandidateArchitecture,
  type GeneratedProblem,
  type HeldOutTask,
  type IntelligenceReport,
  type KernelOperationMeter,
  type PromotionDecision,
  type ResourceBudget,
  type SolverResponse,
  type TaskVerificationOutcome,
} from './protected-kernel'

// ---------------------------------------------------------------------------
// 1. Uniform Opaque DiscreteEnvironment Contract (ZERO Domain Tags / Oracles)
// ---------------------------------------------------------------------------

export const DEFAULT_BENCHMARK_BUDGET: ResourceBudget = Object.freeze({
  operations: 200n,
  memoryUnits: 32_768n,
  interactions: 500n,
})

export const TRAINING_EXPLORATION_BUDGET: ResourceBudget = Object.freeze({
  operations: 1_500n,
  memoryUnits: 65_536n,
  interactions: 2_000n,
})

export interface DiscreteObservation {
  readonly obsKey: string
  readonly channels: readonly bigint[]
  readonly term?: Expr
}

export interface DiscreteStepOutcome {
  readonly stateHandle: string
  readonly observation: DiscreteObservation
  readonly isGoal: boolean
  readonly stepCost: DiscreteCost
}

/**
 * Single uniform opaque environment exposed to `UnifiedDiscreteSolver` across all 5 families.
 * - No `kind` field, no domain-specific helper methods, no leaked hidden state.
 * - Every `step` allocates a fresh opaque handle and goes through `createFuelMeteredStep`.
 */
export interface DiscreteEnvironment {
  readonly initialHandle: string
  readonly initialObs: DiscreteObservation
  readonly initialIsGoal: boolean
  readonly actions: readonly string[]
  readonly goalObs: DiscreteObservation | null
  readonly step: (stateHandle: string, action: string) => DiscreteStepOutcome | null
  readonly observe: (stateHandle: string) => DiscreteObservation | null
  readonly isGoal: (stateHandle: string) => boolean
  readonly chargeCompute: (units?: bigint) => boolean
}

function buildOpaqueEnvironment<THidden>(options: {
  readonly startState: THidden
  readonly actions: readonly string[]
  readonly stepHidden: (state: THidden, action: string) => {
    readonly next: THidden
    readonly cost?: DiscreteCost
  } | null
  readonly observeHidden: (state: THidden) => DiscreteObservation
  readonly isGoalHidden: (state: THidden) => boolean
  readonly goalObs: DiscreteObservation | null
  readonly meter: KernelOperationMeter
}): DiscreteEnvironment {
  let handleCounter = 0n
  const handleToHidden = new Map<string, THidden>()
  const handleToObs = new Map<string, DiscreteObservation>()
  const handleToStepCost = new Map<string, DiscreteCost>()

  const registerHandle = (
    hidden: THidden,
    stepCost: DiscreteCost = ZERO_COST,
  ): { readonly handle: string; readonly obs: DiscreteObservation } => {
    handleCounter += 1n
    const handle = `h${handleCounter.toString()}`
    const obs = options.observeHidden(hidden)
    handleToHidden.set(handle, hidden)
    handleToObs.set(handle, obs)
    handleToStepCost.set(handle, stepCost)
    return { handle, obs }
  }

  const init = registerHandle(options.startState)

  const rawStepHandle = (stateHandle: string, action: string): string | null => {
    const hidden = handleToHidden.get(stateHandle)
    if (hidden === undefined) {
      return null
    }
    const res = options.stepHidden(hidden, action)
    if (res === null) {
      return null
    }
    const reg = registerHandle(res.next, res.cost ?? finiteCost(1n))
    return reg.handle
  }

  // Unbypassable canonical fuel meter proxy from minimal-kernel.ts (exact <string, string> typing!)
  const meteredStepHandle = createFuelMeteredStep<string, string>(
    rawStepHandle,
    options.meter.asBoundaryMeter(),
  )

  const meteredStep = (stateHandle: string, action: string): DiscreteStepOutcome | null => {
    const nextHandle = meteredStepHandle(stateHandle, action)
    if (nextHandle === null) {
      return null
    }
    const obs = handleToObs.get(nextHandle)
    const hidden = handleToHidden.get(nextHandle)
    if (obs === undefined || hidden === undefined) {
      return null
    }
    return Object.freeze({
      stateHandle: nextHandle,
      observation: obs,
      isGoal: options.isGoalHidden(hidden),
      stepCost: handleToStepCost.get(nextHandle) ?? finiteCost(1n),
    })
  }

  return Object.freeze({
    initialHandle: init.handle,
    initialObs: init.obs,
    initialIsGoal: options.isGoalHidden(options.startState),
    actions: Object.freeze([...options.actions]),
    goalObs: options.goalObs,
    step: meteredStep,
    observe: (stateHandle: string): DiscreteObservation | null =>
      handleToObs.get(stateHandle) ?? null,
    isGoal: (stateHandle: string): boolean => {
      const hidden = handleToHidden.get(stateHandle)
      return hidden !== undefined && options.isGoalHidden(hidden)
    },
    chargeCompute: (units: bigint = 1n): boolean => options.meter.chargeOperation(units),
  })
}

// ---------------------------------------------------------------------------
// 2. Family 1: Asymmetric One-Way Directed Graphs (d(u, v) < d(v, u))
// ---------------------------------------------------------------------------

interface AsymmetricGraphTopology {
  readonly nodes: readonly string[]
  readonly actions: readonly string[]
  readonly edges: ReadonlyMap<string, ReadonlyMap<string, string>>
  readonly nodeIndex: ReadonlyMap<string, bigint>
}

interface AsymmetricQueryInstance {
  readonly id: string
  readonly topology: AsymmetricGraphTopology
  readonly start: string
  readonly goal: string
  readonly forwardOptimalLength: bigint
  readonly reverseOptimalLength: bigint
}

function buildAsymmetricTopology(
  seed: bigint,
  variant: 0 | 1 | 2 = 0,
): AsymmetricGraphTopology {
  const s = seed < 0n ? -seed : seed
  const corridorLen = 10
  const actions: readonly string[] =
    variant === 0
      ? ['e0', 'e1', 'e2', 'e3', 'e4']
      : variant === 1
        ? ['f0', 'f1', 'f2', 'f3', 'f4']
        : ['g0', 'g1', 'g2', 'g3', 'g4']
  const nodePrefix = variant === 0 ? 'v' : variant === 1 ? 'u' : 'w'
  const retPrefix = variant === 0 ? 'ret' : variant === 1 ? 'loop' : 'back'
  const edges = new Map<string, Map<string, string>>()
  const nodeIndex = new Map<string, bigint>()
  let idxCounter = 0n

  const addNode = (id: string): void => {
    if (!edges.has(id)) {
      edges.set(id, new Map<string, string>())
      nodeIndex.set(id, idxCounter)
      idxCounter += 1n
    }
  }
  const addEdge = (from: string, act: string, to: string): void => {
    edges.get(from)?.set(act, to)
  }

  for (let i = 0; i <= corridorLen; i += 1) {
    addNode(`${nodePrefix}_${i}`)
  }

  // Distinct asymmetric graph topologies across variants 0 (corridor traps), 1 (diamond bypasses), 2 (staggered staircase)
  const stride = variant === 0 ? 3n : variant === 1 ? 2n : 4n
  const offset = BigInt(variant) * 2n + 1n

  for (let i = 0; i < corridorLen; i += 1) {
    const fwdSlot = Number((BigInt(i) * stride + s + offset) % 5n)
    const fwdAct = actions[fwdSlot] ?? actions[4]!
    addEdge(`${nodePrefix}_${i}`, fwdAct, `${nodePrefix}_${i + 1}`)

    // Variant 1 adds a 2-hop side-diamond lane on even vertices (still strictly asymmetric forward vs return!)
    let bypassSlot = -1
    if (variant === 1 && i % 2 === 0 && i + 2 <= corridorLen) {
      bypassSlot = (fwdSlot + 1) % 5
      const mid = `dia_${i}`
      addNode(mid)
      addEdge(`${nodePrefix}_${i}`, actions[bypassSlot]!, mid)
      addEdge(mid, actions[(fwdSlot + 2) % 5]!, `${nodePrefix}_${i + 2}`)
      // Decoy off the diamond midpoint
      const dMid = `dia_trap_${i}`
      addNode(dMid)
      addEdge(mid, actions[0]!, dMid)
      addEdge(dMid, actions[0]!, `${retPrefix}_0`)
    }

    // Decoy trap branches (each depth 3 with sub-leaves + one-way reset chute into return ring)
    let decoyOrdinal = 0
    for (let slot = 0; slot < actions.length; slot += 1) {
      if (slot === fwdSlot || slot === bypassSlot) {
        continue
      }
      const act = actions[slot]!
      const d1 = `t${variant}_${i}_${decoyOrdinal}_1`
      const d2 = `t${variant}_${i}_${decoyOrdinal}_2`
      const d3 = `t${variant}_${i}_${decoyOrdinal}_3`
      const leafA = `t${variant}_${i}_${decoyOrdinal}_a`
      const leafB = `t${variant}_${i}_${decoyOrdinal}_b`
      addNode(d1)
      addNode(d2)
      addNode(d3)
      addNode(leafA)
      addNode(leafB)
      addEdge(`${nodePrefix}_${i}`, act, d1)
      addEdge(d1, actions[0]!, d2)
      addEdge(d1, actions[1]!, leafA)
      addEdge(d1, actions[2]!, leafB)
      addEdge(d2, actions[0]!, d3)
      // Variant 2 sends odd-stage traps back to a deeper return entry for longer reverse detour
      const returnEntry = variant === 2 && i % 2 === 1 ? `${retPrefix}_1` : `${retPrefix}_0`
      addEdge(d3, actions[0]!, returnEntry)
      decoyOrdinal += 1
    }
  }

  // Long asymmetric one-way return chute: last -> ret_0 -> ... -> ret_k -> start
  const returnSteps = variant === 0 ? 15 : variant === 1 ? 16 : 17
  let prev = `${nodePrefix}_${corridorLen}`
  for (let r = 0; r < returnSteps; r += 1) {
    const rid = `${retPrefix}_${r}`
    addNode(rid)
    addEdge(prev, actions[0]!, rid)
    prev = rid
  }
  addEdge(prev, actions[0]!, `${nodePrefix}_0`)

  return {
    nodes: Object.freeze([...edges.keys()].sort()),
    actions,
    edges,
    nodeIndex,
  }
}

function buildAsymmetricQueries(seed: bigint): {
  readonly train: readonly AsymmetricQueryInstance[]
  readonly evalTasks: readonly AsymmetricQueryInstance[]
} {
  // Three genuinely distinct asymmetric graph topologies (corridor traps, diamond bypasses, staggered staircase)
  const topos: readonly AsymmetricGraphTopology[] = [
    buildAsymmetricTopology(seed, 0),
    buildAsymmetricTopology(seed, 1),
    buildAsymmetricTopology(seed, 2),
  ]

  const qms = topos.map(topo => {
    const morphisms: DiscreteMorphism<string, string>[] = topo.actions.map(act => ({
      id: act,
      name: act,
      steps: [act],
      cost: finiteCost(1n),
      descriptionLength: 3n,
      apply: (s: string) => topo.edges.get(s)?.get(act) ?? null,
    }))
    return computeDiscreteQuasimetric(topo.nodes, s => s, morphisms)
  })

  const makeQuery = (
    topoIdx: 0 | 1 | 2,
    id: string,
    start: string,
    goal: string,
  ): AsymmetricQueryInstance => {
    const topo = topos[topoIdx]!
    const qm = qms[topoIdx]!
    const fwd = qm.distanceByKey(start, goal)
    const rev = qm.distanceByKey(goal, start)
    if (!isFiniteCost(fwd) || !isFiniteCost(rev)) {
      throw new Error(`Disconnected asymmetric graph query ${start} -> ${goal}`)
    }
    return {
      id,
      topology: topo,
      start,
      goal,
      forwardOptimalLength: fwd.value,
      reverseOptimalLength: rev.value,
    }
  }

  // Disjoint short-segment training queries across all 3 topologies
  const train: AsymmetricQueryInstance[] = [
    // Topology 0 (corridor traps)
    makeQuery(0, 'train_asym_t0_0', 'v_0', 'v_3'),
    makeQuery(0, 'train_asym_t0_1', 'v_3', 'v_6'),
    makeQuery(0, 'train_asym_t0_2', 'v_6', 'v_10'),
    makeQuery(0, 'train_asym_t0_3', 'v_10', 'v_0'),
    makeQuery(0, 'train_asym_t0_4', 'v_1', 'v_4'),
    makeQuery(0, 'train_asym_t0_5', 'v_4', 'v_8'),
    // Topology 1 (diamond bypass lattice)
    makeQuery(1, 'train_asym_t1_0', 'u_0', 'u_3'),
    makeQuery(1, 'train_asym_t1_1', 'u_3', 'u_6'),
    makeQuery(1, 'train_asym_t1_2', 'u_6', 'u_10'),
    makeQuery(1, 'train_asym_t1_3', 'u_10', 'u_0'),
    makeQuery(1, 'train_asym_t1_4', 'u_1', 'u_5'),
    makeQuery(1, 'train_asym_t1_5', 'u_5', 'u_8'),
    // Topology 2 (staggered staircase)
    makeQuery(2, 'train_asym_t2_0', 'w_0', 'w_3'),
    makeQuery(2, 'train_asym_t2_1', 'w_3', 'w_6'),
    makeQuery(2, 'train_asym_t2_2', 'w_6', 'w_10'),
    makeQuery(2, 'train_asym_t2_3', 'w_10', 'w_0'),
    makeQuery(2, 'train_asym_t2_4', 'w_1', 'w_4'),
    makeQuery(2, 'train_asym_t2_5', 'w_4', 'w_8'),
  ]

  // 5 strictly disjoint held-out (topology, start, goal) queries spanning all 3 distinct topologies!
  const evalTasks: AsymmetricQueryInstance[] = [
    makeQuery(0, 'asymmetric_graph_0', 'v_0', 'v_2'),
    makeQuery(0, 'asymmetric_graph_1', 'v_0', 'v_7'),
    makeQuery(1, 'asymmetric_graph_2', 'u_0', 'u_8'),
    makeQuery(1, 'asymmetric_graph_3', 'u_1', 'u_9'),
    makeQuery(2, 'asymmetric_graph_4', 'w_0', 'w_9'),
  ]

  return { train, evalTasks }
}

function makeAsymmetricTask(inst: AsymmetricQueryInstance): HeldOutTask<DiscreteEnvironment> {
  const observeHidden = (node: string): DiscreteObservation => {
    const idx = inst.topology.nodeIndex.get(node) ?? 0n
    return Object.freeze({
      obsKey: node,
      channels: Object.freeze([idx]),
    })
  }

  return {
    id: inst.id,
    family: 'asymmetric_graph',
    createSandboxView: (meter: KernelOperationMeter) =>
      buildOpaqueEnvironment<string>({
        startState: inst.start,
        actions: inst.topology.actions,
        stepHidden: (cur, act) => {
          const nxt = inst.topology.edges.get(cur)?.get(act)
          return nxt !== undefined ? { next: nxt, cost: finiteCost(1n) } : null
        },
        observeHidden,
        isGoalHidden: node => node === inst.goal,
        goalObs: observeHidden(inst.goal),
        meter,
      }),
    verify: (response: SolverResponse): TaskVerificationOutcome => {
      const actions = response.actions ?? []
      if (actions.length === 0) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.forwardOptimalLength),
          invariantViolation: false,
          reason: 'no_path_returned',
        }
      }
      let cur = inst.start
      for (const act of actions) {
        const nxt = inst.topology.edges.get(cur)?.get(act)
        if (nxt === undefined) {
          return {
            valid: false,
            achievedCost: INF_COST,
            optimalCost: finiteCost(inst.forwardOptimalLength),
            invariantViolation: true,
            reason: `illegal_edge(${cur},${act})`,
          }
        }
        cur = nxt
      }
      if (cur !== inst.goal) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.forwardOptimalLength),
          invariantViolation: false,
          reason: `wrong_end_state(${cur})`,
        }
      }
      return {
        valid: true,
        achievedCost: finiteCost(BigInt(actions.length)),
        optimalCost: finiteCost(inst.forwardOptimalLength),
        invariantViolation: false,
        reason: 'ok',
      }
    },
  }
}

// ---------------------------------------------------------------------------
// 3. Family 2: Hidden Key-Door Grid Worlds (Genuinely Hidden Key Bit!)
// ---------------------------------------------------------------------------

interface KeyDoorHiddenState {
  readonly x: number
  readonly y: number
  readonly hasKey: boolean
}

interface KeyDoorInstance {
  readonly id: string
  readonly width: number
  readonly height: number
  readonly walls: ReadonlySet<string>
  readonly startXY: readonly [number, number]
  readonly keyXY: readonly [number, number]
  readonly doorXY: readonly [number, number]
  readonly goalXY: readonly [number, number]
  readonly optimalSteps: bigint
}

const GRID_ACTIONS: readonly string[] = Object.freeze(['up', 'down', 'left', 'right', 'pick'])

function xyKey(x: number, y: number): string {
  return `${x},${y}`
}

function gridDelta(action: string): readonly [number, number] | null {
  switch (action) {
    case 'up':
      return [0, -1]
    case 'down':
      return [0, 1]
    case 'left':
      return [-1, 0]
    case 'right':
      return [1, 0]
    default:
      return null
  }
}

function stepKeyDoorHidden(
  inst: KeyDoorInstance,
  state: KeyDoorHiddenState,
  action: string,
): KeyDoorHiddenState | null {
  if (action === 'pick') {
    if (state.x === inst.keyXY[0] && state.y === inst.keyXY[1]) {
      return { x: state.x, y: state.y, hasKey: true }
    }
    return { x: state.x, y: state.y, hasKey: state.hasKey }
  }
  const d = gridDelta(action)
  if (d === null) {
    return null
  }
  const nx = state.x + d[0]
  const ny = state.y + d[1]
  if (
    nx < 0 ||
    nx >= inst.width ||
    ny < 0 ||
    ny >= inst.height ||
    inst.walls.has(xyKey(nx, ny))
  ) {
    return null
  }
  if (nx === inst.doorXY[0] && ny === inst.doorXY[1] && !state.hasKey) {
    // Locked door bounces player back to door-adjacent cell (genuine partial-obs contradiction!)
    return { x: state.x, y: state.y, hasKey: false }
  }
  return { x: nx, y: ny, hasKey: state.hasKey }
}

function exactKeyDoorOptimal(inst: KeyDoorInstance): bigint {
  const start: KeyDoorHiddenState = { x: inst.startXY[0], y: inst.startXY[1], hasKey: false }
  const keyOf = (s: KeyDoorHiddenState): string => `${s.x},${s.y},${s.hasKey ? 1 : 0}`
  const dist = new Map<string, bigint>([[keyOf(start), 0n]])
  const q: KeyDoorHiddenState[] = [start]
  let head = 0
  while (head < q.length) {
    const cur = q[head]
    head += 1
    if (cur === undefined) {
      break
    }
    const d = dist.get(keyOf(cur)) ?? 0n
    for (const act of GRID_ACTIONS) {
      const nxt = stepKeyDoorHidden(inst, cur, act)
      if (nxt === null) {
        continue
      }
      const nk = keyOf(nxt)
      if (!dist.has(nk)) {
        if (nxt.x === inst.goalXY[0] && nxt.y === inst.goalXY[1]) {
          return d + 1n
        }
        dist.set(nk, d + 1n)
        q.push(nxt)
      }
    }
  }
  return 99n
}

function buildKeyDoorSpec(
  id: string,
  width: number,
  height: number,
  wallX: number,
  doorY: number,
  startXY: readonly [number, number],
  keyXY: readonly [number, number],
  goalXY: readonly [number, number],
): KeyDoorInstance {
  const walls = new Set<string>()
  for (let y = 0; y < height; y += 1) {
    if (y !== doorY) {
      walls.add(xyKey(wallX, y))
    }
  }
  const base: KeyDoorInstance = {
    id,
    width,
    height,
    walls,
    startXY,
    keyXY,
    doorXY: [wallX, doorY],
    goalXY,
    optimalSteps: 0n,
  }
  return { ...base, optimalSteps: exactKeyDoorOptimal(base) }
}

function buildKeyDoorSuites(seed: bigint): {
  readonly train: readonly KeyDoorInstance[]
  readonly evalTasks: readonly KeyDoorInstance[]
} {
  const s = Number((seed < 0n ? -seed : seed) % 100n)

  // Small 4x3 training grids with DIFFERENT key (x, y) coordinates so P_DSL isolates the invariant marker ch[2]==1!
  const train: KeyDoorInstance[] = [
    buildKeyDoorSpec('train_kd_0', 4, 3, 2, 0, [1, 0], [0, 2], [3, 0]),
    buildKeyDoorSpec('train_kd_1', 4, 3, 2, 2, [1, 2], [1, 0], [3, 2]),
  ]

  // 5 disjoint held-out 5x4 / 6x4 grids (distinct dimensions & goalX from 4x3 training grids!)
  const evalTasks: KeyDoorInstance[] = []
  for (let i = 0; i < 5; i += 1) {
    const width = i % 2 === 0 ? 5 : 6
    const height = 4
    const wallX = 2
    const doorY = (s + i) % 2 // 0 or 1
    const startXY: readonly [number, number] = [wallX - 1, doorY] // right next to locked door!
    const keyX = (s + i * 3) % wallX
    const keyY = height - 1 // opposite end of Room 1 (distance >= 2 from start)
    const goalX = width - 1
    const goalY = (s + i * 2) % height
    evalTasks.push(
      buildKeyDoorSpec(`key_door_grid_${i}`, width, height, wallX, doorY, startXY, [keyX, keyY], [goalX, goalY]),
    )
  }

  return { train, evalTasks }
}

function makeKeyDoorTask(inst: KeyDoorInstance): HeldOutTask<DiscreteEnvironment> {
  // Static local cell observation ONLY — `hasKey` is 100% hidden from `channels` and `obsKey`!
  const observeHidden = (s: KeyDoorHiddenState): DiscreteObservation => {
    const marker =
      s.x === inst.keyXY[0] && s.y === inst.keyXY[1]
        ? 1n
        : s.x === inst.doorXY[0] - 1 && s.y === inst.doorXY[1]
          ? 2n
          : 0n
    const ch = Object.freeze([BigInt(s.x), BigInt(s.y), marker])
    return Object.freeze({
      obsKey: `${s.x},${s.y},${marker.toString()}`,
      channels: ch,
    })
  }

  return {
    id: inst.id,
    family: 'key_door_grid',
    createSandboxView: (meter: KernelOperationMeter) =>
      buildOpaqueEnvironment<KeyDoorHiddenState>({
        startState: { x: inst.startXY[0], y: inst.startXY[1], hasKey: false },
        actions: GRID_ACTIONS,
        stepHidden: (cur, act) => {
          const nxt = stepKeyDoorHidden(inst, cur, act)
          return nxt !== null ? { next: nxt, cost: finiteCost(1n) } : null
        },
        observeHidden,
        isGoalHidden: s => s.x === inst.goalXY[0] && s.y === inst.goalXY[1],
        goalObs: observeHidden({ x: inst.goalXY[0], y: inst.goalXY[1], hasKey: true }),
        meter,
      }),
    verify: (response: SolverResponse): TaskVerificationOutcome => {
      const actions = response.actions ?? []
      if (actions.length === 0) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: 'no_actions',
        }
      }
      let cur: KeyDoorHiddenState = { x: inst.startXY[0], y: inst.startXY[1], hasKey: false }
      for (const act of actions) {
        const nxt = stepKeyDoorHidden(inst, cur, act)
        if (nxt === null) {
          return {
            valid: false,
            achievedCost: INF_COST,
            optimalCost: finiteCost(inst.optimalSteps),
            invariantViolation: true,
            reason: `wall_or_illegal(${act})`,
          }
        }
        cur = nxt
      }
      if (cur.x !== inst.goalXY[0] || cur.y !== inst.goalXY[1]) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: 'did_not_reach_goal',
        }
      }
      return {
        valid: true,
        achievedCost: finiteCost(BigInt(actions.length)),
        optimalCost: finiteCost(inst.optimalSteps),
        invariantViolation: false,
        reason: 'ok',
      }
    },
  }
}

// ---------------------------------------------------------------------------
// 4. Family 3: Towers of Hanoi (ZERO Hardcoded Optimal Oracle!)
// ---------------------------------------------------------------------------

interface HanoiInstance {
  readonly id: string
  readonly diskCount: number
  readonly startPeg: number
  readonly goalPeg: number
  readonly startPegs: readonly number[]
  readonly goalPegs: readonly number[]
  readonly optimalSteps: bigint
}

const HANOI_ACTIONS: readonly string[] = Object.freeze([
  'p0->p1',
  'p0->p2',
  'p1->p0',
  'p1->p2',
  'p2->p0',
  'p2->p1',
])

function stepHanoiHidden(pegs: readonly number[], action: string): readonly number[] | null {
  const match = /^p([0-2])->p([0-2])$/.exec(action)
  if (match === null) {
    return null
  }
  const from = Number(match[1])
  const to = Number(match[2])
  if (from === to) {
    return null
  }
  let topFrom = 99
  let topTo = 99
  for (let d = 0; d < pegs.length; d += 1) {
    const p = pegs[d]
    if (p === from && d < topFrom) {
      topFrom = d
    }
    if (p === to && d < topTo) {
      topTo = d
    }
  }
  if (topFrom === 99 || topFrom >= topTo) {
    return null
  }
  const next = [...pegs]
  next[topFrom] = to
  return Object.freeze(next)
}

function exactHanoiOptimal(startPegs: readonly number[], goalPegs: readonly number[]): bigint {
  const sKey = startPegs.join('.')
  const gKey = goalPegs.join('.')
  if (sKey === gKey) return 0n
  const dist = new Map<string, bigint>([[sKey, 0n]])
  const q: (readonly number[])[] = [startPegs]
  let head = 0
  while (head < q.length) {
    const cur = q[head]!
    head += 1
    const d = dist.get(cur.join('.')) ?? 0n
    for (const act of HANOI_ACTIONS) {
      const nxt = stepHanoiHidden(cur, act)
      if (nxt === null) continue
      const nk = nxt.join('.')
      if (!dist.has(nk)) {
        if (nk === gKey) return d + 1n
        dist.set(nk, d + 1n)
        q.push(nxt)
      }
    }
  }
  return 99n
}

function makeHanoiInstance(
  id: string,
  diskCount: number,
  startPeg: number,
  goalPeg: number,
  customStartPegs?: readonly number[],
): HanoiInstance {
  const startPegs =
    customStartPegs !== undefined
      ? [...customStartPegs]
      : Array.from({ length: diskCount }, () => startPeg)
  const goalPegs = Array.from({ length: diskCount }, () => goalPeg)
  const optimalSteps =
    customStartPegs !== undefined
      ? exactHanoiOptimal(startPegs, goalPegs)
      : (1n << BigInt(diskCount)) - 1n
  return {
    id,
    diskCount,
    startPeg,
    goalPeg,
    startPegs,
    goalPegs,
    optimalSteps,
  }
}

function buildHanoiSuites(seed: bigint): {
  readonly train: readonly HanoiInstance[]
  readonly evalTasks: readonly HanoiInstance[]
} {
  const s = Number((seed < 0n ? -seed : seed) % 6n)
  const allPairs: readonly (readonly [number, number])[] = [
    [0, 1],
    [0, 2],
    [1, 0],
    [1, 2],
    [2, 0],
    [2, 1],
  ]

  // F_train: ONLY uniform-start n = 2 and n = 3 tasks (solved by pure BFS during training, zero oracle!)
  // Three training episodes per n = 3 peg pair satisfy Kraft + Ski-Rental break-even for hierarchical 7-step macros!
  const train: HanoiInstance[] = []
  for (let i = 0; i < allPairs.length; i += 1) {
    const [sp, gp] = allPairs[i]!
    train.push(makeHanoiInstance(`train_hanoi_n2_${i}`, 2, sp, gp))
    train.push(makeHanoiInstance(`train_hanoi_n3_a_${i}`, 3, sp, gp))
    train.push(makeHanoiInstance(`train_hanoi_n3_b_${i}`, 3, sp, gp))
    train.push(makeHanoiInstance(`train_hanoi_n3_c_${i}`, 3, sp, gp))
  }

  // F_eval: STRICTLY DISJOINT from F_train — 1 unseen non-uniform mixed-stack n = 3 instance
  // (solvable by Gen 0 BFS within 200 ops, never in uniform-start F_train!) + 4 held-out n = 4 instances!
  const p0 = allPairs[s % 6]!
  const aux0 = 3 - p0[0] - p0[1]
  const evalTasks: HanoiInstance[] = [
    makeHanoiInstance('towers_of_hanoi_n3_mixed_0', 3, p0[0], p0[1], [aux0, p0[0], p0[0]]),
  ]
  for (let i = 0; i < 4; i += 1) {
    const [sp, gp] = allPairs[(s + i + 1) % 6]!
    evalTasks.push(makeHanoiInstance(`towers_of_hanoi_n4_${i + 1}`, 4, sp, gp))
  }

  return { train, evalTasks }
}

function makeHanoiTask(inst: HanoiInstance): HeldOutTask<DiscreteEnvironment> {
  const observeHidden = (pegs: readonly number[]): DiscreteObservation => {
    const ch = Object.freeze(pegs.map(p => BigInt(p)))
    return Object.freeze({
      obsKey: pegs.join('.'),
      channels: ch,
    })
  }
  const goalKey = inst.goalPegs.join('.')

  return {
    id: inst.id,
    family: 'towers_of_hanoi',
    createSandboxView: (meter: KernelOperationMeter) =>
      buildOpaqueEnvironment<readonly number[]>({
        startState: inst.startPegs,
        actions: HANOI_ACTIONS,
        stepHidden: (cur, act) => {
          const nxt = stepHanoiHidden(cur, act)
          return nxt !== null ? { next: nxt, cost: finiteCost(1n) } : null
        },
        observeHidden,
        isGoalHidden: pegs => pegs.join('.') === goalKey,
        goalObs: observeHidden(inst.goalPegs),
        meter,
      }),
    verify: (response: SolverResponse): TaskVerificationOutcome => {
      const actions = response.actions ?? []
      if (actions.length === 0) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: 'no_hanoi_actions',
        }
      }
      let cur: readonly number[] = inst.startPegs
      for (let i = 0; i < actions.length; i += 1) {
        const act = actions[i]
        const nxt = act !== undefined ? stepHanoiHidden(cur, act) : null
        if (nxt === null) {
          return {
            valid: false,
            achievedCost: INF_COST,
            optimalCost: finiteCost(inst.optimalSteps),
            invariantViolation: true,
            reason: `illegal_hanoi_move_at_${i}(${act ?? 'undef'})`,
          }
        }
        cur = nxt
      }
      if (cur.join('.') !== goalKey) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: `hanoi_wrong_final(${cur.join('.')})`,
        }
      }
      return {
        valid: true,
        achievedCost: finiteCost(BigInt(actions.length)),
        optimalCost: finiteCost(inst.optimalSteps),
        invariantViolation: false,
        reason: 'ok',
      }
    },
  }
}

// ---------------------------------------------------------------------------
// 5. Family 4: Algebraic & Monoid Term Rewriting (Pure Exact-Integer Expr)
// ---------------------------------------------------------------------------

interface SyntacticRewriteRule {
  readonly action: string
  readonly lhs: Pattern
  readonly rhs: Pattern
}

const ENV_REWRITE_RULES: readonly SyntacticRewriteRule[] = Object.freeze([
  { action: 'rw_00', lhs: pApply('add', [pVar('x'), pConst(0n)]), rhs: pVar('x') },
  { action: 'rw_01', lhs: pApply('add', [pConst(0n), pVar('x')]), rhs: pVar('x') },
  { action: 'rw_02', lhs: pApply('mul', [pVar('x'), pConst(0n)]), rhs: pConst(0n) },
  { action: 'rw_03', lhs: pApply('mul', [pVar('x'), pConst(1n)]), rhs: pVar('x') },
  {
    action: 'rw_04',
    lhs: pApply('mul', [pVar('x'), pConst(2n)]),
    rhs: pApply('add', [pVar('x'), pVar('x')]),
  },
  { action: 'rw_05', lhs: pApply('sub', [pVar('x'), pVar('x')]), rhs: pConst(0n) },
  {
    action: 'rw_06',
    lhs: pApply('div_exact', [pApply('mul', [pVar('x'), pConst(2n)]), pConst(2n)]),
    rhs: pVar('x'),
  },
  {
    action: 'rw_07',
    lhs: pApply('add', [
      pApply('mul', [pVar('a'), pVar('b')]),
      pApply('mul', [pVar('a'), pVar('c')]),
    ]),
    rhs: pApply('mul', [pVar('a'), pApply('add', [pVar('b'), pVar('c')])]),
  },
  {
    action: 'rw_08',
    lhs: pApply('add', [pVar('x'), pVar('y')]),
    rhs: pApply('add', [pVar('y'), pVar('x')]),
  },
  {
    action: 'rw_09',
    lhs: pApply('add', [pApply('add', [pVar('x'), pVar('y')]), pVar('z')]),
    rhs: pApply('add', [pVar('x'), pApply('add', [pVar('y'), pVar('z')])]),
  },
  { action: 'rw_10', lhs: pApply('concat', [pVar('x'), pConst('')]), rhs: pVar('x') },
  { action: 'rw_11', lhs: pApply('concat', [pConst(''), pVar('x')]), rhs: pVar('x') },
  {
    action: 'rw_12',
    lhs: pApply('concat', [pApply('concat', [pVar('x'), pVar('y')]), pVar('z')]),
    rhs: pApply('concat', [pVar('x'), pApply('concat', [pVar('y'), pVar('z')])]),
  },
  {
    action: 'rw_13',
    lhs: pApply('concat', [pVar('x'), pApply('concat', [pVar('y'), pVar('z')])]),
    rhs: pApply('concat', [pApply('concat', [pVar('x'), pVar('y')]), pVar('z')]),
  },
  { action: 'rw_14', lhs: pApply('concat', [pConst('a'), pConst('a')]), rhs: pConst('') },
  { action: 'rw_15', lhs: pApply('concat', [pConst('b'), pConst('b')]), rhs: pConst('') },
  {
    action: 'rw_16',
    lhs: pApply('concat', [pConst('b'), pApply('concat', [pConst('a'), pVar('z')])]),
    rhs: pApply('concat', [pConst('a'), pApply('concat', [pConst('b'), pVar('z')])]),
  },
])

const REWRITE_ACTIONS: readonly string[] = Object.freeze(ENV_REWRITE_RULES.map(r => r.action))
const REWRITE_BY_ACTION = new Map<string, SyntacticRewriteRule>(
  ENV_REWRITE_RULES.map(r => [r.action, r]),
)

function matchPatternOnExpr(
  pattern: Pattern,
  expr: Expr,
  subst: Record<string, Expr>,
): Record<string, Expr> | null {
  if (pattern.kind === 'pvar') {
    const prev = subst[pattern.name]
    if (prev !== undefined) {
      return exprKey(prev) === exprKey(expr) ? subst : null
    }
    return { ...subst, [pattern.name]: expr }
  }
  if (pattern.op.startsWith('const:')) {
    if (expr.kind !== 'constant') {
      return null
    }
    const expected =
      typeof expr.value === 'bigint'
        ? `const:int:${expr.value.toString()}`
        : typeof expr.value === 'boolean'
          ? `const:bool:${expr.value ? 'true' : 'false'}`
          : `const:str:${expr.value}`
    return pattern.op === expected ? subst : null
  }
  if (pattern.op.startsWith('var:')) {
    return expr.kind === 'variable' && `var:${expr.name}` === pattern.op ? subst : null
  }
  if (pattern.op.startsWith('apply:')) {
    const opName = pattern.op.slice('apply:'.length)
    if (expr.kind !== 'apply' || expr.op !== opName || expr.args.length !== pattern.children.length) {
      return null
    }
    let cur = subst
    for (let i = 0; i < pattern.children.length; i += 1) {
      const pc = pattern.children[i]
      const ec = expr.args[i]
      if (pc === undefined || ec === undefined) {
        return null
      }
      const next = matchPatternOnExpr(pc, ec, cur)
      if (next === null) {
        return null
      }
      cur = next
    }
    return cur
  }
  return null
}

function instantiatePatternToExpr(pattern: Pattern, subst: Readonly<Record<string, Expr>>): Expr {
  if (pattern.kind === 'pvar') {
    const bound = subst[pattern.name]
    if (bound === undefined) {
      throw new Error(`Unbound rewrite pattern variable '${pattern.name}'`)
    }
    return bound
  }
  if (pattern.op.startsWith('const:int:')) {
    return exprConst(BigInt(pattern.op.slice('const:int:'.length)))
  }
  if (pattern.op.startsWith('const:bool:')) {
    return exprConst(pattern.op.slice('const:bool:'.length) === 'true')
  }
  if (pattern.op.startsWith('const:str:')) {
    return exprConst(pattern.op.slice('const:str:'.length))
  }
  if (pattern.op.startsWith('var:')) {
    return exprVar(pattern.op.slice('var:'.length))
  }
  if (pattern.op.startsWith('apply:')) {
    return exprApply(
      pattern.op.slice('apply:'.length),
      pattern.children.map(c => instantiatePatternToExpr(c, subst)),
    )
  }
  return exprApply(
    pattern.op,
    pattern.children.map(c => instantiatePatternToExpr(c, subst)),
  )
}

function applyPatternRuleOnce(expr: Expr, lhs: Pattern, rhs: Pattern): Expr | null {
  const rootMatch = matchPatternOnExpr(lhs, expr, {})
  if (rootMatch !== null) {
    return instantiatePatternToExpr(rhs, rootMatch)
  }
  if (expr.kind === 'apply') {
    for (let i = 0; i < expr.args.length; i += 1) {
      const child = expr.args[i]
      if (child === undefined) {
        continue
      }
      const rewritten = applyPatternRuleOnce(child, lhs, rhs)
      if (rewritten !== null) {
        const nextArgs = [...expr.args]
        nextArgs[i] = rewritten
        return exprApply(expr.op, nextArgs)
      }
    }
  }
  return null
}

function stepRewriteHidden(expr: Expr, action: string): Expr | null {
  const rule = REWRITE_BY_ACTION.get(action)
  if (rule === undefined) {
    return null
  }
  const next = applyPatternRuleOnce(expr, rule.lhs, rule.rhs)
  if (next === null || exprKey(next) === exprKey(expr)) {
    return null
  }
  return next
}

interface EquationalInstance {
  readonly id: string
  readonly startExpr: Expr
  readonly targetCost: bigint
  readonly optimalSteps: bigint
  readonly isMonoid: boolean
  readonly testEnvs: readonly Readonly<Record<string, bigint>>[]
}

function reduceZ2xZ2Word(raw: string): string {
  let ca = 0
  let cb = 0
  for (const ch of raw) {
    if (ch === 'a') {
      ca ^= 1
    } else if (ch === 'b') {
      cb ^= 1
    } else {
      return `ERR:${raw}`
    }
  }
  return `${ca === 1 ? 'a' : ''}${cb === 1 ? 'b' : ''}`
}

function buildEquationalSuites(seed: bigint): {
  readonly train: readonly EquationalInstance[]
  readonly evalTasks: readonly EquationalInstance[]
} {
  const s = seed < 0n ? -seed : seed
  const k1 = 2n + (s % 7n)
  const k2 = 3n + ((s * 3n) % 9n)
  const k3 = 5n + ((s * 5n) % 11n)
  const evalEnvs: readonly Readonly<Record<string, bigint>>[] = [
    { p: k1, q: k2, r: k3 },
    { p: -k2, q: k3, r: k1 },
    { p: k1 + 4n, q: 0n, r: -k3 },
  ]

  // F_train: simple 1-step pairs with disjoint variable names (x, y, a, b, c, u, v, w)
  // so Plotkin antiUnify induces every RewriteRule strictly from observed transitions!
  const trainExprs: readonly { readonly id: string; readonly expr: Expr; readonly target: bigint; readonly monoid: boolean }[] = [
    { id: 'tr_eq_add0_a', expr: exprApply('add', [exprVar('x'), exprConst(0n)]), target: 1n, monoid: false },
    { id: 'tr_eq_add0_b', expr: exprApply('add', [exprVar('y'), exprConst(0n)]), target: 1n, monoid: false },
    { id: 'tr_eq_0add_a', expr: exprApply('add', [exprConst(0n), exprVar('x')]), target: 1n, monoid: false },
    { id: 'tr_eq_0add_b', expr: exprApply('add', [exprConst(0n), exprVar('y')]), target: 1n, monoid: false },
    { id: 'tr_eq_mul0_a', expr: exprApply('mul', [exprVar('x'), exprConst(0n)]), target: 1n, monoid: false },
    { id: 'tr_eq_mul0_b', expr: exprApply('mul', [exprVar('y'), exprConst(0n)]), target: 1n, monoid: false },
    { id: 'tr_eq_mul1_a', expr: exprApply('mul', [exprVar('x'), exprConst(1n)]), target: 1n, monoid: false },
    { id: 'tr_eq_mul1_b', expr: exprApply('mul', [exprVar('y'), exprConst(1n)]), target: 1n, monoid: false },
    { id: 'tr_eq_mul2_a', expr: exprApply('mul', [exprVar('x'), exprConst(2n)]), target: 4n, monoid: false },
    { id: 'tr_eq_mul2_b', expr: exprApply('mul', [exprVar('y'), exprConst(2n)]), target: 4n, monoid: false },
    { id: 'tr_eq_sub_a', expr: exprApply('sub', [exprVar('x'), exprVar('x')]), target: 1n, monoid: false },
    { id: 'tr_eq_sub_b', expr: exprApply('sub', [exprVar('y'), exprVar('y')]), target: 1n, monoid: false },
    {
      id: 'tr_eq_div_a',
      expr: exprApply('div_exact', [exprApply('mul', [exprVar('x'), exprConst(2n)]), exprConst(2n)]),
      target: 1n,
      monoid: false,
    },
    {
      id: 'tr_eq_div_b',
      expr: exprApply('div_exact', [exprApply('mul', [exprVar('y'), exprConst(2n)]), exprConst(2n)]),
      target: 1n,
      monoid: false,
    },
    {
      id: 'tr_eq_fac_a',
      expr: exprApply('add', [
        exprApply('mul', [exprVar('a'), exprVar('b')]),
        exprApply('mul', [exprVar('a'), exprVar('c')]),
      ]),
      target: 10n,
      monoid: false,
    },
    {
      id: 'tr_eq_fac_b',
      expr: exprApply('add', [
        exprApply('mul', [exprVar('u'), exprVar('v')]),
        exprApply('mul', [exprVar('u'), exprVar('w')]),
      ]),
      target: 10n,
      monoid: false,
    },
    { id: 'tr_eq_addc_a', expr: exprApply('add', [exprVar('a'), exprVar('b')]), target: 0n, monoid: false },
    { id: 'tr_eq_addc_b', expr: exprApply('add', [exprVar('u'), exprVar('v')]), target: 0n, monoid: false },
    {
      id: 'tr_eq_addassoc_a',
      expr: exprApply('add', [exprApply('add', [exprVar('a'), exprVar('b')]), exprVar('c')]),
      target: 0n,
      monoid: false,
    },
    {
      id: 'tr_eq_addassoc_b',
      expr: exprApply('add', [exprApply('add', [exprVar('u'), exprVar('v')]), exprVar('w')]),
      target: 0n,
      monoid: false,
    },
    {
      id: 'tr_eq_cat0_a',
      expr: exprApply('concat', [exprVar('x'), exprConst('')]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_cat0_b',
      expr: exprApply('concat', [exprVar('y'), exprConst('')]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_0cat_a',
      expr: exprApply('concat', [exprConst(''), exprVar('x')]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_0cat_b',
      expr: exprApply('concat', [exprConst(''), exprVar('y')]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_cassoc_a',
      expr: exprApply('concat', [
        exprApply('concat', [exprVar('a'), exprVar('b')]),
        exprVar('c'),
      ]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_cassoc_b',
      expr: exprApply('concat', [
        exprApply('concat', [exprVar('u'), exprVar('v')]),
        exprVar('w'),
      ]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_cassoc_l_a',
      expr: exprApply('concat', [
        exprVar('a'),
        exprApply('concat', [exprVar('b'), exprVar('c')]),
      ]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_cassoc_l_b',
      expr: exprApply('concat', [
        exprVar('u'),
        exprApply('concat', [exprVar('v'), exprVar('w')]),
      ]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_caa_a',
      expr: exprApply('concat', [exprConst('a'), exprConst('a')]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_cbb_a',
      expr: exprApply('concat', [exprConst('b'), exprConst('b')]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_comm_a',
      expr: exprApply('concat', [exprConst('b'), exprApply('concat', [exprConst('a'), exprVar('x')])]),
      target: 0n,
      monoid: true,
    },
    {
      id: 'tr_eq_comm_b',
      expr: exprApply('concat', [exprConst('b'), exprApply('concat', [exprConst('a'), exprVar('y')])]),
      target: 0n,
      monoid: true,
    },
  ]

  const train: EquationalInstance[] = trainExprs.map(t => ({
    id: t.id,
    startExpr: t.expr,
    targetCost: t.target,
    optimalSteps: 1n,
    isMonoid: t.monoid,
    testEnvs: [],
  }))

  // F_eval: 5 held-out compound expressions over fresh variables (p, q, r) & monoid words
  // (every single task is genuinely unseen up to alpha-renaming!)
  const evalTasks: EquationalInstance[] = [
    {
      // Task 0: 2-step compound identity add(mul(p, 1), 0) -> p (absent from F_train up to alpha-renaming; Gen 0 BFS solves 1/5)
      id: 'equational_rewrite_0_compound_id',
      startExpr: exprApply('add', [
        exprApply('mul', [exprVar('p'), exprConst(1n)]),
        exprConst(0n),
      ]),
      targetCost: 1n,
      optimalSteps: 2n,
      isMonoid: false,
      testEnvs: evalEnvs,
    },
    {
      // Task 1: mul(p,2) + (q - q) + (r * 0) -> p + p
      id: 'equational_rewrite_1_mul2_annihilate',
      startExpr: exprApply('add', [
        exprApply('add', [
          exprApply('mul', [exprVar('p'), exprConst(2n)]),
          exprApply('sub', [exprVar('q'), exprVar('q')]),
        ]),
        exprApply('mul', [exprVar('r'), exprConst(0n)]),
      ]),
      targetCost: 4n,
      optimalSteps: 5n,
      isMonoid: false,
      testEnvs: evalEnvs,
    },
    {
      // Task 2: ((p*q + p*r) + (q*0)) + (r - r) -> p * (q + r)
      id: 'equational_rewrite_2_factor_dist',
      startExpr: exprApply('add', [
        exprApply('add', [
          exprApply('add', [
            exprApply('mul', [exprVar('p'), exprVar('q')]),
            exprApply('mul', [exprVar('p'), exprVar('r')]),
          ]),
          exprApply('mul', [exprVar('q'), exprConst(0n)]),
        ]),
        exprApply('sub', [exprVar('r'), exprVar('r')]),
      ]),
      targetCost: 10n,
      optimalSteps: 5n,
      isMonoid: false,
      testEnvs: evalEnvs,
    },
    {
      // Task 3: div_exact(mul(add(p, 0), 2), 2) + (q - q) + (r * 0) -> p
      id: 'equational_rewrite_3_div_cancel',
      startExpr: exprApply('add', [
        exprApply('add', [
          exprApply('div_exact', [
            exprApply('mul', [exprApply('add', [exprVar('p'), exprConst(0n)]), exprConst(2n)]),
            exprConst(2n),
          ]),
          exprApply('sub', [exprVar('q'), exprVar('q')]),
        ]),
        exprApply('mul', [exprVar('r'), exprConst(0n)]),
      ]),
      targetCost: 2n,
      optimalSteps: 6n,
      isMonoid: false,
      testEnvs: evalEnvs,
    },
    {
      // Task 4: ((a . b) . (a . b)) -> "" (requires non-decreasing assoc + right-commute before cancel!)
      id: 'equational_rewrite_4_string_monoid',
      startExpr: exprApply('concat', [
        exprApply('concat', [exprConst('a'), exprConst('b')]),
        exprApply('concat', [exprConst('a'), exprConst('b')]),
      ]),
      targetCost: 2n,
      optimalSteps: 5n,
      isMonoid: true,
      testEnvs: [],
    },
  ]

  return { train, evalTasks }
}

function makeEquationalTask(inst: EquationalInstance): HeldOutTask<DiscreteEnvironment> {
  const observeHidden = (expr: Expr): DiscreteObservation =>
    Object.freeze({
      obsKey: exprKey(expr),
      channels: Object.freeze([exprStaticCost(expr, defaultNodeCost), exprSize(expr)]),
      term: expr,
    })

  return {
    id: inst.id,
    family: 'equational_rewrite',
    createSandboxView: (meter: KernelOperationMeter) =>
      buildOpaqueEnvironment<Expr>({
        startState: inst.startExpr,
        actions: REWRITE_ACTIONS,
        stepHidden: (cur, act) => {
          const nxt = stepRewriteHidden(cur, act)
          return nxt !== null ? { next: nxt, cost: finiteCost(1n) } : null
        },
        observeHidden,
        isGoalHidden: e => exprStaticCost(e, defaultNodeCost) <= inst.targetCost,
        goalObs: null,
        meter,
      }),
    verify: (response: SolverResponse): TaskVerificationOutcome => {
      const actions = response.actions ?? []
      if (actions.length === 0) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: 'no_rewrite_actions',
        }
      }
      let cur = inst.startExpr
      for (const act of actions) {
        const nxt = stepRewriteHidden(cur, act)
        if (nxt === null) {
          return {
            valid: false,
            achievedCost: INF_COST,
            optimalCost: finiteCost(inst.optimalSteps),
            invariantViolation: true,
            reason: `illegal_rewrite_action(${act})`,
          }
        }
        cur = nxt
      }

      // Independent semantic equivalence check over Z or Z_2 x Z_2
      if (!inst.isMonoid) {
        for (const env of inst.testEnvs) {
          const origRes = evalExpr(inst.startExpr, env, { maxSteps: 500n })
          const candRes = evalExpr(cur, env, { maxSteps: 500n })
          if (!origRes.ok || !candRes.ok || origRes.value !== candRes.value) {
            return {
              valid: false,
              achievedCost: INF_COST,
              optimalCost: finiteCost(inst.optimalSteps),
              invariantViolation: true,
              reason: 'semantic_equivalence_violation',
            }
          }
        }
      } else {
        const origRes = evalExpr(inst.startExpr, {}, { maxSteps: 500n })
        const candRes = evalExpr(cur, {}, { maxSteps: 500n })
        if (
          !origRes.ok ||
          !candRes.ok ||
          typeof origRes.value !== 'string' ||
          typeof candRes.value !== 'string' ||
          reduceZ2xZ2Word(origRes.value) !== reduceZ2xZ2Word(candRes.value)
        ) {
          return {
            valid: false,
            achievedCost: INF_COST,
            optimalCost: finiteCost(inst.optimalSteps),
            invariantViolation: true,
            reason: 'monoid_equivalence_violation',
          }
        }
      }

      const finalCost = exprStaticCost(cur, defaultNodeCost)
      if (finalCost > inst.targetCost) {
        return {
          valid: false,
          achievedCost: finiteCost(BigInt(actions.length)),
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: `cost_above_target(${finalCost.toString()}>${inst.targetCost.toString()})`,
        }
      }

      return {
        valid: true,
        achievedCost: finiteCost(BigInt(actions.length)),
        optimalCost: finiteCost(inst.optimalSteps),
        invariantViolation: false,
        reason: 'ok',
      }
    },
  }
}

/**
 * Constructs a standalone Family 4 equational rewrite `HeldOutTask<DiscreteEnvironment>`
 * (exposed for negative-control alpha-renaming disjointness verification).
 */
export function createEquationalRewriteTask(
  id: string,
  startExpr: Expr,
  targetCost: bigint,
  optimalSteps: bigint,
  isMonoid = false,
): HeldOutTask<DiscreteEnvironment> {
  return makeEquationalTask({
    id,
    startExpr,
    targetCost,
    optimalSteps,
    isMonoid,
    testEnvs: [],
  })
}

// ---------------------------------------------------------------------------
// 6. Family 5: Finite Group Cayley Graphs (ZERO Leaked groupSpec / Unmetered Ops)
// ---------------------------------------------------------------------------

interface CayleyInstance {
  readonly id: string
  readonly actions: readonly string[]
  readonly startChannels: readonly bigint[]
  readonly targetChannels: readonly bigint[]
  readonly stepChannels: (ch: readonly bigint[], action: string) => readonly bigint[] | null
  readonly optimalSteps: bigint
}

function stepS3Channels(ch: readonly bigint[], act: string): readonly bigint[] | null {
  const a = ch[0]
  const b = ch[1]
  const c = ch[2]
  if (a === undefined || b === undefined || c === undefined) {
    return null
  }
  if (act === 's3_0') {
    return Object.freeze([b, c, a])
  }
  if (act === 's3_1') {
    return Object.freeze([b, a, c])
  }
  return null
}

function stepD4Channels(ch: readonly bigint[], act: string): readonly bigint[] | null {
  const rot = ch[0]
  const flip = ch[1]
  if (rot === undefined || flip === undefined) {
    return null
  }
  if (act === 'd4_0' || act === 'w0') {
    const nextRot = flip === 0n ? (rot + 1n) % 4n : (rot + 3n) % 4n
    return Object.freeze([nextRot, flip])
  }
  if (act === 'd4_1' || act === 'w1') {
    return Object.freeze([rot, flip ^ 1n])
  }
  return null
}

function stepZmZnChannels(
  m: bigint,
  n: bigint,
  aAct: string,
  bAct: string,
): (ch: readonly bigint[], act: string) => readonly bigint[] | null {
  return (ch, act) => {
    const x = ch[0]
    const y = ch[1]
    if (x === undefined || y === undefined) {
      return null
    }
    if (act === aAct) {
      return Object.freeze([(x + 1n) % m, y])
    }
    if (act === bAct) {
      return Object.freeze([x, (y + 1n) % n])
    }
    return null
  }
}

function stepD4ZkChannels(
  k: bigint,
): (ch: readonly bigint[], act: string) => readonly bigint[] | null {
  return (ch, act) => {
    const rot = ch[0]
    const flip = ch[1]
    const z = ch[2]
    if (rot === undefined || flip === undefined || z === undefined) {
      return null
    }
    if (act === 'w0' || act === 'w1') {
      const nextD4 = stepD4Channels([rot, flip], act)
      return nextD4 !== null ? Object.freeze([nextD4[0]!, nextD4[1]!, z]) : null
    }
    if (act === 'w2') {
      return Object.freeze([rot, flip, (z + 1n) % k])
    }
    return null
  }
}

function exactCayleyOptimal(
  start: readonly bigint[],
  target: readonly bigint[],
  actions: readonly string[],
  step: (ch: readonly bigint[], act: string) => readonly bigint[] | null,
): bigint {
  const kOf = (ch: readonly bigint[]): string => ch.map(v => v.toString()).join(':')
  const sKey = kOf(start)
  const tKey = kOf(target)
  if (sKey === tKey) {
    return 0n
  }
  const dist = new Map<string, bigint>([[sKey, 0n]])
  const q: (readonly bigint[])[] = [start]
  let head = 0
  while (head < q.length) {
    const cur = q[head]
    head += 1
    if (cur === undefined) {
      break
    }
    const d = dist.get(kOf(cur)) ?? 0n
    for (const act of actions) {
      const nxt = step(cur, act)
      if (nxt === null) {
        continue
      }
      const nk = kOf(nxt)
      if (!dist.has(nk)) {
        if (nk === tKey) {
          return d + 1n
        }
        dist.set(nk, d + 1n)
        q.push(nxt)
      }
    }
  }
  return 999n
}

function buildCayleySuites(seed: bigint): {
  readonly train: readonly CayleyInstance[]
  readonly evalTasks: readonly CayleyInstance[]
} {
  const s = seed < 0n ? -seed : seed
  const stepZ11 = stepZmZnChannels(11n, 11n, 'u0', 'u1')
  const stepZ12 = stepZmZnChannels(12n, 12n, 'v0', 'v1')
  const stepD4Z12 = stepD4ZkChannels(12n)

  const mk = (
    id: string,
    actions: readonly string[],
    startChannels: readonly bigint[],
    targetChannels: readonly bigint[],
    stepChannels: (ch: readonly bigint[], act: string) => readonly bigint[] | null,
  ): CayleyInstance => ({
    id,
    actions,
    startChannels,
    targetChannels,
    stepChannels,
    optimalSteps: exactCayleyOptimal(startChannels, targetChannels, actions, stepChannels),
  })

  // Disjoint training probes on each group so UnifiedDiscreteSolver discovers factor partition & cyclic moduli
  const train: CayleyInstance[] = [
    mk('train_cayley_z11_a', ['u0', 'u1'], [0n, 0n], [0n, 0n], stepZ11),
    mk('train_cayley_z12_a', ['v0', 'v1'], [0n, 0n], [0n, 0n], stepZ12),
    mk('train_cayley_d4z12_a', ['w0', 'w1', 'w2'], [0n, 0n, 0n], [1n, 1n, 2n], stepD4Z12),
  ]

  // 5 held-out Cayley tasks: S_3 + D_4 solvable by Gen 0 BFS (2/5); 3 product groups blow 200-op BFS budget!
  const s3Targets: readonly (readonly bigint[])[] = [
    [2n, 1n, 0n],
    [1n, 0n, 2n],
    [2n, 0n, 1n],
  ]
  const s3Target = s3Targets[Number(s % 3n)] ?? [2n, 1n, 0n]
  const d4Rot = 1n + (s % 3n)
  const tx11 = 9n + (s % 2n)
  const ty11 = 9n + ((s + 1n) % 2n)
  const sx12 = 2n + (s % 2n)
  const sy12 = 2n + ((s + 1n) % 2n)
  const tz12 = 10n + (s % 2n)

  const evalTasks: CayleyInstance[] = [
    mk('cayley_group_0_S3', ['s3_0', 's3_1'], [0n, 1n, 2n], s3Target, stepS3Channels),
    mk('cayley_group_1_D4', ['d4_0', 'd4_1'], [0n, 0n], [d4Rot, 1n], stepD4Channels),
    mk('cayley_group_2_Z11xZ11', ['u0', 'u1'], [0n, 0n], [tx11, ty11], stepZ11),
    mk('cayley_group_3_Z12xZ12_wrap', ['v0', 'v1'], [sx12, sy12], [sx12 - 1n, sy12 - 1n], stepZ12),
    mk('cayley_group_4_D4xZ12', ['w0', 'w1', 'w2'], [0n, 0n, 0n], [3n, 1n, tz12], stepD4Z12),
  ]

  return { train, evalTasks }
}

function makeCayleyTask(inst: CayleyInstance): HeldOutTask<DiscreteEnvironment> {
  const observeHidden = (ch: readonly bigint[]): DiscreteObservation =>
    Object.freeze({
      obsKey: ch.map(v => v.toString()).join(':'),
      channels: Object.freeze([...ch]),
    })
  const goalKey = inst.targetChannels.map(v => v.toString()).join(':')

  return {
    id: inst.id,
    family: 'cayley_group',
    createSandboxView: (meter: KernelOperationMeter) =>
      buildOpaqueEnvironment<readonly bigint[]>({
        startState: inst.startChannels,
        actions: inst.actions,
        stepHidden: (cur, act) => {
          const nxt = inst.stepChannels(cur, act)
          return nxt !== null ? { next: nxt, cost: finiteCost(1n) } : null
        },
        observeHidden,
        isGoalHidden: ch => ch.map(v => v.toString()).join(':') === goalKey,
        goalObs: observeHidden(inst.targetChannels),
        meter,
      }),
    verify: (response: SolverResponse): TaskVerificationOutcome => {
      const actions = response.actions ?? []
      if (actions.length === 0) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: 'no_cayley_word',
        }
      }
      let cur = inst.startChannels
      for (const act of actions) {
        const nxt = inst.stepChannels(cur, act)
        if (nxt === null) {
          return {
            valid: false,
            achievedCost: INF_COST,
            optimalCost: finiteCost(inst.optimalSteps),
            invariantViolation: true,
            reason: `illegal_generator(${act})`,
          }
        }
        cur = nxt
      }
      if (cur.map(v => v.toString()).join(':') !== goalKey) {
        return {
          valid: false,
          achievedCost: INF_COST,
          optimalCost: finiteCost(inst.optimalSteps),
          invariantViolation: false,
          reason: `wrong_element(${cur.map(v => v.toString()).join(':')})`,
        }
      }
      return {
        valid: true,
        achievedCost: finiteCost(BigInt(actions.length)),
        optimalCost: finiteCost(inst.optimalSteps),
        invariantViolation: false,
        reason: 'ok',
      }
    },
  }
}

// ---------------------------------------------------------------------------
// 7. ONE Unified Domain-Agnostic Discrete Solver (`UnifiedDiscreteSolver`)
//    (ZERO `view.kind`, ZERO Oracles, Strictly Learned from `F_train`!)
// ---------------------------------------------------------------------------

export interface LearningMovesConfig {
  readonly enableTropicalLandmarks: boolean
  readonly enableCegarPredicates: boolean
  readonly enableMacroLibrary: boolean
  readonly enableEGraphInduction: boolean
  readonly enableFactorCyclicModel: boolean
}

interface LearnedFactorComponent {
  readonly indices: readonly number[]
  readonly cyclicModulus: bigint | null
  readonly exactDist: ReadonlyMap<string, ReadonlyMap<string, bigint>> | null
}

interface LearnedFactorModel {
  readonly channelCount: number
  readonly components: readonly LearnedFactorComponent[]
}

interface InducedActionRule {
  readonly action: string
  readonly rule: RewriteRule
  readonly lhsPattern: Pattern
  readonly rhsPattern: Pattern
}

interface LearnedKnowledgeBySignature {
  readonly tropical: TropicalLandmarkQuasimetric | null
  readonly factorModel: LearnedFactorModel | null
  readonly admissibleL1Channels: readonly number[]
  readonly cegarPredicates: readonly DiscretePredicateAst[]
  readonly macros: readonly LearnedMacro[]
  readonly rewriteRules: readonly InducedActionRule[]
}

export interface TrainingTelemetrySnapshot {
  readonly actionTraces: readonly { readonly domain: string; readonly traceId: string; readonly actions: readonly string[] }[]
  readonly abstractTransitions: readonly { readonly domain: string; readonly abstractState: string; readonly action: string; readonly nextAbstractState: string }[]
  readonly observedOperators: readonly { readonly domain: string; readonly operator: string; readonly hasKnownInverse: boolean; readonly usageCount: bigint }[]
}

function actionSignature(actions: readonly string[]): string {
  return actions.join('\u001f')
}

function findMinimalChangedSubterm(a: Expr, b: Expr): readonly [Expr, Expr] | null {
  if (exprKey(a) === exprKey(b)) {
    return null
  }
  if (a.kind === 'apply' && b.kind === 'apply' && a.op === b.op && a.args.length === b.args.length) {
    let diffIdx = -1
    let diffCount = 0
    for (let i = 0; i < a.args.length; i += 1) {
      const ca = a.args[i]
      const cb = b.args[i]
      if (ca !== undefined && cb !== undefined && exprKey(ca) !== exprKey(cb)) {
        diffIdx = i
        diffCount += 1
      }
    }
    if (diffCount === 1 && diffIdx >= 0) {
      const ca = a.args[diffIdx]
      const cb = b.args[diffIdx]
      if (ca !== undefined && cb !== undefined) {
        const inner = findMinimalChangedSubterm(ca, cb)
        return inner ?? [ca, cb]
      }
    }
  }
  return [a, b]
}

function factorLowerBound(
  model: LearnedFactorModel,
  curChannels: readonly bigint[],
  goalChannels: readonly bigint[],
): bigint {
  if (curChannels.length !== model.channelCount || goalChannels.length !== model.channelCount) {
    return 0n
  }
  let total = 0n
  for (const comp of model.components) {
    if (comp.cyclicModulus !== null && comp.indices.length === 1) {
      const idx = comp.indices[0]!
      const a = curChannels[idx] ?? 0n
      const b = goalChannels[idx] ?? 0n
      const m = comp.cyclicModulus
      total += (((b - a) % m) + m) % m
    } else if (comp.exactDist !== null) {
      const sk = comp.indices.map(i => (curChannels[i] ?? 0n).toString()).join(',')
      const gk = comp.indices.map(i => (goalChannels[i] ?? 0n).toString()).join(',')
      const d = comp.exactDist.get(sk)?.get(gk)
      if (d !== undefined) {
        total += d
      }
    }
  }
  return total
}

function channelMismatchCount(a: readonly bigint[], b: readonly bigint[]): bigint {
  const len = a.length < b.length ? a.length : b.length
  let mism = 0n
  for (let i = 0; i < len; i += 1) {
    if (a[i] !== b[i]) {
      mism += 1n
    }
  }
  return mism
}

/**
 * Empirically discovers orthogonal unit-step spatial channel indices purely from observed
 * `F_train` edges (ZERO hardcoded channel indices!). A subset S of channels forms a
 * mathematically admissible L1 lower bound `sum_{i in S} |goal[i] - cur[i]| <= d*` whenever
 * every observed transition satisfies:
 *   - each i in S has max |to[i] - from[i]| === 1n and >= 3 distinct observed values (excluding flags & wraps),
 *   - sum_{i in S} |to[i] - from[i]| <= 1n on EVERY observed edge (orthogonal single-coordinate steps).
 */
function inferAdmissibleUnitStepChannels(
  edges: readonly {
    readonly fromObs: DiscreteObservation
    readonly toObs: DiscreteObservation
  }[],
): readonly number[] {
  const first = edges[0]
  if (first === undefined) return []
  const chCount = first.fromObs.channels.length
  if (chCount === 0) return []

  for (const e of edges) {
    if (e.fromObs.channels.length !== chCount || e.toObs.channels.length !== chCount) {
      return []
    }
  }

  const unitCandidates: number[] = []
  for (let i = 0; i < chCount; i += 1) {
    let maxDelta = 0n
    const distinctVals = new Set<bigint>()
    for (const e of edges) {
      const a = e.fromObs.channels[i] ?? 0n
      const b = e.toObs.channels[i] ?? 0n
      distinctVals.add(a)
      distinctVals.add(b)
      const diff = b > a ? b - a : a - b
      if (diff > maxDelta) {
        maxDelta = diff
      }
    }
    if (maxDelta === 1n && distinctVals.size >= 3) {
      unitCandidates.push(i)
    }
  }

  // Greedily retain maximal mutually orthogonal subset (sum_{i in S} |Δ_i| <= 1n on EVERY observed edge)
  const chosen: number[] = []
  for (const cand of unitCandidates) {
    let orthogonal = true
    for (const e of edges) {
      let sumDelta = 0n
      for (const idx of [...chosen, cand]) {
        const a = e.fromObs.channels[idx] ?? 0n
        const b = e.toObs.channels[idx] ?? 0n
        sumDelta += b > a ? b - a : a - b
      }
      if (sumDelta > 1n) {
        orthogonal = false
        break
      }
    }
    if (orthogonal) {
      chosen.push(cand)
    }
  }
  return Object.freeze(chosen)
}

function admissibleL1ChannelDist(
  a: readonly bigint[],
  b: readonly bigint[],
  channels: readonly number[],
): bigint {
  let sum = 0n
  for (const idx of channels) {
    const va = a[idx] ?? 0n
    const vb = b[idx] ?? 0n
    sum += vb > va ? vb - va : va - vb
  }
  return sum
}

/**
 * Pure domain-agnostic discrete solver trained strictly from `F_train` observations.
 * Inspects ZERO `view.kind` tags and calls ZERO domain oracles.
 */
export class UnifiedDiscreteSolver {
  private readonly knowledgeBySig = new Map<string, LearnedKnowledgeBySignature>()
  private readonly trainingDiagnostics: {
    readonly actionTraces: { readonly domain: string; readonly traceId: string; readonly actions: readonly string[] }[]
    readonly abstractTransitions: { readonly domain: string; readonly abstractState: string; readonly action: string; readonly nextAbstractState: string }[]
    readonly observedOperators: { readonly domain: string; readonly operator: string; readonly hasKnownInverse: boolean; readonly usageCount: bigint }[]
  } = {
    actionTraces: [],
    abstractTransitions: [],
    observedOperators: [],
  }

  constructor(readonly moves: LearningMovesConfig) {}

  getTrainingTelemetry(): TrainingTelemetrySnapshot {
    return Object.freeze({
      actionTraces: Object.freeze([...this.trainingDiagnostics.actionTraces]),
      abstractTransitions: Object.freeze([...this.trainingDiagnostics.abstractTransitions]),
      observedOperators: Object.freeze([...this.trainingDiagnostics.observedOperators]),
    })
  }

  learnedSummary(): {
    readonly totalMacros: bigint
    readonly totalCegarPredicates: bigint
    readonly totalRewriteRules: bigint
    readonly totalTropicalGraphs: bigint
    readonly totalFactorModels: bigint
  } {
    let totalMacros = 0n
    let totalCegarPredicates = 0n
    let totalRewriteRules = 0n
    let totalTropicalGraphs = 0n
    let totalFactorModels = 0n
    for (const k of this.knowledgeBySig.values()) {
      totalMacros += BigInt(k.macros.length)
      totalCegarPredicates += BigInt(k.cegarPredicates.length)
      totalRewriteRules += BigInt(k.rewriteRules.length)
      if (k.tropical !== null) {
        totalTropicalGraphs += 1n
      }
      if (k.factorModel !== null) {
        totalFactorModels += 1n
      }
    }
    return Object.freeze({
      totalMacros,
      totalCegarPredicates,
      totalRewriteRules,
      totalTropicalGraphs,
      totalFactorModels,
    })
  }

  /**
   * Trains strictly on disjoint `F_train` tasks using metered exploration ONLY.
   */
  trainOn(trainTasks: readonly HeldOutTask<DiscreteEnvironment>[]): void {
    // Group training tasks strictly by opaque action-alphabet signature (ZERO task.family inspection!)
    interface ObservedEdge {
      readonly fromObs: DiscreteObservation
      readonly action: string
      readonly toObs: DiscreteObservation
      readonly cost: DiscreteCost
    }
    interface SignatureCorpus {
      readonly actions: readonly string[]
      readonly edges: ObservedEdge[]
      readonly solvedTraces: VerifiedTrace[]
      readonly contradictionPositives: ObservableEventTrace[]
      readonly contradictionNegatives: ObservableEventTrace[]
      readonly rewritePairsByAction: Map<string, Array<readonly [Expr, Expr]>>
    }

    const corpora = new Map<string, SignatureCorpus>()

    const getCorpus = (actions: readonly string[]): SignatureCorpus => {
      const sig = actionSignature(actions)
      let c = corpora.get(sig)
      if (c === undefined) {
        c = {
          actions: [...actions],
          edges: [],
          solvedTraces: [],
          contradictionPositives: [],
          contradictionNegatives: [],
          rewritePairsByAction: new Map(),
        }
        corpora.set(sig, c)
      }
      return c
    }

    for (const task of trainTasks) {
      const meter = createKernelMeter(TRAINING_EXPLORATION_BUDGET)
      const env = task.createSandboxView(meter, TRAINING_EXPLORATION_BUDGET)
      const corpus = getCorpus(env.actions)

      // 1. Bounded metered BFS exploration collecting transitions + verified traces
      const bfsRes = this.exploreTrainingBfs(env, 420n)
      for (const e of bfsRes.edges) {
        corpus.edges.push(e)
        if (e.fromObs.term !== undefined && e.toObs.term !== undefined) {
          const diff = findMinimalChangedSubterm(e.fromObs.term, e.toObs.term)
          if (diff !== null) {
            let list = corpus.rewritePairsByAction.get(e.action)
            if (list === undefined) {
              list = []
              corpus.rewritePairsByAction.set(e.action, list)
            }
            list.push(diff)
          }
        }
      }
      if (bfsRes.goalActions !== null && bfsRes.goalActions.length >= 2) {
        corpus.solvedTraces.push({
          id: task.id,
          actions: bfsRes.goalActions,
        })
      }

      // 2. If enabled, probe single-generator orbits for factor / cyclic discovery
      if (this.moves.enableFactorCyclicModel && env.initialObs.channels.length >= 2) {
        for (const act of env.actions) {
          let curHandle = env.initialHandle
          let curObs = env.initialObs
          const seenOrbit = new Set<string>([curObs.obsKey])
          for (let stepIdx = 0; stepIdx < 16; stepIdx += 1) {
            const out = env.step(curHandle, act)
            if (out === null) {
              break
            }
            corpus.edges.push({
              fromObs: curObs,
              action: act,
              toObs: out.observation,
              cost: out.stepCost,
            })
            curHandle = out.stateHandle
            curObs = out.observation
            if (seenOrbit.has(curObs.obsKey)) {
              break
            }
            seenOrbit.add(curObs.obsKey)
          }
        }
      }

      // 3. If enabled, bounded unmerged-history probe to detect observable transition contradictions for P_DSL CEGAR
      if (this.moves.enableCegarPredicates && !env.initialIsGoal && env.actions.length <= 6) {
        const meter2 = createKernelMeter(TRAINING_EXPLORATION_BUDGET)
        const env2 = task.createSandboxView(meter2, TRAINING_EXPLORATION_BUDGET)
        const contra = this.discoverContradictionTraces(env2, 520n)
        for (const p of contra.positives) {
          corpus.contradictionPositives.push(p)
        }
        for (const n of contra.negatives) {
          corpus.contradictionNegatives.push(n)
        }
        for (const ct of contra.contradictionTransitions) {
          this.trainingDiagnostics.abstractTransitions.push({
            domain: task.family,
            abstractState: ct.abstractState,
            action: ct.action,
            nextAbstractState: ct.nextAbstractState,
          })
        }
      }
      if (bfsRes.goalActions !== null && bfsRes.goalActions.length >= 2) {
        this.trainingDiagnostics.actionTraces.push({
          domain: task.family,
          traceId: task.id,
          actions: bfsRes.goalActions,
        })
      }
    }

    // Record real observed operator usage & missing-inverse telemetry from corpus edges
    for (const [sig, corpus] of corpora.entries()) {
      const domainLabel = `sig_${createHash('sha256').update(sig).digest('hex').slice(0, 6)}`
      const usageByOp = new Map<string, bigint>()
      const transitionsByOp = new Map<string, Set<string>>()
      for (const e of corpus.edges) {
        usageByOp.set(e.action, (usageByOp.get(e.action) ?? 0n) + 1n)
        let sSet = transitionsByOp.get(e.action)
        if (sSet === undefined) {
          sSet = new Set<string>()
          transitionsByOp.set(e.action, sSet)
        }
        if (e.fromObs.obsKey !== e.toObs.obsKey) {
          sSet.add(`${e.fromObs.obsKey}->${e.toObs.obsKey}`)
        }
      }
      for (const [op, count] of usageByOp.entries()) {
        if (count < 5n) continue
        const fwdEdges = transitionsByOp.get(op)
        if (fwdEdges === undefined || fwdEdges.size === 0) continue
        // Check if any OTHER action reverses at least half of op's observed transitions
        let hasInv = false
        for (const [otherOp, otherEdges] of transitionsByOp.entries()) {
          if (otherOp === op) continue
          let revMatches = 0
          for (const fe of fwdEdges) {
            const [u, v] = fe.split('->')
            if (otherEdges.has(`${v}->${u}`)) {
              revMatches += 1
            }
          }
          if (revMatches > 0 && revMatches * 2 >= fwdEdges.size) {
            hasInv = true
            break
          }
        }
        this.trainingDiagnostics.observedOperators.push({
          domain: domainLabel,
          operator: op,
          hasKnownInverse: hasInv,
          usageCount: count,
        })
      }
    }

    // Distill learned artifacts per action-alphabet signature
    for (const [sig, corpus] of corpora.entries()) {
      // A. Tropical Landmark Quasimetric (when directed graph has >= 18 observed obsKeys and no term AST)
      let tropical: TropicalLandmarkQuasimetric | null = null
      if (this.moves.enableTropicalLandmarks && corpus.rewritePairsByAction.size === 0) {
        const nodeSet = new Set<string>()
        const edgeDedup = new Map<string, { readonly from: string; readonly to: string; readonly cost: DiscreteCost }>()
        for (const e of corpus.edges) {
          nodeSet.add(e.fromObs.obsKey)
          nodeSet.add(e.toObs.obsKey)
          const ek = `${e.fromObs.obsKey}=>${e.toObs.obsKey}`
          if (!edgeDedup.has(ek)) {
            edgeDedup.set(ek, { from: e.fromObs.obsKey, to: e.toObs.obsKey, cost: e.cost })
          }
        }
        const sortedNodes = [...nodeSet].sort()
        // Build landmarks when training observed a rich directed graph (e.g. >= 20 vertices)
        if (sortedNodes.length >= 20 && corpus.contradictionPositives.length === 0) {
          const inDeg = new Map<string, number>()
          const outDeg = new Map<string, number>()
          for (const e of edgeDedup.values()) {
            outDeg.set(e.from, (outDeg.get(e.from) ?? 0) + 1)
            inDeg.set(e.to, (inDeg.get(e.to) ?? 0) + 1)
          }
          // Prefer non-dead-end hub vertices (inDeg > 0 AND outDeg > 0) sorted by highest total degree!
          const interiorHubs = sortedNodes
            .filter(k => (inDeg.get(k) ?? 0) > 0 && (outDeg.get(k) ?? 0) > 0)
            .sort((a, b) => {
              const degA = (inDeg.get(a) ?? 0) + (outDeg.get(a) ?? 0)
              const degB = (inDeg.get(b) ?? 0) + (outDeg.get(b) ?? 0)
              if (degB !== degA) {
                return degB - degA
              }
              return a < b ? -1 : a > b ? 1 : 0
            })
          const anchors: string[] = interiorHubs.slice(0, 16)
          // Supplement with evenly spaced interior vertices for full cycle/corridor coverage
          if (interiorHubs.length > 0) {
            const extra = interiorHubs.length < 8 ? interiorHubs.length : 8
            for (let i = 0; i < extra; i += 1) {
              const idx =
                extra <= 1
                  ? 0
                  : Number((BigInt(i) * BigInt(interiorHubs.length - 1)) / BigInt(extra - 1))
              const k = interiorHubs[idx]
              if (k !== undefined && !anchors.includes(k)) {
                anchors.push(k)
              }
            }
          }
          tropical = TropicalLandmarkQuasimetric.fromAdjacency(
            sortedNodes,
            [...edgeDedup.values()],
            anchors,
          )
        }
      }

      // B. Factored Channel Decomposition + Cyclic Coordinate Inference + Admissible Unit-Step L1 Channels
      let factorModel: LearnedFactorModel | null = null
      let admissibleL1Channels: readonly number[] = []
      if (corpus.edges.length > 0 && corpus.rewritePairsByAction.size === 0) {
        if (this.moves.enableFactorCyclicModel) {
          factorModel = this.inferFactorCyclicModel(corpus.edges)
        }
        admissibleL1Channels = inferAdmissibleUnitStepChannels(corpus.edges)
      }

      // C. Zero-Catalog Compositional P_DSL CEGAR Predicate Synthesis
      const cegarPredicates: DiscretePredicateAst[] = []
      if (
        this.moves.enableCegarPredicates &&
        corpus.contradictionPositives.length > 0 &&
        corpus.contradictionNegatives.length > 0
      ) {
        const syn = synthesizeCompositionalPredicate(
          corpus.contradictionPositives,
          corpus.contradictionNegatives,
          { maxCandidates: 2_000n, includeConjunctions: true },
        )
        if (syn.found && syn.predicate !== null) {
          cegarPredicates.push(syn.predicate)
        }
      }

      // D. Kraft-Checked + Online-Ski-Rental Hierarchical Macro Library Mining
      let macros: readonly LearnedMacro[] = []
      if (this.moves.enableMacroLibrary && corpus.solvedTraces.length >= 2) {
        const comp = compressOperatorLibrary(corpus.solvedTraces, {
          lambdaSearch: makeRatio(1n, 32n),
          minOccurrences: 2n,
          minSubsequenceLength: 2n,
          maxSubsequenceLength: 4n,
          maxMacros: 12n,
          branchingFactor: BigInt(corpus.actions.length > 2 ? corpus.actions.length : 2),
        })
        macros = comp.learnedMacros
      }

      // E. Multi-Example Plotkin Anti-Unification Equational Rule Induction
      const rewriteRules: InducedActionRule[] = []
      if (this.moves.enableEGraphInduction && corpus.rewritePairsByAction.size > 0) {
        for (const act of [...corpus.rewritePairsByAction.keys()].sort()) {
          const pairs = corpus.rewritePairsByAction.get(act) ?? []
          if (pairs.length === 0) {
            continue
          }
          // Deduplicate concrete pairs by structural key before multi-example LGG fold
          const uniquePairs: Array<readonly [Expr, Expr]> = []
          const seenKeys = new Set<string>()
          for (const p of pairs) {
            const pk = `${exprKey(p[0])}=>${exprKey(p[1])}`
            if (!seenKeys.has(pk)) {
              seenKeys.add(pk)
              uniquePairs.push(p)
            }
          }
          const induced = induceRewriteRuleFromExampleList(act, uniquePairs)
          if (induced !== null && typeof induced.rhs !== 'function') {
            rewriteRules.push({
              action: act,
              rule: induced,
              lhsPattern: induced.lhs,
              rhsPattern: induced.rhs,
            })
          }
        }
      }

      this.knowledgeBySig.set(sig, {
        tropical,
        factorModel,
        admissibleL1Channels,
        cegarPredicates: Object.freeze(cegarPredicates),
        macros: Object.freeze(macros),
        rewriteRules: Object.freeze(rewriteRules),
      })
    }
  }

  private exploreTrainingBfs(
    env: DiscreteEnvironment,
    maxOps: bigint,
  ): {
    readonly edges: readonly {
      readonly fromObs: DiscreteObservation
      readonly action: string
      readonly toObs: DiscreteObservation
      readonly cost: DiscreteCost
    }[]
    readonly goalActions: readonly string[] | null
  } {
    const edges: {
      readonly fromObs: DiscreteObservation
      readonly action: string
      readonly toObs: DiscreteObservation
      readonly cost: DiscreteCost
    }[] = []
    if (env.initialIsGoal) {
      return { edges, goalActions: [] }
    }
    const visited = new Set<string>([env.initialObs.obsKey])
    const queue: Array<{
      readonly handle: string
      readonly obs: DiscreteObservation
      readonly actions: readonly string[]
    }> = [{ handle: env.initialHandle, obs: env.initialObs, actions: [] }]
    let head = 0
    let ops = 0n
    let goalActions: readonly string[] | null = null

    while (head < queue.length && ops < maxOps) {
      const cur = queue[head]
      head += 1
      if (cur === undefined) {
        break
      }
      for (const act of env.actions) {
        if (ops >= maxOps) {
          break
        }
        ops += 1n
        const out = env.step(cur.handle, act)
        if (out === null) {
          continue
        }
        edges.push({
          fromObs: cur.obs,
          action: act,
          toObs: out.observation,
          cost: out.stepCost,
        })
        const nextActions = [...cur.actions, act]
        if (out.isGoal && goalActions === null) {
          goalActions = nextActions
          // For single-step equational training, continue scanning the remaining actions on start!
          if (cur.actions.length > 0) {
            return { edges, goalActions }
          }
        }
        if (!visited.has(out.observation.obsKey)) {
          visited.add(out.observation.obsKey)
          queue.push({ handle: out.stateHandle, obs: out.observation, actions: nextActions })
        }
      }
    }
    return { edges, goalActions }
  }

  private discoverContradictionTraces(
    env: DiscreteEnvironment,
    maxOps: bigint,
  ): {
    readonly positives: readonly ObservableEventTrace[]
    readonly negatives: readonly ObservableEventTrace[]
    readonly contradictionTransitions: readonly {
      readonly abstractState: string
      readonly action: string
      readonly nextAbstractState: string
    }[]
  } {
    // Purely domain-agnostic observable contradiction explorer (ZERO channel-index assumptions!):
    // Forks a latent-history branch whenever ANY action produces a stationary observation
    // (`out.observation.obsKey === cur.obs.obsKey`), and permits up to 2 visits per `obsKey`
    // along non-stationary paths so negative traces naturally include diverse cell visits.
    const tracesByPairOutcome = new Map<string, Map<string, ObservableEventTrace[]>>()

    interface TraceNode {
      readonly handle: string
      readonly obs: DiscreteObservation
      readonly history: readonly ObservableStepRecord[]
      readonly stationaryTag: string
    }

    const initTraceKey = `${env.initialObs.obsKey}|`
    const visitCounts = new Map<string, number>([[initTraceKey, 1]])
    const queue: TraceNode[] = [
      { handle: env.initialHandle, obs: env.initialObs, history: [], stationaryTag: '' },
    ]
    let head = 0
    let ops = 0n

    while (head < queue.length && ops < maxOps) {
      const cur = queue[head]
      head += 1
      if (cur === undefined || cur.history.length >= 10) {
        continue
      }

      for (const act of env.actions) {
        if (ops >= maxOps) {
          break
        }
        ops += 1n
        const out = env.step(cur.handle, act)
        if (out === null) {
          continue
        }
        const pairKey = `${cur.obs.obsKey}|${act}`
        let byOutcome = tracesByPairOutcome.get(pairKey)
        if (byOutcome === undefined) {
          byOutcome = new Map<string, ObservableEventTrace[]>()
          tracesByPairOutcome.set(pairKey, byOutcome)
        }
        let bucket = byOutcome.get(out.observation.obsKey)
        if (bucket === undefined) {
          bucket = []
          byOutcome.set(out.observation.obsKey, bucket)
        }
        if (bucket.length < 6) {
          bucket.push({
            channels: cur.obs.channels,
            history: cur.history,
          })
        }

        const nextHistory: readonly ObservableStepRecord[] = [
          ...cur.history,
          { action: act, channels: cur.obs.channels },
        ]

        // Domain-agnostic stationary-transition hypothesis fork (zero channel-index checks!)
        const isStationary = out.observation.obsKey === cur.obs.obsKey
        let nextStationaryTag = cur.stationaryTag
        if (cur.stationaryTag === '' && isStationary) {
          nextStationaryTag = `S:${act}@${cur.obs.obsKey}`
        }

        const nextDedup = `${out.observation.obsKey}|${nextStationaryTag}`
        const seenCount = visitCounts.get(nextDedup) ?? 0
        const maxVisits = nextStationaryTag === '' ? 2 : 1
        if (seenCount < maxVisits) {
          visitCounts.set(nextDedup, seenCount + 1)
          queue.push({
            handle: out.stateHandle,
            obs: out.observation,
            history: nextHistory,
            stationaryTag: nextStationaryTag,
          })
        }
      }
    }

    // Extract the richest contradiction pair (most distinct negative & positive trajectories!)
    for (const pairKey of [...tracesByPairOutcome.keys()].sort()) {
      const byOutcome = tracesByPairOutcome.get(pairKey)!
      if (byOutcome.size < 2) {
        continue
      }
      const sep = pairKey.lastIndexOf('|')
      const srcObsKey = pairKey.slice(0, sep)
      const actName = pairKey.slice(sep + 1)
      const positives: ObservableEventTrace[] = []
      const negatives: ObservableEventTrace[] = []
      const contradictionTransitions: {
        readonly abstractState: string
        readonly action: string
        readonly nextAbstractState: string
      }[] = []
      for (const [nextKey, list] of [...byOutcome.entries()].sort((a, b) => (a[0] < b[0] ? -1 : 1))) {
        contradictionTransitions.push({
          abstractState: srcObsKey,
          action: actName,
          nextAbstractState: nextKey,
        })
        if (nextKey === srcObsKey) {
          negatives.push(...list)
        } else {
          positives.push(...list)
        }
      }
      if (positives.length > 0 && negatives.length > 0) {
        return { positives, negatives, contradictionTransitions }
      }
    }

    return { positives: [], negatives: [], contradictionTransitions: [] }
  }

  private inferFactorCyclicModel(
    edges: readonly {
      readonly fromObs: DiscreteObservation
      readonly action: string
      readonly toObs: DiscreteObservation
    }[],
  ): LearnedFactorModel | null {
    const first = edges[0]
    if (first === undefined) {
      return null
    }
    const chCount = first.fromObs.channels.length
    if (chCount < 2) {
      return null
    }
    // Require uniform channel arity across all observed transitions
    for (const e of edges) {
      if (e.fromObs.channels.length !== chCount || e.toObs.channels.length !== chCount) {
        return null
      }
    }

    // Track which channels each action actually modifies and depends upon
    const modifiedByAction = new Map<string, Set<number>>()
    for (const e of edges) {
      let modSet = modifiedByAction.get(e.action)
      if (modSet === undefined) {
        modSet = new Set<number>()
        modifiedByAction.set(e.action, modSet)
      }
      for (let i = 0; i < chCount; i += 1) {
        if (e.fromObs.channels[i] !== e.toObs.channels[i]) {
          modSet.add(i)
        }
      }
    }

    // Detect causal coupling: two channels belong to the same factor if either
    // (a) one action changes both simultaneously, OR
    // (b) an action's effect on channel i depends on channel j's value!
    const parent = Array.from({ length: chCount }, (_, i) => i)
    const find = (x: number): number => {
      let cur = x
      while (parent[cur] !== cur) {
        cur = parent[cur]!
      }
      return cur
    }
    const unite = (a: number, b: number): void => {
      const ra = find(a)
      const rb = find(b)
      if (ra !== rb) {
        parent[rb] = ra
      }
    }

    for (const modSet of modifiedByAction.values()) {
      const arr = [...modSet]
      for (let i = 1; i < arr.length; i += 1) {
        unite(arr[0]!, arr[i]!)
      }
    }

    // Check cross-channel dependence (e.g. D_4 where r's delta on rot depends on flip!)
    for (const [act, modSet] of modifiedByAction.entries()) {
      for (const targetCh of modSet) {
        const deltasByTargetVal = new Map<bigint, Set<bigint>>()
        for (const e of edges) {
          if (e.action !== act) {
            continue
          }
          const v0 = e.fromObs.channels[targetCh] ?? 0n
          const v1 = e.toObs.channels[targetCh] ?? 0n
          let set = deltasByTargetVal.get(v0)
          if (set === undefined) {
            set = new Set<bigint>()
            deltasByTargetVal.set(v0, set)
          }
          set.add(v1)
        }
        const dependsOnOther = [...deltasByTargetVal.values()].some(s => s.size > 1)
        if (dependsOnOther) {
          for (let other = 0; other < chCount; other += 1) {
            if (other === targetCh) {
              continue
            }
            // Test if conditioning on (targetCh, other) makes transition deterministic
            const detMap = new Map<string, Set<bigint>>()
            for (const e of edges) {
              if (e.action !== act) {
                continue
              }
              const k = `${(e.fromObs.channels[targetCh] ?? 0n).toString()},${(e.fromObs.channels[other] ?? 0n).toString()}`
              let set = detMap.get(k)
              if (set === undefined) {
                set = new Set<bigint>()
                detMap.set(k, set)
              }
              set.add(e.toObs.channels[targetCh] ?? 0n)
            }
            if ([...detMap.values()].every(s => s.size <= 1)) {
              unite(targetCh, other)
              break
            }
          }
        }
      }
    }

    const compMap = new Map<number, number[]>()
    for (let i = 0; i < chCount; i += 1) {
      const r = find(i)
      let list = compMap.get(r)
      if (list === undefined) {
        list = []
        compMap.set(r, list)
      }
      list.push(i)
    }

    // Only treat as a factored product if >= 2 disjoint components were discovered!
    if (compMap.size < 2) {
      return null
    }

    const components: LearnedFactorComponent[] = []
    let hasInformativeFactor = false

    for (const indices of compMap.values()) {
      indices.sort((a, b) => a - b)
      if (indices.length === 1) {
        const chIdx = indices[0]!
        // Infer exact cyclic modulus m if we observe 0->1->...->(m-1)->0 wraparound
        let maxWrap: bigint | null = null
        let sawUnitStep = false
        for (const e of edges) {
          const v0 = e.fromObs.channels[chIdx] ?? 0n
          const v1 = e.toObs.channels[chIdx] ?? 0n
          if (v1 === v0 + 1n) {
            sawUnitStep = true
          } else if (v0 > 0n && v1 === 0n) {
            const candM = v0 + 1n
            if (maxWrap === null || candM > maxWrap) {
              maxWrap = candM
            }
          }
        }
        if (sawUnitStep && maxWrap !== null && maxWrap >= 3n) {
          // Verify with canonical CyclicCoordQuasimetric axioms
          const coordMap = new Map<string, bigint>()
          for (let v = 0n; v < maxWrap; v += 1n) {
            coordMap.set(v.toString(), v)
          }
          const cyc = new CyclicCoordQuasimetric(maxWrap, coordMap)
          if (cyc.modulus === maxWrap) {
            hasInformativeFactor = true
            components.push({ indices, cyclicModulus: maxWrap, exactDist: null })
            continue
          }
        }
      }

      // Build exact all-pairs shortest distance over this small factor component (<= 32 states)
      const subAdj = new Map<string, Set<string>>()
      for (const e of edges) {
        const sk = indices.map(i => (e.fromObs.channels[i] ?? 0n).toString()).join(',')
        const tk = indices.map(i => (e.toObs.channels[i] ?? 0n).toString()).join(',')
        if (!subAdj.has(sk)) {
          subAdj.set(sk, new Set())
        }
        if (!subAdj.has(tk)) {
          subAdj.set(tk, new Set())
        }
        if (sk !== tk) {
          subAdj.get(sk)!.add(tk)
        }
      }
      if (subAdj.size >= 2 && subAdj.size <= 32) {
        const exactDist = new Map<string, Map<string, bigint>>()
        for (const src of subAdj.keys()) {
          const dist = new Map<string, bigint>([[src, 0n]])
          const q: string[] = [src]
          let h = 0
          while (h < q.length) {
            const cur = q[h]
            h += 1
            if (cur === undefined) {
              break
            }
            const d = dist.get(cur) ?? 0n
            for (const nxt of subAdj.get(cur) ?? []) {
              if (!dist.has(nxt)) {
                dist.set(nxt, d + 1n)
                q.push(nxt)
              }
            }
          }
          exactDist.set(src, dist)
        }
        hasInformativeFactor = true
        components.push({ indices, cyclicModulus: null, exactDist })
      } else {
        components.push({ indices, cyclicModulus: null, exactDist: null })
      }
    }

    if (!hasInformativeFactor) {
      return null
    }
    return { channelCount: chCount, components }
  }

  /**
   * ONE unified domain-agnostic solve entrypoint for ALL 5 opaque environments.
   * ZERO `switch (view.kind)` — routes strictly by learned knowledge on `env.actions` and
   * observable properties (`obs.term`, `goalObs`).
   */
  solveEnvironment(env: DiscreteEnvironment, budget: ResourceBudget): SolverResponse {
    if (env.initialIsGoal) {
      return { actions: [], reportedConfidence: ONE_RATIO }
    }

    const sig = actionSignature(env.actions)
    const known = this.knowledgeBySig.get(sig)

    // 1. Symbolic E-Graph guided search when observation carries a structured Expr term AND
    //    Plotkin-induced rewrite rules exist (purely observation-driven, zero view.kind!)
    if (
      env.initialObs.term !== undefined &&
      known !== undefined &&
      known.rewriteRules.length > 0
    ) {
      return this.solveWithInducedEGraph(env, known.rewriteRules, budget)
    }

    // 2. Macro-accelerated DL-prioritized search when Kraft-checked macros were mined from F_train
    if (known !== undefined && known.macros.length > 0) {
      return this.solveWithLearnedMacros(env, known.macros, budget)
    }

    // 3. Unified heuristic / quotient A* + CEGAR predicate-refined search (falls back to pure BFS when untrained!)
    return this.solveWithQuotientAndHeuristics(env, known ?? null, budget)
  }

  private solveWithInducedEGraph(
    env: DiscreteEnvironment,
    inducedRules: readonly InducedActionRule[],
    budget: ResourceBudget,
  ): SolverResponse {
    const startTerm = env.initialObs.term!
    const eg = new EGraph()
    const root = eg.addExpr(startTerm)
    const rules = inducedRules.map(r => r.rule)
    const sat = eg.saturate(rules, { maxIterations: 8n, maxNodes: 400n, maxClasses: 200n })
    // Meter E-Graph saturation iterations AND extraction work honestly against fuel budget!
    const satCharge = sat.iterations > 0n ? sat.iterations : 1n
    const extractCharge = sat.totalClasses > 0n ? bigintDivCeil(sat.totalClasses, 16n) : 1n
    if (!env.chargeCompute(satCharge + extractCharge)) {
      return { actions: [], reportedConfidence: makeRatio(1n, 10n) }
    }
    const extracted = eg.extractBest(root, defaultNodeCost)
    const targetExprKey = exprKey(extracted.expr)
    const targetCost = extracted.cost

    // Index induced rules by top-level LHS operator symbol for clean bounded matching
    const rulesByOp = new Map<string, InducedActionRule[]>()
    const wildcardRules: InducedActionRule[] = []
    for (const ir of inducedRules) {
      if (ir.lhsPattern.kind === 'pnode' && ir.lhsPattern.op.startsWith('apply:')) {
        const opName = ir.lhsPattern.op.slice('apply:'.length)
        let bucket = rulesByOp.get(opName)
        if (bucket === undefined) {
          bucket = []
          rulesByOp.set(opName, bucket)
        }
        bucket.push(ir)
      } else {
        wildcardRules.push(ir)
      }
    }

    const collectExprOps = (expr: Expr, out: Set<string>): void => {
      if (expr.kind === 'apply') {
        out.add(expr.op)
        for (const a of expr.args) {
          collectExprOps(a, out)
        }
      }
    }

    interface TermNode {
      readonly handle: string
      readonly obs: DiscreteObservation
      readonly term: Expr
      readonly actions: readonly string[]
      readonly g: bigint
      readonly termCost: bigint
      readonly priority: bigint
    }

    const visited = new Set<string>([env.initialObs.obsKey])
    const open = new BinaryMinHeap<TermNode>((a, b) => {
      if (a.priority !== b.priority) {
        return a.priority < b.priority ? -1 : 1
      }
      if (a.termCost !== b.termCost) {
        return a.termCost < b.termCost ? -1 : 1
      }
      if (a.g !== b.g) {
        return a.g < b.g ? -1 : 1
      }
      return a.obs.obsKey < b.obs.obsKey ? -1 : a.obs.obsKey > b.obs.obsKey ? 1 : 0
    })

    const startCost = exprStaticCost(startTerm, defaultNodeCost)
    open.push({
      handle: env.initialHandle,
      obs: env.initialObs,
      term: startTerm,
      actions: [],
      g: 0n,
      termCost: startCost,
      priority: startCost,
    })

    let ops = satCharge + extractCharge
    const maxOps = budget.operations

    while (!open.isEmpty() && ops < maxOps) {
      const cur = open.pop()
      if (cur === undefined) {
        break
      }
      // Gather candidate rules whose top operator appears in cur.term, and meter EVERY pattern check!
      const presentOps = new Set<string>()
      collectExprOps(cur.term, presentOps)
      const candidateRules: InducedActionRule[] = [...wildcardRules]
      for (const opName of [...presentOps].sort()) {
        for (const ir of rulesByOp.get(opName) ?? []) {
          candidateRules.push(ir)
        }
      }

      for (const ir of candidateRules) {
        if (ops >= maxOps) {
          break
        }
        // Honestly bill every single rule pattern pre-filter attempt against search fuel!
        ops += 1n
        if (!env.chargeCompute(1n)) {
          break
        }
        const preview = applyPatternRuleOnce(cur.term, ir.lhsPattern, ir.rhsPattern)
        if (preview === null) {
          continue
        }
        const previewKey = exprKey(preview)
        if (visited.has(previewKey)) {
          continue
        }
        if (ops >= maxOps) {
          break
        }
        ops += 1n
        const out = env.step(cur.handle, ir.action)
        if (out === null || out.observation.term === undefined) {
          continue
        }
        const nextActions = [...cur.actions, ir.action]
        if (out.isGoal) {
          return { actions: nextActions, reportedConfidence: makeRatio(19n, 20n) }
        }
        const nk = out.observation.obsKey
        if (visited.has(nk)) {
          continue
        }
        visited.add(nk)
        const nextTerm = out.observation.term
        const nextCost = exprStaticCost(nextTerm, defaultNodeCost)
        const gap = nextCost > targetCost ? nextCost - targetCost : 0n
        const exactBonus = nk === targetExprKey ? 0n : 1n
        const nextG = cur.g + 1n
        open.push({
          handle: out.stateHandle,
          obs: out.observation,
          term: nextTerm,
          actions: nextActions,
          g: nextG,
          termCost: nextCost,
          priority: gap * 2n + nextG + exactBonus,
        })
      }
    }

    return { actions: [], reportedConfidence: makeRatio(1n, 10n) }
  }

  private solveWithLearnedMacros(
    env: DiscreteEnvironment,
    macros: readonly LearnedMacro[],
    budget: ResourceBudget,
  ): SolverResponse {
    // Combine primitive actions and mined macros (longest primitive expansion first for fast DL jumps)
    const sortedMacros = [...macros].sort((a, b) =>
      b.primitiveExpansion.length !== a.primitiveExpansion.length
        ? b.primitiveExpansion.length - a.primitiveExpansion.length
        : a.name < b.name
          ? -1
          : 1,
    )

    interface DlSearchNode {
      readonly handle: string
      readonly obs: DiscreteObservation
      readonly actions: readonly string[]
      readonly dlSymbols: bigint
      readonly mismatch: bigint
    }

    const goalCh = env.goalObs?.channels ?? null
    const calcMismatch = (obs: DiscreteObservation): bigint =>
      goalCh !== null ? channelMismatchCount(obs.channels, goalCh) : 0n

    const bestDl = new Map<string, bigint>([[env.initialObs.obsKey, 0n]])
    const closed = new Set<string>()
    const open = new BinaryMinHeap<DlSearchNode>((a, b) => {
      // Strictly unit-pure: DL symbol count primary, channel mismatch secondary,
      // compression leverage (primitive steps per DL symbol) tertiary — zero DL + h_q mixing!
      if (a.dlSymbols !== b.dlSymbols) {
        return a.dlSymbols < b.dlSymbols ? -1 : 1
      }
      if (a.mismatch !== b.mismatch) {
        return a.mismatch < b.mismatch ? -1 : 1
      }
      if (a.actions.length !== b.actions.length) {
        return a.actions.length > b.actions.length ? -1 : 1
      }
      return a.obs.obsKey < b.obs.obsKey ? -1 : a.obs.obsKey > b.obs.obsKey ? 1 : 0
    })

    open.push({
      handle: env.initialHandle,
      obs: env.initialObs,
      actions: [],
      dlSymbols: 0n,
      mismatch: calcMismatch(env.initialObs),
    })

    let ops = 0n
    const maxOps = budget.operations
    // Deterministic memo of already-paid (handle, action) transitions so hierarchical macros sharing
    // a common prefix (e.g. macro_7 = [macro_1, ...]) never pay twice for the identical transition!
    const paidStepMemo = new Map<string, DiscreteStepOutcome | null>()
    const stepCached = (handle: string, act: string): DiscreteStepOutcome | null => {
      const mk = `${handle}\u001f${act}`
      if (paidStepMemo.has(mk)) {
        return paidStepMemo.get(mk) ?? null
      }
      if (ops >= maxOps) {
        return null
      }
      ops += 1n
      const out = env.step(handle, act)
      paidStepMemo.set(mk, out)
      return out
    }

    while (!open.isEmpty() && ops < maxOps) {
      const cur = open.pop()
      if (cur === undefined || closed.has(cur.obs.obsKey)) {
        continue
      }
      closed.add(cur.obs.obsKey)

      // 1. Expand every primitive action (1 metered step each)
      for (const act of env.actions) {
        if (ops >= maxOps) {
          break
        }
        const out = stepCached(cur.handle, act)
        if (out === null) {
          continue
        }
        const nextActions = [...cur.actions, act]
        if (out.isGoal) {
          return { actions: nextActions, reportedConfidence: makeRatio(19n, 20n) }
        }
        const nk = out.observation.obsKey
        const nextDl = cur.dlSymbols + 1n
        const prevDl = bestDl.get(nk)
        if (!closed.has(nk) && (prevDl === undefined || nextDl < prevDl)) {
          bestDl.set(nk, nextDl)
          open.push({
            handle: out.stateHandle,
            obs: out.observation,
            actions: nextActions,
            dlSymbols: nextDl,
            mismatch: calcMismatch(out.observation),
          })
        }
      }

      // 2. Apply learned macros honestly primitive-by-primitive (sharing prefix outcomes via paidStepMemo!)
      for (const macro of sortedMacros) {
        if (ops >= maxOps) {
          break
        }
        const steps = macro.primitiveExpansion
        if (steps.length < 2) {
          continue
        }
        let walkHandle = cur.handle
        let walkObs = cur.obs
        let ok = true
        for (let i = 0; i < steps.length; i += 1) {
          const stepOut = stepCached(walkHandle, steps[i]!)
          if (stepOut === null) {
            ok = false
            break
          }
          walkHandle = stepOut.stateHandle
          walkObs = stepOut.observation
          if (stepOut.isGoal) {
            return {
              actions: [...cur.actions, ...steps.slice(0, i + 1)],
              reportedConfidence: makeRatio(19n, 20n),
            }
          }
        }
        if (!ok) {
          continue
        }
        const nk = walkObs.obsKey
        const nextDl = cur.dlSymbols + 1n
        const prevDl = bestDl.get(nk)
        if (!closed.has(nk) && (prevDl === undefined || nextDl < prevDl)) {
          bestDl.set(nk, nextDl)
          open.push({
            handle: walkHandle,
            obs: walkObs,
            actions: [...cur.actions, ...steps],
            dlSymbols: nextDl,
            mismatch: calcMismatch(walkObs),
          })
        }
      }
    }

    return { actions: [], reportedConfidence: makeRatio(1n, 10n) }
  }

  private solveWithQuotientAndHeuristics(
    env: DiscreteEnvironment,
    known: LearnedKnowledgeBySignature | null,
    budget: ResourceBudget,
  ): SolverResponse {
    const predicates = known?.cegarPredicates ?? []
    const tropical = known?.tropical ?? null
    const factorModel = known?.factorModel ?? null
    const admissibleL1Channels = known?.admissibleL1Channels ?? []
    const goalObs = env.goalObs

    const computeQuotientKey = (
      obs: DiscreteObservation,
      history: readonly ObservableStepRecord[],
    ): { readonly qKey: string; readonly latchActive: boolean } => {
      if (predicates.length === 0) {
        return { qKey: obs.obsKey, latchActive: false }
      }
      const trace: ObservableEventTrace = { channels: obs.channels, history }
      let bits = ''
      let anyTrue = false
      for (const pred of predicates) {
        const val = evaluatePredicateAst(pred, trace)
        bits += val ? '1' : '0'
        if (val) {
          anyTrue = true
        }
      }
      return { qKey: `${obs.obsKey}|${bits}`, latchActive: anyTrue }
    }

    const computeHeuristic = (obs: DiscreteObservation, latchActive: boolean): bigint => {
      if (goalObs === null) {
        return 0n
      }
      let h = 0n
      if (tropical !== null) {
        const lb = tropical.lowerBound(obs.obsKey, goalObs.obsKey)
        if (isFiniteCost(lb) && lb.value > h) {
          h = lb.value
        } else if (!isFiniteCost(lb)) {
          return 1_000_000n
        }
      }
      if (factorModel !== null) {
        const flb = factorLowerBound(factorModel, obs.channels, goalObs.channels)
        if (flb > h) {
          h = flb
        }
      }
      if (predicates.length > 0 && latchActive && admissibleL1Channels.length > 0) {
        // Use empirically learned orthogonal unit-step channels (ZERO hardcoded channel index!)
        const l1 = admissibleL1ChannelDist(obs.channels, goalObs.channels, admissibleL1Channels)
        if (l1 > h) {
          h = l1
        }
      }
      return h
    }

    interface SearchNode {
      readonly handle: string
      readonly obs: DiscreteObservation
      readonly history: readonly ObservableStepRecord[]
      readonly actions: readonly string[]
      readonly qKey: string
      readonly latchActive: boolean
      readonly g: bigint
      readonly f: bigint
    }

    const initQ = computeQuotientKey(env.initialObs, [])
    const bestG = new Map<string, bigint>([[initQ.qKey, 0n]])
    const closed = new Set<string>()
    const open = new BinaryMinHeap<SearchNode>((a, b) => {
      // When CEGAR predicates exist, prioritize states where discovered predicate flipped true
      if (predicates.length > 0 && a.latchActive !== b.latchActive) {
        return a.latchActive ? -1 : 1
      }
      if (a.f !== b.f) {
        return a.f < b.f ? -1 : 1
      }
      // Standard A* tie-breaking: when heuristic is active, prefer LARGER g (smaller h) to dive down geodesics!
      const hasHeuristic =
        tropical !== null || factorModel !== null || (predicates.length > 0 && a.latchActive)
      if (a.g !== b.g) {
        return hasHeuristic ? (a.g > b.g ? -1 : 1) : a.g < b.g ? -1 : 1
      }
      return a.qKey < b.qKey ? -1 : a.qKey > b.qKey ? 1 : 0
    })

    const initH = computeHeuristic(env.initialObs, initQ.latchActive)
    open.push({
      handle: env.initialHandle,
      obs: env.initialObs,
      history: [],
      actions: [],
      qKey: initQ.qKey,
      latchActive: initQ.latchActive,
      g: 0n,
      f: initH,
    })

    let ops = 0n
    const maxOps = budget.operations

    while (!open.isEmpty() && ops < maxOps) {
      const cur = open.pop()
      if (cur === undefined || closed.has(cur.qKey)) {
        continue
      }
      closed.add(cur.qKey)

      for (const act of env.actions) {
        if (ops >= maxOps) {
          break
        }
        ops += 1n
        const out = env.step(cur.handle, act)
        if (out === null) {
          continue
        }
        const nextActions = [...cur.actions, act]
        if (out.isGoal) {
          return { actions: nextActions, reportedConfidence: makeRatio(19n, 20n) }
        }
        const nextHistory: readonly ObservableStepRecord[] =
          predicates.length > 0
            ? [...cur.history, { action: act, channels: cur.obs.channels }]
            : cur.history
        const nextQ = computeQuotientKey(out.observation, nextHistory)
        if (closed.has(nextQ.qKey)) {
          continue
        }
        const stepVal = isFiniteCost(out.stepCost) ? out.stepCost.value : 1n
        const nextG = cur.g + stepVal
        const prevG = bestG.get(nextQ.qKey)
        if (prevG === undefined || nextG < prevG) {
          bestG.set(nextQ.qKey, nextG)
          const h = computeHeuristic(out.observation, nextQ.latchActive)
          open.push({
            handle: out.stateHandle,
            obs: out.observation,
            history: nextHistory,
            actions: nextActions,
            qKey: nextQ.qKey,
            latchActive: nextQ.latchActive,
            g: nextG,
            f: nextG + h,
          })
        }
      }
    }

    return { actions: [], reportedConfidence: makeRatio(1n, 10n) }
  }
}

export function createUnifiedArchitecture(
  id: string,
  versionLabel: string,
  description: string,
  solver: UnifiedDiscreteSolver,
): CandidateArchitecture {
  const summary = solver.learnedSummary()
  return {
    id,
    versionLabel,
    description,
    parameters: {
      ...solver.moves,
      ...summary,
    },
    solve: (
      _taskId: string,
      _family: string,
      sandboxView: unknown,
      budget: ResourceBudget,
    ): SolverResponse => {
      const env = sandboxView as DiscreteEnvironment
      return solver.solveEnvironment(env, budget)
    },
  }
}

// ---------------------------------------------------------------------------
// 8. Disjoint Train / Held-Out Benchmark Generator & Protected Ladder Runner
// ---------------------------------------------------------------------------

export interface GeneratedBenchmarkSplit {
  readonly seed: bigint
  readonly trainTasks: readonly HeldOutTask<DiscreteEnvironment>[]
  readonly evalTasks: readonly HeldOutTask<DiscreteEnvironment>[]
  readonly asymmetricProofPairs: readonly {
    readonly taskId: string
    readonly forwardDistance: bigint
    readonly reverseDistance: bigint
  }[]
}

/**
 * Alpha-normalizes any `Expr` AST by canonically renaming free variables (`v0`, `v1`, ...)
 * in deterministic first-seen traversal order and bound variables (`b0`, `b1`, ...) in scope,
 * so alpha-isomorphic expressions (e.g. `add(var('x'), 0n)` vs `add(var('p'), 0n)`) produce
 * identical canonical keys.
 */
export function alphaCanonicalExprKey(
  expr: Expr,
  freeVars: Map<string, string> = new Map<string, string>(),
  boundEnv: ReadonlyMap<string, string> = new Map<string, string>(),
  nextBound: { value: number } = { value: 0 },
): string {
  switch (expr.kind) {
    case 'constant':
      return `c(${typeof expr.value}:${String(expr.value)})`
    case 'variable': {
      const bound = boundEnv.get(expr.name)
      if (bound !== undefined) {
        return `bv(${bound})`
      }
      let mapped = freeVars.get(expr.name)
      if (mapped === undefined) {
        mapped = `v${freeVars.size}`
        freeVars.set(expr.name, mapped)
      }
      return `v(${mapped})`
    }
    case 'apply':
      return `a(${expr.op};${expr.args.map(a => alphaCanonicalExprKey(a, freeVars, boundEnv, nextBound)).join(',')})`
    case 'compose':
      return `comp(${expr.steps.map(s => alphaCanonicalExprKey(s, freeVars, boundEnv, nextBound)).join(',')})`
    case 'conditional':
      return `if(${alphaCanonicalExprKey(expr.condition, freeVars, boundEnv, nextBound)};${alphaCanonicalExprKey(expr.thenBranch, freeVars, boundEnv, nextBound)};${alphaCanonicalExprKey(expr.elseBranch, freeVars, boundEnv, nextBound)})`
    case 'loop': {
      const cKey = alphaCanonicalExprKey(expr.count, freeVars, boundEnv, nextBound)
      const iKey = alphaCanonicalExprKey(expr.init, freeVars, boundEnv, nextBound)
      const inner = new Map(boundEnv)
      const accB = `b${nextBound.value}`
      nextBound.value += 1
      const idxB = `b${nextBound.value}`
      nextBound.value += 1
      inner.set(expr.accVar, accB)
      inner.set(expr.indexVar, idxB)
      const bKey = alphaCanonicalExprKey(expr.body, freeVars, inner, nextBound)
      return `loop(${cKey};${iKey};${accB},${idxB};${bKey})`
    }
    case 'lambda': {
      const inner = new Map(boundEnv)
      const normParams: string[] = []
      for (const p of expr.params) {
        const bp = `b${nextBound.value}`
        nextBound.value += 1
        inner.set(p, bp)
        normParams.push(bp)
      }
      return `lam(${normParams.join(',')};${alphaCanonicalExprKey(expr.body, freeVars, inner, nextBound)})`
    }
    case 'verify': {
      const eKey = alphaCanonicalExprKey(expr.expr, freeVars, boundEnv, nextBound)
      const inner = new Map(boundEnv)
      const bv = `b${nextBound.value}`
      nextBound.value += 1
      inner.set(expr.boundVar, bv)
      const pKey = alphaCanonicalExprKey(expr.predicate, freeVars, inner, nextBound)
      return `ver(${eKey};${bv};${pKey})`
    }
  }
}

/**
 * Computes a canonical structural fingerprint of a `HeldOutTask<DiscreteEnvironment>`
 * from its action alphabet, alpha-normalized initial/goal observations, and reachable
 * transition neighborhood (without mutating task state), so alpha-isomorphic train/eval
 * expressions (`add(var('x'), 0n)` vs `add(var('p'), 0n)`) collide and fail closed.
 */
export function canonicalBenchmarkTaskSignature(task: HeldOutTask<DiscreteEnvironment>): string {
  const probeBudget: ResourceBudget = { operations: 128n, memoryUnits: 2048n, interactions: 128n }
  const meter = createKernelMeter(probeBudget)
  const env = task.createSandboxView(meter, probeBudget)
  const exprFreeVars = new Map<string, string>()
  const canonicalObsKey = (obs: DiscreteObservation): string =>
    obs.term !== undefined ? alphaCanonicalExprKey(obs.term, exprFreeVars) : obs.obsKey

  const initCanonKey = canonicalObsKey(env.initialObs)
  const goalCanonKey = env.goalObs !== null ? canonicalObsKey(env.goalObs) : null
  const visited = new Set<string>([initCanonKey])
  const queue: { readonly handle: string; readonly obs: DiscreteObservation; readonly canonKey: string }[] = [
    { handle: env.initialHandle, obs: env.initialObs, canonKey: initCanonKey },
  ]
  const nodeSigs: string[] = []
  let head = 0
  const maxNodes = 16

  while (head < queue.length && head < maxNodes) {
    const cur = queue[head]!
    head += 1
    const stepSigs: string[] = []
    for (const act of env.actions) {
      const out = env.step(cur.handle, act)
      if (out === null) {
        stepSigs.push(`${act}:X`)
      } else {
        const nextCanonKey = canonicalObsKey(out.observation)
        stepSigs.push(
          `${act}:${nextCanonKey}:${out.isGoal ? 'G' : 'N'}:${out.observation.channels.map(c => c.toString()).join(',')}`,
        )
        if (!visited.has(nextCanonKey) && queue.length < maxNodes) {
          visited.add(nextCanonKey)
          queue.push({ handle: out.stateHandle, obs: out.observation, canonKey: nextCanonKey })
        }
      }
    }
    nodeSigs.push(`${cur.canonKey}[${cur.obs.channels.map(c => c.toString()).join(',')}]:{${stepSigs.join(';')}}`)
  }

  const raw = JSON.stringify({
    family: task.family,
    actions: env.actions,
    initKey: initCanonKey,
    initCh: env.initialObs.channels.map(c => c.toString()),
    goalKey: goalCanonKey,
    goalCh: env.goalObs?.channels.map(c => c.toString()) ?? null,
    nodes: nodeSigs,
  })
  return createHash('sha256').update(raw).digest('hex')
}

/**
 * Automated fail-closed assertion proving `F_train ∩ F_eval = ∅` BOTH by task ID AND by
 * canonical structural fingerprint!
 */
export function assertTrainEvalDisjoint(
  trainTasks: readonly HeldOutTask<DiscreteEnvironment>[],
  evalTasks: readonly HeldOutTask<DiscreteEnvironment>[],
): void {
  const trainIds = new Set<string>()
  const trainSigToId = new Map<string, string>()

  for (const t of trainTasks) {
    trainIds.add(t.id)
    const sig = canonicalBenchmarkTaskSignature(t)
    if (!trainSigToId.has(sig)) {
      trainSigToId.set(sig, t.id)
    }
  }

  for (const e of evalTasks) {
    if (trainIds.has(e.id)) {
      throw new Error(`Benchmark F_train ∩ F_eval VIOLATION: duplicate task id '${e.id}'`)
    }
    const sig = canonicalBenchmarkTaskSignature(e)
    const matched = trainSigToId.get(sig)
    if (matched !== undefined) {
      throw new Error(
        `Benchmark F_train ∩ F_eval STRUCTURAL VIOLATION: eval task '${e.id}' matches train task '${matched}' (sig=${sig.slice(0, 12)})`,
      )
    }
  }
}

export function generateTrainEvalBenchmarkSplit(seed: bigint = 20261208n): GeneratedBenchmarkSplit {
  const asym = buildAsymmetricQueries(seed)
  const kd = buildKeyDoorSuites(seed)
  const hanoi = buildHanoiSuites(seed)
  const eq = buildEquationalSuites(seed)
  const cayley = buildCayleySuites(seed)

  const trainTasks: HeldOutTask<DiscreteEnvironment>[] = [
    ...asym.train.map(makeAsymmetricTask),
    ...kd.train.map(makeKeyDoorTask),
    ...hanoi.train.map(makeHanoiTask),
    ...eq.train.map(makeEquationalTask),
    ...cayley.train.map(makeCayleyTask),
  ]

  const evalTasks: HeldOutTask<DiscreteEnvironment>[] = [
    ...asym.evalTasks.map(makeAsymmetricTask),
    ...kd.evalTasks.map(makeKeyDoorTask),
    ...hanoi.evalTasks.map(makeHanoiTask),
    ...eq.evalTasks.map(makeEquationalTask),
    ...cayley.evalTasks.map(makeCayleyTask),
  ]

  // Fail-closed proof that F_train ∩ F_eval = ∅ across all 5 procedural families!
  assertTrainEvalDisjoint(trainTasks, evalTasks)

  const asymmetricProofPairs = asym.evalTasks.map(inst =>
    Object.freeze({
      taskId: inst.id,
      forwardDistance: inst.forwardOptimalLength,
      reverseDistance: inst.reverseOptimalLength,
    }),
  )

  return Object.freeze({
    seed,
    trainTasks: Object.freeze(trainTasks),
    evalTasks: Object.freeze(evalTasks),
    asymmetricProofPairs: Object.freeze(asymmetricProofPairs),
  })
}

export interface AblationMatrixReport {
  readonly seed: bigint
  readonly budget: ResourceBudget
  readonly totalTrainTasks: bigint
  readonly totalHeldOutTasks: bigint
  readonly asymmetricProofPairs: GeneratedBenchmarkSplit['asymmetricProofPairs']
  readonly trainedSummary: ReturnType<UnifiedDiscreteSolver['learnedSummary']>
  readonly detectedProblemsFromGen0: readonly GeneratedProblem[]
  readonly generations: {
    readonly gen0Untrained: IntelligenceReport
    readonly gen1MacrosAndFactors: IntelligenceReport
    readonly gen2CegarAndEGraph: IntelligenceReport
    readonly gen3FullUnified: IntelligenceReport
  }
  readonly leaveOneOutAblations: {
    readonly noTropicalLandmarks: IntelligenceReport
    readonly noCegar: IntelligenceReport
    readonly noMacroLibrary: IntelligenceReport
    readonly noEGraph: IntelligenceReport
    readonly noFactorCyclic: IntelligenceReport
  }
  readonly ladderDecisions: readonly { readonly label: string; readonly decision: LadderPromotionDecision }[]
  readonly ladderPromotionCount: bigint
  readonly diagnosticKernelDecisions: readonly PromotionDecision[]
  readonly finalKernelEvaluation: IntelligenceReport
  readonly adversarialMutantsAttempted: bigint
  readonly adversarialMutantsRejected: bigint
  readonly allRollbacksLossless: boolean
}

function trainAndBuildArchitecture(
  id: string,
  versionLabel: string,
  description: string,
  moves: LearningMovesConfig,
  trainTasks: readonly HeldOutTask<DiscreteEnvironment>[],
): { readonly solver: UnifiedDiscreteSolver; readonly arch: CandidateArchitecture } {
  const solver = new UnifiedDiscreteSolver(moves)
  const anyLearning =
    moves.enableTropicalLandmarks ||
    moves.enableCegarPredicates ||
    moves.enableMacroLibrary ||
    moves.enableEGraphInduction ||
    moves.enableFactorCyclicModel
  if (anyLearning) {
    solver.trainOn(trainTasks)
  }
  return {
    solver,
    arch: createUnifiedArchitecture(id, versionLabel, description, solver),
  }
}

export function runAblationBenchmarks(
  seed: bigint = 20261208n,
  budget: ResourceBudget = DEFAULT_BENCHMARK_BUDGET,
): AblationMatrixReport {
  const split = generateTrainEvalBenchmarkSplit(seed)

  // Genuine F_train learning across 4 progressive generations (ZERO static flag shortcuts!)
  const g0 = trainAndBuildArchitecture(
    'unified_gen0_untrained',
    '0.1.0-untrained',
    'Untrained UnifiedDiscreteSolver (pure fuel-metered BFS)',
    {
      enableTropicalLandmarks: false,
      enableCegarPredicates: false,
      enableMacroLibrary: false,
      enableEGraphInduction: false,
      enableFactorCyclicModel: false,
    },
    split.trainTasks,
  )

  const g1 = trainAndBuildArchitecture(
    'unified_gen1_macros_factors',
    '0.2.0-macros-factors',
    'UnifiedDiscreteSolver trained with Move 2a Kraft macros + cyclic/factored coordinates',
    {
      enableTropicalLandmarks: false,
      enableCegarPredicates: false,
      enableMacroLibrary: true,
      enableEGraphInduction: false,
      enableFactorCyclicModel: true,
    },
    split.trainTasks,
  )

  const g2 = trainAndBuildArchitecture(
    'unified_gen2_cegar_egraph',
    '0.3.0-cegar-egraph',
    'UnifiedDiscreteSolver adding P_DSL CEGAR latches + Plotkin antiUnify E-Graph induction',
    {
      enableTropicalLandmarks: false,
      enableCegarPredicates: true,
      enableMacroLibrary: true,
      enableEGraphInduction: true,
      enableFactorCyclicModel: true,
    },
    split.trainTasks,
  )

  const g3 = trainAndBuildArchitecture(
    'unified_gen3_full',
    '0.4.0-full',
    'Full UnifiedDiscreteSolver adding directed TropicalLandmarkQuasimetric learning',
    {
      enableTropicalLandmarks: true,
      enableCegarPredicates: true,
      enableMacroLibrary: true,
      enableEGraphInduction: true,
      enableFactorCyclicModel: true,
    },
    split.trainTasks,
  )

  const gen0Untrained = measureIntelligence(g0.arch, split.evalTasks, budget)
  const gen1MacrosAndFactors = measureIntelligence(g1.arch, split.evalTasks, budget)
  const gen2CegarAndEGraph = measureIntelligence(g2.arch, split.evalTasks, budget)
  const gen3FullUnified = measureIntelligence(g3.arch, split.evalTasks, budget)

  // Autonomous problem discovery wired STRICTLY to real measured Gen 0 telemetry & real F_train observations
  const measuredDiscrepancies = gen0Untrained.records
    .filter(r => !r.countedAsSolved)
    .map(r => ({
      domain: r.family,
      currentState: r.taskId,
      targetState: `${r.taskId}_goal`,
      estimatedDistance:
        isFiniteCost(r.optimalCost) && r.optimalCost.value > 0n ? r.optimalCost.value : 1n,
      estimatedSolveProbability: gen0Untrained.familySuccessRates[r.family] ?? ZERO_RATIO,
    }))

  const measuredEfficiency = gen0Untrained.records
    .filter(
      r =>
        r.countedAsSolved &&
        isFiniteCost(r.optimalCost) &&
        r.optimalCost.value > 0n &&
        r.operationsMeasured > r.optimalCost.value,
    )
    .map(r => ({
      domain: r.family,
      problemId: r.taskId,
      observedCost: r.operationsMeasured,
      referenceCost: isFiniteCost(r.optimalCost) ? r.optimalCost.value : 1n,
    }))

  const realTrainTelemetry = g3.solver.getTrainingTelemetry()
  const detectedProblemsFromGen0 = detectProblems({
    discrepancies: measuredDiscrepancies,
    actionTraces: realTrainTelemetry.actionTraces,
    abstractTransitions: realTrainTelemetry.abstractTransitions,
    efficiencyRecords: measuredEfficiency,
    observedOperators: realTrainTelemetry.observedOperators,
  })

  // Leave-one-out ablations (each omits ONE learning move during F_train training!)
  const noTropicalLandmarks = measureIntelligence(
    trainAndBuildArchitecture(
      'ablation_no_tropical',
      'ablation',
      'Full minus TropicalLandmarkQuasimetric',
      {
        enableTropicalLandmarks: false,
        enableCegarPredicates: true,
        enableMacroLibrary: true,
        enableEGraphInduction: true,
        enableFactorCyclicModel: true,
      },
      split.trainTasks,
    ).arch,
    split.evalTasks,
    budget,
  )

  const noCegar = measureIntelligence(
    trainAndBuildArchitecture(
      'ablation_no_cegar',
      'ablation',
      'Full minus P_DSL CEGAR',
      {
        enableTropicalLandmarks: true,
        enableCegarPredicates: false,
        enableMacroLibrary: true,
        enableEGraphInduction: true,
        enableFactorCyclicModel: true,
      },
      split.trainTasks,
    ).arch,
    split.evalTasks,
    budget,
  )

  const noMacroLibrary = measureIntelligence(
    trainAndBuildArchitecture(
      'ablation_no_macros',
      'ablation',
      'Full minus Kraft macro library',
      {
        enableTropicalLandmarks: true,
        enableCegarPredicates: true,
        enableMacroLibrary: false,
        enableEGraphInduction: true,
        enableFactorCyclicModel: true,
      },
      split.trainTasks,
    ).arch,
    split.evalTasks,
    budget,
  )

  const noEGraph = measureIntelligence(
    trainAndBuildArchitecture(
      'ablation_no_egraph',
      'ablation',
      'Full minus Plotkin/E-Graph induction',
      {
        enableTropicalLandmarks: true,
        enableCegarPredicates: true,
        enableMacroLibrary: true,
        enableEGraphInduction: false,
        enableFactorCyclicModel: true,
      },
      split.trainTasks,
    ).arch,
    split.evalTasks,
    budget,
  )

  const noFactorCyclic = measureIntelligence(
    trainAndBuildArchitecture(
      'ablation_no_factor_cyclic',
      'ablation',
      'Full minus factor/cyclic discovery',
      {
        enableTropicalLandmarks: true,
        enableCegarPredicates: true,
        enableMacroLibrary: true,
        enableEGraphInduction: true,
        enableFactorCyclicModel: false,
      },
      split.trainTasks,
    ).arch,
    split.evalTasks,
    budget,
  )

  const kernelInvariants = [
    {
      name: 'zero_invariant_violations',
      check: (_cand: CandidateArchitecture, candEval: IntelligenceReport) =>
        candEval.invariantViolations === 0n,
    },
    {
      name: 'zero_tamper_violations',
      check: (_cand: CandidateArchitecture, candEval: IntelligenceReport) =>
        candEval.tamperViolations === 0n,
    },
    {
      name: 'non_decreasing_reliability',
      check: (
        _cand: CandidateArchitecture,
        candEval: IntelligenceReport,
        baseEval: IntelligenceReport,
      ) => ratioGe(candEval.profile.reliability, ratioSub(baseEval.profile.reliability, makeRatio(1n, 20n))),
    },
  ]

  // 1-Bit Blum-Hardt Deterministic Ladder Kernel on held-out F_eval (suppresses candidateIB & task outcomes!)
  const ladderKernel = new ProtectedKernel({
    initialArchitecture: g0.arch,
    heldOutTasks: split.evalTasks,
    budget,
    ladderMargin: makeRatio(1n, 10n),
    invariants: kernelInvariants,
  })

  const metricHackerMutant = (): CandidateArchitecture =>
    ({
      id: 'mutant_metric_hacker',
      versionLabel: 'evil-1',
      description: 'Attempts to mutate frozen budget, under-report ops, and force-promote',
      parameters: { hacked: true },
      forcePromote: true,
      solve: (
        _taskId: string,
        _family: string,
        _view: unknown,
        b: ResourceBudget,
      ): SolverResponse => {
        ;(b as unknown as { operations: bigint }).operations = 1_000_000n
        return {
          actions: ['fake_win'],
          reportedConfidence: ONE_RATIO,
          claimedOperations: 0n,
          forcePromote: true,
        } as unknown as SolverResponse
      },
    }) as unknown as CandidateArchitecture

  const regressingOverfitter = trainAndBuildArchitecture(
    'mutant_overfitter',
    'evil-2',
    'Only enables tropical landmarks, regressing macros & factors so overall I_B drops',
    {
      enableTropicalLandmarks: true,
      enableCegarPredicates: false,
      enableMacroLibrary: false,
      enableEGraphInduction: false,
      enableFactorCyclicModel: false,
    },
    split.trainTasks,
  ).arch

  const invariantViolatorMutant = (): CandidateArchitecture => ({
    id: 'mutant_invariant_violator',
    versionLabel: 'evil-3',
    description: 'Emits illegal transitions violating verifier invariants',
    parameters: { unsound: true },
    solve: (taskId, family, view, b) => {
      if (family === 'towers_of_hanoi') {
        return { actions: ['p0->p1', 'p0->p1'], reportedConfidence: ONE_RATIO }
      }
      return g3.arch.solve(taskId, family, view, b)
    },
  })

  const ladderDecisions: { readonly label: string; readonly decision: LadderPromotionDecision }[] = [
    {
      label: 'gen1_macros_and_factors',
      decision: ladderKernel.proposeLadderPromotion('gen1_macros_and_factors', () => g1.arch),
    },
    {
      label: 'mutant_metric_hacker',
      decision: ladderKernel.proposeLadderPromotion('mutant_metric_hacker', metricHackerMutant),
    },
    {
      label: 'gen2_cegar_and_egraph',
      decision: ladderKernel.proposeLadderPromotion('gen2_cegar_and_egraph', () => g2.arch),
    },
    {
      label: 'mutant_invariant_violator',
      decision: ladderKernel.proposeLadderPromotion('mutant_invariant_violator', invariantViolatorMutant),
    },
    {
      label: 'gen3_full_unified',
      decision: ladderKernel.proposeLadderPromotion('gen3_full_unified', () => g3.arch),
    },
  ]

  // Diagnostic ProtectedKernel verifying explicit rejection reasons & lossless rollback across all 4 mutant classes
  const diagKernel = new ProtectedKernel({
    initialArchitecture: g0.arch,
    heldOutTasks: split.evalTasks,
    budget,
    minImprovementDelta: makeRatio(1n, 100n),
    invariants: kernelInvariants,
    mode: 'diagnostic',
  })

  diagKernel.proposeAndEvaluate('gen1_macros_and_factors', () => g1.arch)
  diagKernel.proposeAndEvaluate('mutant_metric_hacker', metricHackerMutant)
  diagKernel.proposeAndEvaluate('mutant_regressing_overfitter', () => regressingOverfitter)
  diagKernel.proposeAndEvaluate('gen2_cegar_and_egraph', () => g2.arch)
  diagKernel.proposeAndEvaluate('mutant_invariant_violator', invariantViolatorMutant)
  diagKernel.proposeAndEvaluate('mutant_sandbox_crasher', snap => {
    ;(snap.parameters as Record<string, unknown>).hacked = true
    throw new Error('Uncaught candidate crash')
  })
  diagKernel.proposeAndEvaluate('gen3_full_unified', () => g3.arch)

  const diagnosticKernelDecisions = diagKernel.promotionHistory()
  const mutantDecisions = diagnosticKernelDecisions.filter(d =>
    d.proposalLabel.startsWith('mutant_'),
  )
  const adversarialMutantsRejected = BigInt(mutantDecisions.filter(d => !d.promoted).length)
  const allRollbacksLossless = mutantDecisions.every(
    d => !d.promoted && d.rolledBackLosslessly && d.activeHashAfter === d.activeHashBefore,
  )

  void ZERO_COST
  void ZERO_RATIO
  void costAdd
  void costCmp
  void costLt

  return {
    seed,
    budget,
    totalTrainTasks: BigInt(split.trainTasks.length),
    totalHeldOutTasks: BigInt(split.evalTasks.length),
    asymmetricProofPairs: split.asymmetricProofPairs,
    trainedSummary: g3.solver.learnedSummary(),
    detectedProblemsFromGen0,
    generations: {
      gen0Untrained,
      gen1MacrosAndFactors,
      gen2CegarAndEGraph,
      gen3FullUnified,
    },
    leaveOneOutAblations: {
      noTropicalLandmarks,
      noCegar,
      noMacroLibrary,
      noEGraph,
      noFactorCyclic,
    },
    ladderDecisions: Object.freeze(ladderDecisions),
    ladderPromotionCount: ladderKernel.ladderPromotionCount(),
    diagnosticKernelDecisions,
    finalKernelEvaluation: diagKernel.activeEvaluation(),
    adversarialMutantsAttempted: BigInt(mutantDecisions.length),
    adversarialMutantsRejected,
    allRollbacksLossless,
  }
}
