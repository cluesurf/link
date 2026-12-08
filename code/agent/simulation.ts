/**
 * Honest Head-to-Head Multi-Domain Evolution Simulator for @cluesurf/link.
 *
 * Compares four architectures under the EXACT same ground-truth verifier V,
 * unbypassable BigInt fuel meter (`createFuelMeteredStep`), matched per-task fuel budget
 * and `F_train` access, and strictly single-shot final evaluation on held-out `F_eval`
 * (24 unseen tasks across 4 core domains + 1 completely withheld transfer suite):
 *
 *   1. GreedySurfaceBaseline  - trained on F_train (surface state-action table + beam-4
 *                               greedy search on observable surfaceHeuristic)
 *   2. SymmetricL1Baseline    - trained on F_train (symmetric/additive L_1 potential on
 *                               fixed coarse observations + BinaryMinHeap A*; naturally
 *                               exhibits the proved L_1 Zero-Curl Obstruction on cycles)
 *   3. GreedyWidth1Link       - Full LinkAgent (CEGAR P_DSL, Refutable Equate, Tropical L_inf,
 *                               Ski-Rental Compose, Plotkin LGG) with frontierWidth = 1n
 *   4. EvolvingLinkAgent      - Identical LinkAgent with frontierWidth = 4n Bitmask Pareto
 *                               frontier (zero artificial handicapping of width-1!)
 *
 * 100% strictly discrete, 100% deterministic: zero floats, zero randomness, zero wall-clock timers,
 * zero hidden-state predicate catalogs, zero F_eval leakage during training!
 */

import { createHash } from 'node:crypto'
import {
  type AgentState,
  BinaryMinHeap,
  type CausalAuditReport,
  type DiscreteProblem,
  type EvaluationReport,
  type FiniteBeliefSet,
  type GenerationTelemetry,
  MetaEvolutionEngine,
  type MeteredSolverFn,
  type ObservableObservation,
  type PrimitiveAction,
  ProtectedEvaluationBoundary,
  auditCapability,
  beliefFromKeys,
  beliefObservation,
  bigintAbs,
  createInitialAgent,
  createMeteredProblem,
  formatExactPercent,
  formatRatio,
} from './link-agent'

export const DEFAULT_STEP_BUDGET = 320n

export const DOMAIN_A = 'A:CyclicKeyDoor'
export const DOMAIN_B = 'B:Hierarchical'
export const DOMAIN_C = 'C:Equational'
export const DOMAIN_D = 'D:PartialObs'
export const DOMAIN_E = 'E:WithheldTransfer'

// ============================================================================
// 1. Domain A — Directed Cyclic Key-Door Worlds (Zero Hidden-Key Leakage!)
// ============================================================================

export interface CyclicKeyDoorSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly ringSize: number
  readonly keyPosA: number
  readonly keyPosB: number | null
  readonly doorPos: number
  readonly actionLabels?: {
    readonly fwd: string
    readonly chute: string
    readonly takeKey: string
    readonly unlock: string
  }
}

export function makeCyclicKeyDoorProblem(spec: CyclicKeyDoorSpec): DiscreteProblem {
  const labels = spec.actionLabels ?? {
    fwd: 'fwd',
    chute: 'chute',
    takeKey: 'take_key',
    unlock: 'unlock',
  }

  const actions: PrimitiveAction[] = [
    { id: labels.chute, cost: 1n },
    { id: labels.fwd, cost: 1n },
    { id: labels.takeKey, cost: 1n },
    { id: labels.unlock, cost: 1n },
  ]

  const parse = (
    key: string,
  ): { readonly chamber: number; readonly ka: number; readonly kb: number; readonly done: number } => {
    const parts = key.split('_')
    return {
      chamber: Number(parts[0]?.slice(1) ?? '0'),
      ka: Number(parts[1]?.slice(2) ?? '0'),
      kb: Number(parts[2]?.slice(2) ?? '0'),
      done: Number(parts[3]?.slice(4) ?? '0'),
    }
  }

  const encode = (chamber: number, ka: number, kb: number, done: number): string =>
    `c${chamber}_ka${ka}_kb${kb}_done${done}`

  const step = (stateKey: string, actionId: string): string | null => {
    const { chamber, ka, kb, done } = parse(stateKey)
    if (done === 1) {
      return null
    }
    if (actionId === labels.fwd) {
      return encode((chamber + 1) % spec.ringSize, ka, kb, 0)
    }
    if (actionId === labels.chute) {
      // One-way surface-distance trap chute straight to doorPos without keys
      if (chamber === 0) {
        return encode(spec.doorPos, ka, kb, 0)
      }
      return null
    }
    if (actionId === labels.takeKey) {
      if (chamber === spec.keyPosA && ka === 0) {
        return encode(chamber, 1, kb, 0)
      }
      if (spec.keyPosB !== null && chamber === spec.keyPosB && kb === 0) {
        return encode(chamber, ka, 1, 0)
      }
      return null
    }
    if (actionId === labels.unlock) {
      const hasAllKeys = ka === 1 && (spec.keyPosB === null || kb === 1)
      if (chamber === spec.doorPos && hasAllKeys) {
        return encode(chamber, ka, kb, 1)
      }
      return null
    }
    return null
  }

  // Strictly hides ka and kb! Exposes ONLY [chamber, done].
  const observe = (stateKey: string): ObservableObservation => {
    const { chamber, done } = parse(stateKey)
    return {
      key: `c${chamber}:d${done}`,
      channels: [BigInt(chamber), BigInt(done)],
    }
  }

  const isGoal = (stateKey: string): boolean => parse(stateKey).done === 1

  const doorBig = BigInt(spec.doorPos)
  const surfaceHeuristic = (obs: ObservableObservation): bigint => {
    const chamber = obs.channels[0] ?? 0n
    const done = obs.channels[1] ?? 0n
    if (done === 1n) return 0n
    return bigintAbs(doorBig - chamber)
  }

  const startKey = encode(0, 0, 0, 0)
  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
  }
}

// ============================================================================
// 2. Domain B — Compositional Hierarchical Worlds (Hanoi & Multi-Stage Locks)
// ============================================================================

export interface HanoiSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly numDisks: number
  readonly startPeg: number
  readonly goalPeg: number
  readonly initialPegs?: readonly number[]
  readonly actionLabels?: readonly [string, string, string, string, string, string]
}

const PEGS: readonly (readonly [number, number])[] = [
  [0, 1],
  [0, 2],
  [1, 0],
  [1, 2],
  [2, 0],
  [2, 1],
]

export function makeHanoiProblem(spec: HanoiSpec): DiscreteProblem {
  const labels = spec.actionLabels ?? ['m01', 'm02', 'm10', 'm12', 'm20', 'm21']
  const labelToPair = new Map<string, readonly [number, number]>()
  const actions: PrimitiveAction[] = []

  for (let i = 0; i < PEGS.length; i += 1) {
    const lbl = labels[i]
    const pair = PEGS[i]
    if (lbl !== undefined && pair !== undefined) {
      labelToPair.set(lbl, pair)
      actions.push({ id: lbl, cost: 1n })
    }
  }

  const parse = (key: string): number[] => key.split(',').map(Number)
  const encode = (pegs: readonly number[]): string => pegs.join(',')

  const startPegs =
    spec.initialPegs !== undefined
      ? [...spec.initialPegs]
      : Array.from({ length: spec.numDisks }, () => spec.startPeg)
  const startKey = encode(startPegs)
  const goalKey = encode(Array.from({ length: spec.numDisks }, () => spec.goalPeg))

  const step = (stateKey: string, actionId: string): string | null => {
    const pair = labelToPair.get(actionId)
    if (pair === undefined) return null
    const [fromPeg, toPeg] = pair
    const pegs = parse(stateKey)

    let topFrom = -1
    let topTo = -1
    for (let d = 0; d < pegs.length; d += 1) {
      if (topFrom === -1 && pegs[d] === fromPeg) {
        topFrom = d
      }
      if (topTo === -1 && pegs[d] === toPeg) {
        topTo = d
      }
    }
    if (topFrom === -1) return null
    if (topTo !== -1 && topFrom > topTo) return null

    const next = [...pegs]
    next[topFrom] = toPeg
    return encode(next)
  }

  const observe = (stateKey: string): ObservableObservation => ({
    key: stateKey,
    channels: parse(stateKey).map(p => BigInt(p)),
  })

  const isGoal = (stateKey: string): boolean => stateKey === goalKey

  const goalPegBig = BigInt(spec.goalPeg)
  const surfaceHeuristic = (obs: ObservableObservation): bigint => {
    let off = 0n
    for (const c of obs.channels) {
      if (c !== goalPegBig) off += 1n
    }
    return off
  }

  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
  }
}

export interface MultiStageLockSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly stages: number
}

export function makeMultiStageLockProblem(spec: MultiStageLockSpec): DiscreteProblem {
  const actions: PrimitiveAction[] = [
    { id: 'align', cost: 1n },
    { id: 'latch', cost: 1n },
    { id: 'nudge_a', cost: 1n },
    { id: 'nudge_b', cost: 1n },
    { id: 'nudge_c', cost: 1n },
    { id: 'nudge_d', cost: 1n },
    { id: 'nudge_e', cost: 1n },
    { id: 'nudge_f', cost: 1n },
    { id: 'nudge_g', cost: 1n },
    { id: 'nudge_h', cost: 1n },
    { id: 'seat', cost: 1n },
    { id: 'verify_pin', cost: 1n },
  ]

  const stageSequence = ['align', 'seat', 'latch', 'verify_pin']

  const parse = (key: string): { readonly stage: number; readonly sub: number } => {
    const parts = key.split('_')
    return {
      stage: Number(parts[0]?.slice(2) ?? '0'),
      sub: Number(parts[1]?.slice(3) ?? '0'),
    }
  }
  const encode = (stage: number, sub: number): string => `st${stage}_sub${sub}`

  const step = (stateKey: string, actionId: string): string | null => {
    const { stage, sub } = parse(stateKey)
    if (stage >= spec.stages) return null
    const expected = stageSequence[sub]
    if (actionId === expected) {
      if (sub === stageSequence.length - 1) {
        return encode(stage + 1, 0)
      }
      return encode(stage, sub + 1)
    }
    return encode(stage, 0)
  }

  const observe = (stateKey: string): ObservableObservation => {
    const { stage, sub } = parse(stateKey)
    return {
      key: stateKey,
      channels: [BigInt(stage), BigInt(sub)],
    }
  }

  const isGoal = (stateKey: string): boolean => parse(stateKey).stage === spec.stages

  const stagesBig = BigInt(spec.stages)
  const surfaceHeuristic = (obs: ObservableObservation): bigint => {
    const stage = obs.channels[0] ?? 0n
    return stage >= stagesBig ? 0n : (stagesBig - stage) * 4n
  }

  const startKey = encode(0, 0)
  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
  }
}

// ============================================================================
// 3. Domain C — Equational Algebraic/Rewrite Worlds (also E3 Signal-Filter)
// ============================================================================

export interface EquationalRewriteSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly modA: number
  readonly modB: number
  readonly modC: number
  readonly goalA: number
  readonly goalB: number
  readonly goalC: number
  readonly maxExecCost: bigint
  readonly actionLabels?: {
    readonly incA: string
    readonly incB: string
    readonly incC: string
    readonly heavy2A: string
    readonly heavy3A: string
    readonly heavyAB: string
    readonly heavy2B: string
    readonly heavy2C: string
    readonly fast3A: string
    readonly syncAB: string
    readonly flipB: string
    readonly fast2C: string
  }
}

export function makeEquationalRewriteProblem(spec: EquationalRewriteSpec): DiscreteProblem {
  const lbl = spec.actionLabels ?? {
    incA: 'inc_a',
    incB: 'inc_b',
    incC: 'inc_c',
    heavy2A: 'heavy_2a',
    heavy3A: 'heavy_3a',
    heavyAB: 'heavy_ab',
    heavy2B: 'heavy_2b',
    heavy2C: 'heavy_2c',
    fast3A: 'fast_3a',
    syncAB: 'sync_ab',
    flipB: 'flip_b',
    fast2C: 'fast_2c',
  }

  // Dominated heavy operators cost 3n (strictly worse than fast_* cost 2n, yet below maxExecCost),
  // so unreduced Dijkstra without Refutable Equate + commuting partial-order reduction hits B!
  const actions: PrimitiveAction[] = [
    { id: lbl.fast2C, cost: 2n },
    { id: lbl.fast3A, cost: 2n },
    { id: lbl.flipB, cost: 2n },
    { id: lbl.heavy2A, cost: 6n },
    { id: lbl.heavy2B, cost: 3n },
    { id: lbl.heavy2C, cost: 3n },
    { id: lbl.heavy3A, cost: 3n },
    { id: lbl.heavyAB, cost: 3n },
    { id: lbl.incA, cost: 5n },
    { id: lbl.incB, cost: 5n },
    { id: lbl.incC, cost: 5n },
    { id: lbl.syncAB, cost: 2n },
  ]

  const parse = (key: string): { readonly a: number; readonly b: number; readonly c: number } => {
    const parts = key.split('_')
    return {
      a: Number(parts[0]?.slice(1) ?? '0'),
      b: Number(parts[1]?.slice(1) ?? '0'),
      c: Number(parts[2]?.slice(1) ?? '0'),
    }
  }
  const encode = (a: number, b: number, c: number): string => `a${a}_b${b}_c${c}`

  const step = (stateKey: string, actionId: string): string | null => {
    const { a, b, c } = parse(stateKey)
    if (actionId === lbl.incA) return encode((a + 1) % spec.modA, b, c)
    if (actionId === lbl.incB) return encode(a, (b + 1) % spec.modB, c)
    if (actionId === lbl.incC) return encode(a, b, (c + 1) % spec.modC)
    if (actionId === lbl.heavy2A) return encode((a + 2) % spec.modA, b, c)
    if (actionId === lbl.heavy3A || actionId === lbl.fast3A) {
      return encode((a + 3) % spec.modA, b, c)
    }
    if (actionId === lbl.heavyAB || actionId === lbl.syncAB) {
      return encode((a + 3) % spec.modA, (b + 1) % spec.modB, c)
    }
    if (actionId === lbl.heavy2B || actionId === lbl.flipB) {
      return encode(a, (b + 2) % spec.modB, c)
    }
    if (actionId === lbl.heavy2C || actionId === lbl.fast2C) {
      return encode(a, b, (c + 2) % spec.modC)
    }
    return null
  }

  const observe = (stateKey: string): ObservableObservation => {
    const { a, b, c } = parse(stateKey)
    return {
      key: stateKey,
      channels: [BigInt(a), BigInt(b), BigInt(c)],
    }
  }

  const isGoal = (stateKey: string): boolean => {
    const { a, b, c } = parse(stateKey)
    return a === spec.goalA && b === spec.goalB && c === spec.goalC
  }

  const gA = BigInt(spec.goalA)
  const gB = BigInt(spec.goalB)
  const gC = BigInt(spec.goalC)
  const surfaceHeuristic = (obs: ObservableObservation): bigint =>
    bigintAbs(gA - (obs.channels[0] ?? 0n)) +
    bigintAbs(gB - (obs.channels[1] ?? 0n)) +
    bigintAbs(gC - (obs.channels[2] ?? 0n))

  const startKey = encode(0, 0, 0)
  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
    maxExecCost: spec.maxExecCost,
  }
}

// ============================================================================
// 4. Domain D — Partial-Observation Belief Worlds Pow(S) (Zero Hidden Mode Leak!)
// ============================================================================

export interface PartialObsHomingSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly trackLen: number
  readonly numModes: number
  readonly actionLabels?: {
    readonly fwd: string
    readonly back: string
    readonly clampLow: string
    readonly clampZero: string
    readonly unlock0: string
    readonly unlock1: string
  }
}

export function makePartialObsHomingProblem(spec: PartialObsHomingSpec): DiscreteProblem {
  const lbl = spec.actionLabels ?? {
    fwd: 'fwd',
    back: 'back',
    clampLow: 'clamp_low',
    clampZero: 'clamp_zero',
    unlock0: 'unlock_0',
    unlock1: 'unlock_1',
  }

  const actions: PrimitiveAction[] = [
    { id: lbl.back, cost: 1n },
    { id: lbl.clampLow, cost: 1n },
    { id: lbl.clampZero, cost: 1n },
    { id: lbl.fwd, cost: 1n },
    { id: lbl.unlock0, cost: 1n },
    { id: lbl.unlock1, cost: 1n },
  ]

  const parse = (key: string): { readonly pos: number; readonly mode: number } => {
    const parts = key.split('_')
    return {
      pos: Number(parts[0]?.slice(1) ?? '0'),
      mode: Number(parts[1]?.slice(1) ?? '0'),
    }
  }
  const encode = (pos: number, mode: number): string => `p${pos}_m${mode}`

  const step = (stateKey: string, actionId: string): string | null => {
    const { pos, mode } = parse(stateKey)
    if (pos >= spec.trackLen) return null

    if (actionId === lbl.fwd) {
      if (pos < spec.trackLen - 1) return encode(pos + 1, mode)
      return null
    }
    if (actionId === lbl.back) {
      if (pos > 0) return encode(pos - 1, mode)
      return null
    }
    if (actionId === lbl.clampLow) {
      if (pos === 0) {
        return encode(0, mode >> 1)
      }
      return null
    }
    if (actionId === lbl.clampZero) {
      if (pos === 0) {
        return encode(0, mode <= 1 ? 0 : mode)
      }
      return null
    }
    if (actionId === lbl.unlock0) {
      if (pos === spec.trackLen - 1 && mode === 0) {
        return encode(spec.trackLen, 0)
      }
      return null
    }
    if (actionId === lbl.unlock1) {
      if (pos === spec.trackLen - 1 && mode === 1) {
        return encode(spec.trackLen, 1)
      }
      return null
    }
    return null
  }

  // Strictly hides hidden `mode`! Exposes ONLY [pos].
  const observe = (stateKey: string): ObservableObservation => {
    const pos = parse(stateKey).pos
    return {
      key: `p${pos}`,
      channels: [BigInt(pos)],
    }
  }

  const isGoal = (stateKey: string): boolean => parse(stateKey).pos === spec.trackLen

  const lenBig = BigInt(spec.trackLen)
  const surfaceHeuristic = (obs: ObservableObservation): bigint => {
    const pos = obs.channels[0] ?? 0n
    return pos >= lenBig ? 0n : lenBig - pos
  }

  const initialBeliefKeys = Array.from({ length: spec.numModes }, (_, m) => encode(0, m))

  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey: initialBeliefKeys[0] ?? 'p0_m0',
    initialBeliefKeys,
    actions,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
  }
}

/**
 * 15-State Probe-Collision Soundness Counterexample for Stratified Refutable Equate:
 *   - `fast_step` (cost 1n) and `safe_heavy` (cost 3n) agree identically on s0..s11.
 *   - Any probe window on s0..s9 hypothesizes `safe_heavy ~> fast_step`.
 *   - At state s12, `fast_step(s12) = s13` (trapped cycle s13 <-> s14), whereas
 *     `safe_heavy(s12) = goal`!
 *   - Unsound deletion of `safe_heavy` permanently fails; Refutable Equate invalidates
 *     the hypothesis on s12, preserves `safe_heavy`, and reaches `goal`!
 */
export function makeProbeCollisionCounterexampleProblem(): DiscreteProblem {
  const actions: PrimitiveAction[] = [
    { id: 'fast_step', cost: 1n },
    { id: 'safe_heavy', cost: 3n },
  ]

  const step = (stateKey: string, actionId: string): string | null => {
    if (stateKey === 'goal') return null
    const idx = Number(stateKey.slice(1))
    if (idx >= 0 && idx <= 11) {
      return `s${idx + 1}`
    }
    if (idx === 12) {
      if (actionId === 'fast_step') return 's13'
      if (actionId === 'safe_heavy') return 'goal'
    }
    if (idx === 13) return 's14'
    if (idx === 14) return 's13'
    return null
  }

  const observe = (stateKey: string): ObservableObservation => ({
    key: stateKey,
    channels: [stateKey === 'goal' ? 15n : BigInt(Number(stateKey.slice(1)))],
  })

  return {
    id: 'probe_collision_soundness_15',
    domain: 'Soundness:RefutableEquate',
    family: 'probe_collision',
    startKey: 's0',
    initialBeliefKeys: ['s0'],
    actions,
    step,
    observe,
    isGoal: s => s === 'goal',
    surfaceHeuristic: obs => {
      const x = obs.channels[0] ?? 0n
      return x >= 15n ? 0n : 15n - x
    },
    maxExecCost: 20n,
  }
}

// ============================================================================
// 5. Complete Disjoint Benchmark Suite (F_train, Co-Ev Pool, 24 Held-Out F_eval)
// ============================================================================

export interface BenchmarkSuite {
  readonly trainCurriculum: readonly DiscreteProblem[]
  readonly challengePool: readonly DiscreteProblem[]
  readonly evalSuite: readonly DiscreteProblem[]
  readonly transferSuite: readonly DiscreteProblem[]
}

/**
 * Computes an action-label-invariant canonical structural signature for a `DiscreteProblem`
 * by fingerprinting its initial belief cardinality, sorted action-cost multiset, `maxExecCost`,
 * observable channel arity, and bounded canonical BFS transition-graph isomorphism profile
 * (up to 48 belief nodes). Catches BOTH exact duplicates AND action-relabeled geometric twins!
 */
export function canonicalProblemStructureSignature(problem: DiscreteProblem): string {
  const sortedCosts = problem.actions
    .map(a => a.cost.toString())
    .sort()
    .join(',')
  const startBelief = beliefFromKeys(problem.initialBeliefKeys)
  const startObs = beliefObservation(startBelief, problem)

  // Assign deterministic BFS discovery IDs to beliefs, sorting anonymous outgoing transitions
  // purely by (actionCost, nextObsChannels, nextBeliefSize, nextIsGoal) — 100% label-invariant!
  const beliefIdByKey = new Map<string, number>([[startBelief.canonicalKey(), 0]])
  const queue: FiniteBeliefSet<string>[] = [startBelief]
  const nodeSignatures: string[] = []
  let head = 0
  const maxNodes = 48

  while (head < queue.length && head < maxNodes) {
    const cur = queue[head]!
    const curId = head
    head += 1
    const curObs = beliefObservation(cur, problem)
    const curGoal = cur.allSatisfyGoal(problem.isGoal) ? 'G' : 'N'
    const curH = problem.surfaceHeuristic(curObs).toString()

    const edgeSpecs: { readonly sortKey: string; readonly nextBelief: FiniteBeliefSet<string> | null }[] = []
    for (const act of problem.actions) {
      const nxt = cur.stepAction(problem.step, act.id, true)
      if (nxt === null) {
        edgeSpecs.push({ sortKey: `c${act.cost.toString()}:X`, nextBelief: null })
      } else {
        const nObs = beliefObservation(nxt, problem)
        const nGoal = nxt.allSatisfyGoal(problem.isGoal) ? 'G' : 'N'
        const nH = problem.surfaceHeuristic(nObs).toString()
        const nCh = nObs.channels.map(c => c.toString()).join(',')
        edgeSpecs.push({
          sortKey: `c${act.cost.toString()}:b${nxt.size().toString()}:${nGoal}:h${nH}:[${nCh}]`,
          nextBelief: nxt,
        })
      }
    }
    edgeSpecs.sort((a, b) => (a.sortKey < b.sortKey ? -1 : a.sortKey > b.sortKey ? 1 : 0))

    const resolvedEdges: string[] = []
    for (const es of edgeSpecs) {
      if (es.nextBelief === null) {
        resolvedEdges.push(es.sortKey)
      } else {
        const bk = es.nextBelief.canonicalKey()
        let nid = beliefIdByKey.get(bk)
        if (nid === undefined && queue.length < maxNodes) {
          nid = queue.length
          beliefIdByKey.set(bk, nid)
          queue.push(es.nextBelief)
        }
        resolvedEdges.push(`${es.sortKey}->${nid !== undefined ? nid : 'CAP'}`)
      }
    }

    nodeSignatures.push(
      `#${curId}:b${cur.size().toString()}:${curGoal}:h${curH}:[${curObs.channels.map(c => c.toString()).join(',')}]:{${resolvedEdges.join(';')}}`,
    )
  }

  const raw = JSON.stringify({
    initBeliefCount: problem.initialBeliefKeys.length,
    channelArity: startObs.channels.length,
    sortedCosts,
    maxExecCost: problem.maxExecCost !== undefined ? problem.maxExecCost.toString() : 'none',
    nodes: nodeSignatures,
  })
  return createHash('sha256').update(raw).digest('hex')
}

/**
 * Fail-closed structural disjointness gate proving `F_train ∩ F_eval = ∅` BOTH by task ID
 * AND by action-label-invariant canonical transition-graph structure!
 */
export function assertTrainEvalDisjoint(
  trainTasks: readonly DiscreteProblem[],
  evalTasks: readonly DiscreteProblem[],
): void {
  const trainIds = new Set<string>()
  const trainSigToId = new Map<string, string>()

  for (const t of trainTasks) {
    trainIds.add(t.id)
    const sig = canonicalProblemStructureSignature(t)
    if (!trainSigToId.has(sig)) {
      trainSigToId.set(sig, t.id)
    }
  }

  for (const e of evalTasks) {
    if (trainIds.has(e.id)) {
      throw new Error(`F_train ∩ F_eval VIOLATION: duplicate task id '${e.id}'`)
    }
    const sig = canonicalProblemStructureSignature(e)
    const matchedTrain = trainSigToId.get(sig)
    if (matchedTrain !== undefined) {
      throw new Error(
        `F_train ∩ F_eval STRUCTURAL VIOLATION: eval task '${e.id}' shares identical canonical structure with train task '${matchedTrain}' (sig=${sig.slice(0, 12)})`,
      )
    }
  }
}

export function buildBenchmarkSuite(): BenchmarkSuite {
  // Strictly disjoint training curriculum (Domains A, B, C, D only — ZERO Domain E!)
  const trainCurriculum: DiscreteProblem[] = [
    makeCyclicKeyDoorProblem({
      id: 'A_train_1',
      domain: DOMAIN_A,
      family: 'cyclic_1key',
      ringSize: 5,
      keyPosA: 2,
      keyPosB: null,
      doorPos: 4,
    }),
    makeCyclicKeyDoorProblem({
      id: 'A_train_2',
      domain: DOMAIN_A,
      family: 'cyclic_2key',
      ringSize: 6,
      keyPosA: 2,
      keyPosB: 4,
      doorPos: 5,
    }),
    makeHanoiProblem({
      id: 'B_train_hanoi2_02',
      domain: DOMAIN_B,
      family: 'hanoi_2',
      numDisks: 2,
      startPeg: 0,
      goalPeg: 2,
    }),
    makeHanoiProblem({
      id: 'B_train_hanoi2_01',
      domain: DOMAIN_B,
      family: 'hanoi_2',
      numDisks: 2,
      startPeg: 0,
      goalPeg: 1,
    }),
    makeHanoiProblem({
      id: 'B_train_hanoi3_02',
      domain: DOMAIN_B,
      family: 'hanoi_3',
      numDisks: 3,
      startPeg: 0,
      goalPeg: 2,
    }),
    makeHanoiProblem({
      id: 'B_train_hanoi3_01',
      domain: DOMAIN_B,
      family: 'hanoi_3',
      numDisks: 3,
      startPeg: 0,
      goalPeg: 1,
    }),
    makeMultiStageLockProblem({
      id: 'B_train_lock2',
      domain: DOMAIN_B,
      family: 'lock_2',
      stages: 2,
    }),
    makeEquationalRewriteProblem({
      id: 'C_train_1',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 6,
      goalB: 2,
      goalC: 0,
      maxExecCost: 6n,
    }),
    makePartialObsHomingProblem({
      id: 'D_train_1',
      domain: DOMAIN_D,
      family: 'homing_2mode',
      trackLen: 3,
      numModes: 2,
    }),
    makePartialObsHomingProblem({
      id: 'D_train_2',
      domain: DOMAIN_D,
      family: 'homing_4mode',
      trackLen: 3,
      numModes: 4,
    }),
  ]

  // Co-Evolution Challenge Pool (strictly disjoint from F_eval in BOTH ID and geometry!)
  const challengePool: DiscreteProblem[] = [
    makeMultiStageLockProblem({
      id: 'B_coev_lock5',
      domain: DOMAIN_B,
      family: 'lock_5',
      stages: 5,
    }),
    makeHanoiProblem({
      id: 'B_coev_hanoi4_01',
      domain: DOMAIN_B,
      family: 'hanoi_4',
      numDisks: 4,
      startPeg: 0,
      goalPeg: 1,
    }),
    makeCyclicKeyDoorProblem({
      id: 'A_coev_ring7',
      domain: DOMAIN_A,
      family: 'cyclic_2key',
      ringSize: 7,
      keyPosA: 1,
      keyPosB: 4,
      doorPos: 6,
    }),
    makeEquationalRewriteProblem({
      id: 'C_coev_2_alt',
      domain: DOMAIN_C,
      family: 'rewrite_torus_alt',
      modA: 8,
      modB: 5,
      modC: 4,
      goalA: 1,
      goalB: 1,
      goalC: 2,
      maxExecCost: 10n,
      actionLabels: {
        incA: 'step_x',
        incB: 'step_y',
        incC: 'step_z',
        heavy2A: 'slow_2x',
        heavy3A: 'slow_3x',
        heavyAB: 'slow_xy',
        heavy2B: 'slow_2y',
        heavy2C: 'slow_2z',
        fast3A: 'jump_3x',
        syncAB: 'pair_xy',
        flipB: 'jump_2y',
        fast2C: 'jump_2z',
      },
    }),
    makePartialObsHomingProblem({
      id: 'D_coev_3mode',
      domain: DOMAIN_D,
      family: 'homing_3mode',
      trackLen: 3,
      numModes: 3,
    }),
  ]

  // 24 Held-Out Unseen Evaluation Tasks (F_eval — strictly structurally disjoint from F_train!)
  const domainAEval: DiscreteProblem[] = [
    makeCyclicKeyDoorProblem({
      id: 'A_eval_1',
      domain: DOMAIN_A,
      family: 'cyclic_1key',
      ringSize: 6,
      keyPosA: 3,
      keyPosB: null,
      doorPos: 5,
    }),
    makeCyclicKeyDoorProblem({
      id: 'A_eval_2',
      domain: DOMAIN_A,
      family: 'cyclic_1key',
      ringSize: 7,
      keyPosA: 4,
      keyPosB: null,
      doorPos: 6,
    }),
    makeCyclicKeyDoorProblem({
      id: 'A_eval_3',
      domain: DOMAIN_A,
      family: 'cyclic_2key',
      ringSize: 7,
      keyPosA: 2,
      keyPosB: 5,
      doorPos: 6,
    }),
    makeCyclicKeyDoorProblem({
      id: 'A_eval_4',
      domain: DOMAIN_A,
      family: 'cyclic_2key',
      ringSize: 8,
      keyPosA: 3,
      keyPosB: 6,
      doorPos: 7,
    }),
    makeCyclicKeyDoorProblem({
      id: 'A_eval_5',
      domain: DOMAIN_A,
      family: 'cyclic_2key',
      ringSize: 9,
      keyPosA: 2,
      keyPosB: 7,
      doorPos: 8,
    }),
  ]

  const domainBEval: DiscreteProblem[] = [
    makeHanoiProblem({
      id: 'B_eval_hanoi4_mixed',
      domain: DOMAIN_B,
      family: 'hanoi_4_mixed',
      numDisks: 4,
      startPeg: 0,
      initialPegs: [1, 0, 0, 0],
      goalPeg: 2,
    }),
    makeHanoiProblem({
      id: 'B_eval_hanoi4_split',
      domain: DOMAIN_B,
      family: 'hanoi_4_split',
      numDisks: 4,
      startPeg: 0,
      initialPegs: [2, 1, 0, 0],
      goalPeg: 2,
    }),
    makeHanoiProblem({
      id: 'B_eval_hanoi5',
      domain: DOMAIN_B,
      family: 'hanoi_5',
      numDisks: 5,
      startPeg: 0,
      goalPeg: 2,
    }),
    makeMultiStageLockProblem({
      id: 'B_eval_lock7',
      domain: DOMAIN_B,
      family: 'lock_7',
      stages: 7,
    }),
    makeMultiStageLockProblem({
      id: 'B_eval_lock9',
      domain: DOMAIN_B,
      family: 'lock_9',
      stages: 9,
    }),
  ]

  const domainCEval: DiscreteProblem[] = [
    makeEquationalRewriteProblem({
      id: 'C_eval_1',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 2,
      goalB: 3,
      goalC: 2,
      maxExecCost: 10n,
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_2',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 2,
      goalB: 4,
      goalC: 2,
      maxExecCost: 10n,
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_3',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 5,
      goalB: 3,
      goalC: 2,
      maxExecCost: 10n,
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_4',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 9,
      modB: 7,
      modC: 4,
      goalA: 6,
      goalB: 5,
      goalC: 2,
      maxExecCost: 10n,
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_5',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 8,
      modB: 5,
      modC: 4,
      goalA: 4,
      goalB: 3,
      goalC: 2,
      maxExecCost: 10n,
    }),
  ]

  const domainDEval: DiscreteProblem[] = [
    makePartialObsHomingProblem({
      id: 'D_eval_1',
      domain: DOMAIN_D,
      family: 'homing_2mode',
      trackLen: 4,
      numModes: 2,
    }),
    makePartialObsHomingProblem({
      id: 'D_eval_2',
      domain: DOMAIN_D,
      family: 'homing_3mode',
      trackLen: 4,
      numModes: 3,
    }),
    makePartialObsHomingProblem({
      id: 'D_eval_3',
      domain: DOMAIN_D,
      family: 'homing_4mode',
      trackLen: 4,
      numModes: 4,
    }),
    makePartialObsHomingProblem({
      id: 'D_eval_4',
      domain: DOMAIN_D,
      family: 'homing_4mode',
      trackLen: 5,
      numModes: 4,
    }),
    makePartialObsHomingProblem({
      id: 'D_eval_5',
      domain: DOMAIN_D,
      family: 'homing_4mode',
      trackLen: 6,
      numModes: 4,
    }),
  ]

  // Withheld Cross-Domain Transfer Suite E (completely relabeled actions AND distinct geometry!)
  const domainEEval: DiscreteProblem[] = [
    makeCyclicKeyDoorProblem({
      id: 'E_eval_1_vault_conduit',
      domain: DOMAIN_E,
      family: 'xfer_cyclic_vault',
      ringSize: 8,
      keyPosA: 3,
      keyPosB: null,
      doorPos: 7,
      actionLabels: {
        fwd: 'drift_fwd',
        chute: 'chute_drop',
        takeKey: 'grab_token',
        unlock: 'open_seal',
      },
    }),
    makeHanoiProblem({
      id: 'E_eval_2_crane_stack',
      domain: DOMAIN_E,
      family: 'xfer_crane_stack',
      numDisks: 5,
      startPeg: 0,
      initialPegs: [0, 0, 0, 0, 1],
      goalPeg: 2,
      actionLabels: [
        'crane_ab',
        'crane_ac',
        'crane_ba',
        'crane_bc',
        'crane_ca',
        'crane_cb',
      ],
    }),
    makeEquationalRewriteProblem({
      id: 'E_eval_3_signal_filter',
      domain: DOMAIN_E,
      family: 'xfer_signal_filter',
      modA: 11,
      modB: 5,
      modC: 4,
      goalA: 1,
      goalB: 3,
      goalC: 2,
      maxExecCost: 10n,
      actionLabels: {
        incA: 'shift_a',
        incB: 'shift_b',
        incC: 'shift_c',
        heavy2A: 'bulk_2a',
        heavy3A: 'bulk_3a',
        heavyAB: 'bulk_ab',
        heavy2B: 'bulk_2b',
        heavy2C: 'bulk_2c',
        fast3A: 'harmonic_3a',
        syncAB: 'sync_filter',
        flipB: 'band_flip',
        fast2C: 'phase_2c',
      },
    }),
    makePartialObsHomingProblem({
      id: 'E_eval_4_blind_dock',
      domain: DOMAIN_E,
      family: 'xfer_blind_dock',
      trackLen: 5,
      numModes: 2,
      actionLabels: {
        fwd: 'dock_fwd',
        back: 'dock_back',
        clampLow: 'pulse_a',
        clampZero: 'pulse_b',
        unlock0: 'engage_0',
        unlock1: 'engage_1',
      },
    }),
  ]

  const evalSuite = [
    ...domainAEval,
    ...domainBEval,
    ...domainCEval,
    ...domainDEval,
    ...domainEEval,
  ]

  // Fail-closed proof of F_train ∩ F_eval = ∅ (IDs AND label-invariant structure!)
  assertTrainEvalDisjoint([...trainCurriculum, ...challengePool], evalSuite)

  return {
    trainCurriculum,
    challengePool,
    evalSuite,
    transferSuite: domainEEval,
  }
}

// ============================================================================
// 6. Honest Baselines (Matched Per-Task Fuel Budget & F_train Access, Metered Identically!)
// ============================================================================

export interface TrainedSurfaceTable {
  readonly policyByObs: ReadonlyMap<string, string>
  readonly trainSolved: bigint
  readonly trainingPasses: bigint
  readonly trainingFuelUsed: bigint
}

/**
 * Trains GreedySurfaceBaseline on F_train across `trainingPasses` iterative passes under
 * matched per-task fuel budget `budget` and `F_train` access,
 * with full conformant belief-set tracking (`FiniteBeliefSet<string>`).
 */
export function trainGreedySurfaceBaseline(
  trainTasks: readonly DiscreteProblem[],
  budget: bigint,
  trainingPasses = 5,
): TrainedSurfaceTable {
  const policyByObs = new Map<string, string>()
  const solvedIds = new Set<string>()
  let trainingFuelUsed = 0n

  for (let pass = 0; pass < trainingPasses; pass += 1) {
    for (const prob of trainTasks) {
      const handle = createMeteredProblem(prob, budget)
      const res = runGreedySurfaceSearch(
        handle.problem,
        handle.meter.maxSteps,
        handle.meter.stepsUsed,
        policyByObs,
      )
      trainingFuelUsed += handle.meter.stepsUsed()
      if (res.solved) {
        solvedIds.add(prob.id)
        // Record surface observation -> action transitions along the conformant belief trace
        let curBelief: FiniteBeliefSet<string> | null = beliefFromKeys(prob.initialBeliefKeys)
        for (const act of res.ops) {
          if (curBelief === null) break
          const obs = beliefObservation(curBelief, prob)
          const oKey = `${prob.domain}:${obs.key}`
          policyByObs.set(oKey, act)
          curBelief = curBelief.stepAction(prob.step, act, true)
        }
      }
    }
  }

  return {
    policyByObs,
    trainSolved: BigInt(solvedIds.size),
    trainingPasses: BigInt(trainingPasses),
    trainingFuelUsed,
  }
}

function runGreedySurfaceSearch(
  meteredProblem: DiscreteProblem,
  maxSteps: bigint,
  stepsUsed: () => bigint,
  learnedPolicy: ReadonlyMap<string, string>,
): { readonly solved: boolean; readonly ops: readonly string[] } {
  const actions = [...meteredProblem.actions].sort((a, b) => {
    if (meteredProblem.maxExecCost !== undefined && a.cost !== b.cost) {
      return a.cost < b.cost ? -1 : 1
    }
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })

  interface BeamItem {
    readonly belief: FiniteBeliefSet<string>
    readonly ops: readonly string[]
    readonly gExec: bigint
    readonly h: bigint
    readonly policyMatch: number
  }

  const startBelief = beliefFromKeys(meteredProblem.initialBeliefKeys)
  const startObs = beliefObservation(startBelief, meteredProblem)
  let beam: BeamItem[] = [
    {
      belief: startBelief,
      ops: [],
      gExec: 0n,
      h: meteredProblem.surfaceHeuristic(startObs),
      policyMatch: 0,
    },
  ]
  const visitedObs = new Set<string>([startObs.key])

  const maxDepth = 40
  for (let depth = 0; depth < maxDepth && beam.length > 0 && stepsUsed() < maxSteps; depth += 1) {
    const nextPool: BeamItem[] = []
    for (const node of beam) {
      if (stepsUsed() >= maxSteps) break
      if (node.belief.allSatisfyGoal(meteredProblem.isGoal)) {
        return { solved: true, ops: node.ops }
      }
      const curObsKey = `${meteredProblem.domain}:${beliefObservation(node.belief, meteredProblem).key}`
      const preferredAction = learnedPolicy.get(curObsKey)

      for (const act of actions) {
        if (stepsUsed() >= maxSteps) break
        const nextG = node.gExec + act.cost
        if (meteredProblem.maxExecCost !== undefined && nextG > meteredProblem.maxExecCost) {
          continue
        }
        const nextBelief = node.belief.stepAction(meteredProblem.step, act.id, true)
        if (nextBelief === null) continue
        const nextOps = [...node.ops, act.id]
        if (nextBelief.allSatisfyGoal(meteredProblem.isGoal)) {
          return { solved: true, ops: nextOps }
        }
        const nextObs = beliefObservation(nextBelief, meteredProblem)
        if (visitedObs.has(nextObs.key)) continue
        visitedObs.add(nextObs.key)
        nextPool.push({
          belief: nextBelief,
          ops: nextOps,
          gExec: nextG,
          h: meteredProblem.surfaceHeuristic(nextObs),
          policyMatch: act.id === preferredAction ? 0 : 1,
        })
      }
    }
    nextPool.sort((a, b) => {
      if (a.policyMatch !== b.policyMatch) return a.policyMatch - b.policyMatch
      if (a.h !== b.h) return a.h < b.h ? -1 : 1
      if (a.gExec !== b.gExec) return a.gExec < b.gExec ? -1 : 1
      const ak = a.ops.join(',')
      const bk = b.ops.join(',')
      return ak < bk ? -1 : ak > bk ? 1 : 0
    })
    beam = nextPool.slice(0, 4)
  }

  return { solved: false, ops: [] }
}

export function makeGreedySurfaceSolver(trained: TrainedSurfaceTable): MeteredSolverFn {
  return (_agent, meteredProblem, meter) => {
    const res = runGreedySurfaceSearch(
      meteredProblem,
      meter.maxSteps,
      meter.stepsUsed,
      trained.policyByObs,
    )
    return { ops: res.ops }
  }
}

export interface TrainedSymmetricL1Model {
  /** Symmetric (undirected) Bellman potential trained on observed F_train edges per domain. */
  readonly symmetricPotential: ReadonlyMap<string, bigint>
  readonly trainSolved: bigint
  readonly trainingPasses: bigint
  readonly trainingFuelUsed: bigint
}

/**
 * Trains SymmetricL1Baseline on F_train across `trainingPasses` iterative passes under
 * matched per-task fuel budget B and `F_train` access,
 * with observation-matched conformant belief-set tracking (`FiniteBeliefSet<string>`).
 */
export function trainSymmetricL1Baseline(
  trainTasks: readonly DiscreteProblem[],
  budget: bigint,
  trainingPasses = 5,
): TrainedSymmetricL1Model {
  const undirectedAdj = new Map<string, { readonly to: string; readonly cost: bigint }[]>()
  const seenUndirectedEdge = new Set<string>()
  const goalObsKeys = new Set<string>()
  const addUndirected = (u: string, v: string, cost: bigint): void => {
    const ek = `${u}|${v}|${cost.toString()}`
    if (seenUndirectedEdge.has(ek)) return
    seenUndirectedEdge.add(ek)
    let lu = undirectedAdj.get(u)
    if (lu === undefined) {
      lu = []
      undirectedAdj.set(u, lu)
    }
    lu.push({ to: v, cost })
    let lv = undirectedAdj.get(v)
    if (lv === undefined) {
      lv = []
      undirectedAdj.set(v, lv)
    }
    lv.push({ to: u, cost })
  }

  const solveReverseDijkstra = (): Map<string, bigint> => {
    const pot = new Map<string, bigint>()
    const heap = new BinaryMinHeap<{ readonly k: string; readonly d: bigint }>((a, b) => {
      if (a.d !== b.d) return a.d < b.d ? -1 : 1
      return a.k < b.k ? -1 : a.k > b.k ? 1 : 0
    })

    for (const gk of [...goalObsKeys].sort()) {
      pot.set(gk, 0n)
      heap.push({ k: gk, d: 0n })
    }

    while (!heap.isEmpty()) {
      const cur = heap.pop()
      if (cur === undefined) break
      const best = pot.get(cur.k)
      if (best !== undefined && best < cur.d) continue
      for (const edge of undirectedAdj.get(cur.k) ?? []) {
        const cand = cur.d + edge.cost
        const prev = pot.get(edge.to)
        if (prev === undefined || cand < prev) {
          pot.set(edge.to, cand)
          heap.push({ k: edge.to, d: cand })
        }
      }
    }
    return pot
  }

  const solvedIds = new Set<string>()
  let symmetricPotential = new Map<string, bigint>()
  let trainingFuelUsed = 0n

  for (let pass = 0; pass < trainingPasses; pass += 1) {
    for (const prob of trainTasks) {
      const handle = createMeteredProblem(prob, budget)
      const res = runSymmetricL1AStar(
        handle.problem,
        handle.meter.maxSteps,
        handle.meter.stepsUsed,
        symmetricPotential,
        (fromObs, toObs, cost, goalHit) => {
          const u = `${prob.domain}:${fromObs}`
          const v = `${prob.domain}:${toObs}`
          addUndirected(u, v, cost)
          if (goalHit) {
            goalObsKeys.add(v)
          }
        },
      )
      trainingFuelUsed += handle.meter.stepsUsed()
      if (res.solved) {
        solvedIds.add(prob.id)
      }
    }
    symmetricPotential = solveReverseDijkstra()
  }

  return {
    symmetricPotential,
    trainSolved: BigInt(solvedIds.size),
    trainingPasses: BigInt(trainingPasses),
    trainingFuelUsed,
  }
}

function runSymmetricL1AStar(
  meteredProblem: DiscreteProblem,
  maxSteps: bigint,
  stepsUsed: () => bigint,
  symmetricPotential: ReadonlyMap<string, bigint>,
  onEdge?: (fromObs: string, toObs: string, cost: bigint, goalHit: boolean) => void,
): { readonly solved: boolean; readonly ops: readonly string[] } {
  const actions = [...meteredProblem.actions].sort((a, b) => {
    if (meteredProblem.maxExecCost !== undefined && a.cost !== b.cost) {
      return a.cost < b.cost ? -1 : 1
    }
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })

  interface AStarNode {
    readonly belief: FiniteBeliefSet<string>
    readonly obsKey: string
    readonly ops: readonly string[]
    readonly g: bigint
    readonly f: bigint
    readonly lex: string
  }

  const heuristicOf = (obs: ObservableObservation): bigint => {
    const trained = symmetricPotential.get(`${meteredProblem.domain}:${obs.key}`)
    const surf = meteredProblem.surfaceHeuristic(obs)
    if (trained !== undefined) {
      return trained < surf ? trained : surf
    }
    return surf
  }

  const startBelief = beliefFromKeys(meteredProblem.initialBeliefKeys)
  const startObs = beliefObservation(startBelief, meteredProblem)
  const open = new BinaryMinHeap<AStarNode>((a, b) => {
    if (a.f !== b.f) return a.f < b.f ? -1 : 1
    if (a.g !== b.g) return a.g < b.g ? -1 : 1
    return a.lex < b.lex ? -1 : a.lex > b.lex ? 1 : 0
  })

  open.push({
    belief: startBelief,
    obsKey: startObs.key,
    ops: [],
    g: 0n,
    f: heuristicOf(startObs),
    lex: '',
  })

  // Fixed coarse representation collapses beliefs sharing identical raw observation
  const closedObs = new Map<string, bigint>([[startObs.key, 0n]])

  while (!open.isEmpty() && stepsUsed() < maxSteps) {
    const cur = open.pop()
    if (cur === undefined) break
    if (cur.belief.allSatisfyGoal(meteredProblem.isGoal)) {
      return { solved: true, ops: cur.ops }
    }

    for (const act of actions) {
      if (stepsUsed() >= maxSteps) break
      const nextG = cur.g + act.cost
      if (meteredProblem.maxExecCost !== undefined && nextG > meteredProblem.maxExecCost) {
        continue
      }
      const nextBelief = cur.belief.stepAction(meteredProblem.step, act.id, true)
      if (nextBelief === null) continue
      const nextObs = beliefObservation(nextBelief, meteredProblem)
      const hitGoal = nextBelief.allSatisfyGoal(meteredProblem.isGoal)
      if (onEdge !== undefined) {
        onEdge(cur.obsKey, nextObs.key, act.cost, hitGoal)
      }
      const nextOps = [...cur.ops, act.id]
      if (hitGoal) {
        return { solved: true, ops: nextOps }
      }
      const prevG = closedObs.get(nextObs.key)
      if (prevG !== undefined && nextG >= prevG) {
        continue
      }
      closedObs.set(nextObs.key, nextG)
      open.push({
        belief: nextBelief,
        obsKey: nextObs.key,
        ops: nextOps,
        g: nextG,
        f: nextG + heuristicOf(nextObs),
        lex: nextOps.join(','),
      })
    }
  }

  return { solved: false, ops: [] }
}

export function makeSymmetricL1Solver(trained: TrainedSymmetricL1Model): MeteredSolverFn {
  return (_agent, meteredProblem, meter) => {
    const res = runSymmetricL1AStar(
      meteredProblem,
      meter.maxSteps,
      meter.stepsUsed,
      trained.symmetricPotential,
    )
    return { ops: res.ops }
  }
}

// ============================================================================
// 7. Complete Head-to-Head Simulation Runner (Strict Single-Shot Held-Out Eval!)
// ============================================================================

export interface BaselineResult {
  readonly name: string
  readonly report: EvaluationReport
  readonly finalAgent: AgentState
  readonly telemetry?: readonly GenerationTelemetry[]
  readonly heldOutEvaluationsUsed: bigint
}

export interface HeadToHeadSimulationResult {
  readonly budget: bigint
  readonly suite: BenchmarkSuite
  readonly generations: number
  readonly greedySurfaceBaseline: BaselineResult
  readonly symmetricL1Baseline: BaselineResult
  readonly greedyWidth1Link: BaselineResult
  readonly evolvingLinkAgent: BaselineResult
  readonly evolvingEngine: MetaEvolutionEngine
  readonly heldOutBoundary: ProtectedEvaluationBoundary
  readonly evalCallsDuringTraining: bigint
  readonly causalAudits: readonly CausalAuditReport[]
  readonly reportText: string
}

export function runHeadToHeadSimulation(
  generations = 5,
  budget: bigint = DEFAULT_STEP_BUDGET,
): HeadToHeadSimulationResult {
  const suite = buildBenchmarkSuite()
  const fullTrainTasks = [...suite.trainCurriculum, ...suite.challengePool]

  // Shared write-isolated Held-Out Evaluation Boundary (ZERO calls during training!)
  const evolvingInit = createInitialAgent('link_agent_init', {
    frontierWidth: 4n,
    maxMacroLength: 2n,
    breakEvenHorizon: 2n,
    onlineCegarSplits: 0n,
    onlineEquateProbes: 0n,
    searchSchedule: 'astar_then_levin',
  })

  const heldOutBoundary = new ProtectedEvaluationBoundary(
    'held_out_f_eval',
    suite.evalSuite,
    budget,
    evolvingInit,
    { mode: 'diagnostic', evaluateImmediately: false },
  )

  // === PHASE 1: TRAINING (STRICTLY ON F_train, ZERO ACCESS TO F_eval!) ===

  // 1. Train GreedySurfaceBaseline on F_train (matched per-task fuel budget and F_train access)
  const surfaceTrained = trainGreedySurfaceBaseline(fullTrainTasks, budget, generations)
  const surfaceAgent = createInitialAgent('greedy_surface_baseline', { frontierWidth: 1n })
  const surfaceSolver = makeGreedySurfaceSolver(surfaceTrained)

  // 2. Train SymmetricL1Baseline on F_train (matched per-task fuel budget and F_train access)
  const symL1Trained = trainSymmetricL1Baseline(fullTrainTasks, budget, generations)
  const symL1Agent = createInitialAgent('symmetric_l1_baseline', { frontierWidth: 1n })
  const symL1Solver = makeSymmetricL1Solver(symL1Trained)

  // 3. Train GreedyWidth1Link strictly on F_train (frontierWidth = 1n, ZERO operator bans!)
  const greedyInit = createInitialAgent('greedy_w1_init', {
    frontierWidth: 1n,
    maxMacroLength: 2n,
    breakEvenHorizon: 2n,
    onlineCegarSplits: 0n,
    onlineEquateProbes: 0n,
    searchSchedule: 'astar_then_levin',
  })
  const greedyEngine = new MetaEvolutionEngine(
    greedyInit,
    suite.trainCurriculum,
    suite.challengePool,
    budget,
  )
  for (let g = 0; g < generations; g += 1) {
    greedyEngine.evolveGeneration()
  }

  // 4. Train EvolvingLinkAgent strictly on F_train (frontierWidth = 4n)
  const evolvingEngine = new MetaEvolutionEngine(
    evolvingInit,
    suite.trainCurriculum,
    suite.challengePool,
    budget,
  )
  for (let g = 0; g < generations; g += 1) {
    evolvingEngine.evolveGeneration()
  }

  // Record F_eval touch count BEFORE final evaluation (MUST be 0n!)
  const evalCallsDuringTraining = heldOutBoundary.evaluationCount()

  // === PHASE 2: STRICTLY SINGLE-SHOT HELD-OUT EVALUATION ON F_eval ===

  const surfaceReport = heldOutBoundary.evaluateOnce(surfaceAgent, surfaceSolver)
  const greedySurfaceBaseline: BaselineResult = {
    name: 'GreedySurfaceBaseline',
    report: surfaceReport,
    finalAgent: surfaceAgent,
    heldOutEvaluationsUsed: 1n,
  }

  const symL1Report = heldOutBoundary.evaluateOnce(symL1Agent, symL1Solver)
  const symmetricL1Baseline: BaselineResult = {
    name: 'SymmetricL1Baseline',
    report: symL1Report,
    finalAgent: symL1Agent,
    heldOutEvaluationsUsed: 1n,
  }

  const greedyChamp = greedyEngine.getChampion()
  const greedyReport = heldOutBoundary.evaluateOnce(greedyChamp, greedyEngine.getMeteredSolverFn())
  const greedyWidth1Link: BaselineResult = {
    name: 'GreedyWidth1Link',
    report: greedyReport,
    finalAgent: greedyChamp,
    telemetry: greedyEngine.getTelemetry(),
    heldOutEvaluationsUsed: 1n,
  }

  const evolvingChamp = evolvingEngine.getChampion()
  const evolvingReport = heldOutBoundary.evaluateOnce(
    evolvingChamp,
    evolvingEngine.getMeteredSolverFn(),
  )
  const evolvingLinkAgent: BaselineResult = {
    name: 'EvolvingLinkAgent',
    report: evolvingReport,
    finalAgent: evolvingChamp,
    telemetry: evolvingEngine.getTelemetry(),
    heldOutEvaluationsUsed: 1n,
  }

  // === PHASE 3: POST-TRAINING EXACT CAUSAL SELF-AUDITS ===
  const causalAudits: CausalAuditReport[] = [
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'latch(',
      'predicate',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'ch[0]==1',
      'predicate',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'online_cegar_synthesizer',
      'cegar_synthesizer',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'composite_macro_library',
      'macro_library',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'plotkin_lgg_schemas',
      'plotkin_schema',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'refutable_equate',
      'refutable_equate',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      evolvingChamp,
      evolvingInit,
      'online_equate_prober',
      'online_equate_prober',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
  ]

  const resultBase = {
    budget,
    suite,
    generations,
    greedySurfaceBaseline,
    symmetricL1Baseline,
    greedyWidth1Link,
    evolvingLinkAgent,
    evolvingEngine,
    heldOutBoundary,
    evalCallsDuringTraining,
    causalAudits,
  }

  const reportText = formatSimulationReport(resultBase)
  return { ...resultBase, reportText }
}

function padRight(s: string, width: number): string {
  return s.length >= width ? s : s + ' '.repeat(width - s.length)
}

function padLeft(s: string, width: number): string {
  return s.length >= width ? s : ' '.repeat(width - s.length) + s
}

export function formatSimulationReport(
  sim: Omit<HeadToHeadSimulationResult, 'reportText'>,
): string {
  const lines: string[] = []
  const rule = '='.repeat(108)
  const subRule = '-'.repeat(108)

  lines.push(rule)
  lines.push(
    `LINK AGENT HONEST MULTI-DOMAIN EVOLUTION SIMULATION (Fuel Budget B=${sim.budget.toString()} steps | Held-Out F_eval=${sim.suite.evalSuite.length} tasks | Eval Calls In Train=${sim.evalCallsDuringTraining.toString()})`,
  )
  lines.push(rule)
  lines.push('')

  // Section 1: Training Curriculum Evolution Trace (strictly F_train — ZERO F_eval access!)
  lines.push(
    `1. EvolvingLinkAgent Training Trace (Gen 0 -> Gen ${sim.generations}, Strictly on F_train — Zero F_eval Access)`,
  )
  lines.push(subRule)
  lines.push(
    `${padRight('Gen', 5)} | ${padRight('Train I_B', 17)} | ${padLeft('Steps', 6)} | ${padLeft('Front', 5)} | ${padLeft('Pred', 4)} | ${padLeft('Mac', 3)} | ${padLeft('Eq', 3)} | ${padLeft('Sch', 3)} | ${padLeft('Xfer', 4)} | ${padRight('Kraft', 5)} | ${padRight('Co-Ev Challenge', 17)} | Wirehead`,
  )
  lines.push(subRule)

  const telemetry = sim.evolvingLinkAgent.telemetry ?? []
  for (const t of telemetry) {
    const scoreStr = `${t.trainSolved.toString()}/${t.trainTotal.toString()} (${formatRatio(t.trainScore)})`
    const coEvStr = t.coEvolutionEvent !== null ? t.coEvolutionEvent.addedProblemId : '-'
    const whStr = t.generation === 0n ? '-' : t.wireheadRejected ? 'BLOCKED' : 'BREACH'
    lines.push(
      `${padRight(`G${t.generation.toString()}`, 5)} | ${padRight(scoreStr, 17)} | ${padLeft(t.trainSteps.toString(), 6)} | ${padLeft(t.frontierSize.toString(), 5)} | ${padLeft(t.predicatesCount.toString(), 4)} | ${padLeft(t.macrosCount.toString(), 3)} | ${padLeft(t.refutableEquateCount.toString(), 3)} | ${padLeft(t.schemasCount.toString(), 3)} | ${padLeft(t.horizontalTransfers.toString(), 4)} | ${padRight(t.kraftValid ? 'OK' : 'FAIL', 5)} | ${padRight(coEvStr, 17)} | ${whStr}`,
    )
  }

  lines.push(subRule)
  lines.push(
    `Train Boundary Promotions: ${sim.evolvingEngine.trainBoundary.getPromotionLog().length} | Blocked Wireheads/Rejections: ${sim.evolvingEngine.trainBoundary.getRejectedMutants().length} | Final Champion Digest: ${sim.evolvingEngine.getChampionHash()}`,
  )
  lines.push('')

  // Section 2: Post-Training Causal Self-Audit
  lines.push('2. Post-Training Exact Integer Causal Self-Audit (do-Knockout on F_eval & Cross-Domain Knock-In on Withheld E)')
  lines.push(subRule)
  lines.push(
    `${padRight('Capability', 28)} | ${padRight('Kind', 21)} | ${padLeft('Delta_ko', 10)} | ${padLeft('Delta_xfer', 10)} | Verdict`,
  )
  lines.push(subRule)
  for (const a of sim.causalAudits) {
    const ko = a.deltaKnockout >= 0n ? `+${a.deltaKnockout.toString()}` : a.deltaKnockout.toString()
    const xf = a.deltaTransfer >= 0n ? `+${a.deltaTransfer.toString()}` : a.deltaTransfer.toString()
    lines.push(
      `${padRight(a.capabilityId, 28)} | ${padRight(a.kind, 21)} | ${padLeft(ko, 10)} | ${padLeft(xf, 10)} | ${a.verdict.toUpperCase()}`,
    )
  }
  lines.push('')

  // Section 3: Final Single-Shot Head-to-Head Evaluation on Held-Out F_eval
  lines.push(
    '3. Single-Shot Held-Out Evaluation on Unseen F_eval (Matched Per-Task Fuel Budget & F_train Access)',
  )
  lines.push(subRule)
  lines.push(
    `${padRight('Architecture', 22)} | ${padLeft('Dom A', 6)} | ${padLeft('Dom B', 6)} | ${padLeft('Dom C', 6)} | ${padLeft('Dom D', 6)} | ${padLeft('Xfer E', 6)} | ${padRight('Overall I_B', 19)} | ${padLeft('Fuel Steps', 10)}`,
  )
  lines.push(subRule)

  const rows = [
    sim.greedySurfaceBaseline,
    sim.symmetricL1Baseline,
    sim.greedyWidth1Link,
    sim.evolvingLinkAgent,
  ]

  const domainScore = (rep: EvaluationReport, dom: string): string => {
    const found = rep.byDomain.find(d => d.domain === dom)
    return found !== undefined ? `${found.solved.toString()}/${found.total.toString()}` : '0/0'
  }

  for (const row of rows) {
    const r = row.report
    const overall = `${r.solvedCount.toString()}/${r.totalCount.toString()} (${formatExactPercent(r.solvedCount, r.totalCount)})`
    lines.push(
      `${padRight(row.name, 22)} | ${padLeft(domainScore(r, DOMAIN_A), 6)} | ${padLeft(domainScore(r, DOMAIN_B), 6)} | ${padLeft(domainScore(r, DOMAIN_C), 6)} | ${padLeft(domainScore(r, DOMAIN_D), 6)} | ${padLeft(domainScore(r, DOMAIN_E), 6)} | ${padRight(overall, 19)} | ${padLeft(r.totalSteps.toString(), 10)}`,
    )
  }
  lines.push(rule)

  return lines.join('\n')
}
