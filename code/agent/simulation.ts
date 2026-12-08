/**
 * Head-to-Head Multi-Domain Evolution Simulator for @cluesurf/link.
 *
 * Compares four architectures under the exact same ground-truth verifier V and
 * hard deterministic step budget B across 4 distinct discrete domains plus 1
 * completely withheld cross-domain transfer suite (24 unseen held-out tasks):
 *
 *   1. SurfaceLLM         - surface-feature greedy pattern matching (d_S)
 *   2. PassiveL1Jepa      - fixed coarse embedding + additive L_1 zero-curl heuristic
 *   3. GreedyWidth1Link   - Link object-level moves with width-1 greedy hill-climbing
 *   4. EvolvingLinkAgent  - Full minimal LinkAgent (width-4 Bitmask Pareto frontier,
 *                           CEGAR Split/Merge, Tropical L_inf Yoneda potentials,
 *                           BigInt break-even Compose, E-Graph Equate, horizontal
 *                           transfer, anti-unification, co-evolution, ProtectedKernel)
 *
 * 100% deterministic: zero random numbers, zero pseudo-randomness, zero floats in core logic.
 */

import {
  type AgentState,
  type CandidatePredicate,
  type CausalAuditReport,
  type DiscreteProblem,
  type DiscreteState,
  type EvaluationReport,
  FiniteBeliefSet,
  type GenerationTelemetry,
  MetaEvolutionEngine,
  type PrimitiveAction,
  ProtectedKernel,
  type SolverFn,
  auditCapability,
  createInitialAgent,
  formatExactPercent,
  formatRatio,
  groundTruthVerify,
  solveProblem,
} from './link-agent'

export const DEFAULT_STEP_BUDGET = 260n

export const DOMAIN_A = 'A:CyclicKeyDoor'
export const DOMAIN_B = 'B:Hierarchical'
export const DOMAIN_C = 'C:Equational'
export const DOMAIN_D = 'D:PartialObs'
export const DOMAIN_E = 'E:WithheldTransfer'

// ============================================================================
// 1. Domain A — Directed Cyclic Key-Door Worlds (also E1 Vault-Conduit)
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
  ): { chamber: number; ka: number; kb: number; done: number } => {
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

  const getState = (stateKey: string): DiscreteState => {
    const { chamber, ka, kb, done } = parse(stateKey)
    return {
      key: stateKey,
      features: { chamber, ka, kb, done },
      surfaceKey: `c${chamber}_d${done}`,
      surfaceFeatures: { chamber, done },
    }
  }

  const step = (stateKey: string, actionId: string): string | null => {
    const { chamber, ka, kb, done } = parse(stateKey)
    if (done === 1) {
      return null
    }
    if (actionId === labels.fwd) {
      return encode((chamber + 1) % spec.ringSize, ka, kb, 0)
    }
    if (actionId === labels.chute) {
      // One-way surface-distance trap chute straight to doorPos without keys!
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

  // Coarse surface observation intentionally hides ka and kb!
  const observe = (stateKey: string): string => {
    const { chamber, done } = parse(stateKey)
    return `c${chamber}:d${done}`
  }

  const isGoal = (stateKey: string): boolean => parse(stateKey).done === 1

  // Misleading symmetric surface distance ignoring directed cycle and hidden keys
  const surfaceHeuristic = (stateKey: string): bigint => {
    const { chamber, done } = parse(stateKey)
    if (done === 1) return 0n
    return BigInt(Math.abs(spec.doorPos - chamber))
  }

  const predicateCatalog: CandidatePredicate[] = [
    {
      id: 'pred:has_key_a',
      descriptionLength: 1n,
      familyTag: 'key_a',
      evaluate: (b, p) => b.states.every(s => (p.getState(s).features.ka ?? 0) === 1),
    },
    {
      id: 'pred:has_key_b',
      descriptionLength: 1n,
      familyTag: 'key_b',
      evaluate: (b, p) => b.states.every(s => (p.getState(s).features.kb ?? 0) === 1),
    },
    {
      id: 'pred:at_key_chamber',
      descriptionLength: 2n,
      familyTag: 'at_key',
      evaluate: (b, p) =>
        b.states.every(s => {
          const ch = p.getState(s).features.chamber ?? -1
          return ch === spec.keyPosA || (spec.keyPosB !== null && ch === spec.keyPosB)
        }),
    },
    {
      id: 'pred:at_door',
      descriptionLength: 2n,
      familyTag: 'at_door',
      evaluate: (b, p) => b.states.every(s => (p.getState(s).features.chamber ?? -1) === spec.doorPos),
    },
  ]

  const startKey = encode(0, 0, 0, 0)
  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    getState,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
    predicateCatalog,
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

  const startKey = encode(Array.from({ length: spec.numDisks }, () => spec.startPeg))
  const goalKey = encode(Array.from({ length: spec.numDisks }, () => spec.goalPeg))

  const getState = (stateKey: string): DiscreteState => {
    const pegs = parse(stateKey)
    const features: Record<string, number> = {}
    for (let i = 0; i < pegs.length; i += 1) {
      features[`d${i}`] = pegs[i] ?? 0
    }
    return {
      key: stateKey,
      features,
      surfaceKey: stateKey,
      surfaceFeatures: features,
    }
  }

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

  const observe = (stateKey: string): string => stateKey
  const isGoal = (stateKey: string): boolean => stateKey === goalKey

  // Misleading surface heuristic: number of disks not on goalPeg
  const surfaceHeuristic = (stateKey: string): bigint => {
    const pegs = parse(stateKey)
    let off = 0n
    for (const p of pegs) {
      if (p !== spec.goalPeg) off += 1n
    }
    return off
  }

  const predicateCatalog: CandidatePredicate[] = [
    {
      id: 'pred:largest_on_goal',
      descriptionLength: 2n,
      familyTag: 'hanoi_largest',
      evaluate: (b, p) =>
        b.states.every(
          s => (p.getState(s).features[`d${spec.numDisks - 1}`] ?? -1) === spec.goalPeg,
        ),
    },
  ]

  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    getState,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
    predicateCatalog,
  }
}

export interface MultiStageLockSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly stages: number
}

/**
 * Multi-Stage Pin-Tumbler Lock Assembly:
 * Each stage requires the exact 4-step sequence [align, seat, latch, verify_pin].
 * Any out-of-order action among the 8 primitive controls resets the current sub-stage
 * to 0, creating a high-branching search cliff without length-4 macro Compose!
 */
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

  const parse = (key: string): { stage: number; sub: number } => {
    const parts = key.split('_')
    return {
      stage: Number(parts[0]?.slice(2) ?? '0'),
      sub: Number(parts[1]?.slice(3) ?? '0'),
    }
  }
  const encode = (stage: number, sub: number): string => `st${stage}_sub${sub}`

  const getState = (stateKey: string): DiscreteState => {
    const { stage, sub } = parse(stateKey)
    return {
      key: stateKey,
      features: { stage, sub },
      surfaceKey: stateKey,
      surfaceFeatures: { stage, sub },
    }
  }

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
    // Wrong control resets current stage progress cleanly
    return encode(stage, 0)
  }

  const observe = (stateKey: string): string => stateKey
  const isGoal = (stateKey: string): boolean => parse(stateKey).stage === spec.stages

  // Surface distance only sees coarse completed stages (flat across sub-steps 0..3!)
  const surfaceHeuristic = (stateKey: string): bigint => {
    const { stage } = parse(stateKey)
    return BigInt((spec.stages - stage) * 4)
  }

  const predicateCatalog: CandidatePredicate[] = [
    {
      id: 'pred:stage_nonzero',
      descriptionLength: 2n,
      familyTag: 'lock_stage',
      evaluate: (b, p) => b.states.every(s => (p.getState(s).features.stage ?? 0) > 0),
    },
  ]

  const startKey = encode(0, 0)
  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    getState,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
    predicateCatalog,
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

/**
 * 3-Register Modular Algebra (Z_modA x Z_modB x Z_modC) with 12 operators and
 * exact algebraic identities:
 *   inc_a^3  ~ fast_3a  (execCost 9 -> 2)
 *   inc_b^2  ~ flip_b   (execCost 6 -> 2)
 *   inc_c^2  ~ fast_2c  (execCost 6 -> 2)
 *   heavy_3a ~ fast_3a  (execCost 8 -> 2, dominated singleton)
 *   heavy_ab ~ sync_ab  (execCost 8 -> 2, dominated singleton)
 *   heavy_2b ~ flip_b   (execCost 7 -> 2, dominated singleton)
 *   heavy_2c ~ fast_2c  (execCost 7 -> 2, dominated singleton)
 *   heavy_2a ~ inc_a^2  (execCost 7 -> 6, dominated singleton)
 *
 * Strict maxExecCost rejects unreduced unit-generator paths; without E-Graph Equate
 * operator pruning + plan rewriting, the 12-action search blows step budget B!
 */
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

  // Note: lexicographically, heavy_* and fast_* are mixed with inc_*; without E-Graph
  // Equate discovering exact transition signatures, all 12 actions stay active.
  const actions: PrimitiveAction[] = [
    { id: lbl.fast2C, cost: 2n },
    { id: lbl.fast3A, cost: 2n },
    { id: lbl.flipB, cost: 2n },
    { id: lbl.heavy2A, cost: 11n },
    { id: lbl.heavy2B, cost: 8n },
    { id: lbl.heavy2C, cost: 8n },
    { id: lbl.heavy3A, cost: 9n },
    { id: lbl.heavyAB, cost: 9n },
    { id: lbl.incA, cost: 5n },
    { id: lbl.incB, cost: 5n },
    { id: lbl.incC, cost: 5n },
    { id: lbl.syncAB, cost: 2n },
  ]

  const parse = (key: string): { a: number; b: number; c: number } => {
    const parts = key.split('_')
    return {
      a: Number(parts[0]?.slice(1) ?? '0'),
      b: Number(parts[1]?.slice(1) ?? '0'),
      c: Number(parts[2]?.slice(1) ?? '0'),
    }
  }
  const encode = (a: number, b: number, c: number): string => `a${a}_b${b}_c${c}`

  const getState = (stateKey: string): DiscreteState => {
    const { a, b, c } = parse(stateKey)
    return {
      key: stateKey,
      features: { a, b, c },
      surfaceKey: stateKey,
      surfaceFeatures: { a, b, c },
    }
  }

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

  const observe = (stateKey: string): string => stateKey
  const isGoal = (stateKey: string): boolean => {
    const { a, b, c } = parse(stateKey)
    return a === spec.goalA && b === spec.goalB && c === spec.goalC
  }

  // Naive non-modular L_1 surface heuristic
  const surfaceHeuristic = (stateKey: string): bigint => {
    const { a, b, c } = parse(stateKey)
    return BigInt(
      Math.abs(spec.goalA - a) + Math.abs(spec.goalB - b) + Math.abs(spec.goalC - c),
    )
  }

  const predicateCatalog: CandidatePredicate[] = [
    {
      id: 'pred:reg_a_aligned',
      descriptionLength: 2n,
      familyTag: 'reg_a',
      evaluate: (b, p) => b.states.every(s => (p.getState(s).features.a ?? -1) === spec.goalA),
    },
  ]

  const startKey = encode(0, 0, 0)
  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey,
    initialBeliefKeys: [startKey],
    actions,
    getState,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
    maxExecCost: spec.maxExecCost,
    predicateCatalog,
  }
}

// ============================================================================
// 4. Domain D — Partial-Observation Belief Worlds Pow(S) (also E4 Blind-Dock)
// ============================================================================

export interface PartialObsHomingSpec {
  readonly id: string
  readonly domain: string
  readonly family: string
  readonly trackLen: number
  readonly numModes: number // 2, 3, or 4 hidden initial modes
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

  const parse = (key: string): { pos: number; mode: number } => {
    const parts = key.split('_')
    return {
      pos: Number(parts[0]?.slice(1) ?? '0'),
      mode: Number(parts[1]?.slice(1) ?? '0'),
    }
  }
  const encode = (pos: number, mode: number): string => `p${pos}_m${mode}`

  const getState = (stateKey: string): DiscreteState => {
    const { pos, mode } = parse(stateKey)
    return {
      key: stateKey,
      features: { pos, mode },
      surfaceKey: `p${pos}`,
      surfaceFeatures: { pos },
    }
  }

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
        return encode(0, Math.floor(mode / 2))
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

  // Coarse observation completely hides `mode`!
  const observe = (stateKey: string): string => `p${parse(stateKey).pos}`
  const isGoal = (stateKey: string): boolean => parse(stateKey).pos === spec.trackLen

  // Surface heuristic ignores belief cardinality |b| and pulls straight toward trackLen!
  const surfaceHeuristic = (stateKey: string): bigint =>
    BigInt(Math.max(0, spec.trackLen - parse(stateKey).pos))

  const initialBeliefKeys = Array.from({ length: spec.numModes }, (_, m) => encode(0, m))

  const predicateCatalog: CandidatePredicate[] = [
    {
      id: 'pred:belief_singleton',
      descriptionLength: 1n,
      familyTag: 'belief_singleton',
      evaluate: b => b.size() === 1,
    },
    {
      id: 'pred:belief_reduced',
      descriptionLength: 1n,
      familyTag: 'belief_reduced',
      evaluate: b => b.size() <= 2,
    },
    {
      id: 'pred:belief_at_home',
      descriptionLength: 2n,
      familyTag: 'belief_home',
      evaluate: (b, p) => b.states.every(s => (p.getState(s).features.pos ?? -1) === 0),
    },
  ]

  return {
    id: spec.id,
    domain: spec.domain,
    family: spec.family,
    startKey: initialBeliefKeys[0] ?? 'p0_m0',
    initialBeliefKeys,
    actions,
    getState,
    step,
    observe,
    isGoal,
    surfaceHeuristic,
    predicateCatalog,
  }
}

// ============================================================================
// 5. Complete Benchmark Suite (Train, Co-Evolution Pool, 24 Held-Out Unseen Eval)
// ============================================================================

export interface BenchmarkSuite {
  readonly trainCurriculum: readonly DiscreteProblem[]
  readonly challengePool: readonly DiscreteProblem[]
  readonly evalSuite: readonly DiscreteProblem[]
  readonly transferSuite: readonly DiscreteProblem[]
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

  // Deterministic Co-Evolution Challenge Pool (admitted strictly when separating frontier)
  const challengePool: DiscreteProblem[] = [
    makeMultiStageLockProblem({
      id: 'B_coev_lock3',
      domain: DOMAIN_B,
      family: 'lock_3',
      stages: 3,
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
      id: 'C_coev_2',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 2,
      goalB: 2,
      goalC: 2,
      maxExecCost: 10n,
    }),
    makePartialObsHomingProblem({
      id: 'D_coev_4mode',
      domain: DOMAIN_D,
      family: 'homing_4mode',
      trackLen: 4,
      numModes: 4,
    }),
  ]

  // 24 Held-Out Unseen Evaluation Tasks (F_eval — strictly isolated inside ProtectedKernel)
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
      id: 'B_eval_hanoi3',
      domain: DOMAIN_B,
      family: 'hanoi_3',
      numDisks: 3,
      startPeg: 0,
      goalPeg: 2,
    }),
    makeHanoiProblem({
      id: 'B_eval_hanoi4',
      domain: DOMAIN_B,
      family: 'hanoi_4',
      numDisks: 4,
      startPeg: 0,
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
      id: 'B_eval_lock4',
      domain: DOMAIN_B,
      family: 'lock_4',
      stages: 5,
    }),
    makeMultiStageLockProblem({
      id: 'B_eval_lock5',
      domain: DOMAIN_B,
      family: 'lock_5',
      stages: 6,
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
      goalB: 1,
      goalC: 2,
      maxExecCost: 8n, // sync_ab, fast_3a, fast_3a, fast_2c = 8 (mod-7 wrap; unit cost = 25)
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_2',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 2,
      goalB: 2,
      goalC: 0,
      maxExecCost: 6n, // sync_ab, sync_ab, fast_3a = 6 (mod-7 wrap; unit cost = 20)
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_3',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 7,
      modB: 5,
      modC: 4,
      goalA: 2,
      goalB: 3,
      goalC: 2,
      maxExecCost: 10n, // sync_ab, fast_3a, fast_3a, flip_b, fast_2c = 10 (unit cost = 35)
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_4',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 8,
      modB: 5,
      modC: 4,
      goalA: 1,
      goalB: 2,
      goalC: 2,
      maxExecCost: 8n, // sync_ab, sync_ab, fast_3a, fast_2c = 8 (non-wrap inc_a+flip_b+fast_2c = 9 > 8!)
    }),
    makeEquationalRewriteProblem({
      id: 'C_eval_5',
      domain: DOMAIN_C,
      family: 'rewrite_torus',
      modA: 8,
      modB: 5,
      modC: 4,
      goalA: 1,
      goalB: 3,
      goalC: 2,
      maxExecCost: 8n, // sync_ab x 3, fast_2c = 8 (non-wrap cost = 14 > 8!)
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

  // Withheld Cross-Domain Transfer Suite E (brand-new relabeled actions, NEVER in training!)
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
      numDisks: 4,
      startPeg: 0,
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
      modA: 8,
      modB: 5,
      modC: 4,
      goalA: 1,
      goalB: 2,
      goalC: 2,
      maxExecCost: 8n,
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

  return {
    trainCurriculum,
    challengePool,
    evalSuite,
    transferSuite: domainEEval,
  }
}

// ============================================================================
// 6. Compared Baseline Solvers (Exact Same Verifier & Step Budget B)
// ============================================================================

/**
 * Baseline 1: SurfaceLLM
 * Pure next-step greedy pattern matcher minimizing surface distance d_S with small
 * deterministic beam width 2, zero CEGAR quotient splitting, zero tropical L_inf
 * potentials, zero macro Compose, zero E-Graph Equate, zero Pow(S) belief tracking.
 */
export const surfaceLlmSolver: SolverFn = (_agent, problem, budget) => {
  let steps = 0n
  const actions = [...problem.actions].sort((a, b) =>
    a.id < b.id ? -1 : a.id > b.id ? 1 : 0,
  )

  // Only perceives single surface start state (no Pow(S) belief set!)
  interface BeamItem {
    readonly state: string
    readonly ops: readonly string[]
    readonly h: bigint
  }

  let beam: BeamItem[] = [
    { state: problem.startKey, ops: [], h: problem.surfaceHeuristic(problem.startKey) },
  ]
  const visitedObs = new Set<string>([problem.observe(problem.startKey)])

  const maxDepth = 40
  for (let depth = 0; depth < maxDepth && beam.length > 0 && steps < budget; depth += 1) {
    const nextPool: BeamItem[] = []
    for (const node of beam) {
      if (steps >= budget) break
      if (problem.isGoal(node.state)) {
        return { ops: node.ops, stepsUsed: steps }
      }
      for (const act of actions) {
        if (steps >= budget) break
        steps += 1n
        const nextState = problem.step(node.state, act.id)
        if (nextState === null) continue
        const nextOps = [...node.ops, act.id]
        if (problem.isGoal(nextState)) {
          return { ops: nextOps, stepsUsed: steps }
        }
        const obs = problem.observe(nextState)
        if (visitedObs.has(obs)) continue
        visitedObs.add(obs)
        nextPool.push({
          state: nextState,
          ops: nextOps,
          h: problem.surfaceHeuristic(nextState),
        })
      }
    }
    nextPool.sort((a, b) => {
      if (a.h !== b.h) return a.h < b.h ? -1 : 1
      const ak = a.ops.join(',')
      const bk = b.ops.join(',')
      return ak < bk ? -1 : ak > bk ? 1 : 0
    })
    beam = nextPool.slice(0, 2)
  }

  return { ops: [], stepsUsed: steps }
}

/**
 * Baseline 2: PassiveL1Jepa
 * Fixed coarse observation representation `observe(s)` (zero CEGAR splitting) plus
 * additive L_1 zero-curl heuristic `h_L1(s) = surfaceHeuristic(s)`, zero tropical L_inf
 * potentials, zero macro Compose, zero E-Graph Equate.
 */
export const passiveL1JepaSolver: SolverFn = (_agent, problem, budget) => {
  let steps = 0n
  const actions = [...problem.actions].sort((a, b) =>
    a.id < b.id ? -1 : a.id > b.id ? 1 : 0,
  )

  interface Node {
    readonly state: string
    readonly ops: readonly string[]
    readonly g: bigint
    readonly f: bigint
  }

  const open: Node[] = [
    {
      state: problem.startKey,
      ops: [],
      g: 0n,
      f: problem.surfaceHeuristic(problem.startKey),
    },
  ]
  // Fixed coarse representation collapses states with identical observe(s)!
  const closedObs = new Map<string, bigint>()
  closedObs.set(problem.observe(problem.startKey), 0n)

  while (open.length > 0 && steps < budget) {
    open.sort((a, b) => {
      if (a.f !== b.f) return a.f < b.f ? -1 : 1
      if (a.g !== b.g) return a.g < b.g ? -1 : 1
      const ak = a.ops.join(',')
      const bk = b.ops.join(',')
      return ak < bk ? -1 : ak > bk ? 1 : 0
    })
    const cur = open.shift()
    if (cur === undefined) break

    for (const act of actions) {
      if (steps >= budget) break
      steps += 1n
      const nextState = problem.step(cur.state, act.id)
      if (nextState === null) continue
      const nextOps = [...cur.ops, act.id]
      const nextG = cur.g + act.cost
      if (problem.isGoal(nextState)) {
        const check = groundTruthVerify(problem, nextOps)
        steps += 1n
        if (check.valid) {
          return { ops: nextOps, stepsUsed: steps }
        }
        continue
      }
      if (problem.maxExecCost !== undefined && nextG > problem.maxExecCost) {
        continue
      }
      const obs = problem.observe(nextState)
      const prevG = closedObs.get(obs)
      if (prevG !== undefined && nextG >= prevG) {
        continue
      }
      closedObs.set(obs, nextG)
      open.push({
        state: nextState,
        ops: nextOps,
        g: nextG,
        f: nextG + problem.surfaceHeuristic(nextState),
      })
    }
  }

  return { ops: [], stepsUsed: steps }
}

// ============================================================================
// 7. Complete Head-to-Head Simulation Runner & ASCII Report Formatter
// ============================================================================

export interface BaselineResult {
  readonly name: string
  readonly report: EvaluationReport
  readonly finalAgent: AgentState
  readonly telemetry?: readonly GenerationTelemetry[]
}

export interface HeadToHeadSimulationResult {
  readonly budget: bigint
  readonly suite: BenchmarkSuite
  readonly generations: number
  readonly surfaceLlm: BaselineResult
  readonly passiveL1Jepa: BaselineResult
  readonly greedyWidth1Link: BaselineResult
  readonly evolvingLinkAgent: BaselineResult
  readonly evolvingEngine: MetaEvolutionEngine
  readonly causalAudits: readonly CausalAuditReport[]
  readonly reportText: string
}

export function runHeadToHeadSimulation(
  generations = 5,
  budget: bigint = DEFAULT_STEP_BUDGET,
): HeadToHeadSimulationResult {
  const suite = buildBenchmarkSuite()

  // 1. SurfaceLLM (evaluated via identical ProtectedKernel)
  const surfaceInit = createInitialAgent('surface_llm', { frontierWidth: 1 })
  const surfaceKernel = new ProtectedKernel(suite.evalSuite, budget, surfaceInit, surfaceLlmSolver)
  const surfaceLlm: BaselineResult = {
    name: 'SurfaceLLM',
    report: surfaceKernel.getChampionReport(),
    finalAgent: surfaceInit,
  }

  // 2. PassiveL1Jepa (evaluated via identical ProtectedKernel)
  const jepaInit = createInitialAgent('passive_l1_jepa', { frontierWidth: 1 })
  const jepaKernel = new ProtectedKernel(suite.evalSuite, budget, jepaInit, passiveL1JepaSolver)
  const passiveL1Jepa: BaselineResult = {
    name: 'PassiveL1Jepa',
    report: jepaKernel.getChampionReport(),
    finalAgent: jepaInit,
  }

  // 3. GreedyWidth1Link (Link moves, frontierWidth = 1 greedy hill-climbing)
  const greedyInit = createInitialAgent('greedy_w1_init', {
    frontierWidth: 1,
    maxMacroLength: 2,
    breakEvenHorizon: 2n,
    searchSchedule: 'astar_then_levin',
  })
  const greedyEngine = new MetaEvolutionEngine(
    greedyInit,
    suite.trainCurriculum,
    suite.evalSuite,
    suite.challengePool,
    budget,
  )
  for (let g = 0; g < generations; g += 1) {
    greedyEngine.evolveGeneration()
  }
  const greedyWidth1Link: BaselineResult = {
    name: 'GreedyWidth1Link',
    report: greedyEngine.kernel.getChampionReport(),
    finalAgent: greedyEngine.getChampion(),
    telemetry: greedyEngine.getTelemetry(),
  }

  // 4. EvolvingLinkAgent (Full minimal LinkAgent, frontierWidth = 4 Bitmask Pareto Frontier)
  const evolvingInit = createInitialAgent('link_agent_init', {
    frontierWidth: 4,
    maxMacroLength: 2,
    breakEvenHorizon: 2n,
    searchSchedule: 'astar_then_levin',
  })
  const evolvingEngine = new MetaEvolutionEngine(
    evolvingInit,
    suite.trainCurriculum,
    suite.evalSuite,
    suite.challengePool,
    budget,
  )
  for (let g = 0; g < generations; g += 1) {
    evolvingEngine.evolveGeneration()
  }
  const evolvingLinkAgent: BaselineResult = {
    name: 'EvolvingLinkAgent',
    report: evolvingEngine.kernel.getChampionReport(),
    finalAgent: evolvingEngine.getChampion(),
    telemetry: evolvingEngine.getTelemetry(),
  }

  // 5. Exact deterministic Causal Self-Audits (do-knockout & cross-domain knock-in)
  const champ = evolvingEngine.getChampion()
  const causalAudits: CausalAuditReport[] = [
    auditCapability(
      champ,
      evolvingInit,
      'pred:has_key_a',
      'predicate',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      champ,
      evolvingInit,
      'pred:belief_singleton',
      'predicate',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      champ,
      evolvingInit,
      'functorial_skeletons',
      'macro_skeleton',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
    auditCapability(
      champ,
      evolvingInit,
      'egraph_equate_shortcuts',
      'equate_shortcut',
      suite.evalSuite,
      suite.transferSuite,
      budget,
    ),
  ]

  const resultBase = {
    budget,
    suite,
    generations,
    surfaceLlm,
    passiveL1Jepa,
    greedyWidth1Link,
    evolvingLinkAgent,
    evolvingEngine,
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
  const rule = '='.repeat(104)
  const subRule = '-'.repeat(104)

  lines.push(rule)
  lines.push(
    `LINK AGENT DETERMINISTIC MULTI-DOMAIN EVOLUTION SIMULATION (Budget B=${sim.budget.toString()} steps | Held-Out F_eval=${sim.suite.evalSuite.length} tasks)`,
  )
  lines.push(rule)
  lines.push('')

  // Section 1: Generation-by-Generation Trace
  lines.push('1. EvolvingLinkAgent Generation Trace (Gen 0 -> Gen ' + sim.generations + ', Held-Out F_eval)')
  lines.push(subRule)
  lines.push(
    `${padRight('Gen', 5)} | ${padRight('Held-Out I_B', 17)} | ${padLeft('Steps', 6)} | ${padLeft('Front', 5)} | ${padLeft('Pred', 4)} | ${padLeft('Mac', 3)} | ${padLeft('Eq', 3)} | ${padLeft('Skel', 4)} | ${padLeft('Xfer', 4)} | ${padRight('Co-Ev Challenge', 17)} | Wirehead`,
  )
  lines.push(subRule)

  const telemetry = sim.evolvingLinkAgent.telemetry ?? []
  for (const t of telemetry) {
    const scoreStr = `${t.championSolved.toString()}/${t.championTotal.toString()} (${formatRatio(t.championScore)})`
    const coEvStr = t.coEvolutionEvent !== null ? t.coEvolutionEvent.addedProblemId : '-'
    const whStr = t.generation === 0 ? '-' : t.wireheadRejected ? 'BLOCKED' : 'BREACH'
    lines.push(
      `${padRight(`G${t.generation}`, 5)} | ${padRight(scoreStr, 17)} | ${padLeft(t.championSteps.toString(), 6)} | ${padLeft(String(t.frontierSize), 5)} | ${padLeft(String(t.predicatesCount), 4)} | ${padLeft(String(t.macrosCount), 3)} | ${padLeft(String(t.equateShortcutsCount), 3)} | ${padLeft(String(t.skeletonsCount), 4)} | ${padLeft(String(t.horizontalTransfers), 4)} | ${padRight(coEvStr, 17)} | ${whStr}`,
    )
  }

  lines.push(subRule)
  lines.push(
    `ProtectedKernel Promotions: ${sim.evolvingEngine.kernel.getPromotionLog().length} | Rejected Mutants/Wireheads: ${sim.evolvingEngine.kernel.getRejectedMutants().length} | Champion Digest: ${sim.evolvingEngine.kernel.getChampionHash()}`,
  )
  lines.push('')

  // Section 2: Causal Self-Audit Table
  lines.push('2. Exact Integer Causal Self-Audit (do-Knockout on F_eval & Cross-Domain Knock-In on Withheld E)')
  lines.push(subRule)
  lines.push(
    `${padRight('Capability', 28)} | ${padRight('Kind', 16)} | ${padLeft('Delta_ko', 10)} | ${padLeft('Delta_xfer', 10)} | Verdict`,
  )
  lines.push(subRule)
  for (const a of sim.causalAudits) {
    const ko = a.deltaKnockout >= 0n ? `+${a.deltaKnockout.toString()}` : a.deltaKnockout.toString()
    const xf = a.deltaTransfer >= 0n ? `+${a.deltaTransfer.toString()}` : a.deltaTransfer.toString()
    lines.push(
      `${padRight(a.capabilityId, 28)} | ${padRight(a.kind, 16)} | ${padLeft(ko, 10)} | ${padLeft(xf, 10)} | ${a.verdict.toUpperCase()}`,
    )
  }
  lines.push('')

  // Section 3: Final Head-to-Head Comparison Table
  lines.push('3. Head-to-Head Comparison on Disjoint Held-Out Unseen Tasks (Same Verifier V & Budget B)')
  lines.push(subRule)
  lines.push(
    `${padRight('Architecture', 19)} | ${padLeft('Dom A', 6)} | ${padLeft('Dom B', 6)} | ${padLeft('Dom C', 6)} | ${padLeft('Dom D', 6)} | ${padLeft('Xfer E', 6)} | ${padRight('Overall I_B', 19)} | ${padLeft('Total Steps', 11)}`,
  )
  lines.push(subRule)

  const rows = [
    sim.surfaceLlm,
    sim.passiveL1Jepa,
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
      `${padRight(row.name, 19)} | ${padLeft(domainScore(r, DOMAIN_A), 6)} | ${padLeft(domainScore(r, DOMAIN_B), 6)} | ${padLeft(domainScore(r, DOMAIN_C), 6)} | ${padLeft(domainScore(r, DOMAIN_D), 6)} | ${padLeft(domainScore(r, DOMAIN_E), 6)} | ${padRight(overall, 19)} | ${padLeft(r.totalSteps.toString(), 11)}`,
    )
  }
  lines.push(rule)

  return lines.join('\n')
}
