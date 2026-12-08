/**
 * Autonomous problem representation engine:
 * - Zero-label hidden-ontology grid-world (unknown walls, movable block, hidden switch, hidden door)
 *   emitting ONLY observable surface channels (zero hidden switchActive/doorOpen flags dumped)
 * - Latent temporal-latch world and bitwise XOR-lock world exercising compositional P_DSL CEGAR
 * - Surface-permuted isomorphic twin generator for pure observable equivariant analogy transfer
 * - Live CEGAR failure-driven Split via ascending-DL P_DSL synthesis (zero predicateCatalog)
 * - Coinductive Hopcroft Behavioral-Equivalence Merge via canonical StateQuotient
 * - Bi-cost-honest resource-weighted macro-operator Compose (execCost = primitive expanded length)
 * - Bidirectional gap-driven discovery P_missing = (s_f, s_b)
 * - Exact-rational 50%-boundary curriculum U(P) = 4 p (1 - p), VOC, and I_B(A, D)
 *
 * Strictly discrete and deterministic: exact bigint / DiscreteCost / ExactRatio arithmetic,
 * zero floating-point math, zero PRNGs, zero hidden-state peeking, zero wall-clock gating.
 */

import {
  ONE_RATIO,
  StateQuotient,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintDivCeil,
  evaluatePredicateAst,
  finiteCost,
  formatPredicateAst,
  makeRatio,
  predicateDescriptionLength,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMax,
  ratioMin,
  ratioMul,
  ratioSub,
  synthesizeCompositionalPredicate,
  type DiscreteCost,
  type DiscretePredicateAst,
  type ExactRatio,
  type ObservableEventTrace,
  type ObservableStepRecord,
} from './minimal-kernel'
import {
  ProblemGraph,
  bidirectionalSearch,
  breadthFirstSearch,
  crystallizeMacroEdge,
  type MissingGap,
} from './problem-space'

export interface RawObservation {
  /** Opaque integer sensor channels with zero semantic labels and zero leaked latent flags. */
  readonly channels: readonly bigint[]
  readonly isGoal: boolean
}

export interface OpaqueEnvironment {
  actionCount(): number
  reset(): RawObservation
  step(actionId: number): RawObservation
  /** Deterministically replay an action sequence from the initial state, returning observation + trace. */
  replay(actions: readonly number[]): {
    readonly observation: RawObservation
    readonly trace: ObservableEventTrace
  }
}

export interface HiddenWorldState {
  readonly agentPos: number
  readonly blockPos: number
  readonly switchActive: boolean
  readonly doorOpen: boolean
  /** Irrelevant alternating surface signal (observably distinct, behaviorally redundant). */
  readonly cosmeticBit: 0 | 1
}

export interface HiddenWorldConfig {
  readonly width: number
  readonly height: number
  readonly walls: readonly number[]
  readonly switchPos: number
  readonly doorPos: number
  readonly goalPos: number
  readonly initialAgentPos: number
  readonly initialBlockPos: number
  readonly actionPermutation: readonly number[]
  readonly channelPermutation: readonly number[]
  readonly symbolOffset: bigint
}

export interface LatentLatchWorldConfig {
  readonly width: number
  readonly height: number
  readonly walls: readonly number[]
  readonly switchPos: number
  readonly doorPos: number
  readonly goalPos: number
  readonly initialAgentPos: number
  readonly actionPermutation: readonly number[]
  readonly channelPermutation: readonly number[]
  readonly symbolOffset: bigint
}

export interface TransitionSample {
  readonly obsBefore: RawObservation
  readonly traceBefore: ObservableEventTrace
  readonly prefixBefore: readonly number[]
  readonly actionId: number
  readonly obsAfter: RawObservation
  readonly traceAfter: ObservableEventTrace
  readonly prefixAfter: readonly number[]
}

export type CegarPredicate = DiscretePredicateAst

export interface SolverAblationFlags {
  readonly enableSplit: boolean
  readonly enableMerge: boolean
  readonly enableMacroCompose: boolean
  readonly enableTransfer: boolean
}

export interface AutonomousSolverOptions {
  /** Optional explicit initial coarse channels (defaults to top-2 dynamically changing channels). */
  readonly initialBaseChannels?: readonly number[]
  /** Explicit task-family reuse horizon for resource-weighted macro compression J(f). */
  readonly reuseHorizon?: bigint
  /** Exact rational compute-cost weighting lambda in J(f). */
  readonly compressionLambda?: ExactRatio
  /** Upper bound on observable exploration states. */
  readonly maxExplorationStates?: bigint
}

export interface AutonomousSolveReport {
  readonly solved: boolean
  readonly solutionActions: readonly number[]
  readonly solutionSteps: bigint
  readonly splitsPerformed: bigint
  readonly splitPredicates: readonly CegarPredicate[]
  readonly splitPredicateFormulas: readonly string[]
  readonly splitPredicateDescriptionLengths: readonly bigint[]
  readonly initialClassCount: bigint
  readonly postSplitClassCount: bigint
  readonly postMergeClassCount: bigint
  readonly transitionContradictionsBeforeSplit: bigint
  readonly transitionContradictionsAfterSplit: bigint
  readonly transitionContradictionsAfterMerge: bigint
  readonly macroName: string | null
  readonly macroDepthBefore: bigint
  readonly macroDepthAfter: bigint
  readonly macroExecCost: DiscreteCost
  readonly primitiveExecCost: DiscreteCost
  readonly macroBreakEvenHorizon: bigint | null
  readonly macroCompressionObjectiveBefore: ExactRatio
  readonly macroCompressionObjectiveAfter: ExactRatio
  readonly missingGapDetected: MissingGap | null
  readonly explorationSteps: bigint
}

export interface EquivariantTransferReport {
  readonly mappingFound: boolean
  readonly actionBijection: readonly number[]
  readonly channelBijection: readonly number[]
  readonly transferredSolved: boolean
  readonly transferredSolutionSteps: bigint
  readonly twinExplorationSteps: bigint
  readonly sourceExplorationSteps: bigint
}

const DEFAULT_ACTIONS: readonly number[] = [0, 1, 2, 3]
const FOUR_RATIO: ExactRatio = makeRatio(4n, 1n)
const DEFAULT_LAMBDA: ExactRatio = makeRatio(1n, 2n)

export function createCanonicalHiddenWorld(): HiddenWorldConfig {
  // 4x2 grid (positions 0..7):
  // Row 0: 0 (start), 1 (corridor), 2 (locked door), 3 (goal)
  // Row 1: 4 (open),  5 (block start), 6 (switch),   7 (wall)
  // Pushing the block from 5 -> 6 activates the hidden switch, unlocking hidden door 2.
  // Surface channels expose ONLY [agentPos, blockPos, cosmeticBit] (3 channels) —
  // switchActive and doorOpen are genuinely hidden and NEVER dumped into RawObservation.
  return {
    width: 4,
    height: 2,
    walls: [7],
    switchPos: 6,
    doorPos: 2,
    goalPos: 3,
    initialAgentPos: 0,
    initialBlockPos: 5,
    actionPermutation: [0, 1, 2, 3],
    channelPermutation: [0, 1, 2],
    symbolOffset: 0n,
  }
}

export function createPermutedTwinWorld(base: HiddenWorldConfig): HiddenWorldConfig {
  // Pure surface relabeling: permutes primitive action IDs and observation channel indices + offset.
  return {
    ...base,
    actionPermutation: [2, 3, 1, 0],
    channelPermutation: [2, 0, 1],
    symbolOffset: 17n,
  }
}

export function createCanonicalLatentLatchWorld(): LatentLatchWorldConfig {
  // 4x2 grid (positions 0..7):
  // Row 0: 0 (start), 1 (corridor), 2 (locked door), 3 (goal)
  // Row 1: 4 (wall),  5 (hidden pressure latch), 6 (wall), 7 (wall)
  // Surface channels expose ONLY [agentPos, cosmeticBit] (2 channels).
  // Instantaneous channels at tile 1 are IDENTICAL before and after stepping on 5;
  // only temporal_latch synthesis over ObservableEventTrace.history resolves the contradiction.
  return {
    width: 4,
    height: 2,
    walls: [4, 6, 7],
    switchPos: 5,
    doorPos: 2,
    goalPos: 3,
    initialAgentPos: 0,
    actionPermutation: [0, 1, 2, 3],
    channelPermutation: [0, 1],
    symbolOffset: 0n,
  }
}

function gridStepPosition(pos: number, dir: number, width: number, height: number): number | null {
  const w = BigInt(width)
  const h = BigInt(height)
  const p = BigInt(pos)
  const x = p % w
  const y = p / w
  let nx = x
  let ny = y
  if (dir === 0) {
    ny -= 1n
  } else if (dir === 1) {
    ny += 1n
  } else if (dir === 2) {
    nx -= 1n
  } else if (dir === 3) {
    nx += 1n
  }
  if (nx < 0n || nx >= w || ny < 0n || ny >= h) {
    return null
  }
  return Number(ny * w + nx)
}

export class HiddenOntologyWorld implements OpaqueEnvironment {
  private readonly wallSet: Set<number>
  private cursor: HiddenWorldState

  constructor(readonly config: HiddenWorldConfig) {
    this.wallSet = new Set(config.walls)
    this.cursor = this.initialState()
  }

  private initialState(): HiddenWorldState {
    const switchActive = this.config.initialBlockPos === this.config.switchPos
    return {
      agentPos: this.config.initialAgentPos,
      blockPos: this.config.initialBlockPos,
      switchActive,
      doorOpen: switchActive,
      cosmeticBit: 0,
    }
  }

  private isGoalState(s: HiddenWorldState): boolean {
    return s.agentPos === this.config.goalPos
  }

  actionCount(): number {
    return DEFAULT_ACTIONS.length
  }

  private semanticDirection(actionId: number): number {
    const dir = this.config.actionPermutation[actionId]
    if (dir === undefined) {
      throw new Error(`Invalid actionId ${actionId}`)
    }
    return dir
  }

  private stepState(state: HiddenWorldState, actionId: number): HiddenWorldState {
    const dir = this.semanticDirection(actionId)
    const nextBit: 0 | 1 = state.cosmeticBit === 0 ? 1 : 0
    const nextPos = gridStepPosition(state.agentPos, dir, this.config.width, this.config.height)
    if (nextPos === null || this.wallSet.has(nextPos)) {
      return { ...state, cosmeticBit: nextBit }
    }
    if (nextPos === this.config.doorPos && !state.doorOpen) {
      return { ...state, cosmeticBit: nextBit }
    }
    if (nextPos === state.blockPos) {
      const pushedPos = gridStepPosition(state.blockPos, dir, this.config.width, this.config.height)
      if (
        pushedPos === null ||
        this.wallSet.has(pushedPos) ||
        (pushedPos === this.config.doorPos && !state.doorOpen)
      ) {
        return { ...state, cosmeticBit: nextBit }
      }
      const switchActive = pushedPos === this.config.switchPos
      const doorOpen = state.doorOpen || switchActive
      return {
        agentPos: nextPos,
        blockPos: pushedPos,
        switchActive,
        doorOpen,
        cosmeticBit: nextBit,
      }
    }
    return {
      ...state,
      agentPos: nextPos,
      cosmeticBit: nextBit,
    }
  }

  private observeState(state: HiddenWorldState): RawObservation {
    // Strictly observable surface channels ONLY:
    // 0: visible agent coordinate, 1: visible block coordinate, 2: cosmetic flicker bit.
    // Latent switchActive and doorOpen are NEVER emitted into channels.
    const baseChannels: readonly bigint[] = [
      BigInt(state.agentPos) + this.config.symbolOffset,
      BigInt(state.blockPos) + this.config.symbolOffset,
      BigInt(state.cosmeticBit) + this.config.symbolOffset,
    ]
    const permuted = this.config.channelPermutation.map(idx => baseChannels[idx] ?? 0n)
    return {
      channels: permuted,
      isGoal: this.isGoalState(state),
    }
  }

  reset(): RawObservation {
    this.cursor = this.initialState()
    return this.observeState(this.cursor)
  }

  step(actionId: number): RawObservation {
    this.cursor = this.stepState(this.cursor, actionId)
    return this.observeState(this.cursor)
  }

  replay(actions: readonly number[]): {
    readonly observation: RawObservation
    readonly trace: ObservableEventTrace
  } {
    let cur = this.initialState()
    const history: ObservableStepRecord[] = []
    for (const act of actions) {
      cur = this.stepState(cur, act)
      const obs = this.observeState(cur)
      history.push({ action: `a${act}`, channels: obs.channels })
    }
    const finalObs = this.observeState(cur)
    return {
      observation: finalObs,
      trace: { channels: finalObs.channels, history },
    }
  }
}

interface LatentLatchState {
  readonly agentPos: number
  readonly doorOpen: boolean
  readonly cosmeticBit: 0 | 1
}

/**
 * Genuinely partially-observable latent-latch environment:
 * Surface channels emit ONLY [agentPos, cosmeticBit]. Stepping onto the hidden switch tile
 * latches doorOpen = true with zero change in instantaneous surface channels once the agent leaves.
 */
export class LatentLatchWorld implements OpaqueEnvironment {
  private readonly wallSet: Set<number>
  private cursor: LatentLatchState

  constructor(readonly config: LatentLatchWorldConfig) {
    this.wallSet = new Set(config.walls)
    this.cursor = this.initialState()
  }

  private initialState(): LatentLatchState {
    return {
      agentPos: this.config.initialAgentPos,
      doorOpen: this.config.initialAgentPos === this.config.switchPos,
      cosmeticBit: 0,
    }
  }

  actionCount(): number {
    return DEFAULT_ACTIONS.length
  }

  private stepState(state: LatentLatchState, actionId: number): LatentLatchState {
    const dir = this.config.actionPermutation[actionId]
    if (dir === undefined) {
      throw new Error(`Invalid actionId ${actionId}`)
    }
    const nextBit: 0 | 1 = state.cosmeticBit === 0 ? 1 : 0
    const nextPos = gridStepPosition(state.agentPos, dir, this.config.width, this.config.height)
    if (nextPos === null || this.wallSet.has(nextPos)) {
      return { ...state, cosmeticBit: nextBit }
    }
    if (nextPos === this.config.doorPos && !state.doorOpen) {
      return { ...state, cosmeticBit: nextBit }
    }
    return {
      agentPos: nextPos,
      doorOpen: state.doorOpen || nextPos === this.config.switchPos,
      cosmeticBit: nextBit,
    }
  }

  private observeState(state: LatentLatchState): RawObservation {
    const baseChannels: readonly bigint[] = [
      BigInt(state.agentPos) + this.config.symbolOffset,
      BigInt(state.cosmeticBit) + this.config.symbolOffset,
    ]
    const permuted = this.config.channelPermutation.map(idx => baseChannels[idx] ?? 0n)
    return {
      channels: permuted,
      isGoal: state.agentPos === this.config.goalPos,
    }
  }

  reset(): RawObservation {
    this.cursor = this.initialState()
    return this.observeState(this.cursor)
  }

  step(actionId: number): RawObservation {
    this.cursor = this.stepState(this.cursor, actionId)
    return this.observeState(this.cursor)
  }

  replay(actions: readonly number[]): {
    readonly observation: RawObservation
    readonly trace: ObservableEventTrace
  } {
    let cur = this.initialState()
    const history: ObservableStepRecord[] = []
    for (const act of actions) {
      cur = this.stepState(cur, act)
      const obs = this.observeState(cur)
      history.push({ action: `a${act}`, channels: obs.channels })
    }
    const finalObs = this.observeState(cur)
    return {
      observation: finalObs,
      trace: { channels: finalObs.channels, history },
    }
  }
}

interface XorLockState {
  readonly ch0: bigint
  readonly ch1: bigint
  readonly unlocked: 0 | 1
  readonly cosmeticBit: 0 | 1
}

/**
 * Purely discrete bitwise XOR-lock opaque environment:
 * Two 2-bit dials (ch0, ch1 in {0, 1, 2, 3}) gate a door that unlocks iff (ch0 ^ ch1) === 1n.
 * Unary channel predicates, relational comparators (<, ==), and parity (mod 2) all fail
 * to separate the unlock contradiction; only P_DSL xor_eq ((ch[0] ^ ch[1]) == 1n) succeeds.
 */
export class XorLockWorld implements OpaqueEnvironment {
  private cursor: XorLockState = { ch0: 0n, ch1: 0n, unlocked: 0, cosmeticBit: 0 }

  actionCount(): number {
    return 5
  }

  private initialState(): XorLockState {
    return { ch0: 0n, ch1: 0n, unlocked: 0, cosmeticBit: 0 }
  }

  private stepState(state: XorLockState, actionId: number): XorLockState {
    const nextBit: 0 | 1 = state.cosmeticBit === 0 ? 1 : 0
    if (actionId === 0) {
      return { ...state, ch0: state.ch0 ^ 1n, cosmeticBit: nextBit }
    }
    if (actionId === 1) {
      return { ...state, ch0: state.ch0 ^ 2n, cosmeticBit: nextBit }
    }
    if (actionId === 2) {
      return { ...state, ch1: state.ch1 ^ 1n, cosmeticBit: nextBit }
    }
    if (actionId === 3) {
      return { ...state, ch1: state.ch1 ^ 2n, cosmeticBit: nextBit }
    }
    if (actionId === 4) {
      const unlocked: 0 | 1 = state.unlocked === 1 || (state.ch0 ^ state.ch1) === 1n ? 1 : 0
      return { ...state, unlocked, cosmeticBit: nextBit }
    }
    throw new Error(`Invalid actionId ${actionId}`)
  }

  private observeState(state: XorLockState): RawObservation {
    return {
      channels: [state.ch0, state.ch1, BigInt(state.unlocked), BigInt(state.cosmeticBit)],
      isGoal: state.unlocked === 1,
    }
  }

  reset(): RawObservation {
    this.cursor = this.initialState()
    return this.observeState(this.cursor)
  }

  step(actionId: number): RawObservation {
    this.cursor = this.stepState(this.cursor, actionId)
    return this.observeState(this.cursor)
  }

  replay(actions: readonly number[]): {
    readonly observation: RawObservation
    readonly trace: ObservableEventTrace
  } {
    let cur = this.initialState()
    const history: ObservableStepRecord[] = []
    for (const act of actions) {
      cur = this.stepState(cur, act)
      const obs = this.observeState(cur)
      history.push({ action: `a${act}`, channels: obs.channels })
    }
    const finalObs = this.observeState(cur)
    return {
      observation: finalObs,
      trace: { channels: finalObs.channels, history },
    }
  }
}

function obsChannelKey(obs: RawObservation): string {
  return `${obs.channels.map(c => c.toString()).join(',')}|g${obs.isGoal ? 1 : 0}`
}

/**
 * Purely observable deterministic environment explorer (ZERO hidden-state peeking).
 * Phase A explores distinct instantaneous observable channel states.
 * If no goal is reached in Phase A (indicating latent unobservable memory), Phase B
 * switches to observable 1-step behavioral signature deduplication (obs + 1-step outcomes).
 */
function exploreOpaqueEnvironment(
  env: OpaqueEnvironment,
  maxStates: bigint = 256n,
): {
  readonly samples: TransitionSample[]
  readonly incompleteExplorationSamples: readonly TransitionSample[]
  readonly exploredStates: bigint
  readonly probeCount: bigint
} {
  const numActions = env.actionCount()

  const runBfs = (useOneStepSignature: boolean): {
    samples: TransitionSample[]
    incompleteSnapshot: TransitionSample[]
    exploredStates: bigint
    probeCount: bigint
    reachedGoal: boolean
  } => {
    let probeCount = 0n
    const startRes = env.replay([])
    const computeNodeKey = (prefix: readonly number[], obs: RawObservation): string => {
      const base = obsChannelKey(obs)
      if (!useOneStepSignature) {
        return base
      }
      const outs: string[] = [base]
      for (let a = 0; a < numActions; a += 1) {
        const res = env.replay([...prefix, a])
        probeCount += 1n
        outs.push(obsChannelKey(res.observation))
      }
      return outs.join(';')
    }

    const startKey = computeNodeKey([], startRes.observation)
    const visited = new Set<string>([startKey])
    const queue: {
      readonly prefix: readonly number[]
      readonly obs: RawObservation
      readonly trace: ObservableEventTrace
    }[] = [{ prefix: [], obs: startRes.observation, trace: startRes.trace }]
    const samples: TransitionSample[] = []
    let incompleteSnapshot: TransitionSample[] | null = null
    let reachedGoal = startRes.observation.isGoal
    let head = 0

    while (head < queue.length && BigInt(visited.size) <= maxStates) {
      const cur = queue[head]
      head += 1
      if (cur === undefined) {
        break
      }
      for (let a = 0; a < numActions; a += 1) {
        const nextPrefix = [...cur.prefix, a]
        const nextRes = env.replay(nextPrefix)
        probeCount += 1n
        if (nextRes.observation.isGoal && incompleteSnapshot === null) {
          // Organic incomplete-exploration snapshot captured naturally at the exact BFS frontier
          // immediately before the first goal-reaching transition is discovered.
          incompleteSnapshot = [...samples]
        }
        if (nextRes.observation.isGoal) {
          reachedGoal = true
        }
        samples.push({
          obsBefore: cur.obs,
          traceBefore: cur.trace,
          prefixBefore: cur.prefix,
          actionId: a,
          obsAfter: nextRes.observation,
          traceAfter: nextRes.trace,
          prefixAfter: nextPrefix,
        })
        const nextKey = computeNodeKey(nextPrefix, nextRes.observation)
        if (!visited.has(nextKey) && BigInt(visited.size) < maxStates) {
          visited.add(nextKey)
          queue.push({
            prefix: nextPrefix,
            obs: nextRes.observation,
            trace: nextRes.trace,
          })
        }
      }
      // Also capture a depth-1 shallow exploration snapshot if still pre-goal
      if (cur.prefix.length === 0 && !reachedGoal && incompleteSnapshot === null) {
        incompleteSnapshot = [...samples]
      }
    }

    return {
      samples,
      incompleteSnapshot: incompleteSnapshot ?? [...samples],
      exploredStates: BigInt(visited.size),
      probeCount,
      reachedGoal,
    }
  }

  const phaseA = runBfs(false)
  if (phaseA.reachedGoal) {
    return {
      samples: phaseA.samples,
      incompleteExplorationSamples: phaseA.incompleteSnapshot,
      exploredStates: phaseA.exploredStates,
      probeCount: phaseA.probeCount,
    }
  }
  const phaseB = runBfs(true)
  return {
    samples: phaseB.samples,
    // Phase A itself was an organic incomplete exploration that failed to reach the goal!
    incompleteExplorationSamples: phaseA.samples,
    exploredStates: phaseB.exploredStates,
    probeCount: phaseA.probeCount + phaseB.probeCount,
  }
}

function abstractKey(
  obs: RawObservation,
  trace: ObservableEventTrace,
  baseChannels: readonly number[],
  predicates: readonly CegarPredicate[],
): string {
  const baseVals = baseChannels.map(ch => (obs.channels[ch] ?? 0n).toString()).join(',')
  if (predicates.length === 0) {
    return `${baseVals}|g${obs.isGoal ? 1 : 0}`
  }
  const bits = predicates.map(p => (evaluatePredicateAst(p, trace) ? '1' : '0')).join('')
  return `${baseVals}|${bits}|g${obs.isGoal ? 1 : 0}`
}

interface ContradictionGroup {
  readonly classKey: string
  readonly actionId: number
  readonly pairCount: bigint
  readonly positives: readonly ObservableEventTrace[]
  readonly negatives: readonly ObservableEventTrace[]
}

function findContradictions(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation, trace: ObservableEventTrace) => string,
): { readonly totalCount: bigint; readonly groups: readonly ContradictionGroup[] } {
  const byKeyAction = new Map<string, Map<string, ObservableEventTrace[]>>()

  for (const sample of samples) {
    const src = classify(sample.obsBefore, sample.traceBefore)
    const dst = classify(sample.obsAfter, sample.traceAfter)
    const key = `${src}#${sample.actionId}`
    let outcomeMap = byKeyAction.get(key)
    if (outcomeMap === undefined) {
      outcomeMap = new Map<string, ObservableEventTrace[]>()
      byKeyAction.set(key, outcomeMap)
    }
    let traces = outcomeMap.get(dst)
    if (traces === undefined) {
      traces = []
      outcomeMap.set(dst, traces)
    }
    traces.push(sample.traceBefore)
  }

  const sortedKeys = [...byKeyAction.keys()].sort()
  let totalCount = 0n
  const groups: ContradictionGroup[] = []

  for (const key of sortedKeys) {
    const outcomeMap = byKeyAction.get(key)
    if (outcomeMap === undefined || outcomeMap.size <= 1) {
      continue
    }
    const hashIdx = key.lastIndexOf('#')
    const classKey = key.slice(0, hashIdx)
    const actionId = Number.parseInt(key.slice(hashIdx + 1), 10)
    const sortedOutcomes = [...outcomeMap.keys()].sort()
    const firstOutcome = sortedOutcomes[0]
    if (firstOutcome === undefined) {
      continue
    }
    const positives = outcomeMap.get(firstOutcome) ?? []
    const negatives: ObservableEventTrace[] = []
    for (let i = 1; i < sortedOutcomes.length; i += 1) {
      const outKey = sortedOutcomes[i]
      if (outKey !== undefined) {
        negatives.push(...(outcomeMap.get(outKey) ?? []))
      }
    }
    const pairCount = BigInt(negatives.length)
    totalCount += pairCount
    groups.push({ classKey, actionId, pairCount, positives, negatives })
  }

  return { totalCount, groups }
}

function countDistinctClasses(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation, trace: ObservableEventTrace) => string,
): bigint {
  const set = new Set<string>()
  for (const s of samples) {
    set.add(classify(s.obsBefore, s.traceBefore))
    set.add(classify(s.obsAfter, s.traceAfter))
  }
  return BigInt(set.size)
}

/**
 * Coinductive Hopcroft Behavioral-Equivalence Merge backed directly by canonical
 * StateQuotient.minimalBisimulation from minimal-kernel.ts.
 */
function buildCoinductiveBehavioralMerge(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation, trace: ObservableEventTrace) => string,
  actionCount: number,
): { readonly quotient: StateQuotient<string>; readonly mergedClassCount: bigint } {
  const classSet = new Set<string>()
  const goalOf = new Map<string, boolean>()
  const transitions = new Map<string, Map<number, string>>()

  for (const s of samples) {
    const src = classify(s.obsBefore, s.traceBefore)
    const dst = classify(s.obsAfter, s.traceAfter)
    classSet.add(src)
    classSet.add(dst)
    goalOf.set(src, s.obsBefore.isGoal)
    goalOf.set(dst, s.obsAfter.isGoal)
    let row = transitions.get(src)
    if (row === undefined) {
      row = new Map<number, string>()
      transitions.set(src, row)
    }
    if (!row.has(s.actionId)) {
      row.set(s.actionId, dst)
    }
  }

  const sortedClasses = [...classSet].sort()
  const actions = Array.from({ length: actionCount }, (_, i) => i)
  const quotient = StateQuotient.minimalBisimulation<string, number>(
    sortedClasses,
    cls => cls,
    actions,
    (cls, act) => transitions.get(cls)?.get(act) ?? null,
    cls => goalOf.get(cls) ?? false,
    () => finiteCost(1n),
  )

  return { quotient, mergedClassCount: quotient.classCount() }
}

/**
 * Exact-rational resource-weighted compression objective:
 * J(f) = L(f) + sum_i [ L(gamma_i | f) + lambda * C(f) ]
 */
export function resourceWeightedCompression(
  libraryDescriptionLength: bigint,
  encodedSolutionsLengths: readonly bigint[],
  computeCosts: readonly bigint[],
  lambda: ExactRatio,
): ExactRatio {
  let total: ExactRatio = makeRatio(libraryDescriptionLength, 1n)
  for (let i = 0; i < encodedSolutionsLengths.length; i += 1) {
    const solLen = makeRatio(encodedSolutionsLengths[i] ?? 0n, 1n)
    const compTerm = ratioMul(lambda, makeRatio(computeCosts[i] ?? 0n, 1n))
    total = ratioAdd(total, ratioAdd(solLen, compTerm))
  }
  return total
}

/**
 * Exact-rational 50%-boundary autonomous curriculum priority U(P) = 4 p (1 - p),
 * peaking identically at p = 1/2 -> 1/1.
 */
export function curriculumPriority(estimatedSuccessProb: ExactRatio): ExactRatio {
  const clamped = ratioMax(ZERO_RATIO, ratioMin(ONE_RATIO, estimatedSuccessProb))
  const complement = ratioSub(ONE_RATIO, clamped)
  return ratioMul(FOUR_RATIO, ratioMul(clamped, complement))
}

/**
 * Exact-rational metareasoning Value of Computation: VOC(c) = expectedUtilityGain - computeCost.
 */
export function valueOfComputation(
  expectedUtilityGain: ExactRatio,
  computeCost: ExactRatio,
): ExactRatio {
  return ratioSub(expectedUtilityGain, computeCost)
}

/**
 * Exact-rational operational intelligence measure I_B(A, D) = mean[Q(P, A(P, B))]
 * and exact learning rate Delta I / Delta n.
 */
export function evaluateOperationalIntelligence(
  qualitiesBefore: readonly ExactRatio[],
  qualitiesAfter: readonly ExactRatio[],
  experienceDelta: bigint,
): {
  readonly intelligenceBefore: ExactRatio
  readonly intelligenceAfter: ExactRatio
  readonly learningRate: ExactRatio
} {
  const exactMean = (arr: readonly ExactRatio[]): ExactRatio => {
    if (arr.length === 0) {
      return ZERO_RATIO
    }
    let sum: ExactRatio = ZERO_RATIO
    for (const q of arr) {
      sum = ratioAdd(sum, q)
    }
    return ratioDiv(sum, makeRatio(BigInt(arr.length), 1n))
  }
  const intelligenceBefore = exactMean(qualitiesBefore)
  const intelligenceAfter = exactMean(qualitiesAfter)
  const learningRate =
    experienceDelta > 0n
      ? ratioDiv(
          ratioSub(intelligenceAfter, intelligenceBefore),
          makeRatio(experienceDelta, 1n),
        )
      : ZERO_RATIO
  return { intelligenceBefore, intelligenceAfter, learningRate }
}

function buildAbstractGraph(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation, trace: ObservableEventTrace) => string,
): ProblemGraph {
  const graph = new ProblemGraph()
  const added = new Set<string>()
  for (const s of samples) {
    const src = classify(s.obsBefore, s.traceBefore)
    const dst = classify(s.obsAfter, s.traceAfter)
    const edgeId = `${src}->${dst}@${s.actionId}`
    if (!added.has(edgeId)) {
      added.add(edgeId)
      graph.addEdge({
        from: src,
        to: dst,
        action: `a${s.actionId}`,
        cost: finiteCost(1n),
      })
    }
  }
  return graph
}

/**
 * Identify the two most active raw sensor channels strictly from observable transition
 * statistics (zero semantic labels): captures frequent coordinate motion and surface flicker
 * so CEGAR Split must invent hidden causal predicates while Merge collapses redundant distinctions.
 */
function inferInitialDynamicChannels(samples: readonly TransitionSample[]): readonly number[] {
  const first = samples[0]
  if (first === undefined) {
    return [0]
  }
  const numChannels = first.obsBefore.channels.length
  const counts: { readonly ch: number; readonly changes: bigint }[] = []
  for (let ch = 0; ch < numChannels; ch += 1) {
    let changes = 0n
    for (const s of samples) {
      if (s.obsBefore.channels[ch] !== s.obsAfter.channels[ch]) {
        changes += 1n
      }
    }
    counts.push({ ch, changes })
  }
  counts.sort((a, b) =>
    a.changes !== b.changes ? (b.changes > a.changes ? 1 : -1) : a.ch - b.ch,
  )
  const limit = counts.length < 2 ? counts.length : 2
  return counts.slice(0, limit).map(c => c.ch)
}

export function runAutonomousRepresentationSolver(
  env: OpaqueEnvironment,
  flags: SolverAblationFlags = {
    enableSplit: true,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: true,
  },
  options: AutonomousSolverOptions = {},
): AutonomousSolveReport {
  const maxStates = options.maxExplorationStates ?? 256n
  const reuseHorizon = options.reuseHorizon ?? 4n
  const lambda = options.compressionLambda ?? DEFAULT_LAMBDA

  const explored = exploreOpaqueEnvironment(env, maxStates)
  const samples: TransitionSample[] = [...explored.samples]
  let totalExplorationSteps = explored.probeCount

  const baseChannels = options.initialBaseChannels
    ? [...options.initialBaseChannels]
    : [...inferInitialDynamicChannels(samples)]
  const predicates: CegarPredicate[] = []

  const classifyRaw = (obs: RawObservation, trace: ObservableEventTrace): string =>
    abstractKey(obs, trace, baseChannels, predicates)

  const initialClassCount = countDistinctClasses(samples, classifyRaw)
  const initialContradictions = findContradictions(samples, classifyRaw).totalCount

  // Step 0: Detect unbridged gap on the organic incomplete shallow-exploration frontier
  // (captured naturally before exploration reached the goal) via bidirectional search.
  const partialGraph = buildAbstractGraph(explored.incompleteExplorationSamples, classifyRaw)
  const initialReplay = env.replay([])
  const goalSample = samples.find(s => s.obsAfter.isGoal)
  const goalKeyInitial =
    goalSample !== undefined
      ? classifyRaw(goalSample.obsAfter, goalSample.traceAfter)
      : 'UNREACHABLE_GOAL'
  partialGraph.addState(goalKeyInitial)
  const gapProbe = bidirectionalSearch(
    partialGraph,
    classifyRaw(initialReplay.observation, initialReplay.trace),
    goalKeyInitial,
    8n,
  )
  const missingGapDetected = gapProbe.missingGap

  // Steps 1-3: Genuine Counterexample-Guided Abstraction Refinement (CEGAR) loop:
  //   1. Refine predicates via ascending-DL P_DSL synthesis until sample contradictions = 0
  //   2. Collapse redundant distinctions via Moore Coinductive Merge (StateQuotient)
  //   3. Plan on the abstract graph and verify live on OpaqueEnvironment; if the abstract plan
  //      is spurious on live execution, inject the concrete counterexample trace into samples and repeat.
  let splitsPerformed = 0n
  let postSplitClassCount = initialClassCount
  let postSplitContradictions = initialContradictions
  let postMergeClassCount = initialClassCount
  let postMergeContradictions = initialContradictions
  let classifyFinal: (obs: RawObservation, trace: ObservableEventTrace) => string = classifyRaw
  let abstractGraph = buildAbstractGraph(samples, classifyFinal)
  let startAbs = classifyFinal(initialReplay.observation, initialReplay.trace)
  let goalAbsSet = new Set<string>()
  let plan = breadthFirstSearch(abstractGraph, startAbs, s => goalAbsSet.has(s))
  let executedActions: number[] = []
  let groundSolved = false

  const maxSplits = explored.exploredStates > 64n ? explored.exploredStates : 64n
  const numActions = env.actionCount()
  const maxCegarRounds = flags.enableSplit ? 12 : 1

  for (let cegarRound = 0; cegarRound < maxCegarRounds; cegarRound += 1) {
    // Step 1: Failure-driven CEGAR Split loop using ascending-DL P_DSL synthesis (ZERO predicateCatalog)
    if (flags.enableSplit) {
      while (splitsPerformed < maxSplits) {
        const diag = findContradictions(samples, classifyRaw)
        if (diag.totalCount === 0n) {
          break
        }

        let chosenPredicate: DiscretePredicateAst | null = null
        let bestRemaining = diag.totalCount
        let bestDl = 0n

        for (const group of diag.groups) {
          const synth = synthesizeCompositionalPredicate(group.positives, group.negatives)
          if (!synth.found || synth.predicate === null) {
            continue
          }
          const trialPreds = [...predicates, synth.predicate]
          const trialClassify = (o: RawObservation, t: ObservableEventTrace): string =>
            abstractKey(o, t, baseChannels, trialPreds)
          const remaining = findContradictions(samples, trialClassify).totalCount
          const dl = synth.descriptionLength
          if (
            chosenPredicate === null ||
            remaining < bestRemaining ||
            (remaining === bestRemaining && dl < bestDl)
          ) {
            chosenPredicate = synth.predicate
            bestRemaining = remaining
            bestDl = dl
          }
        }

        if (chosenPredicate === null) {
          break
        }

        predicates.push(chosenPredicate)
        splitsPerformed += 1n

        // Active closure: probe outgoing transitions for any newly distinct unexpanded class
        const expandedClasses = new Set<string>()
        for (const s of samples) {
          expandedClasses.add(classifyRaw(s.obsBefore, s.traceBefore))
        }
        const unexpandedTargets: TransitionSample[] = []
        for (const s of samples) {
          const dstCls = classifyRaw(s.obsAfter, s.traceAfter)
          if (!expandedClasses.has(dstCls)) {
            expandedClasses.add(dstCls)
            unexpandedTargets.push(s)
          }
        }
        for (const target of unexpandedTargets) {
          for (let a = 0; a < numActions; a += 1) {
            const nextPrefix = [...target.prefixAfter, a]
            const nextRes = env.replay(nextPrefix)
            totalExplorationSteps += 1n
            samples.push({
              obsBefore: target.obsAfter,
              traceBefore: target.traceAfter,
              prefixBefore: target.prefixAfter,
              actionId: a,
              obsAfter: nextRes.observation,
              traceAfter: nextRes.trace,
              prefixAfter: nextPrefix,
            })
          }
        }
      }
    }

    postSplitClassCount = countDistinctClasses(samples, classifyRaw)
    postSplitContradictions = findContradictions(samples, classifyRaw).totalCount

    // Step 2: Coinductive Hopcroft Behavioral-Equivalence Merge via StateQuotient
    classifyFinal = classifyRaw
    postMergeClassCount = postSplitClassCount
    if (flags.enableMerge && postSplitContradictions === 0n) {
      const merged = buildCoinductiveBehavioralMerge(samples, classifyRaw, numActions)
      postMergeClassCount = merged.mergedClassCount
      classifyFinal = (obs: RawObservation, trace: ObservableEventTrace): string => {
        const raw = classifyRaw(obs, trace)
        return merged.quotient.classOfKey(raw) ?? raw
      }
    }
    postMergeContradictions = findContradictions(samples, classifyFinal).totalCount

    // Step 3: Plan on the learned abstract graph and verify directly on the opaque environment
    abstractGraph = buildAbstractGraph(samples, classifyFinal)
    startAbs = classifyFinal(initialReplay.observation, initialReplay.trace)
    goalAbsSet = new Set<string>()
    for (const s of samples) {
      if (s.obsAfter.isGoal) {
        goalAbsSet.add(classifyFinal(s.obsAfter, s.traceAfter))
      }
    }

    plan = breadthFirstSearch(abstractGraph, startAbs, s => goalAbsSet.has(s))

    executedActions = []
    groundSolved = false

    if (!plan.found || postSplitContradictions !== 0n) {
      break
    }

    for (const actLabel of plan.actions) {
      executedActions.push(Number.parseInt(actLabel.slice(1), 10))
    }
    const groundReplay = env.replay(executedActions)
    if (groundReplay.observation.isGoal) {
      groundSolved = true
      break
    }

    // Spurious abstract plan detected on live replay: record every concrete counterexample step
    // into samples so the next CEGAR round refutes the over-generalized predicate.
    if (!flags.enableSplit) {
      break
    }
    let curPrefix: number[] = []
    let curRes = initialReplay
    let addedCounterexample = false
    for (const act of executedActions) {
      const nextPrefix = [...curPrefix, act]
      const nextRes = env.replay(nextPrefix)
      totalExplorationSteps += 1n
      samples.push({
        obsBefore: curRes.observation,
        traceBefore: curRes.trace,
        prefixBefore: curPrefix,
        actionId: act,
        obsAfter: nextRes.observation,
        traceAfter: nextRes.trace,
        prefixAfter: nextPrefix,
      })
      addedCounterexample = true
      curPrefix = nextPrefix
      curRes = nextRes
    }
    if (!addedCounterexample || findContradictions(samples, classifyRaw).totalCount === 0n) {
      break
    }
  }

  const primitiveExecCost: DiscreteCost = groundSolved
    ? finiteCost(BigInt(executedActions.length))
    : ZERO_COST

  // Step 4: Bi-cost-honest resource-weighted macro-operator Compose
  // Execution cost of the macro is ALWAYS the honest sum of expanded primitive action costs
  // (NEVER hardcoded to 1), while planning depth and DL-guided search expansions compress.
  let macroName: string | null = null
  let macroDepthBefore = BigInt(executedActions.length)
  let macroDepthAfter = BigInt(executedActions.length)
  let macroExecCost: DiscreteCost = primitiveExecCost
  let macroBreakEvenHorizon: bigint | null = null

  const horizonCount = Number(reuseHorizon)
  const objBefore = resourceWeightedCompression(
    0n,
    Array.from({ length: horizonCount }, () => BigInt(executedActions.length)),
    Array.from({ length: horizonCount }, () => plan.statesExpanded),
    lambda,
  )
  let objAfter = objBefore

  if (flags.enableMacroCompose && groundSolved && plan.actions.length >= 2) {
    const candidateMacro = 'macro_unlock_and_reach'
    const honestPrimitiveCost = finiteCost(BigInt(plan.actions.length))
    const augmented = crystallizeMacroEdge(
      abstractGraph,
      candidateMacro,
      startAbs,
      plan.actions,
      honestPrimitiveCost,
    )
    // DL-guided (planning-depth) search over the macro-augmented graph
    const macroPlan = breadthFirstSearch(augmented, startAbs, s => goalAbsSet.has(s))
    const expandedBack = augmented.expandActions(macroPlan.actions)
    const expandedActionIds = expandedBack.map(aStr => Number.parseInt(aStr.slice(1), 10))
    const verifyReplay = env.replay(expandedActionIds)

    const verifiedExecCost = finiteCost(BigInt(expandedBack.length))
    if (
      macroPlan.found &&
      verifyReplay.observation.isGoal &&
      macroPlan.totalCost.kind === 'finite' &&
      macroPlan.totalCost.value === BigInt(expandedBack.length)
    ) {
      const libCost = BigInt(plan.actions.length)
      const perTaskBefore = ratioAdd(
        makeRatio(libCost, 1n),
        ratioMul(lambda, makeRatio(plan.statesExpanded, 1n)),
      )
      const perTaskAfter = ratioAdd(
        makeRatio(macroPlan.stepCount, 1n),
        ratioMul(lambda, makeRatio(macroPlan.statesExpanded, 1n)),
      )
      const perTaskSavings = ratioSub(perTaskBefore, perTaskAfter)
      if (ratioGt(perTaskSavings, ZERO_RATIO)) {
        macroBreakEvenHorizon = bigintDivCeil(libCost * perTaskSavings.den, perTaskSavings.num)
      }

      const candidateObj = resourceWeightedCompression(
        libCost,
        Array.from({ length: horizonCount }, () => macroPlan.stepCount),
        Array.from({ length: horizonCount }, () => macroPlan.statesExpanded),
        lambda,
      )
      if (ratioLt(candidateObj, objBefore)) {
        macroName = candidateMacro
        macroDepthBefore = BigInt(plan.actions.length)
        macroDepthAfter = macroPlan.stepCount
        macroExecCost = verifiedExecCost
        objAfter = candidateObj
      }
    }
  }

  return {
    solved: groundSolved,
    solutionActions: executedActions,
    solutionSteps: BigInt(executedActions.length),
    splitsPerformed,
    splitPredicates: predicates,
    splitPredicateFormulas: predicates.map(p => formatPredicateAst(p)),
    splitPredicateDescriptionLengths: predicates.map(p => predicateDescriptionLength(p)),
    initialClassCount,
    postSplitClassCount,
    postMergeClassCount,
    transitionContradictionsBeforeSplit: initialContradictions,
    transitionContradictionsAfterSplit: postSplitContradictions,
    transitionContradictionsAfterMerge: postMergeContradictions,
    macroName,
    macroDepthBefore,
    macroDepthAfter,
    macroExecCost,
    primitiveExecCost,
    macroBreakEvenHorizon,
    macroCompressionObjectiveBefore: objBefore,
    macroCompressionObjectiveAfter: objAfter,
    missingGapDetected,
    explorationSteps: totalExplorationSteps,
  }
}

function permutations(n: number): number[][] {
  const result: number[][] = []
  const used = new Array<boolean>(n).fill(false)
  const cur: number[] = []
  const backtrack = (): void => {
    if (cur.length === n) {
      result.push([...cur])
      return
    }
    for (let i = 0; i < n; i += 1) {
      if (used[i]) {
        continue
      }
      used[i] = true
      cur.push(i)
      backtrack()
      cur.pop()
      used[i] = false
    }
  }
  backtrack()
  return result
}

/**
 * Purely observable depth-2 local transition signature probe (ZERO hidden-state peeking).
 * Deduplicates frontier nodes strictly by RawObservation.channels and computes exact bigint
 * signed-effect and absolute-change matrices invariant to constant symbolOffset shifts.
 */
function probeObservableLocalSignature(
  env: OpaqueEnvironment,
  maxDepth = 2,
): {
  readonly signedEffects: readonly (readonly bigint[])[]
  readonly absEffects: readonly (readonly bigint[])[]
  readonly probeCount: bigint
} {
  const startObs = env.replay([]).observation
  const numCh = startObs.channels.length
  const numAct = env.actionCount()
  const signedEffects: bigint[][] = Array.from({ length: numAct }, () =>
    Array.from({ length: numCh }, () => 0n),
  )
  const absEffects: bigint[][] = Array.from({ length: numAct }, () =>
    Array.from({ length: numCh }, () => 0n),
  )
  let probeCount = 0n

  let frontier: (readonly number[])[] = [[]]
  const visited = new Set<string>([obsChannelKey(startObs)])

  for (let depth = 0; depth < maxDepth; depth += 1) {
    const nextFrontier: (readonly number[])[] = []
    for (const prefix of frontier) {
      const before = env.replay(prefix).observation
      for (let a = 0; a < numAct; a += 1) {
        const nextPrefix = [...prefix, a]
        const after = env.replay(nextPrefix).observation
        probeCount += 1n
        const signedRow = signedEffects[a]
        const absRow = absEffects[a]
        for (let ch = 0; ch < numCh; ch += 1) {
          const diff = (after.channels[ch] ?? 0n) - (before.channels[ch] ?? 0n)
          if (signedRow !== undefined) {
            signedRow[ch] = (signedRow[ch] ?? 0n) + diff
          }
          if (absRow !== undefined) {
            absRow[ch] = (absRow[ch] ?? 0n) + bigintAbs(diff)
          }
        }
        const key = obsChannelKey(after)
        if (!visited.has(key)) {
          visited.add(key)
          nextFrontier.push(nextPrefix)
        }
      }
    }
    frontier = nextFrontier
  }

  return { signedEffects, absEffects, probeCount }
}

/**
 * Purely observable Equivariant Analogy Transfer: discovers the action bijection pi_A and
 * channel correspondence pi_C matching source observable transition signatures to a
 * surface-permuted twin environment (g o phi = phi o f), with ZERO hidden-state peeking,
 * then directly transports and verifies the source solution through OpaqueEnvironment.replay.
 */
export function discoverEquivariantTransfer(
  sourceEnv: OpaqueEnvironment,
  twinEnv: OpaqueEnvironment,
  sourceReport: AutonomousSolveReport,
  enableTransfer = true,
): EquivariantTransferReport {
  if (!enableTransfer || !sourceReport.solved) {
    return {
      mappingFound: false,
      actionBijection: [],
      channelBijection: [],
      transferredSolved: false,
      transferredSolutionSteps: -1n,
      twinExplorationSteps: 0n,
      sourceExplorationSteps: sourceReport.explorationSteps,
    }
  }

  const srcProbe = probeObservableLocalSignature(sourceEnv, 2)
  const twinProbe = probeObservableLocalSignature(twinEnv, 2)
  const numAct = sourceEnv.actionCount()
  const numCh = sourceEnv.replay([]).observation.channels.length

  const actPerms = permutations(numAct)
  const chPerms = permutations(numCh)

  let foundActionMap: number[] | null = null
  let foundChannelMap: number[] | null = null
  let replayProbes = 0n

  outer: for (const piA of actPerms) {
    for (const piC of chPerms) {
      let exact = true
      for (let a = 0; a < numAct; a += 1) {
        const twinA = piA[a]
        const srcSigned = srcProbe.signedEffects[a]
        const twinSigned = twinA !== undefined ? twinProbe.signedEffects[twinA] : undefined
        const srcAbs = srcProbe.absEffects[a]
        const twinAbs = twinA !== undefined ? twinProbe.absEffects[twinA] : undefined
        if (
          srcSigned === undefined ||
          twinSigned === undefined ||
          srcAbs === undefined ||
          twinAbs === undefined
        ) {
          exact = false
          break
        }
        for (let ch = 0; ch < numCh; ch += 1) {
          const twinCh = piC[ch]
          if (
            twinCh === undefined ||
            srcSigned[ch] !== twinSigned[twinCh] ||
            srcAbs[ch] !== twinAbs[twinCh]
          ) {
            exact = false
            break
          }
        }
        if (!exact) {
          break
        }
      }
      if (exact) {
        const mappedActions: number[] = []
        for (const srcAct of sourceReport.solutionActions) {
          const mappedAct = piA[srcAct]
          if (mappedAct === undefined) {
            exact = false
            break
          }
          mappedActions.push(mappedAct)
        }
        if (exact) {
          replayProbes += BigInt(mappedActions.length)
          const res = twinEnv.replay(mappedActions)
          if (res.observation.isGoal) {
            foundActionMap = piA
            foundChannelMap = piC
            break outer
          }
        }
      }
    }
  }

  if (foundActionMap === null || foundChannelMap === null) {
    return {
      mappingFound: false,
      actionBijection: [],
      channelBijection: [],
      transferredSolved: false,
      transferredSolutionSteps: -1n,
      twinExplorationSteps: twinProbe.probeCount + replayProbes,
      sourceExplorationSteps: sourceReport.explorationSteps,
    }
  }

  return {
    mappingFound: true,
    actionBijection: foundActionMap,
    channelBijection: foundChannelMap,
    transferredSolved: true,
    transferredSolutionSteps: BigInt(sourceReport.solutionActions.length),
    twinExplorationSteps: twinProbe.probeCount + replayProbes,
    sourceExplorationSteps: sourceReport.explorationSteps,
  }
}

export { ratioCmp, ratioGt, ratioLe }
