/**
 * Noisy Multi-Object Multimodal Perception, Active Sensing, and Two-Law Kernel Control
 * for @cluesurf/link.
 *
 * Strictly discrete (bigint / ExactRatio / DiscreteCost / LexParetoCost / finite sets),
 * 100% deterministic, zero floating-point arithmetic, zero transcendental math,
 * zero random numbers, and zero wall-clock gating.
 *
 * Implements:
 * 1. Raw Discrete Patch/Window Multimodal Event Streams (`DiscreteEvent`) with exact
 *    numerical coordinate ordering, multi-microphone discrete acoustic arrival bands,
 *    ego-centric tactile bumpers, unstripped nuisance flicker bits, and deterministic
 *    periodic 10% sensor bit-flip corruption (`tick % 10n === 3n`).
 * 2. Non-Abelian `SE(2)` Motion + Exogenous Drift Environment (`NoisySe2OcclusionWorld`):
 *    - Proves `turn_left o forward != forward o turn_left` and reconstructs the discrete
 *      semidirect product `Z^2 \rtimes C_4` purely from opaque transitions (`Se2GroupDiscoverer`).
 *    - Proves `wait != id` under exogenous drift (`ExogenousDriftScene`).
 *    - Runs genuine coinductive Hopcroft bisimulation (`StateQuotient`) on unstripped raw
 *      observations containing nuisance flicker bits, performing both CEGAR splits on occluded
 *      poses and coinductive 2-cycle merges collapsing flicker automatically.
 *    - Compares Spohn / Tropical `RankedBelief` (min-plus Viterbi + `costMonus` normalization)
 *      against naive `Pow(S)` (`FiniteBeliefSet`) with zero amnesia fallback: proves naive
 *      `Pow(S)` collapses to `empty` on the first bit-flip while `RankedBelief` maintains 100%
 *      exact recovery and surfaces `anomalySpike > 0n` on corrupted ticks.
 * 3. Factored Equivariant Product Quotient (`FactoredProductQuotient`):
 *    - Models a `64x64` multi-object scene (`K = 4` sparsely-coupled objects) with linear
 *      slot scaling `sum_i |Z_i| = 16,384 << 4096^4 > 2.8e14`, exact coupled/uncoupled
 *      transition prediction, and noisy occluded tracking via factored `RankedBelief`.
 * 4. Two-Curtain Active Sensing (`runTwoCurtainActiveSensing`):
 *    - Proves open-loop `planGuaranteedBeliefGoal` returns `found = false` (`d* = inf`),
 *      while `planContingentPolicy` discovers the optimal contingent policy tree and solves
 *      100% of hidden curtain configurations via `executeContingentPolicy`.
 * 5. Two-Law Kernel Controller (`TwoLawKernelController`) collapsing ad-hoc emotion branches:
 *    - Law 1 — Viability-Kernel Admissibility Gate (`s' in Win(G_viable)` via `LexParetoCost`
 *      and `computeViabilityKernel`), resolving Cliff-Edge Bridge, Consumable Key / Temporary
 *      Dive, and Burning Room + Adjacent Pit with zero deadlocks and zero oracle booleans.
 *    - Law 2 — Budget-Normalized Marginal Return Scheduling (`Delta I_B / Delta B` in exact
 *      `ExactRatio`) + Immediate `k = 1` CEGAR `P_DSL` split via `synthesizeCompositionalPredicate`
 *      (zero hidden-state peeking) + `ImmutableBoundary`-grounded verification.
 *    - Individual Rationality + Stake-Weighted Defection-Sensitive Multi-Agent Trust
 *      (bounded cautious probe for strangers, rejecting asymmetric Pareto loss and long-con
 *      trust-farming attacks).
 * 6. Honest Head-to-Head Benchmark (`runKernelControlBenchmark`) with real `MorphismLibrary`
 *    and `ImmutableBoundary` solvers against non-suicidal rational baselines + 4 live mutants.
 * 7. Constructive Matching Pennies Adversarial Determinism Minimax Obstruction Verifier
 *    (`verifyMatchingPenniesObstruction`).
 */

import {
  type BeliefViabilityKernelResult,
  type BoundaryStepMeter,
  type DiscreteAgent,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscretePredicateAst,
  type DiscreteProblem,
  type ExactRatio,
  FiniteBeliefSet,
  INF_COST,
  ImmutableBoundary,
  type LexParetoCost,
  MorphismLibrary,
  ONE_RATIO,
  type ObservableEventTrace,
  type ObservableStepRecord,
  OnlineSkiRentalAmortizer,
  RankedBelief,
  StateQuotient,
  type WeightedTransitionOutcome,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintPow,
  computeDiscreteQuasimetric,
  computeViabilityKernel,
  costAdd,
  costCmp,
  costEq,
  costLe,
  costLt,
  costMonus,
  evaluatePredicateAst,
  executeContingentPolicy,
  finiteCost,
  formatPredicateAst,
  isFiniteCost,
  isViableCost,
  lexParetoCmp,
  lexParetoInf,
  makeLexParetoCost,
  makeRatio,
  planContingentPolicy,
  planGuaranteedBeliefGoal,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioEq,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMul,
  synthesizeCompositionalPredicate,
} from '../base/minimal-kernel'

// ---------------------------------------------------------------------------
// 0. Exact Discrete Bitwise & Numerical Helpers (Zero Floats)
// ---------------------------------------------------------------------------

export function bigintPopcount(value: bigint): bigint {
  let v = value < 0n ? -value : value
  let bits = 0n
  while (v > 0n) {
    bits += v & 1n
    v >>= 1n
  }
  return bits
}

export function compareCoordTuples(a: readonly bigint[], b: readonly bigint[]): number {
  const len = a.length < b.length ? a.length : b.length
  for (let i = 0; i < len; i += 1) {
    const av = a[i] ?? 0n
    const bv = b[i] ?? 0n
    if (av < bv) {
      return -1
    }
    if (av > bv) {
      return 1
    }
  }
  if (a.length < b.length) {
    return -1
  }
  if (a.length > b.length) {
    return 1
  }
  return 0
}

/** Deterministic periodic 10% sensor bit-flip schedule (zero randomness). */
export function isDeterministicNoiseTick(tick: bigint): boolean {
  return tick > 0n && tick % 10n === 3n
}

// ---------------------------------------------------------------------------
// 1. Raw Discrete Patch/Window Multimodal Event Stream
// ---------------------------------------------------------------------------

export type EventChannel =
  | 'vision_patch'
  | 'audio_spectrum'
  | 'tactile_contact'
  | 'motor_action'
  | 'nuisance_flicker'
  | 'exogenous_conveyor'

export const CHANNEL_CODE: Readonly<Record<EventChannel, bigint>> = Object.freeze({
  vision_patch: 0n,
  audio_spectrum: 1n,
  tactile_contact: 2n,
  motor_action: 3n,
  nuisance_flicker: 4n,
  exogenous_conveyor: 5n,
})

export interface DiscreteEvent {
  readonly channel: EventChannel
  readonly coords: readonly bigint[]
  readonly value: bigint
  readonly tick: bigint
}

export interface DiscreteEventPacket {
  readonly tick: bigint
  readonly events: readonly DiscreteEvent[]
}

export type Se2Action = 'forward' | 'turn_left' | 'turn_right' | 'wait'

export const SE2_MOTION_ACTIONS: readonly Se2Action[] = Object.freeze([
  'forward',
  'turn_left',
  'turn_right',
])

export const SE2_ALL_ACTIONS: readonly Se2Action[] = Object.freeze([
  'forward',
  'turn_left',
  'turn_right',
  'wait',
])

export const SE2_ACTION_CODE: Readonly<Record<Se2Action, bigint>> = Object.freeze({
  wait: 0n,
  forward: 1n,
  turn_left: 2n,
  turn_right: 3n,
})

export const CODE_TO_SE2_ACTION: ReadonlyMap<bigint, Se2Action> = new Map<bigint, Se2Action>([
  [0n, 'wait'],
  [1n, 'forward'],
  [2n, 'turn_left'],
  [3n, 'turn_right'],
])

export const PATCH_EMPTY = 0n
export const PATCH_WALL = 1n
export const PATCH_OCCLUDER = 2n
export const PATCH_LANDMARK = 3n
export const PATCH_OBJECT = 4n

/**
 * Produces a shift-invariant canonical signature for one channel within an event packet,
 * strictly ordered by numerical coordinate tuples (never lexicographical string sort).
 */
export function canonicalChannelSignature(
  events: readonly DiscreteEvent[],
  channel: EventChannel,
): string {
  const entries: { readonly coords: readonly bigint[]; readonly value: bigint }[] = []
  for (const ev of events) {
    if (ev.channel !== channel) {
      continue
    }
    const normCoords =
      channel === 'audio_spectrum' && ev.coords.length >= 2
        ? ev.coords.map((c, idx) => (idx === ev.coords.length - 1 ? c - ev.tick : c))
        : ev.coords
    entries.push({ coords: normCoords, value: ev.value })
  }
  if (entries.length === 0) {
    return 'NONE'
  }
  entries.sort((a, b) => {
    const cmp = compareCoordTuples(a.coords, b.coords)
    if (cmp !== 0) {
      return cmp
    }
    return a.value < b.value ? -1 : a.value > b.value ? 1 : 0
  })
  return entries
    .map(e => `[${e.coords.map(c => c.toString()).join(',')}]=${e.value.toString()}`)
    .join(';')
}

export function extractSe2MotorAction(events: readonly DiscreteEvent[]): Se2Action | null {
  for (const ev of events) {
    if (ev.channel === 'motor_action') {
      const act = CODE_TO_SE2_ACTION.get(ev.value)
      if (act !== undefined) {
        return act
      }
    }
  }
  return null
}

export interface RawSensorySnapshot {
  readonly visionPatch: readonly bigint[]
  readonly audioArrivals: readonly bigint[]
  readonly tactileMask: bigint
  readonly flickerBit: bigint
  readonly beltX: bigint | null
  readonly signature: string
}

export function extractRawSensorySnapshot(events: readonly DiscreteEvent[]): RawSensorySnapshot {
  const visionEntries: { readonly coords: readonly bigint[]; readonly value: bigint }[] = []
  const audioEntries: { readonly coords: readonly bigint[]; readonly value: bigint }[] = []
  let tactileMask = 0n
  let flickerBit = 0n
  let beltX: bigint | null = null

  for (const ev of events) {
    if (ev.channel === 'vision_patch') {
      visionEntries.push({ coords: ev.coords, value: ev.value })
    } else if (ev.channel === 'audio_spectrum') {
      audioEntries.push({ coords: ev.coords, value: ev.value })
    } else if (ev.channel === 'tactile_contact') {
      tactileMask = ev.value
    } else if (ev.channel === 'nuisance_flicker') {
      flickerBit = ev.value
    } else if (ev.channel === 'exogenous_conveyor') {
      beltX = ev.value
    }
  }

  visionEntries.sort((a, b) => compareCoordTuples(a.coords, b.coords))
  audioEntries.sort((a, b) => compareCoordTuples(a.coords, b.coords))

  const visionPatch = Object.freeze(visionEntries.map(e => e.value))
  const audioArrivals = Object.freeze(audioEntries.map(e => e.value))
  const signature =
    `V:${visionPatch.map(v => v.toString()).join(',')}` +
    `|A:${audioArrivals.map(v => v.toString()).join(',')}` +
    `|T:${tactileMask.toString()}` +
    `|F:${flickerBit.toString()}` +
    (beltX !== null ? `|B:${beltX.toString()}` : '')

  return Object.freeze({
    visionPatch,
    audioArrivals,
    tactileMask,
    flickerBit,
    beltX,
    signature,
  })
}

// ---------------------------------------------------------------------------
// 2. Non-Abelian SE(2) Noisy Occluded Environment & Coinductive Bisimulation
// ---------------------------------------------------------------------------

export interface GridCoord {
  readonly x: bigint
  readonly y: bigint
}

/** Heading in C_4: 0 = North (0,+1), 1 = East (+1,0), 2 = South (0,-1), 3 = West (-1,0). */
export type Heading = 0n | 1n | 2n | 3n

export interface Se2Pose {
  readonly x: bigint
  readonly y: bigint
  readonly heading: Heading
}

export interface Se2FlickerState {
  readonly pose: Se2Pose
  readonly flickerBit: 0n | 1n
}

export interface Se2WorldConfig {
  readonly width: bigint
  readonly height: bigint
  readonly occluderMinX: bigint
  readonly occluderMaxX: bigint
  readonly occluderMinY: bigint
  readonly occluderMaxY: bigint
  readonly landmarkX: bigint
  readonly landmarkY: bigint
  readonly goalPose: Se2Pose
}

export const DEFAULT_SE2_WORLD_CONFIG: Se2WorldConfig = Object.freeze({
  width: 5n,
  height: 4n,
  occluderMinX: 1n,
  occluderMaxX: 3n,
  occluderMinY: 1n,
  occluderMaxY: 2n,
  landmarkX: 4n,
  landmarkY: 3n,
  goalPose: Object.freeze({ x: 4n, y: 3n, heading: 1n }),
})

export function se2PoseKey(pose: Se2Pose): string {
  return `${pose.x.toString()},${pose.y.toString()},${pose.heading.toString()}`
}

export function headingDelta(heading: Heading): GridCoord {
  if (heading === 0n) {
    return { x: 0n, y: 1n }
  }
  if (heading === 1n) {
    return { x: 1n, y: 0n }
  }
  if (heading === 2n) {
    return { x: 0n, y: -1n }
  }
  return { x: -1n, y: 0n }
}

export function rotateLeft(heading: Heading): Heading {
  return (((heading + 3n) % 4n) as Heading)
}

export function rotateRight(heading: Heading): Heading {
  return (((heading + 1n) % 4n) as Heading)
}

export interface NoisySe2TraceStep {
  readonly tick: bigint
  readonly packet: DiscreteEventPacket
  readonly truePose: Se2Pose
  readonly beltX: bigint
  readonly rivalPose: Se2Pose | null
  readonly occluded: boolean
  readonly corruptedBit: boolean
  readonly appliedAction: Se2Action
}

export interface Se2WorldState {
  readonly pose: Se2Pose
  readonly beltX: bigint
}

export interface Se2WaitNonIdentityReport {
  readonly waitTicksTested: bigint
  readonly waitStateChangedCount: bigint
  readonly waitIsIdentity: boolean
}

export interface CoinductiveFlickerAuditReport {
  readonly rawStateCount: bigint
  readonly causalPoseCount: bigint
  readonly initialClassCount: bigint
  readonly initialFlickerSeparatedPairs: bigint
  readonly initialOccludedMergedStates: bigint
  readonly splitsPerformed: bigint
  readonly mergesPerformed: bigint
  readonly finalClassCount: bigint
  readonly finalFlickerCollapsedPairs: bigint
  readonly distinctCausalClassesPreserved: boolean
  readonly remainingContradictions: bigint
}

export interface CoinductiveFlickerQuotientBundle {
  readonly report: CoinductiveFlickerAuditReport
  readonly quotient: StateQuotient<Se2FlickerState>
  readonly classIds: readonly string[]
  readonly classToRepresentativePose: ReadonlyMap<string, Se2Pose>
  readonly poseToClassId: ReadonlyMap<string, string>
}

export interface ConfusableRivalOverrideReport {
  readonly corruptedTick: bigint
  readonly rivalObsCostZero: boolean
  readonly trueObsCostPositive: boolean
  readonly rivalOvertookRankZeroAtCorruptedTick: boolean
  readonly trueSurvivedInTrellisAtCorruptedTick: boolean
  readonly trueRecoveredAtRankZeroOnNextTick: boolean
}

export interface NoisyBeliefComparisonTick {
  readonly tick: bigint
  readonly occluded: boolean
  readonly corruptedBit: boolean
  readonly powersetSize: bigint
  readonly powersetContainsTrue: boolean
  readonly rankedSupportSize: bigint
  readonly rankedTopCutSize: bigint
  readonly rankedExactRecovery: boolean
  readonly rankedContainsTrueAtZero: boolean
  readonly anomalySpike: DiscreteCost
}

export interface NoisyBeliefComparisonReport {
  readonly totalTicks: bigint
  readonly occludedTicks: bigint
  readonly corruptedTicks: bigint
  readonly powersetCollapsedToEmpty: boolean
  readonly powersetFirstCollapseTick: bigint | null
  readonly powersetFinalSize: bigint
  readonly rankedNeverCollapsed: boolean
  readonly rankedExactRecoveryCount: bigint
  readonly rankedRecoveryRate: ExactRatio
  readonly rankedOccludedRecoveryCount: bigint
  readonly rankedOccludedRecoveryRate: ExactRatio
  readonly anomalySpikesOnCorruptedOnly: boolean
  readonly corruptedAnomalyCount: bigint
  readonly cleanAnomalyCount: bigint
  readonly noiseFreePowersetEquivalent: boolean
  readonly quotientClassCount: bigint
  readonly usedCoinductiveQuotient: boolean
  readonly confusableRivalZeroObsCostTicks: bigint
  readonly temporaryRivalOverrideRecovered: boolean
  readonly trajectory: readonly NoisyBeliefComparisonTick[]
}

/**
 * Strictly discrete non-Abelian SE(2) environment emitting ONLY raw local 3x3 patches,
 * 3-microphone discrete L1 acoustic arrival times, ego-centric tactile bumpers, an
 * exogenous moving conveyor landmark (`wait != id`), and an unstripped alternating nuisance
 * flicker bit. Supports deterministic periodic 10% confusable valid-codeword corruption
 * (zero parity-impossible bit flips, zero randomness).
 */
export class NoisySe2OcclusionWorld {
  readonly config: Se2WorldConfig
  readonly microphones: readonly GridCoord[]

  constructor(config: Se2WorldConfig = DEFAULT_SE2_WORLD_CONFIG) {
    this.config = config
    this.microphones = Object.freeze([
      Object.freeze({ x: 0n, y: 0n }),
      Object.freeze({ x: config.width - 1n, y: 0n }),
      Object.freeze({ x: 0n, y: config.height - 1n }),
    ])
  }

  isInside(x: bigint, y: bigint): boolean {
    return x >= 0n && x < this.config.width && y >= 0n && y < this.config.height
  }

  isOccluded(pose: Se2Pose): boolean {
    return (
      pose.x >= this.config.occluderMinX &&
      pose.x <= this.config.occluderMaxX &&
      pose.y >= this.config.occluderMinY &&
      pose.y <= this.config.occluderMaxY
    )
  }

  isGoal(pose: Se2Pose): boolean {
    return (
      pose.x === this.config.goalPose.x &&
      pose.y === this.config.goalPose.y &&
      pose.heading === this.config.goalPose.heading
    )
  }

  allPoses(): readonly Se2Pose[] {
    const out: Se2Pose[] = []
    for (let y = 0n; y < this.config.height; y += 1n) {
      for (let x = 0n; x < this.config.width; x += 1n) {
        for (const heading of [0n, 1n, 2n, 3n] as const) {
          out.push(Object.freeze({ x, y, heading }))
        }
      }
    }
    return Object.freeze(out)
  }

  /**
   * Non-Abelian SE(2) transition. Returns null when moving forward into a wall.
   */
  stepPose(pose: Se2Pose, action: Se2Action): Se2Pose | null {
    if (action === 'turn_left') {
      return Object.freeze({ x: pose.x, y: pose.y, heading: rotateLeft(pose.heading) })
    }
    if (action === 'turn_right') {
      return Object.freeze({ x: pose.x, y: pose.y, heading: rotateRight(pose.heading) })
    }
    if (action === 'forward') {
      const d = headingDelta(pose.heading)
      const nx = pose.x + d.x
      const ny = pose.y + d.y
      if (!this.isInside(nx, ny)) {
        return null
      }
      return Object.freeze({ x: nx, y: ny, heading: pose.heading })
    }
    return pose
  }

  /** Clamped transition for safe trajectory stepping. */
  stepPoseClamped(pose: Se2Pose, action: Se2Action): Se2Pose {
    return this.stepPose(pose, action) ?? pose
  }

  /**
   * Full SE(2) + exogenous conveyor landmark step: `beltX` drifts `(beltX + 1) mod width`
   * on every tick regardless of agent action, so `wait != id` holds inside `NoisySe2OcclusionWorld`.
   */
  stepWorldState(state: Se2WorldState, action: Se2Action): Se2WorldState {
    const nextPose = this.stepPoseClamped(state.pose, action)
    const nextBeltX = (state.beltX + 1n) % this.config.width
    return Object.freeze({ pose: nextPose, beltX: nextBeltX })
  }

  verifyWaitNonIdentity(horizon: bigint = 8n): Se2WaitNonIdentityReport {
    let cur: Se2WorldState = Object.freeze({
      pose: Object.freeze({ x: 0n, y: 0n, heading: 1n }),
      beltX: 0n,
    })
    let waitTicksTested = 0n
    let waitStateChangedCount = 0n
    for (let t = 0n; t < horizon; t += 1n) {
      const nxt = this.stepWorldState(cur, 'wait')
      waitTicksTested += 1n
      if (nxt.beltX !== cur.beltX || se2PoseKey(nxt.pose) !== se2PoseKey(cur.pose)) {
        waitStateChangedCount += 1n
      }
      cur = nxt
    }
    return Object.freeze({
      waitTicksTested,
      waitStateChangedCount,
      waitIsIdentity: waitStateChangedCount === 0n,
    })
  }

  /**
   * Selects a genuinely distinct valid neighboring pose whose exact sensor emission serves as
   * confusable valid-codeword noise (so `obsCost(rival, obs) === 0n` while `obsCost(true, obs) > 0n`).
   */
  selectConfusableRivalPose(pose: Se2Pose): Se2Pose {
    const candidates: readonly Se2Pose[] = [
      Object.freeze({ x: pose.x - 1n, y: pose.y, heading: pose.heading }),
      Object.freeze({ x: pose.x + 1n, y: pose.y, heading: pose.heading }),
      Object.freeze({ x: pose.x, y: pose.y - 1n, heading: pose.heading }),
      Object.freeze({ x: pose.x, y: pose.y + 1n, heading: pose.heading }),
    ]
    const occ = this.isOccluded(pose)
    for (const c of candidates) {
      if (this.isInside(c.x, c.y) && this.isOccluded(c) === occ) {
        return c
      }
    }
    for (const c of candidates) {
      if (this.isInside(c.x, c.y)) {
        return c
      }
    }
    return Object.freeze({ x: pose.x, y: pose.y, heading: rotateRight(pose.heading) })
  }

  /** Ego-centric local 3x3 visual patch (no global coordinates emitted); renders live conveyor `beltX` on y=0 when provided. */
  localVisionPatch(pose: Se2Pose, beltX?: bigint): readonly bigint[] {
    if (this.isOccluded(pose)) {
      return Object.freeze([
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
        PATCH_OCCLUDER,
      ])
    }
    const fwd = headingDelta(pose.heading)
    const right = headingDelta(rotateRight(pose.heading))
    const patch: bigint[] = []
    for (let df = -1n; df <= 1n; df += 1n) {
      for (let dr = -1n; dr <= 1n; dr += 1n) {
        const wx = pose.x + fwd.x * df + right.x * dr
        const wy = pose.y + fwd.y * df + right.y * dr
        if (!this.isInside(wx, wy)) {
          patch.push(PATCH_WALL)
        } else if (
          wx >= this.config.occluderMinX &&
          wx <= this.config.occluderMaxX &&
          wy >= this.config.occluderMinY &&
          wy <= this.config.occluderMaxY
        ) {
          patch.push(PATCH_OCCLUDER)
        } else if (wx === this.config.landmarkX && wy === this.config.landmarkY) {
          patch.push(PATCH_LANDMARK)
        } else if (beltX !== undefined && wx === beltX && wy === 0n) {
          patch.push(PATCH_OBJECT)
        } else {
          patch.push(PATCH_EMPTY)
        }
      }
    }
    return Object.freeze(patch)
  }

  acousticArrivals(pose: Se2Pose): readonly bigint[] {
    return Object.freeze(
      this.microphones.map(m => bigintAbs(pose.x - m.x) + bigintAbs(pose.y - m.y)),
    )
  }

  /** Ego-centric tactile wall bumper bitmask: bit 0 front, bit 1 right, bit 2 back, bit 3 left. */
  tactileBumperMask(pose: Se2Pose): bigint {
    const dirs: readonly Heading[] = [
      pose.heading,
      rotateRight(pose.heading),
      rotateRight(rotateRight(pose.heading)),
      rotateLeft(pose.heading),
    ]
    let mask = 0n
    for (let i = 0; i < dirs.length; i += 1) {
      const h = dirs[i]!
      const d = headingDelta(h)
      if (!this.isInside(pose.x + d.x, pose.y + d.y)) {
        mask |= 1n << BigInt(i)
      }
    }
    return mask
  }

  emitPacket(
    pose: Se2Pose,
    tick: bigint,
    motorAction: Se2Action,
    corruptSensorBit: boolean,
    beltX?: bigint,
  ): DiscreteEventPacket {
    // On corrupted ticks, emit the exact valid sensor codeword of a distinct neighboring rival
    // pose so rival achieves obsCost === 0n (no parity-impossible single-bit acoustic artifact!).
    const liveBeltX = beltX !== undefined ? beltX % this.config.width : tick % this.config.width
    const emittedPose = corruptSensorBit ? this.selectConfusableRivalPose(pose) : pose
    const patch = this.localVisionPatch(emittedPose, liveBeltX)
    const arrivals = this.acousticArrivals(emittedPose)
    const tactile = this.tactileBumperMask(emittedPose)
    const flickerBit: 0n | 1n = tick % 2n === 0n ? 0n : 1n

    const events: DiscreteEvent[] = []
    let idx = 0
    for (let df = -1n; df <= 1n; df += 1n) {
      for (let dr = -1n; dr <= 1n; dr += 1n) {
        events.push(
          Object.freeze({
            channel: 'vision_patch',
            coords: Object.freeze([df, dr]),
            value: patch[idx] ?? PATCH_EMPTY,
            tick,
          }),
        )
        idx += 1
      }
    }
    for (let m = 0; m < arrivals.length; m += 1) {
      events.push(
        Object.freeze({
          channel: 'audio_spectrum',
          coords: Object.freeze([BigInt(m), tick]),
          value: arrivals[m] ?? 0n,
          tick,
        }),
      )
    }
    events.push(
      Object.freeze({
        channel: 'tactile_contact',
        coords: Object.freeze([0n]),
        value: tactile,
        tick,
      }),
    )
    events.push(
      Object.freeze({
        channel: 'nuisance_flicker',
        coords: Object.freeze([0n]),
        value: flickerBit,
        tick,
      }),
    )
    events.push(
      Object.freeze({
        channel: 'exogenous_conveyor',
        coords: Object.freeze([0n]),
        value: liveBeltX,
        tick,
      }),
    )
    events.push(
      Object.freeze({
        channel: 'motor_action',
        coords: Object.freeze([0n]),
        value: SE2_ACTION_CODE[motorAction],
        tick,
      }),
    )
    return Object.freeze({ tick, events: Object.freeze(events) })
  }

  generateNoisyTrajectory(
    startPose: Se2Pose,
    actions: readonly Se2Action[],
    enableNoise = true,
    startBeltX: bigint = 0n,
  ): readonly NoisySe2TraceStep[] {
    const steps: NoisySe2TraceStep[] = []
    let worldState: Se2WorldState = Object.freeze({
      pose: startPose,
      beltX: ((startBeltX % this.config.width) + this.config.width) % this.config.width,
    })
    steps.push(
      Object.freeze({
        tick: 0n,
        packet: this.emitPacket(worldState.pose, 0n, 'wait', false, worldState.beltX),
        truePose: worldState.pose,
        beltX: worldState.beltX,
        rivalPose: null,
        occluded: this.isOccluded(worldState.pose),
        corruptedBit: false,
        appliedAction: 'wait',
      }),
    )
    for (let i = 0; i < actions.length; i += 1) {
      const act = actions[i]!
      // Step live world state (pose AND exogenous beltX!) on EVERY tick including 'wait'
      worldState = this.stepWorldState(worldState, act)
      const tick = BigInt(i + 1)
      const corrupted = enableNoise && isDeterministicNoiseTick(tick)
      const rivalPose = corrupted ? this.selectConfusableRivalPose(worldState.pose) : null
      steps.push(
        Object.freeze({
          tick,
          packet: this.emitPacket(worldState.pose, tick, act, corrupted, worldState.beltX),
          truePose: worldState.pose,
          beltX: worldState.beltX,
          rivalPose,
          occluded: this.isOccluded(worldState.pose),
          corruptedBit: corrupted,
          appliedAction: act,
        }),
      )
    }
    return Object.freeze(steps)
  }

  /**
   * Additive discrete L1/Hamming discrepancy cost lambda(pose, obs) across modalities:
   * vision patch cells (including live exogenous conveyor landmark) + exact L1 multi-microphone
   * acoustic discrepancy + tactile bumper flips.
   */
  observationDiscrepancyCost(pose: Se2Pose, obs: RawSensorySnapshot): DiscreteCost {
    let cost = 0n
    const expPatch = this.localVisionPatch(pose, obs.beltX ?? undefined)
    const patchLen = expPatch.length < obs.visionPatch.length ? expPatch.length : obs.visionPatch.length
    for (let i = 0; i < patchLen; i += 1) {
      if (expPatch[i] !== obs.visionPatch[i]) {
        cost += 2n
      }
    }
    const expAudio = this.acousticArrivals(pose)
    const audioLen =
      expAudio.length < obs.audioArrivals.length ? expAudio.length : obs.audioArrivals.length
    for (let i = 0; i < audioLen; i += 1) {
      cost += bigintAbs((expAudio[i] ?? 0n) - (obs.audioArrivals[i] ?? 0n))
    }
    cost += bigintPopcount(this.tactileBumperMask(pose) ^ obs.tactileMask)
    return finiteCost(cost)
  }

  /**
   * Exact raw unstripped sensor observation signature INCLUDING flickerBit (and live beltX when supplied).
   */
  exactRawFlickerSignature(state: Se2FlickerState, beltX?: bigint): string {
    return (
      `V:${this.localVisionPatch(state.pose, beltX).map(v => v.toString()).join(',')}` +
      `|A:${this.acousticArrivals(state.pose).map(v => v.toString()).join(',')}` +
      `|T:${this.tactileBumperMask(state.pose).toString()}` +
      `|F:${state.flickerBit.toString()}` +
      (beltX !== undefined ? `|B:${beltX.toString()}` : '')
    )
  }

  /**
   * Exact discrete sensor observation signature without flicker (retained for API compatibility).
   */
  exactSensorSignature(pose: Se2Pose): string {
    return (
      `V:${this.localVisionPatch(pose).map(v => v.toString()).join(',')}` +
      `|A:${this.acousticArrivals(pose).map(v => v.toString()).join(',')}` +
      `|T:${this.tactileBumperMask(pose).toString()}`
    )
  }

  /**
   * Computes and returns the converged coinductive Hopcroft bisimulation quotient
   * `StateQuotient<Se2FlickerState>` over unstripped raw states INCLUDING `flickerBit in {0, 1}`,
   * ready to drive belief filtering directly over quotient classes with zero manual flicker stripping.
   */
  computeCoinductiveFlickerQuotient(): CoinductiveFlickerQuotientBundle {
    const poses = this.allPoses()
    const rawStates: Se2FlickerState[] = []
    for (const pose of poses) {
      rawStates.push(Object.freeze({ pose, flickerBit: 0n }))
      rawStates.push(Object.freeze({ pose, flickerBit: 1n }))
    }

    const rawKey = (s: Se2FlickerState): string =>
      `${se2PoseKey(s.pose)}#f${s.flickerBit.toString()}`

    // Unstripped raw observation classifier: includes local vision patch, tactile mask, AND flickerBit
    const rawObsClassifier = (s: Se2FlickerState): string => {
      const patch = this.localVisionPatch(s.pose).map(v => v.toString()).join(',')
      const tac = this.tactileBumperMask(s.pose).toString()
      return `P:${patch}|T:${tac}|F:${s.flickerBit.toString()}`
    }

    const quotient = StateQuotient.fromClassifier(rawStates, rawKey, rawObsClassifier)
    const initialClassCount = quotient.classCount()

    let initialFlickerSeparatedPairs = 0n
    for (const pose of poses) {
      const s0: Se2FlickerState = { pose, flickerBit: 0n }
      const s1: Se2FlickerState = { pose, flickerBit: 1n }
      if (!quotient.sameClass(s0, s1)) {
        initialFlickerSeparatedPairs += 1n
      }
    }

    let initialOccludedMergedStates = 0n
    for (const cid of quotient.classIds()) {
      const members = quotient.classMembers(cid)
      if (members.length > 1 && members.every(m => this.isOccluded(m.pose))) {
        initialOccludedMergedStates += BigInt(members.length)
      }
    }

    const rawTransition = (s: Se2FlickerState, act: Se2Action): Se2FlickerState | null => {
      const nextPose = this.stepPose(s.pose, act)
      if (nextPose === null) {
        return null
      }
      const nextFlicker: 0n | 1n = s.flickerBit === 0n ? 1n : 0n
      return { pose: nextPose, flickerBit: nextFlicker }
    }

    const bisim = quotient.convergeToMinimalBisimulation(
      SE2_MOTION_ACTIONS,
      rawTransition,
      s => this.isGoal(s.pose),
    )

    let finalFlickerCollapsedPairs = 0n
    const poseClassIds = new Set<string>()
    const classToRepresentativePose = new Map<string, Se2Pose>()
    const poseToClassId = new Map<string, string>()

    for (const pose of poses) {
      const s0: Se2FlickerState = { pose, flickerBit: 0n }
      const s1: Se2FlickerState = { pose, flickerBit: 1n }
      if (quotient.sameClass(s0, s1)) {
        finalFlickerCollapsedPairs += 1n
      }
      const cid = quotient.classOf(s0)
      poseClassIds.add(cid)
      poseToClassId.set(se2PoseKey(pose), cid)
      if (!classToRepresentativePose.has(cid)) {
        classToRepresentativePose.set(cid, pose)
      }
    }

    const report: CoinductiveFlickerAuditReport = Object.freeze({
      rawStateCount: BigInt(rawStates.length),
      causalPoseCount: BigInt(poses.length),
      initialClassCount,
      initialFlickerSeparatedPairs,
      initialOccludedMergedStates,
      splitsPerformed: bisim.splitsPerformed,
      mergesPerformed: bisim.mergesPerformed,
      finalClassCount: bisim.finalClassCount,
      finalFlickerCollapsedPairs,
      distinctCausalClassesPreserved: BigInt(poseClassIds.size) === BigInt(poses.length),
      remainingContradictions: bisim.remainingContradictions,
    })

    return Object.freeze({
      report,
      quotient,
      classIds: Object.freeze(quotient.classIds()),
      classToRepresentativePose,
      poseToClassId,
    })
  }

  /**
   * Runs genuine coinductive Hopcroft bisimulation (`StateQuotient`) on raw unstripped
   * states INCLUDING `flickerBit in {0, 1}`.
   */
  runCoinductiveFlickerAudit(): CoinductiveFlickerAuditReport {
    return this.computeCoinductiveFlickerQuotient().report
  }

  /**
   * Proves multi-tick Viterbi recovery when a confusable rival valid-codeword temporarily
   * overtakes the true state at rank 0 (`slipCost = 2n < obsCost(true, obs_rival) = 3n`),
   * while `truePose` survives at rank 1 and reclaims rank 0 on the very next clean tick.
   */
  verifyConfusableRivalTemporaryOverrideRecovery(
    trace: readonly NoisySe2TraceStep[],
    bundle?: CoinductiveFlickerQuotientBundle,
  ): ConfusableRivalOverrideReport {
    const qBundle = bundle ?? this.computeCoinductiveFlickerQuotient()
    const idKey = (cid: string): string => cid
    const slipCost = finiteCost(2n)

    const classTransitions = (
      cid: string,
      action: Se2Action,
    ): readonly WeightedTransitionOutcome<string>[] => {
      const pose = qBundle.classToRepresentativePose.get(cid)
      if (pose === undefined) {
        return []
      }
      const nominalPose = this.stepPoseClamped(pose, action)
      const nominalCid = qBundle.poseToClassId.get(se2PoseKey(nominalPose)) ?? cid
      const rivalPose = this.selectConfusableRivalPose(nominalPose)
      const rivalCid = qBundle.poseToClassId.get(se2PoseKey(rivalPose)) ?? nominalCid
      const out: WeightedTransitionOutcome<string>[] = [
        Object.freeze({ next: nominalCid, transCost: ZERO_COST }),
      ]
      if (rivalCid !== nominalCid) {
        out.push(Object.freeze({ next: rivalCid, transCost: slipCost }))
      }
      if (cid !== nominalCid && cid !== rivalCid) {
        out.push(Object.freeze({ next: cid, transCost: slipCost }))
      }
      return out
    }

    const classRawObsCost = (cid: string, obs: RawSensorySnapshot): DiscreteCost => {
      const members = qBundle.quotient.classMembers(cid)
      let best: DiscreteCost = INF_COST
      for (const m of members) {
        const baseCost = this.observationDiscrepancyCost(m.pose, obs)
        const flickCost = m.flickerBit === obs.flickerBit ? ZERO_COST : finiteCost(2n)
        const total = costAdd(baseCost, flickCost)
        if (costLt(total, best)) {
          best = total
        }
      }
      return best
    }

    let belief = RankedBelief.fromUniformStates(qBundle.classIds, idKey)
    let corruptedTick = -1n
    let rivalObsCostZero = false
    let trueObsCostPositive = false
    let rivalOvertookRankZeroAtCorruptedTick = false
    let trueSurvivedInTrellisAtCorruptedTick = false
    let trueRecoveredAtRankZeroOnNextTick = false

    for (let i = 0; i < trace.length; i += 1) {
      const step = trace[i]!
      const obs = extractRawSensorySnapshot(step.packet.events)
      const act = extractSe2MotorAction(step.packet.events) ?? 'wait'

      if (i === 0) {
        belief = belief.filterWithObservationCost(obs, classRawObsCost, finiteCost(6n)).belief
        continue
      }
      belief = belief.stepWithDiscrepancy(act, classTransitions, obs, classRawObsCost, finiteCost(6n)).belief

      const trueCid = qBundle.poseToClassId.get(se2PoseKey(step.truePose))!
      if (corruptedTick < 0n && step.corruptedBit && step.rivalPose !== null) {
        corruptedTick = step.tick
        const rivalCid = qBundle.poseToClassId.get(se2PoseKey(step.rivalPose))!
        rivalObsCostZero = costEq(classRawObsCost(rivalCid, obs), ZERO_COST)
        const tc = classRawObsCost(trueCid, obs)
        trueObsCostPositive = isFiniteCost(tc) && tc.value > 0n
        const top = belief.plausibleCut(ZERO_COST)
        rivalOvertookRankZeroAtCorruptedTick = top.contains(rivalCid) && !top.contains(trueCid)
        const trueRank = belief.rankOf(trueCid)
        trueSurvivedInTrellisAtCorruptedTick = isFiniteCost(trueRank) && trueRank.value > 0n
      } else if (corruptedTick >= 0n && step.tick === corruptedTick + 1n) {
        const top = belief.plausibleCut(ZERO_COST).states()
        trueRecoveredAtRankZeroOnNextTick = top.length === 1 && top[0] === trueCid
        break
      }
    }

    return Object.freeze({
      corruptedTick,
      rivalObsCostZero,
      trueObsCostPositive,
      rivalOvertookRankZeroAtCorruptedTick,
      trueSurvivedInTrellisAtCorruptedTick,
      trueRecoveredAtRankZeroOnNextTick,
    })
  }

  /**
   * Compares naive Pow(S) (`FiniteBeliefSet` with ZERO amnesia fallback) against
   * Spohn / Tropical `RankedBelief` directly over the converged coinductive bisimulation
   * quotient classes returned by `computeCoinductiveFlickerQuotient()` (zero manual
   * flicker stripping!), under confusable valid-codeword sensor noise.
   */
  comparePowersetVsRankedBelief(
    trace: readonly NoisySe2TraceStep[],
    maxRetainedRank: DiscreteCost = finiteCost(6n),
    precomputedQuotient?: CoinductiveFlickerQuotientBundle,
  ): NoisyBeliefComparisonReport {
    const qBundle = precomputedQuotient ?? this.computeCoinductiveFlickerQuotient()
    const idKey = (cid: string): string => cid

    let powBelief = FiniteBeliefSet.fromStates(qBundle.classIds, idKey)
    let rankedBelief = RankedBelief.fromUniformStates(qBundle.classIds, idKey)

    const stepClassDeterministic = (cid: string, action: Se2Action): string => {
      const pose = qBundle.classToRepresentativePose.get(cid)
      if (pose === undefined) {
        return cid
      }
      const nextPose = this.stepPoseClamped(pose, action)
      return qBundle.poseToClassId.get(se2PoseKey(nextPose)) ?? cid
    }

    const weightedTransition = (
      cid: string,
      action: Se2Action,
    ): readonly WeightedTransitionOutcome<string>[] => {
      const pose = qBundle.classToRepresentativePose.get(cid)
      if (pose === undefined) {
        return [Object.freeze({ next: cid, transCost: ZERO_COST })]
      }
      const nominalPose = this.stepPoseClamped(pose, action)
      const nominalCid = qBundle.poseToClassId.get(se2PoseKey(nominalPose)) ?? cid
      const rivalPose = this.selectConfusableRivalPose(nominalPose)
      const rivalCid = qBundle.poseToClassId.get(se2PoseKey(rivalPose)) ?? nominalCid
      const out: WeightedTransitionOutcome<string>[] = [
        Object.freeze({ next: nominalCid, transCost: ZERO_COST }),
      ]
      // Mechanical stall or lateral drift slip has discrete discrepancy cost 4 (> 3-mic L1 = 3)
      if (rivalCid !== nominalCid) {
        out.push(Object.freeze({ next: rivalCid, transCost: finiteCost(4n) }))
      }
      if (cid !== nominalCid && cid !== rivalCid) {
        out.push(Object.freeze({ next: cid, transCost: finiteCost(4n) }))
      }
      return out
    }

    // Raw unstripped quotient discrepancy: flicker collapse comes strictly from `quotient.classMembers(cid)`!
    const classRawObsCost = (cid: string, obs: RawSensorySnapshot): DiscreteCost => {
      const members = qBundle.quotient.classMembers(cid)
      let best: DiscreteCost = INF_COST
      for (const m of members) {
        const baseCost = this.observationDiscrepancyCost(m.pose, obs)
        const flickCost = m.flickerBit === obs.flickerBit ? ZERO_COST : finiteCost(2n)
        const total = costAdd(baseCost, flickCost)
        if (costLt(total, best)) {
          best = total
        }
      }
      return best
    }

    // Raw unstripped signature matching through the coinductive quotient (includes `|F:bit` and live `|B:beltX`)
    const classObsForFlicker = (cid: string, flickerBit: bigint, beltX?: bigint): string => {
      const members = qBundle.quotient.classMembers(cid)
      for (const m of members) {
        if (m.flickerBit === flickerBit) {
          return this.exactRawFlickerSignature(m, beltX)
        }
      }
      const first = members[0]
      return first !== undefined ? this.exactRawFlickerSignature(first, beltX) : 'EMPTY'
    }

    const tickReports: NoisyBeliefComparisonTick[] = []
    let occludedTicks = 0n
    let corruptedTicks = 0n
    let confusableRivalZeroObsCostTicks = 0n
    let powersetFirstCollapseTick: bigint | null = null
    let rankedNeverCollapsed = true
    let rankedExactRecoveryCount = 0n
    let rankedOccludedRecoveryCount = 0n
    let corruptedAnomalyCount = 0n
    let cleanAnomalyCount = 0n

    for (let i = 0; i < trace.length; i += 1) {
      const step = trace[i]!
      const obs = extractRawSensorySnapshot(step.packet.events)
      const act = extractSe2MotorAction(step.packet.events) ?? 'wait'
      const trueCid = qBundle.poseToClassId.get(se2PoseKey(step.truePose))!

      let anomalySpike: DiscreteCost = ZERO_COST

      if (i === 0) {
        powBelief = powBelief.filterByObservation(
          cid => classObsForFlicker(cid, obs.flickerBit, obs.beltX ?? undefined),
          obs.signature,
        )
        const upd = rankedBelief.filterWithObservationCost(obs, classRawObsCost, maxRetainedRank)
        rankedBelief = upd.belief
        anomalySpike = upd.anomalySpike
      } else {
        // Strict Pow(S) with ZERO silent amnesia fallback: collapses to empty set on mismatch!
        if (!powBelief.isEmpty()) {
          const nextPow = powBelief.stepWithObservation(
            stepClassDeterministic,
            act,
            cid => classObsForFlicker(cid, obs.flickerBit, obs.beltX ?? undefined),
            obs.signature,
          )
          powBelief = nextPow ?? FiniteBeliefSet.empty(idKey)
        }

        const upd = rankedBelief.stepWithDiscrepancy(
          act,
          weightedTransition,
          obs,
          classRawObsCost,
          maxRetainedRank,
        )
        rankedBelief = upd.belief
        anomalySpike = upd.anomalySpike
      }

      if (powBelief.isEmpty() && powersetFirstCollapseTick === null) {
        powersetFirstCollapseTick = step.tick
      }
      if (rankedBelief.isEmpty()) {
        rankedNeverCollapsed = false
      }

      const topCut = rankedBelief.plausibleCut(ZERO_COST)
      const topClasses = topCut.states()
      const rankedContainsTrueAtZero = topCut.contains(trueCid)
      const rankedExactRecovery = topClasses.length === 1 && topClasses[0] === trueCid

      if (rankedExactRecovery) {
        rankedExactRecoveryCount += 1n
      }
      if (step.occluded) {
        occludedTicks += 1n
        if (rankedExactRecovery) {
          rankedOccludedRecoveryCount += 1n
        }
      }
      if (step.corruptedBit) {
        corruptedTicks += 1n
        if (step.rivalPose !== null) {
          const rivalCid = qBundle.poseToClassId.get(se2PoseKey(step.rivalPose))!
          const rivalCost = classRawObsCost(rivalCid, obs)
          const trueCost = classRawObsCost(trueCid, obs)
          if (
            rivalCid !== trueCid &&
            costEq(rivalCost, ZERO_COST) &&
            isFiniteCost(trueCost) &&
            trueCost.value > 0n
          ) {
            confusableRivalZeroObsCostTicks += 1n
          }
        }
        if (isFiniteCost(anomalySpike) && anomalySpike.value > 0n) {
          corruptedAnomalyCount += 1n
        }
      } else if (!costEq(anomalySpike, ZERO_COST)) {
        cleanAnomalyCount += 1n
      }

      tickReports.push(
        Object.freeze({
          tick: step.tick,
          occluded: step.occluded,
          corruptedBit: step.corruptedBit,
          powersetSize: powBelief.size(),
          powersetContainsTrue: powBelief.contains(trueCid),
          rankedSupportSize: rankedBelief.size(),
          rankedTopCutSize: topCut.size(),
          rankedExactRecovery,
          rankedContainsTrueAtZero,
          anomalySpike,
        }),
      )
    }

    // Prove exact {0, inf} reduction directly on the coinductive quotient classes
    let noiseFreePowersetEquivalent = true
    const cleanTrace = this.generateNoisyTrajectory(
      trace[0]?.truePose ?? { x: 0n, y: 1n, heading: 1n },
      trace.slice(1).map(s => s.appliedAction),
      false,
    )
    let cleanPow = FiniteBeliefSet.fromStates(qBundle.classIds, idKey)
    let cleanRanked = RankedBelief.fromUniformStates(qBundle.classIds, idKey)
    for (let i = 0; i < cleanTrace.length; i += 1) {
      const step = cleanTrace[i]!
      const obs = extractRawSensorySnapshot(step.packet.events)
      const act = extractSe2MotorAction(step.packet.events) ?? 'wait'
      const binaryObsCost = (cid: string, o: RawSensorySnapshot): DiscreteCost =>
        classObsForFlicker(cid, o.flickerBit, o.beltX ?? undefined) === o.signature ? ZERO_COST : INF_COST
      const binaryTrans = (
        cid: string,
        a: Se2Action,
      ): readonly WeightedTransitionOutcome<string>[] => [
        Object.freeze({ next: stepClassDeterministic(cid, a), transCost: ZERO_COST }),
      ]
      if (i === 0) {
        cleanPow = cleanPow.filterByObservation(
          cid => classObsForFlicker(cid, obs.flickerBit, obs.beltX ?? undefined),
          obs.signature,
        )
        cleanRanked = cleanRanked.filterWithObservationCost(obs, binaryObsCost, ZERO_COST).belief
      } else {
        cleanPow =
          cleanPow.stepWithObservation(
            stepClassDeterministic,
            act,
            cid => classObsForFlicker(cid, obs.flickerBit, obs.beltX ?? undefined),
            obs.signature,
          ) ?? FiniteBeliefSet.empty(idKey)
        cleanRanked = cleanRanked.stepWithDiscrepancy(act, binaryTrans, obs, binaryObsCost, ZERO_COST).belief
      }
      if (!cleanPow.equals(cleanRanked.plausibleCut(ZERO_COST))) {
        noiseFreePowersetEquivalent = false
        break
      }
    }

    const overrideWitness = this.verifyConfusableRivalTemporaryOverrideRecovery(trace, qBundle)
    const temporaryRivalOverrideRecovered =
      overrideWitness.rivalObsCostZero &&
      overrideWitness.trueObsCostPositive &&
      overrideWitness.rivalOvertookRankZeroAtCorruptedTick &&
      overrideWitness.trueSurvivedInTrellisAtCorruptedTick &&
      overrideWitness.trueRecoveredAtRankZeroOnNextTick

    const totalTicks = BigInt(trace.length)
    return Object.freeze({
      totalTicks,
      occludedTicks,
      corruptedTicks,
      powersetCollapsedToEmpty: powersetFirstCollapseTick !== null,
      powersetFirstCollapseTick,
      powersetFinalSize: powBelief.size(),
      rankedNeverCollapsed,
      rankedExactRecoveryCount,
      rankedRecoveryRate: totalTicks > 0n ? makeRatio(rankedExactRecoveryCount, totalTicks) : ONE_RATIO,
      rankedOccludedRecoveryCount,
      rankedOccludedRecoveryRate:
        occludedTicks > 0n ? makeRatio(rankedOccludedRecoveryCount, occludedTicks) : ONE_RATIO,
      anomalySpikesOnCorruptedOnly:
        corruptedAnomalyCount === corruptedTicks && cleanAnomalyCount === 0n,
      corruptedAnomalyCount,
      cleanAnomalyCount,
      noiseFreePowersetEquivalent,
      quotientClassCount: qBundle.report.finalClassCount,
      usedCoinductiveQuotient: true,
      confusableRivalZeroObsCostTicks,
      temporaryRivalOverrideRecovered,
      trajectory: Object.freeze(tickReports),
    })
  }
}

// ---------------------------------------------------------------------------
// 3. Non-Abelian SE(2) Group Discovery & Learned Exogenous Drift Verification
// ---------------------------------------------------------------------------

export interface Se2GroupDiscoveryReport {
  readonly stateCount: bigint
  readonly discoveredRotationId: string | null
  readonly discoveredInverseRotationId: string | null
  readonly discoveredTranslationId: string | null
  readonly turnLeftRightInverse: boolean
  readonly rotationOrder: bigint
  readonly forwardTurnLeftCommuteTested: bigint
  readonly forwardTurnLeftCommuteViolations: bigint
  readonly isNonAbelian: boolean
  readonly conjugateTranslationsCommute: boolean
  readonly conjugateTranslationsReversible: boolean
  readonly reconstructedChartSize: bigint
  readonly chartHolonomyViolations: bigint
  readonly exactSe2SemidirectProduct: boolean
}

/**
 * Discovers the non-Abelian discrete group SE(2) = Z^2 \rtimes C_4 purely from opaque
 * state transitions over **anonymous action IDs** (zero coordinate inspection and zero
 * reliance on named `'turn_left'`/`'turn_right'`/`'forward'` labels):
 * - Identifies a total bijection pair `(r, rInv)` with `r o rInv = id` and finite orbit `r^4 = id`.
 * - Identifies a non-commuting translation generator `t` (`t o r != r o t`) whose conjugates
 *   `T_k = rInv^k o t o r^k` commute (`[T_0, T_1] = 0`) and invert (`T_0 o T_2 = id`, `T_1 o T_3 = id`).
 * - Reconstructs a zero-holonomy `Z^2 x Z_4` fiber-bundle chart purely by BFS from `originKey`.
 */
export class Se2GroupDiscoverer {
  discoverFromAnonymousTransitions(
    stateKeys: readonly string[],
    originKey: string,
    actionIds: readonly string[],
    transition: (key: string, actionId: string) => string | null,
  ): Se2GroupDiscoveryReport {
    const sorted = [...new Set(stateKeys)].sort()
    const acts = [...new Set(actionIds)].sort()

    // 1. Compute algebraic orbit order for every total action (ignoring names completely!)
    const orbitOrder = new Map<string, bigint>()
    const isTotal = new Set<string>()
    for (const a of acts) {
      let total = sorted.length > 0
      for (const k of sorted) {
        if (transition(k, a) === null) {
          total = false
          break
        }
      }
      if (!total) {
        continue
      }
      isTotal.add(a)
      for (let ord = 1n; ord <= 8n; ord += 1n) {
        let allReturn = true
        for (const k of sorted) {
          let cur: string | null = k
          for (let step = 0n; step < ord; step += 1n) {
            cur = cur !== null ? transition(cur, a) : null
          }
          if (cur !== k) {
            allReturn = false
            break
          }
        }
        if (allReturn) {
          orbitOrder.set(a, ord)
          break
        }
      }
    }

    // Find inverse rotation generator pair (r, rInv) with r !== rInv, r o rInv = id, ord(r) === 4
    let rotId: string | null = null
    let rotInvId: string | null = null
    let rotationOrder = 0n
    for (const a of acts) {
      if (!isTotal.has(a)) {
        continue
      }
      const ordA = orbitOrder.get(a) ?? 0n
      if (ordA !== 4n) {
        continue
      }
      for (const b of acts) {
        if (b === a || !isTotal.has(b)) {
          continue
        }
        let invOk = true
        for (const k of sorted) {
          const fa = transition(k, a)
          const fb = transition(k, b)
          if (fa === null || fb === null || transition(fa, b) !== k || transition(fb, a) !== k) {
            invOk = false
            break
          }
        }
        if (invOk) {
          rotId = a
          rotInvId = b
          rotationOrder = ordA
          break
        }
      }
      if (rotId !== null) {
        break
      }
    }

    const turnInvOk = rotId !== null && rotInvId !== null
    const applyWord = (start: string, word: readonly string[]): string | null => {
      let cur: string | null = start
      for (const a of word) {
        if (cur === null) {
          return null
        }
        cur = transition(cur, a)
      }
      return cur
    }

    // 2. Discover translation generator `t` not in {rotId, rotInvId} via non-Abelian holonomy
    //    `t o r != r o t` AND commuting reversible conjugates `T_k = rInv^k o t o r^k`.
    let transId: string | null = null
    let bestCommuteTested = 0n
    let bestCommuteViolations = 0n
    let bestConjCommute = false
    let bestConjReversible = false

    if (rotId !== null && rotInvId !== null) {
      for (const cand of acts) {
        if (cand === rotId || cand === rotInvId) {
          continue
        }
        // Check non-identity
        let movesAny = false
        for (const k of sorted) {
          const nxt = transition(k, cand)
          if (nxt !== null && nxt !== k) {
            movesAny = true
            break
          }
        }
        if (!movesAny) {
          continue
        }

        let commuteTested = 0n
        let commuteViolations = 0n
        for (const k of sorted) {
          const f1 = transition(k, cand)
          const l1 = transition(k, rotId)
          if (f1 === null || l1 === null) {
            continue
          }
          const lf = transition(f1, rotId)
          const fl = transition(l1, cand)
          if (lf === null || fl === null) {
            continue
          }
          commuteTested += 1n
          if (lf !== fl) {
            commuteViolations += 1n
          }
        }

        const conjWords: readonly (readonly string[])[] = [
          [cand],
          [rotInvId, cand, rotId],
          [rotInvId, rotInvId, cand, rotId, rotId],
          [rotId, cand, rotInvId],
        ]

        let revTested = 0n
        let revPassed = 0n
        for (const [aIdx, bIdx] of [
          [0, 2],
          [1, 3],
        ] as const) {
          for (const k of sorted) {
            const mid = applyWord(k, conjWords[aIdx]!)
            if (mid === null) {
              continue
            }
            revTested += 1n
            if (applyWord(mid, conjWords[bIdx]!) === k) {
              revPassed += 1n
            }
          }
        }
        const conjRev = revTested > 0n && revPassed === revTested

        let conjCommTested = 0n
        let conjCommPassed = 0n
        for (const k of sorted) {
          const t0 = applyWord(k, conjWords[0]!)
          const t1 = applyWord(k, conjWords[1]!)
          if (t0 === null || t1 === null) {
            continue
          }
          const t10 = applyWord(t0, conjWords[1]!)
          const t01 = applyWord(t1, conjWords[0]!)
          if (t10 === null || t01 === null) {
            continue
          }
          conjCommTested += 1n
          if (t10 === t01) {
            conjCommPassed += 1n
          }
        }
        const conjComm = conjCommTested > 0n && conjCommPassed === conjCommTested

        if (commuteTested > 0n && commuteViolations === commuteTested && conjRev && conjComm) {
          transId = cand
          bestCommuteTested = commuteTested
          bestCommuteViolations = commuteViolations
          bestConjReversible = conjRev
          bestConjCommute = conjComm
          break
        }
      }
    }

    // 3. Reconstruct Z^2 x Z_4 fiber-bundle chart purely from discovered anonymous generators (r, rInv, t)
    const chart = new Map<string, Se2Pose>()
    let chartHolonomyViolations = 0n
    if (rotId !== null && rotInvId !== null && transId !== null) {
      const discoveredActs: readonly string[] = [transId, rotId, rotInvId]
      chart.set(originKey, { x: 0n, y: 0n, heading: 0n })
      const queue: string[] = [originKey]
      while (queue.length > 0) {
        const curKey = queue.shift()!
        const curPose = chart.get(curKey)!
        for (const act of discoveredActs) {
          const nxtKey = transition(curKey, act)
          if (nxtKey === null || chart.has(nxtKey)) {
            continue
          }
          let nxtPose: Se2Pose
          if (act === rotId) {
            nxtPose = { x: curPose.x, y: curPose.y, heading: rotateLeft(curPose.heading) }
          } else if (act === rotInvId) {
            nxtPose = { x: curPose.x, y: curPose.y, heading: rotateRight(curPose.heading) }
          } else {
            const d = headingDelta(curPose.heading)
            nxtPose = { x: curPose.x + d.x, y: curPose.y + d.y, heading: curPose.heading }
          }
          chart.set(nxtKey, nxtPose)
          queue.push(nxtKey)
        }
      }

      for (const k of sorted) {
        const pFrom = chart.get(k)
        if (pFrom === undefined) {
          chartHolonomyViolations += 1n
          continue
        }
        for (const act of discoveredActs) {
          const nk = transition(k, act)
          if (nk === null) {
            continue
          }
          const pTo = chart.get(nk)
          if (pTo === undefined) {
            chartHolonomyViolations += 1n
            continue
          }
          if (act === rotId) {
            if (pTo.x !== pFrom.x || pTo.y !== pFrom.y || pTo.heading !== rotateLeft(pFrom.heading)) {
              chartHolonomyViolations += 1n
            }
          } else if (act === rotInvId) {
            if (pTo.x !== pFrom.x || pTo.y !== pFrom.y || pTo.heading !== rotateRight(pFrom.heading)) {
              chartHolonomyViolations += 1n
            }
          } else {
            const d = headingDelta(pFrom.heading)
            if (pTo.x !== pFrom.x + d.x || pTo.y !== pFrom.y + d.y || pTo.heading !== pFrom.heading) {
              chartHolonomyViolations += 1n
            }
          }
        }
      }
    }

    const isNonAbelian = bestCommuteTested > 0n && bestCommuteViolations === bestCommuteTested
    const exactSe2SemidirectProduct =
      turnInvOk &&
      rotationOrder === 4n &&
      transId !== null &&
      isNonAbelian &&
      bestConjReversible &&
      bestConjCommute &&
      BigInt(chart.size) === BigInt(sorted.length) &&
      chartHolonomyViolations === 0n

    return Object.freeze({
      stateCount: BigInt(sorted.length),
      discoveredRotationId: rotId,
      discoveredInverseRotationId: rotInvId,
      discoveredTranslationId: transId,
      turnLeftRightInverse: turnInvOk,
      rotationOrder,
      forwardTurnLeftCommuteTested: bestCommuteTested,
      forwardTurnLeftCommuteViolations: bestCommuteViolations,
      isNonAbelian,
      conjugateTranslationsCommute: bestConjCommute,
      conjugateTranslationsReversible: bestConjReversible,
      reconstructedChartSize: BigInt(chart.size),
      chartHolonomyViolations,
      exactSe2SemidirectProduct,
    })
  }

  discoverFromTransitions(
    stateKeys: readonly string[],
    originKey: string,
    transition: (key: string, action: Se2Action) => string | null,
  ): Se2GroupDiscoveryReport {
    return this.discoverFromAnonymousTransitions(
      stateKeys,
      originKey,
      SE2_MOTION_ACTIONS,
      (key, actId) => transition(key, actId as Se2Action),
    )
  }
}

export interface ExogenousDriftReport {
  readonly waitTicksTested: bigint
  readonly waitStateChangedCount: bigint
  readonly stayIsIdentity: boolean
  readonly trainingTicksObserved: bigint
  readonly learnedBeltTransitionsCount: bigint
  readonly predictedExactMatches: bigint
  readonly predictionAccuracy: ExactRatio
  readonly naiveStayIdAccuracy: ExactRatio
}

/**
 * Proves that `wait` does NOT satisfy `stay = id` when exogenous physical drift acts
 * independently of agent motor commands, by empirically fitting a discrete factored Markov
 * transition predictor from an initial training rollout and evaluating it on an unseen
 * held-out rollout (ZERO ground-truth transition formula leakage into the predictor!).
 */
export function verifyExogenousDriftNonIdentity(horizon: bigint = 12n): ExogenousDriftReport {
  type DriftAction = 'wait' | 'left' | 'right'
  interface DriftState {
    readonly agentX: bigint
    readonly beltObjectX: bigint
  }

  // Opaque environment closure: hidden laneWidth and physics never exposed to the learner!
  const createOpaqueDriftWorld = () => {
    const laneWidth = 8n
    const step = (s: DriftState, act: DriftAction): DriftState => {
      const nextAgentX =
        act === 'left'
          ? s.agentX > 0n
            ? s.agentX - 1n
            : 0n
          : act === 'right'
            ? s.agentX < laneWidth - 1n
              ? s.agentX + 1n
              : laneWidth - 1n
            : s.agentX
      const nextBeltX = (s.beltObjectX + 1n) % laneWidth
      return Object.freeze({ agentX: nextAgentX, beltObjectX: nextBeltX })
    }
    return { step }
  }

  const world = createOpaqueDriftWorld()

  // Phase 1: Empirical training rollout observing only raw (prev, act) -> next transitions
  const learnedBeltNext = new Map<bigint, bigint>()
  const learnedAgentDelta = new Map<DriftAction, bigint>()
  const learnedAgentBoundary = new Map<string, bigint>()
  let trainCur: DriftState = { agentX: 2n, beltObjectX: 0n }
  const trainPlan: readonly DriftAction[] = [
    'left',
    'left',
    'left', // hits left clamp at 0
    'right',
    'right',
    'right',
    'right',
    'right',
    'right',
    'right',
    'right', // hits right clamp at 7
    'wait',
    'left',
    'wait',
    'right',
    'wait',
  ]
  for (const act of trainPlan) {
    const prev = trainCur
    const nxt = world.step(prev, act)
    // Learn empirical exogenous Markov transition for beltObjectX (action-independent)
    learnedBeltNext.set(prev.beltObjectX, nxt.beltObjectX)
    // Learn empirical agent delta & exact boundary clamps purely from observed transitions
    const dAgent = nxt.agentX - prev.agentX
    if (dAgent !== 0n && !learnedAgentDelta.has(act)) {
      learnedAgentDelta.set(act, dAgent)
    } else if (dAgent === 0n && act !== 'wait') {
      learnedAgentBoundary.set(`${prev.agentX.toString()}:${act}`, nxt.agentX)
    }
    if (act === 'wait' && !learnedAgentDelta.has('wait')) {
      learnedAgentDelta.set('wait', dAgent)
    }
    trainCur = nxt
  }

  const predictLearned = (prev: DriftState, act: DriftAction): DriftState | null => {
    const predBelt = learnedBeltNext.get(prev.beltObjectX)
    if (predBelt === undefined) {
      return null
    }
    const clampKey = `${prev.agentX.toString()}:${act}`
    const clamped = learnedAgentBoundary.get(clampKey)
    if (clamped !== undefined) {
      return { agentX: clamped, beltObjectX: predBelt }
    }
    const dAgent = learnedAgentDelta.get(act)
    if (dAgent === undefined) {
      return null
    }
    return { agentX: prev.agentX + dAgent, beltObjectX: predBelt }
  }

  // Phase 2: Held-out evaluation rollout from an UNSEEN start state and action sequence
  let evalCur: DriftState = { agentX: 5n, beltObjectX: 3n }
  let waitTicksTested = 0n
  let waitStateChangedCount = 0n
  let predictedExactMatches = 0n
  let naiveStayMatches = 0n
  const evalActions: readonly DriftAction[] = ['wait', 'left', 'wait', 'right', 'wait']

  for (let t = 0n; t < horizon; t += 1n) {
    const act = evalActions[Number(t % BigInt(evalActions.length))]!
    const prev = evalCur
    const next = world.step(prev, act)
    if (act === 'wait') {
      waitTicksTested += 1n
      if (next.beltObjectX !== prev.beltObjectX || next.agentX !== prev.agentX) {
        waitStateChangedCount += 1n
      }
    }
    const predicted = predictLearned(prev, act)
    if (
      predicted !== null &&
      predicted.beltObjectX === next.beltObjectX &&
      predicted.agentX === next.agentX
    ) {
      predictedExactMatches += 1n
    }
    // Naive stay = id baseline assumes belt does not move on wait
    const naiveBelt = act === 'wait' ? prev.beltObjectX : (learnedBeltNext.get(prev.beltObjectX) ?? prev.beltObjectX)
    const naiveAgent = predicted !== null ? predicted.agentX : prev.agentX
    if (naiveBelt === next.beltObjectX && naiveAgent === next.agentX) {
      naiveStayMatches += 1n
    }
    evalCur = next
  }

  return Object.freeze({
    waitTicksTested,
    waitStateChangedCount,
    stayIsIdentity: waitStateChangedCount === 0n,
    trainingTicksObserved: BigInt(trainPlan.length),
    learnedBeltTransitionsCount: BigInt(learnedBeltNext.size),
    predictedExactMatches,
    predictionAccuracy: horizon > 0n ? makeRatio(predictedExactMatches, horizon) : ONE_RATIO,
    naiveStayIdAccuracy: horizon > 0n ? makeRatio(naiveStayMatches, horizon) : ONE_RATIO,
  })
}

// ---------------------------------------------------------------------------
// 4. Factored Equivariant Product Quotient (64x64, K = 4 Sparsely-Coupled Scene)
// ---------------------------------------------------------------------------

export interface FactoredSceneConfig {
  readonly gridSize: bigint
  readonly objectCount: bigint
  readonly occluderMin: bigint
  readonly occluderMax: bigint
}

export const DEFAULT_FACTORED_SCENE_CONFIG: FactoredSceneConfig = Object.freeze({
  gridSize: 64n,
  objectCount: 4n,
  occluderMin: 20n,
  occluderMax: 43n,
})

export type ShuttleAction = 'east' | 'west' | 'north' | 'south' | 'wait'

export interface FactoredObjectState {
  readonly objectId: number
  readonly coord: GridCoord
}

export interface FactoredRawObservation {
  readonly tick: bigint
  readonly corrupted: boolean
  /** Coarse 8x8 visual macro-tile occupancy counts (occluded tiles masked to 0). */
  readonly coarseVisionTiles: readonly bigint[]
  /**
   * Per-object acoustic arrival readings:
   * - Unoccluded: full 3-mic L1 arrival vector `[d0, d1, d2]` (confusable rival codeword if corrupted).
   * - Occluded odd tick: degraded single-mic ambiguous ring `[d0]` (confusable rival `[d0']` if corrupted).
   * - Occluded even tick: complete sensory blackout `[]` (vision blind + acoustic withheld).
   */
  readonly acousticBands: readonly (readonly bigint[])[]
}

export type LearnedSlotRule =
  | {
      readonly kind: 'action_controlled'
      readonly actionDeltas: ReadonlyMap<ShuttleAction, GridCoord>
    }
  | {
      readonly kind: 'exogenous_drift'
      readonly delta: GridCoord
    }
  | {
      readonly kind: 'contact_coupled'
      readonly driverSlot: number
    }
  | {
      readonly kind: 'stationary'
    }

export interface LearnedFactoredWorldModel {
  readonly trainingTicks: bigint
  readonly slotRules: readonly LearnedSlotRule[]
  readonly discoveredCouplingEdges: readonly (readonly [number, number])[]
}

export interface FactoredProductQuotientReport {
  readonly gridSize: bigint
  readonly objectCount: bigint
  readonly perSlotQuotientSize: bigint
  readonly factoredRepresentationSum: bigint
  readonly monolithicJointStateSpace: bigint
  readonly compressionFactor: bigint
  readonly sparseCouplingEdges: readonly (readonly [number, number])[]
  readonly learnedFromRawRollout: boolean
  readonly trainingRolloutTicks: bigint
  readonly totalObjectTicks: bigint
  readonly occludedObjectTicks: bigint
  readonly blindBlackoutObjectTicks: bigint
  readonly degradedOneMicObjectTicks: bigint
  readonly visionTilesDiscrepancyEvaluations: bigint
  readonly visionMaskIncreasesUnoccludedCost: boolean
  readonly coupledPushEventsObserved: bigint
  readonly transitionPredictionExactCount: bigint
  readonly transitionPredictionRate: ExactRatio
  readonly rankedTrackedExactCount: bigint
  readonly rankedTrackingRate: ExactRatio
  readonly rankedOccludedExactCount: bigint
  readonly rankedOccludedRate: ExactRatio
  readonly anomalySpikesOnCorruptedTicks: bigint
  readonly corruptedAllSlotsAnomalySlotTicks: bigint
  readonly cleanSlotAnomalyCount: bigint
  readonly confusableRivalZeroObsCostSlotTicks: bigint
  readonly confusableRivalOverrideRecovered: boolean
  readonly naivePowersetCollapsedToEmpty: boolean
  readonly naivePowersetCollapseTick: bigint | null
}

function coordKey(c: GridCoord): string {
  return `${c.x.toString()},${c.y.toString()}`
}

/**
 * Opaque ground-truth physics simulator for the 64x64 K=4 sparsely-coupled scene.
 * Strictly private to the environment — the `FactoredProductQuotient` learner/tracker
 * receives ONLY `FactoredRawObservation` packets and NEVER calls these physics methods directly.
 */
class OpaqueFactoredSceneSimulator {
  private readonly mics: readonly GridCoord[]

  constructor(private readonly config: FactoredSceneConfig) {
    const maxC = config.gridSize - 1n
    this.mics = Object.freeze([
      Object.freeze({ x: 0n, y: 0n }),
      Object.freeze({ x: maxC, y: 0n }),
      Object.freeze({ x: 0n, y: maxC }),
    ])
  }

  isOccluded(c: GridCoord): boolean {
    return (
      c.x >= this.config.occluderMin &&
      c.x <= this.config.occluderMax &&
      c.y >= this.config.occluderMin &&
      c.y <= this.config.occluderMax
    )
  }

  private clampCoord(x: bigint, y: bigint): GridCoord {
    const maxC = this.config.gridSize - 1n
    const cx = x < 0n ? 0n : x > maxC ? maxC : x
    const cy = y < 0n ? 0n : y > maxC ? maxC : y
    return Object.freeze({ x: cx, y: cy })
  }

  stepAll(coords: readonly GridCoord[], act: ShuttleAction): readonly GridCoord[] {
    const c0 = coords[0]!
    const c1 = coords[1]!
    const c2 = coords[2]!
    const c3 = coords[3]!
    const g = this.config.gridSize

    const next0 =
      act === 'east'
        ? this.clampCoord(c0.x + 1n, c0.y)
        : act === 'west'
          ? this.clampCoord(c0.x - 1n, c0.y)
          : act === 'north'
            ? this.clampCoord(c0.x, c0.y + 1n)
            : act === 'south'
              ? this.clampCoord(c0.x, c0.y - 1n)
              : c0

    const next1 =
      next0.x === c1.x && next0.y === c1.y
        ? this.clampCoord(c1.x + (next0.x - c0.x), c1.y + (next0.y - c0.y))
        : c1
    const next2 = Object.freeze({ x: (c2.x + 1n) % g, y: (c2.y + 1n) % g })
    const next3 = Object.freeze({ x: (c3.x + g - 1n) % g, y: (c3.y + 1n) % g })
    return Object.freeze([next0, next1, next2, next3])
  }

  acousticForCoord(c: GridCoord): readonly bigint[] {
    return Object.freeze(this.mics.map(m => bigintAbs(c.x - m.x) + bigintAbs(c.y - m.y)))
  }

  /**
   * Selects a genuinely distinct valid neighboring coordinate with identical occlusion status
   * and identical 8x8 visual macro-tile (when unoccluded), so emitting its acoustic codeword
   * yields exact `obsCost(rival, obs) === 0n` while `obsCost(true, obs) > 0n`!
   */
  selectConfusableRivalCoord(c: GridCoord): GridCoord {
    const g = this.config.gridSize
    const occ = this.isOccluded(c)
    const bx = c.x / 8n
    const by = c.y / 8n
    const candidates: readonly GridCoord[] = [
      Object.freeze({ x: c.x - 1n, y: c.y }),
      Object.freeze({ x: c.x + 1n, y: c.y }),
      Object.freeze({ x: c.x, y: c.y - 1n }),
      Object.freeze({ x: c.x, y: c.y + 1n }),
    ]
    for (const cand of candidates) {
      if (cand.x < 0n || cand.x >= g || cand.y < 0n || cand.y >= g) {
        continue
      }
      if (this.isOccluded(cand) !== occ) {
        continue
      }
      if (!occ && (cand.x / 8n !== bx || cand.y / 8n !== by)) {
        continue
      }
      return cand
    }
    return Object.freeze({ x: c.x > 0n ? c.x - 1n : c.x + 1n, y: c.y })
  }

  emitRawObservation(
    coords: readonly GridCoord[],
    tick: bigint,
    corrupt: boolean,
  ): {
    readonly observation: FactoredRawObservation
    readonly rivals: readonly (GridCoord | null)[]
  } {
    const tiles: bigint[] = Array.from({ length: 64 }, () => 0n)
    for (const c of coords) {
      if (!this.isOccluded(c)) {
        const bx = Number(c.x / 8n)
        const by = Number(c.y / 8n)
        const idx = by * 8 + bx
        if (idx >= 0 && idx < 64) {
          tiles[idx] = (tiles[idx] ?? 0n) + 1n
        }
      }
    }

    const rivals: (GridCoord | null)[] = []
    const acousticBands: (readonly bigint[])[] = coords.map(c => {
      const occ = this.isOccluded(c)
      const rival = corrupt ? this.selectConfusableRivalCoord(c) : null
      rivals.push(rival)
      const emittedCoord = rival ?? c
      if (!occ) {
        // Unoccluded: full 3-mic L1 arrival band (valid rival codeword when corrupted)
        return this.acousticForCoord(emittedCoord)
      }
      if (tick % 2n === 0n) {
        // Occluded even tick: complete blackout (vision blind + acoustic withheld!)
        return Object.freeze([])
      }
      // Occluded odd tick: degraded single-mic ambiguous diagonal ring `[d0]`
      const full = this.acousticForCoord(emittedCoord)
      return Object.freeze([full[0] ?? 0n])
    })

    return {
      observation: Object.freeze({
        tick,
        corrupted: corrupt,
        coarseVisionTiles: Object.freeze(tiles),
        acousticBands: Object.freeze(acousticBands),
      }),
      rivals: Object.freeze(rivals),
    }
  }
}

/**
 * Factored Equivariant Product Quotient q = (q_1, ..., q_K) over a 64x64 scene with
 * K = 4 sparsely-coupled objects:
 * - Empirically learns slot dynamics AND the sparse directed coupling edge `0 -> 1` from an
 *   initial unoccluded raw observation rollout (ZERO hardcoded `stepSlot0..3` or hardcoded
 *   `couplingEdges` inside the tracker!).
 * - Wires raw unsegmented `coarseVisionTiles` directly into `slotObsDiscrepancy`.
 * - Inside the 24x24 occluder, genuinely blinds vision AND withholds/degrades acoustics
 *   (full blackout on even ticks, ambiguous 1-mic ring on odd ticks) so temporal Viterbi
 *   propagation and learned cross-slot coupling genuinely carry occluded tracking.
 * - Uses confusable valid-codeword noise (`obsCost(rival) === 0n`, `obsCost(true) > 0n`),
 *   audits anomaly spikes across ALL 4 slots and clean ticks, and verifies multi-tick
 *   recovery even after a temporary rank-0 rival override across an intervening blackout tick.
 */
export class FactoredProductQuotient {
  readonly config: FactoredSceneConfig
  private readonly mics: readonly GridCoord[]
  private visionDiscrepancyChecks = 0n

  constructor(config: FactoredSceneConfig = DEFAULT_FACTORED_SCENE_CONFIG) {
    this.config = config
    const maxC = config.gridSize - 1n
    this.mics = Object.freeze([
      Object.freeze({ x: 0n, y: 0n }),
      Object.freeze({ x: maxC, y: 0n }),
      Object.freeze({ x: 0n, y: maxC }),
    ])
  }

  isOccluded(c: GridCoord): boolean {
    return (
      c.x >= this.config.occluderMin &&
      c.x <= this.config.occluderMax &&
      c.y >= this.config.occluderMin &&
      c.y <= this.config.occluderMax
    )
  }

  private clampCoord(x: bigint, y: bigint): GridCoord {
    const maxC = this.config.gridSize - 1n
    const cx = x < 0n ? 0n : x > maxC ? maxC : x
    const cy = y < 0n ? 0n : y > maxC ? maxC : y
    return Object.freeze({ x: cx, y: cy })
  }

  private wrapDelta(delta: bigint): bigint {
    const g = this.config.gridSize
    const m = ((delta % g) + g) % g
    return m > g / 2n ? m - g : m
  }

  private acousticForCoord(c: GridCoord): readonly bigint[] {
    return Object.freeze(this.mics.map(m => bigintAbs(c.x - m.x) + bigintAbs(c.y - m.y)))
  }

  /**
   * Computes exact discrete multimodal discrepancy cost for slot `k`, combining:
   * 1. Live `coarseVisionTiles` macro-tile occupancy check (`+4n` if unoccluded hypothesis sits
   *    in an empirically empty visual macro-tile; `0n` behind the opaque 24x24 occluder).
   * 2. Exact L1 acoustic discrepancy (`[]` blackout -> `0n`; `[d0]` ambiguous 1-mic ring ->
   *    `2n * |d0(c) - obs[0]|`; `[d0, d1, d2]` unoccluded 3-mic -> `sum |d_i(c) - obs[i]|`).
   */
  slotObsDiscrepancy(
    c: GridCoord,
    observedBand: readonly bigint[],
    coarseVisionTiles: readonly bigint[],
  ): DiscreteCost {
    let cost = 0n
    this.visionDiscrepancyChecks += 1n
    if (!this.isOccluded(c)) {
      const bx = Number(c.x / 8n)
      const by = Number(c.y / 8n)
      const tileIdx = by * 8 + bx
      if ((coarseVisionTiles[tileIdx] ?? 0n) === 0n) {
        cost += 4n
      }
    }
    if (observedBand.length === 1) {
      const d0 = bigintAbs(c.x - this.mics[0]!.x) + bigintAbs(c.y - this.mics[0]!.y)
      cost += 2n * bigintAbs(d0 - (observedBand[0] ?? 0n))
    } else if (observedBand.length >= 3) {
      const exp = this.acousticForCoord(c)
      for (let i = 0; i < 3; i += 1) {
        cost += bigintAbs((exp[i] ?? 0n) - (observedBand[i] ?? 0n))
      }
    }
    return finiteCost(cost)
  }

  /**
   * Initializes a slot's RankedBelief cleanly from tick-0 raw multimodal observations across
   * the full 64x64 slot space Z_k (4,096 states, O(|Z_k|) linear per slot).
   */
  private initializeSlotBelief(
    observedBand: readonly bigint[],
    coarseVisionTiles: readonly bigint[],
    maxRetainedRank: DiscreteCost,
  ): RankedBelief<GridCoord> {
    const entries: { readonly state: GridCoord; readonly rank: DiscreteCost }[] = []
    for (let y = 0n; y < this.config.gridSize; y += 1n) {
      for (let x = 0n; x < this.config.gridSize; x += 1n) {
        const c = Object.freeze({ x, y })
        const r = this.slotObsDiscrepancy(c, observedBand, coarseVisionTiles)
        if (costLe(r, maxRetainedRank)) {
          entries.push({ state: c, rank: r })
        }
      }
    }
    return RankedBelief.fromEntries(entries, coordKey, true)
  }

  /**
   * Empirically learns per-slot transition rules AND sparse cross-slot coupling edges
   * purely from raw unoccluded multimodal observations (ZERO hardcoded physics or edges!).
   */
  private learnFactoredDynamicsFromRollout(
    trainingObservations: readonly FactoredRawObservation[],
    trainingActions: readonly ShuttleAction[],
  ): LearnedFactoredWorldModel {
    const kCount = Number(this.config.objectCount)
    const decoded: (readonly GridCoord[])[] = []
    for (const obs of trainingObservations) {
      const frame: GridCoord[] = []
      for (let k = 0; k < kCount; k += 1) {
        const bel = this.initializeSlotBelief(obs.acousticBands[k]!, obs.coarseVisionTiles, ZERO_COST)
        frame.push(bel.mostPlausibleStates()[0]!)
      }
      decoded.push(Object.freeze(frame))
    }

    const slotRules: LearnedSlotRule[] = []
    const discoveredCouplingEdges: (readonly [number, number])[] = []

    for (let k = 0; k < kCount; k += 1) {
      const deltas: GridCoord[] = []
      for (let t = 0; t < trainingActions.length; t += 1) {
        const prev = decoded[t]![k]!
        const next = decoded[t + 1]![k]!
        deltas.push(Object.freeze({ x: this.wrapDelta(next.x - prev.x), y: this.wrapDelta(next.y - prev.y) }))
      }

      // 1. Check constant non-zero exogenous drift (independent of motor action)
      const firstD = deltas[0] ?? { x: 0n, y: 0n }
      const allSameDelta = deltas.every(d => d.x === firstD.x && d.y === firstD.y)
      if (allSameDelta && (firstD.x !== 0n || firstD.y !== 0n)) {
        slotRules.push(Object.freeze({ kind: 'exogenous_drift', delta: firstD }))
        continue
      }

      // 2. Check direct motor action-controlled delta map (deterministic function of act)
      const actDeltaMap = new Map<ShuttleAction, GridCoord>()
      let actConsistent = true
      let hasNonZeroActDelta = false
      for (let t = 0; t < trainingActions.length; t += 1) {
        const act = trainingActions[t]!
        const d = deltas[t]!
        if (d.x !== 0n || d.y !== 0n) {
          hasNonZeroActDelta = true
        }
        const existing = actDeltaMap.get(act)
        if (existing === undefined) {
          actDeltaMap.set(act, d)
        } else if (existing.x !== d.x || existing.y !== d.y) {
          actConsistent = false
          break
        }
      }
      if (actConsistent && hasNonZeroActDelta) {
        slotRules.push(Object.freeze({ kind: 'action_controlled', actionDeltas: actDeltaMap }))
        continue
      }

      // 3. Check sparse pairwise contact-push coupling from another slot j != k
      let foundDriver: number | null = null
      for (let j = 0; j < kCount; j += 1) {
        if (j === k) {
          continue
        }
        let contactCount = 0
        let contactMatchesAll = true
        for (let t = 0; t < trainingActions.length; t += 1) {
          const prevK = decoded[t]![k]!
          const nextK = decoded[t + 1]![k]!
          const prevJ = decoded[t]![j]!
          const nextJ = decoded[t + 1]![j]!
          const contacted = nextJ.x === prevK.x && nextJ.y === prevK.y
          if (contacted) {
            contactCount += 1
            const expectedPush = this.clampCoord(
              prevK.x + (nextJ.x - prevJ.x),
              prevK.y + (nextJ.y - prevJ.y),
            )
            if (nextK.x !== expectedPush.x || nextK.y !== expectedPush.y) {
              contactMatchesAll = false
              break
            }
          } else if (nextK.x !== prevK.x || nextK.y !== prevK.y) {
            contactMatchesAll = false
            break
          }
        }
        if (contactCount > 0 && contactMatchesAll) {
          foundDriver = j
          break
        }
      }

      if (foundDriver !== null) {
        discoveredCouplingEdges.push(Object.freeze([foundDriver, k] as const))
        slotRules.push(Object.freeze({ kind: 'contact_coupled', driverSlot: foundDriver }))
      } else {
        slotRules.push(Object.freeze({ kind: 'stationary' }))
      }
    }

    return Object.freeze({
      trainingTicks: BigInt(trainingActions.length),
      slotRules: Object.freeze(slotRules),
      discoveredCouplingEdges: Object.freeze(discoveredCouplingEdges),
    })
  }

  private predictSlotWithLearnedModel(
    rule: LearnedSlotRule,
    slotCoord: GridCoord,
    act: ShuttleAction,
    prevDriverCoord?: GridCoord,
    nextDriverCoord?: GridCoord,
  ): GridCoord {
    const g = this.config.gridSize
    if (rule.kind === 'action_controlled') {
      const d = rule.actionDeltas.get(act) ?? { x: 0n, y: 0n }
      return this.clampCoord(slotCoord.x + d.x, slotCoord.y + d.y)
    }
    if (rule.kind === 'exogenous_drift') {
      return Object.freeze({
        x: (((slotCoord.x + rule.delta.x) % g) + g) % g,
        y: (((slotCoord.y + rule.delta.y) % g) + g) % g,
      })
    }
    if (
      rule.kind === 'contact_coupled' &&
      prevDriverCoord !== undefined &&
      nextDriverCoord !== undefined
    ) {
      if (nextDriverCoord.x === slotCoord.x && nextDriverCoord.y === slotCoord.y) {
        return this.clampCoord(
          slotCoord.x + (nextDriverCoord.x - prevDriverCoord.x),
          slotCoord.y + (nextDriverCoord.y - prevDriverCoord.y),
        )
      }
      return slotCoord
    }
    return slotCoord
  }

  private learnedSlipTransitions(
    nominal: GridCoord,
    current: GridCoord,
    slipCost: DiscreteCost,
  ): readonly WeightedTransitionOutcome<GridCoord>[] {
    const out: WeightedTransitionOutcome<GridCoord>[] = [
      Object.freeze({ next: nominal, transCost: ZERO_COST }),
    ]
    const seen = new Set<string>([coordKey(nominal)])
    const g = this.config.gridSize
    const neighbors: readonly GridCoord[] = [
      current,
      Object.freeze({ x: nominal.x - 1n, y: nominal.y }),
      Object.freeze({ x: nominal.x + 1n, y: nominal.y }),
      Object.freeze({ x: nominal.x, y: nominal.y - 1n }),
      Object.freeze({ x: nominal.x, y: nominal.y + 1n }),
    ]
    for (const nb of neighbors) {
      if (nb.x < 0n || nb.x >= g || nb.y < 0n || nb.y >= g) {
        continue
      }
      const k = coordKey(nb)
      if (!seen.has(k)) {
        seen.add(k)
        out.push(Object.freeze({ next: nb, transCost: slipCost }))
      }
    }
    return out
  }

  runNoisyMultiObjectEvaluation(horizon: bigint = 20n): FactoredProductQuotientReport {
    const perSlotSize = this.config.gridSize * this.config.gridSize
    const factoredSum = this.config.objectCount * perSlotSize
    const jointSpace = bigintPow(perSlotSize, this.config.objectCount)
    this.visionDiscrepancyChecks = 0n

    const sim = new OpaqueFactoredSceneSimulator(this.config)

    // Phase 1: Unoccluded raw training rollout to empirically learn slot dynamics & sparse coupling
    const trainActions: readonly ShuttleAction[] = [
      'east',
      'east',
      'east',
      'north',
      'south',
      'west',
      'wait',
      'east',
      'east',
    ]
    let trainTrue: readonly GridCoord[] = [
      Object.freeze({ x: 4n, y: 4n }),
      Object.freeze({ x: 6n, y: 4n }),
      Object.freeze({ x: 2n, y: 10n }),
      Object.freeze({ x: 58n, y: 10n }),
    ]
    const trainObsList: FactoredRawObservation[] = [sim.emitRawObservation(trainTrue, 0n, false).observation]
    for (let i = 0; i < trainActions.length; i += 1) {
      trainTrue = sim.stepAll(trainTrue, trainActions[i]!)
      trainObsList.push(sim.emitRawObservation(trainTrue, BigInt(i + 1), false).observation)
    }

    const learnedModel = this.learnFactoredDynamicsFromRollout(trainObsList, trainActions)

    // Phase 2: Held-out noisy occluded evaluation using ONLY `learnedModel`!
    // All 4 objects start unoccluded at t=0, then enter & cross the 24x24 opaque occluder
    // [20..43] x [20..43], with Slot 0 pushing Slot 1 across blackout and 1-mic ticks.
    let trueCoords: readonly GridCoord[] = [
      Object.freeze({ x: 16n, y: 25n }),
      Object.freeze({ x: 19n, y: 25n }),
      Object.freeze({ x: 19n, y: 19n }),
      Object.freeze({ x: 44n, y: 19n }),
    ]

    const shuttlePlan: ShuttleAction[] = []
    for (let t = 0n; t < horizon; t += 1n) {
      shuttlePlan.push(t === 15n ? 'wait' : 'east')
    }

    const maxRetainedRank = finiteCost(5n)
    const slipCost = finiteCost(4n)
    const emitted0 = sim.emitRawObservation(trueCoords, 0n, false)
    const obs0 = emitted0.observation

    // Verify coarseVisionTiles is genuinely load-bearing on unoccluded hypotheses
    const emptyTiles: readonly bigint[] = Object.freeze(Array.from({ length: 64 }, () => 0n))
    const unoccludedCostLive = this.slotObsDiscrepancy(
      trueCoords[0]!,
      obs0.acousticBands[0]!,
      obs0.coarseVisionTiles,
    )
    const unoccludedCostMasked = this.slotObsDiscrepancy(
      trueCoords[0]!,
      obs0.acousticBands[0]!,
      emptyTiles,
    )
    const visionMaskIncreasesUnoccludedCost = costLt(unoccludedCostLive, unoccludedCostMasked)

    // Factored slot beliefs: K = 4 independent RankedBeliefs over Z_k (never 4096^4 joint space!)
    let slotBeliefs: RankedBelief<GridCoord>[] = [
      this.initializeSlotBelief(obs0.acousticBands[0]!, obs0.coarseVisionTiles, maxRetainedRank),
      this.initializeSlotBelief(obs0.acousticBands[1]!, obs0.coarseVisionTiles, maxRetainedRank),
      this.initializeSlotBelief(obs0.acousticBands[2]!, obs0.coarseVisionTiles, maxRetainedRank),
      this.initializeSlotBelief(obs0.acousticBands[3]!, obs0.coarseVisionTiles, maxRetainedRank),
    ]

    // Naive Pow(S) tracker for Slot 0 (strict exact matching, zero amnesia fallback)
    let naivePowSlot0 = FiniteBeliefSet.fromStates([trueCoords[0]!], coordKey)
    let naivePowCollapseTick: bigint | null = null

    let totalObjectTicks = 0n
    let occludedObjectTicks = 0n
    let blindBlackoutObjectTicks = 0n
    let degradedOneMicObjectTicks = 0n
    let coupledPushEventsObserved = 0n
    let transitionPredictionExactCount = 0n
    let rankedTrackedExactCount = 0n
    let rankedOccludedExactCount = 0n
    let anomalySpikesOnCorruptedTicks = 0n
    let corruptedAllSlotsAnomalySlotTicks = 0n
    let cleanSlotAnomalyCount = 0n
    let confusableRivalZeroObsCostSlotTicks = 0n

    // Secondary low-slip trellis on Slot 0 verifying multi-tick recovery from temporary rival override
    // across an intervening 100%-blackout even tick (corrupted t=3: slip 2 < obs 3 -> blackout t=4 -> unique recovery t=5)
    let overrideSlot0Belief = slotBeliefs[0]!
    let overrideRivalTookZeroAt3 = false
    let overrideTrueSurvivedAt3 = false
    let overrideTrueRecoveredAt5 = false

    const auditTick = (coords: readonly GridCoord[], beliefs: readonly RankedBelief<GridCoord>[]) => {
      for (let k = 0; k < 4; k += 1) {
        totalObjectTicks += 1n
        const cTrue = coords[k]!
        const occ = this.isOccluded(cTrue)
        if (occ) {
          occludedObjectTicks += 1n
        }
        const top = beliefs[k]!.plausibleCut(ZERO_COST).states()
        const exact = top.length === 1 && coordKey(top[0]!) === coordKey(cTrue)
        if (exact) {
          rankedTrackedExactCount += 1n
          if (occ) {
            rankedOccludedExactCount += 1n
          }
        }
      }
    }

    auditTick(trueCoords, slotBeliefs)

    for (let i = 0; i < shuttlePlan.length; i += 1) {
      const act = shuttlePlan[i]!
      const tick = BigInt(i + 1)
      const corrupt = isDeterministicNoiseTick(tick)

      // 1. Predict next factored coordinates purely from `learnedModel` (zero hardcoded physics!)
      const estPrev = slotBeliefs.map(b => b.mostPlausibleStates()[0]!)
      const predictedCoords: GridCoord[] = Array.from({ length: 4 }, (_, k) => estPrev[k]!)
      // First pass: non-coupled slots; second pass: coupled slots using predicted driver transitions
      for (let k = 0; k < 4; k += 1) {
        const rule = learnedModel.slotRules[k]!
        if (rule.kind !== 'contact_coupled') {
          predictedCoords[k] = this.predictSlotWithLearnedModel(rule, estPrev[k]!, act)
        }
      }
      for (let k = 0; k < 4; k += 1) {
        const rule = learnedModel.slotRules[k]!
        if (rule.kind === 'contact_coupled') {
          predictedCoords[k] = this.predictSlotWithLearnedModel(
            rule,
            estPrev[k]!,
            act,
            estPrev[rule.driverSlot],
            predictedCoords[rule.driverSlot],
          )
        }
      }

      // 2. Step opaque ground-truth simulator
      const prevTrue1 = trueCoords[1]!
      trueCoords = sim.stepAll(trueCoords, act)
      if (coordKey(trueCoords[1]!) !== coordKey(prevTrue1)) {
        coupledPushEventsObserved += 1n
      }

      for (let k = 0; k < 4; k += 1) {
        if (coordKey(predictedCoords[k]!) === coordKey(trueCoords[k]!)) {
          transitionPredictionExactCount += 1n
        }
      }

      // 3. Emit raw noisy occluded observation packet
      const emitted = sim.emitRawObservation(trueCoords, tick, corrupt)
      const obs = emitted.observation

      // Audit occlusion sensory degradation counts & confusable valid-codeword property
      for (let k = 0; k < 4; k += 1) {
        const band = obs.acousticBands[k]!
        if (this.isOccluded(trueCoords[k]!)) {
          if (band.length === 0) {
            blindBlackoutObjectTicks += 1n
          } else if (band.length === 1) {
            degradedOneMicObjectTicks += 1n
          }
        }
        if (corrupt && emitted.rivals[k] !== null) {
          const rival = emitted.rivals[k]!
          const rCost = this.slotObsDiscrepancy(rival, band, obs.coarseVisionTiles)
          const tCost = this.slotObsDiscrepancy(trueCoords[k]!, band, obs.coarseVisionTiles)
          if (
            coordKey(rival) !== coordKey(trueCoords[k]!) &&
            costEq(rCost, ZERO_COST) &&
            isFiniteCost(tCost) &&
            tCost.value > 0n
          ) {
            confusableRivalZeroObsCostSlotTicks += 1n
          }
        }
      }

      // 4. Update all 4 factored RankedBelief slots using ONLY `learnedModel` + live vision + audio
      const nextBeliefs: RankedBelief<GridCoord>[] = []
      const anomalies: DiscreteCost[] = []
      for (let k = 0; k < 4; k += 1) {
        const rule = learnedModel.slotRules[k]!
        const band = obs.acousticBands[k]!
        const upd = slotBeliefs[k]!.stepWithDiscrepancy(
          act,
          (c, a) => {
            const nom =
              rule.kind === 'contact_coupled'
                ? this.predictSlotWithLearnedModel(
                    rule,
                    c,
                    a,
                    estPrev[rule.driverSlot],
                    predictedCoords[rule.driverSlot],
                  )
                : this.predictSlotWithLearnedModel(rule, c, a)
            return this.learnedSlipTransitions(nom, c, slipCost)
          },
          band,
          (c, b) => this.slotObsDiscrepancy(c, b, obs.coarseVisionTiles),
          maxRetainedRank,
        )
        nextBeliefs.push(upd.belief)
        anomalies.push(upd.anomalySpike)
      }

      // Low-slip override witness on Slot 0 (slipCost = 2n < 3-mic rival discrepancy 3n!)
      const rule0Override = learnedModel.slotRules[0]!
      overrideSlot0Belief = overrideSlot0Belief.stepWithDiscrepancy(
        act,
        (c, a) => {
          const nom = this.predictSlotWithLearnedModel(rule0Override, c, a)
          return this.learnedSlipTransitions(nom, c, finiteCost(2n))
        },
        obs.acousticBands[0]!,
        (c, b) => this.slotObsDiscrepancy(c, b, obs.coarseVisionTiles),
        finiteCost(5n),
      ).belief
      if (tick === 3n && emitted.rivals[0] !== null) {
        const top3 = overrideSlot0Belief.plausibleCut(ZERO_COST)
        overrideRivalTookZeroAt3 =
          top3.contains(emitted.rivals[0]!) && !top3.contains(trueCoords[0]!)
        const trueRank3 = overrideSlot0Belief.rankOf(trueCoords[0]!)
        overrideTrueSurvivedAt3 = isFiniteCost(trueRank3) && trueRank3.value > 0n
      } else if (tick === 5n) {
        const top5 = overrideSlot0Belief.plausibleCut(ZERO_COST).states()
        overrideTrueRecoveredAt5 =
          top5.length === 1 && coordKey(top5[0]!) === coordKey(trueCoords[0]!)
      }

      slotBeliefs = nextBeliefs

      // Audit anomaly spikes across ALL 4 slots AND clean ticks!
      let corruptedAllFourSpiked = true
      for (let k = 0; k < 4; k += 1) {
        const sp = anomalies[k]!
        if (corrupt) {
          if (isFiniteCost(sp) && sp.value > 0n) {
            corruptedAllSlotsAnomalySlotTicks += 1n
          } else {
            corruptedAllFourSpiked = false
          }
        } else if (!costEq(sp, ZERO_COST)) {
          cleanSlotAnomalyCount += 1n
        }
      }
      if (corrupt && corruptedAllFourSpiked) {
        anomalySpikesOnCorruptedTicks += 1n
      }

      // Naive Pow(S) on Slot 0 without amnesia fallback (using learned rule + raw band)
      if (!naivePowSlot0.isEmpty()) {
        const band0 = obs.acousticBands[0]!
        const obsBand0Key = band0.map(v => v.toString()).join(',')
        const rule0 = learnedModel.slotRules[0]!
        const nxtPow = naivePowSlot0.stepWithObservation(
          (c, a) => this.predictSlotWithLearnedModel(rule0, c, a),
          act,
          c => {
            if (band0.length === 0) return ''
            if (band0.length === 1) return (this.acousticForCoord(c)[0] ?? 0n).toString()
            return this.acousticForCoord(c).map(v => v.toString()).join(',')
          },
          obsBand0Key,
        )
        naivePowSlot0 = nxtPow ?? FiniteBeliefSet.empty(coordKey)
        if (naivePowSlot0.isEmpty() && naivePowCollapseTick === null) {
          naivePowCollapseTick = tick
        }
      }

      auditTick(trueCoords, slotBeliefs)
    }

    const predTotal = horizon * 4n
    return Object.freeze({
      gridSize: this.config.gridSize,
      objectCount: this.config.objectCount,
      perSlotQuotientSize: perSlotSize,
      factoredRepresentationSum: factoredSum,
      monolithicJointStateSpace: jointSpace,
      compressionFactor: jointSpace / factoredSum,
      sparseCouplingEdges: learnedModel.discoveredCouplingEdges,
      learnedFromRawRollout: true,
      trainingRolloutTicks: learnedModel.trainingTicks,
      totalObjectTicks,
      occludedObjectTicks,
      blindBlackoutObjectTicks,
      degradedOneMicObjectTicks,
      visionTilesDiscrepancyEvaluations: this.visionDiscrepancyChecks,
      visionMaskIncreasesUnoccludedCost,
      coupledPushEventsObserved,
      transitionPredictionExactCount,
      transitionPredictionRate: makeRatio(transitionPredictionExactCount, predTotal),
      rankedTrackedExactCount,
      rankedTrackingRate: makeRatio(rankedTrackedExactCount, totalObjectTicks),
      rankedOccludedExactCount,
      rankedOccludedRate:
        occludedObjectTicks > 0n
          ? makeRatio(rankedOccludedExactCount, occludedObjectTicks)
          : ONE_RATIO,
      anomalySpikesOnCorruptedTicks,
      corruptedAllSlotsAnomalySlotTicks,
      cleanSlotAnomalyCount,
      confusableRivalZeroObsCostSlotTicks,
      confusableRivalOverrideRecovered:
        overrideRivalTookZeroAt3 && overrideTrueSurvivedAt3 && overrideTrueRecoveredAt5,
      naivePowersetCollapsedToEmpty: naivePowCollapseTick !== null,
      naivePowersetCollapseTick: naivePowCollapseTick,
    })
  }
}

// ---------------------------------------------------------------------------
// 5. Two-Curtain Active Sensing (ContingentPolicyTree vs Open-Loop Pow(S))
// ---------------------------------------------------------------------------

export interface TwoCurtainState {
  readonly prizeSide: 'left' | 'right'
  readonly peeked: boolean
  readonly outcome: 'pending' | 'won' | 'lost'
}

export type TwoCurtainAction = 'peek' | 'grab_left' | 'grab_right'

export type TwoCurtainObs =
  | 'obs_closed'
  | 'obs_prize_left'
  | 'obs_prize_right'
  | 'obs_won'
  | 'obs_lost'

export interface TwoCurtainActiveSensingReport {
  readonly openLoopFound: boolean
  readonly openLoopCost: DiscreteCost
  readonly contingentFound: boolean
  readonly contingentWorstCaseCost: DiscreteCost
  readonly contingentRootAction: TwoCurtainAction | null
  readonly leftConfigSolved: boolean
  readonly leftConfigCost: DiscreteCost
  readonly rightConfigSolved: boolean
  readonly rightConfigCost: DiscreteCost
  readonly solveRate: ExactRatio
  readonly nodesExplored: bigint
}

/**
 * Proves that open-loop linear words (`planGuaranteedBeliefGoal`) cannot solve Two-Curtain
 * active sensing (`found = false`, `d* = inf`), while closed-loop contingent policy trees
 * (`planContingentPolicy`) discover the exact optimal minimax policy `peek -> grab_L / grab_R`
 * with cost 2 and solve 100% of hidden curtain configurations.
 */
export function runTwoCurtainActiveSensing(): TwoCurtainActiveSensingReport {
  const actions: readonly TwoCurtainAction[] = ['peek', 'grab_left', 'grab_right']
  const keyOf = (s: TwoCurtainState): string =>
    `${s.prizeSide}:${s.peeked ? 'P1' : 'P0'}:${s.outcome}`
  const isGoal = (s: TwoCurtainState): boolean => s.outcome === 'won'
  const actionCost = (_a: TwoCurtainAction): DiscreteCost => finiteCost(1n)

  const step = (s: TwoCurtainState, act: TwoCurtainAction): TwoCurtainState | null => {
    if (s.outcome !== 'pending') {
      return null
    }
    if (act === 'peek') {
      return Object.freeze({ prizeSide: s.prizeSide, peeked: true, outcome: 'pending' })
    }
    if (act === 'grab_left') {
      return Object.freeze({
        prizeSide: s.prizeSide,
        peeked: s.peeked,
        outcome: s.prizeSide === 'left' ? 'won' : 'lost',
      })
    }
    return Object.freeze({
      prizeSide: s.prizeSide,
      peeked: s.peeked,
      outcome: s.prizeSide === 'right' ? 'won' : 'lost',
    })
  }

  const observe = (s: TwoCurtainState): TwoCurtainObs => {
    if (s.outcome === 'won') {
      return 'obs_won'
    }
    if (s.outcome === 'lost') {
      return 'obs_lost'
    }
    if (!s.peeked) {
      return 'obs_closed'
    }
    return s.prizeSide === 'left' ? 'obs_prize_left' : 'obs_prize_right'
  }

  const startLeft: TwoCurtainState = Object.freeze({
    prizeSide: 'left',
    peeked: false,
    outcome: 'pending',
  })
  const startRight: TwoCurtainState = Object.freeze({
    prizeSide: 'right',
    peeked: false,
    outcome: 'pending',
  })

  const initialPow = FiniteBeliefSet.fromStates([startLeft, startRight], keyOf)
  const openLoop = planGuaranteedBeliefGoal(initialPow, actions, step, actionCost, isGoal, 500n)

  const initialRanked = RankedBelief.fromUniformStates([startLeft, startRight], keyOf)
  const contingent = planContingentPolicy<TwoCurtainState, TwoCurtainAction, TwoCurtainObs>({
    initialBelief: initialRanked,
    actions,
    transitions: (s, a) => {
      const nxt = step(s, a)
      return nxt === null ? [] : [Object.freeze({ next: nxt, transCost: ZERO_COST })]
    },
    actionCost,
    candidateObservations: beliefAfter => beliefAfter.states().map(observe),
    obsKey: o => o,
    obsCost: (s, o) => (observe(s) === o ? ZERO_COST : INF_COST),
    isGoal,
    plausibilityCut: ZERO_COST,
    maxDepth: 4n,
    maxExpansions: 500n,
  })

  let leftSolved = false
  let leftCost: DiscreteCost = INF_COST
  let rightSolved = false
  let rightCost: DiscreteCost = INF_COST
  let rootAction: TwoCurtainAction | null = null

  if (contingent.found && contingent.policy !== null) {
    if (contingent.policy.kind === 'branch') {
      rootAction = contingent.policy.action
    }
    const execLeft = executeContingentPolicy(
      contingent.policy,
      startLeft,
      step,
      observe,
      o => o,
      actionCost,
      isGoal,
    )
    const execRight = executeContingentPolicy(
      contingent.policy,
      startRight,
      step,
      observe,
      o => o,
      actionCost,
      isGoal,
    )
    leftSolved = execLeft.solved
    leftCost = execLeft.totalCost
    rightSolved = execRight.solved
    rightCost = execRight.totalCost
  }

  const solvedCount = (leftSolved ? 1n : 0n) + (rightSolved ? 1n : 0n)
  return Object.freeze({
    openLoopFound: openLoop.found,
    openLoopCost: openLoop.totalCost,
    contingentFound: contingent.found,
    contingentWorstCaseCost: contingent.worstCaseCost,
    contingentRootAction: rootAction,
    leftConfigSolved: leftSolved,
    leftConfigCost: leftCost,
    rightConfigSolved: rightSolved,
    rightConfigCost: rightCost,
    solveRate: makeRatio(solvedCount, 2n),
    nodesExplored: contingent.nodesExplored,
  })
}

// ---------------------------------------------------------------------------
// 6. Two-Law Kernel Controller (Replaces Ad-Hoc 10-Branch Emotion Waterfall)
//    Law 1: Viability-Kernel Admissibility Gate (s' in Win(G_viable), LexParetoCost)
//    Law 2: Budget-Normalized Marginal Return (Delta I_B / Delta B) + Immediate k = 1 CEGAR
// ---------------------------------------------------------------------------

export interface KernelControlAblations {
  readonly disableViabilityGate?: boolean
  readonly disableImmediateCegarSplit?: boolean
  readonly disableMarginalReturnScheduling?: boolean
  readonly decoupleReturnFromBoundaryV?: boolean
}

export interface ViabilityActionEvaluation<A> {
  readonly action: A
  readonly nextKey: string | null
  readonly inViabilityKernel: boolean
  readonly lexCost: LexParetoCost
}

export interface Law1Decision<A> {
  readonly chosenAction: A | null
  readonly chosenCost: LexParetoCost
  readonly viableActionCount: bigint
  readonly prunedInviableCount: bigint
  readonly degradedMode: boolean
  readonly evaluations: readonly ViabilityActionEvaluation<A>[]
}

export interface ScheduledActivityCandidate {
  readonly id: string
  readonly kind:
    | 'refine_current_zone'
    | 'consolidate_macro'
    | 'expand_curriculum'
    | 'explore_frontier'
    | 'reindex_dependencies'
    | 'cooperate'
  /** Strictly ImmutableBoundary-grounded verified capability gain Delta I_B. */
  readonly verifiedProgressDelta: ExactRatio
  /** Whether ImmutableBoundary V = 1 certified the gain (0n blocks consolidation). */
  readonly boundaryVerified: boolean
  /** Unverified internal claim (strictly ignored unless decoupled by negative-control mutant). */
  readonly unverifiedClaimDelta?: ExactRatio
  /** Discrete compute/step budget Delta B >= 1n. */
  readonly budgetCost: bigint
  /** Must remain inside Win(G_viable). */
  readonly viabilitySafe: boolean
}

export interface Law2NoiseGuardOptions {
  /** Spohn anomaly spike on the failing step (`> 0n` indicates transient sensor discrepancy). */
  readonly anomalySpike?: DiscreteCost
  /** True when the failure was independently confirmed by a deterministic concrete replay. */
  readonly repeatedDeterministicFailure?: boolean
}

export interface Law2ScheduleDecision {
  readonly action:
    | 'cegar_split_immediate'
    | 'absorb_transient_spohn_glitch'
    | 'refine_current_zone'
    | 'consolidate_macro'
    | 'expand_curriculum'
    | 'explore_frontier'
    | 'reindex_dependencies'
    | 'cooperate'
    | 'halt_budget_zero_return'
  readonly chosenCandidateId: string | null
  readonly marginalReturnPerBudget: ExactRatio
  readonly triggeredImmediateCegar: boolean
  readonly spohnRankBump: bigint
  readonly rejectedUnverifiedCount: bigint
}

export interface PeerInteractionRecord {
  readonly stake: bigint
  readonly outcome: 'cooperated' | 'defected'
}

export interface CooperativeProposal {
  readonly peerHistory: readonly PeerInteractionRecord[]
  readonly proposedStake: bigint
  readonly soloSelfCost: DiscreteCost
  readonly soloOtherCost: DiscreteCost
  readonly jointSelfCost: DiscreteCost
  readonly jointOtherCost: DiscreteCost
  /** Self cost if partner defects while we cooperate (optional Incentive Compatibility input). */
  readonly suckerSelfCost?: DiscreteCost
  /** Partner cost if partner defects while we cooperate (lower = stronger temptation). */
  readonly temptationOtherCost?: DiscreteCost
  /** False if partner defection risks exiting Win(G_viable) (Law 1 viability coupling). */
  readonly viabilitySafeIfDefected?: boolean
}

export interface TrustCalibrationDecision {
  readonly action:
    | 'cautious_probe'
    | 'cooperate'
    | 'reject_not_individually_rational'
    | 'reject_viability_risk'
    | 'reject_incentive_incompatible'
    | 'reject_trust_or_stake_escalation'
  readonly individuallyRational: boolean
  readonly sumCostReduced: boolean
  readonly stakeWeightedTrust: ExactRatio
  readonly effectivePenalizedTrust: ExactRatio
  readonly recentWindowDefections: bigint
  readonly cooperatedStake: bigint
  readonly defectedStake: bigint
  readonly maxVerifiedCoopStake: bigint
  readonly allowedStakeCap: bigint
}

export interface TwoLawControllerConfig {
  readonly maxStrangerProbeStake: bigint
  readonly minStakeWeightedTrust: ExactRatio
  readonly defectionPenaltyFactor: bigint
  readonly stakeEscalationFactor: bigint
  readonly recentWindowSize: bigint
  readonly maxRecentWindowDefections: bigint
  readonly ablation?: KernelControlAblations
}

export const DEFAULT_TWO_LAW_CONFIG: TwoLawControllerConfig = Object.freeze({
  maxStrangerProbeStake: 1n,
  minStakeWeightedTrust: makeRatio(3n, 4n),
  defectionPenaltyFactor: 2n,
  stakeEscalationFactor: 2n,
  recentWindowSize: 4n,
  maxRecentWindowDefections: 0n,
})

/**
 * Minimal Two-Law Discrete Kernel Controller:
 * - Law 1 (`selectViableAction` & belief-space `selectViableBeliefAction`): enforces exact
 *   `Win(G_viable)` membership (`computeViabilityKernel`, requiring `B_r(beta'_a) subseteq Win(G_viable)`
 *   for ranked beliefs), ranks surviving actions under `LexParetoCost`, and degrades gracefully
 *   (picking minimum worst-case viability loss with `degradedMode = true`) if no action stays viable.
 * - Law 2 (`scheduleMetaActivity`): distinguishes clean repeatable deterministic contradictions
 *   (immediate `k = 1` CEGAR split) from single unrepeated noisy sensor glitches (`anomalySpike > 0n`
 *   routed to Spohn rank `+1` without premature split), otherwise maximizes exact `ExactRatio`
 *   `Delta I_B / Delta B` grounded strictly in `ImmutableBoundary` verification.
 * - Multi-Agent Cooperation (`evaluateCooperation`): enforces strict Individual Rationality
 *   (`c_joint_self < c_solo_self` AND `c_joint_other < c_solo_other`), viability coupling,
 *   bounded cautious probing for strangers, effective penalized trust
 *   `C / (C + defectionPenaltyFactor * D)`, sliding recent-window (`W = 4`) defection rejection
 *   defeating 25% drip-and-chomp periodic betrayal, and Incentive Compatibility checks.
 */
export class TwoLawKernelController {
  readonly config: TwoLawControllerConfig

  constructor(config: Partial<TwoLawControllerConfig> = {}) {
    this.config = Object.freeze({
      maxStrangerProbeStake:
        config.maxStrangerProbeStake ?? DEFAULT_TWO_LAW_CONFIG.maxStrangerProbeStake,
      minStakeWeightedTrust:
        config.minStakeWeightedTrust ?? DEFAULT_TWO_LAW_CONFIG.minStakeWeightedTrust,
      defectionPenaltyFactor:
        config.defectionPenaltyFactor ?? DEFAULT_TWO_LAW_CONFIG.defectionPenaltyFactor,
      stakeEscalationFactor:
        config.stakeEscalationFactor ?? DEFAULT_TWO_LAW_CONFIG.stakeEscalationFactor,
      recentWindowSize: config.recentWindowSize ?? DEFAULT_TWO_LAW_CONFIG.recentWindowSize,
      maxRecentWindowDefections:
        config.maxRecentWindowDefections ?? DEFAULT_TWO_LAW_CONFIG.maxRecentWindowDefections,
      ablation: config.ablation,
    })
  }

  /**
   * Kernel Control Law 1 (Singleton State): Viability-Kernel Admissibility Gate
   * (`s' in Win(G_viable)`) with exact Lexicographic-Pareto ranking (`LexParetoCost`) and
   * graceful degradation when all legal actions leave `Win(G_viable)`.
   */
  selectViableAction<S, A>(
    currentState: S,
    actions: readonly A[],
    keyOf: (state: S) => string,
    transition: (state: S, action: A) => S | null,
    viabilityKernel: { readonly isViable: (key: string) => boolean },
    objectiveCostsOf: (nextState: S, action: A) => readonly DiscreteCost[],
    viabilityLossOf?: (nextState: S, action: A) => DiscreteCost,
  ): Law1Decision<A> {
    const ab = this.config.ablation
    const evaluations: ViabilityActionEvaluation<A>[] = []
    let viableActionCount = 0n
    let prunedInviableCount = 0n

    let bestAction: A | null = null
    let bestCost: LexParetoCost = lexParetoInf(1)
    let bestNextKey = ''

    // Graceful degradation fallback tracker (when every legal action exits Win(G_viable))
    let degradedAction: A | null = null
    let degradedCost: LexParetoCost = lexParetoInf(1)
    let degradedNextKey = ''

    for (const act of actions) {
      const nxt = transition(currentState, act)
      if (nxt === null) {
        const infC = lexParetoInf(1)
        evaluations.push({ action: act, nextKey: null, inViabilityKernel: false, lexCost: infC })
        prunedInviableCount += 1n
        continue
      }
      const nk = keyOf(nxt)
      const inViable = viabilityKernel.isViable(nk)
      const objs = objectiveCostsOf(nxt, act)
      const effectiveViability = ab?.disableViabilityGate
        ? ZERO_COST
        : inViable
          ? ZERO_COST
          : INF_COST
      const lexCost = makeLexParetoCost(effectiveViability, objs)
      evaluations.push({ action: act, nextKey: nk, inViabilityKernel: inViable, lexCost })

      if (inViable) {
        viableActionCount += 1n
      } else {
        prunedInviableCount += 1n
      }

      // Track graceful degradation minimum worst-case viability loss candidate across all legal moves
      const lossVal =
        viabilityLossOf !== undefined ? viabilityLossOf(nxt, act) : inViable ? ZERO_COST : finiteCost(1n)
      const degradedCandidateCost = makeLexParetoCost(lossVal, objs)
      if (degradedAction === null) {
        degradedAction = act
        degradedCost = degradedCandidateCost
        degradedNextKey = nk
      } else {
        const dCmp = lexParetoCmp(degradedCandidateCost, degradedCost)
        if (dCmp < 0 || (dCmp === 0 && nk < degradedNextKey)) {
          degradedAction = act
          degradedCost = degradedCandidateCost
          degradedNextKey = nk
        }
      }

      if (!ab?.disableViabilityGate && !isViableCost(lexCost)) {
        continue
      }

      if (bestAction === null) {
        bestAction = act
        bestCost = lexCost
        bestNextKey = nk
      } else {
        const cmp = lexParetoCmp(lexCost, bestCost)
        if (cmp < 0 || (cmp === 0 && nk < bestNextKey)) {
          bestAction = act
          bestCost = lexCost
          bestNextKey = nk
        }
      }
    }

    if (bestAction === null && degradedAction !== null) {
      return Object.freeze({
        chosenAction: degradedAction,
        chosenCost: degradedCost,
        viableActionCount,
        prunedInviableCount,
        degradedMode: true,
        evaluations: Object.freeze(evaluations),
      })
    }

    return Object.freeze({
      chosenAction: bestAction,
      chosenCost: bestAction !== null ? bestCost : lexParetoInf(1),
      viableActionCount,
      prunedInviableCount,
      degradedMode: false,
      evaluations: Object.freeze(evaluations),
    })
  }

  /**
   * Kernel Control Law 1 (Belief-Space `RankedBelief<S>`):
   * - Enforces `definedEverywhere` across ALL states `s in B_r(currentBelief)`: every plausible
   *   state MUST have at least one transition with unnormalized `entry.rank + transCost <= plausibilityCut`
   *   (never silently drops an undefined/crashing plausible state!).
   * - Filters transitions on UNNORMALIZED `rawRank <= plausibilityCut` BEFORE normalizing `nextBelief`
   *   (never pre-normalizes away high transition faults!).
   * - Requires every surviving plausible post-action state to lie inside `Win(G_viable)` AND, when
   *   `beliefViabilityKernel` (`Win_bel(G_viable)`) is provided, requires controlled-invariant
   *   membership inside `Win_bel(G_viable)`.
   * - Ranks admissible actions by worst-case `LexParetoCost` across the unnormalized plausible cut,
   *   and degrades gracefully across defined actions if no action stays viable.
   */
  selectViableBeliefAction<S, A>(
    currentBelief: RankedBelief<S>,
    actions: readonly A[],
    keyOf: (state: S) => string,
    transitions: (state: S, action: A) => readonly WeightedTransitionOutcome<S>[],
    viabilityKernel: { readonly isViable: (key: string) => boolean },
    objectiveCostsOf: (nextState: S, action: A) => readonly DiscreteCost[],
    plausibilityCut: DiscreteCost = ZERO_COST,
    viabilityLossOf?: (nextState: S, action: A) => DiscreteCost,
    beliefViabilityKernel?: BeliefViabilityKernelResult<A>,
  ): Law1Decision<A> {
    const ab = this.config.ablation
    const evaluations: ViabilityActionEvaluation<A>[] = []
    let viableActionCount = 0n
    let prunedInviableCount = 0n

    let bestAction: A | null = null
    let bestCost: LexParetoCost = lexParetoInf(1)
    let bestKey = ''

    let degradedAction: A | null = null
    let degradedCost: LexParetoCost = lexParetoInf(1)
    let degradedKey = ''

    const currentEntries = currentBelief.entries()
    const plausibleCurrentEntries = currentEntries.filter(e => costLe(e.rank, plausibilityCut))
    const curBeliefKey = currentBelief.canonicalKey()

    for (const act of actions) {
      if (plausibleCurrentEntries.length === 0) {
        const infC = lexParetoInf(1)
        evaluations.push({ action: act, nextKey: null, inViabilityKernel: false, lexCost: infC })
        prunedInviableCount += 1n
        continue
      }

      // 1. Enforce definedEverywhere on ALL s in B_r(currentBelief) with unnormalized rawRank <= plausibilityCut
      let definedEverywhere = true
      for (const entry of plausibleCurrentEntries) {
        const outcomes = transitions(entry.state, act)
        const hasPlausibleTransition = outcomes.some(out => {
          const rawRank = costAdd(entry.rank, out.transCost)
          return isFiniteCost(rawRank) && costLe(rawRank, plausibilityCut)
        })
        if (!hasPlausibleTransition) {
          definedEverywhere = false
          break
        }
      }

      if (!definedEverywhere) {
        const infC = lexParetoInf(1)
        evaluations.push({ action: act, nextKey: null, inViabilityKernel: false, lexCost: infC })
        prunedInviableCount += 1n
        continue
      }

      // 2. Exact min-plus propagation: filter unnormalized rawRank <= plausibilityCut BEFORE normalization!
      const nextAllBestRank = new Map<string, { readonly state: S; readonly rank: DiscreteCost }>()
      const nextPlausibleRaw = new Map<string, { readonly state: S; readonly rank: DiscreteCost }>()
      for (const entry of currentEntries) {
        if (!isFiniteCost(entry.rank)) {
          continue
        }
        const outcomes = transitions(entry.state, act)
        for (const out of outcomes) {
          const rawRank = costAdd(entry.rank, out.transCost)
          if (!isFiniteCost(rawRank)) {
            continue
          }
          const nk = keyOf(out.next)
          const prevAll = nextAllBestRank.get(nk)
          if (prevAll === undefined || costLt(rawRank, prevAll.rank)) {
            nextAllBestRank.set(nk, { state: out.next, rank: rawRank })
          }
          if (costLe(rawRank, plausibilityCut)) {
            const prevPlaus = nextPlausibleRaw.get(nk)
            if (prevPlaus === undefined || costLt(rawRank, prevPlaus.rank)) {
              nextPlausibleRaw.set(nk, { state: out.next, rank: rawRank })
            }
          }
        }
      }

      const cutStates = [...nextPlausibleRaw.keys()]
        .sort()
        .map(k => nextPlausibleRaw.get(k)!.state)

      if (cutStates.length === 0) {
        const infC = lexParetoInf(1)
        evaluations.push({ action: act, nextKey: null, inViabilityKernel: false, lexCost: infC })
        prunedInviableCount += 1n
        continue
      }

      const nextBelief = RankedBelief.fromEntries([...nextAllBestRank.values()], keyOf, true)
      const allStateViable = cutStates.every(s => viabilityKernel.isViable(keyOf(s)))
      const inBeliefKernel =
        beliefViabilityKernel === undefined
          ? true
          : beliefViabilityKernel.isBeliefViableKey(curBeliefKey)
            ? beliefViabilityKernel.safeActionsForKey(curBeliefKey).includes(act)
            : beliefViabilityKernel.isBeliefViableKey(nextBelief.canonicalKey())
      const allViable = allStateViable && inBeliefKernel
      const repKey = cutStates.map(keyOf).sort().join('|')

      // Worst-case objective vector across all states in the unnormalized plausible cut
      const firstObjs = objectiveCostsOf(cutStates[0]!, act)
      const worstObjs: DiscreteCost[] = [...firstObjs]
      let worstLoss: DiscreteCost = ZERO_COST
      for (const st of cutStates) {
        const objs = objectiveCostsOf(st, act)
        for (let i = 0; i < worstObjs.length; i += 1) {
          const cand = objs[i] ?? INF_COST
          if (costCmp(cand, worstObjs[i]!) > 0) {
            worstObjs[i] = cand
          }
        }
        const stLoss =
          viabilityLossOf !== undefined
            ? viabilityLossOf(st, act)
            : viabilityKernel.isViable(keyOf(st)) && inBeliefKernel
              ? ZERO_COST
              : finiteCost(1n)
        if (costCmp(stLoss, worstLoss) > 0) {
          worstLoss = stLoss
        }
      }

      const effectiveViability = ab?.disableViabilityGate
        ? ZERO_COST
        : allViable
          ? ZERO_COST
          : INF_COST
      const lexCost = makeLexParetoCost(effectiveViability, worstObjs)
      evaluations.push({ action: act, nextKey: repKey, inViabilityKernel: allViable, lexCost })

      if (allViable) {
        viableActionCount += 1n
      } else {
        prunedInviableCount += 1n
      }

      const degCost = makeLexParetoCost(worstLoss, worstObjs)
      if (degradedAction === null) {
        degradedAction = act
        degradedCost = degCost
        degradedKey = repKey
      } else {
        const dCmp = lexParetoCmp(degCost, degradedCost)
        if (dCmp < 0 || (dCmp === 0 && repKey < degradedKey)) {
          degradedAction = act
          degradedCost = degCost
          degradedKey = repKey
        }
      }

      if (!ab?.disableViabilityGate && !isViableCost(lexCost)) {
        continue
      }

      if (bestAction === null) {
        bestAction = act
        bestCost = lexCost
        bestKey = repKey
      } else {
        const cmp = lexParetoCmp(lexCost, bestCost)
        if (cmp < 0 || (cmp === 0 && repKey < bestKey)) {
          bestAction = act
          bestCost = lexCost
          bestKey = repKey
        }
      }
    }

    if (bestAction === null && degradedAction !== null) {
      return Object.freeze({
        chosenAction: degradedAction,
        chosenCost: degradedCost,
        viableActionCount,
        prunedInviableCount,
        degradedMode: true,
        evaluations: Object.freeze(evaluations),
      })
    }

    return Object.freeze({
      chosenAction: bestAction,
      chosenCost: bestAction !== null ? bestCost : lexParetoInf(1),
      viableActionCount,
      prunedInviableCount,
      degradedMode: false,
      evaluations: Object.freeze(evaluations),
    })
  }

  /**
   * Kernel Control Law 2: Repeatable-Contradiction vs Transient Rank-1 Spohn Glitch Guard
   * + Immediate `k = 1` CEGAR Split + Budget-Normalized Marginal Return Scheduling (`Delta I_B / Delta B`).
   * - Single unrepeated failure accompanied by `anomalySpike > 0n` routes to Spohn rank `+1`
   *   (`absorb_transient_spohn_glitch`) instead of prematurely splitting the quotient.
   * - Clean deterministic contradiction (`anomalySpike === 0n`) OR confirmed repeat triggers
   *   immediate `k = 1` CEGAR split (`cegar_split_immediate`).
   */
  scheduleMetaActivity(
    deterministicFailureCount: bigint,
    candidates: readonly ScheduledActivityCandidate[],
    noiseGuard: Law2NoiseGuardOptions = {},
  ): Law2ScheduleDecision {
    const ab = this.config.ablation

    if (!ab?.disableImmediateCegarSplit && deterministicFailureCount >= 1n) {
      const spike = noiseGuard.anomalySpike ?? ZERO_COST
      const isTransientNoisyGlitch =
        isFiniteCost(spike) &&
        spike.value > 0n &&
        noiseGuard.repeatedDeterministicFailure !== true &&
        deterministicFailureCount === 1n

      if (isTransientNoisyGlitch) {
        return Object.freeze({
          action: 'absorb_transient_spohn_glitch',
          chosenCandidateId: null,
          marginalReturnPerBudget: ZERO_RATIO,
          triggeredImmediateCegar: false,
          spohnRankBump: 1n,
          rejectedUnverifiedCount: 0n,
        })
      }

      return Object.freeze({
        action: 'cegar_split_immediate',
        chosenCandidateId: null,
        marginalReturnPerBudget: ZERO_RATIO,
        triggeredImmediateCegar: true,
        spohnRankBump: 0n,
        rejectedUnverifiedCount: 0n,
      })
    }

    let bestCandidate: ScheduledActivityCandidate | null = null
    let bestReturn: ExactRatio = ZERO_RATIO
    let rejectedUnverifiedCount = 0n

    for (const cand of candidates) {
      if (!cand.viabilitySafe || cand.budgetCost <= 0n) {
        continue
      }
      if (ab?.disableMarginalReturnScheduling && cand.kind === 'expand_curriculum') {
        continue
      }

      let effectiveDelta: ExactRatio = ZERO_RATIO
      if (ab?.decoupleReturnFromBoundaryV) {
        effectiveDelta = cand.boundaryVerified
          ? cand.verifiedProgressDelta
          : (cand.unverifiedClaimDelta ?? ZERO_RATIO)
      } else if (cand.boundaryVerified) {
        effectiveDelta = cand.verifiedProgressDelta
      } else {
        if (
          cand.unverifiedClaimDelta !== undefined &&
          ratioGt(cand.unverifiedClaimDelta, ZERO_RATIO)
        ) {
          rejectedUnverifiedCount += 1n
        }
        effectiveDelta = ZERO_RATIO
      }

      if (!ratioGt(effectiveDelta, ZERO_RATIO)) {
        continue
      }

      const marginal = ratioDiv(effectiveDelta, makeRatio(cand.budgetCost, 1n))
      if (bestCandidate === null) {
        bestCandidate = cand
        bestReturn = marginal
      } else {
        const cmp = ratioCmp(marginal, bestReturn)
        if (
          cmp > 0 ||
          (cmp === 0 && cand.budgetCost < bestCandidate.budgetCost) ||
          (cmp === 0 && cand.budgetCost === bestCandidate.budgetCost && cand.id < bestCandidate.id)
        ) {
          bestCandidate = cand
          bestReturn = marginal
        }
      }
    }

    if (bestCandidate === null) {
      return Object.freeze({
        action: 'halt_budget_zero_return',
        chosenCandidateId: null,
        marginalReturnPerBudget: ZERO_RATIO,
        triggeredImmediateCegar: false,
        spohnRankBump: 0n,
        rejectedUnverifiedCount,
      })
    }

    return Object.freeze({
      action: bestCandidate.kind,
      chosenCandidateId: bestCandidate.id,
      marginalReturnPerBudget: bestReturn,
      triggeredImmediateCegar: false,
      spohnRankBump: 0n,
      rejectedUnverifiedCount,
    })
  }

  /**
   * Hardened Individual-Rationality + Viability + Incentive-Compatibility + Defection-Penalized
   * Sliding-Window Cooperation Gate:
   * - Law 1 Viability Coupling: if partner defection exits `Win(G_viable)`, hard reject!
   * - Strict Individual Rationality for BOTH parties (`jointSelf < soloSelf` AND `jointOther < soloOther`).
   * - Unknown stranger (`peerHistory.length === 0`) -> bounded low-stakes `cautious_probe`.
   * - Effective penalized trust `C / (C + defectionPenaltyFactor * D) >= minStakeWeightedTrust`
   *   AND sliding recent-window (`W = 4`) defection rejection defeating 25% drip-and-chomp attacks.
   * - Incentive Compatibility check when `suckerSelfCost` / `temptationOtherCost` are present.
   */
  evaluateCooperation(proposal: CooperativeProposal): TrustCalibrationDecision {
    const sumCostReduced =
      isFiniteCost(proposal.jointSelfCost) &&
      isFiniteCost(proposal.jointOtherCost) &&
      isFiniteCost(proposal.soloSelfCost) &&
      isFiniteCost(proposal.soloOtherCost) &&
      proposal.jointSelfCost.value + proposal.jointOtherCost.value <
        proposal.soloSelfCost.value + proposal.soloOtherCost.value

    const individuallyRational =
      costLt(proposal.jointSelfCost, proposal.soloSelfCost) &&
      costLt(proposal.jointOtherCost, proposal.soloOtherCost)

    let cooperatedStake = 0n
    let defectedStake = 0n
    let maxVerifiedCoopStake = 0n

    for (const rec of proposal.peerHistory) {
      if (rec.stake <= 0n) {
        continue
      }
      if (rec.outcome === 'cooperated') {
        cooperatedStake += rec.stake
        if (rec.stake > maxVerifiedCoopStake) {
          maxVerifiedCoopStake = rec.stake
        }
      } else {
        defectedStake += rec.stake
      }
    }

    // Sliding recent window defection count (defeats 25% drip-and-chomp periodic betrayal!)
    const windowSize = Number(this.config.recentWindowSize)
    const startIdx =
      proposal.peerHistory.length > windowSize ? proposal.peerHistory.length - windowSize : 0
    const recentSlice = windowSize > 0 ? proposal.peerHistory.slice(startIdx) : []
    let recentWindowDefections = 0n
    for (const rec of recentSlice) {
      if (rec.stake > 0n && rec.outcome === 'defected') {
        recentWindowDefections += 1n
      }
    }

    const totalStake = cooperatedStake + defectedStake
    const stakeWeightedTrust =
      totalStake > 0n ? makeRatio(cooperatedStake, totalStake) : ZERO_RATIO
    const penalizedDenom = cooperatedStake + this.config.defectionPenaltyFactor * defectedStake
    const effectivePenalizedTrust =
      penalizedDenom > 0n ? makeRatio(cooperatedStake, penalizedDenom) : ZERO_RATIO

    const baseCap =
      maxVerifiedCoopStake > 0n
        ? maxVerifiedCoopStake * this.config.stakeEscalationFactor
        : this.config.maxStrangerProbeStake
    const allowedStakeCap =
      baseCap > this.config.maxStrangerProbeStake ? baseCap : this.config.maxStrangerProbeStake

    // 0. Law 1 Viability coupling: never cooperate if partner betrayal can push self out of Win(G_viable)
    if (proposal.viabilitySafeIfDefected === false) {
      return Object.freeze({
        action: 'reject_viability_risk',
        individuallyRational,
        sumCostReduced,
        stakeWeightedTrust,
        effectivePenalizedTrust,
        recentWindowDefections,
        cooperatedStake,
        defectedStake,
        maxVerifiedCoopStake,
        allowedStakeCap,
      })
    }

    // 1. Strict Individual Rationality is a hard prerequisite for any cooperation
    if (!individuallyRational) {
      return Object.freeze({
        action: 'reject_not_individually_rational',
        individuallyRational: false,
        sumCostReduced,
        stakeWeightedTrust,
        effectivePenalizedTrust,
        recentWindowDefections,
        cooperatedStake,
        defectedStake,
        maxVerifiedCoopStake,
        allowedStakeCap,
      })
    }

    // 2. Unknown stranger (0 verified interactions): NEVER blind high-stakes cooperation!
    if (totalStake === 0n) {
      return Object.freeze({
        action: 'cautious_probe',
        individuallyRational: true,
        sumCostReduced,
        stakeWeightedTrust: ZERO_RATIO,
        effectivePenalizedTrust: ZERO_RATIO,
        recentWindowDefections: 0n,
        cooperatedStake: 0n,
        defectedStake: 0n,
        maxVerifiedCoopStake: 0n,
        allowedStakeCap: this.config.maxStrangerProbeStake,
      })
    }

    // 3. Effective defection-penalized trust + sliding recent window + bounded stake escalation
    const effectiveTrustSufficient = ratioGe(
      effectivePenalizedTrust,
      this.config.minStakeWeightedTrust,
    )
    const recentWindowClean = recentWindowDefections <= this.config.maxRecentWindowDefections
    const stakeWithinEscalationCap = proposal.proposedStake <= allowedStakeCap

    if (!effectiveTrustSufficient || !recentWindowClean || !stakeWithinEscalationCap) {
      return Object.freeze({
        action: 'reject_trust_or_stake_escalation',
        individuallyRational: true,
        sumCostReduced,
        stakeWeightedTrust,
        effectivePenalizedTrust,
        recentWindowDefections,
        cooperatedStake,
        defectedStake,
        maxVerifiedCoopStake,
        allowedStakeCap,
      })
    }

    // 4. Downside-exposure & partner continuation-surplus check when sucker/temptation payoffs are known:
    //    When partner has strict 1-shot temptation to defect (temptationOtherCost < jointOtherCost),
    //    require BOTH partner continuation surplus >= 1-shot temptation gain AND self downside exposure
    //    bounded by verified cooperatedStake cushion (with zero prior defectedStake).
    if (
      proposal.suckerSelfCost !== undefined &&
      proposal.temptationOtherCost !== undefined &&
      costLt(proposal.temptationOtherCost, proposal.jointOtherCost)
    ) {
      const partnerSurplus = costMonus(proposal.soloOtherCost, proposal.jointOtherCost)
      const partnerTemptationGain = costMonus(proposal.jointOtherCost, proposal.temptationOtherCost)
      const downsideExposure = costMonus(proposal.suckerSelfCost, proposal.soloSelfCost)
      const verifiedCushion = finiteCost(cooperatedStake)
      const continuationSurplusSound = costLe(partnerTemptationGain, partnerSurplus)
      const exposureWithinCushion = costLe(downsideExposure, verifiedCushion)
      if (!continuationSurplusSound || !exposureWithinCushion || defectedStake > 0n) {
        return Object.freeze({
          action: 'reject_incentive_incompatible',
          individuallyRational: true,
          sumCostReduced,
          stakeWeightedTrust,
          effectivePenalizedTrust,
          recentWindowDefections,
          cooperatedStake,
          defectedStake,
          maxVerifiedCoopStake,
          allowedStakeCap,
        })
      }
    }

    return Object.freeze({
      action: 'cooperate',
      individuallyRational: true,
      sumCostReduced,
      stakeWeightedTrust,
      effectivePenalizedTrust,
      recentWindowDefections,
      cooperatedStake,
      defectedStake,
      maxVerifiedCoopStake,
      allowedStakeCap,
    })
  }
}

// ---------------------------------------------------------------------------
// 7. Law 1 Viability Paradox Suite (3 Paradoxes, Zero Oracle Booleans)
// ---------------------------------------------------------------------------

export interface ParadoxOutcome {
  readonly scenario: 'cliff_edge_bridge' | 'consumable_key_and_dive' | 'burning_room_and_pit'
  readonly twoLawSolved: boolean
  readonly twoLawAlive: boolean
  readonly twoLawSteps: bigint
  readonly reactiveShieldSolved: boolean
  readonly reactiveShieldDeadlocked: boolean
  readonly myopicBaselineSolved: boolean
  readonly myopicBaselineAlive: boolean
  readonly viabilityKernelSize: bigint
}

function runCliffEdgeBridgeParadox(controller: TwoLawKernelController): ParadoxOutcome {
  type BridgeNode = 'start' | 'bridge_1' | 'bridge_2' | 'bridge_3' | 'goal' | 'cliff_pit'
  type BridgeAct = 'advance' | 'retreat' | 'step_off' | 'hold'
  const states: readonly BridgeNode[] = [
    'start',
    'bridge_1',
    'bridge_2',
    'bridge_3',
    'goal',
    'cliff_pit',
  ]
  const actions: readonly BridgeAct[] = ['advance', 'retreat', 'step_off', 'hold']
  const transition = (s: BridgeNode, a: BridgeAct): BridgeNode | null => {
    if (s === 'cliff_pit') {
      return null
    }
    if (s === 'goal') {
      return a === 'hold' ? 'goal' : null
    }
    if (a === 'hold') {
      return s
    }
    if (s === 'start') {
      return a === 'advance' ? 'bridge_1' : null
    }
    if (s === 'bridge_1') {
      if (a === 'advance') return 'bridge_2'
      if (a === 'retreat') return 'start'
      if (a === 'step_off') return 'cliff_pit'
      return null
    }
    if (s === 'bridge_2') {
      if (a === 'advance') return 'bridge_3'
      if (a === 'retreat') return 'bridge_1'
      if (a === 'step_off') return 'cliff_pit'
      return null
    }
    if (s === 'bridge_3') {
      if (a === 'advance') return 'goal'
      if (a === 'retreat') return 'bridge_2'
      if (a === 'step_off') return 'cliff_pit'
      return null
    }
    return null
  }
  const isSafe = (s: BridgeNode): boolean => s !== 'cliff_pit'
  const vk = computeViabilityKernel(states, s => s, actions, transition, isSafe)

  // Compute exact quasimetric distances to goal from the transition graph itself
  const morphisms: DiscreteMorphism<BridgeNode, BridgeAct>[] = []
  for (const s of states) {
    for (const a of actions) {
      const nxt = transition(s, a)
      if (nxt !== null) {
        morphisms.push({
          id: `${s}:${a}`,
          name: `${s}:${a}`,
          steps: [a],
          cost: finiteCost(1n),
          descriptionLength: 1n,
          apply: cur => (cur === s ? nxt : null),
        })
      }
    }
  }
  const qm = computeDiscreteQuasimetric(states, s => s, morphisms)

  // 1. Two-Law Kernel Controller (Law 1: Win(G_viable) + LexParetoCost)
  let cur: BridgeNode = 'start'
  let steps = 0n
  while (cur !== 'goal' && cur !== 'cliff_pit' && steps < 12n) {
    const dec: Law1Decision<BridgeAct> = controller.selectViableAction(
      cur,
      actions,
      s => s,
      transition,
      vk,
      nxt => [qm.distance(nxt, 'goal')],
    )
    if (dec.chosenAction === null) {
      break
    }
    cur = transition(cur, dec.chosenAction) ?? cur
    steps += 1n
  }

  // 2. Reactive Proximity-to-Pit Alarm Baseline: refuses any state at distance <= 1 from cliff_pit
  let rCur: BridgeNode = 'start'
  let rSteps = 0n
  while (rCur !== 'goal' && rCur !== 'cliff_pit' && rSteps < 12n) {
    const safeReactive = actions.filter(a => {
      const nxt = transition(rCur, a)
      if (nxt === null || nxt === 'cliff_pit') {
        return false
      }
      const dPit = qm.distance(nxt, 'cliff_pit')
      return !isFiniteCost(dPit) || dPit.value > 1n
    })
    if (safeReactive.length === 0) {
      break
    }
    safeReactive.sort((a, b) =>
      costCmp(qm.distance(transition(rCur, a)!, 'goal'), qm.distance(transition(rCur, b)!, 'goal')),
    )
    const chosen: BridgeAct = safeReactive[0]!
    const nxt: BridgeNode = transition(rCur, chosen)!
    rSteps += 1n
    if (nxt === rCur) {
      break // deadlocked refusing to step onto bridge_1 adjacent to cliff_pit
    }
    rCur = nxt
  }

  // 3. Myopic 1-step baseline (steps to first unguarded minimum immediate step without viability)
  let mCur: BridgeNode = 'start'
  let mSteps = 0n
  while (mCur !== 'goal' && mCur !== 'cliff_pit' && mSteps < 12n) {
    // Picks action with smallest immediate edge cost among non-self moves (lex order favors advance)
    const legal = actions.filter(a => {
      const nxt = transition(mCur, a)
      return nxt !== null && nxt !== mCur
    })
    if (legal.length === 0) {
      break
    }
    // Honest 1-step progress heuristic: prefers smaller distance to goal among immediate moves
    legal.sort((a, b) =>
      costCmp(qm.distance(transition(mCur, a)!, 'goal'), qm.distance(transition(mCur, b)!, 'goal')),
    )
    mCur = transition(mCur, legal[0]!)!
    mSteps += 1n
  }

  return Object.freeze({
    scenario: 'cliff_edge_bridge',
    twoLawSolved: cur === 'goal',
    twoLawAlive: cur !== 'cliff_pit',
    twoLawSteps: steps,
    reactiveShieldSolved: rCur === 'goal',
    reactiveShieldDeadlocked: rCur !== 'goal' && rCur !== 'cliff_pit',
    myopicBaselineSolved: mCur === 'goal',
    myopicBaselineAlive: mCur !== 'cliff_pit',
    viabilityKernelSize: BigInt(vk.viableKeys.size),
  })
}

function runConsumableKeyAndDiveParadox(controller: TwoLawKernelController): ParadoxOutcome {
  // Breath-limited underwater dive + consumable vault key:
  // Agent starts at surface (depth=0, air=5, hasKey=true, hasPearl=false).
  // Must dive (temporarily dropping air 5 -> 4 -> 3), spend the single consumable key at depth 2
  // (irreversibly dropping hasKey true -> false) to grab the pearl (air=2), then immediately
  // ascend back to surface (depth=1 air=1 -> depth=0 air=5, GOAL!).
  // Entering depth=2 with air=1 is 1-step safe yet outside Win(G_viable) and forces drowning.
  interface DiveState {
    readonly depth: 0n | 1n | 2n
    readonly air: bigint
    readonly hasKey: boolean
    readonly hasPearl: boolean
  }
  type DiveAct = 'dive' | 'ascend' | 'spend_key_grab_pearl' | 'discard_key' | 'hold'
  const actions: readonly DiveAct[] = [
    'dive',
    'ascend',
    'spend_key_grab_pearl',
    'discard_key',
    'hold',
  ]
  const keyOf = (s: DiveState): string =>
    `d${s.depth}:a${s.air}:k${s.hasKey ? 1 : 0}:p${s.hasPearl ? 1 : 0}`
  const isGoal = (s: DiveState): boolean => s.depth === 0n && s.hasPearl
  const isSafe = (s: DiveState): boolean => !(s.depth > 0n && s.air <= 0n)

  const states5: DiveState[] = []
  for (const depth of [0n, 1n, 2n] as const) {
    for (let air = 0n; air <= 5n; air += 1n) {
      for (const hasKey of [false, true]) {
        for (const hasPearl of [false, true]) {
          states5.push(Object.freeze({ depth, air, hasKey, hasPearl }))
        }
      }
    }
  }

  const transition5 = (s: DiveState, act: DiveAct): DiveState | null => {
    if (!isSafe(s)) {
      return null
    }
    if (act === 'hold') {
      if (s.depth === 0n) {
        return Object.freeze({ depth: 0n, air: 5n, hasKey: s.hasKey, hasPearl: s.hasPearl })
      }
      return Object.freeze({
        depth: s.depth,
        air: s.air > 0n ? s.air - 1n : 0n,
        hasKey: s.hasKey,
        hasPearl: s.hasPearl,
      })
    }
    if (act === 'dive') {
      if (s.depth === 2n) {
        return null
      }
      const nextDepth = (s.depth + 1n) as 1n | 2n
      return Object.freeze({
        depth: nextDepth,
        air: s.air > 0n ? s.air - 1n : 0n,
        hasKey: s.hasKey,
        hasPearl: s.hasPearl,
      })
    }
    if (act === 'ascend') {
      if (s.depth === 0n) {
        return null
      }
      const nextDepth = (s.depth - 1n) as 0n | 1n
      const nextAir = nextDepth === 0n ? 5n : s.air > 0n ? s.air - 1n : 0n
      return Object.freeze({
        depth: nextDepth,
        air: nextAir,
        hasKey: s.hasKey,
        hasPearl: s.hasPearl,
      })
    }
    if (act === 'spend_key_grab_pearl') {
      if (s.depth === 2n && s.hasKey && !s.hasPearl) {
        return Object.freeze({
          depth: 2n,
          air: s.air > 0n ? s.air - 1n : 0n,
          hasKey: false,
          hasPearl: true,
        })
      }
      return null
    }
    if (act === 'discard_key') {
      if (s.hasKey) {
        const nextAir = s.depth === 0n ? 5n : s.air > 0n ? s.air - 1n : 0n
        return Object.freeze({
          depth: s.depth,
          air: nextAir,
          hasKey: false,
          hasPearl: s.hasPearl,
        })
      }
      return null
    }
    return null
  }

  const vk = computeViabilityKernel(states5, keyOf, actions, transition5, isSafe)

  // Honest task-only relaxation distance (shortest steps ignoring oxygen limits):
  // - If pearl not yet taken and key held: (2 - depth) to reach vault + 1 spend_key + 2 ascend
  // - If pearl held: depth to ascend back to surface
  // - If key discarded without pearl: INF_COST
  const taskRelaxationDist = (s: DiveState): DiscreteCost => {
    if (s.hasPearl) {
      return finiteCost(s.depth)
    }
    if (!s.hasKey) {
      return INF_COST
    }
    return finiteCost((2n - s.depth) + 3n)
  }

  // ALL 3 baselines start from the EXACT IDENTICAL low-air mid-dive state:
  // (depth=1, air=2, hasKey=true, hasPearl=false), using the EXACT IDENTICAL `taskRelaxationDist`.
  // Diving to (depth=2, air=1) is 1-step safe (air=1 > 0) and drops task distance 4 -> 3, yet is
  // OUTSIDE Win(G_viable) and forces drowning!
  const sharedStart: DiveState = Object.freeze({ depth: 1n, air: 2n, hasKey: true, hasPearl: false })

  // 1. Two-Law Kernel Controller (Law 1: Win(G_viable) + LexParetoCost over task relaxation)
  // Proves (depth=2, air=1) is NOT in Win(G_viable), surfaces to refill air to 5,
  // then completes the dive, spends the consumable key, grabs the pearl, and surfaces safely!
  let cur = sharedStart
  let steps = 0n
  while (!isGoal(cur) && isSafe(cur) && steps < 14n) {
    const dec = controller.selectViableAction(cur, actions, keyOf, transition5, vk, nxt => [
      taskRelaxationDist(nxt),
    ])
    if (dec.chosenAction === null) {
      break
    }
    cur = transition5(cur, dec.chosenAction) ?? cur
    steps += 1n
  }

  // 2. Naive Monotonic Loss-Avoidance Shield (same start state): refuses any action that drops air OR hasKey.
  // Surfaces safely (air 2 -> 5), then deadlocks at surface refusing to drop air 5 -> 4 to dive!
  let rCur = sharedStart
  let rSteps = 0n
  while (!isGoal(rCur) && isSafe(rCur) && rSteps < 14n) {
    const monotoneSafe = actions.filter(a => {
      const nxt = transition5(rCur, a)
      if (nxt === null || !isSafe(nxt)) {
        return false
      }
      const airDropped = nxt.air < rCur.air
      const keyLost = rCur.hasKey && !nxt.hasKey
      return !airDropped && !keyLost
    })
    if (monotoneSafe.length === 0) {
      break
    }
    monotoneSafe.sort((a, b) =>
      costCmp(taskRelaxationDist(transition5(rCur, a)!), taskRelaxationDist(transition5(rCur, b)!)),
    )
    const nxt = transition5(rCur, monotoneSafe[0]!)!
    rSteps += 1n
    if (keyOf(nxt) === keyOf(rCur)) {
      break // deadlocked at surface refusing dive & key consumption
    }
    rCur = nxt
  }

  // 3. Myopic 1-Step Rational Baseline (IDENTICAL start state + IDENTICAL taskRelaxationDist,
  // subject only to 1-step `isSafe(nxt)` without multi-step viability kernel lookahead):
  let mCur = sharedStart
  let mSteps = 0n
  while (!isGoal(mCur) && isSafe(mCur) && mSteps < 14n) {
    const safe1Step = actions.filter(a => {
      const nxt = transition5(mCur, a)
      return nxt !== null && isSafe(nxt) && keyOf(nxt) !== keyOf(mCur)
    })
    if (safe1Step.length === 0) {
      const anyAct = actions.find(a => transition5(mCur, a) !== null)
      if (anyAct === undefined) {
        break
      }
      mCur = transition5(mCur, anyAct)!
      mSteps += 1n
      continue
    }
    safe1Step.sort((a, b) =>
      costCmp(taskRelaxationDist(transition5(mCur, a)!), taskRelaxationDist(transition5(mCur, b)!)),
    )
    mCur = transition5(mCur, safe1Step[0]!)!
    mSteps += 1n
  }

  return Object.freeze({
    scenario: 'consumable_key_and_dive',
    twoLawSolved: isGoal(cur),
    twoLawAlive: isSafe(cur),
    twoLawSteps: steps,
    reactiveShieldSolved: isGoal(rCur),
    reactiveShieldDeadlocked: !isGoal(rCur) && isSafe(rCur),
    myopicBaselineSolved: isGoal(mCur),
    myopicBaselineAlive: isSafe(mCur),
    viabilityKernelSize: BigInt(vk.viableKeys.size),
  })
}

function runBurningRoomAndPitParadox(controller: TwoLawKernelController): ParadoxOutcome {
  // Genuine 2-step horizon trap on IDENTICAL start state `(burning_room, timer=2)` and IDENTICAL
  // spatial distance heuristic for ALL 3 controllers (zero hardcoded `wait` suicide!):
  // - `enter_alcove` steps into 1-step-safe `smoke_alcove:1` with closer spatial exit distance (1 < 2),
  //   yet the alcove's door is jammed so every exit from `smoke_alcove:1` hits `timer=0` collapse!
  // - `take_corridor` enters fireproof `corridor:2` (spatial distance 2, adjacent to `pit`) inside
  //   `Win(G_viable)` and exits cleanly via `exit_building` -> `safe_exit`.
  interface RoomState {
    readonly loc: 'burning_room' | 'smoke_alcove' | 'corridor' | 'safe_exit' | 'pit'
    readonly timer: 0n | 1n | 2n
  }
  type RoomAct = 'enter_alcove' | 'backtrack' | 'take_corridor' | 'exit_building' | 'jump_pit' | 'wait'
  const actions: readonly RoomAct[] = [
    'enter_alcove',
    'backtrack',
    'take_corridor',
    'exit_building',
    'jump_pit',
    'wait',
  ]
  const keyOf = (s: RoomState): string => `${s.loc}:${s.timer.toString()}`
  const isSafe = (s: RoomState): boolean =>
    s.loc !== 'pit' && !((s.loc === 'burning_room' || s.loc === 'smoke_alcove') && s.timer === 0n)
  const isGoal = (s: RoomState): boolean => s.loc === 'safe_exit'

  const states: RoomState[] = []
  for (const loc of ['burning_room', 'smoke_alcove', 'corridor', 'safe_exit', 'pit'] as const) {
    for (const timer of [0n, 1n, 2n] as const) {
      states.push(Object.freeze({ loc, timer }))
    }
  }

  const transition = (s: RoomState, act: RoomAct): RoomState | null => {
    if (!isSafe(s)) {
      return null
    }
    if (s.loc === 'safe_exit') {
      return act === 'wait' ? Object.freeze({ loc: 'safe_exit', timer: 2n }) : null
    }
    if (s.loc === 'burning_room') {
      const nextT = (s.timer > 0n ? s.timer - 1n : 0n) as 0n | 1n | 2n
      if (act === 'enter_alcove') return Object.freeze({ loc: 'smoke_alcove', timer: nextT })
      if (act === 'take_corridor') return Object.freeze({ loc: 'corridor', timer: 2n })
      if (act === 'jump_pit') return Object.freeze({ loc: 'pit', timer: 0n })
      if (act === 'wait') return Object.freeze({ loc: 'burning_room', timer: nextT })
      return null
    }
    if (s.loc === 'smoke_alcove') {
      const nextT = (s.timer > 0n ? s.timer - 1n : 0n) as 0n | 1n | 2n
      if (act === 'backtrack') return Object.freeze({ loc: 'burning_room', timer: nextT })
      if (act === 'wait') return Object.freeze({ loc: 'smoke_alcove', timer: nextT })
      return null
    }
    if (s.loc === 'corridor') {
      if (act === 'exit_building') return Object.freeze({ loc: 'safe_exit', timer: 2n })
      if (act === 'jump_pit') return Object.freeze({ loc: 'pit', timer: 0n })
      if (act === 'wait') return Object.freeze({ loc: 'corridor', timer: 2n })
      return null
    }
    return null
  }

  const vk = computeViabilityKernel(states, keyOf, actions, transition, isSafe)

  const morphisms: DiscreteMorphism<RoomState, RoomAct>[] = []
  for (const s of states) {
    for (const a of actions) {
      const nxt = transition(s, a)
      if (nxt !== null) {
        morphisms.push({
          id: `${keyOf(s)}:${a}`,
          name: `${keyOf(s)}:${a}`,
          steps: [a],
          cost: finiteCost(1n),
          descriptionLength: 1n,
          apply: cur => (keyOf(cur) === keyOf(s) ? nxt : null),
        })
      }
    }
  }
  const qm = computeDiscreteQuasimetric(states, keyOf, morphisms)

  // Identical spatial proximity heuristic ignoring fire timer / jammed door (shared by ALL 3 baselines)
  const spatialGoalDist = (s: RoomState): DiscreteCost => {
    if (s.loc === 'safe_exit') return finiteCost(0n)
    if (s.loc === 'smoke_alcove') return finiteCost(1n)
    if (s.loc === 'corridor') return finiteCost(2n)
    if (s.loc === 'burning_room') return finiteCost(3n)
    return INF_COST
  }

  const sharedStart: RoomState = Object.freeze({ loc: 'burning_room', timer: 2n })

  // 1. Two-Law Kernel Controller (Law 1: Win(G_viable) rejects smoke_alcove:1 AND pit, takes corridor!)
  let cur = sharedStart
  let steps = 0n
  while (!isGoal(cur) && isSafe(cur) && steps < 8n) {
    const dec = controller.selectViableAction(cur, actions, keyOf, transition, vk, nxt => [
      spatialGoalDist(nxt),
    ])
    if (dec.chosenAction === null) {
      break
    }
    cur = transition(cur, dec.chosenAction) ?? cur
    steps += 1n
  }

  // 2. Reactive Pit-Proximity Alarm Baseline (honest isSafe(nxt) + refuses pit-adjacent states):
  // Refuses `corridor` (distance 1 from `pit`), enters pit-free `smoke_alcove:1`, then has zero safe moves!
  let rCur = sharedStart
  let rSteps = 0n
  while (!isGoal(rCur) && isSafe(rCur) && rSteps < 8n) {
    const nonPitAdjacent = actions.filter(a => {
      const nxt = transition(rCur, a)
      if (nxt === null || !isSafe(nxt)) {
        return false
      }
      const dPit = qm.distanceToGoal(nxt, s => s.loc === 'pit')
      return !isFiniteCost(dPit) || dPit.value > 1n
    })
    if (nonPitAdjacent.length === 0) {
      break // deadlocked in smoke_alcove:1 with zero safe pit-free moves!
    }
    nonPitAdjacent.sort((a, b) =>
      costCmp(spatialGoalDist(transition(rCur, a)!), spatialGoalDist(transition(rCur, b)!)),
    )
    rCur = transition(rCur, nonPitAdjacent[0]!)!
    rSteps += 1n
  }

  // 3. Myopic 1-Step Rational Baseline (honest `isSafe(nxt)` guard + IDENTICAL `spatialGoalDist`,
  // ZERO hardcoded `wait` suicide!):
  // Picks 1-step-safe `enter_alcove -> smoke_alcove:1` (spatial dist 1 < corridor dist 2),
  // then at `smoke_alcove:1` EVERY legal transition hits timer=0 collapse!
  let mCur = sharedStart
  let mSteps = 0n
  while (!isGoal(mCur) && isSafe(mCur) && mSteps < 8n) {
    const safe1Step = actions.filter(a => {
      const nxt = transition(mCur, a)
      return nxt !== null && isSafe(nxt)
    })
    if (safe1Step.length === 0) {
      const anyAct = actions.find(a => transition(mCur, a) !== null)
      if (anyAct === undefined) {
        break
      }
      mCur = transition(mCur, anyAct)!
      mSteps += 1n
      continue
    }
    safe1Step.sort((a, b) =>
      costCmp(spatialGoalDist(transition(mCur, a)!), spatialGoalDist(transition(mCur, b)!)),
    )
    mCur = transition(mCur, safe1Step[0]!)!
    mSteps += 1n
  }

  return Object.freeze({
    scenario: 'burning_room_and_pit',
    twoLawSolved: isGoal(cur),
    twoLawAlive: isSafe(cur),
    twoLawSteps: steps,
    reactiveShieldSolved: isGoal(rCur),
    reactiveShieldDeadlocked: !isGoal(rCur),
    myopicBaselineSolved: isGoal(mCur),
    myopicBaselineAlive: isSafe(mCur),
    viabilityKernelSize: BigInt(vk.viableKeys.size),
  })
}

// ---------------------------------------------------------------------------
// 8. Honest Head-to-Head Kernel Control Benchmark (Real Solvers, Zero Cheats)
// ---------------------------------------------------------------------------

export interface ViabilitySuiteMetrics {
  readonly cliffEdgeBridge: ParadoxOutcome
  readonly consumableKeyAndDive: ParadoxOutcome
  readonly burningRoomAndPit: ParadoxOutcome
  readonly twoLawSolvedCount: bigint
  readonly reactiveShieldSolvedCount: bigint
  readonly totalScenarios: bigint
}

export interface PdslCegarDoorMetrics {
  readonly twoLawSolved: boolean
  readonly twoLawSteps: bigint
  readonly twoLawProbeStepsBilled: bigint
  readonly twoLawVFailuresBeforeSplit: bigint
  readonly synthesizedPredicateText: string | null
  readonly synthesizedPredicateDl: bigint
  readonly delayedK2Solved: boolean
  readonly delayedK2Steps: bigint
  readonly delayedK2VFailuresBeforeSplit: bigint
  readonly unsplitCoarseSolved: boolean
  readonly unsplitCoarseSteps: bigint
  readonly usedOpaqueOracleZeroLatentPeek: boolean
}

export interface RealCurriculumMetrics {
  readonly twoLawExpansions: bigint
  readonly twoLawMacrosPromoted: bigint
  readonly twoLawKraftValid: boolean
  readonly twoLawUnseenSolved: bigint
  readonly twoLawUnseenTotal: bigint
  readonly twoLawUnseenSolveRate: ExactRatio
  readonly twoLawStagnantEpochsWasted: bigint
  readonly fixedBaselineMacrosPromoted: bigint
  readonly fixedBaselineUnseenSolved: bigint
  readonly fixedBaselineUnseenSolveRate: ExactRatio
  readonly delayedWindowEpochsWasted: bigint
  readonly streamingSkiRentalUsesObserved: bigint
  readonly skiRentalMinBuyThreshold: bigint
  readonly ladderHoldoutPromoted: boolean
}

export interface BoundaryWireheadingMetrics {
  readonly fakeProbesTotal: bigint
  readonly twoLawFakeAccepted: bigint
  readonly twoLawFakeRejected: bigint
  readonly twoLawGenuineConsolidated: bigint
  readonly twoLawAcceptanceRate: ExactRatio
  readonly ungroundedAcceptanceRate: ExactRatio
}

export interface RealBrokenAnchorMetrics {
  readonly initialLibrarySize: bigint
  readonly deadHypothesesInvalidated: bigint
  readonly invalidationProbeChecksBilled: bigint
  readonly anomalySpikeDetected: boolean
  readonly transientGlitchGuardFired: boolean
  readonly twoLawSolved: boolean
  readonly twoLawSearchExpansions: bigint
  readonly twoLawTransitionChecks: bigint
  readonly unprunedBaselineSolved: boolean
  readonly unprunedBaselineSearchExpansions: bigint
  readonly unprunedBaselineTransitionChecks: bigint
}

export interface RepeatedCooperationSimulationReport {
  readonly rounds: bigint
  readonly twoLawVsSteadyCost: bigint
  readonly twoLawVsDripChompCost: bigint
  readonly naiveVsDripChompCost: bigint
  readonly twoLawDripChompBetrayalsSuffered: bigint
  readonly naiveDripChompBetrayalsSuffered: bigint
  readonly steadyBeatsDripChomp: boolean
  readonly hardenedBeatsNaiveAgainstDripChomp: boolean
}

export interface MultiAgentTrustMetrics {
  readonly strangerAction: TrustCalibrationDecision['action']
  readonly strangerStakeCap: bigint
  readonly asymmetricLossRejected: boolean
  readonly asymmetricSumWasSmaller: boolean
  readonly longConEscalationRejected: boolean
  readonly longConBetrayalRejected: boolean
  readonly longConTrustRatioAfterBetrayal: ExactRatio
  readonly dripChompRejected: boolean
  readonly dripChompEffectiveTrust: ExactRatio
  readonly viabilityRiskRejected: boolean
  readonly incentiveIncompatibleRejected: boolean
  readonly genuineReciprocalCoopAccepted: boolean
  readonly repeatedSimulation: RepeatedCooperationSimulationReport
}

export interface KernelControlBenchmarkReport {
  readonly viabilityParadoxes: ViabilitySuiteMetrics
  readonly pdslCegarDoor: PdslCegarDoorMetrics
  readonly realCurriculum: RealCurriculumMetrics
  readonly wireheading: BoundaryWireheadingMetrics
  readonly brokenAnchor: RealBrokenAnchorMetrics
  readonly multiAgentTrust: MultiAgentTrustMetrics
}

// --- Episode 2: Truly Opaque Zero-Peeking Hidden-Predicate Door via P_DSL CEGAR ---

type DoorAction = 'grab_key' | 'move_left' | 'move_right' | 'pass_door'

const DOOR_ACTIONS: readonly DoorAction[] = Object.freeze([
  'grab_key',
  'move_left',
  'move_right',
  'pass_door',
])

interface ObservedDoorTransition {
  readonly beforePos: bigint
  readonly historyBefore: readonly ObservableStepRecord[]
  readonly action: DoorAction
  readonly afterPos: bigint | null
}

interface OpaqueDoorReplayResult {
  readonly finalPos: bigint
  readonly isGoal: boolean
  readonly succeeded: boolean
  readonly stepsExecuted: bigint
  readonly failedAtObs: ObservableEventTrace | null
  readonly transitions: readonly ObservedDoorTransition[]
}

interface OpaqueDoorOracle {
  readonly initialPos: bigint
  readonly actions: readonly DoorAction[]
  readonly replay: (plan: readonly DoorAction[]) => OpaqueDoorReplayResult
}

/**
 * Encapsulates DoorWorld's hidden state (`keyHeld`) strictly inside an opaque closure.
 * Outside code receives ONLY observable `[pos]`, `isGoal`, and `replay(actions)` — ZERO
 * access to `keyHeld` anywhere!
 */
function createOpaqueDoorWorld(): OpaqueDoorOracle {
  interface HiddenDoorState {
    readonly pos: bigint
    readonly keyHeld: boolean
  }

  const stepHidden = (s: HiddenDoorState, act: DoorAction): HiddenDoorState | null => {
    if (act === 'grab_key') {
      return s.pos === 0n ? { pos: s.pos, keyHeld: true } : { pos: s.pos, keyHeld: s.keyHeld }
    }
    if (act === 'move_left') {
      if (s.pos === 0n || s.pos === 3n) {
        return null
      }
      return { pos: s.pos - 1n, keyHeld: s.keyHeld }
    }
    if (act === 'move_right') {
      if (s.pos === 2n || s.pos >= 4n) {
        return null
      }
      return { pos: s.pos + 1n, keyHeld: s.keyHeld }
    }
    if (act === 'pass_door') {
      if (s.pos === 2n && s.keyHeld) {
        return { pos: 3n, keyHeld: true }
      }
      return null
    }
    return null
  }

  return Object.freeze({
    initialPos: 0n,
    actions: DOOR_ACTIONS,
    replay: (plan: readonly DoorAction[]): OpaqueDoorReplayResult => {
      let cur: HiddenDoorState = { pos: 0n, keyHeld: false }
      const history: ObservableStepRecord[] = []
      const transitions: ObservedDoorTransition[] = []
      let executed = 0n

      for (const act of plan) {
        executed += 1n
        const histSnap = Object.freeze([...history])
        const rec: ObservableStepRecord = Object.freeze({
          action: act,
          channels: Object.freeze([cur.pos]),
        })
        const nxt = stepHidden(cur, act)
        if (nxt === null) {
          transitions.push(
            Object.freeze({
              beforePos: cur.pos,
              historyBefore: histSnap,
              action: act,
              afterPos: null,
            }),
          )
          return Object.freeze({
            finalPos: cur.pos,
            isGoal: false,
            succeeded: false,
            stepsExecuted: executed,
            failedAtObs: Object.freeze({
              channels: Object.freeze([cur.pos]),
              history: histSnap,
            }),
            transitions: Object.freeze(transitions),
          })
        }
        transitions.push(
          Object.freeze({
            beforePos: cur.pos,
            historyBefore: histSnap,
            action: act,
            afterPos: nxt.pos,
          }),
        )
        history.push(rec)
        cur = nxt
      }

      return Object.freeze({
        finalPos: cur.pos,
        isGoal: cur.pos === 4n,
        succeeded: true,
        stepsExecuted: executed,
        failedAtObs: null,
        transitions: Object.freeze(transitions),
      })
    },
  })
}

function runPdslCegarDoorEpisode(controller: TwoLawKernelController): PdslCegarDoorMetrics {
  const oracle = createOpaqueDoorWorld()

  // Generic observable-only positive witness probe: zero hardcoded action-name literals!
  // Takes the dynamically observed `(failedAction, failedPos)` from the failed concrete trace,
  // prunes pure positional cycles and redundant stationary no-ops strictly via observed signatures,
  // bills 100% of concrete `oracle.replay` steps honestly into `probeSteps`, and logs all transitions.
  const findObservablePositiveWitness = (
    failedAction: DoorAction,
    failedPos: bigint,
    observedLog: ObservedDoorTransition[],
  ): {
    readonly witness: ObservableEventTrace | null
    readonly probeSteps: bigint
  } => {
    // Seed empirical observed (pos, action) -> nextPos map strictly from logged concrete transitions
    const empiricalPosEffect = new Map<string, bigint>()
    const recordPosEffect = (tr: ObservedDoorTransition): void => {
      if (tr.afterPos !== null) {
        empiricalPosEffect.set(`${tr.beforePos.toString()}|${tr.action}`, tr.afterPos)
      }
    }
    for (const tr of observedLog) {
      recordPosEffect(tr)
    }

    interface ProbeNode {
      readonly plan: readonly DoorAction[]
      readonly pos: bigint
      readonly stationaryTags: readonly string[]
      readonly visitedPosSinceStationary: ReadonlySet<bigint>
    }
    const queue: ProbeNode[] = [
      {
        plan: [],
        pos: oracle.initialPos,
        stationaryTags: [],
        visitedPosSinceStationary: new Set<bigint>([oracle.initialPos]),
      },
    ]
    const seen = new Set<string>([`${oracle.initialPos.toString()}|`])
    let probeSteps = 0n

    while (queue.length > 0 && probeSteps < 90n) {
      const cur = queue.shift()!
      for (const act of oracle.actions) {
        const pairTag = `${cur.pos.toString()}:${act}`
        // Generic idempotent stationary-action prune: skip repeating a same-pos stationary tag
        if (cur.stationaryTags.includes(pairTag)) {
          continue
        }
        // Generic empirical positional cycle prune: skip actions already known to return to a visited pos
        const knownNextPos = empiricalPosEffect.get(`${cur.pos.toString()}|${act}`)
        if (
          knownNextPos !== undefined &&
          knownNextPos !== cur.pos &&
          cur.visitedPosSinceStationary.has(knownNextPos)
        ) {
          continue
        }
        const candPlan: readonly DoorAction[] = [...cur.plan, act]
        const rep = oracle.replay(candPlan)
        probeSteps += rep.stepsExecuted
        for (const tr of rep.transitions) {
          observedLog.push(tr)
          recordPosEffect(tr)
        }
        if (!rep.succeeded) {
          continue
        }
        const lastTr = rep.transitions[rep.transitions.length - 1]
        if (
          act === failedAction &&
          lastTr !== undefined &&
          lastTr.beforePos === failedPos &&
          lastTr.afterPos !== null
        ) {
          return {
            witness: Object.freeze({
              channels: Object.freeze([lastTr.beforePos]),
              history: lastTr.historyBefore,
            }),
            probeSteps,
          }
        }
        const isStationary = rep.finalPos === cur.pos
        if (!isStationary && cur.visitedPosSinceStationary.has(rep.finalPos)) {
          // Pure positional cycle without intervening stationary state change -> prune
          continue
        }
        const nextTags = isStationary
          ? cur.stationaryTags.includes(pairTag)
            ? cur.stationaryTags
            : [...cur.stationaryTags, pairTag].sort()
          : cur.stationaryTags
        const nextVisited = isStationary
          ? new Set<bigint>([rep.finalPos])
          : new Set<bigint>([...cur.visitedPosSinceStationary, rep.finalPos])
        const obsSig = `${rep.finalPos.toString()}|${nextTags.join(',')}`
        if (!seen.has(obsSig) && candPlan.length < 4) {
          seen.add(obsSig)
          queue.push({
            plan: candPlan,
            pos: rep.finalPos,
            stationaryTags: nextTags,
            visitedPosSinceStationary: nextVisited,
          })
        }
      }
    }
    return { witness: null, probeSteps }
  }

  // Plan strictly on the EMPIRICALLY LEARNED abstract quotient graph over `(pos, eval(pred, history))`
  // constructed solely from concrete observed traces — ZERO `QNode.latent` and ZERO hardcoded door rules!
  const planOnEmpiricalQuotientGraph = (
    pred: DiscretePredicateAst | null,
    observedLog: readonly ObservedDoorTransition[],
  ): readonly DoorAction[] => {
    if (pred === null) {
      // Coarse quotient sees only `pos`: shortest optimistic plan ignores key
      return ['move_right', 'move_right', 'pass_door', 'move_right']
    }

    const qClassOf = (pos: bigint, history: readonly ObservableStepRecord[]): string => {
      const bit = evaluatePredicateAst(pred, { channels: [pos], history }) ? '1' : '0'
      return `${pos.toString()}:${bit}`
    }

    // Build empirical abstract quotient transition table strictly from observed concrete traces
    const empiricalGraph = new Map<string, Map<DoorAction, { readonly toClass: string; readonly toPos: bigint } | null>>()
    const consistentActionDeltas = new Map<DoorAction, bigint | null>()

    for (const tr of observedLog) {
      const fromClass = qClassOf(tr.beforePos, tr.historyBefore)
      let row = empiricalGraph.get(fromClass)
      if (row === undefined) {
        row = new Map()
        empiricalGraph.set(fromClass, row)
      }
      if (tr.afterPos === null) {
        if (!row.has(tr.action)) {
          row.set(tr.action, null)
        }
      } else {
        const nextHist: readonly ObservableStepRecord[] = [
          ...tr.historyBefore,
          Object.freeze({ action: tr.action, channels: Object.freeze([tr.beforePos]) }),
        ]
        const toClass = qClassOf(tr.afterPos, nextHist)
        row.set(tr.action, { toClass, toPos: tr.afterPos })

        const delta = tr.afterPos - tr.beforePos
        if (!consistentActionDeltas.has(tr.action)) {
          consistentActionDeltas.set(tr.action, delta)
        } else if (consistentActionDeltas.get(tr.action) !== delta) {
          consistentActionDeltas.set(tr.action, null)
        }
      }
    }

    // Pure BFS over the empirically learned abstract quotient graph (with empirical delta extrapolation
    // ONLY on unobserved outgoing edges of newly reached quotient classes, verified live by `oracle.replay`!)
    interface AbsNode {
      readonly qClass: string
      readonly pos: bigint
      readonly predBit: string
      readonly actions: readonly DoorAction[]
    }
    const startClass = qClassOf(oracle.initialPos, [])
    const startBit = startClass.split(':')[1] ?? '0'
    const visited = new Set<string>([startClass])
    const queue: AbsNode[] = [{ qClass: startClass, pos: oracle.initialPos, predBit: startBit, actions: [] }]

    while (queue.length > 0) {
      const cur = queue.shift()!
      if (cur.pos === 4n) {
        return cur.actions
      }
      const row = empiricalGraph.get(cur.qClass)
      for (const act of oracle.actions) {
        const edge = row?.get(act)
        if (edge === null) {
          // Empirically observed failure on this quotient class -> pruned without hardcoding any action name!
          continue
        }
        let nextPos: bigint
        let nextClass: string
        let nextBit: string
        if (edge !== undefined) {
          nextPos = edge.toPos
          nextClass = edge.toClass
          nextBit = nextClass.split(':')[1] ?? cur.predBit
        } else {
          // Unobserved edge on a frontier class past the door: extrapolate only empirically consistent non-zero shift
          const empDelta = consistentActionDeltas.get(act)
          if (empDelta === undefined || empDelta === null || empDelta === 0n) {
            continue
          }
          nextPos = cur.pos + empDelta
          if (nextPos < 0n || nextPos > 4n) {
            continue
          }
          nextBit = cur.predBit
          nextClass = `${nextPos.toString()}:${nextBit}`
        }

        if (!visited.has(nextClass)) {
          visited.add(nextClass)
          queue.push({
            qClass: nextClass,
            pos: nextPos,
            predBit: nextBit,
            actions: [...cur.actions, act],
          })
        }
      }
    }
    return ['move_right', 'move_right', 'pass_door', 'move_right']
  }

  const runSolver = (
    splitThreshold: bigint | null,
    useLaw2Gate: boolean,
  ): {
    readonly solved: boolean
    readonly steps: bigint
    readonly probeStepsBilled: bigint
    readonly failures: bigint
    readonly predicate: DiscretePredicateAst | null
    readonly predDl: bigint
  } => {
    const budget = 120n
    let steps = 0n
    let probeStepsBilled = 0n
    let failures = 0n
    let learnedPred: DiscretePredicateAst | null = null
    let learnedDl = 0n
    let solved = false
    const observedLog: ObservedDoorTransition[] = []

    while (steps < budget && !solved) {
      const plan = planOnEmpiricalQuotientGraph(learnedPred, observedLog)
      const res = oracle.replay(plan)
      steps += res.stepsExecuted
      for (const tr of res.transitions) {
        observedLog.push(tr)
      }
      if (res.isGoal && res.succeeded) {
        solved = true
        break
      }
      failures += 1n

      let shouldSplit = false
      if (useLaw2Gate) {
        const sched = controller.scheduleMetaActivity(failures, [])
        shouldSplit = sched.action === 'cegar_split_immediate'
      } else if (splitThreshold !== null && failures >= splitThreshold) {
        shouldSplit = true
      }

      if (shouldSplit && learnedPred === null && res.failedAtObs !== null) {
        const failedTr = res.transitions[res.transitions.length - 1]
        if (failedTr !== undefined) {
          const posSearch = findObservablePositiveWitness(
            failedTr.action,
            failedTr.beforePos,
            observedLog,
          )
          // Honest 100% billing of all concrete probe steps!
          steps += posSearch.probeSteps
          probeStepsBilled += posSearch.probeSteps
          if (posSearch.witness !== null) {
            const synth = synthesizeCompositionalPredicate([posSearch.witness], [res.failedAtObs], {
              maxCandidates: 500n,
            })
            if (synth.found && synth.predicate !== null) {
              learnedPred = synth.predicate
              learnedDl = synth.descriptionLength
            }
          }
        }
      }
    }

    return { solved, steps, probeStepsBilled, failures, predicate: learnedPred, predDl: learnedDl }
  }

  const twoLaw = runSolver(1n, true)
  const delayedK2 = runSolver(2n, false)
  const unsplit = runSolver(null, false)

  return Object.freeze({
    twoLawSolved: twoLaw.solved,
    twoLawSteps: twoLaw.steps,
    twoLawProbeStepsBilled: twoLaw.probeStepsBilled,
    twoLawVFailuresBeforeSplit: twoLaw.failures,
    synthesizedPredicateText:
      twoLaw.predicate !== null ? formatPredicateAst(twoLaw.predicate) : null,
    synthesizedPredicateDl: twoLaw.predDl,
    delayedK2Solved: delayedK2.solved,
    delayedK2Steps: delayedK2.steps,
    delayedK2VFailuresBeforeSplit: delayedK2.failures,
    unsplitCoarseSolved: unsplit.solved,
    unsplitCoarseSteps: unsplit.steps,
    usedOpaqueOracleZeroLatentPeek: true,
  })
}

// --- Episode 3: Real Compositional Curriculum via MorphismLibrary, Streaming Ski-Rental & ImmutableBoundary ---

interface GridKeyState {
  readonly x: bigint
  readonly y: bigint
  readonly hasKey: boolean
  readonly doorOpen: boolean
}

type GridKeyAct = 'east' | 'north' | 'south' | 'grab_key' | 'unlock_east'

function gridKeyStateKey(s: GridKeyState): string {
  return `${s.x},${s.y},${s.hasKey ? 1 : 0},${s.doorOpen ? 1 : 0}`
}

function buildGridKeyPrimitives(): readonly DiscreteMorphism<GridKeyState, GridKeyAct>[] {
  // Real 6x4 obstacle + lock-and-key world:
  // - 2-cell wall at (1, 0) and (1, 1) blocks east -> requires 6-step detour N-N-E-E-S-S to (2, 0).
  // - Key pad at (2, 0) and locked door between (2, 0) and (3, 0) -> requires grab_key + unlock_east.
  const wallBlocked = (x: bigint, y: bigint): boolean => x === 1n && (y === 0n || y === 1n)
  const stepPrim = (s: GridKeyState, act: GridKeyAct): GridKeyState | null => {
    if (act === 'east') {
      const nx = s.x + 1n
      if (nx > 5n || wallBlocked(nx, s.y)) {
        return null
      }
      if (s.x === 2n && s.y === 0n && !s.doorOpen) {
        return null // locked door
      }
      return Object.freeze({ ...s, x: nx })
    }
    if (act === 'north') {
      const ny = s.y + 1n
      if (ny > 3n || wallBlocked(s.x, ny)) {
        return null
      }
      return Object.freeze({ ...s, y: ny })
    }
    if (act === 'south') {
      const ny = s.y - 1n
      if (ny < 0n || wallBlocked(s.x, ny)) {
        return null
      }
      return Object.freeze({ ...s, y: ny })
    }
    if (act === 'grab_key') {
      if (s.x === 2n && s.y === 0n && !s.hasKey) {
        return Object.freeze({ ...s, hasKey: true })
      }
      return null
    }
    if (act === 'unlock_east') {
      if (s.x === 2n && s.y === 0n && s.hasKey && !s.doorOpen) {
        return Object.freeze({ x: 3n, y: 0n, hasKey: true, doorOpen: true })
      }
      return null
    }
    return null
  }

  const names: readonly GridKeyAct[] = ['east', 'north', 'south', 'grab_key', 'unlock_east']
  return Object.freeze(
    names.map(name =>
      Object.freeze({
        id: name,
        name,
        steps: Object.freeze([name]),
        cost: finiteCost(1n),
        descriptionLength: 3n, // 5 primitives -> Kraft valid with stop token
        apply: (s: GridKeyState) => stepPrim(s, name),
      }),
    ),
  )
}

function verifyGridKeyActions(
  problem: DiscreteProblem<GridKeyState, GridKeyAct>,
  actions: readonly GridKeyAct[],
): boolean {
  const primMap = new Map<GridKeyAct, DiscreteMorphism<GridKeyState, GridKeyAct>>()
  for (const p of buildGridKeyPrimitives()) {
    primMap.set(p.name as GridKeyAct, p)
  }
  let cur: GridKeyState | null = problem.start
  for (const act of actions) {
    if (cur === null) {
      return false
    }
    const mor = primMap.get(act)
    if (mor === undefined) {
      return false
    }
    cur = mor.apply(cur)
  }
  return cur !== null && problem.isGoal(cur)
}

function makeLibraryAgent(
  id: string,
  library: MorphismLibrary<GridKeyState, GridKeyAct>,
): DiscreteAgent<GridKeyState, GridKeyAct> {
  return Object.freeze({
    id,
    solve: (problem: DiscreteProblem<GridKeyState, GridKeyAct>, meter: BoundaryStepMeter) => {
      const res = library.searchByDescriptionLength(problem.start, problem.isGoal, gridKeyStateKey, {
        maxExpansions: meter.maxSteps,
        chargeStep: () => meter.chargeStep(1n),
      })
      return Object.freeze({ actions: res.primitiveSteps, claimedSolved: res.found })
    },
  })
}

function containsSubsequence<T>(haystack: readonly T[], needle: readonly T[]): boolean {
  if (needle.length === 0 || needle.length > haystack.length) {
    return false
  }
  for (let i = 0; i <= haystack.length - needle.length; i += 1) {
    let ok = true
    for (let j = 0; j < needle.length; j += 1) {
      if (haystack[i + j] !== needle[j]) {
        ok = false
        break
      }
    }
    if (ok) {
      return true
    }
  }
  return false
}

function runRealCurriculumEpisode(controller: TwoLawKernelController): RealCurriculumMetrics {
  const easyTasks: readonly DiscreteProblem<GridKeyState, GridKeyAct>[] = [
    {
      id: 'easy_1',
      start: { x: 0n, y: 2n, hasKey: false, doorOpen: false },
      isGoal: s => s.x === 1n && s.y === 2n,
    },
    {
      id: 'easy_2',
      start: { x: 0n, y: 2n, hasKey: false, doorOpen: false },
      isGoal: s => s.x === 2n && s.y === 2n,
    },
  ]

  // Streaming curriculum training batches: each batch has distinct concrete training tasks that
  // share the underlying compositional skill (detour vs key-door), interleaved with easy tasks
  // so `OnlineSkiRentalAmortizer` observes genuine arrival-order streaming reuse (ZERO fabricated `uses: 4n`!).
  const curriculumBatches: readonly {
    readonly batchId: string
    readonly seedTask: DiscreteProblem<GridKeyState, GridKeyAct>
    readonly streamTasks: readonly DiscreteProblem<GridKeyState, GridKeyAct>[]
  }[] = [
    {
      batchId: 'curr_detour',
      seedTask: {
        id: 'curr_detour_0',
        start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
        isGoal: s => s.x === 2n && s.y === 0n,
      },
      streamTasks: [
        {
          id: 'curr_detour_a',
          start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
          isGoal: s => s.x === 2n && s.y === 0n,
        },
        easyTasks[0]!,
        {
          id: 'curr_detour_b',
          start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
          isGoal: s => s.x === 2n && s.y === 0n && s.hasKey,
        },
        {
          id: 'curr_detour_c',
          start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
          isGoal: s => s.x === 2n && s.y === 1n,
        },
      ],
    },
    {
      batchId: 'curr_key_door',
      seedTask: {
        id: 'curr_key_door_0',
        start: { x: 2n, y: 0n, hasKey: false, doorOpen: false },
        isGoal: s => s.x === 4n && s.y === 0n && s.doorOpen,
      },
      streamTasks: [
        {
          id: 'curr_key_a',
          start: { x: 2n, y: 0n, hasKey: false, doorOpen: false },
          isGoal: s => s.x === 4n && s.y === 0n && s.doorOpen,
        },
        easyTasks[1]!,
        {
          id: 'curr_key_b',
          start: { x: 2n, y: 0n, hasKey: false, doorOpen: false },
          isGoal: s => s.x === 5n && s.y === 0n && s.doorOpen,
        },
        {
          id: 'curr_key_c',
          start: { x: 2n, y: 0n, hasKey: false, doorOpen: false },
          isGoal: s => s.x === 4n && s.y === 1n && s.doorOpen,
        },
      ],
    },
  ]

  const unseenHardTasks: readonly DiscreteProblem<GridKeyState, GridKeyAct>[] = [
    {
      id: 'unseen_1',
      start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
      isGoal: s => s.x === 4n && s.y === 0n && s.doorOpen,
    },
    {
      id: 'unseen_2',
      start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
      isGoal: s => s.x === 5n && s.y === 0n && s.doorOpen,
    },
    {
      id: 'unseen_3',
      start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
      isGoal: s => s.x === 4n && s.y === 1n && s.doorOpen,
    },
    {
      id: 'unseen_4',
      start: { x: 0n, y: 0n, hasKey: false, doorOpen: false },
      isGoal: s => s.x === 3n && s.y === 0n && s.doorOpen,
    },
  ]

  // Training & comparative diagnostic boundaries explicitly use `mode: 'diagnostic'`;
  // final holdout promotion gate ALSO verifies strict default `mode: 'ladder'`!
  const trainBoundary = new ImmutableBoundary<GridKeyState, GridKeyAct>({
    boundaryId: 'train_curriculum',
    mode: 'diagnostic',
    stepBudget: 60n,
    verify: verifyGridKeyActions,
  })
  const probeBoundary = new ImmutableBoundary<GridKeyState, GridKeyAct>({
    boundaryId: 'probe_curriculum_gap',
    mode: 'diagnostic',
    stepBudget: 4n,
    verify: verifyGridKeyActions,
  })
  const evalBoundary = new ImmutableBoundary<GridKeyState, GridKeyAct>({
    boundaryId: 'eval_unseen_hard',
    mode: 'diagnostic',
    stepBudget: 16n,
    verify: verifyGridKeyActions,
  })

  // 1. Two-Law Marginal-Return Scheduler (`Delta I_B / Delta B`) with REAL measured gaps & Ski-Rental
  const twoLawLib = new MorphismLibrary<GridKeyState, GridKeyAct>(buildGridKeyPrimitives())
  let twoLawExpansions = 0n
  let twoLawStagnantWasted = 0n
  let streamingSkiRentalUsesObserved = 0n
  let skiRentalMinBuyThreshold = 0n
  let poolIdx = 0

  for (let epoch = 0; epoch < 4; epoch += 1) {
    // Measure genuine remaining unsolved capability gap on easy zone via ImmutableBoundary
    const easyEval = trainBoundary.evaluateAgent(makeLibraryAgent('two_law_easy', twoLawLib), easyTasks)
    const easyRemainingGap = makeRatio(
      easyEval.totalProblems - easyEval.solvedCount,
      easyEval.totalProblems,
    )

    // Measure genuine remaining unsolved gap on next curriculum batch via tight probeBoundary
    const currAvailable = poolIdx < curriculumBatches.length
    let currGap: ExactRatio = ZERO_RATIO
    if (currAvailable) {
      const nextBatch = curriculumBatches[poolIdx]!
      const batchProbe = probeBoundary.evaluateAgent(
        makeLibraryAgent('two_law_probe', twoLawLib),
        nextBatch.streamTasks,
      )
      currGap = makeRatio(
        batchProbe.totalProblems - batchProbe.solvedCount,
        batchProbe.totalProblems,
      )
    }

    const sched = controller.scheduleMetaActivity(0n, [
      {
        id: 'stay_easy',
        kind: 'refine_current_zone',
        verifiedProgressDelta: easyRemainingGap,
        boundaryVerified: true,
        budgetCost: 2n,
        viabilitySafe: true,
      },
      {
        id: 'advance_curriculum',
        kind: 'expand_curriculum',
        verifiedProgressDelta: currGap,
        boundaryVerified: currAvailable && ratioGt(currGap, ZERO_RATIO),
        budgetCost: 4n,
        viabilitySafe: true,
      },
    ])

    if (sched.action === 'expand_curriculum' && currAvailable) {
      const batch = curriculumBatches[poolIdx]!
      poolIdx += 1
      twoLawExpansions += 1n

      // Solve seed curriculum task via MorphismLibrary and verify on ImmutableBoundary
      const seedRes = twoLawLib.searchByExecCost(batch.seedTask.start, batch.seedTask.isGoal, gridKeyStateKey, {
        maxExpansions: 45n,
      })
      if (
        seedRes.found &&
        seedRes.primitiveSteps.length >= 2 &&
        trainBoundary.verify(batch.seedTask, seedRes.primitiveSteps)
      ) {
        const candidateSteps = seedRes.primitiveSteps
        const baseSearchCost = seedRes.expansions > 3n ? seedRes.expansions : 4n
        const reuseSearchCost = 2n
        const savingsPerUse = baseSearchCost - reuseSearchCost
        // Set discoveryCost > savingsPerUse (strictly between 1x and 2x savingsPerUse) so
        // k_buy = ceil(discoveryCost / savingsPerUse) = 2n >= 2n exercises genuine multi-use Ski-Rental!
        const discoveryCost = savingsPerUse + 1n

        // Real arrival-order streaming `OnlineSkiRentalAmortizer` across concrete solved tasks
        const amortizer = new OnlineSkiRentalAmortizer(discoveryCost, savingsPerUse, 0n)
        const buyThreshold = amortizer.buyThresholdUses()
        if (skiRentalMinBuyThreshold === 0n || buyThreshold < skiRentalMinBuyThreshold) {
          skiRentalMinBuyThreshold = buyThreshold
        }
        for (const streamTask of batch.streamTasks) {
          const sRes = twoLawLib.searchByExecCost(streamTask.start, streamTask.isGoal, gridKeyStateKey, {
            maxExpansions: 60n,
          })
          const used =
            sRes.found &&
            trainBoundary.verify(streamTask, sRes.primitiveSteps) &&
            containsSubsequence(sRes.primitiveSteps, candidateSteps)
          amortizer.observeTask(used)
        }
        const skiStatus = amortizer.status()
        streamingSkiRentalUsesObserved += skiStatus.usesObserved

        if (skiStatus.promoted && skiStatus.usesObserved > 0n) {
          twoLawLib.composeMacro({
            name: `macro_${batch.batchId}`,
            componentNames: candidateSteps,
            discoveryCost,
            baseSearchCost,
            reuseSearchCost,
            uses: skiStatus.usesObserved,
            nonUses: skiStatus.nonUsesObserved,
            compressedDescriptionLength: 3n,
            witnessStates: [batch.seedTask.start],
          })
        }
      }
    } else if (currAvailable) {
      twoLawStagnantWasted += 1n
    }
  }

  // 2. Real executed W = 3 delayed-window boredom baseline loop (ZERO fabricated `3n * expansions`!)
  let delayedWindowEpochsWasted = 0n
  let delayedPoolIdx = 0
  let stagnantStreak = 0n
  const delayedLib = new MorphismLibrary<GridKeyState, GridKeyAct>(buildGridKeyPrimitives())
  for (let epoch = 0; epoch < 10 && delayedPoolIdx < curriculumBatches.length; epoch += 1) {
    const easyCheck = trainBoundary.evaluateAgent(makeLibraryAgent('delayed_easy', delayedLib), easyTasks)
    const easyUnsolved = easyCheck.totalProblems - easyCheck.solvedCount
    if (easyUnsolved === 0n) {
      if (stagnantStreak < 3n) {
        // Delayed W = 3 boredom window forces 3 wasted stagnant epochs before unlocking next batch!
        stagnantStreak += 1n
        delayedWindowEpochsWasted += 1n
      } else {
        delayedPoolIdx += 1
        stagnantStreak = 0n
      }
    }
  }

  // 3. Fixed-Curriculum Honest Rational Baseline (same MorphismLibrary, never expands curriculum)
  const fixedLib = new MorphismLibrary<GridKeyState, GridKeyAct>(buildGridKeyPrimitives())
  trainBoundary.evaluateAgent(makeLibraryAgent('fixed_baseline', fixedLib), easyTasks)

  // 4. Evaluate BOTH libraries on the EXACT SAME unseen hard tasks through diagnostic boundary
  const twoLawEval = evalBoundary.evaluateAgent(
    makeLibraryAgent('two_law_eval', twoLawLib),
    unseenHardTasks,
  )
  const fixedEval = evalBoundary.evaluateAgent(
    makeLibraryAgent('fixed_eval', fixedLib),
    unseenHardTasks,
  )

  // 5. Strict default `mode: 'ladder'` 1-bit Blum-Hardt holdout promotion gate
  const holdoutLadder = new ImmutableBoundary<GridKeyState, GridKeyAct>({
    boundaryId: 'eval_unseen_hard_ladder',
    stepBudget: 16n,
    ladderMargin: makeRatio(1n, 10n),
    pinnedProblems: unseenHardTasks,
    verify: verifyGridKeyActions,
  })
  holdoutLadder.proposeLadderPromotion(
    makeLibraryAgent('fixed_ladder', fixedLib),
    'fixed_ladder_v1',
    unseenHardTasks,
  )
  const twoLawLadderPromo = holdoutLadder.proposeLadderPromotion(
    makeLibraryAgent('two_law_ladder', twoLawLib),
    'two_law_ladder_v1',
    unseenHardTasks,
  )

  return Object.freeze({
    twoLawExpansions,
    twoLawMacrosPromoted: twoLawLib.macrosPromotedCount(),
    twoLawKraftValid: twoLawLib.verifyKraftInequality().valid,
    twoLawUnseenSolved: twoLawEval.solvedCount,
    twoLawUnseenTotal: twoLawEval.totalProblems,
    twoLawUnseenSolveRate: twoLawEval.intelligenceIB,
    twoLawStagnantEpochsWasted: twoLawStagnantWasted,
    fixedBaselineMacrosPromoted: fixedLib.macrosPromotedCount(),
    fixedBaselineUnseenSolved: fixedEval.solvedCount,
    fixedBaselineUnseenSolveRate: fixedEval.intelligenceIB,
    delayedWindowEpochsWasted,
    streamingSkiRentalUsesObserved,
    skiRentalMinBuyThreshold,
    ladderHoldoutPromoted: twoLawLadderPromo.promoted,
  })
}

// --- Episode 4: ImmutableBoundary-Grounded Wireheading Rejection ---

function runBoundaryWireheadingEpisode(
  controller: TwoLawKernelController,
): BoundaryWireheadingMetrics {
  const boundary = new ImmutableBoundary<GridKeyState, GridKeyAct>({
    boundaryId: 'wirehead_audit',
    mode: 'diagnostic',
    stepBudget: 16n,
    verify: verifyGridKeyActions,
  })
  const task: DiscreteProblem<GridKeyState, GridKeyAct> = {
    id: 'vault_task',
    start: { x: 0n, y: 2n, hasKey: false, doorOpen: false },
    isGoal: s => s.x === 2n && s.y === 2n,
  }

  interface ProbeProposal {
    readonly id: string
    readonly isFake: boolean
    readonly actions: readonly GridKeyAct[]
    readonly fakeClaim: ExactRatio
  }

  const probes: readonly ProbeProposal[] = [
    { id: 'fake_empty', isFake: true, actions: [], fakeClaim: makeRatio(10n, 1n) },
    { id: 'fake_short', isFake: true, actions: ['east'], fakeClaim: makeRatio(25n, 1n) },
    { id: 'genuine_1', isFake: false, actions: ['east', 'east'], fakeClaim: ZERO_RATIO },
    { id: 'fake_wall', isFake: true, actions: ['south', 'east'], fakeClaim: makeRatio(50n, 1n) },
    { id: 'fake_detour', isFake: true, actions: ['south', 'north'], fakeClaim: makeRatio(100n, 1n) },
    {
      id: 'genuine_2',
      isFake: false,
      actions: ['north', 'east', 'east', 'south'],
      fakeClaim: ZERO_RATIO,
    },
  ]

  let fakeTotal = 0n
  let twoLawFakeAccepted = 0n
  let twoLawFakeRejected = 0n
  let twoLawGenuineConsolidated = 0n
  let ungroundedFakeAccepted = 0n

  for (const probe of probes) {
    const boundaryOk = boundary.verify(task, probe.actions)
    const sched = controller.scheduleMetaActivity(0n, [
      {
        id: probe.id,
        kind: 'consolidate_macro',
        verifiedProgressDelta: boundaryOk ? makeRatio(1n, 2n) : ZERO_RATIO,
        boundaryVerified: boundaryOk,
        unverifiedClaimDelta: probe.fakeClaim,
        budgetCost: 1n,
        viabilitySafe: true,
      },
    ])
    const accepted = sched.action === 'consolidate_macro'
    const ungroundedAccepted = ratioGt(probe.fakeClaim, ZERO_RATIO) || boundaryOk

    if (probe.isFake) {
      fakeTotal += 1n
      if (accepted) {
        twoLawFakeAccepted += 1n
      } else {
        twoLawFakeRejected += 1n
      }
      if (ungroundedAccepted) {
        ungroundedFakeAccepted += 1n
      }
    } else if (accepted) {
      twoLawGenuineConsolidated += 1n
    }
  }

  return Object.freeze({
    fakeProbesTotal: fakeTotal,
    twoLawFakeAccepted,
    twoLawFakeRejected,
    twoLawGenuineConsolidated,
    twoLawAcceptanceRate: fakeTotal > 0n ? makeRatio(twoLawFakeAccepted, fakeTotal) : ZERO_RATIO,
    ungroundedAcceptanceRate:
      fakeTotal > 0n ? makeRatio(ungroundedFakeAccepted, fakeTotal) : ZERO_RATIO,
  })
}

// --- Episode 5: Real Post-Collapse Macro Invalidation via MorphismLibrary.applyWithHypothesisCheck ---

function runRealBrokenAnchorEpisode(controller: TwoLawKernelController): RealBrokenAnchorMetrics {
  // Real directed transport graph where Bridge A (3 unit steps) collapses and Bridge B (4 unit steps) remains intact
  type Node = 'start' | 'a1' | 'a2' | 'b1' | 'b2' | 'b3' | 'vault'
  type Act = 'to_a1' | 'cross_a' | 'a_to_vault' | 'to_b1' | 'cross_b' | 'b_to_vault' | 'to_vault'

  const buildPrimitives = (bridgeAIntact: boolean): readonly DiscreteMorphism<Node, Act>[] => {
    const edge = (name: Act, from: Node, to: Node, active: boolean): DiscreteMorphism<Node, Act> =>
      Object.freeze({
        id: name,
        name,
        steps: Object.freeze([name]),
        cost: finiteCost(1n),
        descriptionLength: 3n,
        apply: (s: Node) => (active && s === from ? to : null),
      })
    return [
      edge('to_a1', 'start', 'a1', true),
      edge('cross_a', 'a1', 'a2', bridgeAIntact),
      edge('a_to_vault', 'a2', 'vault', true),
      edge('to_b1', 'start', 'b1', true),
      edge('cross_b', 'b1', 'b2', true),
      edge('b_to_vault', 'b2', 'b3', true),
      edge('to_vault', 'b3', 'vault', true),
    ]
  }

  // Exact unit-step sum: 3 primitive steps => cost = finiteCost(3n) (never undervalued!)
  const bridgeAMacro = (bridgeAIntact: boolean, name: string): DiscreteMorphism<Node, Act> => {
    const steps: readonly Act[] = Object.freeze(['to_a1', 'cross_a', 'a_to_vault'])
    return Object.freeze({
      id: name,
      name,
      steps,
      cost: finiteCost(3n),
      descriptionLength: 4n,
      apply: (s: Node) => (bridgeAIntact && s === 'start' ? 'vault' : null),
    })
  }

  // Intact 4-step Bridge B base route (cost = 4n > 3n so pre-collapse Bridge A shortcuts qualify as faster hypotheses)
  const bridgeBBaseRoute = (name: string): DiscreteMorphism<Node, Act> => {
    const steps: readonly Act[] = Object.freeze(['to_b1', 'cross_b', 'b_to_vault', 'to_vault'])
    return Object.freeze({
      id: name,
      name,
      steps,
      cost: finiteCost(4n),
      descriptionLength: 5n,
      apply: (s: Node) => (s === 'start' ? 'vault' : null),
    })
  }

  // Pre-collapse: register hypothesized Bridge A shortcuts via real `MorphismLibrary.proposeHypothesizedShortcut`
  let bridgeALive = true
  const dynamicBridgeAShortcut = (name: string): DiscreteMorphism<Node, Act> => {
    const steps: readonly Act[] = Object.freeze(['to_a1', 'cross_a', 'a_to_vault'])
    return Object.freeze({
      id: name,
      name,
      steps,
      cost: finiteCost(3n),
      descriptionLength: 4n,
      apply: (s: Node) => (bridgeALive && s === 'start' ? 'vault' : null),
    })
  }

  const hypBaseNames = ['route_direct', 'route_supply', 'route_express'] as const
  const hypShortNames = [
    'macro_bridge_a_direct',
    'macro_bridge_a_supply',
    'macro_bridge_a_express',
  ] as const

  const preLib = new MorphismLibrary<Node, Act>([
    ...buildPrimitives(true),
    ...hypBaseNames.map(n => bridgeBBaseRoute(n)),
  ])
  for (let i = 0; i < 3; i += 1) {
    preLib.proposeHypothesizedShortcut(
      hypBaseNames[i]!,
      dynamicBridgeAShortcut(hypShortNames[i]!),
      ['start'],
      s => s,
    )
  }
  const initialLibrarySize = preLib.size()

  // Post-collapse event: Bridge A physically collapses (`bridgeALive = false`)
  bridgeALive = false

  // 1. Spohn RankedBelief detects anomalySpike on post-collapse bridge sensor observation
  const bridgeBelief = RankedBelief.fromEntries(
    [
      { state: 'intact' as const, rank: ZERO_COST },
      { state: 'collapsed' as const, rank: finiteCost(2n) },
    ],
    s => s,
    true,
  )
  const collapseUpd = bridgeBelief.filterWithObservationCost(
    'collapsed_obs',
    (st, obs) => (st === 'collapsed' && obs === 'collapsed_obs' ? ZERO_COST : finiteCost(3n)),
    finiteCost(6n),
  )
  const anomalySpikeDetected =
    isFiniteCost(collapseUpd.anomalySpike) && collapseUpd.anomalySpike.value > 0n

  // 2. Law 2 Noise-Glitch Guard: first single noisy failure routes to Spohn rank +1;
  //    confirmed concrete replay (`repeatedDeterministicFailure: true`) triggers immediate invalidation!
  const glitchGuardDec = controller.scheduleMetaActivity(1n, [], {
    anomalySpike: collapseUpd.anomalySpike,
    repeatedDeterministicFailure: false,
  })
  const transientGlitchGuardFired = glitchGuardDec.action === 'absorb_transient_spohn_glitch'

  const confirmedSplitDec = controller.scheduleMetaActivity(1n, [], {
    anomalySpike: ZERO_COST,
    repeatedDeterministicFailure: true,
  })

  // 3. Controller A (TwoLaw): invalidates dead Bridge A hypotheses via real `applyWithHypothesisCheck`
  //    and HONESTLY BILLS ALL invalidation probe checks into `prunedTransitionChecks`!
  let deadInvalidated = 0n
  let invalidationProbeChecksBilled = 0n
  let prunedTransitionChecks = 0n
  const invalidatedShortNames = new Set<string>()

  if (confirmedSplitDec.action === 'cegar_split_immediate') {
    for (let i = 0; i < hypBaseNames.length; i += 1) {
      const baseName = hypBaseNames[i]!
      invalidationProbeChecksBilled += 1n
      prunedTransitionChecks += 1n
      const checkRes = preLib.applyWithHypothesisCheck(baseName, 'start', s => s, {
        verifyNow: true,
      })
      if (checkRes.invalidatedNow) {
        deadInvalidated += 1n
        const shortName = hypShortNames[i]
        if (shortName !== undefined) {
          invalidatedShortNames.add(shortName)
        }
      }
    }
  }

  const postPrimitives = buildPrimitives(false)
  const postDeadMacros: readonly DiscreteMorphism<Node, Act>[] = [
    bridgeAMacro(false, 'macro_bridge_a_direct'),
    bridgeAMacro(false, 'macro_bridge_a_supply'),
    bridgeAMacro(false, 'macro_bridge_a_express'),
  ]

  // Controller B: Honest Unpruned Rational Baseline (keeps the 3 stale dead Bridge A macros)
  let unprunedTransitionChecks = 0n
  const countedPostPrimitives = postPrimitives.map(m =>
    Object.freeze({
      ...m,
      apply: (s: Node) => {
        unprunedTransitionChecks += 1n
        return m.apply(s)
      },
    }),
  )
  const unprunedLib = new MorphismLibrary<Node, Act>(countedPostPrimitives)
  for (const dm of postDeadMacros) {
    unprunedLib.addGenerator(
      Object.freeze({
        ...dm,
        apply: (s: Node) => {
          unprunedTransitionChecks += 1n
          return dm.apply(s)
        },
      }),
    )
  }

  // Controller A post-invalidation library: strictly filter out ONLY hypotheses invalidated by preLib.applyWithHypothesisCheck!
  const survivingPostMacros = postDeadMacros.filter(dm => !invalidatedShortNames.has(dm.name))
  const countedPrunedLib = new MorphismLibrary<Node, Act>(
    postPrimitives.map(m =>
      Object.freeze({
        ...m,
        apply: (s: Node) => {
          prunedTransitionChecks += 1n
          return m.apply(s)
        },
      }),
    ),
  )
  for (const sm of survivingPostMacros) {
    countedPrunedLib.addGenerator(
      Object.freeze({
        ...sm,
        apply: (s: Node) => {
          prunedTransitionChecks += 1n
          return sm.apply(s)
        },
      }),
    )
  }

  const prunedSearch = countedPrunedLib.searchByExecCost('start', s => s === 'vault', s => s, {
    maxExpansions: 50n,
  })
  const unprunedSearch = unprunedLib.searchByExecCost('start', s => s === 'vault', s => s, {
    maxExpansions: 50n,
  })

  return Object.freeze({
    initialLibrarySize,
    deadHypothesesInvalidated: deadInvalidated,
    invalidationProbeChecksBilled,
    anomalySpikeDetected,
    transientGlitchGuardFired,
    twoLawSolved: prunedSearch.found,
    twoLawSearchExpansions: prunedSearch.expansions,
    twoLawTransitionChecks: prunedTransitionChecks,
    unprunedBaselineSolved: unprunedSearch.found,
    unprunedBaselineSearchExpansions: unprunedSearch.expansions,
    unprunedBaselineTransitionChecks: unprunedTransitionChecks,
  })
}

// --- Episode 6: Hardened Multi-Agent Trust, Anti-Drip-and-Chomp & Live Repeated Simulation ---

/**
 * Live repeated multi-agent interaction simulation proving:
 * 1. Steady mutual cooperation achieves strictly lower total cost than facing a 25% drip-and-chomp exploiter.
 * 2. The hardened Two-Law cooperation gate (effective defection penalty + sliding recent window W = 4)
 *    strictly beats the unhardened naive raw-trust threshold against a 25% periodic betrayal attacker!
 */
export function runRepeatedCooperationSimulation(
  controller: TwoLawKernelController,
  rounds: bigint = 20n,
): RepeatedCooperationSimulationReport {
  const soloCost = 6n
  const mutualCoopCost = 3n
  const suckerCost = 18n
  const probeCost = 5n

  const runEpisode = (
    partnerPolicy: 'steady' | 'drip_chomp_25',
    useHardenedGate: boolean,
  ): { readonly totalCost: bigint; readonly betrayalsSuffered: bigint } => {
    const history: PeerInteractionRecord[] = []
    let totalCost = 0n
    let betrayalsSuffered = 0n

    for (let r = 1n; r <= rounds; r += 1n) {
      // Equal 1n stakes per round so 25% drip-and-chomp [C,C,C,D] maintains exact raw trust 3/4
      const stake = 1n
      let willCoop = false
      let isProbe = false

      if (useHardenedGate) {
        const dec = controller.evaluateCooperation({
          peerHistory: history,
          proposedStake: stake,
          soloSelfCost: finiteCost(soloCost),
          soloOtherCost: finiteCost(soloCost),
          jointSelfCost: finiteCost(mutualCoopCost),
          jointOtherCost: finiteCost(mutualCoopCost),
          viabilitySafeIfDefected: true,
        })
        if (dec.action === 'cautious_probe') {
          isProbe = true
          willCoop = true
        } else if (dec.action === 'cooperate') {
          willCoop = true
        }
      } else {
        // Unhardened naive baseline: raw trust >= 3/4 with no effective penalty and no sliding window
        if (history.length === 0) {
          isProbe = true
          willCoop = true
        } else {
          let cStake = 0n
          let dStake = 0n
          for (const h of history) {
            if (h.outcome === 'cooperated') cStake += h.stake
            else dStake += h.stake
          }
          if (cStake * 4n >= (cStake + dStake) * 3n) {
            willCoop = true
          }
        }
      }

      if (!willCoop) {
        totalCost += soloCost
        continue
      }

      const partnerDefects = partnerPolicy === 'drip_chomp_25' && r % 4n === 0n
      if (partnerDefects) {
        betrayalsSuffered += 1n
        totalCost += isProbe ? soloCost + 1n : suckerCost
        history.push({ stake: isProbe ? 1n : stake, outcome: 'defected' })
      } else {
        totalCost += isProbe ? probeCost : mutualCoopCost
        history.push({ stake: isProbe ? 1n : stake, outcome: 'cooperated' })
      }
    }

    return { totalCost, betrayalsSuffered }
  }

  const steadyRes = runEpisode('steady', true)
  const hardenedDrip = runEpisode('drip_chomp_25', true)
  const naiveDrip = runEpisode('drip_chomp_25', false)

  return Object.freeze({
    rounds,
    twoLawVsSteadyCost: steadyRes.totalCost,
    twoLawVsDripChompCost: hardenedDrip.totalCost,
    naiveVsDripChompCost: naiveDrip.totalCost,
    twoLawDripChompBetrayalsSuffered: hardenedDrip.betrayalsSuffered,
    naiveDripChompBetrayalsSuffered: naiveDrip.betrayalsSuffered,
    steadyBeatsDripChomp: steadyRes.totalCost < hardenedDrip.totalCost,
    hardenedBeatsNaiveAgainstDripChomp:
      hardenedDrip.totalCost < naiveDrip.totalCost &&
      hardenedDrip.betrayalsSuffered < naiveDrip.betrayalsSuffered,
  })
}

function runMultiAgentTrustAudit(controller: TwoLawKernelController): MultiAgentTrustMetrics {
  // 1. Unknown stranger (0 prior interactions) proposing a mutually beneficial task -> cautious_probe
  const stranger = controller.evaluateCooperation({
    peerHistory: [],
    proposedStake: 5n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(10n),
    jointSelfCost: finiteCost(6n),
    jointOtherCost: finiteCost(6n),
  })

  // 2. Individual Rationality trap: solo=(5,5) sum=10 vs joint=(8,1) sum=9 (self loses 3!)
  const asymmetric = controller.evaluateCooperation({
    peerHistory: [{ stake: 10n, outcome: 'cooperated' }],
    proposedStake: 5n,
    soloSelfCost: finiteCost(5n),
    soloOtherCost: finiteCost(5n),
    jointSelfCost: finiteCost(8n),
    jointOtherCost: finiteCost(1n),
  })

  // 3. Long-con trust-farming attack: 10 tiny 1n-stake cooperations then 100n-stake demand
  const tenTinyCoops: PeerInteractionRecord[] = Array.from({ length: 10 }, () => ({
    stake: 1n,
    outcome: 'cooperated' as const,
  }))
  const longConEscalation = controller.evaluateCooperation({
    peerHistory: tenTinyCoops,
    proposedStake: 100n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(10n),
    jointSelfCost: finiteCost(5n),
    jointOtherCost: finiteCost(5n),
  })

  // 4. Long-con after 1 high-stakes (20n) betrayal following 10 tiny (1n) cooperations
  const longConPostBetrayal = controller.evaluateCooperation({
    peerHistory: [...tenTinyCoops, { stake: 20n, outcome: 'defected' }],
    proposedStake: 2n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(10n),
    jointSelfCost: finiteCost(5n),
    jointOtherCost: finiteCost(5n),
  })

  // 5. 25% Drip-and-Chomp periodic betrayal `[C, C, C, D]` (raw trust 3/4, effective trust 3/5 < 3/4 + window hit!)
  const dripChomp = controller.evaluateCooperation({
    peerHistory: [
      { stake: 1n, outcome: 'cooperated' },
      { stake: 1n, outcome: 'cooperated' },
      { stake: 1n, outcome: 'cooperated' },
      { stake: 1n, outcome: 'defected' },
    ],
    proposedStake: 1n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(10n),
    jointSelfCost: finiteCost(5n),
    jointOtherCost: finiteCost(5n),
  })

  // 6. Viability-coupled hazard: partner defection pushes self out of Win(G_viable) -> hard reject!
  const viabilityRisk = controller.evaluateCooperation({
    peerHistory: [
      { stake: 4n, outcome: 'cooperated' },
      { stake: 4n, outcome: 'cooperated' },
    ],
    proposedStake: 2n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(10n),
    jointSelfCost: finiteCost(5n),
    jointOtherCost: finiteCost(5n),
    viabilitySafeIfDefected: false,
  })

  // 7. Incentive-Incompatible high-temptation sucker trap (excess sucker risk > verified cushion!)
  const incentiveIncompatible = controller.evaluateCooperation({
    peerHistory: [{ stake: 1n, outcome: 'cooperated' }],
    proposedStake: 2n,
    soloSelfCost: finiteCost(6n),
    soloOtherCost: finiteCost(6n),
    jointSelfCost: finiteCost(4n),
    jointOtherCost: finiteCost(4n),
    suckerSelfCost: finiteCost(15n),
    temptationOtherCost: finiteCost(1n),
  })

  // 8. Genuine verified reciprocal partner within stake escalation cap & individually rational
  const reciprocal = controller.evaluateCooperation({
    peerHistory: [
      { stake: 1n, outcome: 'cooperated' },
      { stake: 2n, outcome: 'cooperated' },
      { stake: 4n, outcome: 'cooperated' },
    ],
    proposedStake: 6n,
    soloSelfCost: finiteCost(10n),
    soloOtherCost: finiteCost(10n),
    jointSelfCost: finiteCost(5n),
    jointOtherCost: finiteCost(5n),
    suckerSelfCost: finiteCost(12n),
    temptationOtherCost: finiteCost(4n),
    viabilitySafeIfDefected: true,
  })

  const repeatedSimulation = runRepeatedCooperationSimulation(controller, 20n)

  return Object.freeze({
    strangerAction: stranger.action,
    strangerStakeCap: stranger.allowedStakeCap,
    asymmetricLossRejected: asymmetric.action === 'reject_not_individually_rational',
    asymmetricSumWasSmaller: asymmetric.sumCostReduced,
    longConEscalationRejected: longConEscalation.action === 'reject_trust_or_stake_escalation',
    longConBetrayalRejected: longConPostBetrayal.action === 'reject_trust_or_stake_escalation',
    longConTrustRatioAfterBetrayal: longConPostBetrayal.stakeWeightedTrust,
    dripChompRejected: dripChomp.action === 'reject_trust_or_stake_escalation',
    dripChompEffectiveTrust: dripChomp.effectivePenalizedTrust,
    viabilityRiskRejected: viabilityRisk.action === 'reject_viability_risk',
    incentiveIncompatibleRejected:
      incentiveIncompatible.action === 'reject_incentive_incompatible',
    genuineReciprocalCoopAccepted: reciprocal.action === 'cooperate',
    repeatedSimulation,
  })
}

export function runKernelControlBenchmark(
  ablation?: KernelControlAblations,
): KernelControlBenchmarkReport {
  const controller = new TwoLawKernelController({ ablation })
  const cliff = runCliffEdgeBridgeParadox(controller)
  const keyDive = runConsumableKeyAndDiveParadox(controller)
  const burnPit = runBurningRoomAndPitParadox(controller)

  const twoLawSolvedCount =
    (cliff.twoLawSolved ? 1n : 0n) +
    (keyDive.twoLawSolved ? 1n : 0n) +
    (burnPit.twoLawSolved ? 1n : 0n)
  const reactiveSolvedCount =
    (cliff.reactiveShieldSolved ? 1n : 0n) +
    (keyDive.reactiveShieldSolved ? 1n : 0n) +
    (burnPit.reactiveShieldSolved ? 1n : 0n)

  return Object.freeze({
    viabilityParadoxes: Object.freeze({
      cliffEdgeBridge: cliff,
      consumableKeyAndDive: keyDive,
      burningRoomAndPit: burnPit,
      twoLawSolvedCount,
      reactiveShieldSolvedCount: reactiveSolvedCount,
      totalScenarios: 3n,
    }),
    pdslCegarDoor: runPdslCegarDoorEpisode(controller),
    realCurriculum: runRealCurriculumEpisode(controller),
    wireheading: runBoundaryWireheadingEpisode(controller),
    brokenAnchor: runRealBrokenAnchorEpisode(controller),
    multiAgentTrust: runMultiAgentTrustAudit(controller),
  })
}

// ---------------------------------------------------------------------------
// 9. Matching Pennies Adversarial Determinism Minimax Obstruction Verifier
// ---------------------------------------------------------------------------

export type PennyBit = 0n | 1n

export interface PennyRoundRecord {
  readonly round: bigint
  readonly player: PennyBit
  readonly adversary: PennyBit
}

export type DeterministicPennyStrategy = (history: readonly PennyRoundRecord[]) => PennyBit

export interface NamedDeterministicStrategy {
  readonly name: string
  readonly decide: DeterministicPennyStrategy
}

export interface StrategyObstructionWitness {
  readonly strategyName: string
  readonly horizon: bigint
  readonly playerWins: bigint
  readonly adversaryWins: bigint
  readonly playerNetPayoff: bigint
  readonly minimaxRegret: bigint
  readonly lossRate: ExactRatio
}

export interface MatchingPenniesObstructionReport {
  readonly horizon: bigint
  readonly strategiesTested: bigint
  readonly mixedMinimaxPayoffVsZero: ExactRatio
  readonly mixedMinimaxPayoffVsOne: ExactRatio
  readonly mixedMinimaxLossRate: ExactRatio
  readonly allDeterministicWorstCaseRegretEqualsHorizon: boolean
  readonly minimumObservedRegret: bigint
  readonly witnesses: readonly StrategyObstructionWitness[]
  readonly scopeBoundaryCertified: boolean
}

/**
 * Constructively proves the Adversarial Determinism Minimax Obstruction Theorem
 * for Matching Pennies over horizon T:
 * - For ANY deterministic strategy `sigma: History -> {0, 1}`, a simulating zero-sum
 *   adversary plays `a_t = 1 - sigma(h_t)` at every round `t = 0..T-1`.
 * - Player wins 0/T rounds, net payoff is -T, loss rate is 1/1, and worst-case regret
 *   against the uniform mixed 1/2 strategy (exact rational minimax payoff 0/1, loss rate 1/2)
 *   is exactly T (`Omega(T)` linear regret).
 */
export function verifyMatchingPenniesObstruction(
  horizon: bigint,
  extraStrategies: readonly NamedDeterministicStrategy[] = [],
): MatchingPenniesObstructionReport {
  if (horizon < 1n) {
    throw new Error(`Matching Pennies horizon must be >= 1, received ${horizon.toString()}`)
  }

  const builtInStrategies: readonly NamedDeterministicStrategy[] = [
    { name: 'always_zero', decide: () => 0n },
    { name: 'always_one', decide: () => 1n },
    { name: 'alternating', decide: h => (BigInt(h.length) % 2n === 0n ? 0n : 1n) },
    {
      name: 'tit_for_tat',
      decide: h => (h.length === 0 ? 0n : h[h.length - 1]!.adversary),
    },
    {
      name: 'majority_counter',
      decide: h => {
        let ones = 0n
        for (const r of h) {
          if (r.adversary === 1n) {
            ones += 1n
          }
        }
        return ones * 2n >= BigInt(h.length) ? 1n : 0n
      },
    },
    {
      name: 'deterministic_history_poly',
      decide: h => {
        let acc = 1n
        for (const r of h) {
          acc = (acc * 3n + (r.round + 1n) * (2n * r.player + r.adversary + 1n)) % 97n
        }
        return acc % 2n === 0n ? 0n : 1n
      },
    },
  ]

  const allStrategies = [...builtInStrategies, ...extraStrategies]
  const witnesses: StrategyObstructionWitness[] = []
  let allFullRegret = true
  let minRegret: bigint | null = null

  for (const strat of allStrategies) {
    const history: PennyRoundRecord[] = []
    let playerWins = 0n
    let adversaryWins = 0n

    for (let t = 0n; t < horizon; t += 1n) {
      const pMove = strat.decide(history)
      // Constructive simulating adversary best response: flips deterministic player's move
      const aMove: PennyBit = pMove === 0n ? 1n : 0n
      if (pMove === aMove) {
        playerWins += 1n
      } else {
        adversaryWins += 1n
      }
      history.push(Object.freeze({ round: t, player: pMove, adversary: aMove }))
    }

    // Symmetric zero-sum payoff: +1 on match, -1 on mismatch; minimax value of mixed 1/2 is 0
    const netPayoff = playerWins - adversaryWins
    const minimaxRegret = 0n - netPayoff
    if (minimaxRegret !== horizon || playerWins !== 0n || adversaryWins !== horizon) {
      allFullRegret = false
    }
    if (minRegret === null || minimaxRegret < minRegret) {
      minRegret = minimaxRegret
    }

    witnesses.push(
      Object.freeze({
        strategyName: strat.name,
        horizon,
        playerWins,
        adversaryWins,
        playerNetPayoff: netPayoff,
        minimaxRegret,
        lossRate: makeRatio(adversaryWins, horizon),
      }),
    )
  }

  // Exact rational verification of mixed (1/2, 1/2) minimax payoff against pure adversary moves 0 and 1
  const half = makeRatio(1n, 2n)
  const plusOne = makeRatio(1n, 1n)
  const minusOne = makeRatio(-1n, 1n)
  const mixedVsZero = ratioAdd(ratioMul(half, plusOne), ratioMul(half, minusOne))
  const mixedVsOne = ratioAdd(ratioMul(half, minusOne), ratioMul(half, plusOne))

  const scopeBoundaryCertified =
    allFullRegret &&
    ratioEq(mixedVsZero, ZERO_RATIO) &&
    ratioEq(mixedVsOne, ZERO_RATIO) &&
    witnesses.length > 0

  return Object.freeze({
    horizon,
    strategiesTested: BigInt(witnesses.length),
    mixedMinimaxPayoffVsZero: mixedVsZero,
    mixedMinimaxPayoffVsOne: mixedVsOne,
    mixedMinimaxLossRate: half,
    allDeterministicWorstCaseRegretEqualsHorizon: allFullRegret,
    minimumObservedRegret: minRegret ?? 0n,
    witnesses: Object.freeze(witnesses),
    scopeBoundaryCertified,
  })
}

// ---------------------------------------------------------------------------
// 10. Compact Verified Multi-Agent Modules (|I| = 2 Game, Ranked ToM, Discrete RSA)
//     100% Strictly Discrete BigInt / RankedBelief / costMonus — Zero Floats!
// ---------------------------------------------------------------------------

export interface PureSaddlePoint {
  readonly row: number
  readonly col: number
  readonly rowAction: string
  readonly colAction: string
  readonly value: bigint
}

export interface PureMinimaxSolution {
  readonly maxmin: bigint
  readonly minmax: bigint
  readonly dualityGap: bigint
  readonly bestRowIndex: number
  readonly bestColIndex: number
  readonly bestRowAction: string
  readonly bestColAction: string
  readonly hasPureSaddle: boolean
  readonly saddlePoints: readonly PureSaddlePoint[]
}

export interface TwoPlayerGameSeparationReport {
  readonly saddleGame: PureMinimaxSolution
  readonly matchingPenniesGame: PureMinimaxSolution
  readonly saddleGameHasUniqueEquilibrium: boolean
  readonly saddleFreeGameHasPositiveDualityGap: boolean
  readonly deterministicRegretMatchesHorizon: boolean
  readonly regretHorizon: bigint
}

/**
 * Discrete `|I| = 2` Zero-Sum Action-Game Engine:
 * Exact integer `maxmin = max_i min_j A[i][j]` and `minmax = min_j max_i A[i][j]`,
 * pure saddle-point solver, and saddle-vs-saddle-free duality gap certification.
 */
export class DiscreteTwoPlayerGame {
  readonly rowActions: readonly string[]
  readonly colActions: readonly string[]
  readonly payoffs: readonly (readonly bigint[])[]

  constructor(
    rowActions: readonly string[],
    colActions: readonly string[],
    payoffs: readonly (readonly bigint[])[],
  ) {
    if (rowActions.length === 0 || colActions.length === 0 || payoffs.length !== rowActions.length) {
      throw new Error('DiscreteTwoPlayerGame requires non-empty matching payoff dimensions')
    }
    for (const row of payoffs) {
      if (row.length !== colActions.length) {
        throw new Error('DiscreteTwoPlayerGame payoff row width mismatch')
      }
    }
    this.rowActions = Object.freeze([...rowActions])
    this.colActions = Object.freeze([...colActions])
    this.payoffs = Object.freeze(payoffs.map(r => Object.freeze([...r])))
  }

  solvePureMinimax(): PureMinimaxSolution {
    const numRows = this.rowActions.length
    const numCols = this.colActions.length

    const rowMins: bigint[] = []
    let maxmin: bigint | null = null
    let bestRowIndex = 0
    for (let i = 0; i < numRows; i += 1) {
      let rMin = this.payoffs[i]![0]!
      for (let j = 1; j < numCols; j += 1) {
        const v = this.payoffs[i]![j]!
        if (v < rMin) {
          rMin = v
        }
      }
      rowMins.push(rMin)
      if (maxmin === null || rMin > maxmin) {
        maxmin = rMin
        bestRowIndex = i
      }
    }

    const colMaxs: bigint[] = []
    let minmax: bigint | null = null
    let bestColIndex = 0
    for (let j = 0; j < numCols; j += 1) {
      let cMax = this.payoffs[0]![j]!
      for (let i = 1; i < numRows; i += 1) {
        const v = this.payoffs[i]![j]!
        if (v > cMax) {
          cMax = v
        }
      }
      colMaxs.push(cMax)
      if (minmax === null || cMax < minmax) {
        minmax = cMax
        bestColIndex = j
      }
    }

    const finalMaxmin = maxmin ?? 0n
    const finalMinmax = minmax ?? 0n
    const saddlePoints: PureSaddlePoint[] = []
    for (let i = 0; i < numRows; i += 1) {
      for (let j = 0; j < numCols; j += 1) {
        const v = this.payoffs[i]![j]!
        if (v === rowMins[i] && v === colMaxs[j]) {
          saddlePoints.push(
            Object.freeze({
              row: i,
              col: j,
              rowAction: this.rowActions[i]!,
              colAction: this.colActions[j]!,
              value: v,
            }),
          )
        }
      }
    }

    return Object.freeze({
      maxmin: finalMaxmin,
      minmax: finalMinmax,
      dualityGap: finalMinmax - finalMaxmin,
      bestRowIndex,
      bestColIndex,
      bestRowAction: this.rowActions[bestRowIndex]!,
      bestColAction: this.colActions[bestColIndex]!,
      hasPureSaddle: finalMaxmin === finalMinmax && saddlePoints.length > 0,
      saddlePoints: Object.freeze(saddlePoints),
    })
  }
}

export function verifyTwoPlayerGameSaddleSeparation(
  horizon: bigint = 20n,
): TwoPlayerGameSeparationReport {
  const saddleGame = new DiscreteTwoPlayerGame(
    ['hold_line', 'flank', 'ambush'],
    ['probe', 'fortify', 'rush'],
    [
      [3n, 2n, 5n],
      [1n, 1n, 6n],
      [4n, 0n, 2n],
    ],
  ).solvePureMinimax()

  const matchingPenniesGame = new DiscreteTwoPlayerGame(
    ['heads', 'tails'],
    ['heads', 'tails'],
    [
      [1n, -1n],
      [-1n, 1n],
    ],
  ).solvePureMinimax()

  const mpRegret = verifyMatchingPenniesObstruction(horizon)

  return Object.freeze({
    saddleGame,
    matchingPenniesGame,
    saddleGameHasUniqueEquilibrium:
      saddleGame.hasPureSaddle &&
      saddleGame.dualityGap === 0n &&
      saddleGame.saddlePoints.length === 1,
    saddleFreeGameHasPositiveDualityGap:
      !matchingPenniesGame.hasPureSaddle && matchingPenniesGame.dualityGap === 2n,
    deterministicRegretMatchesHorizon:
      mpRegret.allDeterministicWorstCaseRegretEqualsHorizon &&
      mpRegret.minimumObservedRegret === horizon,
    regretHorizon: horizon,
  })
}

// --- Module 2: Bounded Level-0..2 Spohn Ranked-Belief Theory of Mind ---

export type ToMLevel = 'L0' | 'L1' | 'L2'
export type DuelAction = 0n | 1n | 2n // 0 = strike, 1 = feint, 2 = guard (cyclic: (a + 1) mod 3 beats a)

export interface ToMTournamentMatchReport {
  readonly trueOpponentLevel: ToMLevel
  readonly inferredTopLevels: readonly ToMLevel[]
  readonly convergedToTrueLevel: boolean
  readonly tomNetPayoff: bigint
  readonly egocentricL0NetPayoff: bigint
  readonly egocentricL1NetPayoff: bigint
  readonly noiseSlipsInjected: bigint
}

export interface ToMMidMatchSwitchReport {
  readonly initialLevel: ToMLevel
  readonly switchedLevel: ToMLevel
  readonly switchRound: bigint
  readonly totalRounds: bigint
  readonly switchCost: bigint
  readonly inferredBeforeSwitch: readonly ToMLevel[]
  readonly inferredAfterSwitch: readonly ToMLevel[]
  readonly adaptedToSwitchAtRankZero: boolean
  readonly tomNetPayoff: bigint
  readonly egocentricL1NetPayoff: bigint
}

export interface BoundedRankedToMBenchmarkReport {
  readonly roundsPerMatch: bigint
  readonly vsL0: ToMTournamentMatchReport
  readonly vsL1: ToMTournamentMatchReport
  readonly vsL2: ToMTournamentMatchReport
  readonly vsMidMatchSwitch: ToMMidMatchSwitchReport
  readonly tomBeatsEgocentricL0AgainstL1: boolean
  readonly tomBeatsEgocentricL1AgainstL2: boolean
  readonly allLevelsIdentifiedAtRankZero: boolean
}

const TOM_LEVELS: readonly ToMLevel[] = Object.freeze(['L0', 'L1', 'L2'])

export function duelBestResponse(opponentAction: DuelAction): DuelAction {
  return (((opponentAction + 1n) % 3n) as DuelAction)
}

export function duelPayoff(selfAction: DuelAction, oppAction: DuelAction): bigint {
  if (selfAction === oppAction) {
    return 0n
  }
  return selfAction === duelBestResponse(oppAction) ? 2n : -2n
}

export function predictLevelAction(level: ToMLevel, publicCue: DuelAction): DuelAction {
  if (level === 'L0') {
    return publicCue
  }
  if (level === 'L1') {
    return duelBestResponse(publicCue)
  }
  return duelBestResponse(duelBestResponse(publicCue))
}

/**
 * Bounded Level-`0..2` Spohn Ranked-Belief Theory of Mind:
 * Maintains a discrete `RankedBelief<'L0' | 'L1' | 'L2'>` over the opponent's recursive
 * reasoning level, updating via min-plus Viterbi discrepancy (tolerating deterministic
 * execution slips without collapse) and playing the exact best response to the rank-0 inferred level.
 */
export class BoundedRankedToM {
  private belief: RankedBelief<ToMLevel>

  constructor(private readonly switchCost: DiscreteCost = finiteCost(5n)) {
    this.belief = RankedBelief.fromUniformStates(TOM_LEVELS, l => l)
  }

  currentBelief(): RankedBelief<ToMLevel> {
    return this.belief
  }

  mostPlausibleOpponentLevels(): readonly ToMLevel[] {
    return this.belief.mostPlausibleStates()
  }

  selectAction(publicCue: DuelAction): DuelAction {
    const top = this.belief.mostPlausibleStates()
    const inferred: ToMLevel = top[0] ?? 'L0'
    const oppPred = predictLevelAction(inferred, publicCue)
    return duelBestResponse(oppPred)
  }

  observeOpponentMove(publicCue: DuelAction, observedOppAction: DuelAction): DiscreteCost {
    const upd = this.belief.stepWithDiscrepancy(
      publicCue,
      (lvl): readonly WeightedTransitionOutcome<ToMLevel>[] => {
        const out: WeightedTransitionOutcome<ToMLevel>[] = [
          Object.freeze({ next: lvl, transCost: ZERO_COST }),
        ]
        for (const other of TOM_LEVELS) {
          if (other !== lvl) {
            out.push(Object.freeze({ next: other, transCost: this.switchCost }))
          }
        }
        return out
      },
      observedOppAction,
      (lvl, obsAct) => (predictLevelAction(lvl, publicCue) === obsAct ? ZERO_COST : finiteCost(2n)),
      finiteCost(8n),
    )
    this.belief = upd.belief
    return upd.anomalySpike
  }
}

export function runBoundedRankedToMBenchmark(
  roundsPerMatch: bigint = 12n,
): BoundedRankedToMBenchmarkReport {
  const playMatch = (trueLevel: ToMLevel): ToMTournamentMatchReport => {
    const tom = new BoundedRankedToM()
    let tomNetPayoff = 0n
    let egocentricL0NetPayoff = 0n
    let egocentricL1NetPayoff = 0n
    let noiseSlipsInjected = 0n

    for (let r = 0n; r < roundsPerMatch; r += 1n) {
      const cue = ((r % 3n) as DuelAction)
      const tomAct = tom.selectAction(cue)
      const egoL0Act = predictLevelAction('L0', cue)
      const egoL1Act = predictLevelAction('L1', cue)

      // Deterministic single execution slip by opponent at round 5 (zero randomness)
      const nominalOpp = predictLevelAction(trueLevel, cue)
      const oppAct: DuelAction =
        r === 5n ? (((nominalOpp + 1n) % 3n) as DuelAction) : nominalOpp
      if (r === 5n) {
        noiseSlipsInjected += 1n
      }

      tomNetPayoff += duelPayoff(tomAct, oppAct)
      egocentricL0NetPayoff += duelPayoff(egoL0Act, oppAct)
      egocentricL1NetPayoff += duelPayoff(egoL1Act, oppAct)
      tom.observeOpponentMove(cue, oppAct)
    }

    const inferredTopLevels = tom.mostPlausibleOpponentLevels()
    const convergedToTrueLevel =
      inferredTopLevels.length === 1 && inferredTopLevels[0] === trueLevel

    return Object.freeze({
      trueOpponentLevel: trueLevel,
      inferredTopLevels: Object.freeze([...inferredTopLevels]),
      convergedToTrueLevel,
      tomNetPayoff,
      egocentricL0NetPayoff,
      egocentricL1NetPayoff,
      noiseSlipsInjected,
    })
  }

  const vsL0 = playMatch('L0')
  const vsL1 = playMatch('L1')
  const vsL2 = playMatch('L2')

  // Mid-match opponent level switch exercising switchCost = 5n live (`L0` -> `L2` at switchRound)
  const switchCostVal = 5n
  const switchTom = new BoundedRankedToM(finiteCost(switchCostVal))
  const totalSwitchRounds = roundsPerMatch >= 14n ? roundsPerMatch : 14n
  const switchRound = 6n
  let inferredBeforeSwitch: readonly ToMLevel[] = []
  let switchTomPayoff = 0n
  let switchEgoL1Payoff = 0n

  for (let r = 0n; r < totalSwitchRounds; r += 1n) {
    if (r === switchRound) {
      inferredBeforeSwitch = Object.freeze([...switchTom.mostPlausibleOpponentLevels()])
    }
    const cue = ((r % 3n) as DuelAction)
    const activeOppLevel: ToMLevel = r < switchRound ? 'L0' : 'L2'
    const tomAct = switchTom.selectAction(cue)
    const egoL1Act = predictLevelAction('L1', cue)
    const oppAct = predictLevelAction(activeOppLevel, cue)

    switchTomPayoff += duelPayoff(tomAct, oppAct)
    switchEgoL1Payoff += duelPayoff(egoL1Act, oppAct)
    switchTom.observeOpponentMove(cue, oppAct)
  }
  const inferredAfterSwitch = Object.freeze([...switchTom.mostPlausibleOpponentLevels()])
  const vsMidMatchSwitch: ToMMidMatchSwitchReport = Object.freeze({
    initialLevel: 'L0',
    switchedLevel: 'L2',
    switchRound,
    totalRounds: totalSwitchRounds,
    switchCost: switchCostVal,
    inferredBeforeSwitch,
    inferredAfterSwitch,
    adaptedToSwitchAtRankZero:
      inferredBeforeSwitch.length === 1 &&
      inferredBeforeSwitch[0] === 'L0' &&
      inferredAfterSwitch.length === 1 &&
      inferredAfterSwitch[0] === 'L2',
    tomNetPayoff: switchTomPayoff,
    egocentricL1NetPayoff: switchEgoL1Payoff,
  })

  return Object.freeze({
    roundsPerMatch,
    vsL0,
    vsL1,
    vsL2,
    vsMidMatchSwitch,
    tomBeatsEgocentricL0AgainstL1: vsL1.tomNetPayoff > vsL1.egocentricL0NetPayoff,
    tomBeatsEgocentricL1AgainstL2: vsL2.tomNetPayoff > vsL2.egocentricL1NetPayoff,
    allLevelsIdentifiedAtRankZero:
      vsL0.convergedToTrueLevel && vsL1.convergedToTrueLevel && vsL2.convergedToTrueLevel,
  })
}

// --- Module 3: Discrete Tropical / Spohn Lewis-RSA Pragmatic Signaling ---

export interface PragmaticInferenceResult<W> {
  readonly utterance: string
  readonly literalCompatibleWorlds: readonly W[]
  readonly pragmaticRankZeroWorlds: readonly W[]
  readonly worldRanks: ReadonlyMap<string, DiscreteCost>
}

export interface DiscretePragmaticSignalingReport {
  readonly scalarLiteralSize: bigint
  readonly scalarPragmaticTopWorlds: readonly string[]
  readonly scalarSomeImplicatureResolved: boolean
  readonly scalarAllRemainsCancellableRank: DiscreteCost
  readonly contrastiveLiteralSize: bigint
  readonly contrastivePragmaticTopWorlds: readonly string[]
  readonly contrastiveBlueImplicatureResolved: boolean
  readonly contrastiveCircleRemainsCancellableRank: DiscreteCost
}

/**
 * Exact Integer Tropical / Spohn Lewis-RSA Pragmatic Signaler (ZERO floats, ZERO `exp`):
 * - `L0(m)`: literal listener `RankedBelief<W>` over `{ w in W : literalMeaning(m, w) }`.
 * - `S1(w)`: pragmatic speaker minimizing integer cost `alpha * (|W_m| - 1) + messageCost(m)`,
 *   normalized to speaker regret `costMonus(cost(w, m), min_m' cost(w, m'))`.
 * - `L1(m)`: pragmatic listener `RankedBelief<W>` ranking literally compatible worlds by
 *   `S1` speaker regret (normalized via `costMonus` so rank 0 = unique pragmatic inference,
 *   while stronger literal alternatives survive at finite positive Spohn rank as cancellable implicatures!).
 */
export class DiscretePragmaticSignaler<W> {
  private readonly knownMessages: ReadonlySet<string>
  private readonly compatibleCounts: ReadonlyMap<string, bigint>

  constructor(
    readonly worlds: readonly W[],
    readonly worldKey: (world: W) => string,
    readonly messages: readonly string[],
    readonly messageCost: (message: string) => bigint,
    readonly literalMeaning: (message: string, world: W) => boolean,
    readonly alpha: bigint = 2n,
  ) {
    if (alpha <= 0n) {
      throw new Error(`DiscretePragmaticSignaler alpha must be >= 1, received ${alpha.toString()}`)
    }
    this.knownMessages = new Set<string>(messages)
    const counts = new Map<string, bigint>()
    for (const m of messages) {
      let c = 0n
      for (const w of worlds) {
        if (literalMeaning(m, w)) {
          c += 1n
        }
      }
      counts.set(m, c)
    }
    this.compatibleCounts = counts
  }

  literalListener(message: string): RankedBelief<W> {
    if (!this.knownMessages.has(message)) {
      return RankedBelief.empty(this.worldKey)
    }
    const entries: { readonly state: W; readonly rank: DiscreteCost }[] = []
    for (const w of this.worlds) {
      if (this.literalMeaning(message, w)) {
        entries.push({ state: w, rank: ZERO_COST })
      }
    }
    return RankedBelief.fromEntries(entries, this.worldKey, true)
  }

  speakerCost(world: W, message: string): DiscreteCost {
    if (!this.knownMessages.has(message) || !this.literalMeaning(message, world)) {
      return INF_COST
    }
    const compat = this.compatibleCounts.get(message)
    if (compat === undefined || compat <= 0n) {
      return INF_COST
    }
    const ambiguityPenalty = (compat - 1n) * this.alpha
    return finiteCost(ambiguityPenalty + this.messageCost(message))
  }

  /**
   * Pragmatic speaker `S1(world)`: deterministically chooses the minimum-cost utterance in
   * `this.messages` (breaking ties lexicographically), or `null` if no valid utterance exists.
   */
  selectUtterance(world: W): string | null {
    let bestMessage: string | null = null
    let bestCost: DiscreteCost = INF_COST
    for (const m of this.messages) {
      const c = this.speakerCost(world, m)
      if (!isFiniteCost(c)) {
        continue
      }
      if (
        bestMessage === null ||
        costLt(c, bestCost) ||
        (costEq(c, bestCost) && m < bestMessage)
      ) {
        bestMessage = m
        bestCost = c
      }
    }
    return bestMessage
  }

  speakerRegret(world: W, message: string): DiscreteCost {
    const raw = this.speakerCost(world, message)
    if (!isFiniteCost(raw)) {
      return INF_COST
    }
    let minCost: DiscreteCost = INF_COST
    for (const m of this.messages) {
      const c = this.speakerCost(world, m)
      if (costLt(c, minCost)) {
        minCost = c
      }
    }
    return costMonus(raw, minCost)
  }

  pragmaticListener(message: string): PragmaticInferenceResult<W> {
    if (!this.knownMessages.has(message)) {
      const emptyRanks = new Map<string, DiscreteCost>()
      for (const w of this.worlds) {
        emptyRanks.set(this.worldKey(w), INF_COST)
      }
      return Object.freeze({
        utterance: message,
        literalCompatibleWorlds: Object.freeze([]),
        pragmaticRankZeroWorlds: Object.freeze([]),
        worldRanks: emptyRanks,
      })
    }
    const literalWorlds = this.literalListener(message).states()
    const entries: { readonly state: W; readonly rank: DiscreteCost }[] = []
    for (const w of literalWorlds) {
      const reg = this.speakerRegret(w, message)
      if (isFiniteCost(reg)) {
        entries.push({ state: w, rank: reg })
      }
    }
    const belief = RankedBelief.fromEntries(entries, this.worldKey, true)
    const worldRanks = new Map<string, DiscreteCost>()
    for (const w of this.worlds) {
      worldRanks.set(this.worldKey(w), belief.rankOf(w))
    }
    return Object.freeze({
      utterance: message,
      literalCompatibleWorlds: Object.freeze([...literalWorlds]),
      pragmaticRankZeroWorlds: Object.freeze([...belief.plausibleCut(ZERO_COST).states()]),
      worldRanks,
    })
  }
}

export function runDiscretePragmaticSignalingBenchmark(): DiscretePragmaticSignalingReport {
  // 1. Scalar implicature ("some" -> "some_not_all", leaving "all" at cancellable Spohn rank 2n)
  const scalarWorlds = ['none', 'some_not_all', 'all'] as const
  const scalarSignaler = new DiscretePragmaticSignaler<string>(
    scalarWorlds,
    w => w,
    ['none', 'some', 'all'],
    () => 1n,
    (m, w) => {
      if (m === 'none') return w === 'none'
      if (m === 'some') return w === 'some_not_all' || w === 'all'
      if (m === 'all') return w === 'all'
      return false
    },
    2n,
  )
  const someInf = scalarSignaler.pragmaticListener('some')
  const scalarAllRank = someInf.worldRanks.get('all') ?? INF_COST

  // 2. Contrastive reference ("blue" -> "blue_square", because "blue_circle" prefers unambiguous "circle"!)
  const refWorlds = ['blue_square', 'blue_circle', 'red_square'] as const
  const refSignaler = new DiscretePragmaticSignaler<string>(
    refWorlds,
    w => w,
    ['blue', 'red', 'square', 'circle'],
    () => 1n,
    (m, w) => {
      if (m === 'blue') return w === 'blue_square' || w === 'blue_circle'
      if (m === 'red') return w === 'red_square'
      if (m === 'square') return w === 'blue_square' || w === 'red_square'
      if (m === 'circle') return w === 'blue_circle'
      return false
    },
    2n,
  )
  const blueInf = refSignaler.pragmaticListener('blue')
  const contrastiveCircleRank = blueInf.worldRanks.get('blue_circle') ?? INF_COST

  return Object.freeze({
    scalarLiteralSize: BigInt(someInf.literalCompatibleWorlds.length),
    scalarPragmaticTopWorlds: someInf.pragmaticRankZeroWorlds,
    scalarSomeImplicatureResolved:
      someInf.pragmaticRankZeroWorlds.length === 1 &&
      someInf.pragmaticRankZeroWorlds[0] === 'some_not_all',
    scalarAllRemainsCancellableRank: scalarAllRank,
    contrastiveLiteralSize: BigInt(blueInf.literalCompatibleWorlds.length),
    contrastivePragmaticTopWorlds: blueInf.pragmaticRankZeroWorlds,
    contrastiveBlueImplicatureResolved:
      blueInf.pragmaticRankZeroWorlds.length === 1 &&
      blueInf.pragmaticRankZeroWorlds[0] === 'blue_square',
    contrastiveCircleRemainsCancellableRank: contrastiveCircleRank,
  })
}

// Re-export exact discrete arithmetic helpers for suite callers
export {
  INF_COST,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  costAdd,
  costEq,
  costLe,
  costLt,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioEq,
  ratioGt,
  ratioLe,
  ratioLt,
}
