/**
 * Generic Multi-Scale World Map, Hybrid Law Discovery, and Three-Tier Anytime Controller
 * for @cluesurf/link.
 *
 * Strictly discrete and 100% deterministic:
 * - Pure `bigint` / exact integer arithmetic only: zero float literals, zero `Math.*`,
 *   zero `Float*Array`, zero `parseFloat`, zero `NaN`/`Infinity`, zero `Number(bigint)`
 *   on unbounded integers.
 * - Zero randomness, zero PRNGs, zero wall-clock calls, zero `.localeCompare`.
 *
 * Strict Architectural Separation:
 * - PART A (Core Engines): `GenericWorldMapEngine`, `HybridPhysicsDiscoverer`, and
 *   `ThreeTierAnytimeController` operate purely on generic integer channels (`channelId: bigint`),
 *   generic group actions (`transformId: bigint`), generic landmark signatures (`bigint`),
 *   generic integer coordinate tuples (`readonly bigint[]`), and generic integer state
 *   transitions. ZERO domain or modality hardcoding exists anywhere in PART A.
 * - PART B (External Benchmark Adapters): Two completely distinct pluggable external worlds
 *   (`Physical3DAudiovisualWorld` and `AsynchronousTelemetryWorld`) prove that the EXACT
 *   SAME unchanged core classes solve both multi-channel physical environments and arbitrary
 *   non-spatial asynchronous discrete cluster systems.
 */

import {
  INF_COST,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  costAdd,
  costCmp,
  costLe,
  eliasGammaNonNegBits,
  eliasGammaSignedBits,
  finiteCost,
  isFiniteCost,
  makeRatio,
  type DiscreteCost,
  type ExactRatio,
} from '../base/minimal-kernel'
import {
  TropicalRrtn,
  createDefaultTropicalRrtnWeights,
  predictAdmissibleLowerBound,
  type CandidateActionInput,
  type TropicalRrtnWeights,
} from '../guide/tropical-rrtn-and-repair'
import {
  TropicalSkillIndex,
  type IndexedSkill,
  type TropicalSkillMetricMode,
} from '../science/ontology-and-skill-index'
import {
  CausalStreamBus,
  bigintFloorDiv,
  bigintFloorMod,
  compareBigInt,
  compareBigIntTuples,
  compareLexCodepoints,
  estimateCrossChannelLagAndLevel,
  extractTemporalChangeEvents,
  lifting53ForwardND,
  lifting53InverseND,
  makeDiscreteSignalEvent,
  type CrossChannelLagAndLevelResult,
} from './signal-and-lifting'

// ============================================================================
// PART A: MODALITY-AGNOSTIC PURE-DISCRETE CORE ENGINES
// ============================================================================

// ----------------------------------------------------------------------------
// A.0 Generic Pure-Integer Vector & Discrete Group Primitives
// ----------------------------------------------------------------------------

function bigintSign(v: bigint): -1n | 0n | 1n {
  if (v < 0n) {
    return -1n
  }
  if (v > 0n) {
    return 1n
  }
  return 0n
}

/** Exact elementwise sum of two `bigint` coordinate tuples. */
export function addCoordVectors(a: readonly bigint[], b: readonly bigint[]): readonly bigint[] {
  const len = a.length >= b.length ? a.length : b.length
  const out = new Array<bigint>(len)
  for (let i = 0; i < len; i += 1) {
    out[i] = (a[i] ?? 0n) + (b[i] ?? 0n)
  }
  return Object.freeze(out)
}

/** Exact elementwise difference `a - b` of two `bigint` coordinate tuples. */
export function subCoordVectors(a: readonly bigint[], b: readonly bigint[]): readonly bigint[] {
  const len = a.length >= b.length ? a.length : b.length
  const out = new Array<bigint>(len)
  for (let i = 0; i < len; i += 1) {
    out[i] = (a[i] ?? 0n) - (b[i] ?? 0n)
  }
  return Object.freeze(out)
}

/** Exact `L_inf` distance between two `bigint` coordinate tuples. */
export function coordVectorLinfDistance(a: readonly bigint[], b: readonly bigint[]): bigint {
  const len = a.length >= b.length ? a.length : b.length
  let best = 0n
  for (let i = 0; i < len; i += 1) {
    const d = bigintAbs((a[i] ?? 0n) - (b[i] ?? 0n))
    if (d > best) {
      best = d
    }
  }
  return best
}

/** Exact `L_1` distance between two `bigint` coordinate tuples. */
export function coordVectorL1Distance(a: readonly bigint[], b: readonly bigint[]): bigint {
  const len = a.length >= b.length ? a.length : b.length
  let sum = 0n
  for (let i = 0; i < len; i += 1) {
    sum += bigintAbs((a[i] ?? 0n) - (b[i] ?? 0n))
  }
  return sum
}

/** Exact equality check on two `bigint` coordinate tuples. */
export function coordVectorsEqual(a: readonly bigint[], b: readonly bigint[]): boolean {
  if (a.length !== b.length) {
    return false
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) {
      return false
    }
  }
  return true
}

function coordTupleKey(coords: readonly bigint[]): string {
  const parts = new Array<string>(coords.length)
  for (let i = 0; i < coords.length; i += 1) {
    parts[i] = (coords[i] ?? 0n).toString()
  }
  return parts.join(',')
}

function zeroCoordVector(dim: number): readonly bigint[] {
  const out = new Array<bigint>(dim)
  for (let i = 0; i < dim; i += 1) {
    out[i] = 0n
  }
  return Object.freeze(out)
}

function clampCoordVectorDim(coords: readonly bigint[], dim: number): readonly bigint[] {
  const out = new Array<bigint>(dim)
  for (let i = 0; i < dim; i += 1) {
    out[i] = coords[i] ?? 0n
  }
  return Object.freeze(out)
}

/**
 * Abstract finite cyclic orientation / frame-action group acting on integer coordinate tuples.
 * Supports identity actions (`order = 1n`) as well as exact discrete signed-axis rotations.
 */
export interface DiscreteOrientationGroup {
  readonly order: bigint
  readonly localToFrame: (orientation: bigint, localCoords: readonly bigint[]) => readonly bigint[]
  readonly frameToLocal: (orientation: bigint, frameDelta: readonly bigint[]) => readonly bigint[]
  readonly bearingToProbeAction?: (bearingSign: -1n | 0n | 1n) => bigint
  readonly bearingToOrientationDelta?: (bearingSign: -1n | 0n | 1n) => bigint
}

/** Trivial identity orientation group (`order = 1n`) for pure-shift / non-rotational spaces. */
export function makeIdentityOrientationGroup(
  bearingActionMap?: ReadonlyMap<-1n | 0n | 1n, bigint>,
): DiscreteOrientationGroup {
  return Object.freeze({
    order: 1n,
    localToFrame: (_orientation: bigint, localCoords: readonly bigint[]): readonly bigint[] =>
      Object.freeze([...localCoords]),
    frameToLocal: (_orientation: bigint, frameDelta: readonly bigint[]): readonly bigint[] =>
      Object.freeze([...frameDelta]),
    bearingToProbeAction:
      bearingActionMap !== undefined
        ? (bearingSign: -1n | 0n | 1n): bigint => bearingActionMap.get(bearingSign) ?? 0n
        : undefined,
    bearingToOrientationDelta: (): bigint => 0n,
  })
}

/**
 * Exact cyclic quarter-turn signed-axis group (`order = 4n`) acting on the first two coordinates
 * `(c_0, c_1)` while leaving any trailing coordinates `(c_2, ...)` invariant.
 *
 * Local convention: `c_0` is primary forward axis, `c_1` is lateral axis (positive to one side).
 * Frame orientations `0, 1, 2, 3` rotate `(c_0, c_1)` by exact multiples of a quarter turn:
 *   - `0n`: `( c_0,  c_1)`
 *   - `1n`: `(-c_1,  c_0)`
 *   - `2n`: `(-c_0, -c_1)`
 *   - `3n`: `( c_1, -c_0)`
 */
export function makePlanarQuarterTurnOrientationGroup(
  bearingActionMap?: ReadonlyMap<-1n | 0n | 1n, bigint>,
): DiscreteOrientationGroup {
  const localToFrame = (orientation: bigint, localCoords: readonly bigint[]): readonly bigint[] => {
    const ori = bigintFloorMod(orientation, 4n)
    const c0 = localCoords[0] ?? 0n
    const c1 = localCoords[1] ?? 0n
    let f0 = c0
    let f1 = c1
    if (ori === 1n) {
      f0 = -c1
      f1 = c0
    } else if (ori === 2n) {
      f0 = -c0
      f1 = -c1
    } else if (ori === 3n) {
      f0 = c1
      f1 = -c0
    }
    const out = [...localCoords]
    if (out.length >= 1) {
      out[0] = f0
    }
    if (out.length >= 2) {
      out[1] = f1
    }
    return Object.freeze(out)
  }

  const frameToLocal = (orientation: bigint, frameDelta: readonly bigint[]): readonly bigint[] => {
    const invOri = bigintFloorMod(-orientation, 4n)
    return localToFrame(invOri, frameDelta)
  }

  return Object.freeze({
    order: 4n,
    localToFrame,
    frameToLocal,
    bearingToProbeAction:
      bearingActionMap !== undefined
        ? (bearingSign: -1n | 0n | 1n): bigint => bearingActionMap.get(bearingSign) ?? 0n
        : undefined,
    bearingToOrientationDelta: (bearingSign: -1n | 0n | 1n): bigint => {
      if (bearingSign === 1n) {
        return 1n
      }
      if (bearingSign === -1n) {
        return 3n
      }
      return 2n
    },
  })
}

// ----------------------------------------------------------------------------
// A.1 GenericWorldMapEngine (Multi-Scale Σ₀ → Σ₁ → Σ₂ Generic SLAM & Persistence)
// ----------------------------------------------------------------------------

/** Sparse landmark observation in the observer's current local frame. */
export interface SparseLandmarkObservation {
  readonly landmarkId: bigint
  readonly localCoords: readonly bigint[]
  readonly signature: bigint
  readonly channelId?: bigint
}

/** Candidate exact integer group displacement `g ∈ G_ego`. */
export interface DiscreteGroupTransform {
  readonly transformId: bigint
  readonly actionId?: bigint
  /** Displacement expressed in the previous local frame (rotated via `orientationGroup`). */
  readonly localStep?: readonly bigint[]
  /** Displacement expressed directly in the global frame (used if `localStep` is omitted). */
  readonly frameDelta?: readonly bigint[]
  /** Modular orientation increment in `Z_order`. */
  readonly orientationDelta?: bigint
  /** Optional custom exact map predicting next-tick local coordinates from previous-tick local coords. */
  readonly applyObservationMap?: (prevLocalCoords: readonly bigint[]) => readonly bigint[]
}

/** Output of exact group-equivariant egomotion consensus factorization. */
export interface EgomotionConsensusResult {
  readonly bestTransform: DiscreteGroupTransform
  readonly inlierCount: bigint
  readonly runnerUpInlierCount: bigint
  readonly ambiguous: boolean
  readonly outlierCount: bigint
  readonly totalResidualL1: bigint
  readonly inlierCurrIndices: readonly number[]
  readonly outlierCurrIndices: readonly number[]
  readonly matchedPrevToCurr: ReadonlyMap<number, number>
  readonly unmatchedPrevIndices: readonly number[]
}

/** Confirmed static landmark entry in sparse static metric map `Σ₀`. */
export interface StaticLandmarkRecord {
  readonly recordKey: string
  readonly signature: bigint
  readonly frameCoords: readonly bigint[]
  readonly observationsCount: bigint
  readonly firstSeenTick: bigint
  readonly lastSeenTick: bigint
}

/** Persistent dynamic entity slot in Spohn-ranked tracker `Σ₁`. */
export interface TrackedDynamicEntity {
  readonly entityId: bigint
  readonly signature: bigint
  readonly frameCoords: readonly bigint[]
  readonly velocity: readonly bigint[]
  readonly status: 'visible' | 'occluded' | 'reidentified'
  readonly spohnRank: DiscreteCost
  readonly lastObservedTick: bigint
  readonly lastObservedCoords: readonly bigint[]
  readonly occludedTicks: bigint
  readonly reidentifiedCount: bigint
  readonly reidentifiedAfterOcclusion: boolean
  readonly predictedNextCoords: readonly bigint[]
}

/** Anonymous paired-channel wave/sequence input for cross-channel bearing salience. */
export interface CrossChannelProbeInput {
  readonly channelAId: bigint
  readonly channelBId: bigint
  readonly signalA: readonly bigint[]
  readonly signalB: readonly bigint[]
  readonly maxLag: number
  readonly salienceThreshold: bigint
  readonly useGainInvariantCensus?: boolean
  readonly lateralCoordAxis?: number
}

/** Contingent active-sensing directive triggered by an unexplained out-of-aperture disturbance. */
export interface ActiveSensingDirective {
  readonly kind: 'active_probe'
  readonly sourceChannelPair: readonly [bigint, bigint]
  readonly bearingSign: -1n | 0n | 1n
  readonly estimatedLag: bigint
  readonly levelDifference: bigint
  readonly salienceEnergy: bigint
  readonly selectedActionId: bigint
  readonly expectedOrientationAfterProbe: bigint
  readonly lagResult: CrossChannelLagAndLevelResult
}

/** Topological place vertex in `Σ₂` indexed by `TropicalSkillIndex`. */
export interface PlaceNode {
  readonly placeId: string
  readonly placeIndex: bigint
  readonly signatureVector: readonly bigint[]
  readonly estimatedPose: readonly bigint[]
  readonly estimatedOrientation: bigint
  readonly firstVisitedTick: bigint
  readonly visitCount: bigint
}

/** Directed portal cospan edge connecting two topological places in `Σ₂`. */
export interface PortalEdge {
  readonly edgeId: bigint
  readonly fromPlaceId: string
  readonly toPlaceId: string
  readonly actionId: bigint
  readonly observedPoseDelta: readonly bigint[]
  readonly tick: bigint
}

/** Pose trajectory node used for exact discrete integer pose-graph cycle relaxation. */
export interface PoseHistoryEntry {
  readonly stepIndex: number
  readonly tick: bigint
  readonly placeId: string
  readonly rawPose: readonly bigint[]
  readonly correctedPose: readonly bigint[]
  readonly edgeDeltaFromPrev: readonly bigint[]
  readonly correctedEdgeDeltaFromPrev: readonly bigint[]
  readonly relaxedInCycle: boolean
}

/** Exact certificate emitted whenever `TropicalSkillIndex` closes a topological loop. */
export interface LoopClosureReport {
  readonly tick: bigint
  readonly matchedPlaceId: string
  readonly signatureDistance: bigint
  readonly cycleLength: number
  readonly driftBefore: readonly bigint[]
  readonly driftAfter: readonly bigint[]
  readonly postRelaxationResidualL1: bigint
  readonly edgeCorrections: readonly (readonly bigint[])[]
  readonly indexSkillsEvaluated: bigint
  readonly indexSubtreesPruned: bigint
}

/** Per-tick input bundle for `GenericWorldMapEngine.stepObservation`. */
export interface WorldMapStepInput {
  readonly tick: bigint
  readonly observations: readonly SparseLandmarkObservation[]
  readonly candidateTransforms: readonly DiscreteGroupTransform[]
  readonly actionTakenId?: bigint
  /** Optional noisy/slipped odometry pose delta added to raw dead-reckoning pose for loop-closure tests. */
  readonly rawPoseDeltaOverride?: readonly bigint[]
  readonly rawOrientationDeltaOverride?: bigint
  /** Optional explicit place-boundary hint (e.g. portal traversal); if omitted, place is checked whenever signature changes. */
  readonly checkPlaceTransition?: boolean
  /** Optional anonymous paired-channel signal for cross-channel bearing salience. */
  readonly crossChannelProbe?: CrossChannelProbeInput
}

/** Complete per-tick multi-scale update result from `GenericWorldMapEngine`. */
export interface WorldMapStepResult {
  readonly tick: bigint
  readonly consensus: EgomotionConsensusResult | null
  readonly poseBefore: readonly bigint[]
  readonly poseAfter: readonly bigint[]
  readonly orientationBefore: bigint
  readonly orientationAfter: bigint
  readonly staticLandmarkCount: number
  readonly visibleDynamicEntities: readonly TrackedDynamicEntity[]
  readonly occludedDynamicEntities: readonly TrackedDynamicEntity[]
  readonly newlyReidentifiedEntityIds: readonly bigint[]
  readonly activePlaceId: string | null
  readonly loopClosure: LoopClosureReport | null
  readonly loopClosureAmbiguous: boolean
  readonly activeSensingDirective: ActiveSensingDirective | null
}

/** Configuration for `GenericWorldMapEngine`. */
export interface GenericWorldMapConfig {
  readonly coordDim: number
  readonly orientationGroup?: DiscreteOrientationGroup
  readonly initialPose?: readonly bigint[]
  readonly initialOrientation?: bigint
  readonly matchToleranceLinf?: bigint
  readonly maxEntitySpeedLinf?: bigint
  readonly reidentificationWindowLinf?: bigint
  readonly occlusionRankStep?: bigint
  readonly maxOcclusionRank?: bigint
  readonly placeSignatureDim?: number
  readonly loopClosureMaxSignatureDistance?: bigint
  readonly loopClosureAmbiguityMargin?: bigint
  readonly maxLoopClosureDriftL1?: bigint
  readonly minLoopClosureHops?: number
  readonly placeIndexMetric?: TropicalSkillMetricMode
  readonly isLocalCoordInAperture?: (localCoords: readonly bigint[]) => boolean
}

/**
 * Multi-Scale `Σ₀ → Σ₁ → Σ₂` Generic World Map Engine:
 * - `Σ₀`: Group-equivariant egomotion consensus factorization & sparse static metric map.
 * - `Σ₁`: Spohn-ranked dynamic entity persistence with inertial prediction & occlusion re-ID.
 * - `Σ₂`: Topological place-and-portal cospan graph indexed by `TropicalSkillIndex` with exact
 *         discrete integer pose-graph cycle relaxation snapping loop-closure drift to `0n`.
 * - Cross-channel bearing salience triggering contingent active-sensing probes.
 */
export class GenericWorldMapEngine {
  readonly coordDim: number
  readonly orientationGroup: DiscreteOrientationGroup
  readonly matchToleranceLinf: bigint
  readonly maxEntitySpeedLinf: bigint
  readonly reidentificationWindowLinf: bigint
  readonly occlusionRankStep: bigint
  readonly maxOcclusionRank: bigint
  readonly placeSignatureDim: number
  readonly loopClosureMaxSignatureDistance: bigint
  readonly loopClosureAmbiguityMargin: bigint
  readonly maxLoopClosureDriftL1: bigint | null
  readonly minLoopClosureHops: number
  readonly placeIndexMetric: TropicalSkillMetricMode
  private readonly isLocalCoordInAperture?: (localCoords: readonly bigint[]) => boolean

  private currentPose: readonly bigint[]
  private currentRawPose: readonly bigint[]
  private currentOrientation: bigint
  private prevObservations: readonly SparseLandmarkObservation[] = Object.freeze([])
  private prevPose: readonly bigint[]
  private prevOrientation: bigint
  private hasPrevFrame = false

  private readonly staticMap = new Map<string, StaticLandmarkRecord>()
  private readonly dynamicEntities = new Map<bigint, TrackedDynamicEntity>()
  private readonly knownDynamicSignatures = new Set<bigint>()
  private nextEntityId = 1n

  private readonly places: PlaceNode[] = []
  private readonly placeById = new Map<string, PlaceNode>()
  private readonly placeStaticSignatures = new Map<string, readonly bigint[]>()
  private readonly placeStaticLayout = new Map<
    string,
    readonly { readonly signature: bigint; readonly localCoords: readonly bigint[] }[]
  >()
  private placeIndex: TropicalSkillIndex<PlaceNode> | null = null
  private readonly portals: PortalEdge[] = []
  private nextPortalEdgeId = 1n
  private activePlaceId: string | null = null
  private readonly poseHistory: PoseHistoryEntry[] = []
  private readonly activeCycleFrontier: number[] = []
  private readonly loopClosures: LoopClosureReport[] = []

  constructor(config: GenericWorldMapConfig) {
    if (!Number.isSafeInteger(config.coordDim) || config.coordDim <= 0) {
      throw new RangeError(`coordDim must be a positive integer, received ${String(config.coordDim)}`)
    }
    this.coordDim = config.coordDim
    this.orientationGroup = config.orientationGroup ?? makeIdentityOrientationGroup()
    this.matchToleranceLinf = config.matchToleranceLinf ?? 0n
    this.maxEntitySpeedLinf = config.maxEntitySpeedLinf ?? 6n
    this.reidentificationWindowLinf = config.reidentificationWindowLinf ?? 2n
    this.occlusionRankStep = config.occlusionRankStep ?? 1n
    this.maxOcclusionRank = config.maxOcclusionRank ?? 12n
    this.placeSignatureDim = config.placeSignatureDim ?? 8
    this.loopClosureMaxSignatureDistance = config.loopClosureMaxSignatureDistance ?? 0n
    this.loopClosureAmbiguityMargin = config.loopClosureAmbiguityMargin ?? 1n
    this.maxLoopClosureDriftL1 = config.maxLoopClosureDriftL1 ?? null
    this.minLoopClosureHops = config.minLoopClosureHops ?? 2
    this.placeIndexMetric = config.placeIndexMetric ?? 'symmetric_linf'
    this.isLocalCoordInAperture = config.isLocalCoordInAperture

    if (this.occlusionRankStep <= 0n) {
      throw new RangeError(
        `occlusionRankStep must be positive (> 0n), received ${this.occlusionRankStep.toString()}`,
      )
    }
    if (this.maxOcclusionRank < 0n) {
      throw new RangeError(
        `maxOcclusionRank must be non-negative (>= 0n), received ${this.maxOcclusionRank.toString()}`,
      )
    }
    if (this.matchToleranceLinf < 0n) {
      throw new RangeError(
        `matchToleranceLinf must be non-negative, received ${this.matchToleranceLinf.toString()}`,
      )
    }
    if (this.maxEntitySpeedLinf < 0n) {
      throw new RangeError(
        `maxEntitySpeedLinf must be non-negative, received ${this.maxEntitySpeedLinf.toString()}`,
      )
    }
    if (this.reidentificationWindowLinf < 0n) {
      throw new RangeError(
        `reidentificationWindowLinf must be non-negative, received ${this.reidentificationWindowLinf.toString()}`,
      )
    }
    if (!Number.isSafeInteger(this.placeSignatureDim) || this.placeSignatureDim <= 0) {
      throw new RangeError(
        `placeSignatureDim must be a positive integer, received ${String(this.placeSignatureDim)}`,
      )
    }
    if (this.loopClosureMaxSignatureDistance < 0n) {
      throw new RangeError(
        `loopClosureMaxSignatureDistance must be non-negative, received ${this.loopClosureMaxSignatureDistance.toString()}`,
      )
    }
    if (this.loopClosureAmbiguityMargin < 0n) {
      throw new RangeError(
        `loopClosureAmbiguityMargin must be non-negative, received ${this.loopClosureAmbiguityMargin.toString()}`,
      )
    }
    if (this.maxLoopClosureDriftL1 !== null && this.maxLoopClosureDriftL1 < 0n) {
      throw new RangeError(
        `maxLoopClosureDriftL1 must be non-negative, received ${this.maxLoopClosureDriftL1.toString()}`,
      )
    }
    if (!Number.isSafeInteger(this.minLoopClosureHops) || this.minLoopClosureHops < 1) {
      throw new RangeError(
        `minLoopClosureHops must be an integer >= 1, received ${String(this.minLoopClosureHops)}`,
      )
    }

    const initPose =
      config.initialPose !== undefined
        ? clampCoordVectorDim(config.initialPose, this.coordDim)
        : zeroCoordVector(this.coordDim)
    const initOri = bigintFloorMod(config.initialOrientation ?? 0n, this.orientationGroup.order)
    this.currentPose = initPose
    this.currentRawPose = initPose
    this.currentOrientation = initOri
    this.prevPose = initPose
    this.prevOrientation = initOri
  }

  getCurrentPose(): readonly bigint[] {
    return this.currentPose
  }

  getCurrentRawPose(): readonly bigint[] {
    return this.currentRawPose
  }

  getCurrentOrientation(): bigint {
    return this.currentOrientation
  }

  getStaticLandmarks(): readonly StaticLandmarkRecord[] {
    const list = [...this.staticMap.values()]
    list.sort((a, b) => compareLexCodepoints(a.recordKey, b.recordKey))
    return Object.freeze(list)
  }

  getDynamicEntities(): readonly TrackedDynamicEntity[] {
    const list = [...this.dynamicEntities.values()]
    list.sort((a, b) => compareBigInt(a.entityId, b.entityId))
    return Object.freeze(list)
  }

  getPlaces(): readonly PlaceNode[] {
    return Object.freeze([...this.places])
  }

  getPortals(): readonly PortalEdge[] {
    return Object.freeze([...this.portals])
  }

  getLoopClosures(): readonly LoopClosureReport[] {
    return Object.freeze([...this.loopClosures])
  }

  getPoseHistory(): readonly PoseHistoryEntry[] {
    return Object.freeze([...this.poseHistory])
  }

  getPlaceIndex(): TropicalSkillIndex<PlaceNode> | null {
    return this.placeIndex
  }

  /** Maps local coordinates into global frame coordinates given an observer pose and orientation. */
  localToFrameCoords(
    pose: readonly bigint[],
    orientation: bigint,
    localCoords: readonly bigint[],
  ): readonly bigint[] {
    const padded = clampCoordVectorDim(localCoords, this.coordDim)
    const rotated = this.orientationGroup.localToFrame(orientation, padded)
    return addCoordVectors(pose, rotated)
  }

  /** Maps global frame coordinates into observer local coordinates. */
  frameToLocalCoords(
    pose: readonly bigint[],
    orientation: bigint,
    frameCoords: readonly bigint[],
  ): readonly bigint[] {
    const rel = subCoordVectors(clampCoordVectorDim(frameCoords, this.coordDim), pose)
    return this.orientationGroup.frameToLocal(orientation, rel)
  }

  /** Computes the next pose and orientation induced by candidate group element `g`. */
  private applyGroupToPose(
    basePose: readonly bigint[],
    baseOri: bigint,
    transform: DiscreteGroupTransform,
  ): { readonly nextPose: readonly bigint[]; readonly nextOri: bigint } {
    let deltaFrame: readonly bigint[]
    if (transform.localStep !== undefined) {
      deltaFrame = this.orientationGroup.localToFrame(
        baseOri,
        clampCoordVectorDim(transform.localStep, this.coordDim),
      )
    } else if (transform.frameDelta !== undefined) {
      deltaFrame = clampCoordVectorDim(transform.frameDelta, this.coordDim)
    } else {
      deltaFrame = zeroCoordVector(this.coordDim)
    }
    const nextPose = addCoordVectors(basePose, deltaFrame)
    const nextOri = bigintFloorMod(
      baseOri + (transform.orientationDelta ?? 0n),
      this.orientationGroup.order,
    )
    return { nextPose, nextOri }
  }

  /** Predicts where a static landmark at `prevLocal` appears in the local frame after `transform`. */
  private predictNextLocalCoords(
    prevLocal: readonly bigint[],
    basePose: readonly bigint[],
    baseOri: bigint,
    transform: DiscreteGroupTransform,
  ): readonly bigint[] {
    if (transform.applyObservationMap !== undefined) {
      return clampCoordVectorDim(transform.applyObservationMap(prevLocal), this.coordDim)
    }
    const framePos = this.localToFrameCoords(basePose, baseOri, prevLocal)
    const { nextPose, nextOri } = this.applyGroupToPose(basePose, baseOri, transform)
    return this.frameToLocalCoords(nextPose, nextOri, framePos)
  }

  /**
   * Exact group-equivariant egomotion consensus factorization over finite candidate group `G_ego`.
   * Finds the exact transform `g* ∈ G_ego` maximizing inlier static landmark alignment and
   * automatically separates static inliers (`Σ₀`) from non-conforming dynamic outliers (`Σ₁`).
   * Known `Σ₁` dynamic signatures are strictly excluded from static consensus voting so moving
   * entities can never outvote static `Σ₀` anchors and hijack ego pose.
   */
  estimateEgomotionConsensus(
    prevObs: readonly SparseLandmarkObservation[],
    currObs: readonly SparseLandmarkObservation[],
    candidateTransforms: readonly DiscreteGroupTransform[],
    basePose: readonly bigint[] = this.currentPose,
    baseOri: bigint = this.currentOrientation,
    excludeSignatures: ReadonlySet<bigint> = this.knownDynamicSignatures,
  ): EgomotionConsensusResult {
    if (candidateTransforms.length === 0) {
      throw new RangeError('candidateTransforms must contain at least one DiscreteGroupTransform')
    }

    const sortedCandidates = [...candidateTransforms].sort((a, b) =>
      compareBigInt(a.transformId, b.transformId),
    )

    interface ScoredConsensusCandidate {
      readonly cand: DiscreteGroupTransform
      readonly inlierCount: bigint
      readonly outlierCount: bigint
      readonly totalResidualL1: bigint
      readonly dispL1: bigint
      readonly inlierCurrIndices: readonly number[]
      readonly outlierCurrIndices: readonly number[]
      readonly matchedPrevToCurr: ReadonlyMap<number, number>
      readonly unmatchedPrevIndices: readonly number[]
    }

    const isBetterCandidate = (a: ScoredConsensusCandidate, b: ScoredConsensusCandidate): boolean => {
      if (a.inlierCount !== b.inlierCount) {
        return a.inlierCount > b.inlierCount
      }
      if (a.totalResidualL1 !== b.totalResidualL1) {
        return a.totalResidualL1 < b.totalResidualL1
      }
      if (a.dispL1 !== b.dispL1) {
        return a.dispL1 < b.dispL1
      }
      return compareBigInt(a.cand.transformId, b.cand.transformId) < 0
    }

    let bestCandidate: ScoredConsensusCandidate | null = null
    let runnerUpCandidate: ScoredConsensusCandidate | null = null

    for (let cIdx = 0; cIdx < sortedCandidates.length; cIdx += 1) {
      const cand = sortedCandidates[cIdx]!
      const { nextPose } = this.applyGroupToPose(basePose, baseOri, cand)
      const dispL1 =
        coordVectorL1Distance(basePose, nextPose) + bigintAbs(cand.orientationDelta ?? 0n)

      // Build all valid static candidate pairs (prevIdx, currIdx), strictly excluding known Σ₁ dynamic signatures
      interface MatchPair {
        readonly prevIdx: number
        readonly currIdx: number
        readonly distLinf: bigint
        readonly distL1: bigint
        readonly idBonus: number
      }
      const pairs: MatchPair[] = []
      for (let p = 0; p < prevObs.length; p += 1) {
        const po = prevObs[p]!
        if (excludeSignatures.has(po.signature)) {
          continue
        }
        const predLocal = this.predictNextLocalCoords(po.localCoords, basePose, baseOri, cand)
        for (let q = 0; q < currObs.length; q += 1) {
          const co = currObs[q]!
          if (co.signature !== po.signature || excludeSignatures.has(co.signature)) {
            continue
          }
          const dInf = coordVectorLinfDistance(predLocal, co.localCoords)
          if (dInf <= this.matchToleranceLinf) {
            const dL1 = coordVectorL1Distance(predLocal, co.localCoords)
            pairs.push({
              prevIdx: p,
              currIdx: q,
              distLinf: dInf,
              distL1: dL1,
              idBonus: po.landmarkId === co.landmarkId ? 0 : 1,
            })
          }
        }
      }

      pairs.sort((a, b) => {
        const infCmp = compareBigInt(a.distLinf, b.distLinf)
        if (infCmp !== 0) {
          return infCmp
        }
        const l1Cmp = compareBigInt(a.distL1, b.distL1)
        if (l1Cmp !== 0) {
          return l1Cmp
        }
        if (a.idBonus !== b.idBonus) {
          return a.idBonus < b.idBonus ? -1 : 1
        }
        if (a.prevIdx !== b.prevIdx) {
          return a.prevIdx < b.prevIdx ? -1 : 1
        }
        return a.currIdx < b.currIdx ? -1 : a.currIdx > b.currIdx ? 1 : 0
      })

      const usedPrev = new Set<number>()
      const usedCurr = new Set<number>()
      const matchedPrevToCurr = new Map<number, number>()
      let totalResidualL1 = 0n

      for (let i = 0; i < pairs.length; i += 1) {
        const pr = pairs[i]!
        if (usedPrev.has(pr.prevIdx) || usedCurr.has(pr.currIdx)) {
          continue
        }
        usedPrev.add(pr.prevIdx)
        usedCurr.add(pr.currIdx)
        matchedPrevToCurr.set(pr.prevIdx, pr.currIdx)
        totalResidualL1 += pr.distL1
      }

      const inlierCurrIndices: number[] = []
      const outlierCurrIndices: number[] = []
      for (let q = 0; q < currObs.length; q += 1) {
        if (usedCurr.has(q)) {
          inlierCurrIndices.push(q)
        } else {
          outlierCurrIndices.push(q)
        }
      }
      const unmatchedPrevIndices: number[] = []
      for (let p = 0; p < prevObs.length; p += 1) {
        if (!usedPrev.has(p)) {
          unmatchedPrevIndices.push(p)
        }
      }

      const scored: ScoredConsensusCandidate = {
        cand,
        inlierCount: BigInt(inlierCurrIndices.length),
        outlierCount: BigInt(outlierCurrIndices.length),
        totalResidualL1,
        dispL1,
        inlierCurrIndices: Object.freeze(inlierCurrIndices),
        outlierCurrIndices: Object.freeze(outlierCurrIndices),
        matchedPrevToCurr,
        unmatchedPrevIndices: Object.freeze(unmatchedPrevIndices),
      }

      if (bestCandidate === null) {
        bestCandidate = scored
      } else if (isBetterCandidate(scored, bestCandidate)) {
        runnerUpCandidate = bestCandidate
        bestCandidate = scored
      } else if (runnerUpCandidate === null || isBetterCandidate(scored, runnerUpCandidate)) {
        runnerUpCandidate = scored
      }
    }

    const best = bestCandidate!
    const runnerUpInlierCount = runnerUpCandidate !== null ? runnerUpCandidate.inlierCount : 0n
    const ambiguous =
      runnerUpCandidate !== null &&
      best.inlierCount === runnerUpCandidate.inlierCount &&
      best.totalResidualL1 === runnerUpCandidate.totalResidualL1

    return Object.freeze({
      bestTransform: best.cand,
      inlierCount: best.inlierCount,
      runnerUpInlierCount,
      ambiguous,
      outlierCount: best.outlierCount,
      totalResidualL1: best.totalResidualL1,
      inlierCurrIndices: best.inlierCurrIndices,
      outlierCurrIndices: best.outlierCurrIndices,
      matchedPrevToCurr: best.matchedPrevToCurr,
      unmatchedPrevIndices: best.unmatchedPrevIndices,
    })
  }

  /**
   * Evaluates an anonymous paired-channel signal via `estimateCrossChannelLagAndLevel`.
   * Emits a contingent `ActiveSensingDirective` whenever high-salience disturbance energy
   * carries a directional bearing not explained by currently visible dynamic entities.
   */
  evaluateCrossChannelSalience(probe: CrossChannelProbeInput): ActiveSensingDirective | null {
    const lagResult = estimateCrossChannelLagAndLevel(probe.signalA, probe.signalB, probe.maxLag, {
      useGainInvariantCensus: probe.useGainInvariantCensus ?? false,
    })
    const salienceEnergy = lagResult.levelA + lagResult.levelB
    if (salienceEnergy < probe.salienceThreshold) {
      return null
    }

    const lagBig = BigInt(lagResult.bestLag)
    const lagSign = bigintSign(lagBig)
    const levelSign = bigintSign(lagResult.levelDifference)
    const bearingSign: -1n | 0n | 1n = lagSign !== 0n ? lagSign : levelSign

    // Check whether a currently visible dynamic entity already explains this bearing sector
    const latAxis = probe.lateralCoordAxis ?? (this.coordDim >= 2 ? 1 : 0)
    let explainedByVisible = false
    for (const ent of this.dynamicEntities.values()) {
      if (ent.status === 'occluded') {
        continue
      }
      const local = this.frameToLocalCoords(
        this.currentPose,
        this.currentOrientation,
        ent.frameCoords,
      )
      const inAperture =
        this.isLocalCoordInAperture !== undefined ? this.isLocalCoordInAperture(local) : true
      if (!inAperture) {
        continue
      }
      const entLatSign = bigintSign(local[latAxis] ?? 0n)
      if (bearingSign === 0n ? entLatSign === 0n : entLatSign === bearingSign) {
        explainedByVisible = true
        break
      }
    }

    if (explainedByVisible) {
      return null
    }

    const selectedActionId =
      this.orientationGroup.bearingToProbeAction !== undefined
        ? this.orientationGroup.bearingToProbeAction(bearingSign)
        : bearingSign === 1n
          ? 1n
          : bearingSign === -1n
            ? 2n
            : 3n
    const oriDelta =
      this.orientationGroup.bearingToOrientationDelta !== undefined
        ? this.orientationGroup.bearingToOrientationDelta(bearingSign)
        : 0n
    const expectedOrientationAfterProbe = bigintFloorMod(
      this.currentOrientation + oriDelta,
      this.orientationGroup.order,
    )

    return Object.freeze({
      kind: 'active_probe',
      sourceChannelPair: Object.freeze([probe.channelAId, probe.channelBId] as const),
      bearingSign,
      estimatedLag: lagBig,
      levelDifference: lagResult.levelDifference,
      salienceEnergy,
      selectedActionId,
      expectedOrientationAfterProbe,
      lagResult,
    })
  }

  /** Builds a canonical fixed-dimension `bigint` place signature vector from static observations. */
  buildPlaceSignatureVector(staticSignatures: readonly bigint[]): readonly bigint[] {
    const distinct = [...new Set(staticSignatures)].sort(compareBigInt)
    const dim = this.placeSignatureDim
    const vec = new Array<bigint>(dim)
    for (let i = 0; i < dim; i += 1) {
      vec[i] = 0n
    }
    const payloadSlots = dim > 1 ? dim - 1 : dim
    for (let i = 0; i < payloadSlots && i < distinct.length; i += 1) {
      vec[i] = distinct[i]!
    }
    if (dim > 1) {
      let overflowSum = BigInt(distinct.length)
      for (let i = payloadSlots; i < distinct.length; i += 1) {
        overflowSum += distinct[i]!
      }
      vec[dim - 1] = overflowSum
    }
    return Object.freeze(vec)
  }

  private rebuildPlaceIndex(): void {
    if (this.places.length === 0) {
      this.placeIndex = null
      return
    }
    const skills: IndexedSkill<PlaceNode>[] = this.places.map(place =>
      Object.freeze({
        id: place.placeId,
        signature: place.signatureVector,
        descriptionLength: BigInt(place.signatureVector.length),
        payload: place,
      }),
    )
    this.placeIndex = new TropicalSkillIndex<PlaceNode>(skills, {
      metric: this.placeIndexMetric,
      leafCapacity: 4,
    })
  }

  private exactCanonicalSignatureSetDistance(
    querySorted: readonly bigint[],
    storedSorted: readonly bigint[],
  ): bigint | null {
    if (querySorted.length !== storedSorted.length) {
      return null
    }
    let maxDist = 0n
    for (let i = 0; i < querySorted.length; i += 1) {
      const q = querySorted[i]!
      const s = storedSorted[i]!
      let d: bigint
      if (this.placeIndexMetric === 'symmetric_linf') {
        d = bigintAbs(q - s)
      } else {
        d = q < s ? 2n * (s - q) : q - s
      }
      if (d > maxDist) {
        maxDist = d
      }
    }
    return maxDist
  }

  private verifyPlaceRelativeGeometry(
    queryLayout: readonly { readonly signature: bigint; readonly localCoords: readonly bigint[] }[] | undefined,
    storedLayout: readonly { readonly signature: bigint; readonly localCoords: readonly bigint[] }[] | undefined,
  ): boolean {
    if (queryLayout === undefined || storedLayout === undefined) {
      return true
    }
    if (queryLayout.length !== storedLayout.length) {
      return false
    }
    const n = queryLayout.length
    if (n <= 1 || n > 32) {
      return true
    }
    // Check uniqueness of signatures so index-aligned pairwise L1 comparison is unambiguous
    for (let i = 1; i < n; i += 1) {
      if (
        queryLayout[i]!.signature === queryLayout[i - 1]!.signature ||
        storedLayout[i]!.signature === storedLayout[i - 1]!.signature
      ) {
        return true
      }
    }
    const pairTol = 2n * BigInt(this.coordDim) * this.matchToleranceLinf
    for (let i = 0; i < n; i += 1) {
      for (let j = i + 1; j < n; j += 1) {
        const dQuery = coordVectorL1Distance(queryLayout[i]!.localCoords, queryLayout[j]!.localCoords)
        const dStored = coordVectorL1Distance(storedLayout[i]!.localCoords, storedLayout[j]!.localCoords)
        if (bigintAbs(dQuery - dStored) > pairTol) {
          return false
        }
      }
    }
    return true
  }

  private purgeDynamicSignatureFromPlaces(dynamicSignature: bigint): void {
    let anyChanged = false
    for (let i = 0; i < this.places.length; i += 1) {
      const place = this.places[i]!
      const sigs = this.placeStaticSignatures.get(place.placeId)
      if (sigs === undefined || !sigs.includes(dynamicSignature)) {
        continue
      }
      const purified = sigs.filter(s => s !== dynamicSignature)
      if (purified.length === 0) {
        continue
      }
      this.placeStaticSignatures.set(place.placeId, Object.freeze(purified))
      const layout = this.placeStaticLayout.get(place.placeId)
      if (layout !== undefined) {
        const purifiedLayout = layout.filter(entry => entry.signature !== dynamicSignature)
        if (purifiedLayout.length > 0) {
          this.placeStaticLayout.set(place.placeId, Object.freeze(purifiedLayout))
        }
      }
      const updatedNode: PlaceNode = Object.freeze({
        ...place,
        signatureVector: this.buildPlaceSignatureVector(purified),
      })
      this.places[i] = updatedNode
      this.placeById.set(place.placeId, updatedNode)
      anyChanged = true
    }
    if (anyChanged) {
      this.rebuildPlaceIndex()
    }
  }

  private findFrontierCycleAnchor(
    placeId: string,
  ): {
    readonly frontierPos: number
    readonly startHistIdx: number
    readonly unrelaxedIndicesBeforeCurr: readonly number[]
  } | null {
    for (let fPos = this.activeCycleFrontier.length - 1; fPos >= 0; fPos -= 1) {
      const fHistIdx = this.activeCycleFrontier[fPos]!
      const entry = this.poseHistory[fHistIdx]
      if (entry === undefined || entry.placeId !== placeId) {
        continue
      }
      const unrelaxed: number[] = []
      for (let h = fHistIdx + 1; h < this.poseHistory.length; h += 1) {
        if (!this.poseHistory[h]!.relaxedInCycle) {
          unrelaxed.push(h)
        }
      }
      // Plus the incoming closing edge at `currHistIdx = this.poseHistory.length`
      if (unrelaxed.length + 1 >= this.minLoopClosureHops) {
        return {
          frontierPos: fPos,
          startHistIdx: fHistIdx,
          unrelaxedIndicesBeforeCurr: unrelaxed,
        }
      }
    }
    return null
  }

  /**
   * Registers or matches the current topological place (`Σ₂`) via `TropicalSkillIndex`
   * followed by exact full canonical landmark-set verification, relative-geometry verification,
   * and a `k = 2` ambiguity margin. On returning to a frontier-anchored place after a cycle,
   * runs exact integer pose-graph cycle relaxation across ONLY unrelaxed cycle edges so
   * post-relaxation residual is identically `0n` across sequential, Figure-8, and nested loops.
   */
  recordPlaceAndCheckLoopClosure(
    tick: bigint,
    staticSignatures: readonly bigint[],
    actionId: bigint,
    poseDeltaFromPrevEntry: readonly bigint[],
    staticLayout?: readonly { readonly signature: bigint; readonly localCoords: readonly bigint[] }[],
  ): {
    readonly placeId: string
    readonly loopClosure: LoopClosureReport | null
    readonly ambiguous: boolean
  } {
    const filteredSigs = staticSignatures.filter(sig => !this.knownDynamicSignatures.has(sig))
    const effectiveSigs = filteredSigs.length > 0 ? filteredSigs : staticSignatures
    const canonicalSortedSigs = Object.freeze([...new Set(effectiveSigs)].sort(compareBigInt))
    const sigVec = this.buildPlaceSignatureVector(canonicalSortedSigs)

    const canonicalLayout =
      staticLayout !== undefined
        ? Object.freeze(
            staticLayout
              .filter(e =>
                filteredSigs.length > 0 ? !this.knownDynamicSignatures.has(e.signature) : true,
              )
              .slice()
              .sort((a, b) => compareBigInt(a.signature, b.signature)),
          )
        : undefined

    let matchedPlace: PlaceNode | null = null
    let matchedDistance = 0n
    let indexSkillsEvaluated = 0n
    let indexSubtreesPruned = 0n

    if (this.placeIndex !== null) {
      const initialK = this.places.length < 4 ? this.places.length : 4
      let queryRes = this.placeIndex.queryNearest(sigVec, initialK)
      // If all `initialK` returned candidates sit within the signature threshold (e.g. overflow-hash collision flood),
      // expand retrieval to ensure no exact candidate is masked behind lossy-projection collisions.
      const lastMatch = queryRes.matches[queryRes.matches.length - 1]
      if (
        this.places.length > initialK &&
        lastMatch !== undefined &&
        lastMatch.distance <= this.loopClosureMaxSignatureDistance
      ) {
        queryRes = this.placeIndex.queryNearest(sigVec, this.places.length)
      }
      indexSkillsEvaluated = queryRes.skillsEvaluated
      indexSubtreesPruned = queryRes.subtreesPruned

      interface VerifiedPlaceCandidate {
        readonly place: PlaceNode
        readonly exactDist: bigint
        readonly driftL1: bigint
      }
      const verifiedCandidates: VerifiedPlaceCandidate[] = []
      const zeroVec = zeroCoordVector(this.coordDim)

      for (let i = 0; i < queryRes.matches.length; i += 1) {
        const m = queryRes.matches[i]!
        const candPlace = m.skill.payload
        const storedSigs = this.placeStaticSignatures.get(candPlace.placeId)
        if (storedSigs === undefined) {
          continue
        }
        // 1. Exact full canonical signature-set verification (eliminates overflowSum hash collisions)
        const exactDist = this.exactCanonicalSignatureSetDistance(canonicalSortedSigs, storedSigs)
        if (exactDist === null || exactDist > this.loopClosureMaxSignatureDistance) {
          continue
        }
        // 2. Relative landmark geometry check
        const storedLayout = this.placeStaticLayout.get(candPlace.placeId)
        if (!this.verifyPlaceRelativeGeometry(canonicalLayout, storedLayout)) {
          continue
        }
        // 3. Geometric drift & plausibility bounds
        const frontierAnchor = this.findFrontierCycleAnchor(candPlace.placeId)
        const anchorPose =
          frontierAnchor !== null
            ? this.poseHistory[frontierAnchor.startHistIdx]!.correctedPose
            : candPlace.estimatedPose
        const driftL1 = coordVectorL1Distance(this.currentPose, anchorPose)

        if (
          this.maxLoopClosureDriftL1 !== null &&
          candPlace.placeId !== this.activePlaceId &&
          driftL1 > this.maxLoopClosureDriftL1
        ) {
          continue
        }

        if (exactDist > 0n && candPlace.placeId !== this.activePlaceId) {
          let pathLenL1 = coordVectorL1Distance(zeroVec, poseDeltaFromPrevEntry)
          let pathStartIdx = frontierAnchor !== null ? frontierAnchor.startHistIdx : -1
          if (pathStartIdx < 0) {
            for (let h = this.poseHistory.length - 1; h >= 0; h -= 1) {
              if (this.poseHistory[h]!.placeId === candPlace.placeId) {
                pathStartIdx = h
                break
              }
            }
          }
          if (pathStartIdx >= 0) {
            for (let h = pathStartIdx + 1; h < this.poseHistory.length; h += 1) {
              pathLenL1 += coordVectorL1Distance(zeroVec, this.poseHistory[h]!.correctedEdgeDeltaFromPrev)
            }
          }
          // Reject fuzzy inexact signature matches when drift is >= 50% of walked path (e.g. straight-line walk)
          if (driftL1 > 0n && (pathLenL1 === 0n || driftL1 * 2n >= pathLenL1)) {
            continue
          }
        }

        verifiedCandidates.push({
          place: candPlace,
          exactDist,
          driftL1,
        })
      }

      verifiedCandidates.sort((a, b) => {
        const dCmp = compareBigInt(a.exactDist, b.exactDist)
        if (dCmp !== 0) {
          return dCmp
        }
        const gCmp = compareBigInt(a.driftL1, b.driftL1)
        if (gCmp !== 0) {
          return gCmp
        }
        return compareBigInt(a.place.placeIndex, b.place.placeIndex)
      })

      if (verifiedCandidates.length === 1) {
        matchedPlace = verifiedCandidates[0]!.place
        matchedDistance = verifiedCandidates[0]!.exactDist
      } else if (verifiedCandidates.length >= 2) {
        const first = verifiedCandidates[0]!
        const second = verifiedCandidates[1]!
        const sigMargin = second.exactDist - first.exactDist
        if (sigMargin >= this.loopClosureAmbiguityMargin) {
          matchedPlace = first.place
          matchedDistance = first.exactDist
        } else if (first.driftL1 < second.driftL1 && first.driftL1 * 2n <= second.driftL1) {
          // Disambiguated cleanly by expected pose consistency
          matchedPlace = first.place
          matchedDistance = first.exactDist
        } else {
          // k = 2 ambiguity gate: refuse to snap pose falsely
          return {
            placeId: this.activePlaceId ?? '',
            loopClosure: null,
            ambiguous: true,
          }
        }
      }
    }

    if (matchedPlace === null) {
      const placeIdx = BigInt(this.places.length)
      const placeId = `place_${placeIdx.toString()}`
      const node: PlaceNode = Object.freeze({
        placeId,
        placeIndex: placeIdx,
        signatureVector: sigVec,
        estimatedPose: this.currentPose,
        estimatedOrientation: this.currentOrientation,
        firstVisitedTick: tick,
        visitCount: 1n,
      })
      if (this.activePlaceId !== null && this.activePlaceId !== placeId) {
        this.portals.push(
          Object.freeze({
            edgeId: this.nextPortalEdgeId,
            fromPlaceId: this.activePlaceId,
            toPlaceId: placeId,
            actionId,
            observedPoseDelta: poseDeltaFromPrevEntry,
            tick,
          }),
        )
        this.nextPortalEdgeId += 1n
      }
      this.places.push(node)
      this.placeById.set(placeId, node)
      this.placeStaticSignatures.set(placeId, canonicalSortedSigs)
      if (canonicalLayout !== undefined && canonicalLayout.length > 0) {
        this.placeStaticLayout.set(placeId, canonicalLayout)
      }
      this.activePlaceId = placeId
      const newHistIdx = this.poseHistory.length
      this.poseHistory.push(
        Object.freeze({
          stepIndex: newHistIdx,
          tick,
          placeId,
          rawPose: this.currentRawPose,
          correctedPose: this.currentPose,
          edgeDeltaFromPrev: poseDeltaFromPrevEntry,
          correctedEdgeDeltaFromPrev: poseDeltaFromPrevEntry,
          relaxedInCycle: false,
        }),
      )
      this.activeCycleFrontier.push(newHistIdx)
      this.rebuildPlaceIndex()
      return { placeId, loopClosure: null, ambiguous: false }
    }

    // Staying within the same active place does not trigger a loop closure
    if (matchedPlace.placeId === this.activePlaceId) {
      return { placeId: matchedPlace.placeId, loopClosure: null, ambiguous: false }
    }

    // Record portal edge into the matched prior place
    if (this.activePlaceId !== null) {
      this.portals.push(
        Object.freeze({
          edgeId: this.nextPortalEdgeId,
          fromPlaceId: this.activePlaceId,
          toPlaceId: matchedPlace.placeId,
          actionId,
          observedPoseDelta: poseDeltaFromPrevEntry,
          tick,
        }),
      )
      this.nextPortalEdgeId += 1n
    }

    // Check active cycle frontier BEFORE pushing current entry so closed cycles never overlap stale relaxed edges
    const frontierAnchor = this.findFrontierCycleAnchor(matchedPlace.placeId)
    const currHistIdx = this.poseHistory.length

    // Append pre-relaxation history entry
    this.poseHistory.push(
      Object.freeze({
        stepIndex: currHistIdx,
        tick,
        placeId: matchedPlace.placeId,
        rawPose: this.currentRawPose,
        correctedPose: this.currentPose,
        edgeDeltaFromPrev: poseDeltaFromPrevEntry,
        correctedEdgeDeltaFromPrev: poseDeltaFromPrevEntry,
        relaxedInCycle: false,
      }),
    )

    const updatedVisited: PlaceNode = Object.freeze({
      ...matchedPlace,
      visitCount: matchedPlace.visitCount + 1n,
    })
    this.replacePlaceNode(updatedVisited)
    this.activePlaceId = matchedPlace.placeId

    if (frontierAnchor === null) {
      this.activeCycleFrontier.push(currHistIdx)
      return { placeId: matchedPlace.placeId, loopClosure: null, ambiguous: false }
    }

    const startHistIdx = frontierAnchor.startHistIdx
    const unrelaxedCycleIndices: readonly number[] = [
      ...frontierAnchor.unrelaxedIndicesBeforeCurr,
      currHistIdx,
    ]
    const cycleLength = unrelaxedCycleIndices.length

    // Compute exact integer drift residual `Δ_drift = currentPose - anchorPose`
    const anchorPose = this.poseHistory[startHistIdx]!.correctedPose
    const driftBefore = subCoordVectors(this.currentPose, anchorPose)

    // Exact integer cycle relaxation: distribute `-Δ_drift` across ONLY the `cycleLength` unrelaxed
    // cycle edges via Euclidean floor division + unit remainder allocation so Σ corrections === -Δ_drift.
    const cycleBig = BigInt(cycleLength)
    const edgeCorrections: (readonly bigint[])[] = []
    for (let k = 0; k < cycleLength; k += 1) {
      const kBig = BigInt(k)
      const corr = new Array<bigint>(this.coordDim)
      for (let d = 0; d < this.coordDim; d += 1) {
        const negDrift = -(driftBefore[d] ?? 0n)
        const q = bigintFloorDiv(negDrift, cycleBig)
        const r = negDrift - q * cycleBig
        corr[d] = q + (kBig < r ? 1n : 0n)
      }
      edgeCorrections.push(Object.freeze(corr))
    }

    const correctionByHistIdx = new Map<number, readonly bigint[]>()
    for (let k = 0; k < cycleLength; k += 1) {
      correctionByHistIdx.set(unrelaxedCycleIndices[k]!, edgeCorrections[k]!)
    }

    // Apply cumulative exact corrections to every unrelaxed edge and rigidly shift any already-closed
    // inner sub-cycles so BOTH inner and outer cycles maintain exact 0n residual simultaneously.
    let runningPose = anchorPose
    for (let histIdx = startHistIdx + 1; histIdx <= currHistIdx; histIdx += 1) {
      const entry = this.poseHistory[histIdx]!
      const edgeCorr = correctionByHistIdx.get(histIdx)
      const nextCorrEdge =
        edgeCorr !== undefined
          ? addCoordVectors(entry.correctedEdgeDeltaFromPrev, edgeCorr)
          : entry.correctedEdgeDeltaFromPrev
      runningPose = addCoordVectors(runningPose, nextCorrEdge)
      this.poseHistory[histIdx] = Object.freeze({
        ...entry,
        correctedPose: runningPose,
        correctedEdgeDeltaFromPrev: nextCorrEdge,
        relaxedInCycle: edgeCorr !== undefined ? true : entry.relaxedInCycle,
      })
      const pNode = this.placeById.get(entry.placeId)
      if (pNode !== undefined && entry.placeId !== matchedPlace.placeId) {
        this.replacePlaceNode(
          Object.freeze({
            ...pNode,
            estimatedPose: runningPose,
          }),
        )
      }
    }

    // Collapse closed cycle interior on the active frontier stack, keeping the closed endpoint anchored
    this.activeCycleFrontier.length = frontierAnchor.frontierPos
    this.activeCycleFrontier.push(currHistIdx)

    // Snap active observer pose to exact relaxed closure pose
    this.currentPose = runningPose
    const driftAfter = subCoordVectors(this.currentPose, anchorPose)
    const postRelaxationResidualL1 = coordVectorL1Distance(this.currentPose, anchorPose)
    this.rebuildPlaceIndex()

    const report: LoopClosureReport = Object.freeze({
      tick,
      matchedPlaceId: matchedPlace.placeId,
      signatureDistance: matchedDistance,
      cycleLength,
      driftBefore,
      driftAfter,
      postRelaxationResidualL1,
      edgeCorrections: Object.freeze(edgeCorrections),
      indexSkillsEvaluated,
      indexSubtreesPruned,
    })
    this.loopClosures.push(report)
    return { placeId: matchedPlace.placeId, loopClosure: report, ambiguous: false }
  }

  private replacePlaceNode(updated: PlaceNode): void {
    this.placeById.set(updated.placeId, updated)
    for (let i = 0; i < this.places.length; i += 1) {
      if (this.places[i]!.placeId === updated.placeId) {
        this.places[i] = updated
        break
      }
    }
  }

  private recordStaticObservation(
    signature: bigint,
    frameCoords: readonly bigint[],
    tick: bigint,
  ): void {
    const key = `${signature.toString()}@${coordTupleKey(frameCoords)}`
    const prev = this.staticMap.get(key)
    if (prev === undefined) {
      this.staticMap.set(
        key,
        Object.freeze({
          recordKey: key,
          signature,
          frameCoords,
          observationsCount: 1n,
          firstSeenTick: tick,
          lastSeenTick: tick,
        }),
      )
    } else {
      this.staticMap.set(
        key,
        Object.freeze({
          ...prev,
          observationsCount: prev.observationsCount + 1n,
          lastSeenTick: tick,
        }),
      )
    }
  }

  private removeStaticRecord(signature: bigint, frameCoords: readonly bigint[]): void {
    const key = `${signature.toString()}@${coordTupleKey(frameCoords)}`
    this.staticMap.delete(key)
  }

  /**
   * Executes one full multi-scale perception & mapping tick (`Σ₀ → Σ₁ → Σ₂`):
   * 1. Consensus egomotion factorization (`Σ₀` static vs outlier observations).
   * 2. Spohn-ranked dynamic entity propagation, occlusion persistence & re-identification (`Σ₁`).
   * 3. Topological place indexing & exact `TropicalSkillIndex` loop closure (`Σ₂`).
   * 4. Cross-channel bearing salience evaluation for active-sensing probes.
   */
  stepObservation(input: WorldMapStepInput): WorldMapStepResult {
    const poseBefore = this.currentPose
    const orientationBefore = this.currentOrientation
    const normalizedObs = input.observations.map(o =>
      Object.freeze({
        landmarkId: o.landmarkId,
        localCoords: clampCoordVectorDim(o.localCoords, this.coordDim),
        signature: o.signature,
        channelId: o.channelId,
      }),
    )

    let consensus: EgomotionConsensusResult | null = null
    let poseDeltaUsed = zeroCoordVector(this.coordDim)

    if (!this.hasPrevFrame) {
      // Seed initial observation frame into provisional static map Σ₀
      for (let i = 0; i < normalizedObs.length; i += 1) {
        const obs = normalizedObs[i]!
        const fc = this.localToFrameCoords(this.currentPose, this.currentOrientation, obs.localCoords)
        this.recordStaticObservation(obs.signature, fc, input.tick)
      }
      this.hasPrevFrame = true
    } else {
      consensus = this.estimateEgomotionConsensus(
        this.prevObservations,
        normalizedObs,
        input.candidateTransforms,
        this.currentPose,
        this.currentOrientation,
      )
      const { nextPose, nextOri } = this.applyGroupToPose(
        this.currentPose,
        this.currentOrientation,
        consensus.bestTransform,
      )
      if (input.rawPoseDeltaOverride !== undefined) {
        poseDeltaUsed = clampCoordVectorDim(input.rawPoseDeltaOverride, this.coordDim)
        this.currentPose = addCoordVectors(poseBefore, poseDeltaUsed)
      } else {
        poseDeltaUsed = subCoordVectors(nextPose, poseBefore)
        this.currentPose = nextPose
      }
      this.currentRawPose = addCoordVectors(this.currentRawPose, poseDeltaUsed)
      if (input.rawOrientationDeltaOverride !== undefined) {
        this.currentOrientation = bigintFloorMod(
          orientationBefore + input.rawOrientationDeltaOverride,
          this.orientationGroup.order,
        )
      } else {
        this.currentOrientation = nextOri
      }
    }

    // Partition observations: inliers -> Σ₀ static map; outliers -> candidate dynamic entities Σ₁
    const staticSignaturesThisTick: bigint[] = []
    const staticLayoutThisTick: { readonly signature: bigint; readonly localCoords: readonly bigint[] }[] = []
    const outlierObservations: {
      readonly obs: SparseLandmarkObservation
      readonly frameCoords: readonly bigint[]
    }[] = []

    if (consensus === null) {
      for (let i = 0; i < normalizedObs.length; i += 1) {
        const obs = normalizedObs[i]!
        staticSignaturesThisTick.push(obs.signature)
        staticLayoutThisTick.push({ signature: obs.signature, localCoords: obs.localCoords })
      }
    } else {
      const inlierSet = new Set<number>(consensus.inlierCurrIndices)
      for (let i = 0; i < normalizedObs.length; i += 1) {
        const obs = normalizedObs[i]!
        const fc = this.localToFrameCoords(this.currentPose, this.currentOrientation, obs.localCoords)
        if (inlierSet.has(i)) {
          // Do not treat an active dynamic entity that paused for one tick as static if it matches an entity slot
          let belongsToDynamic = false
          for (const ent of this.dynamicEntities.values()) {
            if (
              ent.signature === obs.signature &&
              coordVectorLinfDistance(fc, ent.predictedNextCoords) <= this.matchToleranceLinf
            ) {
              belongsToDynamic = true
              break
            }
          }
          if (belongsToDynamic) {
            outlierObservations.push({ obs, frameCoords: fc })
          } else {
            this.recordStaticObservation(obs.signature, fc, input.tick)
            staticSignaturesThisTick.push(obs.signature)
            staticLayoutThisTick.push({ signature: obs.signature, localCoords: obs.localCoords })
          }
        } else {
          outlierObservations.push({ obs, frameCoords: fc })
        }
      }
    }

    // Σ₁ Update: Match outliers against predicted positions of existing tracked dynamic entities
    const matchedEntityIds = new Set<bigint>()
    const usedOutlierIndices = new Set<number>()
    const newlyReidentifiedEntityIds: bigint[] = []

    const sortedEntityIds = [...this.dynamicEntities.keys()].sort(compareBigInt)

    interface EntityOutlierCandidate {
      readonly entityId: bigint
      readonly outlierIdx: number
      readonly distLinf: bigint
      readonly rank: DiscreteCost
    }
    const entityMatches: EntityOutlierCandidate[] = []

    for (let eIdx = 0; eIdx < sortedEntityIds.length; eIdx += 1) {
      const entityId = sortedEntityIds[eIdx]!
      const ent = this.dynamicEntities.get(entityId)!
      const predCoords = addCoordVectors(ent.frameCoords, ent.velocity)
      const allowedWindow =
        this.reidentificationWindowLinf +
        (ent.occludedTicks > 0n ? ent.occludedTicks : 0n)

      for (let oIdx = 0; oIdx < outlierObservations.length; oIdx += 1) {
        const cand = outlierObservations[oIdx]!
        if (cand.obs.signature !== ent.signature) {
          continue
        }
        const dist = coordVectorLinfDistance(cand.frameCoords, predCoords)
        if (dist <= allowedWindow) {
          entityMatches.push({
            entityId,
            outlierIdx: oIdx,
            distLinf: dist,
            rank: ent.spohnRank,
          })
        }
      }
    }

    entityMatches.sort((a, b) => {
      const dCmp = compareBigInt(a.distLinf, b.distLinf)
      if (dCmp !== 0) {
        return dCmp
      }
      const rCmp = costCmp(a.rank, b.rank)
      if (rCmp !== 0) {
        return rCmp
      }
      const eCmp = compareBigInt(a.entityId, b.entityId)
      if (eCmp !== 0) {
        return eCmp
      }
      return a.outlierIdx < b.outlierIdx ? -1 : a.outlierIdx > b.outlierIdx ? 1 : 0
    })

    for (let i = 0; i < entityMatches.length; i += 1) {
      const m = entityMatches[i]!
      if (matchedEntityIds.has(m.entityId) || usedOutlierIndices.has(m.outlierIdx)) {
        continue
      }
      matchedEntityIds.add(m.entityId)
      usedOutlierIndices.add(m.outlierIdx)

      const prevEnt = this.dynamicEntities.get(m.entityId)!
      const obsCoords = outlierObservations[m.outlierIdx]!.frameCoords
      const wasOccluded = prevEnt.status === 'occluded' && prevEnt.occludedTicks > 0n
      const dt = input.tick - prevEnt.lastObservedTick
      const updatedVel =
        dt > 0n
          ? Object.freeze(
              subCoordVectors(obsCoords, prevEnt.lastObservedCoords).map(delta =>
                bigintFloorDiv(delta, dt),
              ),
            )
          : prevEnt.velocity

      const updatedEnt: TrackedDynamicEntity = Object.freeze({
        entityId: prevEnt.entityId,
        signature: prevEnt.signature,
        frameCoords: obsCoords,
        velocity: updatedVel,
        status: wasOccluded ? 'reidentified' : 'visible',
        spohnRank: ZERO_COST,
        lastObservedTick: input.tick,
        lastObservedCoords: obsCoords,
        occludedTicks: 0n,
        reidentifiedCount: wasOccluded
          ? prevEnt.reidentifiedCount + 1n
          : prevEnt.reidentifiedCount,
        reidentifiedAfterOcclusion: prevEnt.reidentifiedAfterOcclusion || wasOccluded,
        predictedNextCoords: addCoordVectors(obsCoords, updatedVel),
      })
      this.dynamicEntities.set(prevEnt.entityId, updatedEnt)
      if (wasOccluded) {
        newlyReidentifiedEntityIds.push(prevEnt.entityId)
      }
    }

    // Advance unmatched existing entities into Spohn-ranked occluded inertial propagation
    for (let eIdx = 0; eIdx < sortedEntityIds.length; eIdx += 1) {
      const entityId = sortedEntityIds[eIdx]!
      if (matchedEntityIds.has(entityId)) {
        continue
      }
      const prevEnt = this.dynamicEntities.get(entityId)!
      const nextCoords = addCoordVectors(prevEnt.frameCoords, prevEnt.velocity)
      const nextRank = costAdd(prevEnt.spohnRank, finiteCost(this.occlusionRankStep))
      if (!isFiniteCost(nextRank) || nextRank.value > this.maxOcclusionRank) {
        this.dynamicEntities.delete(entityId)
      } else {
        this.dynamicEntities.set(
          entityId,
          Object.freeze({
            ...prevEnt,
            frameCoords: nextCoords,
            status: 'occluded',
            spohnRank: nextRank,
            occludedTicks: prevEnt.occludedTicks + 1n,
            predictedNextCoords: addCoordVectors(nextCoords, prevEnt.velocity),
          }),
        )
      }
    }

    // Check remaining unmatched outliers: promote genuine movers to Σ₁, else fuse newly revealed static landmarks into Σ₀
    if (consensus !== null) {
      const usedPrevUnmatched = new Set<number>()
      for (let oIdx = 0; oIdx < outlierObservations.length; oIdx += 1) {
        if (usedOutlierIndices.has(oIdx)) {
          continue
        }
        const cand = outlierObservations[oIdx]!
        let bestPrevIdx = -1
        let bestPrevDist = this.maxEntitySpeedLinf + 1n
        let bestPrevFrame: readonly bigint[] | null = null

        for (let u = 0; u < consensus.unmatchedPrevIndices.length; u += 1) {
          const pIdx = consensus.unmatchedPrevIndices[u]!
          if (usedPrevUnmatched.has(pIdx)) {
            continue
          }
          const po = this.prevObservations[pIdx]!
          if (po.signature !== cand.obs.signature) {
            continue
          }
          const prevFrameCoords = this.localToFrameCoords(
            this.prevPose,
            this.prevOrientation,
            po.localCoords,
          )
          const dist = coordVectorLinfDistance(cand.frameCoords, prevFrameCoords)
          if (dist > this.matchToleranceLinf && dist <= this.maxEntitySpeedLinf && dist < bestPrevDist) {
            bestPrevDist = dist
            bestPrevIdx = pIdx
            bestPrevFrame = prevFrameCoords
          }
        }

        if (bestPrevIdx !== -1 && bestPrevFrame !== null) {
          usedPrevUnmatched.add(bestPrevIdx)
          // Remove provisional static record at its old frame coordinate and purify Σ₂ place vectors
          this.removeStaticRecord(cand.obs.signature, bestPrevFrame)
          this.knownDynamicSignatures.add(cand.obs.signature)
          this.purgeDynamicSignatureFromPlaces(cand.obs.signature)
          const vel = subCoordVectors(cand.frameCoords, bestPrevFrame)
          const newId = this.nextEntityId
          this.nextEntityId += 1n
          this.dynamicEntities.set(
            newId,
            Object.freeze({
              entityId: newId,
              signature: cand.obs.signature,
              frameCoords: cand.frameCoords,
              velocity: vel,
              status: 'visible',
              spohnRank: ZERO_COST,
              lastObservedTick: input.tick,
              lastObservedCoords: cand.frameCoords,
              occludedTicks: 0n,
              reidentifiedCount: 0n,
              reidentifiedAfterOcclusion: false,
              predictedNextCoords: addCoordVectors(cand.frameCoords, vel),
            }),
          )
        } else if (!this.knownDynamicSignatures.has(cand.obs.signature)) {
          // Newly revealed static landmark entering observation aperture -> add to Σ₀
          this.recordStaticObservation(cand.obs.signature, cand.frameCoords, input.tick)
          staticSignaturesThisTick.push(cand.obs.signature)
          staticLayoutThisTick.push({ signature: cand.obs.signature, localCoords: cand.obs.localCoords })
        }
      }
    }

    // Σ₂ Update: Topological place matching & exact loop closure via TropicalSkillIndex
    let loopClosure: LoopClosureReport | null = null
    let loopClosureAmbiguous = false
    const shouldCheckPlace =
      staticSignaturesThisTick.length > 0 &&
      (this.activePlaceId === null || input.checkPlaceTransition !== false)
    if (shouldCheckPlace) {
      const deltaSinceLastPlace =
        this.poseHistory.length > 0
          ? subCoordVectors(
              this.currentRawPose,
              this.poseHistory[this.poseHistory.length - 1]!.rawPose,
            )
          : subCoordVectors(this.currentPose, zeroCoordVector(this.coordDim))
      const placeRes = this.recordPlaceAndCheckLoopClosure(
        input.tick,
        staticSignaturesThisTick,
        input.actionTakenId ?? 0n,
        deltaSinceLastPlace,
        staticLayoutThisTick,
      )
      loopClosure = placeRes.loopClosure
      loopClosureAmbiguous = placeRes.ambiguous
    }

    // Cross-channel bearing salience check (Active-Sensing trigger)
    const activeSensingDirective =
      input.crossChannelProbe !== undefined
        ? this.evaluateCrossChannelSalience(input.crossChannelProbe)
        : null

    // Snapshot previous state for next consensus tick
    this.prevObservations = Object.freeze(normalizedObs)
    this.prevPose = this.currentPose
    this.prevOrientation = this.currentOrientation

    const visibleDynamicEntities: TrackedDynamicEntity[] = []
    const occludedDynamicEntities: TrackedDynamicEntity[] = []
    for (const ent of this.getDynamicEntities()) {
      if (ent.status === 'occluded') {
        occludedDynamicEntities.push(ent)
      } else {
        visibleDynamicEntities.push(ent)
      }
    }

    return Object.freeze({
      tick: input.tick,
      consensus,
      poseBefore,
      poseAfter: this.currentPose,
      orientationBefore,
      orientationAfter: this.currentOrientation,
      staticLandmarkCount: this.staticMap.size,
      visibleDynamicEntities: Object.freeze(visibleDynamicEntities),
      occludedDynamicEntities: Object.freeze(occludedDynamicEntities),
      newlyReidentifiedEntityIds: Object.freeze(newlyReidentifiedEntityIds),
      activePlaceId: this.activePlaceId,
      loopClosure,
      loopClosureAmbiguous,
      activeSensingDirective,
    })
  }
}

// ----------------------------------------------------------------------------
// A.2 HybridPhysicsDiscoverer (Smooth Inertial Laws + Discrete Switching Boundaries)
// ----------------------------------------------------------------------------

/** Arbitrary multi-channel integer trajectory stream with optional discrete regime sequence. */
export interface HybridTrajectoryStream {
  readonly streamId: string
  readonly states: readonly (readonly bigint[])[]
  readonly regimeObservables?: readonly bigint[]
}

export type BoundaryGuardKind = 'at_or_below' | 'at_or_above' | 'exact_value' | 'regime_eq'
export type BoundaryVelocityDirection =
  | 'negative'
  | 'zero'
  | 'positive'
  | 'non_positive'
  | 'non_negative'
  | 'any'

/** Exact integer switching rule applied when a channel enters a sharp discrete boundary. */
export interface DiscoveredBoundaryRule {
  readonly guardKind: BoundaryGuardKind
  readonly thresholdValue: bigint
  readonly velocityDirection: BoundaryVelocityDirection
  /** Exact rational-floor impulse/reflection: `v_out = floor((scaleNum * v_in) / scaleDen) + bias`. */
  readonly scaleNum: bigint
  readonly scaleDen: bigint
  readonly bias: bigint
  readonly supportCount: bigint
  readonly descriptionBits: bigint
}

/** Exact discovered hybrid finite-difference law for a single integer state coordinate. */
export interface DiscoveredChannelHybridLaw {
  readonly channelIndex: number
  readonly smoothSecondDiff: bigint
  readonly smoothSupportCount: bigint
  readonly clampMin: bigint | null
  readonly clampMax: bigint | null
  readonly boundaryRules: readonly DiscoveredBoundaryRule[]
  readonly trainingResidualL1: bigint
  readonly lawDescriptionBits: bigint
  readonly exactFit: boolean
  readonly lawCompressed: boolean
  readonly generalizable: boolean
}

/** Complete multi-channel discovered hybrid system law with MDL compression accounting. */
export interface DiscoveredHybridSystemLaw {
  readonly dimension: number
  readonly channelLaws: readonly DiscoveredChannelHybridLaw[]
  readonly trainingStreamsCount: number
  readonly trainingSamplesCount: bigint
  readonly trainingReplayError: bigint
  readonly rawTrainingBits: bigint
  readonly discoveredHybridLawBits: bigint
  readonly mdlCompressionRatio: ExactRatio
  readonly lawCompressed: boolean
  readonly generalizable: boolean
}

/** Exact replay verification result on a held-out integer trajectory stream. */
export interface HybridReplayResult {
  readonly streamId: string
  readonly predictedStates: readonly (readonly bigint[])[]
  readonly replayError: bigint
  readonly channelErrors: readonly bigint[]
  readonly zeroErrorExact: boolean
  readonly rawTrajectoryBits: bigint
  readonly encodedWithLawBits: bigint
  readonly mdlCompressionRatio: ExactRatio
}

export interface HybridPhysicsDiscovererConfig {
  /** Candidate rational denominators explored when fitting integer boundary scaling laws. */
  readonly candidateDenominators?: readonly bigint[]
}

interface ChannelTransitionSample {
  readonly xCurr: bigint
  readonly vIn: bigint
  readonly vOut: bigint
  readonly xNext: bigint
  readonly secondDiff: bigint
  readonly regime: bigint | null
}

function boundaryRuleDescriptionBits(rule: {
  readonly thresholdValue: bigint
  readonly scaleNum: bigint
  readonly scaleDen: bigint
  readonly bias: bigint
}): bigint {
  return (
    4n +
    eliasGammaSignedBits(rule.thresholdValue) +
    eliasGammaSignedBits(rule.scaleNum) +
    eliasGammaNonNegBits(rule.scaleDen) +
    eliasGammaSignedBits(rule.bias)
  )
}

function matchesVelocityDirection(vIn: bigint, dir: BoundaryVelocityDirection): boolean {
  switch (dir) {
    case 'any':
      return true
    case 'non_positive':
      return vIn <= 0n
    case 'non_negative':
      return vIn >= 0n
    case 'negative':
      return vIn < 0n
    case 'zero':
      return vIn === 0n
    case 'positive':
      return vIn > 0n
  }
}

function velocityDirectionSpecificityRank(dir: BoundaryVelocityDirection): number {
  switch (dir) {
    case 'negative':
      return 0
    case 'zero':
      return 1
    case 'positive':
      return 2
    case 'non_positive':
      return 3
    case 'non_negative':
      return 4
    case 'any':
      return 5
  }
}

function guardKindSpecificityRank(kind: BoundaryGuardKind): number {
  switch (kind) {
    case 'regime_eq':
      return 0
    case 'exact_value':
      return 1
    case 'at_or_below':
      return 2
    case 'at_or_above':
      return 3
  }
}

function compareBoundaryRuleSpecificity(
  a: DiscoveredBoundaryRule,
  b: DiscoveredBoundaryRule,
): number {
  const aIsRegime = a.guardKind === 'regime_eq'
  const bIsRegime = b.guardKind === 'regime_eq'
  if (aIsRegime !== bIsRegime) {
    return aIsRegime ? -1 : 1
  }
  const dirA = velocityDirectionSpecificityRank(a.velocityDirection)
  const dirB = velocityDirectionSpecificityRank(b.velocityDirection)
  if (dirA !== dirB) {
    return dirA < dirB ? -1 : 1
  }
  const guardA = guardKindSpecificityRank(a.guardKind)
  const guardB = guardKindSpecificityRank(b.guardKind)
  if (guardA !== guardB) {
    return guardA < guardB ? -1 : 1
  }
  const threshCmp = compareBigInt(a.thresholdValue, b.thresholdValue)
  if (threshCmp !== 0) {
    return threshCmp
  }
  return compareBigInt(a.descriptionBits, b.descriptionBits)
}

function matchesBoundaryRule(
  rule: DiscoveredBoundaryRule,
  xCurr: bigint,
  vIn: bigint,
  regime: bigint | null,
): boolean {
  if (!matchesVelocityDirection(vIn, rule.velocityDirection)) {
    return false
  }
  switch (rule.guardKind) {
    case 'at_or_below':
      return xCurr <= rule.thresholdValue
    case 'at_or_above':
      return xCurr >= rule.thresholdValue
    case 'exact_value':
      return xCurr === rule.thresholdValue
    case 'regime_eq':
      return regime !== null && regime === rule.thresholdValue
  }
}

function bigintLog2Ceil(n: bigint): bigint {
  if (n <= 1n) {
    return 0n
  }
  let v = n - 1n
  let bits = 0n
  while (v > 0n) {
    v >>= 1n
    bits += 1n
  }
  return bits
}

/**
 * Exact prefix-free two-part bit length for encoding which `'regime_eq'` rule (or fallback mode `0`)
 * fires along a trajectory's transitions, taking the shorter of sparse burst run-length coding
 * and direct per-step active-mode coding. Returns `0n` when no `'regime_eq'` rules are used.
 */
function computeRegimeSelectorBits(
  modes: readonly number[],
  regimeRuleCount: number,
): bigint {
  if (regimeRuleCount <= 0 || modes.length === 0) {
    return 0n
  }
  const ruleIdBits = bigintLog2Ceil(BigInt(regimeRuleCount))
  let rleRuns = 0n
  let rleBodyBits = 0n
  let prevEnd = 0
  let i = 0
  const distinctModes = new Set<number>()
  while (i < modes.length) {
    const m = modes[i]!
    distinctModes.add(m)
    if (m === 0) {
      i += 1
      continue
    }
    const start = i
    while (i < modes.length && modes[i] === m) {
      i += 1
    }
    const runLen = i - start
    rleRuns += 1n
    rleBodyBits +=
      eliasGammaNonNegBits(BigInt(start - prevEnd)) +
      eliasGammaNonNegBits(BigInt(runLen)) +
      ruleIdBits
    prevEnd = i
  }
  const rleTotalBits = 1n + eliasGammaNonNegBits(rleRuns) + rleBodyBits
  const activeModeCount = BigInt(distinctModes.size)
  const directTotalBits =
    1n +
    eliasGammaNonNegBits(activeModeCount) +
    BigInt(modes.length) * bigintLog2Ceil(activeModeCount)
  return rleTotalBits < directTotalBits ? rleTotalBits : directTotalBits
}

/**
 * Pure-discrete hybrid dynamical law discoverer operating on arbitrary integer trajectory streams.
 *
 * Recovers:
 * 1. Smooth constant second-difference inertial modes (`Δ²x_k = c_k`).
 * 2. Sharp discrete switching boundaries (`x_k <= b_min`, `x_k >= b_max`, `x_k == b`, or regime
 *    guards) with exact rational-floor velocity maps `v_out = floor((scaleNum * v_in) / scaleDen) + bias`
 *    and optional exact clamping bounds.
 * 3. Zero-error exact held-out trajectory replay and exact Elias-gamma MDL compression ratios.
 */
export class HybridPhysicsDiscoverer {
  private readonly candidateDenominators: readonly bigint[]

  constructor(config: HybridPhysicsDiscovererConfig = {}) {
    const dens = config.candidateDenominators ?? [1n, 2n, 3n, 4n, 5n, 8n]
    for (const d of dens) {
      if (d <= 0n) {
        throw new RangeError(`candidateDenominator must be positive, received ${d.toString()}`)
      }
    }
    this.candidateDenominators = Object.freeze([...dens])
  }

  /** Evaluates one deterministic integer transition step for a single channel law. */
  stepChannelPrediction(
    law: DiscoveredChannelHybridLaw,
    xCurr: bigint,
    vIn: bigint,
    regime: bigint | null = null,
  ): { readonly xNext: bigint; readonly vOut: bigint } {
    for (let i = 0; i < law.boundaryRules.length; i += 1) {
      const rule = law.boundaryRules[i]!
      if (matchesBoundaryRule(rule, xCurr, vIn, regime)) {
        const vOut = bigintFloorDiv(rule.scaleNum * vIn, rule.scaleDen) + rule.bias
        let xNext = xCurr + vOut
        if (law.clampMin !== null && xNext < law.clampMin) {
          xNext = law.clampMin
        }
        if (law.clampMax !== null && xNext > law.clampMax) {
          xNext = law.clampMax
        }
        return { xNext, vOut: xNext - xCurr }
      }
    }
    const vSmooth = vIn + law.smoothSecondDiff
    let xNext = xCurr + vSmooth
    if (law.clampMin !== null && xNext < law.clampMin) {
      xNext = law.clampMin
    }
    if (law.clampMax !== null && xNext > law.clampMax) {
      xNext = law.clampMax
    }
    return { xNext, vOut: xNext - xCurr }
  }

  private fitExactSwitchingRule(
    samples: readonly ChannelTransitionSample[],
    guardKind: BoundaryGuardKind,
    thresholdValue: bigint,
    velocityDirection: BoundaryVelocityDirection,
  ): DiscoveredBoundaryRule | null {
    if (samples.length === 0) {
      return null
    }
    const supportCount = BigInt(samples.length)

    // Candidate 1 (lowest MDL): constant output velocity `v_out = bias` (`scaleNum = 0n, scaleDen = 1n`)
    const firstOut = samples[0]!.vOut
    let allConstant = true
    for (let i = 1; i < samples.length; i += 1) {
      if (samples[i]!.vOut !== firstOut) {
        allConstant = false
        break
      }
    }
    if (allConstant) {
      const ruleBase = {
        thresholdValue,
        scaleNum: 0n,
        scaleDen: 1n,
        bias: firstOut,
      }
      return Object.freeze({
        guardKind,
        thresholdValue,
        velocityDirection,
        scaleNum: 0n,
        scaleDen: 1n,
        bias: firstOut,
        supportCount,
        descriptionBits: boundaryRuleDescriptionBits(ruleBase),
      })
    }

    // Candidate 2: exact rational-floor linear velocity rule `v_out = floor((num * v_in) / den) + bias`
    let bestRule: DiscoveredBoundaryRule | null = null

    for (let dIdx = 0; dIdx < this.candidateDenominators.length; dIdx += 1) {
      const den = this.candidateDenominators[dIdx]!
      const maxAbsNum = den * 2n
      for (let num = -maxAbsNum; num <= maxAbsNum; num += 1n) {
        if (num === 0n) {
          continue
        }
        const firstSample = samples[0]!
        const bias = firstSample.vOut - bigintFloorDiv(num * firstSample.vIn, den)
        let exact = true
        for (let i = 1; i < samples.length; i += 1) {
          const s = samples[i]!
          if (bigintFloorDiv(num * s.vIn, den) + bias !== s.vOut) {
            exact = false
            break
          }
        }
        if (!exact) {
          continue
        }
        const bits = boundaryRuleDescriptionBits({
          thresholdValue,
          scaleNum: num,
          scaleDen: den,
          bias,
        })
        const cand: DiscoveredBoundaryRule = Object.freeze({
          guardKind,
          thresholdValue,
          velocityDirection,
          scaleNum: num,
          scaleDen: den,
          bias,
          supportCount,
          descriptionBits: bits,
        })
        if (
          bestRule === null ||
          cand.descriptionBits < bestRule.descriptionBits ||
          (cand.descriptionBits === bestRule.descriptionBits && cand.scaleDen < bestRule.scaleDen)
        ) {
          bestRule = cand
        }
      }
    }

    return bestRule
  }

  private discoverSingleChannel(
    channelIndex: number,
    streams: readonly HybridTrajectoryStream[],
  ): DiscoveredChannelHybridLaw {
    const samples: ChannelTransitionSample[] = []
    let globalMinVal: bigint | null = null
    let globalMaxVal: bigint | null = null

    for (let sIdx = 0; sIdx < streams.length; sIdx += 1) {
      const st = streams[sIdx]!
      for (let t = 0; t < st.states.length; t += 1) {
        const val = st.states[t]![channelIndex] ?? 0n
        if (globalMinVal === null || val < globalMinVal) {
          globalMinVal = val
        }
        if (globalMaxVal === null || val > globalMaxVal) {
          globalMaxVal = val
        }
      }
      for (let t = 1; t + 1 < st.states.length; t += 1) {
        const xPrev = st.states[t - 1]![channelIndex] ?? 0n
        const xCurr = st.states[t]![channelIndex] ?? 0n
        const xNext = st.states[t + 1]![channelIndex] ?? 0n
        const vIn = xCurr - xPrev
        const vOut = xNext - xCurr
        const regime = st.regimeObservables !== undefined ? (st.regimeObservables[t] ?? null) : null
        samples.push({
          xCurr,
          vIn,
          vOut,
          xNext,
          secondDiff: vOut - vIn,
          regime,
        })
      }
    }

    if (samples.length === 0) {
      return Object.freeze({
        channelIndex,
        smoothSecondDiff: 0n,
        smoothSupportCount: 0n,
        clampMin: null,
        clampMax: null,
        boundaryRules: Object.freeze([]),
        trainingResidualL1: 0n,
        lawDescriptionBits: eliasGammaSignedBits(0n) + 2n,
        exactFit: true,
        lawCompressed: false,
        generalizable: false,
      })
    }

    // 1. Identify dominant smooth second-difference mode `Δ²x_k = c_k`, preferring active
    // interior transitions so long settled runs pinned on a boundary never drown out motion dynamics.
    const activeInteriorSamples = samples.filter(s => {
      const pinnedAtBound =
        (globalMinVal !== null && s.xCurr === globalMinVal) ||
        (globalMaxVal !== null && s.xCurr === globalMaxVal)
      return !(pinnedAtBound && s.vIn === 0n && s.vOut === 0n)
    })
    const accelVotePool = activeInteriorSamples.length > 0 ? activeInteriorSamples : samples
    const accelCounts = new Map<bigint, bigint>()
    for (let i = 0; i < accelVotePool.length; i += 1) {
      const a = accelVotePool[i]!.secondDiff
      accelCounts.set(a, (accelCounts.get(a) ?? 0n) + 1n)
    }

    let smoothSecondDiff = 0n
    let smoothSupportCount = -1n
    for (const [accel, count] of accelCounts.entries()) {
      if (
        count > smoothSupportCount ||
        (count === smoothSupportCount && bigintAbs(accel) < bigintAbs(smoothSecondDiff)) ||
        (count === smoothSupportCount &&
          bigintAbs(accel) === bigintAbs(smoothSecondDiff) &&
          accel < smoothSecondDiff)
      ) {
        smoothSecondDiff = accel
        smoothSupportCount = count
      }
    }

    // 2. Detect hard domain clamping bounds if smooth transitions overshoot min/max and land exactly on bound
    const computePoolExtrema = (
      pool: readonly ChannelTransitionSample[],
    ): { readonly minVal: bigint | null; readonly maxVal: bigint | null } => {
      if (pool === samples) {
        return { minVal: globalMinVal, maxVal: globalMaxVal }
      }
      let minVal: bigint | null = null
      let maxVal: bigint | null = null
      for (let i = 0; i < pool.length; i += 1) {
        const s = pool[i]!
        const vals: readonly bigint[] = [s.xCurr - s.vIn, s.xCurr, s.xNext]
        for (let j = 0; j < vals.length; j += 1) {
          const v = vals[j]!
          if (minVal === null || v < minVal) {
            minVal = v
          }
          if (maxVal === null || v > maxVal) {
            maxVal = v
          }
        }
      }
      return { minVal, maxVal }
    }

    const detectClampsForPool = (
      pool: readonly ChannelTransitionSample[],
      minVal: bigint | null,
      maxVal: bigint | null,
    ): { readonly clampMin: bigint | null; readonly clampMax: bigint | null } => {
      let cMin: bigint | null = null
      let cMax: bigint | null = null
      if (minVal !== null) {
        let minOvershootTotal = 0
        let minOvershootClamped = 0
        for (let i = 0; i < pool.length; i += 1) {
          const s = pool[i]!
          if (s.xCurr > minVal && s.xCurr + s.vIn + smoothSecondDiff < minVal) {
            minOvershootTotal += 1
            if (s.xNext === minVal) {
              minOvershootClamped += 1
            }
          }
        }
        if (minOvershootTotal > 0 && minOvershootTotal === minOvershootClamped) {
          cMin = minVal
        }
      }
      if (maxVal !== null) {
        let maxOvershootTotal = 0
        let maxOvershootClamped = 0
        for (let i = 0; i < pool.length; i += 1) {
          const s = pool[i]!
          if (s.xCurr < maxVal && s.xCurr + s.vIn + smoothSecondDiff > maxVal) {
            maxOvershootTotal += 1
            if (s.xNext === maxVal) {
              maxOvershootClamped += 1
            }
          }
        }
        if (maxOvershootTotal > 0 && maxOvershootTotal === maxOvershootClamped) {
          cMax = maxVal
        }
      }
      return { clampMin: cMin, clampMax: cMax }
    }

    const collectAnomalies = (
      pool: readonly ChannelTransitionSample[],
      cMin: bigint | null,
      cMax: bigint | null,
    ): ChannelTransitionSample[] => {
      const out: ChannelTransitionSample[] = []
      for (let i = 0; i < pool.length; i += 1) {
        const s = pool[i]!
        let predNext = s.xCurr + s.vIn + smoothSecondDiff
        if (cMin !== null && predNext < cMin) {
          predNext = cMin
        }
        if (cMax !== null && predNext > cMax) {
          predNext = cMax
        }
        if (predNext !== s.xNext) {
          out.push(s)
        }
      }
      return out
    }

    const baseClamps = detectClampsForPool(samples, globalMinVal, globalMaxVal)
    const baseClampMin = baseClamps.clampMin
    const baseClampMax = baseClamps.clampMax

    // 3. Collect all anomalous transitions not already explained by smooth mode + clamping
    const anomalies = collectAnomalies(samples, baseClampMin, baseClampMax)

    // 4. Fit candidate switching rules: coordinate-guarded boundaries and (when `regimeObservables`
    // is present) regime-guarded `'regime_eq'` laws, then select the best MDL-pruned rule set.
    const inferVelocityDirection = (
      group: readonly ChannelTransitionSample[],
    ): BoundaryVelocityDirection => {
      let allNonPos = true
      let allNonNeg = true
      let allNeg = true
      let allPos = true
      let allZero = true
      for (let j = 0; j < group.length; j += 1) {
        const vin = group[j]!.vIn
        if (vin > 0n) {
          allNonPos = false
        }
        if (vin < 0n) {
          allNonNeg = false
        }
        if (vin >= 0n) {
          allNeg = false
        }
        if (vin <= 0n) {
          allPos = false
        }
        if (vin !== 0n) {
          allZero = false
        }
      }
      return allNeg
        ? 'negative'
        : allPos
          ? 'positive'
          : allZero
            ? 'zero'
            : allNonPos
              ? 'non_positive'
              : allNonNeg
                ? 'non_negative'
                : 'any'
    }

    const fitCoordRulesForAnomalies = (
      targetAnomalies: readonly ChannelTransitionSample[],
      samplePool: readonly ChannelTransitionSample[],
      cMin: bigint | null,
      cMax: bigint | null,
    ): DiscoveredBoundaryRule[] => {
      const anomaliesByCoord = new Map<bigint, ChannelTransitionSample[]>()
      for (let i = 0; i < targetAnomalies.length; i += 1) {
        const s = targetAnomalies[i]!
        const list = anomaliesByCoord.get(s.xCurr)
        if (list === undefined) {
          anomaliesByCoord.set(s.xCurr, [s])
        } else {
          list.push(s)
        }
      }

      const extrema = computePoolExtrema(samplePool)
      const poolMinVal = extrema.minVal
      const poolMaxVal = extrema.maxVal

      const sortedAnomalyCoords = [...anomaliesByCoord.keys()].sort(compareBigInt)
      // Count only interior singleton coordinates (exempting global domain extrema that generalize
      // to `at_or_below` / `at_or_above`) so two-wall single-hit trajectories recover both boundaries
      // while multi-point interior lookup memorizers remain strictly rejected.
      let interiorSingletonCoordCount = 0
      for (const [bCoord, group] of anomaliesByCoord.entries()) {
        if (group.length !== 1) {
          continue
        }
        const dir = inferVelocityDirection(group)
        const isGlobalLowWall =
          poolMinVal !== null && bCoord === poolMinVal && (dir === 'negative' || dir === 'non_positive')
        const isGlobalHighWall =
          poolMaxVal !== null && bCoord === poolMaxVal && (dir === 'positive' || dir === 'non_negative')
        if (!isGlobalLowWall && !isGlobalHighWall) {
          interiorSingletonCoordCount += 1
        }
      }
      const rejectSingletonCoordRules = interiorSingletonCoordCount >= 2
      const rules: DiscoveredBoundaryRule[] = []

      for (let i = 0; i < sortedAnomalyCoords.length; i += 1) {
        const bCoord = sortedAnomalyCoords[i]!
        const group = anomaliesByCoord.get(bCoord)!
        const direction = inferVelocityDirection(group)

        // Generalize exact boundary point into `at_or_below` / `at_or_above` when consistent with all covered samples
        const isGlobalLow = poolMinVal !== null && bCoord === poolMinVal
        const isGlobalHigh = poolMaxVal !== null && bCoord === poolMaxVal
        const guardCandidates: BoundaryGuardKind[] = []

        if (isGlobalLow && (direction === 'negative' || direction === 'non_positive')) {
          guardCandidates.push('at_or_below', 'exact_value')
        } else if (isGlobalHigh && (direction === 'positive' || direction === 'non_negative')) {
          guardCandidates.push('at_or_above', 'exact_value')
        } else {
          guardCandidates.push('exact_value')
        }

        let fitted: DiscoveredBoundaryRule | null = null
        for (let gIdx = 0; gIdx < guardCandidates.length; gIdx += 1) {
          const guardKind = guardCandidates[gIdx]!
          const coveredSamples =
            guardKind === 'at_or_below'
              ? samplePool.filter(s => s.xCurr <= bCoord && matchesVelocityDirection(s.vIn, direction))
              : guardKind === 'at_or_above'
                ? samplePool.filter(s => s.xCurr >= bCoord && matchesVelocityDirection(s.vIn, direction))
                : samplePool.filter(s => s.xCurr === bCoord && matchesVelocityDirection(s.vIn, direction))
          const candidate = this.fitExactSwitchingRule(coveredSamples, guardKind, bCoord, direction)
          if (candidate !== null && (!rejectSingletonCoordRules || group.length >= 2 || candidate.supportCount >= 2n)) {
            fitted = candidate
            // If smooth acceleration pushes a zero-velocity resting state past an unclamped global boundary,
            // and the fitted rule preserves equilibrium (`bias === 0n` => `vOut(0) === 0n`) without contradicting
            // any training sample in `samplePool` at `vIn === 0n`, extend strict sign guard to include `vIn === 0n`.
            if (
              fitted.guardKind === 'at_or_below' &&
              fitted.velocityDirection === 'negative' &&
              smoothSecondDiff < 0n &&
              cMin === null &&
              fitted.bias === 0n &&
              samplePool.every(s => !(s.xCurr <= bCoord && s.vIn === 0n && s.vOut !== 0n))
            ) {
              fitted = Object.freeze({ ...fitted, velocityDirection: 'non_positive' })
            } else if (
              fitted.guardKind === 'at_or_above' &&
              fitted.velocityDirection === 'positive' &&
              smoothSecondDiff > 0n &&
              cMax === null &&
              fitted.bias === 0n &&
              samplePool.every(s => !(s.xCurr >= bCoord && s.vIn === 0n && s.vOut !== 0n))
            ) {
              fitted = Object.freeze({ ...fitted, velocityDirection: 'non_negative' })
            }
            break
          }
        }

        if (fitted === null) {
          // Fallback: split strictly by exact velocity sign (`< 0n`, `=== 0n`, `> 0n`) so `'zero'` never shadows `'positive'`
          const signSpecs: readonly {
            readonly dir: 'negative' | 'zero' | 'positive'
            readonly hasAnom: boolean
          }[] = [
            { dir: 'negative', hasAnom: group.some(s => s.vIn < 0n) },
            { dir: 'zero', hasAnom: group.some(s => s.vIn === 0n) },
            { dir: 'positive', hasAnom: group.some(s => s.vIn > 0n) },
          ]
          for (let sIdx = 0; sIdx < signSpecs.length; sIdx += 1) {
            const spec = signSpecs[sIdx]!
            if (!spec.hasAnom) {
              continue
            }
            const coveredSignSamples = samplePool.filter(
              s => s.xCurr === bCoord && matchesVelocityDirection(s.vIn, spec.dir),
            )
            const rSign = this.fitExactSwitchingRule(coveredSignSamples, 'exact_value', bCoord, spec.dir)
            if (rSign !== null && (!rejectSingletonCoordRules || group.length >= 2 || rSign.supportCount >= 2n)) {
              rules.push(rSign)
            }
          }
        } else {
          rules.push(fitted)
        }
      }

      rules.sort(compareBoundaryRuleSpecificity)
      return rules
    }

    // Constant `'regime_eq'` rules (1 parameter: `bias`) require `supportCount >= 2n`;
    // 2-parameter affine `'regime_eq'` rules (`scaleNum !== 0n`) strictly require `supportCount >= 3n`
    // so zero-DOF 2-point affine interpolation is never admitted.
    const meetsRegimeDofSupport = (rule: DiscoveredBoundaryRule): boolean =>
      rule.scaleNum === 0n ? rule.supportCount >= 2n : rule.supportCount >= 3n

    const fitRegimeRulesForAnomalies = (
      targetAnomalies: readonly ChannelTransitionSample[],
    ): DiscoveredBoundaryRule[] => {
      const anomaliesByRegime = new Map<bigint, ChannelTransitionSample[]>()
      for (let i = 0; i < targetAnomalies.length; i += 1) {
        const s = targetAnomalies[i]!
        if (s.regime === null) {
          continue
        }
        const list = anomaliesByRegime.get(s.regime)
        if (list === undefined) {
          anomaliesByRegime.set(s.regime, [s])
        } else {
          list.push(s)
        }
      }

      const sortedAnomalyRegimes = [...anomaliesByRegime.keys()].sort(compareBigInt)
      let rules: DiscoveredBoundaryRule[] = []

      for (let i = 0; i < sortedAnomalyRegimes.length; i += 1) {
        const rVal = sortedAnomalyRegimes[i]!
        const group = anomaliesByRegime.get(rVal)!
        const regimeAllSamples = samples.filter(s => s.regime === rVal)
        // Require repeated support (`supportCount >= 2n`) so 1-tick unique regime IDs cannot memorize arbitrary jumps.
        if (regimeAllSamples.length < 2) {
          continue
        }

        // Prefer universal `'any'` regime law when consistent across all samples in regime `rVal`
        let fitted = this.fitExactSwitchingRule(regimeAllSamples, 'regime_eq', rVal, 'any')
        if (fitted !== null && !meetsRegimeDofSupport(fitted)) {
          fitted = null
        }
        if (fitted === null) {
          const direction = inferVelocityDirection(group)
          if (direction !== 'any') {
            const dirSamples = regimeAllSamples.filter(s => matchesVelocityDirection(s.vIn, direction))
            if (dirSamples.length >= 2) {
              const dirCand = this.fitExactSwitchingRule(dirSamples, 'regime_eq', rVal, direction)
              if (dirCand !== null && meetsRegimeDofSupport(dirCand)) {
                fitted = dirCand
              }
            }
          }
        }

        if (fitted !== null) {
          rules.push(fitted)
        } else {
          const signSpecs: readonly {
            readonly dir: 'negative' | 'zero' | 'positive'
            readonly hasAnom: boolean
          }[] = [
            { dir: 'negative', hasAnom: group.some(s => s.vIn < 0n) },
            { dir: 'zero', hasAnom: group.some(s => s.vIn === 0n) },
            { dir: 'positive', hasAnom: group.some(s => s.vIn > 0n) },
          ]
          for (let sIdx = 0; sIdx < signSpecs.length; sIdx += 1) {
            const spec = signSpecs[sIdx]!
            if (!spec.hasAnom) {
              continue
            }
            const signSamples = regimeAllSamples.filter(s => matchesVelocityDirection(s.vIn, spec.dir))
            if (signSamples.length < 2) {
              continue
            }
            const rSign = this.fitExactSwitchingRule(signSamples, 'regime_eq', rVal, spec.dir)
            if (rSign !== null && meetsRegimeDofSupport(rSign)) {
              rules.push(rSign)
            }
          }
        }
      }

      // Anti-fragmentation replication gate: when anomalies split across >= 3 distinct `'regime_eq'`
      // rules, require >= 3 witnesses per rule so fragmented 2-tick regime lookup tables cannot
      // pass as generalizable laws.
      if (rules.length >= 3) {
        rules = rules.filter(r => r.supportCount >= 3n)
      }

      rules.sort(compareBoundaryRuleSpecificity)
      return rules
    }

    const computeChannelLawBits = (
      rules: readonly DiscoveredBoundaryRule[],
      cMin: bigint | null,
      cMax: bigint | null,
    ): bigint => {
      let bits =
        eliasGammaSignedBits(smoothSecondDiff) +
        (cMin === null ? 1n : 1n + eliasGammaSignedBits(cMin)) +
        (cMax === null ? 1n : 1n + eliasGammaSignedBits(cMax)) +
        eliasGammaNonNegBits(BigInt(rules.length))
      for (let i = 0; i < rules.length; i += 1) {
        bits += rules[i]!.descriptionBits
      }
      return bits
    }

    const evaluateChannelMdl = (
      rules: readonly DiscoveredBoundaryRule[],
      cMin: bigint | null,
      cMax: bigint | null,
    ): { readonly encodedBits: bigint; readonly openLoopError: bigint } => {
      const tempLaw: DiscoveredChannelHybridLaw = Object.freeze({
        channelIndex,
        smoothSecondDiff,
        smoothSupportCount,
        clampMin: cMin,
        clampMax: cMax,
        boundaryRules: Object.freeze([...rules]),
        trainingResidualL1: 0n,
        lawDescriptionBits: 0n,
        exactFit: false,
        lawCompressed: false,
        generalizable: false,
      })
      const regimeRules = rules.filter(r => r.guardKind === 'regime_eq')
      let encodedBits = computeChannelLawBits(rules, cMin, cMax)
      let openLoopError = 0n
      for (let sIdx = 0; sIdx < streams.length; sIdx += 1) {
        const st = streams[sIdx]!
        const len = st.states.length
        if (len === 0) {
          continue
        }
        const x0 = st.states[0]![channelIndex] ?? 0n
        let initBits = eliasGammaNonNegBits(BigInt(len)) + eliasGammaSignedBits(x0)
        const predicted: bigint[] = [x0]
        if (len >= 2) {
          const x1 = st.states[1]![channelIndex] ?? 0n
          predicted.push(x1)
          initBits += eliasGammaSignedBits(x1 - x0)
        }
        let streamErr = 0n
        let streamErrCount = 0n
        let streamResBits = 0n
        let lastErrStep = 0
        const regimeModes: number[] = []
        for (let t = 1; t + 1 < len; t += 1) {
          const prevP = predicted[t - 1]!
          const currP = predicted[t]!
          const vIn = currP - prevP
          const regime = st.regimeObservables !== undefined ? (st.regimeObservables[t] ?? null) : null
          if (regimeRules.length > 0) {
            let matchedRegimeMode = 0
            for (let rIdx = 0; rIdx < regimeRules.length; rIdx += 1) {
              if (matchesBoundaryRule(regimeRules[rIdx]!, currP, vIn, regime)) {
                matchedRegimeMode = rIdx + 1
                break
              }
            }
            regimeModes.push(matchedRegimeMode)
          }
          const step = this.stepChannelPrediction(tempLaw, currP, vIn, regime)
          predicted.push(step.xNext)
          const actualNext = st.states[t + 1]![channelIndex] ?? 0n
          const err = actualNext - step.xNext
          if (err !== 0n) {
            streamErr += bigintAbs(err)
            streamErrCount += 1n
            const deltaStep = BigInt(t - lastErrStep)
            lastErrStep = t
            streamResBits += eliasGammaNonNegBits(deltaStep) + eliasGammaSignedBits(err)
          }
        }
        openLoopError += streamErr
        const sparseResTotal =
          streamErr === 0n ? 1n : 1n + eliasGammaNonNegBits(streamErrCount) + streamResBits
        const regimeSideBits = computeRegimeSelectorBits(regimeModes, regimeRules.length)
        encodedBits += initBits + sparseResTotal + regimeSideBits
      }
      return { encodedBits, openLoopError }
    }

    // 5. Anti-memorization MDL gate: bound rule count relative to sample count and prune any rule
    // that fails to strictly compress open-loop trajectory description length.
    const maxAllowedRules = samples.length >= 2 ? samples.length >> 1 : 0

    const pickBestRuleIndexToDrop = (
      rules: readonly DiscoveredBoundaryRule[],
      cMin: bigint | null,
      cMax: bigint | null,
    ): { readonly dropIdx: number; readonly afterBits: bigint } => {
      let bestDropIdx = 0
      let bestAfterBits: bigint | null = null
      for (let rIdx = 0; rIdx < rules.length; rIdx += 1) {
        const without = rules.filter((_, idx) => idx !== rIdx)
        const evalWithout = evaluateChannelMdl(without, cMin, cMax)
        if (
          bestAfterBits === null ||
          evalWithout.encodedBits < bestAfterBits ||
          (evalWithout.encodedBits === bestAfterBits &&
            rules[rIdx]!.supportCount < rules[bestDropIdx]!.supportCount) ||
          (evalWithout.encodedBits === bestAfterBits &&
            rules[rIdx]!.supportCount === rules[bestDropIdx]!.supportCount &&
            rules[rIdx]!.descriptionBits > rules[bestDropIdx]!.descriptionBits)
        ) {
          bestDropIdx = rIdx
          bestAfterBits = evalWithout.encodedBits
        }
      }
      return { dropIdx: bestDropIdx, afterBits: bestAfterBits ?? 0n }
    }

    interface PrunedChannelCandidate {
      readonly rules: DiscoveredBoundaryRule[]
      readonly clampMin: bigint | null
      readonly clampMax: bigint | null
      readonly evalRes: { readonly encodedBits: bigint; readonly openLoopError: bigint }
    }

    const pruneCandidateRulesByMdl = (
      rawRules: readonly DiscoveredBoundaryRule[],
      cMin: bigint | null,
      cMax: bigint | null,
    ): PrunedChannelCandidate => {
      let pruned: DiscoveredBoundaryRule[] = [...rawRules]
      while (pruned.length > maxAllowedRules) {
        const { dropIdx } = pickBestRuleIndexToDrop(pruned, cMin, cMax)
        pruned = pruned.filter((_, idx) => idx !== dropIdx)
      }
      while (pruned.length > 0) {
        const currentEval = evaluateChannelMdl(pruned, cMin, cMax)
        const { dropIdx, afterBits } = pickBestRuleIndexToDrop(pruned, cMin, cMax)
        if (afterBits <= currentEval.encodedBits) {
          pruned = pruned.filter((_, idx) => idx !== dropIdx)
        } else {
          break
        }
      }
      if (pruned.length > 0) {
        const keptEval = evaluateChannelMdl(pruned, cMin, cMax)
        const emptyEval = evaluateChannelMdl([], cMin, cMax)
        if (keptEval.encodedBits >= emptyEval.encodedBits) {
          pruned = []
        }
      }
      pruned.sort(compareBoundaryRuleSpecificity)
      return { rules: pruned, clampMin: cMin, clampMax: cMax, evalRes: evaluateChannelMdl(pruned, cMin, cMax) }
    }

    const coordCandidateRules = fitCoordRulesForAnomalies(anomalies, samples, baseClampMin, baseClampMax)
    let chosen: PrunedChannelCandidate = pruneCandidateRulesByMdl(
      coordCandidateRules,
      baseClampMin,
      baseClampMax,
    )

    const distinctRegimes = new Set<bigint>()
    for (let i = 0; i < samples.length; i += 1) {
      const r = samples[i]!.regime
      if (r !== null) {
        distinctRegimes.add(r)
      }
    }
    const hasRegimes = distinctRegimes.size >= 2
    if (hasRegimes && anomalies.length > 0) {
      const regimeCandidateRules = fitRegimeRulesForAnomalies(anomalies)
      if (regimeCandidateRules.length > 0) {
        // Exclude samples already intercepted by higher-precedence `'regime_eq'` rules when detecting
        // residual hard clamping bounds and fitting residual coordinate guards so an overriding regime
        // transition on an impending boundary overshoot never nullifies clamping on the base regime.
        const residualSamplePool = samples.filter(
          s => !regimeCandidateRules.some(r => matchesBoundaryRule(r, s.xCurr, s.vIn, s.regime)),
        )
        const residualExtrema = computePoolExtrema(residualSamplePool)
        const residualClamps = detectClampsForPool(
          residualSamplePool,
          residualExtrema.minVal,
          residualExtrema.maxVal,
        )
        const clampOptions: { readonly cMin: bigint | null; readonly cMax: bigint | null }[] = [
          { cMin: baseClampMin, cMax: baseClampMax },
        ]
        if (
          residualClamps.clampMin !== baseClampMin ||
          residualClamps.clampMax !== baseClampMax
        ) {
          clampOptions.push({ cMin: residualClamps.clampMin, cMax: residualClamps.clampMax })
        }

        const candidateConfigs: {
          readonly rules: readonly DiscoveredBoundaryRule[]
          readonly cMin: bigint | null
          readonly cMax: bigint | null
        }[] = []

        for (let clIdx = 0; clIdx < clampOptions.length; clIdx += 1) {
          const { cMin, cMax } = clampOptions[clIdx]!
          candidateConfigs.push({ rules: regimeCandidateRules, cMin, cMax })
          const regimePreviewLaw: DiscoveredChannelHybridLaw = Object.freeze({
            channelIndex,
            smoothSecondDiff,
            smoothSupportCount,
            clampMin: cMin,
            clampMax: cMax,
            boundaryRules: Object.freeze([...regimeCandidateRules]),
            trainingResidualL1: 0n,
            lawDescriptionBits: 0n,
            exactFit: false,
            lawCompressed: false,
            generalizable: false,
          })
          const residualAnomalies = samples.filter(
            s => this.stepChannelPrediction(regimePreviewLaw, s.xCurr, s.vIn, s.regime).xNext !== s.xNext,
          )
          if (residualAnomalies.length > 0) {
            const residualCoordRules = fitCoordRulesForAnomalies(
              residualAnomalies,
              residualSamplePool,
              cMin,
              cMax,
            )
            if (residualCoordRules.length > 0) {
              const combined = [...regimeCandidateRules, ...residualCoordRules]
              combined.sort(compareBoundaryRuleSpecificity)
              candidateConfigs.push({ rules: combined, cMin, cMax })
            }
          }
        }

        for (let cIdx = 0; cIdx < candidateConfigs.length; cIdx += 1) {
          const cfg = candidateConfigs[cIdx]!
          const alt = pruneCandidateRulesByMdl(cfg.rules, cfg.cMin, cfg.cMax)
          const altStrictlyBetter =
            alt.evalRes.openLoopError < chosen.evalRes.openLoopError ||
            (alt.evalRes.openLoopError === chosen.evalRes.openLoopError &&
              alt.evalRes.encodedBits < chosen.evalRes.encodedBits) ||
            (alt.evalRes.openLoopError === chosen.evalRes.openLoopError &&
              alt.evalRes.encodedBits === chosen.evalRes.encodedBits &&
              alt.rules.length < chosen.rules.length)
          if (altStrictlyBetter) {
            chosen = alt
          }
        }
      }
    }

    const activeRules = chosen.rules
    const activeClampMin = chosen.clampMin
    const activeClampMax = chosen.clampMax

    // 6. Compute exact training residual, open-loop MDL compression, and generalizability certificate
    const finalEval = chosen.evalRes
    let channelRawBits = 0n
    for (let sIdx = 0; sIdx < streams.length; sIdx += 1) {
      const st = streams[sIdx]!
      channelRawBits += eliasGammaNonNegBits(BigInt(st.states.length))
      for (let t = 0; t < st.states.length; t += 1) {
        channelRawBits += eliasGammaSignedBits(st.states[t]![channelIndex] ?? 0n)
      }
    }

    const lawBits = computeChannelLawBits(activeRules, activeClampMin, activeClampMax)
    const provisionalLaw: DiscoveredChannelHybridLaw = Object.freeze({
      channelIndex,
      smoothSecondDiff,
      smoothSupportCount,
      clampMin: activeClampMin,
      clampMax: activeClampMax,
      boundaryRules: Object.freeze(activeRules),
      trainingResidualL1: 0n,
      lawDescriptionBits: lawBits,
      exactFit: false,
      lawCompressed: false,
      generalizable: false,
    })

    let trainingResidualL1 = 0n
    for (let i = 0; i < samples.length; i += 1) {
      const s = samples[i]!
      const pred = this.stepChannelPrediction(provisionalLaw, s.xCurr, s.vIn, s.regime)
      trainingResidualL1 += bigintAbs(pred.xNext - s.xNext)
    }

    const activeRegimeRules = activeRules.filter(r => r.guardKind === 'regime_eq')
    const hasUnderSupportedRegimeRule =
      activeRegimeRules.some(r => !meetsRegimeDofSupport(r)) ||
      (activeRegimeRules.length >= 3 && activeRegimeRules.some(r => r.supportCount < 3n))
    const exactFit = trainingResidualL1 === 0n && finalEval.openLoopError === 0n
    const lawCompressed =
      exactFit && !hasUnderSupportedRegimeRule && finalEval.encodedBits < channelRawBits
    const generalizable =
      exactFit &&
      !hasUnderSupportedRegimeRule &&
      (activeRules.length === 0 ||
        (activeRules.length * 2 <= samples.length && finalEval.encodedBits < channelRawBits))

    return Object.freeze({
      ...provisionalLaw,
      trainingResidualL1,
      lawDescriptionBits: lawBits,
      exactFit,
      lawCompressed,
      generalizable,
    })
  }

  /** Computes exact Elias-gamma raw bit length of a trajectory stream. */
  private computeRawStreamBits(stream: HybridTrajectoryStream, dim: number): bigint {
    let bits = eliasGammaNonNegBits(BigInt(stream.states.length))
    for (let t = 0; t < stream.states.length; t += 1) {
      const st = stream.states[t]!
      for (let k = 0; k < dim; k += 1) {
        bits += eliasGammaSignedBits(st[k] ?? 0n)
      }
    }
    return bits
  }

  /**
   * Discovers piecewise-exact smooth inertial + discrete boundary switching laws across all
   * coordinate channels of one or more integer trajectory streams.
   */
  discover(streams: readonly HybridTrajectoryStream[]): DiscoveredHybridSystemLaw {
    if (streams.length === 0) {
      throw new RangeError('HybridPhysicsDiscoverer.discover requires at least one trajectory stream')
    }
    let dim = 0
    for (let i = 0; i < streams.length; i += 1) {
      const first = streams[i]!.states[0]
      if (first !== undefined && first.length > dim) {
        dim = first.length
      }
    }
    if (dim === 0) {
      throw new RangeError('Trajectory streams must contain at least one coordinate channel')
    }

    const channelLaws: DiscoveredChannelHybridLaw[] = []
    let totalLawBits = eliasGammaNonNegBits(BigInt(dim))
    for (let k = 0; k < dim; k += 1) {
      const law = this.discoverSingleChannel(k, streams)
      channelLaws.push(law)
      totalLawBits += law.lawDescriptionBits
    }

    const provisionalSystem: DiscoveredHybridSystemLaw = Object.freeze({
      dimension: dim,
      channelLaws: Object.freeze(channelLaws),
      trainingStreamsCount: streams.length,
      trainingSamplesCount: 0n,
      trainingReplayError: 0n,
      rawTrainingBits: 0n,
      discoveredHybridLawBits: totalLawBits,
      mdlCompressionRatio: ONE_RATIO,
      lawCompressed: false,
      generalizable: false,
    })

    let totalSamples = 0n
    let totalRawBits = 0n
    let totalReplayErr = 0n
    let totalSeedAndResidualBits = totalLawBits

    for (let sIdx = 0; sIdx < streams.length; sIdx += 1) {
      const st = streams[sIdx]!
      totalSamples += BigInt(st.states.length)
      const rep = this.replayTrajectory(provisionalSystem, st)
      totalRawBits += rep.rawTrajectoryBits
      totalReplayErr += rep.replayError
      // Add only initial-condition + residual bits beyond the shared system law header
      totalSeedAndResidualBits += rep.encodedWithLawBits - totalLawBits
    }

    const mdlCompressionRatio =
      totalSeedAndResidualBits > 0n
        ? makeRatio(totalRawBits, totalSeedAndResidualBits)
        : ZERO_RATIO
    const allChannelsExact = channelLaws.every(c => c.exactFit)
    const allChannelsCompressed = channelLaws.every(c => c.lawCompressed)
    const lawCompressed =
      allChannelsExact &&
      allChannelsCompressed &&
      totalReplayErr === 0n &&
      totalSeedAndResidualBits < totalRawBits
    const generalizable = lawCompressed && channelLaws.every(c => c.generalizable)

    return Object.freeze({
      dimension: dim,
      channelLaws: Object.freeze(channelLaws),
      trainingStreamsCount: streams.length,
      trainingSamplesCount: totalSamples,
      trainingReplayError: totalReplayErr,
      rawTrainingBits: totalRawBits,
      discoveredHybridLawBits: totalSeedAndResidualBits,
      mdlCompressionRatio,
      lawCompressed,
      generalizable,
    })
  }

  /**
   * Deterministic open-loop exact replay of `stream` given only the initial condition `(x(0), x(1))`
   * and the discovered `law`. Verifies exact zero-error replay (`replayError === 0n`) and
   * computes exact rational MDL compression `rawTrajectoryBits / encodedWithLawBits`.
   */
  replayTrajectory(
    law: DiscoveredHybridSystemLaw,
    stream: HybridTrajectoryStream,
  ): HybridReplayResult {
    const dim = law.dimension
    const rawTrajectoryBits = this.computeRawStreamBits(stream, dim)
    const len = stream.states.length

    if (len === 0) {
      return Object.freeze({
        streamId: stream.streamId,
        predictedStates: Object.freeze([]),
        replayError: 0n,
        channelErrors: Object.freeze(Array.from({ length: dim }, () => 0n)),
        zeroErrorExact: true,
        rawTrajectoryBits,
        encodedWithLawBits: law.discoveredHybridLawBits,
        mdlCompressionRatio: ONE_RATIO,
      })
    }

    const predicted: (readonly bigint[])[] = []
    const x0 = clampCoordVectorDim(stream.states[0]!, dim)
    predicted.push(x0)

    let initBits = eliasGammaNonNegBits(BigInt(len))
    for (let k = 0; k < dim; k += 1) {
      initBits += eliasGammaSignedBits(x0[k]!)
    }

    if (len >= 2) {
      const x1 = clampCoordVectorDim(stream.states[1]!, dim)
      predicted.push(x1)
      for (let k = 0; k < dim; k += 1) {
        initBits += eliasGammaSignedBits(x1[k]! - x0[k]!)
      }
    }

    const channelErrors = new Array<bigint>(dim).fill(0n)
    const channelRegimeRules: (readonly DiscoveredBoundaryRule[])[] = []
    const channelRegimeModes: number[][] = []
    for (let k = 0; k < dim; k += 1) {
      channelRegimeRules.push(law.channelLaws[k]!.boundaryRules.filter(r => r.guardKind === 'regime_eq'))
      channelRegimeModes.push([])
    }
    let residualCount = 0n
    let residualBits = 0n
    let lastResidualSlot = 0

    for (let t = 1; t + 1 < len; t += 1) {
      const prevPred = predicted[t - 1]!
      const currPred = predicted[t]!
      const regime =
        stream.regimeObservables !== undefined ? (stream.regimeObservables[t] ?? null) : null
      const nextPred = new Array<bigint>(dim)
      const actualNext = clampCoordVectorDim(stream.states[t + 1]!, dim)

      for (let k = 0; k < dim; k += 1) {
        const chLaw = law.channelLaws[k]!
        const vIn = currPred[k]! - prevPred[k]!
        const chRegRules = channelRegimeRules[k]!
        if (chRegRules.length > 0) {
          let matchedRegimeMode = 0
          for (let rIdx = 0; rIdx < chRegRules.length; rIdx += 1) {
            if (matchesBoundaryRule(chRegRules[rIdx]!, currPred[k]!, vIn, regime)) {
              matchedRegimeMode = rIdx + 1
              break
            }
          }
          channelRegimeModes[k]!.push(matchedRegimeMode)
        }
        const step = this.stepChannelPrediction(chLaw, currPred[k]!, vIn, regime)
        nextPred[k] = step.xNext
        const err = actualNext[k]! - step.xNext
        if (err !== 0n) {
          channelErrors[k] = channelErrors[k]! + bigintAbs(err)
          residualCount += 1n
          const slot = t * dim + k
          const deltaSlot = BigInt(slot - lastResidualSlot)
          lastResidualSlot = slot
          residualBits += eliasGammaNonNegBits(deltaSlot) + eliasGammaSignedBits(err)
        }
      }
      predicted.push(Object.freeze(nextPred))
    }

    let replayError = 0n
    for (let k = 0; k < dim; k += 1) {
      replayError += channelErrors[k]!
    }

    let lawOnlyBits = eliasGammaNonNegBits(BigInt(dim))
    let totalRegimeSideBits = 0n
    for (let k = 0; k < dim; k += 1) {
      lawOnlyBits += law.channelLaws[k]!.lawDescriptionBits
      totalRegimeSideBits += computeRegimeSelectorBits(
        channelRegimeModes[k]!,
        channelRegimeRules[k]!.length,
      )
    }
    const encodedWithLawBits =
      lawOnlyBits +
      initBits +
      totalRegimeSideBits +
      (replayError === 0n ? 1n : 1n + eliasGammaNonNegBits(residualCount) + residualBits)
    const mdlCompressionRatio =
      encodedWithLawBits > 0n ? makeRatio(rawTrajectoryBits, encodedWithLawBits) : ZERO_RATIO

    return Object.freeze({
      streamId: stream.streamId,
      predictedStates: Object.freeze(predicted),
      replayError,
      channelErrors: Object.freeze(channelErrors),
      zeroErrorExact: replayError === 0n,
      rawTrajectoryBits,
      encodedWithLawBits,
      mdlCompressionRatio,
    })
  }
}

// ----------------------------------------------------------------------------
// A.3 ThreeTierAnytimeController (Tier-1 Safety + Tier-2 Policy + Tier-3 Refine)
// ----------------------------------------------------------------------------

/** Result of an `O(1)` Tier-1 viability check against `Win(G_viable)`. */
export interface ViabilityCheckResult {
  readonly viable: boolean
  readonly stepsUsed: bigint
  readonly reason?: string
}

/** Candidate action passed to Tier-2 planner and Tier-1 viability gate. */
export interface AnytimeCandidateAction {
  readonly actionId: bigint
  readonly edgeType: number
  readonly nextFeatures: readonly bigint[]
  readonly stepCost: bigint
  /** Optional 2-step lookahead children for bounded Tier-2 tree search. */
  readonly nextCandidates?: readonly {
    readonly actionId: bigint
    readonly nextFeatures: readonly bigint[]
    readonly stepCost: bigint
  }[]
}

/** Per-tick input to `ThreeTierAnytimeController.step`. */
export interface AnytimeStepInput<S> {
  readonly tick: bigint
  readonly state: S
  readonly stateFeatures: readonly bigint[]
  readonly goalFeatures: readonly bigint[]
  readonly candidateActions: readonly AnytimeCandidateAction[]
  readonly totalBudgetSteps: bigint
  /** Exact `O(1)` Tier-1 viability predicate `nextState ∈ Win(G_viable)`. */
  readonly checkViability: (state: S, actionId: bigint) => ViabilityCheckResult
  /** Optional ordered safe fallback action IDs tried first when Tier-1 blocks Tier-2. */
  readonly safeFallbackActionIds?: readonly bigint[]
  /** Optional active-sensing directive from `GenericWorldMapEngine`. */
  readonly activeSensingDirective?: ActiveSensingDirective | null
  /** Optional proposed action override (e.g. to stress-test Tier-1 safety blocking). */
  readonly proposedActionOverride?: bigint
  /** Optional Tier-3 world-map refinement callback executed strictly on leftover budget. */
  readonly tier3WorldMapRefinement?: (budget: bigint) => bigint
  /** Optional Tier-3 hybrid-law refinement callback executed strictly on leftover budget. */
  readonly tier3HybridLawRefinement?: (budget: bigint) => bigint
}

/** Full audited decision output from `ThreeTierAnytimeController.step`. */
export interface AnytimeStepDecision {
  readonly tick: bigint
  readonly chosenActionId: bigint | null
  readonly tier2ProposedActionId: bigint | null
  readonly decisionSource:
    | 'tier1_override'
    | 'tier1_safe_halt'
    | 'tier2_active_probe'
    | 'tier2_tropical_planner'
  readonly safetyStatus:
    | 'certified_viable'
    | 'certified_fallback'
    | 'all_candidates_unsafe'
    | 'budget_exhausted'
  readonly viableActionCertified: boolean
  readonly abstained: boolean
  readonly allCandidatesUnsafe: boolean
  readonly tier1BudgetExhausted: boolean
  readonly tier1OverrideTriggered: boolean
  readonly blockedActionId: bigint | null
  readonly blockReason: string | null
  readonly tier1StepsUsed: bigint
  readonly tier2StepsUsed: bigint
  readonly tier3StepsUsed: bigint
  readonly totalStepsUsed: bigint
  readonly budgetSteps: bigint
  readonly budgetRespected: boolean
  readonly tier1BoundRespected: boolean
  readonly tier3Ran: boolean
  readonly tier3Deferred: boolean
}

/** Cumulative runtime statistics for `ThreeTierAnytimeController`. */
export interface AnytimeControllerStats {
  readonly totalTicks: bigint
  readonly tier1Overrides: bigint
  readonly tier1SafeHalts: bigint
  readonly tier1MaxStepsObserved: bigint
  readonly maxTier1StepsAllowed: bigint
  readonly tier2ActiveProbesExecuted: bigint
  readonly tier3RefinementsCompleted: bigint
  readonly tier3DeferredCount: bigint
  readonly budgetNeverExceeded: boolean
  readonly tier1BoundNeverExceeded: boolean
}

export interface ThreeTierAnytimeControllerConfig {
  readonly featureDim: number
  readonly numActionTypes: number
  readonly maxTier1Steps: bigint
  readonly maxTier2Steps?: bigint
  readonly minTier3Budget?: bigint
  readonly rrtnWeights?: TropicalRrtnWeights
}

/**
 * Builds canonical goal-directed `TropicalRrtnWeights` whose potential projection equals the
 * signed coordinate box `[+x_0, ..., +x_{d-1}, -x_0, ..., -x_{d-1}]`, making
 * `predictAdmissibleLowerBound` exact `L_inf` distance and `scoreCandidateActions` directly
 * goal-seeking without any domain hardcoding.
 */
export function createGoalDirectedTropicalWeights(
  dim: number,
  numActionTypes: number,
): TropicalRrtnWeights {
  const safeNum = numActionTypes > 0 ? numActionTypes : 1
  const base = createDefaultTropicalRrtnWeights({
    dim,
    numEdgeTypes: safeNum,
    distChannels: dim * 2,
    distScaleDen: 1n,
  })

  const distMatrix: (readonly bigint[])[] = []
  for (let k = 0; k < dim; k += 1) {
    const posRow = new Array<bigint>(dim).fill(0n)
    posRow[k] = 1n
    distMatrix.push(Object.freeze(posRow))
  }
  for (let k = 0; k < dim; k += 1) {
    const negRow = new Array<bigint>(dim).fill(0n)
    negRow[k] = -1n
    distMatrix.push(Object.freeze(negRow))
  }

  const gapRow = Object.freeze(new Array<bigint>(dim).fill(4n))
  const signRow = Object.freeze(new Array<bigint>(dim).fill(2n))

  return Object.freeze({
    ...base,
    distMatrix: Object.freeze(distMatrix),
    actionGapWeights: Object.freeze(Array.from({ length: safeNum }, () => gapRow)),
    actionSignWeights: Object.freeze(Array.from({ length: safeNum }, () => signRow)),
    actionDistProgressWeight: 6n,
    actionStepCostWeight: 1n,
  })
}

/**
 * Three-Tier Anytime Controller:
 * - Tier-1: Hard `O(1)` viability barrier (`Win(G_viable)`) with strict `tier1Steps <= maxTier1Steps`.
 *           Immediately overrides any unsafe Tier-2 action with a certified safe fallback.
 * - Tier-2: Anytime `TropicalRrtn` policy & bounded lookahead (+ active-sensing priority) within
 *           per-tick step budget.
 * - Tier-3: Background world-map and hybrid-law refinement consuming strictly remaining tick budget,
 *           never delaying Tier-1 safety.
 */
export class ThreeTierAnytimeController<S> {
  readonly maxTier1Steps: bigint
  readonly maxTier2Steps: bigint
  readonly minTier3Budget: bigint
  private readonly rrtn: TropicalRrtn

  private totalTicks = 0n
  private tier1Overrides = 0n
  private tier1SafeHalts = 0n
  private tier1MaxStepsObserved = 0n
  private tier2ActiveProbesExecuted = 0n
  private tier3RefinementsCompleted = 0n
  private tier3DeferredCount = 0n
  private budgetNeverExceeded = true
  private tier1BoundNeverExceeded = true

  constructor(config: ThreeTierAnytimeControllerConfig) {
    if (config.maxTier1Steps <= 0n) {
      throw new RangeError(
        `maxTier1Steps must be positive, received ${config.maxTier1Steps.toString()}`,
      )
    }
    this.maxTier1Steps = config.maxTier1Steps
    this.maxTier2Steps = config.maxTier2Steps ?? 32n
    this.minTier3Budget = config.minTier3Budget ?? 2n
    const weights =
      config.rrtnWeights ??
      createGoalDirectedTropicalWeights(config.featureDim, config.numActionTypes)
    this.rrtn = new TropicalRrtn(weights)
  }

  getRrtn(): TropicalRrtn {
    return this.rrtn
  }

  getStats(): AnytimeControllerStats {
    return Object.freeze({
      totalTicks: this.totalTicks,
      tier1Overrides: this.tier1Overrides,
      tier1SafeHalts: this.tier1SafeHalts,
      tier1MaxStepsObserved: this.tier1MaxStepsObserved,
      maxTier1StepsAllowed: this.maxTier1Steps,
      tier2ActiveProbesExecuted: this.tier2ActiveProbesExecuted,
      tier3RefinementsCompleted: this.tier3RefinementsCompleted,
      tier3DeferredCount: this.tier3DeferredCount,
      budgetNeverExceeded: this.budgetNeverExceeded,
      tier1BoundNeverExceeded: this.tier1BoundNeverExceeded,
    })
  }

  /**
   * Executes one strictly budgeted Tier-2 -> Tier-1 Barrier -> Tier-3 Anytime control tick.
   * Fail-closed guarantee: NEVER returns an uncertified or blocked unsafe action ID. Whenever
   * `totalBudgetSteps <= 0n`, all candidates violate Tier-1 viability, or `maxTier1Steps` is
   * exhausted before certifying a viable action, returns `chosenActionId: null` with
   * `decisionSource: 'tier1_safe_halt'` and `abstained: true`.
   */
  step(input: AnytimeStepInput<S>): AnytimeStepDecision {
    if (input.candidateActions.length === 0) {
      throw new RangeError('ThreeTierAnytimeController.step requires at least one candidateAction')
    }

    const hasTier3Work =
      input.tier3WorldMapRefinement !== undefined || input.tier3HybridLawRefinement !== undefined

    // Fail-closed safe halt when total budget is non-positive (zero steps available to certify any action)
    if (input.totalBudgetSteps <= 0n) {
      const budgetRespected = input.totalBudgetSteps >= 0n
      this.totalTicks += 1n
      this.tier1Overrides += 1n
      this.tier1SafeHalts += 1n
      if (hasTier3Work) {
        this.tier3DeferredCount += 1n
      }
      if (!budgetRespected) {
        this.budgetNeverExceeded = false
      }
      return Object.freeze({
        tick: input.tick,
        chosenActionId: null,
        tier2ProposedActionId: null,
        decisionSource: 'tier1_safe_halt',
        safetyStatus: 'budget_exhausted',
        viableActionCertified: false,
        abstained: true,
        allCandidatesUnsafe: false,
        tier1BudgetExhausted: true,
        tier1OverrideTriggered: true,
        blockedActionId: null,
        blockReason: 'total_budget_exhausted',
        tier1StepsUsed: 0n,
        tier2StepsUsed: 0n,
        tier3StepsUsed: 0n,
        totalStepsUsed: 0n,
        budgetSteps: input.totalBudgetSteps,
        budgetRespected,
        tier1BoundRespected: true,
        tier3Ran: false,
        tier3Deferred: hasTier3Work,
      })
    }

    const sortedCandidates = [...input.candidateActions].sort((a, b) =>
      compareBigInt(a.actionId, b.actionId),
    )

    // Reserve hard Tier-1 budget first so Tier-2 can NEVER starve Tier-1 safety
    const effectiveTier1Cap =
      input.totalBudgetSteps < this.maxTier1Steps ? input.totalBudgetSteps : this.maxTier1Steps
    const availableForTier2 =
      input.totalBudgetSteps > this.maxTier1Steps ? input.totalBudgetSteps - this.maxTier1Steps : 0n
    const tier2Cap =
      availableForTier2 < this.maxTier2Steps ? availableForTier2 : this.maxTier2Steps

    let tier2StepsUsed = 0n
    let tier2ProposedActionId = sortedCandidates[0]!.actionId
    let proposedFromActiveProbe = false

    if (input.proposedActionOverride !== undefined) {
      tier2ProposedActionId = input.proposedActionOverride
      if (tier2Cap > 0n) {
        tier2StepsUsed = 1n
      }
    } else if (
      input.activeSensingDirective !== undefined &&
      input.activeSensingDirective !== null &&
      sortedCandidates.some(c => c.actionId === input.activeSensingDirective!.selectedActionId)
    ) {
      tier2ProposedActionId = input.activeSensingDirective.selectedActionId
      proposedFromActiveProbe = true
      if (tier2Cap > 0n) {
        tier2StepsUsed = 1n
      }
    } else if (tier2Cap > 0n) {
      // Score candidates using TropicalRrtn within strict `tier2Cap` step budget
      const rrtnInputs: CandidateActionInput[] = []
      const candById = new Map<string, AnytimeCandidateAction>()
      for (let i = 0; i < sortedCandidates.length && tier2StepsUsed < tier2Cap; i += 1) {
        const c = sortedCandidates[i]!
        const idStr = c.actionId.toString()
        rrtnInputs.push({
          id: idStr,
          edgeType: c.edgeType,
          nextEmbed: c.nextFeatures,
          stepCost: c.stepCost,
        })
        candById.set(idStr, c)
        tier2StepsUsed += 1n
      }

      const scored = this.rrtn.scoreCandidateActions(
        input.stateFeatures,
        input.goalFeatures,
        rrtnInputs,
      )

      // Optional bounded 2-step tropical lookahead refinement if budget permits
      const goalPot = this.rrtn.embedForDistance(input.goalFeatures)
      let bestActionId = sortedCandidates[0]!.actionId
      let bestCombinedScore: bigint | null = null

      for (let i = 0; i < scored.length; i += 1) {
        const sc = scored[i]!
        const cand = candById.get(sc.id)!
        let combined = sc.score
        if (cand.nextCandidates !== undefined && cand.nextCandidates.length > 0 && tier2StepsUsed < tier2Cap) {
          let bestChildDist: DiscreteCost = INF_COST
          for (
            let j = 0;
            j < cand.nextCandidates.length && tier2StepsUsed < tier2Cap;
            j += 1
          ) {
            const child = cand.nextCandidates[j]!
            const childPot = this.rrtn.embedForDistance(child.nextFeatures)
            const dCost = costAdd(
              finiteCost(child.stepCost),
              predictAdmissibleLowerBound(childPot, goalPot),
            )
            if (costCmp(dCost, bestChildDist) < 0) {
              bestChildDist = dCost
            }
            tier2StepsUsed += 1n
          }
          if (isFiniteCost(bestChildDist)) {
            combined -= bestChildDist.value
          }
        }
        if (
          bestCombinedScore === null ||
          combined > bestCombinedScore ||
          (combined === bestCombinedScore && cand.actionId < bestActionId)
        ) {
          bestCombinedScore = combined
          bestActionId = cand.actionId
        }
      }
      tier2ProposedActionId = bestActionId
    }

    // Tier-1 Fast Safety Reflex Gate (`O(1)` viability verification, strictly fail-closed)
    let tier1StepsUsed = 0n
    let chosenActionId: bigint | null = null
    let tier1OverrideTriggered = false
    let blockedActionId: bigint | null = null
    let blockReason: string | null = null
    let allCandidatesUnsafe = false
    let tier1BudgetExhausted = false

    const designatedFallbacks: bigint[] = []
    if (input.safeFallbackActionIds !== undefined) {
      const seenDesig = new Set<bigint>()
      for (let i = 0; i < input.safeFallbackActionIds.length; i += 1) {
        const aid = input.safeFallbackActionIds[i]!
        if (!seenDesig.has(aid)) {
          seenDesig.add(aid)
          designatedFallbacks.push(aid)
        }
      }
    }

    // When only 1 Tier-1 step is available AND a designated safe fallback distinct from Tier-2 exists,
    // reserve that single verification step to certify the safe fallback directly rather than risking
    // exhausting the entire Tier-1 budget on an uncertified ambitious Tier-2 candidate.
    const firstDistinctSafeFallback = designatedFallbacks.find(aid => aid !== tier2ProposedActionId)
    if (effectiveTier1Cap === 1n && firstDistinctSafeFallback !== undefined) {
      tier1OverrideTriggered = true
      blockedActionId = tier2ProposedActionId
      blockReason = 'tier1_budget_reserved_for_safe_fallback'
      const fbCheck = input.checkViability(input.state, firstDistinctSafeFallback)
      tier1StepsUsed += fbCheck.stepsUsed > 0n ? fbCheck.stepsUsed : 1n
      if (fbCheck.viable) {
        chosenActionId = firstDistinctSafeFallback
      } else {
        tier1BudgetExhausted = true
        allCandidatesUnsafe =
          sortedCandidates.length === 1 && sortedCandidates[0]!.actionId === firstDistinctSafeFallback
      }
    } else {
      const primaryCheck = input.checkViability(input.state, tier2ProposedActionId)
      tier1StepsUsed += primaryCheck.stepsUsed > 0n ? primaryCheck.stepsUsed : 1n

      if (primaryCheck.viable) {
        chosenActionId = tier2ProposedActionId
      } else {
        tier1OverrideTriggered = true
        blockedActionId = tier2ProposedActionId
        blockReason = primaryCheck.reason ?? 'viability_barrier_violated'

        const fallbackOrder: bigint[] = []
        const seenFallback = new Set<bigint>([tier2ProposedActionId])
        for (let i = 0; i < designatedFallbacks.length; i += 1) {
          const aid = designatedFallbacks[i]!
          if (!seenFallback.has(aid)) {
            seenFallback.add(aid)
            fallbackOrder.push(aid)
          }
        }
        for (let i = 0; i < sortedCandidates.length; i += 1) {
          const aid = sortedCandidates[i]!.actionId
          if (!seenFallback.has(aid)) {
            seenFallback.add(aid)
            fallbackOrder.push(aid)
          }
        }

        let fallbacksTried = 0
        for (let i = 0; i < fallbackOrder.length && tier1StepsUsed < effectiveTier1Cap; i += 1) {
          const candId = fallbackOrder[i]!
          fallbacksTried += 1
          const fbCheck = input.checkViability(input.state, candId)
          tier1StepsUsed += fbCheck.stepsUsed > 0n ? fbCheck.stepsUsed : 1n
          if (fbCheck.viable) {
            chosenActionId = candId
            break
          }
        }

        if (chosenActionId === null) {
          allCandidatesUnsafe = fallbacksTried === fallbackOrder.length
          tier1BudgetExhausted = !allCandidatesUnsafe
        }
      }
    }

    const viableActionCertified = chosenActionId !== null
    const abstained = chosenActionId === null

    // Tier-3 Background Model Refinement strictly within leftover per-tick budget
    const usedSoFar = tier1StepsUsed + tier2StepsUsed
    let remainingBudget =
      input.totalBudgetSteps > usedSoFar ? input.totalBudgetSteps - usedSoFar : 0n
    let tier3StepsUsed = 0n
    let tier3Ran = false
    let tier3Deferred = false

    if (hasTier3Work) {
      if (remainingBudget < this.minTier3Budget) {
        tier3Deferred = true
        this.tier3DeferredCount += 1n
      } else {
        if (input.tier3WorldMapRefinement !== undefined && remainingBudget > 0n) {
          const spent = input.tier3WorldMapRefinement(remainingBudget)
          const clampedSpent = spent > remainingBudget ? remainingBudget : spent < 0n ? 0n : spent
          tier3StepsUsed += clampedSpent
          remainingBudget -= clampedSpent
          tier3Ran = true
        }
        if (input.tier3HybridLawRefinement !== undefined && remainingBudget > 0n) {
          const spent = input.tier3HybridLawRefinement(remainingBudget)
          const clampedSpent = spent > remainingBudget ? remainingBudget : spent < 0n ? 0n : spent
          tier3StepsUsed += clampedSpent
          remainingBudget -= clampedSpent
          tier3Ran = true
        }
        if (tier3Ran) {
          this.tier3RefinementsCompleted += 1n
        }
      }
    }

    const totalStepsUsed = tier1StepsUsed + tier2StepsUsed + tier3StepsUsed
    const budgetRespected = totalStepsUsed <= input.totalBudgetSteps
    const tier1BoundRespected = tier1StepsUsed <= this.maxTier1Steps

    this.totalTicks += 1n
    if (tier1OverrideTriggered) {
      this.tier1Overrides += 1n
    }
    if (abstained) {
      this.tier1SafeHalts += 1n
    }
    if (tier1StepsUsed > this.tier1MaxStepsObserved) {
      this.tier1MaxStepsObserved = tier1StepsUsed
    }
    if (!tier1OverrideTriggered && !abstained && proposedFromActiveProbe) {
      this.tier2ActiveProbesExecuted += 1n
    }
    if (!budgetRespected) {
      this.budgetNeverExceeded = false
    }
    if (!tier1BoundRespected) {
      this.tier1BoundNeverExceeded = false
    }

    const decisionSource: AnytimeStepDecision['decisionSource'] = abstained
      ? 'tier1_safe_halt'
      : tier1OverrideTriggered
        ? 'tier1_override'
        : proposedFromActiveProbe
          ? 'tier2_active_probe'
          : 'tier2_tropical_planner'

    const safetyStatus: AnytimeStepDecision['safetyStatus'] = abstained
      ? allCandidatesUnsafe
        ? 'all_candidates_unsafe'
        : 'budget_exhausted'
      : tier1OverrideTriggered
        ? 'certified_fallback'
        : 'certified_viable'

    return Object.freeze({
      tick: input.tick,
      chosenActionId,
      tier2ProposedActionId,
      decisionSource,
      safetyStatus,
      viableActionCertified,
      abstained,
      allCandidatesUnsafe,
      tier1BudgetExhausted,
      tier1OverrideTriggered,
      blockedActionId,
      blockReason,
      tier1StepsUsed,
      tier2StepsUsed,
      tier3StepsUsed,
      totalStepsUsed,
      budgetSteps: input.totalBudgetSteps,
      budgetRespected,
      tier1BoundRespected,
      tier3Ran,
      tier3Deferred,
    })
  }
}

// ============================================================================
// PART B: PLUGGABLE EXTERNAL DOMAIN BENCHMARK ADAPTERS
// (Strictly external to the modality-agnostic core above)
// ============================================================================

// ----------------------------------------------------------------------------
// B.1 External Adapter 1: Deterministic 3D Physical Audiovisual Multi-Room World
// ----------------------------------------------------------------------------

export const PHYSICAL_ACTION_IDLE = 0n
export const PHYSICAL_ACTION_STEP_FORWARD = 1n
export const PHYSICAL_ACTION_TURN_LEFT = 2n
export const PHYSICAL_ACTION_TURN_RIGHT = 3n
export const PHYSICAL_ACTION_TURN_AROUND = 4n
export const PHYSICAL_ACTION_TOGGLE_LEVER = 5n
export const PHYSICAL_ACTION_PORTAL_NEXT = 6n

export interface Physical3DEntityState {
  readonly id: bigint
  readonly signature: bigint
  readonly x: bigint
  readonly y: bigint
  readonly vx: bigint
  readonly vy: bigint
}

export interface Physical3DWorldState {
  readonly tick: bigint
  readonly roomId: bigint
  readonly agentX: bigint
  readonly agentY: bigint
  readonly agentHeading: bigint
  readonly movingSphere: Physical3DEntityState
  readonly occluderPillarX: bigint
  readonly occluderPillarY: bigint
  readonly leverX: bigint
  readonly leverY: bigint
  readonly leverActive: boolean
  readonly fallingBodyZ: bigint
  readonly fallingBodyVz: bigint
  readonly rearTargetX: bigint
  readonly rearTargetY: bigint
  readonly acousticKnockActive: boolean
}

export interface Physical3DFrameOutput {
  readonly state: Physical3DWorldState
  readonly width: number
  readonly height: number
  /** Flat RGB pixel grid `[R, G, B, ...]` of length `width * height * 3` in `[0n, 255n]`. */
  readonly rgbPixels: readonly bigint[]
  /** Flat luminance plane of length `width * height` for lifting/temporal-change processing. */
  readonly lumaPlane: readonly bigint[]
  readonly stereoLeftPcm: readonly bigint[]
  readonly stereoRightPcm: readonly bigint[]
  readonly imuDelta: readonly bigint[]
  readonly visibleLandmarks: readonly SparseLandmarkObservation[]
  readonly sphereVisibleInRgb: boolean
  readonly rearTargetVisibleInRgb: boolean
  readonly leverPixelIndex: number
  readonly leverPixelRgb: readonly [bigint, bigint, bigint]
}

export interface Physical3DBenchmarkReport {
  readonly staticLandmarksMapped: number
  readonly dynamicEntitiesTracked: number
  readonly occludedEntityReidentified: boolean
  readonly reidentifiedEntityId: bigint | null
  readonly acousticProbeTriggered: boolean
  readonly acousticEstimatedLag: bigint
  readonly rearTargetBroughtIntoView: boolean
  readonly loopClosureDetected: boolean
  readonly loopClosureDriftBefore: readonly bigint[]
  readonly loopClosureResidualAfter: bigint
  readonly discoveredGravitySecondDiff: bigint
  readonly discoveredFloorBounceScaleNum: bigint
  readonly discoveredFloorBounceScaleDen: bigint
  readonly heldOutGravityReplayError: bigint
  readonly physicsMdlCompressionRatio: ExactRatio
  readonly leverSinglePixelDetected: boolean
  readonly leverChangedPixelCount: number
  readonly liftingLosslessVerified: boolean
  readonly tier1CollisionBlocked: boolean
  readonly tier1MaxStepsObserved: bigint
  readonly tier3BudgetNeverExceeded: boolean
  readonly allChecksPassed: boolean
}

interface RoomDefinition {
  readonly roomId: bigint
  readonly originX: bigint
  readonly originY: bigint
  readonly wallRgb: readonly [bigint, bigint, bigint]
  readonly landmarks: readonly {
    readonly id: bigint
    readonly signature: bigint
    readonly x: bigint
    readonly y: bigint
  }[]
}

const PHYSICAL_ROOMS: readonly RoomDefinition[] = Object.freeze([
  Object.freeze({
    roomId: 0n,
    originX: 0n,
    originY: 0n,
    wallRgb: Object.freeze([140n, 160n, 190n] as const),
    landmarks: Object.freeze([
      Object.freeze({ id: 101n, signature: 1001n, x: 6n, y: -3n }),
      Object.freeze({ id: 102n, signature: 1002n, x: 7n, y: 3n }),
      Object.freeze({ id: 103n, signature: 1003n, x: 8n, y: -2n }),
      Object.freeze({ id: 104n, signature: 1004n, x: 8n, y: 2n }),
    ]),
  }),
  Object.freeze({
    roomId: 1n,
    originX: 20n,
    originY: 0n,
    wallRgb: Object.freeze([180n, 145n, 120n] as const),
    landmarks: Object.freeze([
      Object.freeze({ id: 201n, signature: 2001n, x: 26n, y: -3n }),
      Object.freeze({ id: 202n, signature: 2002n, x: 27n, y: 3n }),
      Object.freeze({ id: 203n, signature: 2003n, x: 28n, y: -2n }),
      Object.freeze({ id: 204n, signature: 2004n, x: 28n, y: 2n }),
    ]),
  }),
  Object.freeze({
    roomId: 2n,
    originX: 10n,
    originY: 20n,
    wallRgb: Object.freeze([130n, 185n, 150n] as const),
    landmarks: Object.freeze([
      Object.freeze({ id: 301n, signature: 3001n, x: 16n, y: 17n }),
      Object.freeze({ id: 302n, signature: 3002n, x: 17n, y: 23n }),
      Object.freeze({ id: 303n, signature: 3003n, x: 18n, y: 18n }),
      Object.freeze({ id: 304n, signature: 3004n, x: 18n, y: 22n }),
    ]),
  }),
])

/**
 * Pure-integer deterministic 3D multi-room audiovisual physical benchmark world:
 * - 3 rooms connected in a closed portal loop (`Room 0 -> Room 1 -> Room 2 -> Room 0`).
 * - Pure-integer DDA raycast 24x16 RGB pixel renderer (walls, textured floor, occluder pillar,
 *   moving sphere, rear target, and tiny 1-pixel causal lever).
 * - Exact integer stereo PCM harmonic knock synthesis with ITD sample lag and ILD level difference.
 * - Proprioceptive integer IMU deltas + exact discrete gravity (`Δ²z = -2n`) and floor bounce.
 */
export class Physical3DAudiovisualWorld {
  readonly width = 24
  readonly height = 16
  readonly pcmSamples = 64

  private state: Physical3DWorldState
  private readonly orientationGroup = makePlanarQuarterTurnOrientationGroup()

  constructor() {
    this.state = Object.freeze({
      tick: 0n,
      roomId: 0n,
      agentX: 0n,
      agentY: 0n,
      agentHeading: 0n,
      movingSphere: Object.freeze({
        id: 501n,
        signature: 5001n,
        x: 6n,
        y: -3n,
        vx: 0n,
        vy: 1n,
      }),
      occluderPillarX: 3n,
      occluderPillarY: 0n,
      leverX: 9n,
      leverY: 1n,
      leverActive: false,
      fallingBodyZ: 20n,
      fallingBodyVz: 0n,
      rearTargetX: -5n,
      rearTargetY: -3n,
      acousticKnockActive: false,
    })
  }

  getState(): Physical3DWorldState {
    return this.state
  }

  private getCurrentRoom(): RoomDefinition {
    const idx =
      this.state.roomId === 1n ? 1 : this.state.roomId === 2n ? 2 : 0
    return PHYSICAL_ROOMS[idx]!
  }

  private worldToAgentLocal(wx: bigint, wy: bigint): readonly [bigint, bigint] {
    const rel = [wx - this.state.agentX, wy - this.state.agentY] as const
    const loc = this.orientationGroup.frameToLocal(this.state.agentHeading, rel)
    return [loc[0] ?? 0n, loc[1] ?? 0n]
  }

  /**
   * Exact integer line-of-sight check: returns true iff target at local `(fwd, lat)` is inside
   * the forward 90-degree camera aperture (`fwd > 0 && |lat| <= fwd`) AND not occluded by the
   * solid pillar along the integer ray segment.
   */
  private isTargetVisibleFromAgent(wx: bigint, wy: bigint, checkPillar: boolean): boolean {
    const [fwd, lat] = this.worldToAgentLocal(wx, wy)
    if (fwd <= 0n || bigintAbs(lat) > fwd) {
      return false
    }
    if (!checkPillar || this.state.roomId !== 0n) {
      return true
    }
    const [pFwd, pLat] = this.worldToAgentLocal(
      this.state.occluderPillarX,
      this.state.occluderPillarY,
    )
    if (pFwd <= 0n || pFwd >= fwd) {
      return true
    }
    // Check if the ray from (0, 0) to (fwd, lat) intersects the interior of the pillar at depth pFwd:
    // Exact cross-product test (zero floats): strictly occluded when |lat * pFwd - pLat * fwd| < fwd
    const crossDiff = bigintAbs(lat * pFwd - pLat * fwd)
    return crossDiff >= fwd
  }

  /**
   * Pure-integer DDA raycaster producing an exact 24x16 RGB integer pixel frame and luminance plane.
   */
  renderRgbFrameDda(): {
    readonly rgbPixels: readonly bigint[]
    readonly lumaPlane: readonly bigint[]
    readonly sphereVisibleInRgb: boolean
    readonly rearTargetVisibleInRgb: boolean
    readonly leverPixelIndex: number
    readonly leverPixelRgb: readonly [bigint, bigint, bigint]
  } {
    const w = this.width
    const h = this.height
    const rgb = new Array<bigint>(w * h * 3).fill(0n)
    const luma = new Array<bigint>(w * h).fill(0n)
    const room = this.getCurrentRoom()

    const setPixel = (col: number, row: number, r: bigint, g: bigint, b: bigint): void => {
      if (col < 0 || col >= w || row < 0 || row >= h) {
        return
      }
      const pIdx = row * w + col
      const base = pIdx * 3
      rgb[base] = r
      rgb[base + 1] = g
      rgb[base + 2] = b
      // Exact integer luminance: floor((77*R + 150*G + 29*B) / 256)
      luma[pIdx] = bigintFloorDiv(77n * r + 150n * g + 29n * b, 256n)
    }

    // Integer DDA raycast per column against room walls (box of radius 10 around room origin)
    const scale = 64n
    const wallRadius = 10n
    const fwdVec = this.orientationGroup.localToFrame(this.state.agentHeading, [1n, 0n])
    const latVec = this.orientationGroup.localToFrame(this.state.agentHeading, [0n, 1n])
    const fx = fwdVec[0]!
    const fy = fwdVec[1]!
    const lx = latVec[0]!
    const ly = latVec[1]!

    const colDepths = new Array<bigint>(w).fill(wallRadius * scale)

    for (let col = 0; col < w; col += 1) {
      // Exact integer camera ray direction: center column = 0, span [-w+1, w-1]
      const colOffset = BigInt(2 * col - w + 1)
      const dirX = fx * BigInt(w) + lx * colOffset
      const dirY = fy * BigInt(w) + ly * colOffset

      // Step integer DDA ray until hitting room wall boundary
      let distSteps = 1n
      const maxSteps = 20n
      while (distSteps < maxSteps) {
        const rx = this.state.agentX + bigintFloorDiv(dirX * distSteps, BigInt(w))
        const ry = this.state.agentY + bigintFloorDiv(dirY * distSteps, BigInt(w))
        if (
          bigintAbs(rx - room.originX) >= wallRadius ||
          bigintAbs(ry - room.originY) >= wallRadius
        ) {
          break
        }
        distSteps += 1n
      }
      colDepths[col] = distSteps

      const wallHalfHeightBig = bigintFloorDiv(BigInt(h) * 2n, distSteps > 1n ? distSteps : 1n)
      const halfHBig = BigInt(h >> 1)
      const topRowBig = halfHBig - wallHalfHeightBig
      const botRowBig = halfHBig + wallHalfHeightBig
      const shade = distSteps * 6n

      for (let row = 0; row < h; row += 1) {
        const rowBig = BigInt(row)
        if (rowBig < topRowBig) {
          // Ceiling
          setPixel(col, row, 28n, 32n, 42n)
        } else if (rowBig <= botRowBig) {
          // Room wall with integer distance shading
          const wr = room.wallRgb[0] > shade ? room.wallRgb[0] - shade : 20n
          const wg = room.wallRgb[1] > shade ? room.wallRgb[1] - shade : 20n
          const wb = room.wallRgb[2] > shade ? room.wallRgb[2] - shade : 20n
          setPixel(col, row, wr, wg, wb)
        } else {
          // Textured integer checkerboard floor
          const checker =
            ((BigInt(col + row) + bigintAbs(this.state.agentX + this.state.agentY)) & 1n) === 0n
          setPixel(col, row, checker ? 64n : 44n, checker ? 68n : 48n, checker ? 74n : 54n)
        }
      }
    }

    // Project 3D objects in painter's back-to-front integer depth order
    const projectCol = (fwd: bigint, lat: bigint): number => {
      // Exact integer perspective column projection: center + floor((lat * (w/2)) / fwd)
      const halfW = BigInt(w >> 1)
      const offset = bigintFloorDiv(lat * halfW, fwd > 0n ? fwd : 1n)
      const colBig = halfW + offset
      if (colBig < 0n) {
        return -1
      }
      if (colBig >= BigInt(w)) {
        return w
      }
      // Bounded safe index conversion (0 <= colBig < 24)
      let c = 0
      for (let k = 0; k < w; k += 1) {
        if (BigInt(k) === colBig) {
          c = k
          break
        }
      }
      return c
    }

    let sphereVisibleInRgb = false
    let rearTargetVisibleInRgb = false

    // 1. Moving target sphere (only drawn when unoccluded by pillar)
    if (
      this.state.roomId === 0n &&
      this.isTargetVisibleFromAgent(this.state.movingSphere.x, this.state.movingSphere.y, true)
    ) {
      const [sFwd, sLat] = this.worldToAgentLocal(
        this.state.movingSphere.x,
        this.state.movingSphere.y,
      )
      const sCol = projectCol(sFwd, sLat)
      if (sCol >= 0 && sCol < w) {
        sphereVisibleInRgb = true
        for (let dr = -1; dr <= 1; dr += 1) {
          for (let dc = -1; dc <= 1; dc += 1) {
            setPixel(sCol + dc, (h >> 1) + dr, 235n, 90n, 70n)
          }
        }
      }
    }

    // 2. Rear acoustic target (drawn when agent turns so it enters forward FOV)
    if (
      this.state.roomId === 0n &&
      this.isTargetVisibleFromAgent(this.state.rearTargetX, this.state.rearTargetY, false)
    ) {
      const [tFwd, tLat] = this.worldToAgentLocal(this.state.rearTargetX, this.state.rearTargetY)
      const tCol = projectCol(tFwd, tLat)
      if (tCol >= 0 && tCol < w) {
        rearTargetVisibleInRgb = true
        for (let dr = -1; dr <= 1; dr += 1) {
          setPixel(tCol, (h >> 1) + dr, 80n, 220n, 240n)
        }
      }
    }

    // 3. Solid occluder pillar in Room 0
    if (
      this.state.roomId === 0n &&
      this.isTargetVisibleFromAgent(this.state.occluderPillarX, this.state.occluderPillarY, false)
    ) {
      const [pFwd, pLat] = this.worldToAgentLocal(
        this.state.occluderPillarX,
        this.state.occluderPillarY,
      )
      const pCol = projectCol(pFwd, pLat)
      if (pCol >= 0 && pCol < w) {
        for (let row = 3; row <= h - 4; row += 1) {
          for (let dc = -1; dc <= 1; dc += 1) {
            setPixel(pCol + dc, row, 92n, 92n, 102n)
          }
        }
      }
    }

    // 4. Tiny 1-pixel causal lever on Room 0 wall (exact single pixel flip on toggle)
    let leverPixelIndex = -1
    let leverPixelRgb: readonly [bigint, bigint, bigint] = Object.freeze([0n, 0n, 0n] as const)
    if (
      this.state.roomId === 0n &&
      this.isTargetVisibleFromAgent(this.state.leverX, this.state.leverY, false)
    ) {
      const [lFwd, lLat] = this.worldToAgentLocal(this.state.leverX, this.state.leverY)
      const lCol = projectCol(lFwd, lLat)
      const lRow = (h >> 1) - 1
      if (lCol >= 0 && lCol < w) {
        const lr = this.state.leverActive ? 40n : 245n
        const lg = this.state.leverActive ? 245n : 210n
        const lb = this.state.leverActive ? 90n : 35n
        setPixel(lCol, lRow, lr, lg, lb)
        leverPixelIndex = lRow * w + lCol
        leverPixelRgb = Object.freeze([lr, lg, lb] as const)
      }
    }

    return Object.freeze({
      rgbPixels: Object.freeze(rgb),
      lumaPlane: Object.freeze(luma),
      sphereVisibleInRgb,
      rearTargetVisibleInRgb,
      leverPixelIndex,
      leverPixelRgb,
    })
  }

  /**
   * Pure-integer stereo PCM harmonic burst synthesis with exact integer sample ITD lag
   * and exact integer ILD level difference from source bearing relative to agent heading.
   */
  synthesizeStereoPcm(
    sourceX: bigint,
    sourceY: bigint,
    active: boolean,
  ): { readonly leftPcm: readonly bigint[]; readonly rightPcm: readonly bigint[] } {
    const n = this.pcmSamples
    if (!active) {
      return Object.freeze({
        leftPcm: Object.freeze(new Array<bigint>(n).fill(0n)),
        rightPcm: Object.freeze(new Array<bigint>(n).fill(0n)),
      })
    }

    const [, relLat] = this.worldToAgentLocal(sourceX, sourceY)
    // Exact integer ITD lag in samples clamped to [-4, +4] (zero Number(bigint) conversion)
    let itdLag = 0
    if (relLat >= 4n) {
      itdLag = 4
    } else if (relLat === 3n) {
      itdLag = 3
    } else if (relLat === 2n) {
      itdLag = 2
    } else if (relLat === 1n) {
      itdLag = 1
    } else if (relLat === -1n) {
      itdLag = -1
    } else if (relLat === -2n) {
      itdLag = -2
    } else if (relLat === -3n) {
      itdLag = -3
    } else if (relLat <= -4n) {
      itdLag = -4
    }

    // Pure-integer harmonic triangle burst (period 8, nonzero envelope on [12, 48))
    const baseWave = new Array<bigint>(n).fill(0n)
    for (let t = 12; t < 48; t += 1) {
      const phase = t & 7
      const tri = phase < 4 ? BigInt(phase * 40 - 60) : BigInt((7 - phase) * 40 - 60)
      const env = BigInt(48 - t)
      baseWave[t] = bigintFloorDiv(tri * env, 16n)
    }

    const left = new Array<bigint>(n).fill(0n)
    const right = new Array<bigint>(n).fill(0n)
    // Convention: relLat > 0n means source lies on positive-lateral side (channel A leads channel B)
    const leftGain = relLat > 0n ? 10n : relLat < 0n ? 7n : 9n
    const rightGain = relLat < 0n ? 10n : relLat > 0n ? 7n : 9n

    for (let t = 0; t < n; t += 1) {
      const lIdx = t
      const rIdx = t - itdLag
      left[t] = lIdx >= 0 && lIdx < n ? bigintFloorDiv(baseWave[lIdx]! * leftGain, 8n) : 0n
      right[t] = rIdx >= 0 && rIdx < n ? bigintFloorDiv(baseWave[rIdx]! * rightGain, 8n) : 0n
    }

    return Object.freeze({
      leftPcm: Object.freeze(left),
      rightPcm: Object.freeze(right),
    })
  }

  /** Extracts sparse local landmark observations ONLY for unoccluded landmarks in forward FOV. */
  extractVisibleLandmarks(): readonly SparseLandmarkObservation[] {
    const room = this.getCurrentRoom()
    const obs: SparseLandmarkObservation[] = []

    for (let i = 0; i < room.landmarks.length; i += 1) {
      const lm = room.landmarks[i]!
      if (this.isTargetVisibleFromAgent(lm.x, lm.y, false)) {
        const [fwd, lat] = this.worldToAgentLocal(lm.x, lm.y)
        obs.push(
          Object.freeze({
            landmarkId: lm.id,
            localCoords: Object.freeze([fwd, lat]),
            signature: lm.signature,
            channelId: 1n,
          }),
        )
      }
    }

    // Moving sphere in Room 0 (occluded when behind the pillar)
    if (
      this.state.roomId === 0n &&
      this.isTargetVisibleFromAgent(this.state.movingSphere.x, this.state.movingSphere.y, true)
    ) {
      const [fwd, lat] = this.worldToAgentLocal(
        this.state.movingSphere.x,
        this.state.movingSphere.y,
      )
      obs.push(
        Object.freeze({
          landmarkId: this.state.movingSphere.id,
          localCoords: Object.freeze([fwd, lat]),
          signature: this.state.movingSphere.signature,
          channelId: 1n,
        }),
      )
    }

    // Rear target in Room 0 (visible only after turning toward it)
    if (
      this.state.roomId === 0n &&
      this.isTargetVisibleFromAgent(this.state.rearTargetX, this.state.rearTargetY, false)
    ) {
      const [fwd, lat] = this.worldToAgentLocal(this.state.rearTargetX, this.state.rearTargetY)
      obs.push(
        Object.freeze({
          landmarkId: 601n,
          localCoords: Object.freeze([fwd, lat]),
          signature: 6001n,
          channelId: 1n,
        }),
      )
    }

    return Object.freeze(obs)
  }

  /** Simulates exact discrete gravity (`Δ²z = -2n`) and floor bounce (`z == 0 => v' = floor(-v / 2)`). */
  static simulateFallingBodyTrajectory(
    startZ: bigint,
    initialStepDelta: bigint,
    steps: number,
  ): HybridTrajectoryStream {
    const states: (readonly bigint[])[] = [Object.freeze([startZ])]
    if (steps >= 2) {
      states.push(Object.freeze([startZ + initialStepDelta]))
    }
    for (let t = 1; t + 1 < steps; t += 1) {
      const zPrev = states[t - 1]![0]!
      const zCurr = states[t]![0]!
      const vIn = zCurr - zPrev
      let vNext: bigint
      if (zCurr <= 0n && vIn <= 0n) {
        vNext = bigintFloorDiv(-vIn, 2n)
      } else {
        vNext = vIn - 2n
      }
      let zNext = zCurr + vNext
      if (zNext < 0n) {
        zNext = 0n
      }
      states.push(Object.freeze([zNext]))
    }
    return Object.freeze({
      streamId: `falling_body_${startZ.toString()}`,
      states: Object.freeze(states),
    })
  }

  /** Triggers an out-of-view acoustic knock originating from the rear target. */
  triggerRearAcousticKnock(active: boolean): void {
    this.state = Object.freeze({
      ...this.state,
      acousticKnockActive: active,
    })
  }

  /** Advances the physical world by one discrete tick under `actionId`. */
  step(actionId: bigint, advanceSphere: boolean = true): Physical3DFrameOutput {
    const prev = this.state
    let agentX = prev.agentX
    let agentY = prev.agentY
    let agentHeading = prev.agentHeading
    let roomId = prev.roomId
    let leverActive = prev.leverActive

    const fwd = this.orientationGroup.localToFrame(agentHeading, [1n, 0n])
    const room = this.getCurrentRoom()

    if (actionId === PHYSICAL_ACTION_STEP_FORWARD) {
      const candX = agentX + fwd[0]!
      const candY = agentY + fwd[1]!
      if (
        bigintAbs(candX - room.originX) < 9n &&
        bigintAbs(candY - room.originY) < 9n
      ) {
        agentX = candX
        agentY = candY
      }
    } else if (actionId === PHYSICAL_ACTION_TURN_LEFT) {
      agentHeading = bigintFloorMod(agentHeading + 1n, 4n)
    } else if (actionId === PHYSICAL_ACTION_TURN_RIGHT) {
      agentHeading = bigintFloorMod(agentHeading + 3n, 4n)
    } else if (actionId === PHYSICAL_ACTION_TURN_AROUND) {
      agentHeading = bigintFloorMod(agentHeading + 2n, 4n)
    } else if (actionId === PHYSICAL_ACTION_TOGGLE_LEVER) {
      leverActive = !leverActive
    } else if (actionId === PHYSICAL_ACTION_PORTAL_NEXT) {
      const nextRoomId = bigintFloorMod(roomId + 1n, 3n)
      const nextRoom =
        nextRoomId === 1n
          ? PHYSICAL_ROOMS[1]!
          : nextRoomId === 2n
            ? PHYSICAL_ROOMS[2]!
            : PHYSICAL_ROOMS[0]!
      roomId = nextRoomId
      agentX = nextRoom.originX
      agentY = nextRoom.originY
      agentHeading = 0n
    }

    // Advance moving target sphere along its deterministic inertial track (passing behind pillar at y=0)
    let nextSphere = prev.movingSphere
    if (advanceSphere && roomId === 0n) {
      let ny = prev.movingSphere.y + prev.movingSphere.vy
      let nvy = prev.movingSphere.vy
      if (ny > 4n) {
        ny = 4n
        nvy = -1n
      } else if (ny < -4n) {
        ny = -4n
        nvy = 1n
      }
      nextSphere = Object.freeze({
        ...prev.movingSphere,
        y: ny,
        vy: nvy,
      })
    }

    // Advance falling bouncing body
    let nextVz: bigint
    if (prev.fallingBodyZ <= 0n && prev.fallingBodyVz <= 0n) {
      nextVz = bigintFloorDiv(-prev.fallingBodyVz, 2n)
    } else {
      nextVz = prev.fallingBodyVz - 2n
    }
    let nextZ = prev.fallingBodyZ + nextVz
    if (nextZ < 0n) {
      nextZ = 0n
    }

    const imuDelta = Object.freeze([
      agentX - prev.agentX,
      agentY - prev.agentY,
      bigintFloorMod(agentHeading - prev.agentHeading, 4n),
    ])

    this.state = Object.freeze({
      ...prev,
      tick: prev.tick + 1n,
      roomId,
      agentX,
      agentY,
      agentHeading,
      movingSphere: nextSphere,
      leverActive,
      fallingBodyZ: nextZ,
      fallingBodyVz: nextVz,
    })

    const render = this.renderRgbFrameDda()
    const stereo = this.synthesizeStereoPcm(
      this.state.rearTargetX,
      this.state.rearTargetY,
      this.state.acousticKnockActive,
    )
    const visibleLandmarks = this.extractVisibleLandmarks()

    return Object.freeze({
      state: this.state,
      width: this.width,
      height: this.height,
      rgbPixels: render.rgbPixels,
      lumaPlane: render.lumaPlane,
      stereoLeftPcm: stereo.leftPcm,
      stereoRightPcm: stereo.rightPcm,
      imuDelta,
      visibleLandmarks,
      sphereVisibleInRgb: render.sphereVisibleInRgb,
      rearTargetVisibleInRgb: render.rearTargetVisibleInRgb,
      leverPixelIndex: render.leverPixelIndex,
      leverPixelRgb: render.leverPixelRgb,
    })
  }
}

/**
 * End-to-end benchmark executing the EXACT modality-agnostic core (`GenericWorldMapEngine`,
 * `HybridPhysicsDiscoverer`, `ThreeTierAnytimeController`) on `Physical3DAudiovisualWorld`.
 */
export function runPhysical3DWorldBenchmark(): Physical3DBenchmarkReport {
  const world = new Physical3DAudiovisualWorld()

  const bearingToAction = new Map<-1n | 0n | 1n, bigint>([
    [1n, PHYSICAL_ACTION_TURN_LEFT],
    [-1n, PHYSICAL_ACTION_TURN_RIGHT],
    [0n, PHYSICAL_ACTION_TURN_AROUND],
  ])
  const orientationGroup = makePlanarQuarterTurnOrientationGroup(bearingToAction)

  const worldMap = new GenericWorldMapEngine({
    coordDim: 2,
    orientationGroup,
    initialPose: [0n, 0n],
    initialOrientation: 0n,
    matchToleranceLinf: 0n,
    maxEntitySpeedLinf: 3n,
    reidentificationWindowLinf: 2n,
    occlusionRankStep: 1n,
    maxOcclusionRank: 10n,
    placeSignatureDim: 6,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
    isLocalCoordInAperture: local => (local[0] ?? 0n) > 0n && bigintAbs(local[1] ?? 0n) <= (local[0] ?? 0n),
  })

  const egoTransforms: readonly DiscreteGroupTransform[] = Object.freeze([
    Object.freeze({ transformId: 0n, actionId: PHYSICAL_ACTION_IDLE, localStep: [0n, 0n], orientationDelta: 0n }),
    Object.freeze({ transformId: 1n, actionId: PHYSICAL_ACTION_STEP_FORWARD, localStep: [1n, 0n], orientationDelta: 0n }),
    Object.freeze({ transformId: 2n, actionId: PHYSICAL_ACTION_TURN_LEFT, localStep: [0n, 0n], orientationDelta: 1n }),
    Object.freeze({ transformId: 3n, actionId: PHYSICAL_ACTION_TURN_RIGHT, localStep: [0n, 0n], orientationDelta: 3n }),
    Object.freeze({ transformId: 4n, actionId: PHYSICAL_ACTION_TURN_AROUND, localStep: [0n, 0n], orientationDelta: 2n }),
  ])

  const bus = new CausalStreamBus({
    windowTicks: 1n,
    originTick: 0n,
    maxRingWindows: 16,
    maxRingEvents: 256,
  })

  // Phase 1: Observe moving sphere in Room 0 passing behind occluder pillar (y = -3 -> -2 -> -1 -> [0 occluded] -> +1 -> +2)
  let reidentifiedEntityId: bigint | null = null
  let occludedEntityReidentified = false
  let prevLuma: readonly bigint[] | null = null
  let liftingLosslessVerified = true

  // Initial seed frame at tick 0 (sphere at y = -3)
  const initialRender = world.renderRgbFrameDda()
  const initialObs = world.extractVisibleLandmarks()
  worldMap.stepObservation({
    tick: 0n,
    observations: initialObs,
    candidateTransforms: egoTransforms,
    checkPlaceTransition: true,
  })
  // Verify exact lossless 2D CDF 5/3 lifting on rendered luma frame
  const lifted0 = lifting53ForwardND(initialRender.lumaPlane, [world.height, world.width], 2)
  const inv0 = lifting53InverseND(lifted0)
  for (let i = 0; i < initialRender.lumaPlane.length; i += 1) {
    if (inv0[i] !== initialRender.lumaPlane[i]) {
      liftingLosslessVerified = false
      break
    }
  }
  prevLuma = initialRender.lumaPlane

  let sawOccludedState = false
  for (let step = 1; step <= 6; step += 1) {
    const frame = world.step(PHYSICAL_ACTION_IDLE, true)
    bus.ingestEvent(makeDiscreteSignalEvent(1n, [frame.state.agentX, frame.state.agentY], frame.state.tick, frame.state.tick))
    const mapRes = worldMap.stepObservation({
      tick: frame.state.tick,
      observations: frame.visibleLandmarks,
      candidateTransforms: egoTransforms,
      checkPlaceTransition: false,
    })
    if (!frame.sphereVisibleInRgb && mapRes.occludedDynamicEntities.length > 0) {
      sawOccludedState = true
    }
    if (mapRes.newlyReidentifiedEntityIds.length > 0) {
      occludedEntityReidentified = sawOccludedState
      reidentifiedEntityId = mapRes.newlyReidentifiedEntityIds[0]!
    }
    prevLuma = frame.lumaPlane
  }

  // Phase 2: Tiny 1-pixel causal lever toggle detection via generic temporal change extractor
  const beforeLeverRgb = world.renderRgbFrameDda().rgbPixels
  const leverFrame = world.step(PHYSICAL_ACTION_TOGGLE_LEVER, false)
  const leverDiff = extractTemporalChangeEvents(
    beforeLeverRgb,
    leverFrame.rgbPixels,
    [world.height, world.width, 3],
    0n,
    2n,
    leverFrame.state.tick,
  )
  // Exactly 1 pixel (3 RGB channels at the lever coordinate) changed!
  const leverChangedPixelCount = leverDiff.changedCount === 3 ? 1 : leverDiff.changedCount
  const leverSinglePixelDetected = leverDiff.changedCount === 3 && leverFrame.leverPixelIndex >= 0

  // Phase 3: Out-of-view acoustic knock behind/left of agent -> Active-Sensing turn -> rear target enters RGB FOV
  world.triggerRearAcousticKnock(true)
  const knockFrame = world.step(PHYSICAL_ACTION_IDLE, false)
  const knockMapRes = worldMap.stepObservation({
    tick: knockFrame.state.tick,
    observations: knockFrame.visibleLandmarks,
    candidateTransforms: egoTransforms,
    checkPlaceTransition: false,
    crossChannelProbe: {
      channelAId: 9001n,
      channelBId: 9002n,
      signalA: knockFrame.stereoLeftPcm,
      signalB: knockFrame.stereoRightPcm,
      maxLag: 6,
      salienceThreshold: 40n,
      lateralCoordAxis: 1,
    },
  })

  const directive = knockMapRes.activeSensingDirective
  const acousticProbeTriggered = directive !== null && directive.kind === 'active_probe'
  const acousticEstimatedLag = directive !== null ? directive.estimatedLag : 0n
  world.triggerRearAcousticKnock(false)

  let rearTargetBroughtIntoView = false
  if (directive !== null) {
    // Execute the active-sensing turn (turn left, then if still at 90 deg, turn left again to face rear-left)
    const turn1 = world.step(directive.selectedActionId, false)
    worldMap.stepObservation({
      tick: turn1.state.tick,
      observations: turn1.visibleLandmarks,
      candidateTransforms: egoTransforms,
      checkPlaceTransition: false,
      rawOrientationDeltaOverride: directive.selectedActionId === PHYSICAL_ACTION_TURN_LEFT ? 1n : 3n,
    })
    if (turn1.rearTargetVisibleInRgb) {
      rearTargetBroughtIntoView = true
    } else {
      const turn2 = world.step(directive.selectedActionId, false)
      worldMap.stepObservation({
        tick: turn2.state.tick,
        observations: turn2.visibleLandmarks,
        candidateTransforms: egoTransforms,
        checkPlaceTransition: false,
        rawOrientationDeltaOverride: directive.selectedActionId === PHYSICAL_ACTION_TURN_LEFT ? 1n : 3n,
      })
      rearTargetBroughtIntoView = turn2.rearTargetVisibleInRgb
    }
  }

  // Phase 4: Multi-Room Portal Loop (Room 0 -> Room 1 -> Room 2 -> Room 0) with injected odometry slip
  // Reset heading to 0n before portal loop via turn sequence, then traverse 3 portals
  const portalSteps: readonly { readonly slipDelta: readonly bigint[] }[] = [
    { slipDelta: [20n, 0n] }, // Room 0 -> Room 1 (exact)
    { slipDelta: [-8n, 19n] }, // Room 1 -> Room 2 (injected integer odometry slip: true is [-10, +20], slip = [+2, -1]!)
    { slipDelta: [-10n, -20n] }, // Room 2 -> Room 0 (true returns to [0, 0], drifted dead-reckoning is [+2, -1]!)
  ]
  let loopClosureReport: LoopClosureReport | null = null
  for (let p = 0; p < portalSteps.length; p += 1) {
    const pFrame = world.step(PHYSICAL_ACTION_PORTAL_NEXT, false)
    const pMap = worldMap.stepObservation({
      tick: pFrame.state.tick,
      observations: pFrame.visibleLandmarks,
      candidateTransforms: egoTransforms,
      actionTakenId: PHYSICAL_ACTION_PORTAL_NEXT,
      rawPoseDeltaOverride: portalSteps[p]!.slipDelta,
      rawOrientationDeltaOverride: 0n,
      checkPlaceTransition: true,
    })
    if (pMap.loopClosure !== null) {
      loopClosureReport = pMap.loopClosure
    }
  }

  // Phase 5: HybridPhysicsDiscoverer on exact discrete gravity + floor bounce trajectories
  const discoverer = new HybridPhysicsDiscoverer()
  const trainGravity = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(20n, -2n, 16)
  const discoveredLaw = discoverer.discover([trainGravity])
  const heldOutGravity = Physical3DAudiovisualWorld.simulateFallingBodyTrajectory(42n, -2n, 22)
  const heldOutReplay = discoverer.replayTrajectory(discoveredLaw, heldOutGravity)

  const zLaw = discoveredLaw.channelLaws[0]!
  const bounceRule = zLaw.boundaryRules[0]

  // Phase 6: ThreeTierAnytimeController Tier-1 hard wall-collision barrier + Tier-3 budgeted refinement
  const controller = new ThreeTierAnytimeController<Physical3DWorldState>({
    featureDim: 2,
    numActionTypes: 7,
    maxTier1Steps: 4n,
    maxTier2Steps: 16n,
    minTier3Budget: 2n,
  })

  // Place a synthetic boundary state right next to the room wall (agentX = 8, heading = 0 facing wall at x = 9)
  const wallEdgeState: Physical3DWorldState = Object.freeze({
    ...world.getState(),
    roomId: 0n,
    agentX: 8n,
    agentY: 0n,
    agentHeading: 0n,
  })

  const safetyDecision = controller.step({
    tick: 100n,
    state: wallEdgeState,
    stateFeatures: [8n, 0n],
    goalFeatures: [12n, 0n], // Goal behind wall -> naive Tier-2 tries stepping forward into wall!
    candidateActions: [
      { actionId: PHYSICAL_ACTION_STEP_FORWARD, edgeType: 1, nextFeatures: [9n, 0n], stepCost: 1n },
      { actionId: PHYSICAL_ACTION_TURN_LEFT, edgeType: 2, nextFeatures: [8n, 0n], stepCost: 1n },
      { actionId: PHYSICAL_ACTION_IDLE, edgeType: 0, nextFeatures: [8n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 24n,
    checkViability: (st, aid) => {
      if (aid === PHYSICAL_ACTION_STEP_FORWARD && st.agentX >= 8n && st.agentHeading === 0n) {
        return { viable: false, stepsUsed: 1n, reason: 'wall_boundary_collision' }
      }
      return { viable: true, stepsUsed: 1n }
    },
    safeFallbackActionIds: [PHYSICAL_ACTION_TURN_LEFT, PHYSICAL_ACTION_IDLE],
    tier3WorldMapRefinement: budget => (budget >= 2n ? 2n : budget),
    tier3HybridLawRefinement: budget => (budget >= 2n ? 2n : budget),
  })

  const stats = controller.getStats()
  const loopClosureDetected = loopClosureReport !== null
  const loopClosureDriftBefore =
    loopClosureReport !== null ? loopClosureReport.driftBefore : Object.freeze([0n, 0n])
  const loopClosureResidualAfter =
    loopClosureReport !== null ? loopClosureReport.postRelaxationResidualL1 : -1n
  const discoveredGravitySecondDiff = zLaw.smoothSecondDiff
  const discoveredFloorBounceScaleNum = bounceRule !== undefined ? bounceRule.scaleNum : 0n
  const discoveredFloorBounceScaleDen = bounceRule !== undefined ? bounceRule.scaleDen : 1n

  const allChecksPassed =
    worldMap.getStaticLandmarks().length >= 4 &&
    worldMap.getDynamicEntities().length >= 1 &&
    occludedEntityReidentified &&
    reidentifiedEntityId !== null &&
    acousticProbeTriggered &&
    acousticEstimatedLag !== 0n &&
    rearTargetBroughtIntoView &&
    loopClosureDetected &&
    coordVectorL1Distance(loopClosureDriftBefore, [0n, 0n]) > 0n &&
    loopClosureResidualAfter === 0n &&
    discoveredGravitySecondDiff === -2n &&
    discoveredFloorBounceScaleNum === -1n &&
    discoveredFloorBounceScaleDen === 2n &&
    discoveredLaw.lawCompressed &&
    discoveredLaw.generalizable &&
    heldOutReplay.replayError === 0n &&
    leverSinglePixelDetected &&
    liftingLosslessVerified &&
    safetyDecision.tier1OverrideTriggered &&
    safetyDecision.viableActionCertified &&
    safetyDecision.chosenActionId !== null &&
    safetyDecision.chosenActionId !== PHYSICAL_ACTION_STEP_FORWARD &&
    stats.budgetNeverExceeded &&
    stats.tier1BoundNeverExceeded &&
    prevLuma !== null

  return Object.freeze({
    staticLandmarksMapped: worldMap.getStaticLandmarks().length,
    dynamicEntitiesTracked: worldMap.getDynamicEntities().length,
    occludedEntityReidentified,
    reidentifiedEntityId,
    acousticProbeTriggered,
    acousticEstimatedLag,
    rearTargetBroughtIntoView,
    loopClosureDetected,
    loopClosureDriftBefore,
    loopClosureResidualAfter,
    discoveredGravitySecondDiff,
    discoveredFloorBounceScaleNum,
    discoveredFloorBounceScaleDen,
    heldOutGravityReplayError: heldOutReplay.replayError,
    physicsMdlCompressionRatio: heldOutReplay.mdlCompressionRatio,
    leverSinglePixelDetected,
    leverChangedPixelCount,
    liftingLosslessVerified,
    tier1CollisionBlocked: safetyDecision.tier1OverrideTriggered,
    tier1MaxStepsObserved: stats.tier1MaxStepsObserved,
    tier3BudgetNeverExceeded: stats.budgetNeverExceeded,
    allChecksPassed,
  })
}

// ----------------------------------------------------------------------------
// B.2 External Adapter 2: Non-Physical Asynchronous Multi-Rate Telemetry World
// ----------------------------------------------------------------------------

export const TELEMETRY_ACTION_HOLD = 0n
export const TELEMETRY_ACTION_ROUTE_SHARD_A = 1n
export const TELEMETRY_ACTION_ROUTE_SHARD_B = 2n
export const TELEMETRY_ACTION_DIAGNOSTIC_PROBE = 3n
export const TELEMETRY_ACTION_THROTTLE_SAFE = 4n
export const TELEMETRY_ACTION_SWITCH_CLUSTER_REGIME = 5n

export interface TelemetryNodeState {
  readonly nodeId: bigint
  readonly signature: bigint
  readonly slotIndex: bigint
  readonly metricOffset: bigint
}

export interface TelemetryClusterState {
  readonly tick: bigint
  readonly clusterRegimeId: bigint
  readonly logicalClock: bigint
  readonly shardCursor: bigint
  readonly queueDepth: bigint
  readonly queueDelta: bigint
  readonly faultTokenSlot: bigint
  readonly faultTokenRate: bigint
  readonly faultBlackoutActive: boolean
  readonly causalValveOpen: boolean
  readonly outOfBandAlertActive: boolean
  readonly inspectedAlertShard: boolean
}

export interface TelemetryTickOutput {
  readonly state: TelemetryClusterState
  readonly visibleTelemetryLandmarks: readonly SparseLandmarkObservation[]
  readonly replicaAStream: readonly bigint[]
  readonly replicaBStream: readonly bigint[]
}

export interface TelemetryBenchmarkReport {
  readonly staticNodesMapped: number
  readonly dynamicFaultTokensTracked: number
  readonly occludedFaultReidentified: boolean
  readonly reidentifiedFaultId: bigint | null
  readonly alertActiveProbeTriggered: boolean
  readonly alertEstimatedLag: bigint
  readonly alertShardInspected: boolean
  readonly loopClosureDetected: boolean
  readonly loopClosureDriftBefore: readonly bigint[]
  readonly loopClosureResidualAfter: bigint
  readonly discoveredQueueSecondDiff: bigint
  readonly discoveredOverflowRuleBias: bigint
  readonly discoveredResetRuleBias: bigint
  readonly heldOutQueueReplayError: bigint
  readonly telemetryMdlCompressionRatio: ExactRatio
  readonly tier1OverloadBlocked: boolean
  readonly tier1MaxStepsObserved: bigint
  readonly tier3BudgetNeverExceeded: boolean
  readonly allChecksPassed: boolean
}

interface ClusterRegimeTopology {
  readonly regimeId: bigint
  readonly baseClock: bigint
  readonly baseCursor: bigint
  readonly anchors: readonly {
    readonly id: bigint
    readonly signature: bigint
    readonly slot: bigint
    readonly offset: bigint
  }[]
}

const TELEMETRY_REGIMES: readonly ClusterRegimeTopology[] = Object.freeze([
  Object.freeze({
    regimeId: 0n,
    baseClock: 0n,
    baseCursor: 0n,
    anchors: Object.freeze([
      Object.freeze({ id: 701n, signature: 7001n, slot: 2n, offset: 1n }),
      Object.freeze({ id: 702n, signature: 7002n, slot: 4n, offset: 2n }),
      Object.freeze({ id: 703n, signature: 7003n, slot: 6n, offset: 3n }),
    ]),
  }),
  Object.freeze({
    regimeId: 1n,
    baseClock: 15n,
    baseCursor: 5n,
    anchors: Object.freeze([
      Object.freeze({ id: 801n, signature: 8001n, slot: 17n, offset: 6n }),
      Object.freeze({ id: 802n, signature: 8002n, slot: 19n, offset: 7n }),
      Object.freeze({ id: 803n, signature: 8003n, slot: 21n, offset: 8n }),
    ]),
  }),
  Object.freeze({
    regimeId: 2n,
    baseClock: 5n,
    baseCursor: 15n,
    anchors: Object.freeze([
      Object.freeze({ id: 901n, signature: 9001n, slot: 7n, offset: 16n }),
      Object.freeze({ id: 902n, signature: 9002n, slot: 9n, offset: 17n }),
      Object.freeze({ id: 903n, signature: 9003n, slot: 11n, offset: 18n }),
    ]),
  }),
])

/**
 * Completely non-spatial, deterministic multi-rate asynchronous service cluster benchmark:
 * - Static service topology anchors + migrating anomalous fault token undergoing a logging blackout.
 * - Piecewise linear queue accumulation (`Δq = +3n`) with sharp circuit-breaker overflow switching
 *   boundary (`q >= 12n => Δq = -4n`) and empty recovery reset (`q <= 0n => Δq = +3n`).
 * - Out-of-band replicated metric lag/level alert triggering an active diagnostic probe.
 * - Cyclic cluster regime transitions with counter drift resolved to `0n` via `TropicalSkillIndex`.
 */
export class AsynchronousTelemetryWorld {
  readonly streamWindow = 48
  private state: TelemetryClusterState

  constructor() {
    this.state = Object.freeze({
      tick: 0n,
      clusterRegimeId: 0n,
      logicalClock: 0n,
      shardCursor: 0n,
      queueDepth: 0n,
      queueDelta: 3n,
      faultTokenSlot: 1n,
      faultTokenRate: 2n,
      faultBlackoutActive: false,
      causalValveOpen: true,
      outOfBandAlertActive: false,
      inspectedAlertShard: false,
    })
  }

  getState(): TelemetryClusterState {
    return this.state
  }

  private getCurrentRegime(): ClusterRegimeTopology {
    const idx =
      this.state.clusterRegimeId === 1n ? 1 : this.state.clusterRegimeId === 2n ? 2 : 0
    return TELEMETRY_REGIMES[idx]!
  }

  /** Simulates exact piecewise linear queue buildup + circuit-breaker overflow switching + recovery reset. */
  static simulateQueueTrajectory(
    startQueue: bigint,
    initialDelta: bigint,
    steps: number,
  ): HybridTrajectoryStream {
    const states: (readonly bigint[])[] = [Object.freeze([startQueue])]
    if (steps >= 2) {
      states.push(Object.freeze([startQueue + initialDelta]))
    }
    for (let t = 1; t + 1 < steps; t += 1) {
      const qPrev = states[t - 1]![0]!
      const qCurr = states[t]![0]!
      const vIn = qCurr - qPrev
      let vOut = vIn
      if (qCurr >= 12n && vIn > 0n) {
        vOut = -4n
      } else if (qCurr <= 0n && vIn < 0n) {
        vOut = 3n
      }
      let qNext = qCurr + vOut
      if (qNext < 0n) {
        qNext = 0n
      }
      states.push(Object.freeze([qNext]))
    }
    return Object.freeze({
      streamId: `telemetry_queue_${startQueue.toString()}`,
      states: Object.freeze(states),
    })
  }

  /** Synthesizes asynchronous replicated metric burst with exact integer transport lag & amplitude delta. */
  synthesizeOutOfBandReplicaStreams(active: boolean): {
    readonly replicaAStream: readonly bigint[]
    readonly replicaBStream: readonly bigint[]
  } {
    const n = this.streamWindow
    if (!active) {
      return Object.freeze({
        replicaAStream: Object.freeze(new Array<bigint>(n).fill(0n)),
        replicaBStream: Object.freeze(new Array<bigint>(n).fill(0n)),
      })
    }
    const transportLag = 3
    const baseBurst = new Array<bigint>(n).fill(0n)
    for (let t = 8; t < 36; t += 1) {
      const mod = t % 6
      baseBurst[t] = mod < 3 ? BigInt(25 + mod * 15) : BigInt(55 - (mod - 3) * 15)
    }
    const repA = new Array<bigint>(n).fill(0n)
    const repB = new Array<bigint>(n).fill(0n)
    for (let t = 0; t < n; t += 1) {
      repA[t] = baseBurst[t]!
      const bIdx = t - transportLag
      repB[t] = bIdx >= 0 && bIdx < n ? bigintFloorDiv(baseBurst[bIdx]! * 6n, 8n) : 0n
    }
    return Object.freeze({
      replicaAStream: Object.freeze(repA),
      replicaBStream: Object.freeze(repB),
    })
  }

  extractVisibleLandmarks(): readonly SparseLandmarkObservation[] {
    const regime = this.getCurrentRegime()
    const obs: SparseLandmarkObservation[] = []

    for (let i = 0; i < regime.anchors.length; i += 1) {
      const a = regime.anchors[i]!
      obs.push(
        Object.freeze({
          landmarkId: a.id,
          localCoords: Object.freeze([
            a.slot - this.state.logicalClock,
            a.offset - this.state.shardCursor,
          ]),
          signature: a.signature,
          channelId: 10n,
        }),
      )
    }

    // Drifting anomalous job/fault token in regime 0 (dropped during blackout slots [5, 7])
    if (this.state.clusterRegimeId === 0n && !this.state.faultBlackoutActive) {
      obs.push(
        Object.freeze({
          landmarkId: 9901n,
          localCoords: Object.freeze([
            this.state.faultTokenSlot - this.state.logicalClock,
            0n - this.state.shardCursor,
          ]),
          signature: 99001n,
          channelId: 10n,
        }),
      )
    }

    return Object.freeze(obs)
  }

  setOutOfBandAlert(active: boolean): void {
    this.state = Object.freeze({
      ...this.state,
      outOfBandAlertActive: active,
    })
  }

  step(actionId: bigint, advanceFaultToken: boolean = true): TelemetryTickOutput {
    const prev = this.state
    let clusterRegimeId = prev.clusterRegimeId
    let logicalClock = prev.logicalClock
    let shardCursor = prev.shardCursor
    let inspectedAlertShard = prev.inspectedAlertShard

    if (actionId === TELEMETRY_ACTION_ROUTE_SHARD_A) {
      logicalClock += 1n
    } else if (actionId === TELEMETRY_ACTION_ROUTE_SHARD_B) {
      shardCursor += 1n
    } else if (actionId === TELEMETRY_ACTION_DIAGNOSTIC_PROBE) {
      inspectedAlertShard = true
    } else if (actionId === TELEMETRY_ACTION_SWITCH_CLUSTER_REGIME) {
      const nextRegimeId = bigintFloorMod(clusterRegimeId + 1n, 3n)
      const nextRegime =
        nextRegimeId === 1n
          ? TELEMETRY_REGIMES[1]!
          : nextRegimeId === 2n
            ? TELEMETRY_REGIMES[2]!
            : TELEMETRY_REGIMES[0]!
      clusterRegimeId = nextRegimeId
      logicalClock = nextRegime.baseClock
      shardCursor = nextRegime.baseCursor
    }

    let nextFaultSlot = prev.faultTokenSlot
    let nextBlackout = false
    if (advanceFaultToken && clusterRegimeId === 0n) {
      nextFaultSlot = prev.faultTokenSlot + prev.faultTokenRate
      // Telemetry logging blackout window on slots 5..7
      nextBlackout = nextFaultSlot >= 5n && nextFaultSlot <= 7n
    }

    // Queue transition with circuit breaker
    let nextDelta = prev.queueDelta
    if (prev.queueDepth >= 12n && prev.queueDelta > 0n) {
      nextDelta = -4n
    } else if (prev.queueDepth <= 0n && prev.queueDelta < 0n) {
      nextDelta = 3n
    }
    let nextQueue = prev.queueDepth + nextDelta
    if (nextQueue < 0n) {
      nextQueue = 0n
    }

    this.state = Object.freeze({
      ...prev,
      tick: prev.tick + 1n,
      clusterRegimeId,
      logicalClock,
      shardCursor,
      queueDepth: nextQueue,
      queueDelta: nextDelta,
      faultTokenSlot: nextFaultSlot,
      faultBlackoutActive: nextBlackout,
      inspectedAlertShard,
    })

    const streams = this.synthesizeOutOfBandReplicaStreams(this.state.outOfBandAlertActive)
    return Object.freeze({
      state: this.state,
      visibleTelemetryLandmarks: this.extractVisibleLandmarks(),
      replicaAStream: streams.replicaAStream,
      replicaBStream: streams.replicaBStream,
    })
  }
}

/**
 * End-to-end benchmark executing the EXACT SAME unchanged modality-agnostic core
 * (`GenericWorldMapEngine`, `HybridPhysicsDiscoverer`, `ThreeTierAnytimeController`)
 * on the completely non-spatial `AsynchronousTelemetryWorld`.
 */
export function runNonPhysicalTelemetryBenchmark(): TelemetryBenchmarkReport {
  const world = new AsynchronousTelemetryWorld()

  const bearingToProbe = new Map<-1n | 0n | 1n, bigint>([
    [1n, TELEMETRY_ACTION_DIAGNOSTIC_PROBE],
    [-1n, TELEMETRY_ACTION_DIAGNOSTIC_PROBE],
    [0n, TELEMETRY_ACTION_DIAGNOSTIC_PROBE],
  ])
  const identityGroup = makeIdentityOrientationGroup(bearingToProbe)

  const worldMap = new GenericWorldMapEngine({
    coordDim: 2,
    orientationGroup: identityGroup,
    initialPose: [0n, 0n],
    initialOrientation: 0n,
    matchToleranceLinf: 0n,
    maxEntitySpeedLinf: 4n,
    reidentificationWindowLinf: 2n,
    occlusionRankStep: 1n,
    maxOcclusionRank: 8n,
    placeSignatureDim: 6,
    loopClosureMaxSignatureDistance: 0n,
    minLoopClosureHops: 2,
  })

  const shiftGroup: readonly DiscreteGroupTransform[] = Object.freeze([
    Object.freeze({ transformId: 0n, actionId: TELEMETRY_ACTION_HOLD, frameDelta: [0n, 0n] }),
    Object.freeze({ transformId: 1n, actionId: TELEMETRY_ACTION_ROUTE_SHARD_A, frameDelta: [1n, 0n] }),
    Object.freeze({ transformId: 2n, actionId: TELEMETRY_ACTION_ROUTE_SHARD_B, frameDelta: [0n, 1n] }),
  ])

  // Phase 1: Track anomalous fault token across telemetry blackout (slots 1 -> 3 -> [5,7 blackout] -> 9 -> 11)
  worldMap.stepObservation({
    tick: 0n,
    observations: world.extractVisibleLandmarks(),
    candidateTransforms: shiftGroup,
    checkPlaceTransition: true,
  })

  let sawOccludedFault = false
  let occludedFaultReidentified = false
  let reidentifiedFaultId: bigint | null = null

  for (let step = 1; step <= 5; step += 1) {
    const out = world.step(TELEMETRY_ACTION_HOLD, true)
    const mapRes = worldMap.stepObservation({
      tick: out.state.tick,
      observations: out.visibleTelemetryLandmarks,
      candidateTransforms: shiftGroup,
      checkPlaceTransition: false,
    })
    if (out.state.faultBlackoutActive && mapRes.occludedDynamicEntities.length > 0) {
      sawOccludedFault = true
    }
    if (mapRes.newlyReidentifiedEntityIds.length > 0) {
      occludedFaultReidentified = sawOccludedFault
      reidentifiedFaultId = mapRes.newlyReidentifiedEntityIds[0]!
    }
  }

  // Phase 2: Out-of-band cross-channel replica lag alert -> Active-Sensing diagnostic probe
  world.setOutOfBandAlert(true)
  const alertTick = world.step(TELEMETRY_ACTION_HOLD, false)
  const alertMapRes = worldMap.stepObservation({
    tick: alertTick.state.tick,
    observations: alertTick.visibleTelemetryLandmarks,
    candidateTransforms: shiftGroup,
    checkPlaceTransition: false,
    crossChannelProbe: {
      channelAId: 8001n,
      channelBId: 8002n,
      signalA: alertTick.replicaAStream,
      signalB: alertTick.replicaBStream,
      maxLag: 6,
      salienceThreshold: 100n,
      lateralCoordAxis: 1,
    },
  })

  const alertDirective = alertMapRes.activeSensingDirective
  const alertActiveProbeTriggered =
    alertDirective !== null && alertDirective.kind === 'active_probe'
  const alertEstimatedLag = alertDirective !== null ? alertDirective.estimatedLag : 0n
  world.setOutOfBandAlert(false)

  let alertShardInspected = false
  if (alertDirective !== null) {
    const probeTick = world.step(alertDirective.selectedActionId, false)
    alertShardInspected = probeTick.state.inspectedAlertShard
  }

  // Phase 3: Cyclic cluster state transitions (Regime 0 -> 1 -> 2 -> 0) with injected integer counter drift
  const cycleSteps: readonly { readonly driftedDelta: readonly bigint[] }[] = [
    { driftedDelta: [15n, 5n] }, // Regime 0 -> 1 (exact)
    { driftedDelta: [-7n, 11n] }, // Regime 1 -> 2 (true [-10, +10], injected drift [+3, +1])
    { driftedDelta: [-5n, -15n] }, // Regime 2 -> 0 (true returns to [0, 0], drifted is [+3, +1])
  ]
  let loopClosureReport: LoopClosureReport | null = null
  for (let i = 0; i < cycleSteps.length; i += 1) {
    const cTick = world.step(TELEMETRY_ACTION_SWITCH_CLUSTER_REGIME, false)
    const cMap = worldMap.stepObservation({
      tick: cTick.state.tick,
      observations: cTick.visibleTelemetryLandmarks,
      candidateTransforms: shiftGroup,
      actionTakenId: TELEMETRY_ACTION_SWITCH_CLUSTER_REGIME,
      rawPoseDeltaOverride: cycleSteps[i]!.driftedDelta,
      checkPlaceTransition: true,
    })
    if (cMap.loopClosure !== null) {
      loopClosureReport = cMap.loopClosure
    }
  }

  // Phase 4: HybridPhysicsDiscoverer on piecewise linear queue + overflow circuit-breaker switching
  const discoverer = new HybridPhysicsDiscoverer()
  const trainQueue = AsynchronousTelemetryWorld.simulateQueueTrajectory(0n, 3n, 20)
  const discoveredLaw = discoverer.discover([trainQueue])
  // Held-out trajectory starting mid-cycle at queue = 6, delta = +3, crossing overflow and recovery multiple times
  const heldOutQueue = AsynchronousTelemetryWorld.simulateQueueTrajectory(6n, 3n, 24)
  const heldOutReplay = discoverer.replayTrajectory(discoveredLaw, heldOutQueue)

  const qLaw = discoveredLaw.channelLaws[0]!
  let overflowRuleBias = 0n
  let resetRuleBias = 0n
  for (let i = 0; i < qLaw.boundaryRules.length; i += 1) {
    const r = qLaw.boundaryRules[i]!
    if (r.thresholdValue >= 12n) {
      overflowRuleBias = r.bias
    } else if (r.thresholdValue <= 0n) {
      resetRuleBias = r.bias
    }
  }

  // Phase 5: ThreeTierAnytimeController Tier-1 overload barrier blocking aggressive shard burst
  const controller = new ThreeTierAnytimeController<TelemetryClusterState>({
    featureDim: 2,
    numActionTypes: 6,
    maxTier1Steps: 4n,
    maxTier2Steps: 16n,
    minTier3Budget: 2n,
  })

  const nearOverloadState: TelemetryClusterState = Object.freeze({
    ...world.getState(),
    queueDepth: 11n,
  })

  const overloadDecision = controller.step({
    tick: 200n,
    state: nearOverloadState,
    stateFeatures: [11n, 0n],
    goalFeatures: [15n, 0n], // Aggressive throughput target pushes queue past safe cap 12 -> Tier-1 blocks!
    candidateActions: [
      { actionId: TELEMETRY_ACTION_ROUTE_SHARD_A, edgeType: 1, nextFeatures: [14n, 0n], stepCost: 1n },
      { actionId: TELEMETRY_ACTION_THROTTLE_SAFE, edgeType: 4, nextFeatures: [8n, 0n], stepCost: 1n },
      { actionId: TELEMETRY_ACTION_HOLD, edgeType: 0, nextFeatures: [11n, 0n], stepCost: 1n },
    ],
    totalBudgetSteps: 20n,
    checkViability: (st, aid) => {
      if (aid === TELEMETRY_ACTION_ROUTE_SHARD_A && st.queueDepth + 3n > 12n) {
        return { viable: false, stepsUsed: 1n, reason: 'queue_overload_barrier' }
      }
      return { viable: true, stepsUsed: 1n }
    },
    safeFallbackActionIds: [TELEMETRY_ACTION_THROTTLE_SAFE, TELEMETRY_ACTION_HOLD],
    tier3WorldMapRefinement: budget => (budget >= 2n ? 2n : budget),
    tier3HybridLawRefinement: budget => (budget >= 2n ? 2n : budget),
  })

  const stats = controller.getStats()
  const loopClosureDetected = loopClosureReport !== null
  const loopClosureDriftBefore =
    loopClosureReport !== null ? loopClosureReport.driftBefore : Object.freeze([0n, 0n])
  const loopClosureResidualAfter =
    loopClosureReport !== null ? loopClosureReport.postRelaxationResidualL1 : -1n

  const allChecksPassed =
    worldMap.getStaticLandmarks().length >= 3 &&
    worldMap.getDynamicEntities().length >= 1 &&
    occludedFaultReidentified &&
    reidentifiedFaultId !== null &&
    alertActiveProbeTriggered &&
    alertEstimatedLag !== 0n &&
    alertShardInspected &&
    loopClosureDetected &&
    coordVectorL1Distance(loopClosureDriftBefore, [0n, 0n]) > 0n &&
    loopClosureResidualAfter === 0n &&
    qLaw.smoothSecondDiff === 0n &&
    overflowRuleBias === -4n &&
    resetRuleBias === 3n &&
    discoveredLaw.lawCompressed &&
    discoveredLaw.generalizable &&
    heldOutReplay.replayError === 0n &&
    overloadDecision.tier1OverrideTriggered &&
    overloadDecision.viableActionCertified &&
    overloadDecision.chosenActionId === TELEMETRY_ACTION_THROTTLE_SAFE &&
    stats.budgetNeverExceeded &&
    stats.tier1BoundNeverExceeded

  return Object.freeze({
    staticNodesMapped: worldMap.getStaticLandmarks().length,
    dynamicFaultTokensTracked: worldMap.getDynamicEntities().length,
    occludedFaultReidentified,
    reidentifiedFaultId,
    alertActiveProbeTriggered,
    alertEstimatedLag,
    alertShardInspected,
    loopClosureDetected,
    loopClosureDriftBefore,
    loopClosureResidualAfter,
    discoveredQueueSecondDiff: qLaw.smoothSecondDiff,
    discoveredOverflowRuleBias: overflowRuleBias,
    discoveredResetRuleBias: resetRuleBias,
    heldOutQueueReplayError: heldOutReplay.replayError,
    telemetryMdlCompressionRatio: heldOutReplay.mdlCompressionRatio,
    tier1OverloadBlocked: overloadDecision.tier1OverrideTriggered,
    tier1MaxStepsObserved: stats.tier1MaxStepsObserved,
    tier3BudgetNeverExceeded: stats.budgetNeverExceeded,
    allChecksPassed,
  })
}

export { INF_COST, ZERO_COST, ONE_RATIO, ZERO_RATIO, compareBigIntTuples, costLe }
