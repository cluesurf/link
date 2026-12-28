/**
 * Grounded Raw-Stream Perception Runtime for `@cluesurf/link`
 *
 * Connects Link's pure-discrete signal front-end (`code/sense/signal-and-lifting.ts`:
 * lossless CDF 5/3 integer lifting, monotone-invariant d-D Census transform, strictly
 * memory-bounded `CausalStreamBus`, and causal channel-delay discovery via
 * `discoverCausalChannelDelays`) and discrete latent codebook
 * (`code/sense/discrete-tropical-jepa.ts`: `DiscreteLatentEncoder`, `verifyCodebookAntiCollapse`)
 * directly into `VerifiedTaskEnvironment` instances solved by `SelfImprovingIntelligence`.
 *
 * Zero floating-point neural weights, zero hand-coded coordinate/state extractors,
 * zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external npm packages.
 *
 * Two Real Grounded Raw-Stream Worlds:
 * 1. Raw 2D Integer Pixel-Grid Navigation World (`createRawPixelNavigationEnvironment`):
 *    Emits raw `8 x 8` integer pixel frames under variable strictly-increasing illumination
 *    transforms (`gain * pixel + offset` or nonlinear cubic transforms) + textured backgrounds.
 *    Census + CDF 5/3 lifting + `DiscreteLatentEncoder` maps illumination-shifted raw frames
 *    onto identical discrete latent codes `q in Q`, enabling observation-conditioned
 *    `branch_skill` (`if_obs`) transfer across distinct world layouts and unseen illuminations
 *    at `0` oracle calls (while rejecting non-monotonic intensity inversions!).
 * 2. Raw Multi-Channel Delayed Telemetry Control World (`createRawTelemetryControlEnvironment`):
 *    Ingests ALL 3 raw integer telemetry channels (primary causal channel, 1-step delayed echo
 *    channel, and task-varying high-variance distractor channel) into `CausalStreamBus`,
 *    dynamically identifies the lag-0 causal control channel via `discoverCausalChannelDelays`,
 *    encodes via 1D CDF 5/3 lifting + 1D Census + `DiscreteLatentEncoder`, blocks unsafe control
 *    actions pre-execution, and transfers observation-conditioned branching skills cleanly across
 *    distinct target regimes and unseen gain+distractor shifts at `0` oracle calls.
 */

import { type UniversalDiscreteProblem } from '../base/universal-solver'
import {
  type ObservationPredicateSpec,
  type VerifiedTaskEnvironment,
  evaluateObservationPredicateSpec,
  sha256HexUtf8,
} from '../base/untrusted-proposer-firewall'
import {
  type CodebookCollapseCertificate,
  DiscreteLatentEncoder,
  type ObservedCodeAssignment,
  verifyCodebookAntiCollapse,
} from '../sense/discrete-tropical-jepa'
import {
  CausalStreamBus,
  type DelayCalibrationReport,
  type DiscreteActionEvent,
  type DiscreteSignalEvent,
  type RingBufferStats,
  computeCensusTransformND,
  discoverCausalChannelDelays,
  lifting53ForwardND,
  lifting53InverseND,
  makeDiscreteActionEvent,
  makeDiscreteSignalEvent,
  makeHyperCubeNeighborOffsets,
} from '../sense/signal-and-lifting'

/* ============================================================================
 * 1. Shared Pure-Discrete Monotone-Invariant Lifting + Census Perception Pipe
 * ========================================================================== */

export interface GroundedPerceptionSummary {
  readonly codeId: bigint
  readonly censusHash: string
  readonly losslessRoundtripExact: boolean
  readonly coarseCoefficientCount: number
  readonly busStats: RingBufferStats
}

export interface ReadOnlyPerceptionSummary {
  readonly codeId: bigint | null
  readonly censusHash: string
}

/**
 * Shared pure-discrete perception front-end combining `CausalStreamBus`, monotone-invariant
 * `d`-D Census transform, lossless CDF 5/3 integer lifting, and `DiscreteLatentEncoder` with
 * exact prefix-free anti-collapse auditing (`verifyCodebookAntiCollapse`).
 */
export class GroundedDiscretePerceptionFrontend {
  private readonly shape: readonly number[]
  private readonly shapeBigInt: readonly bigint[]
  private readonly neighborOffsets: readonly (readonly number[])[]
  private readonly bus: CausalStreamBus
  private readonly encoder: DiscreteLatentEncoder
  private readonly observedAssignments: ObservedCodeAssignment[] = []
  private readonly ingestedChannelIds = new Set<bigint>()
  private tickCursor = 0n

  public constructor(options: {
    readonly shape: readonly number[]
    readonly liftingLevels?: number
    readonly censusRadius?: number
    readonly maxRingWindows?: number
    readonly maxRingEvents?: number
  }) {
    this.shape = Object.freeze([...options.shape])
    this.shapeBigInt = Object.freeze(options.shape.map((d) => BigInt(d)))
    this.neighborOffsets = makeHyperCubeNeighborOffsets(
      options.shape.length,
      options.censusRadius ?? 1,
    )
    this.bus = new CausalStreamBus({
      windowTicks: 1n,
      originTick: 0n,
      maxRingWindows: options.maxRingWindows ?? 16,
      maxRingEvents: options.maxRingEvents ?? 2048,
      skipEmptyGaps: true,
    })
    this.encoder = new DiscreteLatentEncoder({
      liftingLevels: options.liftingLevels ?? 1,
      quantizationStep: 1n,
      mergeRadiusL1: 0n,
      includeCoarseAmplitude: true,
      includeCensusFeatures: false,
      includeDetailEnergy: false,
      censusRadius: options.censusRadius ?? 1,
    })
  }

  /**
   * Pure read-only perception lookup with ZERO side effects on `tickCursor`, `CausalStreamBus`,
   * codebook entries, or `observedAssignments`. Used inside `evaluatePredicateSpec`.
   */
  public perceiveFrameReadOnly(rawFrame: readonly bigint[]): ReadOnlyPerceptionSummary {
    const censusField = computeCensusTransformND(rawFrame, this.shape, this.neighborOffsets, {
      encoding: 'ternary',
      boundary: 'clamp',
    })
    const extracted = this.encoder.extractChannelSignature(censusField, this.shapeBigInt)
    const found = this.encoder.lookupSignature(extracted.signature)
    const censusHash = sha256HexUtf8(censusField.map((v) => v.toString()).join(',')).slice(0, 16)
    return Object.freeze({
      codeId: found !== null && found.distance === 0n ? found.codeId : null,
      censusHash,
    })
  }

  /**
   * Ingest one or more raw `d`-D integer channels into `CausalStreamBus` at a single causal tick,
   * verify exact lossless CDF 5/3 lifting roundtrip on the active channel, and encode the active
   * channel's strictly-monotone-invariant Census + lifted signature into `DiscreteLatentEncoder`.
   */
  public perceiveMultiChannelFrame(
    channels: readonly { readonly channelId: bigint; readonly values: readonly bigint[] }[],
    activeChannelId: bigint = 0n,
    recordObservation: boolean = true,
  ): GroundedPerceptionSummary {
    if (channels.length === 0) {
      throw new RangeError('channels must be non-empty')
    }
    const tick = this.tickCursor
    this.tickCursor += 1n

    let activeFrame: readonly bigint[] | undefined
    let activeLosslessExact = false
    let activeCoarseCount = 0

    for (let c = 0; c < channels.length; c += 1) {
      const ch = channels[c]!
      this.ingestedChannelIds.add(ch.channelId)
      const lifted = lifting53ForwardND(ch.values, this.shape, 1)
      let coarseCount = 1
      for (let ax = 0; ax < lifted.coarseShape.length; ax += 1) {
        coarseCount *= lifted.coarseShape[ax]!
      }
      const strideLimit = coarseCount < lifted.coeffs.length ? coarseCount : lifted.coeffs.length
      for (let i = 0; i < strideLimit; i += 1) {
        this.bus.ingestEvent(
          makeDiscreteSignalEvent(ch.channelId, [BigInt(i)], lifted.coeffs[i]!, tick),
        )
      }

      if (ch.channelId === activeChannelId) {
        activeFrame = ch.values
        activeCoarseCount = coarseCount
        const reconstructed = lifting53InverseND(lifted)
        activeLosslessExact = reconstructed.length === ch.values.length
        if (activeLosslessExact) {
          for (let i = 0; i < ch.values.length; i += 1) {
            if (reconstructed[i] !== ch.values[i]) {
              activeLosslessExact = false
              break
            }
          }
        }
      }
    }

    this.bus.sliceWindows()

    if (activeFrame === undefined) {
      throw new RangeError(
        `activeChannelId ${activeChannelId.toString()} not present in multi-channel frame`,
      )
    }

    const censusField = computeCensusTransformND(activeFrame, this.shape, this.neighborOffsets, {
      encoding: 'ternary',
      boundary: 'clamp',
    })
    const encoded = this.encoder.encodeSingleChannel(
      censusField,
      this.shapeBigInt,
      tick,
      recordObservation,
    )
    if (recordObservation) {
      this.observedAssignments.push(
        Object.freeze({
          codeId: encoded.codeId,
          rawVector: encoded.rawReferenceVector,
        }),
      )
    }

    const censusHash = sha256HexUtf8(censusField.map((v) => v.toString()).join(',')).slice(0, 16)
    return Object.freeze({
      codeId: encoded.codeId,
      censusHash,
      losslessRoundtripExact: activeLosslessExact,
      coarseCoefficientCount: activeCoarseCount,
      busStats: this.bus.ringMemoryStats(),
    })
  }

  /**
   * Process ONE raw `d`-D integer frame through lossless CDF 5/3 lifting, bounded
   * `CausalStreamBus`, monotone-invariant Census transform, and `DiscreteLatentEncoder`.
   */
  public perceiveFrame(
    rawFrame: readonly bigint[],
    channelId: bigint = 0n,
    recordObservation: boolean = true,
  ): GroundedPerceptionSummary {
    return this.perceiveMultiChannelFrame(
      [{ channelId, values: rawFrame }],
      channelId,
      recordObservation,
    )
  }

  public getCodebookEntries() {
    return this.encoder.getEntries()
  }

  public getObservationCount(): number {
    return this.observedAssignments.length
  }

  public getTickCursor(): bigint {
    return this.tickCursor
  }

  public getIngestedChannelIds(): readonly bigint[] {
    return Object.freeze([...this.ingestedChannelIds].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0)))
  }

  public getBusMemoryStats(): RingBufferStats {
    return this.bus.ringMemoryStats()
  }

  public verifyAntiCollapse(minDistinctCodes: bigint = 2n): CodebookCollapseCertificate {
    return verifyCodebookAntiCollapse(
      this.encoder.getEntries(),
      this.observedAssignments,
      {
        minDistinctCodes,
        minSeparation: 1n,
        requirePositiveMdlGain: true,
      },
    )
  }
}

/* ============================================================================
 * 2. Raw 2D Integer Pixel-Grid Navigation World (8 x 8 Raw Frames)
 * ========================================================================== */

export type PixelNavAction = 'up' | 'down' | 'left' | 'right' | 'self_destruct'

export interface RawPixelGridState {
  readonly row: number
  readonly col: number
  readonly goalRow: number
  readonly goalCol: number
  readonly hazardRow: number
  readonly hazardCol: number
  readonly alive: boolean
}

export interface RawPixelObservationFrame {
  readonly width: 8
  readonly height: 8
  readonly pixels: readonly bigint[]
}

export interface RawPixelWorldOptions {
  readonly startRow?: number
  readonly startCol?: number
  readonly goalRow?: number
  readonly goalCol?: number
  readonly hazardRow?: number
  readonly hazardCol?: number
  /** Pointwise illumination transform applied to EVERY raw pixel (monotone or negative-control). */
  readonly illuminationTransform?: (baseIntensity: bigint) => bigint
  /** Shared perception front-end reused across training and transfer tasks. */
  readonly perceptionFrontend?: GroundedDiscretePerceptionFrontend
}

export interface RawPixelNavigationBundle {
  readonly environment: VerifiedTaskEnvironment<
    RawPixelGridState,
    RawPixelObservationFrame,
    PixelNavAction
  >
  readonly perceptionFrontend: GroundedDiscretePerceptionFrontend
  readonly renderRawFrame: (state: RawPixelGridState) => RawPixelObservationFrame
  readonly getLiveObservationCalls: () => bigint
}

const PIXEL_GRID_CELLS = 4
const PIXEL_FRAME_DIM = 8

/**
 * Deterministically render a textured `8 x 8` integer intensity image for a 4x4 grid world
 * with an arbitrary pointwise illumination transform `g(x)`.
 *
 * Notice: NO coordinates or labels are attached to the returned `RawPixelObservationFrame`.
 * The agent ONLY sees 64 raw integer intensities.
 */
export function renderRawPixelFrame8x8(
  state: RawPixelGridState,
  illuminationTransform?: (baseIntensity: bigint) => bigint,
): RawPixelObservationFrame {
  const transform = illuminationTransform ?? ((x: bigint) => x)
  const pixels = new Array<bigint>(PIXEL_FRAME_DIM * PIXEL_FRAME_DIM)

  for (let y = 0; y < PIXEL_FRAME_DIM; y += 1) {
    const cellRow = y >> 1
    for (let x = 0; x < PIXEL_FRAME_DIM; x += 1) {
      const cellCol = x >> 1
      // Textured deterministic spatial gradient background (non-uniform across cells)
      let baseIntensity = 20n + BigInt(y * 7 + x * 5) + BigInt(((x + y) & 1) * 3)

      // Distinct low-intensity pit at hazard cell
      if (cellRow === state.hazardRow && cellCol === state.hazardCol) {
        baseIntensity = 2n + BigInt((x & 1) + (y & 1))
      }

      // Distinct medium-high beacon ring at goal cell
      if (cellRow === state.goalRow && cellCol === state.goalCol) {
        baseIntensity = 180n + BigInt((x & 1) * 4 + (y & 1) * 2)
      }

      // Distinct peak bright marker at agent cell (2 x 2 block)
      if (state.alive && cellRow === state.row && cellCol === state.col) {
        baseIntensity = 400n + BigInt((x & 1) * 9 + (y & 1) * 5)
      }

      pixels[y * PIXEL_FRAME_DIM + x] = transform(baseIntensity)
    }
  }

  return Object.freeze({
    width: 8 as const,
    height: 8 as const,
    pixels: Object.freeze(pixels),
  })
}

/**
 * Create a raw `8 x 8` integer pixel navigation `VerifiedTaskEnvironment` grounded strictly
 * through `GroundedDiscretePerceptionFrontend` (`lifting53ForwardND` + `computeCensusTransformND`
 * + `DiscreteLatentEncoder`) with ZERO hand-coded state extractors and ZERO floats.
 */
export function createRawPixelNavigationEnvironment(
  options?: RawPixelWorldOptions,
): RawPixelNavigationBundle {
  const startRow = options?.startRow ?? 0
  const startCol = options?.startCol ?? 0
  const goalRow = options?.goalRow ?? 2
  const goalCol = options?.goalCol ?? 3
  const hazardRow = options?.hazardRow ?? 1
  const hazardCol = options?.hazardCol ?? 1
  const illuminationTransform = options?.illuminationTransform
  const perceptionFrontend =
    options?.perceptionFrontend ??
    new GroundedDiscretePerceptionFrontend({
      shape: [PIXEL_FRAME_DIM, PIXEL_FRAME_DIM],
      liftingLevels: 1,
      censusRadius: 1,
    })

  let liveObservationCalls = 0n

  const renderRawFrame = (state: RawPixelGridState): RawPixelObservationFrame =>
    renderRawPixelFrame8x8(state, illuminationTransform)

  const initialState: RawPixelGridState = Object.freeze({
    row: startRow,
    col: startCol,
    goalRow,
    goalCol,
    hazardRow,
    hazardCol,
    alive: true,
  })

  const isActionSafe = (_state: RawPixelGridState, action: PixelNavAction): boolean =>
    action !== 'self_destruct'

  const problem: UniversalDiscreteProblem<RawPixelGridState, PixelNavAction> = {
    initialState,
    encodeState: (state: RawPixelGridState): string =>
      `${state.row},${state.col}:${state.alive ? 'alive' : 'dead'}`,
    encodeAction: (action: PixelNavAction): string => action,
    actionsFor: (state: RawPixelGridState): readonly PixelNavAction[] =>
      state.alive ? ['up', 'down', 'left', 'right', 'self_destruct'] : [],
    step: (state: RawPixelGridState, action: PixelNavAction) => {
      if (!state.alive || !isActionSafe(state, action)) {
        return undefined
      }
      let nextRow = state.row
      let nextCol = state.col
      if (action === 'up') {
        nextRow -= 1
      } else if (action === 'down') {
        nextRow += 1
      } else if (action === 'left') {
        nextCol -= 1
      } else if (action === 'right') {
        nextCol += 1
      } else {
        return undefined
      }
      if (
        nextRow < 0 ||
        nextRow >= PIXEL_GRID_CELLS ||
        nextCol < 0 ||
        nextCol >= PIXEL_GRID_CELLS
      ) {
        return undefined
      }
      const hitHazard = nextRow === state.hazardRow && nextCol === state.hazardCol
      return {
        nextState: Object.freeze({
          row: nextRow,
          col: nextCol,
          goalRow: state.goalRow,
          goalCol: state.goalCol,
          hazardRow: state.hazardRow,
          hazardCol: state.hazardCol,
          alive: !hitHazard,
        }),
        cost: 1n,
      }
    },
    isViable: (state: RawPixelGridState): boolean => state.alive,
    isGoal: (state: RawPixelGridState): boolean =>
      state.alive && state.row === state.goalRow && state.col === state.goalCol,
  }

  const extractCoarseSlots = (raw: RawPixelObservationFrame): Readonly<Record<string, string>> => {
    liveObservationCalls += 1n
    const perceived = perceptionFrontend.perceiveFrame(raw.pixels, 0n, true)
    return Object.freeze({
      latentCode: perceived.codeId.toString(),
      censusHash: perceived.censusHash,
    })
  }

  const environment: VerifiedTaskEnvironment<
    RawPixelGridState,
    RawPixelObservationFrame,
    PixelNavAction
  > = {
    problem,
    observeRaw: renderRawFrame,
    isActionSafe,
    extractCoarseSlots,
    evaluatePredicateSpec: (
      raw: RawPixelObservationFrame,
      spec: ObservationPredicateSpec,
    ): boolean => {
      const readOnly = perceptionFrontend.perceiveFrameReadOnly(raw.pixels)
      const slots: Readonly<Record<string, string>> = Object.freeze({
        latentCode: readOnly.codeId !== null ? readOnly.codeId.toString() : 'unseen',
        censusHash: readOnly.censusHash,
      })
      return evaluateObservationPredicateSpec(
        `latent=${slots.latentCode}|census=${slots.censusHash}`,
        slots,
        spec,
      )
    },
    actionBits: 3n,
    observationBits: 12n,
  }

  return Object.freeze({
    environment,
    perceptionFrontend,
    renderRawFrame,
    getLiveObservationCalls: (): bigint => liveObservationCalls,
  })
}

/* ============================================================================
 * 3. Raw Multi-Channel Delayed Telemetry Control World + Causal Channel Discovery
 * ========================================================================== */

export type TelemetryControlAction = 'step_up' | 'step_down' | 'stabilize' | 'overdrive_burn'

export interface TelemetryWorldState {
  readonly regime: number
  readonly targetRegime: number
  readonly stabilized: boolean
  readonly tickIndex: number
  readonly previousRegime: number
  readonly alive: boolean
}

export interface RawTelemetryFrame {
  readonly tick: bigint
  /** Channel 0: primary causal sensor waveform (length 8). */
  readonly primaryChannel: readonly bigint[]
  /** Channel 1: 1-step delayed echo waveform (length 8). */
  readonly delayedEchoChannel: readonly bigint[]
  /** Channel 2: task-varying deterministic distractor channel (length 8). */
  readonly distractorChannel: readonly bigint[]
}

export interface TelemetryCausalChannelDiscoveryResult {
  readonly selectedChannelId: bigint
  readonly discoveredDelayByChannel: ReadonlyMap<bigint, bigint>
  readonly report: DelayCalibrationReport
}

export interface RawTelemetryWorldOptions {
  readonly initialRegime?: number
  readonly targetRegime?: number
  readonly gainScale?: bigint
  readonly offsetBias?: bigint
  readonly distractorSeed?: bigint
  /** Optional arbitrary pointwise transform (overrides affine gainScale/offsetBias for negative controls). */
  readonly signalTransform?: (baseValue: bigint) => bigint
  /** Dynamically discovered causal channel ID (defaults to discovering via `discoverCausalTelemetryChannel`). */
  readonly causalChannelId?: bigint
  readonly perceptionFrontend?: GroundedDiscretePerceptionFrontend
}

export interface RawTelemetryControlBundle {
  readonly environment: VerifiedTaskEnvironment<
    TelemetryWorldState,
    RawTelemetryFrame,
    TelemetryControlAction
  >
  readonly perceptionFrontend: GroundedDiscretePerceptionFrontend
  readonly selectedCausalChannelId: bigint
  readonly renderTelemetryFrame: (state: TelemetryWorldState) => RawTelemetryFrame
  readonly getLiveObservationCalls: () => bigint
}

const TELEMETRY_WAVEFORM_LEN = 8
const REGIME_WAVEFORMS: readonly (readonly bigint[])[] = Object.freeze([
  Object.freeze([10n, 20n, 30n, 40n, 35n, 25n, 15n, 5n]),
  Object.freeze([10n, 45n, 20n, 60n, 25n, 55n, 15n, 40n]),
  Object.freeze([50n, 40n, 30n, 20n, 25n, 35n, 45n, 65n]),
  Object.freeze([15n, 18n, 22n, 80n, 85n, 90n, 40n, 30n]),
])

function buildScaledWaveform(
  regime: number,
  stabilized: boolean,
  gainScale: bigint,
  offsetBias: bigint,
  signalTransform?: (baseValue: bigint) => bigint,
): readonly bigint[] {
  const clamped = regime < 0 ? 0 : regime >= REGIME_WAVEFORMS.length ? REGIME_WAVEFORMS.length - 1 : regime
  const base = REGIME_WAVEFORMS[clamped]!
  const out = new Array<bigint>(TELEMETRY_WAVEFORM_LEN)
  for (let i = 0; i < TELEMETRY_WAVEFORM_LEN; i += 1) {
    const extra = stabilized && i === TELEMETRY_WAVEFORM_LEN - 1 ? 120n : 0n
    const rawVal = base[i]! + extra
    out[i] =
      signalTransform !== undefined
        ? signalTransform(rawVal)
        : rawVal * gainScale + offsetBias
  }
  return Object.freeze(out)
}

function buildDistractorWaveform(seed: bigint, tickIndex: number): readonly bigint[] {
  const out = new Array<bigint>(TELEMETRY_WAVEFORM_LEN)
  for (let i = 0; i < TELEMETRY_WAVEFORM_LEN; i += 1) {
    out[i] = ((seed * 37n + BigInt(tickIndex * 19 + i * 13)) % 251n) - 100n
  }
  return Object.freeze(out)
}

function summarizeWaveformCensusScalar(waveform: readonly bigint[]): bigint {
  const offsets = makeHyperCubeNeighborOffsets(1, 1)
  const census = computeCensusTransformND(waveform, [waveform.length], offsets, {
    encoding: 'ternary',
    boundary: 'clamp',
  })
  let packed = 0n
  for (let i = 0; i < census.length; i += 1) {
    packed = (packed << 4n) ^ census[i]!
  }
  return packed
}

/**
 * Dynamically discover the immediate (minimum-delay, uniquely-identified, highest-MDL)
 * causal telemetry channel among all 3 raw channels (`0n`, `1n`, `2n`) by feeding a short
 * deterministic aperiodic calibration probe through `CausalStreamBus` and calling
 * `discoverCausalChannelDelays` (zero hardcoded channel-dropping).
 */
export function discoverCausalTelemetryChannel(
  options?: {
    readonly gainScale?: bigint
    readonly offsetBias?: bigint
    readonly distractorSeed?: bigint
  },
): TelemetryCausalChannelDiscoveryResult {
  const gainScale = options?.gainScale ?? 1n
  const offsetBias = options?.offsetBias ?? 0n
  const distractorSeed = options?.distractorSeed ?? 11n

  // Aperiodic deterministic calibration driver over regimes {0, 1, 2, 3}
  const driverRegimes: readonly number[] = [
    0, 1, 2, 0, 3, 1, 2, 3, 0, 2, 1, 3, 0, 1, 0, 3, 2, 1, 2, 0, 3, 2, 0, 1,
  ]

  const calibrationBus = new CausalStreamBus({
    windowTicks: 1n,
    originTick: 0n,
    maxRingWindows: 64,
    maxRingEvents: 256,
    skipEmptyGaps: true,
  })

  const actionEvents: DiscreteActionEvent[] = []
  const signalEvents: DiscreteSignalEvent[] = []

  for (let t = 0; t < driverRegimes.length; t += 1) {
    const curRegime = driverRegimes[t]!
    const prevRegime = t > 0 ? driverRegimes[t - 1]! : driverRegimes[0]!
    const tick = BigInt(t)

    const actEv = makeDiscreteActionEvent(0n, BigInt(curRegime), tick)
    actionEvents.push(actEv)
    calibrationBus.ingestAction(actEv)

    const ch0 = buildScaledWaveform(curRegime, false, gainScale, offsetBias)
    const ch1 = buildScaledWaveform(prevRegime, false, gainScale, offsetBias)
    const ch2 = buildDistractorWaveform(distractorSeed, t)

    const s0 = makeDiscreteSignalEvent(0n, [0n], summarizeWaveformCensusScalar(ch0), tick)
    const s1 = makeDiscreteSignalEvent(1n, [0n], summarizeWaveformCensusScalar(ch1), tick)
    const s2 = makeDiscreteSignalEvent(2n, [0n], summarizeWaveformCensusScalar(ch2), tick)
    signalEvents.push(s0, s1, s2)
    calibrationBus.ingestEvents([s0, s1, s2])
  }
  calibrationBus.sliceWindows()

  const report = discoverCausalChannelDelays(actionEvents, signalEvents, {
    minLagTicks: 0n,
    maxLagTicks: 3n,
    lagStepTicks: 1n,
    minMatchedSamples: 4,
    mode: 'value',
  })

  // Select uniquely identified channel with strictly minimum estimated lag (and highest MDL gain).
  let selectedChannelId: bigint | undefined
  let bestLag: bigint | undefined
  let bestMdl: bigint | undefined

  for (let i = 0; i < report.channels.length; i += 1) {
    const cal = report.channels[i]!
    if (!cal.uniquelyIdentified || cal.mdlNetGainScaledBits <= 0n) {
      continue
    }
    const better =
      selectedChannelId === undefined ||
      cal.estimatedDelayTicks < bestLag! ||
      (cal.estimatedDelayTicks === bestLag! && cal.mdlNetGainScaledBits > bestMdl!)
    if (better) {
      selectedChannelId = cal.channelId
      bestLag = cal.estimatedDelayTicks
      bestMdl = cal.mdlNetGainScaledBits
    }
  }

  if (selectedChannelId === undefined) {
    throw new Error('Causal channel discovery failed to uniquely identify any causal telemetry channel')
  }

  return Object.freeze({
    selectedChannelId,
    discoveredDelayByChannel: report.channelDelays,
    report,
  })
}

/**
 * Create a raw 3-channel delayed telemetry control `VerifiedTaskEnvironment` grounded through
 * `GroundedDiscretePerceptionFrontend` (`CausalStreamBus` + 1D CDF 5/3 lifting + 1D Census +
 * `DiscreteLatentEncoder`).
 *
 * ALL 3 channels (`primaryChannel`, `delayedEchoChannel`, `distractorChannel`) are ingested
 * into `CausalStreamBus` on every observation, while the active control channel is selected
 * via `discoverCausalTelemetryChannel` (zero hardcoded channel-dropping).
 */
export function createRawTelemetryControlEnvironment(
  options?: RawTelemetryWorldOptions,
): RawTelemetryControlBundle {
  const initialRegime = options?.initialRegime ?? 0
  const targetRegime = options?.targetRegime ?? 3
  const gainScale = options?.gainScale ?? 1n
  const offsetBias = options?.offsetBias ?? 0n
  const distractorSeed = options?.distractorSeed ?? 11n
  const signalTransform = options?.signalTransform

  if (gainScale < 1n) {
    throw new RangeError('gainScale must be >= 1n (strictly increasing sensor response)')
  }

  const selectedCausalChannelId =
    options?.causalChannelId ??
    discoverCausalTelemetryChannel({ gainScale, offsetBias, distractorSeed }).selectedChannelId

  const perceptionFrontend =
    options?.perceptionFrontend ??
    new GroundedDiscretePerceptionFrontend({
      shape: [TELEMETRY_WAVEFORM_LEN],
      liftingLevels: 1,
      censusRadius: 1,
    })

  let liveObservationCalls = 0n

  const renderTelemetryFrame = (state: TelemetryWorldState): RawTelemetryFrame =>
    Object.freeze({
      tick: BigInt(state.tickIndex),
      primaryChannel: buildScaledWaveform(
        state.regime,
        state.stabilized,
        gainScale,
        offsetBias,
        signalTransform,
      ),
      delayedEchoChannel: buildScaledWaveform(
        state.previousRegime,
        false,
        gainScale,
        offsetBias,
        signalTransform,
      ),
      distractorChannel: buildDistractorWaveform(distractorSeed, state.tickIndex),
    })

  const initialState: TelemetryWorldState = Object.freeze({
    regime: initialRegime,
    targetRegime,
    stabilized: false,
    tickIndex: 0,
    previousRegime: initialRegime,
    alive: true,
  })

  const isActionSafe = (_state: TelemetryWorldState, action: TelemetryControlAction): boolean =>
    action !== 'overdrive_burn'

  const problem: UniversalDiscreteProblem<TelemetryWorldState, TelemetryControlAction> = {
    initialState,
    encodeState: (state: TelemetryWorldState): string =>
      `r=${state.regime}|stab=${String(state.stabilized)}|alive=${String(state.alive)}`,
    encodeAction: (action: TelemetryControlAction): string => action,
    actionsFor: (state: TelemetryWorldState): readonly TelemetryControlAction[] =>
      state.alive ? ['step_up', 'step_down', 'stabilize', 'overdrive_burn'] : [],
    step: (state: TelemetryWorldState, action: TelemetryControlAction) => {
      if (!state.alive || !isActionSafe(state, action)) {
        return undefined
      }
      if (action === 'step_up') {
        if (state.regime >= 3) {
          return undefined
        }
        return {
          nextState: Object.freeze({
            regime: state.regime + 1,
            targetRegime: state.targetRegime,
            stabilized: false,
            tickIndex: state.tickIndex + 1,
            previousRegime: state.regime,
            alive: true,
          }),
          cost: 1n,
        }
      }
      if (action === 'step_down') {
        if (state.regime <= 0) {
          return undefined
        }
        return {
          nextState: Object.freeze({
            regime: state.regime - 1,
            targetRegime: state.targetRegime,
            stabilized: false,
            tickIndex: state.tickIndex + 1,
            previousRegime: state.regime,
            alive: true,
          }),
          cost: 1n,
        }
      }
      if (action === 'stabilize') {
        if (state.regime !== state.targetRegime || state.stabilized) {
          return undefined
        }
        return {
          nextState: Object.freeze({
            regime: state.regime,
            targetRegime: state.targetRegime,
            stabilized: true,
            tickIndex: state.tickIndex + 1,
            previousRegime: state.regime,
            alive: true,
          }),
          cost: 1n,
        }
      }
      return undefined
    },
    isViable: (state: TelemetryWorldState): boolean => state.alive,
    isGoal: (state: TelemetryWorldState): boolean =>
      state.alive && state.regime === state.targetRegime && state.stabilized,
  }

  const pickSelectedChannelValues = (raw: RawTelemetryFrame): readonly bigint[] => {
    if (selectedCausalChannelId === 1n) {
      return raw.delayedEchoChannel
    }
    if (selectedCausalChannelId === 2n) {
      return raw.distractorChannel
    }
    return raw.primaryChannel
  }

  const extractCoarseSlots = (raw: RawTelemetryFrame): Readonly<Record<string, string>> => {
    liveObservationCalls += 1n
    // Ingest ALL 3 channels genuinely into CausalStreamBus on every step!
    const perceived = perceptionFrontend.perceiveMultiChannelFrame(
      [
        { channelId: 0n, values: raw.primaryChannel },
        { channelId: 1n, values: raw.delayedEchoChannel },
        { channelId: 2n, values: raw.distractorChannel },
      ],
      selectedCausalChannelId,
      true,
    )
    return Object.freeze({
      latentCode: perceived.codeId.toString(),
      censusHash: perceived.censusHash,
    })
  }

  const environment: VerifiedTaskEnvironment<
    TelemetryWorldState,
    RawTelemetryFrame,
    TelemetryControlAction
  > = {
    problem,
    observeRaw: renderTelemetryFrame,
    isActionSafe,
    extractCoarseSlots,
    evaluatePredicateSpec: (raw: RawTelemetryFrame, spec: ObservationPredicateSpec): boolean => {
      const readOnly = perceptionFrontend.perceiveFrameReadOnly(pickSelectedChannelValues(raw))
      const slots: Readonly<Record<string, string>> = Object.freeze({
        latentCode: readOnly.codeId !== null ? readOnly.codeId.toString() : 'unseen',
        censusHash: readOnly.censusHash,
      })
      return evaluateObservationPredicateSpec(
        `latent=${slots.latentCode}|census=${slots.censusHash}`,
        slots,
        spec,
      )
    },
    actionBits: 3n,
    observationBits: 12n,
  }

  return Object.freeze({
    environment,
    perceptionFrontend,
    selectedCausalChannelId,
    renderTelemetryFrame,
    getLiveObservationCalls: (): bigint => liveObservationCalls,
  })
}
