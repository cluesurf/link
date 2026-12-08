/**
 * Generic, Modality-Agnostic, Pure-Discrete Signal Front-End for @cluesurf/link.
 *
 * Operates exclusively over generic integer channel identifiers (`bigint`),
 * arbitrary `d`-dimensional integer lattice coordinates (`readonly bigint[]`),
 * quantized integer values (`bigint`), and exact integer timestamps (`tick: bigint`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point literals, zero `Math.*`, zero `Float*Array`, zero `parseFloat`,
 *   zero `NaN`/`Infinity`, and zero lossy `Number(BigInt)` conversions.
 * - Zero PRNGs, zero randomness, zero wall-clock calls, zero `.localeCompare`.
 * - Zero modality-specific branches or strings anywhere in core algorithms.
 *
 * Components:
 *   1. Universal Discrete Event Algebra & Strictly Memory-Bounded Asynchronous
 *      Multi-Rate Bus (`CausalStreamBus`, `alignEventStream`).
 *   2. Domain-Agnostic Transport-Delay Discovery (`discoverCausalChannelDelays`)
 *      via exact `BigInt` conditional contradiction counts and scaled integer
 *      mutual-information / MDL coding gain across direct value and delta observables.
 *   3. Exact Lossless `d`-D Separable Pure-Integer CDF 5/3 Lifting Wavelet Transform
 *      (`lifting53Forward1D`, `lifting53Inverse1D`, `lifting53MultiLevelForward1D`,
 *      `lifting53MultiLevelInverse1D`, `lifting53ForwardND`, `lifting53InverseND`,
 *      `extractLiftedSubbandTokens`).
 *   4. Generic Invariance & Sparsification Operators:
 *      - Strictly-monotone-invariant `d`-D Census Transform (`computeCensusTransformND`)
 *      - Sparse temporal lattice change extraction (`extractTemporalChangeEvents`)
 *      - Pure-integer AMDF period estimator with harmonic fundamental selection
 *        (`estimateIntegerPeriodAmdf`)
 *      - Windowed multi-band 1D lifting, L1 energy, onset, and period extractor
 *        (`extractGenericMultiBandFeatures1D`)
 *      - Cross-channel lag and level difference estimator with raw SAD and
 *        gain-invariant census cross-match (`estimateCrossChannelLagAndLevel`)
 */

import {
  INF_COST,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintIntLog2Floor,
  finiteCost,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioLe,
  ratioLt,
  ratioMul,
  ratioSub,
  type DiscreteCost,
  type ExactRatio,
} from '../base/minimal-kernel'

// ============================================================================
// 0. Exact Pure-Integer Helpers (Zero Floats, Zero Math.*, Zero LocaleCompare)
// ============================================================================

/** Default fractional precision bits for `exactLog2Scaled` (`1` bit = `65536n`). */
export const LOG2_SCALE_BITS = 16n

/** Unit scale factor corresponding to `1` bit in `exactLog2Scaled`. */
export const LOG2_SCALE_UNIT = 1n << LOG2_SCALE_BITS

/** Exact UTF-16 codepoint lexicographic comparator (replaces `.localeCompare`). */
export function compareLexCodepoints(a: string, b: string): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

/** Exact total order comparator on `bigint`. */
export function compareBigInt(a: bigint, b: bigint): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

/** Exact lexicographic comparator on `bigint` coordinate tuples. */
export function compareBigIntTuples(a: readonly bigint[], b: readonly bigint[]): -1 | 0 | 1 {
  const minLen = a.length < b.length ? a.length : b.length
  for (let i = 0; i < minLen; i += 1) {
    const cmp = compareBigInt(a[i]!, b[i]!)
    if (cmp !== 0) {
      return cmp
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

function minNumber(a: number, b: number): number {
  return a <= b ? a : b
}

function maxNumber(a: number, b: number): number {
  return a >= b ? a : b
}

function absNumber(x: number): number {
  return x < 0 ? -x : x
}

function clampNumber(x: number, lo: number, hi: number): number {
  if (x < lo) {
    return lo
  }
  if (x > hi) {
    return hi
  }
  return x
}

function assertNonNegativeInteger(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative safe integer, received ${String(value)}`)
  }
}

function assertPositiveInteger(value: number, label: string): void {
  if (!Number.isSafeInteger(value) || value <= 0) {
    throw new RangeError(`${label} must be a positive safe integer, received ${String(value)}`)
  }
}

/**
 * Exact mathematical floor division `floor(a / b)` for any `bigint` dividend `a`
 * and any non-zero `bigint` divisor `b`.
 */
export function bigintFloorDiv(a: bigint, b: bigint): bigint {
  if (b === 0n) {
    throw new RangeError('bigintFloorDiv divisor must be non-zero')
  }
  let num = a
  let den = b
  if (den < 0n) {
    num = -num
    den = -den
  }
  const q = num / den
  const r = num % den
  return r < 0n ? q - 1n : q
}

/**
 * Exact mathematical floor remainder `a - floor(a / b) * b` in `[0, b)` for `b > 0n`.
 */
export function bigintFloorMod(a: bigint, b: bigint): bigint {
  if (b <= 0n) {
    throw new RangeError(`bigintFloorMod divisor must be positive, received ${b.toString()}`)
  }
  return a - bigintFloorDiv(a, b) * b
}

/**
 * Pure-BigInt fixed-point `floor(2^scaleBits * log2(n))` for any positive `n >= 1n`.
 * Monotonically non-decreasing in `n`, exact at all powers of two, and accurate within
 * 1 LSB (`2^-scaleBits` bits) without any floating-point arithmetic.
 */
export function exactLog2Scaled(n: bigint, scaleBits: bigint = LOG2_SCALE_BITS): bigint {
  if (n <= 0n) {
    throw new RangeError(`exactLog2Scaled requires positive input >= 1n, received ${n.toString()}`)
  }
  if (scaleBits < 0n) {
    throw new RangeError(`exactLog2Scaled scaleBits must be non-negative, received ${scaleBits.toString()}`)
  }
  const intPart = bigintIntLog2Floor(n)
  if (scaleBits === 0n) {
    return intPart
  }
  const workBits = scaleBits + 24n
  const two = 1n << (workBits + 1n)
  let x = (n << workBits) >> intPart
  let frac = 0n
  for (let bit = 0n; bit < scaleBits; bit += 1n) {
    x = (x * x) >> workBits
    frac <<= 1n
    if (x >= two) {
      x >>= 1n
      frac |= 1n
    }
  }
  return (intPart << scaleBits) | frac
}

/**
 * Validates a `d`-dimensional lattice shape (`d >= 1`, every axis `>= 0` safe integer)
 * and returns its exact total element count `product(shape)`.
 */
export function computeLatticeSize(shape: readonly number[]): number {
  if (shape.length === 0) {
    throw new RangeError('Lattice shape must have at least 1 dimension')
  }
  let total = 1
  for (let i = 0; i < shape.length; i += 1) {
    const dim = shape[i]!
    assertNonNegativeInteger(dim, `shape[${String(i)}]`)
    total *= dim
    if (!Number.isSafeInteger(total)) {
      throw new RangeError('Lattice size exceeds safe integer index capacity')
    }
  }
  return total
}

/**
 * Computes row-major strides for a `d`-dimensional lattice shape.
 */
export function computeLatticeStrides(shape: readonly number[]): readonly number[] {
  computeLatticeSize(shape)
  const dims = shape.length
  const strides = new Array<number>(dims)
  let stride = 1
  for (let ax = dims - 1; ax >= 0; ax -= 1) {
    strides[ax] = stride
    stride *= shape[ax]!
  }
  return Object.freeze(strides)
}

/** Converts a row-major flat index into `d`-D `bigint` lattice coordinates. */
export function flatIndexToCoords(
  flatIndex: number,
  shape: readonly number[],
  strides?: readonly number[],
): readonly bigint[] {
  const s = strides ?? computeLatticeStrides(shape)
  const coords = new Array<bigint>(shape.length)
  let rem = flatIndex
  for (let ax = 0; ax < shape.length; ax += 1) {
    const stride = s[ax]!
    if (stride === 0) {
      coords[ax] = 0n
    } else {
      const q = (rem - (rem % stride)) / stride
      coords[ax] = BigInt(q)
      rem = rem % stride
    }
  }
  return Object.freeze(coords)
}

/** Converts `d`-D integer coordinates into a row-major flat index. */
export function coordsToFlatIndex(
  coords: readonly number[],
  shape: readonly number[],
  strides?: readonly number[],
): number {
  if (coords.length !== shape.length) {
    throw new RangeError(
      `Coordinate rank ${String(coords.length)} does not match shape rank ${String(shape.length)}`,
    )
  }
  const s = strides ?? computeLatticeStrides(shape)
  let index = 0
  for (let ax = 0; ax < shape.length; ax += 1) {
    const c = coords[ax]!
    const dim = shape[ax]!
    if (!Number.isSafeInteger(c) || c < 0 || c >= dim) {
      throw new RangeError(
        `Coordinate ${String(c)} out of bounds [0, ${String(dim)}) on axis ${String(ax)}`,
      )
    }
    index += c * s[ax]!
  }
  return index
}

function serializeCoordTuple(coords: readonly bigint[]): string {
  if (coords.length === 0) {
    return ''
  }
  const parts = new Array<string>(coords.length)
  for (let i = 0; i < coords.length; i += 1) {
    parts[i] = coords[i]!.toString()
  }
  return parts.join(',')
}

// ============================================================================
// 1. Universal Discrete Event Algebra & Bounded Asynchronous Multi-Rate Bus
// ============================================================================

/** Canonical discrete signal observation on a generic channel and `d`-D coordinate tuple. */
export interface DiscreteSignalEvent {
  readonly channelId: bigint
  readonly coords: readonly bigint[]
  readonly value: bigint
  readonly tick: bigint
}

/** Canonical discrete action emission on a generic action channel. */
export interface DiscreteActionEvent {
  readonly actionChannelId: bigint
  readonly actionValue: bigint
  readonly tick: bigint
}

/** Immutable causal time window `[startTick, endTick)` containing canonically ordered events and actions. */
export interface CausalWindow {
  readonly windowIndex: bigint
  readonly startTick: bigint
  readonly endTick: bigint
  readonly events: readonly DiscreteSignalEvent[]
  readonly actions: readonly DiscreteActionEvent[]
  /** `true` when this ring-stored window dropped items to stay within `maxRingEvents`. */
  readonly truncated?: boolean
  /** Exact count of signal+action items dropped when bounding this window for the ring. */
  readonly droppedEventCount?: bigint
}

/** Configuration for `CausalStreamBus`. */
export interface CausalStreamBusConfig {
  readonly windowTicks: bigint
  readonly originTick?: bigint
  readonly maxRingWindows: number
  readonly maxRingEvents: number
  /**
   * When `true` and slicing without an explicit `upToTick`, advances directly across empty
   * inter-event gaps to the next pending event's window without churning empty ring windows.
   */
  readonly skipEmptyGaps?: boolean
}

/** Exact memory and eviction accounting snapshot for the bounded circular ring buffer. */
export interface RingBufferStats {
  readonly windowCount: number
  readonly eventCount: number
  readonly signalEventCount: number
  readonly actionEventCount: number
  readonly maxRingWindows: number
  readonly maxRingEvents: number
  readonly evictedWindowCount: bigint
  readonly evictedEventCount: bigint
  readonly droppedLateEventCount: bigint
  readonly droppedLateActionCount: bigint
  readonly truncatedWindowCount?: bigint
}

/** Bounded range query result exposing explicit truncation and eviction visibility. */
export interface BoundedWindowQueryResult {
  readonly windows: readonly CausalWindow[]
  readonly truncated: boolean
  readonly evictedBeforeRange: boolean
}

/** Bounded raw-event range query result exposing explicit truncation and eviction visibility. */
export interface BoundedEventQueryResult {
  readonly events: readonly DiscreteSignalEvent[]
  readonly truncated: boolean
  readonly evictedBeforeRange: boolean
}

/** Constructs a frozen canonical `DiscreteSignalEvent`. */
export function makeDiscreteSignalEvent(
  channelId: bigint,
  coords: readonly bigint[],
  value: bigint,
  tick: bigint,
): DiscreteSignalEvent {
  return Object.freeze({
    channelId,
    coords: Object.freeze([...coords]),
    value,
    tick,
  })
}

/** Constructs a frozen canonical `DiscreteActionEvent`. */
export function makeDiscreteActionEvent(
  actionChannelId: bigint,
  actionValue: bigint,
  tick: bigint,
): DiscreteActionEvent {
  return Object.freeze({
    actionChannelId,
    actionValue,
    tick,
  })
}

/** Canonical comparator on `DiscreteSignalEvent`: `(tick, channelId, coords, value)`. */
export function compareDiscreteSignalEvent(
  a: DiscreteSignalEvent,
  b: DiscreteSignalEvent,
): -1 | 0 | 1 {
  const tCmp = compareBigInt(a.tick, b.tick)
  if (tCmp !== 0) {
    return tCmp
  }
  const cCmp = compareBigInt(a.channelId, b.channelId)
  if (cCmp !== 0) {
    return cCmp
  }
  const coordCmp = compareBigIntTuples(a.coords, b.coords)
  if (coordCmp !== 0) {
    return coordCmp
  }
  return compareBigInt(a.value, b.value)
}

/** Canonical comparator on `DiscreteActionEvent`: `(tick, actionChannelId, actionValue)`. */
export function compareDiscreteActionEvent(
  a: DiscreteActionEvent,
  b: DiscreteActionEvent,
): -1 | 0 | 1 {
  const tCmp = compareBigInt(a.tick, b.tick)
  if (tCmp !== 0) {
    return tCmp
  }
  const cCmp = compareBigInt(a.actionChannelId, b.actionChannelId)
  if (cCmp !== 0) {
    return cCmp
  }
  return compareBigInt(a.actionValue, b.actionValue)
}

/**
 * Shifts each signal event backward by its calibrated per-channel transport delay
 * `alignedTick = event.tick - (channelDelays.get(event.channelId) ?? 0n)`
 * and returns a canonically sorted immutable stream for synchronous causal attribution.
 */
export function alignEventStream(
  events: readonly DiscreteSignalEvent[],
  channelDelays: ReadonlyMap<bigint, bigint>,
): readonly DiscreteSignalEvent[] {
  const aligned = new Array<DiscreteSignalEvent>(events.length)
  for (let i = 0; i < events.length; i += 1) {
    const ev = events[i]!
    const delay = channelDelays.get(ev.channelId) ?? 0n
    aligned[i] = makeDiscreteSignalEvent(ev.channelId, ev.coords, ev.value, ev.tick - delay)
  }
  aligned.sort(compareDiscreteSignalEvent)
  return Object.freeze(aligned)
}

/**
 * Asynchronous multi-rate discrete stream bus with deterministic causal window slicing
 * and a strictly memory-bounded circular raw-event ring buffer (`maxRingWindows`,
 * `maxRingEvents`) for lazy `k = 1` contradiction unpacking without unbounded memory growth.
 */
export class CausalStreamBus {
  readonly windowTicks: bigint
  readonly originTick: bigint
  readonly maxRingWindows: number
  readonly maxRingEvents: number
  readonly skipEmptyGaps: boolean

  private readonly explicitOrigin: boolean
  private hasSliced = false
  private nextWindowIndex = 0n

  private pendingEvents: DiscreteSignalEvent[] = []
  private pendingActions: DiscreteActionEvent[] = []
  private pendingEventsSorted = true
  private pendingActionsSorted = true

  private readonly ring: CausalWindow[] = []
  private readonly ringByIndex = new Map<bigint, CausalWindow>()
  private totalRingSignalEvents = 0
  private totalRingActionEvents = 0

  private evictedWindowCount = 0n
  private evictedEventCount = 0n
  private droppedLateEventCount = 0n
  private droppedLateActionCount = 0n
  private truncatedWindowCount = 0n

  constructor(config: CausalStreamBusConfig) {
    if (config.windowTicks <= 0n) {
      throw new RangeError(
        `CausalStreamBus windowTicks must be positive, received ${config.windowTicks.toString()}`,
      )
    }
    assertPositiveInteger(config.maxRingWindows, 'maxRingWindows')
    assertPositiveInteger(config.maxRingEvents, 'maxRingEvents')
    this.windowTicks = config.windowTicks
    this.explicitOrigin = config.originTick !== undefined
    this.originTick = config.originTick ?? 0n
    this.maxRingWindows = config.maxRingWindows
    this.maxRingEvents = config.maxRingEvents
    this.skipEmptyGaps = config.skipEmptyGaps ?? false
  }

  /** Ingests a single asynchronous signal event. */
  ingestEvent(event: DiscreteSignalEvent): void {
    this.pendingEvents.push(
      makeDiscreteSignalEvent(event.channelId, event.coords, event.value, event.tick),
    )
    this.pendingEventsSorted = false
  }

  /** Ingests a batch of asynchronous signal events arriving at arbitrary rates and ticks. */
  ingestEvents(events: readonly DiscreteSignalEvent[]): void {
    for (let i = 0; i < events.length; i += 1) {
      const ev = events[i]!
      this.pendingEvents.push(makeDiscreteSignalEvent(ev.channelId, ev.coords, ev.value, ev.tick))
    }
    if (events.length > 0) {
      this.pendingEventsSorted = false
    }
  }

  /** Ingests a single asynchronous action event. */
  ingestAction(action: DiscreteActionEvent): void {
    this.pendingActions.push(
      makeDiscreteActionEvent(action.actionChannelId, action.actionValue, action.tick),
    )
    this.pendingActionsSorted = false
  }

  /** Ingests a batch of asynchronous action events. */
  ingestActions(actions: readonly DiscreteActionEvent[]): void {
    for (let i = 0; i < actions.length; i += 1) {
      const act = actions[i]!
      this.pendingActions.push(
        makeDiscreteActionEvent(act.actionChannelId, act.actionValue, act.tick),
      )
    }
    if (actions.length > 0) {
      this.pendingActionsSorted = false
    }
  }

  /** Number of unsliced pending signal events currently queued. */
  pendingEventCount(): number {
    return this.pendingEvents.length
  }

  /** Number of unsliced pending action events currently queued. */
  pendingActionCount(): number {
    return this.pendingActions.length
  }

  /** Returns the integer window index containing `tick`. */
  windowIndexForTick(tick: bigint): bigint {
    return bigintFloorDiv(tick - this.originTick, this.windowTicks)
  }

  /** Returns the half-open `[startTick, endTick)` bounds of `windowIndex`. */
  windowBounds(windowIndex: bigint): { readonly startTick: bigint; readonly endTick: bigint } {
    const startTick = this.originTick + windowIndex * this.windowTicks
    return Object.freeze({
      startTick,
      endTick: startTick + this.windowTicks,
    })
  }

  /**
   * Advances the causal cursor by exactly one window `[startTick, endTick)`,
   * slices all pending signal and action events in that half-open interval,
   * stores the bounded snapshot in the circular ring buffer, and returns the window.
   */
  advanceWindow(): CausalWindow {
    this.ensurePendingSorted()
    this.alignInitialWindowIfNeeded()

    const winIndex = this.nextWindowIndex
    const { startTick, endTick } = this.windowBounds(winIndex)
    this.nextWindowIndex = winIndex + 1n
    this.hasSliced = true

    this.drainLatePendingBefore(startTick)

    const winEvents: DiscreteSignalEvent[] = []
    let evIdx = 0
    while (evIdx < this.pendingEvents.length && this.pendingEvents[evIdx]!.tick < endTick) {
      winEvents.push(this.pendingEvents[evIdx]!)
      evIdx += 1
    }
    if (evIdx > 0) {
      this.pendingEvents = this.pendingEvents.slice(evIdx)
    }

    const winActions: DiscreteActionEvent[] = []
    let actIdx = 0
    while (actIdx < this.pendingActions.length && this.pendingActions[actIdx]!.tick < endTick) {
      winActions.push(this.pendingActions[actIdx]!)
      actIdx += 1
    }
    if (actIdx > 0) {
      this.pendingActions = this.pendingActions.slice(actIdx)
    }

    const windowRecord: CausalWindow = Object.freeze({
      windowIndex: winIndex,
      startTick,
      endTick,
      events: Object.freeze(winEvents),
      actions: Object.freeze(winActions),
      truncated: false,
      droppedEventCount: 0n,
    })

    this.pushToRing(windowRecord)
    return windowRecord
  }

  /**
   * Slices all pending causal windows up to `upToTick` (inclusive of windows whose
   * `endTick <= upToTick`, or covering all pending events/actions when `upToTick` is omitted).
   */
  sliceWindows(upToTick?: bigint): readonly CausalWindow[] {
    this.ensurePendingSorted()
    this.alignInitialWindowIfNeeded()
    this.drainLatePendingBefore(this.windowBounds(this.nextWindowIndex).startTick)

    const hasPending = this.pendingEvents.length > 0 || this.pendingActions.length > 0
    if (upToTick === undefined && !hasPending) {
      return Object.freeze([])
    }

    let lastWindowIndex: bigint
    if (upToTick !== undefined) {
      // Emit every window with endTick <= upToTick, i.e., windowIndex <= floor((upToTick - origin) / windowTicks) - 1
      // when aligned, or window containing upToTick - 1n.
      if (upToTick <= this.windowBounds(this.nextWindowIndex).startTick) {
        return Object.freeze([])
      }
      lastWindowIndex = bigintFloorDiv(upToTick - this.originTick, this.windowTicks) - 1n
      if (lastWindowIndex < this.nextWindowIndex) {
        return Object.freeze([])
      }
    } else {
      let maxTick: bigint | undefined
      if (this.pendingEvents.length > 0) {
        maxTick = this.pendingEvents[this.pendingEvents.length - 1]!.tick
      }
      if (this.pendingActions.length > 0) {
        const aMax = this.pendingActions[this.pendingActions.length - 1]!.tick
        if (maxTick === undefined || aMax > maxTick) {
          maxTick = aMax
        }
      }
      if (maxTick === undefined) {
        return Object.freeze([])
      }
      lastWindowIndex = this.windowIndexForTick(maxTick)
    }

    const out: CausalWindow[] = []
    while (this.nextWindowIndex <= lastWindowIndex) {
      if (this.skipEmptyGaps && upToTick === undefined) {
        const earliestPendingTick = this.peekMinPendingTick()
        if (earliestPendingTick === undefined) {
          break
        }
        const earliestPendingWin = this.windowIndexForTick(earliestPendingTick)
        if (earliestPendingWin > this.nextWindowIndex) {
          this.nextWindowIndex = earliestPendingWin
          if (this.nextWindowIndex > lastWindowIndex) {
            break
          }
        }
      }
      out.push(this.advanceWindow())
    }
    return Object.freeze(out)
  }

  /** Total raw events (signal + action) currently retained in the bounded ring buffer. */
  ringEventCount(): number {
    return this.totalRingSignalEvents + this.totalRingActionEvents
  }

  /** Raw signal events currently retained in the bounded ring buffer. */
  ringSignalEventCount(): number {
    return this.totalRingSignalEvents
  }

  /** Raw action events currently retained in the bounded ring buffer. */
  ringActionEventCount(): number {
    return this.totalRingActionEvents
  }

  /** Number of causal windows currently retained in the bounded ring buffer. */
  ringWindowCount(): number {
    return this.ring.length
  }

  /** Exact memory and eviction accounting snapshot. */
  ringMemoryStats(): RingBufferStats {
    return Object.freeze({
      windowCount: this.ring.length,
      eventCount: this.ringEventCount(),
      signalEventCount: this.totalRingSignalEvents,
      actionEventCount: this.totalRingActionEvents,
      maxRingWindows: this.maxRingWindows,
      maxRingEvents: this.maxRingEvents,
      evictedWindowCount: this.evictedWindowCount,
      evictedEventCount: this.evictedEventCount,
      droppedLateEventCount: this.droppedLateEventCount,
      droppedLateActionCount: this.droppedLateActionCount,
      truncatedWindowCount: this.truncatedWindowCount,
    })
  }

  /** O(1) lookup of a retained raw `CausalWindow` by its integer `windowIndex`. */
  getRawWindow(windowIndex: bigint): CausalWindow | undefined {
    return this.ringByIndex.get(windowIndex)
  }

  /**
   * Returns all retained raw `CausalWindow`s overlapping `[startTick, endTick)`
   * in ascending `windowIndex` order, together with explicit `truncated` and
   * `evictedBeforeRange` indicators.
   */
  queryRawWindowRangeBounded(startTick: bigint, endTick: bigint): BoundedWindowQueryResult {
    if (endTick <= startTick) {
      return Object.freeze({
        windows: Object.freeze([]),
        truncated: false,
        evictedBeforeRange: false,
      })
    }
    const matched: CausalWindow[] = []
    let anyWindowTruncated = false
    for (let i = 0; i < this.ring.length; i += 1) {
      const w = this.ring[i]!
      if (w.endTick > startTick && w.startTick < endTick) {
        matched.push(w)
        if (w.truncated === true) {
          anyWindowTruncated = true
        }
      }
    }
    const evictedBeforeRange =
      this.evictedWindowCount > 0n &&
      (this.ring.length === 0 || startTick < this.ring[0]!.startTick)
    return Object.freeze({
      windows: Object.freeze(matched),
      truncated: anyWindowTruncated || evictedBeforeRange,
      evictedBeforeRange,
    })
  }

  /**
   * Returns all retained raw `CausalWindow`s overlapping `[startTick, endTick)`
   * in ascending `windowIndex` order.
   */
  queryRawWindowRange(startTick: bigint, endTick: bigint): readonly CausalWindow[] {
    return this.queryRawWindowRangeBounded(startTick, endTick).windows
  }

  /**
   * Returns all retained raw `DiscreteSignalEvent`s with `tick` in `[startTick, endTick)`
   * in canonical order alongside explicit `truncated` and `evictedBeforeRange` flags.
   */
  queryRawEventsInRangeBounded(startTick: bigint, endTick: bigint): BoundedEventQueryResult {
    if (endTick <= startTick) {
      return Object.freeze({
        events: Object.freeze([]),
        truncated: false,
        evictedBeforeRange: false,
      })
    }
    const winRes = this.queryRawWindowRangeBounded(startTick, endTick)
    const out: DiscreteSignalEvent[] = []
    for (let i = 0; i < winRes.windows.length; i += 1) {
      const evs = winRes.windows[i]!.events
      for (let j = 0; j < evs.length; j += 1) {
        const ev = evs[j]!
        if (ev.tick >= startTick && ev.tick < endTick) {
          out.push(ev)
        }
      }
    }
    return Object.freeze({
      events: Object.freeze(out),
      truncated: winRes.truncated,
      evictedBeforeRange: winRes.evictedBeforeRange,
    })
  }

  /**
   * Returns all retained raw `DiscreteSignalEvent`s with `tick` in `[startTick, endTick)`
   * in canonical order (for lazy `k = 1` contradiction unpacking).
   */
  queryRawEventsInRange(startTick: bigint, endTick: bigint): readonly DiscreteSignalEvent[] {
    return this.queryRawEventsInRangeBounded(startTick, endTick).events
  }

  /** Convenience delegate to `alignEventStream` for synchronous causal attribution. */
  alignEventStream(
    events: readonly DiscreteSignalEvent[],
    channelDelays: ReadonlyMap<bigint, bigint>,
  ): readonly DiscreteSignalEvent[] {
    return alignEventStream(events, channelDelays)
  }

  private peekMinPendingTick(): bigint | undefined {
    let minTick: bigint | undefined
    if (this.pendingEvents.length > 0) {
      minTick = this.pendingEvents[0]!.tick
    }
    if (this.pendingActions.length > 0) {
      const aMin = this.pendingActions[0]!.tick
      if (minTick === undefined || aMin < minTick) {
        minTick = aMin
      }
    }
    return minTick
  }

  private alignInitialWindowIfNeeded(): void {
    if (this.hasSliced || this.explicitOrigin) {
      return
    }
    const minTick = this.peekMinPendingTick()
    if (minTick !== undefined) {
      this.nextWindowIndex = this.windowIndexForTick(minTick)
    }
  }

  private drainLatePendingBefore(startTick: bigint): void {
    let evDrop = 0
    while (evDrop < this.pendingEvents.length && this.pendingEvents[evDrop]!.tick < startTick) {
      this.droppedLateEventCount += 1n
      evDrop += 1
    }
    if (evDrop > 0) {
      this.pendingEvents = this.pendingEvents.slice(evDrop)
    }

    let actDrop = 0
    while (actDrop < this.pendingActions.length && this.pendingActions[actDrop]!.tick < startTick) {
      this.droppedLateActionCount += 1n
      actDrop += 1
    }
    if (actDrop > 0) {
      this.pendingActions = this.pendingActions.slice(actDrop)
    }
  }

  private ensurePendingSorted(): void {
    if (!this.pendingEventsSorted) {
      this.pendingEvents.sort(compareDiscreteSignalEvent)
      this.pendingEventsSorted = true
    }
    if (!this.pendingActionsSorted) {
      this.pendingActions.sort(compareDiscreteActionEvent)
      this.pendingActionsSorted = true
    }
  }

  private evictOldestRingWindow(): void {
    const oldest = this.ring.shift()
    if (oldest === undefined) {
      return
    }
    this.ringByIndex.delete(oldest.windowIndex)
    this.totalRingSignalEvents -= oldest.events.length
    this.totalRingActionEvents -= oldest.actions.length
    this.evictedWindowCount += 1n
    this.evictedEventCount += BigInt(oldest.events.length + oldest.actions.length)
  }

  private boundSingleWindowForRing(windowRecord: CausalWindow): CausalWindow {
    const total = windowRecord.events.length + windowRecord.actions.length
    if (total <= this.maxRingEvents) {
      return windowRecord
    }
    // Deterministically retain the newest `maxRingEvents` items across signals and actions
    // ordered by (tick, kind, originalIndex) so `ringEventCount() <= maxRingEvents` holds strictly.
    type TaggedEntry =
      | { readonly kind: 0; readonly tick: bigint; readonly idx: number; readonly ev: DiscreteSignalEvent }
      | { readonly kind: 1; readonly tick: bigint; readonly idx: number; readonly act: DiscreteActionEvent }

    const tagged: TaggedEntry[] = []
    for (let i = 0; i < windowRecord.events.length; i += 1) {
      const ev = windowRecord.events[i]!
      tagged.push({ kind: 0, tick: ev.tick, idx: i, ev })
    }
    for (let i = 0; i < windowRecord.actions.length; i += 1) {
      const act = windowRecord.actions[i]!
      tagged.push({ kind: 1, tick: act.tick, idx: i, act })
    }
    tagged.sort((a, b) => {
      const tCmp = compareBigInt(a.tick, b.tick)
      if (tCmp !== 0) {
        return tCmp
      }
      if (a.kind !== b.kind) {
        return a.kind < b.kind ? -1 : 1
      }
      return a.idx < b.idx ? -1 : a.idx > b.idx ? 1 : 0
    })

    const dropCount = tagged.length - this.maxRingEvents
    this.evictedEventCount += BigInt(dropCount)
    this.truncatedWindowCount += 1n
    const keptEvents: DiscreteSignalEvent[] = []
    const keptActions: DiscreteActionEvent[] = []
    for (let i = dropCount; i < tagged.length; i += 1) {
      const item = tagged[i]!
      if (item.kind === 0) {
        keptEvents.push(item.ev)
      } else {
        keptActions.push(item.act)
      }
    }
    keptEvents.sort(compareDiscreteSignalEvent)
    keptActions.sort(compareDiscreteActionEvent)

    return Object.freeze({
      windowIndex: windowRecord.windowIndex,
      startTick: windowRecord.startTick,
      endTick: windowRecord.endTick,
      events: Object.freeze(keptEvents),
      actions: Object.freeze(keptActions),
      truncated: true,
      droppedEventCount: BigInt(dropCount),
    })
  }

  private pushToRing(windowRecord: CausalWindow): void {
    const stored = this.boundSingleWindowForRing(windowRecord)
    const incomingSize = stored.events.length + stored.actions.length

    while (this.ring.length >= this.maxRingWindows) {
      this.evictOldestRingWindow()
    }
    while (this.ring.length > 0 && this.ringEventCount() + incomingSize > this.maxRingEvents) {
      this.evictOldestRingWindow()
    }

    this.ring.push(stored)
    this.ringByIndex.set(stored.windowIndex, stored)
    this.totalRingSignalEvents += stored.events.length
    this.totalRingActionEvents += stored.actions.length
  }
}

// ============================================================================
// 2. Domain-Agnostic Transport-Delay Discovery (Exact Pure-BigInt Scoring)
// ============================================================================

export type DelayObservableMode = 'value' | 'delta'

export interface DelayDiscoveryOptions {
  readonly maxLagTicks: bigint
  readonly minLagTicks?: bigint
  readonly lagStepTicks?: bigint
  readonly toleranceTicks?: bigint
  readonly mode?: 'auto' | DelayObservableMode
  readonly actionChannelId?: bigint
  readonly minMatchedSamples?: number
  readonly scaleBits?: bigint
}

export interface CandidateDelayScore {
  readonly lagTicks: bigint
  readonly mode: DelayObservableMode
  readonly matchedSamples: number
  readonly contradictionCount: bigint
  readonly sameActionPairCount?: bigint
  readonly contradictionCost: DiscreteCost
  readonly mutualInfoGainScaledBits: bigint
  readonly rawMutualInfoSumScaledBits: bigint
  readonly mdlNetGainScaledBits: bigint
  readonly totalResidualTicks: bigint
  readonly distinctActionCount: number
  readonly distinctOutputCount: number
}

export interface ChannelDelayCalibration {
  readonly channelId: bigint
  readonly estimatedDelayTicks: bigint
  readonly bestMode: DelayObservableMode
  readonly matchedSamplesAtBest: number
  readonly contradictionCountAtBest: bigint
  readonly mutualInfoGainScaledBits: bigint
  readonly mdlNetGainScaledBits: bigint
  readonly candidateScores: readonly CandidateDelayScore[]
  readonly uniquelyIdentified: boolean
}

export interface DelayCalibrationReport {
  readonly channels: readonly ChannelDelayCalibration[]
  readonly channelDelays: ReadonlyMap<bigint, bigint>
  readonly allUniquelyIdentified: boolean
  readonly scaleBits: bigint
}

interface ChannelTimelineSample {
  readonly tick: bigint
  readonly valueKey: string
  readonly deltaKey: string | undefined
}

function buildActionTimeline(
  actions: readonly DiscreteActionEvent[],
  actionChannelId?: bigint,
): readonly { readonly tick: bigint; readonly actionKey: string }[] {
  const filtered: DiscreteActionEvent[] = []
  for (let i = 0; i < actions.length; i += 1) {
    const act = actions[i]!
    if (actionChannelId === undefined || act.actionChannelId === actionChannelId) {
      filtered.push(act)
    }
  }
  filtered.sort(compareDiscreteActionEvent)

  const timeline: { readonly tick: bigint; readonly actionKey: string }[] = []
  let i = 0
  while (i < filtered.length) {
    const tick = filtered[i]!.tick
    const parts: string[] = []
    while (i < filtered.length && filtered[i]!.tick === tick) {
      const act = filtered[i]!
      parts.push(`${act.actionChannelId.toString()}:${act.actionValue.toString()}`)
      i += 1
    }
    timeline.push({ tick, actionKey: parts.join('|') })
  }
  return timeline
}

function buildChannelTimelines(
  events: readonly DiscreteSignalEvent[],
): ReadonlyMap<bigint, readonly ChannelTimelineSample[]> {
  const sorted = [...events].sort(compareDiscreteSignalEvent)
  const byChannel = new Map<bigint, DiscreteSignalEvent[]>()
  for (let i = 0; i < sorted.length; i += 1) {
    const ev = sorted[i]!
    let list = byChannel.get(ev.channelId)
    if (list === undefined) {
      list = []
      byChannel.set(ev.channelId, list)
    }
    list.push(ev)
  }

  const channelIds = [...byChannel.keys()].sort(compareBigInt)
  const timelines = new Map<bigint, readonly ChannelTimelineSample[]>()

  for (let c = 0; c < channelIds.length; c += 1) {
    const channelId = channelIds[c]!
    const chEvents = byChannel.get(channelId)!
    const samples: ChannelTimelineSample[] = []
    let prevCoordValues: Map<string, bigint> | undefined

    let i = 0
    while (i < chEvents.length) {
      const tick = chEvents[i]!.tick
      const valueParts: string[] = []
      const deltaParts: string[] = []
      const currCoordValues = new Map<string, bigint>()

      while (i < chEvents.length && chEvents[i]!.tick === tick) {
        const ev = chEvents[i]!
        const cKey = serializeCoordTuple(ev.coords)
        currCoordValues.set(cKey, ev.value)
        valueParts.push(`${cKey}=${ev.value.toString()}`)
        if (prevCoordValues !== undefined) {
          const prevVal = prevCoordValues.get(cKey)
          const diff = prevVal !== undefined ? ev.value - prevVal : ev.value
          deltaParts.push(`${cKey}=${diff.toString()}`)
        }
        i += 1
      }

      samples.push({
        tick,
        valueKey: valueParts.join(';'),
        deltaKey: prevCoordValues !== undefined ? deltaParts.join(';') : undefined,
      })
      prevCoordValues = currCoordValues
    }

    timelines.set(channelId, samples)
  }

  return timelines
}

function findFirstSampleAtOrAfter(
  samples: readonly ChannelTimelineSample[],
  targetTick: bigint,
): number {
  let lo = 0
  let hi = samples.length
  while (lo < hi) {
    const mid = (lo + hi) >> 1
    if (samples[mid]!.tick < targetTick) {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  return lo
}

function detectApproximateDriverPeriods(
  actionTimeline: readonly { readonly tick: bigint; readonly actionKey: string }[],
  minLagTicks: bigint,
  maxLagTicks: bigint,
  lagStepTicks: bigint,
  minMatchedSamples: number,
): readonly bigint[] {
  const lagSpan = maxLagTicks - minLagTicks
  if (lagSpan <= 0n || actionTimeline.length < 4) {
    return Object.freeze([])
  }
  const tickToIndex = new Map<bigint, number>()
  for (let i = 0; i < actionTimeline.length; i += 1) {
    tickToIndex.set(actionTimeline[i]!.tick, i)
  }
  const minPairs = BigInt(minNumber(minMatchedSamples, maxNumber(4, actionTimeline.length >> 2)))
  const detectedPeriods: bigint[] = []

  for (let period = lagStepTicks; period <= lagSpan; period += lagStepTicks) {
    let pairCount = 0n
    let matchCount = 0n
    const leftCounts = new Map<string, bigint>()
    const rightCounts = new Map<string, bigint>()
    let transPairs = 0n
    let transMatches = 0n

    for (let i = 0; i < actionTimeline.length; i += 1) {
      const item = actionTimeline[i]!
      const shiftedIdx = tickToIndex.get(item.tick + period)
      if (shiftedIdx === undefined) {
        continue
      }
      const shiftedItem = actionTimeline[shiftedIdx]!
      pairCount += 1n
      leftCounts.set(item.actionKey, (leftCounts.get(item.actionKey) ?? 0n) + 1n)
      rightCounts.set(shiftedItem.actionKey, (rightCounts.get(shiftedItem.actionKey) ?? 0n) + 1n)
      if (shiftedItem.actionKey === item.actionKey) {
        matchCount += 1n
      }
      // Track non-plateau transition repetition so sparse pulses and held step plateaus
      // are never conflated with genuine periodic driver oscillation.
      if (i > 0 && item.actionKey !== actionTimeline[i - 1]!.actionKey) {
        transPairs += 1n
        const shiftedIsTransition =
          shiftedIdx > 0 && shiftedItem.actionKey !== actionTimeline[shiftedIdx - 1]!.actionKey
        if (shiftedItem.actionKey === item.actionKey && shiftedIsTransition) {
          transMatches += 1n
        }
      }
    }

    if (pairCount < minPairs) {
      continue
    }

    let expectedMatchNum = 0n
    for (const [sym, lCnt] of leftCounts.entries()) {
      const rCnt = rightCounts.get(sym) ?? 0n
      expectedMatchNum += lCnt * rCnt
    }
    const totalPairsSq = pairCount * pairCount
    const kappaDen = totalPairsSq - expectedMatchNum
    if (kappaDen <= 0n) {
      continue
    }
    const kappaNum = pairCount * matchCount - expectedMatchNum
    // Require BOTH chance-adjusted agreement (Cohen's kappa >= 3/4) AND repeated transitions (>= 3/4).
    const highChanceAdjustedAgreement = kappaNum > 0n && kappaNum * 4n >= kappaDen * 3n
    const highTransitionRepetition = transPairs >= 2n && transMatches * 4n >= transPairs * 3n
    if (highChanceAdjustedAgreement && highTransitionRepetition) {
      detectedPeriods.push(period)
    }
  }

  return Object.freeze(detectedPeriods)
}

function scoreCandidateDelay(
  actionTimeline: readonly { readonly tick: bigint; readonly actionKey: string }[],
  channelSamples: readonly ChannelTimelineSample[],
  lagTicks: bigint,
  toleranceTicks: bigint,
  mode: DelayObservableMode,
  scaleBits: bigint,
  numCandidateHypotheses: bigint,
): CandidateDelayScore {
  const actionCounts = new Map<string, bigint>()
  const outputCounts = new Map<string, bigint>()
  const jointCounts = new Map<string, Map<string, bigint>>()

  let matchedSamples = 0
  let totalResidualTicks = 0n

  for (let i = 0; i < actionTimeline.length; i += 1) {
    const act = actionTimeline[i]!
    const targetStart = act.tick + lagTicks
    const targetEnd = targetStart + toleranceTicks
    const idx = findFirstSampleAtOrAfter(channelSamples, targetStart)
    if (idx >= channelSamples.length) {
      continue
    }
    const sample = channelSamples[idx]!
    if (sample.tick > targetEnd) {
      continue
    }
    const obsKey = mode === 'value' ? sample.valueKey : sample.deltaKey
    if (obsKey === undefined) {
      continue
    }

    matchedSamples += 1
    totalResidualTicks += sample.tick - targetStart

    actionCounts.set(act.actionKey, (actionCounts.get(act.actionKey) ?? 0n) + 1n)
    outputCounts.set(obsKey, (outputCounts.get(obsKey) ?? 0n) + 1n)
    let byOut = jointCounts.get(act.actionKey)
    if (byOut === undefined) {
      byOut = new Map<string, bigint>()
      jointCounts.set(act.actionKey, byOut)
    }
    byOut.set(obsKey, (byOut.get(obsKey) ?? 0n) + 1n)
  }

  if (matchedSamples === 0) {
    return Object.freeze({
      lagTicks,
      mode,
      matchedSamples: 0,
      contradictionCount: 0n,
      sameActionPairCount: 0n,
      contradictionCost: INF_COST,
      mutualInfoGainScaledBits: 0n,
      rawMutualInfoSumScaledBits: 0n,
      mdlNetGainScaledBits: 0n,
      totalResidualTicks: 0n,
      distinctActionCount: 0,
      distinctOutputCount: 0,
    })
  }

  const nBig = BigInt(matchedSamples)
  let marginalEntropySumScaled = nBig * exactLog2Scaled(nBig, scaleBits)
  for (const ny of outputCounts.values()) {
    marginalEntropySumScaled -= ny * exactLog2Scaled(ny, scaleBits)
  }

  let conditionalEntropySumScaled = 0n
  let contradictionCount = 0n
  let totalSameActionPairs = 0n

  for (const [aKey, na] of actionCounts.entries()) {
    conditionalEntropySumScaled += na * exactLog2Scaled(na, scaleBits)
    const actionPairs = (na * (na - 1n)) >> 1n
    totalSameActionPairs += actionPairs
    let sameActionPairs = actionPairs
    const byOut = jointCounts.get(aKey)!
    for (const nay of byOut.values()) {
      conditionalEntropySumScaled -= nay * exactLog2Scaled(nay, scaleBits)
      sameActionPairs -= (nay * (nay - 1n)) >> 1n
    }
    contradictionCount += sameActionPairs
  }

  const rawDiff = marginalEntropySumScaled - conditionalEntropySumScaled
  const rawMutualInfoSumScaledBits = rawDiff > 0n ? rawDiff : 0n
  const mutualInfoGainScaledBits = rawMutualInfoSumScaledBits / nBig

  const distinctActionCount = actionCounts.size
  const distinctOutputCount = outputCounts.size
  const scaleUnit = 1n << scaleBits
  const searchPenaltyScaled =
    numCandidateHypotheses > 1n ? exactLog2Scaled(numCandidateHypotheses, scaleBits) : 0n
  const detOverheadScaled =
    distinctOutputCount > 1
      ? BigInt(distinctActionCount) * exactLog2Scaled(BigInt(distinctOutputCount), scaleBits)
      : 0n
  const bicContingencyOverheadScaled =
    distinctActionCount > 1 && distinctOutputCount > 1
      ? (BigInt(distinctActionCount - 1) *
          BigInt(distinctOutputCount - 1) *
          exactLog2Scaled(nBig, scaleBits)) >>
        1n
      : 0n

  let modelOverheadScaled: bigint
  if (contradictionCount === 0n) {
    modelOverheadScaled = detOverheadScaled + searchPenaltyScaled
  } else {
    const baseContingency =
      detOverheadScaled > bicContingencyOverheadScaled
        ? detOverheadScaled
        : bicContingencyOverheadScaled
    modelOverheadScaled = baseContingency + scaleUnit + searchPenaltyScaled
  }

  const mdlNetGainScaledBits =
    distinctActionCount > 1 &&
    distinctOutputCount > 1 &&
    totalSameActionPairs > 0n &&
    rawMutualInfoSumScaledBits > modelOverheadScaled
      ? rawMutualInfoSumScaledBits - modelOverheadScaled
      : 0n

  return Object.freeze({
    lagTicks,
    mode,
    matchedSamples,
    contradictionCount,
    sameActionPairCount: totalSameActionPairs,
    contradictionCost: finiteCost(contradictionCount),
    mutualInfoGainScaledBits,
    rawMutualInfoSumScaledBits,
    mdlNetGainScaledBits,
    totalResidualTicks,
    distinctActionCount,
    distinctOutputCount,
  })
}

/**
 * Deterministic preference order on candidate lags (returns `-1` if `a` is strictly better than `b`).
 */
function compareCandidateScoresBetterFirst(
  a: CandidateDelayScore,
  b: CandidateDelayScore,
  minMatchedSamples: number,
): -1 | 0 | 1 {
  const aValid = a.matchedSamples >= minMatchedSamples
  const bValid = b.matchedSamples >= minMatchedSamples
  if (aValid !== bValid) {
    return aValid ? -1 : 1
  }
  const mdlCmp = compareBigInt(b.mdlNetGainScaledBits, a.mdlNetGainScaledBits)
  if (mdlCmp !== 0) {
    return mdlCmp
  }
  const contraCmp = compareBigInt(a.contradictionCount, b.contradictionCount)
  if (contraCmp !== 0) {
    return contraCmp
  }
  const miCmp = compareBigInt(b.mutualInfoGainScaledBits, a.mutualInfoGainScaledBits)
  if (miCmp !== 0) {
    return miCmp
  }
  if (a.matchedSamples !== b.matchedSamples) {
    return a.matchedSamples > b.matchedSamples ? -1 : 1
  }
  const resCmp = compareBigInt(a.totalResidualTicks, b.totalResidualTicks)
  if (resCmp !== 0) {
    return resCmp
  }
  if (a.mode !== b.mode) {
    return a.mode === 'value' ? -1 : 1
  }
  return compareBigInt(a.lagTicks, b.lagTicks)
}

/**
 * Discovers unknown per-channel integer transport delays `Δt_c` purely from raw
 * asynchronous action and signal event streams without any modality assumptions.
 *
 * Uses exact pure-`BigInt` conditional contradiction counts, BIC contingency + multiple-lag
 * search MDL net compression gain, contradiction-rate gating, and approximate driver
 * periodicity detection over both direct-value and sample-delta observables.
 */
export function discoverCausalChannelDelays(
  actions: readonly DiscreteActionEvent[],
  signals: readonly DiscreteSignalEvent[],
  options: DelayDiscoveryOptions,
): DelayCalibrationReport {
  const minLagTicks = options.minLagTicks ?? 0n
  const maxLagTicks = options.maxLagTicks
  const lagStepTicks = options.lagStepTicks ?? 1n
  const toleranceTicks = options.toleranceTicks ?? 0n
  const modeSetting = options.mode ?? 'auto'
  const minMatchedSamples = options.minMatchedSamples ?? 2
  const scaleBits = options.scaleBits ?? LOG2_SCALE_BITS

  if (lagStepTicks <= 0n) {
    throw new RangeError(`lagStepTicks must be positive, received ${lagStepTicks.toString()}`)
  }
  if (maxLagTicks < minLagTicks) {
    throw new RangeError(
      `maxLagTicks (${maxLagTicks.toString()}) must be >= minLagTicks (${minLagTicks.toString()})`,
    )
  }
  if (toleranceTicks < 0n) {
    throw new RangeError(
      `toleranceTicks must be non-negative, received ${toleranceTicks.toString()}`,
    )
  }
  assertPositiveInteger(minMatchedSamples, 'minMatchedSamples')

  const actionTimeline = buildActionTimeline(actions, options.actionChannelId)
  const channelTimelines = buildChannelTimelines(signals)
  const modes: readonly DelayObservableMode[] =
    modeSetting === 'auto' ? ['value', 'delta'] : [modeSetting]
  const numCandidateLags = (maxLagTicks - minLagTicks) / lagStepTicks + 1n
  const numCandidateHypotheses = numCandidateLags * BigInt(modes.length)
  const approxDriverPeriods = detectApproximateDriverPeriods(
    actionTimeline,
    minLagTicks,
    maxLagTicks,
    lagStepTicks,
    minMatchedSamples,
  )

  const channelIds = [...channelTimelines.keys()].sort(compareBigInt)
  const calibrations: ChannelDelayCalibration[] = []
  const channelDelays = new Map<bigint, bigint>()
  let allUniquelyIdentified = channelIds.length > 0

  for (let c = 0; c < channelIds.length; c += 1) {
    const channelId = channelIds[c]!
    const samples = channelTimelines.get(channelId)!
    const perLagBest: CandidateDelayScore[] = []
    const allScores: CandidateDelayScore[] = []

    for (let lag = minLagTicks; lag <= maxLagTicks; lag += lagStepTicks) {
      let bestForLag: CandidateDelayScore | undefined
      for (let m = 0; m < modes.length; m += 1) {
        const score = scoreCandidateDelay(
          actionTimeline,
          samples,
          lag,
          toleranceTicks,
          modes[m]!,
          scaleBits,
          numCandidateHypotheses,
        )
        allScores.push(score)
        if (
          bestForLag === undefined ||
          compareCandidateScoresBetterFirst(score, bestForLag, minMatchedSamples) < 0
        ) {
          bestForLag = score
        }
      }
      if (bestForLag !== undefined) {
        perLagBest.push(bestForLag)
      }
    }

    perLagBest.sort((a, b) => compareCandidateScoresBetterFirst(a, b, minMatchedSamples))
    const best = perLagBest[0]!

    // Find strongest competing lag outside tolerance-window residual echo of the winning peak.
    let competingSecond: CandidateDelayScore | undefined
    for (let i = 1; i < perLagBest.length; i += 1) {
      const cand = perLagBest[i]!
      const lagGap = bigintAbs(cand.lagTicks - best.lagTicks)
      const isToleranceEcho =
        toleranceTicks > 0n &&
        lagGap <= toleranceTicks &&
        cand.totalResidualTicks > best.totalResidualTicks
      if (!isToleranceEcho) {
        competingSecond = cand
        break
      }
    }

    const bestSamePairs = best.sameActionPairCount ?? 0n
    const lowContradictionRate =
      bestSamePairs > 0n &&
      (best.contradictionCount === 0n || best.contradictionCount * 4n < bestSamePairs)

    // Only reject uniqueness on approximate driver periodicity when an actual competing lag
    // at `best.lagTicks ± k * P` inside `[minLagTicks, maxLagTicks]` aliases `best` in
    // normalized per-sample MDL (or ties at zero contradictions).
    let hasPeriodicAlias = false
    if (
      approxDriverPeriods.length > 0 &&
      best.matchedSamples >= minMatchedSamples &&
      best.mdlNetGainScaledBits > 0n
    ) {
      const bestPerSample = bigintFloorDiv(best.mdlNetGainScaledBits, BigInt(best.matchedSamples))
      for (let i = 1; i < perLagBest.length && !hasPeriodicAlias; i += 1) {
        const cand = perLagBest[i]!
        if (cand.matchedSamples < minMatchedSamples || cand.lagTicks === best.lagTicks) {
          continue
        }
        const lagGap = bigintAbs(cand.lagTicks - best.lagTicks)
        let isPeriodMultiple = false
        for (let pIdx = 0; pIdx < approxDriverPeriods.length; pIdx += 1) {
          const period = approxDriverPeriods[pIdx]!
          if (lagGap >= period && lagGap % period === 0n) {
            isPeriodMultiple = true
            break
          }
        }
        if (!isPeriodMultiple) {
          continue
        }
        if (best.contradictionCount === 0n && cand.contradictionCount === 0n) {
          hasPeriodicAlias = true
        } else if (cand.mdlNetGainScaledBits > 0n) {
          const candPerSample = bigintFloorDiv(
            cand.mdlNetGainScaledBits,
            BigInt(cand.matchedSamples),
          )
          if (candPerSample * 4n >= bestPerSample * 3n) {
            hasPeriodicAlias = true
          }
        }
      }
    }

    let uniquelyIdentified = false
    if (
      best.matchedSamples >= minMatchedSamples &&
      best.mdlNetGainScaledBits > 0n &&
      lowContradictionRate &&
      !hasPeriodicAlias
    ) {
      if (
        competingSecond === undefined ||
        competingSecond.matchedSamples < minMatchedSamples ||
        competingSecond.mdlNetGainScaledBits <= 0n
      ) {
        uniquelyIdentified = true
      } else if (
        best.contradictionCount === 0n &&
        competingSecond.contradictionCount === 0n
      ) {
        // Two distinct lags both explain the channel with zero contradictions (periodic/aliased driver).
        uniquelyIdentified = false
      } else {
        // Compare normalized per-sample MDL gain so boundary sample truncation cannot fake uniqueness.
        const bestPerSample = bigintFloorDiv(best.mdlNetGainScaledBits, BigInt(best.matchedSamples))
        const secondPerSample = bigintFloorDiv(
          competingSecond.mdlNetGainScaledBits,
          BigInt(competingSecond.matchedSamples),
        )
        const strictlyBeatsNormalized =
          bestPerSample * 4n >= secondPerSample * 5n ||
          (best.contradictionCount === 0n &&
            competingSecond.contradictionCount > 0n &&
            bestPerSample > secondPerSample)
        uniquelyIdentified =
          best.mdlNetGainScaledBits > competingSecond.mdlNetGainScaledBits &&
          strictlyBeatsNormalized
      }
    }

    if (!uniquelyIdentified) {
      allUniquelyIdentified = false
    }

    channelDelays.set(channelId, best.lagTicks)
    calibrations.push(
      Object.freeze({
        channelId,
        estimatedDelayTicks: best.lagTicks,
        bestMode: best.mode,
        matchedSamplesAtBest: best.matchedSamples,
        contradictionCountAtBest: best.contradictionCount,
        mutualInfoGainScaledBits: best.mutualInfoGainScaledBits,
        mdlNetGainScaledBits: best.mdlNetGainScaledBits,
        candidateScores: Object.freeze(allScores),
        uniquelyIdentified,
      }),
    )
  }

  return Object.freeze({
    channels: Object.freeze(calibrations),
    channelDelays,
    allUniquelyIdentified,
    scaleBits,
  })
}

// ============================================================================
// 3. Exact Lossless d-D Separable Pure-Integer CDF 5/3 Lifting Wavelet
// ============================================================================

/** Single-level 1D CDF 5/3 integer lifting decomposition. */
export interface Lifting1DResult {
  readonly length: number
  readonly approx: readonly bigint[]
  readonly detail: readonly bigint[]
}

/** Multi-level 1D CDF 5/3 integer lifting pyramid. */
export interface MultiLevelLifting1DResult {
  readonly originalLength: number
  readonly requestedLevels: number
  readonly appliedLevels: number
  readonly coarse: readonly bigint[]
  /** `details[0]` is finest (level 1), `details[appliedLevels - 1]` is coarsest detail. */
  readonly details: readonly (readonly bigint[])[]
}

/** Separable `d`-D multi-level CDF 5/3 integer lifting result in packed Mallat layout. */
export interface LiftingNDResult {
  readonly shape: readonly number[]
  readonly coarseShape: readonly number[]
  readonly requestedLevels: number
  readonly appliedLevels: number
  /** Active hyper-rectangle dimensions swept at each level `0 .. appliedLevels - 1`. */
  readonly levelShapes: readonly (readonly number[])[]
  readonly coeffs: readonly bigint[]
}

export interface LiftedSubbandExtractionOptions {
  readonly coarseShape?: readonly number[]
  readonly channelId?: bigint
  readonly tick?: bigint
  readonly alwaysIncludeCoarse?: boolean
}

export interface LiftedSubbandExtractionResult {
  readonly tokens: readonly DiscreteSignalEvent[]
  readonly coarseCount: number
  readonly detailKeptCount: number
  readonly detailPrunedCount: number
  readonly totalCoefficients: number
  readonly compressionRatio: ExactRatio
}

/**
 * Exact reversible 1D Le Gall / Cohen-Daubechies-Feauveau (5/3) integer lifting transform.
 *
 * Uses clamped boundary extension and exact mathematical floor division (`bigintFloorDiv`)
 * so `lifting53Inverse1D(lifting53Forward1D(x))` equals `x` bit-for-bit for every length
 * `n >= 0` and every `bigint` vector.
 */
export function lifting53Forward1D(signal: readonly bigint[]): Lifting1DResult {
  const n = signal.length
  if (n === 0) {
    return Object.freeze({
      length: 0,
      approx: Object.freeze([]),
      detail: Object.freeze([]),
    })
  }
  if (n === 1) {
    return Object.freeze({
      length: 1,
      approx: Object.freeze([signal[0]!]),
      detail: Object.freeze([]),
    })
  }

  const nEven = (n + 1) >> 1
  const nOdd = n >> 1
  const even = new Array<bigint>(nEven)
  const odd = new Array<bigint>(nOdd)

  for (let k = 0; k < nEven; k += 1) {
    even[k] = signal[k << 1]!
  }
  for (let k = 0; k < nOdd; k += 1) {
    odd[k] = signal[(k << 1) + 1]!
  }

  // Predict: d[k] = odd[k] - floor((even[k] + even[min(k + 1, nEven - 1)]) / 2)
  const detail = new Array<bigint>(nOdd)
  for (let k = 0; k < nOdd; k += 1) {
    const eLeft = even[k]!
    const eRight = even[k + 1 < nEven ? k + 1 : nEven - 1]!
    detail[k] = odd[k]! - bigintFloorDiv(eLeft + eRight, 2n)
  }

  // Update: s[k] = even[k] + floor((d_left + d_right + 2) / 4)
  const approx = new Array<bigint>(nEven)
  for (let k = 0; k < nEven; k += 1) {
    const dLeft = detail[k > 0 ? k - 1 : 0]!
    const dRight = detail[k < nOdd ? k : nOdd - 1]!
    approx[k] = even[k]! + bigintFloorDiv(dLeft + dRight + 2n, 4n)
  }

  return Object.freeze({
    length: n,
    approx: Object.freeze(approx),
    detail: Object.freeze(detail),
  })
}

/**
 * Exact algebraic inverse of `lifting53Forward1D`.
 */
export function lifting53Inverse1D(lifted: Lifting1DResult): readonly bigint[] {
  const nEven = lifted.approx.length
  const nOdd = lifted.detail.length
  const n = nEven + nOdd
  if (lifted.length !== n) {
    throw new RangeError(
      `Lifting1DResult length mismatch: declared ${String(lifted.length)} vs approx(${String(nEven)}) + detail(${String(nOdd)})`,
    )
  }
  if (nEven !== (n + 1) >> 1 || nOdd !== n >> 1) {
    throw new RangeError(
      `Invalid 1D lifting subband sizes: approx=${String(nEven)}, detail=${String(nOdd)}`,
    )
  }
  if (n === 0) {
    return Object.freeze([])
  }
  if (n === 1) {
    return Object.freeze([lifted.approx[0]!])
  }

  // Reverse Update: even[k] = s[k] - floor((d_left + d_right + 2) / 4)
  const even = new Array<bigint>(nEven)
  for (let k = 0; k < nEven; k += 1) {
    const dLeft = lifted.detail[k > 0 ? k - 1 : 0]!
    const dRight = lifted.detail[k < nOdd ? k : nOdd - 1]!
    even[k] = lifted.approx[k]! - bigintFloorDiv(dLeft + dRight + 2n, 4n)
  }

  // Reverse Predict: odd[k] = d[k] + floor((even[k] + even[min(k + 1, nEven - 1)]) / 2)
  const out = new Array<bigint>(n)
  for (let k = 0; k < nEven; k += 1) {
    out[k << 1] = even[k]!
  }
  for (let k = 0; k < nOdd; k += 1) {
    const eLeft = even[k]!
    const eRight = even[k + 1 < nEven ? k + 1 : nEven - 1]!
    out[(k << 1) + 1] = lifted.detail[k]! + bigintFloorDiv(eLeft + eRight, 2n)
  }

  return Object.freeze(out)
}

/**
 * Multi-level 1D CDF 5/3 lifting pyramid recursively transforming the coarse `approx` subband.
 */
export function lifting53MultiLevelForward1D(
  signal: readonly bigint[],
  levels: number,
): MultiLevelLifting1DResult {
  assertNonNegativeInteger(levels, 'levels')
  let current: readonly bigint[] = Object.freeze([...signal])
  const details: (readonly bigint[])[] = []

  for (let lvl = 0; lvl < levels; lvl += 1) {
    if (current.length < 2) {
      break
    }
    const step = lifting53Forward1D(current)
    details.push(step.detail)
    current = step.approx
  }

  return Object.freeze({
    originalLength: signal.length,
    requestedLevels: levels,
    appliedLevels: details.length,
    coarse: current,
    details: Object.freeze(details),
  })
}

/**
 * Exact bit-for-bit inverse of `lifting53MultiLevelForward1D`.
 */
export function lifting53MultiLevelInverse1D(
  pyramid: MultiLevelLifting1DResult,
): readonly bigint[] {
  let current: readonly bigint[] = pyramid.coarse
  for (let lvl = pyramid.details.length - 1; lvl >= 0; lvl -= 1) {
    const detail = pyramid.details[lvl]!
    current = lifting53Inverse1D({
      length: current.length + detail.length,
      approx: current,
      detail,
    })
  }
  if (current.length !== pyramid.originalLength) {
    throw new RangeError(
      `Multi-level 1D inverse length mismatch: expected ${String(pyramid.originalLength)}, reconstructed ${String(current.length)}`,
    )
  }
  return current
}

/**
 * Sweeps every 1D fiber along `axis` inside the active sub-hyper-rectangle `activeShape`
 * of a flat row-major buffer `work` of full dimensions `fullShape`.
 */
function apply1DLiftingAlongAxis(
  work: bigint[],
  fullStrides: readonly number[],
  activeShape: readonly number[],
  axis: number,
  direction: 'forward' | 'inverse',
): void {
  const axisLen = activeShape[axis]!
  if (axisLen <= 1) {
    return
  }
  const dims = activeShape.length
  const axisStride = fullStrides[axis]!
  const nEven = (axisLen + 1) >> 1
  const nOdd = axisLen >> 1
  const fiber = new Array<bigint>(axisLen)

  const recurse = (dimIdx: number, baseOffset: number): void => {
    if (dimIdx === dims) {
      if (direction === 'forward') {
        for (let k = 0; k < axisLen; k += 1) {
          fiber[k] = work[baseOffset + k * axisStride]!
        }
        const lifted = lifting53Forward1D(fiber)
        for (let k = 0; k < nEven; k += 1) {
          work[baseOffset + k * axisStride] = lifted.approx[k]!
        }
        for (let k = 0; k < nOdd; k += 1) {
          work[baseOffset + (nEven + k) * axisStride] = lifted.detail[k]!
        }
      } else {
        const approx = new Array<bigint>(nEven)
        const detail = new Array<bigint>(nOdd)
        for (let k = 0; k < nEven; k += 1) {
          approx[k] = work[baseOffset + k * axisStride]!
        }
        for (let k = 0; k < nOdd; k += 1) {
          detail[k] = work[baseOffset + (nEven + k) * axisStride]!
        }
        const restored = lifting53Inverse1D({ length: axisLen, approx, detail })
        for (let k = 0; k < axisLen; k += 1) {
          work[baseOffset + k * axisStride] = restored[k]!
        }
      }
      return
    }

    if (dimIdx === axis) {
      recurse(dimIdx + 1, baseOffset)
      return
    }

    const limit = activeShape[dimIdx]!
    const stride = fullStrides[dimIdx]!
    for (let c = 0; c < limit; c += 1) {
      recurse(dimIdx + 1, baseOffset + c * stride)
    }
  }

  recurse(0, 0)
}

/**
 * Exact lossless separable `d`-D pure-integer CDF 5/3 lifting transform in packed
 * multi-scale Mallat layout. Works identically for arbitrary dimension `d >= 1`,
 * arbitrary even/odd axis lengths, and arbitrary `bigint` values.
 */
export function lifting53ForwardND(
  data: readonly bigint[],
  shape: readonly number[],
  levels: number = 1,
): LiftingNDResult {
  assertNonNegativeInteger(levels, 'levels')
  const total = computeLatticeSize(shape)
  if (data.length !== total) {
    throw new RangeError(
      `lifting53ForwardND data length ${String(data.length)} does not match shape product ${String(total)}`,
    )
  }

  const fullStrides = computeLatticeStrides(shape)
  const work = [...data]
  const activeShape = [...shape]
  const levelShapes: (readonly number[])[] = []

  if (total > 0) {
    for (let lvl = 0; lvl < levels; lvl += 1) {
      let anyLiftable = false
      for (let ax = 0; ax < activeShape.length; ax += 1) {
        if (activeShape[ax]! > 1) {
          anyLiftable = true
          break
        }
      }
      if (!anyLiftable) {
        break
      }

      levelShapes.push(Object.freeze([...activeShape]))
      for (let ax = 0; ax < activeShape.length; ax += 1) {
        apply1DLiftingAlongAxis(work, fullStrides, activeShape, ax, 'forward')
      }
      for (let ax = 0; ax < activeShape.length; ax += 1) {
        const len = activeShape[ax]!
        activeShape[ax] = len > 1 ? (len + 1) >> 1 : len
      }
    }
  }

  return Object.freeze({
    shape: Object.freeze([...shape]),
    coarseShape: Object.freeze(activeShape),
    requestedLevels: levels,
    appliedLevels: levelShapes.length,
    levelShapes: Object.freeze(levelShapes),
    coeffs: Object.freeze(work),
  })
}

/**
 * Exact bit-for-bit algebraic inverse of `lifting53ForwardND`.
 */
export function lifting53InverseND(lifted: LiftingNDResult): readonly bigint[] {
  const total = computeLatticeSize(lifted.shape)
  if (lifted.coeffs.length !== total) {
    throw new RangeError(
      `lifting53InverseND coeff length ${String(lifted.coeffs.length)} does not match shape product ${String(total)}`,
    )
  }
  const fullStrides = computeLatticeStrides(lifted.shape)
  const work = [...lifted.coeffs]
  const dims = lifted.shape.length

  if (total > 0) {
    for (let lvl = lifted.levelShapes.length - 1; lvl >= 0; lvl -= 1) {
      const activeShape = lifted.levelShapes[lvl]!
      for (let ax = dims - 1; ax >= 0; ax -= 1) {
        apply1DLiftingAlongAxis(work, fullStrides, activeShape, ax, 'inverse')
      }
    }
  }

  return Object.freeze(work)
}

/**
 * Converts packed multi-scale lifted `d`-D coefficients into sparse `DiscreteSignalEvent[]`
 * tokens retaining coarse summary coefficients and energy-significant detail coefficients
 * (`|coeff| > threshold`), with exact rational compression accounting.
 */
export function extractLiftedSubbandTokens(
  coeffs: readonly bigint[],
  shape: readonly number[],
  threshold: bigint,
  options?: LiftedSubbandExtractionOptions,
): LiftedSubbandExtractionResult {
  if (threshold < 0n) {
    throw new RangeError(`threshold must be non-negative, received ${threshold.toString()}`)
  }
  const total = computeLatticeSize(shape)
  if (coeffs.length !== total) {
    throw new RangeError(
      `extractLiftedSubbandTokens coeff length ${String(coeffs.length)} does not match shape product ${String(total)}`,
    )
  }

  const coarseShape =
    options?.coarseShape ?? shape.map(dim => (dim > 1 ? (dim + 1) >> 1 : dim))
  if (coarseShape.length !== shape.length) {
    throw new RangeError(
      `coarseShape rank ${String(coarseShape.length)} does not match shape rank ${String(shape.length)}`,
    )
  }
  const channelId = options?.channelId ?? 0n
  const tick = options?.tick ?? 0n
  const alwaysIncludeCoarse = options?.alwaysIncludeCoarse ?? true
  const strides = computeLatticeStrides(shape)

  const tokens: DiscreteSignalEvent[] = []
  let coarseCount = 0
  let detailKeptCount = 0
  let detailPrunedCount = 0

  for (let flatIdx = 0; flatIdx < total; flatIdx += 1) {
    const val = coeffs[flatIdx]!
    const coords = flatIndexToCoords(flatIdx, shape, strides)
    let isCoarse = true
    for (let ax = 0; ax < shape.length; ax += 1) {
      if (coords[ax]! >= BigInt(coarseShape[ax]!)) {
        isCoarse = false
        break
      }
    }

    if (isCoarse) {
      if (alwaysIncludeCoarse || bigintAbs(val) > threshold) {
        tokens.push(makeDiscreteSignalEvent(channelId, coords, val, tick))
        coarseCount += 1
      } else {
        detailPrunedCount += 1
      }
    } else if (bigintAbs(val) > threshold) {
      tokens.push(makeDiscreteSignalEvent(channelId, coords, val, tick))
      detailKeptCount += 1
    } else {
      detailPrunedCount += 1
    }
  }

  const compressionRatio =
    total === 0
      ? ONE_RATIO
      : makeRatio(BigInt(total), BigInt(tokens.length > 0 ? tokens.length : 1))

  return Object.freeze({
    tokens: Object.freeze(tokens),
    coarseCount,
    detailKeptCount,
    detailPrunedCount,
    totalCoefficients: total,
    compressionRatio,
  })
}

/** Convenience wrapper extracting sparse subband tokens directly from a `LiftingNDResult`. */
export function extractLiftedSubbandTokensFromResult(
  lifted: LiftingNDResult,
  threshold: bigint,
  channelId: bigint = 0n,
  tick: bigint = 0n,
  alwaysIncludeCoarse: boolean = true,
): LiftedSubbandExtractionResult {
  return extractLiftedSubbandTokens(lifted.coeffs, lifted.shape, threshold, {
    coarseShape: lifted.coarseShape,
    channelId,
    tick,
    alwaysIncludeCoarse,
  })
}

// ============================================================================
// 4. Generic Invariance & Sparsification Operators (Zero Modality Hardcoding)
// ============================================================================

export type CensusEncoding = 'binary' | 'ternary'
export type CensusBoundaryPolicy = 'clamp' | 'skip'

export interface CensusTransformOptions {
  /**
   * `'ternary'` (default): 2 bits per neighbor (`0` = `<`, `1` = `==`, `2` = `>`, `3` = skipped OOB).
   * `'binary'`: 1 bit per neighbor (`1` iff neighbor > center, else `0`).
   */
  readonly encoding?: CensusEncoding
  readonly boundary?: CensusBoundaryPolicy
}

/**
 * Generates all non-zero integer lattice neighbor offsets in `[-radius, radius]^dims`
 * in canonical lexicographic order (e.g., 2 offsets in 1D, 8 in 2D, 26 in 3D for `radius = 1`).
 */
export function makeHyperCubeNeighborOffsets(
  dims: number,
  radius: number = 1,
): readonly (readonly number[])[] {
  assertPositiveInteger(dims, 'dims')
  assertPositiveInteger(radius, 'radius')
  const offsets: (readonly number[])[] = []
  const current = new Array<number>(dims)

  const build = (ax: number, allZero: boolean): void => {
    if (ax === dims) {
      if (!allZero) {
        offsets.push(Object.freeze([...current]))
      }
      return
    }
    for (let d = -radius; d <= radius; d += 1) {
      current[ax] = d
      build(ax + 1, allZero && d === 0)
    }
  }

  build(0, true)
  return Object.freeze(offsets)
}

/**
 * Generic `d`-D pure-integer Census Transform.
 *
 * Emits one exact `bigint` ordinal bitmask per lattice site comparing each neighbor
 * `p + offset_j` against `p`. Mathematically invariant to ANY strictly increasing
 * pointwise transformation `g(x)` (linear gain/offset, nonlinear monotonic curves, etc.).
 */
export function computeCensusTransformND(
  data: readonly bigint[],
  shape: readonly number[],
  neighborOffsets: readonly (readonly number[])[],
  options?: CensusTransformOptions,
): readonly bigint[] {
  const total = computeLatticeSize(shape)
  if (data.length !== total) {
    throw new RangeError(
      `computeCensusTransformND data length ${String(data.length)} does not match shape product ${String(total)}`,
    )
  }
  const dims = shape.length
  for (let j = 0; j < neighborOffsets.length; j += 1) {
    if (neighborOffsets[j]!.length !== dims) {
      throw new RangeError(
        `Neighbor offset[${String(j)}] rank ${String(neighborOffsets[j]!.length)} does not match shape rank ${String(dims)}`,
      )
    }
  }

  const encoding: CensusEncoding = options?.encoding ?? 'ternary'
  const boundary: CensusBoundaryPolicy = options?.boundary ?? 'clamp'
  const strides = computeLatticeStrides(shape)
  const out = new Array<bigint>(total)
  const centerCoords = new Array<number>(dims)

  for (let flatIdx = 0; flatIdx < total; flatIdx += 1) {
    let rem = flatIdx
    for (let ax = 0; ax < dims; ax += 1) {
      const stride = strides[ax]!
      const q = (rem - (rem % stride)) / stride
      centerCoords[ax] = q
      rem = rem % stride
    }

    const centerVal = data[flatIdx]!
    let mask = 0n

    for (let j = 0; j < neighborOffsets.length; j += 1) {
      const off = neighborOffsets[j]!
      let neighborFlat = 0
      let outOfBounds = false

      for (let ax = 0; ax < dims; ax += 1) {
        const rawCoord = centerCoords[ax]! + off[ax]!
        const dim = shape[ax]!
        if (rawCoord < 0 || rawCoord >= dim) {
          if (boundary === 'skip') {
            outOfBounds = true
            break
          }
          const clamped = clampNumber(rawCoord, 0, dim - 1)
          neighborFlat += clamped * strides[ax]!
        } else {
          neighborFlat += rawCoord * strides[ax]!
        }
      }

      if (encoding === 'binary') {
        if (!outOfBounds && data[neighborFlat]! > centerVal) {
          mask |= 1n << BigInt(j)
        }
      } else {
        let code: bigint
        if (outOfBounds) {
          code = 3n
        } else {
          const nVal = data[neighborFlat]!
          if (nVal < centerVal) {
            code = 0n
          } else if (nVal === centerVal) {
            code = 1n
          } else {
            code = 2n
          }
        }
        mask |= code << (BigInt(j) << 1n)
      }
    }

    out[flatIdx] = mask
  }

  return Object.freeze(out)
}

export interface TemporalChangeResult {
  readonly events: readonly DiscreteSignalEvent[]
  readonly changedCount: number
  readonly totalElements: number
  readonly unchangedCount: number
  readonly compressionRatio: ExactRatio
  readonly changeDensity: ExactRatio
  readonly totalAbsDelta: bigint
}

/**
 * Emits sparse signed change-event tuples on any `d`-D lattice strictly where
 * `|currFrame[i] - prevFrame[i]| > threshold`, with exact rational compression metrics.
 */
export function extractTemporalChangeEvents(
  prevFrame: readonly bigint[],
  currFrame: readonly bigint[],
  shape: readonly number[],
  threshold: bigint,
  channelId: bigint,
  tick: bigint,
): TemporalChangeResult {
  if (threshold < 0n) {
    throw new RangeError(`threshold must be non-negative, received ${threshold.toString()}`)
  }
  const total = computeLatticeSize(shape)
  if (prevFrame.length !== total || currFrame.length !== total) {
    throw new RangeError(
      `Frame lengths (${String(prevFrame.length)}, ${String(currFrame.length)}) must match shape product ${String(total)}`,
    )
  }

  const strides = computeLatticeStrides(shape)
  const events: DiscreteSignalEvent[] = []
  let totalAbsDelta = 0n

  for (let flatIdx = 0; flatIdx < total; flatIdx += 1) {
    const delta = currFrame[flatIdx]! - prevFrame[flatIdx]!
    const absDelta = bigintAbs(delta)
    if (absDelta > threshold) {
      const coords = flatIndexToCoords(flatIdx, shape, strides)
      events.push(makeDiscreteSignalEvent(channelId, coords, delta, tick))
      totalAbsDelta += absDelta
    }
  }

  const changedCount = events.length
  const compressionRatio =
    total === 0
      ? ZERO_RATIO
      : makeRatio(BigInt(total), BigInt(changedCount > 0 ? changedCount : 1))
  const changeDensity =
    total === 0 ? ZERO_RATIO : makeRatio(BigInt(changedCount), BigInt(total))

  return Object.freeze({
    events: Object.freeze(events),
    changedCount,
    totalElements: total,
    unchangedCount: total - changedCount,
    compressionRatio,
    changeDensity,
    totalAbsDelta,
  })
}

/**
 * Applies sparse signed temporal delta events onto a previous `d`-D lattice frame.
 * Exact inverse of `extractTemporalChangeEvents` whenever `threshold === 0n`.
 */
export function applyTemporalChangeEvents(
  prevFrame: readonly bigint[],
  shape: readonly number[],
  events: readonly DiscreteSignalEvent[],
): readonly bigint[] {
  const total = computeLatticeSize(shape)
  if (prevFrame.length !== total) {
    throw new RangeError(
      `prevFrame length ${String(prevFrame.length)} does not match shape product ${String(total)}`,
    )
  }
  const strides = computeLatticeStrides(shape)
  const next = [...prevFrame]
  const dims = shape.length

  for (let i = 0; i < events.length; i += 1) {
    const ev = events[i]!
    if (ev.coords.length !== dims) {
      throw new RangeError(
        `Event coordinate rank ${String(ev.coords.length)} does not match shape rank ${String(dims)}`,
      )
    }
    let flatIdx = 0
    for (let ax = 0; ax < dims; ax += 1) {
      const cBig = ev.coords[ax]!
      const dim = shape[ax]!
      if (cBig < 0n || cBig >= BigInt(dim)) {
        throw new RangeError(
          `Event coordinate ${cBig.toString()} out of bounds [0, ${String(dim)}) on axis ${String(ax)}`,
        )
      }
      // Exact bounded conversion: `0 <= cBig < dim` where `dim` is a safe integer.
      let cNum = 0
      let strideStep = 1
      let v = cBig
      while (v > 0n) {
        if ((v & 1n) === 1n) {
          cNum += strideStep
        }
        v >>= 1n
        strideStep *= 2
      }
      flatIdx += cNum * strides[ax]!
    }
    next[flatIdx] = next[flatIdx]! + ev.value
  }

  return Object.freeze(next)
}

export interface AmdfLagPoint {
  readonly lag: number
  readonly rawAbsDiffSum: bigint
  readonly sampleCount: number
  readonly averageDiff: ExactRatio
}

export interface AmdfPeriodEstimateOptions {
  /** Tolerance fraction of `(meanDiff - minDiff)` for preferring fundamental over harmonics (default `1/8`). */
  readonly harmonicToleranceRatio?: ExactRatio
}

export interface AmdfPeriodEstimate {
  readonly bestLag: number
  readonly globalMinLag: number
  readonly bestAverageDiff: ExactRatio
  readonly meanAverageDiff: ExactRatio
  readonly periodicityScore: ExactRatio
  readonly isConstantSignal: boolean
  readonly harmonicAdjusted: boolean
  readonly profile: readonly AmdfLagPoint[]
}

function computeAmdfAtLag(signal: readonly bigint[], lag: number): AmdfLagPoint {
  const count = signal.length - lag
  let sum = 0n
  for (let t = 0; t < count; t += 1) {
    sum += bigintAbs(signal[t]! - signal[t + lag]!)
  }
  return Object.freeze({
    lag,
    rawAbsDiffSum: sum,
    sampleCount: count,
    averageDiff: makeRatio(sum, BigInt(count)),
  })
}

/**
 * Pure-integer Average Magnitude Difference Function (`AMDF(τ) = Σ |x[t] - x[t + τ]|`)
 * with exact rational length normalization and harmonic-ratio fundamental selection
 * (preferring fundamental `τ` over multiples `2τ, 3τ, ...` while avoiding zero-lag slope traps).
 */
export function estimateIntegerPeriodAmdf(
  signal: readonly bigint[],
  minLag: number,
  maxLag: number,
  options?: AmdfPeriodEstimateOptions,
): AmdfPeriodEstimate {
  assertPositiveInteger(minLag, 'minLag')
  assertPositiveInteger(maxLag, 'maxLag')
  if (maxLag < minLag) {
    throw new RangeError(`maxLag (${String(maxLag)}) must be >= minLag (${String(minLag)})`)
  }
  const n = signal.length
  const effectiveMaxLag = minNumber(maxLag, n - 1)
  if (n < 2 || effectiveMaxLag < minLag) {
    return Object.freeze({
      bestLag: minLag,
      globalMinLag: minLag,
      bestAverageDiff: ZERO_RATIO,
      meanAverageDiff: ZERO_RATIO,
      periodicityScore: ZERO_RATIO,
      isConstantSignal: true,
      harmonicAdjusted: false,
      profile: Object.freeze([]),
    })
  }

  let sigMin = signal[0]!
  let sigMax = signal[0]!
  for (let i = 1; i < n; i += 1) {
    const v = signal[i]!
    if (v < sigMin) {
      sigMin = v
    }
    if (v > sigMax) {
      sigMax = v
    }
  }
  const isConstantSignal = sigMin === sigMax

  const profile: AmdfLagPoint[] = []
  let weightedSumNum = 0n
  let weightedSumDen = 0n
  let globalMinPoint: AmdfLagPoint | undefined

  for (let lag = minLag; lag <= effectiveMaxLag; lag += 1) {
    const pt = computeAmdfAtLag(signal, lag)
    profile.push(pt)
    weightedSumNum += pt.rawAbsDiffSum
    weightedSumDen += BigInt(pt.sampleCount)
    if (globalMinPoint === undefined || ratioLt(pt.averageDiff, globalMinPoint.averageDiff)) {
      globalMinPoint = pt
    }
  }

  const minPt = globalMinPoint!
  const meanAverageDiff =
    weightedSumDen > 0n ? makeRatio(weightedSumNum, weightedSumDen) : ZERO_RATIO

  if (isConstantSignal) {
    return Object.freeze({
      bestLag: minLag,
      globalMinLag: minLag,
      bestAverageDiff: ZERO_RATIO,
      meanAverageDiff: ZERO_RATIO,
      periodicityScore: ZERO_RATIO,
      isConstantSignal: true,
      harmonicAdjusted: false,
      profile: Object.freeze(profile),
    })
  }

  const toleranceFraction = options?.harmonicToleranceRatio ?? makeRatio(1n, 8n)
  const dynamicSpan = ratioLt(minPt.averageDiff, meanAverageDiff)
    ? ratioSub(meanAverageDiff, minPt.averageDiff)
    : ZERO_RATIO
  const toleranceCeiling = ratioAdd(minPt.averageDiff, ratioMul(dynamicSpan, toleranceFraction))

  // Compute exact left-neighbor value at `minLag - 1` (0/1 when minLag === 1)
  // so we never falsely treat the rising zero-lag slope near `τ = 0` as a periodic valley.
  const leftSentinelDiff =
    minLag > 1 ? computeAmdfAtLag(signal, minLag - 1).averageDiff : ZERO_RATIO

  let chosenPoint = minPt
  let hasRisenAboveMin = false
  let runningPrev = leftSentinelDiff

  for (let i = 0; i < profile.length; i += 1) {
    const pt = profile[i]!
    if (ratioLt(runningPrev, pt.averageDiff)) {
      hasRisenAboveMin = true
    }
    const prevDiff = i === 0 ? leftSentinelDiff : profile[i - 1]!.averageDiff
    const nextDiff = i + 1 < profile.length ? profile[i + 1]!.averageDiff : pt.averageDiff
    const isLocalValley =
      ratioLe(pt.averageDiff, prevDiff) &&
      ratioLe(pt.averageDiff, nextDiff) &&
      (hasRisenAboveMin || ratioLt(pt.averageDiff, prevDiff))

    if (isLocalValley && ratioLe(pt.averageDiff, toleranceCeiling)) {
      chosenPoint = pt
      break
    }
    runningPrev = pt.averageDiff
  }

  // Fallback harmonic divisor check when global minimum itself lies at an exact integer multiple `m * τ`.
  if (chosenPoint.lag === minPt.lag) {
    for (let i = 0; i < profile.length; i += 1) {
      const pt = profile[i]!
      if (pt.lag >= minPt.lag) {
        break
      }
      if (minPt.lag % pt.lag === 0 && ratioLe(pt.averageDiff, toleranceCeiling)) {
        const prevDiff = i === 0 ? leftSentinelDiff : profile[i - 1]!.averageDiff
        if (ratioLt(pt.averageDiff, prevDiff)) {
          chosenPoint = pt
          break
        }
      }
    }
  }

  const periodicityScore =
    meanAverageDiff.num === 0n
      ? ZERO_RATIO
      : ratioLt(chosenPoint.averageDiff, meanAverageDiff)
        ? ratioSub(ONE_RATIO, ratioDiv(chosenPoint.averageDiff, meanAverageDiff))
        : ZERO_RATIO

  return Object.freeze({
    bestLag: chosenPoint.lag,
    globalMinLag: minPt.lag,
    bestAverageDiff: chosenPoint.averageDiff,
    meanAverageDiff,
    periodicityScore,
    isConstantSignal: false,
    harmonicAdjusted: chosenPoint.lag !== minPt.lag,
    profile: Object.freeze(profile),
  })
}

export interface MultiBandFeatures1DOptions {
  readonly onsetThreshold?: bigint
  readonly minPeriodLag?: number
  readonly maxPeriodLag?: number
  readonly harmonicToleranceRatio?: ExactRatio
}

export interface MultiBandFrame1D {
  readonly frameIndex: number
  readonly startIndex: number
  readonly endIndex: number
  /** Ordered coarse-to-fine: `[coarseL1Energy, detail_{L-1}, ..., detail_0]`. */
  readonly subbandL1Energies: readonly bigint[]
  readonly coarseL1Energy: bigint
  /** Ordered fine-to-coarse matching `lifting53MultiLevelForward1D.details`. */
  readonly detailL1Energies: readonly bigint[]
  readonly totalL1Energy: bigint
  readonly signalL1Energy: bigint
  readonly energyDelta: bigint
  readonly subbandEnergyDeltas: readonly bigint[]
  readonly isOnset: boolean
  readonly periodEstimate: AmdfPeriodEstimate
}

export interface MultiBandStreamFeatures1D {
  readonly windowSize: number
  readonly hopSize: number
  readonly numLiftingLevels: number
  readonly onsetThreshold: bigint
  readonly frames: readonly MultiBandFrame1D[]
  readonly onsetFrameIndices: readonly number[]
}

function sumAbsBigInt(values: readonly bigint[]): bigint {
  let acc = 0n
  for (let i = 0; i < values.length; i += 1) {
    acc += bigintAbs(values[i]!)
  }
  return acc
}

/**
 * Extracts multi-scale pure-integer features from any windowed 1D discrete stream
 * using multi-level CDF 5/3 lifting, exact per-subband `L_1` energy, onset delta
 * detection (`E_t - E_{t-1} > onsetThreshold`), and exact AMDF period estimation.
 */
export function extractGenericMultiBandFeatures1D(
  signal: readonly bigint[],
  windowSize: number,
  hopSize: number,
  numLiftingLevels: number,
  options?: MultiBandFeatures1DOptions,
): MultiBandStreamFeatures1D {
  assertPositiveInteger(windowSize, 'windowSize')
  if (windowSize < 2) {
    throw new RangeError(`windowSize must be >= 2, received ${String(windowSize)}`)
  }
  assertPositiveInteger(hopSize, 'hopSize')
  assertPositiveInteger(numLiftingLevels, 'numLiftingLevels')

  const onsetThreshold = options?.onsetThreshold ?? 0n
  if (onsetThreshold < 0n) {
    throw new RangeError(
      `onsetThreshold must be non-negative, received ${onsetThreshold.toString()}`,
    )
  }

  const minPeriodLag = options?.minPeriodLag ?? 2
  const defaultMaxPeriod = maxNumber(minPeriodLag, windowSize >> 1)
  const maxPeriodLag = minNumber(options?.maxPeriodLag ?? defaultMaxPeriod, windowSize - 1)

  const frames: MultiBandFrame1D[] = []
  const onsetFrameIndices: number[] = []

  let prevTotalEnergy = 0n
  let prevSubbandEnergies: readonly bigint[] | undefined

  let frameIndex = 0
  for (let start = 0; start + windowSize <= signal.length; start += hopSize) {
    const end = start + windowSize
    const slice = signal.slice(start, end)
    const signalL1Energy = sumAbsBigInt(slice)
    const pyramid = lifting53MultiLevelForward1D(slice, numLiftingLevels)

    const coarseL1Energy = sumAbsBigInt(pyramid.coarse)
    const detailL1Energies: bigint[] = []
    for (let lvl = 0; lvl < pyramid.details.length; lvl += 1) {
      detailL1Energies.push(sumAbsBigInt(pyramid.details[lvl]!))
    }

    // Coarse-to-fine subband energy vector
    const subbandL1Energies: bigint[] = [coarseL1Energy]
    for (let lvl = detailL1Energies.length - 1; lvl >= 0; lvl -= 1) {
      subbandL1Energies.push(detailL1Energies[lvl]!)
    }

    let totalL1Energy = 0n
    for (let b = 0; b < subbandL1Energies.length; b += 1) {
      totalL1Energy += subbandL1Energies[b]!
    }

    const energyDelta = totalL1Energy - prevTotalEnergy
    const subbandEnergyDeltas: bigint[] = new Array<bigint>(subbandL1Energies.length)
    for (let b = 0; b < subbandL1Energies.length; b += 1) {
      const prevB = prevSubbandEnergies !== undefined ? (prevSubbandEnergies[b] ?? 0n) : 0n
      subbandEnergyDeltas[b] = subbandL1Energies[b]! - prevB
    }

    const isOnset = energyDelta > onsetThreshold
    if (isOnset) {
      onsetFrameIndices.push(frameIndex)
    }

    const periodEstimate = estimateIntegerPeriodAmdf(slice, minPeriodLag, maxPeriodLag, {
      harmonicToleranceRatio: options?.harmonicToleranceRatio,
    })

    frames.push(
      Object.freeze({
        frameIndex,
        startIndex: start,
        endIndex: end,
        subbandL1Energies: Object.freeze(subbandL1Energies),
        coarseL1Energy,
        detailL1Energies: Object.freeze(detailL1Energies),
        totalL1Energy,
        signalL1Energy,
        energyDelta,
        subbandEnergyDeltas: Object.freeze(subbandEnergyDeltas),
        isOnset,
        periodEstimate,
      }),
    )

    prevTotalEnergy = totalL1Energy
    prevSubbandEnergies = subbandL1Energies
    frameIndex += 1
  }

  return Object.freeze({
    windowSize,
    hopSize,
    numLiftingLevels,
    onsetThreshold,
    frames: Object.freeze(frames),
    onsetFrameIndices: Object.freeze(onsetFrameIndices),
  })
}

export interface CrossChannelLagOptions {
  /** When `true`, `bestLag` selects `bestCensusLag` instead of `bestSadLag` (default `false`). */
  readonly useGainInvariantCensus?: boolean
  /** 1D census neighborhood radius for gain-invariant cross-matching (default `2`). */
  readonly censusRadius?: number
  /** Minimum overlapping sample count required to score a candidate lag (default `3`). */
  readonly minOverlap?: number
}

export interface CrossChannelLagScore {
  readonly lag: number
  readonly overlapCount: number
  readonly sadSum: bigint
  readonly sadAverage: ExactRatio
  readonly censusOverlapCount: number
  readonly censusMismatchSum: bigint
  readonly censusMismatchAverage: ExactRatio
}

export interface CrossChannelLagAndLevelResult {
  readonly bestLag: number
  readonly bestSadLag: number
  readonly bestCensusLag: number
  readonly bestSadSum: bigint
  readonly bestSadAverage: ExactRatio
  readonly bestCensusMismatchSum: bigint
  readonly bestCensusMismatchAverage: ExactRatio
  readonly levelA: bigint
  readonly levelB: bigint
  readonly levelDifference: bigint
  readonly levelRatio: ExactRatio | null
  readonly levelRatioDefined?: boolean
  readonly minOverlapUsed?: number
  readonly candidates: readonly CrossChannelLagScore[]
}

function ternaryCensusMismatchDistance(
  maskA: bigint,
  maskB: bigint,
  offsetCount: number,
): bigint {
  let diff = 0n
  for (let j = 0; j < offsetCount; j += 1) {
    const shift = BigInt(j) << 1n
    const codeA = (maskA >> shift) & 3n
    const codeB = (maskB >> shift) & 3n
    if (codeA !== codeB) {
      diff += 1n
    }
  }
  return diff
}

function isBetterLagCandidate(
  candAvg: ExactRatio,
  candLag: number,
  bestAvg: ExactRatio,
  bestLag: number,
): boolean {
  const cmp = ratioCmp(candAvg, bestAvg)
  if (cmp < 0) {
    return true
  }
  if (cmp > 0) {
    return false
  }
  const candAbs = absNumber(candLag)
  const bestAbs = absNumber(bestLag)
  if (candAbs !== bestAbs) {
    return candAbs < bestAbs
  }
  return candLag < bestLag
}

/**
 * Pure-integer paired cross-channel lag and level difference estimator.
 *
 * Searches integer shifts `δ ∈ [-maxLag, maxLag]` aligning `signalA[t]` against
 * `signalB[t + δ]`, computing BOTH:
 *   - normalized `L_1` SAD (`(1 / overlap) * Σ |A[t] - B[t + δ]|`), and
 *   - gain-invariant 1D ternary Census cross-match distance,
 * together with the exact integer level difference `Σ |A[t]| - Σ |B[t]|`.
 */
export function estimateCrossChannelLagAndLevel(
  signalA: readonly bigint[],
  signalB: readonly bigint[],
  maxLag: number,
  options?: CrossChannelLagOptions,
): CrossChannelLagAndLevelResult {
  assertNonNegativeInteger(maxLag, 'maxLag')
  const useGainInvariantCensus = options?.useGainInvariantCensus ?? false
  const censusRadius = options?.censusRadius ?? 2
  assertPositiveInteger(censusRadius, 'censusRadius')
  const minOverlap = options?.minOverlap ?? 3
  assertPositiveInteger(minOverlap, 'minOverlap')

  const levelA = sumAbsBigInt(signalA)
  const levelB = sumAbsBigInt(signalB)
  const levelDifference = levelA - levelB
  const levelRatioDefined = levelB > 0n
  const levelRatio = levelRatioDefined ? makeRatio(levelA, levelB) : null

  const makeEmptyResult = (): CrossChannelLagAndLevelResult =>
    Object.freeze({
      bestLag: 0,
      bestSadLag: 0,
      bestCensusLag: 0,
      bestSadSum: 0n,
      bestSadAverage: ZERO_RATIO,
      bestCensusMismatchSum: 0n,
      bestCensusMismatchAverage: ZERO_RATIO,
      levelA,
      levelB,
      levelDifference,
      levelRatio,
      levelRatioDefined,
      minOverlapUsed: minOverlap,
      candidates: Object.freeze([]),
    })

  if (signalA.length < minOverlap || signalB.length < minOverlap) {
    return makeEmptyResult()
  }

  const censusOffsets = makeHyperCubeNeighborOffsets(1, censusRadius)
  const censusA = computeCensusTransformND(signalA, [signalA.length], censusOffsets, {
    encoding: 'ternary',
    boundary: 'clamp',
  })
  const censusB = computeCensusTransformND(signalB, [signalB.length], censusOffsets, {
    encoding: 'ternary',
    boundary: 'clamp',
  })

  const candidates: CrossChannelLagScore[] = []
  let bestSad: CrossChannelLagScore | undefined
  let bestCensus: CrossChannelLagScore | undefined

  for (let lag = -maxLag; lag <= maxLag; lag += 1) {
    const tStart = maxNumber(0, -lag)
    const tEnd = minNumber(signalA.length, signalB.length - lag)
    const overlapCount = tEnd - tStart
    if (overlapCount < minOverlap) {
      continue
    }

    let sadSum = 0n
    for (let t = tStart; t < tEnd; t += 1) {
      sadSum += bigintAbs(signalA[t]! - signalB[t + lag]!)
    }
    const sadAverage = makeRatio(sadSum, BigInt(overlapCount))

    // Prefer strictly interior indices for census cross-match only when at least `minOverlap`
    // interior samples remain; otherwise preserve full overlap (`>= minOverlap`) so short
    // edge overlaps cannot collapse to a 1-sample census collision trap.
    const canTrimInterior = overlapCount >= 2 * censusRadius + minOverlap
    const cStart = canTrimInterior ? tStart + censusRadius : tStart
    const cEnd = canTrimInterior ? tEnd - censusRadius : tEnd
    const censusOverlapCount = cEnd - cStart

    let censusMismatchSum = 0n
    for (let t = cStart; t < cEnd; t += 1) {
      censusMismatchSum += ternaryCensusMismatchDistance(
        censusA[t]!,
        censusB[t + lag]!,
        censusOffsets.length,
      )
    }
    const censusMismatchAverage = makeRatio(censusMismatchSum, BigInt(censusOverlapCount))

    const score: CrossChannelLagScore = Object.freeze({
      lag,
      overlapCount,
      sadSum,
      sadAverage,
      censusOverlapCount,
      censusMismatchSum,
      censusMismatchAverage,
    })
    candidates.push(score)

    if (
      bestSad === undefined ||
      isBetterLagCandidate(score.sadAverage, score.lag, bestSad.sadAverage, bestSad.lag)
    ) {
      bestSad = score
    }
    if (
      bestCensus === undefined ||
      isBetterLagCandidate(
        score.censusMismatchAverage,
        score.lag,
        bestCensus.censusMismatchAverage,
        bestCensus.lag,
      )
    ) {
      bestCensus = score
    }
  }

  if (bestSad === undefined || bestCensus === undefined) {
    return makeEmptyResult()
  }

  const sadWinner = bestSad
  const censusWinner = bestCensus

  return Object.freeze({
    bestLag: useGainInvariantCensus ? censusWinner.lag : sadWinner.lag,
    bestSadLag: sadWinner.lag,
    bestCensusLag: censusWinner.lag,
    bestSadSum: sadWinner.sadSum,
    bestSadAverage: sadWinner.sadAverage,
    bestCensusMismatchSum: censusWinner.censusMismatchSum,
    bestCensusMismatchAverage: censusWinner.censusMismatchAverage,
    levelA,
    levelB,
    levelDifference,
    levelRatio,
    levelRatioDefined,
    minOverlapUsed: minOverlap,
    candidates: Object.freeze(candidates),
  })
}

export { ZERO_COST, INF_COST }
