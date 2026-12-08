/**
 * Standalone Pure-Discrete Mutated Verification Suite for:
 * Generic Modality-Agnostic Signal Front-End, Bounded Asynchronous CausalStreamBus,
 * Exact Pure-BigInt Transport-Delay Discovery, Lossless d-D CDF 5/3 Integer Lifting,
 * Monotone-Invariant d-D Census Transform, Sparse Temporal Change Events,
 * Pure-Integer AMDF Periodicity, Windowed Multi-Band Features, and Cross-Channel Lag/Level
 * (`code/sense/signal-and-lifting.ts`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero float literals, zero Math.*, zero Float*Array, zero parseFloat, zero NaN/Infinity.
 * - Zero PRNGs/randomness, zero wall-clock calls, zero .localeCompare.
 */

import assert from 'node:assert/strict'
import { ONE_RATIO, ZERO_RATIO, makeRatio, ratioEq, ratioGt } from '../../code/base/minimal-kernel'
import {
  CausalStreamBus,
  LOG2_SCALE_BITS,
  LOG2_SCALE_UNIT,
  alignEventStream,
  applyTemporalChangeEvents,
  bigintFloorDiv,
  bigintFloorMod,
  compareBigInt,
  compareBigIntTuples,
  compareDiscreteActionEvent,
  compareDiscreteSignalEvent,
  computeCensusTransformND,
  computeLatticeSize,
  computeLatticeStrides,
  coordsToFlatIndex,
  discoverCausalChannelDelays,
  estimateCrossChannelLagAndLevel,
  estimateIntegerPeriodAmdf,
  exactLog2Scaled,
  extractGenericMultiBandFeatures1D,
  extractLiftedSubbandTokensFromResult,
  extractTemporalChangeEvents,
  flatIndexToCoords,
  lifting53Forward1D,
  lifting53ForwardND,
  lifting53Inverse1D,
  lifting53InverseND,
  lifting53MultiLevelForward1D,
  lifting53MultiLevelInverse1D,
  makeDiscreteActionEvent,
  makeDiscreteSignalEvent,
  makeHyperCubeNeighborOffsets,
  type DiscreteActionEvent,
  type DiscreteSignalEvent,
  type LiftingNDResult,
} from '../../code/sense/signal-and-lifting'

let checksPassed = 0
const CHECKS_TOTAL = 10

function runCheck(name: string, fn: () => void): void {
  try {
    fn()
    checksPassed += 1
  } catch (err: unknown) {
    const msg = err instanceof Error ? err.message : String(err)
    throw new Error(`Check '${name}' failed: ${msg}`)
  }
}

function runMutantCheck(name: string, fn: () => void): boolean {
  let caught = false
  try {
    fn()
  } catch {
    caught = true
  }
  assert.equal(caught, true, `Negative-control mutant '${name}' MUST fail invariant check`)
  return true
}

function assertBigIntArrayEqual(
  actual: readonly bigint[],
  expected: readonly bigint[],
  label: string,
): void {
  assert.equal(actual.length, expected.length, `${label}: length mismatch`)
  for (let i = 0; i < expected.length; i += 1) {
    assert.equal(actual[i], expected[i], `${label}: mismatch at index ${String(i)}`)
  }
}

/** Deterministic non-periodic 4-symbol driver (48 ticks) with no aliasing across lags 0..10. */
const NON_PERIODIC_ACTIONS: readonly bigint[] = Object.freeze([
  1n, 2n, 1n, 3n, 2n, 4n, 1n, 4n,
  3n, 2n, 2n, 1n, 4n, 3n, 3n, 1n,
  2n, 4n, 4n, 2n, 3n, 1n, 1n, 4n,
  2n, 3n, 4n, 1n, 3n, 4n, 2n, 2n,
  4n, 1n, 2n, 3n, 3n, 4n, 1n, 1n,
  3n, 2n, 4n, 3n, 1n, 2n, 4n, 1n,
])

function makeDeterministicSignal(length: number, offset: bigint): readonly bigint[] {
  const out = new Array<bigint>(length)
  for (let i = 0; i < length; i += 1) {
    const k = BigInt(i)
    const sign = (i & 1) === 0 ? 1n : -1n
    out[i] = sign * ((k * k * 13n + k * 7n + offset) % 97n) + (k - 5n) * 3n
  }
  return Object.freeze(out)
}

function checkExactIntegerHelpersAndLog2(): void {
  // Euclidean floor division and remainder across all sign quadrants
  const cases: readonly (readonly [bigint, bigint, bigint, bigint])[] = [
    [7n, 2n, 3n, 1n],
    [-7n, 2n, -4n, 1n],
    [7n, -2n, -4n, -1n],
    [-7n, -2n, 3n, -1n],
    [-8n, 4n, -2n, 0n],
    [0n, 5n, 0n, 0n],
  ]
  for (let i = 0; i < cases.length; i += 1) {
    const [a, b, expQ, expR] = cases[i]!
    const q = bigintFloorDiv(a, b)
    assert.equal(q, expQ, `bigintFloorDiv(${a.toString()}, ${b.toString()})`)
    assert.equal(q * b + expR, a)
    if (b > 0n) {
      const m = bigintFloorMod(a, b)
      assert.equal(m, expR)
      assert.ok(m >= 0n && m < b)
    }
  }

  // Exact fixed-point log2 at powers of two + strict monotonicity
  assert.equal(LOG2_SCALE_BITS, 16n)
  assert.equal(LOG2_SCALE_UNIT, 65536n)
  assert.equal(exactLog2Scaled(1n), 0n)
  assert.equal(exactLog2Scaled(2n), LOG2_SCALE_UNIT)
  assert.equal(exactLog2Scaled(8n), 3n * LOG2_SCALE_UNIT)
  assert.equal(exactLog2Scaled(1024n), 10n * LOG2_SCALE_UNIT)
  assert.equal(exactLog2Scaled(1n << 40n), 40n * LOG2_SCALE_UNIT)

  let prevLog = exactLog2Scaled(1n)
  for (let n = 2n; n <= 64n; n += 1n) {
    const curLog = exactLog2Scaled(n)
    assert.ok(curLog > prevLog, `exactLog2Scaled must strictly increase at ${n.toString()}`)
    prevLog = curLog
  }

  // Lattice size, strides, flatIndex <-> coords bit-exact round-trip in 1D, 2D, 3D
  const shapes: readonly (readonly number[])[] = [[11], [5, 7], [3, 4, 5]]
  for (let s = 0; s < shapes.length; s += 1) {
    const shape = shapes[s]!
    const total = computeLatticeSize(shape)
    const strides = computeLatticeStrides(shape)
    for (let flat = 0; flat < total; flat += 1) {
      const coordsBig = flatIndexToCoords(flat, shape, strides)
      const coordsNum = coordsBig.map(c => {
        let acc = 0
        for (let k = 0; k < 64; k += 1) {
          if (BigInt(k) === c) {
            acc = k
            break
          }
        }
        return acc
      })
      assert.equal(coordsToFlatIndex(coordsNum, shape, strides), flat)
    }
  }

  assert.equal(compareBigInt(3n, 5n), -1)
  assert.equal(compareBigInt(5n, 5n), 0)
  assert.equal(compareBigInt(9n, 5n), 1)
  assert.equal(compareBigIntTuples([1n, 2n], [1n, 3n]), -1)
}

function checkCausalStreamBusBoundedRingAndAlignment(): void {
  const bus = new CausalStreamBus({
    windowTicks: 10n,
    originTick: 0n,
    maxRingWindows: 4,
    maxRingEvents: 12,
  })

  // Ingest out-of-order asynchronous multi-rate events and actions across 10 windows [0, 100)
  const rawEvents: DiscreteSignalEvent[] = []
  const rawActions: DiscreteActionEvent[] = []
  for (let w = 9; w >= 0; w -= 1) {
    const baseTick = BigInt(w * 10)
    rawEvents.push(makeDiscreteSignalEvent(20n, [BigInt(w), 1n], BigInt(w * 7 + 1), baseTick + 6n))
    rawEvents.push(makeDiscreteSignalEvent(10n, [BigInt(w), 0n], BigInt(w * 5), baseTick + 2n))
    rawActions.push(makeDiscreteActionEvent(1n, BigInt((w % 3) + 1), baseTick + 4n))
  }
  bus.ingestEvents(rawEvents)
  bus.ingestActions(rawActions)
  assert.equal(bus.pendingEventCount(), 20)
  assert.equal(bus.pendingActionCount(), 10)

  const sliced = bus.sliceWindows(100n)
  assert.equal(sliced.length, 10)
  assert.equal(bus.pendingEventCount(), 0)
  assert.equal(bus.pendingActionCount(), 0)

  // Verify canonical ordering inside every sliced window
  for (let i = 0; i < sliced.length; i += 1) {
    const win = sliced[i]!
    assert.equal(win.windowIndex, BigInt(i))
    assert.equal(win.startTick, BigInt(i * 10))
    assert.equal(win.endTick, BigInt((i + 1) * 10))
    for (let j = 1; j < win.events.length; j += 1) {
      assert.ok(compareDiscreteSignalEvent(win.events[j - 1]!, win.events[j]!) <= 0)
    }
    for (let j = 1; j < win.actions.length; j += 1) {
      assert.ok(compareDiscreteActionEvent(win.actions[j - 1]!, win.actions[j]!) <= 0)
    }
  }

  // Strictly bounded ring invariants
  const stats1 = bus.ringMemoryStats()
  assert.ok(stats1.windowCount <= 4, 'ringWindowCount must never exceed maxRingWindows')
  assert.ok(stats1.eventCount <= 12, 'ringEventCount must never exceed maxRingEvents')
  assert.equal(bus.ringWindowCount(), stats1.windowCount)
  assert.equal(bus.ringEventCount(), stats1.eventCount)
  assert.ok(stats1.evictedWindowCount >= 6n, 'Older windows must be evicted from ring')
  assert.equal(bus.getRawWindow(0n), undefined, 'Evicted window 0 must no longer exist in ring')
  assert.ok(bus.getRawWindow(9n) !== undefined, 'Newest window 9 must remain in ring')

  // Oversized single window (> maxRingEvents = 12) + late out-of-window event drop accounting
  bus.ingestEvent(makeDiscreteSignalEvent(10n, [0n], 999n, 5n)) // late event (< startTick 100n)
  for (let k = 0; k < 18; k += 1) {
    bus.ingestEvent(makeDiscreteSignalEvent(10n, [BigInt(k)], BigInt(k), 100n + BigInt(k % 10)))
  }
  const win10 = bus.advanceWindow()
  assert.equal(win10.windowIndex, 10n)
  assert.equal(win10.events.length, 18, 'Returned window exposes all 18 events')
  const stats2 = bus.ringMemoryStats()
  assert.ok(stats2.eventCount <= 12, 'Ring must strictly cap even a single oversized window to maxRingEvents')
  assert.equal(stats2.droppedLateEventCount, 1n, 'Late event must be accounted and dropped')

  // Range query returns retained events in [100n, 110n)
  const retainedRange = bus.queryRawEventsInRange(100n, 110n)
  assert.equal(retainedRange.length, 12)

  // alignEventStream shifts events backward by calibrated channel delays and sorts canonically
  const aligned = alignEventStream(
    [
      makeDiscreteSignalEvent(202n, [0n], 2n, 17n),
      makeDiscreteSignalEvent(101n, [0n], 1n, 13n),
    ],
    new Map<bigint, bigint>([
      [101n, 3n],
      [202n, 7n],
    ]),
  )
  assert.equal(aligned.length, 2)
  assert.equal(aligned[0]!.channelId, 101n)
  assert.equal(aligned[0]!.tick, 10n)
  assert.equal(aligned[1]!.channelId, 202n)
  assert.equal(aligned[1]!.tick, 10n)
}

function checkTransportDelayDiscoveryValueAndDelta(): void {
  const actions: DiscreteActionEvent[] = []
  const signals: DiscreteSignalEvent[] = []

  let acc303 = 100n
  for (let t = 0; t < NON_PERIODIC_ACTIONS.length; t += 1) {
    const tick = BigInt(t)
    const a = NON_PERIODIC_ACTIONS[t]!
    actions.push(makeDiscreteActionEvent(1n, a, tick))

    // Channel 101n: direct value response at exact lag 3n
    const v101 = t >= 3 ? NON_PERIODIC_ACTIONS[t - 3]! * 10n : 0n
    signals.push(makeDiscreteSignalEvent(101n, [0n], v101, tick))

    // Channel 202n: direct value response at exact lag 7n
    const v202 = t >= 7 ? NON_PERIODIC_ACTIONS[t - 7]! * 5n + 1n : 0n
    signals.push(makeDiscreteSignalEvent(202n, [0n], v202, tick))

    // Channel 303n: cumulative integrator (delta response) at exact lag 5n
    if (t >= 5) {
      acc303 += NON_PERIODIC_ACTIONS[t - 5]! * 3n
    }
    signals.push(makeDiscreteSignalEvent(303n, [0n], acc303, tick))
  }

  const report = discoverCausalChannelDelays(actions, signals, {
    minLagTicks: 0n,
    maxLagTicks: 10n,
    mode: 'auto',
    minMatchedSamples: 8,
  })

  assert.equal(report.allUniquelyIdentified, true, 'All 3 channels must be uniquely calibrated')
  assert.equal(report.channelDelays.get(101n), 3n, 'Channel 101n must recover lag 3n')
  assert.equal(report.channelDelays.get(202n), 7n, 'Channel 202n must recover lag 7n')
  assert.equal(report.channelDelays.get(303n), 5n, 'Channel 303n must recover lag 5n')

  const ch101 = report.channels.find(c => c.channelId === 101n)!
  const ch202 = report.channels.find(c => c.channelId === 202n)!
  const ch303 = report.channels.find(c => c.channelId === 303n)!
  assert.equal(ch101.contradictionCountAtBest, 0n)
  assert.equal(ch202.contradictionCountAtBest, 0n)
  assert.equal(ch303.contradictionCountAtBest, 0n)
  assert.equal(ch303.bestMode, 'delta', 'Integrator channel 303n must select delta observable mode')
  assert.ok(ch101.mdlNetGainScaledBits > 0n)
  assert.ok(ch202.mdlNetGainScaledBits > 0n)
  assert.ok(ch303.mdlNetGainScaledBits > 0n)

  // Verify synchronous alignment using discovered delays
  const aligned = alignEventStream(signals, report.channelDelays)
  const atTick10 = aligned.filter(ev => ev.tick === 10n)
  assert.equal(atTick10.length, 3, 'All 3 channels align synchronously onto action tick 10n')
  const aligned101 = atTick10.find(ev => ev.channelId === 101n)!
  const aligned202 = atTick10.find(ev => ev.channelId === 202n)!
  assert.equal(aligned101.value, NON_PERIODIC_ACTIONS[10]! * 10n)
  assert.equal(aligned202.value, NON_PERIODIC_ACTIONS[10]! * 5n + 1n)
}

function checkCdf53Lifting1DAndMultiLevelRoundTrip(): void {
  // Single-level bit-exact round-trip across even, odd, tiny, and huge BigInt amplitudes
  const lengths = [0, 1, 2, 3, 4, 5, 7, 16, 17, 33]
  for (let i = 0; i < lengths.length; i += 1) {
    const len = lengths[i]!
    const sig = makeDeterministicSignal(len, BigInt(i * 11 + 3))
    const fwd = lifting53Forward1D(sig)
    const inv = lifting53Inverse1D(fwd)
    assertBigIntArrayEqual(inv, sig, `1D CDF 5/3 len=${String(len)}`)
  }

  // Huge arbitrary-precision signed BigInt values (> 2^64, impossible in floats)
  const hugeSig: readonly bigint[] = [
    100000000000000000000001n,
    -99999999999999999999997n,
    543210987654321098765432n,
    -123456789012345678901234n,
    777777777777777777777777n,
  ]
  assertBigIntArrayEqual(
    lifting53Inverse1D(lifting53Forward1D(hugeSig)),
    hugeSig,
    '1D CDF 5/3 huge BigInt round-trip',
  )

  // Vanishing moments: constant signal has identically 0n details and exact constant approx
  const constantSig = new Array<bigint>(16).fill(42n)
  const constLifted = lifting53Forward1D(constantSig)
  for (let k = 0; k < constLifted.detail.length; k += 1) {
    assert.equal(constLifted.detail[k], 0n)
  }
  for (let k = 0; k < constLifted.approx.length; k += 1) {
    assert.equal(constLifted.approx[k], 42n)
  }

  // Linear ramp has identically 0n interior detail coefficients
  const rampSig = Array.from({ length: 16 }, (_, idx) => BigInt(idx * 2))
  const rampLifted = lifting53Forward1D(rampSig)
  for (let k = 0; k < rampLifted.detail.length - 1; k += 1) {
    assert.equal(rampLifted.detail[k], 0n, 'Interior CDF 5/3 detail on linear ramp must vanish')
  }

  // Multi-level 1D round-trip on even (32) and odd (29) lengths across levels 0..4
  const multiLengths = [32, 29]
  for (let i = 0; i < multiLengths.length; i += 1) {
    const sig = makeDeterministicSignal(multiLengths[i]!, BigInt(i * 19 + 5))
    for (let lvl = 0; lvl <= 4; lvl += 1) {
      const pyr = lifting53MultiLevelForward1D(sig, lvl)
      const inv = lifting53MultiLevelInverse1D(pyr)
      assertBigIntArrayEqual(inv, sig, `MultiLevel1D len=${String(multiLengths[i])} lvl=${String(lvl)}`)
    }
  }
}

function checkCdf53LiftingNDAndSparseTokens(): void {
  const testCases: readonly { readonly shape: readonly number[]; readonly levels: number }[] = [
    { shape: [19], levels: 3 },
    { shape: [8, 12], levels: 2 },
    { shape: [7, 11], levels: 3 },
    { shape: [5, 6, 7], levels: 2 },
    { shape: [3, 4, 3, 4], levels: 2 },
  ]

  for (let i = 0; i < testCases.length; i += 1) {
    const tc = testCases[i]!
    const total = computeLatticeSize(tc.shape)
    const data = makeDeterministicSignal(total, BigInt(i * 23 + 7))
    const lifted = lifting53ForwardND(data, tc.shape, tc.levels)
    const restored = lifting53InverseND(lifted)
    assertBigIntArrayEqual(restored, data, `ND CDF 5/3 shape=${tc.shape.join('x')}`)
    assert.equal(lifted.appliedLevels, tc.levels)
  }

  // Smooth piecewise-constant 16x16 lattice compresses tightly via sparse subband extraction
  const smoothShape: readonly number[] = [16, 16]
  const smoothData = new Array<bigint>(256)
  for (let r = 0; r < 16; r += 1) {
    for (let c = 0; c < 16; c += 1) {
      smoothData[r * 16 + c] = r < 8 ? 100n : 200n
    }
  }
  const smoothLifted = lifting53ForwardND(smoothData, smoothShape, 2)
  assertBigIntArrayEqual(lifting53InverseND(smoothLifted), smoothData, 'Smooth 16x16 round-trip')

  const extracted = extractLiftedSubbandTokensFromResult(smoothLifted, 0n, 77n, 12n, true)
  assert.equal(extracted.coarseCount, 16, '2-level 16x16 coarse subband must be 4x4 = 16')
  assert.ok(extracted.detailPrunedCount > 180, 'Piecewise-constant field must prune >180 zero details')
  assert.equal(ratioGt(extracted.compressionRatio, makeRatio(4n, 1n)), true)
  for (let i = 0; i < extracted.tokens.length; i += 1) {
    assert.equal(extracted.tokens[i]!.channelId, 77n)
    assert.equal(extracted.tokens[i]!.tick, 12n)
  }
}

function checkCensusTransformMonotoneInvariance(): void {
  const off1 = makeHyperCubeNeighborOffsets(1, 1)
  const off2 = makeHyperCubeNeighborOffsets(2, 1)
  const off3 = makeHyperCubeNeighborOffsets(3, 1)
  assert.equal(off1.length, 2)
  assert.equal(off2.length, 8)
  assert.equal(off3.length, 26)

  const lattices: readonly {
    readonly shape: readonly number[]
    readonly offsets: readonly (readonly number[])[]
  }[] = [
    { shape: [15], offsets: off1 },
    { shape: [6, 7], offsets: off2 },
    { shape: [4, 4, 4], offsets: off3 },
  ]

  // Strictly increasing transformations (affine and nonlinear cubic)
  const affineGain = (x: bigint): bigint => 7n * x + 1000n
  const nonlinearCubic = (x: bigint): bigint => x * x * x + 5n * x - 42n

  for (let i = 0; i < lattices.length; i += 1) {
    const lat = lattices[i]!
    const data = makeDeterministicSignal(computeLatticeSize(lat.shape), BigInt(i * 31 + 1))
    const dataAffine = data.map(affineGain)
    const dataCubic = data.map(nonlinearCubic)

    const encodings = ['ternary', 'binary'] as const
    const boundaries = ['clamp', 'skip'] as const
    for (let e = 0; e < encodings.length; e += 1) {
      for (let b = 0; b < boundaries.length; b += 1) {
        const opts = { encoding: encodings[e]!, boundary: boundaries[b]! }
        const cOrig = computeCensusTransformND(data, lat.shape, lat.offsets, opts)
        const cAffine = computeCensusTransformND(dataAffine, lat.shape, lat.offsets, opts)
        const cCubic = computeCensusTransformND(dataCubic, lat.shape, lat.offsets, opts)
        assertBigIntArrayEqual(
          cAffine,
          cOrig,
          `Census affine invariance (${lat.shape.join('x')} ${opts.encoding}/${opts.boundary})`,
        )
        assertBigIntArrayEqual(
          cCubic,
          cOrig,
          `Census nonlinear cubic invariance (${lat.shape.join('x')} ${opts.encoding}/${opts.boundary})`,
        )
      }
    }
  }
}

function checkTemporalChangeAndAmdfPeriodicity(): void {
  // 1. Sparse 3D temporal change extraction & bit-exact inverse application
  const shape3d: readonly number[] = [4, 4, 4]
  const prev3d = makeDeterministicSignal(64, 17n)
  const curr3d = [...prev3d]
  curr3d[5] = curr3d[5]! + 12n
  curr3d[27] = curr3d[27]! - 9n
  curr3d[63] = curr3d[63]! + 100n

  const change = extractTemporalChangeEvents(prev3d, curr3d, shape3d, 0n, 55n, 9n)
  assert.equal(change.changedCount, 3)
  assert.equal(change.unchangedCount, 61)
  assert.equal(change.totalAbsDelta, 121n)
  assert.equal(ratioEq(change.compressionRatio, makeRatio(64n, 3n)), true)
  assert.equal(ratioEq(change.changeDensity, makeRatio(3n, 64n)), true)
  const reconstructed3d = applyTemporalChangeEvents(prev3d, shape3d, change.events)
  assertBigIntArrayEqual(reconstructed3d, curr3d, 'applyTemporalChangeEvents exact inverse')

  // 2. Pure-integer AMDF period estimation on exact periodic wave (T = 9)
  const exactPeriod = 9
  const wave9: bigint[] = []
  const cycle9: readonly bigint[] = [0n, 30n, 60n, 90n, 60n, 30n, 0n, -45n, -90n]
  for (let t = 0; t < 72; t += 1) {
    wave9.push(cycle9[t % exactPeriod]!)
  }
  const est9 = estimateIntegerPeriodAmdf(wave9, 2, 36)
  assert.equal(est9.isConstantSignal, false)
  assert.equal(est9.bestLag, exactPeriod, 'Must select fundamental period 9, not harmonic 18/27')
  assert.equal(est9.bestAverageDiff.num, 0n)
  assert.equal(ratioEq(est9.periodicityScore, ONE_RATIO), true)

  // 3. Harmonic-trap wave: T = 7 with alternating +2n even-cycle ripple so global minimum is at 2T = 14
  const cycle7: readonly bigint[] = [0n, 50n, 100n, 50n, 0n, -50n, -100n]
  const trapWave: bigint[] = []
  for (let t = 0; t < 70; t += 1) {
    const cycleIdx = (t - (t % 7)) / 7
    const ripple = (cycleIdx & 1) === 0 ? 2n : 0n
    trapWave.push(cycle7[t % 7]! + ripple)
  }
  const estTrap = estimateIntegerPeriodAmdf(trapWave, 2, 28)
  assert.equal(estTrap.globalMinLag, 14, 'Global AMDF minimum sits at harmonic 2T = 14')
  assert.equal(estTrap.bestLag, 7, 'Fundamental selection must recover T = 7 over harmonic 14')
  assert.equal(estTrap.harmonicAdjusted, true)

  // 4. Constant signal check
  const estConst = estimateIntegerPeriodAmdf(new Array<bigint>(32).fill(5n), 2, 16)
  assert.equal(estConst.isConstantSignal, true)
  assert.equal(ratioEq(estConst.periodicityScore, ZERO_RATIO), true)
}

function checkMultiBandFeaturesAndCrossChannelLag(): void {
  // 1. Windowed 1D multi-band features: quiet prefix followed by T = 8 periodic burst
  const cycle8: readonly bigint[] = [0n, 40n, 80n, 40n, 0n, -40n, -80n, -40n]
  const stream: bigint[] = []
  for (let t = 0; t < 32; t += 1) {
    stream.push(0n)
  }
  for (let t = 0; t < 64; t += 1) {
    stream.push(cycle8[t & 7]!)
  }
  const mb = extractGenericMultiBandFeatures1D(stream, 32, 16, 2, {
    onsetThreshold: 100n,
    minPeriodLag: 2,
    maxPeriodLag: 16,
  })
  assert.equal(mb.frames.length, 5)
  assert.equal(mb.frames[0]!.totalL1Energy, 0n)
  assert.equal(mb.frames[0]!.isOnset, false)
  assert.ok(mb.onsetFrameIndices.includes(1), 'Transition into burst must trigger onset detection')
  assert.equal(mb.frames[3]!.periodEstimate.bestLag, 8, 'Burst frame must recover exact period 8')
  assert.ok(mb.frames[3]!.subbandL1Energies.length === 3)

  // 2. Cross-channel lag and level: equal-gain shift B[t] = A[t - 4] -> B[t + 4] === A[t]
  const n = 48
  const baseA = new Array<bigint>(n).fill(0n)
  for (let t = 8; t < 38; t += 1) {
    const k = t - 8
    baseA[t] = ((k * 7) % 13) * 10 - 50 > 0 ? BigInt(((k * 7) % 13) * 10 - 50) : BigInt(((k * 7) % 13) * 10 - 50)
  }
  const shiftedB = new Array<bigint>(n).fill(0n)
  for (let t = 4; t < n; t += 1) {
    shiftedB[t] = baseA[t - 4]!
  }
  const lagEqual = estimateCrossChannelLagAndLevel(baseA, shiftedB, 8)
  assert.equal(lagEqual.bestLag, 4)
  assert.equal(lagEqual.bestSadLag, 4)
  assert.equal(lagEqual.bestCensusLag, 4)
  assert.equal(lagEqual.bestSadSum, 0n)

  // 3. Nonlinear gain + DC offset distortion: B[t] = 5 * A[t - 3] + 500
  const distortedB = new Array<bigint>(n).fill(500n)
  for (let t = 3; t < n; t += 1) {
    distortedB[t] = 5n * baseA[t - 3]! + 500n
  }
  const lagCensus = estimateCrossChannelLagAndLevel(baseA, distortedB, 8, {
    useGainInvariantCensus: true,
    censusRadius: 2,
  })
  assert.equal(lagCensus.bestLag, 3, 'Gain-invariant census cross-match must recover exact lag 3')
  assert.equal(lagCensus.bestCensusLag, 3)
  assert.equal(lagCensus.bestCensusMismatchSum, 0n)
  assert.equal(lagCensus.levelDifference, lagCensus.levelA - lagCensus.levelB)
  assert.ok(lagCensus.levelB > lagCensus.levelA)
}

function checkAdversarialDelayDiscoveryHardening(): void {
  // 1. Constant zero-variance driver MUST fail unique identification
  const constActs: DiscreteActionEvent[] = []
  const constSigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 30; t += 1) {
    constActs.push(makeDiscreteActionEvent(1n, 1n, BigInt(t)))
    constSigs.push(makeDiscreteSignalEvent(10n, [0n], BigInt(t % 4), BigInt(t)))
  }
  const repConst = discoverCausalChannelDelays(constActs, constSigs, {
    maxLagTicks: 8n,
    minMatchedSamples: 5,
  })
  assert.equal(repConst.channels[0]!.uniquelyIdentified, false)
  assert.equal(repConst.channels[0]!.mdlNetGainScaledBits, 0n)

  // 2. Period-4 driver with 1 glitch MUST fail unique identification (approximate periodicity + normalized margin)
  const perActs: DiscreteActionEvent[] = []
  const perSigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 40; t += 1) {
    const a = BigInt(t % 4)
    perActs.push(makeDiscreteActionEvent(1n, a, BigInt(t)))
    const base = t >= 2 ? BigInt((t - 2) % 4) * 10n : 0n
    perSigs.push(makeDiscreteSignalEvent(10n, [0n], t === 20 ? 999n : base, BigInt(t)))
  }
  const repPerGlitch = discoverCausalChannelDelays(perActs, perSigs, {
    minLagTicks: 0n,
    maxLagTicks: 10n,
    mode: 'value',
    minMatchedSamples: 8,
  })
  assert.equal(repPerGlitch.channels[0]!.uniquelyIdentified, false)

  // 3. Completely unrelated binary streams across maxLag = 25n MUST fail unique identification & yield 0n MDL
  const noisyActs: DiscreteActionEvent[] = []
  const noisySigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 48; t += 1) {
    const tb = BigInt(t)
    const a = ((tb * 1103515245n + 12345n) >> 8n) & 1n
    const y = (((tb * tb * 37n + tb * 19n + 7n) ^ (tb >> 2n)) % 17n) > 8n ? 1n : 0n
    noisyActs.push(makeDiscreteActionEvent(1n, a, tb))
    noisySigs.push(makeDiscreteSignalEvent(99n, [0n], y, tb))
  }
  const repNoisy = discoverCausalChannelDelays(noisyActs, noisySigs, {
    minLagTicks: 0n,
    maxLagTicks: 25n,
    mode: 'auto',
    minMatchedSamples: 8,
  })
  assert.equal(repNoisy.channels[0]!.uniquelyIdentified, false)
  assert.equal(repNoisy.channels[0]!.mdlNetGainScaledBits, 0n)

  // 4. Period-3 driver with toleranceTicks = 3n MUST fail unique identification
  const tolActs: DiscreteActionEvent[] = []
  const tolSigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 40; t += 1) {
    const a = BigInt(t % 3)
    tolActs.push(makeDiscreteActionEvent(1n, a, BigInt(t)))
    tolSigs.push(makeDiscreteSignalEvent(10n, [0n], a * 10n, BigInt(t)))
  }
  const repTol = discoverCausalChannelDelays(tolActs, tolSigs, {
    minLagTicks: 0n,
    maxLagTicks: 6n,
    toleranceTicks: 3n,
    mode: 'value',
    minMatchedSamples: 8,
  })
  assert.equal(repTol.channels[0]!.uniquelyIdentified, false)

  // 5. Positive control: negative lag -3n & huge negative channel ID recover exact unique delay
  const negLagActs: DiscreteActionEvent[] = []
  const negLagSigs: DiscreteSignalEvent[] = []
  const hugeNegChannel = -99999999999999999999n
  for (let t = 0; t < 40; t += 1) {
    const tb = BigInt(t)
    const a = (tb * 7n + (tb / 3n) * 5n + (tb * tb) / 11n) % 4n
    negLagActs.push(makeDiscreteActionEvent(-77n, a, tb))
    negLagSigs.push(makeDiscreteSignalEvent(hugeNegChannel, [0n, 4n, 0n], a * 13n, tb - 3n))
  }
  const repNegLag = discoverCausalChannelDelays(negLagActs, negLagSigs, {
    minLagTicks: -6n,
    maxLagTicks: 6n,
    mode: 'value',
    minMatchedSamples: 8,
  })
  assert.equal(repNegLag.allUniquelyIdentified, true)
  assert.equal(repNegLag.channelDelays.get(hugeNegChannel), -3n)

  // 6. Sparse irregular impulse train MUST stay uniquely identifiable (never misclassified as period=1n)
  const pulseTicks = new Set<number>([3, 10, 14, 25, 31, 44])
  const pulseActs: DiscreteActionEvent[] = []
  const pulseSigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 55; t += 1) {
    pulseActs.push(makeDiscreteActionEvent(1n, pulseTicks.has(t) ? 1n : 0n, BigInt(t)))
    pulseSigs.push(
      makeDiscreteSignalEvent(10n, [0n], t >= 3 && pulseTicks.has(t - 3) ? 100n : 0n, BigInt(t)),
    )
  }
  const repPulse = discoverCausalChannelDelays(pulseActs, pulseSigs, {
    minLagTicks: 0n,
    maxLagTicks: 10n,
    mode: 'value',
    minMatchedSamples: 8,
  })
  assert.equal(repPulse.channels[0]!.uniquelyIdentified, true)
  assert.equal(repPulse.channels[0]!.estimatedDelayTicks, 3n)
  assert.equal(repPulse.channels[0]!.contradictionCountAtBest, 0n)

  // 7. Non-periodic piecewise-constant hold-5 step driver MUST stay uniquely identifiable
  const stepLevels: readonly bigint[] = [0n, 1n, 3n, 2n, 0n, 3n, 1n, 2n, 3n, 0n]
  const stepActs: DiscreteActionEvent[] = []
  const stepSigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 50; t += 1) {
    const idx = (t - (t % 5)) / 5
    stepActs.push(makeDiscreteActionEvent(1n, stepLevels[idx]!, BigInt(t)))
    const prevIdx = t >= 4 ? ((t - 4) - ((t - 4) % 5)) / 5 : -1
    stepSigs.push(
      makeDiscreteSignalEvent(20n, [0n], prevIdx >= 0 ? stepLevels[prevIdx]! * 10n : 0n, BigInt(t)),
    )
  }
  const repStep = discoverCausalChannelDelays(stepActs, stepSigs, {
    minLagTicks: 0n,
    maxLagTicks: 10n,
    mode: 'value',
    minMatchedSamples: 8,
  })
  assert.equal(repStep.channels[0]!.uniquelyIdentified, true)
  assert.equal(repStep.channels[0]!.estimatedDelayTicks, 4n)
  assert.equal(repStep.channels[0]!.contradictionCountAtBest, 0n)

  // 8. Genuine square-wave periodic P=6 driver with 1 glitch MUST fail unique identification
  const sqActs: DiscreteActionEvent[] = []
  const sqSigs: DiscreteSignalEvent[] = []
  for (let t = 0; t < 48; t += 1) {
    sqActs.push(makeDiscreteActionEvent(1n, (t % 6) < 3 ? 0n : 1n, BigInt(t)))
    const y =
      t === 25 ? 777n : t >= 2 && (((t - 2) % 6) < 3) ? 0n : 10n
    sqSigs.push(makeDiscreteSignalEvent(10n, [0n], y, BigInt(t)))
  }
  const repSq = discoverCausalChannelDelays(sqActs, sqSigs, {
    minLagTicks: 0n,
    maxLagTicks: 12n,
    mode: 'value',
    minMatchedSamples: 8,
  })
  assert.equal(repSq.channels[0]!.uniquelyIdentified, false)
}

function checkNegativeTickBusParityTruncationAndCrossLagHardening(): void {
  // 1. Negative tick alignment agrees identically between advanceWindow() and sliceWindows()
  const negBusAdv = new CausalStreamBus({ windowTicks: 10n, maxRingWindows: 4, maxRingEvents: 20 })
  negBusAdv.ingestEvent(makeDiscreteSignalEvent(1n, [0n], 42n, -5n))
  const wAdv = negBusAdv.advanceWindow()

  const negBusSlice = new CausalStreamBus({ windowTicks: 10n, maxRingWindows: 4, maxRingEvents: 20 })
  negBusSlice.ingestEvent(makeDiscreteSignalEvent(1n, [0n], 42n, -5n))
  const wSlice = negBusSlice.sliceWindows()
  assert.equal(wSlice.length, 1)
  assert.equal(wAdv.windowIndex, -1n)
  assert.equal(wSlice[0]!.windowIndex, -1n)
  assert.equal(wAdv.startTick, -10n)
  assert.equal(wAdv.endTick, 0n)
  assert.equal(wAdv.events.length, 1)
  assert.equal(wSlice[0]!.events.length, 1)
  assert.equal(negBusAdv.ringMemoryStats().droppedLateEventCount, 0n)
  assert.equal(negBusSlice.ringMemoryStats().droppedLateEventCount, 0n)

  // 2. Explicit originTick: 0n drains negative ticks cleanly in sliceWindows() without stranding
  const negBusExp = new CausalStreamBus({
    windowTicks: 10n,
    originTick: 0n,
    maxRingWindows: 4,
    maxRingEvents: 20,
  })
  negBusExp.ingestEvent(makeDiscreteSignalEvent(1n, [0n], 42n, -5n))
  const expWins = negBusExp.sliceWindows()
  assert.equal(expWins.length, 0)
  assert.equal(negBusExp.pendingEventCount(), 0)
  assert.equal(negBusExp.ringMemoryStats().droppedLateEventCount, 1n)

  // 3. Explicit truncation flags on oversized ring-stored windows and bounded range queries
  const truncBus = new CausalStreamBus({
    windowTicks: 10n,
    originTick: 0n,
    maxRingWindows: 4,
    maxRingEvents: 4,
  })
  for (let k = 0; k < 8; k += 1) {
    truncBus.ingestEvent(makeDiscreteSignalEvent(1n, [BigInt(k)], BigInt(k), BigInt(k)))
  }
  truncBus.advanceWindow()
  const stored = truncBus.getRawWindow(0n)!
  assert.equal(stored.truncated, true)
  assert.equal(stored.droppedEventCount, 4n)
  assert.equal(truncBus.ringMemoryStats().truncatedWindowCount, 1n)
  const boundedQ = truncBus.queryRawEventsInRangeBounded(0n, 10n)
  assert.equal(boundedQ.truncated, true)
  assert.equal(boundedQ.events.length, 4)

  // 4. skipEmptyGaps handles huge sparse timestamps without empty-window churn
  const sparseBus = new CausalStreamBus({
    windowTicks: 1n,
    maxRingWindows: 4,
    maxRingEvents: 32,
    skipEmptyGaps: true,
  })
  sparseBus.ingestEvent(makeDiscreteSignalEvent(1n, [0n], 7n, 10_000_000n))
  sparseBus.sliceWindows()
  sparseBus.ingestEvent(makeDiscreteSignalEvent(1n, [0n], 9n, 20_000_000n))
  sparseBus.sliceWindows()
  assert.equal(sparseBus.ringWindowCount(), 2)
  assert.equal(sparseBus.ringMemoryStats().evictedWindowCount, 0n)

  // 5. estimateCrossChannelLagAndLevel rejects overlapCount < 3 edge collision traps
  const uA: readonly bigint[] = [5n, 100n, -200n, 300n, -400n, 500n, -600n, 700n, -800n, 900n]
  const uB: readonly bigint[] = [-50n, 60n, -70n, 80n, -90n, 110n, -120n, 130n, -140n, 5n]
  const xEdge = estimateCrossChannelLagAndLevel(uA, uB, 9)
  assert.equal(xEdge.minOverlapUsed, 3)
  assert.ok(xEdge.candidates.length > 0)
  for (let i = 0; i < xEdge.candidates.length; i += 1) {
    assert.ok(xEdge.candidates[i]!.overlapCount >= 3, 'All scored lags must satisfy minOverlap >= 3')
  }
  assert.notEqual(xEdge.bestLag, 9, 'Edge overlap=1 collision at lag 9 must be rejected')

  // 6. levelB === 0n exposes explicit levelRatio = null and levelRatioDefined = false
  const xZeroB = estimateCrossChannelLagAndLevel([100n, 200n, 300n], [0n, 0n, 0n], 1)
  assert.equal(xZeroB.levelA, 600n)
  assert.equal(xZeroB.levelB, 0n)
  assert.equal(xZeroB.levelRatio, null)
  assert.equal(xZeroB.levelRatioDefined, false)

  // Length < minOverlap returns empty candidates safely without throwing
  const xShort = estimateCrossChannelLagAndLevel([1n, 2n], [2n, 1n], 5)
  assert.equal(xShort.candidates.length, 0)
  assert.equal(xShort.bestLag, 0)

  // 7. Census interior trimming MUST preserve censusOverlapCount >= minOverlap (blocks 1-sample lag=7 trap)
  const cTrapA: readonly bigint[] = [10n, 20n, 30n, 40n, 50n, 100n, 20n, 120n, 10n, 130n, 5n, 140n]
  const cTrapB: readonly bigint[] = [10n, 20n, 30n, 40n, 50n, 100n, 20n, 1n, 2n, 3n, 4n, 5n]
  const xCensusTrap = estimateCrossChannelLagAndLevel(cTrapA, cTrapB, 7, {
    useGainInvariantCensus: true,
    censusRadius: 2,
    minOverlap: 3,
  })
  for (let i = 0; i < xCensusTrap.candidates.length; i += 1) {
    assert.ok(
      xCensusTrap.candidates[i]!.censusOverlapCount >= 3,
      'Every scored lag must maintain censusOverlapCount >= minOverlap',
    )
  }
  const lag7Cand = xCensusTrap.candidates.find(c => c.lag === 7)
  assert.ok(lag7Cand !== undefined)
  assert.equal(lag7Cand.censusOverlapCount, 5)
  assert.ok(lag7Cand.censusMismatchSum > 0n)
  assert.equal(xCensusTrap.bestCensusLag, 0)
}

function runNegativeControlMutants(): { readonly killed: number; readonly total: number } {
  let killed = 0
  const total = 6

  // Mutant 1: Corrupting a single CDF 5/3 lifting coefficient MUST break bit-exact ND round-trip
  if (
    runMutantCheck('corrupt_lifting_coeff_breaks_roundtrip', () => {
      const shape: readonly number[] = [6, 8]
      const orig = makeDeterministicSignal(48, 13n)
      const lifted = lifting53ForwardND(orig, shape, 2)
      const corruptedCoeffs = [...lifted.coeffs]
      corruptedCoeffs[25] = corruptedCoeffs[25]! + 1n
      const corruptedLifted: LiftingNDResult = Object.freeze({
        ...lifted,
        coeffs: Object.freeze(corruptedCoeffs),
      })
      const restored = lifting53InverseND(corruptedLifted)
      assertBigIntArrayEqual(restored, orig, 'Corrupted lifting round-trip')
    })
  ) {
    killed += 1
  }

  // Mutant 2: Order-reversing sign flip h(x) = -x MUST break Census monotone invariance
  if (
    runMutantCheck('sign_flip_breaks_census_monotone_invariance', () => {
      const shape: readonly number[] = [5, 5]
      const offsets = makeHyperCubeNeighborOffsets(2, 1)
      const data = makeDeterministicSignal(25, 29n)
      const flipped = data.map(v => -v)
      const cOrig = computeCensusTransformND(data, shape, offsets, { encoding: 'ternary' })
      const cFlip = computeCensusTransformND(flipped, shape, offsets, { encoding: 'ternary' })
      assertBigIntArrayEqual(cFlip, cOrig, 'Sign-flipped census invariance')
    })
  ) {
    killed += 1
  }

  // Mutant 3: Strictly 2-periodic aliased driver MUST fail unique transport delay identification
  if (
    runMutantCheck('periodic_aliased_driver_fails_unique_delay', () => {
      const actions: DiscreteActionEvent[] = []
      const signals: DiscreteSignalEvent[] = []
      for (let t = 0; t < 32; t += 1) {
        const tick = BigInt(t)
        const a = (t & 1) === 0 ? 1n : 2n
        actions.push(makeDiscreteActionEvent(1n, a, tick))
        // Purely 2-periodic output: every lag 1..6 achieves 0n contradictions (aliased periodic driver)
        const y = (t & 1) === 0 ? 10n : 20n
        signals.push(makeDiscreteSignalEvent(101n, [0n], y, tick))
      }
      const rep = discoverCausalChannelDelays(actions, signals, {
        minLagTicks: 1n,
        maxLagTicks: 6n,
        mode: 'value',
        minMatchedSamples: 8,
      })
      assert.equal(rep.allUniquelyIdentified, true)
    })
  ) {
    killed += 1
  }

  // Mutant 4: Corrupting calibrated channel delay by +1n breaks synchronous causal alignment
  if (
    runMutantCheck('corrupted_delay_breaks_synchronous_alignment', () => {
      const actions: DiscreteActionEvent[] = []
      const signals: DiscreteSignalEvent[] = []
      for (let t = 0; t < 24; t += 1) {
        const tick = BigInt(t)
        const a = NON_PERIODIC_ACTIONS[t]!
        actions.push(makeDiscreteActionEvent(1n, a, tick))
        const v = t >= 4 ? NON_PERIODIC_ACTIONS[t - 4]! * 10n : 0n
        signals.push(makeDiscreteSignalEvent(101n, [0n], v, tick))
      }
      // Corrupt true delay 4n -> 5n
      const badDelays = new Map<bigint, bigint>([[101n, 5n]])
      const misaligned = alignEventStream(signals, badDelays)
      for (let t = 4; t < 18; t += 1) {
        const ev = misaligned.find(e => e.tick === BigInt(t))
        assert.ok(ev !== undefined)
        assert.equal(ev.value, NON_PERIODIC_ACTIONS[t]! * 10n)
      }
    })
  ) {
    killed += 1
  }

  // Mutant 5: 1-glitch periodic P=4 driver MUST fail unique delay identification
  if (
    runMutantCheck('one_glitch_periodic_driver_fails_unique_delay', () => {
      const perActs: DiscreteActionEvent[] = []
      const perSigs: DiscreteSignalEvent[] = []
      for (let t = 0; t < 40; t += 1) {
        perActs.push(makeDiscreteActionEvent(1n, BigInt(t % 4), BigInt(t)))
        const base = t >= 2 ? BigInt((t - 2) % 4) * 10n : 0n
        perSigs.push(makeDiscreteSignalEvent(10n, [0n], t === 20 ? 999n : base, BigInt(t)))
      }
      const rep = discoverCausalChannelDelays(perActs, perSigs, {
        minLagTicks: 0n,
        maxLagTicks: 10n,
        mode: 'value',
        minMatchedSamples: 8,
      })
      assert.equal(rep.channels[0]!.uniquelyIdentified, true)
    })
  ) {
    killed += 1
  }

  // Mutant 6: Unrelated noisy binary channels MUST fail unique delay identification
  if (
    runMutantCheck('unrelated_noisy_binary_fails_unique_delay', () => {
      const noisyActs: DiscreteActionEvent[] = []
      const noisySigs: DiscreteSignalEvent[] = []
      for (let t = 0; t < 48; t += 1) {
        const tb = BigInt(t)
        const a = ((tb * 1103515245n + 12345n) >> 8n) & 1n
        const y = (((tb * tb * 37n + tb * 19n + 7n) ^ (tb >> 2n)) % 17n) > 8n ? 1n : 0n
        noisyActs.push(makeDiscreteActionEvent(1n, a, tb))
        noisySigs.push(makeDiscreteSignalEvent(99n, [0n], y, tb))
      }
      const rep = discoverCausalChannelDelays(noisyActs, noisySigs, {
        minLagTicks: 0n,
        maxLagTicks: 25n,
        mode: 'auto',
        minMatchedSamples: 8,
      })
      assert.equal(rep.channels[0]!.uniquelyIdentified, true)
    })
  ) {
    killed += 1
  }

  return { killed, total }
}

function main(): void {
  runCheck('exact_integer_helpers_and_log2', checkExactIntegerHelpersAndLog2)
  runCheck('causal_stream_bus_bounded_ring_and_alignment', checkCausalStreamBusBoundedRingAndAlignment)
  runCheck('transport_delay_discovery_value_and_delta', checkTransportDelayDiscoveryValueAndDelta)
  runCheck('cdf53_lifting_1d_and_multilevel_exact_roundtrip', checkCdf53Lifting1DAndMultiLevelRoundTrip)
  runCheck('cdf53_lifting_nd_and_sparse_subband_tokens', checkCdf53LiftingNDAndSparseTokens)
  runCheck('census_transform_nd_monotone_invariance', checkCensusTransformMonotoneInvariance)
  runCheck('temporal_change_events_and_amdf_period', checkTemporalChangeAndAmdfPeriodicity)
  runCheck('multiband_features_1d_and_cross_channel_lag_level', checkMultiBandFeaturesAndCrossChannelLag)
  runCheck('adversarial_delay_discovery_hardening', checkAdversarialDelayDiscoveryHardening)
  runCheck(
    'negative_tick_bus_parity_truncation_and_cross_lag_hardening',
    checkNegativeTickBusParityTruncationAndCrossLagHardening,
  )

  assert.equal(checksPassed, CHECKS_TOTAL)
  const mut = runNegativeControlMutants()
  assert.equal(mut.killed, 6)

  console.log(
    `PASS signal-and-lifting | checks=${checksPassed}/${CHECKS_TOTAL}` +
      ` | lifting_nd=lossless | census=monotone_inv | delays=3/3 | mutants=${mut.killed}/${mut.total}`,
  )
}

main()
