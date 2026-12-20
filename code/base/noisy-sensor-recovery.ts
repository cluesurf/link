/**
 * Noisy Sensor Recovery Without Probability or Floats (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of `code/proof/Link/NoisySensorRecovery.lean`
 * (`Link.bounded_glitch_majority_sensor_recovery`), framed inside Link Theory's scale-invariant
 * `DetProblem` and `Solution` ontology:
 *
 * 1. Exact integer Hamming distance (`exactHammingDistance`) and codebook separation checks
 *    (`verifyCodebookSeparation`, enforcing `d_H >= 2e + 1` and equal codeword lengths).
 * 2. Fail-closed bounded-glitch nearest-codeword decoder (`decodeBoundedGlitchObservation`)
 *    returning `'decoded'` ONLY when a unique codebook entry lies within `<= e` faults,
 *    failing closed to `'ambiguous'` (`>= 2` matches) or `'out_of_radius'` (`0` matches).
 * 3. Scale-invariant `DetProblem` builder (`buildNoisyRecoveryProblem`) representing sensor
 *    recovery directly as unit-cost channel-repair transitions from the corrupted readout to
 *    the valid codebook so ONE generic `DetProblem` solver solves noisy sensor recovery with
 *    zero special-case error-correction solver logic.
 * 4. Exact Spohn integer glitch-vs-shift filter (`classifyGlitchOrShift`, `SpohnGlitchShield`)
 *    absorbing up to `maxTransientGlitches` consecutive mismatches with `0` false `shift_reset`s
 *    while firing `'persistent_shift'` at `maxTransientGlitches + 1n` consecutive mismatches.
 * 5. Deterministic `(2e + 1)`-channel sensor wrapper (`createRedundantNoisyConceptWrapper`)
 *    with schedule-driven adversarial glitch injection (zero PRNGs) for any `DiscreteEnvironment`.
 *
 * Scope & Limitations:
 * - This TypeScript runtime generalizes the Lean kernel's binary `List Bool` codewords and
 *   single-edge mismatch stream to arbitrary finite `readonly string[]` alphabets and per-edge
 *   `(stateKey, actionKey)` Spohn shield tables while preserving the same exact `2e + 1`
 *   triangle-separation and `e + 1` shift-threshold invariants.
 * - Does not cover uncoded or under-separated raw sensors lacking `d_H >= 2e + 1`, continuous
 *   analog signal filtering (such as Kalman, Wiener, or low-pass filtering of real-valued
 *   waveforms), or unbounded i.i.d. stochastic noise channels.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'
import type { DetActionGraph, DetProblem } from './intelligence-foundation'

function assertNonNegativeInteger(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveInteger(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

/* ============================================================================
 * 1. Exact Integer Hamming Geometry & Codebook Verification
 * ========================================================================== */

/** Exact natural-number Hamming distance between two equal-length discrete observation vectors. */
export function exactHammingDistance(
  left: readonly string[],
  right: readonly string[],
): bigint {
  if (left.length !== right.length) {
    throw new RangeError(
      `exactHammingDistance requires equal-length vectors (got ${left.length} vs ${right.length})`,
    )
  }
  let distance = 0n
  for (let index = 0; index < left.length; index += 1) {
    if (left[index] !== right[index]) {
      distance += 1n
    }
  }
  return distance
}

export interface SensorCodebookEntry<S> {
  readonly stateKey: string
  readonly state: S
  readonly codeword: readonly string[]
}

export interface BoundedGlitchDecodeResult<S> {
  readonly status: 'decoded' | 'ambiguous' | 'out_of_radius'
  readonly state?: S
  readonly stateKey?: string
  readonly faultCount: bigint
}

export interface CodebookSeparationReport {
  readonly valid: boolean
  readonly requiredDistance: bigint
  readonly minimumPairwiseDistance: bigint
  readonly codewordLength: bigint
  readonly entryCount: bigint
  readonly failures: readonly string[]
}

function validateCodebookEntriesStructure<S>(
  entries: readonly SensorCodebookEntry<S>[],
  requireEqualLengths: boolean,
): bigint {
  if (entries.length === 0) {
    throw new RangeError('codebook entries must be non-empty')
  }
  const seenKeys = new Set<string>()
  const expectedLength = entries[0]!.codeword.length
  if (requireEqualLengths && expectedLength === 0) {
    throw new RangeError('codebook codeword length must be >= 1')
  }
  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index]!
    if (entry.stateKey.length === 0) {
      throw new RangeError(`codebook entry at index ${index} has empty stateKey`)
    }
    if (seenKeys.has(entry.stateKey)) {
      throw new RangeError(`duplicate codebook stateKey '${entry.stateKey}'`)
    }
    seenKeys.add(entry.stateKey)
    if (requireEqualLengths && entry.codeword.length !== expectedLength) {
      throw new RangeError(
        `codebook entry '${entry.stateKey}' codeword length ${entry.codeword.length} does not match expected length ${expectedLength}`,
      )
    }
  }
  return BigInt(expectedLength)
}

/**
 * Verify that every entry in `entries` has equal non-zero codeword length and that every
 * distinct pair has exact Hamming distance `>= 2n * maxGlitches + 1n`.
 * Throws `RangeError` on negative `maxGlitches`, empty codebook, or duplicate `stateKey`.
 */
export function verifyCodebookSeparation<S>(
  entries: readonly SensorCodebookEntry<S>[],
  maxGlitches: bigint,
): CodebookSeparationReport {
  assertNonNegativeInteger(maxGlitches, 'maxGlitches')
  const expectedLength = validateCodebookEntriesStructure(entries, false)
  const requiredDistance = 2n * maxGlitches + 1n
  const failures: string[] = []

  if (expectedLength === 0n) {
    failures.push('codeword length must be >= 1')
  }

  let allEqualLength = expectedLength > 0n
  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index]!
    if (BigInt(entry.codeword.length) !== expectedLength) {
      allEqualLength = false
      failures.push(
        `entry '${entry.stateKey}' has length ${entry.codeword.length}, expected ${expectedLength.toString()}`,
      )
    }
  }

  let minimumPairwiseDistance = requiredDistance
  let hasPair = false

  if (allEqualLength) {
    for (let leftIndex = 0; leftIndex < entries.length; leftIndex += 1) {
      const leftEntry = entries[leftIndex]!
      for (let rightIndex = leftIndex + 1; rightIndex < entries.length; rightIndex += 1) {
        const rightEntry = entries[rightIndex]!
        const pairDistance = exactHammingDistance(leftEntry.codeword, rightEntry.codeword)
        if (!hasPair || pairDistance < minimumPairwiseDistance) {
          minimumPairwiseDistance = pairDistance
          hasPair = true
        }
        if (pairDistance < requiredDistance) {
          failures.push(
            `pair ('${leftEntry.stateKey}', '${rightEntry.stateKey}') has distance ${pairDistance.toString()} < required ${requiredDistance.toString()}`,
          )
        }
      }
    }
  } else {
    minimumPairwiseDistance = 0n
  }

  return {
    valid: failures.length === 0,
    requiredDistance,
    minimumPairwiseDistance: hasPair ? minimumPairwiseDistance : (allEqualLength ? expectedLength : 0n),
    codewordLength: expectedLength,
    entryCount: BigInt(entries.length),
    failures,
  }
}

/* ============================================================================
 * 2. Fail-Closed Bounded-Glitch Nearest-Codeword Decoder
 * ========================================================================== */

/**
 * Fail-closed exact integer nearest-codeword decoder:
 * - `'decoded'` ONLY when a unique codebook entry satisfies `d_H(codeword, received) <= maxGlitches`.
 * - `'ambiguous'` when `>= 2` codebook entries lie within `maxGlitches`.
 * - `'out_of_radius'` when `0` codebook entries lie within `maxGlitches`.
 */
export function decodeBoundedGlitchObservation<S>(
  entries: readonly SensorCodebookEntry<S>[],
  received: readonly string[],
  maxGlitches: bigint,
): BoundedGlitchDecodeResult<S> {
  assertNonNegativeInteger(maxGlitches, 'maxGlitches')
  const codewordLength = validateCodebookEntriesStructure(entries, true)
  if (BigInt(received.length) !== codewordLength) {
    throw new RangeError(
      `received vector length ${received.length} does not match codebook length ${codewordLength.toString()}`,
    )
  }

  const matchedEntries: Array<{ readonly entry: SensorCodebookEntry<S>; readonly distance: bigint }> = []
  let closestDistance: bigint | undefined

  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index]!
    const distance = exactHammingDistance(entry.codeword, received)
    if (closestDistance === undefined || distance < closestDistance) {
      closestDistance = distance
    }
    if (distance <= maxGlitches) {
      matchedEntries.push({ entry, distance })
    }
  }

  if (matchedEntries.length === 0) {
    return {
      status: 'out_of_radius',
      faultCount: closestDistance ?? codewordLength,
    }
  }

  if (matchedEntries.length >= 2) {
    let bestMatchDistance = matchedEntries[0]!.distance
    for (let index = 1; index < matchedEntries.length; index += 1) {
      const candidateDistance = matchedEntries[index]!.distance
      if (candidateDistance < bestMatchDistance) {
        bestMatchDistance = candidateDistance
      }
    }
    return {
      status: 'ambiguous',
      faultCount: bestMatchDistance,
    }
  }

  const uniqueMatch = matchedEntries[0]!
  return {
    status: 'decoded',
    state: uniqueMatch.entry.state,
    stateKey: uniqueMatch.entry.stateKey,
    faultCount: uniqueMatch.distance,
  }
}

/* ============================================================================
 * 3. Scale-Invariant `DetProblem` Formulation (`buildNoisyRecoveryProblem`)
 * ========================================================================== */

export interface ChannelRepairAction {
  readonly channelIndex: bigint
  readonly symbol: string
}

export interface NoisyRecoveryProblemBundle<S> {
  readonly problem: DetProblem<readonly string[], ChannelRepairAction>
  readonly actions: readonly ChannelRepairAction[]
  readonly encodeState: (vector: readonly string[]) => string
  readonly encodeAction: (action: ChannelRepairAction) => string
  readonly resolveCodewordState: (vector: readonly string[]) => SensorCodebookEntry<S> | undefined
  readonly maxGlitches: bigint
}

function encodeObservationVector(vector: readonly string[]): string {
  const parts: string[] = []
  for (let index = 0; index < vector.length; index += 1) {
    const symbol = vector[index]!
    parts.push(`${symbol.length}:${symbol}`)
  }
  return parts.join('|')
}

/**
 * Construct a standard Link Theory `DetProblem<readonly string[], ChannelRepairAction>` for
 * bounded-glitch sensor recovery:
 * - `current`: the received (possibly corrupted) sensor vector,
 * - `graph`: unit-cost single-channel repair actions mapping any corrupted channel `i` to a
 *   valid codebook symbol at channel `i`,
 * - `desired`: exact membership in `entries`.
 *
 * Any generic shortest-path `DetProblem` solver (`solveUniversalProblem` / `universalBfsSolver`)
 * running up to depth `maxGlitches` recovers the exact unique codeword and state with zero
 * special-case error-correction logic.
 */
export function buildNoisyRecoveryProblem<S>(
  entries: readonly SensorCodebookEntry<S>[],
  received: readonly string[],
  maxGlitches: bigint,
): NoisyRecoveryProblemBundle<S> {
  assertNonNegativeInteger(maxGlitches, 'maxGlitches')
  const codewordLength = validateCodebookEntriesStructure(entries, true)
  if (BigInt(received.length) !== codewordLength) {
    throw new RangeError(
      `received vector length ${received.length} does not match codebook length ${codewordLength.toString()}`,
    )
  }

  const entryByEncodedCodeword = new Map<string, SensorCodebookEntry<S>>()
  const channelCountNumber = Number(codewordLength)
  const symbolsByChannel: Array<Set<string>> = []
  for (let channelIndex = 0; channelIndex < channelCountNumber; channelIndex += 1) {
    symbolsByChannel.push(new Set<string>())
  }

  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index]!
    const encodedCodeword = encodeObservationVector(entry.codeword)
    const existing = entryByEncodedCodeword.get(encodedCodeword)
    if (existing !== undefined) {
      throw new RangeError(
        `duplicate codebook codeword shared by '${existing.stateKey}' and '${entry.stateKey}'`,
      )
    }
    entryByEncodedCodeword.set(encodedCodeword, entry)
    for (let channelIndex = 0; channelIndex < channelCountNumber; channelIndex += 1) {
      symbolsByChannel[channelIndex]!.add(entry.codeword[channelIndex]!)
    }
  }

  const actions: ChannelRepairAction[] = []
  for (let channelIndex = 0; channelIndex < channelCountNumber; channelIndex += 1) {
    const sortedSymbols = Array.from(symbolsByChannel[channelIndex]!).sort()
    for (let symbolIndex = 0; symbolIndex < sortedSymbols.length; symbolIndex += 1) {
      actions.push({
        channelIndex: BigInt(channelIndex),
        symbol: sortedSymbols[symbolIndex]!,
      })
    }
  }

  const graph: DetActionGraph<readonly string[], ChannelRepairAction> = {
    next: (vector, action) => {
      const channelNumber = Number(action.channelIndex)
      if (
        action.channelIndex < 0n ||
        channelNumber >= vector.length ||
        vector[channelNumber] === action.symbol
      ) {
        return undefined
      }
      const nextVector = [...vector]
      nextVector[channelNumber] = action.symbol
      return nextVector
    },
    cost: () => 1n,
  }

  const problem: DetProblem<readonly string[], ChannelRepairAction> = {
    graph,
    current: [...received],
    desired: (vector) => entryByEncodedCodeword.has(encodeObservationVector(vector)),
  }

  return {
    problem,
    actions,
    encodeState: encodeObservationVector,
    encodeAction: (action) => `${action.channelIndex.toString()}=${action.symbol}`,
    resolveCodewordState: (vector) => entryByEncodedCodeword.get(encodeObservationVector(vector)),
    maxGlitches,
  }
}

/* ============================================================================
 * 4. Exact Spohn Integer Glitch-vs-Shift Classifier & Stateful Shield
 * ========================================================================== */

export type SensorAnomalyKind = 'consistent' | 'transient_glitch' | 'persistent_shift'

/**
 * Exact integer Spohn classifier separating consistent transitions (`0`), transient glitch
 * bursts (`1 .. maxTransientGlitches`), and persistent regime shifts (`>= maxTransientGlitches + 1`).
 */
export function classifyGlitchOrShift(
  consecutiveMismatches: bigint,
  maxTransientGlitches: bigint,
): SensorAnomalyKind {
  assertNonNegativeInteger(consecutiveMismatches, 'consecutiveMismatches')
  assertNonNegativeInteger(maxTransientGlitches, 'maxTransientGlitches')
  if (consecutiveMismatches === 0n) {
    return 'consistent'
  }
  if (consecutiveMismatches <= maxTransientGlitches) {
    return 'transient_glitch'
  }
  return 'persistent_shift'
}

export interface SpohnGlitchShieldConfiguration {
  readonly maxTransientGlitches: bigint
}

export interface SpohnShieldDecision<S> {
  readonly anomalyKind: SensorAnomalyKind
  readonly consecutiveMismatches: bigint
  readonly acceptedOutcomeKey: string
  readonly acceptedOutcome: S
  readonly shouldTriggerShiftReset: boolean
}

/**
 * Stateful exact-integer Spohn glitch filter tracking consecutive transition mismatches per
 * `(stateKey, actionKey)`. Absorbs up to `maxTransientGlitches` consecutive transient glitches
 * (`transientGlitchesAbsorbed`) with `0` false `shift_reset`s, and triggers `'persistent_shift'`
 * (flushing stale edge expectations) at `maxTransientGlitches + 1n` consecutive mismatches.
 */
export class SpohnGlitchShield<S> {
  public readonly maxTransientGlitches: bigint
  public transientGlitchesAbsorbed = 0n
  public persistentShiftsDetected = 0n
  public consistentObservations = 0n

  private readonly expectedOutcomeByEdge = new Map<
    string,
    { readonly outcomeKey: string; readonly outcome: S }
  >()
  private readonly consecutiveMismatchesByEdge = new Map<string, bigint>()

  constructor(configuration: SpohnGlitchShieldConfiguration) {
    assertNonNegativeInteger(configuration.maxTransientGlitches, 'configuration.maxTransientGlitches')
    this.maxTransientGlitches = configuration.maxTransientGlitches
  }

  private edgeKeyFor(stateKey: string, actionKey: string): string {
    return `${stateKey.length}:${stateKey}|${actionKey.length}:${actionKey}`
  }

  public getConsecutiveMismatches(stateKey: string, actionKey: string): bigint {
    return this.consecutiveMismatchesByEdge.get(this.edgeKeyFor(stateKey, actionKey)) ?? 0n
  }

  public getTrackedEdgeCount(): bigint {
    return BigInt(this.expectedOutcomeByEdge.size)
  }

  public reset(): void {
    this.expectedOutcomeByEdge.clear()
    this.consecutiveMismatchesByEdge.clear()
    this.transientGlitchesAbsorbed = 0n
    this.persistentShiftsDetected = 0n
    this.consistentObservations = 0n
  }

  public observeTransition(
    stateKey: string,
    actionKey: string,
    observedOutcomeKey: string,
    observedOutcome: S,
  ): SpohnShieldDecision<S> {
    const edgeKey = this.edgeKeyFor(stateKey, actionKey)
    const expected = this.expectedOutcomeByEdge.get(edgeKey)

    if (expected === undefined) {
      this.expectedOutcomeByEdge.set(edgeKey, {
        outcomeKey: observedOutcomeKey,
        outcome: observedOutcome,
      })
      this.consecutiveMismatchesByEdge.set(edgeKey, 0n)
      this.consistentObservations += 1n
      return {
        anomalyKind: 'consistent',
        consecutiveMismatches: 0n,
        acceptedOutcomeKey: observedOutcomeKey,
        acceptedOutcome: observedOutcome,
        shouldTriggerShiftReset: false,
      }
    }

    if (expected.outcomeKey === observedOutcomeKey) {
      this.consecutiveMismatchesByEdge.set(edgeKey, 0n)
      this.consistentObservations += 1n
      return {
        anomalyKind: 'consistent',
        consecutiveMismatches: 0n,
        acceptedOutcomeKey: observedOutcomeKey,
        acceptedOutcome: observedOutcome,
        shouldTriggerShiftReset: false,
      }
    }

    const nextMismatches = (this.consecutiveMismatchesByEdge.get(edgeKey) ?? 0n) + 1n
    const anomalyKind = classifyGlitchOrShift(nextMismatches, this.maxTransientGlitches)

    if (anomalyKind === 'transient_glitch') {
      this.consecutiveMismatchesByEdge.set(edgeKey, nextMismatches)
      this.transientGlitchesAbsorbed += 1n
      return {
        anomalyKind: 'transient_glitch',
        consecutiveMismatches: nextMismatches,
        acceptedOutcomeKey: expected.outcomeKey,
        acceptedOutcome: expected.outcome,
        shouldTriggerShiftReset: false,
      }
    }

    // Genuine persistent regime shift (`nextMismatches >= maxTransientGlitches + 1n`):
    // flush stale edge expectations and install the new regime transition.
    this.persistentShiftsDetected += 1n
    this.expectedOutcomeByEdge.clear()
    this.consecutiveMismatchesByEdge.clear()
    this.expectedOutcomeByEdge.set(edgeKey, {
      outcomeKey: observedOutcomeKey,
      outcome: observedOutcome,
    })
    this.consecutiveMismatchesByEdge.set(edgeKey, 0n)
    return {
      anomalyKind: 'persistent_shift',
      consecutiveMismatches: nextMismatches,
      acceptedOutcomeKey: observedOutcomeKey,
      acceptedOutcome: observedOutcome,
      shouldTriggerShiftReset: true,
    }
  }
}

/* ============================================================================
 * 5. Deterministic `(2e + 1)`-Channel Redundant Concept-Universe Wrapper
 * ========================================================================== */

/** Build a `(2e + 1)`-channel repetition codebook from a finite list of unique observation strings. */
export function buildRepetitionCodebook(
  observations: readonly string[],
  maxGlitches: bigint,
): readonly SensorCodebookEntry<string>[] {
  assertNonNegativeInteger(maxGlitches, 'maxGlitches')
  if (observations.length === 0) {
    throw new RangeError('observations list must be non-empty')
  }
  const channelCount = Number(2n * maxGlitches + 1n)
  const seen = new Set<string>()
  const entries: SensorCodebookEntry<string>[] = []

  for (let index = 0; index < observations.length; index += 1) {
    const observation = observations[index]!
    if (observation.length === 0) {
      throw new RangeError(`observation at index ${index} must be non-empty`)
    }
    if (seen.has(observation)) {
      throw new RangeError(`duplicate observation '${observation}' in repetition codebook`)
    }
    seen.add(observation)
    const codeword: string[] = []
    for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
      codeword.push(observation)
    }
    entries.push({
      stateKey: observation,
      state: observation,
      codeword,
    })
  }
  return entries
}

/**
 * Deterministically enumerate reachable coarse observations of a finite `DiscreteEnvironment`
 * by breadth-first search from `initialStates` (bounded by `maxVisitedStates`).
 */
export function collectReachableObservations<S, A>(
  environment: DiscreteEnvironment<S, A, string>,
  initialStates: readonly S[],
  maxVisitedStates: bigint = 1024n,
): readonly string[] {
  assertPositiveInteger(maxVisitedStates, 'maxVisitedStates')
  if (initialStates.length === 0) {
    throw new RangeError('initialStates must be non-empty')
  }

  const visitedStateKeys = new Set<string>()
  const observedSet = new Set<string>()
  const orderedObservations: string[] = []
  const queue: S[] = []

  for (let index = 0; index < initialStates.length; index += 1) {
    const state = initialStates[index]!
    const stateKey = environment.encodeState(state)
    if (!visitedStateKeys.has(stateKey)) {
      if (BigInt(visitedStateKeys.size) >= maxVisitedStates) {
        throw new RangeError(
          `distinct initialStates count exceeds maxVisitedStates (${maxVisitedStates.toString()})`,
        )
      }
      visitedStateKeys.add(stateKey)
      queue.push(state)
    }
  }

  while (queue.length > 0 && BigInt(visitedStateKeys.size) <= maxVisitedStates) {
    const currentState = queue.shift()!
    const observation = environment.encodeObservation(environment.observe(currentState))
    if (!observedSet.has(observation)) {
      observedSet.add(observation)
      orderedObservations.push(observation)
    }
    for (let actionIndex = 0; actionIndex < environment.actions.length; actionIndex += 1) {
      const action = environment.actions[actionIndex]!
      const outcome = environment.step(currentState, action)
      if (outcome === undefined) {
        continue
      }
      const nextStateKey = environment.encodeState(outcome.nextState)
      if (!visitedStateKeys.has(nextStateKey) && BigInt(visitedStateKeys.size) < maxVisitedStates) {
        visitedStateKeys.add(nextStateKey)
        queue.push(outcome.nextState)
      }
    }
  }

  return orderedObservations
}

export interface SensorGlitchInjection {
  readonly corruptedChannelIndices: readonly bigint[]
  readonly corruptedSymbol: string
}

export interface RedundantNoisyWrapperConfiguration<S, A> {
  readonly environment: DiscreteEnvironment<S, A, string>
  readonly codebookObservations: readonly string[]
  readonly maxGlitches: bigint
  readonly glitchSchedule: readonly SensorGlitchInjection[]
  readonly recoveryMode?: 'shielded' | 'unshielded'
  readonly fallbackCorruptedLabel?: string
}

export interface RedundantNoisyTelemetry {
  readonly channelCount: bigint
  readonly maxGlitches: bigint
  readonly recoveryMode: 'shielded' | 'unshielded'
  readonly totalObservations: bigint
  readonly totalChannelGlitchesInjected: bigint
  readonly decodedObservations: bigint
  readonly exactRecoveries: bigint
  readonly corruptedOutputsEmitted: bigint
  readonly ambiguousFailures: bigint
  readonly outOfRadiusFailures: bigint
}

export interface RedundantNoisyWrapperHandle<S, A> {
  readonly environment: DiscreteEnvironment<S, A, string>
  readonly codebook: readonly SensorCodebookEntry<string>[]
  readonly separationReport: CodebookSeparationReport
  readonly getTelemetry: () => RedundantNoisyTelemetry
  readonly resetTelemetry: () => void
}

/**
 * Wrap any `ConceptUniverse` / `DiscreteEnvironment<S, A, string>` with `(2e + 1)`-replicated
 * sensor channels, a strictly deterministic schedule-driven adversarial glitch injector (zero
 * PRNGs), and fail-closed `decodeBoundedGlitchObservation` recovery (`recoveryMode: 'shielded'`).
 * Set `recoveryMode: 'unshielded'` for the paired negative control that reads raw channel 0
 * directly from the exact same corrupted channel vector.
 */
export function createRedundantNoisyConceptWrapper<S, A>(
  configuration: RedundantNoisyWrapperConfiguration<S, A>,
): RedundantNoisyWrapperHandle<S, A> {
  assertNonNegativeInteger(configuration.maxGlitches, 'configuration.maxGlitches')
  const channelCount = 2n * configuration.maxGlitches + 1n
  const codebook = buildRepetitionCodebook(
    configuration.codebookObservations,
    configuration.maxGlitches,
  )
  const separationReport = verifyCodebookSeparation(codebook, configuration.maxGlitches)
  if (!separationReport.valid) {
    throw new RangeError(
      `Redundant sensor codebook failed separation check: ${separationReport.failures.join('; ')}`,
    )
  }

  for (let scheduleIndex = 0; scheduleIndex < configuration.glitchSchedule.length; scheduleIndex += 1) {
    const injection = configuration.glitchSchedule[scheduleIndex]!
    for (let position = 0; position < injection.corruptedChannelIndices.length; position += 1) {
      const channelIndex = injection.corruptedChannelIndices[position]!
      if (channelIndex < 0n || channelIndex >= channelCount) {
        throw new RangeError(
          `glitchSchedule[${scheduleIndex}] channel index ${channelIndex.toString()} out of range [0, ${(channelCount - 1n).toString()}]`,
        )
      }
    }
  }

  const recoveryMode = configuration.recoveryMode ?? 'shielded'
  const fallbackLabel = configuration.fallbackCorruptedLabel ?? 'UNRECOVERABLE_SENSOR_READOUT'

  let readoutStep = 0n
  let totalObservations = 0n
  let totalChannelGlitchesInjected = 0n
  let decodedObservations = 0n
  let exactRecoveries = 0n
  let corruptedOutputsEmitted = 0n
  let ambiguousFailures = 0n
  let outOfRadiusFailures = 0n

  const channelCountNumber = Number(channelCount)

  const observeWithGlitches = (state: S): string => {
    const trueObservation = configuration.environment.encodeObservation(
      configuration.environment.observe(state),
    )
    const channels: string[] = []
    for (let channelIndex = 0; channelIndex < channelCountNumber; channelIndex += 1) {
      channels.push(trueObservation)
    }

    if (configuration.glitchSchedule.length > 0) {
      const scheduleSlot = Number(readoutStep % BigInt(configuration.glitchSchedule.length))
      const injection = configuration.glitchSchedule[scheduleSlot]!
      const injectedSet = new Set<number>()
      for (let position = 0; position < injection.corruptedChannelIndices.length; position += 1) {
        const channelNumber = Number(injection.corruptedChannelIndices[position]!)
        if (!injectedSet.has(channelNumber)) {
          injectedSet.add(channelNumber)
          const replacement =
            injection.corruptedSymbol === trueObservation
              ? `${injection.corruptedSymbol}#glitched`
              : injection.corruptedSymbol
          channels[channelNumber] = replacement
          totalChannelGlitchesInjected += 1n
        }
      }
    }

    readoutStep += 1n
    totalObservations += 1n

    if (recoveryMode === 'unshielded') {
      const rawChannelZero = channels[0]!
      if (rawChannelZero === trueObservation) {
        exactRecoveries += 1n
      } else {
        corruptedOutputsEmitted += 1n
      }
      return rawChannelZero
    }

    const decoded = decodeBoundedGlitchObservation(codebook, channels, configuration.maxGlitches)
    if (decoded.status === 'decoded' && decoded.state !== undefined) {
      decodedObservations += 1n
      if (decoded.state === trueObservation) {
        exactRecoveries += 1n
      } else {
        corruptedOutputsEmitted += 1n
      }
      return decoded.state
    }

    if (decoded.status === 'ambiguous') {
      ambiguousFailures += 1n
    } else {
      outOfRadiusFailures += 1n
    }
    corruptedOutputsEmitted += 1n
    return `${fallbackLabel}:${readoutStep.toString()}`
  }

  const wrappedEnvironment: DiscreteEnvironment<S, A, string> = {
    actions: configuration.environment.actions,
    observe: observeWithGlitches,
    encodeObservation: (observation) => observation,
    encodeState: configuration.environment.encodeState,
    encodeAction: configuration.environment.encodeAction,
    step: configuration.environment.step,
    isViable: configuration.environment.isViable,
    isActionSafe: configuration.environment.isActionSafe,
    isGoal: configuration.environment.isGoal,
  }

  return {
    environment: wrappedEnvironment,
    codebook,
    separationReport,
    getTelemetry: () => ({
      channelCount,
      maxGlitches: configuration.maxGlitches,
      recoveryMode,
      totalObservations,
      totalChannelGlitchesInjected,
      decodedObservations,
      exactRecoveries,
      corruptedOutputsEmitted,
      ambiguousFailures,
      outOfRadiusFailures,
    }),
    resetTelemetry: () => {
      readoutStep = 0n
      totalObservations = 0n
      totalChannelGlitchesInjected = 0n
      decodedObservations = 0n
      exactRecoveries = 0n
      corruptedOutputsEmitted = 0n
      ambiguousFailures = 0n
      outOfRadiusFailures = 0n
    },
  }
}
