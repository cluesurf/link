/**
 * Autonomous Raw-Stream Feature & Fact Discovery (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime companion to
 * `code/proof/Link/RawStreamFactDiscovery.lean`
 * (`Link.relevant_feature_projection_is_exact_sound_quotient`).
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 * All domain counts, costs, bitmasks, and compression ratios use exact `bigint` arithmetic.
 *
 * Scale-Invariant Problem -> Solution Architecture:
 * - Raw-stream feature discovery is formulated directly as a standard meta-level
 *   `DetProblem<bigint, number>` (`buildFeatureDiscoveryProblem`):
 *     * State: `bigint` bitmask selecting active channels of the raw integer stream.
 *     * Current state: `0n` (empty mask, zero channels selected).
 *     * Actions: channel index `j` in `0 .. channelCount - 1`, activating inactive channel `j`
 *       at exact unit cost `1n`.
 *     * Desired state: contradiction-free sufficient mask (`countMaskContradictions === 0n`)
 *       preserving goal labels, step costs, and projected transition determinism across all
 *       observed samples.
 * - Because the meta-problem is an ordinary `DetProblem`, one single generic `DetProblem`
 *   solver (`universalBfsSolver` / `solveUniversalProblem`) discovers which raw facts matter
 *   without special-case feature-discovery solver logic, while `discoverRelevantChannels`
 *   provides polynomial-time backward causal sensitivity closure mirroring Lean's
 *   `HasSensitivityWitness` and `discoverMaskFromPairs`.
 *
 * Scope & Limitations Disclosure:
 * - Noise-free deterministic dynamics: assumes strictly noise-free deterministic transitions
 *   and deterministic goal labels (no stochastic observation noise or non-deterministic dynamics).
 * - Finite discrete integer channels: operates over fixed-width integer observation vectors
 *   (`RawIntegerObservation = readonly bigint[]` of width `channelCount`), not continuous
 *   real-valued or infinite-channel sensor streams.
 * - Axis-aligned channel masks only: discovers subsets of raw discrete observation channels
 *   and projects them into generic `ConceptSlots` (`slot_0`, `slot_1`, ...) for downstream
 *   autonomous subgoal discovery (`discoverSlotUnlockSubgoals`); does not synthesize
 *   non-axis-aligned latent features (linear combinations, polynomial invariants, or
 *   nonlinear coordinate rotations).
 * - Defined/total sample model: `RawTransitionSample` records defined deterministic transitions
 *   (excluding `none`/undefined actions).
 * - Compression ratio accounting: `compressionRatioNumerator` is the exact integer Cartesian
 *   product of observed per-channel domain cardinalities over dropped distractor channels
 *   (`∏_{j ∉ R} |D_j|`).
 * - Single-channel sensitivity coverage: `discoverRelevantChannels` relies on observed
 *   single-channel contrasts (Hamming-1 differences) for exact zero-false-positive soundness;
 *   unobserved channels or channels locked strictly behind unobserved multi-bit couplings
 *   require active probes or sufficient observational diversity.
 */

import type { ConceptSlots } from './concept-universe'
import type { DetProblem } from './intelligence-foundation'

export type RawIntegerObservation = readonly bigint[]

export interface RawTransitionSample {
  readonly before: RawIntegerObservation
  readonly action: string
  readonly after: RawIntegerObservation
  readonly goalBefore: boolean
  readonly goalAfter: boolean
  readonly cost: bigint
}

export interface FeatureDiscoveryResult {
  readonly relevantChannels: readonly number[]
  readonly distractorChannels: readonly number[]
  readonly channelCount: number
  readonly compressionRatioNumerator: bigint
  readonly sensitivityWitnessCount: bigint
}

export interface FeatureDiscoveryProblemHandle {
  readonly problem: DetProblem<bigint, number>
  readonly actions: readonly number[]
  readonly channelCount: number
  readonly decodeMask: (maskBits: bigint) => readonly number[]
  readonly encodeMask: (channels: readonly number[]) => bigint
  readonly countContradictions: (maskBits: bigint) => bigint
}

export interface RawDistractorStreamWorld {
  readonly channelCount: number
  readonly causalDepth: bigint
  readonly distractorCount: bigint
  readonly causalChannelOrder: readonly number[]
  readonly distractorChannelIndices: readonly number[]
  readonly initialState: RawIntegerObservation
  readonly actions: readonly string[]
  readonly isGoal: (state: RawIntegerObservation) => boolean
  readonly step: (
    state: RawIntegerObservation,
    action: string,
  ) => { readonly nextState: RawIntegerObservation; readonly cost: bigint }
  readonly collectDiagnosticSamples: () => readonly RawTransitionSample[]
}

function assertValidChannelCount(channelCount: number): void {
  if (!Number.isInteger(channelCount) || channelCount < 1) {
    throw new RangeError(`channelCount must be a positive integer (got ${String(channelCount)})`)
  }
}

function assertValidObservation(
  observation: RawIntegerObservation,
  channelCount: number,
  label: string,
): void {
  if (observation.length !== channelCount) {
    throw new RangeError(
      `${label} length ${observation.length.toString()} does not match channelCount ${channelCount.toString()}`,
    )
  }
}

function validateSamples(
  samples: readonly RawTransitionSample[],
  channelCount: number,
): void {
  assertValidChannelCount(channelCount)
  if (samples.length === 0) {
    throw new RangeError('samples must be a non-empty array of raw transition observations')
  }
  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    assertValidObservation(sample.before, channelCount, `samples[${index.toString()}].before`)
    assertValidObservation(sample.after, channelCount, `samples[${index.toString()}].after`)
    if (sample.action.length === 0) {
      throw new RangeError(`samples[${index.toString()}].action must be non-empty`)
    }
    if (sample.cost < 0n) {
      throw new RangeError(
        `samples[${index.toString()}].cost must be non-negative (got ${sample.cost.toString()})`,
      )
    }
  }
}

function encodeFullVectorKey(vector: RawIntegerObservation): string {
  const parts: string[] = []
  for (let index = 0; index < vector.length; index += 1) {
    parts.push(vector[index]!.toString())
  }
  return parts.join(',')
}

function encodeMaskedVectorKey(
  vector: RawIntegerObservation,
  activeChannels: readonly number[],
): string {
  if (activeChannels.length === 0) {
    return ''
  }
  const parts: string[] = []
  for (let index = 0; index < activeChannels.length; index += 1) {
    parts.push(vector[activeChannels[index]!]!.toString())
  }
  return parts.join(',')
}

/** Decode a `bigint` channel bitmask into sorted active channel indices. */
export function decodeChannelMask(maskBits: bigint, channelCount: number): readonly number[] {
  assertValidChannelCount(channelCount)
  const upperMaskBound = 1n << BigInt(channelCount)
  if (maskBits < 0n || maskBits >= upperMaskBound) {
    throw new RangeError(
      `maskBits must be in [0, ${upperMaskBound.toString()}) for channelCount=${channelCount.toString()} (got ${maskBits.toString()})`,
    )
  }
  const channels: number[] = []
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    if (((maskBits >> BigInt(channelIndex)) & 1n) === 1n) {
      channels.push(channelIndex)
    }
  }
  return channels
}

/** Encode a list of channel indices into its canonical `bigint` bitmask. */
export function encodeChannelMask(
  channels: readonly number[],
  channelCount: number,
): bigint {
  assertValidChannelCount(channelCount)
  let maskBits = 0n
  for (let index = 0; index < channels.length; index += 1) {
    const channelIndex = channels[index]!
    if (!Number.isInteger(channelIndex) || channelIndex < 0 || channelIndex >= channelCount) {
      throw new RangeError(
        `channel index ${String(channelIndex)} out of bounds [0, ${channelCount.toString()})`,
      )
    }
    maskBits |= 1n << BigInt(channelIndex)
  }
  return maskBits
}

/**
 * Count exact observed goal, cost, goal-after, and projected-transition contradictions
 * incurred when retaining only `maskOrChannels` across `samples`.
 *
 * A return value of `0n` proves the mask is observationally sufficient (contradiction-free)
 * over the entire sample table.
 */
export function countMaskContradictions(
  samples: readonly RawTransitionSample[],
  channelCount: number,
  maskOrChannels: bigint | readonly number[],
): bigint {
  validateSamples(samples, channelCount)
  const activeChannels =
    typeof maskOrChannels === 'bigint'
      ? decodeChannelMask(maskOrChannels, channelCount)
      : decodeChannelMask(encodeChannelMask(maskOrChannels, channelCount), channelCount)

  let contradictions = 0n

  // 1. Goal-label consistency across all observed before/after states.
  const goalByProjectedState = new Map<string, boolean>()
  const inspectStateGoal = (vector: RawIntegerObservation, goal: boolean): void => {
    const projectedKey = encodeMaskedVectorKey(vector, activeChannels)
    const existingGoal = goalByProjectedState.get(projectedKey)
    if (existingGoal === undefined) {
      goalByProjectedState.set(projectedKey, goal)
    } else if (existingGoal !== goal) {
      contradictions += 1n
    }
  }

  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    inspectStateGoal(sample.before, sample.goalBefore)
    inspectStateGoal(sample.after, sample.goalAfter)
  }

  // 2. Action-conditioned cost, goalAfter, and projected successor consistency.
  const signatureByActionAndBefore = new Map<string, string>()
  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    const projectedBefore = encodeMaskedVectorKey(sample.before, activeChannels)
    const projectedAfter = encodeMaskedVectorKey(sample.after, activeChannels)
    const transitionKey = `${sample.action.length.toString()}:${sample.action}|${projectedBefore}`
    const outcomeSignature = `${sample.cost.toString()}|${sample.goalAfter ? '1' : '0'}|${projectedAfter}`
    const existingOutcome = signatureByActionAndBefore.get(transitionKey)
    if (existingOutcome === undefined) {
      signatureByActionAndBefore.set(transitionKey, outcomeSignature)
    } else if (existingOutcome !== outcomeSignature) {
      contradictions += 1n
    }
  }

  return contradictions
}

/**
 * Formulate raw-stream feature discovery as a standard scale-invariant `DetProblem<bigint, number>`:
 * - `current`: `0n` (empty channel mask),
 * - `graph.next(maskBits, channelIndex)`: adds inactive channel `channelIndex` to `maskBits`,
 * - `graph.cost`: `1n` per added channel,
 * - `desired(maskBits)`: `true` iff `countMaskContradictions(samples, channelCount, maskBits) === 0n`.
 *
 * Any generic `DetProblem` solver can solve this handle directly with zero special-case
 * feature-discovery solver logic, discovering a minimum-cardinality contradiction-free mask.
 */
export function buildFeatureDiscoveryProblem(
  samples: readonly RawTransitionSample[],
  channelCount: number,
): FeatureDiscoveryProblemHandle {
  validateSamples(samples, channelCount)

  const actions: number[] = []
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    actions.push(channelIndex)
  }

  const countContradictions = (maskBits: bigint): bigint =>
    countMaskContradictions(samples, channelCount, maskBits)

  const upperMaskBound = 1n << BigInt(channelCount)
  const problem: DetProblem<bigint, number> = {
    current: 0n,
    graph: {
      next: (maskBits, channelIndex) => {
        if (maskBits < 0n || maskBits >= upperMaskBound) {
          return undefined
        }
        if (!Number.isInteger(channelIndex) || channelIndex < 0 || channelIndex >= channelCount) {
          return undefined
        }
        const channelBit = 1n << BigInt(channelIndex)
        if ((maskBits & channelBit) !== 0n) {
          return undefined
        }
        return maskBits | channelBit
      },
      cost: () => 1n,
    },
    desired: (maskBits) => countContradictions(maskBits) === 0n,
  }

  return {
    problem,
    actions,
    channelCount,
    decodeMask: (maskBits) => decodeChannelMask(maskBits, channelCount),
    encodeMask: (channels) => encodeChannelMask(channels, channelCount),
    countContradictions,
  }
}

/** Return the unique differing channel index if `left` and `right` have Hamming distance 1, else -1. */
function findUniqueDifferingChannel(
  left: RawIntegerObservation,
  right: RawIntegerObservation,
): number {
  let differingChannel = -1
  for (let index = 0; index < left.length; index += 1) {
    if (left[index] !== right[index]) {
      if (differingChannel !== -1) {
        return -1
      }
      differingChannel = index
    }
  }
  return differingChannel
}

/**
 * Pure data-driven autonomous feature discovery from unlabeled raw integer streams.
 *
 * Mirrors `HasSensitivityWitness` and `discoverMaskFromPairs` in `RawStreamFactDiscovery.lean`:
 * - Phase A (Direct Sensitivity): marks every channel `j` witnessed by a Hamming-1 contrast
 *   changing `goal` (across observed states) or changing `cost` / `goalAfter` (across
 *   same-action transitions).
 * - Phase B (Causal Predecessor Fixed-Point Closure): iteratively marks every channel `j`
 *   witnessed by a Hamming-1 same-action transition contrast whose successors diverge on any
 *   already-discovered relevant channel `r`, continuing until zero new channels are added.
 */
export function discoverRelevantChannels(
  samples: readonly RawTransitionSample[],
  channelCount: number,
): FeatureDiscoveryResult {
  validateSamples(samples, channelCount)

  // Track exact observed domain cardinality per channel for honest state-collapse accounting.
  const distinctValuesByChannel: Array<Set<bigint>> = []
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    distinctValuesByChannel.push(new Set<bigint>())
  }

  // Deduplicate observed (vector, goal) entries cleanly in deterministic insertion order.
  interface UniqueStateGoal {
    readonly key: string
    readonly vector: RawIntegerObservation
    readonly goal: boolean
  }
  const uniqueStates: UniqueStateGoal[] = []
  const seenStateGoalKeys = new Set<string>()

  const recordObservedState = (vector: RawIntegerObservation, goal: boolean): void => {
    for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
      distinctValuesByChannel[channelIndex]!.add(vector[channelIndex]!)
    }
    const vectorKey = encodeFullVectorKey(vector)
    const stateGoalKey = `${vectorKey}|${goal ? '1' : '0'}`
    if (!seenStateGoalKeys.has(stateGoalKey)) {
      seenStateGoalKeys.add(stateGoalKey)
      uniqueStates.push({ key: vectorKey, vector, goal })
    }
  }

  // Group transitions by action name for deterministic same-action contrast inspection.
  const samplesByAction = new Map<string, RawTransitionSample[]>()
  for (let index = 0; index < samples.length; index += 1) {
    const sample = samples[index]!
    recordObservedState(sample.before, sample.goalBefore)
    recordObservedState(sample.after, sample.goalAfter)
    const bucket = samplesByAction.get(sample.action)
    if (bucket === undefined) {
      samplesByAction.set(sample.action, [sample])
    } else {
      bucket.push(sample)
    }
  }

  const relevantSet = new Set<number>()
  const witnessKeys = new Set<string>()

  // Phase A1: Direct Goal Sensitivity over minimal Hamming-1 contrasting state pairs.
  for (let leftIndex = 0; leftIndex < uniqueStates.length; leftIndex += 1) {
    const leftState = uniqueStates[leftIndex]!
    for (let rightIndex = leftIndex + 1; rightIndex < uniqueStates.length; rightIndex += 1) {
      const rightState = uniqueStates[rightIndex]!
      if (leftState.goal === rightState.goal) {
        continue
      }
      const differingChannel = findUniqueDifferingChannel(leftState.vector, rightState.vector)
      if (differingChannel !== -1) {
        relevantSet.add(differingChannel)
        witnessKeys.add(`goal|${differingChannel.toString()}|${leftState.key}|${rightState.key}`)
      }
    }
  }

  // Precompute all Hamming-1 same-action transition pairs once for Phase A2 and Phase B.
  interface HammingOneTransitionPair {
    readonly action: string
    readonly differingChannel: number
    readonly first: RawTransitionSample
    readonly second: RawTransitionSample
    readonly pairId: string
  }
  const hammingOnePairs: HammingOneTransitionPair[] = []
  const sortedActionNames = Array.from(samplesByAction.keys()).sort((left, right) =>
    left < right ? -1 : left > right ? 1 : 0,
  )

  for (let actionIndex = 0; actionIndex < sortedActionNames.length; actionIndex += 1) {
    const actionName = sortedActionNames[actionIndex]!
    const bucket = samplesByAction.get(actionName)!
    for (let leftIndex = 0; leftIndex < bucket.length; leftIndex += 1) {
      const first = bucket[leftIndex]!
      for (let rightIndex = leftIndex + 1; rightIndex < bucket.length; rightIndex += 1) {
        const second = bucket[rightIndex]!
        const differingChannel = findUniqueDifferingChannel(first.before, second.before)
        if (differingChannel !== -1) {
          const pairId = `${actionName}|${leftIndex.toString()}|${rightIndex.toString()}`
          hammingOnePairs.push({
            action: actionName,
            differingChannel,
            first,
            second,
            pairId,
          })
          // Phase A2: Direct cost or post-transition goal sensitivity.
          if (first.cost !== second.cost) {
            relevantSet.add(differingChannel)
            witnessKeys.add(`cost|${differingChannel.toString()}|${pairId}`)
          }
          if (first.goalAfter !== second.goalAfter) {
            relevantSet.add(differingChannel)
            witnessKeys.add(`goal_after|${differingChannel.toString()}|${pairId}`)
          }
        }
      }
    }
  }

  // Phase B: Causal Predecessor Fixed-Point Closure until zero new channels are added.
  let addedChannelInPass = true
  while (addedChannelInPass) {
    addedChannelInPass = false
    const currentRelevant = Array.from(relevantSet).sort((left, right) => left - right)
    for (let pairIndex = 0; pairIndex < hammingOnePairs.length; pairIndex += 1) {
      const pair = hammingOnePairs[pairIndex]!
      for (let relIndex = 0; relIndex < currentRelevant.length; relIndex += 1) {
        const targetRelevantChannel = currentRelevant[relIndex]!
        if (pair.first.after[targetRelevantChannel] !== pair.second.after[targetRelevantChannel]) {
          witnessKeys.add(
            `causal|${pair.differingChannel.toString()}->${targetRelevantChannel.toString()}|${pair.pairId}`,
          )
          if (!relevantSet.has(pair.differingChannel)) {
            relevantSet.add(pair.differingChannel)
            addedChannelInPass = true
          }
        }
      }
    }
  }

  const relevantChannels: number[] = []
  const distractorChannels: number[] = []
  let compressionRatioNumerator = 1n

  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    if (relevantSet.has(channelIndex)) {
      relevantChannels.push(channelIndex)
    } else {
      distractorChannels.push(channelIndex)
      const observedCardinality = BigInt(distinctValuesByChannel[channelIndex]!.size)
      compressionRatioNumerator *= observedCardinality > 0n ? observedCardinality : 1n
    }
  }

  return {
    relevantChannels,
    distractorChannels,
    channelCount,
    compressionRatioNumerator,
    sensitivityWitnessCount: BigInt(witnessKeys.size),
  }
}

/**
 * Deterministically project a raw integer observation onto discovered relevant channels,
 * emitting anonymous `ConceptSlots` (`slot_0`, `slot_1`, ...) ready to plug straight into
 * `discoverSlotUnlockSubgoals` with zero hand-named domain slots.
 */
export function projectRawToConceptSlots(
  raw: RawIntegerObservation,
  relevantChannels: readonly number[],
): ConceptSlots {
  const slots: Record<string, string> = {}
  for (let slotIndex = 0; slotIndex < relevantChannels.length; slotIndex += 1) {
    const channelIndex = relevantChannels[slotIndex]!
    if (!Number.isInteger(channelIndex) || channelIndex < 0 || channelIndex >= raw.length) {
      throw new RangeError(
        `relevantChannels[${slotIndex.toString()}]=${String(channelIndex)} out of bounds [0, ${raw.length.toString()})`,
      )
    }
    slots[`slot_${slotIndex.toString()}`] = raw[channelIndex]!.toString()
  }
  return slots
}

/**
 * Construct a raw `(causalDepth + distractorCount)`-channel integer stream world where:
 * - `causalDepth` hidden channels (placed at non-contiguous, out-of-order raw indices)
 *   implement a monotone sequential unlock chain (`unlock_0` -> ... -> `unlock_{k-1}`),
 *   with `isGoal` checking ONLY the final causal channel;
 * - `distractorCount` distractor channels cycle deterministically `(value + 1n) % 2n`
 *   on every action as pure high-activity noise.
 */
export function createRawDistractorStreamWorld(
  causalDepth: bigint,
  distractorCount: bigint,
): RawDistractorStreamWorld {
  if (causalDepth < 1n) {
    throw new RangeError(`causalDepth must be >= 1 (got ${causalDepth.toString()})`)
  }
  if (distractorCount < 0n) {
    throw new RangeError(`distractorCount must be >= 0 (got ${distractorCount.toString()})`)
  }
  const totalChannelsBig = causalDepth + distractorCount
  if (totalChannelsBig > 64n) {
    throw new RangeError(
      `causalDepth + distractorCount must be <= 64 to stay bounded (got ${totalChannelsBig.toString()})`,
    )
  }

  const channelCount = Number(totalChannelsBig)
  const depthCount = Number(causalDepth)

  // Place causal stages at deterministic non-contiguous, non-monotonic raw channel indices.
  const usedIndices = new Set<number>()
  const causalChannelOrder: number[] = []
  for (let stage = 0; stage < depthCount; stage += 1) {
    let candidate = (stage * 7 + 3) % channelCount
    while (usedIndices.has(candidate)) {
      candidate = (candidate + 1) % channelCount
    }
    usedIndices.add(candidate)
    causalChannelOrder.push(candidate)
  }

  const distractorChannelIndices: number[] = []
  for (let channelIndex = 0; channelIndex < channelCount; channelIndex += 1) {
    if (!usedIndices.has(channelIndex)) {
      distractorChannelIndices.push(channelIndex)
    }
  }

  const actions: string[] = []
  const stageByAction = new Map<string, number>()
  for (let stage = 0; stage < depthCount; stage += 1) {
    const actionName = `unlock_${stage.toString()}`
    actions.push(actionName)
    stageByAction.set(actionName, stage)
  }
  actions.push('wait')

  const initialState: readonly bigint[] = Array.from({ length: channelCount }, () => 0n)
  const finalCausalChannel = causalChannelOrder[depthCount - 1]!

  const isGoal = (state: RawIntegerObservation): boolean => {
    assertValidObservation(state, channelCount, 'state')
    return state[finalCausalChannel] === 1n
  }

  const step = (
    state: RawIntegerObservation,
    action: string,
  ): { readonly nextState: RawIntegerObservation; readonly cost: bigint } => {
    assertValidObservation(state, channelCount, 'state')
    if (action !== 'wait' && !stageByAction.has(action)) {
      throw new RangeError(`Unknown raw-stream action '${action}'`)
    }
    const next = state.slice()

    // Every distractor channel cycles deterministically on every step.
    for (let index = 0; index < distractorChannelIndices.length; index += 1) {
      const distractorChannel = distractorChannelIndices[index]!
      next[distractorChannel] = (state[distractorChannel]! + 1n) % 2n
    }

    const stage = stageByAction.get(action)
    if (stage !== undefined) {
      let prerequisitesMet = true
      for (let priorStage = 0; priorStage < stage; priorStage += 1) {
        if (state[causalChannelOrder[priorStage]!] !== 1n) {
          prerequisitesMet = false
          break
        }
      }
      if (prerequisitesMet) {
        next[causalChannelOrder[stage]!] = 1n
      }
    }

    return { nextState: next, cost: 1n }
  }

  const makeSample = (before: RawIntegerObservation, action: string): RawTransitionSample => {
    const outcome = step(before, action)
    return {
      before,
      action,
      after: outcome.nextState,
      goalBefore: isGoal(before),
      goalAfter: isGoal(outcome.nextState),
      cost: outcome.cost,
    }
  }

  const collectDiagnosticSamples = (): readonly RawTransitionSample[] => {
    const samples: RawTransitionSample[] = []

    // 1. Natural forward rollout unlocking stage 0 -> ... -> depthCount - 1, paired with `wait`
    //    at each milestone prefix so the goal channel receives a natural Hamming-1 contrast at
    //    matching distractor phase.
    let current = initialState
    for (let stage = 0; stage < depthCount; stage += 1) {
      samples.push(makeSample(current, 'wait'))
      const unlockSample = makeSample(current, `unlock_${stage.toString()}`)
      samples.push(unlockSample)
      current = unlockSample.after
    }
    samples.push(makeSample(current, 'wait'))

    // 2. Single-channel causal predecessor contrasts around each unlock stage `stage >= 1`:
    //    compare state with `stage - 1` unlocked vs locked (all other channels identical) under
    //    `unlock_{stage}`. Note that unlocking `stage` only succeeds when ALL prior stages are 1,
    //    so projected transitions remain strictly monotone and prerequisite-faithful.
    for (let stage = 1; stage < depthCount; stage += 1) {
      const withPrerequisites = initialState.slice()
      for (let priorStage = 0; priorStage < stage; priorStage += 1) {
        withPrerequisites[causalChannelOrder[priorStage]!] = 1n
      }
      const missingImmediatePrerequisite = withPrerequisites.slice()
      missingImmediatePrerequisite[causalChannelOrder[stage - 1]!] = 0n

      const actionName = `unlock_${stage.toString()}`
      samples.push(makeSample(withPrerequisites, actionName))
      samples.push(makeSample(missingImmediatePrerequisite, actionName))
    }

    // 3. Single-channel distractor contrasts (bit = 0 vs 1 for every distractor channel),
    //    exercising both values of every distractor and demonstrating zero causal/goal impact.
    for (let index = 0; index < distractorChannelIndices.length; index += 1) {
      const distractorChannel = distractorChannelIndices[index]!
      const toggled = initialState.slice()
      toggled[distractorChannel] = 1n
      samples.push(makeSample(toggled, 'wait'))
      samples.push(makeSample(toggled, 'unlock_0'))
    }

    return samples
  }

  return {
    channelCount,
    causalDepth,
    distractorCount,
    causalChannelOrder,
    distractorChannelIndices,
    initialState,
    actions,
    isGoal,
    step,
    collectDiagnosticSamples,
  }
}
