/**
 * Verification Lab: Autonomous Raw-Stream Feature & Fact Discovery
 *
 * Pure-discrete, 100% deterministic verification suite mirroring
 * `code/proof/Link/RawStreamFactDiscovery.lean`
 * (`Link.relevant_feature_projection_is_exact_sound_quotient`):
 * - Scale-invariant meta-level `DetProblem` (`buildFeatureDiscoveryProblem`) solved by ONE
 *   generic BFS solver with zero special-case feature logic, dual-method cross-checked
 *   against `discoverRelevantChannels` backward sensitivity closure;
 * - Constructive object-level quotient lifting verified directly on concrete raw streams;
 * - End-to-end zero-hand-named-slots + zero-hand-named-subgoals pipeline connecting a
 *   12-channel raw integer stream (3 hidden causal channels + 9 cycling distractors, 512x
 *   Boolean collapse) directly into `discoverSlotUnlockSubgoals`;
 * - 3-channel XOR parity non-marginal interaction witness (exact 50/50 single-bit marginals);
 * - Paired negative controls (single-channel drop refutations, all-distractor unsolvable
 *   stream, strict `RangeError` input validation) and bit-identical two-run determinism.
 *
 * Zero floats, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 */

import {
  type SlotTransitionRecord,
  discoverSlotUnlockSubgoals,
} from '../../code/base/autonomous-subgoal'
import {
  type DetProblem,
  executeActions,
  hasProblemGap,
} from '../../code/base/intelligence-foundation'
import {
  type RawIntegerObservation,
  type RawTransitionSample,
  buildFeatureDiscoveryProblem,
  countMaskContradictions,
  createRawDistractorStreamWorld,
  decodeChannelMask,
  discoverRelevantChannels,
  encodeChannelMask,
  projectRawToConceptSlots,
} from '../../code/base/raw-stream-discovery'

let assertionCount = 0

function assert(condition: boolean, message: string): void {
  assertionCount += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrowsRangeError(callback: () => void, label: string): void {
  assertionCount += 1
  let threwRangeError = false
  try {
    callback()
  } catch (error) {
    if (error instanceof RangeError) {
      threwRangeError = true
    } else {
      throw new Error(`Expected RangeError for ${label}, but caught ${String(error)}`)
    }
  }
  if (!threwRangeError) {
    throw new Error(`Expected RangeError for ${label}, but no error was thrown`)
  }
}

function serializeDigestValue(value: unknown): string {
  if (typeof value === 'bigint') {
    return `${value.toString()}n`
  }
  if (Array.isArray(value)) {
    return `[${value.map(serializeDigestValue).join(',')}]`
  }
  if (value !== null && typeof value === 'object') {
    const entries = Object.entries(value as Record<string, unknown>).sort(([left], [right]) =>
      left < right ? -1 : left > right ? 1 : 0,
    )
    return `{${entries.map(([key, item]) => `${key}:${serializeDigestValue(item)}`).join(',')}}`
  }
  return JSON.stringify(value)
}

interface GenericBfsSolution<S, A> {
  readonly solved: boolean
  readonly actions: readonly A[]
  readonly target?: S
  readonly expansions: bigint
}

/**
 * Single completely generic visited-set BFS solver over ANY `DetProblem<S, A>` with zero
 * domain-specific feature-discovery or planning logic. Demonstrates scale invariance: the
 * exact same solver solves both meta-level mask discovery (`buildFeatureDiscoveryProblem`)
 * and object-level projected world traversal.
 */
function solveGenericDetProblem<S, A>(
  problem: DetProblem<S, A>,
  actions: readonly A[],
  encodeState: (state: S) => string,
  expansionLimit: bigint,
): GenericBfsSolution<S, A> {
  if (problem.desired(problem.current)) {
    return { solved: true, actions: [], target: problem.current, expansions: 0n }
  }
  const visited = new Set<string>([encodeState(problem.current)])
  const queue: Array<readonly [S, readonly A[]]> = [[problem.current, []]]
  let head = 0
  let expansions = 0n

  while (head < queue.length && expansions < expansionLimit) {
    const [state, path] = queue[head]!
    head += 1
    expansions += 1n

    for (let actionIndex = 0; actionIndex < actions.length; actionIndex += 1) {
      const action = actions[actionIndex]!
      const nextState = problem.graph.next(state, action)
      if (nextState === undefined) {
        continue
      }
      const nextKey = encodeState(nextState)
      if (visited.has(nextKey)) {
        continue
      }
      visited.add(nextKey)
      const nextPath = [...path, action]
      if (problem.desired(nextState)) {
        return {
          solved: true,
          actions: nextPath,
          target: nextState,
          expansions,
        }
      }
      queue.push([nextState, nextPath])
    }
  }

  return { solved: false, actions: [], expansions }
}

function encodeRawVector(vector: RawIntegerObservation): string {
  const parts: string[] = []
  for (let index = 0; index < vector.length; index += 1) {
    parts.push(vector[index]!.toString())
  }
  return parts.join(',')
}

/* ============================================================================
 * 1. Part 4 Mirror: 3-Channel XOR Parity World (50/50 Marginals Negative Control)
 * ========================================================================== */

function verifyXorParityInteractionWitness(): readonly string[] {
  const trace: string[] = []
  const xorGoal = (vector: RawIntegerObservation): boolean =>
    vector[0]! % 2n !== vector[1]! % 2n

  // Verify exact 50/50 single-bit marginals over all 4 combinations of (b0, b1).
  const gridStates: readonly RawIntegerObservation[] = [
    [0n, 0n, 0n],
    [0n, 1n, 0n],
    [1n, 0n, 0n],
    [1n, 1n, 0n],
  ]
  for (let channel = 0; channel < 2; channel += 1) {
    for (const bitValue of [0n, 1n]) {
      let totalWithBit = 0n
      let goalWithBit = 0n
      for (let index = 0; index < gridStates.length; index += 1) {
        const state = gridStates[index]!
        if (state[channel] === bitValue) {
          totalWithBit += 1n
          if (xorGoal(state)) {
            goalWithBit += 1n
          }
        }
      }
      assert(
        totalWithBit === 2n && goalWithBit === 1n,
        `XOR marginal for channel ${channel.toString()}=${bitValue.toString()} is exact 1/2 (50/50)`,
      )
    }
  }

  // Build transitions across all 8 Boolean 3-channel states with distractor channel 2 cycling.
  const xorSamples: RawTransitionSample[] = []
  for (const b0 of [0n, 1n]) {
    for (const b1 of [0n, 1n]) {
      for (const b2 of [0n, 1n]) {
        const before: RawIntegerObservation = [b0, b1, b2]
        const after: RawIntegerObservation = [b0, b1, (b2 + 1n) % 2n]
        xorSamples.push({
          before,
          action: 'tick',
          after,
          goalBefore: xorGoal(before),
          goalAfter: xorGoal(after),
          cost: 1n,
        })
      }
    }
  }

  // Method A: Direct sensitivity-pair discovery.
  const discovered = discoverRelevantChannels(xorSamples, 3)
  assert(
    discovered.relevantChannels.length === 2 &&
      discovered.relevantChannels[0] === 0 &&
      discovered.relevantChannels[1] === 1,
    `XOR sensitivity discovery isolates exact [0, 1] (got [${discovered.relevantChannels.join(',')}])`,
  )
  assert(
    discovered.distractorChannels.length === 1 && discovered.distractorChannels[0] === 2,
    `XOR sensitivity discovery drops distractor [2] (got [${discovered.distractorChannels.join(',')}])`,
  )
  assert(
    discovered.compressionRatioNumerator === 2n,
    `XOR distractor collapse ratio equals 2n (got ${discovered.compressionRatioNumerator.toString()}n)`,
  )
  assert(
    discovered.sensitivityWitnessCount >= 2n,
    `XOR sensitivity witness count >= 2n (got ${discovered.sensitivityWitnessCount.toString()}n)`,
  )

  // Method B (Dual-Method Cross-Check): Generic DetProblem BFS on meta-level featureMaskProblem.
  const metaHandle = buildFeatureDiscoveryProblem(xorSamples, 3)
  assert(hasProblemGap(metaHandle.problem), 'XOR meta-problem starts with non-trivial gap at empty mask')
  for (let singleton = 0; singleton < 3; singleton += 1) {
    assert(
      !metaHandle.problem.desired(encodeChannelMask([singleton], 3)),
      `XOR singleton mask [${singleton.toString()}] fails consistency`,
    )
  }
  const metaSolution = solveGenericDetProblem(
    metaHandle.problem,
    metaHandle.actions,
    (maskBits) => maskBits.toString(),
    64n,
  )
  assert(metaSolution.solved && metaSolution.target !== undefined, 'generic BFS solves XOR meta-problem')
  const metaChannels = metaHandle.decodeMask(metaSolution.target!)
  assert(
    metaChannels.length === 2 && metaChannels[0] === 0 && metaChannels[1] === 1,
    `generic BFS on XOR meta-problem recovers exact [0, 1] (got [${metaChannels.join(',')}])`,
  )
  const metaExec = executeActions(metaHandle.problem, metaSolution.actions)
  assert(
    metaExec.valid && metaExec.reachedDesired && metaExec.length === 2n && metaExec.executionCost === 2n,
    'XOR meta-solution executes validly with exact length 2 and cost 2',
  )

  // Negative controls: dropping b0 or b1 breaks sufficiency (contradictions > 0).
  const fullContradictions = countMaskContradictions(xorSamples, 3, discovered.relevantChannels)
  const dropB0Contradictions = countMaskContradictions(xorSamples, 3, [1])
  const dropB1Contradictions = countMaskContradictions(xorSamples, 3, [0])
  assert(fullContradictions === 0n, 'XOR mask [0, 1] has zero contradictions')
  assert(dropB0Contradictions > 0n, 'dropping channel 0 on XOR creates contradictions > 0')
  assert(dropB1Contradictions > 0n, 'dropping channel 1 on XOR creates contradictions > 0')

  trace.push(
    `xor:relevant=[${discovered.relevantChannels.join(',')}],meta=[${metaChannels.join(',')}],ratio=${discovered.compressionRatioNumerator.toString()}n,drop0=${dropB0Contradictions.toString()}n,drop1=${dropB1Contradictions.toString()}n`,
  )
  return trace
}

/* ============================================================================
 * 2. Parts 1-3 Mirror & End-to-End Pipeline: 12-Channel Raw Stream ->
 *    Feature Discovery -> Generic Meta-Problem Cross-Check -> Quotient Lifting ->
 *    Zero-Hand-Named-Slots `discoverSlotUnlockSubgoals`
 * ========================================================================== */

function verifyEndToEndRawStreamPipeline(): readonly string[] {
  const trace: string[] = []

  // Primary 12-channel benchmark: 3 hidden causal unlock channels + 9 cycling distractors (512x).
  const world12 = createRawDistractorStreamWorld(3n, 9n)
  assert(world12.channelCount === 12, '12-channel raw stream world has exact width 12')
  assert(
    world12.causalChannelOrder.length === 3 && world12.distractorChannelIndices.length === 9,
    '12-channel world partitions into 3 causal and 9 distractor channels',
  )
  const expectedSortedCausal = [...world12.causalChannelOrder].sort((left, right) => left - right)
  assert(
    !(
      world12.causalChannelOrder[0] === 0 &&
      world12.causalChannelOrder[1] === 1 &&
      world12.causalChannelOrder[2] === 2
    ),
    'causal channels are placed at non-trivial raw indices (not [0, 1, 2])',
  )

  const rawSamples = world12.collectDiagnosticSamples()
  assert(rawSamples.length > 0, '12-channel world produces non-empty raw diagnostic samples')

  // Step 1 (Method A): Autonomous backward sensitivity closure (zero channel names supplied).
  const discovery = discoverRelevantChannels(rawSamples, world12.channelCount)
  assert(
    discovery.relevantChannels.length === 3,
    `discovered exact 3 causal channels out of 12 (got ${discovery.relevantChannels.length.toString()})`,
  )
  for (let index = 0; index < expectedSortedCausal.length; index += 1) {
    assert(
      discovery.relevantChannels[index] === expectedSortedCausal[index],
      `discovered channel ${index.toString()} matches hidden causal channel ${expectedSortedCausal[index]!.toString()}`,
    )
  }
  assert(
    discovery.distractorChannels.length === 9,
    `dropped all 9 cycling distractors (got ${discovery.distractorChannels.length.toString()})`,
  )
  assert(
    discovery.compressionRatioNumerator === 512n,
    `exact 512x Boolean state collapse (4096 -> 8, got ${discovery.compressionRatioNumerator.toString()}n)`,
  )
  assert(
    countMaskContradictions(rawSamples, 12, discovery.relevantChannels) === 0n,
    'discovered 3-channel mask has zero contradictions on all 12-channel samples',
  )

  // Step 2 (Method B Dual-Method Cross-Check): ONE generic BFS solver on buildFeatureDiscoveryProblem.
  const metaHandle12 = buildFeatureDiscoveryProblem(rawSamples, 12)
  assert(
    hasProblemGap(metaHandle12.problem),
    '12-channel meta-problem starts with non-trivial gap at empty mask 0n',
  )
  const metaSolution12 = solveGenericDetProblem(
    metaHandle12.problem,
    metaHandle12.actions,
    (maskBits) => maskBits.toString(),
    512n,
  )
  assert(
    metaSolution12.solved && metaSolution12.target !== undefined,
    'generic DetProblem BFS solves 12-channel meta-problem within 512 expansions',
  )
  const metaChannels12 = metaHandle12.decodeMask(metaSolution12.target!)
  assert(
    metaChannels12.length === discovery.relevantChannels.length &&
      metaChannels12.every((channel, index) => channel === discovery.relevantChannels[index]),
    `dual-method agreement: generic BFS [${metaChannels12.join(',')}] === sensitivity closure [${discovery.relevantChannels.join(',')}]`,
  )
  const metaExec12 = executeActions(metaHandle12.problem, metaSolution12.actions)
  assert(
    metaExec12.valid &&
      metaExec12.reachedDesired &&
      metaExec12.length === 3n &&
      metaExec12.executionCost === 3n,
    '12-channel meta-solution executes cleanly in exact 3 steps and cost 3',
  )

  // Step 3 (Part 1 Mirror): Solve object-level projected DetProblem with the EXACT SAME generic BFS
  // and lift directly to the concrete 12-channel raw world preserving actions, length, and cost.
  const projectVector = (raw: RawIntegerObservation): RawIntegerObservation => {
    const relevantSet = new Set<number>(discovery.relevantChannels)
    return raw.map((value, index) => (relevantSet.has(index) ? value : 0n))
  }
  const concreteProblem: DetProblem<RawIntegerObservation, string> = {
    current: world12.initialState,
    graph: {
      next: (state, action) => world12.step(state, action).nextState,
      cost: (state, action) => world12.step(state, action).cost,
    },
    desired: world12.isGoal,
  }
  const projectedProblem: DetProblem<RawIntegerObservation, string> = {
    current: projectVector(world12.initialState),
    graph: {
      next: (state, action) => projectVector(world12.step(projectVector(state), action).nextState),
      cost: (state, action) => world12.step(projectVector(state), action).cost,
    },
    desired: (state) => world12.isGoal(projectVector(state)),
  }
  const abstractSolution = solveGenericDetProblem(
    projectedProblem,
    world12.actions,
    encodeRawVector,
    32n,
  )
  assert(
    abstractSolution.solved && abstractSolution.actions.length === 3,
    `generic BFS solves 8-state projected problem in 3 actions (got ${abstractSolution.actions.join(',')})`,
  )
  const abstractExec = executeActions(projectedProblem, abstractSolution.actions)
  const liftedConcreteExec = executeActions(concreteProblem, abstractSolution.actions)
  assert(
    abstractExec.valid &&
      abstractExec.reachedDesired &&
      liftedConcreteExec.valid &&
      liftedConcreteExec.reachedDesired,
    'lifted quotient plan solves concrete 12-channel world directly',
  )
  assert(
    liftedConcreteExec.length === abstractExec.length &&
      liftedConcreteExec.executionCost === abstractExec.executionCost,
    `exact length (${liftedConcreteExec.length.toString()}) and cost (${liftedConcreteExec.executionCost.toString()}) preservation across quotient lift`,
  )

  // Step 4 (End-to-End Integration with `discoverSlotUnlockSubgoals`):
  // Project raw stream into anonymous `ConceptSlots` (`slot_0`, `slot_1`, `slot_2`) and extract
  // the exact 3-stage milestone chain with ZERO hand-named slots and ZERO hand-named subgoals!
  const projectedInitialSlots = projectRawToConceptSlots(
    world12.initialState,
    discovery.relevantChannels,
  )
  const projectedTransitions: SlotTransitionRecord[] = rawSamples.map((sample) => ({
    before: projectRawToConceptSlots(sample.before, discovery.relevantChannels),
    action: sample.action,
    after: projectRawToConceptSlots(sample.after, discovery.relevantChannels),
    cost: sample.cost,
  }))

  // Identify goal slot strictly from projected goal-vs-non-goal contrast (zero oracle channel names).
  const goalSlotCandidates: string[] = []
  for (let slotIndex = 0; slotIndex < discovery.relevantChannels.length; slotIndex += 1) {
    const slotName = `slot_${slotIndex.toString()}`
    let allGoalStatesEqualOne = true
    let allNonGoalStatesEqualZero = true
    for (let sampleIndex = 0; sampleIndex < rawSamples.length; sampleIndex += 1) {
      const sample = rawSamples[sampleIndex]!
      const afterSlots = projectedTransitions[sampleIndex]!.after
      if (sample.goalAfter) {
        if (afterSlots[slotName] !== '1') allGoalStatesEqualOne = false
      } else {
        if (afterSlots[slotName] !== '0') allNonGoalStatesEqualZero = false
      }
    }
    if (allGoalStatesEqualOne && allNonGoalStatesEqualZero) {
      goalSlotCandidates.push(slotName)
    }
  }
  assert(
    goalSlotCandidates.length === 1,
    `unique projected goal slot identified autonomously (got [${goalSlotCandidates.join(',')}])`,
  )
  const discoveredGoalSlot = goalSlotCandidates[0]!

  const subgoalDiscovery = discoverSlotUnlockSubgoals(
    projectedTransitions,
    projectedInitialSlots,
    discoveredGoalSlot,
    '1',
  )
  assert(
    subgoalDiscovery.status === 'discovered' && subgoalDiscovery.cycleSlots.length === 0,
    `discoverSlotUnlockSubgoals succeeds on projected anonymous slots (status=${subgoalDiscovery.status})`,
  )
  assert(
    subgoalDiscovery.milestones.length === 3,
    `autonomous pipeline extracts exact 3-stage milestone chain (got ${subgoalDiscovery.milestones.length.toString()})`,
  )

  // Map each discovered anonymous `slot_k` back to its underlying raw channel and verify exact causal order!
  const recoveredRawCausalOrder = subgoalDiscovery.milestones.map((milestone) => {
    const slotPosition = Number(milestone.slot.slice('slot_'.length))
    return discovery.relevantChannels[slotPosition]!
  })
  for (let stage = 0; stage < 3; stage += 1) {
    assert(
      recoveredRawCausalOrder[stage] === world12.causalChannelOrder[stage],
      `end-to-end recovered causal stage ${stage.toString()} equals hidden raw channel ${world12.causalChannelOrder[stage]!.toString()} (got ${recoveredRawCausalOrder[stage]!.toString()})`,
    )
  }
  assert(
    subgoalDiscovery.dependencies.length === 2,
    `exact 2 Hasse-reduced causal edges between the 3 projected milestones (got ${subgoalDiscovery.dependencies.length.toString()})`,
  )

  // Step 5 (Parameterized Exponential Scaling Cross-Check): verify (2, 4) and (4, 8).
  for (const [depth, distractors] of [
    [2n, 4n],
    [4n, 8n],
  ] as const) {
    const paramWorld = createRawDistractorStreamWorld(depth, distractors)
    const paramSamples = paramWorld.collectDiagnosticSamples()
    const paramResult = discoverRelevantChannels(paramSamples, paramWorld.channelCount)
    const expectedCollapse = 1n << distractors
    const expectedSorted = [...paramWorld.causalChannelOrder].sort((left, right) => left - right)
    assert(
      paramResult.relevantChannels.length === Number(depth) &&
        paramResult.relevantChannels.every((channel, index) => channel === expectedSorted[index]),
      `parameterized (${depth.toString()},${distractors.toString()}) recovers exact causal channels`,
    )
    assert(
      paramResult.compressionRatioNumerator === expectedCollapse,
      `parameterized (${depth.toString()},${distractors.toString()}) collapse ratio equals ${expectedCollapse.toString()}n`,
    )
    assert(
      countMaskContradictions(paramSamples, paramWorld.channelCount, paramResult.relevantChannels) ===
        0n,
      `parameterized (${depth.toString()},${distractors.toString()}) mask has 0 contradictions`,
    )
  }

  trace.push(
    `raw12:relevant=[${discovery.relevantChannels.join(',')}],meta=[${metaChannels12.join(',')}],metaExp=${metaSolution12.expansions.toString()}n,ratio=${discovery.compressionRatioNumerator.toString()}n,order=[${recoveredRawCausalOrder.join('->')}],liftCost=${liftedConcreteExec.executionCost.toString()}n`,
  )
  return trace
}

/* ============================================================================
 * 3. Paired Negative Controls: Drop-Minimality, All-Distractor Stream, Guards
 * ========================================================================== */

function verifyNegativeControlsAndGuards(): readonly string[] {
  const trace: string[] = []

  // Negative Control 1: Dropping ANY discovered relevant channel on 12-channel world breaks determinism.
  const world12 = createRawDistractorStreamWorld(3n, 9n)
  const samples12 = world12.collectDiagnosticSamples()
  const discovery12 = discoverRelevantChannels(samples12, 12)
  const dropContradictions: string[] = []

  for (let index = 0; index < discovery12.relevantChannels.length; index += 1) {
    const droppedChannel = discovery12.relevantChannels[index]!
    const reducedMask = discovery12.relevantChannels.filter((channel) => channel !== droppedChannel)
    const contradictions = countMaskContradictions(samples12, 12, reducedMask)
    assert(
      contradictions > 0n,
      `dropping relevant channel ${droppedChannel.toString()} must yield contradictions > 0 (got ${contradictions.toString()}n)`,
    )
    dropContradictions.push(`drop_${droppedChannel.toString()}=${contradictions.toString()}n`)
  }

  // Negative Control 2: All-distractor unsolvable stream (goal always false, uniform cost 1n).
  const unsolvableSamples: RawTransitionSample[] = []
  for (let tick = 0n; tick < 8n; tick += 1n) {
    const before: RawIntegerObservation = [
      tick % 2n,
      (tick >> 1n) % 2n,
      (tick >> 2n) % 2n,
      (tick + 1n) % 2n,
    ]
    const after: RawIntegerObservation = [
      (before[0]! + 1n) % 2n,
      (before[1]! + 1n) % 2n,
      (before[2]! + 1n) % 2n,
      (before[3]! + 1n) % 2n,
    ]
    unsolvableSamples.push({
      before,
      action: 'drift',
      after,
      goalBefore: false,
      goalAfter: false,
      cost: 1n,
    })
  }
  const unsolvableDiscovery = discoverRelevantChannels(unsolvableSamples, 4)
  assert(
    unsolvableDiscovery.relevantChannels.length === 0,
    `all-distractor unsolvable stream returns relevantChannels=[] (got [${unsolvableDiscovery.relevantChannels.join(',')}])`,
  )
  assert(
    unsolvableDiscovery.distractorChannels.length === 4,
    'all-distractor unsolvable stream marks all 4 channels as distractors',
  )
  assert(
    unsolvableDiscovery.sensitivityWitnessCount === 0n,
    'all-distractor unsolvable stream has 0 sensitivity witnesses',
  )
  assert(
    unsolvableDiscovery.compressionRatioNumerator === 16n,
    `all-distractor 4-bit stream collapses 16x to trivial point (got ${unsolvableDiscovery.compressionRatioNumerator.toString()}n)`,
  )
  const unsolvableMeta = buildFeatureDiscoveryProblem(unsolvableSamples, 4)
  assert(
    !hasProblemGap(unsolvableMeta.problem) && unsolvableMeta.problem.desired(0n),
    'all-distractor meta-problem honestly accepts empty mask 0n in 0 steps',
  )

  // Negative Control 3: Strict RangeError input validation guards.
  assertThrowsRangeError(() => discoverRelevantChannels([], 3), 'empty samples')
  assertThrowsRangeError(
    () =>
      discoverRelevantChannels(
        [
          {
            before: [0n, 1n],
            action: 'step',
            after: [1n, 1n],
            goalBefore: false,
            goalAfter: true,
            cost: 1n,
          },
        ],
        0,
      ),
    'channelCount < 1',
  )
  assertThrowsRangeError(
    () =>
      discoverRelevantChannels(
        [
          {
            before: [0n, 1n],
            action: 'step',
            after: [1n, 1n, 0n],
            goalBefore: false,
            goalAfter: true,
            cost: 1n,
          },
        ],
        2,
      ),
    'mismatched after vector width',
  )
  assertThrowsRangeError(
    () =>
      discoverRelevantChannels(
        [
          {
            before: [0n],
            action: 'step',
            after: [1n, 1n],
            goalBefore: false,
            goalAfter: true,
            cost: 1n,
          },
        ],
        2,
      ),
    'mismatched before vector width',
  )
  assertThrowsRangeError(
    () =>
      discoverRelevantChannels(
        [
          {
            before: [0n, 1n],
            action: 'step',
            after: [1n, 1n],
            goalBefore: false,
            goalAfter: true,
            cost: -1n,
          },
        ],
        2,
      ),
    'negative transition cost',
  )
  assertThrowsRangeError(
    () =>
      discoverRelevantChannels(
        [
          {
            before: [0n, 1n],
            action: '',
            after: [1n, 1n],
            goalBefore: false,
            goalAfter: true,
            cost: 1n,
          },
        ],
        2,
      ),
    'empty action string',
  )
  assertThrowsRangeError(() => decodeChannelMask(-1n, 3), 'negative maskBits')
  assertThrowsRangeError(() => decodeChannelMask(8n, 3), 'high-bit overflow maskBits >= 2^channelCount')
  assertThrowsRangeError(() => encodeChannelMask([3], 3), 'out-of-bounds channel index')
  assert(
    unsolvableMeta.problem.graph.next(-2n, 0) === undefined,
    'negative maskBits rejected by featureMaskProblem graph.next',
  )
  assert(
    unsolvableMeta.problem.graph.next(16n, 0) === undefined,
    'high-bit overflow maskBits >= 2^channelCount rejected by featureMaskProblem graph.next',
  )
  const threeChannelMeta = buildFeatureDiscoveryProblem(
    [
      {
        before: [0n, 0n, 0n],
        action: 'noop',
        after: [0n, 0n, 0n],
        goalBefore: false,
        goalAfter: false,
        cost: 1n,
      },
    ],
    3,
  )
  assert(
    threeChannelMeta.problem.graph.next(-2n, 0) === undefined &&
      threeChannelMeta.problem.graph.next(8n, 0) === undefined,
    '3-channel meta-problem rejects negative (-2n) and overflow (8n) masks in graph.next',
  )
  assertThrowsRangeError(() => projectRawToConceptSlots([0n, 1n], [2]), 'projection out of bounds')
  assertThrowsRangeError(() => createRawDistractorStreamWorld(0n, 3n), 'causalDepth < 1')
  assertThrowsRangeError(() => createRawDistractorStreamWorld(2n, -1n), 'negative distractorCount')
  assertThrowsRangeError(() => createRawDistractorStreamWorld(40n, 30n), 'total channels > 64')

  trace.push(
    `neg_drops=[${dropContradictions.join(',')}]`,
    `unsolvable_relevant=[${unsolvableDiscovery.relevantChannels.join(',')}]`,
    `unsolvable_ratio=${unsolvableDiscovery.compressionRatioNumerator.toString()}n`,
  )
  return trace
}

/* ============================================================================
 * 4. Bit-Identical Two-Run Determinism & Parameter Disclosure
 * ========================================================================== */

function executeFullVerificationPass(): string {
  const xorTrace = verifyXorParityInteractionWitness()
  const pipelineTrace = verifyEndToEndRawStreamPipeline()
  const negativeTrace = verifyNegativeControlsAndGuards()
  return serializeDigestValue({
    xorTrace,
    pipelineTrace,
    negativeTrace,
  })
}

const firstRunDigest = executeFullVerificationPass()
const firstRunAssertions = assertionCount
const secondRunDigest = executeFullVerificationPass()
const secondRunAssertions = assertionCount - firstRunAssertions

assert(
  firstRunDigest === secondRunDigest,
  'two independent verification runs must produce bit-identical digests',
)
assert(
  firstRunAssertions === secondRunAssertions,
  'two independent verification runs must execute identical assertion counts',
)

console.log(
  `PASS raw-stream-discovery | assertions=${assertionCount} (per_run=${firstRunAssertions}) | determinism=bit_identical | k_continuous=0 | k_discrete=4 (channelCount,causalDepth,distractorCount,expansionLimit)`,
)
