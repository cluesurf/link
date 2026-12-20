/**
 * Deterministic Verification Lab: Noisy Sensor Recovery Without Probability or Floats
 *
 * Pure-discrete, 100% deterministic verification of `code/base/noisy-sensor-recovery.ts`
 * mirroring `Link.bounded_glitch_majority_sensor_recovery` (`code/proof/Link/NoisySensorRecovery.lean`):
 *
 * 1. Exact Hamming metric axioms, `2e + 1` triangle separation, exhaustive `<= e` recovery
 *    on `e = 1n` (`3`-channel repetition `d_H = 3` + `8`-bit 4-state Hadamard `d_H = 4`)
 *    and `e = 2n` (`5`-channel repetition `d_H = 5`) codebooks.
 * 2. Scale-invariant universal-solver equivalence: ONE generic breadth-first `DetProblem`
 *    solver running on `buildNoisyRecoveryProblem` (zero special-case error-correction logic)
 *    matches `decodeBoundedGlitchObservation` identically on every test case.
 * 3. Live integration with `createCraftBeaconConceptUniverse()` + `AdaptiveGeneralAgent`:
 *    under deterministic `<= e` sensor glitches on every observation,
 *    `createRedundantNoisyConceptWrapper` / `decodeBoundedGlitchObservation` achieves 100%
 *    episode solving with `0` false `shift_reset`s across regime 0 and recovers cleanly after
 *    a live `setBeaconRegime(1)`, while `SpohnGlitchShield` is separately verified directly
 *    against live `CraftBeacon` `(tower, ignite_primary)` transitions across transient glitches
 *    and the live `setBeaconRegime(1)` switch (`e + 1` consecutive mismatches).
 * 4. Paired fail-closed negative controls:
 *    - `e + 1` adversarial glitches break decoding (exact match to Theorem Part 4).
 *    - Under-separated codebooks (`d_H = 2e`) rejected by `verifyCodebookSeparation` and
 *      trigger `'ambiguous'` on exact midpoint corruption.
 *    - Unshielded baseline under the exact same `<= e` glitch stream triggers spurious
 *      `shift_reset`s and corrupted observations.
 *    - Strict `RangeError` input validation across all boundaries.
 * 5. Bit-identical two-run determinism and explicit `(k_continuous=0, k_discrete=...)` disclosure.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 */

import { AdaptiveGeneralAgent } from '../../code/base/adaptive-intelligence'
import {
  type ConceptSlots,
  createCraftBeaconConceptUniverse,
} from '../../code/base/concept-universe'
import { type DetProblem, executeActions } from '../../code/base/intelligence-foundation'
import {
  type ChannelRepairAction,
  type SensorCodebookEntry,
  type SensorGlitchInjection,
  SpohnGlitchShield,
  buildNoisyRecoveryProblem,
  buildRepetitionCodebook,
  classifyGlitchOrShift,
  collectReachableObservations,
  createRedundantNoisyConceptWrapper,
  decodeBoundedGlitchObservation,
  exactHammingDistance,
  verifyCodebookSeparation,
} from '../../code/base/noisy-sensor-recovery'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertRangeError(action: () => void, label: string): void {
  assertions += 1
  let caughtRangeError = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      caughtRangeError = true
    } else {
      throw new Error(`Expected RangeError for ${label}, got ${String(error)}`)
    }
  }
  if (!caughtRangeError) {
    throw new Error(`Expected RangeError for ${label}, but no error was thrown`)
  }
}

/**
 * Plain generic breadth-first `DetProblem` solver with ZERO error-correction logic:
 * explores shortest admissible action paths up to `maxDepth`, returning every goal state
 * found at the minimum depth `<= maxDepth` so uniqueness vs ambiguity is observable directly.
 */
function runGenericDepthBoundedBfs<S, A>(
  problem: DetProblem<S, A>,
  actions: readonly A[],
  encodeState: (state: S) => string,
  maxDepth: bigint,
): {
  readonly status: 'unique' | 'ambiguous' | 'unsolved'
  readonly actions?: readonly A[]
  readonly target?: S
  readonly depth?: bigint
  readonly executionCost?: bigint
} {
  interface FrontierNode {
    readonly state: S
    readonly path: readonly A[]
    readonly depth: bigint
  }

  const initialKey = encodeState(problem.current)
  if (problem.desired(problem.current)) {
    return {
      status: 'unique',
      actions: [],
      target: problem.current,
      depth: 0n,
      executionCost: 0n,
    }
  }

  const visitedDepth = new Map<string, bigint>([[initialKey, 0n]])
  const queue: FrontierNode[] = [{ state: problem.current, path: [], depth: 0n }]
  let foundDepth: bigint | undefined
  const foundTargets = new Map<string, { readonly state: S; readonly path: readonly A[] }>()

  while (queue.length > 0) {
    const current = queue.shift()!
    if (foundDepth !== undefined && current.depth >= foundDepth) {
      continue
    }
    if (current.depth >= maxDepth) {
      continue
    }
    const nextDepth = current.depth + 1n
    for (let actionIndex = 0; actionIndex < actions.length; actionIndex += 1) {
      const action = actions[actionIndex]!
      const nextState = problem.graph.next(current.state, action)
      if (nextState === undefined) {
        continue
      }
      const nextKey = encodeState(nextState)
      const priorDepth = visitedDepth.get(nextKey)
      if (priorDepth !== undefined && priorDepth <= nextDepth) {
        continue
      }
      visitedDepth.set(nextKey, nextDepth)
      const nextPath = [...current.path, action]

      if (problem.desired(nextState)) {
        if (foundDepth === undefined || nextDepth < foundDepth) {
          foundDepth = nextDepth
          foundTargets.clear()
          foundTargets.set(nextKey, { state: nextState, path: nextPath })
        } else if (nextDepth === foundDepth) {
          foundTargets.set(nextKey, { state: nextState, path: nextPath })
        }
      } else if (nextDepth < maxDepth) {
        queue.push({ state: nextState, path: nextPath, depth: nextDepth })
      }
    }
  }

  if (foundTargets.size === 0 || foundDepth === undefined) {
    return { status: 'unsolved' }
  }
  if (foundTargets.size >= 2) {
    return { status: 'ambiguous', depth: foundDepth }
  }
  const soleMatch = Array.from(foundTargets.values())[0]!
  const execution = executeActions(problem, soleMatch.path)
  return {
    status: 'unique',
    actions: soleMatch.path,
    target: soleMatch.state,
    depth: foundDepth,
    executionCost: execution.executionCost,
  }
}

/** Deterministically enumerate all subsets of channel indices of size `<= maxFlips`. */
function enumerateIndexSubsets(
  length: number,
  maxFlips: number,
): readonly (readonly number[])[] {
  const results: number[][] = [[]]
  if (maxFlips >= 1) {
    for (let first = 0; first < length; first += 1) {
      results.push([first])
    }
  }
  if (maxFlips >= 2) {
    for (let first = 0; first < length; first += 1) {
      for (let second = first + 1; second < length; second += 1) {
        results.push([first, second])
      }
    }
  }
  return results
}

function flipBinaryChannels(
  codeword: readonly string[],
  flipIndices: readonly number[],
): readonly string[] {
  const mutated = [...codeword]
  for (let index = 0; index < flipIndices.length; index += 1) {
    const channel = flipIndices[index]!
    mutated[channel] = mutated[channel] === '0' ? '1' : '0'
  }
  return mutated
}

function runVerificationPass(): string {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Exact Hamming Geometry, Separation & Universal-Solver Equivalence (e = 1, 2)
   * ======================================================================== */

  // 1a. e = 1n, 3-channel binary repetition codebook (d_H = 3 = 2*1 + 1)
  const repetitionE1: readonly SensorCodebookEntry<string>[] = [
    { stateKey: 'state_0', state: 'state_0', codeword: ['0', '0', '0'] },
    { stateKey: 'state_1', state: 'state_1', codeword: ['1', '1', '1'] },
  ]
  const sepRepE1 = verifyCodebookSeparation(repetitionE1, 1n)
  assert(sepRepE1.valid, '3-channel repetition codebook valid for e=1')
  assert(sepRepE1.requiredDistance === 3n, 'e=1 requires d_H >= 3')
  assert(sepRepE1.minimumPairwiseDistance === 3n, '3-channel repetition has d_H = 3')

  // Metric laws (symmetry, identity of indiscernibles, triangle inequality)
  const sampleVectors: readonly (readonly string[])[] = [
    ['0', '0', '0'],
    ['1', '0', '0'],
    ['1', '1', '0'],
    ['1', '1', '1'],
  ]
  for (let i = 0; i < sampleVectors.length; i += 1) {
    const a = sampleVectors[i]!
    assert(exactHammingDistance(a, a) === 0n, `hamming(v${i}, v${i}) = 0`)
    for (let j = 0; j < sampleVectors.length; j += 1) {
      const b = sampleVectors[j]!
      const dab = exactHammingDistance(a, b)
      const dba = exactHammingDistance(b, a)
      assert(dab === dba, `hamming symmetry (${i}, ${j})`)
      assert((dab === 0n) === (i === j), `identity of indiscernibles (${i}, ${j})`)
      for (let k = 0; k < sampleVectors.length; k += 1) {
        const c = sampleVectors[k]!
        const dac = exactHammingDistance(a, c)
        const dbc = exactHammingDistance(b, c)
        assert(dac <= dab + dbc, `triangle inequality (${i}, ${j}, ${k})`)
      }
    }
  }

  // Exhaustive <= 1 glitch recovery on 3-channel repetition + generic DetProblem BFS parity
  const subsets3E1 = enumerateIndexSubsets(3, 1)
  let repE1Recovered = 0n
  for (let entryIndex = 0; entryIndex < repetitionE1.length; entryIndex += 1) {
    const entry = repetitionE1[entryIndex]!
    for (let patternIndex = 0; patternIndex < subsets3E1.length; patternIndex += 1) {
      const pattern = subsets3E1[patternIndex]!
      const corrupted = flipBinaryChannels(entry.codeword, pattern)
      const decoded = decodeBoundedGlitchObservation(repetitionE1, corrupted, 1n)
      assert(decoded.status === 'decoded', `rep3 e=1 pattern ${patternIndex} decoded`)
      assert(decoded.stateKey === entry.stateKey, `rep3 e=1 recovers ${entry.stateKey}`)
      assert(decoded.faultCount === BigInt(pattern.length), `rep3 e=1 exact fault count`)

      // Exact triangle separation check against every other codeword
      for (let otherIndex = 0; otherIndex < repetitionE1.length; otherIndex += 1) {
        if (otherIndex !== entryIndex) {
          const otherDistance = exactHammingDistance(repetitionE1[otherIndex]!.codeword, corrupted)
          assert(otherDistance > 1n, `rep3 e=1 triangle separation > 1`)
        }
      }

      // Scale-invariant DetProblem check via generic BFS solver (zero special-case logic)
      const bundle = buildNoisyRecoveryProblem(repetitionE1, corrupted, 1n)
      const bfsResult = runGenericDepthBoundedBfs<readonly string[], ChannelRepairAction>(
        bundle.problem,
        bundle.actions,
        bundle.encodeState,
        1n,
      )
      assert(bfsResult.status === 'unique', `generic BFS uniquely solves rep3 e=1`)
      assert(bfsResult.target !== undefined, `generic BFS returned target`)
      const resolved = bundle.resolveCodewordState(bfsResult.target!)
      assert(resolved?.stateKey === entry.stateKey, `generic BFS matches decoder stateKey`)
      assert(bfsResult.executionCost === BigInt(pattern.length), `generic BFS exact cost`)
      repE1Recovered += 1n
    }
  }
  assert(repE1Recovered === 8n, 'all 8 <=1-glitch patterns on 3-channel repetition recovered')

  // 1b. e = 1n, 4-state 8-bit Hadamard codebook (d_H = 4 >= 3)
  const hadamardE1: readonly SensorCodebookEntry<string>[] = [
    { stateKey: 'H0', state: 'H0', codeword: ['0', '0', '0', '0', '0', '0', '0', '0'] },
    { stateKey: 'H1', state: 'H1', codeword: ['0', '1', '0', '1', '0', '1', '0', '1'] },
    { stateKey: 'H2', state: 'H2', codeword: ['0', '0', '1', '1', '0', '0', '1', '1'] },
    { stateKey: 'H3', state: 'H3', codeword: ['0', '1', '1', '0', '0', '1', '1', '0'] },
  ]
  const sepHadE1 = verifyCodebookSeparation(hadamardE1, 1n)
  assert(sepHadE1.valid, '8-bit Hadamard codebook valid for e=1')
  assert(sepHadE1.minimumPairwiseDistance === 4n, '8-bit Hadamard has d_H = 4')

  const subsets8E1 = enumerateIndexSubsets(8, 1)
  let hadE1Recovered = 0n
  for (let entryIndex = 0; entryIndex < hadamardE1.length; entryIndex += 1) {
    const entry = hadamardE1[entryIndex]!
    for (let patternIndex = 0; patternIndex < subsets8E1.length; patternIndex += 1) {
      const pattern = subsets8E1[patternIndex]!
      const corrupted = flipBinaryChannels(entry.codeword, pattern)
      const decoded = decodeBoundedGlitchObservation(hadamardE1, corrupted, 1n)
      assert(decoded.status === 'decoded' && decoded.stateKey === entry.stateKey, 'Hadamard e=1 decode')
      assert(decoded.faultCount === BigInt(pattern.length), 'Hadamard e=1 exact faultCount')

      const bundle = buildNoisyRecoveryProblem(hadamardE1, corrupted, 1n)
      const bfsResult = runGenericDepthBoundedBfs(
        bundle.problem,
        bundle.actions,
        bundle.encodeState,
        1n,
      )
      assert(bfsResult.status === 'unique', 'generic BFS uniquely solves Hadamard e=1')
      assert(
        bundle.resolveCodewordState(bfsResult.target!)?.stateKey === entry.stateKey,
        'generic BFS matches Hadamard e=1',
      )
      hadE1Recovered += 1n
    }
  }
  assert(hadE1Recovered === 36n, 'all 36 <=1-glitch patterns on 4-state Hadamard recovered')

  // 1c. e = 2n, 5-channel repetition codebook (d_H = 5 = 2*2 + 1)
  const repetitionE2 = buildRepetitionCodebook(['alpha', 'beta', 'gamma'], 2n)
  const sepRepE2 = verifyCodebookSeparation(repetitionE2, 2n)
  assert(sepRepE2.valid, '5-channel repetition codebook valid for e=2')
  assert(sepRepE2.requiredDistance === 5n, 'e=2 requires d_H >= 5')
  assert(sepRepE2.minimumPairwiseDistance === 5n, '5-channel repetition has d_H = 5')

  const subsets5E2 = enumerateIndexSubsets(5, 2)
  let repE2Recovered = 0n
  for (let entryIndex = 0; entryIndex < repetitionE2.length; entryIndex += 1) {
    const entry = repetitionE2[entryIndex]!
    const rivalSymbol = repetitionE2[(entryIndex + 1) % repetitionE2.length]!.state
    for (let patternIndex = 0; patternIndex < subsets5E2.length; patternIndex += 1) {
      const pattern = subsets5E2[patternIndex]!
      const corrupted = [...entry.codeword]
      for (let index = 0; index < pattern.length; index += 1) {
        corrupted[pattern[index]!] = rivalSymbol
      }
      const decoded = decodeBoundedGlitchObservation(repetitionE2, corrupted, 2n)
      assert(decoded.status === 'decoded' && decoded.stateKey === entry.stateKey, 'rep5 e=2 decode')
      assert(decoded.faultCount === BigInt(pattern.length), 'rep5 e=2 exact faultCount')

      // Verify generic BFS DetProblem parity on ALL 48 patterns (0, 1, and 2-fault cases)
      const bundle = buildNoisyRecoveryProblem(repetitionE2, corrupted, 2n)
      const bfsResult = runGenericDepthBoundedBfs(
        bundle.problem,
        bundle.actions,
        bundle.encodeState,
        2n,
      )
      assert(bfsResult.status === 'unique', 'generic BFS uniquely solves rep5 e=2')
      assert(bfsResult.actions !== undefined, 'generic BFS returned action sequence rep5 e=2')
      assert(bfsResult.actions!.length === pattern.length, 'generic BFS exact path length rep5 e=2')
      const executed = executeActions(bundle.problem, bfsResult.actions!)
      assert(executed.valid && executed.reachedDesired, 'executeActions confirms rep5 e=2 solution')
      assert(
        executed.reached !== undefined &&
          bundle.encodeState(executed.reached) === bundle.encodeState(entry.codeword),
        'executeActions reaches exact rep5 e=2 codeword',
      )
      assert(
        bundle.resolveCodewordState(bfsResult.target!)?.stateKey === entry.stateKey,
        'generic BFS matches rep5 e=2',
      )
      assert(bfsResult.executionCost === BigInt(pattern.length), 'generic BFS exact cost rep5 e=2')
      repE2Recovered += 1n
    }
  }
  assert(repE2Recovered === 48n, 'all 48 <=2-glitch adversarial rival-symbol patterns recovered')

  // 1d. Spohn classifier & SpohnGlitchShield exact bounds (e = 1n and e = 2n)
  for (const threshold of [1n, 2n] as const) {
    assert(classifyGlitchOrShift(0n, threshold) === 'consistent', `m=0 consistent (e=${threshold})`)
    for (let m = 1n; m <= threshold; m += 1n) {
      assert(
        classifyGlitchOrShift(m, threshold) === 'transient_glitch',
        `m=${m} transient_glitch (e=${threshold})`,
      )
    }
    assert(
      classifyGlitchOrShift(threshold + 1n, threshold) === 'persistent_shift',
      `m=${threshold + 1n} persistent_shift (e=${threshold})`,
    )

    const shield = new SpohnGlitchShield<string>({ maxTransientGlitches: threshold })
    const initial = shield.observeTransition('s0', 'act', 'expected_out', 'expected_out')
    assert(initial.anomalyKind === 'consistent' && !initial.shouldTriggerShiftReset, 'initial consistent')

    // Transient burst of length `threshold` followed by consistent recovery -> 0 shift resets
    for (let burst = 1n; burst <= threshold; burst += 1n) {
      const decision = shield.observeTransition('s0', 'act', 'glitch_out', 'glitch_out')
      assert(decision.anomalyKind === 'transient_glitch', `burst ${burst} absorbed`)
      assert(!decision.shouldTriggerShiftReset, `burst ${burst} triggers 0 shift resets`)
      assert(decision.acceptedOutcome === 'expected_out', `burst ${burst} preserves trusted outcome`)
    }
    assert(shield.persistentShiftsDetected === 0n, `0 shifts after burst of length ${threshold}`)
    assert(shield.transientGlitchesAbsorbed === threshold, `absorbed exactly ${threshold} glitches`)

    const healed = shield.observeTransition('s0', 'act', 'expected_out', 'expected_out')
    assert(healed.anomalyKind === 'consistent', 'consistent observation heals mismatch streak')
    assert(shield.getConsecutiveMismatches('s0', 'act') === 0n, 'mismatch streak reset to 0')

    // Sustained shift of `threshold + 1` consecutive mismatches -> fires persistent_shift
    for (let step = 1n; step <= threshold; step += 1n) {
      const pending = shield.observeTransition('s0', 'act', 'new_regime_out', 'new_regime_out')
      assert(pending.anomalyKind === 'transient_glitch', `shift buildup step ${step}`)
    }
    const shiftDecision = shield.observeTransition('s0', 'act', 'new_regime_out', 'new_regime_out')
    assert(shiftDecision.anomalyKind === 'persistent_shift', `step ${threshold + 1n} triggers persistent_shift`)
    assert(shiftDecision.shouldTriggerShiftReset, `shouldTriggerShiftReset=true at ${threshold + 1n}`)
    assert(shiftDecision.acceptedOutcome === 'new_regime_out', 'adopts new regime outcome')
    assert(shield.persistentShiftsDetected === 1n, 'exactly 1 persistent shift detected')
  }

  digestLines.push(
    `codebooks:rep3_e1=${repE1Recovered.toString()}:had8_e1=${hadE1Recovered.toString()}:rep5_e2=${repE2Recovered.toString()}`,
  )

  /* ==========================================================================
   * 2. Live Integration: CraftBeaconConceptUniverse + AdaptiveGeneralAgent
   * ======================================================================== */

  const craftUniverse = createCraftBeaconConceptUniverse()
  const reachableObservations = collectReachableObservations(
    craftUniverse.environment,
    [
      craftUniverse.initialCampState,
      craftUniverse.initialQuarryState,
      craftUniverse.initialForgeState,
    ],
    256n,
  )
  assert(reachableObservations.length >= 6, 'CraftBeacon reachable observations collected')

  // Deterministic adversarial single-channel glitch schedule (period 5, rotating across
  // channels 0, 1, 2 so 100% of observations suffer a <= e channel glitch; unshielded channel 0
  // sees intermittent corruptions against its learned edges, triggering spurious shift_resets)
  const singleChannelGlitchSchedule: readonly SensorGlitchInjection[] = [
    { corruptedChannelIndices: [1n], corruptedSymbol: 'GLITCH_CH1_A' },
    { corruptedChannelIndices: [2n], corruptedSymbol: 'GLITCH_CH2_A' },
    { corruptedChannelIndices: [0n], corruptedSymbol: 'GLITCH_STATIC_FRAME_A' },
    { corruptedChannelIndices: [1n], corruptedSymbol: 'site=forge|has_ore=1|has_steel=0|bridge_repaired=0|beacon_lit=0|collapsed=0' },
    { corruptedChannelIndices: [0n], corruptedSymbol: 'GLITCH_STATIC_FRAME_B' },
  ]

  const shieldedWrapper = createRedundantNoisyConceptWrapper<ConceptSlots, string>({
    environment: craftUniverse.environment,
    codebookObservations: reachableObservations,
    maxGlitches: 1n,
    glitchSchedule: singleChannelGlitchSchedule,
    recoveryMode: 'shielded',
  })
  assert(shieldedWrapper.separationReport.valid, 'CraftBeacon 3-channel codebook valid')
  assert(shieldedWrapper.separationReport.minimumPairwiseDistance === 3n, 'CraftBeacon d_H = 3')

  const shieldedAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 4n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 256n,
    subgoalPredicates: craftUniverse.subgoalPredicates,
  })

  // Episodes 1..4 under regime 0 with 1 corrupted channel on EVERY single observation!
  const ep1Camp = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialCampState,
    128n,
  )
  assert(ep1Camp.solved, 'shielded CraftBeacon episode 1 (camp) solved under continuous glitches')
  assert(ep1Camp.finalState['beacon_lit'] === '1', 'shielded episode 1 lit beacon')
  assert(ep1Camp.finalState['collapsed'] === '0', 'shielded episode 1 avoided trap')
  assert(ep1Camp.shiftResetsTriggered === 0n, 'shielded episode 1 had 0 false shift_resets')

  const ep2CampReplay = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialCampState,
    32n,
  )
  assert(ep2CampReplay.solved, 'shielded episode 2 (camp cached replay) solved')
  assert(ep2CampReplay.usedCachedSkill, 'shielded episode 2 replayed cached skill')
  assert(ep2CampReplay.explorationSteps === 0n, 'shielded episode 2 used 0 exploration steps')
  assert(ep2CampReplay.shiftResetsTriggered === 0n, 'shielded episode 2 had 0 false shift_resets')

  const ep3Quarry = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialQuarryState,
    128n,
  )
  assert(ep3Quarry.solved, 'shielded episode 3 (quarry) solved under glitches')
  assert(ep3Quarry.shiftResetsTriggered === 0n, 'shielded episode 3 had 0 false shift_resets')

  const ep4Forge = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialForgeState,
    128n,
  )
  assert(ep4Forge.solved, 'shielded episode 4 (forge) solved under glitches')
  assert(ep4Forge.shiftResetsTriggered === 0n, 'shielded episode 4 had 0 false shift_resets')

  const shieldedTelemetryRegime0 = shieldedWrapper.getTelemetry()
  assert(shieldedTelemetryRegime0.totalObservations > 0n, 'shielded wrapper observed steps')
  assert(
    shieldedTelemetryRegime0.totalChannelGlitchesInjected === shieldedTelemetryRegime0.totalObservations,
    'every observation had an injected glitch on a scheduled channel',
  )
  assert(
    shieldedTelemetryRegime0.exactRecoveries === shieldedTelemetryRegime0.totalObservations,
    '100% exact observation recovery under <= e glitches',
  )
  assert(shieldedTelemetryRegime0.corruptedOutputsEmitted === 0n, '0 corrupted outputs reached agent')
  assert(shieldedAgent.totalShiftResets === 0n, '0 total false shift_resets across all 4 episodes')

  // SpohnGlitchShield + live setBeaconRegime(1) integration:
  // 1) Under regime 0, tower + ignite_primary -> beacon_lit=1.
  // 2) Inject 1 transient mismatch (<= e=1): absorbed with 0 shift resets.
  // 3) Call live setBeaconRegime(1): 2 consecutive real steps of (tower, ignite_primary)
  //    return beacon_lit=0 -> SpohnGlitchShield fires persistent_shift at mismatch e+1=2!
  // 4) AdaptiveGeneralAgent then solves the shifted regime 1 using ignite_backup!
  const towerState: ConceptSlots = {
    site: 'tower',
    mine_kind: 'none',
    has_ore: '1',
    has_steel: '1',
    bridge_repaired: '1',
    beacon_lit: '0',
    collapsed: '0',
  }
  const regime0TowerStep = craftUniverse.environment.step(towerState, 'ignite_primary')
  assert(regime0TowerStep !== undefined && regime0TowerStep.nextState['beacon_lit'] === '1', 'regime 0 ignite_primary lights beacon')

  const liveShield = new SpohnGlitchShield<ConceptSlots>({ maxTransientGlitches: 1n })
  const towerKey = craftUniverse.environment.encodeState(towerState)
  const litKey = craftUniverse.environment.encodeState(regime0TowerStep!.nextState)
  const unlitKey = craftUniverse.environment.encodeState(towerState)

  const baselineCheck = liveShield.observeTransition(
    towerKey,
    'ignite_primary',
    litKey,
    regime0TowerStep!.nextState,
  )
  assert(baselineCheck.anomalyKind === 'consistent', 'live Spohn shield recorded regime 0 baseline')

  // Transient single-step outcome glitch (<= e = 1) -> absorbed with 0 shift resets
  const transientCheck = liveShield.observeTransition(
    towerKey,
    'ignite_primary',
    unlitKey,
    towerState,
  )
  assert(transientCheck.anomalyKind === 'transient_glitch', 'single transient glitch absorbed')
  assert(!transientCheck.shouldTriggerShiftReset, 'transient glitch triggers 0 shift resets')
  assert(transientCheck.acceptedOutcome['beacon_lit'] === '1', 'transient glitch keeps trusted lit state')

  // Normal step restores consistency
  const healedCheck = liveShield.observeTransition(
    towerKey,
    'ignite_primary',
    litKey,
    regime0TowerStep!.nextState,
  )
  assert(healedCheck.anomalyKind === 'consistent', 'subsequent consistent step heals streak')

  // Real live regime switch: setBeaconRegime(1)!
  craftUniverse.setBeaconRegime(1)
  const shiftAttempt1 = craftUniverse.environment.step(towerState, 'ignite_primary')
  const shiftAttempt2 = craftUniverse.environment.step(towerState, 'ignite_primary')
  assert(
    shiftAttempt1 !== undefined && shiftAttempt1.nextState['beacon_lit'] === '0' &&
      shiftAttempt2 !== undefined && shiftAttempt2.nextState['beacon_lit'] === '0',
    'live regime 1 consistently fails ignite_primary',
  )
  const shieldShift1 = liveShield.observeTransition(
    towerKey,
    'ignite_primary',
    craftUniverse.environment.encodeState(shiftAttempt1!.nextState),
    shiftAttempt1!.nextState,
  )
  assert(shieldShift1.anomalyKind === 'transient_glitch', 'regime shift attempt 1 held as transient')
  const shieldShift2 = liveShield.observeTransition(
    towerKey,
    'ignite_primary',
    craftUniverse.environment.encodeState(shiftAttempt2!.nextState),
    shiftAttempt2!.nextState,
  )
  assert(shieldShift2.anomalyKind === 'persistent_shift', 'regime shift attempt 2 triggers persistent_shift')
  assert(shieldShift2.shouldTriggerShiftReset, 'persistent_shift authorizes shift_reset')
  assert(liveShield.persistentShiftsDetected === 1n, 'exactly 1 real persistent shift detected')

  // AdaptiveGeneralAgent now recovers under live regime 1 with continuous glitches!
  const ep5Shifted = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialCampState,
    128n,
  )
  assert(ep5Shifted.solved, 'shielded agent solved CraftBeacon after live setBeaconRegime(1)')
  assert(ep5Shifted.finalState['beacon_lit'] === '1', 'shifted episode lit beacon')
  assert(ep5Shifted.actionsTaken.includes('ignite_backup'), 'shifted episode discovered ignite_backup')
  assert(ep5Shifted.shiftResetsTriggered === 1n, 'shifted episode triggered exactly 1 genuine shift_reset')

  const ep6ShiftedRebuild = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialCampState,
    128n,
  )
  assert(ep6ShiftedRebuild.solved, 'shifted regime post-reset episode solved and distilled skill')
  assert(ep6ShiftedRebuild.finalState['beacon_lit'] === '1', 'ep6 lit beacon under regime 1')
  assert(ep6ShiftedRebuild.shiftResetsTriggered === 0n, '0 shift resets after adapting to regime 1')

  const ep7ShiftedReplay = shieldedAgent.solveEpisode(
    shieldedWrapper.environment,
    craftUniverse.initialCampState,
    32n,
  )
  assert(ep7ShiftedReplay.solved, 'shifted regime cached replay solved')
  assert(ep7ShiftedReplay.usedCachedSkill, 'shifted regime used new cached skill')
  assert(ep7ShiftedReplay.explorationSteps === 0n, 'shifted regime cached replay used 0 exploration steps')
  assert(ep7ShiftedReplay.shiftResetsTriggered === 0n, '0 shift resets on shifted cached replay')

  digestLines.push(
    `craft_beacon_shielded:obs=${shieldedWrapper.getTelemetry().totalObservations.toString()}:glitches=${shieldedWrapper.getTelemetry().totalChannelGlitchesInjected.toString()}:exact_recoveries=${shieldedWrapper.getTelemetry().exactRecoveries.toString()}:regime0_resets=0:regime1_resets=${ep5Shifted.shiftResetsTriggered.toString()}`,
  )

  /* ==========================================================================
   * 3. Paired Negative Control 1: `e + 1` Adversarial Glitches Break Decoding
   * ======================================================================== */

  // Matches Theorem Part 4 verbatim: cw0=[0,0,0], cw1=[1,1,1], rx=[1,1,0], e=1
  const ePlusOneReadout = ['1', '1', '0']
  assert(exactHammingDistance(['0', '0', '0'], ['1', '1', '1']) === 3n, 'neg1 d_H(cw0, cw1) = 3')
  assert(exactHammingDistance(['0', '0', '0'], ePlusOneReadout) === 2n, 'neg1 d_H(cw0, rx) = 2 > 1')
  assert(exactHammingDistance(['1', '1', '1'], ePlusOneReadout) === 1n, 'neg1 d_H(cw1, rx) = 1 <= 1')
  const brokenDecode = decodeBoundedGlitchObservation(repetitionE1, ePlusOneReadout, 1n)
  assert(
    brokenDecode.status === 'decoded' && brokenDecode.stateKey === 'state_1',
    'neg1 e+1=2 glitches misdecodes state_0 as wrong state_1 (matches Theorem Part 4)',
  )
  const brokenBundle = buildNoisyRecoveryProblem(repetitionE1, ePlusOneReadout, 1n)
  const brokenBfs = runGenericDepthBoundedBfs(
    brokenBundle.problem,
    brokenBundle.actions,
    brokenBundle.encodeState,
    1n,
  )
  assert(
    brokenBfs.status === 'unique' &&
      brokenBundle.resolveCodewordState(brokenBfs.target!)?.stateKey === 'state_1' &&
      brokenBfs.executionCost === 1n,
    'neg1 generic BFS also reaches wrong state_1 in 1 step at e+1 glitches',
  )

  // Foreign-symbol e+1=3 glitches on 5-channel codebook -> fails closed to 'out_of_radius'
  const outOfRadiusReadout = ['alpha', 'alpha', 'FOREIGN_A', 'FOREIGN_B', 'FOREIGN_C']
  const outOfRadiusResult = decodeBoundedGlitchObservation(repetitionE2, outOfRadiusReadout, 2n)
  assert(
    outOfRadiusResult.status === 'out_of_radius' && outOfRadiusResult.faultCount === 3n,
    'neg1 e+1=3 foreign-symbol glitches fail closed to out_of_radius',
  )
  const outOfRadiusBundle = buildNoisyRecoveryProblem(repetitionE2, outOfRadiusReadout, 2n)
  const outOfRadiusBfs = runGenericDepthBoundedBfs(
    outOfRadiusBundle.problem,
    outOfRadiusBundle.actions,
    outOfRadiusBundle.encodeState,
    2n,
  )
  assert(outOfRadiusBfs.status === 'unsolved', 'neg1 generic BFS also fails closed at depth <= 2')

  digestLines.push(
    `neg_e_plus_1:rep3_misdecoded=${brokenDecode.stateKey ?? 'none'}:rep5_foreign=${outOfRadiusResult.status}`,
  )

  /* ==========================================================================
   * 4. Paired Negative Control 2: Under-Separated Codebooks (`d_H = 2e`)
   * ======================================================================== */

  // e = 1n, d_H = 2n (under-separated: requires 3)
  const underSeparatedE1: readonly SensorCodebookEntry<string>[] = [
    { stateKey: 'U0', state: 'U0', codeword: ['0', '0'] },
    { stateKey: 'U1', state: 'U1', codeword: ['1', '1'] },
  ]
  const sepUnderE1 = verifyCodebookSeparation(underSeparatedE1, 1n)
  assert(!sepUnderE1.valid, 'd_H=2 codebook rejected for e=1')
  assert(sepUnderE1.minimumPairwiseDistance === 2n, 'd_H=2 reported accurately')
  assert(sepUnderE1.failures.length >= 1, 'separation failure message populated')

  const midpointE1 = ['1', '0']
  const ambigE1 = decodeBoundedGlitchObservation(underSeparatedE1, midpointE1, 1n)
  assert(ambigE1.status === 'ambiguous' && ambigE1.faultCount === 1n, 'midpoint triggers ambiguous (e=1)')
  const ambigBundleE1 = buildNoisyRecoveryProblem(underSeparatedE1, midpointE1, 1n)
  const ambigBfsE1 = runGenericDepthBoundedBfs(
    ambigBundleE1.problem,
    ambigBundleE1.actions,
    ambigBundleE1.encodeState,
    1n,
  )
  assert(ambigBfsE1.status === 'ambiguous', 'generic BFS detects midpoint ambiguity (e=1)')

  // e = 2n, d_H = 4n (under-separated: requires 5)
  const underSeparatedE2: readonly SensorCodebookEntry<string>[] = [
    { stateKey: 'V0', state: 'V0', codeword: ['0', '0', '0', '0'] },
    { stateKey: 'V1', state: 'V1', codeword: ['1', '1', '1', '1'] },
  ]
  const sepUnderE2 = verifyCodebookSeparation(underSeparatedE2, 2n)
  assert(!sepUnderE2.valid && sepUnderE2.minimumPairwiseDistance === 4n, 'd_H=4 codebook rejected for e=2')
  const midpointE2 = ['1', '1', '0', '0']
  const ambigE2 = decodeBoundedGlitchObservation(underSeparatedE2, midpointE2, 2n)
  assert(ambigE2.status === 'ambiguous' && ambigE2.faultCount === 2n, 'midpoint triggers ambiguous (e=2)')
  const ambigBundleE2 = buildNoisyRecoveryProblem(underSeparatedE2, midpointE2, 2n)
  const ambigBfsE2 = runGenericDepthBoundedBfs(
    ambigBundleE2.problem,
    ambigBundleE2.actions,
    ambigBundleE2.encodeState,
    2n,
  )
  assert(ambigBfsE2.status === 'ambiguous', 'generic BFS detects midpoint ambiguity (e=2)')

  // Mismatched codeword lengths rejected cleanly by verifyCodebookSeparation
  const unevenCodebook: readonly SensorCodebookEntry<string>[] = [
    { stateKey: 'short', state: 'short', codeword: ['0', '0'] },
    { stateKey: 'long', state: 'long', codeword: ['1', '1', '1'] },
  ]
  const sepUneven = verifyCodebookSeparation(unevenCodebook, 1n)
  assert(!sepUneven.valid && sepUneven.failures.length >= 1, 'uneven codeword lengths rejected')

  digestLines.push(`neg_under_separated:e1=${ambigE1.status}:e2=${ambigE2.status}`)

  /* ==========================================================================
   * 5. Paired Negative Control 3: Unshielded Baseline Under Identical Glitch Stream
   * ======================================================================== */

  const unshieldedUniverse = createCraftBeaconConceptUniverse()
  const unshieldedWrapper = createRedundantNoisyConceptWrapper<ConceptSlots, string>({
    environment: unshieldedUniverse.environment,
    codebookObservations: reachableObservations,
    maxGlitches: 1n,
    glitchSchedule: singleChannelGlitchSchedule,
    recoveryMode: 'unshielded',
  })

  const unshieldedAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 4n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 256n,
    subgoalPredicates: unshieldedUniverse.subgoalPredicates,
  })

  const unshieldedEp1 = unshieldedAgent.solveEpisode(
    unshieldedWrapper.environment,
    unshieldedUniverse.initialCampState,
    128n,
  )
  const unshieldedEp2 = unshieldedAgent.solveEpisode(
    unshieldedWrapper.environment,
    unshieldedUniverse.initialCampState,
    32n,
  )
  const unshieldedTelemetry = unshieldedWrapper.getTelemetry()

  assert(
    unshieldedTelemetry.corruptedOutputsEmitted > 0n,
    'unshielded baseline receives corrupted observations under identical <= e glitches',
  )
  assert(
    unshieldedAgent.totalShiftResets >= 1n,
    `unshielded baseline triggers spurious shift_resets (got ${unshieldedAgent.totalShiftResets.toString()}) while shielded had 0`,
  )
  assert(
    !unshieldedEp2.usedCachedSkill || unshieldedEp1.shiftResetsTriggered > 0n || unshieldedEp2.shiftResetsTriggered > 0n,
    'unshielded baseline suffers spurious resets or broken cached replay under identical glitches',
  )

  digestLines.push(
    `neg_unshielded:corrupted=${unshieldedTelemetry.corruptedOutputsEmitted.toString()}:spurious_resets=${unshieldedAgent.totalShiftResets.toString()}:ep2_cached=${String(unshieldedEp2.usedCachedSkill)}`,
  )

  /* ==========================================================================
   * 6. Paired Negative Control 4: Strict RangeError Input Validation
   * ======================================================================== */

  assertRangeError(
    () => exactHammingDistance(['0', '0'], ['0', '0', '0']),
    'exactHammingDistance mismatched lengths',
  )
  assertRangeError(
    () => verifyCodebookSeparation(repetitionE1, -1n),
    'verifyCodebookSeparation negative maxGlitches',
  )
  assertRangeError(
    () => verifyCodebookSeparation([], 1n),
    'verifyCodebookSeparation empty codebook',
  )
  assertRangeError(
    () =>
      verifyCodebookSeparation(
        [
          { stateKey: 'dup', state: 'a', codeword: ['0', '0', '0'] },
          { stateKey: 'dup', state: 'b', codeword: ['1', '1', '1'] },
        ],
        1n,
      ),
    'verifyCodebookSeparation duplicate stateKey',
  )
  assertRangeError(
    () => decodeBoundedGlitchObservation(repetitionE1, ['0', '0'], 1n),
    'decodeBoundedGlitchObservation mismatched received length',
  )
  assertRangeError(
    () => decodeBoundedGlitchObservation(repetitionE1, ['0', '0', '0'], -1n),
    'decodeBoundedGlitchObservation negative maxGlitches',
  )
  assertRangeError(
    () => decodeBoundedGlitchObservation(unevenCodebook, ['0', '0'], 1n),
    'decodeBoundedGlitchObservation uneven codebook lengths',
  )
  assertRangeError(
    () => buildNoisyRecoveryProblem(repetitionE1, ['0', '0'], 1n),
    'buildNoisyRecoveryProblem mismatched received length',
  )
  assertRangeError(
    () => buildNoisyRecoveryProblem(repetitionE1, ['0', '0', '0'], -1n),
    'buildNoisyRecoveryProblem negative maxGlitches',
  )
  assertRangeError(
    () => classifyGlitchOrShift(-1n, 1n),
    'classifyGlitchOrShift negative mismatches',
  )
  assertRangeError(
    () => classifyGlitchOrShift(1n, -1n),
    'classifyGlitchOrShift negative maxTransientGlitches',
  )
  assertRangeError(
    () => new SpohnGlitchShield({ maxTransientGlitches: -1n }),
    'SpohnGlitchShield negative maxTransientGlitches',
  )
  assertRangeError(
    () =>
      createRedundantNoisyConceptWrapper({
        environment: craftUniverse.environment,
        codebookObservations: reachableObservations,
        maxGlitches: 1n,
        glitchSchedule: [{ corruptedChannelIndices: [3n], corruptedSymbol: 'BAD' }],
      }),
    'createRedundantNoisyConceptWrapper out-of-range channel index',
  )
  assertRangeError(
    () => buildRepetitionCodebook(['dup', 'dup'], 1n),
    'buildRepetitionCodebook duplicate observation',
  )
  // Duplicate encoded codewords in buildNoisyRecoveryProblem must fail closed
  assertRangeError(
    () =>
      buildNoisyRecoveryProblem(
        [
          { stateKey: 'alpha', state: 'alpha', codeword: ['0', '0', '0'] },
          { stateKey: 'beta', state: 'beta', codeword: ['0', '0', '0'] },
        ],
        ['0', '0', '0'],
        1n,
      ),
    'buildNoisyRecoveryProblem duplicate encoded codeword',
  )
  // collectReachableObservations rejects distinctInitialStates > maxVisitedStates
  // and returns non-empty at the exact boundary distinctInitialStates === maxVisitedStates
  assertRangeError(
    () =>
      collectReachableObservations(
        craftUniverse.environment,
        [craftUniverse.initialCampState, craftUniverse.initialQuarryState],
        1n,
      ),
    'collectReachableObservations distinctInitialStates > maxVisitedStates',
  )
  const singleStateCollected = collectReachableObservations(
    craftUniverse.environment,
    [craftUniverse.initialCampState],
    1n,
  )
  assert(
    singleStateCollected.length === 1,
    'collectReachableObservations at boundary distinctInitialStates === maxVisitedStates === 1 returns 1 observation',
  )
  // Length-prefixed SpohnGlitchShield edge keys keep delimiter characters strictly disjoint
  const injectiveShield = new SpohnGlitchShield<string>({ maxTransientGlitches: 1n })
  injectiveShield.observeTransition('a\u0000b', 'c', 'out_1', 'out_1')
  injectiveShield.observeTransition('a', 'b\u0000c', 'out_2', 'out_2')
  injectiveShield.observeTransition('a|1:b', 'c', 'out_3', 'out_3')
  injectiveShield.observeTransition('a', '1:b|c', 'out_4', 'out_4')
  assert(
    injectiveShield.getTrackedEdgeCount() === 4n,
    'SpohnGlitchShield length-prefixed edge keys keep delimiter-adjacent pairs strictly disjoint',
  )
  const edgeCheck1 = injectiveShield.observeTransition('a\u0000b', 'c', 'out_1', 'out_1')
  const edgeCheck2 = injectiveShield.observeTransition('a', 'b\u0000c', 'out_2', 'out_2')
  assert(
    edgeCheck1.anomalyKind === 'consistent' && edgeCheck2.anomalyKind === 'consistent',
    'SpohnGlitchShield delimiter-containing edges do not cross-trigger mismatches',
  )

  return digestLines.join('\n')
}

const firstRunDigest = runVerificationPass()
const firstRunAssertions = assertions
const secondRunDigest = runVerificationPass()
assert(firstRunDigest === secondRunDigest, 'bit-identical deterministic replay across independent runs')

console.log(firstRunDigest)
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=11 (glitch_radii={1,2}, channel_counts={3,5,8}, hadamard_states=4, craft_beacon_regimes={0,1}, glitch_schedule_len=5, under_separated_radii={1,2}) | regulators=none (exact integer bigint Hamming distance and Spohn counters, zero floats, zero PRNGs)',
)
console.log(
  `PASS noisy-sensor-recovery | assertions_per_pass=${firstRunAssertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
