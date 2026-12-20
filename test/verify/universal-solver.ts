/**
 * Deterministic Verification Lab: Universal Resource-Bounded Problem Solver &
 * Recursive Self-Specialization (Link Theory — Theorem 25)
 *
 * Pure-discrete, 100% deterministic verification of `code/base/universal-solver.ts`
 * mirroring `Link.universal_solver_self_specializes_across_every_scale`
 * (`code/proof/Link/UniversalProblemSolver.lean`):
 *
 * 1. Five-Scale Single-Solver Proof: invokes the EXACT SAME domain-agnostic
 *    `solveUniversalProblem` across all five scales of Link Theory:
 *    - Scale 1 (Object): 4-stage Parametric Crafting Chain with trap (`cost = 4n`),
 *    - Scale 2 (Noisy Sensor): 1-fault and 2-fault 5-channel repetition recovery
 *      matching `decodeBoundedGlitchObservation` (`cost = 1n`, `cost = 2n`),
 *    - Scale 3 (Reset-Free Irreversible Homing): belief-space homing (`['dip_indicator']`,
 *      `cost = 1n`) chained into post-probe `buildViableGoalProblem` solving both hidden
 *      states (`untested_acid`, `untested_base`) without reset,
 *    - Scale 4 (Raw-Stream Fact Discovery): 3-channel XOR parity (`[0, 1]`, `cost = 2n`)
 *      and 12-channel raw distractor stream (`[3, 5, 10]`, `cost = 3n`),
 *    - Scale 5 (Autonomous Isomorphism Discovery): zero-hint 4-stage Crafting Chain ->
 *      scrambled `"Orbital Relay"` twin (exact 10-state / 50-transition verified bijection).
 * 2. Recursive Self-Specialization (`SelfSpecializingUniversalSolver`):
 *    - Gen 0 cold-start general solve (`expansions > 0n`),
 *    - Gen 1 meta-level specialization selecting ONLY the compact optimal candidate over
 *      broken, suboptimal detour, and over-`B_dl` bloated lookup candidates,
 *    - Gen 2 specialized hits on fresh unseen instances (`expansions === 0n`),
 *    - Live regime-shift resilience (stale specializer evicted on live verification failure
 *      with automatic general-solver fallback),
 *    - Bounded LRU eviction preserving exact registry capacity `<= 2n`.
 * 3. Paired Fail-Closed Negative Controls, `RangeError` Guards & Bit-Identical Replay.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 */

import type { DiscreteEnvironment } from '../../code/base/adaptive-intelligence'
import {
  type PartialIsoState,
  buildIsomorphismDiscoveryProblem,
  discoverConceptWorldIsomorphism,
} from '../../code/base/autonomous-isomorphism'
import type { ConceptSlots, ConceptUniverseSpecification } from '../../code/base/concept-universe'
import { createConceptUniverseEnvironment } from '../../code/base/concept-universe'
import type { DetProblem } from '../../code/base/intelligence-foundation'
import {
  type ChannelRepairAction,
  buildNoisyRecoveryProblem,
  buildRepetitionCodebook,
  decodeBoundedGlitchObservation,
  exactHammingDistance,
  verifyCodebookSeparation,
} from '../../code/base/noisy-sensor-recovery'
import {
  createIsomorphicTwinWorld,
  createParametricCraftingChainWorld,
  createShiftingProtocolRelayWorld,
  transferSkillActions,
  verifyConceptWorldIsomorphism,
} from '../../code/base/parametric-concept-worlds'
import {
  type RawTransitionSample,
  buildFeatureDiscoveryProblem,
  countMaskContradictions,
  createRawDistractorStreamWorld,
  discoverRelevantChannels,
} from '../../code/base/raw-stream-discovery'
import {
  type HomingBeliefState,
  type VialAction,
  type VialState,
  buildResetFreeHomingProblem,
  buildViableGoalProblem,
  createDestructiveProbeWorld,
  createIrreversibleConsumableVialWorld,
  encodeObservationTraceKey,
} from '../../code/base/reset-free-homing'
import {
  SelfSpecializingUniversalSolver,
  type SpecializedSolverCandidate,
  type UniversalDiscreteProblem,
  buildSpecializationMetaProblem,
  solveUniversalProblem,
  verifyPlanOnProblem,
} from '../../code/base/universal-solver'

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

function arraysEqual<T>(left: readonly T[], right: readonly T[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let index = 0; index < left.length; index += 1) {
    if (left[index] !== right[index]) {
      return false
    }
  }
  return true
}

/** Domain-agnostic adapter wrapping any `DetProblem<S, A>` into `UniversalDiscreteProblem<S, A>`. */
function adaptDetProblem<S, A>(
  detProblem: DetProblem<S, A>,
  actionsFor: (state: S) => readonly A[],
  encodeState: (state: S) => string,
): UniversalDiscreteProblem<S, A> {
  return {
    initialState: detProblem.current,
    encodeState,
    actionsFor,
    step: (state, action) => {
      const nextState = detProblem.graph.next(state, action)
      if (nextState === undefined) {
        return undefined
      }
      return {
        nextState,
        cost: detProblem.graph.cost(state, action),
      }
    },
    isGoal: detProblem.desired,
  }
}

/** Domain-agnostic adapter wrapping any `DiscreteEnvironment<S, A, O>` into `UniversalDiscreteProblem<S, A>`. */
function adaptEnvironmentProblem<S, A, O>(
  environment: DiscreteEnvironment<S, A, O>,
  initialState: S,
): UniversalDiscreteProblem<S, A> {
  return {
    initialState,
    encodeState: environment.encodeState,
    actionsFor: () => environment.actions,
    step: (state, action) => environment.step(state, action),
    isViable: environment.isViable,
    isGoal: environment.isGoal,
  }
}

/** Build the complete 8-state 3-channel XOR parity sample table (`b0 XOR b1`, distractor `b2`). */
function buildXorParitySamples(): readonly RawTransitionSample[] {
  const samples: RawTransitionSample[] = []
  for (let bit0 = 0n; bit0 <= 1n; bit0 += 1n) {
    for (let bit1 = 0n; bit1 <= 1n; bit1 += 1n) {
      for (let bit2 = 0n; bit2 <= 1n; bit2 += 1n) {
        const before: readonly bigint[] = [bit0, bit1, bit2]
        const after: readonly bigint[] = [bit0, bit1, (bit2 + 1n) % 2n]
        const goal = bit0 !== bit1
        samples.push({
          before,
          action: 'tick',
          after,
          goalBefore: goal,
          goalAfter: goal,
          cost: 1n,
        })
      }
    }
  }
  return samples
}

/** Build a scrambled `"Orbital Relay"` renamed twin of the 4-stage Crafting Chain. */
function buildOrbitalRelayTwin(
  source: ReturnType<typeof createParametricCraftingChainWorld>,
): {
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly expectedActionMap: Readonly<Record<string, string>>
} {
  const slotRenameMap: Readonly<Record<string, string>> = {
    stage_0: 'solar_array',
    stage_1: 'gyro_lock',
    stage_2: 'dish_align',
    stage_3: 'orbital_uplink',
    collapsed: 'bus_shorted',
  }
  const actionRenameMap: Readonly<Record<string, string>> = {
    unstable_shortcut: 'bypass_breaker',
    unlock_stage_0: 'deploy_solar_array',
    unlock_stage_1: 'spin_gyro_lock',
    unlock_stage_2: 'calibrate_dish_align',
    unlock_stage_3: 'transmit_orbital_uplink',
  }
  const valueRenameMap: Readonly<Record<string, string>> = {
    '0': 'standby',
    '1': 'nominal',
  }

  const twin = createIsomorphicTwinWorld(
    source.specification,
    slotRenameMap,
    actionRenameMap,
    valueRenameMap,
  )

  // Scramble operator order so discovery cannot exploit array alignment.
  const scrambledOperators = [
    twin.specification.operators[3]!,
    twin.specification.operators[0]!,
    twin.specification.operators[4]!,
    twin.specification.operators[1]!,
    twin.specification.operators[2]!,
  ]
  const scrambledSpec: ConceptUniverseSpecification = {
    slotOrder: twin.specification.slotOrder,
    visibleSlots: twin.specification.visibleSlots,
    operators: scrambledOperators,
    isViable: twin.specification.isViable,
    isGoal: twin.specification.isGoal,
  }

  return {
    environment: createConceptUniverseEnvironment(scrambledSpec),
    initialState: twin.isomorphism.mapState(source.initialState),
    expectedActionMap: actionRenameMap,
  }
}

function runVerificationPass(): string {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Five-Scale Single-Solver Proof (ONE `solveUniversalProblem` Across All 5)
   * ======================================================================== */

  // Scale 1 (Object): 4-stage Parametric Crafting Chain with irreversible trap
  const chain4 = createParametricCraftingChainWorld(4n, true)
  const scale1Problem = adaptEnvironmentProblem(chain4.environment, chain4.initialState)
  const scale1Result = solveUniversalProblem(scale1Problem, {
    maxExpansions: 64n,
    maxMemoryStates: 64n,
  })
  assert(scale1Result.status === 'solved' && scale1Result.solved, 'Scale 1 object crafting chain solved')
  assert(scale1Result.totalCost === 4n, `Scale 1 optimal cost === 4n (got ${scale1Result.totalCost})`)
  assert(
    arraysEqual(scale1Result.actions, chain4.expectedOptimalActions),
    'Scale 1 optimal action sequence matches expectedOptimalActions',
  )
  assert(
    !scale1Result.actions.includes('unstable_shortcut'),
    'Scale 1 avoids irreversible unstable_shortcut trap',
  )
  const scale1Verify = verifyPlanOnProblem(scale1Problem, scale1Result.actions)
  assert(scale1Verify.valid && scale1Verify.totalCost === 4n, 'Scale 1 plan independently verified')
  digestLines.push(
    `SCALE_1_OBJECT | status=${scale1Result.status} | cost=${scale1Result.totalCost} | expansions=${scale1Result.expansions} | actions=${scale1Result.actions.join(',')}`,
  )

  // Scale 2 (Noisy Sensor): 1-fault & 2-fault 5-channel repetition readout
  const sensorCodebook = buildRepetitionCodebook(['alpha', 'beta', 'gamma'], 2n)
  const separationReport = verifyCodebookSeparation(sensorCodebook, 2n)
  assert(separationReport.valid, 'Scale 2 5-channel repetition codebook satisfies d_H >= 5')
  assert(separationReport.minimumPairwiseDistance === 5n, 'Scale 2 minimum Hamming distance === 5n')

  const rx1Fault: readonly string[] = ['beta', 'alpha', 'alpha', 'alpha', 'alpha']
  const rx2Fault: readonly string[] = ['gamma', 'beta', 'alpha', 'alpha', 'alpha']
  assert(
    exactHammingDistance(sensorCodebook[0]!.codeword, rx1Fault) === 1n,
    'Scale 2 1-fault readout has Hamming distance 1n',
  )
  assert(
    exactHammingDistance(sensorCodebook[0]!.codeword, rx2Fault) === 2n,
    'Scale 2 2-fault readout has Hamming distance 2n',
  )

  const recovery1Bundle = buildNoisyRecoveryProblem(sensorCodebook, rx1Fault, 2n)
  const recovery1Problem = adaptDetProblem<readonly string[], ChannelRepairAction>(
    recovery1Bundle.problem,
    () => recovery1Bundle.actions,
    recovery1Bundle.encodeState,
  )
  const recovery1Result = solveUniversalProblem(recovery1Problem, {
    maxExpansions: 64n,
    maxMemoryStates: 128n,
  })
  const directDecode1 = decodeBoundedGlitchObservation(sensorCodebook, rx1Fault, 2n)
  assert(recovery1Result.status === 'solved' && recovery1Result.totalCost === 1n, 'Scale 2 1-fault solved at cost 1n')
  assert(
    recovery1Bundle.resolveCodewordState(recovery1Result.finalState)?.state === 'alpha',
    'Scale 2 1-fault universal solver recovers alpha',
  )
  assert(
    directDecode1.status === 'decoded' &&
      directDecode1.state === 'alpha' &&
      directDecode1.faultCount === 1n,
    'Scale 2 1-fault matches decodeBoundedGlitchObservation',
  )
  const recovery1Verify = verifyPlanOnProblem(recovery1Problem, recovery1Result.actions)
  assert(recovery1Verify.valid && recovery1Verify.totalCost === 1n, 'Scale 2 1-fault plan verified')

  const recovery2Bundle = buildNoisyRecoveryProblem(sensorCodebook, rx2Fault, 2n)
  const recovery2Problem = adaptDetProblem<readonly string[], ChannelRepairAction>(
    recovery2Bundle.problem,
    () => recovery2Bundle.actions,
    recovery2Bundle.encodeState,
  )
  const recovery2Result = solveUniversalProblem(recovery2Problem, {
    maxExpansions: 256n,
    maxMemoryStates: 512n,
  })
  const directDecode2 = decodeBoundedGlitchObservation(sensorCodebook, rx2Fault, 2n)
  assert(recovery2Result.status === 'solved' && recovery2Result.totalCost === 2n, 'Scale 2 2-fault solved at cost 2n')
  assert(
    recovery2Bundle.resolveCodewordState(recovery2Result.finalState)?.state === 'alpha',
    'Scale 2 2-fault universal solver recovers alpha',
  )
  assert(
    directDecode2.status === 'decoded' &&
      directDecode2.state === 'alpha' &&
      directDecode2.faultCount === 2n,
    'Scale 2 2-fault matches decodeBoundedGlitchObservation',
  )
  const recovery2Verify = verifyPlanOnProblem(recovery2Problem, recovery2Result.actions)
  assert(recovery2Verify.valid && recovery2Verify.totalCost === 2n, 'Scale 2 2-fault plan verified')
  digestLines.push(
    `SCALE_2_SENSOR | f1_cost=${recovery1Result.totalCost} | f2_cost=${recovery2Result.totalCost} | decoded=${directDecode1.state}/${directDecode2.state}`,
  )

  // Scale 3 (Reset-Free Irreversible Homing): belief-space homing -> chained post-probe goal solving
  const vialWorld = createIrreversibleConsumableVialWorld()
  const vialHomingBundle = buildResetFreeHomingProblem(vialWorld.system, vialWorld.initialBeliefStates)
  const scale3HomingProblem = adaptDetProblem<HomingBeliefState<VialState>, VialAction>(
    vialHomingBundle.problem,
    () => vialHomingBundle.actions,
    vialHomingBundle.encodeState,
  )
  const scale3HomingResult = solveUniversalProblem(scale3HomingProblem, {
    maxExpansions: 32n,
    maxMemoryStates: 32n,
  })
  assert(scale3HomingResult.status === 'solved', 'Scale 3 homing problem solved by universal solver')
  assert(
    scale3HomingResult.totalCost === 1n && arraysEqual(scale3HomingResult.actions, ['dip_indicator']),
    'Scale 3 homing solves [dip_indicator] at exact cost 1n',
  )
  const scale3HomingVerify = verifyPlanOnProblem(scale3HomingProblem, scale3HomingResult.actions)
  assert(scale3HomingVerify.valid && scale3HomingVerify.totalCost === 1n, 'Scale 3 homing plan verified')

  const postProbeOutcomes: string[] = []
  for (let index = 0; index < vialWorld.initialBeliefStates.length; index += 1) {
    const hiddenStart = vialWorld.initialBeliefStates[index]!
    const trace: string[] = [vialWorld.system.encodeObservation(vialWorld.system.observe(hiddenStart))]
    let liveState = hiddenStart
    for (let stepIdx = 0; stepIdx < scale3HomingResult.actions.length; stepIdx += 1) {
      liveState = vialWorld.system.step(liveState, scale3HomingResult.actions[stepIdx]!)
      assert(vialWorld.system.isViable(liveState), `Scale 3 live state viable for ${hiddenStart}`)
      trace.push(vialWorld.system.encodeObservation(vialWorld.system.observe(liveState)))
    }
    const traceKey = encodeObservationTraceKey(trace)
    const identified = scale3HomingResult.finalState.landingMap.get(traceKey)
    assert(identified === liveState, `Scale 3 landingMap uniquely identifies ${liveState}`)

    const goalBundle = buildViableGoalProblem(vialWorld.system, identified!)
    const goalProblem = adaptDetProblem<VialState, VialAction>(
      goalBundle.problem,
      () => goalBundle.actions,
      goalBundle.encodeState,
    )
    const goalResult = solveUniversalProblem(goalProblem, {
      maxExpansions: 32n,
      maxMemoryStates: 32n,
    })
    assert(
      goalResult.status === 'solved' &&
        goalResult.totalCost === 1n &&
        goalResult.finalState === 'neutralized_goal',
      `Scale 3 post-probe goal solved for ${hiddenStart}`,
    )
    const goalVerify = verifyPlanOnProblem(goalProblem, goalResult.actions)
    assert(goalVerify.valid && goalVerify.totalCost === 1n, `Scale 3 post-probe plan verified for ${hiddenStart}`)
    postProbeOutcomes.push(`${hiddenStart}->${identified}:${goalResult.actions.join(',')}`)
  }

  // Paired destructive-probe unsolvability check through the exact same universal solver
  const destructiveWorld = createDestructiveProbeWorld()
  const destructiveBundle = buildResetFreeHomingProblem(
    destructiveWorld.system,
    destructiveWorld.initialBeliefStates,
  )
  const destructiveProblem = adaptDetProblem(
    destructiveBundle.problem,
    () => destructiveBundle.actions,
    destructiveBundle.encodeState,
  )
  const destructiveResult = solveUniversalProblem(destructiveProblem, {
    maxExpansions: 32n,
    maxMemoryStates: 32n,
  })
  assert(
    destructiveResult.status === 'unsolvable' && !destructiveResult.solved,
    'Scale 3 destructive probe world is provably unsolvable under universal solver',
  )
  digestLines.push(
    `SCALE_3_BELIEF | homing=${scale3HomingResult.actions.join(',')} | chained=${postProbeOutcomes.join(';')} | destructive=${destructiveResult.status}`,
  )

  // Scale 4 (Raw-Stream Fact Discovery): 3-channel XOR parity + 12-channel raw distractor stream
  const xorSamples = buildXorParitySamples()
  const xorHandle = buildFeatureDiscoveryProblem(xorSamples, 3)
  const xorProblem = adaptDetProblem<bigint, number>(
    xorHandle.problem,
    () => xorHandle.actions,
    (maskBits) => maskBits.toString(),
  )
  const xorResult = solveUniversalProblem(xorProblem, {
    maxExpansions: 32n,
    maxMemoryStates: 32n,
  })
  const xorDiscoveredChannels = xorHandle.decodeMask(xorResult.finalState)
  const xorDirect = discoverRelevantChannels(xorSamples, 3)
  assert(xorResult.status === 'solved' && xorResult.totalCost === 2n, 'Scale 4a XOR solved at cost 2n')
  assert(arraysEqual(xorDiscoveredChannels, [0, 1]), 'Scale 4a XOR mask === [0, 1]')
  assert(arraysEqual(xorDirect.relevantChannels, [0, 1]), 'Scale 4a XOR matches discoverRelevantChannels')
  assert(xorHandle.countContradictions(xorResult.finalState) === 0n, 'Scale 4a XOR mask has 0 contradictions')
  assert(countMaskContradictions(xorSamples, 3, [0]) > 0n, 'Scale 4a dropping channel 1 creates contradictions')
  assert(countMaskContradictions(xorSamples, 3, [1]) > 0n, 'Scale 4a dropping channel 0 creates contradictions')

  const rawWorld12 = createRawDistractorStreamWorld(3n, 9n)
  const rawSamples12 = rawWorld12.collectDiagnosticSamples()
  const rawHandle12 = buildFeatureDiscoveryProblem(rawSamples12, 12)
  const rawProblem12 = adaptDetProblem<bigint, number>(
    rawHandle12.problem,
    () => rawHandle12.actions,
    (maskBits) => maskBits.toString(),
  )
  const rawResult12 = solveUniversalProblem(rawProblem12, {
    maxExpansions: 512n,
    maxMemoryStates: 512n,
  })
  const rawDiscoveredChannels12 = rawHandle12.decodeMask(rawResult12.finalState)
  const rawDirect12 = discoverRelevantChannels(rawSamples12, 12)
  assert(rawResult12.status === 'solved' && rawResult12.totalCost === 3n, 'Scale 4b 12-ch stream solved at cost 3n')
  assert(arraysEqual(rawDiscoveredChannels12, [3, 5, 10]), 'Scale 4b 12-ch mask === [3, 5, 10]')
  assert(
    arraysEqual(rawDirect12.relevantChannels, [3, 5, 10]) &&
      rawDirect12.compressionRatioNumerator === 512n,
    'Scale 4b 12-ch matches discoverRelevantChannels with 512x distractor collapse',
  )
  assert(rawHandle12.countContradictions(rawResult12.finalState) === 0n, 'Scale 4b 12-ch has 0 contradictions')
  const raw12Verify = verifyPlanOnProblem(rawProblem12, rawResult12.actions)
  assert(raw12Verify.valid && raw12Verify.totalCost === 3n, 'Scale 4b 12-ch plan verified')
  digestLines.push(
    `SCALE_4_ABSTRACTION | xor=[${xorDiscoveredChannels.join(',')}]@cost=${xorResult.totalCost} | raw12=[${rawDiscoveredChannels12.join(',')}]@cost=${rawResult12.totalCost} | collapse=${rawDirect12.compressionRatioNumerator}x`,
  )

  // Scale 5 (Autonomous Isomorphism Discovery): 4-stage Crafting Chain -> "Orbital Relay" (zero hints)
  const orbitalTwin = buildOrbitalRelayTwin(chain4)
  const isoMeta = buildIsomorphismDiscoveryProblem(
    chain4.environment,
    chain4.initialState,
    orbitalTwin.environment,
    orbitalTwin.initialState,
  )
  assert(isoMeta.preCheckStatus === 'ready', 'Scale 5 Orbital Relay preCheckStatus === ready')
  const scale5Problem = adaptDetProblem<PartialIsoState, string>(
    isoMeta.problem,
    isoMeta.availableActions,
    isoMeta.encodeState,
  )
  const scale5Result = solveUniversalProblem(scale5Problem, {
    maxExpansions: 64n,
    maxMemoryStates: 64n,
  })
  assert(scale5Result.status === 'solved' && scale5Result.solved, 'Scale 5 isomorphism discovered by universal solver')
  assert(scale5Result.totalCost === 5n, `Scale 5 discovered 5-action bijection at cost 5n (got ${scale5Result.totalCost})`)
  const scale5Verify = verifyPlanOnProblem(scale5Problem, scale5Result.actions)
  assert(scale5Verify.valid && scale5Verify.totalCost === 5n, 'Scale 5 meta-plan verified')

  const discoveredIso = isoMeta.extractIsomorphism(scale5Result.finalState)
  const discoveredActionMap = isoMeta.extractActionBijection(scale5Result.finalState)
  const isoVerification = verifyConceptWorldIsomorphism(
    discoveredIso,
    chain4.environment,
    orbitalTwin.environment,
    isoMeta.sourceReachableStates,
  )
  assert(isoVerification.valid, 'Scale 5 extracted isomorphism passes exhaustive ConceptWorld verification')
  assert(
    isoVerification.checkedStates === 10n && isoVerification.checkedTransitions === 50n,
    `Scale 5 verified exact 10-state / 50-transition bijection (got ${isoVerification.checkedStates}/${isoVerification.checkedTransitions})`,
  )
  for (const [srcAction, expectedTargetAction] of Object.entries(orbitalTwin.expectedActionMap)) {
    assert(
      discoveredActionMap[srcAction] === expectedTargetAction,
      `Scale 5 action map ${srcAction} -> ${expectedTargetAction}`,
    )
  }

  // Cross-check against standalone discoverConceptWorldIsomorphism and verify transferred skill solves Orbital Relay
  const standaloneIso = discoverConceptWorldIsomorphism(
    chain4.environment,
    chain4.initialState,
    orbitalTwin.environment,
    orbitalTwin.initialState,
  )
  assert(standaloneIso.status === 'found', 'Scale 5 standalone discoverConceptWorldIsomorphism agrees')
  const transferredOrbitalPlan = transferSkillActions(discoveredIso, scale1Result.actions)
  const orbitalProblem = adaptEnvironmentProblem(orbitalTwin.environment, orbitalTwin.initialState)
  const orbitalPlanVerify = verifyPlanOnProblem(orbitalProblem, transferredOrbitalPlan)
  assert(
    orbitalPlanVerify.valid && orbitalPlanVerify.totalCost === 4n,
    'Scale 5 transferred skill solves Orbital Relay at optimal cost 4n with 0 exploration',
  )
  digestLines.push(
    `SCALE_5_ANALOGY | status=${scale5Result.status} | checked=${isoVerification.checkedStates}states/${isoVerification.checkedTransitions}trans | expansions=${scale5Result.expansions} | transfer_cost=${orbitalPlanVerify.totalCost}`,
  )

  /* ==========================================================================
   * 2. Recursive Self-Specialization (`SelfSpecializingUniversalSolver`)
   * ======================================================================== */

  const selfSolver = new SelfSpecializingUniversalSolver(2n)
  const standardBudget = { maxExpansions: 64n, maxMemoryStates: 64n }

  // Gen 0: cold-start general solve (expansions > 0n)
  const gen0Result = selfSolver.solve('crafting_chain_4', scale1Problem, standardBudget)
  assert(gen0Result.status === 'solved' && gen0Result.solved, 'Gen 0 cold-start solved')
  assert(gen0Result.totalCost === 4n, 'Gen 0 optimal cost === 4n')
  assert(gen0Result.expansions > 0n, `Gen 0 uses general search (expansions=${gen0Result.expansions} > 0n)`)
  assert(gen0Result.usedSpecializedSolverId === undefined, 'Gen 0 has no installed specializer')
  assert(!gen0Result.staleSpecializerEvicted, 'Gen 0 triggers no stale eviction')
  assert(selfSolver.totalGeneralSolves === 1n && selfSolver.totalSpecializedHits === 0n, 'Gen 0 telemetry exact')

  // Build unseen family instances for Gen 1 certification & Gen 2 evaluation (different initial unlock prefixes)
  const chain4FromStage1: ConceptSlots = {
    ...chain4.initialState,
    stage_0: '1',
  }
  const chain4FromStage2: ConceptSlots = {
    ...chain4.initialState,
    stage_0: '1',
    stage_1: '1',
  }
  const chain4FromStage3: ConceptSlots = {
    ...chain4.initialState,
    stage_0: '1',
    stage_1: '1',
    stage_2: '1',
  }
  const chain4ProblemFrom1 = adaptEnvironmentProblem(chain4.environment, chain4FromStage1)
  const chain4ProblemFrom2 = adaptEnvironmentProblem(chain4.environment, chain4FromStage2)
  const chain4ProblemFrom3 = adaptEnvironmentProblem(chain4.environment, chain4FromStage3)

  const emitOptimalRemainingChain = (
    problem: UniversalDiscreteProblem<ConceptSlots, string>,
  ): readonly string[] => {
    const plan: string[] = []
    for (let stageIndex = 0; stageIndex < 4; stageIndex += 1) {
      if (problem.initialState[`stage_${stageIndex}`] !== '1') {
        plan.push(`unlock_stage_${stageIndex}`)
      }
    }
    return plan
  }

  const brokenCandidate: SpecializedSolverCandidate<ConceptSlots, string> = {
    id: 'broken_wrong',
    descriptionBits: 4n,
    emitPlan: () => ['unlock_stage_3'],
  }
  const suboptimalDetourCandidate: SpecializedSolverCandidate<ConceptSlots, string> = {
    id: 'suboptimal_detour',
    descriptionBits: 6n,
    emitPlan: (problem) => ['unlock_stage_3', ...emitOptimalRemainingChain(problem)],
  }
  const bloatedLookupCandidate: SpecializedSolverCandidate<ConceptSlots, string> = {
    id: 'bloated_lookup',
    descriptionBits: 64n,
    emitPlan: emitOptimalRemainingChain,
  }
  const largerValidCandidate: SpecializedSolverCandidate<ConceptSlots, string> = {
    id: 'larger_valid_optimal',
    descriptionBits: 14n,
    emitPlan: emitOptimalRemainingChain,
  }
  const compactOptimalCandidate: SpecializedSolverCandidate<ConceptSlots, string> = {
    id: 'compact_optimal',
    descriptionBits: 10n,
    emitPlan: emitOptimalRemainingChain,
  }

  const allFourCandidates = [
    brokenCandidate,
    suboptimalDetourCandidate,
    bloatedLookupCandidate,
    largerValidCandidate,
    compactOptimalCandidate,
  ]

  // Direct check of `buildSpecializationMetaProblem` + `solveUniversalProblem`
  const directMetaProblem = buildSpecializationMetaProblem(
    [
      { problem: scale1Problem, optimalCost: 4n },
      { problem: chain4ProblemFrom1, optimalCost: 3n },
    ],
    allFourCandidates,
    16n,
  )
  const directMetaResult = solveUniversalProblem(directMetaProblem, standardBudget)
  assert(
    directMetaResult.status === 'solved' &&
      directMetaResult.finalState.kind === 'candidate' &&
      directMetaResult.finalState.candidate.id === 'compact_optimal' &&
      directMetaResult.totalCost === 10n,
    'Direct buildSpecializationMetaProblem selects ONLY compact_optimal at cost 10n',
  )

  // Gen 1: specializeForFamily compiles compact_optimal and rejects broken, suboptimal, bloated
  const gen1Result = selfSolver.specializeForFamily(
    'crafting_chain_4',
    [scale1Problem, chain4ProblemFrom1],
    allFourCandidates,
    standardBudget,
    standardBudget,
    16n,
  )
  assert(gen1Result.status === 'compiled', `Gen 1 specialization compiled (got ${gen1Result.status})`)
  assert(gen1Result.specializer?.id === 'compact_optimal', 'Gen 1 installed compact_optimal')
  assert(selfSolver.totalSpecializationsCompiled === 1n, 'Gen 1 compiled count === 1n')
  assert(
    selfSolver.getInstalledSpecializerId('crafting_chain_4') === 'compact_optimal',
    'Gen 1 registry records compact_optimal',
  )

  // Gen 2: fresh unseen family instances solved at expansions === 0n with exact optimal cost
  const gen2InstanceA = selfSolver.solve('crafting_chain_4', chain4ProblemFrom2, standardBudget)
  assert(gen2InstanceA.status === 'solved' && gen2InstanceA.solved, 'Gen 2 unseen instance A solved')
  assert(gen2InstanceA.expansions === 0n, 'Gen 2 unseen instance A uses 0n expansions')
  assert(gen2InstanceA.usedSpecializedSolverId === 'compact_optimal', 'Gen 2 instance A used compact_optimal')
  assert(gen2InstanceA.totalCost === 2n, 'Gen 2 instance A exact optimal cost === 2n')
  assert(!gen2InstanceA.staleSpecializerEvicted, 'Gen 2 instance A no stale eviction')
  assert(verifyPlanOnProblem(chain4ProblemFrom2, gen2InstanceA.actions).valid, 'Gen 2 instance A plan verified')

  const gen2InstanceB = selfSolver.solve('crafting_chain_4', chain4ProblemFrom3, standardBudget)
  assert(gen2InstanceB.status === 'solved' && gen2InstanceB.expansions === 0n, 'Gen 2 unseen instance B solved at 0n expansions')
  assert(gen2InstanceB.usedSpecializedSolverId === 'compact_optimal', 'Gen 2 instance B used compact_optimal')
  assert(gen2InstanceB.totalCost === 1n, 'Gen 2 instance B exact optimal cost === 1n')
  assert(selfSolver.totalSpecializedHits === 2n, 'Gen 2 totalSpecializedHits === 2n')

  // Live Shift Resilience: compile on Protocol Relay regime 0 -> mutate to regime 1 -> evict & recover
  const relayWorld = createShiftingProtocolRelayWorld()
  const relayProblem = adaptEnvironmentProblem(relayWorld.environment, relayWorld.initialState)
  const protocolV1Candidate: SpecializedSolverCandidate<ConceptSlots, string> = {
    id: 'protocol_v1_rule',
    descriptionBits: 8n,
    emitPlan: () => ['open_channel', 'perform_handshake', 'verify_key', 'send_v1'],
  }
  const relaySpec = selfSolver.specializeForFamily(
    'protocol_relay',
    [relayProblem],
    [protocolV1Candidate],
    standardBudget,
    standardBudget,
    16n,
  )
  assert(relaySpec.status === 'compiled' && relaySpec.specializer?.id === 'protocol_v1_rule', 'Protocol v1 specializer compiled')

  const preShiftHit = selfSolver.solve('protocol_relay', relayProblem, standardBudget)
  assert(
    preShiftHit.status === 'solved' &&
      preShiftHit.expansions === 0n &&
      preShiftHit.usedSpecializedSolverId === 'protocol_v1_rule',
    'Pre-shift protocol relay solved via specializer at 0n expansions',
  )

  // Live mutation: regime switches 0 -> 1 (`send_v1` now fails, `send_v2` required)
  relayWorld.setProtocolRegime(1)
  const postShiftRecovery = selfSolver.solve('protocol_relay', relayProblem, standardBudget)
  assert(postShiftRecovery.staleSpecializerEvicted === true, 'Live shift evicted stale protocol_v1_rule specializer')
  assert(postShiftRecovery.usedSpecializedSolverId === undefined, 'Live shift fell back to general solver')
  assert(postShiftRecovery.status === 'solved' && postShiftRecovery.totalCost === 4n, 'Live shift recovered via general solver at cost 4n')
  assert(postShiftRecovery.expansions > 0n, 'Live shift recovery ran general search')
  assert(
    arraysEqual(postShiftRecovery.actions, ['open_channel', 'perform_handshake', 'verify_key', 'send_v2']),
    'Live shift recovery discovered send_v2',
  )
  assert(selfSolver.totalStaleSpecializersEvicted === 1n, 'totalStaleSpecializersEvicted === 1n')
  assert(selfSolver.getInstalledSpecializerId('protocol_relay') === undefined, 'Evicted protocol_relay removed from registry')

  // Bounded LRU Eviction: maxSpecializedSolvers = 2n, install 3 families with touch ordering
  const lruSolver = new SelfSpecializingUniversalSolver(2n)
  const makeTrivialSpec = (id: string, plan: readonly string[]): SpecializedSolverCandidate<ConceptSlots, string> => ({
    id,
    descriptionBits: 8n,
    emitPlan: () => plan,
  })
  const famA = createParametricCraftingChainWorld(2n, false)
  const famB = createParametricCraftingChainWorld(3n, false)
  const famC = createParametricCraftingChainWorld(4n, false)
  const probA = adaptEnvironmentProblem(famA.environment, famA.initialState)
  const probB = adaptEnvironmentProblem(famB.environment, famB.initialState)
  const probC = adaptEnvironmentProblem(famC.environment, famC.initialState)

  assert(
    lruSolver.specializeForFamily(
      'fam_a',
      [probA],
      [makeTrivialSpec('spec_a', famA.expectedOptimalActions)],
      standardBudget,
      standardBudget,
      16n,
    ).status === 'compiled',
    'LRU install fam_a compiled',
  )
  assert(
    lruSolver.specializeForFamily(
      'fam_b',
      [probB],
      [makeTrivialSpec('spec_b', famB.expectedOptimalActions)],
      standardBudget,
      standardBudget,
      16n,
    ).status === 'compiled',
    'LRU install fam_b compiled',
  )
  assert(arraysEqual(lruSolver.getInstalledFamilies(), ['fam_a', 'fam_b']), 'LRU registry holds [fam_a, fam_b]')

  // Touch fam_a so fam_b becomes least-recently-used
  const touchA = lruSolver.solve('fam_a', probA, standardBudget)
  assert(touchA.usedSpecializedSolverId === 'spec_a' && touchA.expansions === 0n, 'LRU touch fam_a hit')
  assert(arraysEqual(lruSolver.getInstalledFamilies(), ['fam_b', 'fam_a']), 'LRU order updated to [fam_b, fam_a]')

  // Install fam_c -> evicts fam_b, retains capacity <= 2n
  assert(
    lruSolver.specializeForFamily(
      'fam_c',
      [probC],
      [makeTrivialSpec('spec_c', famC.expectedOptimalActions)],
      standardBudget,
      standardBudget,
      16n,
    ).status === 'compiled',
    'LRU install fam_c compiled',
  )
  assert(
    BigInt(lruSolver.getInstalledFamilies().length) <= 2n &&
      arraysEqual(lruSolver.getInstalledFamilies(), ['fam_a', 'fam_c']),
    'LRU evicted fam_b and preserved exact capacity <= 2n ([fam_a, fam_c])',
  )
  assert(lruSolver.getInstalledSpecializerId('fam_b') === undefined, 'LRU fam_b evicted cleanly')
  digestLines.push(
    `SELF_SPECIALIZATION | gen0_exp=${gen0Result.expansions} | gen1=${gen1Result.specializer?.id} | gen2_exp=${gen2InstanceA.expansions}/${gen2InstanceB.expansions} | shift_evicted=${postShiftRecovery.staleSpecializerEvicted} | lru=[${lruSolver.getInstalledFamilies().join(',')}]`,
  )

  /* ==========================================================================
   * 3. Paired Fail-Closed Negative Controls & Strict Input Validation Guards
   * ======================================================================== */

  // Negative Control A: candidate pool with ONLY broken / suboptimal / over-B_dl candidates
  const failClosedSolver = new SelfSpecializingUniversalSolver(2n)
  const badPoolResult = failClosedSolver.specializeForFamily(
    'crafting_chain_4',
    [scale1Problem, chain4ProblemFrom1],
    [brokenCandidate, suboptimalDetourCandidate, bloatedLookupCandidate],
    standardBudget,
    standardBudget,
    16n,
  )
  assert(
    badPoolResult.status === 'no_valid_specializer' && badPoolResult.specializer === undefined,
    `Negative control A rejects bad pool (got ${badPoolResult.status})`,
  )
  assert(
    failClosedSolver.getInstalledSpecializerId('crafting_chain_4') === undefined &&
      failClosedSolver.totalSpecializationsCompiled === 0n,
    'Negative control A never installs an unverified or over-budget specializer',
  )

  // Negative Control B: meta-budget exhaustion in specializeForFamily
  const starvedMetaResult = failClosedSolver.specializeForFamily(
    'crafting_chain_4',
    [scale1Problem],
    [compactOptimalCandidate],
    standardBudget,
    { maxExpansions: 1n, maxMemoryStates: 1n },
    16n,
  )
  assert(
    starvedMetaResult.status === 'budget_exhausted',
    `Negative control B starved meta-budget reports budget_exhausted (got ${starvedMetaResult.status})`,
  )

  // Negative Control C: expansion_budget_exhausted, memory_budget_exhausted, and unsolvable cyclic lock
  const expCapped = solveUniversalProblem(scale1Problem, {
    maxExpansions: 1n,
    maxMemoryStates: 64n,
  })
  assert(
    expCapped.status === 'expansion_budget_exhausted' && !expCapped.solved,
    'Negative control C1: maxExpansions=1n -> expansion_budget_exhausted',
  )

  const memCapped = solveUniversalProblem(scale1Problem, {
    maxExpansions: 64n,
    maxMemoryStates: 1n,
  })
  assert(
    memCapped.status === 'memory_budget_exhausted' && !memCapped.solved,
    'Negative control C2: maxMemoryStates=1n -> memory_budget_exhausted',
  )

  const cyclicLockProblem: UniversalDiscreteProblem<'locked_a' | 'locked_b', 'toggle'> = {
    initialState: 'locked_a',
    encodeState: (state) => state,
    actionsFor: () => ['toggle'],
    step: (state) => ({ nextState: state === 'locked_a' ? 'locked_b' : 'locked_a', cost: 1n }),
    isGoal: () => false,
  }
  const cyclicLockResult = solveUniversalProblem(cyclicLockProblem, {
    maxExpansions: 32n,
    maxMemoryStates: 32n,
  })
  assert(
    cyclicLockResult.status === 'unsolvable' && !cyclicLockResult.solved,
    'Negative control C3: unsolvable cyclic lock -> unsolvable',
  )

  const refUnsolvableResult = failClosedSolver.specializeForFamily(
    'cyclic_lock',
    [cyclicLockProblem],
    [{ id: 'noop', descriptionBits: 4n, emitPlan: () => ['toggle'] as const }],
    { maxExpansions: 32n, maxMemoryStates: 32n },
    standardBudget,
    16n,
  )
  assert(
    refUnsolvableResult.status === 'reference_unsolvable',
    'Negative control C4: unsolvable reference problem -> reference_unsolvable',
  )

  // Negative Control D: non-viable initial state fails closed cleanly
  const deadStartProblem: UniversalDiscreteProblem<'dead', 'act'> = {
    initialState: 'dead',
    encodeState: (s) => s,
    actionsFor: () => ['act'],
    step: () => ({ nextState: 'dead', cost: 1n }),
    isViable: () => false,
    isGoal: () => true,
  }
  const deadStartResult = solveUniversalProblem(deadStartProblem, standardBudget)
  assert(deadStartResult.status === 'unsolvable' && !deadStartResult.solved, 'Non-viable initial state is unsolvable')
  assert(!verifyPlanOnProblem(deadStartProblem, []).valid, 'verifyPlanOnProblem rejects non-viable initial state')

  // Negative Control E: fail-closed optimality under maxMemoryStates truncation (Witness A & B)
  type TruncState = 'S' | 'G' | 'A' | 'B'
  type TruncAct = 'toG' | 'toA' | 'toB' | 'finish'
  const truncationTrapProblem: UniversalDiscreteProblem<TruncState, TruncAct> = {
    initialState: 'S',
    encodeState: (s) => s,
    actionsFor: (s) => (s === 'S' ? ['toG', 'toA', 'toB'] : s === 'B' ? ['finish'] : []),
    step: (s, a) => {
      if (s === 'S' && a === 'toG') return { nextState: 'G', cost: 100n }
      if (s === 'S' && a === 'toA') return { nextState: 'A', cost: 1n }
      if (s === 'S' && a === 'toB') return { nextState: 'B', cost: 1n }
      if (s === 'B' && a === 'finish') return { nextState: 'G', cost: 1n }
      return undefined
    },
    isGoal: (s) => s === 'G',
  }
  const truncatedResult = solveUniversalProblem(truncationTrapProblem, {
    maxExpansions: 10n,
    maxMemoryStates: 3n,
  })
  assert(
    truncatedResult.status === 'memory_budget_exhausted' && !truncatedResult.solved,
    'solveUniversalProblem fails closed instead of returning cost-100 suboptimal path after dropping cost-1 state B',
  )
  const fullMemoryResult = solveUniversalProblem(truncationTrapProblem, {
    maxExpansions: 10n,
    maxMemoryStates: 4n,
  })
  assert(
    fullMemoryResult.status === 'solved' && fullMemoryResult.totalCost === 2n,
    'With maxMemoryStates=4, solveUniversalProblem finds exact optimal cost-2 path S->B->G',
  )

  const tightMetaTruncated = selfSolver.specializeForFamily(
    'truncated_meta_test',
    [scale1Problem],
    [largerValidCandidate, compactOptimalCandidate],
    standardBudget,
    { maxExpansions: 10n, maxMemoryStates: 2n },
    16n,
  )
  assert(
    tightMetaTruncated.status === 'budget_exhausted',
    'specializeForFamily fails closed under maxMemoryStates=2 rather than installing 14-bit candidate over dropped 10-bit candidate',
  )

  // Negative Control F: inadmissible action rejected by verifyPlanOnProblem & buildSpecializationMetaProblem
  const cheatGuardProblem: UniversalDiscreteProblem<number, 'legal' | 'cheat'> = {
    initialState: 0,
    encodeState: (s) => s.toString(),
    actionsFor: () => ['legal'],
    step: (_s, action) => (action === 'cheat' ? { nextState: 1, cost: 0n } : { nextState: 1, cost: 10n }),
    isGoal: (s) => s === 1,
  }
  assert(
    !verifyPlanOnProblem(cheatGuardProblem, ['cheat'] as const).valid,
    'verifyPlanOnProblem strictly rejects inadmissible action outside actionsFor',
  )
  assert(
    verifyPlanOnProblem(cheatGuardProblem, ['legal'] as const).valid,
    'verifyPlanOnProblem accepts admissible legal action',
  )
  const cheatCandidate: SpecializedSolverCandidate<number, 'legal' | 'cheat'> = {
    id: 'cheat_candidate',
    descriptionBits: 2n,
    emitPlan: () => ['cheat'],
  }
  const cheatMeta = buildSpecializationMetaProblem(
    [{ problem: cheatGuardProblem, optimalCost: 10n }],
    [cheatCandidate],
    16n,
  )
  assert(
    solveUniversalProblem(cheatMeta, standardBudget).status === 'unsolvable',
    'buildSpecializationMetaProblem rejects inadmissible cheating candidate',
  )

  // Negative Control G: SelfSpecializingUniversalSolver validates budget & already-at-goal even on cache hit
  const alreadyGoalSolver = new SelfSpecializingUniversalSolver(2n)
  const noopDetourCandidate: SpecializedSolverCandidate<'g', 'noop'> = {
    id: 'noop_detour',
    descriptionBits: 4n,
    emitPlan: () => ['noop'],
  }
  const alreadyGoalProblem: UniversalDiscreteProblem<'g', 'noop'> = {
    initialState: 'g',
    encodeState: (s) => s,
    actionsFor: () => ['noop'],
    step: () => ({ nextState: 'g', cost: 5n }),
    isGoal: (s) => s === 'g',
  }
  assertRangeError(
    () => selfSolver.solve('crafting_chain_4', chain4ProblemFrom2, { maxExpansions: 0n, maxMemoryStates: 10n }),
    'SelfSpecializingUniversalSolver.solve validates maxExpansions even on cached family hit',
  )
  assertRangeError(
    () => selfSolver.solve('crafting_chain_4', chain4ProblemFrom2, { maxExpansions: 10n, maxMemoryStates: 0n }),
    'SelfSpecializingUniversalSolver.solve validates maxMemoryStates even on cached family hit',
  )
  const atGoalRes = alreadyGoalSolver.solve('at_goal_fam', alreadyGoalProblem, standardBudget)
  assert(
    atGoalRes.status === 'solved' && atGoalRes.totalCost === 0n && atGoalRes.actions.length === 0,
    'SelfSpecializingUniversalSolver returns 0-cost empty plan when initialState is already a viable goal',
  )
  assert(
    alreadyGoalSolver.specializeForFamily(
      'at_goal_fam',
      [alreadyGoalProblem],
      [noopDetourCandidate],
      standardBudget,
      standardBudget,
      16n,
    ).status === 'no_valid_specializer',
    'Specialization rejects cost-5 detour candidate when optimal cost is 0n',
  )

  // Strict RangeError input validation guards
  assertRangeError(
    () => solveUniversalProblem(scale1Problem, { maxExpansions: 0n, maxMemoryStates: 10n }),
    'solveUniversalProblem maxExpansions = 0n',
  )
  assertRangeError(
    () => solveUniversalProblem(scale1Problem, { maxExpansions: 10n, maxMemoryStates: 0n }),
    'solveUniversalProblem maxMemoryStates = 0n',
  )
  const negativeCostProblem: UniversalDiscreteProblem<number, number> = {
    initialState: 0,
    encodeState: (s) => s.toString(),
    actionsFor: () => [1],
    step: () => ({ nextState: 1, cost: -1n }),
    isGoal: (s) => s === 1,
  }
  assertRangeError(
    () => solveUniversalProblem(negativeCostProblem, standardBudget),
    'solveUniversalProblem negative transition cost',
  )
  assertRangeError(
    () => verifyPlanOnProblem(negativeCostProblem, [1]),
    'verifyPlanOnProblem negative transition cost',
  )
  assertRangeError(
    () => buildSpecializationMetaProblem([], allFourCandidates, 16n),
    'buildSpecializationMetaProblem empty certifiedReferences',
  )
  assertRangeError(
    () => buildSpecializationMetaProblem([{ problem: scale1Problem, optimalCost: 4n }], allFourCandidates, 0n),
    'buildSpecializationMetaProblem maxDescriptionBits = 0n',
  )
  assertRangeError(
    () =>
      buildSpecializationMetaProblem(
        [{ problem: scale1Problem, optimalCost: 4n }],
        [{ id: 'zero_bits', descriptionBits: 0n, emitPlan: () => [] }],
        16n,
      ),
    'buildSpecializationMetaProblem candidate descriptionBits = 0n',
  )
  assertRangeError(
    () =>
      buildSpecializationMetaProblem(
        [{ problem: scale1Problem, optimalCost: 4n }],
        [brokenCandidate, brokenCandidate],
        16n,
      ),
    'buildSpecializationMetaProblem duplicate candidate id',
  )
  assertRangeError(
    () => new SelfSpecializingUniversalSolver(0n),
    'SelfSpecializingUniversalSolver maxSpecializedSolvers = 0n',
  )
  assertRangeError(
    () =>
      selfSolver.specializeForFamily(
        'empty_refs',
        [],
        allFourCandidates,
        standardBudget,
        standardBudget,
        16n,
      ),
    'specializeForFamily empty referenceProblems',
  )

  digestLines.push(
    `NEGATIVE_CONTROLS | bad_pool=${badPoolResult.status} | starved_meta=${starvedMetaResult.status} | exp_cap=${expCapped.status} | mem_cap=${memCapped.status} | cyclic=${cyclicLockResult.status}`,
  )

  return digestLines.join('\n')
}

const firstRunDigest = runVerificationPass()
const firstRunAssertions = assertions
const secondRunDigest = runVerificationPass()
assert(firstRunDigest === secondRunDigest, 'bit-identical deterministic replay across independent runs')

console.log(firstRunDigest)
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=11 (scales=5, chain_depth=4, sensor_channels=5, raw_stream_channels=12, raw_causal_depth=3, lru_capacity=2, max_dl_bits=16, candidates=5, standard_exp_cap=64, raw12_exp_cap=512, negative_controls=9) | regulators=none (exact bigint integer costs and budgets, zero floats, zero PRNGs, zero Math.*)',
)
console.log(
  `PASS universal-solver | assertions_per_pass=${firstRunAssertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
