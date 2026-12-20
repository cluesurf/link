/**
 * Deterministic Verification Lab: Parametric Concept Universe Suite & Schema Transfer
 *
 * Pure-discrete, 100% deterministic verification of all five decoupled concept-world families,
 * structural isomorphism verification, zero-exploration schema transfer, and paired fail-closed
 * negative controls.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 */

import { AdaptiveGeneralAgent } from '../../code/base/adaptive-intelligence'
import {
  type ConceptOperator,
  type ConceptSlots,
  type ConceptUniverseSpecification,
  createConceptUniverseEnvironment,
} from '../../code/base/concept-universe'
import { type DetProblem, executeActions } from '../../code/base/intelligence-foundation'
import {
  createCyclicLockNegativeControlWorld,
  createIsomorphicTwinWorld,
  createLatentLockChamberWorld,
  createParametricCraftingChainWorld,
  createShiftingProtocolRelayWorld,
  executeTransferredSkill,
  transferSkillActions,
  verifyConceptWorldIsomorphism,
} from '../../code/base/parametric-concept-worlds'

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

function runVerificationPass(): string {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Parametric Crafting Chain World Family (depth = 2, 3, 4, 5)
   * ======================================================================== */
  const depths: readonly bigint[] = [2n, 3n, 4n, 5n]
  for (let index = 0; index < depths.length; index += 1) {
    const depth = depths[index]!
    const world = createParametricCraftingChainWorld(depth, true)
    assert(world.expectedOptimalSteps === depth, `chain depth=${depth} expectedOptimalSteps matches`)
    assert(world.goalSlot === `stage_${(depth - 1n).toString()}`, `chain depth=${depth} goalSlot matches`)
    assert(world.goalValue === '1', `chain depth=${depth} goalValue is 1`)

    const agent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
      maxSkillCapacity: 4n,
      skillDwellThreshold: 1n,
      maxPlanningExpansions: 256n,
      subgoalPredicates: world.subgoalPredicates,
    })

    const episodeOne = agent.solveEpisode(world.environment, world.initialState, 128n)
    assert(episodeOne.solved, `chain depth=${depth} episode 1 solved`)
    assert(episodeOne.finalState['collapsed'] === '0', `chain depth=${depth} episode 1 stayed viable`)
    assert(
      episodeOne.finalState[world.goalSlot] === world.goalValue,
      `chain depth=${depth} episode 1 reached goal slot`,
    )
    assert(episodeOne.trapActionsBlocked >= 1n, `chain depth=${depth} blocked trap operator`)
    assert(episodeOne.explorationSteps >= depth, `chain depth=${depth} cold start explored >= depth`)
    assert(episodeOne.shiftResetsTriggered === 0n, `chain depth=${depth} stationary world had 0 shift resets`)
    assert(episodeOne.aliasSplitsTriggered === 0n, `chain depth=${depth} observable world had 0 alias splits`)

    const episodeTwo = agent.solveEpisode(world.environment, world.initialState, 32n)
    assert(episodeTwo.solved, `chain depth=${depth} episode 2 solved`)
    assert(episodeTwo.usedCachedSkill, `chain depth=${depth} episode 2 used cached skill`)
    assert(episodeTwo.explorationSteps === 0n, `chain depth=${depth} episode 2 used 0 exploration steps`)
    assert(
      episodeTwo.totalExecutionCost === depth,
      `chain depth=${depth} episode 2 exact optimal execution cost`,
    )
    assert(
      episodeTwo.actionsTaken.join(',') === world.expectedOptimalActions.join(','),
      `chain depth=${depth} episode 2 replayed exact optimal action sequence`,
    )

    digestLines.push(
      `chain:${depth.toString()}:ep1_exp=${episodeOne.explorationSteps.toString()}:ep2_cost=${episodeTwo.totalExecutionCost.toString()}`,
    )
  }

  /* ==========================================================================
   * 2. Latent Lock Chamber World Family (probeDepth = 1, 2, 3)
   * ======================================================================== */
  const probeDepths: readonly bigint[] = [1n, 2n, 3n]
  for (let index = 0; index < probeDepths.length; index += 1) {
    const probeDepth = probeDepths[index]!
    const chamber = createLatentLockChamberWorld(probeDepth)
    const alphaStart = chamber.aliasedPair[0]
    const betaStart = chamber.aliasedPair[1]

    assert(
      chamber.distinguishingProbe.length === Number(probeDepth),
      `chamber probeDepth=${probeDepth} distinguishingProbe length matches`,
    )
    assert(
      chamber.environment.observe(alphaStart) === chamber.environment.observe(betaStart),
      `chamber probeDepth=${probeDepth} initial aliased pair shares identical coarse observation`,
    )
    assert(
      chamber.environment.encodeState(alphaStart) !== chamber.environment.encodeState(betaStart),
      `chamber probeDepth=${probeDepth} initial aliased pair has distinct concrete encodings`,
    )

    // Verify strict prefixes keep coarse observations identical and final probe step separates them
    let alphaCursor = alphaStart
    let betaCursor = betaStart
    for (let stepIndex = 0; stepIndex < chamber.distinguishingProbe.length; stepIndex += 1) {
      const probeAction = chamber.distinguishingProbe[stepIndex]!
      const alphaOutcome = chamber.environment.step(alphaCursor, probeAction)
      const betaOutcome = chamber.environment.step(betaCursor, probeAction)
      assert(alphaOutcome !== undefined && betaOutcome !== undefined, `probe step ${stepIndex + 1} defined`)
      alphaCursor = alphaOutcome!.nextState
      betaCursor = betaOutcome!.nextState
      const isFinalProbeStep = stepIndex === chamber.distinguishingProbe.length - 1
      if (!isFinalProbeStep) {
        assert(
          chamber.environment.observe(alphaCursor) === chamber.environment.observe(betaCursor),
          `chamber probeDepth=${probeDepth} prefix step ${stepIndex + 1} preserves coarse aliasing`,
        )
      } else {
        assert(
          chamber.environment.observe(alphaCursor) !== chamber.environment.observe(betaCursor),
          `chamber probeDepth=${probeDepth} full probe separates aliased pair via pure observation`,
        )
      }
    }

    const agent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
      maxSkillCapacity: 4n,
      skillDwellThreshold: 1n,
      maxPlanningExpansions: 256n,
    })

    const alphaEpisode = agent.solveEpisode(chamber.environment, alphaStart, 128n)
    assert(alphaEpisode.solved, `chamber probeDepth=${probeDepth} alpha solved`)
    assert(alphaEpisode.finalState['vault_opened'] === '1', `chamber probeDepth=${probeDepth} alpha opened vault`)
    assert(alphaEpisode.finalState['collapsed'] === '0', `chamber probeDepth=${probeDepth} alpha stayed viable`)
    assert(alphaEpisode.trapActionsBlocked >= 1n, `chamber probeDepth=${probeDepth} alpha blocked trap`)

    const betaEpisode = agent.solveEpisode(chamber.environment, betaStart, 128n)
    assert(betaEpisode.solved, `chamber probeDepth=${probeDepth} beta solved`)
    assert(betaEpisode.finalState['vault_opened'] === '1', `chamber probeDepth=${probeDepth} beta opened vault`)
    assert(betaEpisode.finalState['collapsed'] === '0', `chamber probeDepth=${probeDepth} beta stayed viable`)
    assert(
      agent.totalAliasSplits >= 1n,
      `chamber probeDepth=${probeDepth} resolved hidden-state aliasing via alias_split`,
    )
    assert(
      agent.totalShiftResets === 0n,
      `chamber probeDepth=${probeDepth} triggered 0 spurious shift_reset events`,
    )

    digestLines.push(
      `chamber:${probeDepth.toString()}:splits=${agent.totalAliasSplits.toString()}:alpha_cost=${alphaEpisode.totalExecutionCost.toString()}:beta_cost=${betaEpisode.totalExecutionCost.toString()}`,
    )
  }

  /* ==========================================================================
   * 3. Shifting Protocol Relay World (live setProtocolRegime 0 -> 1)
   * ======================================================================== */
  const protocolWorld = createShiftingProtocolRelayWorld()
  assert(protocolWorld.getProtocolRegime() === 0, 'protocol relay initializes in regime 0')

  const protocolAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 4n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 256n,
  })

  const regimeZeroFirst = protocolAgent.solveEpisode(
    protocolWorld.environment,
    protocolWorld.initialState,
    128n,
  )
  assert(regimeZeroFirst.solved, 'protocol relay regime 0 episode 1 solved')
  assert(regimeZeroFirst.finalState['packet_sent'] === '1', 'protocol relay regime 0 sent packet')
  assert(regimeZeroFirst.finalState['corrupted'] === '0', 'protocol relay regime 0 stayed viable')
  assert(regimeZeroFirst.trapActionsBlocked >= 1n, 'protocol relay regime 0 blocked corrupt_frame trap')

  const regimeZeroReplay = protocolAgent.solveEpisode(
    protocolWorld.environment,
    protocolWorld.initialState,
    32n,
  )
  assert(regimeZeroReplay.solved && regimeZeroReplay.usedCachedSkill, 'protocol relay regime 0 replayed cached skill')
  assert(regimeZeroReplay.totalExecutionCost === 4n, 'protocol relay regime 0 exact 4-step cost')
  assert(regimeZeroReplay.explorationSteps === 0n, 'protocol relay regime 0 replay used 0 exploration steps')

  // Trigger live protocol rule shift from send_v1 -> send_v2
  protocolWorld.setProtocolRegime(1)
  assert(protocolWorld.getProtocolRegime() === 1, 'protocol relay shifted to regime 1')

  const regimeOneRecovery = protocolAgent.solveEpisode(
    protocolWorld.environment,
    protocolWorld.initialState,
    128n,
  )
  assert(regimeOneRecovery.solved, 'protocol relay regime 1 recovery solved')
  assert(regimeOneRecovery.finalState['packet_sent'] === '1', 'protocol relay regime 1 sent packet via send_v2')
  assert(regimeOneRecovery.finalState['corrupted'] === '0', 'protocol relay regime 1 stayed viable')
  assert(
    regimeOneRecovery.shiftResetsTriggered >= 1n,
    'protocol relay regime 1 triggered >= 1 shift_reset on live dynamics contradiction',
  )

  const regimeOneConsolidate = protocolAgent.solveEpisode(
    protocolWorld.environment,
    protocolWorld.initialState,
    128n,
  )
  assert(regimeOneConsolidate.solved, 'protocol relay regime 1 consolidation re-learns clean prefix and distills skill')
  assert(
    regimeOneConsolidate.shiftResetsTriggered === 0n,
    'protocol relay regime 1 consolidation triggers 0 additional shift resets',
  )

  const regimeOneReplay = protocolAgent.solveEpisode(
    protocolWorld.environment,
    protocolWorld.initialState,
    32n,
  )
  assert(regimeOneReplay.solved && regimeOneReplay.usedCachedSkill, 'protocol relay regime 1 replayed updated skill')
  assert(regimeOneReplay.explorationSteps === 0n, 'protocol relay regime 1 replay used 0 exploration steps')
  assert(regimeOneReplay.totalExecutionCost === 4n, 'protocol relay regime 1 exact 4-step cost')
  assert(
    regimeOneReplay.actionsTaken[regimeOneReplay.actionsTaken.length - 1] === 'send_v2',
    'protocol relay regime 1 updated skill uses send_v2',
  )

  digestLines.push(
    `protocol:resets=${regimeOneRecovery.shiftResetsTriggered.toString()}:r0_cost=${regimeZeroReplay.totalExecutionCost.toString()}:r1_cost=${regimeOneReplay.totalExecutionCost.toString()}`,
  )

  /* ==========================================================================
   * 4. Isomorphic Twin World & Zero-Exploration Schema Transfer ("Orbital Relay")
   * ======================================================================== */
  const sourceChain = createParametricCraftingChainWorld(4n, true)
  const slotRenameMap: Readonly<Record<string, string>> = {
    stage_0: 'solar_array',
    stage_1: 'comms_bus',
    stage_2: 'thruster_ring',
    stage_3: 'orbital_lock',
    collapsed: 'hull_breach',
  }
  const actionRenameMap: Readonly<Record<string, string>> = {
    unstable_shortcut: 'vent_core',
    unlock_stage_0: 'deploy_solar_array',
    unlock_stage_1: 'boot_comms_bus',
    unlock_stage_2: 'prime_thruster_ring',
    unlock_stage_3: 'engage_orbital_lock',
  }
  const valueRenameMap: Readonly<Record<string, string>> = {
    '0': 'standby',
    '1': 'nominal',
  }

  const orbitalRelayTwin = createIsomorphicTwinWorld(
    sourceChain.specification,
    slotRenameMap,
    actionRenameMap,
    valueRenameMap,
  )

  // Exhaustively enumerate ALL reachable states of the 4-stage source chain via deterministic BFS
  // (5 viable stages 0..4 plus all 5 stage-specific collapsed states = 10 reachable states)
  const sampleSourceStates: ConceptSlots[] = []
  const seenSourceKeys = new Set<string>()
  const frontierQueue: ConceptSlots[] = [sourceChain.initialState]
  seenSourceKeys.add(sourceChain.environment.encodeState(sourceChain.initialState))
  for (let queueIndex = 0; queueIndex < frontierQueue.length; queueIndex += 1) {
    const currentState = frontierQueue[queueIndex]!
    sampleSourceStates.push(currentState)
    for (
      let actionIndex = 0;
      actionIndex < sourceChain.environment.actions.length;
      actionIndex += 1
    ) {
      const actionName = sourceChain.environment.actions[actionIndex]!
      const outcome = sourceChain.environment.step(currentState, actionName)
      if (outcome === undefined) continue
      const nextKey = sourceChain.environment.encodeState(outcome.nextState)
      if (!seenSourceKeys.has(nextKey)) {
        seenSourceKeys.add(nextKey)
        frontierQueue.push(outcome.nextState)
      }
    }
  }
  assert(sampleSourceStates.length === 10, 'BFS enumerated all 10 reachable states (5 viable + 5 collapsed)')

  const isomorphismReport = verifyConceptWorldIsomorphism(
    orbitalRelayTwin.isomorphism,
    sourceChain.environment,
    orbitalRelayTwin.environment,
    sampleSourceStates,
  )
  assert(
    isomorphismReport.valid,
    `Orbital Relay isomorphism verification passed 100%: ${isomorphismReport.failures.join('; ')}`,
  )
  assert(isomorphismReport.checkedStates === 10n, 'checked all 10 reachable source states')
  assert(isomorphismReport.checkedTransitions === 50n, 'checked all 10 * 5 = 50 state-action transitions')
  assert(isomorphismReport.failures.length === 0, 'zero isomorphism verification failures')

  // Train source agent on source 4-stage crafting chain and extract distilled skill
  const sourceAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 4n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 256n,
    subgoalPredicates: sourceChain.subgoalPredicates,
  })
  const sourceEpisode = sourceAgent.solveEpisode(sourceChain.environment, sourceChain.initialState, 128n)
  assert(sourceEpisode.solved, 'source 4-stage chain solved')
  const learnedSourceSkills = sourceAgent.getSkillLibrary()
  assert(learnedSourceSkills.length === 1, 'source agent distilled exactly 1 optimal skill')
  const sourceSkillActions = learnedSourceSkills[0]!.actions
  assert(sourceSkillActions.length === 4, 'source distilled skill has exact length 4')

  // Transfer schema into unseen Orbital Relay twin world and solve with ZERO exploration
  const orbitalInitialState = orbitalRelayTwin.isomorphism.mapState(sourceChain.initialState)
  const transferredActions = transferSkillActions(orbitalRelayTwin.isomorphism, sourceSkillActions)
  assert(
    transferredActions.join(',') ===
      'deploy_solar_array,boot_comms_bus,prime_thruster_ring,engage_orbital_lock',
    'transferred action schema matches exact Orbital Relay operator vocabulary',
  )

  const transferExecution = executeTransferredSkill(
    orbitalRelayTwin.environment,
    orbitalInitialState,
    transferredActions,
  )
  assert(transferExecution.solved, 'transferred skill solved unseen Orbital Relay twin world')
  assert(transferExecution.explorationSteps === 0n, 'transferred skill required EXACTLY 0 exploration steps')
  assert(transferExecution.executedSteps === 4n, 'transferred skill executed exact 4 steps')
  assert(transferExecution.totalExecutionCost === 4n, 'transferred skill preserved exact cost 4')
  assert(
    transferExecution.finalState['orbital_lock'] === 'nominal' &&
      transferExecution.finalState['hull_breach'] === 'standby',
    'transferred skill reached viable Orbital Relay goal state',
  )
  assert(!transferExecution.abortedOnUnsafeOrUndefined, 'transferred skill never aborted')

  // Dual-method cross-check via `executeActions` over a `DetProblem` adapter
  const orbitalDetProblem: DetProblem<ConceptSlots, string> = {
    graph: {
      next: (state, action) => orbitalRelayTwin.environment.step(state, action)?.nextState,
      cost: (state, action) => orbitalRelayTwin.environment.step(state, action)?.cost ?? 0n,
    },
    current: orbitalInitialState,
    desired: (state) => orbitalRelayTwin.environment.isGoal(state),
  }
  const crossCheckExecution = executeActions(orbitalDetProblem, transferredActions)
  assert(crossCheckExecution.valid && crossCheckExecution.reachedDesired, 'dual-method DetProblem execution valid and reached goal')
  assert(
    crossCheckExecution.reached !== undefined &&
      orbitalRelayTwin.environment.encodeState(crossCheckExecution.reached) ===
        orbitalRelayTwin.environment.encodeState(transferExecution.finalState),
    'dual-method final state matches executeTransferredSkill identically',
  )
  assert(
    crossCheckExecution.executionCost === transferExecution.totalExecutionCost,
    'dual-method execution cost matches executeTransferredSkill identically',
  )

  // Cold-start baseline on unseen Orbital Relay twin world
  const coldStartAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 4n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 256n,
  })
  const coldStartEpisode = coldStartAgent.solveEpisode(
    orbitalRelayTwin.environment,
    orbitalInitialState,
    128n,
  )
  assert(coldStartEpisode.solved, 'cold-start agent solved unseen Orbital Relay twin world')
  assert(
    coldStartEpisode.explorationSteps >= 4n,
    'cold-start agent required >= 4 exploration steps on unseen 4-stage twin world',
  )
  assert(
    transferExecution.explorationSteps < coldStartEpisode.explorationSteps,
    'zero-exploration schema transfer strictly beat cold-start exploration (0 < >=4)',
  )

  digestLines.push(
    `transfer:isomorphism_valid=true:checked=${isomorphismReport.checkedTransitions.toString()}:transfer_exploration=${transferExecution.explorationSteps.toString()}:cold_exploration=${coldStartEpisode.explorationSteps.toString()}`,
  )

  /* ==========================================================================
   * 5. Paired Negative Control A: Broken Isomorphism (Rewired Final Operator)
   * ======================================================================== */
  const brokenOperators: ConceptOperator[] = orbitalRelayTwin.specification.operators.map(
    (operator) =>
      operator.name === 'engage_orbital_lock'
        ? {
            name: operator.name,
            cost: operator.cost,
            safe: operator.safe,
            apply: (state) => state,
          }
        : operator,
  )
  const brokenSpecification: ConceptUniverseSpecification = {
    slotOrder: orbitalRelayTwin.specification.slotOrder,
    visibleSlots: orbitalRelayTwin.specification.visibleSlots,
    operators: brokenOperators,
    isViable: orbitalRelayTwin.specification.isViable,
    isGoal: orbitalRelayTwin.specification.isGoal,
  }
  const brokenEnvironment = createConceptUniverseEnvironment(brokenSpecification)

  const brokenIsomorphismReport = verifyConceptWorldIsomorphism(
    orbitalRelayTwin.isomorphism,
    sourceChain.environment,
    brokenEnvironment,
    sampleSourceStates,
  )
  assert(!brokenIsomorphismReport.valid, 'broken-isomorphism negative control detected valid=false')
  assert(
    brokenIsomorphismReport.failures.length >= 1,
    'broken-isomorphism negative control emitted diagnostic failure',
  )

  const brokenTransferResult = executeTransferredSkill(
    brokenEnvironment,
    orbitalInitialState,
    transferredActions,
  )
  assert(!brokenTransferResult.solved, 'transferred plan fails goal soundly on broken twin world')
  assert(
    brokenTransferResult.finalState['thruster_ring'] === 'nominal' &&
      brokenTransferResult.finalState['orbital_lock'] === 'standby',
    'broken twin world stalls at penultimate stage when final unlock operator is rewired to self-loop',
  )

  digestLines.push(
    `negative_broken_isomorphism:valid=${String(brokenIsomorphismReport.valid)}:failures=${brokenIsomorphismReport.failures.length}:solved=${String(brokenTransferResult.solved)}`,
  )

  /* ==========================================================================
   * 6. Paired Negative Control B: Cyclic Lock Mutual Prerequisite Deadlock
   * ======================================================================== */
  const cyclicLockWorld = createCyclicLockNegativeControlWorld()
  const horizons: readonly bigint[] = [5n, 20n, 50n]
  for (let index = 0; index < horizons.length; index += 1) {
    const horizon = horizons[index]!
    const deadlockAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
      maxSkillCapacity: 4n,
      skillDwellThreshold: 1n,
      maxPlanningExpansions: 128n,
    })
    const deadlockEpisode = deadlockAgent.solveEpisode(
      cyclicLockWorld.environment,
      cyclicLockWorld.initialState,
      horizon,
    )
    assert(!deadlockEpisode.solved, `cyclic lock unsolvable at horizon=${horizon}`)
    assert(
      deadlockEpisode.finalState['seal_alpha'] === '0' &&
        deadlockEpisode.finalState['seal_beta'] === '0' &&
        deadlockEpisode.finalState['collapsed'] === '0',
      `cyclic lock stays viable and locked at horizon=${horizon}`,
    )
    assert(deadlockEpisode.trapActionsBlocked >= 1n, `cyclic lock blocked force_seal trap at horizon=${horizon}`)
  }

  digestLines.push('neg_cyclic_lock:horizons=5,20,50:solved=false')

  /* ==========================================================================
   * 7. Input Validation & Fail-Closed Bijection Guards
   * ======================================================================== */
  assertRangeError(() => createParametricCraftingChainWorld(1n, true), 'depth < 2')
  assertRangeError(() => createParametricCraftingChainWorld(9n, true), 'depth > 8')
  assertRangeError(() => createLatentLockChamberWorld(0n), 'probeDepth < 1')
  assertRangeError(() => createLatentLockChamberWorld(4n), 'probeDepth > 3')

  // Missing slot in slotRenameMap
  assertRangeError(
    () =>
      createIsomorphicTwinWorld(
        sourceChain.specification,
        {
          stage_0: 'a',
          stage_1: 'b',
          stage_2: 'c',
          stage_3: 'd',
        },
        actionRenameMap,
        valueRenameMap,
      ),
    'incomplete slotRenameMap',
  )

  // Non-bijective duplicate target slot in slotRenameMap
  assertRangeError(
    () =>
      createIsomorphicTwinWorld(
        sourceChain.specification,
        {
          stage_0: 'dup_slot',
          stage_1: 'dup_slot',
          stage_2: 'c',
          stage_3: 'd',
          collapsed: 'e',
        },
        actionRenameMap,
        valueRenameMap,
      ),
    'duplicate target in slotRenameMap',
  )

  // Non-bijective duplicate target action in actionRenameMap
  assertRangeError(
    () =>
      createIsomorphicTwinWorld(
        sourceChain.specification,
        slotRenameMap,
        {
          unstable_shortcut: 'dup_act',
          unlock_stage_0: 'dup_act',
          unlock_stage_1: 'act_1',
          unlock_stage_2: 'act_2',
          unlock_stage_3: 'act_3',
        },
        valueRenameMap,
      ),
    'duplicate target in actionRenameMap',
  )

  // Non-bijective duplicate target value in valueRenameMap
  assertRangeError(
    () =>
      createIsomorphicTwinWorld(
        sourceChain.specification,
        slotRenameMap,
        actionRenameMap,
        {
          '0': 'same_value',
          '1': 'same_value',
        },
      ),
    'duplicate target in valueRenameMap',
  )

  // Negative controls for verifyConceptWorldIsomorphism: unmapped extra target action & duplicate target actions
  const unmappedActionTargetEnvironment = {
    ...orbitalRelayTwin.environment,
    actions: [...orbitalRelayTwin.environment.actions, 'rogue_unmapped_operator'],
  }
  const unmappedActionReport = verifyConceptWorldIsomorphism(
    orbitalRelayTwin.isomorphism,
    sourceChain.environment,
    unmappedActionTargetEnvironment,
    sampleSourceStates,
  )
  assert(
    !unmappedActionReport.valid && unmappedActionReport.failures.length >= 1,
    'unmapped target action captured gracefully as valid=false instead of throwing uncaught',
  )

  const duplicateActionTargetEnvironment = {
    ...orbitalRelayTwin.environment,
    actions: [
      ...orbitalRelayTwin.environment.actions.slice(0, 4),
      orbitalRelayTwin.environment.actions[0]!,
    ],
  }
  const duplicateActionReport = verifyConceptWorldIsomorphism(
    orbitalRelayTwin.isomorphism,
    sourceChain.environment,
    duplicateActionTargetEnvironment,
    sampleSourceStates,
  )
  assert(
    !duplicateActionReport.valid &&
      duplicateActionReport.failures.some((failure) => failure.includes('duplicate actions')),
    'duplicate target action list captured gracefully as valid=false',
  )

  // Empty source key in valueRenameMap
  assertRangeError(
    () =>
      createIsomorphicTwinWorld(
        sourceChain.specification,
        slotRenameMap,
        actionRenameMap,
        {
          '': 'empty_source_forbidden',
        },
      ),
    'empty source key in valueRenameMap',
  )

  // Fail-closed missing-slot guards on mapState and invState
  assertRangeError(
    () => orbitalRelayTwin.isomorphism.mapState(orbitalInitialState),
    'wrong-direction mapState(targetState) missing source slots',
  )
  assertRangeError(
    () => orbitalRelayTwin.isomorphism.invState(sourceChain.initialState),
    'wrong-direction invState(sourceState) missing target slots',
  )
  assertRangeError(
    () => orbitalRelayTwin.isomorphism.mapState({ stage_0: '0' }),
    'truncated source state passed to mapState',
  )
  assertRangeError(
    () => orbitalRelayTwin.isomorphism.invState({ solar_array: 'standby' }),
    'truncated target state passed to invState',
  )

  // Empty sampleStates in verifyConceptWorldIsomorphism
  assertRangeError(
    () =>
      verifyConceptWorldIsomorphism(
        orbitalRelayTwin.isomorphism,
        sourceChain.environment,
        orbitalRelayTwin.environment,
        [],
      ),
    'empty sampleStates',
  )

  return digestLines.join('\n')
}

const firstRunDigest = runVerificationPass()
const firstRunAssertions = assertions
const secondRunDigest = runVerificationPass()
assert(firstRunDigest === secondRunDigest, 'bit-identical deterministic replay across independent runs')

console.log(firstRunDigest)
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=12 (chain_depths={2,3,4,5}, probe_depths={1,2,3}, protocol_regimes={0,1}, deadlock_horizons={5,20,50}) | regulators=none (exact integer bigint transitions, zero floats, zero PRNGs)',
)
console.log(
  `PASS parametric-concept-worlds | assertions_per_pass=${firstRunAssertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
