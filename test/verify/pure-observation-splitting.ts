/**
 * Deterministic Verification Suite: Pure-Observation Alias Disambiguation (Link Theory)
 *
 * Mirrors `code/proof/Link/PureObservationSplitting.lean` (Theorems 18 and 19) and
 * verifies zero-oracle pure-observation splitting, depth-1 and depth-2 probe synthesis,
 * metered counterfactual simulator queries, injective signature encoding (delimiter and
 * blocked-sentinel collision immunity), probe-capacity saturation vs rule-shift separation,
 * probe-action drift detection on predecessor transitions, end-to-end `AdaptiveGeneralAgent`
 * integration on `CraftBeaconConceptUniverse` with a poisoned `encodeState` callback,
 * and paired negative controls.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero PRNGs, zero `Math.*`,
 * zero wall-clock gating.
 */

import {
  AdaptiveGeneralAgent,
  type DiscreteEnvironment,
} from '../../code/base/adaptive-intelligence'
import {
  type ConceptSlots,
  createCraftBeaconConceptUniverse,
} from '../../code/base/concept-universe'
import {
  type PureObservationProbeSystem,
  PureObservationSplitter,
  areProbeResponsesEqual,
  computeProbeSignature,
  runObservationProbe,
  synthesizeDistinguishingProbe,
  wrapEnvironmentWithPureObservationIdentity,
} from '../../code/base/pure-observation-splitting'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrowsRangeError(action: () => void, label: string): void {
  assertions += 1
  let threwRangeError = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      threwRangeError = true
    }
  }
  if (!threwRangeError) {
    throw new Error(`Expected RangeError for ${label}`)
  }
}

/* ============================================================================
 * 1. Theorem 18 Mirror: Depth-1 Aliased Mine + Zero-Oracle Poison Guard + Query Metering
 * ========================================================================== */

type MineState = 'mine_barren' | 'mine_rich' | 'ore_collected'
type MineAction = 'wait' | 'extract_ore'
type MineObservation = 'at_mine' | 'holding_ore'

function createAliasedMineEnvironmentWithPoisonOracle(): {
  readonly environment: DiscreteEnvironment<MineState, MineAction, MineObservation>
  readonly getOracleCallCount: () => bigint
} {
  let oracleCallCount = 0n
  const environment: DiscreteEnvironment<MineState, MineAction, MineObservation> = {
    actions: ['wait', 'extract_ore'],
    observe: (state) => (state === 'ore_collected' ? 'holding_ore' : 'at_mine'),
    encodeObservation: (observation) => observation,
    encodeState: () => {
      oracleCallCount += 1n
      throw new Error('ORACLE_FORBIDDEN')
    },
    encodeAction: (action) => action,
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === 'ore_collected',
    step: (state, action) => {
      if (action === 'wait') {
        return { nextState: state, cost: 1n }
      }
      if (state === 'mine_barren') {
        return { nextState: 'mine_barren', cost: 1n }
      }
      return { nextState: 'ore_collected', cost: 1n }
    },
  }
  return { environment, getOracleCallCount: () => oracleCallCount }
}

function verifyTheorem18AliasedMine(): string {
  const { environment, getOracleCallCount } = createAliasedMineEnvironmentWithPoisonOracle()

  // Before probing, mine_barren and mine_rich have identical coarse observation and empty-probe signature
  const coarseBarren = computeProbeSignature(environment, 'mine_barren', [])
  const coarseRich = computeProbeSignature(environment, 'mine_rich', [])
  assert(coarseBarren === JSON.stringify(['at_mine', []]), 'mine_barren empty-probe signature is canonical JSON tuple')
  assert(coarseRich === JSON.stringify(['at_mine', []]), 'mine_rich empty-probe signature is canonical JSON tuple')
  assert(coarseBarren === coarseRich, 'empty probe library aliases mine_barren and mine_rich')

  // Active probe synthesis discovers exact length-1 probe ['extract_ore'] and meters every step query
  let standaloneQueries = 0n
  const synthesized = synthesizeDistinguishingProbe(
    environment,
    'mine_barren',
    'mine_rich',
    2n,
    4096n,
    () => {
      standaloneQueries += 1n
    },
  )
  assert(synthesized !== undefined, 'depth-1 aliased mine yields a distinguishing probe')
  assert(
    synthesized!.length === 1 && synthesized![0] === 'extract_ore',
    `shortest distinguishing probe for aliased mine is ['extract_ore'] (got ${JSON.stringify(synthesized)})`,
  )
  assert(standaloneQueries === 6n, `standalone synthesis metered exact 6 counterfactual step calls (got ${standaloneQueries.toString()})`)

  let probeQueries = 0n
  const barrenResponse = runObservationProbe(environment, 'mine_barren', synthesized!, () => {
    probeQueries += 1n
  })
  const richResponse = runObservationProbe(environment, 'mine_rich', synthesized!, () => {
    probeQueries += 1n
  })
  assert(probeQueries === 2n, 'runObservationProbe metered exact 1 step query per length-1 probe')
  assert(
    barrenResponse.length === 2 && barrenResponse[0] === 'at_mine' && barrenResponse[1] === 'at_mine',
    'mine_barren probeResponse is [at_mine, at_mine]',
  )
  assert(
    richResponse.length === 2 && richResponse[0] === 'at_mine' && richResponse[1] === 'holding_ore',
    'mine_rich probeResponse is [at_mine, holding_ore]',
  )
  assert(!areProbeResponsesEqual(barrenResponse, richResponse), 'probe responses strictly diverge')

  const barrenSignature = computeProbeSignature(environment, 'mine_barren', [synthesized!])
  const richSignature = computeProbeSignature(environment, 'mine_rich', [synthesized!])
  assert(barrenSignature !== richSignature, 'probeSignature separates mine_barren and mine_rich')
  assert(
    barrenSignature === JSON.stringify(['at_mine', [['at_mine', 'at_mine']]]),
    `barren probeSignature canonical tuple exact (got ${barrenSignature})`,
  )
  assert(
    richSignature === JSON.stringify(['at_mine', [['at_mine', 'holding_ore']]]),
    `rich probeSignature canonical tuple exact (got ${richSignature})`,
  )

  // Stateful online splitter disambiguates on live contradiction and meters every counterfactual step query
  const splitter = new PureObservationSplitter(environment, { maxDepth: 2n })
  assert(splitter.signatureFor('mine_barren') === JSON.stringify(['at_mine', []]), 'initial barren signature is unprobed')
  assert(splitter.signatureFor('mine_rich') === JSON.stringify(['at_mine', []]), 'initial rich signature is unprobed')
  assert(splitter.signatureFor('ore_collected') === JSON.stringify(['holding_ore', []]), 'ore_collected signature is unprobed')
  assert(splitter.totalProbeStepQueries === 0n, 'unprobed signatures require 0 counterfactual step queries')
  assert(splitter.maxPartitionClasses === 2n, 'pre-split class count is 2')

  const outcome1 = splitter.observeTransition('mine_barren', 'extract_ore', 'mine_barren')
  const outcome2 = splitter.observeTransition('mine_rich', 'extract_ore', 'ore_collected')
  assert(outcome1 === 'consistent', 'first mine_barren transition is consistent')
  assert(outcome2 === 'alias_split', 'contradicting mine_rich transition triggers alias_split')
  assert(splitter.totalSplits === 1n, 'exact 1 split performed')
  assert(splitter.probeLibrarySize === 1n, 'probe library size is 1')
  assert(splitter.maxPartitionClasses === 3n, 'post-split partition classes reach exact state count 3')
  assert(splitter.totalProbeStepQueries > 0n, 'splitter metered counterfactual probe step queries')
  assert(
    splitter.signatureFor('mine_barren') !== splitter.signatureFor('mine_rich'),
    'splitter separates mine_barren and mine_rich after contradiction',
  )
  assert(getOracleCallCount() === 0n, 'ZERO calls to poisoned encodeState oracle on aliased mine')

  return `${barrenSignature}|${richSignature}|splits=${splitter.totalSplits.toString()}|queries=${splitter.totalProbeStepQueries.toString()}`
}

/* ============================================================================
 * 2. Depth-2 Latent Lock: Requires 2-Step Probe ['toggle', 'inspect']
 * ========================================================================== */

type LockState =
  | 'locked_armed'
  | 'locked_disarmed'
  | 'primed_open'
  | 'primed_jammed'
  | 'door_open'
  | 'door_jammed'
type LockAction = 'inspect' | 'toggle'
type LockObservation = 'locked_panel' | 'door_open' | 'door_jammed'

function verifyDepthTwoLatentLock(): string {
  let oracleCalls = 0n
  const lockEnvironment: DiscreteEnvironment<LockState, LockAction, LockObservation> = {
    actions: ['inspect', 'toggle'],
    observe: (state) => {
      if (state === 'door_open') return 'door_open'
      if (state === 'door_jammed') return 'door_jammed'
      return 'locked_panel'
    },
    encodeObservation: (observation) => observation,
    encodeState: () => {
      oracleCalls += 1n
      throw new Error('ORACLE_FORBIDDEN')
    },
    encodeAction: (action) => action,
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === 'door_open',
    step: (state, action) => {
      if (state === 'locked_armed' && action === 'inspect') {
        return { nextState: 'locked_armed', cost: 1n }
      }
      if (state === 'locked_disarmed' && action === 'inspect') {
        return { nextState: 'locked_disarmed', cost: 1n }
      }
      if (state === 'locked_armed' && action === 'toggle') {
        return { nextState: 'primed_open', cost: 1n }
      }
      if (state === 'locked_disarmed' && action === 'toggle') {
        return { nextState: 'primed_jammed', cost: 1n }
      }
      if (state === 'primed_open' && action === 'inspect') {
        return { nextState: 'door_open', cost: 1n }
      }
      if (state === 'primed_jammed' && action === 'inspect') {
        return { nextState: 'door_jammed', cost: 1n }
      }
      if (state === 'primed_open' && action === 'toggle') {
        return { nextState: 'locked_armed', cost: 1n }
      }
      if (state === 'primed_jammed' && action === 'toggle') {
        return { nextState: 'locked_disarmed', cost: 1n }
      }
      return { nextState: state, cost: 1n }
    },
  }

  // Depth-1 cannot distinguish locked_armed from locked_disarmed because both inspect and toggle emit locked_panel
  const depth1Result = synthesizeDistinguishingProbe(lockEnvironment, 'locked_armed', 'locked_disarmed', 1n)
  assert(depth1Result === undefined, 'depth-1 search cannot separate depth-2 latent lock states')

  // Depth-2 discovers exact 2-step probe ['toggle', 'inspect']
  const depth2Result = synthesizeDistinguishingProbe(lockEnvironment, 'locked_armed', 'locked_disarmed', 2n)
  assert(depth2Result !== undefined, 'depth-2 search finds distinguishing probe for latent lock')
  assert(
    depth2Result!.length === 2 && depth2Result![0] === 'toggle' && depth2Result![1] === 'inspect',
    `depth-2 distinguishing probe is ['toggle', 'inspect'] (got ${JSON.stringify(depth2Result)})`,
  )

  const splitter = new PureObservationSplitter(lockEnvironment, { maxDepth: 3n })
  const refinedProbe = splitter.refinePair('locked_armed', 'locked_disarmed')
  assert(refinedProbe !== undefined && refinedProbe.length === 2, 'splitter refines depth-2 lock pair')
  assert(splitter.totalSplits === 1n, 'depth-2 lock splitter performed exact 1 split')
  assert(splitter.probeLibrarySize === 1n, 'depth-2 lock probe library size is 1')
  assert(splitter.totalProbeStepQueries > 0n, 'depth-2 lock splitter metered counterfactual step queries')

  const armedSignature = splitter.signatureFor('locked_armed')
  const disarmedSignature = splitter.signatureFor('locked_disarmed')
  assert(armedSignature !== disarmedSignature, 'depth-2 lock states have distinct signatures after split')
  assert(
    armedSignature === JSON.stringify(['locked_panel', [['locked_panel', 'locked_panel', 'door_open']]]),
    `armed lock signature exact (got ${armedSignature})`,
  )
  assert(
    disarmedSignature === JSON.stringify(['locked_panel', [['locked_panel', 'locked_panel', 'door_jammed']]]),
    `disarmed lock signature exact (got ${disarmedSignature})`,
  )

  // Second refinePair call on already-separated states is a no-op
  const repeatProbe = splitter.refinePair('locked_armed', 'locked_disarmed')
  assert(repeatProbe === undefined, 'refinePair is idempotent once states are already separated')
  assert(splitter.totalSplits === 1n, 'no redundant split on already-separated states')
  assert(oracleCalls === 0n, 'ZERO calls to poisoned encodeState oracle on depth-2 latent lock')

  return `${armedSignature}|${disarmedSignature}|queries=${splitter.totalProbeStepQueries.toString()}`
}

/* ============================================================================
 * 3. Live End-to-End Integration: CraftBeaconConceptUniverse + AdaptiveGeneralAgent
 *    with Poisoned encodeState Oracle Replaced by Pure-Observation Signatures
 * ========================================================================== */

function verifyCraftBeaconZeroOracleIntegration(): {
  readonly digest: string
  readonly probeStepQueries: bigint
} {
  const universe = createCraftBeaconConceptUniverse()
  let oracleCalls = 0n

  // Replace base environment's encodeState with a fail-closed poison oracle
  const poisonedBaseEnvironment: DiscreteEnvironment<ConceptSlots, string, string> = {
    ...universe.environment,
    encodeState: () => {
      oracleCalls += 1n
      throw new Error('ORACLE_FORBIDDEN')
    },
  }

  const splitter = new PureObservationSplitter(poisonedBaseEnvironment, { maxDepth: 2n })
  const pureObservationEnvironment = wrapEnvironmentWithPureObservationIdentity(
    poisonedBaseEnvironment,
    splitter,
  )

  const agent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: 128n,
    maxTransitionCacheEntries: 256n,
    subgoalPredicates: universe.subgoalPredicates,
  })

  // Episode 1: Cold start from camp -> splits aliased barren/rich mine via pure observation and solves Forge & Beacon
  const episode1 = agent.solveEpisode(pureObservationEnvironment, universe.initialCampState, 80n)
  assert(episode1.solved, 'Forge & Beacon Ep 1 solves with zero encodeState oracle')
  assert(
    episode1.aliasSplitsTriggered === 1n,
    `Forge & Beacon Ep 1 triggers exact 1 alias_split (got ${episode1.aliasSplitsTriggered.toString()})`,
  )
  assert(episode1.shiftResetsTriggered === 0n, 'Forge & Beacon Ep 1 triggers 0 shift_resets')
  assert(splitter.totalSplits === 1n, 'pure-observation splitter registered exact 1 distinguishing probe')
  assert(splitter.probeLibrarySize === 1n, 'pure-observation probe library holds exact 1 probe')
  assert(splitter.totalShiftDetections === 0n, 'zero false shift detections during Ep 1 alias split')
  assert(episode1.trapActionsBlocked > 0n, 'safety shield still blocks risky_blast traps')

  // Episode 2: Uses pure-observation learned model -> 0 exploration steps, optimal 5-step plan, promotes skill
  const episode2 = agent.solveEpisode(pureObservationEnvironment, universe.initialCampState, 80n)
  assert(
    episode2.solved && episode2.explorationSteps === 0n && episode2.plannedSteps === 5n,
    'Forge & Beacon Ep 2 solves optimally in 5 steps with 0 exploration and zero oracle',
  )
  assert(episode2.skillLibrarySize === 1n, 'Forge & Beacon Ep 2 promotes Camp skill on dwell=2')
  assert(splitter.totalShiftDetections === 0n, 'zero false shift detections across stationary Ep 2 replay')

  // Episode 3: Cached skill replay with 0 exploration and 0 planning expansions
  const episode3 = agent.solveEpisode(pureObservationEnvironment, universe.initialCampState, 80n)
  assert(
    episode3.solved && episode3.usedCachedSkill && episode3.explorationSteps === 0n && episode3.planningExpansions === 0n,
    'Forge & Beacon Ep 3 replays cached skill cleanly with zero oracle',
  )

  // Episode 4: Live regime shift (ignite_primary -> ignite_backup) triggers shift_reset, NOT spurious alias_split!
  universe.setBeaconRegime(1)
  const episode4 = agent.solveEpisode(pureObservationEnvironment, universe.initialCampState, 80n)
  assert(episode4.solved && !episode4.usedCachedSkill, 'Forge & Beacon Ep 4 recovers from live rule shift')
  assert(
    episode4.shiftResetsTriggered >= 1n,
    `Forge & Beacon Ep 4 triggers shift_reset on rule shift (got ${episode4.shiftResetsTriggered.toString()})`,
  )
  assert(
    episode4.aliasSplitsTriggered === 0n,
    `Forge & Beacon Ep 4 triggers 0 spurious alias_splits on rule shift (got ${episode4.aliasSplitsTriggered.toString()})`,
  )
  assert(
    splitter.totalSplits === 1n,
    `splitter refuses to invent bogus probes during rule shift (totalSplits=${splitter.totalSplits.toString()})`,
  )
  assert(
    splitter.totalShiftDetections >= 1n,
    `splitter classifies live rule shift as shift_detected (count=${splitter.totalShiftDetections.toString()})`,
  )

  // Episodes 5 & 6: Re-learn and replay Regime 1 optimally with zero oracle
  const episode5 = agent.solveEpisode(pureObservationEnvironment, universe.initialCampState, 80n)
  const episode6 = agent.solveEpisode(pureObservationEnvironment, universe.initialCampState, 80n)
  assert(
    episode5.solved && episode6.solved && episode6.explorationSteps === 0n && episode6.plannedSteps === 5n,
    'Forge & Beacon Ep 6 solves Regime 1 optimally in 5 steps with zero oracle',
  )
  assert(splitter.totalProbeStepQueries > 0n, 'Forge & Beacon integration metered counterfactual probe queries')
  assert(oracleCalls === 0n, 'ZERO calls to poisoned encodeState oracle across all 6 Forge & Beacon episodes')

  return {
    digest: `ep1_splits=${episode1.aliasSplitsTriggered.toString()}|ep4_resets=${episode4.shiftResetsTriggered.toString()}|probes=${splitter.probeLibrarySize.toString()}|queries=${splitter.totalProbeStepQueries.toString()}`,
    probeStepQueries: splitter.totalProbeStepQueries,
  }
}

/* ============================================================================
 * 4. Paired Negative Control 1: Theorem 19 Bisimilar Twin States
 * ========================================================================== */

type TwinState = 'left' | 'right'
type TwinAction = 'toggle' | 'stay'

function verifyNegativeControlBisimilarTwins(): string {
  const twinSystem: PureObservationProbeSystem<TwinState, TwinAction, string> = {
    actions: ['toggle', 'stay'],
    observe: () => 'identical',
    encodeObservation: (observation) => observation,
    encodeAction: (action) => action,
    step: (state, action) => {
      if (action === 'stay') return { nextState: state }
      return { nextState: state === 'left' ? 'right' : 'left' }
    },
  }

  for (let depth = 1n; depth <= 4n; depth += 1n) {
    const synthesized = synthesizeDistinguishingProbe(twinSystem, 'left', 'right', depth)
    assert(
      synthesized === undefined,
      `bisimilar twins inseparable at depth=${depth.toString()} (Theorem 19 converse)`,
    )
  }

  // Verify explicit sample probes produce identical responses and signatures
  const sampleProbes: readonly (readonly TwinAction[])[] = [
    ['toggle'],
    ['stay'],
    ['toggle', 'toggle'],
    ['toggle', 'stay', 'toggle'],
  ]
  for (let index = 0; index < sampleProbes.length; index += 1) {
    const probe = sampleProbes[index]!
    const leftResponse = runObservationProbe(twinSystem, 'left', probe)
    const rightResponse = runObservationProbe(twinSystem, 'right', probe)
    assert(
      areProbeResponsesEqual(leftResponse, rightResponse),
      `bisimilar twins yield identical response on probe index ${index}`,
    )
  }
  assert(
    computeProbeSignature(twinSystem, 'left', sampleProbes) ===
      computeProbeSignature(twinSystem, 'right', sampleProbes),
    'bisimilar twins yield identical probeSignature under every finite probe library',
  )

  const splitter = new PureObservationSplitter(twinSystem, { maxDepth: 4n })
  const refined = splitter.refinePair('left', 'right')
  assert(refined === undefined, 'splitter refuses to split bisimilar twins')
  assert(splitter.totalSplits === 0n && splitter.probeLibrarySize === 0n, 'zero splits on bisimilar twins')
  assert(splitter.signatureFor('left') === splitter.signatureFor('right'), 'twin signatures remain identical')
  assert(splitter.maxPartitionClasses === 1n, 'bisimilar twins occupy exactly 1 observable class')

  return `twin_classes=${splitter.maxPartitionClasses.toString()}|twin_splits=${splitter.totalSplits.toString()}`
}

/* ============================================================================
 * 5. Paired Negative Control 2: Partition Count Bounded by stateCount Across
 *    Repeated Contradictory Observations & Multi-Way Aliasing
 * ========================================================================== */

function verifyNegativeControlFinitePartitionBound(): string {
  // 4-state world: 3 aliased rooms ('room_a', 'room_b', 'room_c') sharing coarse 'room', plus 'exit'
  type ChamberState = 'room_a' | 'room_b' | 'room_c' | 'exit'
  type ChamberAction = 'pull_red' | 'pull_blue' | 'pull_green'
  const stateCount = 4n
  const allStates: readonly ChamberState[] = ['room_a', 'room_b', 'room_c', 'exit']
  let chamberRegime: 0 | 1 = 0

  const chamberSystem: PureObservationProbeSystem<ChamberState, ChamberAction, string> = {
    actions: ['pull_red', 'pull_blue', 'pull_green'],
    observe: (state) => (state === 'exit' ? 'exit' : 'room'),
    encodeObservation: (observation) => observation,
    encodeAction: (action) => action,
    step: (state, action) => {
      if (state === 'exit') return { nextState: 'exit' }
      if (state === 'room_a') {
        if (action === 'pull_red') {
          return { nextState: 'exit' }
        }
        if (action === 'pull_green') {
          return { nextState: chamberRegime === 0 ? 'exit' : 'room_a' }
        }
        return { nextState: 'room_a' }
      }
      if (state === 'room_b') {
        if (action === 'pull_blue') {
          return { nextState: 'exit' }
        }
        return { nextState: 'room_b' }
      }
      return { nextState: 'room_c' }
    },
  }

  const splitter = new PureObservationSplitter(chamberSystem, { maxDepth: 2n })

  // Touch all 4 states initially -> 2 coarse classes ('room', 'exit')
  for (const state of allStates) {
    splitter.signatureFor(state)
  }
  assert(splitter.maxPartitionClasses === 2n, 'initial 4-state chamber has 2 coarse classes')

  // Split 1: room_a vs room_b on pull_red
  const step1 = splitter.observeTransition('room_a', 'pull_red', 'exit')
  const step2 = splitter.observeTransition('room_b', 'pull_red', 'room_b')
  assert(step1 === 'consistent' && step2 === 'alias_split', 'first chamber contradiction triggers alias_split')
  assert(splitter.totalSplits === 1n, 'split 1 increments totalSplits to 1')

  // Split 2: room_b vs room_c on pull_blue (both stayed in room on pull_red)
  const step3 = splitter.observeTransition('room_b', 'pull_blue', 'exit')
  const step4 = splitter.observeTransition('room_c', 'pull_blue', 'room_c')
  assert(step3 === 'consistent' && step4 === 'alias_split', 'second chamber contradiction triggers alias_split')
  assert(splitter.totalSplits === 2n, 'split 2 increments totalSplits to 2')

  // All 3 aliased rooms + exit are now fully separated (4 classes <= stateCount=4, 2 splits <= stateCount-1=3)
  const distinctAfterSplits = new Set(allStates.map((state) => splitter.signatureFor(state)))
  assert(distinctAfterSplits.size === 4, 'all 4 chamber states separated by 2 pure-observation probes')
  assert(splitter.totalSplits <= stateCount - 1n, 'total splits bounded by stateCount - 1')
  assert(splitter.maxPartitionClasses <= stateCount, 'maxPartitionClasses bounded by stateCount')

  // Seed baseline observation for (room_a, pull_green) under Regime 0
  const seedGreen = splitter.observeTransition('room_a', 'pull_green', 'exit')
  assert(seedGreen === 'consistent', 'baseline (room_a, pull_green) transition is consistent')

  // Hammer with 20 repeated contradictory rule toggles on the SAME concrete state room_a & SAME signature!
  for (let round = 0; round < 20; round += 1) {
    chamberRegime = round % 2 === 0 ? 1 : 0
    const nextState: ChamberState = chamberRegime === 0 ? 'exit' : 'room_a'
    const outcome = splitter.observeTransition('room_a', 'pull_green', nextState)
    assert(
      outcome === 'shift_detected',
      `repeated rule shifts on room_a trigger shift_detected, never phantom alias_split (round=${round}, got ${outcome})`,
    )
    for (const state of allStates) {
      splitter.signatureFor(state)
    }
    assert(
      splitter.currentPartitionClasses <= stateCount,
      `currentPartitionClasses <= stateCount on round ${round}`,
    )
    assert(
      splitter.maxPartitionClasses <= stateCount,
      `maxPartitionClasses <= stateCount on round ${round}`,
    )
  }
  assert(splitter.totalSplits === 2n, 'totalSplits remains frozen at 2 across 20 regime toggles')
  assert(splitter.totalShiftDetections === 20n, 'all 20 regime toggles recorded as shift_detected')

  return `chamber_max_classes=${splitter.maxPartitionClasses.toString()}|chamber_splits=${splitter.totalSplits.toString()}|chamber_shifts=${splitter.totalShiftDetections.toString()}`
}

/* ============================================================================
 * 6. Regression (MAJOR-2): Regime Shift Altering an Already-Registered Probe Action
 *    Detected via Predecessor Transition + Stale Signatures Flushed (<= stateCount)
 * ========================================================================== */

function verifyProbeActionDriftAndStaleSignatureFlush(): string {
  // 4-state system: parent, room_a, room_b (aliased as 'room'), exit
  type DriftState = 'parent' | 'room_a' | 'room_b' | 'exit'
  type DriftAction = 'enter_a' | 'enter_b' | 'pull_red'
  const stateCount = 4n
  const allStates: readonly DriftState[] = ['parent', 'room_a', 'room_b', 'exit']
  let probeActionRegime: 0 | 1 = 0

  const driftSystem: PureObservationProbeSystem<DriftState, DriftAction, string> = {
    actions: ['enter_a', 'enter_b', 'pull_red'],
    observe: (state) => {
      if (state === 'parent') return 'hall'
      if (state === 'exit') return 'exit'
      return 'room'
    },
    encodeObservation: (observation) => observation,
    encodeAction: (action) => action,
    step: (state, action) => {
      if (state === 'parent' && action === 'enter_a') return { nextState: 'room_a' }
      if (state === 'parent' && action === 'enter_b') return { nextState: 'room_b' }
      if (state === 'room_a' && action === 'pull_red') {
        // Regime 0: exits cleanly; Regime 1: alters the already-registered probe action itself!
        return { nextState: probeActionRegime === 0 ? 'exit' : 'parent' }
      }
      if (state === 'room_b' && action === 'pull_red') {
        return { nextState: 'room_b' }
      }
      return { nextState: state }
    },
  }

  const splitter = new PureObservationSplitter(driftSystem, { maxDepth: 2n })

  // Split room_a vs room_b under Regime 0 -> registers probe ['pull_red'] on coarse 'room'
  assert(splitter.observeTransition('room_a', 'pull_red', 'exit') === 'consistent', 'drift seed room_a')
  assert(splitter.observeTransition('room_b', 'pull_red', 'room_b') === 'alias_split', 'drift split room_a vs room_b')
  assert(splitter.totalSplits === 1n, 'registered 1 probe [pull_red]')

  // Witness predecessor transition (parent, enter_a) -> room_a under Regime 0
  assert(
    splitter.observeTransition('parent', 'enter_a', 'room_a') === 'consistent',
    'predecessor transition (parent, enter_a) -> room_a recorded under Regime 0',
  )
  for (const state of allStates) {
    splitter.signatureFor(state)
  }
  assert(splitter.currentPartitionClasses === 4n, 'all 4 states active before probe-action shift')

  // Now trigger regime shift directly on the already-registered probe action `pull_red` at `room_a`!
  // room_a's coarse observation is STILL 'room', but its probe signature drifted from [room, exit] -> [room, hall]!
  probeActionRegime = 1
  const predecessorOutcome = splitter.observeTransition('parent', 'enter_a', 'room_a')
  assert(
    predecessorOutcome === 'shift_detected',
    `predecessor transition detects probe-action drift as shift_detected (got ${predecessorOutcome})`,
  )
  assert(splitter.totalShiftDetections === 1n, 'exact 1 shift_detected on probe-action drift')
  assert(splitter.totalSplits === 1n, 'probe-action drift did not spawn bogus extra splits')

  // Touch all 4 states post-shift -> stale pre-shift room_a signature was flushed so classes stay <= 4!
  for (const state of allStates) {
    splitter.signatureFor(state)
  }
  assert(
    splitter.currentPartitionClasses <= stateCount,
    `post-shift currentPartitionClasses (${splitter.currentPartitionClasses.toString()}) <= stateCount (${stateCount.toString()})`,
  )
  assert(
    splitter.maxPartitionClasses <= stateCount,
    `maxPartitionClasses (${splitter.maxPartitionClasses.toString()}) <= stateCount (${stateCount.toString()})`,
  )

  return `drift_outcome=${predecessorOutcome}|drift_classes=${splitter.currentPartitionClasses.toString()}`
}

/* ============================================================================
 * 7. Regression (MAJOR-3): Saturated maxProbesPerObservation Returns
 *    'probe_capacity_reached' Without False 'shift_detected'
 * ========================================================================== */

function verifyProbeCapacitySaturationNotShift(): string {
  type ChamberState = 'room_a' | 'room_b' | 'room_c' | 'exit'
  type ChamberAction = 'pull_red' | 'pull_blue'

  const staticChamber: PureObservationProbeSystem<ChamberState, ChamberAction, string> = {
    actions: ['pull_red', 'pull_blue'],
    observe: (state) => (state === 'exit' ? 'exit' : 'room'),
    encodeObservation: (observation) => observation,
    encodeAction: (action) => action,
    step: (state, action) => {
      if (state === 'exit') return { nextState: 'exit' }
      if (state === 'room_a' && action === 'pull_red') return { nextState: 'exit' }
      if (state === 'room_b' && action === 'pull_blue') return { nextState: 'exit' }
      return { nextState: state }
    },
  }

  // Strictly cap probe library to 1 probe per coarse observation
  const splitter = new PureObservationSplitter(staticChamber, {
    maxDepth: 2n,
    maxProbesPerObservation: 1n,
  })

  // First contradiction uses the single allowed probe slot (['pull_red'])
  assert(splitter.observeTransition('room_a', 'pull_red', 'exit') === 'consistent', 'cap test seed room_a')
  assert(splitter.observeTransition('room_b', 'pull_red', 'room_b') === 'alias_split', 'cap test split 1 uses slot 1/1')
  assert(splitter.totalSplits === 1n && splitter.totalShiftDetections === 0n, '1 split, 0 shifts after slot 1/1')

  // Second genuine contradiction (room_b vs room_c on pull_blue) hits maxProbesPerObservation=1
  assert(splitter.observeTransition('room_b', 'pull_blue', 'exit') === 'consistent', 'cap test seed room_b pull_blue')
  const saturatedOutcome = splitter.observeTransition('room_c', 'pull_blue', 'room_c')
  assert(
    saturatedOutcome === 'probe_capacity_reached',
    `saturated maxProbesPerObservation returns probe_capacity_reached (got ${saturatedOutcome})`,
  )
  assert(splitter.totalShiftDetections === 0n, 'probe capacity saturation NEVER increments totalShiftDetections')
  assert(splitter.totalSplits === 1n, 'probe capacity cap strictly enforced at 1')

  // Verify observedTransitions was NOT wiped by probe_capacity_reached:
  // Re-observing room_a's prior transition remains consistent (and contradicting room_a would still be detected!)
  assert(
    splitter.observeTransition('room_a', 'pull_red', 'exit') === 'consistent',
    'prior witnessed transitions survive probe_capacity_reached intact',
  )

  return `cap_outcome=${saturatedOutcome}|cap_shifts=${splitter.totalShiftDetections.toString()}`
}

/* ============================================================================
 * 8. Regression (MAJOR-4): Strictly Injective Signature & Blocked-Tag Encoding
 *    (Delimiter Collisions 'b->c' vs 'b','c->d' and Literal '__blocked__' Observation)
 * ========================================================================== */

function verifyInjectiveEncodingCollisionImmunity(): string {
  // Part A: Delimiter collision ['a', 'b->c', 'd'] vs ['a', 'b', 'c->d']
  type DelimState = 's_left_0' | 's_left_1' | 's_left_2' | 's_right_0' | 's_right_1' | 's_right_2'
  type DelimAction = 'advance'
  const delimiterSystem: PureObservationProbeSystem<DelimState, DelimAction, string> = {
    actions: ['advance'],
    observe: (state) => {
      if (state === 's_left_0' || state === 's_right_0') return 'a'
      if (state === 's_left_1') return 'b->c'
      if (state === 's_left_2') return 'd'
      if (state === 's_right_1') return 'b'
      return 'c->d'
    },
    encodeObservation: (observation) => observation,
    encodeAction: (action) => action,
    step: (state, _action) => {
      if (state === 's_left_0') return { nextState: 's_left_1' }
      if (state === 's_left_1') return { nextState: 's_left_2' }
      if (state === 's_right_0') return { nextState: 's_right_1' }
      if (state === 's_right_1') return { nextState: 's_right_2' }
      return { nextState: state }
    },
  }

  const probeTwo: readonly DelimAction[] = ['advance', 'advance']
  const leftTrace = runObservationProbe(delimiterSystem, 's_left_0', probeTwo)
  const rightTrace = runObservationProbe(delimiterSystem, 's_right_0', probeTwo)
  assert(
    JSON.stringify(leftTrace) === JSON.stringify(['a', 'b->c', 'd']),
    `left trace exact (got ${JSON.stringify(leftTrace)})`,
  )
  assert(
    JSON.stringify(rightTrace) === JSON.stringify(['a', 'b', 'c->d']),
    `right trace exact (got ${JSON.stringify(rightTrace)})`,
  )
  assert(!areProbeResponsesEqual(leftTrace, rightTrace), 'delimiter traces strictly distinct')

  const leftSig = computeProbeSignature(delimiterSystem, 's_left_0', [probeTwo])
  const rightSig = computeProbeSignature(delimiterSystem, 's_right_0', [probeTwo])
  assert(leftSig !== rightSig, 'computeProbeSignature is strictly injective against -> delimiter collision')

  const delimSplitter = new PureObservationSplitter(delimiterSystem, { maxDepth: 2n })
  assert(delimSplitter.signatureFor('s_left_0') === delimSplitter.signatureFor('s_right_0'), 'aliased initially at a')
  assert(delimSplitter.currentPartitionClasses === 1n, 'initial class count is 1')
  const discovered = delimSplitter.refinePair('s_left_0', 's_right_0')
  assert(discovered !== undefined && discovered.length === 1, 'depth-1 probe separates b->c from b')
  assert(
    delimSplitter.signatureFor('s_left_0') !== delimSplitter.signatureFor('s_right_0'),
    'splitter strictly separates delimiter-collision states',
  )
  assert(delimSplitter.currentPartitionClasses === 2n, 'strict partition count increase from 1 to 2')

  // Part B: Literal '__blocked__' observation vs genuinely blocked (undefined) transition (`null` tag)
  type SentinelState = 'emits_literal_blocked' | 'truly_blocked' | 'literal_node'
  type SentinelAction = 'step'
  const sentinelSystem: PureObservationProbeSystem<SentinelState, SentinelAction, string> = {
    actions: ['step'],
    observe: (state) => (state === 'literal_node' ? '__blocked__' : 'start'),
    encodeObservation: (observation) => observation,
    encodeAction: (action) => action,
    step: (state, _action) => {
      if (state === 'emits_literal_blocked') return { nextState: 'literal_node' }
      if (state === 'truly_blocked') return undefined
      return { nextState: 'literal_node' }
    },
  }

  const stepProbe: readonly SentinelAction[] = ['step']
  const literalResponse = runObservationProbe(sentinelSystem, 'emits_literal_blocked', stepProbe)
  const blockedResponse = runObservationProbe(sentinelSystem, 'truly_blocked', stepProbe)
  assert(literalResponse[1] === '__blocked__', 'literal __blocked__ observation stays string "__blocked__"')
  assert(blockedResponse[1] === null, 'undefined transition emits out-of-band null tag')
  assert(!areProbeResponsesEqual(literalResponse, blockedResponse), 'literal "__blocked__" never collides with null blocked tag')

  const sentinelProbe = synthesizeDistinguishingProbe(
    sentinelSystem,
    'emits_literal_blocked',
    'truly_blocked',
    1n,
  )
  assert(
    sentinelProbe !== undefined && sentinelProbe.length === 1 && sentinelProbe[0] === 'step',
    'synthesizer separates literal "__blocked__" from truly blocked transition',
  )
  assert(
    computeProbeSignature(sentinelSystem, 'emits_literal_blocked', [sentinelProbe!]) !==
      computeProbeSignature(sentinelSystem, 'truly_blocked', [sentinelProbe!]),
    'signatures strictly separate literal "__blocked__" from blocked null transition',
  )

  const sentinelSplitter = new PureObservationSplitter(sentinelSystem, { maxDepth: 1n })
  assert(sentinelSplitter.signatureFor('emits_literal_blocked') === sentinelSplitter.signatureFor('truly_blocked'), 'aliased at start')
  assert(sentinelSplitter.refinePair('emits_literal_blocked', 'truly_blocked') !== undefined, 'splitter refines literal vs blocked')
  assert(
    sentinelSplitter.signatureFor('emits_literal_blocked') !== sentinelSplitter.signatureFor('truly_blocked'),
    'splitter signatures separate literal "__blocked__" from truly blocked state',
  )
  assert(sentinelSplitter.currentPartitionClasses === 2n, 'sentinel split strictly increases partition count to 2')

  return `injective_ok|delim_classes=${delimSplitter.currentPartitionClasses.toString()}|sentinel_classes=${sentinelSplitter.currentPartitionClasses.toString()}`
}

/* ============================================================================
 * 9. Paired Negative Control 3: Pure Rule Shift Without Aliasing -> shift_reset
 * ========================================================================== */

function verifyNegativeControlPureRuleShift(): string {
  type LeverState = 'idle' | 'done'
  type LeverAction = 'pull_primary' | 'pull_backup'
  let activeLever: LeverAction = 'pull_primary'
  let oracleCalls = 0n

  const leverEnvironment: DiscreteEnvironment<LeverState, LeverAction, string> = {
    actions: ['pull_primary', 'pull_backup'],
    observe: (state) => state,
    encodeObservation: (observation) => observation,
    encodeState: () => {
      oracleCalls += 1n
      throw new Error('ORACLE_FORBIDDEN')
    },
    encodeAction: (action) => action,
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (state) => state === 'done',
    step: (state, action) => {
      if (state === 'idle' && action === activeLever) {
        return { nextState: 'done', cost: 1n }
      }
      return { nextState: state, cost: 1n }
    },
  }

  const splitter = new PureObservationSplitter(leverEnvironment, { maxDepth: 2n })
  const wrapped = wrapEnvironmentWithPureObservationIdentity(leverEnvironment, splitter)
  const agent = new AdaptiveGeneralAgent<LeverState, LeverAction, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 32n,
  })

  const ep1 = agent.solveEpisode(wrapped, 'idle', 10n)
  assert(ep1.solved && ep1.aliasSplitsTriggered === 0n && ep1.shiftResetsTriggered === 0n, 'lever Ep 1 solves cleanly')

  // Flip the world rule on the identical probe signature 'idle' -> must trigger shift_reset, NOT alias_split!
  activeLever = 'pull_backup'
  const ep2 = agent.solveEpisode(wrapped, 'idle', 10n)
  assert(ep2.solved, 'lever Ep 2 recovers after world rule shift')
  assert(ep2.shiftResetsTriggered === 1n, 'lever Ep 2 triggers exact 1 shift_reset')
  assert(ep2.aliasSplitsTriggered === 0n, 'lever Ep 2 triggers 0 alias_splits on true rule shift')
  assert(splitter.totalSplits === 0n, 'splitter stays at 0 splits on pure rule shift')
  assert(splitter.totalShiftDetections === 1n, 'splitter records exact 1 shift_detected')
  assert(oracleCalls === 0n, 'ZERO calls to poisoned encodeState oracle on pure rule shift')

  return `lever_resets=${ep2.shiftResetsTriggered.toString()}|lever_splits=${splitter.totalSplits.toString()}`
}

/* ============================================================================
 * 10. Input Validation Guards (Zero Silent Clamps) & Bit-Identical Determinism
 * ========================================================================== */

function verifyInputValidationGuards(): void {
  const { environment } = createAliasedMineEnvironmentWithPoisonOracle()
  assertThrowsRangeError(
    () => synthesizeDistinguishingProbe(environment, 'mine_barren', 'mine_rich', -1n),
    'negative maxDepth',
  )
  assertThrowsRangeError(
    () => synthesizeDistinguishingProbe(environment, 'mine_barren', 'mine_rich', 2n, 0n),
    'zero expansionLimit',
  )
  assertThrowsRangeError(
    () => new PureObservationSplitter(environment, { maxDepth: 0n }),
    'zero splitter maxDepth',
  )
  assertThrowsRangeError(
    () => new PureObservationSplitter(environment, { expansionLimit: 0n }),
    'zero splitter expansionLimit',
  )
  assertThrowsRangeError(
    () => new PureObservationSplitter(environment, { maxProbesPerObservation: 0n }),
    'zero splitter maxProbesPerObservation',
  )
}

function runDeterministicSuite(): {
  readonly fingerprint: string
  readonly craftBeaconProbeStepQueries: bigint
} {
  const mineDigest = verifyTheorem18AliasedMine()
  const lockDigest = verifyDepthTwoLatentLock()
  const beaconResult = verifyCraftBeaconZeroOracleIntegration()
  const twinDigest = verifyNegativeControlBisimilarTwins()
  const boundDigest = verifyNegativeControlFinitePartitionBound()
  const driftDigest = verifyProbeActionDriftAndStaleSignatureFlush()
  const capacityDigest = verifyProbeCapacitySaturationNotShift()
  const injectiveDigest = verifyInjectiveEncodingCollisionImmunity()
  const shiftDigest = verifyNegativeControlPureRuleShift()
  return {
    fingerprint: [
      mineDigest,
      lockDigest,
      beaconResult.digest,
      twinDigest,
      boundDigest,
      driftDigest,
      capacityDigest,
      injectiveDigest,
      shiftDigest,
    ].join(' || '),
    craftBeaconProbeStepQueries: beaconResult.probeStepQueries,
  }
}

const firstRun = runDeterministicSuite()
const secondRun = runDeterministicSuite()
assert(
  firstRun.fingerprint === secondRun.fingerprint,
  'two independent runs of the full pure-observation verification suite are bit-identical',
)
verifyInputValidationGuards()

console.log(
  `PASS pure-observation-splitting | assertions=${assertions} | craft_beacon_probe_step_queries=${firstRun.craftBeaconProbeStepQueries.toString()} | parameters=(k_continuous=0, k_discrete=3: maxDepth, expansionLimit, maxProbesPerObservation) | deterministic=bit_identical`,
)
