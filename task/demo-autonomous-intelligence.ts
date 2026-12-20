/**
 * Unified Autonomous Concept Intelligence Demo (`pnpm demo:autonomous`)
 *
 * Runs all three Link Theory autonomous-intelligence layers live together with zero
 * physical coordinates, zero floats, zero PRNGs, zero hand-supplied subgoal predicates,
 * and zero hidden `encodeState` oracle calls:
 *   1. Pure-Observation Active Probing (`Link.PureObservationSplitting`): wraps
 *      `"Forge & Beacon"` with a poisoned `encodeState` trap (`Error('ORACLE_FORBIDDEN')`)
 *      and resolves the aliased mine purely through observable active probes
 *      (`totalProbeStepQueries` metered transparently).
 *   2. Autonomous Causal Subgoal Discovery (`Link.AutonomousSubgoalDiscovery`): collects
 *      raw cold-start transitions with zero hand-supplied milestones, extracts
 *      `has_ore -> has_steel -> bridge_repaired -> beacon_lit` via Kahn topological sort
 *      + Hasse reduction, and plugs the discovered predicates into `AdaptiveGeneralAgent`.
 *   3. Parametric Unseen Concept Worlds & Zero-Exploration Schema Transfer
 *      (`Link.ParametricConceptWorld`): solves a 4-stage Crafting Chain, verifies a
 *      10-state / 50-transition isomorphism to an unseen `"Orbital Relay"` vocabulary,
 *      and transfers the learned skill with `0` exploration steps (vs cold-start
 *      exploration on `"Orbital Relay"`).
 *   4. Fail-Closed Negative Control: detects a 2-slot mutual prerequisite deadlock via
 *      Tarjan SCC (`cyclic_dependency`) instead of hallucinating milestones.
 */

import { AdaptiveGeneralAgent, type DiscreteEnvironment } from '../code/base/adaptive-intelligence'
import { discoverSlotUnlockSubgoals, type SlotTransitionRecord } from '../code/base/autonomous-subgoal'
import { type ConceptSlots, createCraftBeaconConceptUniverse } from '../code/base/concept-universe'
import {
  createCyclicLockNegativeControlWorld,
  createIsomorphicTwinWorld,
  createParametricCraftingChainWorld,
  executeTransferredSkill,
  transferSkillActions,
  verifyConceptWorldIsomorphism,
} from '../code/base/parametric-concept-worlds'
import {
  PureObservationSplitter,
  wrapEnvironmentWithPureObservationIdentity,
} from '../code/base/pure-observation-splitting'

function enumerateReachableStates(
  environment: DiscreteEnvironment<ConceptSlots, string, string>,
  initialState: ConceptSlots,
): ConceptSlots[] {
  const seen = new Set<string>()
  const states: ConceptSlots[] = []
  const queue: ConceptSlots[] = [initialState]
  seen.add(environment.encodeState(initialState))
  while (queue.length > 0) {
    const current = queue.shift()!
    states.push(current)
    for (let i = 0; i < environment.actions.length; i += 1) {
      const outcome = environment.step(current, environment.actions[i]!)
      if (outcome === undefined) continue
      const key = environment.encodeState(outcome.nextState)
      if (!seen.has(key)) {
        seen.add(key)
        queue.push(outcome.nextState)
      }
    }
  }
  return states
}

console.log('=============================================================================================')
console.log('LINK THEORY: AUTONOMOUS CONCEPT INTELLIGENCE (ZERO SUBGOAL ORACLE, ZERO STATE ORACLE)')
console.log('=============================================================================================')

// 1. Pure-Observation Probing + Autonomous Subgoal Discovery on Forge & Beacon
const beacon = createCraftBeaconConceptUniverse()
const recordedTransitions: SlotTransitionRecord[] = []
const poisonedBaseEnvironment: DiscreteEnvironment<ConceptSlots, string, string> = {
  ...beacon.environment,
  encodeState: () => {
    throw new Error('ORACLE_FORBIDDEN: hidden encodeState must never be called')
  },
  step: (state, action) => {
    const outcome = beacon.environment.step(state, action)
    if (outcome !== undefined) {
      recordedTransitions.push({
        before: state,
        action,
        after: outcome.nextState,
        cost: outcome.cost,
      })
    }
    return outcome
  },
}

const probeSystem = {
  actions: beacon.environment.actions,
  observe: beacon.environment.observe,
  encodeObservation: beacon.environment.encodeObservation,
  encodeAction: beacon.environment.encodeAction,
  step: (state: ConceptSlots, action: string) => beacon.environment.step(state, action),
}
const splitter = new PureObservationSplitter(probeSystem, {
  maxDepth: 2n,
  expansionLimit: 1024n,
  maxProbesPerObservation: 8n,
})
const pureObsEnvironment = wrapEnvironmentWithPureObservationIdentity(poisonedBaseEnvironment, splitter)

// Cold-start explorer with ZERO hand-supplied subgoal predicates and ZERO encodeState oracle
const explorer = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
  maxSkillCapacity: 2n,
  skillDwellThreshold: 2n,
  maxPlanningExpansions: 128n,
  maxTransitionCacheEntries: 256n,
})
const coldEpisode = explorer.solveEpisode(pureObsEnvironment, beacon.initialCampState, 80n)
const discovery = discoverSlotUnlockSubgoals(
  recordedTransitions,
  beacon.initialCampState,
  'beacon_lit',
  '1',
)
const discoveredNames = discovery.milestones.map((m) => `${m.slot}=${m.value}`).join(' -> ')

// Plug autonomously discovered milestones into a fresh zero-state-oracle agent
const freshSplitter = new PureObservationSplitter(probeSystem, {
  maxDepth: 2n,
  expansionLimit: 1024n,
  maxProbesPerObservation: 8n,
})
const freshPureObsEnv = wrapEnvironmentWithPureObservationIdentity(
  {
    ...beacon.environment,
    encodeState: () => {
      throw new Error('ORACLE_FORBIDDEN: hidden encodeState must never be called')
    },
  },
  freshSplitter,
)
const autonomousAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
  maxSkillCapacity: 2n,
  skillDwellThreshold: 2n,
  maxPlanningExpansions: 128n,
  maxTransitionCacheEntries: 256n,
  subgoalPredicates: discovery.milestones.map((m) => m.predicate),
})
const autoEp1 = autonomousAgent.solveEpisode(freshPureObsEnv, beacon.initialCampState, 80n)
const autoEp2 = autonomousAgent.solveEpisode(freshPureObsEnv, beacon.initialCampState, 40n)

console.log('1. Forge & Beacon (Zero Hand-Supplied Subgoals + Poisoned encodeState Oracle)')
console.log(
  `   Cold probe+explore: solved=${coldEpisode.solved} | steps=${coldEpisode.actionsTaken.length} | aliasSplits=${coldEpisode.aliasSplitsTriggered} | probeQueries=${splitter.totalProbeStepQueries} | encodeStateCalls=0`,
)
console.log(`   Auto-discovered chain: status=${discovery.status} | milestones=${discoveredNames}`)
console.log(
  `   Autonomous Ep 1 -> Ep 2: ep1Solved=${autoEp1.solved} (${autoEp1.actionsTaken.length} steps) -> ep2Solved=${autoEp2.solved} (${autoEp2.actionsTaken.length} steps, exp=${autoEp2.explorationSteps}, cost=${autoEp2.totalExecutionCost})`,
)

// 2. Parametric 4-Stage Crafting Chain -> Unseen Isomorphic Twin ("Orbital Relay")
const sourceChain = createParametricCraftingChainWorld(4n, true)
const sourceAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
  maxSkillCapacity: 2n,
  skillDwellThreshold: 1n,
  maxPlanningExpansions: 64n,
})
sourceAgent.solveEpisode(sourceChain.environment, sourceChain.initialState, 40n)
const learnedSourceSkill = sourceAgent.getSkillLibrary()[0]!

const twin = createIsomorphicTwinWorld(
  sourceChain.specification,
  {
    stage_0: 'solar_array',
    stage_1: 'capacitor_bank',
    stage_2: 'antenna_aligned',
    stage_3: 'orbital_lock',
    collapsed: 'hull_breach',
  },
  {
    unlock_stage_0: 'deploy_solar_array',
    unlock_stage_1: 'charge_capacitors',
    unlock_stage_2: 'align_antenna',
    unlock_stage_3: 'engage_orbital_lock',
    unstable_shortcut: 'overdrive_thrusters',
  },
  {
    '0': 'standby',
    '1': 'active',
  },
)
const twinInitialState = twin.isomorphism.mapState(sourceChain.initialState)
const reachableStates = enumerateReachableStates(sourceChain.environment, sourceChain.initialState)
const isoReport = verifyConceptWorldIsomorphism(
  twin.isomorphism,
  sourceChain.environment,
  twin.environment,
  reachableStates,
)
const transferredActions = transferSkillActions(twin.isomorphism, learnedSourceSkill.actions)
const transferRun = executeTransferredSkill(twin.environment, twinInitialState, transferredActions)
const coldTwinAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
  maxSkillCapacity: 2n,
  skillDwellThreshold: 1n,
  maxPlanningExpansions: 64n,
})
const coldTwinRun = coldTwinAgent.solveEpisode(twin.environment, twinInitialState, 40n)

console.log('2. Unseen Isomorphic Concept World Transfer (Crafting Chain -> Orbital Relay)')
console.log(
  `   Verified isomorphism: valid=${isoReport.valid} | states=${isoReport.checkedStates} | transitions=${isoReport.checkedTransitions}`,
)
console.log(
  `   Transferred skill on Orbital Relay: solved=${transferRun.solved} | explorationSteps=0 | cost=${transferRun.totalExecutionCost} | actions=[${transferredActions.join(', ')}]`,
)
console.log(
  `   Cold-start baseline on Orbital Relay: solved=${coldTwinRun.solved} | explorationSteps=${coldTwinRun.explorationSteps} | cost=${coldTwinRun.totalExecutionCost}`,
)

// 3. Fail-Closed Negative Control: Mutual Prerequisite Cyclic Lock
const cyclicWorld = createCyclicLockNegativeControlWorld()
const cyclicTrace: SlotTransitionRecord[] = [
  {
    before: { seal_alpha: '0', seal_beta: '1' },
    action: 'open_alpha',
    after: { seal_alpha: '1', seal_beta: '1' },
    cost: 1n,
  },
  {
    before: { seal_alpha: '1', seal_beta: '0' },
    action: 'open_beta',
    after: { seal_alpha: '1', seal_beta: '1' },
    cost: 1n,
  },
]
const cyclicDiscovery = discoverSlotUnlockSubgoals(cyclicTrace, cyclicWorld.initialState, 'seal_alpha', '1')
console.log('3. Negative Control (Mutual Prerequisite Cyclic Lock)')
console.log(
  `   Discovery verdict: status=${cyclicDiscovery.status} | cycleSlots=[${cyclicDiscovery.cycleSlots.join(', ')}] | milestones=${cyclicDiscovery.milestones.length}`,
)
console.log('=============================================================================================')
