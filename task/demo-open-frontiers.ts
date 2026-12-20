/**
 * Unified Open-Frontiers & Self-Specializing Universal Solver Demo (`pnpm demo:frontiers`)
 *
 * Demonstrates a single domain-agnostic, pure-discrete `bigint` solver
 * (`SelfSpecializingUniversalSolver` backed by `solveUniversalProblem`) closing all six
 * scales (five problem scales plus recursive self-specialization) with zero per-domain
 * solver branches, zero floats, zero PRNGs, and live verified self-specialization:
 *   1. Object Scale: 4-stage Crafting Chain with irreversible traps
 *   2. Sensor Scale: 2-fault noisy 5-channel sensor recovery (`d_H = 5`, zero probabilities)
 *   3. Belief Scale: Reset-free viable homing on an irreversible consumable vial (zero rewind)
 *   4. Abstraction Scale: 12-channel raw integer stream (`512x` distractor collapse -> 3 causal slots)
 *   5. Structural-Analogy Scale: Zero-hint autonomous bijection discovery to unseen `"Orbital Relay"`
 *   6. Meta-Specialization Scale: the same universal solver compiles and certifies its own exact-
 *      optimal specialized solver (rejecting an over-budget lookup table, a suboptimal detour, and
 *      an inadmissible cheating shortcut), drops subsequent solves to `0` expansions, and evicts
 *      the cached specialist automatically when a live world shift invalidates it.
 */

import { buildIsomorphismDiscoveryProblem } from '../code/base/autonomous-isomorphism'
import { buildNoisyRecoveryProblem, buildRepetitionCodebook } from '../code/base/noisy-sensor-recovery'
import {
  createIsomorphicTwinWorld,
  createParametricCraftingChainWorld,
  executeTransferredSkill,
  transferSkillActions,
} from '../code/base/parametric-concept-worlds'
import {
  buildFeatureDiscoveryProblem,
  createRawDistractorStreamWorld,
  decodeChannelMask,
} from '../code/base/raw-stream-discovery'
import {
  buildResetFreeHomingProblem,
  buildViableGoalProblem,
  createIrreversibleConsumableVialWorld,
} from '../code/base/reset-free-homing'
import {
  SelfSpecializingUniversalSolver,
  type SpecializedSolverCandidate,
  type UniversalDiscreteProblem,
} from '../code/base/universal-solver'

const BUDGET = { maxExpansions: 2048n, maxMemoryStates: 2048n } as const
const solver = new SelfSpecializingUniversalSolver(4n)

console.log('=============================================================================================')
console.log('LINK THEORY: ONE SELF-SPECIALIZING UNIVERSAL SOLVER ACROSS ALL SIX SCALES')
console.log('=============================================================================================')

// Scale 1: Object-level Concept World (4-stage Crafting Chain)
const chain = createParametricCraftingChainWorld(4n, true)
const objectProblem: UniversalDiscreteProblem<typeof chain.initialState, string> = {
  initialState: chain.initialState,
  encodeState: chain.environment.encodeState,
  actionsFor: () => chain.environment.actions,
  step: (state, action) => chain.environment.step(state, action),
  isViable: chain.environment.isViable,
  isGoal: chain.environment.isGoal,
}
const s1 = solver.solve('object_chain_4', objectProblem, BUDGET)
console.log(
  `1. Object Scale (4-stage chain)      | solved=${s1.solved} | cost=${s1.totalCost} | expansions=${s1.expansions} | actions=[${s1.actions.join(', ')}]`,
)

// Scale 2: Noisy Sensor Scale (5-channel repetition code, e = 2 faults, zero probabilities)
const codebook = buildRepetitionCodebook(['alpha', 'beta', 'gamma'], 2n)
const corruptedReadout = ['gamma', 'beta', 'alpha', 'alpha', 'alpha'] as const
const sensorBundle = buildNoisyRecoveryProblem(codebook, corruptedReadout, 2n)
const s2 = solver.solve(
  'sensor_rep5_e2',
  {
    initialState: sensorBundle.problem.current,
    encodeState: (v) => JSON.stringify(v),
    actionsFor: () => sensorBundle.actions,
    step: (state, action) => {
      const next = sensorBundle.problem.graph.next(state, action)
      return next === undefined ? undefined : { nextState: next, cost: sensorBundle.problem.graph.cost(state, action) }
    },
    isGoal: sensorBundle.problem.desired,
  },
  BUDGET,
)
const recoveredState = sensorBundle.resolveCodewordState(s2.finalState)
console.log(
  `2. Sensor Scale (2-bit glitch, d=5)  | solved=${s2.solved} | repairs=${s2.totalCost} | expansions=${s2.expansions} | decoded=${recoveredState?.stateKey}`,
)

// Scale 3: Belief Scale (Reset-Free Irreversible Consumable Vial, zero rewind)
const vialWorld = createIrreversibleConsumableVialWorld()
const homingBundle = buildResetFreeHomingProblem(vialWorld.system, vialWorld.initialBeliefStates)
const s3Homing = solver.solve(
  'belief_vial_homing',
  {
    initialState: homingBundle.problem.current,
    encodeState: homingBundle.encodeState,
    actionsFor: () => homingBundle.actions,
    step: (state, action) => {
      const next = homingBundle.problem.graph.next(state, action)
      return next === undefined ? undefined : { nextState: next, cost: homingBundle.problem.graph.cost(state, action) }
    },
    isGoal: homingBundle.problem.desired,
  },
  BUDGET,
)
const liveAcidPost = vialWorld.system.step('untested_acid', s3Homing.actions[0]!)
const acidGoalBundle = buildViableGoalProblem(vialWorld.system, liveAcidPost)
const s3Finish = solver.solve(
  'belief_vial_finish',
  {
    initialState: acidGoalBundle.problem.current,
    encodeState: acidGoalBundle.encodeState,
    actionsFor: () => acidGoalBundle.actions,
    step: (state, action) => {
      const next = acidGoalBundle.problem.graph.next(state, action)
      return next === undefined ? undefined : { nextState: next, cost: acidGoalBundle.problem.graph.cost(state, action) }
    },
    isGoal: acidGoalBundle.problem.desired,
  },
  BUDGET,
)
console.log(
  `3. Belief Scale (irreversible vial)  | homing=[${s3Homing.actions.join(', ')}] -> live=${liveAcidPost} -> finish=[${s3Finish.actions.join(', ')}] | final=${s3Finish.finalState}`,
)

// Scale 4: Abstraction Scale (12 raw integer channels -> 3 causal slots, 512x collapse)
const rawWorld = createRawDistractorStreamWorld(3n, 9n)
const rawSamples = rawWorld.collectDiagnosticSamples()
const featureBundle = buildFeatureDiscoveryProblem(rawSamples, rawWorld.channelCount)
const s4 = solver.solve(
  'abstraction_raw12',
  {
    initialState: featureBundle.problem.current,
    encodeState: (mask) => mask.toString(),
    actionsFor: () => featureBundle.actions,
    step: (state, action) => {
      const next = featureBundle.problem.graph.next(state, action)
      return next === undefined ? undefined : { nextState: next, cost: featureBundle.problem.graph.cost(state, action) }
    },
    isGoal: featureBundle.problem.desired,
  },
  BUDGET,
)
const discoveredChannels = decodeChannelMask(s4.finalState, rawWorld.channelCount)
console.log(
  `4. Abstraction Scale (12 raw ch)     | solved=${s4.solved} | channels=[${discoveredChannels.join(', ')}] | collapse=${1n << BigInt(rawWorld.channelCount - discoveredChannels.length)}x | expansions=${s4.expansions}`,
)

// Scale 5: Structural-Analogy Scale (Zero-Hint Discovery onto Renamed Orbital Relay)
const twin = createIsomorphicTwinWorld(
  chain.specification,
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
  { '0': 'standby', '1': 'active' },
)
const twinInitial = twin.isomorphism.mapState(chain.initialState)
const isoBundle = buildIsomorphismDiscoveryProblem(chain.environment, chain.initialState, twin.environment, twinInitial)
if (isoBundle.preCheckStatus !== 'ready') {
  throw new Error(`Expected ready isomorphism problem, got ${isoBundle.preCheckStatus}`)
}
const s5 = solver.solve(
  'analogy_orbital_relay',
  {
    initialState: isoBundle.problem.current,
    encodeState: isoBundle.encodeState,
    actionsFor: isoBundle.availableActions,
    step: (state, action) => {
      const next = isoBundle.problem.graph.next(state, action)
      return next === undefined ? undefined : { nextState: next, cost: isoBundle.problem.graph.cost(state, action) }
    },
    isGoal: isoBundle.problem.desired,
  },
  BUDGET,
)
const discoveredIso = isoBundle.extractIsomorphism(s5.finalState)
const transferredActions = transferSkillActions(discoveredIso, s1.actions)
const transferRun = executeTransferredSkill(twin.environment, twinInitial, transferredActions)
console.log(
  `5. Analogy Scale (zero-hint Orbital) | solved=${s5.solved} | expansions=${s5.expansions} | transferCost=${transferRun.totalExecutionCost} | exploration=0`,
)

// Scale 6: Recursive Self-Specialization (Meta-Problem solved by the same universal solver)
const gen0 = solver.solve('crafting_chain_4', objectProblem, BUDGET)
const candidates: readonly SpecializedSolverCandidate<typeof chain.initialState, string>[] = [
  { id: 'bloated_lookup', descriptionBits: 64n, emitPlan: () => s1.actions },
  { id: 'suboptimal_detour', descriptionBits: 8n, emitPlan: () => [...s1.actions, 'unlock_stage_3'] },
  { id: 'cheating_shortcut', descriptionBits: 2n, emitPlan: () => ['teleport_goal'] },
  { id: 'compact_optimal_chain', descriptionBits: 6n, emitPlan: () => s1.actions },
]
const compiled = solver.specializeForFamily(
  'crafting_chain_4',
  [objectProblem],
  candidates,
  BUDGET,
  BUDGET,
  12n,
)
const gen2 = solver.solve('crafting_chain_4', objectProblem, BUDGET)

// Live world shift: stage 3 action is rewired to 'unlock_stage_3_alt'; stale specialist must evict cleanly
const shiftedActions = [...chain.environment.actions.filter((a) => a !== 'unlock_stage_3'), 'unlock_stage_3_alt']
const shiftedProblem: UniversalDiscreteProblem<typeof chain.initialState, string> = {
  initialState: chain.initialState,
  encodeState: chain.environment.encodeState,
  actionsFor: () => shiftedActions,
  step: (state, action) => {
    if (action === 'unlock_stage_3') {
      return undefined
    }
    if (action === 'unlock_stage_3_alt') {
      return chain.environment.step(state, 'unlock_stage_3')
    }
    return chain.environment.step(state, action)
  },
  isViable: chain.environment.isViable,
  isGoal: chain.environment.isGoal,
}
const afterShift = solver.solve('crafting_chain_4', shiftedProblem, BUDGET)
if (
  compiled.specializer?.id !== 'compact_optimal_chain' ||
  gen2.expansions !== 0n ||
  !afterShift.staleSpecializerEvicted ||
  !afterShift.solved
) {
  throw new Error('Self-specialization or live shift eviction invariant failed')
}
console.log(
  `6. Meta Self-Specialization          | gen0Exp=${gen0.expansions} -> compiled=${compiled.specializer.id} (${compiled.specializer.descriptionBits}b) -> gen2Exp=${gen2.expansions} (cost=${gen2.totalCost}) | shiftEvicted=${afterShift.staleSpecializerEvicted} (recoveredCost=${afterShift.totalCost})`,
)
console.log('=============================================================================================')
