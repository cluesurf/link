/**
 * Deterministic Verification Lab: Reset-Free Viable Homing Probes (Link Theory)
 *
 * Mirrors `code/proof/Link/ResetFreeHomingProbe.lean`
 * (`Link.reset_free_viable_homing_identifies_live_state`) and verifies:
 * 1. Scale-invariant `DetProblem` unification: `buildResetFreeHomingProblem` and
 *    `buildViableGoalProblem` both emit standard `Link.DetProblem` instances solved
 *    by ONE generic `solveDetProblemByBfs` solver and verified via `executeActions`
 *    and `hasProblemGap` from `intelligence-foundation.ts`.
 * 2. Irreversible consumable vial witness: exact `[dip_indicator]` synthesis,
 *    irreversibility proof across all actions, live zero-reset homing + post-probe
 *    planning solving BOTH hidden initial states to `neutralized_goal` with 100%
 *    viability, plus exhaustive open-loop failure check through depth 4.
 * 3. Depth-2 irreversible latch world requiring a 2-step irreversible homing sequence
 *    (`depth = 1` fails, `depth = 2` succeeds live with zero reset for both hidden states).
 * 4. Paired negative control 1: destructive-probe impossibility world returning
 *    `'no_viable_homing_within_depth'` across depths `1..4` (matching Lean Part 4).
 * 5. Paired negative control 2: fail-closed expansion budget exhaustion
 *    (`maxExpansions = 1n` -> `'expansion_budget_exhausted'`, zero silent clamps).
 * 6. Input validation guards (`RangeError` on empty belief set, negative `maxDepth`,
 *    `maxExpansions < 1n`).
 * 7. Bit-identical dual-run determinism + explicit `(k_continuous=0, k_discrete=...)`
 *    parameter disclosure.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero PRNGs, zero `Math.*`,
 * zero wall-clock gating.
 */

import { executeActions, hasProblemGap } from '../../code/base/intelligence-foundation'
import {
  LiveResetFreeRunner,
  type ResetFreeHomingSystem,
  type VialAction,
  type VialState,
  buildResetFreeHomingProblem,
  buildViableGoalProblem,
  createDestructiveProbeWorld,
  createIrreversibleConsumableVialWorld,
  encodeObservationTraceKey,
  executeLiveResetFreeHomingAndPlan,
  solveDetProblemByBfs,
  synthesizeViableHomingSequence,
} from '../../code/base/reset-free-homing'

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
 * 1. Positive Control 1: Irreversible Consumable Vial World & DetProblem Unification
 * ========================================================================== */

function verifyIrreversibleConsumableVialWorld(): string {
  const { system, initialBeliefStates } = createIrreversibleConsumableVialWorld()

  // Initial states are distinct yet share identical coarse observation `clear_liquid`
  assert(
    system.encodeObservation(system.observe('untested_acid')) === 'clear_liquid',
    'untested_acid emits clear_liquid',
  )
  assert(
    system.encodeObservation(system.observe('untested_base')) === 'clear_liquid',
    'untested_base emits clear_liquid',
  )

  // Verify scale-invariant belief-space DetProblem formulation directly via IntelligenceFoundation
  const homingBundle = buildResetFreeHomingProblem(system, initialBeliefStates)
  assert(hasProblemGap(homingBundle.problem), 'vial belief-space homing DetProblem has a genuine gap')
  const directBeliefSearch = solveDetProblemByBfs(homingBundle, 2n, 4096n)
  assert(
    directBeliefSearch.status === 'found' &&
      directBeliefSearch.actions.length === 1 &&
      directBeliefSearch.actions[0] === 'dip_indicator',
    'generic DetProblem BFS solves belief-space homing problem directly with [dip_indicator]',
  )
  const beliefExecution = executeActions(homingBundle.problem, directBeliefSearch.actions)
  assert(
    beliefExecution.valid && beliefExecution.reachedDesired && beliefExecution.length === 1n,
    'IntelligenceFoundation.executeActions verifies [dip_indicator] as a valid DetProblem Solution',
  )

  // Verify strict irreversibility: no action can return tested_acid or tested_base to any untested state
  const testedStates: readonly VialState[] = ['tested_acid', 'tested_base']
  for (let stateIndex = 0; stateIndex < testedStates.length; stateIndex += 1) {
    const tested = testedStates[stateIndex]!
    for (let actionIndex = 0; actionIndex < system.actions.length; actionIndex += 1) {
      const action = system.actions[actionIndex]!
      const next = system.step(tested, action)
      assert(
        next !== 'untested_acid' && next !== 'untested_base',
        `irreversibility: step(${tested}, ${action}) = ${next} never returns to untested`,
      )
    }
  }

  // Depth 0 cannot home because both untested states share clear_liquid
  const depth0 = synthesizeViableHomingSequence(system, initialBeliefStates, 0n, 4096n)
  assert(
    depth0.status === 'no_viable_homing_within_depth',
    'depth 0 cannot separate aliased untested vials',
  )

  // Depth 2 synthesizes exact shortest viable homing sequence ['dip_indicator']
  const synthesis = synthesizeViableHomingSequence(system, initialBeliefStates, 2n, 4096n)
  assert(synthesis.status === 'found', `vial homing synthesis succeeded (got ${synthesis.status})`)
  assert(
    synthesis.sequence.length === 1 && synthesis.sequence[0] === 'dip_indicator',
    `shortest viable homing sequence is ['dip_indicator'] (got ${JSON.stringify(synthesis.sequence)})`,
  )
  assert(synthesis.landingMap.size === 2, 'landingMap maps exact 2 observable traces')
  assert(
    synthesis.landingMap.get(encodeObservationTraceKey(['clear_liquid', 'litmus_red'])) ===
      'tested_acid',
    'trace [clear_liquid, litmus_red] maps to tested_acid',
  )
  assert(
    synthesis.landingMap.get(encodeObservationTraceKey(['clear_liquid', 'litmus_blue'])) ===
      'tested_base',
    'trace [clear_liquid, litmus_blue] maps to tested_base',
  )

  // Verify outer object-level DetProblem from tested_acid / tested_base via the SAME generic solver
  const acidGoalBundle = buildViableGoalProblem(system, 'tested_acid')
  const acidGoalSearch = solveDetProblemByBfs(acidGoalBundle, 4n, 4096n)
  assert(
    acidGoalSearch.status === 'found' &&
      executeActions(acidGoalBundle.problem, acidGoalSearch.actions).reachedDesired,
    'same generic DetProblem solver solves outer viable goal from tested_acid',
  )
  const baseGoalBundle = buildViableGoalProblem(system, 'tested_base')
  const baseGoalSearch = solveDetProblemByBfs(baseGoalBundle, 4n, 4096n)
  assert(
    baseGoalSearch.status === 'found' &&
      executeActions(baseGoalBundle.problem, baseGoalSearch.actions).reachedDesired,
    'same generic DetProblem solver solves outer viable goal from tested_base',
  )

  // Verify LiveResetFreeRunner exposes ZERO reset/rewind capability on its public interface
  const probeRunner = new LiveResetFreeRunner(system, 'untested_acid')
  assert(
    !('reset' in probeRunner) && !('rewind' in probeRunner) && !('setState' in probeRunner),
    'LiveResetFreeRunner exposes zero reset/rewind/setState methods',
  )

  // Execute LIVE with zero reset on hidden untested_acid
  const acidRun = executeLiveResetFreeHomingAndPlan(
    system,
    'untested_acid',
    initialBeliefStates,
    synthesis.sequence,
    synthesis.landingMap,
  )
  assert(acidRun.status === 'solved', `untested_acid live run solved (got ${acidRun.status})`)
  assert(acidRun.identifiedPostProbeState === 'tested_acid', 'acid run identified tested_acid from trace')
  assert(acidRun.identifiedMatchesLivePostProbeState, 'acid identified state matches actual live post-probe state')
  assert(
    acidRun.postHomingPlan.length === 1 && acidRun.postHomingPlan[0] === 'add_base',
    'acid post-homing plan is [add_base]',
  )
  assert(acidRun.goalReached && acidRun.remainedViable, 'acid run reached goal with 100% viability')
  assert(acidRun.totalLiveSteps === 2n, 'acid run took exact 2 irreversible live steps')
  assert(acidRun.transitionLog.length === 2, 'acid transition log has exact 2 single-shot entries')
  assert(
    acidRun.transitionLog[0]!.action === 'dip_indicator' &&
      acidRun.transitionLog[0]!.observationKey === 'litmus_red' &&
      acidRun.transitionLog[1]!.action === 'add_base' &&
      acidRun.transitionLog[1]!.observationKey === 'neutral_clear',
    'acid transition log records exact irreversible live trajectory',
  )

  // Execute LIVE with zero reset on hidden untested_base
  const baseRun = executeLiveResetFreeHomingAndPlan(
    system,
    'untested_base',
    initialBeliefStates,
    synthesis.sequence,
    synthesis.landingMap,
  )
  assert(baseRun.status === 'solved', `untested_base live run solved (got ${baseRun.status})`)
  assert(baseRun.identifiedPostProbeState === 'tested_base', 'base run identified tested_base from trace')
  assert(baseRun.identifiedMatchesLivePostProbeState, 'base identified state matches actual live post-probe state')
  assert(
    baseRun.postHomingPlan.length === 1 && baseRun.postHomingPlan[0] === 'add_acid',
    'base post-homing plan is [add_acid]',
  )
  assert(baseRun.goalReached && baseRun.remainedViable, 'base run reached goal with 100% viability')
  assert(baseRun.totalLiveSteps === 2n, 'base run took exact 2 irreversible live steps')
  assert(baseRun.transitionLog.length === 2, 'base transition log has exact 2 single-shot entries')
  assert(
    baseRun.transitionLog[0]!.action === 'dip_indicator' &&
      baseRun.transitionLog[0]!.observationKey === 'litmus_blue' &&
      baseRun.transitionLog[1]!.action === 'add_acid' &&
      baseRun.transitionLog[1]!.observationKey === 'neutral_clear',
    'base transition log records exact irreversible live trajectory',
  )

  // Open-loop separation cross-check (mirrors Lean Part 3): enumerate all open-loop sequences up to length 4
  let openLoopCandidatesChecked = 0n
  const openLoopQueue: (readonly VialAction[])[] = [[]]
  let queueHead = 0
  while (queueHead < openLoopQueue.length) {
    const candidate = openLoopQueue[queueHead]!
    queueHead += 1
    openLoopCandidatesChecked += 1n

    let acidState: VialState = 'untested_acid'
    let baseState: VialState = 'untested_base'
    for (let index = 0; index < candidate.length; index += 1) {
      const action = candidate[index]!
      acidState = system.step(acidState, action)
      baseState = system.step(baseState, action)
    }
    assert(
      !(acidState === 'neutralized_goal' && baseState === 'neutralized_goal'),
      `no open-loop sequence solves both untested vials (checked ${JSON.stringify(candidate)})`,
    )

    if (candidate.length < 4) {
      for (let actionIndex = 0; actionIndex < system.actions.length; actionIndex += 1) {
        openLoopQueue.push([...candidate, system.actions[actionIndex]!])
      }
    }
  }
  assert(
    openLoopCandidatesChecked === 121n,
    `checked all 1 + 3 + 9 + 27 + 81 = 121 open-loop sequences (got ${openLoopCandidatesChecked.toString()})`,
  )

  return `vial_seq=${JSON.stringify(synthesis.sequence)}|acid_steps=${acidRun.totalLiveSteps.toString()}|base_steps=${baseRun.totalLiveSteps.toString()}|open_loop_checked=${openLoopCandidatesChecked.toString()}`
}

/* ============================================================================
 * 2. Positive Control 2: Depth-2 Irreversible Latch World
 * ========================================================================== */

type LatchState =
  | 'sealed_alpha'
  | 'sealed_beta'
  | 'unsealed_alpha'
  | 'unsealed_beta'
  | 'sensor_high'
  | 'sensor_low'
  | 'goal_calibrated'
  | 'ruined_module'

type LatchAction = 'unseal' | 'charge_sensor' | 'commit_alpha' | 'commit_beta'

type LatchObservation =
  | 'sealed_casing'
  | 'exposed_chamber'
  | 'reading_high'
  | 'reading_low'
  | 'calibrated_ok'
  | 'module_fault'

function createDepthTwoIrreversibleLatchWorld(): {
  readonly system: ResetFreeHomingSystem<LatchState, LatchAction, LatchObservation>
  readonly initialBeliefStates: readonly LatchState[]
} {
  const states: readonly LatchState[] = [
    'sealed_alpha',
    'sealed_beta',
    'unsealed_alpha',
    'unsealed_beta',
    'sensor_high',
    'sensor_low',
    'goal_calibrated',
    'ruined_module',
  ]
  const actions: readonly LatchAction[] = ['unseal', 'charge_sensor', 'commit_alpha', 'commit_beta']

  const system: ResetFreeHomingSystem<LatchState, LatchAction, LatchObservation> = {
    states,
    actions,
    observe: (state) => {
      switch (state) {
        case 'sealed_alpha':
        case 'sealed_beta':
          return 'sealed_casing'
        case 'unsealed_alpha':
        case 'unsealed_beta':
          return 'exposed_chamber'
        case 'sensor_high':
          return 'reading_high'
        case 'sensor_low':
          return 'reading_low'
        case 'goal_calibrated':
          return 'calibrated_ok'
        case 'ruined_module':
          return 'module_fault'
      }
    },
    encodeObservation: (observation) => observation,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    isViable: (state) => state !== 'ruined_module',
    isGoal: (state) => state === 'goal_calibrated',
    step: (state, action) => {
      if (state === 'goal_calibrated') return 'goal_calibrated'
      if (state === 'ruined_module') return 'ruined_module'
      if (state === 'sealed_alpha') {
        if (action === 'unseal') return 'unsealed_alpha'
        if (action === 'charge_sensor') return 'sealed_alpha'
        if (action === 'commit_alpha') return 'goal_calibrated'
        return 'ruined_module'
      }
      if (state === 'sealed_beta') {
        if (action === 'unseal') return 'unsealed_beta'
        if (action === 'charge_sensor') return 'sealed_beta'
        if (action === 'commit_beta') return 'goal_calibrated'
        return 'ruined_module'
      }
      if (state === 'unsealed_alpha') {
        if (action === 'unseal') return 'unsealed_alpha'
        if (action === 'charge_sensor') return 'sensor_high'
        if (action === 'commit_alpha') return 'goal_calibrated'
        return 'ruined_module'
      }
      if (state === 'unsealed_beta') {
        if (action === 'unseal') return 'unsealed_beta'
        if (action === 'charge_sensor') return 'sensor_low'
        if (action === 'commit_beta') return 'goal_calibrated'
        return 'ruined_module'
      }
      if (state === 'sensor_high') {
        if (action === 'commit_alpha') return 'goal_calibrated'
        if (action === 'commit_beta') return 'ruined_module'
        return 'sensor_high'
      }
      // sensor_low
      if (action === 'commit_beta') return 'goal_calibrated'
      if (action === 'commit_alpha') return 'ruined_module'
      return 'sensor_low'
    },
  }

  return {
    system,
    initialBeliefStates: ['sealed_alpha', 'sealed_beta'],
  }
}

function verifyDepthTwoIrreversibleLatchWorld(): string {
  const { system, initialBeliefStates } = createDepthTwoIrreversibleLatchWorld()

  // Verify irreversibility: once unsealed or charged, no action can return to sealed_alpha/sealed_beta
  const postSealStates: readonly LatchState[] = [
    'unsealed_alpha',
    'unsealed_beta',
    'sensor_high',
    'sensor_low',
  ]
  for (let stateIndex = 0; stateIndex < postSealStates.length; stateIndex += 1) {
    const state = postSealStates[stateIndex]!
    for (let actionIndex = 0; actionIndex < system.actions.length; actionIndex += 1) {
      const next = system.step(state, system.actions[actionIndex]!)
      assert(
        next !== 'sealed_alpha' && next !== 'sealed_beta',
        `latch irreversibility: ${state} never returns to sealed`,
      )
    }
  }

  // Depth 1 MUST fail because unseal still aliases both branches as exposed_chamber
  const depth1 = synthesizeViableHomingSequence(system, initialBeliefStates, 1n, 4096n)
  assert(
    depth1.status === 'no_viable_homing_within_depth',
    `depth-1 search fails on depth-2 latch world (got ${depth1.status})`,
  )

  // Depth 2 MUST find exact 2-step homing sequence ['unseal', 'charge_sensor']
  const depth2 = synthesizeViableHomingSequence(system, initialBeliefStates, 2n, 4096n)
  assert(depth2.status === 'found', `depth-2 search succeeds on latch world (got ${depth2.status})`)
  assert(
    depth2.sequence.length === 2 &&
      depth2.sequence[0] === 'unseal' &&
      depth2.sequence[1] === 'charge_sensor',
    `depth-2 homing sequence is ['unseal', 'charge_sensor'] (got ${JSON.stringify(depth2.sequence)})`,
  )

  // Verify depth-2 sequence via IntelligenceFoundation.executeActions on buildResetFreeHomingProblem
  const latchBundle = buildResetFreeHomingProblem(system, initialBeliefStates)
  const latchExecution = executeActions(latchBundle.problem, depth2.sequence)
  assert(
    latchExecution.valid && latchExecution.reachedDesired && latchExecution.length === 2n,
    'IntelligenceFoundation.executeActions verifies depth-2 latch homing sequence as a DetProblem Solution',
  )

  // Live zero-reset execution solves both sealed_alpha and sealed_beta with 100% viability
  const alphaRun = executeLiveResetFreeHomingAndPlan(
    system,
    'sealed_alpha',
    initialBeliefStates,
    depth2.sequence,
    depth2.landingMap,
  )
  assert(
    alphaRun.status === 'solved' &&
      alphaRun.identifiedPostProbeState === 'sensor_high' &&
      alphaRun.identifiedMatchesLivePostProbeState &&
      alphaRun.postHomingPlan.length === 1 &&
      alphaRun.postHomingPlan[0] === 'commit_alpha' &&
      alphaRun.goalReached &&
      alphaRun.remainedViable &&
      alphaRun.totalLiveSteps === 3n,
    'depth-2 latch solves hidden sealed_alpha live with zero reset in 3 viable steps',
  )

  const betaRun = executeLiveResetFreeHomingAndPlan(
    system,
    'sealed_beta',
    initialBeliefStates,
    depth2.sequence,
    depth2.landingMap,
  )
  assert(
    betaRun.status === 'solved' &&
      betaRun.identifiedPostProbeState === 'sensor_low' &&
      betaRun.identifiedMatchesLivePostProbeState &&
      betaRun.postHomingPlan.length === 1 &&
      betaRun.postHomingPlan[0] === 'commit_beta' &&
      betaRun.goalReached &&
      betaRun.remainedViable &&
      betaRun.totalLiveSteps === 3n,
    'depth-2 latch solves hidden sealed_beta live with zero reset in 3 viable steps',
  )

  return `latch_seq=${JSON.stringify(depth2.sequence)}|latch_expansions=${depth2.expansions.toString()}|alpha_steps=${alphaRun.totalLiveSteps.toString()}|beta_steps=${betaRun.totalLiveSteps.toString()}`
}

/* ============================================================================
 * 3. Paired Negative Control 1: Destructive-Probe Impossibility Boundary
 * ========================================================================== */

function verifyNegativeControlDestructiveProbeWorld(): string {
  const { system, initialBeliefStates } = createDestructiveProbeWorld()

  // Non-vacuity witness: smashing WOULD distinguish box_a and box_b if viability were ignored
  assert(
    system.encodeObservation(system.observe(system.step('box_a', 'smash'))) === 'debris_a' &&
      system.encodeObservation(system.observe(system.step('box_b', 'smash'))) === 'debris_b',
    'smash distinguishes box_a from box_b if viability is ignored',
  )
  assert(
    !system.isViable(system.step('box_a', 'smash')) &&
      !system.isViable(system.step('box_b', 'smash')),
    'smash destroys viability on both box_a and box_b',
  )

  // Across depths 1..4, NO viable homing sequence exists (mirrors Lean Part 4)
  const expansionCounts: string[] = []
  for (let depth = 1n; depth <= 4n; depth += 1n) {
    const result = synthesizeViableHomingSequence(system, initialBeliefStates, depth, 4096n)
    assert(
      result.status === 'no_viable_homing_within_depth',
      `destructive world has no viable homing at depth=${depth.toString()} (got ${result.status})`,
    )
    assert(result.sequence.length === 0 && result.landingMap.size === 0, 'empty sequence and map on failure')
    expansionCounts.push(`${depth.toString()}:${result.expansions.toString()}`)
  }

  // Attempting to execute destructive ['smash'] live fails closed with homing_viability_violated
  const emptyDestructiveMap = new Map<string, (typeof initialBeliefStates)[number]>()
  const smashProbe = ['smash'] as const
  const unsafeLive = executeLiveResetFreeHomingAndPlan(
    system,
    'box_a',
    initialBeliefStates,
    smashProbe,
    emptyDestructiveMap,
  )
  assert(
    unsafeLive.status === 'homing_viability_violated' && !unsafeLive.remainedViable,
    'live execution of smash fails closed with homing_viability_violated',
  )

  return `destructive_depths=${expansionCounts.join(',')}|unsafe_status=${unsafeLive.status}`
}

/* ============================================================================
 * 4. Paired Negative Control 2: Budget Exhaustion Fail-Closed (Zero Silent Clamp)
 * ========================================================================== */

function verifyNegativeControlBudgetExhaustion(): string {
  const { system, initialBeliefStates } = createDepthTwoIrreversibleLatchWorld()

  // With maxDepth=2 and maxExpansions=1n, expanding depth 0 cannot solve depth-2 latch,
  // and queued depth-1 child trips the strict expansion budget fail-closed.
  const exhausted = synthesizeViableHomingSequence(system, initialBeliefStates, 2n, 1n)
  assert(
    exhausted.status === 'expansion_budget_exhausted',
    `maxExpansions=1n on depth-2 latch fails closed with expansion_budget_exhausted (got ${exhausted.status})`,
  )
  assert(
    exhausted.expansions === 1n,
    `budget exhaustion reports exact expansions=1n (got ${exhausted.expansions.toString()})`,
  )
  assert(
    exhausted.sequence.length === 0 && exhausted.landingMap.size === 0,
    'budget exhaustion returns empty sequence and empty landingMap',
  )

  return `budget_status=${exhausted.status}|budget_expansions=${exhausted.expansions.toString()}`
}

/* ============================================================================
 * 5. Input Validation Guards (Zero Silent Clamps) & Bit-Identical Determinism
 * ========================================================================== */

function verifyInputValidationGuards(): void {
  const { system, initialBeliefStates } = createIrreversibleConsumableVialWorld()

  assertThrowsRangeError(
    () => synthesizeViableHomingSequence(system, [], 2n, 4096n),
    'empty initialBeliefStates in synthesizeViableHomingSequence',
  )
  assertThrowsRangeError(
    () => synthesizeViableHomingSequence(system, initialBeliefStates, -1n, 4096n),
    'negative maxDepth',
  )
  assertThrowsRangeError(
    () => synthesizeViableHomingSequence(system, initialBeliefStates, 2n, 0n),
    'zero maxExpansions',
  )
  assertThrowsRangeError(
    () => synthesizeViableHomingSequence(system, initialBeliefStates, 2n, -5n),
    'negative maxExpansions',
  )
  assertThrowsRangeError(
    () => buildResetFreeHomingProblem(system, []),
    'empty initialBeliefStates in buildResetFreeHomingProblem',
  )
  const dipProbe: readonly VialAction[] = ['dip_indicator']
  assertThrowsRangeError(
    () =>
      executeLiveResetFreeHomingAndPlan(
        system,
        'untested_acid',
        [],
        dipProbe,
        new Map<string, VialState>(),
      ),
    'empty initialBeliefStates in executeLiveResetFreeHomingAndPlan',
  )
  assertThrowsRangeError(
    () =>
      executeLiveResetFreeHomingAndPlan(
        system,
        'tested_acid',
        initialBeliefStates,
        dipProbe,
        new Map<string, VialState>(),
      ),
    'hiddenInitialState outside initialBeliefStates in executeLiveResetFreeHomingAndPlan',
  )
}

function runDeterministicSuite(): string {
  const vialDigest = verifyIrreversibleConsumableVialWorld()
  const latchDigest = verifyDepthTwoIrreversibleLatchWorld()
  const destructiveDigest = verifyNegativeControlDestructiveProbeWorld()
  const budgetDigest = verifyNegativeControlBudgetExhaustion()
  return [vialDigest, latchDigest, destructiveDigest, budgetDigest].join(' || ')
}

const firstRunFingerprint = runDeterministicSuite()
const secondRunFingerprint = runDeterministicSuite()
assert(
  firstRunFingerprint === secondRunFingerprint,
  'two independent runs of the reset-free viable homing suite are bit-identical',
)
verifyInputValidationGuards()

console.log(
  `PASS reset-free-homing | assertions=${assertions} | parameters=(k_continuous=0, k_discrete=2: maxDepth, maxExpansions) | deterministic=bit_identical`,
)
