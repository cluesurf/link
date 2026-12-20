/**
 * Verification Lab: Autonomous Causal Subgoal Discovery & Cycle Obstruction
 *
 * Pure-discrete, 100% deterministic verification suite mirroring Theorems 16 and 17 in
 * `code/proof/Link/AutonomousSubgoalDiscovery.lean` plus live end-to-end integration with
 * `createCraftBeaconConceptUniverse()` and `AdaptiveGeneralAgent`, paired negative controls,
 * dual-method cross-checks against flat BFS, and bit-identical determinism checks.
 *
 * Zero floats, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 */

import {
  AdaptiveGeneralAgent,
  type DiscreteEnvironment,
} from '../../code/base/adaptive-intelligence'
import {
  type SlotTransitionRecord,
  detectUnlockCycle,
  discoverSlotUnlockSubgoals,
  encodeTreeSlots,
  runAutonomousHierarchicalTreeSearch,
} from '../../code/base/autonomous-subgoal'
import {
  type ConceptSlots,
  createCraftBeaconConceptUniverse,
} from '../../code/base/concept-universe'
import {
  type ResourceBudget,
  buildBinaryTreeProblem,
  createBlindBfsTreeSolver,
  evaluateSolverOnProblem,
  natBitWidth,
} from '../../code/base/intelligence-foundation'

let assertionCount = 0

function assert(condition: boolean, message: string): void {
  assertionCount += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrows(callback: () => void, label: string): void {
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

/* ============================================================================
 * 1. Theorem 16 & Dual-Method Cross-Check: Autonomous Tree Discovery vs Flat BFS
 * ========================================================================== */

function verifyTheorem16AutonomousTreeDiscovery(): readonly string[] {
  const trace: string[] = []
  const stageCounts: readonly bigint[] = [2n, 3n, 4n]
  const stageDepths: readonly bigint[] = [2n, 3n]

  for (let stageIndex = 0; stageIndex < stageCounts.length; stageIndex += 1) {
    const stages = stageCounts[stageIndex]!
    for (let depthIndex = 0; depthIndex < stageDepths.length; depthIndex += 1) {
      const stageDepth = stageDepths[depthIndex]!
      const totalDepth = stages * stageDepth
      const perStageExpansions = (1n << stageDepth) - 1n
      const expectedHierarchicalExpansions = stages * perStageExpansions
      const expectedFlatExpansions = (1n << totalDepth) - 1n

      const autonomous = runAutonomousHierarchicalTreeSearch(stages, stageDepth, 1n << stageDepth)
      assert(
        autonomous.discovery.status === 'discovered',
        `autonomous discovery succeeds for stages=${stages.toString()}, depth=${stageDepth.toString()}`,
      )
      assert(
        BigInt(autonomous.discovery.milestones.length) === stages,
        `autonomous discovery recovers exact ${stages.toString()} milestones`,
      )
      assert(
        BigInt(autonomous.discoveredStageDepths.length) === stages,
        `discovered stage depth list matches stages=${stages.toString()}`,
      )
      for (let index = 0; index < autonomous.discoveredStageDepths.length; index += 1) {
        const expectedDepth = BigInt(index + 1) * stageDepth
        assert(
          autonomous.discoveredStageDepths[index] === expectedDepth,
          `discovered stage ${index.toString()} boundary equals ${expectedDepth.toString()}`,
        )
        const milestone = autonomous.discovery.milestones[index]!
        assert(
          !milestone.predicate(encodeTreeSlots(stages, stageDepth, (1n << expectedDepth) - 1n)),
          `discovered milestone ${index.toString()} predicate is false immediately before depth ${expectedDepth.toString()}`,
        )
        assert(
          milestone.predicate(encodeTreeSlots(stages, stageDepth, 1n << expectedDepth)),
          `discovered milestone ${index.toString()} predicate is true at depth ${expectedDepth.toString()}`,
        )
      }
      assert(
        autonomous.search.solved,
        `autonomous hierarchical solver solves binaryTree(${totalDepth.toString()})`,
      )
      assert(
        autonomous.search.execution.valid && autonomous.search.execution.reachedDesired,
        `autonomous hierarchical path executes validly to goal for depth=${totalDepth.toString()}`,
      )
      assert(
        autonomous.search.totalExpansions === expectedHierarchicalExpansions,
        `exact autonomous expansions ${autonomous.search.totalExpansions.toString()} === ${expectedHierarchicalExpansions.toString()}`,
      )
      assert(
        expectedHierarchicalExpansions < expectedFlatExpansions,
        `strict exponential separation ${expectedHierarchicalExpansions.toString()} < ${expectedFlatExpansions.toString()}`,
      )

      // Tight lower boundary: one expansion short of 2^d - 1 must fail.
      const starved = runAutonomousHierarchicalTreeSearch(
        stages,
        stageDepth,
        perStageExpansions - 1n,
      )
      assert(
        !starved.search.solved,
        `autonomous solver fails when per-stage fuel is below 2^d - 1 for stages=${stages.toString()}, depth=${stageDepth.toString()}`,
      )

      // Dual-method cross-check against flat executing BFS on buildBinaryTreeProblem(k * d).
      const treeProblem = buildBinaryTreeProblem(Number(totalDepth))
      const tightBudget: ResourceBudget = {
        maxSteps: expectedHierarchicalExpansions,
        maxMemory: expectedFlatExpansions + 2n,
        maxDescriptionBits: natBitWidth(stages + 1n) + natBitWidth(stageDepth + 1n) + 4n,
      }
      const flatTight = evaluateSolverOnProblem(
        createBlindBfsTreeSolver(expectedFlatExpansions + 2n),
        tightBudget,
        treeProblem,
      )
      assert(
        !flatTight.solved,
        `flat blind BFS fails tight autonomous step budget ${expectedHierarchicalExpansions.toString()} at depth=${totalDepth.toString()}`,
      )

      const unboundedBudget: ResourceBudget = {
        maxSteps: expectedFlatExpansions,
        maxMemory: expectedFlatExpansions * 2n + 4n,
        maxDescriptionBits: 16n,
      }
      const flatUnbounded = evaluateSolverOnProblem(
        createBlindBfsTreeSolver(expectedFlatExpansions + 2n),
        unboundedBudget,
        treeProblem,
      )
      assert(
        flatUnbounded.solved && flatUnbounded.discoverySteps === expectedFlatExpansions,
        `flat blind BFS dual-method cross-check expands exact ${expectedFlatExpansions.toString()} states at depth=${totalDepth.toString()}`,
      )

      trace.push(
        `tree(stages=${stages.toString()},depth=${stageDepth.toString()}):auto=${autonomous.search.totalExpansions.toString()},flat=${flatUnbounded.discoverySteps.toString()}`,
      )
    }
  }
  return trace
}

/* ============================================================================
 * 2. Live Integration: Craft & Beacon Concept Universe + AdaptiveGeneralAgent
 *    (ZERO Hand-Supplied Subgoal Predicates)
 * ========================================================================== */

function verifyCraftBeaconAutonomousIntegration(): readonly string[] {
  const explorationUniverse = createCraftBeaconConceptUniverse()
  const observedTransitions: SlotTransitionRecord[] = []

  // Transparent recording wrapper around the raw environment (no subgoal predicates supplied).
  const recordingEnvironment: DiscreteEnvironment<ConceptSlots, string, string> = {
    actions: explorationUniverse.environment.actions,
    observe: explorationUniverse.environment.observe,
    encodeObservation: explorationUniverse.environment.encodeObservation,
    encodeState: explorationUniverse.environment.encodeState,
    encodeAction: explorationUniverse.environment.encodeAction,
    isViable: explorationUniverse.environment.isViable,
    isActionSafe: explorationUniverse.environment.isActionSafe,
    isGoal: explorationUniverse.environment.isGoal,
    step: (state, action) => {
      const outcome = explorationUniverse.environment.step(state, action)
      if (outcome !== undefined) {
        observedTransitions.push({
          before: state,
          action,
          after: outcome.nextState,
          cost: outcome.cost,
        })
      }
      return outcome
    },
  }

  // Cold exploration agent with ZERO hand-supplied subgoalPredicates.
  const explorerAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: 128n,
    maxTransitionCacheEntries: 256n,
  })
  const coldExploration = explorerAgent.solveEpisode(
    recordingEnvironment,
    explorationUniverse.initialCampState,
    80n,
  )
  assert(
    coldExploration.solved && observedTransitions.length > 0,
    'cold explorer collects raw transitions from Forge & Beacon without hand-supplied subgoals',
  )

  // Autonomously discover the non-clobbering milestone chain purely from observed transitions.
  const discovery = discoverSlotUnlockSubgoals(
    observedTransitions,
    explorationUniverse.initialCampState,
    'beacon_lit',
    '1',
  )
  assert(discovery.status === 'discovered', 'autonomous discovery succeeds on Forge & Beacon transitions')
  assert(discovery.cycleSlots.length === 0, 'Forge & Beacon has zero cycle slots')

  const discoveredChainLabels = discovery.milestones.map(
    (milestone) => `${milestone.slot}=${milestone.value}`,
  )
  const expectedChainLabels = [
    'has_ore=1',
    'has_steel=1',
    'bridge_repaired=1',
    'beacon_lit=1',
  ]
  assert(
    discoveredChainLabels.length === expectedChainLabels.length,
    `discovered exact 4 milestones (got ${discoveredChainLabels.join(' -> ')})`,
  )
  for (let index = 0; index < expectedChainLabels.length; index += 1) {
    assert(
      discoveredChainLabels[index] === expectedChainLabels[index],
      `milestone ${index.toString()} equals ${expectedChainLabels[index]!}`,
    )
  }

  // Verify direct transitive-reduced Hasse edges.
  const dependencyLabels = discovery.dependencies.map(
    (dependency) =>
      `${dependency.prerequisiteSlot}=${dependency.prerequisiteValue}->${dependency.targetSlot}=${dependency.targetValue}`,
  )
  const expectedDependencyLabels = [
    'has_ore=1->has_steel=1',
    'has_steel=1->bridge_repaired=1',
    'bridge_repaired=1->beacon_lit=1',
  ]
  assert(
    dependencyLabels.length === expectedDependencyLabels.length,
    `exact 3 direct causal edges discovered (got ${dependencyLabels.join(', ')})`,
  )
  for (let index = 0; index < expectedDependencyLabels.length; index += 1) {
    assert(
      dependencyLabels.includes(expectedDependencyLabels[index]!),
      `direct causal edge ${expectedDependencyLabels[index]!} present`,
    )
  }

  // Non-monotone slots (`site`, `mine_kind`, `collapsed`) must never be promoted.
  for (let index = 0; index < discovery.milestones.length; index += 1) {
    const slot = discovery.milestones[index]!.slot
    assert(
      slot !== 'site' && slot !== 'mine_kind' && slot !== 'collapsed',
      `non-monotone slot '${slot}' excluded from milestones`,
    )
  }

  // Plug autonomously discovered predicates into a FRESH AdaptiveGeneralAgent (zero hand-supplied subgoals).
  const freshUniverse = createCraftBeaconConceptUniverse()
  const discoveredPredicates = discovery.milestones.map((milestone) => milestone.predicate)
  const autonomousAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: 128n,
    maxTransitionCacheEntries: 256n,
    subgoalPredicates: discoveredPredicates,
  })

  const episode1 = autonomousAgent.solveEpisode(
    freshUniverse.environment,
    freshUniverse.initialCampState,
    80n,
  )
  assert(
    episode1.solved && episode1.aliasSplitsTriggered === 1n && episode1.trapActionsBlocked > 0n,
    'fresh AdaptiveGeneralAgent with discovered subgoals solves Forge & Beacon Ep 1 cleanly',
  )

  const episode2 = autonomousAgent.solveEpisode(
    freshUniverse.environment,
    freshUniverse.initialCampState,
    80n,
  )
  assert(
    episode2.solved && episode2.explorationSteps === 0n && episode2.plannedSteps === 5n,
    'fresh AdaptiveGeneralAgent solves Forge & Beacon Ep 2 optimally in 5 steps with 0 exploration',
  )

  const episode3 = autonomousAgent.solveEpisode(
    freshUniverse.environment,
    freshUniverse.initialCampState,
    80n,
  )
  assert(
    episode3.solved && episode3.usedCachedSkill && episode3.planningExpansions === 0n,
    'fresh AdaptiveGeneralAgent replays cached Forge & Beacon skill on Ep 3',
  )

  // Live regime shift recovery with autonomously discovered milestones.
  freshUniverse.setBeaconRegime(1)
  const episode4 = autonomousAgent.solveEpisode(
    freshUniverse.environment,
    freshUniverse.initialCampState,
    80n,
  )
  assert(
    episode4.solved && episode4.shiftResetsTriggered >= 1n,
    'fresh AdaptiveGeneralAgent recovers cleanly from live beacon regime shift',
  )

  // Intermediate-only predicate slice (excluding final goal predicate) also solves cleanly.
  const intermediateUniverse = createCraftBeaconConceptUniverse()
  const intermediateAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: 128n,
    maxTransitionCacheEntries: 256n,
    subgoalPredicates: discovery.milestones.slice(0, -1).map((milestone) => milestone.predicate),
  })
  const intermediateEpisode1 = intermediateAgent.solveEpisode(
    intermediateUniverse.environment,
    intermediateUniverse.initialCampState,
    80n,
  )
  const intermediateEpisode2 = intermediateAgent.solveEpisode(
    intermediateUniverse.environment,
    intermediateUniverse.initialCampState,
    80n,
  )
  assert(
    intermediateEpisode1.solved &&
      intermediateEpisode2.solved &&
      intermediateEpisode2.explorationSteps === 0n &&
      intermediateEpisode2.plannedSteps === 5n,
    'intermediate discovered predicates solve Forge & Beacon identically without hand-supplied subgoals',
  )

  return [
    `craft_beacon_chain=${discoveredChainLabels.join('->')}`,
    `craft_beacon_ep2_steps=${episode2.plannedSteps.toString()}`,
    `craft_beacon_ep4_resets=${episode4.shiftResetsTriggered.toString()}`,
  ]
}

/* ============================================================================
 * 3. Theorem 17 & Paired Negative Controls
 * ========================================================================== */

function verifyTheorem17AndNegativeControls(): readonly string[] {
  const trace: string[] = []

  // (A) Theorem 17: Concrete 2-slot mutual-prerequisite cyclic lock unreachability.
  const stepCyclicLock = (
    state: readonly [boolean, boolean],
    action: boolean,
  ): readonly [boolean, boolean] => {
    if (!action) {
      return [state[1] ? true : state[0], state[1]]
    }
    return [state[0], state[0] ? true : state[1]]
  }
  const testActionSequences: ReadonlyArray<readonly boolean[]> = [
    [],
    [false],
    [true],
    [false, true],
    [true, false],
    [false, true, false, true, false, true],
    [true, false, true, false, true, false],
  ]
  for (let index = 0; index < testActionSequences.length; index += 1) {
    let state: readonly [boolean, boolean] = [false, false]
    const sequence = testActionSequences[index]!
    for (let stepIndex = 0; stepIndex < sequence.length; stepIndex += 1) {
      state = stepCyclicLock(state, sequence[stepIndex]!)
    }
    assert(
      !state[0] && !state[1],
      `cyclic lock stays at (false, false) for sequence index ${index.toString()}`,
    )
  }

  // (B) Theorem 17: detectUnlockCycle on linear chains vs cyclic graphs.
  for (let size = 0; size <= 6; size += 1) {
    const linearChain: Array<bigint | undefined> = []
    for (let index = 0; index < size; index += 1) {
      linearChain.push(index === 0 ? undefined : BigInt(index - 1))
    }
    assert(
      !detectUnlockCycle(linearChain),
      `detectUnlockCycle returns false on linear chain of size ${size.toString()}`,
    )
  }
  // Permuted acyclic chain: 2 -> 0 -> 3 -> 1 (all valid, no cycle)
  assert(
    !detectUnlockCycle([2n, 3n, undefined, 0n]),
    'detectUnlockCycle returns false on permuted acyclic chain',
  )
  // Self-loop, 2-cycle mutual lock, 3-cycle, and cycle with tail
  assert(detectUnlockCycle([0n]), 'detectUnlockCycle catches 1-slot self-loop')
  assert(detectUnlockCycle([1n, 0n]), 'detectUnlockCycle catches 2-slot mutual lock cycle')
  assert(detectUnlockCycle([2n, 0n, 1n]), 'detectUnlockCycle catches 3-slot cycle')
  assert(
    detectUnlockCycle([undefined, 0n, 3n, 2n]),
    'detectUnlockCycle catches cycle in disconnected component',
  )

  // (C) Negative Control 1: Cyclic mutual-lock transition log (`slotA` needs `slotB=1`, `slotB` needs `slotA=1`).
  const cyclicInitial: Record<string, string> = { slotA: '0', slotB: '0' }
  const cyclicTransitions: readonly SlotTransitionRecord[] = [
    {
      before: { slotA: '0', slotB: '1' },
      action: 'unlock_a',
      after: { slotA: '1', slotB: '1' },
      cost: 1n,
    },
    {
      before: { slotA: '1', slotB: '0' },
      action: 'unlock_b',
      after: { slotA: '1', slotB: '1' },
      cost: 1n,
    },
  ]
  const cyclicResultA = discoverSlotUnlockSubgoals(cyclicTransitions, cyclicInitial, 'slotA', '1')
  assert(
    cyclicResultA.status === 'cyclic_dependency',
    'cyclic mutual-lock rejected with status cyclic_dependency for slotA',
  )
  assert(
    cyclicResultA.milestones.length === 0 &&
      cyclicResultA.cycleSlots.length === 2 &&
      cyclicResultA.cycleSlots[0] === 'slotA' &&
      cyclicResultA.cycleSlots[1] === 'slotB',
    `cyclic mutual-lock reports exact cycleSlots ['slotA', 'slotB'] (got ${cyclicResultA.cycleSlots.join(',')})`,
  )

  // Downstream goal fed by a cycle isolates ONLY the actual cycle slots ['slotA', 'slotB'] (excludes 'final_goal').
  const downstreamCycleTransitions: readonly SlotTransitionRecord[] = [
    {
      before: { slotA: '0', slotB: '1', final_goal: '0' },
      action: 'unlock_a',
      after: { slotA: '1', slotB: '1', final_goal: '0' },
      cost: 1n,
    },
    {
      before: { slotA: '1', slotB: '0', final_goal: '0' },
      action: 'unlock_b',
      after: { slotA: '1', slotB: '1', final_goal: '0' },
      cost: 1n,
    },
    {
      before: { slotA: '1', slotB: '1', final_goal: '0' },
      action: 'finish',
      after: { slotA: '1', slotB: '1', final_goal: '1' },
      cost: 1n,
    },
  ]
  const downstreamCycleResult = discoverSlotUnlockSubgoals(
    downstreamCycleTransitions,
    { slotA: '0', slotB: '0', final_goal: '0' },
    'final_goal',
    '1',
  )
  assert(
    downstreamCycleResult.status === 'cyclic_dependency' &&
      downstreamCycleResult.cycleSlots.length === 2 &&
      downstreamCycleResult.cycleSlots[0] === 'slotA' &&
      downstreamCycleResult.cycleSlots[1] === 'slotB',
    'downstream goal blocked by mutual lock isolates exact cycle slots without including sink goal',
  )

  // (D) Negative Control 2: Unreachable goal slot (both directly unobserved & blocked by missing prerequisite).
  const unreachableDirect = discoverSlotUnlockSubgoals(
    [
      {
        before: { key_found: '0', door_open: '0' },
        action: 'find_key',
        after: { key_found: '1', door_open: '0' },
        cost: 1n,
      },
    ],
    { key_found: '0', door_open: '0' },
    'door_open',
    '1',
  )
  assert(
    unreachableDirect.status === 'unreachable_goal' &&
      unreachableDirect.milestones.length === 0 &&
      unreachableDirect.cycleSlots.length === 0,
    'unobserved goal slot rejected with status unreachable_goal',
  )

  const unreachableMissingPrerequisite = discoverSlotUnlockSubgoals(
    [
      {
        before: { phantom_key: '1', vault_open: '0' },
        action: 'open_vault',
        after: { phantom_key: '1', vault_open: '1' },
        cost: 1n,
      },
    ],
    { phantom_key: '0', vault_open: '0' },
    'vault_open',
    '1',
  )
  assert(
    unreachableMissingPrerequisite.status === 'unreachable_goal',
    'goal requiring never-achieved prerequisite rejected with status unreachable_goal',
  )

  // (E) Negative Control 3: Non-monotone / clobbering distractor slot toggled back and forth.
  const distractorInitial: Record<string, string> = {
    distractor: '0',
    key_found: '0',
    door_open: '0',
  }
  const distractorTransitions: readonly SlotTransitionRecord[] = [
    // Toggle distractor 0 -> 1 and 1 -> 0 (non-monotone / clobbering!)
    {
      before: { distractor: '0', key_found: '0', door_open: '0' },
      action: 'flip_distractor_on',
      after: { distractor: '1', key_found: '0', door_open: '0' },
      cost: 1n,
    },
    {
      before: { distractor: '1', key_found: '0', door_open: '0' },
      action: 'flip_distractor_off',
      after: { distractor: '0', key_found: '0', door_open: '0' },
      cost: 1n,
    },
    // Even if distractor happens to be '1' when key_found unlocks, distractor is clobbered so must NOT be promoted.
    {
      before: { distractor: '1', key_found: '0', door_open: '0' },
      action: 'pick_key',
      after: { distractor: '1', key_found: '1', door_open: '0' },
      cost: 1n,
    },
    // Door opens in two observations: one with distractor='0', one with distractor='1', always with key_found='1'.
    {
      before: { distractor: '0', key_found: '1', door_open: '0' },
      action: 'open_door_plain',
      after: { distractor: '0', key_found: '1', door_open: '1' },
      cost: 1n,
    },
    {
      before: { distractor: '1', key_found: '1', door_open: '0' },
      action: 'open_door_distracted',
      after: { distractor: '1', key_found: '1', door_open: '1' },
      cost: 1n,
    },
  ]
  const distractorResult = discoverSlotUnlockSubgoals(
    distractorTransitions,
    distractorInitial,
    'door_open',
    '1',
  )
  assert(
    distractorResult.status === 'discovered',
    'discovery succeeds cleanly in presence of toggled distractor slot',
  )
  const distractorMilestoneNames = distractorResult.milestones.map((milestone) => milestone.slot)
  assert(
    !distractorMilestoneNames.includes('distractor'),
    'toggled non-monotone distractor slot is never promoted as a prerequisite or milestone',
  )
  assert(
    distractorMilestoneNames.length === 2 &&
      distractorMilestoneNames[0] === 'key_found' &&
      distractorMilestoneNames[1] === 'door_open',
    `exact true milestones ['key_found', 'door_open'] recovered (got ${distractorMilestoneNames.join(',')})`,
  )

  // (F) Already-achieved goal at initial state succeeds immediately.
  const alreadySolved = discoverSlotUnlockSubgoals([], { beacon_lit: '1' }, 'beacon_lit', '1')
  assert(
    alreadySolved.status === 'discovered' &&
      alreadySolved.milestones.length === 1 &&
      alreadySolved.milestones[0]!.predicate({ beacon_lit: '1' }),
    'already-achieved goal returns discovered single milestone',
  )

  // (G) Negative Control 4 (MAJOR-2): Mutually contradictory milestones on the same slot (`S=A` vs `S=B`)
  //     must fail closed with `unreachable_goal` rather than emitting contradictory predicates as discovered.
  const contradictoryTransitions: readonly SlotTransitionRecord[] = [
    {
      before: { S: '0', X: '0', G: '0' },
      action: 'set_s_a',
      after: { S: 'A', X: '0', G: '0' },
      cost: 1n,
    },
    {
      before: { S: '0', X: '0', G: '0' },
      action: 'set_s_b',
      after: { S: 'B', X: '0', G: '0' },
      cost: 1n,
    },
    {
      before: { S: 'A', X: '0', G: '0' },
      action: 'unlock_x_with_a',
      after: { S: 'A', X: '1', G: '0' },
      cost: 1n,
    },
    {
      before: { S: 'B', X: '1', G: '0' },
      action: 'unlock_g_with_b_and_x',
      after: { S: 'B', X: '1', G: '1' },
      cost: 1n,
    },
  ]
  const contradictoryResult = discoverSlotUnlockSubgoals(
    contradictoryTransitions,
    { S: '0', X: '0', G: '0' },
    'G',
    '1',
  )
  assert(
    contradictoryResult.status === 'unreachable_goal' &&
      contradictoryResult.milestones.length === 0 &&
      contradictoryResult.dependencies.length === 0 &&
      contradictoryResult.cycleSlots.length === 0,
    `mutually contradictory slot requirements (S=A vs S=B) fail closed with unreachable_goal (got ${contradictoryResult.status})`,
  )

  // (H) Negative Control 5 (MAJOR-3): Bridged cycles (`slotA <-> slotB -> bridge -> slotC <-> slotD`)
  //     Tarjan SCC must isolate ONLY true cycle members ['slotA', 'slotB', 'slotC', 'slotD'] and exclude 'bridge'.
  const bridgedCycleTransitions: readonly SlotTransitionRecord[] = [
    {
      before: { slotA: '0', slotB: '1', bridge: '0', slotC: '0', slotD: '0' },
      action: 'unlock_a',
      after: { slotA: '1', slotB: '1', bridge: '0', slotC: '0', slotD: '0' },
      cost: 1n,
    },
    {
      before: { slotA: '1', slotB: '0', bridge: '0', slotC: '0', slotD: '0' },
      action: 'unlock_b',
      after: { slotA: '1', slotB: '1', bridge: '0', slotC: '0', slotD: '0' },
      cost: 1n,
    },
    {
      before: { slotA: '0', slotB: '1', bridge: '0', slotC: '0', slotD: '0' },
      action: 'unlock_bridge',
      after: { slotA: '0', slotB: '1', bridge: '1', slotC: '0', slotD: '0' },
      cost: 1n,
    },
    {
      before: { slotA: '0', slotB: '0', bridge: '1', slotC: '0', slotD: '1' },
      action: 'unlock_c',
      after: { slotA: '0', slotB: '0', bridge: '1', slotC: '1', slotD: '1' },
      cost: 1n,
    },
    {
      before: { slotA: '0', slotB: '0', bridge: '0', slotC: '1', slotD: '0' },
      action: 'unlock_d',
      after: { slotA: '0', slotB: '0', bridge: '0', slotC: '1', slotD: '1' },
      cost: 1n,
    },
  ]
  const bridgedCycleResult = discoverSlotUnlockSubgoals(
    bridgedCycleTransitions,
    { slotA: '0', slotB: '0', bridge: '0', slotC: '0', slotD: '0' },
    'slotD',
    '1',
  )
  assert(
    bridgedCycleResult.status === 'cyclic_dependency',
    `bridged cycle rejected with status cyclic_dependency (got ${bridgedCycleResult.status})`,
  )
  const expectedBridgedCycleSlots = ['slotA', 'slotB', 'slotC', 'slotD']
  assert(
    bridgedCycleResult.cycleSlots.length === expectedBridgedCycleSlots.length &&
      !bridgedCycleResult.cycleSlots.includes('bridge') &&
      expectedBridgedCycleSlots.every((slot, index) => bridgedCycleResult.cycleSlots[index] === slot),
    `Tarjan SCC isolates exact cycle slots ['slotA','slotB','slotC','slotD'] excluding 'bridge' (got ${bridgedCycleResult.cycleSlots.join(',')})`,
  )

  // (I) Multi-parent diamond DAG (`base -> left`, `base -> right`, `{left, right} -> apex`):
  //     verifies deterministic Kahn ordering and exact Hasse transitive reduction (no redundant `base -> apex`).
  const diamondTransitions: readonly SlotTransitionRecord[] = [
    {
      before: { base: '0', left: '0', right: '0', apex: '0' },
      action: 'unlock_base',
      after: { base: '1', left: '0', right: '0', apex: '0' },
      cost: 1n,
    },
    {
      before: { base: '1', left: '0', right: '0', apex: '0' },
      action: 'unlock_left',
      after: { base: '1', left: '1', right: '0', apex: '0' },
      cost: 1n,
    },
    {
      before: { base: '1', left: '0', right: '0', apex: '0' },
      action: 'unlock_right',
      after: { base: '1', left: '0', right: '1', apex: '0' },
      cost: 1n,
    },
    {
      before: { base: '1', left: '1', right: '1', apex: '0' },
      action: 'unlock_apex',
      after: { base: '1', left: '1', right: '1', apex: '1' },
      cost: 1n,
    },
  ]
  const diamondResult = discoverSlotUnlockSubgoals(
    diamondTransitions,
    { base: '0', left: '0', right: '0', apex: '0' },
    'apex',
    '1',
  )
  const diamondOrder = diamondResult.milestones.map((milestone) => milestone.slot)
  assert(
    diamondResult.status === 'discovered' &&
      diamondOrder.length === 4 &&
      diamondOrder[0] === 'base' &&
      diamondOrder[1] === 'left' &&
      diamondOrder[2] === 'right' &&
      diamondOrder[3] === 'apex',
    `diamond DAG Kahn order equals ['base','left','right','apex'] (got ${diamondOrder.join(',')})`,
  )
  const diamondEdges = diamondResult.dependencies.map(
    (dependency) => `${dependency.prerequisiteSlot}->${dependency.targetSlot}`,
  )
  const expectedDiamondEdges = ['base->left', 'base->right', 'left->apex', 'right->apex']
  assert(
    diamondEdges.length === expectedDiamondEdges.length &&
      !diamondEdges.includes('base->apex') &&
      expectedDiamondEdges.every((edge) => diamondEdges.includes(edge)),
    `diamond DAG Hasse reduction retains exact 4 direct edges and drops redundant base->apex (got ${diamondEdges.join(',')})`,
  )

  trace.push(
    `cyclic_slots=${cyclicResultA.cycleSlots.join(',')}`,
    `bridged_cycle_slots=${bridgedCycleResult.cycleSlots.join(',')}`,
    `contradictory_status=${contradictoryResult.status}`,
    `diamond_order=${diamondOrder.join('->')}`,
    `unreachable_status=${unreachableDirect.status}`,
    `distractor_milestones=${distractorMilestoneNames.join('->')}`,
  )
  return trace
}

/* ============================================================================
 * 4. Input Validation Guards
 * ========================================================================== */

function verifyInputValidationGuards(): void {
  assertThrows(() => discoverSlotUnlockSubgoals([], {}, '', '1'), 'empty goalSlot')
  assertThrows(
    () =>
      discoverSlotUnlockSubgoals(
        [{ before: { a: '0' }, action: 'bad', after: { a: '1' }, cost: -1n }],
        { a: '0' },
        'a',
        '1',
      ),
    'negative transition cost',
  )
  assertThrows(() => detectUnlockCycle([2n, 0n]), 'out-of-bounds positive prerequisite')
  assertThrows(() => detectUnlockCycle([-1n, 0n]), 'negative prerequisite index')
  assertThrows(() => runAutonomousHierarchicalTreeSearch(1n, 2n, 4n), 'stages < 2')
  assertThrows(() => runAutonomousHierarchicalTreeSearch(2n, 1n, 4n), 'stageDepth < 2')
  assertThrows(() => runAutonomousHierarchicalTreeSearch(5n, 5n, 4n), 'stages * stageDepth > 24')
  assertThrows(() => runAutonomousHierarchicalTreeSearch(2n, 2n, -1n), 'negative fuelCap')
}

/* ============================================================================
 * 5. Bit-Identical Determinism Verification Across Two Independent Runs
 * ========================================================================== */

function executeFullVerificationPass(): string {
  const treeTrace = verifyTheorem16AutonomousTreeDiscovery()
  const craftTrace = verifyCraftBeaconAutonomousIntegration()
  const negativeTrace = verifyTheorem17AndNegativeControls()
  verifyInputValidationGuards()
  return serializeDigestValue({
    treeTrace,
    craftTrace,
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
  `PASS autonomous-subgoal | assertions=${assertionCount} (per_run=${firstRunAssertions}) | determinism=bit_identical | k_continuous=0 | k_discrete=4 (stages,stageDepth,fuelCap,slotCount)`,
)
