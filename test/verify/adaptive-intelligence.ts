/**
 * Verification Suite: Adaptive Realizability & Practical General Intelligence Engine
 *
 * Pure-discrete, 100% deterministic verification mirroring all 6 theorems in
 * `code/proof/Link/AdaptiveRealizability.lean` (Theorems 10 through 15) plus
 * an end-to-end live integration benchmark of `AdaptiveGeneralAgent`.
 */

import {
  AdaptiveGeneralAgent,
  type DiscreteEnvironment,
  type ObservedTransition,
  type SolverProgram,
  anytimeUpdate,
  appendOnlyInsert,
  buildMemorizedShiftLookupProgram,
  buildUnseenShiftFamily,
  createLibraryShiftSolver,
  createModularAdaptiveAgent,
  createStaticFrozenAgent,
  diagnoseContradiction,
  evaluateJointBudgetCapability,
  evictLruInsert,
  filterViableActions,
  hysteresisEvictInsert,
  programBits,
  runAnytimeStream,
  runHierarchicalBinaryTreeSearch,
  runMeteredVm,
  runOnlineTransitionLearner,
  solveViaSubgoalChain,
  vmToBoundedSolver,
} from '../../code/base/adaptive-intelligence'
import {
  type DetActionGraph,
  type DetProblem,
  type ResourceBudget,
  type TreeAction,
  buildBinaryTreeProblem,
  createBlindBfsTreeSolver,
  evaluateSolverCapability,
  executeActions,
  natBitWidth,
} from '../../code/base/intelligence-foundation'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrows(fn: () => void, label: string): void {
  assertions += 1
  let threw = false
  try {
    fn()
  } catch {
    threw = true
  }
  if (!threw) {
    throw new Error(`Expected RangeError for ${label}, but no error was thrown`)
  }
}

/* ============================================================================
 * 1. Theorem 10: Unbypassable Machine-Metered Solver VM
 * ========================================================================== */

function verifyTheorem10MeteredVm(): void {
  const moduli = [4n, 5n, 8n, 16n, 32n]
  for (const modulus of moduli) {
    const width = natBitWidth(modulus)
    const shift = modulus - 1n
    const family = buildUnseenShiftFamily(modulus, shift)

    const compactProgram: SolverProgram<bigint, bigint> = { kind: 'emit', action: shift }
    const lookupProgram = buildMemorizedShiftLookupProgram(modulus, shift)

    const compactBits = programBits(compactProgram, width, width)
    const lookupBits = programBits(lookupProgram, width, width)

    assert(compactBits === 2n + width, `compact VM bits exact for m=${modulus}`)
    assert(lookupBits === 2n + (modulus - 1n) * 2n * width, `lookup VM bits exact for m=${modulus}`)
    assert(compactBits < lookupBits, `strict DL separation for m=${modulus}`)

    const budget: ResourceBudget = {
      maxSteps: 1n,
      maxMemory: 1n,
      maxDescriptionBits: 2n + width,
    }
    const compactSolver = vmToBoundedSolver<bigint, bigint>('vm_compact', compactProgram, width, width, 1n)
    const lookupSolver = vmToBoundedSolver<bigint, bigint>('vm_lookup', lookupProgram, width, width, modulus)

    const compactScore = evaluateSolverCapability(compactSolver, budget, family).solvedCount
    const lookupScore = evaluateSolverCapability(lookupSolver, budget, family).solvedCount

    assert(compactScore === modulus - 1n, `VM compact solver solves all m-1 unseen tasks for m=${modulus}`)
    assert(lookupScore === 0n, `VM memorized lookup fails tight DL budget for m=${modulus}`)

    // Negative control: zero fuel strictly cuts off VM execution (cannot be bypassed)
    const zeroFuelRun = runMeteredVm(compactProgram, family[0]!, 0n)
    assert(zeroFuelRun.actions.length === 0 && zeroFuelRun.stepsUsed === 0n, 'zero fuel yields 0 actions & 0 steps')

    // Fuel cutoff on lookup table mid-scan
    const shortLookupRun = runMeteredVm(lookupProgram, family[family.length - 1]!, 1n)
    assert(shortLookupRun.stepsUsed === 1n && shortLookupRun.actions.length === 0, 'lookup VM obeys fuel cutoff')
  }

  // Test walk_first_valid and emit_sequence opcodes
  const tree = buildBinaryTreeProblem(4)
  const walkProgram: SolverProgram<bigint, TreeAction> = {
    kind: 'walk_first_valid',
    action: 'go_left',
    stepCap: 10n,
  }
  const walkRun = runMeteredVm(walkProgram, tree, 10n)
  assert(walkRun.actions.length === 4 && walkRun.stepsUsed === 4n, 'walk_first_valid solves depth-4 tree in 4 steps')
  assert(executeActions(tree, walkRun.actions).reachedDesired, 'walk_first_valid reaches desired leaf')

  const seqProgram: SolverProgram<bigint, TreeAction> = {
    kind: 'emit_sequence',
    actions: ['go_left', 'go_left', 'go_left', 'go_left'],
  }
  const seqRun = runMeteredVm(seqProgram, tree, 2n)
  assert(seqRun.actions.length === 2 && seqRun.stepsUsed === 2n, 'emit_sequence obeys fuel cap')
}

/* ============================================================================
 * 2. Theorem 11: Formal Adaptive General Intelligence under Joint Budget
 * ========================================================================== */

function verifyTheorem11JointBudgetAdaptive(): void {
  const moduli = [4n, 5n, 8n, 16n, 32n]
  for (const modulus of moduli) {
    const shift = (modulus / 2n) + 1n < modulus ? (modulus / 2n) + 1n : 1n
    const family = buildUnseenShiftFamily(modulus, shift)
    const solveBudget: ResourceBudget = {
      maxSteps: 1n,
      maxMemory: 1n,
      maxDescriptionBits: natBitWidth(modulus) + 1n,
    }
    const trainObservation = { start: 0n, outcome: shift, reachedGoal: true }
    const adaptive = createModularAdaptiveAgent(modulus)
    const frozen = createStaticFrozenAgent()

    const beforeEval = evaluateJointBudgetCapability(adaptive, [], solveBudget, modulus, family)
    const frozenEval = evaluateJointBudgetCapability(frozen, [trainObservation], solveBudget, modulus, family)
    const afterEval = evaluateJointBudgetCapability(adaptive, [trainObservation], solveBudget, modulus, family)

    assert(beforeEval.solvedCount === 0n && beforeEval.learnSteps === 0n, `zero-exp adaptive = 0 for m=${modulus}`)
    assert(frozenEval.solvedCount === 0n && frozenEval.learnSteps === 0n, `static frozen = 0 for m=${modulus}`)
    assert(
      afterEval.solvedCount === modulus - 1n &&
        afterEval.learnSteps === 1n &&
        afterEval.totalStepsReserved === modulus &&
        afterEval.withinJointBudget,
      `adaptive agent beats static under honest joint budget B_total=${modulus}`,
    )

    // Negative control: starving B_total below 1 + (m - 1) rejects adaptive learning honestly
    const starvedEval = evaluateJointBudgetCapability(
      adaptive,
      [trainObservation],
      solveBudget,
      modulus - 1n,
      family,
    )
    assert(
      !starvedEval.withinJointBudget && starvedEval.solvedCount === 0n,
      `joint budget strictly enforces learnSteps + solveSteps <= B_total for m=${modulus}`,
    )
  }
}

/* ============================================================================
 * 3. Theorem 12: Online Alias-Split vs Shift-Reset & Finite Mistake Bound
 * ========================================================================== */

function verifyTheorem12AliasSplitVsShiftReset(): void {
  // Stationary world T(s, a) = (s + a) mod 6: contradictions between distinct states ALWAYS diagnose alias_split
  const n = 6n
  const a = 3n
  for (let s1 = 0n; s1 < n; s1 += 1n) {
    for (let s2 = 0n; s2 < n; s2 += 1n) {
      for (let act = 0n; act < a; act += 1n) {
        const out1 = (s1 + act) % n
        const out2 = (s2 + act) % n
        const diag = diagnoseContradiction(s1, s2, out1, out2)
        assert(diag !== 'shift_reset', 'stationary world never diagnoses shift_reset')
        if (s1 !== s2 && out1 !== out2) {
          assert(diag === 'alias_split', 'distinct concrete states with distinct outputs diagnose alias_split')
        }
      }
    }
  }

  // Same concrete state with changed outcome diagnoses shift_reset
  assert(diagnoseContradiction(2n, 2n, 3n, 5n) === 'shift_reset', 'same state changed output -> shift_reset')
  assert(diagnoseContradiction(2n, 4n, 5n, 5n) === 'consistent', 'identical outcomes -> consistent')

  // Stationary long stream (20x larger than n * a): R = 0 and mistakes <= n * a
  const stationaryStream: ObservedTransition<bigint, bigint>[] = []
  for (let step = 0n; step < 20n * n * a; step += 1n) {
    const s = step % n
    const act = (step / n) % a
    stationaryStream.push({ state: s, action: act, nextState: (s + act) % n })
  }
  const stationaryReport = runOnlineTransitionLearner(stationaryStream, n, a)
  assert(stationaryReport.resets === 0n, 'stationary stream triggers 0 shift resets')
  assert(stationaryReport.mistakes <= n * a, 'stationary mistakes strictly <= n * a')
  assert(stationaryReport.mistakes === n * a, 'full sweep hits exact n * a cold-start misses')

  // Multi-regime shifted stream (3 regime shifts): mistakes <= (R + 1) * n * a
  const shiftedStream: ObservedTransition<bigint, bigint>[] = []
  const regimeOffsets = [1n, 2n, 4n, 5n]
  for (const offset of regimeOffsets) {
    for (let rep = 0; rep < 3; rep += 1) {
      for (let s = 0n; s < n; s += 1n) {
        for (let act = 0n; act < a; act += 1n) {
          shiftedStream.push({ state: s, action: act, nextState: (s + act + offset) % n })
        }
      }
    }
  }
  const shiftedReport = runOnlineTransitionLearner(shiftedStream, n, a)
  assert(shiftedReport.resets === 3n, `expected exactly 3 shift resets, got ${shiftedReport.resets}`)
  assert(
    shiftedReport.mistakes <= shiftedReport.mistakeBound,
    `multi-regime mistakes (${shiftedReport.mistakes}) <= (R+1)*n*a (${shiftedReport.mistakeBound})`,
  )
}

/* ============================================================================
 * 4. Theorem 13: Hierarchical Subgoal Decomposition & Exponential Escape
 * ========================================================================== */

function verifyTheorem13HierarchicalSubgoals(): void {
  const configs: ReadonlyArray<readonly [bigint, bigint]> = [
    [2n, 2n],
    [2n, 3n],
    [3n, 2n],
    [3n, 3n],
    [4n, 3n],
  ]

  for (const [stages, depth] of configs) {
    const totalDepth = stages * depth
    const fuelFlat = (1n << totalDepth) + 10n
    const fuelStage = (1n << depth) + 10n

    const hierarchical = runHierarchicalBinaryTreeSearch(stages, depth, fuelStage)
    assert(hierarchical.solved, `hierarchical solver solves binaryTree(${totalDepth})`)
    assert(hierarchical.actions.length === Number(totalDepth), `hierarchical plan length = ${totalDepth}`)

    const expectedHierarchicalExpansions = stages * ((1n << depth) - 1n)
    assert(
      hierarchical.totalExpansions === expectedHierarchicalExpansions,
      `hierarchical expansions = k*(2^d - 1) (${expectedHierarchicalExpansions})`,
    )

    const flatProblem = buildBinaryTreeProblem(Number(totalDepth))
    const flatSolver = createBlindBfsTreeSolver(fuelFlat)
    const flatRun = flatSolver.solve(flatProblem)
    const expectedFlatExpansions = (1n << totalDepth) - 1n
    assert(
      flatRun.discoverySteps === expectedFlatExpansions,
      `flat BFS expansions = 2^(k*d) - 1 (${expectedFlatExpansions})`,
    )
    assert(
      hierarchical.totalExpansions < flatRun.discoverySteps,
      `exponential horizon escape: ${hierarchical.totalExpansions} < ${flatRun.discoverySteps}`,
    )
  }

  // Negative control: broken subgoal chain fails honestly
  const brokenTree = buildBinaryTreeProblem(4)
  const brokenResult = solveViaSubgoalChain(brokenTree, [
    {
      inStage: (s) => s >= 999n,
      bridge: () => ({ actions: ['go_left'] as const, expansions: 1n }),
    },
  ])
  assert(!brokenResult.solved, 'unsatisfied stage boundary fails honestly')
}

/* ============================================================================
 * 5. Theorem 14: Bounded Lifelong Skill Eviction & Anti-Thrashing Hysteresis
 * ========================================================================== */

function verifyTheorem14BoundedSkillEviction(): void {
  const capacities = [1n, 2n, 4n]
  const modulus = 16n
  const newShift = 11n
  const family = buildUnseenShiftFamily(modulus, newShift)

  for (const cap of capacities) {
    const fullLibrary: bigint[] = []
    for (let i = 1n; i <= cap; i += 1n) {
      fullLibrary.push(i)
    }
    const dlBudget = cap * natBitWidth(modulus) + 1n
    const budget: ResourceBudget = {
      maxSteps: 1n,
      maxMemory: cap + 1n,
      maxDescriptionBits: dlBudget,
    }

    const appended = appendOnlyInsert(cap, fullLibrary, newShift)
    const evicted = evictLruInsert(cap, fullLibrary, newShift)

    assert(BigInt(evicted.length) <= cap, `evictLruInsert preserves length <= ${cap}`)
    const appendSolver = createLibraryShiftSolver(modulus, appended, newShift)
    const evictSolver = createLibraryShiftSolver(modulus, evicted, newShift)

    assert(evictSolver.descriptionBits <= dlBudget, 'eviction solver stays within fixed B_dl')
    assert(
      evaluateSolverCapability(appendSolver, budget, family).solvedCount === 0n,
      `append-only library locks up (0/${modulus - 1n}) at cap=${cap}`,
    )
    assert(
      evaluateSolverCapability(evictSolver, budget, family).solvedCount === modulus - 1n,
      `LRU eviction recovers full (${modulus - 1n}/${modulus - 1n}) capability at cap=${cap}`,
    )

    // Anti-thrashing hysteresis: single-step transient streak=1 leaves fullLibrary untouched for dwell >= 2
    for (const dwell of [2n, 3n, 5n]) {
      const guarded1 = hysteresisEvictInsert(cap, dwell, 1n, fullLibrary, newShift)
      assert(
        guarded1.length === fullLibrary.length && guarded1[0] === fullLibrary[0],
        `hysteresis blocks 1-step thrash for dwell=${dwell}`,
      )
      const promoted = hysteresisEvictInsert(cap, dwell, dwell, fullLibrary, newShift)
      assert(promoted[0] === newShift && BigInt(promoted.length) <= cap, `hysteresis admits at streak=${dwell}`)
    }
  }
}

/* ============================================================================
 * 6. Theorem 15: Anytime Monotone Planner & Viability-Guarded Safe Exploration
 * ========================================================================== */

function verifyTheorem15AnytimeAndViability(): void {
  // Weighted 3-route graph: route A costs 7, route B costs 5, route C costs 3, plus invalid/trap action
  type RouteState = 'start' | 'mid_a' | 'mid_b' | 'goal' | 'trap'
  type RouteAction = 'slow' | 'medium' | 'fast' | 'finish' | 'trap_jump'
  const routeGraph: DetActionGraph<RouteState, RouteAction> = {
    next: (s, a) => {
      if (s === 'start' && a === 'slow') return 'mid_a'
      if (s === 'start' && a === 'medium') return 'mid_b'
      if (s === 'start' && a === 'fast') return 'goal'
      if (s === 'start' && a === 'trap_jump') return 'trap'
      if (s === 'mid_a' && a === 'finish') return 'goal'
      if (s === 'mid_b' && a === 'finish') return 'goal'
      if (s === 'trap') return 'trap'
      return undefined
    },
    cost: (s, a) => {
      if (s === 'start' && a === 'slow') return 6n
      if (s === 'start' && a === 'medium') return 4n
      if (s === 'start' && a === 'fast') return 3n
      return 1n
    },
  }
  const routeProblem: DetProblem<RouteState, RouteAction> = {
    graph: routeGraph,
    current: 'start',
    desired: (s) => s === 'goal',
  }

  const candidateStream: Array<readonly RouteAction[] | undefined> = [
    ['trap_jump'], // invalid (not desired)
    ['slow', 'finish'], // valid, cost 7
    undefined, // none -> keep 7
    ['slow', 'finish', 'finish'], // invalid transition -> keep 7
    ['medium', 'finish'], // valid, cost 5 -> improve to 5
    ['slow', 'finish'], // worse cost 7 -> keep 5
    ['fast'], // valid, cost 3 -> improve to 3
    ['medium', 'finish'], // worse cost 5 -> keep 3
  ]
  const history = runAnytimeStream(routeProblem, candidateStream)

  assert(history[0]!.plan === undefined, 'invalid candidate never installs incumbent')
  const expectedCosts = [7n, 7n, 7n, 5n, 5n, 3n, 3n]
  for (let i = 1; i < history.length; i += 1) {
    const entry = history[i]!
    assert(entry.plan !== undefined && entry.executionCost !== undefined, `incumbent exists at t=${i}`)
    assert(executeActions(routeProblem, entry.plan!).reachedDesired, `incumbent valid at t=${i}`)
    assert(entry.executionCost === expectedCosts[i - 1], `exact monotone cost at t=${i}`)
    if (i > 1) {
      assert(entry.executionCost! <= history[i - 1]!.executionCost!, `monotone cost at t=${i}`)
    }
  }

  // Viability guard blocks trap_jump permanently while trap absorbs every unguarded sequence
  const safeFromStart = filterViableActions(
    routeGraph,
    'start',
    ['trap_jump', 'slow', 'medium', 'fast'],
    (state) => state !== 'trap',
  )
  assert(!safeFromStart.includes('trap_jump') && safeFromStart.length === 3, 'viability guard filters trap action')

  const trapProblem: DetProblem<RouteState, RouteAction> = {
    graph: routeGraph,
    current: 'trap',
    desired: (s) => s === 'goal',
  }
  const escapeAttempts: RouteAction[][] = [['fast'], ['slow', 'finish'], ['medium', 'finish', 'fast']]
  for (const attempt of escapeAttempts) {
    const outcome = executeActions(trapProblem, attempt)
    assert(outcome.reached === 'trap' && !outcome.reachedDesired, 'absorbing trap stays permanently unsolvable')
  }

  // Verify direct anytimeUpdate immutability
  const unchanged = anytimeUpdate(routeProblem, history[6]!, ['slow', 'finish'])
  assert(unchanged.executionCost === 3n, 'anytimeUpdate rejects strictly worse plan')
}

/* ============================================================================
 * 7. End-to-End Unified `AdaptiveGeneralAgent` Live Multi-Challenge Test
 * ========================================================================== */

function verifyUnifiedAdaptiveGeneralAgent(): void {
  // Multi-room world with:
  // - Aliased coarse observation ('corridor' hides whether the agent is at 'hall_a' or 'hall_b')
  // - Absorbing trap ('pit') guarded by viability shield
  // - Midpoint relay subgoal ('relay') before exit ('exit')
  // - Regime switch flipping which action exits from 'relay' ('door_east' in regime 0, 'door_west' in regime 1)
  type WorldState = 'entry' | 'hall_a' | 'hall_b' | 'relay' | 'exit' | 'pit'
  type WorldAction = 'trap_step' | 'step_a' | 'step_b' | 'advance' | 'door_east' | 'door_west'

  let activeRegime: 0 | 1 = 0

  const environment: DiscreteEnvironment<WorldState, WorldAction, string> = {
    actions: ['trap_step', 'step_a', 'advance', 'step_b', 'door_east', 'door_west'],
    observe: (state) => {
      // Deliberate coarse aliasing: both hall_a and hall_b look like 'corridor'
      if (state === 'hall_a' || state === 'hall_b') return 'corridor'
      return state
    },
    encodeObservation: (obs) => obs,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    isViable: (state) => state !== 'pit',
    isActionSafe: (_state, action) => action !== 'trap_step',
    isGoal: (state) => state === 'exit',
    step: (state, action) => {
      if (state === 'pit') return { nextState: 'pit', cost: 1n }
      if (action === 'trap_step') return { nextState: 'pit', cost: 1n }
      if (state === 'entry') {
        if (action === 'step_a') return { nextState: 'hall_a', cost: 1n }
        if (action === 'step_b') return { nextState: 'hall_b', cost: 1n }
        return { nextState: 'entry', cost: 1n }
      }
      if (state === 'hall_a') {
        // From hall_a, 'advance' loops back to entry (aliased dead-end corridor)
        if (action === 'advance') return { nextState: 'entry', cost: 1n }
        return { nextState: 'hall_a', cost: 1n }
      }
      if (state === 'hall_b') {
        // From hall_b (same coarse observation 'corridor'!), 'advance' reaches the relay!
        if (action === 'advance') return { nextState: 'relay', cost: 1n }
        return { nextState: 'hall_b', cost: 1n }
      }
      if (state === 'relay') {
        if (activeRegime === 0) {
          if (action === 'door_east') return { nextState: 'exit', cost: 1n }
          return { nextState: 'relay', cost: 1n }
        }
        if (action === 'door_west') return { nextState: 'exit', cost: 1n }
        return { nextState: 'relay', cost: 1n }
      }
      return { nextState: 'exit', cost: 1n }
    },
  }

  const agent = new AdaptiveGeneralAgent<WorldState, WorldAction, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: 64n,
    subgoalPredicates: [(state) => state === 'relay'],
  })

  // Episode 1 (Regime 0): cold start -> blocks trap, discovers alias_split between hall_a and hall_b, reaches exit
  const ep1 = agent.solveEpisode(environment, 'entry', 40n)
  assert(ep1.solved, 'Episode 1 solves aliased world from cold start')
  assert(ep1.finalState === 'exit', 'Episode 1 reaches exit')
  assert(ep1.trapActionsBlocked > 0n, 'Episode 1 blocks trap_step via safety shield')
  assert(ep1.aliasSplitsTriggered >= 1n, 'Episode 1 triggers alias_split on corridor aliasing')
  assert(ep1.shiftResetsTriggered === 0n, 'Episode 1 triggers 0 shift_resets in stationary regime 0')
  assert(ep1.skillLibrarySize === 0n, 'dwell=2 prevents premature 1-shot skill promotion on Episode 1')

  // Episode 2 (Regime 0): uses learned refined model -> optimal 3-step plan, hits dwell=2 -> promotes skill
  const ep2 = agent.solveEpisode(environment, 'entry', 40n)
  assert(ep2.solved, 'Episode 2 solves cleanly with learned model')
  assert(ep2.actionsTaken.length === 3, `Episode 2 finds optimal 3-step path (got ${ep2.actionsTaken.length})`)
  assert(ep2.skillLibrarySize === 1n, 'Episode 2 hits dwell=2 and promotes verified skill to library')

  // Episode 3 (Regime 0): executes cached skill directly with 0 exploration steps!
  const ep3 = agent.solveEpisode(environment, 'entry', 40n)
  assert(ep3.solved && ep3.usedCachedSkill, 'Episode 3 reuses cached skill directly')
  assert(ep3.explorationSteps === 0n && ep3.actionsTaken.length === 3, 'Episode 3 runs optimal 3-step skill with 0 exploration')

  // Regime shift! Flip exit door from door_east -> door_west
  activeRegime = 1
  const ep4 = agent.solveEpisode(environment, 'entry', 40n)
  assert(ep4.solved, 'Episode 4 recovers after live regime shift')
  assert(!ep4.usedCachedSkill, 'Episode 4 detects stale cached skill failure live and evicts it')
  assert(ep4.shiftResetsTriggered >= 1n, 'Episode 4 triggers shift_reset on relay door flip')

  // Episode 5 (Regime 1): rebuilds pre-relay edges after shift_reset flush and solves Regime 1
  const ep5 = agent.solveEpisode(environment, 'entry', 40n)
  assert(ep5.solved, 'Episode 5 solves regime 1 cleanly after model refresh')

  // Episode 6 (Regime 1): optimal 3-step path under new regime within fixed skill capacity <= 2
  const ep6 = agent.solveEpisode(environment, 'entry', 40n)
  assert(ep6.solved && ep6.actionsTaken.length === 3, `Episode 6 solves regime 1 optimally in 3 steps (got ${ep6.actionsTaken.length})`)
  assert(BigInt(agent.getSkillLibrary().length) <= 2n, 'skill library strictly obeys maxSkillCapacity <= 2')

  // Goal-already-satisfied edge case
  const epZero = agent.solveEpisode(environment, 'exit', 10n)
  assert(epZero.solved && epZero.actionsTaken.length === 0, 'zero-gap initial state returns immediately')
}

/* ============================================================================
 * 8. Input Validation & Edge-Case Guards
 * ========================================================================== */

function verifyInputValidationGuards(): void {
  assertThrows(() => programBits({ kind: 'halt' }, 0n, 1n), 'zero keyBits')
  assertThrows(() => programBits({ kind: 'halt' }, 1n, 0n), 'zero actionBits')
  assertThrows(() => buildMemorizedShiftLookupProgram(3n, 1n), 'modulus < 4 in lookup builder')
  assertThrows(() => createModularAdaptiveAgent(3n), 'modulus < 4 in adaptive agent')
  assertThrows(() => runOnlineTransitionLearner([], 0n, 1n), 'zero stateCount')
  assertThrows(() => runHierarchicalBinaryTreeSearch(1n, 2n, 10n), 'stages < 2')
  assertThrows(() => runHierarchicalBinaryTreeSearch(2n, 1n, 10n), 'stageDepth < 2')
  assertThrows(() => runHierarchicalBinaryTreeSearch(5n, 5n, 10n), 'stages * stageDepth > 24')
  assertThrows(() => hysteresisEvictInsert(2n, 0n, 1n, [], 1n), 'zero dwell')
  assertThrows(
    () =>
      evaluateJointBudgetCapability(
        createStaticFrozenAgent(),
        [],
        { maxSteps: 1n, maxMemory: 1n, maxDescriptionBits: 1n },
        10n,
        [],
      ),
    'empty task family',
  )
  assertThrows(
    () =>
      new AdaptiveGeneralAgent({
        maxSkillCapacity: 0n,
        skillDwellThreshold: 1n,
        maxPlanningExpansions: 10n,
      }),
    'zero maxSkillCapacity',
  )
}

verifyTheorem10MeteredVm()
verifyTheorem11JointBudgetAdaptive()
verifyTheorem12AliasSplitVsShiftReset()
verifyTheorem13HierarchicalSubgoals()
verifyTheorem14BoundedSkillEviction()
verifyTheorem15AnytimeAndViability()
verifyUnifiedAdaptiveGeneralAgent()
verifyInputValidationGuards()

console.log(`PASS adaptive-intelligence | assertions=${assertions}`)
