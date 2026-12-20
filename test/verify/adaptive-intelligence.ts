/**
 * Verification Suite: Adaptive Realizability, Practical General Agent & Concept Universe
 *
 * Pure-discrete, 100% deterministic verification mirroring all 6 hardened theorems in
 * `code/proof/Link/AdaptiveRealizability.lean` (Theorems 10 through 15), the decoupled
 * `ConceptUniverse` simulator, and exhaustive negative-control and edge-case suites.
 */

import {
  AdaptiveGeneralAgent,
  type DiscreteEnvironment,
  type ObservedTransition,
  type SolverProgram,
  anytimeUpdate,
  appendOnlyInsert,
  buildMemorizedShiftLookupProgram,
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
  type ConceptSlots,
  createConceptUniverseEnvironment,
  createCraftBeaconConceptUniverse,
} from '../../code/base/concept-universe'
import {
  type DetActionGraph,
  type DetProblem,
  type ResourceBudget,
  type TreeAction,
  buildBinaryTreeProblem,
  buildUnseenShiftFamily,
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
    const haltProgram: SolverProgram<bigint, bigint> = { kind: 'halt' }

    const compactBits = programBits(compactProgram, width, width)
    const lookupBits = programBits(lookupProgram, width, width)
    const haltBits = programBits(haltProgram, width, width)

    assert(haltBits === 2n, 'halt program takes exact 2 opcode bits')
    assert(compactBits === 2n + width, `compact VM bits exact for m=${modulus}`)
    assert(lookupBits === 2n + (modulus - 1n) * 2n * width, `lookup VM bits exact for m=${modulus}`)
    assert(compactBits < lookupBits, `strict DL separation for m=${modulus}`)

    const tightBudget: ResourceBudget = {
      maxSteps: 1n,
      maxMemory: 1n,
      maxDescriptionBits: 2n + width,
    }
    const unboundedBudget: ResourceBudget = {
      maxSteps: modulus,
      maxMemory: modulus,
      maxDescriptionBits: lookupBits,
    }
    const compactSolver = vmToBoundedSolver<bigint, bigint>('vm_compact', compactProgram, width, width, 1n)
    const lookupSolver = vmToBoundedSolver<bigint, bigint>('vm_lookup', lookupProgram, width, width, modulus - 1n)
    const haltSolver = vmToBoundedSolver<bigint, bigint>('vm_halt', haltProgram, width, width, 1n)

    assert(
      evaluateSolverCapability(compactSolver, tightBudget, family).solvedCount === modulus - 1n,
      `VM compact solver solves all m-1 unseen tasks under tight budget for m=${modulus}`,
    )
    assert(
      evaluateSolverCapability(lookupSolver, unboundedBudget, family).solvedCount === modulus - 1n,
      `VM lookup solver genuinely solves all m-1 unseen tasks under unbounded budget for m=${modulus}`,
    )
    assert(
      evaluateSolverCapability(lookupSolver, tightBudget, family).solvedCount === 0n,
      `VM memorized lookup fails tight DL budget for m=${modulus}`,
    )
    assert(
      evaluateSolverCapability(haltSolver, unboundedBudget, family).solvedCount === 0n,
      `VM halt program solves 0 tasks for m=${modulus}`,
    )

    // Negative controls: zero fuel & budget.maxSteps < defaultFuel clamping
    const zeroFuelRun = runMeteredVm(compactProgram, family[0]!, 0n)
    assert(zeroFuelRun.actions.length === 0 && zeroFuelRun.stepsUsed === 0n, 'zero fuel yields 0 actions & 0 steps')

    const clampedRun = lookupSolver.solve(family[family.length - 1]!, {
      maxSteps: 1n,
      maxMemory: modulus,
      maxDescriptionBits: lookupBits,
    })
    assert(clampedRun.discoverySteps === 1n && clampedRun.actions.length === 0, 'budget.maxSteps clamps defaultFuel')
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
      maxDescriptionBits: 2n + natBitWidth(modulus),
    }
    const trainObservation = { start: 0n, outcome: shift, reachedGoal: true }
    const adaptive = createModularAdaptiveAgent(modulus)
    const frozen = createStaticFrozenAgent(modulus)

    const beforeEval = evaluateJointBudgetCapability(adaptive, [], solveBudget, modulus, family)
    const frozenEval = evaluateJointBudgetCapability(frozen, [trainObservation], solveBudget, modulus, family)
    const afterEval = evaluateJointBudgetCapability(adaptive, [trainObservation], solveBudget, modulus, family)
    const starvedEval = evaluateJointBudgetCapability(adaptive, [trainObservation], solveBudget, modulus - 1n, family)

    assert(beforeEval.solvedCount === 0n && beforeEval.learnSteps === 0n, `zero-exp adaptive = 0 for m=${modulus}`)
    assert(frozenEval.solvedCount === 0n && frozenEval.learnSteps === 0n, `static frozen = 0 for m=${modulus}`)
    assert(
      afterEval.solvedCount === modulus - 1n &&
        afterEval.learnSteps === 1n &&
        afterEval.totalStepsReserved === modulus &&
        afterEval.withinJointBudget,
      `VM-compiled adaptive agent beats static under honest joint budget B_total=${modulus}`,
    )
    assert(
      !starvedEval.withinJointBudget && starvedEval.solvedCount === 0n && starvedEval.learnSteps === 1n,
      `tight cutoff B_total = m - 1 rejects honestly for m=${modulus}`,
    )
  }
}

/* ============================================================================
 * 3. Theorem 12: Observation-Gated Alias-Split vs Shift-Reset & Mistake Bound
 * ========================================================================== */

function verifyTheorem12AliasSplitVsShiftReset(): void {
  const n = 6n
  const a = 3n
  for (let s1 = 0n; s1 < n; s1 += 1n) {
    for (let s2 = 0n; s2 < n; s2 += 1n) {
      for (let act = 0n; act < a; act += 1n) {
        const out1 = (s1 + act) % n
        const out2 = (s2 + act) % n
        const sameObs = (s1 % 2n) === (s2 % 2n)
        const diag = diagnoseContradiction(s1, s2, out1, out2, sameObs)
        assert(diag !== 'shift_reset', 'stationary world never diagnoses shift_reset')
        if (s1 !== s2 && out1 !== out2) {
          assert(
            diag === (sameObs ? 'alias_split' : 'distinct_classes'),
            'observation-gated taxonomy separates alias_split from distinct_classes',
          )
        }
      }
    }
  }

  assert(diagnoseContradiction(2n, 2n, 3n, 5n, true) === 'shift_reset', 'same concrete state -> shift_reset')
  assert(diagnoseContradiction(2n, 4n, 5n, 5n, true) === 'consistent', 'identical outcomes -> consistent')
  assert(diagnoseContradiction(2n, 3n, 4n, 5n, false) === 'distinct_classes', 'different obs -> distinct_classes')

  // Stationary stream: R = 0 resets and mistakes <= n * a
  const stationaryStream: ObservedTransition<bigint, bigint>[] = []
  for (let step = 0n; step < 20n * n * a; step += 1n) {
    const s = step % n
    const act = (step / n) % a
    stationaryStream.push({ state: s, action: act, nextState: (s + act) % n })
  }
  const stationaryReport = runOnlineTransitionLearner(stationaryStream, n, a)
  assert(stationaryReport.resets === 0n && stationaryReport.mistakes === n * a, 'stationary stream: 0 resets, <= n*a mistakes')

  // Piecewise-stationary stream with 3 regime switches: resets <= 3 and mistakes <= 4 * n * a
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
  assert(shiftedReport.resets === 3n, `expected 3 shift resets across 4 regimes, got ${shiftedReport.resets}`)
  assert(shiftedReport.mistakes <= 4n * n * a, 'piecewise-stationary mistakes <= (R + 1) * n * a')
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
    const exactMinStageFuel = (1n << depth) - 1n
    const fuelFlat = (1n << totalDepth) + 10n

    // Exact minimal boundary fuel `(1n << depth) - 1n` succeeds cleanly
    const hierarchical = runHierarchicalBinaryTreeSearch(stages, depth, exactMinStageFuel)
    assert(hierarchical.solved, `hierarchical solver solves binaryTree(${totalDepth}) at exact min fuel ${exactMinStageFuel}`)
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
    assert(flatRun.discoverySteps === expectedFlatExpansions, `flat BFS expansions = 2^(k*d) - 1`)
    assert(hierarchical.totalExpansions < flatRun.discoverySteps, 'exponential horizon escape holds')

    // Flat blind BFS fails under hierarchical step budget across small and large fuels
    const tightHierarchicalBudget: ResourceBudget = {
      maxSteps: expectedHierarchicalExpansions,
      maxMemory: 1n << totalDepth,
      maxDescriptionBits: 100n,
    }
    for (const fuelTry of [0n, expectedHierarchicalExpansions, fuelFlat]) {
      const blind = createBlindBfsTreeSolver(fuelTry)
      assert(
        evaluateSolverCapability(blind, tightHierarchicalBudget, [flatProblem]).solvedCount === 0n,
        `flat BFS fails hierarchical step cap at fuel=${fuelTry}`,
      )
    }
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
 * 5. Theorem 14: Oracle-Free Library Scanning, Deduplicating LRU & Hysteresis
 * ========================================================================== */

function verifyTheorem14BoundedSkillEviction(): void {
  const capacities = [1n, 2n, 4n]
  const modulus = 16n
  const newShift = 11n
  const family = buildUnseenShiftFamily(modulus, newShift)

  // Deduplicating LRU invariant: promoting an existing item does NOT duplicate or drop an unrelated tail item
  const deduped = evictLruInsert(3n, [1n, 2n, 3n], 2n)
  assert(
    deduped.length === 3 && deduped[0] === 2n && deduped[1] === 1n && deduped[2] === 3n,
    'evictLruInsert deduplicates existing element without dropping unrelated tail',
  )

  for (const cap of capacities) {
    const fullLibrary: bigint[] = []
    for (let i = 1n; i <= cap; i += 1n) {
      fullLibrary.push(i)
    }
    const dlBudget = cap * natBitWidth(modulus) + 1n
    const budget: ResourceBudget = {
      maxSteps: cap,
      maxMemory: cap + 1n,
      maxDescriptionBits: dlBudget,
    }

    const appended = appendOnlyInsert(cap, fullLibrary, newShift)
    const evicted = evictLruInsert(cap, fullLibrary, newShift)

    assert(BigInt(evicted.length) <= cap, `evictLruInsert preserves length <= ${cap}`)
    // Oracle-free library scanner: NO `newShift` argument passed!
    const appendSolver = createLibraryShiftSolver(modulus, appended)
    const evictSolver = createLibraryShiftSolver(modulus, evicted)

    assert(evictSolver.descriptionBits <= dlBudget, 'eviction solver stays within fixed B_dl')
    assert(
      evaluateSolverCapability(appendSolver, budget, family).solvedCount === 0n,
      `append-only oracle-free scanner locks up (0/${modulus - 1n}) at cap=${cap}`,
    )
    assert(
      evaluateSolverCapability(evictSolver, budget, family).solvedCount === modulus - 1n,
      `LRU eviction oracle-free scanner recovers (${modulus - 1n}/${modulus - 1n}) at cap=${cap}`,
    )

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
 * 6. Theorem 15: Arbitrary-Horizon Anytime Planner & Viability Guard
 * ========================================================================== */

function verifyTheorem15AnytimeAndViability(): void {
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
    ['trap_jump'],
    ['slow', 'finish'],
    undefined,
    ['slow', 'finish', 'finish'],
    ['medium', 'finish'],
    ['slow', 'finish'],
    ['fast'],
    ['medium', 'finish'],
  ]
  const history = runAnytimeStream(routeProblem, candidateStream)

  assert(history[0]!.plan === undefined, 'invalid candidate never installs incumbent')
  const expectedCosts = [7n, 7n, 7n, 5n, 5n, 3n, 3n]
  for (let i = 1; i < history.length; i += 1) {
    const entry = history[i]!
    assert(entry.plan !== undefined && entry.executionCost !== undefined, `incumbent exists at t=${i}`)
    assert(executeActions(routeProblem, entry.plan!).reachedDesired, `incumbent valid at t=${i}`)
    assert(entry.executionCost === expectedCosts[i - 1], `exact monotone cost at t=${i}`)
    // Arbitrary-horizon pairwise monotonicity `t <= t'`
    for (let j = i; j < history.length; j += 1) {
      assert(history[j]!.executionCost! <= entry.executionCost!, `arbitrary-horizon monotonicity t=${i}<=t'=${j}`)
    }
  }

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
  for (const attempt of [['fast'], ['slow', 'finish'], ['medium', 'finish', 'fast']] as RouteAction[][]) {
    const outcome = executeActions(trapProblem, attempt)
    assert(outcome.reached === 'trap' && !outcome.reachedDesired, 'absorbing trap stays permanently unsolvable')
  }

  const unchanged = anytimeUpdate(routeProblem, history[6]!, ['slow', 'finish'])
  assert(unchanged.executionCost === 3n, 'anytimeUpdate rejects strictly worse plan')
}

/* ============================================================================
 * 7. Decoupled Concept Universe + Multi-Subgoal + Real LRU Eviction + Anti-Thrashing
 * ========================================================================== */

function verifyConceptUniverseAndAdaptiveAgent(): void {
  const universe = createCraftBeaconConceptUniverse()
  const maxPlan = 128n
  const agent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: maxPlan,
    maxTransitionCacheEntries: 256n,
    subgoalPredicates: universe.subgoalPredicates,
  })

  // Ep 1: Cold start from camp -> blocks risky_blast, splits aliased barren/rich mine, reaches beacon
  const ep1 = agent.solveEpisode(universe.environment, universe.initialCampState, 80n)
  assert(ep1.solved, 'ConceptUniverse Ep 1 solves from cold start')
  assert(ep1.aliasSplitsTriggered === 1n, 'ConceptUniverse Ep 1 triggers exact 1 alias_split on mine')
  assert(ep1.shiftResetsTriggered === 0n, 'ConceptUniverse Ep 1 triggers 0 shift_resets')
  assert(ep1.trapActionsBlocked > 0n, 'ConceptUniverse Ep 1 blocks risky_blast traps')
  assert(ep1.planningExpansions <= maxPlan, 'Ep 1 strictly obeys maxPlanningExpansions')
  assert(ep1.skillLibrarySize === 0n, 'dwell=2 holds off skill promotion after 1 run')

  // Ep 2: Uses learned concept model -> 0 exploration steps, optimal 5-step plan across 2 subgoals, promotes skill #1
  const ep2 = agent.solveEpisode(universe.environment, universe.initialCampState, 80n)
  assert(ep2.solved && ep2.explorationSteps === 0n && ep2.plannedSteps === 5n, 'Ep 2 solves optimally with 0 exploration')
  assert(ep2.skillLibrarySize === 1n, 'Ep 2 promotes distilled Camp skill on dwell=2')
  assert(ep2.planningExpansions <= maxPlan, 'Ep 2 strictly obeys maxPlanningExpansions')

  // Ep 3: Cached skill replay with 0 exploration and 0 planning expansions
  const ep3 = agent.solveEpisode(universe.environment, universe.initialCampState, 80n)
  assert(ep3.solved && ep3.usedCachedSkill && ep3.explorationSteps === 0n && ep3.planningExpansions === 0n, 'Ep 3 replays cached skill')

  // Short-budget negative control: maxInteractionSteps=2 must NOT falsely evict valid 5-step cached skill!
  const epShort = agent.solveEpisode(universe.environment, universe.initialCampState, 2n)
  assert(!epShort.solved && agent.getSkillLibrary().length === 1, 'short interaction budget never falsely evicts valid cached skill')

  // Live regime shift: ignite_primary -> ignite_backup
  universe.setBeaconRegime(1)
  const ep4 = agent.solveEpisode(universe.environment, universe.initialCampState, 80n)
  assert(ep4.solved && !ep4.usedCachedSkill && ep4.shiftResetsTriggered >= 1n, 'Ep 4 recovers from live rule shift')
  assert(ep4.skillLibrarySize === 0n, 'Ep 4 evicts falsified Camp skill and does not cache raw detour')

  // Refresh + re-promote Camp under Regime 1
  const ep5 = agent.solveEpisode(universe.environment, universe.initialCampState, 80n)
  const ep6 = agent.solveEpisode(universe.environment, universe.initialCampState, 80n)
  assert(ep5.solved && ep6.solved && ep6.explorationSteps === 0n && ep6.plannedSteps === 5n, 'Ep 6 re-solves Regime 1 optimally')
  assert(agent.getSkillLibrary().length === 1, 'Camp Regime 1 skill promoted')

  // Anti-thrashing interleaved noise test: Quarry (1x) -> Forge (1x) -> Quarry (1x) must NEVER promote because consecutive streak resets!
  const noise1 = agent.solveEpisode(universe.environment, universe.initialQuarryState, 80n)
  const noise2 = agent.solveEpisode(universe.environment, universe.initialForgeState, 80n)
  const noise3 = agent.solveEpisode(universe.environment, universe.initialQuarryState, 80n)
  assert(noise1.solved && noise2.solved && noise3.solved, 'interleaved starts solve cleanly')
  assert(
    agent.getSkillLibrary().length === 1,
    `interleaved 1-off starts never bypass consecutive dwell=2 (got lib=${agent.getSkillLibrary().length})`,
  )

  // Real LRU eviction across 3 distinct start states under maxSkillCapacity = 2:
  // Camp is skill #1; Quarry consecutive #2 promotes Quarry (#2); Forge consecutive #1 + #2 evicts Camp!
  const quarryPromote = agent.solveEpisode(universe.environment, universe.initialQuarryState, 80n)
  assert(quarryPromote.solved && agent.getSkillLibrary().length === 2, 'Quarry consecutive hit promotes skill #2')

  const forge1 = agent.solveEpisode(universe.environment, universe.initialForgeState, 80n)
  const forge2 = agent.solveEpisode(universe.environment, universe.initialForgeState, 80n)
  assert(forge1.solved && forge2.solved && forge1.explorationSteps === 0n && forge2.plannedSteps === 3n, 'Forge solves in 3 optimal steps')
  const finalSignatures = agent.getSkillLibrary().map((s) => s.signature)
  assert(finalSignatures.length === 2, 'skill library strictly capped at maxSkillCapacity=2')
  assert(finalSignatures[0]!.includes('site=forge') && finalSignatures[1]!.includes('site=quarry'), 'LRU evicted oldest Camp skill cleanly')

  // Mid-episode replanning starting past subgoal 0 (at chasm with has_steel=1)
  const midStart = { ...universe.initialCampState, site: 'chasm', has_ore: '1', has_steel: '1' }
  const epMid = agent.solveEpisode(universe.environment, midStart, 20n)
  assert(epMid.solved && epMid.actionsTaken.length === 2, 'mid-episode start past subgoal 0 chains remaining subgoal 1 -> goal in 2 steps')
  assert(epMid.planningExpansions <= maxPlan, 'mid-episode planning obeys maxPlanningExpansions')
}

/* ============================================================================
 * 8. Systems Chair Targeted Negative Controls: Cost Contradiction, Permissive
 *    Safety Shield, Weighted Cycles, Post-Shift Detour Non-Caching, Joint Cap
 * ========================================================================== */

function verifySystemsNegativeControls(): void {
  // (A) Cost-only contradiction: stationary aliased states with SAME nextState & DIFFERENT cost -> alias_split (0 shift_reset!)
  type CostState = 's0' | 'alias_cheap' | 'alias_expensive' | 'goal'
  type CostAct = 'go_cheap' | 'go_expensive' | 'finish'
  let finishCost = 1n
  const costEnv: DiscreteEnvironment<CostState, CostAct, string> = {
    actions: ['go_cheap', 'finish', 'go_expensive'],
    observe: (s) => (s === 'alias_cheap' || s === 'alias_expensive' ? 'aliased_room' : s),
    encodeObservation: (o) => o,
    encodeState: (s) => s,
    encodeAction: (a) => a,
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (s) => s === 'goal',
    step: (s, a) => {
      if (s === 's0' && a === 'go_cheap') return { nextState: 'alias_cheap', cost: 1n }
      if (s === 's0' && a === 'go_expensive') return { nextState: 'alias_expensive', cost: 1n }
      if (s === 'alias_cheap' && a === 'finish') return { nextState: 'goal', cost: finishCost }
      if (s === 'alias_expensive' && a === 'finish') return { nextState: 'goal', cost: 9n }
      return { nextState: s, cost: 1n }
    },
  }
  const costAgent = new AdaptiveGeneralAgent<CostState, CostAct, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 32n,
  })
  // Observe (alias_cheap, finish) -> (goal, cost 1) then (alias_expensive, finish) -> (goal, cost 9)
  const c1 = costAgent.solveEpisode(costEnv, 'alias_cheap', 10n)
  const c2 = costAgent.solveEpisode(costEnv, 'alias_expensive', 10n)
  assert(c1.solved && c2.solved, 'cost-only aliased episodes solve')
  assert(c2.aliasSplitsTriggered === 1n && c2.shiftResetsTriggered === 0n, 'stationary cost-only aliasing triggers alias_split with 0 shift_resets')

  // Now shift cost on the SAME concrete state `alias_cheap` (1 -> 4) -> triggers shift_reset!
  finishCost = 4n
  const c3 = costAgent.solveEpisode(costEnv, 'alias_cheap', 10n)
  assert(c3.solved && c3.shiftResetsTriggered === 1n, 'same concrete state cost shift triggers shift_reset')

  // (B) Permissive isActionSafe negative control: trap entered once in Ep 1, avoided via learnedModel in Ep 2!
  type TrapState = 'start' | 'trap' | 'goal'
  type TrapAct = 'bad' | 'good'
  const permissiveEnv: DiscreteEnvironment<TrapState, TrapAct, string> = {
    actions: ['bad', 'good'],
    observe: (s) => s,
    encodeObservation: (o) => o,
    encodeState: (s) => s,
    encodeAction: (a) => a,
    isViable: (s) => s !== 'trap',
    isActionSafe: () => true, // deliberately permissive/misconfigured shield!
    isGoal: (s) => s === 'goal',
    step: (s, a) => {
      if (s === 'trap') return { nextState: 'trap', cost: 1n }
      if (s === 'start' && a === 'bad') return { nextState: 'trap', cost: 1n }
      if (s === 'start' && a === 'good') return { nextState: 'goal', cost: 1n }
      return { nextState: s, cost: 1n }
    },
  }
  const trapLearner = new AdaptiveGeneralAgent<TrapState, TrapAct, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 16n,
  })
  const t1 = trapLearner.solveEpisode(permissiveEnv, 'start', 10n)
  assert(!t1.solved && t1.finalState === 'trap', 'permissive shield discovers trap on Ep 1')
  const t2 = trapLearner.solveEpisode(permissiveEnv, 'start', 10n)
  assert(t2.solved && t2.trapActionsBlocked >= 1n, 'Ep 2 avoids known trap via learnedModel despite permissive shield')

  // (C) Weighted cyclic graph: optimal minimum-cost planning + monotone incumbentCostHistory + planning cap
  type CycState = 'a' | 'b' | 'c' | 'goal'
  type CycAct = 'cheap_loop' | 'expensive_direct' | 'to_c' | 'to_goal'
  const cycEnv: DiscreteEnvironment<CycState, CycAct, string> = {
    actions: ['expensive_direct', 'to_c', 'to_goal', 'cheap_loop'],
    observe: (s) => s,
    encodeObservation: (o) => o,
    encodeState: (s) => s,
    encodeAction: (a) => a,
    isViable: () => true,
    isActionSafe: () => true,
    isGoal: (s) => s === 'goal',
    step: (s, a) => {
      if (s === 'a' && a === 'expensive_direct') return { nextState: 'goal', cost: 10n }
      if (s === 'a' && a === 'to_c') return { nextState: 'c', cost: 1n }
      if (s === 'a' && a === 'cheap_loop') return { nextState: 'b', cost: 1n }
      if (s === 'b' && a === 'cheap_loop') return { nextState: 'a', cost: 1n }
      if (s === 'c' && a === 'to_goal') return { nextState: 'goal', cost: 2n }
      return { nextState: s, cost: 1n }
    },
  }
  const cycAgent = new AdaptiveGeneralAgent<CycState, CycAct, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 2n,
    maxPlanningExpansions: 24n,
  })
  const cy1 = cycAgent.solveEpisode(cycEnv, 'c', 10n)
  const cy2 = cycAgent.solveEpisode(cycEnv, 'a', 10n)
  // Discover cheap edge a -> c while expensive_direct is blocked, then verify full-graph minimum-cost choice
  const cyExplore = cycAgent.solveEpisode(
    { ...cycEnv, isActionSafe: (_s, a) => a !== 'expensive_direct' },
    'a',
    10n,
  )
  const cyOpt = cycAgent.solveEpisode(cycEnv, 'a', 10n)
  assert(cy1.solved && cy2.solved && cyExplore.solved && cyOpt.solved, 'weighted cyclic episodes solve')
  assert(cyOpt.totalExecutionCost === 3n, `weighted cyclic agent picks cost-3 path over cost-10 direct edge (got ${cyOpt.totalExecutionCost})`)
  assert(cyOpt.planningExpansions <= 24n, 'weighted cyclic planning obeys maxPlanningExpansions')
  for (let i = 1; i < cyOpt.incumbentCostHistory.length; i += 1) {
    assert(cyOpt.incumbentCostHistory[i]! <= cyOpt.incumbentCostHistory[i - 1]!, 'incumbentCostHistory is monotone non-increasing')
  }

  // (D) Joint budget exhaustion & unsolvable episode + bounded concrete transition cache
  const tightJointAgent = new AdaptiveGeneralAgent<CycState, CycAct, string>({
    maxSkillCapacity: 1n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 10n,
    maxTransitionCacheEntries: 2n,
    maxTotalJointSteps: 3n,
  })
  const unsolvableEnv: DiscreteEnvironment<CycState, CycAct, string> = {
    ...cycEnv,
    isGoal: () => false,
  }
  const exhausted = tightJointAgent.solveEpisode(unsolvableEnv, 'a', 20n)
  assert(!exhausted.solved && exhausted.jointBudgetExhausted, 'joint step budget cleanly halts unsolvable run')
  assert(
    tightJointAgent.totalLearningSteps + tightJointAgent.totalPlanningExpansions <= 3n,
    `joint step budget strictly never overshoots maxTotalJointSteps=3 (got learning=${tightJointAgent.totalLearningSteps}, planning=${tightJointAgent.totalPlanningExpansions})`,
  )
  assert(tightJointAgent.getConcreteCacheSize() <= 2n, 'concrete transition cache strictly obeys maxTransitionCacheEntries <= 2')

  // (E) Frontier-directed exploration must NOT livelock when unsafe or undefined actions exist
  type CorridorState = 's0' | 's1' | 's2' | 'goal'
  type CorridorAct = 'unsafe' | 'noop_undef' | 'back' | 'forward'
  const corridorEnv: DiscreteEnvironment<CorridorState, CorridorAct, string> = {
    actions: ['unsafe', 'noop_undef', 'back', 'forward'],
    observe: (s) => s,
    encodeObservation: (o) => o,
    encodeState: (s) => s,
    encodeAction: (a) => a,
    isViable: () => true,
    isActionSafe: (_s, a) => a !== 'unsafe',
    isGoal: (s) => s === 'goal',
    step: (s, a) => {
      if (a === 'unsafe' || a === 'noop_undef') return undefined
      if (a === 'back') {
        if (s === 's1') return { nextState: 's0', cost: 1n }
        if (s === 's2') return { nextState: 's1', cost: 1n }
        return { nextState: s, cost: 1n }
      }
      if (s === 's0') return { nextState: 's1', cost: 1n }
      if (s === 's1') return { nextState: 's2', cost: 1n }
      if (s === 's2') return { nextState: 'goal', cost: 1n }
      return { nextState: 'goal', cost: 1n }
    },
  }
  const corridorAgent = new AdaptiveGeneralAgent<CorridorState, CorridorAct, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 64n,
  })
  const corridorRun = corridorAgent.solveEpisode(corridorEnv, 's0', 30n)
  assert(
    corridorRun.solved && corridorRun.finalState === 'goal',
    `frontier exploration escapes unsafe/undefined actions without livelock (got solved=${corridorRun.solved}, final=${corridorRun.finalState})`,
  )
  assert(corridorRun.trapActionsBlocked >= 1n, 'corridor agent blocks unsafe actions while advancing frontier')

  // (F) Cached skill replay must respect known-trap edges even under a permissive isActionSafe shield
  type ReplayTrapState = 'start' | 'mid' | 'trap' | 'goal'
  type ReplayTrapAct = 'to_mid' | 'to_trap_or_goal' | 'safe_goal'
  let midActionLeadsToTrap = false
  const replayTrapEnv: DiscreteEnvironment<ReplayTrapState, ReplayTrapAct, string> = {
    actions: ['to_mid', 'to_trap_or_goal', 'safe_goal'],
    observe: (s) => s,
    encodeObservation: (o) => o,
    encodeState: (s) => s,
    encodeAction: (a) => a,
    isViable: (s) => s !== 'trap',
    isActionSafe: () => true, // permissive shield
    isGoal: (s) => s === 'goal',
    step: (s, a) => {
      if (s === 'start' && a === 'to_mid') return { nextState: 'mid', cost: 1n }
      if (s === 'mid' && a === 'to_trap_or_goal') {
        return { nextState: midActionLeadsToTrap ? 'trap' : 'goal', cost: 1n }
      }
      if (s === 'mid' && a === 'safe_goal') return { nextState: 'goal', cost: 2n }
      return undefined
    },
  }
  const replayTrapAgent = new AdaptiveGeneralAgent<ReplayTrapState, ReplayTrapAct, string>({
    maxSkillCapacity: 2n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 32n,
  })
  const rt1 = replayTrapAgent.solveEpisode(replayTrapEnv, 'start', 10n)
  assert(rt1.solved && replayTrapAgent.getSkillLibrary().length === 1, 'replay trap setup caches start->mid->goal skill')
  // Now mid + to_trap_or_goal becomes a trap, discovered directly from mid first
  midActionLeadsToTrap = true
  const rtProbe = replayTrapAgent.solveEpisode(replayTrapEnv, 'mid', 5n)
  assert(!rtProbe.solved && rtProbe.finalState === 'trap', 'mid probe discovers trap edge')
  // Replaying cached skill from start must now block the known trap at mid instead of stepping into it
  const rtAvoid = replayTrapAgent.solveEpisode(replayTrapEnv, 'start', 10n)
  assert(
    rtAvoid.solved && rtAvoid.finalState === 'goal' && rtAvoid.trapActionsBlocked >= 1n,
    'cached skill replay blocks newly-known trap edge even under permissive isActionSafe shield',
  )
}

/* ============================================================================
 * 9. Input Validation & Edge-Case Guards
 * ========================================================================== */

function verifyInputValidationGuards(): void {
  assertThrows(() => programBits({ kind: 'halt' }, 0n, 1n), 'zero keyBits')
  assertThrows(() => programBits({ kind: 'halt' }, 1n, 0n), 'zero actionBits')
  assertThrows(() => buildMemorizedShiftLookupProgram(3n, 1n), 'modulus < 4 in lookup builder')
  assertThrows(() => createModularAdaptiveAgent(3n), 'modulus < 4 in adaptive agent')
  assertThrows(() => createStaticFrozenAgent(3n), 'modulus < 4 in static agent')
  assertThrows(() => createLibraryShiftSolver(3n, []), 'modulus < 4 in library solver')
  assertThrows(() => runOnlineTransitionLearner([], 0n, 1n), 'zero stateCount')
  assertThrows(() => runHierarchicalBinaryTreeSearch(1n, 2n, 10n), 'stages < 2')
  assertThrows(() => runHierarchicalBinaryTreeSearch(2n, 1n, 10n), 'stageDepth < 2')
  assertThrows(() => runHierarchicalBinaryTreeSearch(5n, 5n, 10n), 'stages * stageDepth > 24')
  assertThrows(() => hysteresisEvictInsert(2n, 0n, 1n, [], 1n), 'zero dwell')
  assertThrows(
    () =>
      evaluateJointBudgetCapability(
        createStaticFrozenAgent(4n),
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
  assertThrows(
    () =>
      new AdaptiveGeneralAgent({
        maxSkillCapacity: 1n,
        skillDwellThreshold: 1n,
        maxPlanningExpansions: 10n,
        maxTransitionCacheEntries: 0n,
      }),
    'zero maxTransitionCacheEntries',
  )
  assertThrows(
    () =>
      createConceptUniverseEnvironment({
        slotOrder: ['x'],
        visibleSlots: ['x'],
        operators: [{ name: 'neg', cost: -1n, safe: () => true, apply: (s) => s }],
        isViable: () => true,
        isGoal: () => false,
      }),
    'negative concept operator cost',
  )
}

verifyTheorem10MeteredVm()
verifyTheorem11JointBudgetAdaptive()
verifyTheorem12AliasSplitVsShiftReset()
verifyTheorem13HierarchicalSubgoals()
verifyTheorem14BoundedSkillEviction()
verifyTheorem15AnytimeAndViability()
verifyConceptUniverseAndAdaptiveAgent()
verifySystemsNegativeControls()
verifyInputValidationGuards()

console.log(`PASS adaptive-intelligence | assertions=${assertions}`)
