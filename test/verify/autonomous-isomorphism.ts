/**
 * Deterministic Verification Lab: Autonomous Concept-World Isomorphism Discovery
 *
 * Pure-discrete, 100% deterministic verification of zero-hint autonomous cross-world
 * isomorphism discovery, scale-invariant meta-level `DetProblem` solving via a single
 * generic FIFO BFS solver, fingerprint pruning on scrambled action orders, canonical
 * automorphism determinism, and paired fail-closed negative controls.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock gating.
 */

import { AdaptiveGeneralAgent, type DiscreteEnvironment } from '../../code/base/adaptive-intelligence'
import {
  buildIsomorphismDiscoveryProblem,
  discoverAndTransferConceptSkill,
  discoverConceptWorldIsomorphism,
  discoverWorldIsomorphism,
  partialIsoProblem,
} from '../../code/base/autonomous-isomorphism'
import {
  type ConceptOperator,
  type ConceptSlots,
  type ConceptUniverseSpecification,
  createConceptUniverseEnvironment,
} from '../../code/base/concept-universe'
import { type DetProblem, executeActions } from '../../code/base/intelligence-foundation'
import {
  createIsomorphicTwinWorld,
  createParametricCraftingChainWorld,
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

/**
 * Single generic FIFO BFS solver over ANY `DetProblem<S, A>` — zero isomorphism-specific logic.
 * Demonstrates Link Theory's scale-invariant `Problem -> Solution` unification directly on
 * `buildIsomorphismDiscoveryProblem(...).problem`.
 */
function solveGenericDetProblemBfs<S, A>(
  problem: DetProblem<S, A>,
  actions: readonly A[],
  encodeState: (state: S) => string,
  maxExpansions: bigint,
): { readonly solved: boolean; readonly plan: readonly A[]; readonly goalState?: S; readonly expansions: bigint } {
  if (problem.desired(problem.current)) {
    return { solved: true, plan: [], goalState: problem.current, expansions: 0n }
  }
  const visited = new Set<string>([encodeState(problem.current)])
  const queue: Array<{ readonly state: S; readonly path: readonly A[] }> = [
    { state: problem.current, path: [] },
  ]
  let expansions = 0n

  for (let head = 0; head < queue.length; head += 1) {
    if (expansions >= maxExpansions) {
      break
    }
    const node = queue[head]!
    expansions += 1n
    for (let actionIndex = 0; actionIndex < actions.length; actionIndex += 1) {
      const action = actions[actionIndex]!
      const nextState = problem.graph.next(node.state, action)
      if (nextState === undefined) {
        continue
      }
      const nextPath = [...node.path, action]
      if (problem.desired(nextState)) {
        return { solved: true, plan: nextPath, goalState: nextState, expansions }
      }
      const key = encodeState(nextState)
      if (!visited.has(key)) {
        visited.add(key)
        queue.push({ state: nextState, path: nextPath })
      }
    }
  }

  return { solved: false, plan: [], expansions }
}

/** Build a symmetric 2-branch diamond concept world possessing exactly 2 valid automorphisms. */
function createSymmetricDiamondWorld(): {
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly reachableStates: readonly ConceptSlots[]
} {
  const slotOrder = ['node'] as const
  const operators: ConceptOperator[] = [
    {
      name: 'enter_alpha',
      cost: 1n,
      safe: () => true,
      apply: (state) => (state['node'] === 'start' ? { node: 'branch_alpha' } : state),
    },
    {
      name: 'enter_beta',
      cost: 1n,
      safe: () => true,
      apply: (state) => (state['node'] === 'start' ? { node: 'branch_beta' } : state),
    },
    {
      name: 'finish_alpha',
      cost: 1n,
      safe: () => true,
      apply: (state) => (state['node'] === 'branch_alpha' ? { node: 'goal' } : state),
    },
    {
      name: 'finish_beta',
      cost: 1n,
      safe: () => true,
      apply: (state) => (state['node'] === 'branch_beta' ? { node: 'goal' } : state),
    },
  ]
  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators,
    isViable: () => true,
    isGoal: (state) => state['node'] === 'goal',
  }
  const initialState: ConceptSlots = { node: 'start' }
  const reachableStates: readonly ConceptSlots[] = [
    { node: 'start' },
    { node: 'branch_alpha' },
    { node: 'branch_beta' },
    { node: 'goal' },
  ]
  return {
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState,
    reachableStates,
  }
}

/**
 * Create a scrambled-action-order renamed twin specification from any `depth`-stage chain
 * by reversing and cyclically rotating the target operator array.
 */
function createScrambledOrderTwinChain(depth: bigint): {
  readonly source: ReturnType<typeof createParametricCraftingChainWorld>
  readonly targetEnvironment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly targetInitialState: ConceptSlots
  readonly expectedActionMap: Readonly<Record<string, string>>
} {
  const source = createParametricCraftingChainWorld(depth, true)
  const depthNumber = Number(depth)
  const slotRenameMap: Record<string, string> = { collapsed: 'fault_tripped' }
  const actionRenameMap: Record<string, string> = { unstable_shortcut: 'force_overload' }
  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    slotRenameMap[`stage_${stageIndex}`] = `relay_${depthNumber - 1 - stageIndex}`
    actionRenameMap[`unlock_stage_${stageIndex}`] = `arm_circuit_${(stageIndex * 3 + 1) % depthNumber}_${stageIndex}`
  }
  const valueRenameMap: Record<string, string> = { '0': 'idle', '1': 'locked_in' }

  const twin = createIsomorphicTwinWorld(
    source.specification,
    slotRenameMap,
    actionRenameMap,
    valueRenameMap,
  )

  // Completely scramble target operator array order (reverse + rotate by 2)
  const reversed = [...twin.specification.operators].reverse()
  const pivot = 2 % reversed.length
  const scrambledOperators = [...reversed.slice(pivot), ...reversed.slice(0, pivot)]
  const scrambledSpecification: ConceptUniverseSpecification = {
    slotOrder: twin.specification.slotOrder,
    visibleSlots: twin.specification.visibleSlots,
    operators: scrambledOperators,
    isViable: twin.specification.isViable,
    isGoal: twin.specification.isGoal,
  }

  return {
    source,
    targetEnvironment: createConceptUniverseEnvironment(scrambledSpecification),
    targetInitialState: twin.isomorphism.mapState(source.initialState),
    expectedActionMap: actionRenameMap,
  }
}

function runVerificationPass(): string {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Zero-Hint Autonomous Discovery on 4-Stage Crafting Chain -> "Orbital Relay"
   *    (10 reachable states, 50 transitions, ZERO rename hints passed!)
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
  const orbitalInitialState: ConceptSlots = {
    solar_array: 'standby',
    comms_bus: 'standby',
    thruster_ring: 'standby',
    orbital_lock: 'standby',
    hull_breach: 'standby',
  }

  // Pass ZERO rename maps to discoverWorldIsomorphism
  const discoveredOrbital = discoverWorldIsomorphism(
    sourceChain.environment,
    sourceChain.initialState,
    orbitalRelayTwin.environment,
    orbitalInitialState,
    1024n,
  )
  assert(discoveredOrbital.status === 'found', 'zero-hint discovery found Orbital Relay isomorphism')
  assert(discoveredOrbital.isomorphism !== undefined, 'discovered Orbital Relay isomorphism defined')
  assert(discoveredOrbital.checkedStates === 20n, 'checked 10 source + 10 target = 20 reachable states')
  assert(
    discoveredOrbital.backtrackNodes === 5n,
    `fingerprint pruning solved 5! = 120 permutation space in exact 5 linear steps (got ${discoveredOrbital.backtrackNodes.toString()})`,
  )
  assert(discoveredOrbital.actionBijection !== undefined, 'actionBijection returned')
  for (const [sourceAction, expectedTargetAction] of Object.entries(actionRenameMap)) {
    assert(
      discoveredOrbital.actionBijection![sourceAction] === expectedTargetAction,
      `zero-hint discovered action '${sourceAction}' -> '${expectedTargetAction}'`,
    )
  }

  // Verify against parametric-concept-worlds.verifyConceptWorldIsomorphism (10 states, 50 transitions, 0 failures)
  const metaOrbital = buildIsomorphismDiscoveryProblem(
    sourceChain.environment,
    sourceChain.initialState,
    orbitalRelayTwin.environment,
    orbitalInitialState,
  )
  assert(metaOrbital.preCheckStatus === 'ready', 'Orbital Relay meta-problem preCheckStatus is ready')
  assert(metaOrbital.sourceReachableStates.length === 10, 'Orbital Relay source has 10 reachable states')

  const verificationReport = verifyConceptWorldIsomorphism(
    discoveredOrbital.isomorphism!,
    sourceChain.environment,
    orbitalRelayTwin.environment,
    metaOrbital.sourceReachableStates,
  )
  assert(
    verificationReport.valid,
    `verifyConceptWorldIsomorphism passed 100%: ${verificationReport.failures.join('; ')}`,
  )
  assert(verificationReport.checkedStates === 10n, 'verified all 10 reachable source states')
  assert(verificationReport.checkedTransitions === 50n, 'verified all 10 * 5 = 50 transitions')
  assert(verificationReport.failures.length === 0, 'zero isomorphism verification failures')

  // Train source agent on source crafting chain, transfer learned 4-step skill via discovered isomorphism
  const sourceAgent = new AdaptiveGeneralAgent<ConceptSlots, string, string>({
    maxSkillCapacity: 4n,
    skillDwellThreshold: 1n,
    maxPlanningExpansions: 256n,
    subgoalPredicates: sourceChain.subgoalPredicates,
  })
  const sourceEpisode = sourceAgent.solveEpisode(sourceChain.environment, sourceChain.initialState, 128n)
  assert(sourceEpisode.solved, 'source 4-stage crafting chain solved')
  const sourceSkillActions = sourceAgent.getSkillLibrary()[0]!.actions
  assert(sourceSkillActions.length === 4, 'source distilled skill has exact length 4')

  const transferredActions = transferSkillActions(discoveredOrbital.isomorphism!, sourceSkillActions)
  assert(
    transferredActions.join(',') ===
      'deploy_solar_array,boot_comms_bus,prime_thruster_ring,engage_orbital_lock',
    'zero-hint transferred skill matches exact Orbital Relay plan',
  )
  const orbitalExecution = executeTransferredSkill(
    orbitalRelayTwin.environment,
    orbitalInitialState,
    transferredActions,
  )
  assert(orbitalExecution.solved, 'zero-hint transferred skill solved Orbital Relay')
  assert(orbitalExecution.explorationSteps === 0n, 'Orbital Relay solved in EXACTLY 0 exploration steps')
  assert(orbitalExecution.executedSteps === 4n, 'Orbital Relay executed exact 4 steps')
  assert(orbitalExecution.totalExecutionCost === 4n, 'Orbital Relay cost preserved at exact 4')
  assert(!orbitalExecution.abortedOnUnsafeOrUndefined, 'Orbital Relay execution never aborted')

  // Cross-check discoverConceptWorldIsomorphism + discoverAndTransferConceptSkill convenience wrappers
  const conceptDiscovery = discoverConceptWorldIsomorphism(
    sourceChain.environment,
    sourceChain.initialState,
    orbitalRelayTwin.environment,
    orbitalInitialState,
    1024n,
  )
  assert(
    conceptDiscovery.status === 'found' &&
      conceptDiscovery.verificationReport !== undefined &&
      conceptDiscovery.verificationReport.valid &&
      conceptDiscovery.verificationReport.checkedTransitions === 50n,
    'discoverConceptWorldIsomorphism passed second independent verification gate',
  )
  const endToEndTransfer = discoverAndTransferConceptSkill(
    sourceChain.environment,
    sourceChain.initialState,
    orbitalRelayTwin.environment,
    orbitalInitialState,
    sourceSkillActions,
    1024n,
  )
  assert(
    endToEndTransfer.discovery.status === 'found' &&
      endToEndTransfer.transferredActions !== undefined &&
      endToEndTransfer.transferredActions.join(',') === transferredActions.join(','),
    'discoverAndTransferConceptSkill matched exact transferred action plan',
  )

  // Scale-invariant DetProblem unification: solve partialIsoProblem directly with a single generic FIFO BFS solver
  const aliasMeta = partialIsoProblem(
    sourceChain.environment,
    sourceChain.initialState,
    orbitalRelayTwin.environment,
    orbitalInitialState,
  )
  const genericBfsOutcome = solveGenericDetProblemBfs(
    aliasMeta.problem,
    aliasMeta.actions,
    aliasMeta.encodeState,
    64n,
  )
  assert(genericBfsOutcome.solved, 'single generic DetProblem BFS solver discovered Orbital Relay isomorphism')
  assert(genericBfsOutcome.plan.length === 5, 'generic BFS meta-solution has exact length 5 (one per action)')
  assert(
    genericBfsOutcome.expansions === 5n,
    `generic BFS solved 5-action meta-problem in exact 5 expansions (got ${genericBfsOutcome.expansions.toString()})`,
  )
  const metaExecution = executeActions(aliasMeta.problem, genericBfsOutcome.plan)
  assert(metaExecution.valid && metaExecution.reachedDesired, 'executeActions verified generic BFS meta-solution')
  const isoFromGenericBfs = aliasMeta.extractIsomorphism(metaExecution.reached!)
  const bfsIsoVerification = verifyConceptWorldIsomorphism(
    isoFromGenericBfs,
    sourceChain.environment,
    orbitalRelayTwin.environment,
    aliasMeta.sourceReachableStates,
  )
  assert(
    bfsIsoVerification.valid && bfsIsoVerification.checkedTransitions === 50n,
    'generic DetProblem BFS extracted verified 50-transition ConceptWorldIsomorphism',
  )
  const bfsTransferredActions = transferSkillActions(isoFromGenericBfs, sourceSkillActions)
  const bfsTargetExecution = executeTransferredSkill(
    orbitalRelayTwin.environment,
    orbitalInitialState,
    bfsTransferredActions,
  )
  assert(
    bfsTargetExecution.solved && bfsTargetExecution.explorationSteps === 0n,
    'generic DetProblem BFS isomorphism solved Orbital Relay in 0 exploration steps',
  )

  digestLines.push(
    `orbital_zero_hint:status=${discoveredOrbital.status}:states=${verificationReport.checkedStates.toString()}:transitions=${verificationReport.checkedTransitions.toString()}:backtrack=${discoveredOrbital.backtrackNodes.toString()}:bfs_exp=${genericBfsOutcome.expansions.toString()}:explore=${orbitalExecution.explorationSteps.toString()}`,
  )

  /* ==========================================================================
   * 2. Zero-Hint Discovery on Scrambled Action Ordering (depth = 3 and depth = 5)
   * ======================================================================== */
  const scrambledDepths: readonly bigint[] = [3n, 5n]
  for (let index = 0; index < scrambledDepths.length; index += 1) {
    const depth = scrambledDepths[index]!
    const scrambled = createScrambledOrderTwinChain(depth)
    const actionCount = BigInt(scrambled.source.environment.actions.length)

    // Confirm target action order truly differs from source action order
    const sourceOrderMapped = scrambled.source.environment.actions.map(
      (action) => scrambled.expectedActionMap[action]!,
    )
    assert(
      sourceOrderMapped.join(',') !== scrambled.targetEnvironment.actions.join(','),
      `depth=${depth.toString()} target action array is genuinely scrambled`,
    )

    const discovered = discoverWorldIsomorphism(
      scrambled.source.environment,
      scrambled.source.initialState,
      scrambled.targetEnvironment,
      scrambled.targetInitialState,
      1024n,
    )
    assert(discovered.status === 'found', `scrambled depth=${depth.toString()} discovered isomorphism`)
    assert(
      discovered.backtrackNodes === actionCount,
      `scrambled depth=${depth.toString()} fingerprint pruning used exact ${actionCount.toString()} nodes (got ${discovered.backtrackNodes.toString()})`,
    )
    for (const [sourceAction, expectedTargetAction] of Object.entries(scrambled.expectedActionMap)) {
      assert(
        discovered.actionBijection![sourceAction] === expectedTargetAction,
        `scrambled depth=${depth.toString()} recovered '${sourceAction}' -> '${expectedTargetAction}'`,
      )
    }

    const transferredPlan = transferSkillActions(
      discovered.isomorphism!,
      scrambled.source.expectedOptimalActions,
    )
    const execution = executeTransferredSkill(
      scrambled.targetEnvironment,
      scrambled.targetInitialState,
      transferredPlan,
    )
    assert(
      execution.solved && execution.explorationSteps === 0n && execution.totalExecutionCost === depth,
      `scrambled depth=${depth.toString()} transferred plan solved target in 0 exploration steps at cost ${depth.toString()}`,
    )

    digestLines.push(
      `scrambled_depth_${depth.toString()}:actions=${actionCount.toString()}:backtrack=${discovered.backtrackNodes.toString()}:solved=true`,
    )
  }

  /* ==========================================================================
   * 3. Canonical Automorphism Determinism (Symmetric 2-Branch Diamond World)
   * ======================================================================== */
  const diamond = createSymmetricDiamondWorld()

  // Prove non-vacuity: the diamond world genuinely has 2 distinct valid automorphisms
  const swapAutomorphism = {
    mapState: (state: ConceptSlots): ConceptSlots => {
      if (state['node'] === 'branch_alpha') return { node: 'branch_beta' }
      if (state['node'] === 'branch_beta') return { node: 'branch_alpha' }
      return state
    },
    invState: (state: ConceptSlots): ConceptSlots => {
      if (state['node'] === 'branch_alpha') return { node: 'branch_beta' }
      if (state['node'] === 'branch_beta') return { node: 'branch_alpha' }
      return state
    },
    mapAction: (action: string): string => {
      if (action === 'enter_alpha') return 'enter_beta'
      if (action === 'enter_beta') return 'enter_alpha'
      if (action === 'finish_alpha') return 'finish_beta'
      if (action === 'finish_beta') return 'finish_alpha'
      throw new RangeError(`Unknown action ${action}`)
    },
    invAction: (action: string): string => {
      if (action === 'enter_alpha') return 'enter_beta'
      if (action === 'enter_beta') return 'enter_alpha'
      if (action === 'finish_alpha') return 'finish_beta'
      if (action === 'finish_beta') return 'finish_alpha'
      throw new RangeError(`Unknown action ${action}`)
    },
  }
  const swapReport = verifyConceptWorldIsomorphism(
    swapAutomorphism,
    diamond.environment,
    diamond.environment,
    diamond.reachableStates,
  )
  assert(swapReport.valid, 'non-identity swap automorphism verified valid on symmetric diamond world')

  const diamondRunOne = discoverWorldIsomorphism(
    diamond.environment,
    diamond.initialState,
    diamond.environment,
    diamond.initialState,
    64n,
  )
  const diamondRunTwo = discoverWorldIsomorphism(
    diamond.environment,
    diamond.initialState,
    diamond.environment,
    diamond.initialState,
    64n,
  )
  assert(diamondRunOne.status === 'found' && diamondRunTwo.status === 'found', 'diamond automorphism found on both runs')
  const canonicalJsonOne = JSON.stringify(diamondRunOne.actionBijection)
  const canonicalJsonTwo = JSON.stringify(diamondRunTwo.actionBijection)
  assert(
    canonicalJsonOne === canonicalJsonTwo,
    'diamond automorphism discovery is bit-identical across runs',
  )
  assert(
    diamondRunOne.actionBijection!['enter_alpha'] === 'enter_alpha' &&
      diamondRunOne.actionBijection!['enter_beta'] === 'enter_beta' &&
      diamondRunOne.actionBijection!['finish_alpha'] === 'finish_alpha' &&
      diamondRunOne.actionBijection!['finish_beta'] === 'finish_beta',
    'diamond automorphism deterministically selects canonical lexicographically-first mapping',
  )

  digestLines.push(
    `diamond_canonical:status=${diamondRunOne.status}:backtrack=${diamondRunOne.backtrackNodes.toString()}:map=${canonicalJsonOne}`,
  )

  /* ==========================================================================
   * 4. Paired Negative Control A: Broken "Orbital Relay" (Final Unlock Self-Loop)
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
  const brokenEnvironment = createConceptUniverseEnvironment({
    slotOrder: orbitalRelayTwin.specification.slotOrder,
    visibleSlots: orbitalRelayTwin.specification.visibleSlots,
    operators: brokenOperators,
    isViable: orbitalRelayTwin.specification.isViable,
    isGoal: orbitalRelayTwin.specification.isGoal,
  })
  const brokenDiscovery = discoverWorldIsomorphism(
    sourceChain.environment,
    sourceChain.initialState,
    brokenEnvironment,
    orbitalInitialState,
    1024n,
  )
  assert(
    brokenDiscovery.status === 'not_isomorphic' && brokenDiscovery.isomorphism === undefined,
    'broken Orbital Relay rejected fail-closed with status=not_isomorphic (0 false analogies)',
  )
  const brokenMeta = buildIsomorphismDiscoveryProblem(
    sourceChain.environment,
    sourceChain.initialState,
    brokenEnvironment,
    orbitalInitialState,
  )
  const brokenBfs = solveGenericDetProblemBfs(
    brokenMeta.problem,
    brokenMeta.actions,
    brokenMeta.encodeState,
    64n,
  )
  assert(!brokenBfs.solved, 'generic DetProblem BFS rejects broken Orbital Relay fail-closed')

  digestLines.push(
    `neg_broken_orbital:status=${brokenDiscovery.status}:backtrack=${brokenDiscovery.backtrackNodes.toString()}`,
  )

  /* ==========================================================================
   * 5. Paired Negative Control B: Cost-Perturbed Twin (One Edge Cost 1n -> 2n)
   * ======================================================================== */
  const costPerturbedOperators: ConceptOperator[] = orbitalRelayTwin.specification.operators.map(
    (operator) =>
      operator.name === 'prime_thruster_ring'
        ? {
            ...operator,
            cost: 2n,
          }
        : operator,
  )
  const costPerturbedEnvironment = createConceptUniverseEnvironment({
    slotOrder: orbitalRelayTwin.specification.slotOrder,
    visibleSlots: orbitalRelayTwin.specification.visibleSlots,
    operators: costPerturbedOperators,
    isViable: orbitalRelayTwin.specification.isViable,
    isGoal: orbitalRelayTwin.specification.isGoal,
  })
  const costPerturbedDiscovery = discoverWorldIsomorphism(
    sourceChain.environment,
    sourceChain.initialState,
    costPerturbedEnvironment,
    orbitalInitialState,
    1024n,
  )
  assert(
    costPerturbedDiscovery.status === 'not_isomorphic' &&
      costPerturbedDiscovery.isomorphism === undefined,
    'cost-perturbed twin (identical topology, cost 1n -> 2n) rejected fail-closed with status=not_isomorphic',
  )

  digestLines.push(
    `neg_cost_perturbed:status=${costPerturbedDiscovery.status}:backtrack=${costPerturbedDiscovery.backtrackNodes.toString()}`,
  )

  /* ==========================================================================
   * 6. Paired Negative Control C: Tight Budget (`maxBacktrackNodes = 1n`)
   * ======================================================================== */
  const tightBudgetDiscovery = discoverWorldIsomorphism(
    diamond.environment,
    diamond.initialState,
    diamond.environment,
    diamond.initialState,
    1n,
  )
  assert(
    tightBudgetDiscovery.status === 'budget_exhausted' &&
      tightBudgetDiscovery.isomorphism === undefined &&
      tightBudgetDiscovery.backtrackNodes === 1n,
    'tight maxBacktrackNodes=1n on symmetric diamond graph fails closed with status=budget_exhausted',
  )

  digestLines.push(
    `neg_budget_exhausted:status=${tightBudgetDiscovery.status}:backtrack=${tightBudgetDiscovery.backtrackNodes.toString()}`,
  )

  /* ==========================================================================
   * 7. Input Validation & Fail-Closed Bijection Guards
   * ======================================================================== */
  assertRangeError(
    () =>
      discoverWorldIsomorphism(
        sourceChain.environment,
        sourceChain.initialState,
        orbitalRelayTwin.environment,
        orbitalInitialState,
        0n,
      ),
    'maxBacktrackNodes = 0n',
  )
  assertRangeError(
    () =>
      discoverWorldIsomorphism(
        sourceChain.environment,
        sourceChain.initialState,
        orbitalRelayTwin.environment,
        orbitalInitialState,
        -5n,
      ),
    'maxBacktrackNodes < 0n',
  )
  assertRangeError(
    () =>
      buildIsomorphismDiscoveryProblem(
        sourceChain.environment,
        sourceChain.initialState,
        orbitalRelayTwin.environment,
        orbitalInitialState,
        0n,
      ),
    'maxReachableStates = 0n',
  )

  // Discovered isomorphism must fail closed on unmapped states and unmapped actions
  assertRangeError(
    () => discoveredOrbital.isomorphism!.mapState({ stage_0: '999' }),
    'unmapped source state in mapState',
  )
  assertRangeError(
    () => discoveredOrbital.isomorphism!.invState({ solar_array: 'unknown' }),
    'unmapped target state in invState',
  )
  assertRangeError(
    () => discoveredOrbital.isomorphism!.mapAction('nonexistent_source_action'),
    'unmapped source action in mapAction',
  )
  assertRangeError(
    () => discoveredOrbital.isomorphism!.invAction('nonexistent_target_action'),
    'unmapped target action in invAction',
  )

  return digestLines.join('\n')
}

const firstRunDigest = runVerificationPass()
const firstRunAssertions = assertions
const secondRunDigest = runVerificationPass()
assert(firstRunDigest === secondRunDigest, 'bit-identical deterministic replay across independent runs')

console.log(firstRunDigest)
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=8 (chain_depths={3,4,5}, diamond_branches=2, perturbed_cost=2, tight_budget=1, generic_bfs_cap=64, max_reachable=4096) | regulators=none (exact integer bigint transitions, zero floats, zero PRNGs)',
)
console.log(
  `PASS autonomous-isomorphism | assertions_per_pass=${firstRunAssertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
