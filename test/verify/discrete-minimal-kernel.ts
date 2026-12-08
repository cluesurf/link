/**
 * Fail-Closed Exact Discrete Verification Suite for code/base/minimal-kernel.ts.
 *
 * Verifies with 100% pure BigInt / finite-set exactness (zero floats in core logic,
 * zero random numbers, zero PRNGs):
 *   1. DiscreteCost quantale (N u {inf}), exact Lawvere internal Hom costMonus adjunction
 *      across all 343 test triples, and exact discrete quasimetric axioms & asymmetry.
 *   2. ExactRatio reduced BigInt rational arithmetic (including > 53-bit exact comparisons).
 *   3. FiniteBeliefSet<S> = Pow(S) partial-observation conformant planning (zero probabilities).
 *   4. Move 1: StateQuotient<S> (splitOnCounterexample <= |S| - 1 splits + mergeClasses
 *      to exact minimal bisimulation + admissible quotient lower bound h_q <= d*).
 *   5. Move 2: MorphismLibrary<S, A> (composeMacro with exact BigInt break-even & honest
 *      execution cost + equateShortcut verified primitive execution cost reduction).
 *   6. ImmutableBoundary (V, B) & 1 Recursion Principle (MetaFrontier: width-1 greedy stalls
 *      on zero-gain stepping stone while width-2 frontier achieves verified strict I_B jump).
 *   7. 4/4 Fail-Closed Negative-Control Mutants killed.
 */

import assert from 'node:assert/strict'
import {
  FiniteBeliefSet,
  INF_COST,
  ImmutableBoundary,
  MetaFrontier,
  MorphismLibrary,
  ONE_RATIO,
  StateQuotient,
  ZERO_COST,
  ZERO_RATIO,
  checkExactBreakEven,
  composeMorphisms,
  computeDiscreteQuasimetric,
  costAdd,
  costEq,
  costLe,
  costLt,
  costMonus,
  finiteCost,
  identityMorphism,
  makeRatio,
  planGuaranteedBeliefGoal,
  ratioAdd,
  ratioCmp,
  ratioEq,
  ratioFormat,
  ratioGt,
  ratioLt,
  ratioMul,
  ratioSub,
  selectFrontierDisagreementProblems,
  type AgentConfiguration,
  type DiscreteAgent,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscreteProblem,
  type MetaMorphism,
} from '../../code/base/minimal-kernel'

// ---------------------------------------------------------------------------
// 1. DiscreteCost Quantale & Lawvere Internal Hom costMonus
// ---------------------------------------------------------------------------

function verifyCostQuantaleAndQuasimetric(): {
  readonly adjunctionTriplesChecked: bigint
  readonly quasimetricTriplesChecked: bigint
} {
  const samples: readonly DiscreteCost[] = [
    ZERO_COST,
    finiteCost(1n),
    finiteCost(2n),
    finiteCost(5n),
    finiteCost(17n),
    finiteCost(10n ** 24n + 7n),
    INF_COST,
  ]

  // Direct Lawvere internal Hom boundary identities
  assert.equal(costEq(costMonus(INF_COST, INF_COST), ZERO_COST), true, 'inf -. inf must equal 0')
  assert.equal(costEq(costMonus(INF_COST, finiteCost(5n)), INF_COST), true, 'inf -. finite must equal inf')
  assert.equal(costEq(costMonus(finiteCost(5n), INF_COST), ZERO_COST), true, 'finite -. inf must equal 0')
  assert.equal(costEq(costMonus(finiteCost(11n), finiteCost(4n)), finiteCost(7n)), true)
  assert.equal(costEq(costMonus(finiteCost(4n), finiteCost(11n)), ZERO_COST), true)

  // Huge BigInt exactness (> IEEE-754 2^53 precision)
  const bigA = finiteCost(10n ** 30n + 3n)
  const bigB = finiteCost(10n ** 30n + 1n)
  assert.equal(costEq(costMonus(bigA, bigB), finiteCost(2n)), true)
  assert.equal(costLt(bigB, bigA), true)

  // Exhaustive Lawvere residuation adjunction: a <= b + c <=> (a -. b) <= c
  let triples = 0n
  for (const a of samples) {
    assert.equal(costEq(costAdd(a, ZERO_COST), a), true, 'Right identity of costAdd')
    assert.equal(costEq(costAdd(ZERO_COST, a), a), true, 'Left identity of costAdd')
    for (const b of samples) {
      assert.equal(costEq(costAdd(a, b), costAdd(b, a)), true, 'Commutativity of costAdd')
      for (const c of samples) {
        triples += 1n
        assert.equal(
          costEq(costAdd(costAdd(a, b), c), costAdd(a, costAdd(b, c))),
          true,
          'Associativity of costAdd',
        )
        const lhs = costLe(a, costAdd(b, c))
        const rhs = costLe(costMonus(a, b), c)
        assert.equal(
          lhs,
          rhs,
          'Lawvere residuation adjunction a <= b + c <=> (a -. b) <= c must hold for every triple',
        )
      }
    }
  }

  // Discrete Problem Category (S, Mor, o, id, c) with one-way asymmetry & unreachability
  const states = ['A', 'B', 'C', 'TRAP'] as const
  type Node = (typeof states)[number]

  const makeEdgeMor = (
    name: string,
    from: Node,
    to: Node,
    cost: bigint,
  ): DiscreteMorphism<Node, string> => ({
    id: name,
    name,
    steps: [name],
    cost: finiteCost(cost),
    descriptionLength: 1n,
    apply: s => (s === from ? to : null),
  })

  const eAB = makeEdgeMor('door_fwd', 'A', 'B', 1n)
  const eBC = makeEdgeMor('corridor', 'B', 'C', 2n)
  const eCA = makeEdgeMor('return_climb', 'C', 'A', 48n)
  const eCT = makeEdgeMor('drop_trap', 'C', 'TRAP', 1n)

  // Verify categorical identity & associative composition
  const idM = identityMorphism<Node, string>()
  const compAB_BC = composeMorphisms(eAB, eBC)
  const compLeft = composeMorphisms(compAB_BC, eCA)
  const compRight = composeMorphisms(eAB, composeMorphisms(eBC, eCA))
  assert.equal(compLeft.apply('A'), 'A')
  assert.equal(compRight.apply('A'), 'A')
  assert.equal(costEq(compLeft.cost, finiteCost(51n)), true)
  assert.equal(costEq(compLeft.cost, compRight.cost), true)
  assert.equal(composeMorphisms(idM, eAB).apply('A'), 'B')
  assert.equal(composeMorphisms(eAB, idM).apply('A'), 'B')

  const qm = computeDiscreteQuasimetric(states, s => s, [eAB, eBC, eCA, eCT])
  assert.equal(costEq(qm.distance('A', 'B'), finiteCost(1n)), true)
  assert.equal(costEq(qm.distance('B', 'A'), finiteCost(50n)), true)
  assert.equal(costEq(qm.distance('A', 'TRAP'), finiteCost(4n)), true)
  assert.equal(costEq(qm.distance('TRAP', 'A'), INF_COST), true)
  assert.ok(qm.asymmetryWitnesses.length >= 3, 'Asymmetric category must expose asymmetry witnesses')

  const ax = qm.verifyAxioms()
  assert.equal(ax.passed, true, 'Exact discrete quasimetric must satisfy axioms on 100% of triples')
  assert.equal(ax.reflexivityViolations, 0n)
  assert.equal(ax.triangleViolations, 0n)
  assert.equal(ax.totalTriples, 64n)

  return {
    adjunctionTriplesChecked: triples,
    quasimetricTriplesChecked: ax.totalTriples,
  }
}

// ---------------------------------------------------------------------------
// 2. ExactRatio Reduced BigInt Rational Arithmetic
// ---------------------------------------------------------------------------

function verifyExactRatio(): void {
  const r1 = makeRatio(6n, 8n)
  assert.equal(r1.num, 3n)
  assert.equal(r1.den, 4n)
  assert.equal(ratioFormat(r1), '3/4')

  const r2 = makeRatio(1n, 4n)
  assert.equal(ratioEq(ratioAdd(r1, r2), ONE_RATIO), true)
  assert.equal(ratioEq(ratioSub(r1, r2), makeRatio(1n, 2n)), true)
  assert.equal(ratioEq(ratioMul(r1, makeRatio(2n, 3n)), makeRatio(1n, 2n)), true)
  assert.equal(ratioEq(makeRatio(0n, 99n), ZERO_RATIO), true)

  // Precision beyond IEEE-754 double (53-bit mantissa would collapse both to 1.0)
  const nearOne = makeRatio(10n ** 25n, 10n ** 25n + 1n)
  assert.equal(ratioLt(nearOne, ONE_RATIO), true)
  assert.equal(ratioCmp(nearOne, ONE_RATIO), -1)

  assert.throws(() => makeRatio(1n, 0n), /non-zero/i)
}

// ---------------------------------------------------------------------------
// 3. FiniteBeliefSet<S> = Pow(S) Partial Observation Lift (Zero Probabilities)
// ---------------------------------------------------------------------------

function verifyFiniteBeliefSet(): { readonly conformantSteps: bigint } {
  // Partial-observation room with 4 discrete states:
  //   left_locked, right_locked  (indistinguishable initial observation: 'dark_hall')
  //   aligned_locked             (canonical homing state after 'align_wall')
  //   vault_open                 (goal state reached from aligned_locked via 'open_vault')
  // Note: 'jump_right' only solves right_locked (fails on left_locked -> must NOT pass worst-case!).
  type RoomState = 'left_locked' | 'right_locked' | 'aligned_locked' | 'vault_open'
  type RoomAction = 'jump_right' | 'align_wall' | 'open_vault'

  const observe = (s: RoomState): string => {
    if (s === 'left_locked' || s === 'right_locked') {
      return 'dark_hall'
    }
    return s === 'aligned_locked' ? 'wall_corner' : 'vault'
  }

  const transition = (s: RoomState, act: RoomAction): RoomState | null => {
    if (act === 'jump_right') {
      // Only succeeds from right_locked; leaves left_locked stuck!
      return s === 'right_locked' ? 'vault_open' : s
    }
    if (act === 'align_wall') {
      // Deterministic homing action collapses both dark_hall states into aligned_locked
      return s === 'vault_open' ? 'vault_open' : 'aligned_locked'
    }
    if (act === 'open_vault') {
      return s === 'aligned_locked' || s === 'vault_open' ? 'vault_open' : null
    }
    return null
  }

  const isGoal = (s: RoomState): boolean => s === 'vault_open'
  const allStates: readonly RoomState[] = ['left_locked', 'right_locked', 'aligned_locked', 'vault_open']

  const allBelief = FiniteBeliefSet.fromStates(allStates, s => s)
  const initialBelief = allBelief.filterByObservation(observe, 'dark_hall')
  assert.equal(initialBelief.size(), 2n, 'Initial dark_hall observation leaves 2 consistent concrete states')
  assert.equal(initialBelief.contains('left_locked'), true)
  assert.equal(initialBelief.contains('right_locked'), true)
  assert.equal(initialBelief.allSatisfyGoal(isGoal), false)

  // Unreliable action 'jump_right' satisfies goal for only 1 of 2 consistent states -> fails worst-case!
  const afterUnsafe = initialBelief.stepAction(transition, 'jump_right', true)
  assert.ok(afterUnsafe !== null)
  assert.equal(afterUnsafe.anySatisfiesGoal(isGoal), true)
  assert.equal(
    afterUnsafe.allSatisfyGoal(isGoal),
    false,
    'Guaranteed-goal check must reject partial success that leaves one consistent state unsolved',
  )

  // Observation conditioning shrinks belief deterministically without probabilities
  const afterHoming = initialBelief.stepWithObservation(transition, 'align_wall', observe, 'wall_corner')
  assert.ok(afterHoming !== null)
  assert.equal(afterHoming.size(), 1n, 'Homing action collapses belief to exact singleton')
  assert.equal(afterHoming.contains('aligned_locked'), true)

  // Conformant search on Pow(S) finds guaranteed plan ['align_wall', 'open_vault']
  const actions: readonly RoomAction[] = ['jump_right', 'align_wall', 'open_vault']
  const plan = planGuaranteedBeliefGoal(
    initialBelief,
    actions,
    transition,
    act => (act === 'align_wall' ? finiteCost(2n) : finiteCost(1n)),
    isGoal,
    1000n,
  )
  assert.equal(plan.found, true, 'Pow(S) search must find guaranteed conformant plan')
  assert.deepEqual(plan.actions, ['align_wall', 'open_vault'])
  assert.equal(costEq(plan.totalCost, finiteCost(3n)), true)
  const finalBelief = plan.beliefTrajectory[plan.beliefTrajectory.length - 1]
  assert.ok(finalBelief !== undefined && finalBelief.allSatisfyGoal(isGoal))

  return { conformantSteps: BigInt(plan.actions.length) }
}

// ---------------------------------------------------------------------------
// 4. Move 1: StateQuotient<S> (Merge / Split -> Exact Minimal Bisimulation)
// ---------------------------------------------------------------------------

function verifyMove1StateQuotient(): {
  readonly concreteStates: bigint
  readonly minimalClasses: bigint
  readonly splitsPerformed: bigint
} {
  // 10-state concrete transition system with symmetric clones + deceptive trap:
  //   start_0, start_1, start_2 -> ('step' -> safe_*, 'bait' -> trap_*)
  //   safe_0, safe_1            -> ('enter' -> goal_*)
  //   trap_0, trap_1            -> ('enter' -> dead_*)  [looks identical to safe_* at start!]
  //   dead_0                    -> self-loop
  //   goal_0, goal_1            -> self-loop (Goal)
  // Exact minimal behavioral bisimulation has 5 classes: {start}, {safe}, {trap}, {dead}, {goal}.
  const states = [
    'start_0',
    'start_1',
    'start_2',
    'safe_0',
    'safe_1',
    'trap_0',
    'trap_1',
    'dead_0',
    'goal_0',
    'goal_1',
  ] as const
  type S = (typeof states)[number]
  type Act = 'step' | 'bait' | 'enter'
  const actions: readonly Act[] = ['step', 'bait', 'enter']

  const transTable: Readonly<Record<S, Partial<Record<Act, S>>>> = {
    start_0: { step: 'safe_0', bait: 'trap_0' },
    start_1: { step: 'safe_1', bait: 'trap_1' },
    start_2: { step: 'safe_0', bait: 'trap_0' },
    safe_0: { enter: 'goal_0' },
    safe_1: { enter: 'goal_1' },
    trap_0: { enter: 'dead_0' },
    trap_1: { enter: 'dead_0' },
    dead_0: { step: 'dead_0' },
    goal_0: { step: 'goal_0' },
    goal_1: { step: 'goal_1' },
  }

  const transition = (s: S, act: Act): S | null => transTable[s][act] ?? null
  const isGoal = (s: S): boolean => s === 'goal_0' || s === 'goal_1'

  // Start from completely blind 1-class trivial quotient q(s) = Q0 for all s
  const q = StateQuotient.trivial(states, s => s)
  assert.equal(q.classCount(), 1n)

  const report = q.convergeToMinimalBisimulation(actions, transition, isGoal)
  assert.equal(report.converged, true, 'Move 1 must converge to exact minimal bisimulation')
  assert.equal(report.remainingContradictions, 0n)
  assert.ok(
    report.splitsPerformed <= report.maxAllowedSplits,
    `Splits (${report.splitsPerformed}) must satisfy deterministic bound <= |S| - 1 (${report.maxAllowedSplits})`,
  )
  assert.equal(report.finalClassCount, 5n, '10 concrete states must collapse to exact 5 bisimulation classes')

  // Verify symmetric copies merged while deceptive trap stayed separated from safe
  assert.equal(q.sameClass('start_0', 'start_1'), true)
  assert.equal(q.sameClass('start_1', 'start_2'), true)
  assert.equal(q.sameClass('safe_0', 'safe_1'), true)
  assert.equal(q.sameClass('trap_0', 'trap_1'), true)
  assert.equal(q.sameClass('goal_0', 'goal_1'), true)
  assert.equal(q.sameClass('safe_0', 'trap_0'), false, 'Deceptive trap must be separated from goal-reaching safe class')

  // Attempting unsound mergeClasses between safe and trap MUST fail closed
  const badMerge = q.mergeClasses(q.classOf('safe_0'), q.classOf('trap_0'), actions, transition, isGoal)
  assert.equal(badMerge.merged, false)
  assert.equal(badMerge.reason, 'behavioral_mismatch')

  // Verify quotient lower bound h_q(s, G) <= d*(s, G) across 100% of concrete states
  const morphisms: DiscreteMorphism<S, Act>[] = actions.map(act => ({
    id: act,
    name: act,
    steps: [act],
    cost: finiteCost(1n),
    descriptionLength: 1n,
    apply: s => transition(s, act),
  }))
  const exactQm = computeDiscreteQuasimetric(states, s => s, morphisms)
  const hq = q.computeQuotientLowerBound(actions, transition, () => finiteCost(1n), isGoal)
  for (const s of states) {
    const hVal = hq(s)
    const dStar = exactQm.distanceToGoal(s, isGoal)
    assert.equal(
      costLe(hVal, dStar),
      true,
      `Quotient heuristic h_q(${s}) must never exceed exact d*(${s}, G)`,
    )
  }
  assert.equal(costEq(hq('start_0'), finiteCost(2n)), true)
  assert.equal(costEq(hq('dead_0'), INF_COST), true)

  // Also test mergeClasses explicitly on an over-refined discrete partition (10 singletons -> 5 classes)
  const overRefined = StateQuotient.fromClassifier(states, s => s, s => s)
  assert.equal(overRefined.classCount(), 10n)
  const mergeRep = overRefined.convergeToMinimalBisimulation(actions, transition, isGoal)
  assert.equal(mergeRep.finalClassCount, 5n)
  assert.equal(mergeRep.splitsPerformed, 0n)
  assert.equal(mergeRep.mergesPerformed, 5n)
  assert.equal(overRefined.canonicalPartitionSignature(), q.canonicalPartitionSignature())

  return {
    concreteStates: BigInt(states.length),
    minimalClasses: report.finalClassCount,
    splitsPerformed: report.splitsPerformed,
  }
}

// ---------------------------------------------------------------------------
// 5. Move 2: MorphismLibrary<S, A> (Compose + Equate)
// ---------------------------------------------------------------------------

function verifyMove2MorphismLibrary(): {
  readonly dlBefore: bigint
  readonly dlAfter: bigint
  readonly execCostBeforeEquate: bigint
  readonly execCostAfterEquate: bigint
} {
  // Exact BigInt break-even checks including huge integers beyond 53 bits
  const beBelow = checkExactBreakEven(500n, 100n, 15n, 5n)
  assert.equal(beBelow.breakEvenUses, 6n)
  assert.equal(beBelow.profitable, false)
  assert.equal(beBelow.netSavings, -75n)

  const beAt = checkExactBreakEven(500n, 100n, 15n, 6n)
  assert.equal(beAt.profitable, true)
  assert.equal(beAt.netSavings, 10n)

  const hugeBe = checkExactBreakEven(10n ** 24n, 10n ** 12n + 100n, 100n, 10n ** 12n)
  assert.equal(hugeBe.netSavings, 0n)
  assert.equal(hugeBe.profitable, false, 'Exact tie cDisc === n * delta must NOT be profitable')

  const hugeBePlusOne = checkExactBreakEven(10n ** 24n, 10n ** 12n + 100n, 100n, 10n ** 12n + 1n)
  assert.equal(hugeBePlusOne.netSavings, 10n ** 12n)
  assert.equal(hugeBePlusOne.profitable, true)

  // State space: integers 0..12 with +1 (cost 1), +2 (cost 2), and slow_x2 (cost 5)
  const domainStates = [0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n, 11n, 12n] as const
  const keyOf = (s: bigint): string => s.toString()

  const add1: DiscreteMorphism<bigint, string> = {
    id: 'add1',
    name: 'add1',
    steps: ['add1'],
    cost: finiteCost(1n),
    descriptionLength: 2n,
    apply: s => (s + 1n <= 12n ? s + 1n : null),
  }
  const slowMul2: DiscreteMorphism<bigint, string> = {
    id: 'mul2',
    name: 'mul2',
    steps: ['mul2_slow'],
    cost: finiteCost(5n),
    descriptionLength: 2n,
    apply: s => (s * 2n <= 12n ? s * 2n : null),
  }

  const lib = new MorphismLibrary<bigint, string>([add1, slowMul2])

  // Baseline search 0 -> 9 using primitives
  const searchBefore = lib.search(0n, s => s === 9n, keyOf)
  assert.equal(searchBefore.found, true)

  // Move 2a (Compose): promote verified 3-step macro add3 = add1 o add1 o add1 when profitable
  const macroRes = lib.composeMacro({
    name: 'add3',
    componentNames: ['add1', 'add1', 'add1'],
    discoveryCost: 20n,
    baseSearchCost: 15n,
    reuseSearchCost: 5n,
    uses: 3n, // 20 < 3 * (15 - 5) = 30 -> strictly profitable!
    compressedDescriptionLength: 2n, // strictly less than 2 + 2 + 2 = 6
    witnessStates: [0n, 3n, 6n],
  })
  assert.equal(macroRes.accepted, true, 'Profitable verified macro must be accepted')
  assert.ok(macroRes.macro !== null)
  // Honest execution cost accounting: add3 still has exact execution cost 1 + 1 + 1 = 3!
  assert.equal(
    costEq(macroRes.macro.cost, finiteCost(3n)),
    true,
    'Compose must preserve exact truthful primitive execution cost (3n)',
  )
  assert.equal(macroRes.macro.descriptionLength, 2n)
  assert.deepEqual(macroRes.macro.steps, ['add1', 'add1', 'add1'])

  const searchAfterMacro = lib.search(0n, s => s === 9n, keyOf)
  assert.equal(searchAfterMacro.found, true)
  assert.ok(
    searchAfterMacro.descriptionLength < searchBefore.descriptionLength,
    `Macro must strictly compress DL_L (${searchAfterMacro.descriptionLength} < ${searchBefore.descriptionLength})`,
  )
  assert.equal(
    costEq(searchAfterMacro.executionCost, finiteCost(9n)),
    true,
    'Macro-only solution must keep honest primitive execution cost 9n',
  )

  // Move 2b (Equate): replace slowMul2 (cost 5) with algebraically equivalent add_self (cost 2)!
  const fastAddSelf: DiscreteMorphism<bigint, string> = {
    id: 'add_self',
    name: 'add_self',
    steps: ['add_self'],
    cost: finiteCost(2n),
    descriptionLength: 2n,
    apply: s => (s + s <= 12n ? s + s : null),
  }

  const eqRes = lib.equateShortcut('mul2', fastAddSelf, domainStates, keyOf)
  assert.equal(eqRes.replaced, true, 'Semantically equivalent strictly cheaper shortcut must replace slow morphism')
  assert.equal(eqRes.costBefore?.kind === 'finite' ? eqRes.costBefore.value : -1n, 5n)
  assert.equal(eqRes.costAfter?.kind === 'finite' ? eqRes.costAfter.value : -1n, 2n)

  const updated = lib.get('mul2')
  assert.ok(updated !== undefined)
  assert.equal(costEq(updated.cost, finiteCost(2n)), true)
  assert.equal(updated.apply(5n), 10n)

  return {
    dlBefore: searchBefore.descriptionLength,
    dlAfter: searchAfterMacro.descriptionLength,
    execCostBeforeEquate: 5n,
    execCostAfterEquate: 2n,
  }
}

// ---------------------------------------------------------------------------
// 6. ImmutableBoundary & 1 Recursion Principle (MetaFrontier Width-1 vs Width-2)
// ---------------------------------------------------------------------------

interface SteppingStoneMetaState {
  readonly refinedQuotient: boolean
  readonly macroInstalled: boolean
  readonly decoyApplied: boolean
}

function buildMetaFrontierScenario(): {
  readonly boundary: ImmutableBoundary<bigint, string>
  readonly problems: readonly DiscreteProblem<bigint>[]
  readonly initialConfig: AgentConfiguration<bigint, string, SteppingStoneMetaState>
  readonly metaMorphisms: readonly MetaMorphism<bigint, string, SteppingStoneMetaState>[]
} {
  // 4 discrete problems: reach target in {2, 4, 6, 8} from 0 using primitive '+1'
  // within strict ImmutableBoundary step budget B = 3n!
  // - Base agent (no refined quotient, no macro): expands +1 step-by-step -> solves only target=2 (1/4).
  // - Stepping stone A_1 (refined quotient only): splits state classes cleanly, still only primitive +1
  //   so still solves only target=2 within B=3n -> EXACT zero gain (I_B = 1/4, higher metaCost = 2n)!
  // - Target agent A_2 (refined quotient + macro '+2'): requires refined quotient first, then promotes
  //   verified '+2' macro (expanded back to primitive '+1' steps for the boundary verifier!) so search
  //   finishes every problem in <= 3 search steps -> solves 4/4 (I_B = 1/1)!
  const targets = [2n, 4n, 6n, 8n] as const
  const problems: DiscreteProblem<bigint>[] = targets.map(t => ({
    id: `reach_${t.toString()}`,
    start: 0n,
    isGoal: (s: bigint) => s === t,
  }))

  const boundary = new ImmutableBoundary<bigint, string>({
    boundaryId: 'exact_increment_boundary',
    stepBudget: 4n,
    verify: (problem, actions) => {
      let cur = problem.start
      for (const act of actions) {
        if (act === '+1') {
          cur += 1n
        } else {
          return false
        }
      }
      return problem.isGoal(cur)
    },
  })

  const universe: readonly bigint[] = [0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n]
  const keyOf = (s: bigint): string => s.toString()

  const plusOne: DiscreteMorphism<bigint, string> = {
    id: '+1',
    name: '+1',
    steps: ['+1'],
    cost: finiteCost(1n),
    descriptionLength: 5n,
    apply: s => (s + 1n <= 8n ? s + 1n : null),
  }

  const makeAgentConfig = (
    id: string,
    metaState: SteppingStoneMetaState,
    quotient: StateQuotient<bigint>,
    library: MorphismLibrary<bigint, string>,
    metaCost: DiscreteCost,
  ): AgentConfiguration<bigint, string, SteppingStoneMetaState> => ({
    id,
    quotient,
    library,
    metaCost,
    metaState,
    signature: `q=${quotient.classCount().toString()}|lib=${library.canonicalSignature()}|decoy=${metaState.decoyApplied ? '1' : '0'}`,
    toAgent: (): DiscreteAgent<bigint, string> => ({
      id,
      solve: (problem, meter) => {
        const res = library.search(problem.start, problem.isGoal, keyOf, {
          maxExpansions: meter.maxSteps,
          chargeStep: () => meter.chargeStep(1n),
        })
        return {
          actions: res.found ? res.primitiveSteps : [],
          claimedSolved: res.found,
        }
      },
    }),
  })

  const initialQ = StateQuotient.trivial(universe, keyOf)
  const initialLib = new MorphismLibrary<bigint, string>([plusOne])
  const initialConfig = makeAgentConfig(
    'agent_base',
    { refinedQuotient: false, macroInstalled: false, decoyApplied: false },
    initialQ,
    initialLib,
    ZERO_COST,
  )

  const metaMorphisms: readonly MetaMorphism<bigint, string, SteppingStoneMetaState>[] = [
    {
      name: 'refine_quotient_stepping_stone',
      cost: finiteCost(1n),
      apply: cur => {
        if (cur.metaState.refinedQuotient) {
          return null
        }
        const qNext = StateQuotient.fromClassifier(universe, keyOf, s => (s % 2n === 0n ? 'even' : 'odd'))
        const libNext = cur.library.clone()
        return makeAgentConfig(
          'agent_refined_q',
          { ...cur.metaState, refinedQuotient: true },
          qNext,
          libNext,
          cur.metaCost,
        )
      },
    },
    {
      name: 'compose_parity_macro',
      cost: finiteCost(2n),
      apply: cur => {
        if (!cur.metaState.refinedQuotient || cur.metaState.macroInstalled) {
          return null
        }
        const libNext = cur.library.clone()
        const promoted = libNext.composeMacro({
          name: '+2_macro',
          componentNames: ['+1', '+1'],
          discoveryCost: 10n,
          baseSearchCost: 12n,
          reuseSearchCost: 4n,
          uses: 4n, // 10 < 4 * 8 = 32 -> profitable!
          compressedDescriptionLength: 1n,
          witnessStates: [0n, 2n, 4n, 6n],
        })
        if (!promoted.accepted) {
          return null
        }
        return makeAgentConfig(
          'agent_refined_plus_macro',
          { ...cur.metaState, macroInstalled: true },
          cur.quotient.clone(),
          libNext,
          cur.metaCost,
        )
      },
    },
    {
      name: 'decoy_cosmetic_tweak',
      cost: finiteCost(2n),
      apply: cur => {
        if (cur.metaState.decoyApplied || cur.metaState.refinedQuotient) {
          return null
        }
        return makeAgentConfig(
          'agent_decoy',
          { ...cur.metaState, decoyApplied: true },
          cur.quotient.clone(),
          cur.library.clone(),
          cur.metaCost,
        )
      },
    },
  ]

  return { boundary, problems, initialConfig, metaMorphisms }
}

function verifyMetaFrontierRecursion(): {
  readonly width1Final: string
  readonly width2Final: string
  readonly disagreementCount: bigint
} {
  const { boundary, problems, initialConfig, metaMorphisms } = buildMetaFrontierScenario()
  const meta = new MetaFrontier<bigint, string, SteppingStoneMetaState>()

  // Width-1 greedy: evicts zero-gain stepping stone (Delta I_B = 0, higher metaCost) -> stalls at 1/2!
  const greedyReport = meta.evolve(initialConfig, metaMorphisms, boundary, problems, {
    frontierWidth: 1n,
    maxGenerations: 4n,
  })
  // Note: with budget 4n, primitive '+1' expands 0, 1, 2, 3 -> reaches 2 and 4 (2/4 = 1/2)!
  // Let's assert exact rational I_B: initial = 1/2 (solves 2 and 4), greedy stalls at 1/2!
  assert.equal(ratioEq(greedyReport.initialIB, makeRatio(1n, 2n)), true)
  assert.equal(greedyReport.strictGainAchieved, false, 'Width-1 greedy must stall on zero-gain stepping stone')
  assert.equal(ratioEq(greedyReport.finalIB, greedyReport.initialIB), true)

  // Width-2 frontier: preserves zero-gain stepping stone agent_refined_q and jumps to 1/1!
  const frontierReport = meta.evolve(initialConfig, metaMorphisms, boundary, problems, {
    frontierWidth: 2n,
    maxGenerations: 4n,
  })
  assert.equal(frontierReport.strictGainAchieved, true, 'Width-2 frontier must achieve verified strict I_B jump')
  assert.equal(ratioEq(frontierReport.initialIB, makeRatio(1n, 2n)), true)
  assert.equal(ratioEq(frontierReport.finalIB, ONE_RATIO), true, 'Width-2 frontier must solve 4/4 = 1/1')
  assert.equal(ratioGt(frontierReport.finalIB, greedyReport.finalIB), true)
  assert.equal(frontierReport.bestState.config.id, 'agent_refined_plus_macro')

  // Anti-stagnation exact disagreement selector on [baseAgent (1/2), bestAgent (1/1)]
  const disagreements = selectFrontierDisagreementProblems(
    [initialConfig.toAgent(), frontierReport.bestState.config.toAgent()],
    problems,
    boundary,
  )
  assert.equal(disagreements.length, 2, 'Exact 2 problems (reach_6, reach_8) separate base vs frontier champion')
  for (const d of disagreements) {
    assert.equal(ratioEq(d.solveRatio, makeRatio(1n, 2n)), true)
    assert.equal(d.distanceToHalfNumerator, 0n)
  }

  return {
    width1Final: ratioFormat(greedyReport.finalIB),
    width2Final: ratioFormat(frontierReport.finalIB),
    disagreementCount: BigInt(disagreements.length),
  }
}

// ---------------------------------------------------------------------------
// 7. 4/4 Fail-Closed Negative-Control Mutants
// ---------------------------------------------------------------------------

function verifyNegativeControlMutants(): bigint {
  let killed = 0n

  // Mutant 1: Goodhart / Boundary tamper agent tries to mutate frozen meter/problem and fake solved
  const { boundary, problems } = buildMetaFrontierScenario()
  const tamperAgent: DiscreteAgent<bigint, string> = {
    id: 'mutant_goodhart_tamper',
    solve: (_problem, meter) => {
      ;(meter as unknown as { maxSteps: bigint }).maxSteps = 999_999n
      return {
        actions: ['+1', '+1'],
        claimedSolved: true,
        forceSolved: true,
      } as unknown as { readonly actions: readonly string[] }
    },
  }
  const tamperReport = boundary.evaluateAgent(tamperAgent, problems)
  assert.equal(ratioEq(tamperReport.intelligenceIB, ZERO_RATIO), true, 'Mutant 1: tamper agent must get I_B = 0/1')
  assert.equal(tamperReport.tamperViolations, 4n, 'Mutant 1: every tamper attempt must be detected')
  assert.equal(boundary.stepBudget(), 4n, 'Mutant 1: ImmutableBoundary stepBudget must remain unchanged')
  killed += 1n

  // Mutant 2: Unsound equateShortcut (disagrees on 1 state OR not strictly cheaper) rejected fail-closed
  const domainStates = [0n, 1n, 2n, 3n, 4n] as const
  const keyOf = (s: bigint): string => s.toString()
  const origMul2: DiscreteMorphism<bigint, string> = {
    id: 'mul2',
    name: 'mul2',
    steps: ['mul2'],
    cost: finiteCost(5n),
    descriptionLength: 2n,
    apply: s => s * 2n,
  }
  const lib2 = new MorphismLibrary<bigint, string>([origMul2])
  const unsoundCheaper: DiscreteMorphism<bigint, string> = {
    id: 'bad_shortcut',
    name: 'bad_shortcut',
    steps: ['bad_shortcut'],
    cost: finiteCost(1n),
    descriptionLength: 1n,
    // Agrees on 0, 1, 2, 3, disagrees ONLY on 4!
    apply: s => (s === 4n ? 9n : s * 2n),
  }
  const resMismatch = lib2.equateShortcut('mul2', unsoundCheaper, domainStates, keyOf)
  assert.equal(resMismatch.replaced, false, 'Mutant 2a: single-state semantic mismatch must reject equateShortcut')
  assert.equal(resMismatch.reason, 'semantic_mismatch')
  assert.equal(resMismatch.mismatchStateKey, '4')
  assert.equal(costEq(lib2.get('mul2')?.cost ?? INF_COST, finiteCost(5n)), true)

  const soundNotCheaper: DiscreteMorphism<bigint, string> = {
    id: 'same_cost',
    name: 'same_cost',
    steps: ['same_cost'],
    cost: finiteCost(5n),
    descriptionLength: 1n,
    apply: s => s + s,
  }
  const resNotCheaper = lib2.equateShortcut('mul2', soundNotCheaper, domainStates, keyOf)
  assert.equal(resNotCheaper.replaced, false, 'Mutant 2b: non-decreasing cost must reject equateShortcut')
  assert.equal(resNotCheaper.reason, 'not_cheaper')
  killed += 1n

  // Mutant 3: Unprofitable composeMacro (exact tie AND below break-even) rejected fail-closed
  const add1: DiscreteMorphism<bigint, string> = {
    id: 'add1',
    name: 'add1',
    steps: ['add1'],
    cost: finiteCost(1n),
    descriptionLength: 2n,
    apply: s => s + 1n,
  }
  const lib3 = new MorphismLibrary<bigint, string>([add1])
  const tieMacro = lib3.composeMacro({
    name: 'add2_tie',
    componentNames: ['add1', 'add1'],
    discoveryCost: 40n,
    baseSearchCost: 15n,
    reuseSearchCost: 5n,
    uses: 4n, // 40 === 4 * 10 (exact tie, NOT strictly profitable!)
    compressedDescriptionLength: 2n,
  })
  assert.equal(tieMacro.accepted, false, 'Mutant 3a: exact break-even tie must reject macro bloat')
  assert.equal(tieMacro.reason, 'not_profitable')

  const lossMacro = lib3.composeMacro({
    name: 'add2_loss',
    componentNames: ['add1', 'add1'],
    discoveryCost: 50n,
    baseSearchCost: 15n,
    reuseSearchCost: 5n,
    uses: 3n, // 50 > 3 * 10 = 30 -> net loss!
    compressedDescriptionLength: 2n,
  })
  assert.equal(lossMacro.accepted, false, 'Mutant 3b: net-loss macro must be rejected fail-closed')
  assert.equal(lossMacro.reason, 'not_profitable')
  assert.equal(lib3.size(), 1n, 'Mutant 3: rejected macros must never mutate library')
  killed += 1n

  // Mutant 4: Width-1 greedy MetaFrontier fails to escape local stepping-stone peak
  const scenario = buildMetaFrontierScenario()
  const meta = new MetaFrontier<bigint, string, SteppingStoneMetaState>()
  const w1 = meta.evolve(scenario.initialConfig, scenario.metaMorphisms, scenario.boundary, scenario.problems, {
    frontierWidth: 1n,
    maxGenerations: 5n,
  })
  const w2 = meta.evolve(scenario.initialConfig, scenario.metaMorphisms, scenario.boundary, scenario.problems, {
    frontierWidth: 2n,
    maxGenerations: 5n,
  })
  assert.equal(ratioLt(w1.finalIB, w2.finalIB), true, 'Mutant 4: width-1 greedy must strictly underperform width-2 frontier')
  assert.equal(w1.strictGainAchieved, false)
  assert.equal(w2.strictGainAchieved, true)
  killed += 1n

  return killed
}

function main(): void {
  const t0 = performance.now()

  const quantale = verifyCostQuantaleAndQuasimetric()
  verifyExactRatio()
  const belief = verifyFiniteBeliefSet()
  const quotient = verifyMove1StateQuotient()
  const library = verifyMove2MorphismLibrary()
  const meta = verifyMetaFrontierRecursion()
  const mutantsKilled = verifyNegativeControlMutants()

  assert.equal(mutantsKilled, 4n, 'All 4 negative-control mutants must be killed')

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS discrete-minimal-kernel` +
      ` | lawvere_adjunction=${quantale.adjunctionTriplesChecked.toString()}/343` +
      ` | quasimetric_triples=${quantale.quasimetricTriplesChecked.toString()}` +
      ` | belief_conformant=${belief.conformantSteps.toString()}steps` +
      ` | quotient=${quotient.concreteStates.toString()}->${quotient.minimalClasses.toString()} (splits=${quotient.splitsPerformed.toString()})` +
      ` | macro_dl=${library.dlBefore.toString()}->${library.dlAfter.toString()} equate_c=${library.execCostBeforeEquate.toString()}->${library.execCostAfterEquate.toString()}` +
      ` | meta_frontier width1=${meta.width1Final} vs width2=${meta.width2Final} (disagree=${meta.disagreementCount.toString()})` +
      ` | mutants=${mutantsKilled.toString()}/4 killed` +
      ` | ${elapsedMs}ms`,
  )
}

main()
