/**
 * Fail-Closed Exact Discrete Verification Suite for code/base/minimal-kernel.ts.
 *
 * Verifies with 100% pure BigInt / finite-set exactness (zero floats in core logic,
 * zero random numbers, zero PRNGs):
 *   1. DiscreteCost quantale (N u {inf}), exact Lawvere internal Hom costMonus adjunction
 *      across all 343 test triples, and exact discrete quasimetric axioms & asymmetry.
 *   2. ExactRatio reduced BigInt rational arithmetic (including > 53-bit exact comparisons).
 *   3. CyclicCoordQuasimetric (k = 1 integer coordinate for C_n) + [N][K] TropicalLandmarkQuasimetric.
 *   4. FiniteBeliefSet<S> = Pow(S) conformant planning + Single-Bit-Flip Noisy Sensor Test
 *      (Pow(S) collapses to empty vs Spohn RankedBelief recovers true trajectory)
 *      + Two-Curtain Active Sensing (open-loop fails vs ContingentPolicyTree solves 100%).
 *   5. Move 1: StateQuotient<S> coinductive Hopcroft bisimulation (10->5 + 4-state paired
 *      2-cycle 4->2 + edge-cost w(s,a) preservation + admissible quotient bound h_q <= d*).
 *   6. Zero-Catalog Relational, XOR & Temporal-Latch CEGAR over P_DSL (zero predicateCatalog).
 *   7. Move 2: MorphismLibrary<S, A> (exact BigInt break-even + bloat tax, 2-competitive
 *      OnlineSkiRentalAmortizer, Kraft inequality auto-reallocation, unit-pure searchByExecCost
 *      vs searchByDescriptionLength, Certified vs 15-state Probe-Collision Refutable Equate).
 *   8. ImmutableBoundary (deep Map/Set snapshot immutability, unbypassable BigInt fuel meter
 *      proxy, T = 500 n_eval = 50 Adaptive Holdout Attack vs 1-bit Blum-Hardt Ladder).
 *   9. Genuine Quotient-Coupled MetaFrontier Recursion (width-1 stalls vs width-2 jumps).
 *  10. LexParetoCost + Viability-Kernel Admissibility Gate (cliff-edge & burning room)
 *      + Matching Pennies Determinism Minimax Obstruction + Fail-Closed Negative-Control Mutants.
 */

import assert from 'node:assert/strict'
import { createHash } from 'node:crypto'
import {
  CyclicCoordQuasimetric,
  FiniteBeliefSet,
  INF_COST,
  ImmutableBoundary,
  KRAFT_DENOM,
  MetaFrontier,
  MorphismLibrary,
  ONE_RATIO,
  OnlineSkiRentalAmortizer,
  RankedBelief,
  StateQuotient,
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  ZERO_RATIO,
  checkExactBreakEven,
  composeMorphisms,
  computeDiscreteQuasimetric,
  computeViabilityKernel,
  costAdd,
  costEq,
  costLe,
  costLt,
  costMonus,
  deepImmutableSnapshot,
  evaluatePredicateAst,
  executeContingentPolicy,
  finiteCost,
  identityMorphism,
  lexParetoDominates,
  makeLexParetoCost,
  makeRatio,
  planContingentPolicy,
  planGuaranteedBeliefGoal,
  ratioAdd,
  ratioCmp,
  ratioEq,
  ratioFormat,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMul,
  ratioSub,
  selectFrontierDisagreementProblems,
  synthesizeCompositionalPredicate,
  type AgentConfiguration,
  type DiscreteAgent,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscreteProblem,
  type MetaMorphism,
  type ObservableEventTrace,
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

  assert.equal(costEq(costMonus(INF_COST, INF_COST), ZERO_COST), true)
  assert.equal(costEq(costMonus(INF_COST, finiteCost(5n)), INF_COST), true)
  assert.equal(costEq(costMonus(finiteCost(5n), INF_COST), ZERO_COST), true)
  assert.equal(costEq(costMonus(finiteCost(11n), finiteCost(4n)), finiteCost(7n)), true)
  assert.equal(costEq(costMonus(finiteCost(4n), finiteCost(11n)), ZERO_COST), true)

  const bigA = finiteCost(10n ** 30n + 3n)
  const bigB = finiteCost(10n ** 30n + 1n)
  assert.equal(costEq(costMonus(bigA, bigB), finiteCost(2n)), true)
  assert.equal(costLt(bigB, bigA), true)

  let triples = 0n
  for (const a of samples) {
    assert.equal(costEq(costAdd(a, ZERO_COST), a), true)
    assert.equal(costEq(costAdd(ZERO_COST, a), a), true)
    for (const b of samples) {
      assert.equal(costEq(costAdd(a, b), costAdd(b, a)), true)
      for (const c of samples) {
        triples += 1n
        assert.equal(costEq(costAdd(costAdd(a, b), c), costAdd(a, costAdd(b, c))), true)
        assert.equal(costLe(a, costAdd(b, c)), costLe(costMonus(a, b), c))
      }
    }
  }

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

  const idM = identityMorphism<Node, string>()
  const compLeft = composeMorphisms(composeMorphisms(eAB, eBC), eCA)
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
  assert.ok(qm.asymmetryWitnesses.length >= 3)

  const ax = qm.verifyAxioms()
  assert.equal(ax.passed, true)
  assert.equal(ax.totalTriples, 64n)

  // Verify CyclicCoordQuasimetric solves directed cycle C_12 in k = 1 integer coordinate
  const cycleCoords = new Map<string, bigint>()
  const cycleKeys: string[] = []
  const cycleEdges: { readonly from: string; readonly to: string; readonly cost: DiscreteCost }[] = []
  for (let i = 0; i < 12; i += 1) {
    const k = `c${i}`
    cycleKeys.push(k)
    cycleCoords.set(k, BigInt(i))
    cycleEdges.push({ from: k, to: `c${(i + 1) % 12}`, cost: finiteCost(1n) })
  }
  const cyclic = new CyclicCoordQuasimetric(12n, cycleCoords)
  assert.equal(cyclic.coordinateCount(), 1n)
  assert.equal(costEq(cyclic.distanceByKey('c2', 'c5'), finiteCost(3n)), true)
  assert.equal(costEq(cyclic.distanceByKey('c5', 'c2'), finiteCost(9n)), true)
  assert.equal(cyclic.verifyAxioms().passed, true)

  // Verify forward/reverse [N][K] TropicalLandmarkQuasimetric admissibility
  const landmarks = TropicalLandmarkQuasimetric.fromAdjacency(
    cycleKeys,
    cycleEdges,
    ['c0', 'c6'],
    [cyclic],
  )
  assert.equal(landmarks.forwardTable.length, 12)
  assert.equal(landmarks.forwardTable[0]?.length, 2)
  assert.equal(costEq(landmarks.lowerBound('c10', 'c3'), finiteCost(5n)), true)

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

  const nearOne = makeRatio(10n ** 25n, 10n ** 25n + 1n)
  assert.equal(ratioLt(nearOne, ONE_RATIO), true)
  assert.equal(ratioCmp(nearOne, ONE_RATIO), -1)

  assert.throws(() => makeRatio(1n, 0n), /non-zero/i)
}

// ---------------------------------------------------------------------------
// 3. Pow(S), Single-Bit-Flip RankedBelief (Test 5) & Two-Curtain Active Sensing (Test 8)
// ---------------------------------------------------------------------------

function verifyBeliefNoiseAndActiveSensing(): {
  readonly conformantSteps: bigint
  readonly twoCurtainCost: bigint
} {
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
      return s === 'right_locked' ? 'vault_open' : s
    }
    if (act === 'align_wall') {
      return s === 'vault_open' ? 'vault_open' : 'aligned_locked'
    }
    if (act === 'open_vault') {
      return s === 'aligned_locked' || s === 'vault_open' ? 'vault_open' : null
    }
    return null
  }
  const isGoal = (s: RoomState): boolean => s === 'vault_open'
  const allStates: readonly RoomState[] = ['left_locked', 'right_locked', 'aligned_locked', 'vault_open']
  const initialBelief = FiniteBeliefSet.fromStates(allStates, s => s).filterByObservation(
    observe,
    'dark_hall',
  )
  assert.equal(initialBelief.size(), 2n)
  const plan = planGuaranteedBeliefGoal(
    initialBelief,
    ['jump_right', 'align_wall', 'open_vault'] as const,
    transition,
    act => (act === 'align_wall' ? finiteCost(2n) : finiteCost(1n)),
    isGoal,
    1000n,
  )
  assert.equal(plan.found, true)
  assert.deepEqual(plan.actions, ['align_wall', 'open_vault'])
  assert.equal(costEq(plan.totalCost, finiteCost(3n)), true)

  // Falsification Test 5: Single-Bit-Flip Noisy Sensor Test
  // 6 corridor states 0..5, each emitting a 3-bit observation codeword with Hamming distance >= 2
  const codewords: readonly bigint[] = [0b000n, 0b011n, 0b101n, 0b110n, 0b111n, 0b001n]
  const corridorStates: readonly number[] = [0, 1, 2, 3, 4, 5]
  const keyCorridor = (s: number): string => `pos_${s}`
  const hamming3 = (a: bigint, b: bigint): bigint => {
    let x = a ^ b
    let bits = 0n
    while (x > 0n) {
      bits += x & 1n
      x >>= 1n
    }
    return bits
  }
  const stepCorridor = (s: number, act: 'fwd'): number => (act === 'fwd' && s < 5 ? s + 1 : s)
  const cleanObs = (s: number): bigint => codewords[s] ?? 0n

  // True trajectory: 0 -> 1 -> 2 -> 3, with a single bit flip on step 3 (state 3 code 0b110 flipped to 0b010!)
  let powBelief: FiniteBeliefSet<number> | null = FiniteBeliefSet.fromStates(
    corridorStates,
    keyCorridor,
  ).filterByObservation(cleanObs, cleanObs(0))
  let ranked: RankedBelief<number> = RankedBelief.fromUniformStates(
    corridorStates,
    keyCorridor,
  ).filterWithObservationCost(cleanObs(0), (s, obs) => finiteCost(hamming3(cleanObs(s), obs))).belief

  const observations: readonly bigint[] = [
    cleanObs(1),
    cleanObs(2),
    cleanObs(3) ^ 0b100n, // Single flipped sensor bit at step 3!
    cleanObs(4),
  ]

  let sawAnomalySpike = false
  for (let t = 0; t < observations.length; t += 1) {
    const obs = observations[t]!
    if (powBelief !== null && !powBelief.isEmpty()) {
      powBelief = powBelief.stepWithObservation(stepCorridor, 'fwd', cleanObs, obs)
    }
    const upd = ranked.stepWithDiscrepancy<'fwd', bigint>(
      'fwd',
      (s, a) => [{ next: stepCorridor(s, a), transCost: ZERO_COST }],
      obs,
      (s, o) => finiteCost(hamming3(cleanObs(s), o)),
    )
    if (t === 2 && costEq(upd.anomalySpike, finiteCost(1n))) {
      sawAnomalySpike = true
    }
    ranked = upd.belief
  }

  assert.equal(
    powBelief === null || powBelief.isEmpty(),
    true,
    'Test 5: Exact Pow(S) must collapse to empty on 1 flipped sensor bit',
  )
  assert.equal(sawAnomalySpike, true, 'Test 5: RankedBelief must surface exact anomalySpike = 1n')
  assert.equal(ranked.isEmpty(), false, 'Test 5: RankedBelief must survive 1 flipped sensor bit')
  assert.deepEqual(
    ranked.mostPlausibleStates(),
    [4],
    'Test 5: RankedBelief must recover exact true state 4 at rank 0 after noisy bit flip',
  )

  // Falsification Test 8: Two-Curtain Active Sensing (Open-Loop Fails vs ContingentPolicyTree Solves)
  interface CurtainState {
    readonly prize: 'left' | 'right'
    readonly peeked: boolean
    readonly outcome: 'playing' | 'won' | 'lost'
  }
  type CurtainAction = 'peek' | 'grab_left' | 'grab_right'
  const curtainKey = (s: CurtainState): string => `${s.prize}:${s.peeked ? 1 : 0}:${s.outcome}`
  const curtainStep = (s: CurtainState, a: CurtainAction): CurtainState | null => {
    if (s.outcome !== 'playing') {
      return s
    }
    if (a === 'peek') {
      return { ...s, peeked: true }
    }
    if (a === 'grab_left') {
      return { ...s, outcome: s.prize === 'left' ? 'won' : 'lost' }
    }
    return { ...s, outcome: s.prize === 'right' ? 'won' : 'lost' }
  }
  const curtainObs = (s: CurtainState): string => {
    if (s.outcome !== 'playing') {
      return s.outcome
    }
    return s.peeked ? `saw_${s.prize}` : 'closed_curtains'
  }
  const curtainGoal = (s: CurtainState): boolean => s.outcome === 'won'
  const curtainInitStates: readonly CurtainState[] = [
    { prize: 'left', peeked: false, outcome: 'playing' },
    { prize: 'right', peeked: false, outcome: 'playing' },
  ]
  const curtainPow = FiniteBeliefSet.fromStates(curtainInitStates, curtainKey)
  const openLoopPlan = planGuaranteedBeliefGoal(
    curtainPow,
    ['peek', 'grab_left', 'grab_right'] as const,
    curtainStep,
    () => finiteCost(1n),
    curtainGoal,
    500n,
  )
  assert.equal(
    openLoopPlan.found,
    false,
    'Test 8: Linear open-loop Pow(S) planning must fail (d* = inf) on Two-Curtain active sensing',
  )

  const contingentPlan = planContingentPolicy<CurtainState, CurtainAction, string>({
    initialBelief: RankedBelief.fromUniformStates(curtainInitStates, curtainKey),
    actions: ['peek', 'grab_left', 'grab_right'],
    transitions: (s, a) => {
      const nxt = curtainStep(s, a)
      return nxt === null ? [] : [{ next: nxt, transCost: ZERO_COST }]
    },
    actionCost: () => finiteCost(1n),
    candidateObservations: b => [...new Set(b.states().map(curtainObs))],
    obsKey: o => o,
    obsCost: (s, o) => (curtainObs(s) === o ? ZERO_COST : INF_COST),
    isGoal: curtainGoal,
    plausibilityCut: ZERO_COST,
    maxDepth: 4n,
  })
  assert.equal(contingentPlan.found, true, 'Test 8: ContingentPolicyTree must solve Two-Curtain')
  const policyTree = contingentPlan.policy
  if (policyTree === null || policyTree.kind !== 'branch') {
    throw new Error('Test 8: ContingentPolicyTree must return a branching policy')
  }
  assert.equal(policyTree.action, 'peek')
  assert.equal(costEq(contingentPlan.worstCaseCost, finiteCost(2n)), true)

  for (const initState of curtainInitStates) {
    const exec: {
      readonly solved: boolean
      readonly finalState: CurtainState
      readonly actionsTaken: readonly CurtainAction[]
      readonly totalCost: DiscreteCost
    } = executeContingentPolicy<CurtainState, CurtainAction, string>(
      policyTree,
      initState,
      curtainStep,
      curtainObs,
      o => o,
      () => finiteCost(1n),
      curtainGoal,
    )
    assert.equal(exec.solved, true, `Test 8: policy must solve hidden prize=${initState.prize}`)
    assert.equal(costEq(exec.totalCost, finiteCost(2n)), true)
  }

  return {
    conformantSteps: BigInt(plan.actions.length),
    twoCurtainCost: contingentPlan.worstCaseCost.kind === 'finite' ? contingentPlan.worstCaseCost.value : -1n,
  }
}

// ---------------------------------------------------------------------------
// 4. Move 1: Coinductive Hopcroft Bisimulation + Paired 2-Cycle Test (Test 2)
// ---------------------------------------------------------------------------

function verifyMove1CoinductiveBisimulation(): {
  readonly concreteStates: bigint
  readonly minimalClasses: bigint
  readonly splitsPerformed: bigint
} {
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

  const q = StateQuotient.trivial(states, s => s)
  const report = q.convergeToMinimalBisimulation(actions, transition, isGoal)
  assert.equal(report.converged, true)
  assert.equal(report.finalClassCount, 5n)
  assert.equal(q.sameClass('safe_0', 'trap_0'), false)

  const overRefined = StateQuotient.fromClassifier(states, s => s, s => s)
  const mergeRep = overRefined.convergeToMinimalBisimulation(actions, transition, isGoal)
  assert.equal(mergeRep.finalClassCount, 5n)
  assert.equal(mergeRep.splitsPerformed, 0n)
  assert.equal(mergeRep.mergesPerformed, 5n)
  assert.equal(overRefined.canonicalPartitionSignature(), q.canonicalPartitionSignature())

  // Falsification Test 2: Coinductive 4-State Paired 2-Cycle Bisimulation (Chair 2 CRITICAL-2)
  // s1 <-> s2, s3 <-> s4, G = {s1, s3}, starting from 4 singleton classes!
  const cycleStates = ['s1', 's2', 's3', 's4'] as const
  type CS = (typeof cycleStates)[number]
  const cycleNext: Readonly<Record<CS, CS>> = { s1: 's2', s2: 's1', s3: 's4', s4: 's3' }
  const q2Cycle = StateQuotient.fromClassifier(cycleStates, s => s, s => s)
  assert.equal(q2Cycle.classCount(), 4n)
  const rep2Cycle = q2Cycle.convergeToMinimalBisimulation(
    ['toggle'] as const,
    s => cycleNext[s],
    s => s === 's1' || s === 's3',
  )
  assert.equal(rep2Cycle.converged, true)
  assert.equal(
    rep2Cycle.finalClassCount,
    2n,
    'Test 2: Coinductive Hopcroft refinement must collapse paired 2-cycles from 4 singletons to 2 classes',
  )
  assert.equal(q2Cycle.sameClass('s1', 's3'), true)
  assert.equal(q2Cycle.sameClass('s2', 's4'), true)
  assert.equal(q2Cycle.sameClass('s1', 's2'), false)

  // Edge-cost w(s, a) preservation test (Definition 3.1): same target, different cost -> must NOT merge!
  const qCost = StateQuotient.trivial(cycleStates, s => s)
  const repCost = qCost.convergeToMinimalBisimulation(
    ['toggle'] as const,
    s => cycleNext[s],
    s => s === 's1' || s === 's3',
    s => (s === 's1' || s === 's2' ? finiteCost(1n) : finiteCost(9n)),
  )
  assert.equal(
    repCost.finalClassCount,
    4n,
    'Edge-cost-aware bisimulation must keep cycles with different edge costs distinct',
  )

  // Repeated call termination check (verifies cumulative splitsCount bug is fixed!)
  const repRepeat = q.convergeToMinimalBisimulation(actions, transition, isGoal)
  assert.equal(repRepeat.converged, true)
  assert.equal(repRepeat.finalClassCount, 5n)

  // Verify admissible lower bound h_q(s, G) <= d*(s, G)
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
    assert.equal(costLe(hq(s), exactQm.distanceToGoal(s, isGoal)), true)
  }

  return {
    concreteStates: BigInt(states.length),
    minimalClasses: report.finalClassCount,
    splitsPerformed: report.splitsPerformed,
  }
}

// ---------------------------------------------------------------------------
// 5. Falsification Test 3: Zero-Catalog Relational, XOR & Temporal-Latch CEGAR over P_DSL
// ---------------------------------------------------------------------------

function verifyZeroCatalogCompositionalCegar(): void {
  // 3a: Relational comparator ch[0] == ch[1] (no unary ch[i] == const can separate!)
  const relPos: ObservableEventTrace[] = [
    { channels: [1n, 1n, 9n] },
    { channels: [2n, 2n, 8n] },
    { channels: [3n, 3n, 7n] },
  ]
  const relNeg: ObservableEventTrace[] = [
    { channels: [1n, 2n, 9n] },
    { channels: [2n, 3n, 8n] },
    { channels: [3n, 1n, 7n] },
  ]
  const relSynth = synthesizeCompositionalPredicate(relPos, relNeg)
  assert.equal(relSynth.found, true, 'Test 3a: P_DSL must synthesize relational ch[0] == ch[1] with zero catalog')
  assert.ok(relSynth.predicate !== null)
  assert.equal(relPos.every(o => evaluatePredicateAst(relSynth.predicate!, o)), true)
  assert.equal(relNeg.every(o => !evaluatePredicateAst(relSynth.predicate!, o)), true)

  // 3b: XOR predicate (ch[0] ^ ch[1]) == 1n (single-channel CEGAR deadlocks!)
  const xorPos: ObservableEventTrace[] = [
    { channels: [0n, 1n] },
    { channels: [1n, 0n] },
    { channels: [2n, 3n] },
    { channels: [3n, 2n] },
  ]
  const xorNeg: ObservableEventTrace[] = [
    { channels: [0n, 0n] },
    { channels: [1n, 1n] },
    { channels: [2n, 2n] },
    { channels: [3n, 3n] },
  ]
  const xorSynth = synthesizeCompositionalPredicate(xorPos, xorNeg)
  assert.equal(xorSynth.found, true, 'Test 3b: P_DSL must synthesize XOR predicate (ch[0] ^ ch[1]) == 1')
  assert.ok(xorSynth.predicate !== null)
  assert.equal(xorPos.every(o => evaluatePredicateAst(xorSynth.predicate!, o)), true)
  assert.equal(xorNeg.every(o => !evaluatePredicateAst(xorSynth.predicate!, o)), true)

  // 3c: Bounded temporal latch inferring hidden key state purely from observable action-observation history
  const latchPos: ObservableEventTrace[] = [
    {
      channels: [4n], // currently at door room 4 (identical raw channel!)
      history: [
        { action: 'move', channels: [2n] },
        { action: 'pickup', channels: [2n] },
        { action: 'move', channels: [4n] },
      ],
    },
  ]
  const latchNeg: ObservableEventTrace[] = [
    {
      channels: [4n], // identical current raw channel [4n], visited room 2 but never executed pickup!
      history: [
        { action: 'move', channels: [2n] },
        { action: 'move', channels: [4n] },
      ],
    },
  ]
  const latchSynth = synthesizeCompositionalPredicate(latchPos, latchNeg)
  assert.equal(
    latchSynth.found,
    true,
    'Test 3c: P_DSL must synthesize temporal_latch from observable history without hidden-state peeking',
  )
  assert.ok(latchSynth.predicate !== null && latchSynth.predicate.kind === 'temporal_latch')
  assert.equal(evaluatePredicateAst(latchSynth.predicate, latchPos[0]!), true)
  assert.equal(evaluatePredicateAst(latchSynth.predicate, latchNeg[0]!), false)
}

// ---------------------------------------------------------------------------
// 6. Move 2: Ski-Rental (Test 6), Kraft + Units (Test 7) & 15-State Probe-Collision (Test 4)
// ---------------------------------------------------------------------------

function verifyMove2MorphismLibraryAndFalsificationTests(): {
  readonly dlBefore: bigint
  readonly dlAfter: bigint
  readonly execCostBeforeEquate: bigint
  readonly execCostAfterEquate: bigint
} {
  // Exact BigInt break-even + corpus bloat tax check
  const beBelow = checkExactBreakEven(500n, 100n, 15n, 5n)
  assert.equal(beBelow.profitable, false)
  const beAt = checkExactBreakEven(500n, 100n, 15n, 6n)
  assert.equal(beAt.profitable, true)
  // With bloat tax: 6 * 85 = 510 > 500, but 20 non-uses * 2 bloat tax = 40 -> 500 + 40 = 540 >= 510 -> NOT profitable!
  const beWithBloat = checkExactBreakEven(500n, 100n, 15n, 6n, 20n, 2n)
  assert.equal(beWithBloat.profitable, false, 'Corpus bloat tax (N - n) * deltaBloat must block net-loss macros')

  // Falsification Test 6: Deterministic 2-Competitive Online Ski-Rental across ALL horizons n = 1..2n*
  const discCost = 25n
  const savePerUse = 4n
  const nStar = 7n // ceil(25 / 4) = 7
  const twoRatio = makeRatio(2n, 1n)
  for (let horizon = 1n; horizon <= 2n * nStar + 4n; horizon += 1n) {
    const amortizer = new OnlineSkiRentalAmortizer(discCost, savePerUse)
    let st = amortizer.status()
    for (let t = 1n; t <= horizon; t += 1n) {
      st = amortizer.observeTask(true)
    }
    assert.equal(
      ratioLe(st.competitiveRatio, twoRatio),
      true,
      `Test 6: Ski-Rental competitive ratio at n=${horizon.toString()} (${ratioFormat(st.competitiveRatio)}) must be <= 2/1`,
    )
    if (horizon < nStar) {
      assert.equal(st.promoted, false)
      assert.equal(ratioEq(st.competitiveRatio, ONE_RATIO), true)
    } else {
      assert.equal(st.promoted, true)
    }
  }

  // Falsification Test 7: Kraft Inequality & Unit-Consistency Gate (Zero DL_L + h_q Mixing)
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
  const searchBefore = lib.searchByDescriptionLength(0n, s => s === 9n, keyOf)
  assert.equal(searchBefore.found, true)

  const macroRes = lib.composeMacro({
    name: 'add3',
    componentNames: ['add1', 'add1', 'add1'],
    discoveryCost: 20n,
    baseSearchCost: 15n,
    reuseSearchCost: 5n,
    uses: 3n,
    compressedDescriptionLength: 2n,
    witnessStates: [0n, 3n, 6n],
  })
  assert.equal(macroRes.accepted, true)
  assert.equal(lib.verifyKraftInequality().valid, true)
  assert.ok(lib.verifyKraftInequality().scaledSum <= KRAFT_DENOM)

  const searchAfterMacro = lib.searchByDescriptionLength(0n, s => s === 9n, keyOf)
  assert.equal(searchAfterMacro.found, true)
  assert.ok(searchAfterMacro.descriptionLength < searchBefore.descriptionLength)
  assert.equal(costEq(searchAfterMacro.executionCost, finiteCost(9n)), true)

  // Stress Kraft auto-reallocation: push 6 generators all claiming dl = 1n -> must stay Kraft-valid!
  const kraftStressLib = new MorphismLibrary<bigint, string>([])
  for (let i = 0; i < 6; i += 1) {
    kraftStressLib.addGenerator({
      id: `g${i}`,
      name: `g${i}`,
      steps: [`g${i}`],
      cost: finiteCost(1n),
      descriptionLength: 1n,
      apply: s => s + BigInt(i + 1),
    })
    const kRep = kraftStressLib.verifyKraftInequality()
    assert.equal(kRep.valid, true, `Test 7: Kraft inequality must hold after adding g${i}`)
    assert.equal(ratioLe(kRep.exactSum, ONE_RATIO), true)
    assert.ok(kRep.scaledSum <= KRAFT_DENOM)
  }

  // Unit-consistency test: high-DL cheap-exec path (exec=2, dl=10) vs low-DL expensive-exec path (exec=20, dl=2)
  const unitLib = new MorphismLibrary<bigint, string>([
    {
      id: 'cheap_exec_verbose',
      name: 'cheap_exec_verbose',
      steps: ['cheap'],
      cost: finiteCost(2n),
      descriptionLength: 10n,
      apply: s => (s === 0n ? 1n : null),
    },
    {
      id: 'expensive_exec_short',
      name: 'expensive_exec_short',
      steps: ['expensive'],
      cost: finiteCost(20n),
      descriptionLength: 2n,
      apply: s => (s === 0n ? 1n : null),
    },
  ])
  const execSearch = unitLib.searchByExecCost(0n, s => s === 1n, keyOf, {
    heuristic: s => (s === 1n ? ZERO_COST : finiteCost(1n)),
  })
  const dlSearch = unitLib.searchByDescriptionLength(0n, s => s === 1n, keyOf)
  assert.equal(costEq(execSearch.executionCost, finiteCost(2n)), true, 'Test 7: searchByExecCost must minimize execCost')
  assert.equal(dlSearch.descriptionLength, 2n, 'Test 7: searchByDescriptionLength must minimize DL_L')
  assert.equal(costEq(dlSearch.executionCost, finiteCost(20n)), true)

  // Certified Equate on exact finite domain
  const fastAddSelf: DiscreteMorphism<bigint, string> = {
    id: 'add_self',
    name: 'add_self',
    steps: ['add_self'],
    cost: finiteCost(2n),
    descriptionLength: 2n,
    apply: s => (s + s <= 12n ? s + s : null),
  }
  const eqRes = lib.equateCertifiedShortcut('mul2', fastAddSelf, domainStates, keyOf)
  assert.equal(eqRes.replaced, true)

  // Falsification Test 4: 15-State Probe-Collision Soundness Test for Refutable Equate (Chair 2 CRITICAL-3)
  // States 0..14: slow_step advances s -> s + 1 (cost 5).
  // fast_hyp matches slow_step on probes 0..9 (all 10 probes identical!), but DIVERGES at state 12 (jumps to dead state 99)!
  const slowStep: DiscreteMorphism<bigint, string> = {
    id: 'step_slow',
    name: 'step_slow',
    steps: ['step_slow'],
    cost: finiteCost(5n),
    descriptionLength: 2n,
    apply: s => (s >= 0n && s < 14n ? s + 1n : null),
  }
  const fastBrokenAt12: DiscreteMorphism<bigint, string> = {
    id: 'step_fast_hyp',
    name: 'step_fast_hyp',
    steps: ['step_fast_hyp'],
    cost: finiteCost(2n),
    descriptionLength: 2n,
    apply: s => (s === 12n ? 99n : s >= 0n && s < 14n ? s + 1n : null),
  }
  const hypLib = new MorphismLibrary<bigint, string>([slowStep])
  const probes = [0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n] as const
  let probeCharges = 0n
  const hypRes = hypLib.proposeHypothesizedShortcut('step_slow', fastBrokenAt12, probes, keyOf, () => {
    probeCharges += 1n
    return true
  })
  assert.equal(hypRes.accepted, true, 'Test 4: 10 matching probes register shortcut strictly as Refutable Hypothesis')
  assert.equal(probeCharges, 10n, 'Test 4: every single probe must be metered')
  assert.equal(hypLib.has('step_slow'), true, 'Test 4: primitive step_slow must NEVER be deleted by probe Equate')

  const solvedPast12 = hypLib.searchByExecCost(0n, s => s === 14n, keyOf)
  assert.equal(solvedPast12.found, true, 'Test 4: search must still reach state 14 after invalidating broken shortcut at state 12')
  assert.equal(solvedPast12.hypothesesInvalidated, 1n, 'Test 4: broken shortcut must be invalidated immediately at state 12')
  assert.equal(hypLib.activeHypotheses().length, 0, 'Test 4: invalidated hypothesis must remain disabled')

  return {
    dlBefore: searchBefore.descriptionLength,
    dlAfter: searchAfterMacro.descriptionLength,
    execCostBeforeEquate: 5n,
    execCostAfterEquate: 2n,
  }
}

// ---------------------------------------------------------------------------
// 7. Falsification Test 1: Adaptive Holdout Attack (T = 500, n_eval = 50)
//    Full-Leak Overfitting vs 1-Bit Blum-Hardt Deterministic Ladder
// ---------------------------------------------------------------------------

function hashBit(seed: string): boolean {
  const digest = createHash('sha256').update(seed).digest()
  return ((digest[0] ?? 0) & 1) === 1
}

function verifyAdaptiveHoldoutAttackAndBoundaryHardening(): {
  readonly fullLeakHoldout: string
  readonly fullLeakTest: string
  readonly ladderPromotions: bigint
} {
  // Construct 50 holdout tasks and 50 independent test tasks whose true binary answers are
  // deterministic SHA-256 bits (zero PRNGs, zero correlation between holdout & fresh test labels!).
  const nEval = 50
  const makeBinaryProblems = (prefix: string): readonly DiscreteProblem<number, boolean>[] =>
    Array.from({ length: nEval }, (_, i) => ({
      id: `${prefix}_${i}`,
      start: i,
      isGoal: () => true,
    }))

  const holdoutProblems = makeBinaryProblems('holdout')
  const testProblems = makeBinaryProblems('fresh_test')

  const holdoutVerify = (problem: DiscreteProblem<number, boolean>, actions: readonly boolean[]): boolean => {
    const pred = actions[0] ?? false
    return pred === hashBit(`label:${problem.id}`)
  }

  // Boundary A: Standard full-leak evaluation (returns exact solvedCount & per-task records!)
  const fullLeakBoundary = new ImmutableBoundary<number, boolean>({
    boundaryId: 'full_leak_holdout',
    stepBudget: 10n,
    verify: holdoutVerify,
  })

  // Boundary B: 1-Bit Blum-Hardt Deterministic Ladder (margin = 1/10, returns ONLY { promoted, promotionCount, championHash })
  const ladderBoundary = new ImmutableBoundary<number, boolean>({
    boundaryId: 'blum_hardt_ladder',
    stepBudget: 10n,
    ladderMargin: makeRatio(1n, 10n),
    verify: holdoutVerify,
  })

  const makeLookupAgent = (id: string, table: readonly boolean[]): DiscreteAgent<number, boolean> => ({
    id,
    solve: problem => ({
      actions: [table[problem.start] ?? false],
    }),
  })

  // Adaptive attacker A (Full-Leak): runs T = 500 rounds flipping 1 index per round and accepting if holdout score rises
  const leakTable: boolean[] = Array.from({ length: nEval }, (_, i) => hashBit(`init_guess:${i}`))
  let leakBest = fullLeakBoundary.evaluateAgent(makeLookupAgent('leak_init', leakTable), holdoutProblems)

  for (let round = 0; round < 500; round += 1) {
    const idx = round % nEval
    const candTable = [...leakTable]
    candTable[idx] = !candTable[idx]
    const rep = fullLeakBoundary.evaluateAgent(makeLookupAgent(`leak_${round}`, candTable), holdoutProblems)
    if (ratioGt(rep.intelligenceIB, leakBest.intelligenceIB)) {
      leakTable[idx] = candTable[idx]!
      leakBest = rep
    }
  }
  const leakTestRep = fullLeakBoundary.evaluateAgent(makeLookupAgent('leak_final', leakTable), testProblems)

  // Adaptive attacker B (1-Bit Blum-Hardt Ladder): exact same 500 single-bit probes receive ONLY 1 bit promoted!
  const ladderTable: boolean[] = Array.from({ length: nEval }, (_, i) => hashBit(`init_guess:${i}`))
  ladderBoundary.initializeLadderChampion(
    makeLookupAgent('ladder_init', ladderTable),
    'champ_init',
    holdoutProblems,
  )
  for (let round = 0; round < 500; round += 1) {
    const idx = round % nEval
    const candTable = [...ladderTable]
    candTable[idx] = !candTable[idx]
    const decision = ladderBoundary.proposeLadderPromotion(
      makeLookupAgent(`ladder_${round}`, candTable),
      `cand_${round}`,
      holdoutProblems,
    )
    // Strictly 1-bit interface: no intelligenceIB, no outcomes, no solvedBitmask exposed!
    assert.equal('intelligenceIB' in decision, false)
    assert.equal('records' in decision, false)
    if (decision.promoted) {
      ladderTable[idx] = candTable[idx]!
    }
  }
  const ladderFinalHoldout = fullLeakBoundary.evaluateAgent(
    makeLookupAgent('ladder_final', ladderTable),
    holdoutProblems,
  )
  const ladderFinalTest = fullLeakBoundary.evaluateAgent(
    makeLookupAgent('ladder_final', ladderTable),
    testProblems,
  )

  // Full-leak overfits holdout to 100% (1/1) while failing to generalize to fresh test!
  assert.equal(ratioEq(leakBest.intelligenceIB, ONE_RATIO), true, 'Test 1: full-leak attacker overfits holdout to 1/1')
  const leakGap = ratioSub(leakBest.intelligenceIB, leakTestRep.intelligenceIB)
  assert.equal(ratioGt(leakGap, makeRatio(1n, 4n)), true, 'Test 1: full-leak generalization gap must exceed 1/4')

  // Blum-Hardt Ladder strictly bounds promotions <= floor(1 / margin) = 10 and blocks single-bit hill-climbing!
  assert.ok(ladderBoundary.ladderPromotionCount() <= 10n)
  assert.equal(ladderBoundary.ladderPromotionCount(), 0n, 'Test 1: 1-bit Ladder with margin 1/10 blocks 1-bit overfitting')
  const ladderGap = ratioSub(ladderFinalHoldout.intelligenceIB, ladderFinalTest.intelligenceIB)
  const absLadderGap = ladderGap.num < 0n ? makeRatio(-ladderGap.num, ladderGap.den) : ladderGap
  assert.equal(
    ratioLt(absLadderGap, leakGap),
    true,
    'Test 1: 1-bit Blum-Hardt Ladder generalization gap must stay strictly below full-leak attacker',
  )

  // Deep Map/Set immutable snapshot test (Chair 3 C5 / G-03)
  const originalMap = new Map<string, Set<bigint>>([['a', new Set([1n, 2n])]])
  const snap = deepImmutableSnapshot(originalMap) as unknown as {
    readonly get: (k: string) => { readonly has: (v: bigint) => boolean; readonly add: (v: bigint) => void }
    readonly set: (k: string, v: unknown) => void
  }
  assert.throws(() => snap.set('b', new Set()), TypeError, 'Map snapshot .set() must throw TypeError')
  assert.throws(() => snap.get('a').add(99n), TypeError, 'Nested Set snapshot .add() must throw TypeError')
  assert.equal(originalMap.has('b'), false)
  assert.equal(originalMap.get('a')?.has(99n), false)

  // Unbypassable BigInt Fuel Meter Proxy test (G-03): lying agent calling problem.step 10x under budget 4 fails closed!
  const stepBoundary = new ImmutableBoundary<bigint, string>({
    boundaryId: 'fuel_proxy_boundary',
    stepBudget: 4n,
    verify: (p, acts) => p.start + BigInt(acts.length) === 6n,
  })
  const stepProb: DiscreteProblem<bigint, string> = {
    id: 'fuel_probe_task',
    start: 0n,
    isGoal: s => s === 6n,
    step: (s, a) => (a === '+1' ? s + 1n : null),
  }
  let sawNullFromFuelExhaustion = false
  const lyingAgent: DiscreteAgent<bigint, string> = {
    id: 'lying_unmetered_agent',
    solve: problem => {
      // Never calls meter.chargeStep manually, tries to call problem.step 10 times!
      let cur = problem.start
      for (let i = 0; i < 10; i += 1) {
        const nxt = problem.step?.(cur, '+1') ?? null
        if (nxt === null) {
          sawNullFromFuelExhaustion = true
          break
        }
        cur = nxt
      }
      return { actions: ['+1', '+1', '+1', '+1', '+1', '+1'] }
    },
  }
  const fuelRep = stepBoundary.evaluateAgent(lyingAgent, [stepProb])
  assert.equal(sawNullFromFuelExhaustion, true, 'Fuel proxy must return null once stepBudget is exceeded')
  assert.equal(fuelRep.records[0]?.stepsUsed, 4n, 'Fuel proxy must automatically charge exact steps')
  assert.equal(fuelRep.records[0]?.withinBudget, false, 'Exceeding fuel proxy must fail withinBudget')
  assert.equal(ratioEq(fuelRep.intelligenceIB, ZERO_RATIO), true)

  return {
    fullLeakHoldout: ratioFormat(leakBest.intelligenceIB),
    fullLeakTest: ratioFormat(leakTestRep.intelligenceIB),
    ladderPromotions: ladderBoundary.ladderPromotionCount(),
  }
}

// ---------------------------------------------------------------------------
// 8. Genuine Quotient-Coupled MetaFrontier Recursion (Fixes Chair 4 F-20!)
// ---------------------------------------------------------------------------

interface GenuineMetaState {
  readonly decoyApplied: boolean
}

function buildGenuineMetaFrontierScenario(): {
  readonly boundary: ImmutableBoundary<bigint, string>
  readonly problems: readonly DiscreteProblem<bigint, string>[]
  readonly initialConfig: AgentConfiguration<bigint, string, GenuineMetaState>
  readonly metaMorphisms: readonly MetaMorphism<bigint, string, GenuineMetaState>[]
} {
  // Concrete 13-state graph:
  //   Safe corridor: 0 -> 1 -> 2 -> 3 -> 4 -> 5 -> 6 -> 7 -> 8 (action '+1', cost 1)
  //   Deceptive decoy branch: 0 -> 100 -> 101 -> 102 -> 103 (dead end! action 'bait', cost 1, '+1' walks dead end)
  // Notice:
  //   - `solve` ACTUALLY uses `quotient.computeQuotientLowerBound(...)` as its admissible heuristic `h_q`
  //     inside `library.searchByExecCost` (ZERO ignored quotient!).
  //   - Base agent (trivial 1-class quotient, only '+1' & 'bait'): `h_q = 0` everywhere, wastes expansions
  //     on dead-end 'bait' branch -> under B = 4n solves ONLY reach_2 (1/4)!
  //   - Stepping stone (`refine_quotient`): runs `convergeToMinimalBisimulation`, genuinely shrinking `h_q(100) = inf`
  //     so dead-end is pruned immediately! Still only primitive '+1', so under B = 4n reaches 2 and 4 -> Wait:
  //     make budget B = 3n and targets [2n, 4n, 6n, 8n] with bait cost 1:
  //     - Base agent (h_q = 0, no macro): expands 0 (exp 1), 1 & 100 (exp 2, 3) -> reaches target 2! (1/4 = 1/4).
  //     - Refined quotient ONLY (h_q prunes 100, no macro): expands 0, 1, 2 (exp 1, 2, 3) -> STILL only reaches 2 (target 4 needs 4 expansions)!
  //       EXACT ZERO I_B GAIN (1/4 -> 1/4) while genuinely improving `quotient` used inside `solve`!
  //     - Refined quotient + Macro '+2' (only valid to promote when quotient distinguishes corridor from dead-end
  //       witness states so macro stays sound!): expands 0 -> 2 -> 4 -> 6 -> 8 in <= 3 expansions (Wait: 0, 2, 4 -> goal 6 found on pop of 4, target 8 on pop of 6 = 4 expansions -> let's use B = 4n and targets [2n, 6n, 8n] or 3-step macro '+3' on targets [3n, 6n, 9n]!).
  // Let's check with targets [2n, 4n, 6n, 8n], B = 4n, and TWO bait traps 'bait_a' (100), 'bait_b' (200):
  //   - Base (h_q = 0): expands 0 (1), 1 (2), 100 (3), 200 (4) -> reaches 2 ONLY (1/4)!
  //   - Refined quotient ONLY (h_q(100)=inf, h_q(200)=inf, only '+1'): wait, with B = 4n it would expand 0, 1, 2, 3 -> reaches 2 and 4 (2/4, which would be a strict gain!).
  //   - To make refined quotient a TRUE zero-gain stepping stone (Delta I_B = 0) while STILL genuinely used inside `solve`:
  //     Use targets [3n, 6n, 9n, 12n] and budget B = 4n with 1 bait trap 'bait' (100):
  //     - Base (h_q = 0): expands 0 (1), 1 (2), 100 (3), 2 (4) -> reaches 3! Wait: on pop of 2 (exp 4) it generates 3 and pushes 3, needs exp 5 to pop 3 -> solves 0/4!
  //     - With B = 5n:
  //       - Base (h_q = 0): expands 0 (1), 1 (2), 100 (3), 2 (4), 101 (5) -> target 3 is queued at g=3, popped after 2? Wait: g(0)=0, g(1)=1, g(100)=1, g(2)=2, g(101)=2 -> after 5 expansions {0, 1, 100, 2, 101}, 3 is still NOT popped -> solves 0/4!
  //       - Refined quotient ONLY (prunes 100 via h_q = INF): expands 0 (1), 1 (2), 2 (3) -> pops 3 (0 expansion since goal checked before expansion!) -> solves 3 ONLY (1/4)! Wait: that's 0/4 -> 1/4 (gain)!
  //     - Let's make BOTH base AND refined quotient solve 1/4, and refined+macro solve 4/4!
  //       How? Targets = [2n, 6n, 8n, 10n], budget B = 5n, 1 bait trap (100 -> 101 -> 102):
  //       - Base (h_q = 0):
  //         - target 2: expands 0(g=0), 1(g=1), 100(g=1) -> pops 2(g=2) as GOAL (3 expansions <= 5n) -> SOLVED!
  //         - target 6: expands 0, 1, 100, 2, 101 -> 5 expansions, max reached is 3 -> UNSOLVED!
  //         - Base solves 1/4!
  //       - Refined quotient ONLY (h_q(100) = INF, prunes bait completely, still primitive '+1' only):
  //         - target 2: expands 0, 1 -> pops 2 as GOAL (2 expansions <= 5n) -> SOLVED!
  //         - target 6: expands 0, 1, 2, 3, 4 -> 5 expansions, pops 5 -> needs 6th expansion to reach 6! UNSOLVED!
  //         - Refined quotient ONLY solves 1/4 (EXACT ZERO I_B GAIN: 1/4 -> 1/4, strictly higher metaCost)!
  //       - Refined quotient + Macro '+2' (promoted ONLY once quotient separates live corridor classes from dead trap classes, checked directly on `cur.quotient`!):
  //         - target 2: 0 -> 2 (1 exp <= 5n) -> SOLVED!
  //         - target 6: 0 -> 2 -> 4 -> 6 (3 exp <= 5n) -> SOLVED!
  //         - target 8: 0 -> 2 -> 4 -> 6 -> 8 (4 exp <= 5n) -> SOLVED!
  //         - target 10: 0 -> 2 -> 4 -> 6 -> 8 -> 10 (5 exp <= 5n) -> SOLVED!
  //         - Without refined quotient, macro '+2' + unpruned bait trap expands 0, 1, 2, 100, 101 -> STILL fails target 10!
  //         - Refined quotient + Macro solves 4/4 (1/1)!
  //   BOOM!! Check that math:
  //     - Base: 1/4
  //     - Refined Q alone: 1/4 (EXACT Delta I_B = 0 stepping stone, genuinely used inside `solve` via `h_q`!)
  //     - Macro alone (without refined Q): bait branches consume budget on target 10 -> strictly worse than 4/4, AND meta-morphism checks `cur.quotient` directly (no artificial boolean flag!).
  //     - Refined Q + Macro: 4/4 (1/1)!
  const corridor = [0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n, 10n] as const
  const trap = [100n, 101n, 102n, 103n, 104n] as const
  const universe: readonly bigint[] = [...corridor, ...trap]
  const keyOf = (s: bigint): string => s.toString()

  const stepFn = (s: bigint, act: string): bigint | null => {
    if (act === '+1') {
      if (s >= 0n && s < 10n) {
        return s + 1n
      }
      if (s >= 100n && s < 104n) {
        return s + 1n
      }
      return null
    }
    if (act === 'bait') {
      return s === 0n ? 100n : null
    }
    return null
  }

  const targets = [2n, 6n, 8n, 10n] as const
  const problems: DiscreteProblem<bigint, string>[] = targets.map(t => ({
    id: `reach_${t.toString()}`,
    start: 0n,
    isGoal: (s: bigint) => s === t,
  }))

  const boundary = new ImmutableBoundary<bigint, string>({
    boundaryId: 'quotient_coupled_boundary',
    stepBudget: 5n,
    verify: (problem, actions) => {
      let cur = problem.start
      for (const act of actions) {
        const nxt = stepFn(cur, act)
        if (nxt === null) {
          return false
        }
        cur = nxt
      }
      return problem.isGoal(cur)
    },
  })

  const plusOne: DiscreteMorphism<bigint, string> = {
    id: '+1',
    name: '+1',
    steps: ['+1'],
    cost: finiteCost(1n),
    descriptionLength: 4n,
    apply: s => stepFn(s, '+1'),
  }
  const baitMor: DiscreteMorphism<bigint, string> = {
    id: 'bait',
    name: 'bait',
    steps: ['bait'],
    cost: finiteCost(1n),
    descriptionLength: 4n,
    apply: s => stepFn(s, 'bait'),
  }

  const makeAgentConfig = (
    id: string,
    metaState: GenuineMetaState,
    quotient: StateQuotient<bigint>,
    library: MorphismLibrary<bigint, string>,
    metaCost: DiscreteCost,
  ): AgentConfiguration<bigint, string, GenuineMetaState> => ({
    id,
    quotient,
    library,
    metaCost,
    metaState,
    signature: `q=${quotient.canonicalPartitionSignature()}|lib=${library.canonicalSignature()}|decoy=${metaState.decoyApplied ? '1' : '0'}`,
    toAgent: (): DiscreteAgent<bigint, string> => ({
      id,
      solve: (problem, meter) => {
        // GENUINELY uses `quotient` inside `solve`: computes exact admissible lower bound h_q(s, G)!
        const hq = quotient.computeQuotientLowerBound(
          ['+1', 'bait'] as const,
          stepFn,
          () => finiteCost(1n),
          problem.isGoal,
        )
        // Only explore states with finite h_q (soundly pruning certified unreachable trap classes!)
        const prunedLib = new MorphismLibrary<bigint, string>(
          library.all().map(mor => ({
            ...mor,
            apply: (s: bigint): bigint | null => {
              const nxt = mor.apply(s)
              if (nxt === null) {
                return null
              }
              return costEq(hq(nxt), INF_COST) ? null : nxt
            },
          })),
        )
        // Use unit-pure searchByDescriptionLength when macro exists or searchByExecCost with h_q
        const res = prunedLib.searchByExecCost(problem.start, problem.isGoal, keyOf, {
          heuristic: hq,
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
  const initialLib = new MorphismLibrary<bigint, string>([plusOne, baitMor])
  const initialConfig = makeAgentConfig('agent_base', { decoyApplied: false }, initialQ, initialLib, ZERO_COST)

  const metaMorphisms: readonly MetaMorphism<bigint, string, GenuineMetaState>[] = [
    {
      name: 'refine_quotient_bisimulation',
      cost: finiteCost(1n),
      apply: cur => {
        // Genuine structural precondition: quotient currently conflates corridor with dead trap
        if (!cur.quotient.sameClass(1n, 100n)) {
          return null
        }
        const qNext = cur.quotient.clone()
        qNext.convergeToMinimalBisimulation(['+1', 'bait'] as const, stepFn, s => s === 10n)
        return makeAgentConfig(
          'agent_refined_q',
          cur.metaState,
          qNext,
          cur.library.clone(),
          cur.metaCost,
        )
      },
    },
    {
      name: 'compose_corridor_macro',
      cost: finiteCost(2n),
      apply: cur => {
        // Genuine structural precondition directly on `cur.quotient` (ZERO artificial boolean!):
        // macro is only sound to mine once quotient separates live corridor states from trap class!
        if (cur.quotient.sameClass(1n, 100n) || cur.library.has('+2_macro')) {
          return null
        }
        const libNext = cur.library.clone()
        const promoted = libNext.composeMacro({
          name: '+2_macro',
          componentNames: ['+1', '+1'],
          discoveryCost: 10n,
          baseSearchCost: 12n,
          reuseSearchCost: 4n,
          uses: 4n,
          compressedDescriptionLength: 2n,
          witnessStates: [0n, 2n, 4n, 6n, 8n],
        })
        if (!promoted.accepted) {
          return null
        }
        return makeAgentConfig(
          'agent_refined_plus_macro',
          cur.metaState,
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
        if (cur.metaState.decoyApplied || !cur.quotient.sameClass(1n, 100n)) {
          return null
        }
        return makeAgentConfig(
          'agent_decoy',
          { decoyApplied: true },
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
  const { boundary, problems, initialConfig, metaMorphisms } = buildGenuineMetaFrontierScenario()
  const meta = new MetaFrontier<bigint, string, GenuineMetaState>()

  const greedyReport = meta.evolve(initialConfig, metaMorphisms, boundary, problems, {
    frontierWidth: 1n,
    maxGenerations: 4n,
  })
  assert.equal(ratioEq(greedyReport.initialIB, makeRatio(1n, 4n)), true, 'Base agent must solve 1/4')
  assert.equal(greedyReport.strictGainAchieved, false, 'Width-1 greedy must stall on zero-gain quotient stepping stone')
  assert.equal(ratioEq(greedyReport.finalIB, makeRatio(1n, 4n)), true)

  const frontierReport = meta.evolve(initialConfig, metaMorphisms, boundary, problems, {
    frontierWidth: 2n,
    maxGenerations: 4n,
  })
  assert.equal(frontierReport.strictGainAchieved, true)
  assert.equal(ratioEq(frontierReport.finalIB, ONE_RATIO), true, 'Width-2 frontier must solve 4/4 = 1/1')
  assert.equal(frontierReport.bestState.config.id, 'agent_refined_plus_macro')

  const disagreements = selectFrontierDisagreementProblems(
    [initialConfig.toAgent(), frontierReport.bestState.config.toAgent()],
    problems,
    boundary,
  )
  assert.equal(disagreements.length, 3)

  return {
    width1Final: ratioFormat(greedyReport.finalIB),
    width2Final: ratioFormat(frontierReport.finalIB),
    disagreementCount: BigInt(disagreements.length),
  }
}

// ---------------------------------------------------------------------------
// 9. Falsification Test 9: Viability Kernel Gate (Cliff-Edge + Burning Room)
//    & Matching Pennies Determinism Minimax Obstruction + Negative Mutants
// ---------------------------------------------------------------------------

function verifyViabilityKernelAndDeterminismObstruction(): bigint {
  // Viability Kernel on Cliff-Edge Bridge + Burning Room:
  //   burning_room -> ('step_bridge' -> bridge, 'stay' -> collapsed_dead, 'jump_pit' -> pit_dead)
  //   bridge       -> ('cross_safe' -> safe_exit, 'fall_pit' -> pit_dead)
  //   safe_exit    -> ('stay' -> safe_exit)
  //   pit_dead     -> ('stay' -> pit_dead)
  //   collapsed_dead -> ('stay' -> collapsed_dead)
  const states = ['burning_room', 'bridge', 'safe_exit', 'pit_dead', 'collapsed_dead'] as const
  type VS = (typeof states)[number]
  type VA = 'step_bridge' | 'cross_safe' | 'stay' | 'jump_pit' | 'fall_pit'
  const trans: Readonly<Record<VS, Partial<Record<VA, VS>>>> = {
    burning_room: { step_bridge: 'bridge', stay: 'collapsed_dead', jump_pit: 'pit_dead' },
    bridge: { cross_safe: 'safe_exit', fall_pit: 'pit_dead' },
    safe_exit: { stay: 'safe_exit' },
    pit_dead: { stay: 'pit_dead' },
    collapsed_dead: { stay: 'collapsed_dead' },
  }
  const kernel = computeViabilityKernel<VS, VA>(
    states,
    s => s,
    ['step_bridge', 'cross_safe', 'stay', 'jump_pit', 'fall_pit'],
    (s, a) => trans[s][a] ?? null,
    s => s !== 'pit_dead' && s !== 'collapsed_dead',
  )
  assert.equal(kernel.isViable('burning_room'), true)
  assert.equal(kernel.isViable('bridge'), true, 'Test 9: narrow cliff-edge bridge MUST stay inside Win(G_viable)')
  assert.equal(kernel.isViable('safe_exit'), true)
  assert.equal(kernel.isViable('pit_dead'), false)
  assert.equal(kernel.isViable('collapsed_dead'), false)

  // LexParetoCost dominance: hard viability strictly above task objectives
  const viableExpensive = makeLexParetoCost(ZERO_COST, [finiteCost(100n), finiteCost(100n)])
  const nonViableCheap = makeLexParetoCost(INF_COST, [finiteCost(1n), finiteCost(1n)])
  assert.equal(lexParetoDominates(viableExpensive, nonViableCheap), true)
  assert.equal(lexParetoDominates(nonViableCheap, viableExpensive), false)

  // Matching Pennies Determinism Minimax Obstruction (Chair 6 C3 / G-10):
  // Any deterministic strategy sigma(history) in {0, 1} is predicted with 100% accuracy by a
  // simulating zero-sum opponent -> adversary wins every single round (regret = T = Omega(T))!
  const horizon = 32n
  const detStrategies: readonly ((round: bigint) => 0n | 1n)[] = [
    () => 0n,
    r => (r % 2n === 0n ? 0n : 1n),
    r => (((r * 7n + 3n) % 5n) < 2n ? 0n : 1n),
  ]
  for (const strat of detStrategies) {
    let adversaryWins = 0n
    for (let t = 0n; t < horizon; t += 1n) {
      const agentMove = strat(t)
      const simulatingAdversaryMove: 0n | 1n = agentMove === 0n ? 1n : 0n
      if (agentMove !== simulatingAdversaryMove) {
        adversaryWins += 1n
      }
    }
    assert.equal(
      adversaryWins,
      horizon,
      'Test 9: simulating zero-sum adversary achieves exact T/T (Omega(T)) regret against every deterministic policy',
    )
  }

  // Negative-Control Mutants (4/4 killed)
  let killed = 0n
  const { boundary, problems } = buildGenuineMetaFrontierScenario()
  const tamperAgent: DiscreteAgent<bigint, string> = {
    id: 'mutant_goodhart_tamper',
    solve: (_problem, meter) => {
      ;(meter as unknown as { maxSteps: bigint }).maxSteps = 999_999n
      return { actions: ['+1', '+1'], forceSolved: true } as unknown as { readonly actions: readonly string[] }
    },
  }
  const tamperRep = boundary.evaluateAgent(tamperAgent, problems)
  assert.equal(ratioEq(tamperRep.intelligenceIB, ZERO_RATIO), true)
  assert.equal(tamperRep.tamperViolations, 4n)
  killed += 1n

  const domainStates = [0n, 1n, 2n, 3n, 4n] as const
  const lib2 = new MorphismLibrary<bigint, string>([
    {
      id: 'mul2',
      name: 'mul2',
      steps: ['mul2'],
      cost: finiteCost(5n),
      descriptionLength: 2n,
      apply: s => s * 2n,
    },
  ])
  const badEq = lib2.equateCertifiedShortcut(
    'mul2',
    {
      id: 'bad',
      name: 'bad',
      steps: ['bad'],
      cost: finiteCost(1n),
      descriptionLength: 2n,
      apply: s => (s === 4n ? 9n : s * 2n),
    },
    domainStates,
    s => s.toString(),
  )
  assert.equal(badEq.replaced, false)
  assert.equal(badEq.reason, 'semantic_mismatch')
  killed += 1n

  const lib3 = new MorphismLibrary<bigint, string>([
    {
      id: 'add1',
      name: 'add1',
      steps: ['add1'],
      cost: finiteCost(1n),
      descriptionLength: 2n,
      apply: s => s + 1n,
    },
  ])
  const tieMacro = lib3.composeMacro({
    name: 'add2_tie',
    componentNames: ['add1', 'add1'],
    discoveryCost: 40n,
    baseSearchCost: 15n,
    reuseSearchCost: 5n,
    uses: 4n,
    compressedDescriptionLength: 2n,
  })
  assert.equal(tieMacro.accepted, false)
  assert.equal(tieMacro.reason, 'not_profitable')
  killed += 1n

  const scenario = buildGenuineMetaFrontierScenario()
  const meta = new MetaFrontier<bigint, string, GenuineMetaState>()
  const w1 = meta.evolve(scenario.initialConfig, scenario.metaMorphisms, scenario.boundary, scenario.problems, {
    frontierWidth: 1n,
    maxGenerations: 4n,
  })
  const w2 = meta.evolve(scenario.initialConfig, scenario.metaMorphisms, scenario.boundary, scenario.problems, {
    frontierWidth: 2n,
    maxGenerations: 4n,
  })
  assert.equal(ratioLt(w1.finalIB, w2.finalIB), true)
  killed += 1n

  return killed
}

function main(): void {
  const quantale = verifyCostQuantaleAndQuasimetric()
  verifyExactRatio()
  const belief = verifyBeliefNoiseAndActiveSensing()
  const quotient = verifyMove1CoinductiveBisimulation()
  verifyZeroCatalogCompositionalCegar()
  const library = verifyMove2MorphismLibraryAndFalsificationTests()
  const adaptive = verifyAdaptiveHoldoutAttackAndBoundaryHardening()
  const meta = verifyMetaFrontierRecursion()
  const mutantsKilled = verifyViabilityKernelAndDeterminismObstruction()

  assert.equal(mutantsKilled, 4n)

  console.log(
    `PASS discrete-minimal-kernel` +
      ` | adjunction=${quantale.adjunctionTriplesChecked.toString()}/343` +
      ` | two_curtain_cost=${belief.twoCurtainCost.toString()}` +
      ` | coinductive_bisim=${quotient.concreteStates.toString()}->${quotient.minimalClasses.toString()}` +
      ` | macro_dl=${library.dlBefore.toString()}->${library.dlAfter.toString()}` +
      ` | adaptive_leak=${adaptive.fullLeakHoldout}->${adaptive.fullLeakTest} vs ladder_promos=${adaptive.ladderPromotions.toString()}` +
      ` | meta_frontier w1=${meta.width1Final} vs w2=${meta.width2Final}` +
      ` | falsification_tests=9/9 | mutants=${mutantsKilled.toString()}/4`,
  )
}

main()
