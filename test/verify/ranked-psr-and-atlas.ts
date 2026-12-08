/**
 * Deterministic fail-closed verification suite for Link Base v3 Engine 2:
 *   1. Sparse change-event SE(2)/D4 object discovery, exact integer Hungarian bipartite
 *      matching (optimal total=5 vs greedy 7), and causal action-motion classification
 *      (exogenous_drift, unobserved_wait, agent_controlled, wait != id refutation).
 *   2. Active Minimax Ranked PSR: default separationMargin >= 2n surviving 1-bit sensor
 *      glitch across every glitch step 1..5 (vs naive strict INF collapse), episodic_reset
 *      initial observation scoring, online_continuous product-BFS distinguishing-path
 *      fallback (L=7 vs L=8 with maxProbeLength=4), noiseless world 0 false glitch verdict,
 *      exact multi-step Hamming Spohn rank (2 vs 1 vs 0), unambiguous length-prefixed
 *      multi-char lock IDs, and GlitchOrContradictionGuard + guarded Spohn normalization.
 *   3. Dynamic 4-Chart Representational Atlas: ground-derived modular/linear conservation
 *      synthesis (createParityInvariantProblem with zero algebraic oracle), fail-closed
 *      rejection of bogus algebraic oracles, relational_graph slot-identity and pre-dedup
 *      goal check, symmetry_orbit asymmetric-goal safety and grid_factored verified
 *      unreachability, full-fixpoint 1-WL (C_6 vs C_3+C_3 and 70-node cycles), exact
 *      multigraph edge multiplicities in discoverAtlasAnalogy + label-blind 0-expansion
 *      transfer, genuine transition/goal commutativity in verifyChartMorphismRoundTrip,
 *      and strict single shared cumulative expansion budget in solveWithAdaptiveAtlas.
 *   4. Live negative-control mutants proving fail-closed detection when mechanisms break.
 *
 * Strictly discrete and 100% deterministic: zero floats, zero Math.*, zero PRNGs, zero clocks.
 */

import assert from 'node:assert/strict'
import {
  INF_COST,
  ZERO_COST,
  costEq,
  costLe,
  finiteCost,
  makeRatio,
  ratioLt,
  type DiscreteCost,
} from '../../code/base/minimal-kernel'
import {
  ActiveRankedPsrLearner,
  GlitchOrContradictionGuard,
  OpaqueHiddenCombinationLockWorld,
  OpaqueNoisyAliasedCorridorWorld,
  RANKED_PSR_SCOPE_BOUNDARY,
  RankedPsrModel,
  RepresentationalAtlas,
  buildCombinationLockHypothesisSpace,
  buildCorridorHypothesisSpace,
  canonicalizeRelationalGraph,
  computeCanonicalShapeSignatures,
  createCrossDomainAnalogyPair,
  createDihedralGridNavigationProblem,
  createParityInvariantProblem,
  createRelationalTokenSwapProblem,
  createSymmetricRingPuzzleProblem,
  createWhiteBoxAffineAtlasProblem,
  discoverAtlasAnalogy,
  discoverPersistentObjects,
  extractChangeEvents,
  selectOptimalChart,
  type AtlasDomainGraph,
  type AtlasProblemSpec,
  type DiscreteAutomatonHypothesis,
  type DiscreteGridFrame,
  type FrameObservationStep,
  type OpaquePomdpWorld,
  type RelationalEdge,
} from '../../code/model/ranked-psr-and-atlas'

function makeBlankGrid(height: number, width: number): bigint[][] {
  return Array.from({ length: height }, () => Array.from({ length: width }, () => 0n))
}

function paintCells(
  grid: bigint[][],
  cells: readonly (readonly [number, number, bigint])[],
): DiscreteGridFrame {
  for (const [r, c, v] of cells) {
    grid[r]![c] = v
  }
  return grid
}

function verifySparsePerceptionAndHungarian(): void {
  assert.equal(RANKED_PSR_SCOPE_BOUNDARY.guaranteesFiniteTermination, true)

  // 1. SE(2) rotational invariance vs chiral mirror reflection distinction
  const lShape0 = [
    { row: 1, col: 1, value: 7n },
    { row: 2, col: 1, value: 7n },
    { row: 3, col: 1, value: 7n },
    { row: 3, col: 2, value: 7n },
  ]
  const lShapeRot90 = [
    { row: 5, col: 5, value: 7n },
    { row: 5, col: 6, value: 7n },
    { row: 5, col: 7, value: 7n },
    { row: 4, col: 7, value: 7n },
  ]
  const lShapeMirror = [
    { row: 1, col: 2, value: 7n },
    { row: 2, col: 2, value: 7n },
    { row: 3, col: 2, value: 7n },
    { row: 3, col: 1, value: 7n },
  ]
  const sig0 = computeCanonicalShapeSignatures(lShape0)
  const sigRot = computeCanonicalShapeSignatures(lShapeRot90)
  const sigMir = computeCanonicalShapeSignatures(lShapeMirror)
  assert.equal(sig0.se2CanonicalSignature, sigRot.se2CanonicalSignature, 'SE(2) must match rot90')
  assert.notEqual(
    sig0.se2CanonicalSignature,
    sigMir.se2CanonicalSignature,
    'SE(2) must distinguish chiral reflection',
  )
  assert.equal(sig0.d4CanonicalSignature, sigMir.d4CanonicalSignature, 'D4 must unify mirror')

  // Sparse change-event extraction compresses static background cells
  const f0 = paintCells(makeBlankGrid(12, 12), [
    [1, 1, 7n],
    [2, 1, 7n],
    [3, 1, 7n],
    [3, 2, 7n],
  ])
  const f1 = paintCells(makeBlankGrid(12, 12), [
    [5, 5, 7n],
    [5, 6, 7n],
    [5, 7, 7n],
    [4, 7, 7n],
  ])
  const diff = extractChangeEvents(f0, f1)
  assert.equal(diff.totalCells, 144n)
  assert.equal(diff.changedCellCount, 8n)
  assert.equal(ratioLt(diff.compressionRatio, makeRatio(1n, 10n)), true)

  // 2. Exact integer Hungarian bipartite matching: optimal total=5 vs greedy trap=7
  // Row 0: tick 0 has identical objects at col 0 (B) and col 4 (A);
  //        tick 1 has identical objects at col 3 (Y1) and col 6 (Y2).
  // Greedy picks unique closest pair (A=4 -> Y1=3, cost 1) forcing (B=0 -> Y2=6, cost 6) => total 7.
  // Hungarian picks (B=0 -> Y1=3, cost 3) and (A=4 -> Y2=6, cost 2) => optimal total 5!
  const hung0 = paintCells(makeBlankGrid(3, 9), [
    [1, 0, 5n],
    [1, 4, 5n],
  ])
  const hung1 = paintCells(makeBlankGrid(3, 9), [
    [1, 3, 5n],
    [1, 6, 5n],
  ])
  const hungRes = discoverPersistentObjects([
    { frame: hung0 },
    { frame: hung1, actionTakenBefore: 'step' },
  ])
  assert.equal(hungRes.objects.length, 2)
  const trAt0 = hungRes.objects.find(o => o.posesByTick.get(0n)?.anchorCol === 0)!
  const trAt4 = hungRes.objects.find(o => o.posesByTick.get(0n)?.anchorCol === 4)!
  assert.equal(trAt0.posesByTick.get(1n)?.anchorCol, 3, 'Hungarian must match col 0 -> col 3 (cost 3)')
  assert.equal(trAt4.posesByTick.get(1n)?.anchorCol, 6, 'Hungarian must match col 4 -> col 6 (cost 2)')
  const totalDisp =
    BigInt(trAt0.transitions[0]!.dCol < 0 ? -trAt0.transitions[0]!.dCol : trAt0.transitions[0]!.dCol) +
    BigInt(trAt4.transitions[0]!.dCol < 0 ? -trAt4.transitions[0]!.dCol : trAt4.transitions[0]!.dCol)
  assert.equal(totalDisp, 5n, 'Exact integer Hungarian total displacement must equal 5 (not greedy 7)')

  // 3. Causal action-motion classification: agent_controlled vs exogenous_drift vs static_landmark + wait != id
  // Sprite 1 (val 1, agent): starts (1, 2); static on wait, +1 on right, -1 on left
  // Sprite 2 (val 2, drift): starts (4, 1); +1 col on EVERY tick including wait (refutes wait == id!)
  // Sprite 3 (val 3, landmark): stays at (7, 7)
  const makeScene = (agentCol: number, driftCol: number): DiscreteGridFrame =>
    paintCells(makeBlankGrid(9, 10), [
      [1, agentCol, 1n],
      [4, driftCol, 2n],
      [7, 7, 3n],
    ])
  const causalSteps: readonly FrameObservationStep[] = [
    { frame: makeScene(2, 1) },
    { frame: makeScene(2, 2), actionTakenBefore: 'wait' },
    { frame: makeScene(3, 3), actionTakenBefore: 'right' },
    { frame: makeScene(2, 4), actionTakenBefore: 'left' },
    { frame: makeScene(2, 5), actionTakenBefore: 'wait' },
  ]
  const causalRes = discoverPersistentObjects(causalSteps, { waitAction: 'wait' })
  assert.equal(causalRes.waitEqualsIdRefuted, true, 'Exogenous drift during wait must refute wait == id')
  assert.equal(causalRes.agentControlledIds.length, 1)
  assert.equal(causalRes.exogenousDriftIds.length, 1)
  assert.equal(causalRes.staticLandmarkIds.length, 1)
  assert.equal(causalRes.exogenousRules.length, 1)
  const agentObj = causalRes.objects.find(o => o.id === causalRes.agentControlledIds[0])!
  const driftObj = causalRes.objects.find(o => o.id === causalRes.exogenousDriftIds[0])!
  assert.equal(agentObj.motionKind, 'agent_controlled')
  assert.equal(driftObj.motionKind, 'exogenous_drift')
  assert.equal(driftObj.waitMovedTicks, 2n)

  // 4. unobserved_wait classification when wait was never tested and only one action moved the object
  const unobsSteps: readonly FrameObservationStep[] = [
    { frame: paintCells(makeBlankGrid(4, 8), [[1, 1, 9n]]) },
    { frame: paintCells(makeBlankGrid(4, 8), [[1, 2, 9n]]), actionTakenBefore: 'push' },
    { frame: paintCells(makeBlankGrid(4, 8), [[1, 3, 9n]]), actionTakenBefore: 'push' },
  ]
  const unobsRes = discoverPersistentObjects(unobsSteps, { waitAction: 'wait' })
  assert.equal(unobsRes.objects.length, 1)
  assert.equal(unobsRes.objects[0]!.motionKind, 'unobserved_wait')
  assert.equal(unobsRes.unobservedWaitIds?.length, 1)
  assert.equal(unobsRes.agentControlledIds.length, 0)
}

function verifyActiveRankedPsr(): {
  readonly glitchesSurvivedPositions: number
  readonly bfsFallbackId: string
} {
  // 1. Default separationMargin >= 2n survives a 1-bit glitch across ALL positions 1..5
  const lockActions = ['A', 'B'] as const
  const secret = ['A', 'B', 'A'] as const
  const lockHyps = buildCombinationLockHypothesisSpace(lockActions, 3)
  assert.equal(lockHyps.length, 8)
  const learner = new ActiveRankedPsrLearner(lockHyps, lockActions)

  let glitchesSurvivedPositions = 0
  for (let pos = 1n; pos <= 5n; pos += 1n) {
    const noisyWorld = new OpaqueHiddenCombinationLockWorld({
      actions: lockActions,
      secretSequence: secret,
      glitchStepIndices: [pos],
    })
    const rep = learner.runActiveMinimaxIdentification(noisyWorld, {
      mode: 'episodic_reset',
      maxProbeLength: 3,
      maxRounds: 24n,
    })
    assert.equal(
      rep.identified,
      true,
      `Active Minimax Ranked PSR must survive 1-bit glitch at step ${pos.toString()}`,
    )
    assert.equal(rep.identifiedHypothesisId, 'lock_ABA')
    assert.equal(rep.collapsedToEmpty, false)
    assert.equal(
      costLe(finiteCost(2n), rep.runnerUpRank),
      true,
      `Default separationMargin >= 2n must separate winner from runner-up at glitch step ${pos.toString()}`,
    )
    glitchesSurvivedPositions += 1
  }

  // 2. Noiseless world produces EXACT 0 false glitch verdicts
  const cleanWorld = new OpaqueHiddenCombinationLockWorld({
    actions: lockActions,
    secretSequence: secret,
  })
  const cleanRep = learner.runActiveMinimaxIdentification(cleanWorld, {
    mode: 'episodic_reset',
    maxProbeLength: 3,
    maxRounds: 24n,
  })
  assert.equal(cleanRep.identified, true)
  assert.equal(cleanRep.identifiedHypothesisId, 'lock_ABA')
  assert.equal(
    cleanRep.survivedSensorGlitches,
    0n,
    'Noiseless world must yield exact 0 false sensor glitch verdicts',
  )
  assert.equal(costEq(cleanRep.maxAnomalySpike, ZERO_COST), true)

  // 3. episodic_reset initial observation scoring (o_0 distinguishes hypotheses)
  const initObsHyps: readonly DiscreteAutomatonHypothesis<'ping', 'green' | 'red'>[] = [
    {
      id: 'init_green',
      states: ['s0'],
      initialState: 's0',
      initialObservation: 'green',
      transition: () => 's0',
      observe: () => 'green',
      descriptionLengthBits: 2n,
    },
    {
      id: 'init_red',
      states: ['s0'],
      initialState: 's0',
      initialObservation: 'red',
      transition: () => 's0',
      observe: () => 'red',
      descriptionLengthBits: 2n,
    },
  ]
  const redWorld: OpaquePomdpWorld<'ping', 'green' | 'red'> = {
    id: 'red_init_world',
    actions: ['ping'],
    observationAlphabet: ['green', 'red'],
    reset: () => 'red',
    step: () => 'red',
  }
  const initLearner = new ActiveRankedPsrLearner(initObsHyps, ['ping'])
  const initRep = initLearner.runActiveMinimaxIdentification(redWorld, {
    mode: 'episodic_reset',
    maxProbeLength: 1,
    maxRounds: 4n,
    separationMargin: 1n,
  })
  assert.equal(initRep.identified, true)
  assert.equal(initRep.identifiedHypothesisId, 'init_red')
  assert.equal(
    initRep.probesExecuted,
    0n,
    'Initial observation o_0 scoring in episodic_reset must separate init_red vs init_green immediately',
  )

  // 4. online_continuous distinguishing-path BFS fallback (L=7 vs L=8 with maxProbeLength=4)
  // From p1, L=7 hits right_goal in 5 steps and L=8 in 6 steps — BOTH exceed maxProbeLength=4!
  const corrHyps = buildCorridorHypothesisSpace([7, 8], [0])
  const corrWorld = new OpaqueNoisyAliasedCorridorWorld({
    length: 8,
    initialPosition: 1,
    conveyorOnWait: 0,
  })
  const corrLearner = new ActiveRankedPsrLearner(corrHyps, ['left', 'right', 'wait'])
  const corrRep = corrLearner.runActiveMinimaxIdentification(corrWorld, {
    mode: 'online_continuous',
    maxProbeLength: 4,
    maxRounds: 20n,
    separationMargin: 2n,
  })
  assert.equal(
    corrRep.identified,
    true,
    'online_continuous BFS fallback must distinguish L=7 vs L=8 despite maxProbeLength=4',
  )
  assert.equal(corrRep.identifiedHypothesisId, 'corridor_L8_D0')
  assert.equal(corrRep.survivedSensorGlitches, 0n)

  // 5. Exact multi-step Hamming Spohn rank (2 vs 1 vs 0) via RankedPsrModel.queryTestOutcomeRank
  type TwoStepAct = 'A' | 'B'
  type TwoStepObs = 'idle' | 'click' | 'open' | 'clunk'
  const twoStepHyps: readonly DiscreteAutomatonHypothesis<TwoStepAct, TwoStepObs>[] = [
    {
      id: 'ts_open',
      states: ['s0', 's1', 's2'],
      initialState: 's0',
      initialObservation: 'idle',
      transition: (s, a) => (s === 's0' && a === 'A' ? 's1' : s === 's1' && a === 'B' ? 's2' : s),
      observe: s => (s === 's0' ? 'idle' : s === 's1' ? 'click' : 'open'),
      descriptionLengthBits: 4n,
    },
    {
      id: 'ts_clunk',
      states: ['s0', 's1', 's2'],
      initialState: 's0',
      initialObservation: 'idle',
      transition: (s, a) => (s === 's0' && a === 'A' ? 's1' : s === 's1' && a === 'B' ? 's2' : s),
      observe: s => (s === 's0' ? 'idle' : s === 's1' ? 'click' : 'clunk'),
      descriptionLengthBits: 4n,
    },
  ]
  const psr = new RankedPsrModel({
    hypotheses: twoStepHyps,
    actions: ['A', 'B'],
    sensorFaultRank: finiteCost(1n),
    maxCoreTestLength: 3,
  })
  // Stepping 'B' from s0 leaves both hypotheses at s0 (rank 0) and triggers basis expansion to include ['A', 'B']
  const stepRes = psr.stepObservation('B', 'idle')
  assert.equal(stepRes.basisExpanded, true, 'Colliding rank-0 hypotheses must expand core-test basis')
  const psrState = psr.computeRankedPsrState()
  const abIdx = psrState.predictions.findIndex(
    p => p.testActions.length === 2 && p.testActions[0] === 'A' && p.testActions[1] === 'B',
  )
  assert.ok(abIdx >= 0, 'Core-test basis must include 2-step distinguishing test [A, B]')

  const rExact = psr.queryTestOutcomeRank(psrState, abIdx, 'click\u001fopen')
  const rOneDiff = psr.queryTestOutcomeRank(psrState, abIdx, 'click\u001fidle')
  const rTwoDiff = psr.queryTestOutcomeRank(psrState, abIdx, 'idle\u001fidle')
  assert.equal(costEq(rExact, finiteCost(0n)), true, 'Exact 2-step match must have Spohn rank 0')
  assert.equal(costEq(rOneDiff, finiteCost(1n)), true, '1-step mismatch must have Hamming Spohn rank 1')
  assert.equal(costEq(rTwoDiff, finiteCost(2n)), true, '2-step mismatch must have Hamming Spohn rank 2')

  // 6. Unambiguous length-prefixed multi-char lock IDs (zero concatenation collisions)
  const multiCharHyps = buildCombinationLockHypothesisSpace(['a', 'b', 'ab'], 2)
  assert.equal(multiCharHyps.length, 9)
  const uniqueIds = new Set(multiCharHyps.map(h => h.id))
  assert.equal(
    uniqueIds.size,
    9,
    'Multi-char action lock IDs must be collision-free via length prefixing',
  )
  assert.equal(uniqueIds.has('lock_1:a_2:ab'), true)
  assert.equal(uniqueIds.has('lock_2:ab_1:a'), true)

  // 7. GlitchOrContradictionGuard + guarded Spohn normalization (never INF -. INF = 0)
  const guard = new GlitchOrContradictionGuard({ repeatThreshold: 2n, glitchRankStep: 1n })
  const d1 = guard.observeOutcome({
    tick: 1n,
    contextKey: 'ctx0',
    action: 'push',
    expectedObsKey: 'ok',
    observedObsKey: 'err',
  })
  assert.equal(d1.verdict, 'spohn_glitch_absorbed')
  assert.equal(d1.triggerOntologySplit, false)
  const d2 = guard.observeOutcome({
    tick: 2n,
    contextKey: 'ctx0',
    action: 'push',
    expectedObsKey: 'ok',
    observedObsKey: 'err',
  })
  assert.equal(d2.verdict, 'structural_contradiction')
  assert.equal(d2.triggerOntologySplit, true)

  const allInf = new Map<string, DiscreteCost>([
    ['h1', INF_COST],
    ['h2', INF_COST],
  ])
  const normInf = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(allInf)
  assert.equal(normInf.collapsedToEmpty, true, 'All-INF ranks must fail closed, never INF -. INF = 0')
  assert.equal(normInf.normalized.size, 0)

  return {
    glitchesSurvivedPositions,
    bfsFallbackId: corrRep.identifiedHypothesisId ?? 'none',
  }
}

function verifyDynamicAtlasAndAnalogy(): {
  readonly parityChart: string
  readonly ringExpansions: bigint
  readonly analogyZeroSearch: bigint
} {
  // 1. Ground-derived modular/linear conservation synthesis (createParityInvariantProblem with NO oracle)
  const parityProb = createParityInvariantProblem()
  assert.equal(parityProb.algebraicTransition, undefined)
  assert.equal(parityProb.algebraicGoalCheck, undefined)
  const parityAtlas = new RepresentationalAtlas(parityProb)
  const parityAdaptive = parityAtlas.solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 12n,
    maxExpansions: 64n,
  })
  assert.equal(parityAdaptive.switchTriggered, true)
  assert.equal(parityAdaptive.selectedChart, 'algebraic_rewrite')
  assert.equal(parityAdaptive.provedUnreachable, true)
  assert.equal(parityAdaptive.verifiedOnGround, true)
  assert.ok(parityAdaptive.winningAttempt.notes.includes('conservation_invariant'))
  assert.ok(parityAdaptive.totalStatesExpanded <= 64n)

  // 2. relational_graph slot-identity & pre-dedup goal check + carrier token routing advantage
  const tokenProb = createRelationalTokenSwapProblem(5)
  const tokenAtlas = new RepresentationalAtlas(tokenProb)
  const tokenSel = selectOptimalChart(tokenProb, 512n)
  assert.equal(tokenSel.optimalChart, 'relational_graph')
  assert.equal(tokenSel.bestBreakdown?.verifiedOnGround, true)
  const tokenGrid = tokenAtlas.evaluateChart('grid_factored', 512n)
  const tokenRel = tokenAtlas.evaluateChart('relational_graph', 512n)
  assert.ok(tokenRel.statesExpanded < tokenGrid.statesExpanded)

  // Slot-identity check on coordinate-derived relations ([1, 0] != [0, 1])
  const slotProb: AtlasProblemSpec<readonly [bigint, bigint], 'swap'> = {
    id: 'slot_identity_probe',
    initialState: [1n, 0n],
    actions: ['swap'],
    keyOf: s => `${s[0]},${s[1]}`,
    step: s => [s[1], s[0]],
    isGoal: s => s[0] === 0n && s[1] === 1n,
    describeState: s => ({ coordinates: s }),
  }
  const slotAtlas = new RepresentationalAtlas(slotProb)
  const relChart = slotAtlas.charts.get('relational_graph')!
  assert.notEqual(
    relChart.project([1n, 0n]).code,
    relChart.project([0n, 1n]).code,
    'Default coordinate-derived relational_graph must preserve slot identity',
  )

  // Pre-dedup goal check in relational_graph: two distinct ground states share identical anonymous graph,
  // initial state is NOT goal, 1-step successor IS goal!
  const preDedupProb: AtlasProblemSpec<readonly [number, number], 'swap_slot'> = {
    id: 'pre_dedup_goal_probe',
    initialState: [0, 1],
    actions: ['swap_slot'],
    keyOf: s => `${s[0]},${s[1]}`,
    step: s => [s[1], s[0]],
    isGoal: s => s[0] === 1 && s[1] === 0,
    describeState: s => ({
      coordinates: [BigInt(s[0]), BigInt(s[1])],
      relations: [
        {
          subject: 'tok_a',
          subjectKind: 'tok',
          subjectFixed: false,
          relation: 'at',
          object: `pos_${s[0]}`,
          objectKind: 'pos',
          objectFixed: true,
        },
        {
          subject: 'tok_b',
          subjectKind: 'tok',
          subjectFixed: false,
          relation: 'at',
          object: `pos_${s[1]}`,
          objectKind: 'pos',
          objectFixed: true,
        },
      ],
    }),
  }
  const preDedupRes = new RepresentationalAtlas(preDedupProb).evaluateChart('relational_graph', 32n)
  assert.equal(
    preDedupRes.solved && preDedupRes.verifiedOnGround,
    true,
    'relational_graph must check isGoal BEFORE deduplicating isomorphic projections',
  )

  // 3. Symmetry orbit solving (C_12 ring + non-abelian D_4 dihedral grid) + grid_factored verified unreachability
  const ringProb = createSymmetricRingPuzzleProblem(12)
  const ringAtlas = new RepresentationalAtlas(ringProb)
  const ringAdaptive = ringAtlas.solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 24n,
    maxExpansions: 120n,
  })
  assert.equal(ringAdaptive.switchTriggered, true)
  assert.equal(ringAdaptive.selectedChart, 'symmetry_orbit')
  assert.equal(ringAdaptive.verifiedOnGround, true)
  assert.ok(ringAdaptive.totalStatesExpanded <= 120n)
  const sumAltExp = ringAdaptive.evaluatedAlternatives.reduce(
    (acc, a) => acc + a.statesExpanded,
    0n,
  )
  assert.equal(
    ringAdaptive.totalStatesExpanded,
    ringAdaptive.initialAttempt.statesExpanded + sumAltExp,
    'totalStatesExpanded must equal exact cumulative expansions across initial + all alternatives',
  )

  const dihedralProb = createDihedralGridNavigationProblem(4)
  const dihedralAtlas = new RepresentationalAtlas(dihedralProb)
  const dihedralOrb = dihedralAtlas.evaluateChart('symmetry_orbit', 512n)
  assert.equal(dihedralOrb.solved && dihedralOrb.verifiedOnGround, true)

  // grid_factored verified unreachability on a finite unreachable space (even with coarse coordinates)
  const unreachProb: AtlasProblemSpec<{ readonly id: number }, 'toggle'> = {
    id: 'finite_unreachable_grid',
    initialState: { id: 0 },
    actions: ['toggle'],
    keyOf: s => `s_${s.id}`,
    step: s => ({ id: s.id === 0 ? 1 : 0 }),
    isGoal: s => s.id === 99,
    describeState: () => ({ coordinates: [0n] }),
  }
  const unreachGrid = new RepresentationalAtlas(unreachProb).evaluateChart('grid_factored', 32n)
  assert.equal(unreachGrid.solved, false)
  assert.equal(unreachGrid.provedUnreachable, true)
  assert.equal(unreachGrid.verifiedOnGround, true)

  // 4. Full-fixpoint 1-WL in canonicalizeRelationalGraph: C_6 vs C_3+C_3 AND 70-node cycles (> 64 IR cutoff)
  const buildRelCycle = (lengths: readonly number[]): readonly RelationalEdge[] => {
    const edges: RelationalEdge[] = []
    for (let comp = 0; comp < lengths.length; comp += 1) {
      const len = lengths[comp]!
      for (let i = 0; i < len; i += 1) {
        edges.push({
          subject: `c${comp}_v${i}`,
          subjectKind: 'v',
          subjectFixed: false,
          relation: 'next',
          object: `c${comp}_v${(i + 1) % len}`,
          objectKind: 'v',
          objectFixed: false,
        })
      }
    }
    return edges
  }
  const relC6 = canonicalizeRelationalGraph(buildRelCycle([6]))
  const relC33 = canonicalizeRelationalGraph(buildRelCycle([3, 3]))
  assert.notEqual(
    relC6.canonicalKey,
    relC33.canonicalKey,
    'WCC + full-fixpoint 1-WL + IR must separate C_6 from C_3 + C_3',
  )

  // Two 70-node directed cycles (> 64 nodes, exercising full-fixpoint 1-WL without IR!)
  // Landmark A fixed at 0 and 35 vs Landmark B fixed at 0 and 34: requires > 30 1-WL iterations to separate!
  const buildMarked70Cycle = (secondMark: number): readonly RelationalEdge[] => {
    const edges: RelationalEdge[] = []
    const len = 70
    for (let i = 0; i < len; i += 1) {
      const next = (i + 1) % len
      edges.push({
        subject: `n${i}`,
        subjectKind: i === 0 || i === secondMark ? 'mark' : 'v',
        subjectFixed: false,
        relation: 'next',
        object: `n${next}`,
        objectKind: next === 0 || next === secondMark ? 'mark' : 'v',
        objectFixed: false,
      })
    }
    return edges
  }
  const cyc70A = canonicalizeRelationalGraph(buildMarked70Cycle(35))
  const cyc70B = canonicalizeRelationalGraph(buildMarked70Cycle(34))
  assert.notEqual(
    cyc70A.canonicalKey,
    cyc70B.canonicalKey,
    'Full-fixpoint 1-WL must distinguish 70-node cycles with landmarks at distance 35 vs 34',
  )

  // 5. Genuine transition/goal commutativity in verifyChartMorphismRoundTrip
  const smallRing = createSymmetricRingPuzzleProblem(6)
  const smallRingAtlas = new RepresentationalAtlas(smallRing)
  const ringSamples: { readonly posA: number; readonly posB: number; readonly unlocked: number }[] =
    []
  for (let a = 0; a < 6; a += 1) {
    for (let b = 0; b < 6; b += 1) {
      ringSamples.push({ posA: a, posB: b, unlocked: 0 })
      ringSamples.push({ posA: a, posB: b, unlocked: 1 })
    }
  }
  const rtReport = smallRingAtlas.verifyChartMorphismRoundTrip(
    'grid_factored',
    'symmetry_orbit',
    ringSamples,
  )
  assert.equal(rtReport.isSoundSectionRetraction, true)
  assert.equal(rtReport.transitionCommutativityViolations, 0n)
  assert.equal(rtReport.goalFiberInvarianceViolations, 0n)
  assert.ok((rtReport.transitionCommutativityChecked ?? 0n) > 0n)
  assert.equal(rtReport.holdoutForwardAccuracyExact, true)

  // 6. Cross-domain structural analogy (0-expansion transfer) + exact multigraph edge multiplicities
  const { circuitDomain, chemistryDomain, circuitPlan } = createCrossDomainAnalogyPair()
  const analogy = discoverAtlasAnalogy(circuitDomain, chemistryDomain, circuitPlan)
  assert.equal(analogy.found, true)
  assert.equal(analogy.isomorphismVerified, true)
  assert.equal(analogy.transferredPlanVerifiedOnTarget, true)
  assert.equal(analogy.targetReSearchExpansions, 0n)

  // Multigraph multiplicity test: same vertex count, edge count (6), outDeg=2, inDeg=2, 0 self-loops!
  // mgDouble has multiplicity-2 arcs (0->1 x2, 1->2 x2, 2->0 x2);
  // mgSimple has multiplicity-1 bidirectional arcs (0->1, 0->2, 1->2, 1->0, 2->0, 2->1).
  const mgDouble: AtlasDomainGraph<'go'> = {
    id: 'mg_double',
    states: ['a0', 'a1', 'a2'],
    actions: ['go'],
    startState: 'a0',
    goalStates: ['a2'],
    transitions: [
      { from: 'a0', action: 'go', to: 'a1' },
      { from: 'a0', action: 'go', to: 'a1' },
      { from: 'a1', action: 'go', to: 'a2' },
      { from: 'a1', action: 'go', to: 'a2' },
      { from: 'a2', action: 'go', to: 'a0' },
      { from: 'a2', action: 'go', to: 'a0' },
    ],
  }
  const mgDoubleRenamed: AtlasDomainGraph<'step'> = {
    id: 'mg_double_renamed',
    states: ['x', 'y', 'z'],
    actions: ['step'],
    startState: 'x',
    goalStates: ['z'],
    transitions: [
      { from: 'x', action: 'step', to: 'y' },
      { from: 'x', action: 'step', to: 'y' },
      { from: 'y', action: 'step', to: 'z' },
      { from: 'y', action: 'step', to: 'z' },
      { from: 'z', action: 'step', to: 'x' },
      { from: 'z', action: 'step', to: 'x' },
    ],
  }
  const mgSimple: AtlasDomainGraph<'move'> = {
    id: 'mg_simple',
    states: ['u0', 'u1', 'u2'],
    actions: ['move'],
    startState: 'u0',
    goalStates: ['u2'],
    transitions: [
      { from: 'u0', action: 'move', to: 'u1' },
      { from: 'u0', action: 'move', to: 'u2' },
      { from: 'u1', action: 'move', to: 'u2' },
      { from: 'u1', action: 'move', to: 'u0' },
      { from: 'u2', action: 'move', to: 'u0' },
      { from: 'u2', action: 'move', to: 'u1' },
    ],
  }
  const isoDouble = discoverAtlasAnalogy(mgDouble, mgDoubleRenamed, ['go', 'go'])
  assert.equal(isoDouble.found, true)
  assert.equal(isoDouble.isomorphismVerified, true)
  const nonIsoMulti = discoverAtlasAnalogy(mgDouble, mgSimple, ['go', 'go'])
  assert.equal(
    nonIsoMulti.found,
    false,
    'discoverAtlasAnalogy must enforce exact per-(src, act, dst) multigraph edge multiplicities',
  )

  return {
    parityChart: parityAdaptive.selectedChart,
    ringExpansions: ringAdaptive.totalStatesExpanded,
    analogyZeroSearch: analogy.targetReSearchExpansions,
  }
}

function runNegativeControlMutants(): number {
  let killed = 0

  // Mutant 1: Naive strict PSR (sensorFaultRank = INF_COST) collapses under a single 1-bit glitch
  const lockActions = ['A', 'B'] as const
  const lockHyps = buildCombinationLockHypothesisSpace(lockActions, 3)
  const learner = new ActiveRankedPsrLearner(lockHyps, lockActions)
  const glitchWorld = new OpaqueHiddenCombinationLockWorld({
    actions: lockActions,
    secretSequence: ['A', 'B', 'A'],
    glitchStepIndices: [2n],
  })
  const naiveStrict = learner.runActiveMinimaxIdentification(glitchWorld, {
    mode: 'episodic_reset',
    maxProbeLength: 3,
    maxRounds: 16n,
    sensorFaultRank: INF_COST,
  })
  assert.equal(
    naiveStrict.identifiedHypothesisId === 'lock_ABA' && !naiveStrict.collapsedToEmpty,
    false,
    'Mutant 1: naive strict INF fault rank must fail or collapse under a single sensor glitch',
  )
  killed += 1

  // Mutant 2: Bogus lying algebraic oracle claiming a reachable problem is unreachable MUST fail closed
  const bogusOracleProb: AtlasProblemSpec<bigint, 'inc'> = {
    id: 'bogus_algebraic_oracle',
    initialState: 0n,
    actions: ['inc'],
    keyOf: s => s.toString(),
    step: s => (s < 3n ? s + 1n : null),
    isGoal: s => s === 2n,
    describeState: s => ({ coordinates: [s], algebraicNormalForm: [s] }),
    // Bogus oracle lies that inc is a no-op and goal is never reached
    algebraicTransition: nf => nf,
    algebraicGoalCheck: () => false,
  }
  const bogusRes = new RepresentationalAtlas(bogusOracleProb).evaluateChart('algebraic_rewrite', 64n)
  assert.equal(bogusRes.provedUnreachable, false, 'Mutant 2: bogus algebraic oracle must be rejected')
  assert.equal(bogusRes.verifiedOnGround, false)
  assert.equal(bogusRes.notes, 'algebraic_oracle_failed_ground_homomorphism_check')
  killed += 1

  // Mutant 3: Asymmetric goal under symmetry group MUST NOT certify unreachability AND MUST fail round-trip
  const baseRing4 = createSymmetricRingPuzzleProblem(4)
  const asymRing4: AtlasProblemSpec<
    { readonly posA: number; readonly posB: number; readonly unlocked: number },
    'cw_a' | 'ccw_a' | 'cw_both' | 'ccw_both' | 'toggle'
  > = {
    ...baseRing4,
    id: 'asymmetric_goal_ring_4',
    // Goal holds ONLY at a single rotated orientation (posA=3, posB=3, unlocked=1), breaking C_4 goal invariance!
    isGoal: s => s.unlocked === 1 && s.posA === 3 && s.posB === 3,
  }
  const asymAtlas = new RepresentationalAtlas(asymRing4)
  const asymSamples = [
    { posA: 0, posB: 0, unlocked: 1 },
    { posA: 1, posB: 1, unlocked: 1 },
    { posA: 2, posB: 2, unlocked: 1 },
    { posA: 3, posB: 3, unlocked: 1 },
  ]
  const asymRt = asymAtlas.verifyChartMorphismRoundTrip('grid_factored', 'symmetry_orbit', asymSamples)
  assert.equal(
    asymRt.isSoundSectionRetraction,
    false,
    'Mutant 3: asymmetric goal must fail verifyChartMorphismRoundTrip',
  )
  assert.ok((asymRt.goalFiberInvarianceViolations ?? 0n) > 0n)

  // Also test asymmetric unreachable symmetry group never claims provedUnreachable === true
  const asymUnreach: AtlasProblemSpec<number, 'noop'> = {
    id: 'asym_unreach_c2',
    initialState: 0,
    actions: ['noop'],
    keyOf: s => `${s}`,
    step: s => s,
    isGoal: s => s === 1,
    describeState: s => ({ coordinates: [BigInt(s)] }),
    symmetryGroup: [
      { id: 'id', inverseId: 'id', applyState: s => s, applyAction: a => a },
      { id: 'flip', inverseId: 'flip', applyState: s => (s === 0 ? 1 : 0), applyAction: a => a },
    ],
  }
  const asymOrbRes = new RepresentationalAtlas(asymUnreach).evaluateChart('symmetry_orbit', 32n)
  assert.equal(
    asymOrbRes.provedUnreachable,
    false,
    'Mutant 3b: non-goal-invariant symmetry orbit must never falsely certify unreachability',
  )
  assert.equal(asymOrbRes.verifiedOnGround, false)
  killed += 1

  // Mutant 4: Strict single shared cumulative expansion budget in solveWithAdaptiveAtlas
  const ring12 = createSymmetricRingPuzzleProblem(12)
  const tightAdaptive = new RepresentationalAtlas(ring12).solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 6n,
    maxExpansions: 10n,
  })
  assert.ok(
    tightAdaptive.totalStatesExpanded <= 10n,
    `Mutant 4: shared cumulative expansion cap violated (${tightAdaptive.totalStatesExpanded} > 10)`,
  )
  assert.equal(tightAdaptive.verifiedOnGround, false)
  killed += 1

  return killed
}

function verifyAdversarialSoundnessRegressions(): number {
  let checksPassed = 0

  // 1. Clamped black-box counter (s + 2 <= 19 ? s + 2 : 19, goal 19) MUST NEVER get
  //    a false unreachability certificate from algebraic_rewrite, and solveWithAdaptiveAtlas
  //    must solve it in 10 steps on grid_factored!
  const clampedCounterProb: AtlasProblemSpec<bigint, 'add2'> = {
    id: 'clamped_counter_blackbox',
    initialState: 0n,
    actions: ['add2'],
    keyOf: s => s.toString(),
    step: s => (s + 2n <= 19n ? s + 2n : 19n),
    isGoal: s => s === 19n,
    goalStates: [19n],
    describeState: s => ({ coordinates: [s] }),
  }
  const clampedAtlas = new RepresentationalAtlas(clampedCounterProb)
  const clampedAlg = clampedAtlas.evaluateChart('algebraic_rewrite', 64n)
  assert.equal(
    clampedAlg.provedUnreachable,
    false,
    'Opaque black-box clamped counter must NEVER certify provedUnreachable',
  )
  assert.equal(clampedAlg.verifiedOnGround, false)
  assert.equal(clampedAlg.notes, 'advisory_sampled_invariant_unverified_blackbox')

  const clampedAdaptiveFromGrid = clampedAtlas.solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 5n,
    maxExpansions: 64n,
  })
  assert.equal(clampedAdaptiveFromGrid.verifiedOnGround, true)
  assert.equal(clampedAdaptiveFromGrid.provedUnreachable, false)
  assert.equal(clampedAdaptiveFromGrid.selectedChart, 'grid_factored')
  assert.equal(clampedAdaptiveFromGrid.plan.length, 10)

  const clampedAdaptiveFromAlg = clampedAtlas.solveWithAdaptiveAtlas({
    initialChart: 'algebraic_rewrite',
    stallExpansionLimit: 16n,
    maxExpansions: 64n,
  })
  assert.equal(clampedAdaptiveFromAlg.verifiedOnGround, true)
  assert.equal(clampedAdaptiveFromAlg.provedUnreachable, false)
  assert.equal(clampedAdaptiveFromAlg.selectedChart, 'grid_factored')
  assert.equal(clampedAdaptiveFromAlg.plan.length, 10)

  // Verify genuine white-box affine problem proves mod-3 unreachability on an UNBOUNDED space in 1 expansion,
  // while spreading/tampering with the object strips WeakMap certification immediately!
  const mutableDelta = [3n, 0n]
  const whiteBoxMod3 = createWhiteBoxAffineAtlasProblem<'step_x' | 'step_y'>({
    id: 'whitebox_unbounded_mod3',
    initialValues: [0n, 0n],
    rules: [
      { action: 'step_x', delta: mutableDelta },
      { action: 'step_y', delta: [0n, 3n] },
    ],
    goalValues: [[1n, 0n]],
  })
  mutableDelta[0] = 1n // Must not affect deep-frozen white-box rules!
  const wbRes = new RepresentationalAtlas(whiteBoxMod3).evaluateChart('algebraic_rewrite', 16n)
  assert.equal(wbRes.provedUnreachable, true)
  assert.equal(wbRes.verifiedOnGround, true)
  assert.equal(wbRes.statesExpanded, 1n)
  assert.ok(wbRes.notes.includes('whitebox_modular_conservation_invariant_mod_3'))

  const forgedCopy = {
    ...whiteBoxMod3,
    step: (s: { readonly values: readonly bigint[] }) => ({
      values: [s.values[0]! + 1n, s.values[1]!],
    }),
  }
  const forgedRes = new RepresentationalAtlas(forgedCopy).evaluateChart('algebraic_rewrite', 16n)
  assert.equal(
    forgedRes.provedUnreachable,
    false,
    'Tampered copy of white-box problem must lose WeakMap certification immediately',
  )
  checksPassed += 1

  // 2. Deep lying oracle (states 0..30, goal 26, oracle agrees on 0..24 and hides >= 25)
  //    MUST NEVER certify unreachability, and solveWithAdaptiveAtlas must solve it in 26 steps!
  const deepLyingOracleProb: AtlasProblemSpec<bigint, 'inc'> = {
    id: 'deep_lying_oracle_blackbox',
    initialState: 0n,
    actions: ['inc'],
    keyOf: s => s.toString(),
    step: s => (s < 30n ? s + 1n : null),
    isGoal: s => s === 26n,
    describeState: s => ({ coordinates: [s], algebraicNormalForm: [s] }),
    algebraicTransition: nf => (nf[0]! < 24n ? [nf[0]! + 1n] : null),
    algebraicGoalCheck: () => false,
  }
  const deepOracleAtlas = new RepresentationalAtlas(deepLyingOracleProb)
  const deepAlgRes = deepOracleAtlas.evaluateChart('algebraic_rewrite', 64n)
  assert.equal(
    deepAlgRes.provedUnreachable,
    false,
    'Deep lying oracle hiding states beyond 24-state probe cap must NEVER certify unreachability',
  )
  assert.equal(deepAlgRes.verifiedOnGround, false)
  assert.equal(deepAlgRes.notes, 'algebraic_oracle_unverified_blackbox_unexhausted')

  const deepAdaptive = deepOracleAtlas.solveWithAdaptiveAtlas({
    initialChart: 'algebraic_rewrite',
    stallExpansionLimit: 32n,
    maxExpansions: 128n,
  })
  assert.equal(deepAdaptive.verifiedOnGround, true)
  assert.equal(deepAdaptive.provedUnreachable, false)
  assert.equal(deepAdaptive.plan.length, 26)
  checksPassed += 1

  // 3. Complete group-action axioms in solveInSymmetryOrbitChart
  //    3a: non-surjective applyAction hides transitions along 'b'
  const nonSurjectiveSymProb: AtlasProblemSpec<number, 'a' | 'b'> = {
    id: 'non_surjective_apply_action',
    initialState: 0,
    actions: ['a', 'b'],
    keyOf: s => `${s}`,
    step: (s, act) => {
      if (act === 'a') {
        return s
      }
      // Action 'b' from state 1 reaches goal 2, while from canonical rep 0 it self-loops!
      return s === 1 ? 2 : 0
    },
    isGoal: s => s === 2,
    describeState: s => ({ coordinates: [BigInt(s)] }),
    symmetryGroup: [
      { id: 'id', inverseId: 'id', applyState: s => s, applyAction: a => a },
      {
        id: 'swap01',
        inverseId: 'swap01',
        applyState: s => (s === 0 ? 1 : s === 1 ? 0 : s),
        // Non-surjective! Maps BOTH 'a' and 'b' to 'a', hiding the goal transition along 'b'!
        applyAction: () => 'a',
      },
    ],
  }
  const e22aRes = new RepresentationalAtlas(nonSurjectiveSymProb).evaluateChart('symmetry_orbit', 64n)
  assert.equal(
    e22aRes.provedUnreachable,
    false,
    'Non-surjective applyAction must fail group-action axiom verification',
  )
  assert.equal(e22aRes.verifiedOnGround, false)

  //    3b: non-closed subset {id, rot180, flipH} missing rot180 o flipH = flipV
  const baseDihedral3 = createDihedralGridNavigationProblem(2)
  const nonClosedGroup = baseDihedral3.symmetryGroup!.filter(
    g => g.id === 'id' || g.id === 'rot180' || g.id === 'flipH',
  )
  assert.equal(nonClosedGroup.length, 3)
  const nonClosedSymProb: AtlasProblemSpec<
    { readonly row: number; readonly col: number; readonly checkpoint: number },
    'north' | 'east' | 'south' | 'west'
  > = {
    ...baseDihedral3,
    id: 'non_closed_symmetry_subset',
    isGoal: () => false,
    symmetryGroup: nonClosedGroup,
  }
  const e22bRes = new RepresentationalAtlas(nonClosedSymProb).evaluateChart('symmetry_orbit', 64n)
  assert.equal(
    e22bRes.provedUnreachable,
    false,
    'Non-closed symmetry subset {id, rot180, flipH} missing rot180 o flipH must fail',
  )
  assert.equal(e22bRes.verifiedOnGround, false)

  //    Positive control: genuine closed equivariant D_4 unreachable problem STILL certifies unreachability
  const closedDihedralUnreach: AtlasProblemSpec<
    { readonly row: number; readonly col: number; readonly checkpoint: number },
    'north' | 'east' | 'south' | 'west'
  > = {
    ...baseDihedral3,
    id: 'closed_d4_unreachable_positive',
    isGoal: () => false,
  }
  const d4UnreachRes = new RepresentationalAtlas(closedDihedralUnreach).evaluateChart(
    'symmetry_orbit',
    128n,
  )
  assert.equal(d4UnreachRes.provedUnreachable, true)
  assert.equal(d4UnreachRes.verifiedOnGround, true)
  checksPassed += 1

  // 4. verifyChartMorphismRoundTrip('symmetry_orbit', 'grid_factored', ringSamples)
  //    MUST fail closed (isSoundSectionRetraction === false, holdoutForwardAccuracyExact === false)!
  const ring6 = createSymmetricRingPuzzleProblem(6)
  const ring6Atlas = new RepresentationalAtlas(ring6)
  const ring6Samples: { readonly posA: number; readonly posB: number; readonly unlocked: number }[] =
    []
  for (let a = 0; a < 6; a += 1) {
    for (let b = 0; b < 6; b += 1) {
      ring6Samples.push({ posA: a, posB: b, unlocked: 0 })
      ring6Samples.push({ posA: a, posB: b, unlocked: 1 })
    }
  }
  const revMorphism = ring6Atlas.verifyChartMorphismRoundTrip(
    'symmetry_orbit',
    'grid_factored',
    ring6Samples,
  )
  assert.equal(
    revMorphism.isSoundSectionRetraction,
    false,
    'Coarse-to-fine symmetry_orbit -> grid_factored must NOT pass isSoundSectionRetraction',
  )
  assert.equal(
    revMorphism.holdoutForwardAccuracyExact,
    false,
    'Colliding/vacuous holdout must yield holdoutForwardAccuracyExact === false',
  )
  assert.ok(revMorphism.forwardFiberCollisions > 0n)
  assert.equal(revMorphism.forwardDefinedCount, 0n)
  assert.equal(revMorphism.holdoutDefinedCount, 0n)

  // Pure 1-to-1 bijection charts (grid_factored <-> relational_graph on ring6) MUST pass
  // exact bijection, sound section retraction, and non-vacuous holdout round-trip checks!
  const gridToRelBijection = ring6Atlas.verifyChartMorphismRoundTrip(
    'grid_factored',
    'relational_graph',
    ring6Samples,
  )
  assert.equal(gridToRelBijection.isExactBijectionOnSample, true)
  assert.equal(gridToRelBijection.isSoundSectionRetraction, true)
  assert.equal(gridToRelBijection.holdoutForwardAccuracyExact, true)
  assert.equal(gridToRelBijection.holdoutDefinedCount, 36n)
  assert.equal(gridToRelBijection.holdoutMismatchCount, 0n)

  const relToGridBijection = ring6Atlas.verifyChartMorphismRoundTrip(
    'relational_graph',
    'grid_factored',
    ring6Samples,
  )
  assert.equal(relToGridBijection.isExactBijectionOnSample, true)
  assert.equal(relToGridBijection.isSoundSectionRetraction, true)
  assert.equal(relToGridBijection.holdoutForwardAccuracyExact, true)
  assert.equal(relToGridBijection.holdoutDefinedCount, 36n)
  assert.equal(relToGridBijection.holdoutMismatchCount, 0n)

  // Positive control: genuine non-abelian D_4 grid -> symmetry_orbit round-trip still passes 100%
  const dihedral2Samples: { readonly row: number; readonly col: number; readonly checkpoint: number }[] =
    []
  for (let r = -2; r <= 2; r += 1) {
    for (let c = -2; c <= 2; c += 1) {
      dihedral2Samples.push({ row: r, col: c, checkpoint: 0 })
    }
  }
  const dihedralRt = new RepresentationalAtlas(baseDihedral3).verifyChartMorphismRoundTrip(
    'grid_factored',
    'symmetry_orbit',
    dihedral2Samples,
  )
  assert.equal(dihedralRt.isSoundSectionRetraction, true)
  assert.equal(dihedralRt.holdoutForwardAccuracyExact, true)
  assert.equal(dihedralRt.transitionCommutativityViolations, 0n)

  // Non-surjective swap01.applyAction = () => 'a' on {0, 1, 2} MUST fail round-trip & holdout
  const nonSurjRt = new RepresentationalAtlas(nonSurjectiveSymProb).verifyChartMorphismRoundTrip(
    'grid_factored',
    'symmetry_orbit',
    [0, 1, 2],
  )
  assert.equal(
    nonSurjRt.isSoundSectionRetraction,
    false,
    'Non-surjective aligning symmetry must fail isSoundSectionRetraction',
  )
  assert.equal(
    nonSurjRt.holdoutForwardAccuracyExact,
    false,
    'Non-surjective aligning symmetry must fail holdoutForwardAccuracyExact',
  )
  assert.ok((nonSurjRt.transitionCommutativityViolations ?? 0n) > 0n)

  // Broken identity-less symmetry group [flip] on [0, 1] MUST fail holdoutForwardAccuracyExact & retraction
  const noIdSymProb: AtlasProblemSpec<number, 'noop'> = {
    id: 'broken_identityless_symmetry_group',
    initialState: 0,
    actions: ['noop'],
    keyOf: s => `${s}`,
    step: s => s,
    isGoal: () => false,
    describeState: s => ({ coordinates: [BigInt(s)] }),
    symmetryGroup: [
      {
        id: 'flip',
        inverseId: 'flip',
        applyState: s => (s === 0 ? 1 : 0),
        applyAction: a => a,
      },
    ],
  }
  const noIdRt = new RepresentationalAtlas(noIdSymProb).verifyChartMorphismRoundTrip(
    'grid_factored',
    'symmetry_orbit',
    [0, 1],
  )
  assert.equal(
    noIdRt.isSoundSectionRetraction,
    false,
    'Identity-less symmetry group [flip] must fail isSoundSectionRetraction',
  )
  assert.equal(
    noIdRt.holdoutForwardAccuracyExact,
    false,
    'Identity-less symmetry group [flip] must fail holdoutForwardAccuracyExact',
  )
  checksPassed += 1

  // 5. ActiveRankedPsrLearner with glitchBudget = 9n MUST NEVER prune h_true or
  //    falsely certify h_false during 9 consecutive glitches in online_continuous mode!
  const glitchHyps: readonly DiscreteAutomatonHypothesis<'ping', '0' | '1'>[] = [
    {
      id: 'h_true',
      states: ['s0'],
      initialState: 's0',
      initialObservation: '0',
      transition: () => 's0',
      observe: () => '0',
      descriptionLengthBits: 2n,
    },
    {
      id: 'h_false',
      states: ['s0'],
      initialState: 's0',
      initialObservation: '0',
      transition: () => 's0',
      observe: () => '1',
      descriptionLengthBits: 2n,
    },
  ]
  const makeNineGlitchWorld = (): OpaquePomdpWorld<'ping', '0' | '1'> => {
    let tick = 0n
    return {
      id: 'nine_consecutive_glitches_world',
      actions: ['ping'],
      observationAlphabet: ['0', '1'],
      reset: () => {
        tick = 0n
        return '0'
      },
      step: () => {
        tick += 1n
        // 9 consecutive sensor glitches matching h_false, then true observations matching h_true
        return tick <= 9n ? '1' : '0'
      },
    }
  }
  const glitchLearner = new ActiveRankedPsrLearner(glitchHyps, ['ping'])

  // 5a. Stop at round 9 (peak of 9 glitches): h_true must still be retained & h_false NOT certified
  const atPeak9 = glitchLearner.runActiveMinimaxIdentification(makeNineGlitchWorld(), {
    mode: 'online_continuous',
    glitchBudget: 9n,
    maxProbeLength: 1,
    maxRounds: 9n,
    unknownInitialState: false,
  })
  assert.equal(atPeak9.identified, false, 'h_false must NOT be falsely certified after 9 glitches')
  assert.equal(atPeak9.collapsedToEmpty, false)
  assert.equal(
    atPeak9.hypothesisRanks.has('h_true'),
    true,
    'h_true must remain retained in belief at rank 9 under glitchBudget=9n',
  )

  // 5b. Full recovery with default maxRetainedRank AND with explicitly undersized maxRetainedRank=4n
  const recoveredDefault = glitchLearner.runActiveMinimaxIdentification(makeNineGlitchWorld(), {
    mode: 'online_continuous',
    glitchBudget: 9n,
    maxProbeLength: 1,
    maxRounds: 40n,
    unknownInitialState: false,
  })
  assert.equal(recoveredDefault.identified, true)
  assert.equal(recoveredDefault.identifiedHypothesisId, 'h_true')
  assert.equal(recoveredDefault.collapsedToEmpty, false)
  assert.equal(costLe(finiteCost(10n), recoveredDefault.runnerUpRank), true)

  const recoveredClamped = glitchLearner.runActiveMinimaxIdentification(makeNineGlitchWorld(), {
    mode: 'online_continuous',
    glitchBudget: 9n,
    maxRetainedRank: finiteCost(4n),
    maxProbeLength: 1,
    maxRounds: 40n,
    unknownInitialState: false,
  })
  assert.equal(recoveredClamped.identified, true)
  assert.equal(recoveredClamped.identifiedHypothesisId, 'h_true')
  assert.equal(recoveredClamped.collapsedToEmpty, false)
  checksPassed += 1

  // 6. Exact 2-state exhaustion at maxExpansions = 2n in algebraic_rewrite
  const twoStateUnreach: AtlasProblemSpec<number, 'flip'> = {
    id: 'two_state_exact_exhaustion',
    initialState: 0,
    actions: ['flip'],
    keyOf: s => `s${s}`,
    step: s => (s === 0 ? 1 : 0),
    isGoal: s => s === 99,
    describeState: s => ({ coordinates: [BigInt(s)] }),
  }
  const twoStateRes = new RepresentationalAtlas(twoStateUnreach).evaluateChart(
    'algebraic_rewrite',
    2n,
  )
  assert.equal(twoStateRes.solved, false)
  assert.equal(twoStateRes.provedUnreachable, true)
  assert.equal(twoStateRes.verifiedOnGround, true)
  assert.equal(twoStateRes.stalled, false)
  assert.equal(twoStateRes.statesExpanded, 2n)

  // Negative check: 3-state cycle at maxExpansions = 2n is NOT exhausted
  const threeStateUnreach: AtlasProblemSpec<number, 'next'> = {
    id: 'three_state_unexhausted_at_2',
    initialState: 0,
    actions: ['next'],
    keyOf: s => `s${s}`,
    step: s => (s + 1) % 3,
    isGoal: s => s === 99,
    describeState: s => ({ coordinates: [BigInt(s)] }),
  }
  const threeStateRes = new RepresentationalAtlas(threeStateUnreach).evaluateChart(
    'algebraic_rewrite',
    2n,
  )
  assert.equal(threeStateRes.provedUnreachable, false)
  assert.equal(threeStateRes.verifiedOnGround, false)
  assert.equal(threeStateRes.stalled, true)
  checksPassed += 1

  // 7. Edge-order invariance in parseRelationalGraph / canonicalizeRelationalGraph
  //    even when the same node appears with conflicting kinds and mixed fixed flags!
  const edgeA: RelationalEdge = {
    subject: 'x',
    subjectKind: 'alpha',
    subjectFixed: false,
    relation: 'r1',
    object: 'y',
    objectKind: 'target',
    objectFixed: true,
  }
  const edgeB: RelationalEdge = {
    subject: 'z',
    subjectKind: 'src',
    subjectFixed: false,
    relation: 'r2',
    object: 'x',
    objectKind: 'beta',
    objectFixed: false,
  }
  const edgeC: RelationalEdge = {
    subject: 'x',
    relation: 'r3',
    object: 'w',
    objectKind: 'leaf',
    objectFixed: false,
  }
  const perms: readonly (readonly RelationalEdge[])[] = [
    [edgeA, edgeB, edgeC],
    [edgeA, edgeC, edgeB],
    [edgeB, edgeA, edgeC],
    [edgeB, edgeC, edgeA],
    [edgeC, edgeA, edgeB],
    [edgeC, edgeB, edgeA],
  ]
  const baseKey = canonicalizeRelationalGraph(perms[0]!).canonicalKey
  for (let i = 1; i < perms.length; i += 1) {
    assert.equal(
      canonicalizeRelationalGraph(perms[i]!).canonicalKey,
      baseKey,
      `canonicalizeRelationalGraph must be invariant under edge permutation ${i} even with conflicting node kinds`,
    )
  }

  // Also check mixed fixed=true vs fixed=false with conflicting kinds across order reversal
  const eFixed1: RelationalEdge = {
    subject: 'p',
    subjectKind: 'k_one',
    subjectFixed: false,
    relation: 'rel',
    object: 'q',
    objectKind: 'q_kind',
    objectFixed: false,
  }
  const eFixed2: RelationalEdge = {
    subject: 'q',
    subjectKind: 'q_kind',
    subjectFixed: false,
    relation: 'back',
    object: 'p',
    objectKind: 'k_two',
    objectFixed: true,
  }
  assert.equal(
    canonicalizeRelationalGraph([eFixed1, eFixed2]).canonicalKey,
    canonicalizeRelationalGraph([eFixed2, eFixed1]).canonicalKey,
    'Mixed fixed/kind edges must canonicalize identically regardless of input order',
  )

  // Prefix-free kind encoding: single kind '1:a+1:b' MUST NOT collide with conflicting kinds ['a', 'b']
  const singleEncodedKindGraph: readonly RelationalEdge[] = [
    {
      subject: 'n0',
      subjectKind: '1:a+1:b',
      subjectFixed: false,
      relation: 'edge',
      object: 'n1',
      objectKind: 'leaf',
      objectFixed: false,
    },
    {
      subject: 'n0',
      subjectKind: '1:a+1:b',
      subjectFixed: false,
      relation: 'edge2',
      object: 'n2',
      objectKind: 'leaf',
      objectFixed: false,
    },
  ]
  const splitKindsGraph: readonly RelationalEdge[] = [
    {
      subject: 'n0',
      subjectKind: 'a',
      subjectFixed: false,
      relation: 'edge',
      object: 'n1',
      objectKind: 'leaf',
      objectFixed: false,
    },
    {
      subject: 'n0',
      subjectKind: 'b',
      subjectFixed: false,
      relation: 'edge2',
      object: 'n2',
      objectKind: 'leaf',
      objectFixed: false,
    },
  ]
  assert.notEqual(
    canonicalizeRelationalGraph(singleEncodedKindGraph).canonicalKey,
    canonicalizeRelationalGraph(splitKindsGraph).canonicalKey,
    'Prefix-free kind encoding must separate single kind "1:a+1:b" from conflicting kinds ["a", "b"]',
  )
  checksPassed += 1

  return checksPassed
}

function main(): void {
  verifySparsePerceptionAndHungarian()
  const { glitchesSurvivedPositions, bfsFallbackId } = verifyActiveRankedPsr()
  const { parityChart, ringExpansions, analogyZeroSearch } = verifyDynamicAtlasAndAnalogy()
  const mutantsKilled = runNegativeControlMutants()
  assert.equal(mutantsKilled, 4)
  const regressionsPassed = verifyAdversarialSoundnessRegressions()
  assert.equal(regressionsPassed, 7)

  console.log(
    `PASS ranked-psr-and-atlas` +
      ` | hungarian=5vs7 wait!=id` +
      ` | psr_glitch_pos=${glitchesSurvivedPositions}/5 bfs_fallback=${bfsFallbackId} hamming=0/1/2` +
      ` | atlas=${parityChart}+ring_exp=${ringExpansions.toString()} 70cycle_wl=ok` +
      ` | analogy_research=${analogyZeroSearch.toString()}` +
      ` | mutants=${mutantsKilled}/4` +
      ` | soundness_regressions=${regressionsPassed}/7`,
  )
}

main()
