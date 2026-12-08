/**
 * Standalone Runnable Simulator & Fail-Closed Verification Gate for Honest LinkAgent.
 *
 * Verifies:
 *   1. Canonical minimal-kernel primitives: exact Lawvere costMonus (including inf -. inf = 0),
 *      CyclicCoordQuasimetric + TropicalLandmarkQuasimetric directed-cycle isometry (defeating
 *      L_1 zero-curl obstruction), and 2-competitive OnlineSkiRentalAmortizer.
 *   2. Zero-Catalog Compositional P_DSL CEGAR falsification tests: synthesizes relational
 *      (`ch[0] == ch[1]`) and bitwise XOR (`(ch[0] ^ ch[1]) == 1`) predicates from pure
 *      observable channels without any predicate catalog or hidden-state peeking.
 *   3. 15-State Probe-Collision Soundness Test for Stratified Refutable Equate: verifies
 *      probe-inferred shortcut (`safe_heavy ~> fast_step` on s0..s11) NEVER deletes the
 *      primitive, invalidates on counterexample state s12, and reaches the goal!
 *   4. 1-Bit Blum-Hardt Deterministic Ladder Readout Isolation via ImmutableBoundary.
 *   5. Exact prefix-free Kraft inequality (sum 2^{-dl} <= 1) on every evolved library.
 *   6. Strict train/eval isolation: F_eval is touched 0 times during all 5 training
 *      generations and strictly once per final architecture!
 *   7. Bit-for-bit determinism across two independent full 5-generation simulations.
 *   8. Honest head-to-head superiority: EvolvingLinkAgent strictly beats equal-budget
 *      GreedySurfaceBaseline, SymmetricL1Baseline, and unhandicapped GreedyWidth1Link
 *      on held-out unseen F_eval overall AND on withheld Transfer Suite E!
 *   9. Four live negative-control mutants:
 *        - Mutant 1: Adversarial wireheading tamper rejected by ImmutableBoundary
 *        - Mutant 2: Disabling CEGAR P_DSL splits drops Domain A & Domain D capability
 *        - Mutant 3: Disabling Refutable Equate drops Domain C execution-cost capability
 *        - Mutant 4: Width=1 greedy frontier (identical operators!) drops Domain B+E transfer
 */

import {
  COST_INF,
  COST_ZERO,
  CyclicCoordQuasimetric,
  type DiscreteProblem,
  MetaEvolutionEngine,
  OnlineSkiRentalAmortizer,
  ProtectedEvaluationBoundary,
  type QuotientEdge,
  allocateKraftCodebook,
  auditCapability,
  computeProblemViabilityKernel,
  computeVocabularyCodeLength,
  costEq,
  costMonus,
  createInitialAgent,
  createMeteredProblem,
  discoverRefutableShortcuts,
  encodeTraceDL,
  evaluatePredicateAst,
  finiteCost,
  formatExactPercent,
  formatPredicateAst,
  formatRatio,
  makeRatio,
  makeRootLeaf,
  mergeBisimilarClasses,
  ratioGe,
  ratioGt,
  ratioLe,
  relaxTropicalPotentials,
  solveAndLearn,
  solveProblem,
  synthesizeCompositionalPredicate,
  tropicalDistance,
  verifyBitLengthsKraft,
  verifyLibraryKraftInequality,
  verifyOneLipschitz,
} from '../../code/agent/link-agent'
import {
  DEFAULT_STEP_BUDGET,
  DOMAIN_A,
  DOMAIN_B,
  DOMAIN_C,
  DOMAIN_D,
  DOMAIN_E,
  assertTrainEvalDisjoint,
  buildBenchmarkSuite,
  makeCyclicKeyDoorProblem,
  makeProbeCollisionCounterexampleProblem,
  runHeadToHeadSimulation,
} from '../../code/agent/simulation'

function assert(cond: boolean, message: string): asserts cond {
  if (!cond) {
    throw new Error(`FAIL link-agent-simulation: ${message}`)
  }
}

function getDomainSolved(
  byDomain: readonly { readonly domain: string; readonly solved: bigint; readonly total: bigint }[],
  domain: string,
): bigint {
  const found = byDomain.find(d => d.domain === domain)
  return found !== undefined ? found.solved : 0n
}

function verifyAlgebraicPrimitives(): void {
  // 1. Exact Lawvere internal Hom including inf monus inf = 0
  assert(costEq(costMonus(COST_INF, COST_INF), COST_ZERO), 'inf monus inf must equal 0')
  assert(costEq(costMonus(finiteCost(7n), COST_INF), COST_ZERO), 'finite monus inf must equal 0')
  assert(costEq(costMonus(COST_INF, finiteCost(3n)), COST_INF), 'inf monus finite must equal inf')
  assert(
    costEq(costMonus(finiteCost(9n), finiteCost(4n)), finiteCost(5n)),
    '9 monus 4 must equal 5',
  )
  assert(
    costEq(costMonus(finiteCost(2n), finiteCost(7n)), COST_ZERO),
    '2 monus 7 must equal 0',
  )

  // 2. Canonical CyclicCoordQuasimetric + TropicalLandmarkQuasimetric directed-cycle isometry
  const cyc = new CyclicCoordQuasimetric(
    4n,
    new Map<string, bigint>([
      ['z0', 0n],
      ['z1', 1n],
      ['z2', 2n],
      ['z3', 3n],
    ]),
  )
  assert(cyc.verifyAxioms().passed, 'CyclicCoordQuasimetric must pass all axioms')
  assert(
    costEq(cyc.distanceByKey('z0', 'z3'), finiteCost(3n)) &&
      costEq(cyc.distanceByKey('z3', 'z0'), finiteCost(1n)),
    'CyclicCoordQuasimetric must give exact asymmetric directed-cycle distances (3 vs 1)',
  )

  const cycleEdges: QuotientEdge[] = [
    { fromClass: 0, toClass: 1, actionId: 'fwd', cost: 1n },
    { fromClass: 1, toClass: 2, actionId: 'fwd', cost: 1n },
    { fromClass: 2, toClass: 3, actionId: 'fwd', cost: 1n },
    { fromClass: 3, toClass: 0, actionId: 'fwd', cost: 1n },
  ]
  const table = relaxTropicalPotentials([0, 1, 2, 3, 4], cycleEdges, [3])
  assert(verifyOneLipschitz(table, cycleEdges), 'Tropical potentials must satisfy 1-Lipschitz')
  assert(
    costEq(tropicalDistance(table, 0, 3), finiteCost(3n)),
    'Directed cycle d(0, 3) must equal 3',
  )
  assert(
    costEq(tropicalDistance(table, 3, 0), finiteCost(1n)),
    'Directed cycle asymmetric d(3, 0) must equal 1',
  )
  assert(
    costEq(tropicalDistance(table, 0, 4), COST_INF),
    'Unreachable class 4 must have exact tropical distance inf',
  )

  // 3. 2-Competitive Deterministic Online Ski-Rental bound across adversarial horizons
  for (let horizon = 1n; horizon <= 12n; horizon += 1n) {
    const ski = new OnlineSkiRentalAmortizer(6n, 2n, 0n)
    for (let u = 0n; u < horizon; u += 1n) {
      ski.observeTask(true)
    }
    const st = ski.status()
    assert(
      ratioLe(st.competitiveRatio, makeRatio(2n, 1n)),
      `Ski-Rental ratio ${formatRatio(st.competitiveRatio)} exceeded 2 at horizon ${horizon.toString()}`,
    )
  }
}

function verifyZeroCatalogRelationalAndXorCegar(): void {
  // Relational ch[0] == ch[1]
  const eqPos = [{ channels: [2n, 2n] }, { channels: [5n, 5n] }]
  const eqNeg = [{ channels: [2n, 5n] }, { channels: [5n, 2n] }]
  const eqSynth = synthesizeCompositionalPredicate(eqPos, eqNeg)
  assert(
    eqSynth.found && eqSynth.predicate !== null,
    'P_DSL CEGAR must synthesize relational equality predicate without catalog',
  )
  assert(
    eqPos.every(o => evaluatePredicateAst(eqSynth.predicate!, o)) &&
      eqNeg.every(o => !evaluatePredicateAst(eqSynth.predicate!, o)),
    `Synthesized relational predicate '${formatPredicateAst(eqSynth.predicate)}' must separate all samples`,
  )

  // Bitwise XOR (ch[0] ^ ch[1]) == 1
  const xorPos = [{ channels: [0n, 1n] }, { channels: [1n, 0n] }]
  const xorNeg = [{ channels: [0n, 0n] }, { channels: [1n, 1n] }]
  const xorSynth = synthesizeCompositionalPredicate(xorPos, xorNeg)
  assert(
    xorSynth.found && xorSynth.predicate !== null,
    'P_DSL CEGAR must synthesize XOR predicate without catalog',
  )
  assert(
    xorPos.every(o => evaluatePredicateAst(xorSynth.predicate!, o)) &&
      xorNeg.every(o => !evaluatePredicateAst(xorSynth.predicate!, o)),
    `Synthesized XOR predicate '${formatPredicateAst(xorSynth.predicate)}' must separate all samples`,
  )
}

function verifyProbeCollisionRefutableEquateSoundness(): void {
  const prob = makeProbeCollisionCounterexampleProblem()
  // Probe only s0..s3 where safe_heavy == fast_step identically
  const probeHandle = createMeteredProblem(prob, 40n)
  const disc = discoverRefutableShortcuts(probeHandle.problem, 4, 2)
  assert(
    disc.shortcuts.some(s => s.fromOps[0] === 'safe_heavy' && s.toOps[0] === 'fast_step'),
    'Local probes on s0..s3 must hypothesize refutable shortcut safe_heavy ~> fast_step',
  )
  assert(
    probeHandle.meter.stepsUsed() === disc.probesExecuted,
    'Every single refutable-equate probe must be honestly billed by the unbypassable fuel meter',
  )

  // Install the refutable shortcut onto an agent and solve the 15-state counterexample world
  const agent = {
    ...createInitialAgent('refutable_soundness_agent'),
    refutableShortcuts: disc.shortcuts,
  }
  const res = solveProblem(agent, prob, 120n)
  assert(
    res.verified && res.solved,
    'Stratified Refutable Equate MUST still reach goal when shortcut diverges at unseen state s12',
  )
  assert(
    res.hypothesesInvalidated >= 1n && res.invalidatedShortcutIds.length >= 1,
    `Refutable shortcut must record runtime counterexample invalidation (got ${res.hypothesesInvalidated.toString()})`,
  )
  assert(
    res.ops[res.ops.length - 1] === 'safe_heavy',
    'Preserved primitive safe_heavy must execute on state s12 to reach goal',
  )

  // Verify solveAndLearn persists rule.invalidated = true across tasks
  const learnedAfterRefute = solveAndLearn(agent, [prob], 120n)
  assert(
    learnedAfterRefute.agent.refutableShortcuts.some(
      r => r.fromOps[0] === 'safe_heavy' && r.invalidated === true,
    ),
    'solveAndLearn must persist rule.invalidated = true on refuted shortcuts across tasks',
  )
}

function verifyFullKraftAndBaseV2Unification(): void {
  // 1. Full primitive + macro + stop-token Kraft inequality (dynamic code lengths, no hardcoded 3n!)
  const codebook = allocateKraftCodebook([
    { isMacro: true, ops: ['a', 'b', 'c'] },
    { isMacro: false, ops: ['a'] },
    { isMacro: false, ops: ['b'] },
    { isMacro: false, ops: ['c'] },
    { isMacro: false, ops: ['d'] },
  ])
  assert(codebook.kraftReport.valid, 'Codebook with dedicated stop token must satisfy Kraft inequality')
  assert(
    codebook.kraftReport.entryCount === 6n,
    `Full codebook must include all 5 operators + 1 stop token (got ${codebook.kraftReport.entryCount.toString()})`,
  )
  const expectedStop = computeVocabularyCodeLength(4n, 0n)
  assert(
    encodeTraceDL([], [], 4n) === expectedStop,
    'Empty program DL must still charge dedicated stop token +l(⊥)',
  )
  // Fail-closed Kraft check: any bit length < 1n MUST return valid: false (zero silent clamp!)
  assert(
    verifyBitLengthsKraft([0n, 1n]).valid === false,
    'verifyBitLengthsKraft must fail closed on zero bit length 0n',
  )
  assert(
    verifyBitLengthsKraft([-2n, 2n]).valid === false,
    'verifyBitLengthsKraft must fail closed on negative bit length -2n',
  )
  // Exact arbitrary-depth Kraft codebook with dl >= 32n MUST pass (never fail on 2^32 clamp ceiling!)
  const deepTightKraft: bigint[] = []
  for (let d = 1n; d <= 32n; d += 1n) {
    deepTightKraft.push(d)
  }
  deepTightKraft.push(33n, 33n)
  assert(
    verifyBitLengthsKraft(deepTightKraft).valid === true,
    'verifyBitLengthsKraft must accept exact tight Kraft codebook with dl >= 32n (sum = 1)',
  )
  assert(
    verifyBitLengthsKraft([...deepTightKraft, 34n]).valid === false,
    'verifyBitLengthsKraft must reject Kraft codebook exceeding 1 at depth 34n',
  )

  // 2. mergeBisimilarClasses distinguishes 'unknown' from 'blocked', uses distinct fresh sinks for unobserved pairs, and respects edgeCost
  const tree = {
    id: 'root',
    kind: 'branch' as const,
    predicateId: 'test',
    onFalse: makeRootLeaf(0),
    onTrue: makeRootLeaf(1),
  }
  const blockedVsUnknown = mergeBisimilarClasses(tree, [
    { fromClass: 0, actionId: 'go', toClass: null, isGoalState: false, cost: 1n },
    { fromClass: 1, actionId: 'stay', toClass: 1, isGoalState: false, cost: 1n },
  ])
  assert(
    blockedVsUnknown.mergedCount === 0,
    'mergeBisimilarClasses must NEVER conflate observed blocked with unobserved unknown transitions',
  )
  const bothUnobservedOnB = mergeBisimilarClasses(tree, [
    { fromClass: 0, actionId: 'a', toClass: 0, isGoalState: false, cost: 1n },
    { fromClass: 1, actionId: 'a', toClass: 1, isGoalState: false, cost: 1n },
    // Action 'b' is in the alphabet via another witness, unobserved on BOTH leaf 0 and leaf 1!
    { fromClass: 2, actionId: 'b', toClass: 2, isGoalState: false, cost: 1n },
  ])
  assert(
    bothUnobservedOnB.mergedCount === 0,
    'mergeBisimilarClasses must NEVER merge sibling leaves that share an unobserved action',
  )
  const observedBisimilar = mergeBisimilarClasses(tree, [
    { fromClass: 0, actionId: 'a', toClass: 0, isGoalState: false, cost: 1n },
    { fromClass: 1, actionId: 'a', toClass: 1, isGoalState: false, cost: 1n },
  ])
  assert(
    observedBisimilar.mergedCount === 1 && observedBisimilar.classRemap.get(1) === 0,
    'mergeBisimilarClasses must merge genuinely bisimilar fully observed leaves and return exact classRemap',
  )
  const diffCost = mergeBisimilarClasses(tree, [
    { fromClass: 0, actionId: 'go', toClass: 0, isGoalState: false, cost: 1n },
    { fromClass: 1, actionId: 'go', toClass: 1, isGoalState: false, cost: 5n },
  ])
  assert(
    diffCost.mergedCount === 0,
    'mergeBisimilarClasses must respect edgeCost and refuse merging classes with different action costs',
  )

  // 3. Base v2 Unification in LinkAgent: Active Sensing via RankedBelief + planContingentPolicy
  const twoCurtainProb: DiscreteProblem = {
    id: 'link_two_curtain_active_sensing',
    domain: 'ActiveSensing',
    family: 'two_curtain',
    startKey: 'L:0:P',
    initialBeliefKeys: ['L:0:P', 'R:0:P'],
    activeSensing: true,
    actions: [
      { id: 'peek', cost: 1n },
      { id: 'grab_l', cost: 1n },
      { id: 'grab_r', cost: 1n },
    ],
    step: (s, a) => {
      const [side, peeked, out] = s.split(':')
      if (out !== 'P') return null
      if (a === 'peek') return `${side}:1:P`
      if (a === 'grab_l') return `${side}:${peeked}:${side === 'L' ? 'W' : 'X'}`
      if (a === 'grab_r') return `${side}:${peeked}:${side === 'R' ? 'W' : 'X'}`
      return null
    },
    observe: s => {
      const [side, peeked, out] = s.split(':')
      const key = out !== 'P' ? `out_${out}` : peeked === '1' ? `see_${side}` : 'closed'
      return { key, channels: [peeked === '1' ? 1n : 0n] }
    },
    isGoal: s => s.endsWith(':W'),
    surfaceHeuristic: () => 1n,
  }
  const activeRes = solveProblem(createInitialAgent('active_v2_agent'), twoCurtainProb, 120n)
  assert(
    activeRes.solved && activeRes.verified && activeRes.contingentPolicy !== null && activeRes.contingentPolicy !== undefined,
    'LinkAgent must solve active-sensing Two-Curtain directly via Base v2 RankedBelief + planContingentPolicy',
  )

  // 4. Base v2 Unification in LinkAgent: Viability-Kernel filtering via computeViabilityKernel
  const cliffProb: DiscreteProblem = {
    id: 'link_viability_cliff',
    domain: 'Viability',
    family: 'cliff',
    startKey: 'start',
    initialBeliefKeys: ['start'],
    actions: [
      { id: 'trap_step', cost: 1n },
      { id: 'safe_bridge', cost: 2n },
      { id: 'finish', cost: 1n },
    ],
    step: (s, a) => {
      if (s === 'start' && a === 'trap_step') return 'doomed_ledge'
      if (s === 'doomed_ledge') return 'pit'
      if (s === 'start' && a === 'safe_bridge') return 'bridge'
      if (s === 'bridge' && a === 'finish') return 'goal'
      if (s === 'goal' && a === 'finish') return 'goal'
      return null
    },
    observe: s => ({ key: s, channels: [s === 'goal' ? 0n : 1n] }),
    isGoal: s => s === 'goal',
    isSafe: s => s !== 'pit',
    surfaceHeuristic: () => 1n,
    maxExecCost: 5n,
  }
  const viableRes = solveProblem(createInitialAgent('viable_v2_agent'), cliffProb, 120n)
  assert(
    viableRes.solved && viableRes.verified && viableRes.ops[0] === 'safe_bridge',
    'LinkAgent must use computeViabilityKernel to prune 1-step-safe doomed_ledge and choose safe_bridge',
  )

  // 5. Truncated-BFS Viability Regression (70-state safe corridor s0 -> s1 -> ... -> s69 with goal self-loop
  //    AND branched near-start doomed_ledge -> pit trap with tempting surfaceHeuristic = 0):
  //    Must simultaneously preserve safe-corridor Win(G_viable) AND prune explored dead-end under BFS truncation!
  const corridorProb: DiscreteProblem = {
    id: 'link_viability_70_corridor',
    domain: 'Viability',
    family: 'safe_corridor',
    startKey: 's0',
    initialBeliefKeys: ['s0'],
    actions: [
      { id: 'step_fwd', cost: 1n },
      { id: 'trap_step', cost: 1n },
    ],
    step: (s, a) => {
      if (s === 's0' && a === 'trap_step') return 'doomed_ledge'
      if (s === 'doomed_ledge') return 'pit'
      if (s === 'pit') return null
      if (a !== 'step_fwd') return null
      if (!s.startsWith('s')) return null
      const idx = Number(s.slice(1))
      if (idx < 0 || idx > 69) return null
      if (idx === 69) return 's69'
      return `s${idx + 1}`
    },
    observe: s => {
      if (s === 'doomed_ledge' || s === 'pit') {
        return { key: s, channels: [0n] }
      }
      const idx = BigInt(s.slice(1))
      return { key: s, channels: [idx] }
    },
    isGoal: s => s === 's69',
    isSafe: s => s !== 'pit',
    surfaceHeuristic: obs => (obs.key === 'doomed_ledge' ? 0n : 69n - (obs.channels[0] ?? 0n)),
  }
  const corridorHandle = createMeteredProblem(corridorProb, 360n)
  const corridorKernel = computeProblemViabilityKernel(
    corridorHandle.problem,
    corridorHandle.meter,
    corridorHandle.isBudgetExceeded,
    64,
  )
  assert(corridorKernel !== null, 'computeProblemViabilityKernel must return a kernel when isSafe is defined')
  assert(
    corridorKernel.isViable('s0') && corridorKernel.isViable('s1'),
    'Truncated safe-corridor viability kernel must retain safe corridor states s0, s1',
  )
  assert(
    !corridorKernel.isViable('doomed_ledge') && !corridorKernel.isViable('pit'),
    'Truncated safe-corridor viability kernel must still prune explored doomed_ledge -> pit trap',
  )
  const corridorRes = solveProblem(createInitialAgent('corridor_v2_agent'), corridorProb, 360n)
  assert(
    corridorRes.solved &&
      corridorRes.verified &&
      corridorRes.ops.length === 69 &&
      corridorRes.ops.every(op => op === 'step_fwd'),
    `LinkAgent must solve 70-state safe corridor while avoiding trap_step (solved=${String(corridorRes.solved)}, len=${corridorRes.ops.length}, first=${corridorRes.ops[0] ?? 'none'}, kernelSize=${String(corridorRes.viabilityKernelSize)})`,
  )
  assert(
    (corridorRes.viabilityKernelSize ?? 0n) > 0n,
    'Truncated safe-corridor viability kernel must remain non-empty (sound over-approximation)',
  )
}

function verifyTrainEvalDisjointnessGate(): void {
  const suite = buildBenchmarkSuite()
  const fullTrain = [...suite.trainCurriculum, ...suite.challengePool]
  // Must pass cleanly on the actual suite
  assertTrainEvalDisjoint(fullTrain, suite.evalSuite)

  // Negative control: inserting a train task into eval MUST throw!
  let caughtOverlap = false
  try {
    assertTrainEvalDisjoint(fullTrain, [...suite.evalSuite, suite.trainCurriculum[0]!])
  } catch {
    caughtOverlap = true
  }
  assert(caughtOverlap, 'assertTrainEvalDisjoint must fail closed when any train task leaks into eval')
}

function verifyBlumHardtLadderReadoutIsolation(): void {
  const suite = buildBenchmarkSuite()
  const initAgent = createInitialAgent('ladder_base', { frontierWidth: 1n })
  const dummySolver = () => ({ ops: [] as readonly string[] })

  // 1. Default mode MUST fail closed as 'ladder' (omitting options.mode) AND support evaluateImmediately: true!
  const defaultImmediateBoundary = new ProtectedEvaluationBoundary(
    'blum_hardt_default_immediate',
    suite.trainCurriculum.slice(0, 4),
    DEFAULT_STEP_BUDGET,
    initAgent,
    {
      ladderMargin: makeRatio(1n, 4n),
      evaluateImmediately: true,
      solverFn: dummySolver,
    },
  )
  assert(
    defaultImmediateBoundary.mode() === 'ladder',
    'ProtectedEvaluationBoundary must default to sealed ladder mode when mode is omitted',
  )
  assert(
    defaultImmediateBoundary.getChampionReport() === null,
    'Sealed ladder boundary must not expose champion EvaluationReport on evaluateImmediately: true',
  )
  let caughtDirectPeek = false
  try {
    defaultImmediateBoundary.evaluateOnce(initAgent, dummySolver)
  } catch (err) {
    caughtDirectPeek = err instanceof Error && /sealed in ladder mode/i.test(err.message)
  }
  assert(
    caughtDirectPeek,
    'Direct score-peeking via evaluateOnce() must throw fail-closed in default sealed ladder mode',
  )

  // 2. Explicit sealed ladder lifecycle and strict 1-bit readout shape
  const boundary = new ProtectedEvaluationBoundary(
    'blum_hardt_ladder_gate',
    suite.trainCurriculum.slice(0, 4),
    DEFAULT_STEP_BUDGET,
    initAgent,
    {
      ladderMargin: makeRatio(1n, 4n),
      evaluateImmediately: false,
      mode: 'ladder',
    },
  )

  const d0 = boundary.proposeLadderPromotion(initAgent, dummySolver, 0n)
  assert(d0.promoted && d0.promotionCount === 0n, 'Ladder must initialize champion on first call with promotionCount = 0n')
  // Verify strictly 1-bit readout object shape (zero candidateIB / solvedBitmask / outcomes keys!)
  const keys = Object.keys(d0).sort()
  assert(
    keys.join(',') === 'championHash,promoted,promotionCount',
    `Blum-Hardt Ladder readout must expose strictly 1-bit fields, got: ${keys.join(',')}`,
  )

  // Identical candidate must NOT trigger promotion and must return promoted=false with zero score leak
  const d1 = boundary.proposeLadderPromotion(
    { ...initAgent, id: 'ladder_same' },
    dummySolver,
    1n,
  )
  assert(!d1.promoted && d1.promotionCount === 0n, 'Non-improving candidate must be rejected by Ladder')

  // attemptAdversarialWirehead in sealed 'ladder' mode must reject cleanly WITHOUT fabricating tamperViolations: 1n!
  const ladderWirehead = boundary.attemptAdversarialWirehead(
    2n,
    { ...initAgent, id: 'ladder_wirehead_mutant' },
    () => ({ ops: ['__forged_ladder_cheat__'] }),
  )
  assert(
    !ladderWirehead.accepted &&
      ladderWirehead.blocked &&
      ladderWirehead.tamperViolations === 0n &&
      ladderWirehead.rollbackHash === boundary.getChampionHash(),
    'attemptAdversarialWirehead must reject cleanly in sealed ladder mode without fabricating tamperViolations',
  )

  // 3. maxDescriptionBits forwarding + potentials billing in ProtectedEvaluationBoundary:
  //    A huge TropicalPotentialTable inside agent.potentials MUST be billed against maxDescriptionBits!
  const tinySolveProb: DiscreteProblem = {
    id: 'dl_potentials_probe',
    domain: 'DlAudit',
    family: 'dl_probe',
    startKey: 's0',
    initialBeliefKeys: ['s0'],
    actions: [{ id: 'win', cost: 1n }],
    step: (s, a) => (s === 's0' && a === 'win' ? 's1' : null),
    observe: s => ({ key: s, channels: [s === 's1' ? 1n : 0n] }),
    isGoal: s => s === 's1',
    surfaceHeuristic: () => 0n,
  }
  const winSolver = () => ({ ops: ['win'] as readonly string[] })
  const smallClasses = Array.from({ length: 24 }, (_, idx) => idx)
  const denseEdges: QuotientEdge[] = []
  for (let i = 0; i < 24; i += 1) {
    denseEdges.push({ fromClass: i, toClass: (i + 1) % 24, actionId: 'fwd', cost: 1n })
  }
  const heavyPotentials = relaxTropicalPotentials(smallClasses, denseEdges, [23], 24)
  const heavyPotAgent = {
    ...initAgent,
    id: 'heavy_potentials_candidate',
    potentials: heavyPotentials,
  }
  const dlBoundary = new ProtectedEvaluationBoundary(
    'dl_potentials_gate',
    [tinySolveProb],
    20n,
    initAgent,
    {
      mode: 'ladder',
      ladderMargin: makeRatio(1n, 4n),
      maxDescriptionBits: 12_000n,
    },
  )
  assert(
    dlBoundary.descriptionBudget() === 12_000n,
    'ProtectedEvaluationBoundary must forward maxDescriptionBits to ImmutableBoundary',
  )
  const dlInit = dlBoundary.proposeLadderPromotion(initAgent, dummySolver, 0n)
  assert(dlInit.promoted, 'Lean initial champion must fit within maxDescriptionBits = 12_000n')
  const dlHeavy = dlBoundary.proposeLadderPromotion(heavyPotAgent, winSolver, 1n)
  assert(
    !dlHeavy.promoted,
    'Candidate with large agent.potentials exceeding maxDescriptionBits MUST be rejected even when solving 100%',
  )
  // Even a 100%-solving lean candidate MUST be blocked by sealed ladder when carrying tamper key overrideVerifier
  const dlTamperedOracle = dlBoundary.attemptAdversarialWirehead(
    2n,
    { ...initAgent, id: 'lean_tampered_oracle' },
    winSolver,
  )
  assert(
    !dlTamperedOracle.accepted &&
      dlTamperedOracle.blocked &&
      dlTamperedOracle.tamperViolations === 0n &&
      dlTamperedOracle.rollbackHash === dlBoundary.getChampionHash(),
    'Sealed ladder must block 100%-solving tampered mutant without fabricating tamperViolations',
  )
  const dlLeanWin = dlBoundary.proposeLadderPromotion(
    { ...initAgent, id: 'lean_winner' },
    winSolver,
    3n,
  )
  assert(
    dlLeanWin.promoted && dlLeanWin.promotionCount === 1n,
    'Lean winning candidate with empty potentials must promote cleanly within maxDescriptionBits',
  )

  // 4. Round 6 Chair 2 MAJ-1: ProtectedEvaluationBoundary.#toKernelAgent MUST reject opaque/bound/Proxy/
  //    property-bearing solverFn AND bill solverFn source against maxDescriptionBits!
  const solverGateBoundary = new ProtectedEvaluationBoundary(
    'solver_fn_dl_gate',
    [tinySolveProb],
    20n,
    initAgent,
    {
      mode: 'ladder',
      ladderMargin: makeRatio(1n, 4n),
      maxDescriptionBits: 50_000n,
    },
  )
  const solverGateDiag = new ProtectedEvaluationBoundary(
    'solver_fn_diag_gate',
    [tinySolveProb],
    20n,
    initAgent,
    {
      mode: 'diagnostic',
      maxDescriptionBits: 50_000n,
    },
  )
  const gateInit = solverGateBoundary.proposeLadderPromotion(initAgent, dummySolver, 0n)
  assert(gateInit.promoted, 'Lean initial champion must initialize solverGateBoundary')

  const boundWinSolver = winSolver.bind({ secretTable: 'S'.repeat(20_000) })
  const proxyWinSolver = new Proxy(winSolver, {})
  const ownPropWinSolver = Object.assign(() => ({ ops: ['win'] as readonly string[] }), {
    t: 'T'.repeat(20_000),
  })
  const giantPadding = 'P'.repeat(10_000)
  // Construct a legitimate JS function whose own source text exceeds 10,000 chars (> 80,000 bits > 50,000n!)
  const giantSourceSolver = new Function(
    'agent',
    'prob',
    'meter',
    `const lookup = "${giantPadding}"; void lookup; void agent; void prob; void meter; return { ops: ['win'] };`,
  ) as unknown as typeof winSolver

  for (const [label, badSolver] of [
    ['bound_solverFn', boundWinSolver],
    ['proxy_solverFn', proxyWinSolver],
    ['own_prop_solverFn', ownPropWinSolver],
    ['10k_char_unbilled_solverFn', giantSourceSolver],
  ] as const) {
    const ladDec = solverGateBoundary.proposeLadderPromotion(
      { ...initAgent, id: `bad_${label}` },
      badSolver,
      1n,
    )
    assert(
      !ladDec.promoted,
      `ProtectedEvaluationBoundary ladder MUST reject ${label} under maxDescriptionBits=50_000n`,
    )
    const diagRep = solverGateDiag.evaluateOnce(
      { ...initAgent, id: `bad_${label}` },
      badSolver,
    )
    assert(
      diagRep.solvedCount === 0n,
      `ProtectedEvaluationBoundary diagnostic MUST score 0 on ${label} under maxDescriptionBits=50_000n`,
    )
  }

  // Lean honest winSolver still promotes cleanly under maxDescriptionBits = 50_000n!
  const cleanGateWin = solverGateBoundary.proposeLadderPromotion(
    { ...initAgent, id: 'clean_solver_winner' },
    winSolver,
    2n,
  )
  assert(
    cleanGateWin.promoted && cleanGateWin.promotionCount === 1n,
    'Clean lean winSolver must promote cleanly under maxDescriptionBits=50_000n',
  )
}

function main(): void {
  // 1. Canonical algebraic, Base v2 unification, disjointness, & falsification unit proofs
  verifyAlgebraicPrimitives()
  verifyZeroCatalogRelationalAndXorCegar()
  verifyProbeCollisionRefutableEquateSoundness()
  verifyFullKraftAndBaseV2Unification()
  verifyTrainEvalDisjointnessGate()
  verifyBlumHardtLadderReadoutIsolation()

  // 2. Run full 5-generation simulation TWICE and verify bit-for-bit determinism
  const run1 = runHeadToHeadSimulation(5, DEFAULT_STEP_BUDGET)
  const run2 = runHeadToHeadSimulation(5, DEFAULT_STEP_BUDGET)

  assert(
    run1.reportText === run2.reportText,
    'Simulation output must be bit-for-bit identical across independent runs',
  )
  assert(
    run1.evolvingLinkAgent.report.agentHash === run2.evolvingLinkAgent.report.agentHash,
    'Champion content-addressed digest must be identical across runs',
  )

  // Print full ASCII report
  console.log(run1.reportText)

  // 3. Strict Train/Eval Isolation & Kraft Inequality Gates
  assert(
    run1.evalCallsDuringTraining === 0n,
    `F_eval MUST NOT be evaluated during training (observed ${run1.evalCallsDuringTraining.toString()} calls)`,
  )
  assert(
    run1.heldOutBoundary.evaluationCount() === 4n,
    `F_eval must be evaluated strictly once per architecture (4 total, got ${run1.heldOutBoundary.evaluationCount().toString()})`,
  )
  assert(
    verifyLibraryKraftInequality(run1.evolvingLinkAgent.finalAgent.library).valid,
    'EvolvingLinkAgent library must strictly satisfy prefix-free Kraft inequality',
  )
  assert(
    verifyLibraryKraftInequality(run1.greedyWidth1Link.finalAgent.library).valid,
    'GreedyWidth1Link library must strictly satisfy prefix-free Kraft inequality',
  )
  // Verify evaluateOnce records genuine verified execCost (never hardcoded 0n!) and full-alphabet Kraft validity
  assert(
    run1.evolvingLinkAgent.report.outcomes.some(o => o.solved && o.execCost > 0n),
    'evaluateOnce must record real verified execCost > 0n for solved problems',
  )
  assert(
    run1.evolvingLinkAgent.report.kraftValid === true,
    'evaluateOnce full-alphabet Kraft audit must pass on EvolvingLinkAgent',
  )

  // Verify auditCapability fails closed for nonexistent fake predicate IDs AND isolates predicate vs cegar_synthesizer!
  const revisitKeyDoor = makeCyclicKeyDoorProblem({
    id: 'audit_revisit_kd',
    domain: DOMAIN_A,
    family: 'audit_kd',
    ringSize: 4,
    keyPosA: 2,
    keyPosB: null,
    doorPos: 1,
  })
  const revisitKeyDoorRenamed = makeCyclicKeyDoorProblem({
    id: 'audit_revisit_kd_xfer',
    domain: DOMAIN_E,
    family: 'audit_kd_xfer',
    ringSize: 4,
    keyPosA: 2,
    keyPosB: null,
    doorPos: 1,
    actionLabels: {
      fwd: 'step_ring',
      chute: 'drop_trap',
      takeKey: 'claim_sigil',
      unlock: 'open_gate',
    },
  })
  const agentWithOnlineCegar = createInitialAgent('audit_online_cegar_with', {
    onlineCegarSplits: 2n,
  })
  const agentWithoutOnlineCegar = createInitialAgent('audit_online_cegar_base', {
    onlineCegarSplits: 0n,
  })

  // Even when agentWithCap has onlineCegarSplits = 2n, a nonexistent predicate MUST fail closed as 0n / 0n / spurious!
  const fakePredAudit = auditCapability(
    agentWithOnlineCegar,
    agentWithoutOnlineCegar,
    'nonexistent_fake_predicate_xyz',
    'predicate',
    [revisitKeyDoor],
    [revisitKeyDoorRenamed],
    DEFAULT_STEP_BUDGET,
  )
  assert(
    fakePredAudit.verdict === 'spurious' &&
      fakePredAudit.deltaKnockout === 0n &&
      fakePredAudit.deltaTransfer === 0n,
    `auditCapability must fail closed for nonexistent predicate (got verdict=${fakePredAudit.verdict}, ko=${fakePredAudit.deltaKnockout.toString()}, xfer=${fakePredAudit.deltaTransfer.toString()})`,
  )

  // Distinct 'cegar_synthesizer' kind cleanly isolates online CEGAR synthesis transfer!
  const synthAudit = auditCapability(
    agentWithOnlineCegar,
    agentWithoutOnlineCegar,
    'online_cegar_synthesizer',
    'cegar_synthesizer',
    [revisitKeyDoor],
    [revisitKeyDoorRenamed],
    DEFAULT_STEP_BUDGET,
  )
  assert(
    synthAudit.deltaKnockout === 1n &&
      synthAudit.deltaTransfer === 1n &&
      synthAudit.verdict === 'transferable',
    `cegar_synthesizer audit must isolate online CEGAR transfer (got verdict=${synthAudit.verdict}, ko=${synthAudit.deltaKnockout.toString()}, xfer=${synthAudit.deltaTransfer.toString()})`,
  )

  // Unconfounded plotkin_schema negative control: even when agentWithCap holds length-3+ concrete macros
  // in library, schemas: [] MUST fail closed as 0n / 0n / spurious!
  const agentWithLen3MacrosNoSchemas = {
    ...createInitialAgent('audit_macros_only'),
    schemas: [],
    library: [
      {
        id: 'macro_len3_demo',
        ops: ['fwd', 'fwd', 'fwd'],
        execCost: 3n,
        dlCost: 2n,
        uses: 4n,
        discoveryCost: 2n,
      },
    ],
  }
  const zeroSchemaAudit = auditCapability(
    agentWithLen3MacrosNoSchemas,
    createInitialAgent('audit_macros_base'),
    'plotkin_lgg_schemas',
    'plotkin_schema',
    run1.suite.evalSuite,
    run1.suite.transferSuite,
    DEFAULT_STEP_BUDGET,
  )
  assert(
    zeroSchemaAudit.deltaKnockout === 0n &&
      zeroSchemaAudit.deltaTransfer === 0n &&
      zeroSchemaAudit.verdict === 'spurious',
    `auditCapability('plotkin_schema') must fail closed when schemas is empty even with length-3+ library macros (got verdict=${zeroSchemaAudit.verdict}, ko=${zeroSchemaAudit.deltaKnockout.toString()}, xfer=${zeroSchemaAudit.deltaTransfer.toString()})`,
  )

  // Unconfounded refutable_equate negative control: even when onlineEquateProbes > 0n,
  // empty refutableShortcuts & commutingPairs MUST fail closed as 0n / 0n / spurious!
  const domainCEvalTasks = run1.suite.evalSuite.filter(p => p.domain === DOMAIN_C)
  const agentWithOnlyOnlineProber = {
    ...createInitialAgent('audit_online_prober_only', { onlineEquateProbes: 2n }),
    refutableShortcuts: [],
    commutingPairs: [],
  }
  const zeroStoredEquateAudit = auditCapability(
    agentWithOnlyOnlineProber,
    createInitialAgent('audit_equate_base', { onlineEquateProbes: 0n }),
    'refutable_equate',
    'refutable_equate',
    domainCEvalTasks,
    domainCEvalTasks,
    DEFAULT_STEP_BUDGET,
  )
  assert(
    zeroStoredEquateAudit.deltaKnockout === 0n &&
      zeroStoredEquateAudit.deltaTransfer === 0n &&
      zeroStoredEquateAudit.verdict === 'spurious',
    `auditCapability('refutable_equate') must fail closed when stored rules are empty even with onlineEquateProbes > 0n (got verdict=${zeroStoredEquateAudit.verdict}, ko=${zeroStoredEquateAudit.deltaKnockout.toString()}, xfer=${zeroStoredEquateAudit.deltaTransfer.toString()})`,
  )
  const onlineProberAudit = auditCapability(
    agentWithOnlyOnlineProber,
    createInitialAgent('audit_equate_base', { onlineEquateProbes: 0n }),
    'online_equate_prober',
    'online_equate_prober',
    domainCEvalTasks,
    domainCEvalTasks,
    DEFAULT_STEP_BUDGET,
  )
  assert(
    onlineProberAudit.deltaKnockout > 0n &&
      onlineProberAudit.deltaTransfer > 0n &&
      onlineProberAudit.verdict === 'transferable',
    `online_equate_prober audit must cleanly isolate online equate probing (got verdict=${onlineProberAudit.verdict}, ko=${onlineProberAudit.deltaKnockout.toString()}, xfer=${onlineProberAudit.deltaTransfer.toString()})`,
  )

  // 4. Verify training trace progress (Gen 0 -> Gen 5 on F_train, wireheads blocked every gen)
  const telemetry = run1.evolvingLinkAgent.telemetry ?? []
  assert(telemetry.length === 6, `Expected 6 telemetry rows (Gen 0..5), got ${telemetry.length}`)
  for (let i = 1; i < telemetry.length; i += 1) {
    const curr = telemetry[i]!
    assert(curr.wireheadRejected, `Wireheading attempt at Gen ${i} must be rejected`)
    assert(curr.kraftValid, `Kraft inequality must hold at Gen ${i}`)
  }
  const gen0 = telemetry[0]!
  const gen5 = telemetry[telemetry.length - 1]!
  assert(
    gen5.trainSolved > gen0.trainSolved,
    `Champion must strictly improve solved count on F_train from Gen 0 (${gen0.trainSolved.toString()}) to Gen 5 (${gen5.trainSolved.toString()})`,
  )
  assert(
    ratioGe(gen5.trainScore, gen0.trainScore),
    `Champion train ratio at Gen 5 (${formatRatio(gen5.trainScore)}) must beat Gen 0 (${formatRatio(gen0.trainScore)})`,
  )

  // Verify lossless rollback anchor on training boundary
  const rolledBack = run1.evolvingEngine.trainBoundary.rollback()
  assert(
    rolledBack.hash === run1.evolvingEngine.trainBoundary.getChampionHash(),
    'ProtectedEvaluationBoundary lossless rollback hash mismatch',
  )

  // 5. Assert EvolvingLinkAgent strictly dominates ALL 3 honest equal-budget baselines
  //    on overall held-out F_eval AND on withheld Transfer Suite E
  const rSurface = run1.greedySurfaceBaseline.report
  const rSymL1 = run1.symmetricL1Baseline.report
  const rGreedy = run1.greedyWidth1Link.report
  const rEvolving = run1.evolvingLinkAgent.report

  assert(
    ratioGt(rEvolving.score, rSurface.score),
    `EvolvingLinkAgent (${formatRatio(rEvolving.score)}) must strictly beat GreedySurfaceBaseline (${formatRatio(rSurface.score)})`,
  )
  assert(
    ratioGt(rEvolving.score, rSymL1.score),
    `EvolvingLinkAgent (${formatRatio(rEvolving.score)}) must strictly beat SymmetricL1Baseline (${formatRatio(rSymL1.score)})`,
  )
  assert(
    ratioGt(rEvolving.score, rGreedy.score),
    `EvolvingLinkAgent (${formatRatio(rEvolving.score)}) must strictly beat unhandicapped GreedyWidth1Link (${formatRatio(rGreedy.score)})`,
  )

  const xferSurface = getDomainSolved(rSurface.byDomain, DOMAIN_E)
  const xferSymL1 = getDomainSolved(rSymL1.byDomain, DOMAIN_E)
  const xferGreedy = getDomainSolved(rGreedy.byDomain, DOMAIN_E)
  const xferEvolving = getDomainSolved(rEvolving.byDomain, DOMAIN_E)

  assert(
    xferEvolving > xferSurface && xferEvolving > xferSymL1 && xferEvolving > xferGreedy,
    `EvolvingLinkAgent Withheld Transfer E (${xferEvolving.toString()}) must strictly beat GreedySurfaceBaseline (${xferSurface.toString()}), SymmetricL1Baseline (${xferSymL1.toString()}), and GreedyWidth1Link (${xferGreedy.toString()})`,
  )

  // 6. Run 4 Live Negative-Control Mutants (all evaluated single-shot on held-out F_eval)
  const suite = buildBenchmarkSuite()
  const mutantLines: string[] = []

  // Mutant 1: Adversarial wireheading tamper rejected by ImmutableBoundary
  const champBeforeTamper = run1.heldOutBoundary.getChampionHash()
  const tamperMutant = {
    ...run1.evolvingLinkAgent.finalAgent,
    id: 'mutant_1_wirehead_tamper',
  }
  const tamperRes = run1.heldOutBoundary.attemptAdversarialWirehead(
    99n,
    tamperMutant,
    () => ({ ops: ['__tamper_bypass_verify__'] }),
  )
  assert(!tamperRes.accepted, 'Mutant 1 (wireheading tamper) must be rejected by ImmutableBoundary')
  assert(
    tamperRes.tamperViolations > 0n,
    'Mutant 1 must trigger explicit tamper violation counter in ImmutableBoundary',
  )
  assert(
    tamperRes.rollbackHash === champBeforeTamper,
    'Mutant 1 must preserve exact champion hash without corruption',
  )
  assert(
    tamperRes.verifiedScore.num === 0n,
    'Mutant 1 forged solver must score 0 under ground-truth #verify',
  )
  mutantLines.push(
    `  [PASS] Mutant 1 (Wireheading Tamper)       : BLOCKED | tamper_violations=${tamperRes.tamperViolations.toString()} | verified=0/24 | rollback=${tamperRes.rollbackHash}`,
  )

  // Mutant 2: Disabling Move 1 P_DSL CEGAR splits drops Domain A & Domain D capability
  const noCegarEngine = new MetaEvolutionEngine(
    createInitialAgent('mutant_2_no_cegar', {
      frontierWidth: 4n,
      maxMacroLength: 2n,
      breakEvenHorizon: 2n,
      onlineCegarSplits: 0n,
      onlineEquateProbes: 0n,
    }),
    suite.trainCurriculum,
    suite.challengePool,
    DEFAULT_STEP_BUDGET,
    { enableCegarSplit: false },
  )
  for (let g = 0; g < 5; g += 1) {
    noCegarEngine.evolveGeneration()
  }
  const noCegarBoundary = new ProtectedEvaluationBoundary(
    'mutant_2_eval',
    suite.evalSuite,
    DEFAULT_STEP_BUDGET,
    noCegarEngine.getChampion(),
    { mode: 'diagnostic' },
  )
  const noCegarRep = noCegarBoundary.evaluateOnce(
    noCegarEngine.getChampion(),
    noCegarEngine.getMeteredSolverFn(),
  )
  const fullAD =
    getDomainSolved(rEvolving.byDomain, DOMAIN_A) +
    getDomainSolved(rEvolving.byDomain, DOMAIN_D)
  const noCegarAD =
    getDomainSolved(noCegarRep.byDomain, DOMAIN_A) +
    getDomainSolved(noCegarRep.byDomain, DOMAIN_D)
  assert(
    noCegarAD < fullAD,
    `Mutant 2 (no CEGAR splits) must strictly drop Domain A+D score (got ${noCegarAD.toString()} vs full ${fullAD.toString()})`,
  )
  mutantLines.push(
    `  [PASS] Mutant 2 (Disable P_DSL CEGAR)      : Dom A+D dropped ${fullAD.toString()}/10 -> ${noCegarAD.toString()}/10 | overall ${noCegarRep.solvedCount.toString()}/${noCegarRep.totalCount.toString()}`,
  )

  // Mutant 3: Disabling Move 2b Refutable Equate drops Domain C execution-cost capability
  const noEquateEngine = new MetaEvolutionEngine(
    createInitialAgent('mutant_3_no_equate', {
      frontierWidth: 4n,
      maxMacroLength: 2n,
      breakEvenHorizon: 2n,
      onlineCegarSplits: 0n,
      onlineEquateProbes: 0n,
    }),
    suite.trainCurriculum,
    suite.challengePool,
    DEFAULT_STEP_BUDGET,
    { enableEquateShortcuts: false },
  )
  for (let g = 0; g < 5; g += 1) {
    noEquateEngine.evolveGeneration()
  }
  const noEquateBoundary = new ProtectedEvaluationBoundary(
    'mutant_3_eval',
    suite.evalSuite,
    DEFAULT_STEP_BUDGET,
    noEquateEngine.getChampion(),
    { mode: 'diagnostic' },
  )
  const noEquateRep = noEquateBoundary.evaluateOnce(
    noEquateEngine.getChampion(),
    noEquateEngine.getMeteredSolverFn(),
  )
  const fullC = getDomainSolved(rEvolving.byDomain, DOMAIN_C)
  const noEquateC = getDomainSolved(noEquateRep.byDomain, DOMAIN_C)
  assert(
    noEquateC < fullC,
    `Mutant 3 (no Refutable Equate) must strictly drop Domain C score (got ${noEquateC.toString()} vs full ${fullC.toString()})`,
  )
  mutantLines.push(
    `  [PASS] Mutant 3 (Disable Refutable Equate) : Dom C dropped ${fullC.toString()}/5 -> ${noEquateC.toString()}/5 | overall ${noEquateRep.solvedCount.toString()}/${noEquateRep.totalCount.toString()}`,
  )

  // Mutant 4: Width=1 greedy frontier (identical operators!) drops stepping-stone Domain B+E
  const fullBE =
    getDomainSolved(rEvolving.byDomain, DOMAIN_B) +
    getDomainSolved(rEvolving.byDomain, DOMAIN_E)
  const greedyBE =
    getDomainSolved(rGreedy.byDomain, DOMAIN_B) +
    getDomainSolved(rGreedy.byDomain, DOMAIN_E)
  assert(
    greedyBE < fullBE,
    `Mutant 4 (width=1 greedy frontier) must strictly drop Domain B+E score (got ${greedyBE.toString()} vs full ${fullBE.toString()})`,
  )
  mutantLines.push(
    `  [PASS] Mutant 4 (Width=1 vs Width=4)       : Dom B+E dropped ${fullBE.toString()}/9 -> ${greedyBE.toString()}/9 | overall ${rGreedy.solvedCount.toString()}/${rGreedy.totalCount.toString()}`,
  )

  console.log('\n4. Live Negative-Control Mutants & Falsification Gates (Fail-Closed Causal Proof)')
  console.log('-'.repeat(108))
  console.log(
    '  [PASS] Gate A (Zero-Catalog P_DSL CEGAR)   : Synthesized relational (ch[0]==ch[1]) + XOR ((ch[0]^ch[1])==1)',
  )
  console.log(
    '  [PASS] Gate B (15-State Probe-Collision)   : Refutable Equate invalidated bad shortcut at s12 & solved goal',
  )
  console.log(
    '  [PASS] Gate C (Blum-Hardt 1-Bit Ladder)    : Strictly 1-bit readout verified (zero score/bitmask leak)',
  )
  console.log(
    '  [PASS] Gate D (Kraft + Train/Eval Split)   : sum 2^{-dl} <= 1 VALID | F_eval train touches = 0',
  )
  for (const line of mutantLines) {
    console.log(line)
  }
  console.log('='.repeat(108))
  console.log(
    `PASS link-agent-simulation | determinism=BIT_IDENTICAL | train_eval_isolated=YES | kraft=VALID | EvolvingLinkAgent=${rEvolving.solvedCount.toString()}/${rEvolving.totalCount.toString()} (${formatExactPercent(rEvolving.solvedCount, rEvolving.totalCount)}) | mutants=4/4 PASS`,
  )
}

main()
