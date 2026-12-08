/**
 * Standalone Fail-Closed Verification Suite for:
 * 1. Typed Executable IR (`Expr`) & Bounded Deterministic Interpreter (`evalExpr`).
 * 2. E-Graph Equality Saturation (`EGraph`), Congruence Closure, Pattern Matching, & Cost Extraction.
 * 3. DreamCoder-Style Wake-Sleep Library Compression with Honest Three-Shortcut Accounting
 *    (pure macro renaming keeps executionShortcutRatio === 1.0; e-graph simplification achieves > 1.0).
 * 4. Unified Artifact Registry (U = S u R u A u P u M u K u Sigma), Autonomous Problem Detectors,
 *    POET Problem Transformations, and Competence-Frontier Priority Scorer.
 * 5. Protected Evaluation Kernel & Ground-Truth 5-Family Procedural Ablation Matrix
 *    proving strict held-out I_B lift across generations and 100% rejection + lossless rollback
 *    of every adversarial, metric-hacking, regressing, or crashing mutant candidate.
 *
 * Strictly deterministic (zero Math.random).
 */

import assert from 'node:assert/strict'
import {
  EGraph,
  STANDARD_ARITHMETIC_RULES,
  antiUnify,
  compressOperatorLibrary,
  defaultNodeCost,
  evalExpr,
  exprApply,
  exprCompose,
  exprCond,
  exprConst,
  exprLambda,
  exprLoop,
  exprStaticCost,
  exprVar,
  exprVerify,
  optimizeExprWithEGraph,
  type Expr,
  type VerifiedTrace,
} from '../../code/abstract/egraph-and-library'
import {
  ArtifactStore,
  competenceFrontierWeight,
  detectProblems,
  scoreProblemPriority,
  transformProblem,
} from '../../code/recurse/protected-kernel'
import {
  DEFAULT_BENCHMARK_BUDGET,
  runAblationBenchmarks,
} from '../../code/recurse/benchmarks'

function verifyExecutableIR(): void {
  // 1. All 8 Expr constructs: Constant, Variable, Apply, Compose, Conditional, Loop, Lambda, Verify
  const incFn = exprLambda(['x'], exprApply('add', [exprVar('x'), exprConst(1)]))
  const dblFn = exprLambda(['x'], exprApply('mul', [exprVar('x'), exprConst(2)]))
  const pipeline = exprCompose([incFn, dblFn])
  const pipedCall = exprApply('call', [pipeline, exprVar('seed')])

  const guarded = exprVerify(
    exprCond(
      exprApply('gt', [pipedCall, exprConst(10)]),
      exprLoop(
        exprConst(4),
        pipedCall,
        'acc',
        'i',
        exprApply('add', [exprVar('acc'), exprVar('i')]),
      ),
      exprConst(-1),
    ),
    exprApply('gte', [exprVar('out'), exprConst(20)]),
    'out',
    'output_at_least_20',
  )

  // seed = 7 -> (7 + 1) * 2 = 16 > 10 -> 16 + (0 + 1 + 2 + 3) = 22 >= 20
  const okRes = evalExpr(guarded, { seed: 7 }, { maxSteps: 500 })
  assert.equal(okRes.ok, true, 'Valid IR program must evaluate cleanly')
  assert.equal(okRes.value, 22, 'Expected exact result 22 from Compose + Cond + Loop + Verify')
  assert.equal(okRes.verificationChecks, 1, 'Verify node must execute exactly 1 check')
  assert.ok(okRes.stepsUsed > 0 && okRes.stepsUsed <= 500)

  // Negative control 1: Verify fails closed when postcondition is violated (seed = 2 -> 6 <= 10 -> -1 < 20)
  const failVerify = evalExpr(guarded, { seed: 2 }, { maxSteps: 500 })
  assert.equal(failVerify.ok, false, 'Verify node must fail closed when postcondition fails')
  assert.equal(failVerify.error, 'verification_failed')

  // Negative control 2: Strict step budget enforcement
  const hugeLoop = exprLoop(
    exprConst(5000),
    exprConst(0),
    'acc',
    'i',
    exprApply('add', [exprVar('acc'), exprConst(1)]),
  )
  const budgetRes = evalExpr(hugeLoop, {}, { maxSteps: 50 })
  assert.equal(budgetRes.ok, false, 'Interpreter must halt cleanly when step budget is exceeded')
  assert.equal(budgetRes.error, 'step_budget_exceeded')
}

function verifyEGraphSaturationAndCongruence(): void {
  // 1. Direct Congruence Closure Test: a == b => f(a) == f(b) => g(f(a)) == g(f(b))
  const egCong = new EGraph()
  const a = egCong.addNode('var:a', [])
  const b = egCong.addNode('var:b', [])
  const fa = egCong.addNode('apply:f', [a])
  const fb = egCong.addNode('apply:f', [b])
  const gfa = egCong.addNode('apply:g', [fa])
  const gfb = egCong.addNode('apply:g', [fb])
  assert.equal(egCong.areEquivalent(fa, fb), false)
  assert.equal(egCong.areEquivalent(gfa, gfb), false)

  egCong.union(a, b)
  const merges = egCong.rebuild()
  assert.ok(merges >= 2, `Congruence rebuild must propagate merges upward (got ${merges})`)
  assert.equal(egCong.areEquivalent(fa, fb), true, 'Congruence closure must merge f(a) and f(b)')
  assert.equal(egCong.areEquivalent(gfa, gfb), true, 'Nested congruence closure must merge g(f(a)) and g(f(b))')

  // Negative control mutant: without rebuild(), congruence does NOT merge f(a) and f(b)
  const egNoRebuild = new EGraph()
  const a2 = egNoRebuild.addNode('var:a', [])
  const b2 = egNoRebuild.addNode('var:b', [])
  const fa2 = egNoRebuild.addNode('apply:f', [a2])
  const fb2 = egNoRebuild.addNode('apply:f', [b2])
  egNoRebuild.union(a2, b2)
  assert.equal(
    egNoRebuild.areEquivalent(fa2, fb2),
    false,
    'Negative control: skipping rebuild must fail congruence closure',
  )

  // 2. Algebraic optimization tests: x * 2 -> x + x
  const mulTwo = exprApply('mul', [exprVar('x'), exprConst(2)])
  const optMulTwo = optimizeExprWithEGraph(mulTwo, STANDARD_ARITHMETIC_RULES)
  assert.equal(optMulTwo.originalCost, 7, 'mul(x, 2) static cost must be 5 + 1 + 1 = 7')
  assert.equal(optMulTwo.optimizedCost, 4, 'add(x, x) static cost must be 2 + 1 + 1 = 4')
  assert.equal(optMulTwo.optimizedExpr.kind, 'apply')
  if (optMulTwo.optimizedExpr.kind === 'apply') {
    assert.equal(optMulTwo.optimizedExpr.op, 'add')
  }
  for (const xVal of [-11, 0, 5, 19]) {
    assert.equal(
      evalExpr(mulTwo, { x: xVal }).value,
      evalExpr(optMulTwo.optimizedExpr, { x: xVal }).value,
      'E-Graph rewrite must preserve exact semantics for mul(x, 2)',
    )
  }

  // 3. Distributivity factoring: (a * b) + (a * c) -> a * (b + c)
  const unfactored = exprApply('add', [
    exprApply('mul', [exprVar('a'), exprVar('b')]),
    exprApply('mul', [exprVar('a'), exprVar('c')]),
  ])
  const optFactored = optimizeExprWithEGraph(unfactored, STANDARD_ARITHMETIC_RULES)
  assert.equal(optFactored.originalCost, 16)
  assert.equal(optFactored.optimizedCost, 10, 'Factoring must drop cost from 16 to 10')
  assert.equal(
    evalExpr(unfactored, { a: 3, b: 7, c: 11 }).value,
    evalExpr(optFactored.optimizedExpr, { a: 3, b: 7, c: 11 }).value,
  )

  // 4. Identity & division cancellation: div(mul(add(x, 0), 2), 2) + sub(y, y) -> x
  const cancelExpr = exprApply('add', [
    exprApply('div', [
      exprApply('mul', [exprApply('add', [exprVar('x'), exprConst(0)]), exprConst(2)]),
      exprConst(2),
    ]),
    exprApply('sub', [exprVar('y'), exprVar('y')]),
  ])
  const optCancel = optimizeExprWithEGraph(cancelExpr, STANDARD_ARITHMETIC_RULES)
  assert.equal(optCancel.optimizedCost, 1, 'Full cancellation must reduce expression to single variable x (cost 1)')
  assert.deepEqual(optCancel.optimizedExpr, exprVar('x'))
}

function verifyDreamCoderCompressionAndHonestShortcuts(): {
  readonly pureMacroDlBefore: number
  readonly pureMacroDlAfter: number
  readonly pureSearchShortcut: number
  readonly pureExecShortcut: number
  readonly egraphExecShortcut: number
} {
  // 1. Pure Macro Renaming (NO e-graph rules): MUST compress DL & search, and keep executionShortcutRatio === 1.0!
  const pureTraces: VerifiedTrace[] = [
    { id: 'p1', actions: ['up', 'right', 'grab', 'down', 'left', 'up', 'right', 'grab'] },
    { id: 'p2', actions: ['up', 'right', 'grab', 'unlock', 'up', 'right', 'grab', 'exit'] },
    { id: 'p3', actions: ['left', 'up', 'right', 'grab', 'down', 'up', 'right', 'grab'] },
    { id: 'p4', actions: ['up', 'right', 'grab', 'up', 'right', 'grab', 'unlock'] },
  ]
  const pureReport = compressOperatorLibrary(pureTraces, {
    lambdaSearch: 0.5,
    lambdaExec: 1.0,
    minOccurrences: 2,
    minSubsequenceLength: 2,
    maxSubsequenceLength: 4,
  })

  assert.ok(pureReport.learnedMacros.length >= 1, 'Wake-sleep must mine recurring macro sequence')
  assert.ok(
    pureReport.dlTotalAfter < pureReport.dlTotalBefore,
    `Total MDL DL(L) + sum DL(p_i | L) must strictly decrease (${pureReport.dlTotalAfter.toFixed(2)} < ${pureReport.dlTotalBefore.toFixed(2)})`,
  )
  assert.ok(
    pureReport.objectiveAfter < pureReport.objectiveBefore,
    'Extended MDL J(L) must strictly decrease',
  )
  assert.ok(
    pureReport.shortcuts.representationShortcutRatio > 1.0,
    'Representational shortcut ratio must be > 1.0',
  )
  assert.ok(
    pureReport.shortcuts.searchShortcutRatio > 1.0,
    'Search shortcut ratio must be > 1.0',
  )
  assert.equal(
    pureReport.shortcuts.executionShortcutRatio,
    1.0,
    'HONESTY GATE: pure macro renaming must keep executionShortcutRatio === 1.0 (zero fake execution savings)',
  )
  assert.equal(pureReport.shortcuts.pureMacroHonestExecutionPreserved, true)

  // 2. Algebraic E-Graph + Anti-Unification Compression: true primitive execution shortcut > 1.0!
  const exprA: Expr = exprApply('add', [
    exprApply('mul', [exprVar('x'), exprConst(2)]),
    exprConst(1),
  ])
  const exprB: Expr = exprApply('add', [
    exprApply('mul', [exprVar('y'), exprConst(2)]),
    exprConst(1),
  ])
  const au = antiUnify(exprA, exprB)
  assert.equal(au.holes.length, 1, 'Anti-unification of add(mul(x,2),1) and add(mul(y,2),1) must extract 1 hole')
  assert.ok(au.sharedNodes >= 4)

  const algebraicTraces: VerifiedTrace[] = [
    { id: 'alg1', actions: ['load', 'mul2', 'inc', 'store', 'load', 'mul2', 'inc'], expr: exprA },
    { id: 'alg2', actions: ['load', 'mul2', 'inc', 'store', 'load', 'mul2', 'inc'], expr: exprB },
  ]
  const algebraicReport = compressOperatorLibrary(algebraicTraces, {
    egraphRules: STANDARD_ARITHMETIC_RULES,
    opCost: defaultNodeCost,
  })
  assert.ok(
    algebraicReport.parameterizedAbstractions.length >= 1,
    'Wake-sleep must produce parameterized Lambda abstraction via anti-unification',
  )
  assert.ok(
    algebraicReport.shortcuts.executionShortcutRatio > 1.0,
    `Algebraic E-Graph simplification must produce genuine primitive execution shortcut > 1.0 (got ${algebraicReport.shortcuts.executionShortcutRatio.toFixed(4)})`,
  )
  assert.ok(
    algebraicReport.primitiveExecCostAfter < algebraicReport.primitiveExecCostBefore,
    'Primitive execution cost must strictly drop only after E-Graph simplification',
  )

  // 3. Negative control: singleton non-repeating traces must refuse useless library bloat
  const singletonReport = compressOperatorLibrary([
    { id: 'uniq1', actions: ['a', 'b', 'c', 'd', 'e'] },
  ])
  assert.equal(singletonReport.learnedMacros.length, 0, 'MDL must reject non-repeating singleton macros')

  return {
    pureMacroDlBefore: pureReport.dlTotalBefore,
    pureMacroDlAfter: pureReport.dlTotalAfter,
    pureSearchShortcut: pureReport.shortcuts.searchShortcutRatio,
    pureExecShortcut: pureReport.shortcuts.executionShortcutRatio,
    egraphExecShortcut: algebraicReport.shortcuts.executionShortcutRatio,
  }
}

function verifyArtifactStoreAndAutonomousProblemGenerator(): void {
  // 1. Unified ArtifactStore covering all 7 sets U = S u R u A u P u M u K u Sigma + architecture
  const store = new ArtifactStore()
  const sArt = store.put({ id: 's0', kind: 'state', confidence: 1.0, payload: { pos: [0, 0] } })
  const rArt = store.put({ id: 'r0', kind: 'representation', dependencies: [sArt.id], confidence: 0.9, payload: { encoder: 'grid_xy' } })
  const aArt = store.put({ id: 'a0', kind: 'operator', dependencies: [rArt.id], confidence: 0.95, payload: { macro: ['up', 'right'] } })
  const pArt = store.put({ id: 'p0', kind: 'problem', dependencies: [sArt.id, rArt.id], confidence: 0.85, payload: { goal: 'door' } })
  const mArt = store.put({ id: 'm0', kind: 'model', dependencies: [rArt.id, aArt.id], confidence: 0.8, payload: { transitionErr: 0.05 } })
  const kArt = store.put({ id: 'k0', kind: 'knowledge', dependencies: [mArt.id, pArt.id], confidence: 0.92, payload: { invariant: 'hasKey' } })
  const sigArt = store.put({ id: 'sig0', kind: 'solver', dependencies: [aArt.id, mArt.id, kArt.id], confidence: 0.93, payload: { planner: 'cegar_astar' } })
  const archArt = store.put({ id: 'arch0', kind: 'architecture', dependencies: [sigArt.id], confidence: 0.94, payload: { gen: 1 } })

  assert.deepEqual(
    store.coveredUniverseSets(),
    ['A', 'A_t', 'K', 'M', 'P', 'R', 'S', 'Σ'],
    'ArtifactStore must cover all 7 universe sets plus architecture',
  )
  assert.equal(archArt.version, 1)
  const archV2 = store.put({ id: 'arch0', kind: 'architecture', dependencies: [sigArt.id], confidence: 0.96, payload: { gen: 2 } })
  assert.equal(archV2.version, 2)
  assert.equal(store.history('arch0').length, 2, 'Versions must remain immutable in history')
  assert.ok(store.dependencyClosure('arch0').includes('s0'), 'Transitive dependency closure must reach s0')

  // Negative control: dangling dependency must throw fail-closed
  assert.throws(
    () => store.put({ id: 'bad', kind: 'problem', dependencies: ['nonexistent_dep'], confidence: 0.5, payload: {} }),
    /missing dependency/i,
  )

  // Immutability check: frozen payload cannot be mutated
  assert.throws(() => {
    ;(sArt.payload as { pos: number[] }).pos = [9, 9]
  }, TypeError)

  // Lossless snapshot & restore
  const snap = store.snapshot()
  store.put({ id: 'temp_ephemeral', kind: 'knowledge', confidence: 0.5, payload: { note: 'discard' } })
  assert.ok(store.get('temp_ephemeral') !== undefined)
  store.restore(snap)
  assert.equal(store.get('temp_ephemeral'), undefined, 'Snapshot restore must roll back store cleanly')

  // 2. All 6 Autonomous Problem Detectors
  const detected = detectProblems({
    discrepancies: [{ domain: 'graph', currentState: 'c0', targetState: 'c7', estimatedDistance: 7 }],
    predictionErrors: [{ domain: 'grid', state: 's1', action: 'east', predictedNext: 's2', observedNext: 's1', errorMagnitude: 1.0 }],
    actionTraces: [
      { domain: 'hanoi', traceId: 'h1', actions: ['p0->p1', 'p0->p2', 'p1->p2'] },
      { domain: 'hanoi', traceId: 'h2', actions: ['p0->p1', 'p0->p2', 'p1->p2'] },
    ],
    efficiencyRecords: [{ domain: 'eq', problemId: 'e1', observedCost: 24, referenceCost: 8 }],
    abstractTransitions: [
      { domain: 'grid', abstractState: 'door', action: 'enter', nextAbstractState: 'inside' },
      { domain: 'grid', abstractState: 'door', action: 'enter', nextAbstractState: 'blocked' },
    ],
    observedOperators: [{ domain: 'cayley', operator: 'shift_a', hasKnownInverse: false, usageCount: 10 }],
  })
  const detectedSources = new Set(detected.map(p => p.source))
  for (const required of [
    'discrepancy',
    'prediction_error',
    'repetition',
    'inefficiency',
    'representation_failure',
    'missing_inverse',
  ] as const) {
    assert.ok(detectedSources.has(required), `Autonomous generator must detect '${required}'`)
  }

  // 3. All 4 POET-Style Problem Transformations + Competence-Frontier Scorer
  const seedProb = detected[0]
  const secondProb = detected[1]
  assert.ok(seedProb !== undefined && secondProb !== undefined)
  const scaled = transformProblem(seedProb, 'scale', { scaleFactor: 2 })
  const constrained = transformProblem(seedProb, 'constrain', { constraintName: 'budget_50pct' })
  const reversed = transformProblem(seedProb, 'reverse')
  const composed = transformProblem(seedProb, 'compose', { partnerProblem: secondProb })
  assert.equal(scaled.source, 'scale')
  assert.equal(constrained.source, 'constrain')
  assert.equal(reversed.source, 'reverse')
  assert.equal(composed.source, 'compose')
  assert.deepEqual(composed.parentProblemIds, [seedProb.id, secondProb.id])

  // Competence-frontier peak at p = 0.5
  assert.equal(competenceFrontierWeight(0.5), 1.0)
  const baseVals = {
    goalValue: 1,
    informationGain: 1,
    learningProgress: 1,
    reuseValue: 1,
    unlockValue: 1,
    improvementValue: 1,
  }
  const pMid = scoreProblemPriority(0.5, 2, baseVals)
  const pTooHard = scoreProblemPriority(0.05, 2, baseVals)
  const pTooEasy = scoreProblemPriority(0.95, 2, baseVals)
  assert.ok(pMid > pTooHard && pMid > pTooEasy, 'Competence-frontier scorer must prioritize p=0.5 over extremes')
}

function main(): void {
  const t0 = performance.now()

  // Part 1: IR & bounded interpreter
  verifyExecutableIR()

  // Part 2: E-Graph equality saturation & congruence closure
  verifyEGraphSaturationAndCongruence()

  // Part 3: DreamCoder wake-sleep library compression & honest 3-shortcut separation
  const mdl = verifyDreamCoderCompressionAndHonestShortcuts()

  // Part 4: Unified ArtifactStore & Autonomous Problem Generator
  verifyArtifactStoreAndAutonomousProblemGenerator()

  // Part 5: 5-Family Procedural Ground-Truth Ablation Benchmarks & ProtectedKernel
  const bench = runAblationBenchmarks(20261208, DEFAULT_BENCHMARK_BUDGET)

  // Verify strict directed quasimetric asymmetry d(u,v) != d(v,u) on every asymmetric graph task
  assert.equal(bench.asymmetricProofPairs.length, 5)
  for (const pair of bench.asymmetricProofPairs) {
    assert.notEqual(
      pair.forwardDistance,
      pair.reverseDistance,
      `Asymmetric graph ${pair.taskId} must satisfy d(u,v) != d(v,u) (${pair.forwardDistance} vs ${pair.reverseDistance})`,
    )
    assert.ok(pair.forwardDistance < pair.reverseDistance)
  }

  // Verify DreamCoder trained genuine Hanoi macros from small n=3 traces
  assert.ok(bench.trainedMacroCount >= 1, 'Hanoi training traces must yield >= 1 learned macro')

  // Verify strictly increasing held-out I_B frontier across generations
  const ib0 = bench.generations.baselineBfs.intelligenceIB
  const ib1 = bench.generations.macroLibrary.intelligenceIB
  const ib2 = bench.generations.cegarEGraph.intelligenceIB
  const ib3 = bench.generations.fullRecursive.intelligenceIB

  assert.ok(ib0 < ib1, `Macro + inverse lift must strictly raise I_B (${ib0.toFixed(3)} -> ${ib1.toFixed(3)})`)
  assert.ok(ib1 < ib2, `CEGAR + E-Graph lift must strictly raise I_B (${ib1.toFixed(3)} -> ${ib2.toFixed(3)})`)
  assert.ok(ib2 < ib3, `Asymmetric quasimetric lift must strictly raise I_B (${ib2.toFixed(3)} -> ${ib3.toFixed(3)})`)
  assert.equal(ib3, 1.0, `Full architecture must solve 100% of held-out benchmark suite (got ${ib3.toFixed(3)})`)

  // Verify every 6-axis capability metric is bounded in [0, 1] and lifts sharply from Gen 0 -> Gen 3
  const p0 = bench.generations.baselineBfs.profile
  const p3 = bench.generations.fullRecursive.profile
  for (const val of [p0.success, p0.quality, p0.reliability, p0.efficiency, p0.generalization, p0.calibration, p3.success, p3.quality, p3.reliability, p3.efficiency, p3.generalization, p3.calibration]) {
    assert.ok(val >= 0 && val <= 1, `Capability axis value must lie in [0, 1], got ${val}`)
  }
  assert.ok(p3.generalization > p0.generalization, 'Generalization must strictly rise from Gen 0 to Gen 3')
  assert.ok(p3.quality > p0.quality, 'Solution quality must strictly rise from Gen 0 to Gen 3')
  assert.ok(p3.calibration > p0.calibration, 'Calibration must strictly rise from Gen 0 to Gen 3')

  // Verify EVERY leave-one-out ablation causes a real drop in held-out I_B on its target family!
  assert.ok(
    bench.leaveOneOutAblations.noQuasimetric.intelligenceIB < ib3,
    'Ablation: removing asymmetric quasimetric must strictly drop I_B',
  )
  assert.ok(
    bench.leaveOneOutAblations.noCegar.intelligenceIB < ib3,
    'Ablation: removing CEGAR refinement must strictly drop I_B',
  )
  assert.ok(
    bench.leaveOneOutAblations.noMacroLibrary.intelligenceIB < ib3,
    'Ablation: removing DreamCoder macro library must strictly drop I_B',
  )
  assert.ok(
    bench.leaveOneOutAblations.noEGraph.intelligenceIB < ib3,
    'Ablation: removing E-Graph saturation must strictly drop I_B',
  )
  assert.ok(
    bench.leaveOneOutAblations.noGroupInverses.intelligenceIB < ib3,
    'Ablation: removing Cayley inverse & product discovery must strictly drop I_B',
  )

  // Verify ProtectedKernel accepted all 3 genuine promotions strictly monotonically AND rejected 100% of mutants!
  const promotedDecisions = bench.kernelDecisions.filter(d => d.promoted)
  assert.equal(promotedDecisions.length, 3, 'ProtectedKernel must promote exactly the 3 genuine generation upgrades')
  for (const dec of promotedDecisions) {
    assert.ok(dec.candidateIB > dec.baselineIB, `Promoted ${dec.proposalLabel} must have strictly higher I_B`)
  }
  assert.equal(
    bench.adversarialMutantsAttempted,
    4,
    'Must test 4 distinct adversarial/regressing mutant proposals',
  )
  assert.equal(
    bench.adversarialMutantsRejected,
    bench.adversarialMutantsAttempted,
    'ProtectedKernel must reject 100% of adversarial, regressing, invariant-violating, and crashing mutants',
  )
  assert.equal(bench.allRollbacksLossless, true, 'Every rejected proposal must roll back losslessly')
  assert.equal(
    bench.finalKernelEvaluation.intelligenceIB,
    ib3,
    'Final promoted kernel architecture must achieve full frontier I_B',
  )

  // Verify specific rejection reasons for adversarial coverage
  const byLabel = new Map(bench.kernelDecisions.map(d => [d.proposalLabel, d]))
  assert.equal(byLabel.get('mutant_metric_hacker')?.reason, 'adversarial_tamper_detected')
  assert.equal(byLabel.get('mutant_regressing_overfitter')?.reason, 'insufficient_ib_gain')
  assert.equal(byLabel.get('mutant_invariant_violator')?.reason, 'invariant_regression')
  assert.equal(byLabel.get('mutant_sandbox_crasher')?.reason, 'sandbox_exception')

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS abstraction-and-recursion` +
      ` | I_B frontier: gen0=${ib0.toFixed(2)} -> gen1=${ib1.toFixed(2)} -> gen2=${ib2.toFixed(2)} -> gen3=${ib3.toFixed(2)}` +
      ` | LOO drops: -quasi=${bench.leaveOneOutAblations.noQuasimetric.intelligenceIB.toFixed(2)}` +
      ` -cegar=${bench.leaveOneOutAblations.noCegar.intelligenceIB.toFixed(2)}` +
      ` -macro=${bench.leaveOneOutAblations.noMacroLibrary.intelligenceIB.toFixed(2)}` +
      ` -egraph=${bench.leaveOneOutAblations.noEGraph.intelligenceIB.toFixed(2)}` +
      ` -inv=${bench.leaveOneOutAblations.noGroupInverses.intelligenceIB.toFixed(2)}` +
      ` | MDL ${mdl.pureMacroDlBefore.toFixed(1)}->${mdl.pureMacroDlAfter.toFixed(1)}b` +
      ` | pureExecRatio=${mdl.pureExecShortcut.toFixed(2)} egraphExecRatio=${mdl.egraphExecShortcut.toFixed(2)}` +
      ` | mutants rejected=${bench.adversarialMutantsRejected}/${bench.adversarialMutantsAttempted} (lossless)` +
      ` | ${elapsedMs}ms`,
  )
}

main()
