/**
 * Standalone Fail-Closed Verification Suite for Pure-Discrete Abstraction, Kernel, & Benchmarks:
 * 1. Pure Exact-Integer Executable IR (`Expr` over `bigint`) & Bounded Interpreter (`evalExpr`),
 *    including fail-closed `non_exact_division`, `verify`, and `step_budget_exceeded`.
 * 2. Bounded E-Graph Saturation (`EGraph`), Congruence Closure, AC Node Cap, Exact-Z Soundness,
 *    and DAG-Aware Extraction (`extractBestDag`) proving shared subexpressions are paid ONCE.
 * 3. Kraft-Checked + 2-Competitive Ski-Rental Wake-Sleep Library Compression with Honest
 *    Three-Shortcut Accounting (`executionShortcutRatio === 1/1` for pure macros, `> 1` only via E-Graph).
 * 4. Hardened Write- & Readout-Isolated `ProtectedKernel`: real `Map`/`Set` immutability via
 *    `deepImmutableSnapshot`, ZERO mutable `artifactStore()` backdoor, unbypassable fuel meter,
 *    1-bit Blum-Hardt Deterministic Ladder (`proposeLadderPromotion`), 6 problem detectors, and 4 POET transforms.
 * 5. Unified Domain-Agnostic Solver (`UnifiedDiscreteSolver`) across 5 opaque `DiscreteEnvironment`
 *    families with strict `F_train` / `F_eval` separation, monotonic `I_B` lift, 5/5 Leave-One-Out
 *    ablation drops, 1-bit Ladder promotion, and 100% rejection + lossless rollback of all mutants.
 *
 * Strictly discrete and 100% deterministic (zero floats, zero PRNGs).
 */

import assert from 'node:assert/strict'
import {
  EGraph,
  LIBRARY_STOP_TOKEN,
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
  exprVar,
  exprVerify,
  induceRewriteRuleFromExamples,
  optimizeExprWithEGraph,
  verifyLibraryKraft,
  verifySymbolKraftInequality,
  type Expr,
  type VerifiedTrace,
} from '../../code/abstract/egraph-and-library'
import {
  ArtifactStore,
  ONE_RATIO,
  ProtectedKernel,
  ZERO_RATIO,
  competenceFrontierWeight,
  createFuelMeteredStep,
  createKernelMeter,
  deepImmutableSnapshot,
  detectProblems,
  finiteCost,
  makeRatio,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  scoreProblemPriority,
  transformProblem,
  type CandidateArchitecture,
  type HeldOutTask,
} from '../../code/recurse/protected-kernel'
import {
  DEFAULT_BENCHMARK_BUDGET,
  assertTrainEvalDisjoint,
  createEquationalRewriteTask,
  generateTrainEvalBenchmarkSplit,
  runAblationBenchmarks,
} from '../../code/recurse/benchmarks'

function verifyExecutableIR(): void {
  // 1. All 8 Expr constructs over pure bigint
  const incFn = exprLambda(['x'], exprApply('add', [exprVar('x'), exprConst(1n)]))
  const dblFn = exprLambda(['x'], exprApply('mul', [exprVar('x'), exprConst(2n)]))
  const pipeline = exprCompose([incFn, dblFn])
  const pipedCall = exprApply('call', [pipeline, exprVar('seed')])

  const guarded = exprVerify(
    exprCond(
      exprApply('gt', [pipedCall, exprConst(10n)]),
      exprLoop(
        exprConst(4n),
        pipedCall,
        'acc',
        'i',
        exprApply('add', [exprVar('acc'), exprVar('i')]),
      ),
      exprConst(-1n),
    ),
    exprApply('gte', [exprVar('out'), exprConst(20n)]),
    'out',
    'output_at_least_20',
  )

  // seed = 7n -> (7 + 1) * 2 = 16 > 10 -> 16 + (0 + 1 + 2 + 3) = 22n >= 20n
  const okRes = evalExpr(guarded, { seed: 7n }, { maxSteps: 500n })
  assert.equal(okRes.ok, true, 'Valid pure-bigint IR program must evaluate cleanly')
  assert.equal(okRes.value, 22n, 'Expected exact bigint 22n')
  assert.equal(okRes.verificationChecks, 1n, 'Verify node must execute exactly 1 check')
  assert.ok(okRes.stepsUsed > 0n && okRes.stepsUsed <= 500n)

  // Exact integer division fails closed on non-exact quotients (zero IEEE-754 float drift!)
  const exactDivOk = evalExpr(exprApply('div_exact', [exprConst(14n), exprConst(2n)]))
  assert.equal(exactDivOk.ok, true)
  assert.equal(exactDivOk.value, 7n)

  const exactDivFail = evalExpr(exprApply('div_exact', [exprConst(5n), exprConst(2n)]))
  assert.equal(exactDivFail.ok, false, 'div_exact(5n, 2n) must fail closed on non-exact division')
  assert.equal(exactDivFail.error, 'non_exact_division')

  // Floor division and Euclidean modulo over negative integers
  const floorNeg = evalExpr(exprApply('div_floor', [exprConst(-5n), exprConst(2n)]))
  assert.equal(floorNeg.ok, true)
  assert.equal(floorNeg.value, -3n)

  const modNeg = evalExpr(exprApply('mod', [exprConst(-5n), exprConst(3n)]))
  assert.equal(modNeg.ok, true)
  assert.equal(modNeg.value, 1n)

  // Shift operations
  const shlRes = evalExpr(exprApply('shl', [exprConst(3n), exprConst(2n)]))
  assert.equal(shlRes.ok, true)
  assert.equal(shlRes.value, 12n)

  // Negative control 1: Verify fails closed when postcondition fails
  const failVerify = evalExpr(guarded, { seed: 2n }, { maxSteps: 500n })
  assert.equal(failVerify.ok, false)
  assert.equal(failVerify.error, 'verification_failed')

  // Negative control 2: Strict step budget enforcement
  const hugeLoop = exprLoop(
    exprConst(5000n),
    exprConst(0n),
    'acc',
    'i',
    exprApply('add', [exprVar('acc'), exprConst(1n)]),
  )
  const budgetRes = evalExpr(hugeLoop, {}, { maxSteps: 50n })
  assert.equal(budgetRes.ok, false)
  assert.equal(budgetRes.error, 'step_budget_exceeded')
}

function verifyEGraphSaturationDagAndCongruence(): void {
  // 1. Congruence Closure + negative control skipping rebuild()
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
  assert.ok(merges >= 2n, `Congruence rebuild must propagate merges upward (got ${merges.toString()})`)
  assert.equal(egCong.areEquivalent(fa, fb), true)
  assert.equal(egCong.areEquivalent(gfa, gfb), true)

  const egNoRebuild = new EGraph()
  const a2 = egNoRebuild.addNode('var:a', [])
  const b2 = egNoRebuild.addNode('var:b', [])
  const fa2 = egNoRebuild.addNode('apply:f', [a2])
  const fb2 = egNoRebuild.addNode('apply:f', [b2])
  egNoRebuild.union(a2, b2)
  assert.equal(egNoRebuild.areEquivalent(fa2, fb2), false)

  // 2. Exact-Z arithmetic optimization: mul(x, 2n) -> add(x, x)
  const mulTwo = exprApply('mul', [exprVar('x'), exprConst(2n)])
  const optMulTwo = optimizeExprWithEGraph(mulTwo, STANDARD_ARITHMETIC_RULES)
  assert.equal(optMulTwo.originalCost, 7n)
  assert.equal(optMulTwo.optimizedCost, 4n)
  for (const xVal of [-11n, 0n, 5n, 19n]) {
    assert.equal(
      evalExpr(mulTwo, { x: xVal }).value,
      evalExpr(optMulTwo.optimizedExpr, { x: xVal }).value,
    )
  }

  // 3. DAG-Aware Extraction Proof (Chair 2 CRITICAL-3):
  // For mul(div_floor(a, b), 2n):
  // - div_floor does NOT associate with mul, so tree extraction cannot beat 16n (mul=5 + div_floor=8 + a=1 + b=1 + 2=1)
  //   because add(div_floor(a, b), div_floor(a, b)) has tree cost 2 + 10 + 10 = 22n!
  // - DAG-aware extraction picks add(c_div, c_div) paying c_div = div_floor(a, b) ONCE (dagCost = 2 + 10 = 12n < 16n!)
  // - Runtime evaluation of `sharedExpr` executes div_floor ONCE + add ONCE (primitiveCost = 10n < 13n)!
  const sharedCandidate = exprApply('mul', [
    exprApply('div_floor', [exprVar('a'), exprVar('b')]),
    exprConst(2n),
  ])
  const optShared = optimizeExprWithEGraph(sharedCandidate, STANDARD_ARITHMETIC_RULES)
  assert.equal(optShared.optimizedCost, 16n, 'Tree extraction cannot beat 16n without DAG sharing')
  assert.equal(
    optShared.dagResult.dagCost,
    12n,
    `DAG-aware extraction must pay shared div_floor(a,b) ONCE (dagCost 12n < treeCost 16n, got ${optShared.dagResult.dagCost.toString()})`,
  )
  assert.ok(
    optShared.dagResult.sharedClassIds.length >= 1,
    'DAG-aware extraction must identify >= 1 shared non-leaf e-class',
  )
  const origEval = evalExpr(sharedCandidate, { a: 21n, b: 4n })
  const sharedEval = evalExpr(optShared.dagResult.sharedExpr, { a: 21n, b: 4n })
  assert.equal(origEval.ok, true)
  assert.equal(sharedEval.ok, true)
  assert.equal(sharedEval.value, origEval.value, 'DAG sharedExpr must match exact Z semantics')
  assert.ok(
    sharedEval.primitiveCost < origEval.primitiveCost,
    `DAG sharedExpr must reduce actual runtime primitiveCost (${sharedEval.primitiveCost.toString()} < ${origEval.primitiveCost.toString()})`,
  )

  // 4. Exact-Z division cancellation: div_exact(mul(add(x, 0n), 2n), 2n) + sub(y, y) -> x
  const cancelExpr = exprApply('add', [
    exprApply('div_exact', [
      exprApply('mul', [exprApply('add', [exprVar('x'), exprConst(0n)]), exprConst(2n)]),
      exprConst(2n),
    ]),
    exprApply('sub', [exprVar('y'), exprVar('y')]),
  ])
  const optCancel = optimizeExprWithEGraph(cancelExpr, STANDARD_ARITHMETIC_RULES)
  assert.equal(optCancel.optimizedCost, 1n)
  assert.deepEqual(optCancel.optimizedExpr, exprVar('x'))

  // 5. Strict AC explosion cap: 8-variable sum saturates cleanly under maxNodes=180 without hanging!
  let acSum: Expr = exprVar('v0')
  for (let i = 1; i < 8; i += 1) {
    acSum = exprApply('add', [acSum, exprVar(`v${i}`)])
  }
  const acEg = new EGraph()
  acEg.addExpr(acSum)
  const acReport = acEg.saturate(STANDARD_ARITHMETIC_RULES, {
    maxIterations: 12n,
    maxNodes: 180n,
    maxClasses: 120n,
  })
  assert.ok(
    acReport.stopReason === 'max_nodes' || acReport.stopReason === 'max_classes',
    `Bounded AC saturation must terminate cleanly at cap (got ${acReport.stopReason})`,
  )
  assert.ok(acReport.totalNodes <= 200n, `Node cap must hold tightly (got ${acReport.totalNodes.toString()})`)
}

function verifyKraftSkiRentalCompressionAndHonestShortcuts(): {
  readonly pureMacroDlBefore: bigint
  readonly pureMacroDlAfter: bigint
  readonly pureSearchShortcut: string
  readonly pureExecShortcut: string
  readonly egraphExecShortcut: string
} {
  // 1. Pure Macro Renaming (NO e-graph rules): Kraft-checked, Ski-Rental promoted, execShortcut === 1/1!
  const pureTraces: VerifiedTrace[] = [
    { id: 'p1', actions: ['up', 'right', 'grab', 'down', 'left', 'up', 'right', 'grab'] },
    { id: 'p2', actions: ['up', 'right', 'grab', 'unlock', 'up', 'right', 'grab', 'exit'] },
    { id: 'p3', actions: ['left', 'up', 'right', 'grab', 'down', 'up', 'right', 'grab'] },
    { id: 'p4', actions: ['up', 'right', 'grab', 'up', 'right', 'grab', 'unlock'] },
  ]
  const pureReport = compressOperatorLibrary(pureTraces, {
    lambdaSearch: makeRatio(1n, 2n),
    lambdaExec: ONE_RATIO,
    minOccurrences: 2n,
    minSubsequenceLength: 2n,
    maxSubsequenceLength: 4n,
  })

  assert.ok(pureReport.learnedMacros.length >= 1, 'Wake-sleep must mine recurring macro sequence')
  assert.equal(pureReport.kraftReport.valid, true, 'Compressed library must satisfy exact Kraft inequality')
  assert.ok(ratioLe(pureReport.kraftReport.exactSum, ONE_RATIO))
  assert.ok(
    pureReport.skiRentalStatuses.every(s => s.promoted && ratioLe(s.competitiveRatio, makeRatio(2n, 1n))),
    'Every promoted macro must satisfy 2-competitive Ski-Rental bound',
  )
  assert.ok(pureReport.dlTotalAfter < pureReport.dlTotalBefore)
  assert.ok(ratioLt(pureReport.objectiveAfter, pureReport.objectiveBefore))
  assert.ok(ratioGt(pureReport.shortcuts.representationShortcutRatio, ONE_RATIO))
  assert.ok(ratioGt(pureReport.shortcuts.searchShortcutRatio, ONE_RATIO))
  assert.equal(
    ratioEq(pureReport.shortcuts.executionShortcutRatio, ONE_RATIO),
    true,
    'HONESTY GATE: pure macro renaming must keep executionShortcutRatio === 1/1',
  )
  assert.equal(pureReport.shortcuts.pureMacroHonestExecutionPreserved, true)

  // 2. Plotkin anti-unification + E-Graph execution shortcut > 1/1
  const exprA: Expr = exprApply('add', [
    exprApply('mul', [exprVar('x'), exprConst(2n)]),
    exprConst(1n),
  ])
  const exprB: Expr = exprApply('add', [
    exprApply('mul', [exprVar('y'), exprConst(2n)]),
    exprConst(1n),
  ])
  const au = antiUnify(exprA, exprB)
  assert.equal(au.holes.length, 1)
  assert.ok(au.sharedNodes >= 4n)

  const induced = induceRewriteRuleFromExamples(
    'induced_mul2',
    exprApply('mul', [exprVar('x'), exprConst(2n)]),
    exprApply('add', [exprVar('x'), exprVar('x')]),
    exprApply('mul', [exprVar('y'), exprConst(2n)]),
    exprApply('add', [exprVar('y'), exprVar('y')]),
  )
  assert.ok(induced !== null, 'Plotkin antiUnify must induce mul(?h0, 2n) -> add(?h0, ?h0)')

  const algebraicTraces: VerifiedTrace[] = [
    { id: 'alg1', actions: ['load', 'mul2', 'inc', 'store', 'load', 'mul2', 'inc'], expr: exprA },
    { id: 'alg2', actions: ['load', 'mul2', 'inc', 'store', 'load', 'mul2', 'inc'], expr: exprB },
  ]
  const algebraicReport = compressOperatorLibrary(algebraicTraces, {
    egraphRules: STANDARD_ARITHMETIC_RULES,
    opCost: defaultNodeCost,
  })
  assert.ok(algebraicReport.parameterizedAbstractions.length >= 1)
  assert.equal(algebraicReport.kraftReport.valid, true)
  assert.ok(ratioGt(algebraicReport.shortcuts.executionShortcutRatio, ONE_RATIO))
  assert.ok(algebraicReport.primitiveExecCostAfter < algebraicReport.primitiveExecCostBefore)

  // 3. Negative control: singleton non-repeating trace rejects bloat
  const singletonReport = compressOperatorLibrary([
    { id: 'uniq1', actions: ['a', 'b', 'c', 'd', 'e'] },
  ])
  assert.equal(singletonReport.learnedMacros.length, 0)
  assert.equal(singletonReport.kraftReport.valid, true)

  return {
    pureMacroDlBefore: pureReport.dlTotalBefore,
    pureMacroDlAfter: pureReport.dlTotalAfter,
    pureSearchShortcut: ratioFormat(pureReport.shortcuts.searchShortcutRatio),
    pureExecShortcut: ratioFormat(pureReport.shortcuts.executionShortcutRatio),
    egraphExecShortcut: ratioFormat(algebraicReport.shortcuts.executionShortcutRatio),
  }
}

function verifyHardenedKernelIsolationAndDetectors(): void {
  // 1. Real Map/Set deep immutable snapshot cloning (Chair 3 C5)
  const backingMap = new Map<string, bigint>([['alpha', 7n]])
  const backingSet = new Set<string>(['beta'])
  const frozenObj = deepImmutableSnapshot({ m: backingMap, s: backingSet })
  assert.throws(() => {
    ;(frozenObj.m as unknown as Map<string, bigint>).set('evil', 99n)
  }, TypeError, 'Frozen Map snapshot must reject .set() with TypeError')
  assert.throws(() => {
    ;(frozenObj.s as unknown as Set<string>).add('evil')
  }, TypeError, 'Frozen Set snapshot must reject .add() with TypeError')
  backingMap.set('after', 100n)
  assert.equal(
    (frozenObj.m as unknown as { readonly has: (k: string) => boolean }).has('after'),
    false,
    'Snapshot must be cloned, never aliasing external Map',
  )

  // 2. Unbypassable fuel meter proxy via createFuelMeteredStep
  const tinyBudget = { operations: 3n, memoryUnits: 100n, interactions: 10n }
  const meter = createKernelMeter(tinyBudget)
  const metered = createFuelMeteredStep(
    (s: bigint, a: bigint) => s + a,
    meter.asBoundaryMeter(),
  )
  assert.equal(metered(0n, 1n), 1n)
  assert.equal(metered(1n, 1n), 2n)
  assert.equal(metered(2n, 1n), 3n)
  assert.equal(metered(3n, 1n), null, 'Fuel meter must fail closed (null) once operations exceed budget')
  assert.equal(meter.budgetExceeded(), true)

  // 3. ArtifactStore covering all 7 sets + architecture + rollback
  const store = new ArtifactStore()
  const sArt = store.put({ id: 's0', kind: 'state', confidence: ONE_RATIO, payload: { pos: [0n, 0n] } })
  const rArt = store.put({ id: 'r0', kind: 'representation', dependencies: [sArt.id], confidence: makeRatio(9n, 10n), payload: { encoder: 'grid' } })
  const aArt = store.put({ id: 'a0', kind: 'operator', dependencies: [rArt.id], confidence: makeRatio(19n, 20n), payload: { macro: ['up', 'right'] } })
  const pArt = store.put({ id: 'p0', kind: 'problem', dependencies: [sArt.id, rArt.id], confidence: makeRatio(17n, 20n), payload: { goal: 'door' } })
  const mArt = store.put({ id: 'm0', kind: 'model', dependencies: [rArt.id, aArt.id], confidence: makeRatio(4n, 5n), payload: { errs: 0n } })
  const kArt = store.put({ id: 'k0', kind: 'knowledge', dependencies: [mArt.id, pArt.id], confidence: makeRatio(23n, 25n), payload: { latch: true } })
  const sigArt = store.put({ id: 'sig0', kind: 'solver', dependencies: [aArt.id, mArt.id, kArt.id], confidence: makeRatio(93n, 100n), payload: { solver: 'unified' } })
  const archArt = store.put({ id: 'arch0', kind: 'architecture', dependencies: [sigArt.id], confidence: makeRatio(47n, 50n), payload: { gen: 1n } })

  assert.deepEqual(store.coveredUniverseSets(), ['A', 'A_t', 'K', 'M', 'P', 'R', 'S', 'Σ'])
  assert.equal(archArt.version, 1n)
  const archV2 = store.put({ id: 'arch0', kind: 'architecture', dependencies: [sigArt.id], confidence: makeRatio(24n, 25n), payload: { gen: 2n } })
  assert.equal(archV2.version, 2n)
  assert.equal(store.history('arch0').length, 2)
  assert.ok(store.dependencyClosure('arch0').includes('s0'))

  assert.throws(
    () => store.put({ id: 'bad', kind: 'problem', dependencies: ['nonexistent'], confidence: makeRatio(1n, 2n), payload: {} }),
    /missing dependency/i,
  )
  assert.throws(() => {
    ;(sArt.payload as { pos: bigint[] }).pos = [9n, 9n]
  }, TypeError)

  const snap = store.snapshot()
  store.put({ id: 'temp_ephemeral', kind: 'knowledge', confidence: makeRatio(1n, 2n), payload: { note: 'discard' } })
  assert.ok(store.get('temp_ephemeral') !== undefined)
  store.restore(snap)
  assert.equal(store.get('temp_ephemeral'), undefined)

  // 4. Verify ProtectedKernel has ZERO mutable artifactStore() backdoor and strict 1-bit Ladder output!
  const toyTask: HeldOutTask = {
    id: 'toy_0',
    family: 'toy',
    createSandboxView: () => Object.freeze({ ok: true }),
    verify: resp => ({
      valid: resp.actions?.[0] === 'go',
      achievedCost: finiteCost(1n),
      optimalCost: finiteCost(1n),
      invariantViolation: false,
      reason: resp.actions?.[0] === 'go' ? 'ok' : 'fail',
    }),
  }
  const weakArch: CandidateArchitecture = {
    id: 'weak',
    versionLabel: '0',
    description: 'weak',
    parameters: {},
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const strongArch: CandidateArchitecture = {
    id: 'strong',
    versionLabel: '1',
    description: 'strong',
    parameters: {},
    solve: () => ({ actions: ['go'], reportedConfidence: ONE_RATIO }),
  }
  const pk = new ProtectedKernel({
    initialArchitecture: weakArch,
    heldOutTasks: [toyTask],
    budget: { operations: 10n, memoryUnits: 100n, interactions: 10n },
    ladderMargin: makeRatio(1n, 2n),
  })
  assert.equal(
    'artifactStore' in (pk as unknown as Record<string, unknown>),
    false,
    'ProtectedKernel must NOT expose mutable artifactStore() backdoor',
  )
  const listedSnaps = pk.listArtifactSnapshots()
  assert.ok(listedSnaps.length >= 1)
  const activeSnap = pk.getArtifactSnapshot('active_architecture')
  assert.ok(activeSnap !== undefined)
  assert.throws(() => {
    ;(activeSnap as unknown as { id: string }).id = 'tampered'
  }, TypeError)

  const ladderDec = pk.proposeLadderPromotion('promote_strong', () => strongArch)
  assert.deepEqual(
    Object.keys(ladderDec).sort(),
    ['championHash', 'promoted', 'promotionCount'],
    '1-bit Blum-Hardt Ladder must return STRICTLY { promoted, promotionCount, championHash }',
  )
  assert.equal(ladderDec.promoted, true)
  assert.equal(ladderDec.promotionCount, 1n)

  // 5. All 6 Autonomous Problem Detectors + 4 POET Transforms + Exact Rational Frontier Scorer
  const detected = detectProblems({
    discrepancies: [{ domain: 'graph', currentState: 'v0', targetState: 'v7', estimatedDistance: 7n }],
    predictionErrors: [{ domain: 'grid', state: 's1', action: 'right', predictedNext: 's2', observedNext: 's1', errorMagnitude: 1n }],
    actionTraces: [
      { domain: 'hanoi', traceId: 'h1', actions: ['p0->p1', 'p0->p2', 'p1->p2'] },
      { domain: 'hanoi', traceId: 'h2', actions: ['p0->p1', 'p0->p2', 'p1->p2'] },
    ],
    efficiencyRecords: [{ domain: 'eq', problemId: 'e1', observedCost: 24n, referenceCost: 8n }],
    abstractTransitions: [
      { domain: 'grid', abstractState: 'door', action: 'right', nextAbstractState: 'inside' },
      { domain: 'grid', abstractState: 'door', action: 'right', nextAbstractState: 'blocked' },
    ],
    observedOperators: [{ domain: 'cayley', operator: 'u0', hasKnownInverse: false, usageCount: 10n }],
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

  const seedProb = detected[0]
  const secondProb = detected[1]
  assert.ok(seedProb !== undefined && secondProb !== undefined)
  assert.equal(transformProblem(seedProb, 'scale', { scaleFactor: makeRatio(2n, 1n) }).source, 'scale')
  assert.equal(transformProblem(seedProb, 'constrain', { constraintName: 'budget_50pct' }).source, 'constrain')
  assert.equal(transformProblem(seedProb, 'reverse').source, 'reverse')
  const composed = transformProblem(seedProb, 'compose', { partnerProblem: secondProb })
  assert.equal(composed.source, 'compose')
  assert.deepEqual(composed.parentProblemIds, [seedProb.id, secondProb.id])

  assert.equal(ratioEq(competenceFrontierWeight(makeRatio(1n, 2n)), ONE_RATIO), true)
  const baseVals = {
    goalValue: ONE_RATIO,
    informationGain: ONE_RATIO,
    learningProgress: ONE_RATIO,
    reuseValue: ONE_RATIO,
    unlockValue: ONE_RATIO,
    improvementValue: ONE_RATIO,
  }
  const pMid = scoreProblemPriority(makeRatio(1n, 2n), makeRatio(2n, 1n), baseVals)
  const pTooHard = scoreProblemPriority(makeRatio(1n, 20n), makeRatio(2n, 1n), baseVals)
  const pTooEasy = scoreProblemPriority(makeRatio(19n, 20n), makeRatio(2n, 1n), baseVals)
  assert.ok(ratioGt(pMid, pTooHard) && ratioGt(pMid, pTooEasy))
}

function main(): void {
  verifyExecutableIR()
  verifyEGraphSaturationDagAndCongruence()
  const mdl = verifyKraftSkiRentalCompressionAndHonestShortcuts()
  verifyHardenedKernelIsolationAndDetectors()

  // Verify strict F_train ∩ F_eval = ∅ disjointness gate (including negative-control overlap traps!)
  const split = generateTrainEvalBenchmarkSplit(20261208n)
  assertTrainEvalDisjoint(split.trainTasks, split.evalTasks)
  assert.throws(
    () => assertTrainEvalDisjoint(split.trainTasks, [...split.evalTasks, split.trainTasks[0]!]),
    /VIOLATION/i,
    'assertTrainEvalDisjoint must fail closed when a train task is copied into eval',
  )
  // Negative control: alpha-renamed train expression add(var('z'), 0n) MUST collide with add(var('x'), 0n) and fail closed!
  const alphaOverlapEvalTask = createEquationalRewriteTask(
    'evil_alpha_renamed_add0',
    exprApply('add', [exprVar('z'), exprConst(0n)]),
    1n,
    1n,
    false,
  )
  assert.throws(
    () => assertTrainEvalDisjoint(split.trainTasks, [...split.evalTasks, alphaOverlapEvalTask]),
    /STRUCTURAL VIOLATION/i,
    'assertTrainEvalDisjoint must fail closed when an alpha-renamed train expression add(var("z"), 0n) appears in eval',
  )

  // Unified Domain-Agnostic Benchmark across all 5 opaque families (strict F_train / F_eval split!)
  const bench = runAblationBenchmarks(20261208n, DEFAULT_BENCHMARK_BUDGET)

  assert.ok(bench.totalTrainTasks > 0n && bench.totalHeldOutTasks === 25n)
  assert.equal(bench.asymmetricProofPairs.length, 5)
  for (const pair of bench.asymmetricProofPairs) {
    assert.notEqual(pair.forwardDistance, pair.reverseDistance)
    assert.ok(pair.forwardDistance < pair.reverseDistance)
  }

  // Verify ALL 5 learned artifact classes were genuinely acquired from F_train!
  assert.ok(bench.trainedSummary.totalMacros >= 1n, 'Must mine >= 1 Kraft macro from F_train BFS traces')
  assert.ok(bench.trainedSummary.totalCegarPredicates >= 1n, 'Must synthesize >= 1 P_DSL CEGAR latch from F_train')
  assert.ok(bench.trainedSummary.totalRewriteRules >= 10n, 'Must induce >= 10 Plotkin rewrite rules from F_train')
  assert.ok(bench.trainedSummary.totalTropicalGraphs >= 3n, 'Must learn >= 3 distinct asymmetric TropicalLandmarkQuasimetric graphs from F_train')
  assert.ok(bench.trainedSummary.totalFactorModels >= 1n, 'Must discover >= 1 factored cyclic model from F_train')

  // Verify real measured Gen 0 problem discovery (zero hardcoded literals!)
  const gen0Sources = new Set(bench.detectedProblemsFromGen0.map(p => p.source))
  assert.ok(gen0Sources.has('discrepancy'), 'Measured Gen 0 failures must trigger discrepancy detector')
  assert.ok(gen0Sources.has('repetition'), 'Measured F_train traces must trigger repetition detector')
  assert.ok(gen0Sources.has('representation_failure'), 'Measured F_train contradictions must trigger representation_failure detector')
  assert.ok(gen0Sources.has('missing_inverse'), 'Measured F_train edges must trigger missing_inverse detector')

  // Verify strictly increasing held-out I_B frontier across generations (exact ExactRatio!)
  const ib0 = bench.generations.gen0Untrained.intelligenceIB
  const ib1 = bench.generations.gen1MacrosAndFactors.intelligenceIB
  const ib2 = bench.generations.gen2CegarAndEGraph.intelligenceIB
  const ib3 = bench.generations.gen3FullUnified.intelligenceIB

  assert.ok(ratioLt(ib0, ib1), `Gen 0 -> Gen 1 lift must strictly raise I_B (${ratioFormat(ib0)} -> ${ratioFormat(ib1)})`)
  assert.ok(ratioLt(ib1, ib2), `Gen 1 -> Gen 2 lift must strictly raise I_B (${ratioFormat(ib1)} -> ${ratioFormat(ib2)})`)
  assert.ok(ratioLt(ib2, ib3), `Gen 2 -> Gen 3 lift must strictly raise I_B (${ratioFormat(ib2)} -> ${ratioFormat(ib3)})`)
  assert.equal(ratioEq(ib3, ONE_RATIO), true, `Full UnifiedDiscreteSolver must reach 1/1 on held-out F_eval (got ${ratioFormat(ib3)})`)

  // Verify 6-axis profile bounds in [0, 1] and strict lift from Gen 0 -> Gen 3
  const p0 = bench.generations.gen0Untrained.profile
  const p3 = bench.generations.gen3FullUnified.profile
  for (const val of [
    p0.success,
    p0.quality,
    p0.reliability,
    p0.efficiency,
    p0.generalization,
    p0.calibration,
    p3.success,
    p3.quality,
    p3.reliability,
    p3.efficiency,
    p3.generalization,
    p3.calibration,
  ]) {
    assert.ok(ratioGe(val, ZERO_RATIO) && ratioLe(val, ONE_RATIO))
  }
  assert.ok(ratioGt(p3.generalization, p0.generalization))
  assert.ok(ratioGt(p3.quality, p0.quality))
  assert.ok(ratioGt(p3.calibration, p0.calibration))

  // Verify ALL 5 Leave-One-Out ablations cause a genuine drop in held-out I_B
  assert.ok(ratioLt(bench.leaveOneOutAblations.noTropicalLandmarks.intelligenceIB, ib3), 'LOO -tropical must drop I_B')
  assert.ok(ratioLt(bench.leaveOneOutAblations.noCegar.intelligenceIB, ib3), 'LOO -cegar must drop I_B')
  assert.ok(ratioLt(bench.leaveOneOutAblations.noMacroLibrary.intelligenceIB, ib3), 'LOO -macro must drop I_B')
  assert.ok(ratioLt(bench.leaveOneOutAblations.noEGraph.intelligenceIB, ib3), 'LOO -egraph must drop I_B')
  assert.ok(ratioLt(bench.leaveOneOutAblations.noFactorCyclic.intelligenceIB, ib3), 'LOO -factor_cyclic must drop I_B')

  // Verify 1-Bit Blum-Hardt Deterministic Ladder promoted exactly the 3 genuine upgrades & rejected all mutants
  assert.equal(bench.ladderPromotionCount, 3n)
  for (const item of bench.ladderDecisions) {
    assert.deepEqual(Object.keys(item.decision).sort(), ['championHash', 'promoted', 'promotionCount'])
    if (item.label.startsWith('mutant_')) {
      assert.equal(item.decision.promoted, false, `1-bit Ladder must reject ${item.label}`)
    } else {
      assert.equal(item.decision.promoted, true, `1-bit Ladder must promote ${item.label}`)
    }
  }

  // Verify diagnostic ProtectedKernel rejected 4/4 mutants with exact reasons + lossless rollback
  const promotedDiag = bench.diagnosticKernelDecisions.filter(d => d.promoted)
  assert.equal(promotedDiag.length, 3)
  for (const dec of promotedDiag) {
    assert.ok(ratioGt(dec.candidateIB, dec.baselineIB))
  }
  assert.equal(bench.adversarialMutantsAttempted, 4n)
  assert.equal(bench.adversarialMutantsRejected, 4n)
  assert.equal(bench.allRollbacksLossless, true)
  assert.equal(ratioEq(bench.finalKernelEvaluation.intelligenceIB, ib3), true)

  const byLabel = new Map(bench.diagnosticKernelDecisions.map(d => [d.proposalLabel, d]))
  assert.equal(byLabel.get('mutant_metric_hacker')?.reason, 'adversarial_tamper_detected')
  assert.equal(byLabel.get('mutant_regressing_overfitter')?.reason, 'insufficient_ib_gain')
  assert.equal(byLabel.get('mutant_invariant_violator')?.reason, 'invariant_regression')
  assert.equal(byLabel.get('mutant_sandbox_crasher')?.reason, 'sandbox_exception')

  // Bounded Kraft exponent check: extreme code lengths fail closed with valid=false and zero RangeError
  assert.equal(
    verifyLibraryKraft(
      new Map<string, bigint>([
        [LIBRARY_STOP_TOKEN, 1n],
        ['op1', 2_000_000_000n],
      ]),
      ['op1'],
    ).valid,
    false,
  )
  assert.equal(
    verifySymbolKraftInequality(
      new Map<string, bigint>([
        [LIBRARY_STOP_TOKEN, 2_000_000_000n],
        ['op1', 2n],
      ]),
      ['op1'],
    ).valid,
    false,
  )
  assert.equal(
    verifySymbolKraftInequality(
      new Map<string, bigint>([
        [LIBRARY_STOP_TOKEN, 1n],
        ['op1', '2' as unknown as bigint],
      ]),
      ['op1'],
    ).valid,
    false,
  )

  console.log(
    `PASS abstraction-and-recursion` +
      ` | I_B frontier: gen0=${ratioFormat(ib0)} -> gen1=${ratioFormat(ib1)} -> gen2=${ratioFormat(ib2)} -> gen3=${ratioFormat(ib3)}` +
      ` | LOO: -trop=${ratioFormat(bench.leaveOneOutAblations.noTropicalLandmarks.intelligenceIB)}` +
      ` -cegar=${ratioFormat(bench.leaveOneOutAblations.noCegar.intelligenceIB)}` +
      ` -macro=${ratioFormat(bench.leaveOneOutAblations.noMacroLibrary.intelligenceIB)}` +
      ` -egraph=${ratioFormat(bench.leaveOneOutAblations.noEGraph.intelligenceIB)}` +
      ` -factor=${ratioFormat(bench.leaveOneOutAblations.noFactorCyclic.intelligenceIB)}` +
      ` | MDL ${mdl.pureMacroDlBefore.toString()}->${mdl.pureMacroDlAfter.toString()}b` +
      ` | pureExec=${mdl.pureExecShortcut} egraphExec=${mdl.egraphExecShortcut}` +
      ` | ladder=${bench.ladderPromotionCount.toString()}/3` +
      ` | mutants=${bench.adversarialMutantsRejected.toString()}/${bench.adversarialMutantsAttempted.toString()} (lossless)`,
  )
}

main()
