/**
 * Deterministic verification suite: Live P_DSL CEGAR Failure-Driven Split (zero predicateCatalog,
 * genuinely hidden switchActive/doorOpen flags), Coinductive Hopcroft Behavioral-Equivalence Merge,
 * Bi-Cost-Honest Resource-Weighted Macro Compose, Bidirectional Gap Discovery P_missing,
 * Purely Observable Equivariant Analogy Transfer, Latent Temporal-Latch Synthesis,
 * Bitwise XOR Predicate CEGAR (where unary single-channel CEGAR fails), Exact-Rational
 * Curriculum / VOC / I_B(A, D), and Fail-Closed Ablation Mutants.
 *
 * Strictly discrete and deterministic: zero floats, zero PRNGs, zero wall-clock gating.
 */

import assert from 'node:assert/strict'
import {
  ONE_RATIO,
  ZERO_RATIO,
  costEq,
  evaluatePredicateAst,
  finiteCost,
  formatPredicateAst,
  makeRatio,
  ratioEq,
  ratioGt,
  ratioLt,
  synthesizeCompositionalPredicate,
  type DiscretePredicateAst,
  type ObservableEventTrace,
} from '../../code/base/minimal-kernel'
import {
  HiddenOntologyWorld,
  LatentLatchWorld,
  XorLockWorld,
  createCanonicalHiddenWorld,
  createCanonicalLatentLatchWorld,
  createPermutedTwinWorld,
  curriculumPriority,
  discoverEquivariantTransfer,
  evaluateOperationalIntelligence,
  runAutonomousRepresentationSolver,
  valueOfComputation,
} from '../../code/base/autonomous-representation'

function astContainsKind(
  ast: DiscretePredicateAst,
  targetKind: DiscretePredicateAst['kind'],
): boolean {
  if (ast.kind === targetKind) {
    return true
  }
  if (ast.kind === 'not') {
    return astContainsKind(ast.inner, targetKind)
  }
  if (ast.kind === 'and') {
    return astContainsKind(ast.left, targetKind) || astContainsKind(ast.right, targetKind)
  }
  return false
}

function verifyUnaryCegarFailsOnXor(
  positives: readonly ObservableEventTrace[],
  negatives: readonly ObservableEventTrace[],
): void {
  const all = [...positives, ...negatives]
  const channelCount = all[0]?.channels.length ?? 0
  for (let ch = 0; ch < channelCount; ch += 1) {
    const vals = [...new Set(all.map(o => o.channels[ch] ?? 0n))]
    for (const v of vals) {
      const unaryCandidates: readonly DiscretePredicateAst[] = [
        { kind: 'eq_const', channel: ch, value: v },
        { kind: 'lt_const', channel: ch, value: v },
      ]
      for (const pred of unaryCandidates) {
        const posTrue = positives.every(o => evaluatePredicateAst(pred, o))
        const negFalse = negatives.every(o => !evaluatePredicateAst(pred, o))
        const posFalse = positives.every(o => !evaluatePredicateAst(pred, o))
        const negTrue = negatives.every(o => evaluatePredicateAst(pred, o))
        assert.equal(
          (posTrue && negFalse) || (posFalse && negTrue),
          false,
          `Unary predicate ${formatPredicateAst(pred)} must NOT separate XOR contradiction`,
        )
      }
    }
  }
}

function main(): void {
  const sourceWorld = new HiddenOntologyWorld(createCanonicalHiddenWorld())
  const twinWorld = new HiddenOntologyWorld(createPermutedTwinWorld(createCanonicalHiddenWorld()))

  // Confirm genuinely hidden latent bits: surface channels have length 3 ([agentPos, blockPos, cosmeticBit])
  // with zero switchActive/doorOpen flags dumped.
  const initObs = sourceWorld.reset()
  assert.equal(initObs.channels.length, 3, 'Surface RawObservation must expose ONLY 3 observable channels (no hidden flags)')

  // 1. Full autonomous representation solver on zero-label hidden-ontology environment
  const fullReport = runAutonomousRepresentationSolver(sourceWorld, {
    enableSplit: true,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: true,
  })

  assert.ok(
    fullReport.transitionContradictionsBeforeSplit > 0n,
    'Coarse initial abstraction must expose transition contradictions before CEGAR split',
  )
  assert.ok(fullReport.missingGapDetected !== null, 'Bidirectional probe must expose unbridged missing gap P_missing')
  assert.ok(fullReport.splitsPerformed >= 1n, 'P_DSL CEGAR must invent at least one distinguishing predicate')
  assert.equal(
    fullReport.transitionContradictionsAfterSplit,
    0n,
    'CEGAR splits must drive transition contradictions to exact 0n',
  )
  assert.ok(
    fullReport.postSplitClassCount > fullReport.initialClassCount,
    'CEGAR split must strictly refine abstract class count',
  )
  assert.ok(
    fullReport.postMergeClassCount < fullReport.postSplitClassCount,
    `Coinductive Hopcroft Merge must strictly compress redundant classes (${fullReport.postMergeClassCount} < ${fullReport.postSplitClassCount})`,
  )
  assert.equal(
    fullReport.transitionContradictionsAfterMerge,
    0n,
    'Behavioral Merge must preserve exact 0n transition contradictions',
  )
  assert.equal(fullReport.solved, true, 'Solver must find and verify a live ground-truth solution')
  assert.ok(fullReport.solutionSteps >= 5n, 'Ground-truth solution must require multi-step push-switch-unlock sequence')
  assert.equal(fullReport.macroName, 'macro_unlock_and_reach', 'Macro Compose must crystallize reusable skill')
  assert.equal(fullReport.macroDepthAfter, 1n, 'Crystallized macro must compress planning depth to 1n')
  assert.equal(
    costEq(fullReport.macroExecCost, finiteCost(fullReport.solutionSteps)),
    true,
    'Chair 3 M3: crystallized macro must record honest primitive execution cost (never hardcoded 1n)',
  )
  assert.equal(
    costEq(fullReport.macroExecCost, fullReport.primitiveExecCost),
    true,
    'Bi-cost invariance: macroExecCost must equal primitiveExecCost identically',
  )
  assert.equal(
    ratioLt(fullReport.macroCompressionObjectiveAfter, fullReport.macroCompressionObjectiveBefore),
    true,
    'Exact-rational resource-weighted compression objective J(f) must strictly decrease',
  )
  assert.ok(
    fullReport.macroBreakEvenHorizon !== null && fullReport.macroBreakEvenHorizon >= 1n,
    'Exact break-even reuse horizon n* must be computed in bigint',
  )

  // 2. Purely observable Equivariant Analogy Transfer to Surface-Permuted Isomorphic Twin
  const transfer = discoverEquivariantTransfer(sourceWorld, twinWorld, fullReport, true)
  assert.equal(transfer.mappingFound, true, 'Equivariant analogy must discover action and channel bijection purely from observable probes')
  assert.equal(transfer.transferredSolved, true, 'Transported solution must solve surface-permuted twin on first run')
  assert.equal(
    transfer.transferredSolutionSteps,
    fullReport.solutionSteps,
    'Equivariant transfer must preserve exact solution length',
  )
  assert.ok(
    transfer.twinExplorationSteps < transfer.sourceExplorationSteps,
    `Twin exploration (${transfer.twinExplorationSteps}) must be strictly smaller than scratch exploration (${transfer.sourceExplorationSteps})`,
  )

  // 3. Genuinely unobservable Latent Temporal-Latch World (instantaneous channels identical before/after latch!)
  const latchWorld = new LatentLatchWorld(createCanonicalLatentLatchWorld())
  assert.equal(latchWorld.reset().channels.length, 2, 'LatentLatchWorld exposes ONLY [agentPos, cosmeticBit]')
  const latchReport = runAutonomousRepresentationSolver(latchWorld, {
    enableSplit: true,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: false,
  })
  assert.equal(latchReport.solved, true, 'Solver must solve unobservable LatentLatchWorld end-to-end')
  assert.ok(latchReport.solutionSteps >= 5n, 'Live LatentLatchWorld solution must visit hidden switch tile 5 before unlocking door')
  assert.equal(latchReport.transitionContradictionsAfterSplit, 0n, 'Temporal latch CEGAR must eliminate all contradictions')
  assert.equal(
    latchReport.splitPredicates.some(p => astContainsKind(p, 'temporal_latch')),
    true,
    `P_DSL CEGAR must synthesize a temporal_latch predicate from ObservableEventTrace.history (got: ${latchReport.splitPredicateFormulas.join(', ')})`,
  )
  assert.ok(
    latchReport.postMergeClassCount < latchReport.postSplitClassCount,
    'Coinductive Merge must collapse cosmeticBit on LatentLatchWorld',
  )

  // 4. Bitwise XOR Predicate CEGAR Test: unary single-channel CEGAR fails while P_DSL discovers (ch[0] ^ ch[1]) == 1n!
  const xorPositives: readonly ObservableEventTrace[] = [
    { channels: [0n, 1n] },
    { channels: [1n, 0n] },
    { channels: [2n, 3n] },
    { channels: [3n, 2n] },
  ]
  const xorNegatives: readonly ObservableEventTrace[] = [
    { channels: [0n, 0n] },
    { channels: [0n, 2n] },
    { channels: [1n, 2n] },
    { channels: [1n, 3n] },
    { channels: [2n, 0n] },
    { channels: [3n, 3n] },
  ]
  verifyUnaryCegarFailsOnXor(xorPositives, xorNegatives)

  const xorSynth = synthesizeCompositionalPredicate(xorPositives, xorNegatives)
  assert.equal(xorSynth.found, true, 'P_DSL synthesizer must separate XOR contradiction')
  assert.ok(xorSynth.predicate !== null)
  assert.equal(xorSynth.predicate.kind, 'xor_eq', 'Synthesized predicate must be bitwise xor_eq')
  if (xorSynth.predicate.kind === 'xor_eq') {
    assert.equal(xorSynth.predicate.left, 0)
    assert.equal(xorSynth.predicate.right, 1)
    assert.equal(xorSynth.predicate.value, 1n)
  }
  assert.equal(formatPredicateAst(xorSynth.predicate), '(ch[0]^ch[1])==1')

  // Full end-to-end solver run on XorLockWorld (with coarse projection [unlocked, cosmeticBit])
  const xorWorld = new XorLockWorld()
  const xorReport = runAutonomousRepresentationSolver(
    xorWorld,
    { enableSplit: true, enableMerge: true, enableMacroCompose: true, enableTransfer: false },
    { initialBaseChannels: [2, 3] },
  )
  assert.equal(xorReport.solved, true, 'Solver must solve XorLockWorld via P_DSL xor_eq CEGAR')
  assert.equal(xorReport.transitionContradictionsAfterSplit, 0n, 'XorLockWorld contradictions must reach 0n')
  assert.equal(
    xorReport.splitPredicates.some(p => {
      const inner = p.kind === 'not' ? p.inner : p
      return inner.kind === 'xor_eq' && inner.left === 0 && inner.right === 1 && inner.value === 1n
    }),
    true,
    `XorLockWorld must discover (ch[0]^ch[1])==1 via CEGAR (got: ${xorReport.splitPredicateFormulas.join(', ')})`,
  )
  assert.equal(
    xorReport.postMergeClassCount,
    5n,
    'Coinductive Hopcroft Merge must collapse all 64 XorLockWorld states into exact 5 bisimulation classes (4 XOR states + goal)',
  )

  // 5. Exact-rational 50%-boundary curriculum, VOC metareasoning, and operational intelligence I_B(A, D)
  const pHalf = makeRatio(1n, 2n)
  const pLow = makeRatio(1n, 10n)
  const pHigh = makeRatio(9n, 10n)
  assert.equal(ratioEq(curriculumPriority(pHalf), ONE_RATIO), true, 'U(1/2) must peak identically at 1/1')
  assert.equal(ratioGt(curriculumPriority(pHalf), curriculumPriority(pLow)), true, 'Boundary problem must outrank low-p problem')
  assert.equal(ratioGt(curriculumPriority(pHalf), curriculumPriority(pHigh)), true, 'Boundary problem must outrank high-p problem')
  assert.equal(
    ratioGt(valueOfComputation(makeRatio(4n, 5n), makeRatio(1n, 5n)), ZERO_RATIO),
    true,
    'Positive net gain must yield positive ExactRatio VOC',
  )
  assert.equal(
    ratioLt(valueOfComputation(makeRatio(1n, 10n), makeRatio(1n, 2n)), ZERO_RATIO),
    true,
    'Excess compute cost must yield negative ExactRatio VOC',
  )

  // 6. Fail-closed negative-control ablation mutants
  // Mutant 1: disable CEGAR Split
  const noSplit = runAutonomousRepresentationSolver(sourceWorld, {
    enableSplit: false,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: true,
  })
  assert.equal(noSplit.splitsPerformed, 0n)
  assert.ok(noSplit.transitionContradictionsAfterSplit > 0n, 'Mutant 1: disabling Split must leave contradictions unresolved')
  assert.equal(noSplit.solved, false, 'Mutant 1: disabling Split must fail closed on hidden causal door')

  // Mutant 2: disable Behavioral Merge
  const noMerge = runAutonomousRepresentationSolver(sourceWorld, {
    enableSplit: true,
    enableMerge: false,
    enableMacroCompose: true,
    enableTransfer: true,
  })
  assert.equal(
    noMerge.postMergeClassCount,
    noMerge.postSplitClassCount,
    'Mutant 2: disabling Merge must leave class count uncompressed',
  )

  // Mutant 3: disable Macro Compose
  const noMacro = runAutonomousRepresentationSolver(sourceWorld, {
    enableSplit: true,
    enableMerge: true,
    enableMacroCompose: false,
    enableTransfer: true,
  })
  assert.equal(noMacro.macroName, null, 'Mutant 3: disabling Macro Compose must produce no macro')
  assert.equal(noMacro.macroDepthAfter, noMacro.macroDepthBefore, 'Mutant 3: planning depth must remain uncompressed')

  // Mutant 4: disable Equivariant Transfer
  const noTransfer = discoverEquivariantTransfer(sourceWorld, twinWorld, fullReport, false)
  assert.equal(noTransfer.mappingFound, false, 'Mutant 4: disabling Transfer must not find correspondence')
  assert.equal(noTransfer.transferredSolved, false, 'Mutant 4: disabling Transfer must fail to transport solution')

  // Exact-rational operational intelligence delta across ablation vs full solver
  const intel = evaluateOperationalIntelligence(
    [noSplit.solved ? ONE_RATIO : ZERO_RATIO, ZERO_RATIO],
    [fullReport.solved ? ONE_RATIO : ZERO_RATIO, transfer.transferredSolved ? ONE_RATIO : ZERO_RATIO],
    1n,
  )
  assert.equal(ratioEq(intel.intelligenceBefore, ZERO_RATIO), true)
  assert.equal(ratioEq(intel.intelligenceAfter, ONE_RATIO), true)
  assert.equal(ratioEq(intel.learningRate, ONE_RATIO), true)

  console.log(
    `PASS cegar-autonomous-solver | splits=${fullReport.splitsPerformed}` +
      ` | classes ${fullReport.initialClassCount}->${fullReport.postSplitClassCount}->${fullReport.postMergeClassCount}` +
      ` | contradictions ${fullReport.transitionContradictionsBeforeSplit}->0` +
      ` | macro depth=${fullReport.macroDepthBefore}->${fullReport.macroDepthAfter} execCost=${fullReport.macroExecCost.kind === 'finite' ? fullReport.macroExecCost.value : 'inf'}` +
      ` | twin transfer probes=${transfer.twinExplorationSteps}/${transfer.sourceExplorationSteps}` +
      ` | latch=${latchReport.splitPredicateFormulas.join(',')}` +
      ` | xor=${xorReport.splitPredicateFormulas[0] ?? 'none'} (classes=${xorReport.postMergeClassCount})` +
      ` | mutants=4/4 killed`,
  )
}

main()
