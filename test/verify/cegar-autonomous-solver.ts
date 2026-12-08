/**
 * Deterministic verification suite: Live CEGAR Failure-Driven Split, Behavioral-Equivalence Merge,
 * Resource-Weighted Macro Compose, Bidirectional Gap Discovery P_missing = (s_f, s_b),
 * Equivariant Analogy Transfer on a Surface-Permuted Isomorphic Twin, 50%-Frontier Curriculum,
 * Operational Intelligence I_B(A, D), and Fail-Closed Ablation Mutants.
 *
 * Strictly deterministic (zero Math.random).
 */

import assert from 'node:assert/strict'
import {
  HiddenOntologyWorld,
  createCanonicalHiddenWorld,
  createPermutedTwinWorld,
  curriculumPriority,
  discoverEquivariantTransfer,
  evaluateOperationalIntelligence,
  runAutonomousRepresentationSolver,
  valueOfComputation,
} from '../../code/base/autonomous-representation'

function main(): void {
  const t0 = performance.now()

  const sourceWorld = new HiddenOntologyWorld(createCanonicalHiddenWorld())
  const twinWorld = new HiddenOntologyWorld(createPermutedTwinWorld(createCanonicalHiddenWorld()))

  // 1. Full autonomous representation solver on zero-label hidden-ontology environment
  const fullReport = runAutonomousRepresentationSolver(sourceWorld, {
    enableSplit: true,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: true,
  })

  assert.ok(
    fullReport.transitionContradictionsBeforeSplit > 0,
    'Coarse initial abstraction must expose transition contradictions before CEGAR split',
  )
  assert.ok(fullReport.missingGapDetected !== null, 'Bidirectional probe must expose unbridged missing gap P_missing')
  assert.ok(fullReport.splitsPerformed >= 1, 'CEGAR must invent at least one distinguishing predicate')
  assert.equal(
    fullReport.transitionContradictionsAfterSplit,
    0,
    'CEGAR splits must drive transition contradictions to exact 0',
  )
  assert.ok(
    fullReport.postSplitClassCount > fullReport.initialClassCount,
    'CEGAR split must strictly refine abstract class count',
  )
  assert.ok(
    fullReport.postMergeClassCount < fullReport.postSplitClassCount,
    `Behavioral Merge must strictly compress redundant classes (${fullReport.postMergeClassCount} < ${fullReport.postSplitClassCount})`,
  )
  assert.equal(
    fullReport.transitionContradictionsAfterMerge,
    0,
    'Behavioral Merge must preserve exact 0 transition contradictions',
  )
  assert.equal(fullReport.solved, true, 'Solver must find and verify a live ground-truth solution')
  assert.ok(fullReport.solutionSteps >= 5, 'Ground-truth solution must require multi-step push-switch-unlock sequence')
  assert.equal(fullReport.macroName, 'macro_unlock_and_reach', 'Macro Compose must crystallize reusable skill')
  assert.equal(fullReport.macroDepthAfter, 1, 'Crystallized macro must compress planning depth to 1')
  assert.ok(
    fullReport.macroCompressionObjectiveAfter < fullReport.macroCompressionObjectiveBefore,
    'Resource-weighted compression objective J(f) must strictly decrease',
  )

  // 2. Equivariant Analogy Transfer to Surface-Permuted Isomorphic Twin
  const transfer = discoverEquivariantTransfer(sourceWorld, twinWorld, fullReport, true)
  assert.equal(transfer.mappingFound, true, 'Equivariant analogy must discover action and channel bijection')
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

  // 3. 50%-boundary curriculum, VOC metareasoning, and operational intelligence I_B(A, D)
  assert.equal(curriculumPriority(0.5), 1.0, 'U(0.5) must peak at 1.0')
  assert.ok(curriculumPriority(0.5) > curriculumPriority(0.1), 'Boundary problem must outrank hard low-p problem')
  assert.ok(curriculumPriority(0.5) > curriculumPriority(0.9), 'Boundary problem must outrank trivial high-p problem')
  assert.ok(valueOfComputation(0.8, 0.2) > 0, 'Positive net gain must yield positive VOC')
  assert.ok(valueOfComputation(0.1, 0.5) < 0, 'Excess compute cost must yield negative VOC')

  // 4. Fail-closed negative-control ablation mutants!
  // Mutant 1: disable CEGAR Split
  const noSplit = runAutonomousRepresentationSolver(sourceWorld, {
    enableSplit: false,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: true,
  })
  assert.equal(noSplit.splitsPerformed, 0)
  assert.ok(noSplit.transitionContradictionsAfterSplit > 0, 'Mutant 1: disabling Split must leave contradictions unresolved')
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

  // Operational intelligence delta across ablation vs full solver
  const intel = evaluateOperationalIntelligence([noSplit.solved ? 1 : 0, 0], [fullReport.solved ? 1 : 0, transfer.transferredSolved ? 1 : 0], 1)
  assert.equal(intel.intelligenceBefore, 0)
  assert.equal(intel.intelligenceAfter, 1)
  assert.equal(intel.learningRate, 1)

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS cegar-autonomous-solver | splits=${fullReport.splitsPerformed}` +
      ` | classes ${fullReport.initialClassCount}->${fullReport.postSplitClassCount}->${fullReport.postMergeClassCount}` +
      ` | contradictions ${fullReport.transitionContradictionsBeforeSplit}->0` +
      ` | macro depth ${fullReport.macroDepthBefore}->${fullReport.macroDepthAfter}` +
      ` | twin transfer probes=${transfer.twinExplorationSteps}/${transfer.sourceExplorationSteps}` +
      ` | mutants=4/4 killed | ${elapsedMs}ms`,
  )
}

main()
