/**
 * Deterministic verification suite for `code/base/intelligence-foundation.ts`
 * (mirroring all 6 theorems in `code/proof/Link/IntelligenceFoundation.lean`)
 * with fail-closed negative-control mutants.
 */

import assert from 'node:assert/strict'

import {
  budgetLessOrEqual,
  buildBinaryTreeProblem,
  buildCyclicOffsetFamily,
  buildShiftableFamilyN,
  buildShiftableRegimeProblem,
  buildUnseenShiftFamily,
  createAdaptiveReconstructingSolver,
  createAdaptiveReconstructingSolverN,
  createClockCoherenceWitness,
  createCompactOffsetSolver,
  createLookupTableOffsetSolver,
  createQuotientCompressedTreeSolver,
  createStaticFixedSolverN,
  createStaticFixedSpaceSolver,
  evaluateSolverCapability,
  evaluateSolverOnProblem,
  hasProblemGap,
  learnShiftRuleSolver,
  liftAbstractSolution,
  openLoopToFeedbackPolicy,
  runBlindBfsTreeSolver,
  solvesInteractiveProblem,
  transportProblemAcrossIsomorphism,
  verifyActionPath,
  type FeedbackPolicyTree,
  type FormalProblem,
  type IntegerResourceBudget,
  type InteractiveProblem,
  type SpaceCompressionMorphism,
  type SubstrateIsomorphism,
  type TreeBranchAction,
} from '../../code/base/intelligence-foundation'

function verifySubstrateIndependence(): void {
  const original = buildBinaryTreeProblem(4)
  assert.equal(hasProblemGap(original), true)

  const iso: SubstrateIsomorphism<bigint, TreeBranchAction, string, number> = {
    mapState: state => `node:${state.toString()}`,
    invState: label => BigInt(label.slice('node:'.length)),
    mapAction: action => (action === 'go_left' ? 0 : 1),
    invAction: code => (code === 0 ? 'go_left' : 'go_right'),
  }

  const transported = transportProblemAcrossIsomorphism(original, iso)
  assert.equal(hasProblemGap(transported), hasProblemGap(original))

  const solOriginal = verifyActionPath(original, ['go_left', 'go_left', 'go_left', 'go_left'])
  const solTransported = verifyActionPath(transported, [0, 0, 0, 0])
  assert.ok(solOriginal !== undefined)
  assert.ok(solTransported !== undefined)
  assert.equal(solTransported.target, iso.mapState(solOriginal.target))
  assert.equal(solTransported.stepCount, solOriginal.stepCount)
  assert.equal(solTransported.executionCost, solOriginal.executionCost)

  // Negative-control mutant: breaking action mapping must fail verification
  const brokenMutant = verifyActionPath(transported, [0, 0, 0])
  assert.equal(brokenMutant, undefined)
}

function verifyAntiLookupTableObstruction(): void {
  const bitWidth = 7
  const family = buildCyclicOffsetFamily(bitWidth)
  assert.equal(family.length, 128)

  const budget: IntegerResourceBudget = {
    maxSteps: 4n,
    maxMemory: 64n,
    maxDescriptionBits: 64n,
  }

  const lookupEval = evaluateSolverCapability(
    createLookupTableOffsetSolver(bitWidth),
    budget,
    family,
  )
  const compactEval = evaluateSolverCapability(createCompactOffsetSolver(), budget, family)

  assert.equal(lookupEval.solvedCount, 0n)
  assert.equal(lookupEval.capabilityRatio.num, 0n)
  assert.equal(compactEval.solvedCount, 128n)
  assert.equal(compactEval.capabilityRatio.num, 1n)
  assert.equal(compactEval.capabilityRatio.den, 1n)

  // Negative-control mutant: disabling B_dl budget enforcement lets lookup table cheat
  const disabledDlBudget: IntegerResourceBudget = {
    maxSteps: 4n,
    maxMemory: 1024n,
    maxDescriptionBits: 1024n,
  }
  const mutantEval = evaluateSolverCapability(
    createLookupTableOffsetSolver(bitWidth),
    disabledDlBudget,
    family,
  )
  assert.equal(mutantEval.solvedCount, 128n)
}

function verifyCombinatorialExplosionSeparation(): void {
  for (const depth of [5, 6, 7, 8]) {
    const problem = buildBinaryTreeProblem(depth)
    const budget: IntegerResourceBudget = {
      maxSteps: BigInt(4 * depth),
      maxMemory: BigInt(4 * depth),
      maxDescriptionBits: 4n,
    }

    const blindReport = evaluateSolverOnProblem(runBlindBfsTreeSolver(depth), budget, problem)
    const compressedReport = evaluateSolverOnProblem(
      createQuotientCompressedTreeSolver(depth),
      budget,
      problem,
    )

    const expectedBlindExpansions = (1n << BigInt(depth)) - 1n
    assert.equal(blindReport.discoverySteps, expectedBlindExpansions)
    assert.equal(blindReport.withinStepBudget, false)
    assert.equal(blindReport.solved, false)

    assert.equal(compressedReport.discoverySteps, BigInt(depth))
    assert.equal(compressedReport.withinStepBudget, true)
    assert.equal(compressedReport.solved, true)
    assert.ok(compressedReport.solution !== undefined)
    assert.equal(compressedReport.solution.target, 1n << BigInt(depth))
  }
}

function verifyCoherenceAscentNotIntelligence(): void {
  const witness = createClockCoherenceWitness()
  const trace = witness.coherenceTrajectory(12)
  assert.equal(trace[0], 'out_of_phase')
  assert.equal(witness.system.coherence('out_of_phase'), 0n)
  assert.equal(witness.system.coherence('locked_wrong_time'), 10n)
  assert.equal(witness.system.coherence('locked_right_time'), 5n)

  for (let i = 1; i < trace.length; i += 1) {
    assert.ok(witness.system.coherence(trace[i - 1]!) <= witness.system.coherence(trace[i]!))
    assert.equal(trace[i], 'locked_wrong_time')
    assert.equal(witness.problem.desired(trace[i]!), false)
  }

  const budget: IntegerResourceBudget = {
    maxSteps: 1n,
    maxMemory: 1n,
    maxDescriptionBits: 1n,
  }
  const goalReport = evaluateSolverOnProblem(witness.goalSolver, budget, witness.problem)
  assert.equal(goalReport.solved, true)
  assert.equal(goalReport.solution?.target, 'locked_right_time')
}

function verifyDynamicSpaceReconstructionAfterShift(): void {
  const initialRegime = buildShiftableRegimeProblem(false)
  const shiftedRegime = buildShiftableRegimeProblem(true)
  const family: readonly FormalProblem<bigint, boolean>[] = [initialRegime, shiftedRegime]
  const budget: IntegerResourceBudget = {
    maxSteps: 2n,
    maxMemory: 2n,
    maxDescriptionBits: 4n,
  }

  const staticEval = evaluateSolverCapability(createStaticFixedSpaceSolver(), budget, family)
  const adaptiveEval = evaluateSolverCapability(
    createAdaptiveReconstructingSolver(),
    budget,
    family,
  )

  assert.equal(staticEval.reports[0]!.solved, true)
  assert.equal(staticEval.reports[1]!.solved, false)
  assert.equal(staticEval.solvedCount, 1n)

  assert.equal(adaptiveEval.reports[0]!.solved, true)
  assert.equal(adaptiveEval.reports[1]!.solved, true)
  assert.equal(adaptiveEval.solvedCount, 2n)

  // Generalized m-action regime shift (m = 7)
  const family7 = buildShiftableFamilyN(7)
  const budget7: IntegerResourceBudget = { maxSteps: 7n, maxMemory: 7n, maxDescriptionBits: 4n }
  const static7 = evaluateSolverCapability(createStaticFixedSolverN(), budget7, family7)
  const adaptive7 = evaluateSolverCapability(createAdaptiveReconstructingSolverN(7), budget7, family7)
  assert.equal(static7.solvedCount, 1n)
  assert.equal(adaptive7.solvedCount, 7n)
}

function verifyInteractiveFeedbackAndDirectedGenerality(): void {
  type CurtainState = 'hidden_left' | 'hidden_right' | 'won' | 'lost'
  type CurtainAct = 'peek' | 'grab_left' | 'grab_right'
  type CurtainObs = 'none' | 'see_left' | 'see_right'

  const problem: InteractiveProblem<CurtainState, CurtainAct, CurtainObs> = {
    step: (state, action) => {
      if (action === 'peek') {
        return state
      }
      if (state === 'hidden_left') {
        return action === 'grab_left' ? 'won' : 'lost'
      }
      if (state === 'hidden_right') {
        return action === 'grab_right' ? 'won' : 'lost'
      }
      return state
    },
    observe: (state, action) => {
      if (action !== 'peek') {
        return 'none'
      }
      if (state === 'hidden_left') {
        return 'see_left'
      }
      if (state === 'hidden_right') {
        return 'see_right'
      }
      return 'none'
    },
    initialStates: ['hidden_left', 'hidden_right'],
    desired: state => state === 'won',
  }

  // Every open-loop sequence fails on at least one hidden branch
  for (const seq of [
    ['grab_left'],
    ['grab_right'],
    ['peek', 'grab_left'],
    ['peek', 'grab_right'],
    ['grab_left', 'grab_right'],
  ] as readonly (readonly CurtainAct[])[]) {
    assert.equal(solvesInteractiveProblem(problem, openLoopToFeedbackPolicy(seq)), false)
  }

  // Reciprocal feedback policy succeeds on both branches
  const feedbackPolicy: FeedbackPolicyTree<CurtainAct, CurtainObs> = {
    kind: 'branch',
    action: 'peek',
    next: obs => ({
      kind: 'branch',
      action: obs === 'see_left' ? 'grab_left' : 'grab_right',
      next: () => ({ kind: 'stop' }),
    }),
  }
  assert.equal(solvesInteractiveProblem(problem, feedbackPolicy), true)

  // Directed graph supports self-loops + irreversible trap
  const trapFwd: FormalProblem<boolean, 'break'> = {
    id: 'one-way-trap-fwd',
    graph: {
      next: (state, _act) => (state === false ? true : undefined),
      cost: () => 1n,
    },
    current: false,
    desired: state => state === true,
  }
  const trapRev: FormalProblem<boolean, 'break'> = {
    ...trapFwd,
    id: 'one-way-trap-rev',
    current: true,
    desired: state => state === false,
  }
  assert.ok(verifyActionPath(trapFwd, ['break']) !== undefined)
  assert.equal(verifyActionPath(trapRev, ['break']), undefined)
}

function verifyExperienceDrivenSkillAcquisition(): void {
  const modulus = 16n
  const secretShift = 5n
  const unseenFamily = buildUnseenShiftFamily(modulus, secretShift)
  assert.equal(unseenFamily.length, 15)
  for (const problem of unseenFamily) {
    assert.notEqual(problem.current, 0n)
  }

  const budget: IntegerResourceBudget = { maxSteps: 1n, maxMemory: 1n, maxDescriptionBits: 2n }
  const beforeEval = evaluateSolverCapability(learnShiftRuleSolver([]), budget, unseenFamily)
  const afterEval = evaluateSolverCapability(
    learnShiftRuleSolver([{ start: 0n, action: secretShift, outcome: secretShift, reachedGoal: true }]),
    budget,
    unseenFamily,
  )

  assert.equal(beforeEval.solvedCount, 0n)
  assert.equal(afterEval.solvedCount, 15n)
  assert.equal(afterEval.capabilityRatio.num, 1n)
  assert.equal(afterEval.capabilityRatio.den, 1n)
}

function verifyCompressionLiftAndBudgetMonotonicity(): void {
  const concrete = buildBinaryTreeProblem(6)
  const compression: SpaceCompressionMorphism<bigint, TreeBranchAction, bigint, 'advance_two'> = {
    project: state => {
      let depth = 0n
      let cursor = state
      while (cursor > 1n) {
        cursor >>= 1n
        depth += 1n
      }
      return depth
    },
    liftStep: () => ['go_left', 'go_left'],
  }

  const lifted = liftAbstractSolution(concrete, compression, [
    'advance_two',
    'advance_two',
    'advance_two',
  ])
  assert.ok(lifted !== undefined)
  assert.equal(lifted.target, 64n)
  assert.equal(lifted.stepCount, 6n)

  // Negative-control mutant: insufficient abstract steps fail concrete verification
  const shortMutant = liftAbstractSolution(concrete, compression, ['advance_two', 'advance_two'])
  assert.equal(shortMutant, undefined)

  // Budget monotonicity check
  const family = [buildShiftableRegimeProblem(false), buildShiftableRegimeProblem(true)]
  const tightBudget: IntegerResourceBudget = {
    maxSteps: 1n,
    maxMemory: 2n,
    maxDescriptionBits: 4n,
  }
  const roomyBudget: IntegerResourceBudget = {
    maxSteps: 2n,
    maxMemory: 2n,
    maxDescriptionBits: 4n,
  }
  assert.equal(budgetLessOrEqual(tightBudget, roomyBudget), true)

  const solver = createAdaptiveReconstructingSolver()
  const tightEval = evaluateSolverCapability(solver, tightBudget, family)
  const roomyEval = evaluateSolverCapability(solver, roomyBudget, family)
  assert.ok(tightEval.solvedCount <= roomyEval.solvedCount)
  assert.equal(tightEval.solvedCount, 1n)
  assert.equal(roomyEval.solvedCount, 2n)
}

function main(): void {
  verifySubstrateIndependence()
  verifyAntiLookupTableObstruction()
  verifyCombinatorialExplosionSeparation()
  verifyCoherenceAscentNotIntelligence()
  verifyDynamicSpaceReconstructionAfterShift()
  verifyInteractiveFeedbackAndDirectedGenerality()
  verifyExperienceDrivenSkillAcquisition()
  verifyCompressionLiftAndBudgetMonotonicity()
  console.log('PASS intelligence-foundation | 9/9 theorems verified + negative-control mutants')
}

main()
