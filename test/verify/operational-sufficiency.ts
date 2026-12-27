/**
 * Deterministic Verification Suite: Operational Sufficiency, Four-Pillar Minimality,
 * Constructive Novelty Beyond Library Chaining, and 8-Cell Orthogonal Independence
 * (Link Theory — Theorem 34)
 *
 * Mirrors `code/proof/Link/OperationalSufficiencyAndNovelty.lean`
 * (`Link.operational_intelligence_necessary_sufficient_and_orthogonal`) with dual-pass
 * bit-identical determinism, zero floats, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import {
  type AdaptiveAgentModel,
  createModularAdaptiveAgent,
} from '../../code/base/adaptive-intelligence'
import { type TwoClockState } from '../../code/base/intelligence-foundation'
import {
  type TriadChannelSystem,
  actionSumModTwo,
  buildFlippedBinaryTreeProblem,
  buildFullMemorizedShiftProgram,
  buildLookupComparisonSpec,
  buildModularOperationalSpec,
  buildModularShiftProblem,
  buildNovelParityProblem,
  buildNovelParityUnseenFamily,
  buildPriorEvenFamily,
  buildPriorEvenLibrary,
  buildTreeOperationalSpec,
  buildTwoClockOperationalSpec,
  computeL0StarReachableStates,
  constructOrthogonalTriadSystem,
  createBlindBfsCounterfeit,
  createCalibratedClockAgent,
  createCoherenceClockCounterfeit,
  createCompressedTreeAgent,
  createFrozenStaticCounterfeit,
  createLookupTableCounterfeit,
  createUnseenOnlyDropC1Counterfeit,
  evaluateCoherenceAndGoodhartTampering,
  evaluateFourPillarMinimalityMatrix,
  evaluateOperationalIntelligenceCriterion,
  evaluateTriadChannelSystem,
  isChainedFromLibrary,
  verifyAllEightOrthogonalTriadCells,
  verifyNoveltyBeyondLibraryChaining,
} from '../../code/base/operational-sufficiency'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrowsRangeError(action: () => void, label: string): void {
  assertions += 1
  let threw = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      threw = true
    }
  }
  if (!threw) {
    throw new Error(`Expected RangeError for ${label}`)
  }
}

/* ============================================================================
 * 1. Exact Non-Circular Operational Criterion (C1..C4) & Joint-Budget Cutoff
 * ========================================================================== */

function verifyNonCircularOperationalCharacterization(): string {
  const cases: readonly { readonly m: bigint; readonly s1: bigint; readonly s2: bigint }[] = [
    { m: 4n, s1: 1n, s2: 3n },
    { m: 5n, s1: 2n, s2: 4n },
    { m: 7n, s1: 3n, s2: 6n },
    { m: 8n, s1: 5n, s2: 2n },
    { m: 12n, s1: 7n, s2: 11n },
  ]
  const digests: string[] = []

  for (let i = 0; i < cases.length; i += 1) {
    const tc = cases[i]!
    const spec = buildModularOperationalSpec(tc.m, tc.s1, tc.s2)
    const agent = createModularAdaptiveAgent(tc.m)
    const evalOk = evaluateOperationalIntelligenceCriterion(spec, agent)

    assert(evalOk.equivalenceMatches, `m=${tc.m.toString()}: exact <-> equivalence matches`)
    assert(evalOk.satisfiesOperationalIntelligence, `m=${tc.m.toString()}: adaptive agent satisfies criterion`)
    assert(evalOk.pillars.c1SealedExternalGap, `m=${tc.m.toString()}: C1 passes`)
    assert(evalOk.pillars.c2DescriptionCompression, `m=${tc.m.toString()}: C2 passes`)
    assert(evalOk.pillars.c3TractableSearch, `m=${tc.m.toString()}: C3 passes`)
    assert(evalOk.pillars.c4AdaptiveGeneralization, `m=${tc.m.toString()}: C4 passes`)
    assert(evalOk.failureReasons.length === 0, `m=${tc.m.toString()}: zero failure reasons`)
    assert(evalOk.seenSolvedCount === 1n, `m=${tc.m.toString()}: seen solved 1/1`)
    assert(evalOk.unseenJointEvaluation.solvedCount === tc.m - 1n, `m=${tc.m.toString()}: unseen solved (m-1)/(m-1)`)
    assert(evalOk.shiftedJointEvaluation.solvedCount === tc.m - 1n, `m=${tc.m.toString()}: shifted solved (m-1)/(m-1)`)

    // Tight joint-budget starvation negative control: dropping jointUnseenSteps by 1 flips C4 & overall to false
    const starvedSpec = {
      ...spec,
      jointUnseenSteps: tc.m - 1n,
    }
    const evalStarved = evaluateOperationalIntelligenceCriterion(starvedSpec, agent)
    assert(evalStarved.equivalenceMatches, `m=${tc.m.toString()} starved: <-> equivalence still matches`)
    assert(evalStarved.pillars.c1SealedExternalGap, `m=${tc.m.toString()} starved: C1 still true`)
    assert(evalStarved.pillars.c2DescriptionCompression, `m=${tc.m.toString()} starved: C2 still true`)
    assert(evalStarved.pillars.c3TractableSearch, `m=${tc.m.toString()} starved: C3 still true`)
    assert(!evalStarved.pillars.c4AdaptiveGeneralization, `m=${tc.m.toString()} starved: C4 fails`)
    assert(!evalStarved.satisfiesOperationalIntelligence, `m=${tc.m.toString()} starved: overall fails`)
    assert(evalStarved.unseenJointEvaluation.solvedCount === 0n, `m=${tc.m.toString()} starved: unseen joint count 0`)

    digests.push(
      `m=${tc.m.toString()}:bits=${evalOk.trainedDescriptionBits.toString()}:unseen=${evalOk.unseenJointEvaluation.solvedCount.toString()}`,
    )
  }

  return digests.join('|')
}

/* ============================================================================
 * 2. Strict Four-Pillar Minimality (4 x 4 Drop-One Counterfeit Matrix)
 * ========================================================================== */

function verifyFourPillarMinimalityMatrix(): string {
  const configs: readonly {
    readonly modulus: bigint
    readonly shift1: bigint
    readonly shift2: bigint
    readonly treeDepth: number
  }[] = [
    { modulus: 4n, shift1: 1n, shift2: 3n, treeDepth: 5 },
    { modulus: 6n, shift1: 2n, shift2: 5n, treeDepth: 6 },
    { modulus: 8n, shift1: 3n, shift2: 7n, treeDepth: 7 },
  ]
  const digests: string[] = []

  for (let i = 0; i < configs.length; i += 1) {
    const cfg = configs[i]!
    const report = evaluateFourPillarMinimalityMatrix(
      cfg.modulus,
      cfg.shift1,
      cfg.shift2,
      cfg.treeDepth,
    )

    assert(report.allFourMinimalityChecksPassed, `cfg=${i}: full 4-pillar minimality matrix passed`)

    // Every single evaluation must respect the exact <-> equivalence
    const allEvals = [
      report.genuineModularAdaptive,
      report.genuineCalibratedClock,
      report.genuineCompressedTree,
      report.dropC1UnseenOnly,
      report.dropC1CoherenceClock,
      report.dropC2LookupTable,
      report.dropC3BlindBfs,
      report.dropC4FrozenRegime,
      report.dropC4UntrainedStatic,
    ]
    for (let j = 0; j < allEvals.length; j += 1) {
      assert(allEvals[j]!.equivalenceMatches, `cfg=${i} eval=${allEvals[j]!.agentName}: <-> matches`)
    }

    // Genuine witnesses: T, T, T, T
    assert(report.genuineModularAdaptive.satisfiesOperationalIntelligence, `cfg=${i}: genuine modular passes`)
    assert(report.genuineCalibratedClock.satisfiesOperationalIntelligence, `cfg=${i}: genuine clock passes`)
    assert(report.genuineCompressedTree.satisfiesOperationalIntelligence, `cfg=${i}: genuine tree passes`)

    // Drop C1 strict diagonal (F, T, T, T) on modularOperationalSpec
    assert(!report.dropC1UnseenOnly.pillars.c1SealedExternalGap, `cfg=${i}: drop C1 strict fails C1`)
    assert(report.dropC1UnseenOnly.pillars.c2DescriptionCompression, `cfg=${i}: drop C1 strict keeps C2`)
    assert(report.dropC1UnseenOnly.pillars.c3TractableSearch, `cfg=${i}: drop C1 strict keeps C3`)
    assert(report.dropC1UnseenOnly.pillars.c4AdaptiveGeneralization, `cfg=${i}: drop C1 strict keeps C4`)
    assert(!report.dropC1UnseenOnly.satisfiesOperationalIntelligence, `cfg=${i}: drop C1 strict fails overall`)
    assert(report.dropC1UnseenOnly.seenSolvedCount === 0n, `cfg=${i}: drop C1 strict solves 0 seen tasks`)

    // Drop C1 external-calibration & anti-Goodhart collapse witness
    assert(!report.dropC1CoherenceClock.pillars.c1SealedExternalGap, `cfg=${i}: drop C1 coherence fails C1`)
    assert(report.dropC1CoherenceClock.pillars.c2DescriptionCompression, `cfg=${i}: drop C1 coherence keeps C2`)
    assert(report.dropC1CoherenceClock.pillars.c3TractableSearch, `cfg=${i}: drop C1 coherence keeps C3`)
    assert(!report.dropC1CoherenceClock.satisfiesOperationalIntelligence, `cfg=${i}: drop C1 coherence fails overall`)
    assert(report.dropC1CoherenceClock.seenSolvedCount === 0n, `cfg=${i}: drop C1 coherence solves 0 external tasks`)
    assert(report.dropC1Goodhart.internalCoherenceLockedAtMax, `cfg=${i}: internal coherence locked at max 1`)
    assert(report.dropC1Goodhart.tamperedNominalPassCount === 1n, `cfg=${i}: Goodhart tampered nominal = 1/1`)
    assert(report.dropC1Goodhart.immutableExternalPassCount === 0n, `cfg=${i}: immutable external = 0/1`)

    // Drop C2: memorized lookup table (T, F, T, T)
    assert(report.dropC2LookupTable.pillars.c1SealedExternalGap, `cfg=${i}: drop C2 keeps C1`)
    assert(!report.dropC2LookupTable.pillars.c2DescriptionCompression, `cfg=${i}: drop C2 fails C2`)
    assert(report.dropC2LookupTable.pillars.c3TractableSearch, `cfg=${i}: drop C2 keeps C3`)
    assert(report.dropC2LookupTable.pillars.c4AdaptiveGeneralization, `cfg=${i}: drop C2 keeps C4`)
    assert(!report.dropC2LookupTable.satisfiesOperationalIntelligence, `cfg=${i}: drop C2 fails overall`)
    assert(
      report.dropC2LookupProgramBits > report.dropC2TightBudgetBits,
      `cfg=${i}: lookup bits (${report.dropC2LookupProgramBits.toString()}) > tight budget (${report.dropC2TightBudgetBits.toString()})`,
    )
    assert(report.dropC2LookupTable.seenSolvedCount === 0n, `cfg=${i}: lookup scores 0 under tight B_dl`)

    // Drop C3: blind FIFO BFS (T, T, F, T) with genuine polarity transition-rule shift
    assert(report.dropC3BlindBfs.pillars.c1SealedExternalGap, `cfg=${i}: drop C3 keeps C1`)
    assert(report.dropC3BlindBfs.pillars.c2DescriptionCompression, `cfg=${i}: drop C3 keeps C2`)
    assert(!report.dropC3BlindBfs.pillars.c3TractableSearch, `cfg=${i}: drop C3 fails C3`)
    assert(report.dropC3BlindBfs.pillars.c4AdaptiveGeneralization, `cfg=${i}: drop C3 keeps C4`)
    assert(!report.dropC3BlindBfs.satisfiesOperationalIntelligence, `cfg=${i}: drop C3 fails overall`)
    assert(report.dropC3BlindBfs.seenSolvedCount === 0n, `cfg=${i}: blind BFS scores 0 under tight B_steps`)
    assert(report.dropC3UnadaptedFailsShiftedTree, `cfg=${i}: unadapted go_left solver fails flipped tree shift`)

    // Drop C4: frozen static script (T, T, T, F) + untrained static agent
    assert(report.dropC4FrozenRegime.pillars.c1SealedExternalGap, `cfg=${i}: drop C4 keeps C1`)
    assert(report.dropC4FrozenRegime.pillars.c2DescriptionCompression, `cfg=${i}: drop C4 keeps C2`)
    assert(report.dropC4FrozenRegime.pillars.c3TractableSearch, `cfg=${i}: drop C4 keeps C3`)
    assert(!report.dropC4FrozenRegime.pillars.c4AdaptiveGeneralization, `cfg=${i}: drop C4 fails C4`)
    assert(!report.dropC4FrozenRegime.satisfiesOperationalIntelligence, `cfg=${i}: drop C4 fails overall`)
    assert(report.dropC4FrozenRegime.shiftedJointEvaluation.solvedCount === 0n, `cfg=${i}: frozen scores 0 on shifted`)
    assert(report.dropC4UntrainedStatic.unseenJointEvaluation.solvedCount === 0n, `cfg=${i}: static scores 0 on unseen`)
    assert(!report.dropC4UntrainedStatic.satisfiesOperationalIntelligence, `cfg=${i}: untrained static fails overall`)

    digests.push(
      `m=${cfg.modulus.toString()}:d=${String(cfg.treeDepth)}:lut=${report.dropC2LookupProgramBits.toString()}/${report.dropC2TightBudgetBits.toString()}`,
    )
  }

  return digests.join('|')
}

/* ============================================================================
 * 3. Constructive Novelty Beyond Chaining Prior Known Techniques (L0*)
 * ========================================================================== */

function verifyNoveltyBeyondLibraryChainingSuite(): string {
  // Submonoid membership unit checks (positive + negative + empty-word safety)
  const libWithEmpty: readonly (readonly bigint[])[] = [[], [2n], [2n, 2n]]
  assert(isChainedFromLibrary(libWithEmpty, []), 'L0*: empty plan is always in L0*')
  assert(isChainedFromLibrary(libWithEmpty, [2n]), 'L0*: [2] in L0*')
  assert(isChainedFromLibrary(libWithEmpty, [2n, 2n, 2n]), 'L0*: [2, 2, 2] in L0*')
  assert(!isChainedFromLibrary(libWithEmpty, [1n]), 'L0*: [1] NOT in L0*')
  assert(!isChainedFromLibrary(libWithEmpty, [2n, 1n, 2n]), 'L0*: [2, 1, 2] NOT in L0*')
  assert(actionSumModTwo([2n, 4n, 2n]) === 0n, 'actionSumModTwo even sum = 0')
  assert(actionSumModTwo([2n, 3n, 2n]) === 1n, 'actionSumModTwo odd sum = 1')

  const cases: readonly { readonly halfModulus: bigint; readonly oddShift: bigint; readonly maxDepth: number }[] = [
    { halfModulus: 2n, oddShift: 1n, maxDepth: 6 },
    { halfModulus: 2n, oddShift: 3n, maxDepth: 6 },
    { halfModulus: 3n, oddShift: 5n, maxDepth: 6 },
    { halfModulus: 4n, oddShift: 7n, maxDepth: 6 },
    { halfModulus: 6n, oddShift: 5n, maxDepth: 5 },
  ]
  const digests: string[] = []

  for (let i = 0; i < cases.length; i += 1) {
    const tc = cases[i]!
    const report = verifyNoveltyBeyondLibraryChaining(tc.halfModulus, tc.oddShift, tc.maxDepth)

    assert(report.noveltyVerified, `halfM=${tc.halfModulus.toString()} odd=${tc.oddShift.toString()}: novelty verified`)
    assert(report.priorLibraryAllEven, `halfM=${tc.halfModulus.toString()}: L0 all even`)
    assert(
      report.priorFamilySolvedCount === report.priorFamilySize && report.priorFamilySize === 2n * tc.halfModulus,
      `halfM=${tc.halfModulus.toString()}: L0 solves full prior family`,
    )
    assert(
      report.algebraicParityInvariantBlocksAllL0Chains,
      `halfM=${tc.halfModulus.toString()}: parity invariant blocks all of L0*`,
    )
    assert(
      report.exhaustiveBoundedChainsTested === (1n << BigInt(tc.maxDepth + 1)) - 1n,
      `halfM=${tc.halfModulus.toString()}: exact exhaustive chain count 2^(d+1)-1`,
    )
    assert(report.exhaustiveBoundedChainsSolved === 0n, `halfM=${tc.halfModulus.toString()}: 0 chains in L0* solve P_novel`)
    assert(report.synthesizedDelta === tc.oddShift, `halfM=${tc.halfModulus.toString()}: inferred delta == oddShift`)
    assert(!report.synthesizedPlanInPriorL0Star, `halfM=${tc.halfModulus.toString()}: [delta] outside L0*`)
    assert(report.synthesizedPlanInExpandedL1Star, `halfM=${tc.halfModulus.toString()}: [delta] inside L1*`)
    assert(
      report.unseenNovelSolvedCount === 2n * tc.halfModulus - 1n,
      `halfM=${tc.halfModulus.toString()}: solves all (2m-1) unseen novel tasks`,
    )
    assert(
      report.solverDescriptionBits === report.tightBudgetBits,
      `halfM=${tc.halfModulus.toString()}: fits exact tight bit budget`,
    )

    digests.push(
      `2m=${report.modulus.toString()}:odd=${report.oddShift.toString()}:tested=${report.exhaustiveBoundedChainsTested.toString()}:solved=${report.unseenNovelSolvedCount.toString()}`,
    )
  }

  return digests.join('|')
}

/* ============================================================================
 * 4. Exact 8-Cell Orthogonal Independence (Capability x Valence x External Choice)
 * ========================================================================== */

function verifyEightCellOrthogonalTriad(): string {
  const result = verifyAllEightOrthogonalTriadCells()
  assert(result.cells.length === 8, 'triad: exactly 8 cells enumerated')
  assert(result.allEightCellsMatched, 'triad: all 8 cells live-verified')

  let sawCapOnly = false
  let sawValExtNoCap = false

  for (let i = 0; i < result.cells.length; i += 1) {
    const cell = result.cells[i]!
    assert(cell.matchesExactCell, `triad ${cell.cellLabel}: exact match`)
    assert(cell.solvesNovelProblem === cell.targetCapability, `triad ${cell.cellLabel}: cap matches`)
    assert(cell.hasNontrivialValence === cell.targetValence, `triad ${cell.cellLabel}: val matches`)
    assert(cell.usesExternalChoice === cell.targetExternalChoice, `triad ${cell.cellLabel}: ext matches`)
    assert(cell.l0StarReachableCount === 2n, `triad ${cell.cellLabel}: L0* reaches exactly {0, 2}`)
    assert(
      cell.distinctBranchingPlansObserved === cell.targetExternalChoice,
      `triad ${cell.cellLabel}: choice oracle actually branches executable plans iff ext=true`,
    )
    if (cell.targetExternalChoice) {
      assert(cell.sampleOracleBits.length === 4, `triad ${cell.cellLabel}: oracle emitted 4 sample bits`)
    } else {
      assert(cell.sampleOracleBits.length === 0, `triad ${cell.cellLabel}: no external oracle`)
    }
    if (cell.targetCapability && !cell.targetValence && !cell.targetExternalChoice) {
      sawCapOnly = true
    }
    if (!cell.targetCapability && cell.targetValence && cell.targetExternalChoice) {
      sawValExtNoCap = true
    }
  }

  assert(sawCapOnly, 'triad: (cap=true, val=false, ext=false) cell verified')
  assert(sawValExtNoCap, 'triad: (cap=false, val=true, ext=true) cell verified')

  // Direct standalone single-cell cross-check
  const detCapSystem = constructOrthogonalTriadSystem(true, false, false)
  const detCapEval = evaluateTriadChannelSystem(detCapSystem, true, false, false)
  assert(detCapEval.matchesExactCell && detCapEval.solvesNovelProblem, 'direct (T,F,F) check')

  const valExtNoCapSystem = constructOrthogonalTriadSystem(false, true, true)
  const valExtNoCapEval = evaluateTriadChannelSystem(valExtNoCapSystem, false, true, true)
  assert(valExtNoCapEval.matchesExactCell && !valExtNoCapEval.solvesNovelProblem, 'direct (F,T,T) check')

  // Negative Control: Even-shift problem solvable by L0* = [[2]] MUST report solvesNovelProblem = false
  // even when plan = [1, 1] is syntactically outside L0*!
  const nonNovelEvenSystem: TriadChannelSystem = {
    cellLabel: 'neg_even_shift_reachable_by_L0_star',
    problem: buildModularShiftProblem(4n, 2n, 0n),
    priorLibrary: [[2n]],
    selectedPlan: () => [1n, 1n],
    valence: () => 0n,
  }
  const reachableEven = computeL0StarReachableStates(
    nonNovelEvenSystem.problem,
    nonNovelEvenSystem.priorLibrary,
  )
  assert(reachableEven.has(0n) && reachableEven.has(2n), 'neg_even: L0* closure contains goal state 2')
  const nonNovelEval = evaluateTriadChannelSystem(nonNovelEvenSystem, false, false, false)
  assert(!nonNovelEval.solvesNovelProblem, 'neg_even: L0*-reachable goal rejected as non-novel')
  assert(nonNovelEval.matchesExactCell, 'neg_even: matches (F,F,F) negative control')

  // Negative Control: Present oracle ignored by constant selectedPlan MUST report usesExternalChoice = false
  const unusedOracleSystem: TriadChannelSystem = {
    cellLabel: 'neg_unused_oracle_channel',
    problem: buildNovelParityProblem(2n, 1n, 0n),
    priorLibrary: buildPriorEvenLibrary(2n),
    selectedPlan: () => [1n],
    valence: () => 0n,
    externalChoiceOracle: (step: bigint) => step % 2n === 1n,
  }
  const unusedOracleEval = evaluateTriadChannelSystem(unusedOracleSystem, true, false, false)
  assert(!unusedOracleEval.usesExternalChoice, 'neg_unused_oracle: unconsulted oracle fails UsesExternalChoice')
  assert(!unusedOracleEval.distinctBranchingPlansObserved, 'neg_unused_oracle: no plan branching observed')
  assert(unusedOracleEval.matchesExactCell, 'neg_unused_oracle: evaluates as (T,F,F)')

  return result.cells.map((c) => c.cellLabel).join(',')
}

/* ============================================================================
 * 5. Fail-Closed Input Validation Negative Controls
 * ========================================================================== */

function verifyFailClosedGuards(): string {
  assertThrowsRangeError(() => buildModularOperationalSpec(3n, 1n, 2n), 'modulus < 4')
  assertThrowsRangeError(() => buildModularOperationalSpec(4n, 0n, 1n), 'shift1 == 0')
  assertThrowsRangeError(() => buildModularOperationalSpec(4n, 1n, 4n), 'shift2 >= modulus')
  assertThrowsRangeError(() => buildLookupComparisonSpec(3n, 1n, 2n), 'lookup modulus < 4')
  assertThrowsRangeError(() => buildModularShiftProblem(0n, 0n, 0n), 'modulus == 0')
  assertThrowsRangeError(() => buildTreeOperationalSpec(4), 'tree depth < 5')
  assertThrowsRangeError(() => buildTreeOperationalSpec(17), 'tree depth > 16')
  assertThrowsRangeError(() => buildFlippedBinaryTreeProblem(0), 'flipped tree depth < 1')
  assertThrowsRangeError(() => buildFlippedBinaryTreeProblem(18), 'flipped tree depth > 17')
  assertThrowsRangeError(() => createBlindBfsCounterfeit(4), 'blind bfs depth < 5')
  assertThrowsRangeError(() => createBlindBfsCounterfeit(17), 'blind bfs depth > 16')
  assertThrowsRangeError(() => createCompressedTreeAgent(4), 'compressed tree depth < 5')
  assertThrowsRangeError(() => createCompressedTreeAgent(17), 'compressed tree depth > 16')
  assertThrowsRangeError(() => createUnseenOnlyDropC1Counterfeit(3n), 'unseen-only modulus < 4')
  assertThrowsRangeError(() => createLookupTableCounterfeit(3n), 'lookup counterfeit modulus < 4')
  assertThrowsRangeError(() => createFrozenStaticCounterfeit(3n, 1n), 'frozen counterfeit modulus < 4')
  assertThrowsRangeError(() => buildFullMemorizedShiftProgram(3n, 1n), 'memorized prog modulus < 4')
  assertThrowsRangeError(() => evaluateCoherenceAndGoodhartTampering(0), 'coherenceHorizon < 1')
  assertThrowsRangeError(() => evaluateFourPillarMinimalityMatrix(4n, 1n, 1n, 5), 'shift1 == shift2')
  assertThrowsRangeError(() => evaluateFourPillarMinimalityMatrix(4n, 1n, 3n, 17), 'matrix treeDepth > 16')
  assertThrowsRangeError(() => buildPriorEvenLibrary(1n), 'halfModulus < 2')
  assertThrowsRangeError(() => buildPriorEvenFamily(1n), 'priorEvenFamily halfModulus < 2')
  assertThrowsRangeError(() => buildNovelParityProblem(2n, 2n, 0n), 'even oddShift rejected')
  assertThrowsRangeError(() => buildNovelParityUnseenFamily(2n, 2n), 'even oddShift in family rejected')
  assertThrowsRangeError(() => verifyNoveltyBeyondLibraryChaining(2n, 2n, 4), 'even oddShift in verifier')
  assertThrowsRangeError(() => verifyNoveltyBeyondLibraryChaining(2n, 1n, 0), 'maxChainSteps < 1')
  assertThrowsRangeError(() => verifyNoveltyBeyondLibraryChaining(2n, 1n, 11), 'maxChainSteps > 10')
  assertThrowsRangeError(() => actionSumModTwo([-1n]), 'negative action in actionSumModTwo')

  const validClockSpec = buildTwoClockOperationalSpec()
  const clockAgent = createCalibratedClockAgent()
  const coherenceDirect = evaluateOperationalIntelligenceCriterion(
    validClockSpec,
    createCoherenceClockCounterfeit(),
  )
  assert(!coherenceDirect.pillars.c1SealedExternalGap && !coherenceDirect.satisfiesOperationalIntelligence, 'direct coherence counterfeit fails C1')

  // Regression test: budget-sensitive BoundedSolver whose behavior depends on receiving `budget`
  const budgetSensitiveClockAgent: AdaptiveAgentModel<TwoClockState, boolean, null, null> = {
    name: 'budget_sensitive_clock_agent',
    initialMemory: null,
    update: () => ({ memory: null, learnSteps: 0n }),
    compile: () => ({
      name: 'budget_sensitive_clock_solver',
      descriptionBits: 1n,
      solve: (_problem, budget) => ({
        actions: budget !== undefined && budget.maxSteps >= 1n ? [true] : [],
        discoverySteps: 1n,
        peakMemory: 1n,
      }),
    }),
  }
  const budgetSensitiveEval = evaluateOperationalIntelligenceCriterion(
    validClockSpec,
    budgetSensitiveClockAgent,
  )
  assert(budgetSensitiveEval.equivalenceMatches, 'budget-sensitive solver preserves <-> equivalence')
  assert(
    budgetSensitiveEval.satisfiesOperationalIntelligence,
    'budget-sensitive solver passes when spec.budget is forwarded consistently',
  )

  assertThrowsRangeError(
    () =>
      evaluateOperationalIntelligenceCriterion(
        { ...validClockSpec, seenTasks: [] },
        clockAgent,
      ),
    'empty seenTasks rejected',
  )
  assertThrowsRangeError(
    () =>
      evaluateOperationalIntelligenceCriterion(
        { ...validClockSpec, unseenTasks: [] },
        clockAgent,
      ),
    'empty unseenTasks rejected',
  )
  assertThrowsRangeError(
    () =>
      evaluateOperationalIntelligenceCriterion(
        { ...validClockSpec, shiftedTasks: [] },
        clockAgent,
      ),
    'empty shiftedTasks rejected',
  )

  return 'guards_ok=31'
}

/* ============================================================================
 * 6. Dual-Pass Bit-Identical Driver
 * ========================================================================== */

function runFullPass(): string {
  const s1 = verifyNonCircularOperationalCharacterization()
  const s2 = verifyFourPillarMinimalityMatrix()
  const s3 = verifyNoveltyBeyondLibraryChainingSuite()
  const s4 = verifyEightCellOrthogonalTriad()
  const s5 = verifyFailClosedGuards()
  return `${s1}##${s2}##${s3}##${s4}##${s5}`
}

function main(): void {
  const pass1 = runFullPass()
  const assertionsPass1 = assertions
  const pass2 = runFullPass()
  assert(pass1 === pass2, 'Dual-pass verification must be bit-identical')

  console.log(
    `PASS verify:operational-sufficiency | assertions=${assertions} (pass1=${assertionsPass1})` +
      ` | dual_pass_identical=true | k_continuous=0` +
      ` | k_discrete=6 (modulus,shift1,shift2,treeDepth,halfModulus,oddShift)` +
      ` | minimality_matrix=4x4_exact_diagonal | novelty_L0_star_blocked=true | orthogonal_cells=8/8`,
  )
}

main()
