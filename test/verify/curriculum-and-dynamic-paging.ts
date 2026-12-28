/**
 * Deterministic Verification Suite: Coupled Curriculum Complexity, Unguided Non-Stagnation
 * Enumeration, and Non-Stationary Dynamic Library Paging (Link Theory — Theorem 37)
 *
 * Mirrors `code/proof/Link/CurriculumComplexityAndDynamicPaging.lean`
 * (`Link.curriculum_complexity_unguided_nonstagnation_and_dynamic_paging`) with >= 200
 * dual-pass bit-identical assertions covering:
 *
 * 1. Coupled Curriculum DAG Scheduling & Exact Set-Cover Reduction (Open Problem 2):
 *    - Parameterized coupled dependency chains `m = 2..12`: topological schedule pays linear
 *      cost `m`, myopic reverse schedule pays exact `2^(m + 1) - 3 > 2^m > m`.
 *    - Exhaustive `2^n` subset verification of `CurriculumUnlocksAll <-> IsValidSetCover` and
 *      `selectionTotalCost <= k + u <-> IsValidSetCover` across multiple Set-Cover instances
 *      (including the 4-element Lean witness and a classic greedy-suboptimal 6-element instance
 *      where greedy picks 3 subsets while optimal picks 2!).
 *
 * 2. Unguided Non-Stagnation Enumeration & Sharp Percolation Threshold (Open Problem 3):
 *    - Genuine unguided `O(k^2)` enumeration (`unguidedEscalator`) across stages `k = 1..10` for
 *      `d = 2` (horizon `2..1024`) and `d = 3` (horizon `3..1536`) with ZERO hardcoded index hints.
 *    - Exact candidate count `(k - 1)^2` at every stage `k >= 2`, verified prefix-free bitstream
 *      round-trip, and sharp percolation threshold converse (`maxBits = stageDlBudget - 1` fails
 *      closed at every stage and permanently plateaus across all subsequent stages!).
 *
 * 3. Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4):
 *    - Tight `K`-competitive deterministic lower bound (`generateCruelAdversarialStream`) against
 *      BOTH `LRU` and `FIFO` across `K = 1, 2, 3, 4, 6` and `P = 1, 4, 8`: online misses EVERY
 *      step (`P * K`) while Belady's MIN misses `<= P` (`K * optMisses <= onlineMisses`).
 *    - Sleator-Tarjan `K`-competitive upper bound for deterministic LRU (`lruMisses <= K * opt + K`
 *      from arbitrary/mismatched initial caches, `lruMisses <= K * opt` from empty cache) across
 *      non-stationary regime-shift, cyclic-resurfacing, bursty-dormant, and adversarial streams.
 *
 * 4. Mandatory Negative Controls & Fail-Closed `RangeError` Guards.
 * 5. Dual-pass bit-identical determinism and explicit `(k_continuous=0, k_discrete=...)` disclosure.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero `Math.*`, zero PRNGs,
 * zero wall-clock calls.
 */

import {
  LruSkillCache,
  type SetCoverInstance,
  UnguidedCurriculumEscalator,
  beladyOptimalPaging,
  computeSleatorTarjanPhases,
  createCoupledChainDag,
  createFifoPagingPolicy,
  createLruPagingPolicy,
  enumerateStageCandidateExprs,
  evaluateChainSeparation,
  evaluateCoupledDagSchedule,
  evaluateCurriculumSelection,
  generateCruelAdversarialStream,
  isValidSetCover,
  reduceSetCoverToCurriculum,
  runLruPaging,
  runOnlinePagingPolicy,
  unguidedEscalator,
  unguidedFindStageSolver,
  verifyExhaustiveSetCoverReduction,
} from '../../code/base/curriculum-and-dynamic-paging'
import { computeStageDlBudgetBits } from '../../code/base/unified-closed-loop'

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
 * 1. Coupled Curriculum DAG Scheduling & Set-Cover Reduction (Open Problem 2)
 * ========================================================================== */

function verifyCoupledCurriculumComplexity(): string {
  const chainSummaries: string[] = []

  // Verify topological vs myopic reverse exponential separation across m = 2..12
  for (let m = 2; m <= 12; m += 1) {
    const rep = evaluateChainSeparation(m)
    assert(rep.separationHolds, `chain m=${m}: linear vs exponential separation holds`)
    assert(rep.topologicalCost === BigInt(m), `chain m=${m}: topological cost = ${m}`)
    assert(
      rep.myopicReverseCost === (1n << BigInt(m + 1)) - 3n,
      `chain m=${m}: myopic reverse cost = 2^(m+1) - 3`,
    )
    assert(
      rep.topologicalCost < rep.exponentialThreshold &&
        rep.exponentialThreshold < rep.myopicReverseCost,
      `chain m=${m}: m < 2^m < reverseCost`,
    )
    if (m === 2 || m === 6 || m === 12) {
      chainSummaries.push(`m${m}:${rep.topologicalCost.toString()}/${rep.myopicReverseCost.toString()}`)
    }
  }

  // Verify single-step myopic failure on final task alone (pays 2^m without prerequisites)
  const dag10 = createCoupledChainDag(10)
  const myopicFinalOnly = evaluateCoupledDagSchedule(dag10, [9])
  assert(myopicFinalOnly.totalCost === 1024n, 'chain m=10: myopic final task alone pays 2^10 = 1024')
  assert(myopicFinalOnly.rawFallbackCount === 1n, 'chain m=10: final task un-unlocked raw fallback')

  // Witness 1: Exact 4-element Lean witness (`witnessSetCover4`)
  const witness4: SetCoverInstance = {
    universeSize: 4,
    subsets: [
      [0, 1, 2],
      [0, 1],
      [2, 3],
      [3],
    ],
  }
  const audit4k2 = verifyExhaustiveSetCoverReduction(witness4, 2n)
  assert(audit4k2.subsetsChecked === 16n, 'witness4 k=2: checked all 16 subsets')
  assert(audit4k2.equivalenceMismatches === 0n, 'witness4 k=2: zero unlock equivalence mismatches')
  assert(audit4k2.costThresholdMismatches === 0n, 'witness4 k=2: zero cost threshold mismatches')
  assert(audit4k2.optimalCoverSize === 2n, 'witness4: exact optimal cover size = 2')

  const audit4k1 = verifyExhaustiveSetCoverReduction(witness4, 1n)
  assert(audit4k1.equivalenceMismatches === 0n, 'witness4 k=1: zero unlock equivalence mismatches')
  assert(audit4k1.costThresholdMismatches === 0n, 'witness4 k=1: zero cost threshold mismatches')
  const curr4 = reduceSetCoverToCurriculum(witness4)
  const eval4Opt = evaluateCurriculumSelection(curr4, [1, 2], 2n)
  assert(eval4Opt.unlocksAllWithinBudget, 'witness4: [1,2] unlocks all within budget 2')
  assert(eval4Opt.totalCostWithPenalty === 6n, 'witness4: [1,2] total cost = 2 + 4 = 6')
  assert(eval4Opt.totalCostMeetsThreshold, 'witness4: [1,2] meets cost threshold 2 + 4 = 6')

  // Negative check on witness4: [0] alone misses target 3 and triggers raw penalty
  const eval4Single = evaluateCurriculumSelection(curr4, [0], 1n)
  assert(!eval4Single.unlocksAllWithinBudget, 'witness4: [0] does not unlock all targets')
  assert(!eval4Single.totalCostMeetsThreshold, 'witness4: [0] exceeds cost threshold 1 + 4 = 5')
  assert(eval4Single.totalCostWithPenalty === 7n, 'witness4: [0] total cost = 1 + (1+1+1+3) = 7 > 5')

  // Witness 2: Classic 6-element greedy-suboptimal Set-Cover instance
  // Universe {0,1,2,3,4,5}, subsets:
  //   S0 = {0,1,2,3} (size 4 -> greedy picks S0 first!)
  //   S1 = {0,1,4}   (size 3)
  //   S2 = {2,3,5}   (size 3) -> {S1, S2} is exact optimal cover of size 2!
  //   S3 = {4}       (size 1)
  //   S4 = {5}       (size 1)
  // Greedy picks S0 (gain 4), then S1 (gain 1: {4}), then S2 (gain 1: {5}) -> size 3 > optimal 2!
  const greedyTrap6: SetCoverInstance = {
    universeSize: 6,
    subsets: [
      [0, 1, 2, 3],
      [0, 1, 4],
      [2, 3, 5],
      [4],
      [5],
    ],
  }
  const audit6k2 = verifyExhaustiveSetCoverReduction(greedyTrap6, 2n)
  assert(audit6k2.subsetsChecked === 32n, 'greedyTrap6: checked all 32 subsets')
  assert(audit6k2.equivalenceMismatches === 0n, 'greedyTrap6 k=2: zero unlock equivalence mismatches')
  assert(audit6k2.costThresholdMismatches === 0n, 'greedyTrap6 k=2: zero cost threshold mismatches')
  assert(audit6k2.optimalCoverSize === 2n, 'greedyTrap6: optimal cover size = 2 ([1,2])')
  assert(audit6k2.greedyCoverSize === 3n, 'greedyTrap6: greedy cover size = 3 (strictly suboptimal!)')
  assert(
    audit6k2.optimalCoverSize !== null &&
      audit6k2.greedyCoverSize !== null &&
      audit6k2.optimalCoverSize < audit6k2.greedyCoverSize,
    'greedyTrap6: optimal < greedy strictly',
  )
  assert(isValidSetCover(greedyTrap6, [1, 2], 2n), 'greedyTrap6: [1,2] is valid size-2 cover')
  assert(!isValidSetCover(greedyTrap6, [0, 3], 2n), 'greedyTrap6: [0,3] misses element 5')

  return `chains=${chainSummaries.join(',')}|sc4_opt=${audit4k2.optimalCoverSize?.toString()}|sc6_opt=${audit6k2.optimalCoverSize?.toString()}/greedy=${audit6k2.greedyCoverSize?.toString()}`
}

/* ============================================================================
 * 2. Unguided Non-Stagnation Enumeration & Sharp Percolation Threshold (Open Problem 3)
 * ========================================================================== */

function verifyUnguidedNonStagnation(): string {
  // Run genuine unguided O(k^2) escalator for d = 2 (k = 1..10, horizon 2..1024)
  const run2 = unguidedEscalator(2n, 10n, 2n)
  assert(run2.allStagesSolvedUnguided, 'unguided d=2: all 10 stages solved without index hints')
  assert(run2.allSubThresholdsBlocked, 'unguided d=2: sharp percolation threshold blocks stageDlBudget - 1 at every stage')
  assert(run2.allCodecsRoundTripped, 'unguided d=2: all 10 libraries codec round-tripped')
  assert(run2.finalHorizon === 1024n, 'unguided d=2: final horizon = 1024')
  assert(run2.finalFlatFromScratchBits === 4096n, 'unguided d=2: final flat bits = 4096')
  assert(
    run2.finalCumulativeLibraryBits < run2.finalFlatFromScratchBits,
    'unguided d=2: cumulative library bits < flat bits',
  )

  for (let i = 0; i < run2.stages.length; i += 1) {
    const s = run2.stages[i]!
    const expectedHorizon = (1n << (s.stage - 1n)) * 2n
    assert(s.horizon === expectedHorizon, `unguided d=2 stage ${s.stage.toString()}: exact horizon`)
    assert(s.solved && s.capability === 1n, `unguided d=2 stage ${s.stage.toString()}: capability = 1`)
    assert(s.codecRoundTripVerified, `unguided d=2 stage ${s.stage.toString()}: codec round-trip`)
    if (s.stage >= 2n) {
      const prevLib = s.stage - 1n
      assert(
        s.totalCandidates === prevLib * prevLib,
        `unguided d=2 stage ${s.stage.toString()}: exact candidate count = (k-1)^2`,
      )
      assert(
        s.discoveredExprBits === computeStageDlBudgetBits(prevLib),
        `unguided d=2 stage ${s.stage.toString()}: exact bit length = stageDlBudget(k-1)`,
      )
      assert(
        s.subThresholdBlocked,
        `unguided d=2 stage ${s.stage.toString()}: sub-threshold budget blocked`,
      )
    }
  }

  // Run genuine unguided escalator for d = 3 (k = 1..10, horizon 3..1536)
  const run3 = unguidedEscalator(3n, 10n, 2n)
  assert(run3.allStagesSolvedUnguided, 'unguided d=3: all 10 stages solved without index hints')
  assert(run3.allSubThresholdsBlocked, 'unguided d=3: sharp percolation threshold holds at every stage')
  assert(run3.allCodecsRoundTripped, 'unguided d=3: all 10 libraries codec round-tripped')
  assert(run3.finalHorizon === 1536n, 'unguided d=3: final horizon = 1536')
  assert(
    run3.finalCumulativeLibraryBits * 20n < run3.finalFlatFromScratchBits,
    'unguided d=3: >20x compression ratio at stage 10',
  )

  // Verify permanent multi-stage plateauing under sub-threshold budget:
  // Frozen at k = 3 library promoted genuinely by UnguidedCurriculumEscalator (max skill horizon = 8),
  // with sub-threshold budget B = stageDlBudget(3) - 1 = 13, EVERY future stage m = 4..8 fails!
  const baseEscalator3 = new UnguidedCurriculumEscalator(2n, 2n)
  const baseRun3 = baseEscalator3.runToStage(3n)
  assert(baseRun3.allStagesSolvedUnguided, 'plateau base: stage 3 library constructed unguided')
  const frozenLib = baseEscalator3.promotedLibrary
  assert(frozenLib.length === 3, 'plateau base: promotedLibrary has exact length 3')
  const subBudget = computeStageDlBudgetBits(3n) - 1n
  assert(subBudget === 13n, 'plateau base: stageDlBudget(3) - 1 = 13')
  for (let m = 4n; m <= 8n; m += 1n) {
    const res = unguidedFindStageSolver(2n, m, 2n, subBudget, frozenLib)
    assert(!res.found, `plateau m=${m.toString()}: sub-threshold budget 13 permanently blocks stage ${m.toString()}`)
    assert(res.totalCandidates === 9n, `plateau m=${m.toString()}: scanned all 3^2 = 9 candidates`)
  }
  // And at exact threshold B = 14 on stage 4, it immediately succeeds!
  const exactRes = unguidedFindStageSolver(2n, 4n, 2n, 14n, frozenLib)
  assert(exactRes.found, 'threshold exact: budget 14 unlocks stage 4 immediately')
  assert(exactRes.solverBits === 14n, 'threshold exact: solver uses exact 14 bits')
  assert(exactRes.executionTraceLength === 16n, 'threshold exact: stage 4 horizon = 16')

  // Verify candidate enumerator cardinality directly
  assert(enumerateStageCandidateExprs(0).length === 0, 'enum(0) = 0')
  assert(enumerateStageCandidateExprs(5).length === 25, 'enum(5) = 25')

  return `d2_h=${run2.finalHorizon.toString()}:d2_lib=${run2.finalCumulativeLibraryBits.toString()}|d3_h=${run3.finalHorizon.toString()}:d3_lib=${run3.finalCumulativeLibraryBits.toString()}`
}

/* ============================================================================
 * 3. Non-Stationary Dynamic Library Paging with Resurfacing Skills (Open Problem 4)
 * ========================================================================== */

function verifyDynamicLibraryPaging(): string {
  const summaries: string[] = []

  // Part A: Tight K-competitive deterministic lower bound against BOTH LRU and FIFO
  const capacities = [1, 2, 3, 4, 6]
  const phaseCounts = [1, 4, 8]
  for (let ci = 0; ci < capacities.length; ci += 1) {
    const K = capacities[ci]!
    const lruPol = createLruPagingPolicy(K)
    const fifoPol = createFifoPagingPolicy(K)
    for (let pi = 0; pi < phaseCounts.length; pi += 1) {
      const P = phaseCounts[pi]!
      const advLru = generateCruelAdversarialStream(K, P, lruPol)
      assert(advLru.onlineMissedEveryStep, `adv LRU K=${K} P=${P}: misses every step (${P * K})`)
      assert(advLru.optWithinPhaseBound, `adv LRU K=${K} P=${P}: Belady OPT misses <= ${P}`)
      assert(advLru.tightLowerBoundHolds, `adv LRU K=${K} P=${P}: K * optMisses <= onlineMisses`)
      assert(advLru.onlineReport.validTrace && advLru.offlineOptReport.validTrace, `adv LRU K=${K} P=${P}: valid traces`)

      const advFifo = generateCruelAdversarialStream(K, P, fifoPol)
      assert(advFifo.onlineMissedEveryStep, `adv FIFO K=${K} P=${P}: misses every step (${P * K})`)
      assert(advFifo.optWithinPhaseBound, `adv FIFO K=${K} P=${P}: Belady OPT misses <= ${P}`)
      assert(advFifo.tightLowerBoundHolds, `adv FIFO K=${K} P=${P}: K * optMisses <= onlineMisses`)
      assert(advFifo.onlineReport.validTrace && advFifo.offlineOptReport.validTrace, `adv FIFO K=${K} P=${P}: valid traces`)

      // Verify Sleator-Tarjan upper bound ALSO holds on the adversarial sequence itself!
      assert(
        advLru.onlineReport.misses <= BigInt(K) * advLru.offlineOptReport.misses + BigInt(K),
        `adv LRU K=${K} P=${P}: Sleator-Tarjan upper bound holds`,
      )
      if (K === 4 && P === 8) {
        summaries.push(
          `adv4x8:lru=${advLru.onlineReport.misses.toString()}/opt=${advLru.offlineOptReport.misses.toString()}`,
        )
      }
    }
  }

  // Part B: Non-stationary resurfacing streams (regime switches + dormant-then-resurfacing bursts)
  // Stream 1: Regime A {0,1,2} -> Regime B {3,4,5} -> Regime C {6,7,8} -> Resurface Regime A {0,1,2} -> Interleaved
  const regimeStream: bigint[] = []
  const regimes: readonly (readonly bigint[])[] = [
    [0n, 1n, 2n, 0n, 1n, 2n, 0n, 2n, 1n],
    [3n, 4n, 5n, 3n, 5n, 4n, 3n, 4n, 5n],
    [6n, 7n, 8n, 6n, 7n, 8n, 8n, 7n, 6n],
    [0n, 1n, 2n, 1n, 0n, 2n, 2n, 1n, 0n], // Regime A resurfaces after dormancy!
    [3n, 0n, 6n, 4n, 1n, 7n, 5n, 2n, 8n], // Full cross-regime non-stationary mixing
    [0n, 1n, 2n, 3n, 0n, 1n, 2n, 3n, 0n, 1n, 2n, 3n], // Cyclic K+1 thrashing for K=3
  ]
  for (let r = 0; r < regimes.length; r += 1) {
    const seg = regimes[r]!
    for (let j = 0; j < seg.length; j += 1) {
      regimeStream.push(seg[j]!)
    }
  }

  for (let K = 1; K <= 6; K += 1) {
    // From empty initial cache: strict zero-slack lruMisses <= K * optMisses
    const lruEmpty = runLruPaging(K, regimeStream, [])
    const optEmpty = beladyOptimalPaging(K, regimeStream, [])
    const phases = computeSleatorTarjanPhases(K, regimeStream)

    assert(lruEmpty.validTrace && optEmpty.validTrace, `regime K=${K}: valid traces`)
    assert(phases.maxDistinctInAnyPhase <= BigInt(K), `regime K=${K}: max distinct per phase <= K`)
    assert(
      lruEmpty.misses <= BigInt(K) * optEmpty.misses,
      `regime K=${K} empty: lruMisses (${lruEmpty.misses.toString()}) <= K * optMisses (${(BigInt(K) * optEmpty.misses).toString()})`,
    )
    assert(
      optEmpty.misses <= lruEmpty.misses,
      `regime K=${K} empty: Belady OPT misses <= LRU misses`,
    )
    if (K <= 5) {
      assert(
        lruEmpty.resurfacingReinstalls > 0n,
        `regime K=${K}: genuinely triggers resurfacing skill reinstalls after dormancy`,
      )
    }

    // From mismatched arbitrary initial caches: lruMisses <= K * optMisses + K
    const lruInit: bigint[] = []
    const optInit: bigint[] = []
    for (let i = 0; i < K; i += 1) {
      lruInit.push(BigInt(100 + i)) // completely cold/disjoint cache for LRU
      optInit.push(BigInt(i)) // warm cache for OPT
    }
    const lruMismatch = runLruPaging(K, regimeStream, lruInit)
    const optWarm = beladyOptimalPaging(K, regimeStream, optInit)
    assert(
      lruMismatch.misses <= BigInt(K) * optWarm.misses + BigInt(K),
      `regime K=${K} mismatched init: lruMisses (${lruMismatch.misses.toString()}) <= K * optMisses + K`,
    )
    if (K === 3) {
      summaries.push(
        `reg3:lru=${lruEmpty.misses.toString()}/opt=${optEmpty.misses.toString()}/resurf=${lruEmpty.resurfacingReinstalls.toString()}/ph=${phases.phaseCount.toString()}`,
      )
    }
  }

  // Verify stateful LruSkillCache matches stateless runOnlinePagingPolicy(createLruPagingPolicy(K))
  const stateful = new LruSkillCache(3)
  const statefulRep = stateful.runSequence(regimeStream)
  const policyRep = runOnlinePagingPolicy(createLruPagingPolicy(3), regimeStream, [])
  assert(statefulRep.misses === policyRep.misses, 'LruSkillCache matches online policy misses')
  assert(statefulRep.hits === policyRep.hits, 'LruSkillCache matches online policy hits')
  assert(
    statefulRep.hits + statefulRep.misses === statefulRep.requestCount,
    'LruSkillCache hits + misses === requestCount on first runSequence',
  )
  assert(statefulRep.evictions === policyRep.evictions, 'LruSkillCache matches online policy evictions')
  assert(
    statefulRep.resurfacingReinstalls === policyRep.resurfacingReinstalls,
    'LruSkillCache matches resurfacing count',
  )
  // Verify repeated runSequence calls on the same LruSkillCache preserve hits + misses === requestCount
  const repeatedRep = stateful.runSequence([0n, 1n, 2n, 9n])
  assert(
    repeatedRep.hits + repeatedRep.misses === repeatedRep.requestCount,
    'LruSkillCache hits + misses === requestCount across repeated runSequence calls',
  )
  assert(
    repeatedRep.requestCount === BigInt(regimeStream.length + 4),
    'LruSkillCache cumulative requestCount tracks all processed requests',
  )

  return summaries.join('|')
}

/* ============================================================================
 * 4. Mandatory Negative Controls & Fail-Closed Validation Guards
 * ========================================================================== */

function verifyNegativeControls(): string {
  // Negative control 1: Invalid DAG schedule index throws RangeError
  const dag3 = createCoupledChainDag(3)
  assertThrowsRangeError(() => evaluateCoupledDagSchedule(dag3, [0, 5]), 'schedule index out of range')
  assertThrowsRangeError(() => createCoupledChainDag(1), 'chainLength < 2')

  // Negative control 2: Out-of-universe Set-Cover element throws RangeError
  assertThrowsRangeError(
    () => reduceSetCoverToCurriculum({ universeSize: 3, subsets: [[0, 3]] }),
    'SetCover element >= universeSize',
  )
  assertThrowsRangeError(
    () => isValidSetCover({ universeSize: 2, subsets: [[0, 1]] }, [0], -1n),
    'negative budget in isValidSetCover',
  )

  // Negative control 3: Invalid unguided escalator / enumerator inputs throw RangeError
  assertThrowsRangeError(() => enumerateStageCandidateExprs(-1), 'negative libLen')
  assertThrowsRangeError(() => enumerateStageCandidateExprs(129), 'libLen > 128')
  assertThrowsRangeError(() => unguidedEscalator(1n, 4n), 'blockWidth < 2')
  assertThrowsRangeError(() => unguidedEscalator(2n, 13n), 'maxStage > MAX_COUPLED_CURRICULUM_STAGE')
  assertThrowsRangeError(() => unguidedEscalator(5n, 3n, 2n), '2^actionBits < blockWidth')
  assertThrowsRangeError(
    () => unguidedFindStageSolver(2n, 2n, 1n, 16n, []),
    'unguidedFindStageSolver actionBits < 2',
  )
  assertThrowsRangeError(
    () => unguidedFindStageSolver(5n, 2n, 2n, 16n, []),
    'unguidedFindStageSolver 2^actionBits < blockWidth',
  )

  // Negative control 4: Invalid paging capacity / duplicate initial cache / negative skill id / negative prereqCost
  assertThrowsRangeError(() => new LruSkillCache(0), 'capacity = 0')
  assertThrowsRangeError(() => new LruSkillCache(2, [0n, 1n, 2n]), 'initialCache > capacity')
  assertThrowsRangeError(() => new LruSkillCache(3, [1n, 1n]), 'duplicate in initialCache')
  assertThrowsRangeError(() => runLruPaging(2, [-1n]), 'negative skill id in sequence')
  assertThrowsRangeError(() => beladyOptimalPaging(0, [0n]), 'belady capacity = 0')
  assertThrowsRangeError(
    () => generateCruelAdversarialStream(2, 0, createLruPagingPolicy(2)),
    'phaseCount = 0',
  )
  assertThrowsRangeError(
    () => generateCruelAdversarialStream(2, 3, createLruPagingPolicy(3)),
    'mismatched policy capacity',
  )
  assertThrowsRangeError(
    () => generateCruelAdversarialStream(2, 3, createLruPagingPolicy(2), [0n]),
    'initialCache length < capacity in adversarial stream',
  )
  assertThrowsRangeError(
    () => generateCruelAdversarialStream(2, 3, createLruPagingPolicy(2), [0n, 9n]),
    'initialCache element outside {0..K} in adversarial stream',
  )
  assertThrowsRangeError(
    () =>
      evaluateCurriculumSelection(
        {
          numPrereqs: 1,
          numTargets: 1,
          prereqCost: () => -1n,
          unlockersForTarget: () => [0],
        },
        [0],
        1n,
      ),
    'negative prereqCost in evaluateCurriculumSelection',
  )

  // Negative control 5: Broken online policies (overflow, hit-time drop, duplicate cache entries, negative entry)
  const brokenPolicy = {
    name: 'broken_overflow',
    capacity: 2,
    step: (cache: readonly bigint[], req: bigint) => [req, ...cache],
  }
  const brokenRun = runOnlinePagingPolicy(brokenPolicy, [0n, 1n, 2n], [])
  assert(!brokenRun.validTrace, 'broken overflow policy flagged validTrace=false')

  const hitDropPolicy = {
    name: 'broken_hit_drop',
    capacity: 2,
    step: (cache: readonly bigint[], req: bigint) =>
      cache.includes(req) ? [req] : [req, ...cache].slice(0, 2),
  }
  const hitDropRun = runOnlinePagingPolicy(hitDropPolicy, [0n, 1n, 0n], [])
  assert(!hitDropRun.validTrace, 'hit-time page drop policy flagged validTrace=false')

  const duplicateCachePolicy = {
    name: 'broken_duplicate_entry',
    capacity: 2,
    step: (_cache: readonly bigint[], req: bigint) => [req, req],
  }
  const dupRun = runOnlinePagingPolicy(duplicateCachePolicy, [0n, 1n], [])
  assert(!dupRun.validTrace, 'duplicate cache entry policy flagged validTrace=false')

  const negativeEntryPolicy = {
    name: 'broken_negative_entry',
    capacity: 2,
    step: (_cache: readonly bigint[], req: bigint) => [req, -5n],
  }
  const negEntryRun = runOnlinePagingPolicy(negativeEntryPolicy, [0n], [])
  assert(!negEntryRun.validTrace, 'negative skill id in cache flagged validTrace=false')

  return `neg_broken_valid=${String(brokenRun.validTrace)}:neg_hit_drop=${String(hitDropRun.validTrace)}:neg_dup=${String(dupRun.validTrace)}`
}

/* ============================================================================
 * 5. Dual-Pass Bit-Identical Driver
 * ========================================================================== */

function runFullVerificationPass(): string {
  const s1 = verifyCoupledCurriculumComplexity()
  const s2 = verifyUnguidedNonStagnation()
  const s3 = verifyDynamicLibraryPaging()
  const s4 = verifyNegativeControls()
  return `${s1}##${s2}##${s3}##${s4}`
}

function main(): void {
  const pass1 = runFullVerificationPass()
  const assertionsPass1 = assertions
  const pass2 = runFullVerificationPass()
  assert(pass1 === pass2, 'Dual-pass verification must be bit-identical')

  console.log(
    `PASS verify:curriculum-and-dynamic-paging | assertions=${assertions} (pass1=${assertionsPass1})` +
      ` | dual_pass_identical=true | k_continuous=0` +
      ` | k_discrete=7 (chainLengths=2..12, setCoverUniverses=[4,6], blockWidths=[2,3], maxStages=10, pagingCapacities=1..6, advPhases=[1,4,8], regimeSegments=6)` +
      ` | open_problems=2,3,4 | ${pass1}`,
  )
}

main()
