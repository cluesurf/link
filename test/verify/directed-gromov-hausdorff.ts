/**
 * Deterministic Verification Lab: Directed Gromov-Hausdorff Transfer Bounds & Unit-Distortion Cliff
 *
 * Pure-discrete, 100% deterministic verification mirroring Theorem 36
 * (`code/proof/Link/DirectedGromovHausdorffTransfer.lean`, Open Problem 9):
 *
 *   1. Exact integer directed Lawvere quasimetric validation, zero-distortion isometry preservation,
 *      additive correspondence composition triangle inequality (`dis(R13) <= dis(R12) + dis(R23)`),
 *      and deflated shifted heuristic admissibility (`d1(x, g1) monus eps <= d2(y, g2) <= d1(x, g1) + eps`).
 *   2. Constructive graceful degradation & strict positive transfer gain on non-isometric
 *      spine-and-decoy drift pairs `(sourceGrid n, driftedGrid n)` (`depth = 2..9`):
 *      exact distortion `δ = 1n`, distinct finite diameters (`2n + 3` vs `2n + 4`, breaking isometry),
 *      deflated heuristic A* solves under tight budget `maxExpansions = n` where cold Dijkstra fails,
 *      and under ample budget beats cold search with `guidedExpansions = n < 2n = coldExpansions`
 *      (`transferGain = n > 0n`).
 *   3. Sharp unit-distortion cliff counterexample `(cliffSource n, cliffTarget n)` (`depth = 2..9`):
 *      exact shortest-path Lawvere quasimetric distortion `δ = 1n`, yet naive open-loop replay of
 *      source plans shatters (`0/8` solved), whereas bounded-radius local repair (`maxRepairRadius = 2n`)
 *      restores `100%` (`8/8`) validity with `defectCount = 1n` and exact cost `n + 1n`.
 *   4. Infinite-distortion unreachability separation (`severedTargetMetric n`, `depth = 2..8`):
 *      severing reachability to the goal forces `distortion === null` (`∞`) and fail-closed rejection
 *      of finite heuristic transport (`RangeError`).
 *   5. Fail-closed `RangeError` input validation, dual-pass bit-identical determinism, and >= 200
 *      assertions per pass.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import {
  type DirectedCorrespondencePair,
  type ExtendedCost,
  type FiniteDirectedLawvereSpace,
  type WeightedDirectedEdge,
  absDiffExtendedCost,
  addExtendedCost,
  buildLawvereSpaceFromWeightedGraph,
  composeDirectedCorrespondences,
  computeDirectedCorrespondenceDistortion,
  computeMaxFiniteDiameter,
  createSeveredReachabilityPair,
  createSpineDecoyDriftPair,
  createUnitDistortionCliffPair,
  evaluateUnitDistortionCliff,
  extendedCostLe,
  getLawvereDistance,
  monusExtendedCost,
  replayPlanOnEnvironment,
  solveWithGhTransferredHeuristic,
  transportDeflatedHeuristic,
  validateLawvereSpace,
} from '../../code/base/directed-gromov-hausdorff'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertRangeError(action: () => void, label: string): void {
  assertions += 1
  let caught = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      caught = true
    } else {
      throw new Error(`Expected RangeError for ${label}, got ${String(error)}`)
    }
  }
  if (!caught) {
    throw new Error(`Expected RangeError for ${label}, but nothing was thrown`)
  }
}

function stringArraysEqual(left: readonly string[], right: readonly string[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let i = 0; i < left.length; i += 1) {
    if (left[i] !== right[i]) {
      return false
    }
  }
  return true
}

function parseGridState(state: string): { readonly kind: 'spine' | 'decoy'; readonly index: bigint } {
  if (state.startsWith('spine_')) {
    return { kind: 'spine', index: BigInt(state.slice(6)) }
  }
  if (state.startsWith('decoy_')) {
    return { kind: 'decoy', index: BigInt(state.slice(6)) }
  }
  throw new Error(`Unexpected grid state: ${state}`)
}

function leanSourceGridDist(n: bigint, from: string, to: string): ExtendedCost {
  const u = parseGridState(from)
  const v = parseGridState(to)
  if (u.kind === 'spine' && v.kind === 'spine') {
    return u.index <= v.index ? 2n * (v.index - u.index) : null
  }
  if (u.kind === 'spine' && v.kind === 'decoy') {
    return u.index <= v.index ? 2n * (v.index - u.index) + 1n : null
  }
  if (u.kind === 'decoy' && v.kind === 'spine') {
    return u.index <= v.index ? 2n * (v.index - u.index) + 3n : null
  }
  if (u.index === v.index) {
    return 0n
  }
  return u.index < v.index ? 2n * (v.index - u.index) + 4n : null
}

function leanDriftedGridDist(n: bigint, from: string, to: string): ExtendedCost {
  const u = parseGridState(from)
  const v = parseGridState(to)
  if (u.kind === 'spine' && v.kind === 'spine') {
    if (u.index === v.index) {
      return 0n
    }
    if (u.index < v.index) {
      return 2n * (v.index - u.index) + (v.index === n ? 1n : 0n)
    }
    return null
  }
  if (u.kind === 'spine' && v.kind === 'decoy') {
    return u.index <= v.index ? 2n * (v.index - u.index) + 1n : null
  }
  if (u.kind === 'decoy' && v.kind === 'spine') {
    if (u.index <= v.index) {
      return 2n * (v.index - u.index) + (v.index === n ? 4n : 3n)
    }
    return null
  }
  if (u.index === v.index) {
    return 0n
  }
  return u.index < v.index ? 2n * (v.index - u.index) + 4n : null
}

function leanDeflatedGridHeuristic(n: bigint, state: string): bigint {
  const u = parseGridState(state)
  if (u.kind === 'spine') {
    return u.index < n ? 2n * (n - u.index) - 1n : 0n
  }
  return 2n * (n - u.index) + 2n
}

function parseCliffState(n: bigint, state: string): bigint {
  if (state === 'detour') {
    return n + 1n
  }
  if (state.startsWith('s_')) {
    return BigInt(state.slice(2))
  }
  throw new Error(`Unexpected cliff state: ${state}`)
}

function leanCliffSourceDist(n: bigint, from: string, to: string): ExtendedCost {
  const u = parseCliffState(n, from)
  const v = parseCliffState(n, to)
  return u <= v ? v - u : null
}

function leanCliffTargetDist(n: bigint, from: string, to: string): ExtendedCost {
  const u = parseCliffState(n, from)
  const v = parseCliffState(n, to)
  if (u === v) {
    return 0n
  }
  if (u < n) {
    if (v < n) {
      return u <= v ? v - u : null
    }
    if (v === n + 1n) {
      return n - u
    }
    return n - u + 1n
  }
  if (u === n + 1n) {
    if (v + 1n === n) {
      return 1n
    }
    if (v === n) {
      return 1n
    }
    return null
  }
  return null
}

function runVerificationPass(): string {
  const digestLines: string[] = []

  // ---------------------------------------------------------------------------
  // 1. Exact Zero-Distortion Isometry, Composition Triangle Inequality & Monus Bounds
  // ---------------------------------------------------------------------------
  const baseStates = ['a', 'b', 'c', 'd']
  const baseEdges: WeightedDirectedEdge[] = [
    { from: 'a', to: 'b', cost: 2n },
    { from: 'b', to: 'c', cost: 3n },
    { from: 'c', to: 'd', cost: 4n },
    { from: 'b', to: 'a', cost: 5n },
  ]
  const renamedStates = ['x0', 'x1', 'x2', 'x3']
  const renamedEdges: WeightedDirectedEdge[] = [
    { from: 'x0', to: 'x1', cost: 2n },
    { from: 'x1', to: 'x2', cost: 3n },
    { from: 'x2', to: 'x3', cost: 4n },
    { from: 'x1', to: 'x0', cost: 5n },
  ]
  const driftedM2Edges: WeightedDirectedEdge[] = [
    { from: 'x0', to: 'x1', cost: 2n },
    { from: 'x1', to: 'x2', cost: 4n }, // +1 drift
    { from: 'x2', to: 'x3', cost: 4n },
    { from: 'x1', to: 'x0', cost: 5n },
  ]
  const driftedM3States = ['z0', 'z1', 'z2', 'z3']
  const driftedM3Edges: WeightedDirectedEdge[] = [
    { from: 'z0', to: 'z1', cost: 3n }, // +1 more drift on a->b
    { from: 'z1', to: 'z2', cost: 4n },
    { from: 'z2', to: 'z3', cost: 5n }, // +1 more drift on c->d
    { from: 'z1', to: 'z0', cost: 5n },
  ]

  const m1 = buildLawvereSpaceFromWeightedGraph(baseStates, baseEdges)
  const m1Iso = buildLawvereSpaceFromWeightedGraph(renamedStates, renamedEdges)
  const m2 = buildLawvereSpaceFromWeightedGraph(renamedStates, driftedM2Edges)
  const m3 = buildLawvereSpaceFromWeightedGraph(driftedM3States, driftedM3Edges)

  assert(validateLawvereSpace(m1), 'm1 satisfies Lawvere quasimetric axioms')
  assert(validateLawvereSpace(m1Iso), 'm1Iso satisfies Lawvere quasimetric axioms')
  assert(validateLawvereSpace(m2), 'm2 satisfies Lawvere quasimetric axioms')
  assert(validateLawvereSpace(m3), 'm3 satisfies Lawvere quasimetric axioms')

  // Verify strict directional asymmetry on m1 (a->b = 2n != 5n = b->a, c->a = null)
  assert(getLawvereDistance(m1, 'a', 'b') === 2n, 'm1 d(a,b) = 2n')
  assert(getLawvereDistance(m1, 'b', 'a') === 5n, 'm1 d(b,a) = 5n (strictly asymmetric)')
  assert(getLawvereDistance(m1, 'c', 'a') === null, 'm1 d(c,a) = inf (directed unreachability)')

  const rIso: DirectedCorrespondencePair[] = [
    { sourceState: 'a', targetState: 'x0' },
    { sourceState: 'b', targetState: 'x1' },
    { sourceState: 'c', targetState: 'x2' },
    { sourceState: 'd', targetState: 'x3' },
  ]
  const isoReport = computeDirectedCorrespondenceDistortion(m1, m1Iso, rIso)
  assert(isoReport.isValidCorrespondence, 'rIso is valid total surjective correspondence')
  assert(isoReport.distortion === 0n && isoReport.isZeroDistortion, 'zero distortion certifies exact isometry')
  for (let i = 0; i < rIso.length; i += 1) {
    for (let j = 0; j < rIso.length; j += 1) {
      const p = rIso[i]!
      const q = rIso[j]!
      assert(
        getLawvereDistance(m1, p.sourceState, q.sourceState) ===
          getLawvereDistance(m1Iso, p.targetState, q.targetState),
        `zero-distortion exact distance match (${p.sourceState},${q.sourceState})`,
      )
    }
  }

  // Composition triangle inequality: R12 (m1 -> m2) composed with R23 (m2 -> m3)
  const r23: DirectedCorrespondencePair[] = [
    { sourceState: 'x0', targetState: 'z0' },
    { sourceState: 'x1', targetState: 'z1' },
    { sourceState: 'x2', targetState: 'z2' },
    { sourceState: 'x3', targetState: 'z3' },
  ]
  const rep12 = computeDirectedCorrespondenceDistortion(m1, m2, rIso)
  const rep23 = computeDirectedCorrespondenceDistortion(m2, m3, r23)
  const r13 = composeDirectedCorrespondences(rIso, r23)
  const rep13 = computeDirectedCorrespondenceDistortion(m1, m3, r13)

  assert(rep12.isValidCorrespondence && rep12.distortion === 1n, 'dis(R12) = 1n')
  assert(rep23.isValidCorrespondence && rep23.distortion === 2n, 'dis(R23) = 2n')
  assert(rep13.isValidCorrespondence && rep13.distortion !== null, 'composed R13 has finite distortion')
  assert(
    rep13.distortion !== null && rep12.distortion !== null && rep23.distortion !== null &&
      rep13.distortion <= rep12.distortion + rep23.distortion,
    'composition obeys additive triangle bound dis(R13) <= dis(R12) + dis(R23)',
  )
  assert(rep13.distortion === 3n, 'dis(R13) attains exact 3n = 1n + 2n on additive drift')

  // Arithmetic identities on ExtendedCost
  assert(addExtendedCost(3n, null) === null && addExtendedCost(null, 3n) === null, 'addExtendedCost inf absorption')
  assert(monusExtendedCost(null, null) === 0n && monusExtendedCost(null, 5n) === null, 'monusExtendedCost inf laws')
  assert(monusExtendedCost(3n, 7n) === 0n && monusExtendedCost(7n, 3n) === 4n, 'monusExtendedCost finite truncation')
  assert(absDiffExtendedCost(null, null) === 0n && absDiffExtendedCost(4n, null) === null, 'absDiffExtendedCost laws')

  digestLines.push(
    `GH_ALGEBRA | iso_dist=${String(isoReport.distortion)} | dis12=${String(rep12.distortion)} | dis23=${String(rep23.distortion)} | dis13=${String(rep13.distortion)} | triangle_holds=true`,
  )

  // ---------------------------------------------------------------------------
  // 2. Constructive Graceful Degradation & Positive Transfer Gain (depth = 2..9)
  // ---------------------------------------------------------------------------
  const gridDepths: readonly bigint[] = [2n, 3n, 4n, 5n, 6n, 7n, 8n, 9n]
  for (let idx = 0; idx < gridDepths.length; idx += 1) {
    const depth = gridDepths[idx]!
    const pair = createSpineDecoyDriftPair(depth)

    assert(validateLawvereSpace(pair.sourceSpace), `grid depth=${depth}: sourceSpace valid`)
    assert(validateLawvereSpace(pair.targetSpace), `grid depth=${depth}: targetSpace valid`)

    const distRep = computeDirectedCorrespondenceDistortion(
      pair.sourceSpace,
      pair.targetSpace,
      pair.identityCorrespondence,
    )
    assert(distRep.isValidCorrespondence, `grid depth=${depth}: identity correspondence valid`)
    assert(distRep.distortion === 1n, `grid depth=${depth}: exact distortion is 1n (got ${String(distRep.distortion)})`)
    assert(!distRep.isZeroDistortion, `grid depth=${depth}: non-zero distortion`)

    // Non-isometry certified via distinct max finite diameter (2n + 3 vs 2n + 4)
    const srcDiam = computeMaxFiniteDiameter(pair.sourceSpace)
    const tgtDiam = computeMaxFiniteDiameter(pair.targetSpace)
    assert(srcDiam === 2n * depth + 3n, `grid depth=${depth}: source diameter = 2n+3`)
    assert(tgtDiam === 2n * depth + 4n, `grid depth=${depth}: target diameter = 2n+4`)
    assert(srcDiam !== tgtDiam, `grid depth=${depth}: strict diameter separation proves non-isometry`)

    // Exact ±1 distance transfer bounds across ALL state pairs AND cell-by-cell dual-method
    // cross-check against exact Lean closed-form formulas (sourceGridDist, driftedGridDist)
    for (let i = 0; i < pair.sourceStates.length; i += 1) {
      const u = pair.sourceStates[i]!
      for (let j = 0; j < pair.sourceStates.length; j += 1) {
        const v = pair.sourceStates[j]!
        const fwSrc = getLawvereDistance(pair.sourceSpace, u, v)
        const fwTgt = getLawvereDistance(pair.targetSpace, u, v)
        const leanSrc = leanSourceGridDist(depth, u, v)
        const leanTgt = leanDriftedGridDist(depth, u, v)
        assert(fwSrc === leanSrc, `grid depth=${depth}: FW sourceGrid(${u},${v}) matches Lean closed form`)
        assert(fwTgt === leanTgt, `grid depth=${depth}: FW driftedGrid(${u},${v}) matches Lean closed form`)
      }
      const d1Goal = getLawvereDistance(pair.sourceSpace, u, pair.goalState)
      const d2Goal = getLawvereDistance(pair.targetSpace, u, pair.goalState)
      assert(
        extendedCostLe(monusExtendedCost(d1Goal, 1n), d2Goal) &&
          extendedCostLe(d2Goal, addExtendedCost(d1Goal, 1n)),
        `grid depth=${depth}: ±1 transfer bound holds at ${u}`,
      )
    }

    // Transport deflated admissible heuristic d1(x, goal) monus 1n
    const heurRep = transportDeflatedHeuristic(
      pair.sourceSpace,
      pair.targetSpace,
      pair.identityCorrespondence,
      pair.goalState,
      pair.goalState,
    )
    assert(heurRep.epsilon === 1n, `grid depth=${depth}: transported epsilon = 1n`)
    assert(heurRep.admissibleVerified, `grid depth=${depth}: deflated heuristic verified admissible`)
    for (let i = 0; i < pair.targetStates.length; i += 1) {
      const s = pair.targetStates[i]!
      assert(
        heurRep.heuristicByTargetState.get(s) === leanDeflatedGridHeuristic(depth, s),
        `grid depth=${depth}: transported deflated heuristic at ${s} matches Lean formula`,
      )
    }

    // Tight expansion budget B = depth: guided A* SOLVES, cold Dijkstra FAILS
    const tightBudget = { maxExpansions: depth, maxMemoryStates: 256n }
    const tightGuided = solveWithGhTransferredHeuristic(
      pair.targetStates,
      pair.targetEdges,
      pair.startState,
      pair.goalState,
      heurRep.heuristicByTargetState,
      tightBudget,
    )
    const tightCold = solveWithGhTransferredHeuristic(
      pair.targetStates,
      pair.targetEdges,
      pair.startState,
      pair.goalState,
      undefined,
      tightBudget,
    )
    assert(tightGuided.solved && tightGuided.status === 'solved', `grid depth=${depth}: tight guided solves`)
    assert(tightGuided.totalCost === pair.expectedOptimalCost, `grid depth=${depth}: tight guided cost = 2n+1`)
    assert(tightGuided.expansions === depth, `grid depth=${depth}: tight guided expansions = n`)
    assert(
      !tightCold.solved && tightCold.status === 'expansion_budget_exhausted',
      `grid depth=${depth}: tight cold exhausts budget`,
    )

    // Ample expansion budget B = 4 * depth: both solve optimally, strict positive transferGain = n
    const ampleBudget = { maxExpansions: 4n * depth, maxMemoryStates: 256n }
    const ampleGuided = solveWithGhTransferredHeuristic(
      pair.targetStates,
      pair.targetEdges,
      pair.startState,
      pair.goalState,
      heurRep.heuristicByTargetState,
      ampleBudget,
    )
    const ampleCold = solveWithGhTransferredHeuristic(
      pair.targetStates,
      pair.targetEdges,
      pair.startState,
      pair.goalState,
      undefined,
      ampleBudget,
    )
    assert(ampleGuided.solved && ampleCold.solved, `grid depth=${depth}: ample both solve`)
    assert(
      ampleGuided.totalCost === pair.expectedOptimalCost && ampleCold.totalCost === pair.expectedOptimalCost,
      `grid depth=${depth}: both recover exact optimal cost 2n+1`,
    )
    assert(ampleGuided.expansions === pair.expectedGuidedExpansions, `grid depth=${depth}: guided expansions = n`)
    assert(ampleCold.expansions === pair.expectedColdExpansions, `grid depth=${depth}: cold expansions = 2n`)
    const transferGain = ampleCold.expansions - ampleGuided.expansions
    assert(transferGain === depth && transferGain > 0n, `grid depth=${depth}: strict transferGain = n > 0`)

    digestLines.push(
      `GRACEFUL_GRID | depth=${depth} | gh_dist=1 | diam=${srcDiam}->${tgtDiam} | tight_guided=${tightGuided.status} | tight_cold=${tightCold.status} | guided_exp=${ampleGuided.expansions} | cold_exp=${ampleCold.expansions} | gain=${transferGain}`,
    )
  }

  // ---------------------------------------------------------------------------
  // 3. Sharp Unit-Distortion Cliff Counterexample (depth = 2..9)
  // ---------------------------------------------------------------------------
  const cliffRepairBudget = {
    maxRepairRadius: 2n,
    maxRepairCost: 2n,
    maxRepairExpansions: 32n,
    maxRepairMemoryStates: 64n,
    maxTotalDefects: 1n,
  }
  let cliffNaiveSolved = 0n
  let cliffRepairedSolved = 0n
  for (let idx = 0; idx < gridDepths.length; idx += 1) {
    const depth = gridDepths[idx]!
    const cliff = createUnitDistortionCliffPair(depth)

    // Cell-by-cell dual-method cross-check against exact Lean closed-form formulas (cliffSourceDist, cliffTargetDist)
    for (let i = 0; i < cliff.sourceStates.length; i += 1) {
      const u = cliff.sourceStates[i]!
      for (let j = 0; j < cliff.sourceStates.length; j += 1) {
        const v = cliff.sourceStates[j]!
        assert(
          getLawvereDistance(cliff.sourceSpace, u, v) === leanCliffSourceDist(depth, u, v),
          `cliff depth=${depth}: FW cliffSource(${u},${v}) matches Lean closed form`,
        )
      }
    }
    for (let i = 0; i < cliff.targetStates.length; i += 1) {
      const u = cliff.targetStates[i]!
      for (let j = 0; j < cliff.targetStates.length; j += 1) {
        const v = cliff.targetStates[j]!
        assert(
          getLawvereDistance(cliff.targetSpace, u, v) === leanCliffTargetDist(depth, u, v),
          `cliff depth=${depth}: FW cliffTarget(${u},${v}) matches Lean closed form`,
        )
      }
    }

    // Source plan is valid on cliffSource
    const srcReplay = replayPlanOnEnvironment(cliff.sourceEnvironment, cliff.startState, cliff.sourcePlan)
    assert(srcReplay.valid && srcReplay.reachedGoal && srcReplay.totalCost === depth, `cliff depth=${depth}: source plan valid`)

    const evaluation = evaluateUnitDistortionCliff(cliff, cliffRepairBudget)
    assert(
      evaluation.distortionReport.isValidCorrespondence && evaluation.distortionReport.distortion === 1n,
      `cliff depth=${depth}: exact shortest-path quasimetric distortion is 1n (got ${String(evaluation.distortionReport.distortion)})`,
    )
    assert(!evaluation.distortionReport.isZeroDistortion, `cliff depth=${depth}: strictly non-zero distortion`)

    // Naive open-loop macro replay SHATTERS
    assert(!evaluation.naiveReplay.valid && !evaluation.naiveReplay.reachedGoal, `cliff depth=${depth}: naive replay shatters`)
    assert(evaluation.naiveReplay.failedAtStep === depth - 1n, `cliff depth=${depth}: naive replay breaks at step n-1`)
    if (evaluation.naiveReplay.valid) {
      cliffNaiveSolved += 1n
    }

    // Bounded-radius local repair (maxRepairRadius = 2n) RECOVERS 100%
    assert(
      evaluation.repairedTransfer.solved && evaluation.repairedTransfer.status === 'transferred',
      `cliff depth=${depth}: bounded repair recovers 100%`,
    )
    assert(evaluation.repairedTransfer.defectCount === 1n, `cliff depth=${depth}: exact defectCount = 1n`)
    assert(
      evaluation.repairedTransfer.transferredPlanLength === depth + 1n &&
        evaluation.repairedTransfer.transferredPlanCost === cliff.expectedRepairedCost,
      `cliff depth=${depth}: repaired length & cost = n+1`,
    )
    assert(
      stringArraysEqual(evaluation.repairedTransfer.transferredActions, cliff.expectedRepairedPlan),
      `cliff depth=${depth}: repaired actions match expected detour`,
    )
    if (evaluation.repairedTransfer.solved) {
      cliffRepairedSolved += 1n
    }

    // Tight repair radius = 1n MUST fail closed (detour needs 2 steps)
    const tightRadiusFail = evaluateUnitDistortionCliff(cliff, {
      ...cliffRepairBudget,
      maxRepairRadius: 1n,
    })
    assert(
      !tightRadiusFail.repairedTransfer.solved &&
        tightRadiusFail.repairedTransfer.status === 'repair_radius_exceeded',
      `cliff depth=${depth}: maxRepairRadius=1n fails closed`,
    )

    digestLines.push(
      `UNIT_CLIFF | depth=${depth} | gh_dist=1 | naive_valid=${String(evaluation.naiveReplay.valid)} | repair_solved=${String(evaluation.repairedTransfer.solved)} | defects=${evaluation.repairedTransfer.defectCount} | repaired_cost=${evaluation.repairedTransfer.transferredPlanCost}`,
    )
  }
  assert(
    cliffNaiveSolved === 0n && cliffRepairedSolved === BigInt(gridDepths.length),
    'cliff summary: 0% naive replay vs 100% bounded-radius local repair',
  )

  // ---------------------------------------------------------------------------
  // 4. Infinite-Distortion Unreachability Separation (depth = 2..8)
  // ---------------------------------------------------------------------------
  const severedDepths: readonly bigint[] = [2n, 3n, 4n, 5n, 6n, 7n, 8n]
  for (let idx = 0; idx < severedDepths.length; idx += 1) {
    const depth = severedDepths[idx]!
    const severed = createSeveredReachabilityPair(depth)
    assert(validateLawvereSpace(severed.sourceSpace), `severed depth=${depth}: sourceSpace valid`)
    assert(validateLawvereSpace(severed.severedSpace), `severed depth=${depth}: severedSpace valid`)
    assert(
      getLawvereDistance(severed.sourceSpace, severed.startState, severed.goalState) === depth,
      `severed depth=${depth}: source start->goal finite = depth`,
    )
    assert(
      getLawvereDistance(severed.severedSpace, severed.startState, severed.goalState) === null,
      `severed depth=${depth}: target start->goal is inf`,
    )
    const sevDist = computeDirectedCorrespondenceDistortion(
      severed.sourceSpace,
      severed.severedSpace,
      severed.identityCorrespondence,
    )
    assert(sevDist.isValidCorrespondence, `severed depth=${depth}: identity correspondence is total/surjective`)
    assert(sevDist.distortion === null, `severed depth=${depth}: exact distortion is inf (null)`)
    assert(
      sevDist.witness !== undefined && sevDist.witness.gap === null,
      `severed depth=${depth}: infinite separation witness recorded`,
    )
    assertRangeError(
      () =>
        transportDeflatedHeuristic(
          severed.sourceSpace,
          severed.severedSpace,
          severed.identityCorrespondence,
          severed.goalState,
          severed.goalState,
        ),
      `severed depth=${depth}: finite heuristic transport rejects infinite distortion`,
    )
  }
  digestLines.push(`INFINITE_SEPARATION | severed_depths=2..8 | distortion=inf | finite_transport_rejected=true`)

  // ---------------------------------------------------------------------------
  // 5. Admissible-but-Inconsistent Heuristic Optimality Regression (eps = 2n)
  // ---------------------------------------------------------------------------
  const incStates = ['s', 'a', 'b', 'g']
  const incSourceEdges: WeightedDirectedEdge[] = [
    { from: 's', to: 'a', cost: 3n, action: 's_a' },
    { from: 's', to: 'b', cost: 3n, action: 's_b' },
    { from: 'b', to: 'a', cost: 3n, action: 'b_a' },
    { from: 'a', to: 'g', cost: 10n, action: 'a_g' },
  ]
  const incTargetEdges: WeightedDirectedEdge[] = [
    { from: 's', to: 'a', cost: 4n, action: 's_a' },
    { from: 's', to: 'b', cost: 2n, action: 's_b' },
    { from: 'b', to: 'a', cost: 1n, action: 'b_a' },
    { from: 'a', to: 'g', cost: 10n, action: 'a_g' },
  ]
  const incM1 = buildLawvereSpaceFromWeightedGraph(incStates, incSourceEdges)
  const incM2 = buildLawvereSpaceFromWeightedGraph(incStates, incTargetEdges)
  const incId: DirectedCorrespondencePair[] = incStates.map((s) => ({ sourceState: s, targetState: s }))
  const incDist = computeDirectedCorrespondenceDistortion(incM1, incM2, incId)
  assert(incDist.isValidCorrespondence && incDist.distortion === 2n, 'inconsistent regression: dis(id) = 2n')
  const incHeur = transportDeflatedHeuristic(incM1, incM2, incId, 'g', 'g')
  assert(incHeur.epsilon === 2n && incHeur.admissibleVerified, 'inconsistent regression: deflated h admissible')
  const hB = incHeur.heuristicByTargetState.get('b')
  const hA = incHeur.heuristicByTargetState.get('a')
  assert(hB === 11n && hA === 8n && hB > 1n + hA, 'inconsistent regression: h(b) = 11 > 1 + 8 = w2(b,a) + h(a)')
  const incSolve = solveWithGhTransferredHeuristic(
    incStates,
    incTargetEdges,
    's',
    'g',
    incHeur.heuristicByTargetState,
    { maxExpansions: 16n, maxMemoryStates: 16n },
  )
  assert(incSolve.solved && incSolve.status === 'solved', 'inconsistent regression: A* solves')
  assert(incSolve.totalCost === 13n, `inconsistent regression: A* returns optimal cost 13n (got ${incSolve.totalCost})`)
  assert(
    stringArraysEqual(incSolve.pathStates, ['s', 'b', 'a', 'g']),
    `inconsistent regression: A* returns optimal path ['s','b','a','g'] (got ${incSolve.pathStates.join(',')})`,
  )
  digestLines.push(
    `INCONSISTENT_ASTAR | eps=${incHeur.epsilon} | admissible=${String(incHeur.admissibleVerified)} | optimal_cost=${incSolve.totalCost} | path=${incSolve.pathStates.join('->')}`,
  )

  // ---------------------------------------------------------------------------
  // 6. Multi-Valued Correspondence Composition & Max-Over-Sources Heuristic Transport
  // ---------------------------------------------------------------------------
  const cliff3 = createUnitDistortionCliffPair(3n)
  const cliff3Heur = transportDeflatedHeuristic(
    cliff3.sourceSpace,
    cliff3.targetSpace,
    cliff3.correspondence,
    cliff3.goalState,
    cliff3.goalState,
  )
  assert(cliff3Heur.epsilon === 1n && cliff3Heur.admissibleVerified, 'cliff3 multi-valued correspondence heuristic admissible')
  assert(cliff3Heur.heuristicByTargetState.get('detour') === 0n, 'cliff3 detour deflated heuristic = 0n')
  assert(cliff3Heur.heuristicByTargetState.get('s_0') === 2n, 'cliff3 s_0 deflated heuristic = 2n')

  // Compose cliff3.correspondence (one-to-many at s_2 -> {s_2, detour}) with its inverse (many-to-one)
  const cliff3Inverse: DirectedCorrespondencePair[] = cliff3.correspondence.map((p) => ({
    sourceState: p.targetState,
    targetState: p.sourceState,
  }))
  const cliff3RoundTrip = composeDirectedCorrespondences(cliff3.correspondence, cliff3Inverse)
  const cliff3RoundTripRep = computeDirectedCorrespondenceDistortion(
    cliff3.sourceSpace,
    cliff3.sourceSpace,
    cliff3RoundTrip,
  )
  assert(
    cliff3RoundTripRep.isValidCorrespondence &&
      cliff3RoundTripRep.distortion !== null &&
      cliff3RoundTripRep.distortion <= 2n,
    'multi-valued round-trip correspondence obeys dis(R o R^-1) <= 1 + 1 = 2',
  )
  assert(
    cliff3RoundTrip.length === cliff3.sourceStates.length,
    'multi-valued composition deduplicates repeated (s_2, s_2) pair cleanly',
  )

  // Many-to-one correspondence exercising max across multiple relatedSources in transportDeflatedHeuristic
  const mtoSrcStates = ['u1', 'u2', 'g']
  const mtoSrcEdges: WeightedDirectedEdge[] = [
    { from: 'u2', to: 'u1', cost: 1n },
    { from: 'u1', to: 'u2', cost: 1n },
    { from: 'u1', to: 'g', cost: 4n },
    { from: 'u2', to: 'g', cost: 5n },
  ]
  const mtoTgtStates = ['y', 'g']
  const mtoTgtEdges: WeightedDirectedEdge[] = [{ from: 'y', to: 'g', cost: 5n }]
  const mtoSrc = buildLawvereSpaceFromWeightedGraph(mtoSrcStates, mtoSrcEdges)
  const mtoTgt = buildLawvereSpaceFromWeightedGraph(mtoTgtStates, mtoTgtEdges)
  const mtoCorr: DirectedCorrespondencePair[] = [
    { sourceState: 'u1', targetState: 'y' },
    { sourceState: 'u2', targetState: 'y' },
    { sourceState: 'g', targetState: 'g' },
  ]
  const mtoDist = computeDirectedCorrespondenceDistortion(mtoSrc, mtoTgt, mtoCorr)
  assert(mtoDist.isValidCorrespondence && mtoDist.distortion === 1n, 'many-to-one correspondence exact distortion = 1n')
  const mtoHeur = transportDeflatedHeuristic(mtoSrc, mtoTgt, mtoCorr, 'g', 'g')
  // d1(u1,g) monus 1 = 3, d1(u2,g) monus 1 = 4 => max = 4 <= 5 = d2(y,g)
  assert(mtoHeur.admissibleVerified && mtoHeur.heuristicByTargetState.get('y') === 4n, 'many-to-one takes max over relatedSources')

  // Compose mtoCorr (mtoSrc -> mtoTgt) with a 2-state shifted space mtoTgt2
  const mtoTgt2 = buildLawvereSpaceFromWeightedGraph(['z', 'gz'], [{ from: 'z', to: 'gz', cost: 6n }])
  const mtoStep2: DirectedCorrespondencePair[] = [
    { sourceState: 'y', targetState: 'z' },
    { sourceState: 'g', targetState: 'gz' },
  ]
  const mtoComposed = composeDirectedCorrespondences(mtoCorr, mtoStep2)
  const mtoComposedRep = computeDirectedCorrespondenceDistortion(mtoSrc, mtoTgt2, mtoComposed)
  assert(
    mtoComposedRep.isValidCorrespondence && mtoComposedRep.distortion === 2n,
    'multi-valued composition mtoCorr o mtoStep2 attains dis = 2n <= 1n + 1n',
  )
  digestLines.push(
    `MULTIVALUED_GH | cliff3_roundtrip_dist=${String(cliff3RoundTripRep.distortion)} | mto_h_y=${String(mtoHeur.heuristicByTargetState.get('y'))} | mto_composed_dist=${String(mtoComposedRep.distortion)}`,
  )

  // ---------------------------------------------------------------------------
  // 7. A* Edge Branches (unreachable, memory_budget_exhausted, start === goal) & Negative Controls
  // ---------------------------------------------------------------------------
  // Disconnected unreachable target
  const unreachRes = solveWithGhTransferredHeuristic(
    ['s', 'm', 'g'],
    [{ from: 's', to: 'm', cost: 1n }],
    's',
    'g',
    undefined,
    { maxExpansions: 10n, maxMemoryStates: 10n },
  )
  assert(!unreachRes.solved && unreachRes.status === 'unreachable', 'disconnected graph returns unreachable')

  // Unreachable via null heuristic pruning on start and on neighbor
  const nullStartRes = solveWithGhTransferredHeuristic(
    ['s', 'g'],
    [{ from: 's', to: 'g', cost: 1n }],
    's',
    'g',
    new Map<string, ExtendedCost>([['s', null], ['g', 0n]]),
    { maxExpansions: 10n, maxMemoryStates: 10n },
  )
  assert(!nullStartRes.solved && nullStartRes.status === 'unreachable' && nullStartRes.expansions === 0n, 'null startH returns unreachable')

  const nullNbrRes = solveWithGhTransferredHeuristic(
    ['s', 'm', 'g'],
    [
      { from: 's', to: 'm', cost: 1n },
      { from: 'm', to: 'g', cost: 1n },
    ],
    's',
    'g',
    new Map<string, ExtendedCost>([['s', 2n], ['m', null], ['g', 0n]]),
    { maxExpansions: 10n, maxMemoryStates: 10n },
  )
  assert(!nullNbrRes.solved && nullNbrRes.status === 'unreachable', 'null neighbor heuristic prunes cleanly to unreachable')

  // startState === goalState succeeds even when heuristic entry is null
  const trivialGoalRes = solveWithGhTransferredHeuristic(
    ['s', 'other'],
    [],
    's',
    's',
    new Map<string, ExtendedCost>([['s', null], ['other', null]]),
    { maxExpansions: 1n, maxMemoryStates: 1n },
  )
  assert(
    trivialGoalRes.solved &&
      trivialGoalRes.status === 'solved' &&
      trivialGoalRes.totalCost === 0n &&
      trivialGoalRes.expansions === 0n &&
      stringArraysEqual(trivialGoalRes.pathStates, ['s']),
    'startState === goalState solves immediately even with null heuristic',
  )

  // memory_budget_exhausted branch (both unable to reach goal and dropped cheaper frontier)
  const memExhaustedUnreached = solveWithGhTransferredHeuristic(
    ['s', 'm1', 'm2', 'g'],
    [
      { from: 's', to: 'm1', cost: 1n },
      { from: 'm1', to: 'm2', cost: 1n },
      { from: 'm2', to: 'g', cost: 1n },
    ],
    's',
    'g',
    undefined,
    { maxExpansions: 10n, maxMemoryStates: 2n },
  )
  assert(
    !memExhaustedUnreached.solved && memExhaustedUnreached.status === 'memory_budget_exhausted',
    'tight maxMemoryStates returns memory_budget_exhausted when goal cannot fit',
  )

  const memExhaustedSuboptGuard = solveWithGhTransferredHeuristic(
    ['s', 'direct', 'cheap', 'g'],
    [
      { from: 's', to: 'g', cost: 10n },
      { from: 's', to: 'cheap', cost: 1n },
      { from: 'cheap', to: 'g', cost: 1n },
    ],
    's',
    'g',
    undefined,
    { maxExpansions: 10n, maxMemoryStates: 2n },
  )
  assert(
    !memExhaustedSuboptGuard.solved && memExhaustedSuboptGuard.status === 'memory_budget_exhausted',
    'memory cap refuses suboptimal goal when cheaper frontier node was dropped',
  )

  // Malformed LawvereSpaces: duplicate states & triangle violation
  const dupSpace: FiniteDirectedLawvereSpace = {
    states: ['a', 'a'],
    distances: new Map([['a', new Map<string, ExtendedCost>([['a', 0n]])]]),
  }
  assert(!validateLawvereSpace(dupSpace), 'validateLawvereSpace rejects duplicate states')
  assertRangeError(
    () => computeDirectedCorrespondenceDistortion(dupSpace, m1, [{ sourceState: 'a', targetState: 'a' }]),
    'malformed duplicate-state LawvereSpace rejected by distortion computation',
  )

  const badTriSpace: FiniteDirectedLawvereSpace = {
    states: ['p', 'q', 'r'],
    distances: new Map([
      ['p', new Map<string, ExtendedCost>([['p', 0n], ['q', 1n], ['r', 10n]])],
      ['q', new Map<string, ExtendedCost>([['p', null], ['q', 0n], ['r', 1n]])],
      ['r', new Map<string, ExtendedCost>([['p', null], ['q', null], ['r', 0n]])],
    ]),
  }
  assert(!validateLawvereSpace(badTriSpace), 'validateLawvereSpace rejects triangle inequality violation')
  assertRangeError(
    () =>
      computeDirectedCorrespondenceDistortion(badTriSpace, badTriSpace, [
        { sourceState: 'p', targetState: 'p' },
        { sourceState: 'q', targetState: 'q' },
        { sourceState: 'r', targetState: 'r' },
      ]),
    'triangle-violating LawvereSpace rejected by distortion computation',
  )

  assertRangeError(() => buildLawvereSpaceFromWeightedGraph([], []), 'empty state set')
  assertRangeError(() => buildLawvereSpaceFromWeightedGraph(['a', 'a'], []), 'duplicate state')
  assertRangeError(
    () => buildLawvereSpaceFromWeightedGraph(['a', 'b'], [{ from: 'a', to: 'b', cost: -1n }]),
    'negative edge cost',
  )
  assertRangeError(
    () => buildLawvereSpaceFromWeightedGraph(['a'], [{ from: 'a', to: 'ghost', cost: 1n }]),
    'unknown edge endpoint',
  )
  assertRangeError(() => createSpineDecoyDriftPair(1n), 'spine-decoy depth < 2n')
  assertRangeError(() => createUnitDistortionCliffPair(1n), 'cliff depth < 2n')
  assertRangeError(() => createSeveredReachabilityPair(33n), 'severed depth > 32n')
  assertRangeError(
    () =>
      computeDirectedCorrespondenceDistortion(m1, m2, [
        { sourceState: 'unknown', targetState: 'x0' },
      ]),
    'unknown source state in correspondence',
  )
  assertRangeError(
    () =>
      transportDeflatedHeuristic(m1, m2, rIso, 'd', 'x3', 0n),
    'declaredEpsilon strictly below exact distortion',
  )
  assertRangeError(
    () =>
      transportDeflatedHeuristic(m1, m2, [{ sourceState: 'a', targetState: 'x0' }], 'd', 'x3'),
    'non-total correspondence rejected by heuristic transport',
  )
  assertRangeError(
    () => transportDeflatedHeuristic(m1, m2, rIso, 'a', 'x3'),
    'unrelated goal pair rejected by heuristic transport',
  )
  assertRangeError(
    () =>
      solveWithGhTransferredHeuristic(
        baseStates,
        baseEdges,
        'a',
        'd',
        undefined,
        { maxExpansions: 0n, maxMemoryStates: 16n },
      ),
    'zero maxExpansions budget',
  )
  assertRangeError(
    () =>
      solveWithGhTransferredHeuristic(
        baseStates,
        baseEdges,
        'a',
        'd',
        undefined,
        { maxExpansions: 16n, maxMemoryStates: 0n },
      ),
    'zero maxMemoryStates budget',
  )
  assertRangeError(
    () =>
      solveWithGhTransferredHeuristic(
        ['a', 'a', 'd'],
        [{ from: 'a', to: 'd', cost: 1n }],
        'a',
        'd',
        undefined,
        { maxExpansions: 16n, maxMemoryStates: 16n },
      ),
    'duplicate states rejected by A*',
  )

  digestLines.push(
    `NEGATIVE_CONTROLS | range_errors_verified=16 | astar_branches_verified=6 | cliff_naive_solved=${cliffNaiveSolved}/${gridDepths.length} | cliff_repaired_solved=${cliffRepairedSolved}/${gridDepths.length}`,
  )

  return digestLines.join('\n')
}

const firstRunDigest = runVerificationPass()
const firstRunAssertions = assertions
const secondRunDigest = runVerificationPass()
assert(firstRunDigest === secondRunDigest, 'bit-identical deterministic replay across independent runs')

console.log(firstRunDigest)
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=11 (algebra_nodes=4, grid_depths={2..9}, cliff_depths={2..9}, severed_depths={2..8}, spine_weight=2, drifted_final_weight=3, decoy_in=1, decoy_out=3, repair_radius=2, inconsistent_nodes=4, many_to_one_nodes=3) | regulators=none (exact integer bigint distances and costs, zero floats, zero PRNGs)',
)
console.log(
  `PASS directed-gromov-hausdorff | assertions_per_pass=${firstRunAssertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
