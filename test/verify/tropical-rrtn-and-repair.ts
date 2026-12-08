/**
 * Deterministic fail-closed verification suite for Link Base v3 Engine 3:
 *   1. Exact 0 symmetric L_inf violations AND 0 directed Lawvere violations across
 *      all channel modes (min_plus, max_plus, coupled), residualAverage (false/true),
 *      non-null query & gate tensors, multi-entry associative memory bank, depths T = 1..8,
 *      and large BigInt scales (10n ** 30n).
 *   2. Constant description length B_dl independent of workspace graph size N = 8, 32, 256,
 *      plus exact Bellman-Ford adaptive fixed-point halting.
 *   3. Exact distScaleDen = 2n residue-class admissibility (0->3 cost 1 NEVER overestimates
 *      1->4), plus online edge-consistency guard in rrtnGuidedAStar on a non-uniform weighted
 *      graph (cost=2 vs 10, disabled >= 1).
 *   4. Recurrent TropicalRrtn.forwardAdaptive obstacle-aware planning on a 21x21 U-trap
 *      concavity detour maze (sharply beating wall-blind Manhattan & BFS while preserving
 *      exact optimal cost), plus reachability-checked buildRecursiveSubgoalTree.
 *   5. ProgramGraphRepairer: exact negative-divisor div_floor(5, -2) === -3n, cyclic
 *      applyRepairEdit rejection, trueDeep4Hop, mulConst7, wireBug, 3-bug DAG repair vs
 *      brute-force baseline, AND trainProgramRepairRrtn from all-zero weights strictly
 *      outperforming zero-RRTN ProgramGraphRepairer on identical unseen buggyPrograms.
 *   6. Fail-closed input validation (RangeError on OOB edge endpoints, negative bounds,
 *      distScaleDen = 0n, negative heuristicWeight, blockSize = 0n).
 *   7. Live negative-control mutants proving fail-closed detection when mechanisms break.
 *
 * Strictly discrete and 100% deterministic: zero floats, zero Math.*, zero PRNGs, zero clocks.
 */

import assert from 'node:assert/strict'
import {
  INF_COST,
  costCmp,
  costEq,
  costLe,
  finiteCost,
  isFiniteCost,
} from '../../code/base/minimal-kernel'
import {
  ProgramGraphRepairer,
  TropicalRrtn,
  applyRepairEdit,
  auditRrtnAdmissibility,
  bruteForceProgramSearch,
  buildGridObstacleWorkspaceGraph,
  buildRecursiveSubgoalTree,
  computeWorkspaceGraphDistances,
  createBellmanFordTropicalRrtnWeights,
  createConcavityTrapGridSpec,
  createDefaultTropicalRrtnWeights,
  createDeterministicGridProblem,
  createProgramRepairRrtn,
  evaluateProgramResidual,
  executeRepairableProgram,
  matrixLawvereDirectedDistance,
  matrixLinfDistance,
  rrtnDescriptionLengthReport,
  rrtnGuidedAStar,
  rrtnRelationalGuidedAStar,
  runConcavityDetourBenchmark,
  subgoalRecursionDepthBound,
  trainProgramRepairRrtn,
  trainTropicalRrtnDeterministic,
  uninformedBfsSearch,
  validateWorkspaceGraph,
  verifyExactOneLipschitz,
  verifyGuidedSearchSolution,
  type AssociativeMemoryEntry,
  type GuidedSearchProblem,
  type HindsightDataset,
  type ProgramRepairTrainingExample,
  type ProgramTestCase,
  type RelationalWorkspaceGraph,
  type RepairableProgram,
  type SubgoalCandidate,
  type TropicalChannelMode,
  type TropicalRrtnWeights,
  type WorkspaceEdge,
  type WorkspaceNode,
} from '../../code/guide/tropical-rrtn-and-repair'

function c(v: bigint) {
  return finiteCost(v)
}

function makeChainWorkspaceGraph(n: number, valueBound: bigint): RelationalWorkspaceGraph {
  const nodes: WorkspaceNode[] = []
  const edges: WorkspaceEdge[] = []
  for (let i = 0; i < n; i += 1) {
    const val = i === 0 ? 0n : valueBound
    nodes.push({
      id: `n${i}`,
      role: i === 0 ? 'goal' : 'state',
      features: [val, val],
    })
  }
  for (let i = 0; i + 1 < n; i += 1) {
    edges.push({ src: i, dst: i + 1, edgeType: 0, weight: 1n })
  }
  return { nodes, edges, goalNodeIndex: 0 }
}

function verifyExactLipschitzAllRegimes(): { readonly totalPairs: number } {
  const dim = 4
  const numEdgeTypes = 2
  const bigScale = 10n ** 30n
  const valueBound = 10n ** 32n

  const baseGraph: RelationalWorkspaceGraph = {
    nodes: [
      { id: 'v0', role: 'goal', features: [0n, bigScale, -bigScale, 7n] },
      { id: 'v1', role: 'state', features: [bigScale, -5n, 3n * bigScale, -bigScale] },
      { id: 'v2', role: 'state', features: [-2n * bigScale, bigScale, 11n, 2n * bigScale] },
      { id: 'v3', role: 'residual', features: [4n * bigScale, 0n, -bigScale, 9n] },
    ],
    edges: [
      { src: 0, dst: 1, edgeType: 0, weight: 3n },
      { src: 1, dst: 2, edgeType: 1, weight: 5n },
      { src: 2, dst: 3, edgeType: 0, weight: 2n },
      { src: 3, dst: 1, edgeType: 1, weight: 4n },
      { src: 0, dst: 3, edgeType: 1, weight: 7n },
    ],
    goalNodeIndex: 0,
  }

  const memoryBank: readonly AssociativeMemoryEntry[] = [
    {
      id: 'mem_a',
      embedding: [bigScale, 0n, -bigScale, 5n],
      payload: [10n, -20n, bigScale, 15n],
      solvedCost: c(3n),
    },
    {
      id: 'mem_b',
      embedding: [-bigScale, 2n * bigScale, 0n, -bigScale],
      payload: [-15n, bigScale, -10n, 30n],
      solvedCost: c(5n),
    },
    {
      id: 'mem_c',
      embedding: [0n, 0n, 0n, 0n],
      payload: [0n, 1n, -1n, 2n],
      solvedCost: c(1n),
    },
  ]

  // Deterministic perturbations exercising sign flips, memory-neighbor switches, and 10^30 scale deltas
  const dHuge = 5n * 10n ** 29n
  const perturbations: readonly (readonly (readonly bigint[])[])[] = [
    [
      [1n, bigScale + 2n, -bigScale + 1n, 7n],
      [bigScale - 3n, -5n, 3n * bigScale + 4n, -bigScale],
      [-2n * bigScale + 2n, bigScale - 1n, 15n, 2n * bigScale],
      [4n * bigScale, 3n, -bigScale - 2n, 12n],
    ],
    [
      [dHuge, bigScale - dHuge, -bigScale, 7n + dHuge],
      [bigScale + dHuge, -5n + dHuge, 3n * bigScale - dHuge, -bigScale],
      [-2n * bigScale, bigScale + dHuge, 11n - dHuge, 2n * bigScale + dHuge],
      [4n * bigScale - dHuge, dHuge, -bigScale + dHuge, 9n],
    ],
    [
      [0n, bigScale + 100n, -bigScale + 100n, 107n],
      [bigScale + 100n, 95n, 3n * bigScale + 100n, -bigScale + 100n],
      [-2n * bigScale + 100n, bigScale + 100n, 111n, 2n * bigScale + 100n],
      [4n * bigScale + 100n, 100n, -bigScale + 100n, 109n],
    ],
  ]

  const modes: readonly TropicalChannelMode[] = ['min_plus', 'max_plus', 'coupled']
  const resAvgs: readonly boolean[] = [false, true]
  let totalPairs = 0

  for (const mode of modes) {
    for (const residualAverage of resAvgs) {
      const base = createDefaultTropicalRrtnWeights({
        dim,
        numEdgeTypes,
        channelMode: mode,
        valueBound,
        weightBound: 64n,
        distChannels: dim,
        distScaleDen: 1n,
        residualAverage,
      })
      const weights: TropicalRrtnWeights = {
        ...base,
        selfMatrix: [
          [0n, 3n, null, -2n],
          [null, 1n, -4n, 2n],
          [2n, null, 0n, 5n],
          [-1n, 4n, null, 0n],
        ],
        selfBias: [2n, -3n, 1n, -1n],
        queryWeights: [
          [1n, -2n, 3n, 0n],
          [-1n, 2n, null, 4n],
        ],
        gateMinBias: [
          [2n, -1n, 0n, 3n],
          [-2n, 1n, 4n, -3n],
        ],
        gateMaxBias: [
          [-1n, 3n, 2n, -2n],
          [4n, -2n, 1n, 0n],
        ],
        msgMinBias: [
          [1n, 0n, -2n, 3n],
          [-1n, 2n, 1n, 0n],
        ],
        msgMaxBias: [
          [0n, 2n, -1n, 1n],
          [3n, -1n, 0n, -2n],
        ],
      }
      const rrtn = new TropicalRrtn(weights)
      const rep = verifyExactOneLipschitz(rrtn, baseGraph, perturbations, 8, memoryBank)
      assert.equal(
        rep.passed,
        true,
        `Exact 1-Lipschitz failed for mode=${mode}, residualAverage=${String(residualAverage)}`,
      )
      assert.equal(rep.violations, 0, `L_inf violations must be 0 (${mode}, avg=${String(residualAverage)})`)
      assert.equal(
        rep.lawvereViolations,
        0,
        `Directed Lawvere violations must be 0 (${mode}, avg=${String(residualAverage)})`,
      )
      assert.equal(rep.maxDepthTested, 8)
      totalPairs += rep.pairsTested
    }
  }

  return { totalPairs }
}

function verifyConstantDescriptionLengthAndHalting(): {
  readonly bdlBits: bigint
} {
  const bfWeights = createBellmanFordTropicalRrtnWeights(2, 4, 10_000n)
  const rrtn = new TropicalRrtn(bfWeights)
  const bdlReport = rrtnDescriptionLengthReport(bfWeights)
  const bdlBits = rrtn.descriptionBits()
  assert.equal(bdlBits, bdlReport.totalBits)

  const sizes = [8, 32, 256] as const
  for (const n of sizes) {
    const g = makeChainWorkspaceGraph(n, 10_000n)
    const fwd = rrtn.forwardAdaptive(g, n + 16)
    assert.equal(fwd.haltedFixedPoint, true, `Bellman-Ford RRTN must halt at fixed point for N=${n}`)
    assert.equal(
      fwd.stepsExecuted,
      n,
      `Chain of N=${n} must halt at exact step ${n} (diameter N-1 plus 1 fixed-point step)`,
    )
    assert.equal(fwd.embeddings[0]![0], 0n)
    assert.equal(fwd.embeddings[n - 1]![0], BigInt(n - 1))
    assert.equal(
      rrtn.descriptionBits(),
      bdlBits,
      `B_dl must remain identically constant across N=${n}`,
    )
  }

  return { bdlBits }
}

function verifyResidueAdmissibilityAndOnlineGuard(): {
  readonly guardDisabledCount: number
} {
  // 1. Exact distScaleDen = 2n residue-class admissibility:
  // Observe transition 0 -> 3 with stepCost = 1n.
  // Naive checking of floor(w*3/2) - floor(w*0/2) <= 1 would allow w=1n, which OVERESTIMATES
  // on residue class 1 -> 4 (floor(4/2) - floor(1/2) = 2 > 1)!
  // Exact worst-case bound k <= stepCost * den forbids w=1n (3 > 2), preserving admissibility everywhere!
  const initDen2 = createDefaultTropicalRrtnWeights({
    dim: 1,
    numEdgeTypes: 1,
    channelMode: 'min_plus',
    distChannels: 2,
    distScaleDen: 2n,
  })
  const dataset: HindsightDataset = {
    sourceTrajectories: 1,
    observedEdges: [
      { srcFeatures: [0n], dstFeatures: [3n], edgeType: 0, stepCost: 1n },
    ],
    tuples: [
      {
        stateFeatures: [0n],
        goalFeatures: [3n],
        trueRemainingCost: 1n,
        bestAction: { id: 'jump', edgeType: 0, nextEmbed: [3n], stepCost: 1n },
        altActions: [],
      },
    ],
  }
  const trainRep = trainTropicalRrtnDeterministic(initDen2, dataset, {
    epochs: 8,
    actionMargin: 2n,
  })
  const trainedRrtn = new TropicalRrtn(trainRep.weights)
  const pred0to3 = trainedRrtn.predictPotentialDistance([0n], [3n])
  const pred1to4 = trainedRrtn.predictPotentialDistance([1n], [4n])
  assert.equal(costLe(pred0to3, c(1n)), true, '0->3 prediction must be <= 1')
  assert.equal(
    costLe(pred1to4, c(1n)),
    true,
    'distScaleDen=2n residue-class bound: 1->4 prediction must NEVER overestimate cost 1',
  )

  // Verify via auditRrtnAdmissibility on shifted problem 1 -> 4 (cost 1)
  const shiftedProb: GuidedSearchProblem<bigint, 'hop'> = {
    id: 'residue_shift_1_to_4',
    initial: 1n,
    goal: 4n,
    keyOf: x => x.toString(),
    isGoal: x => x === 4n,
    featuresOf: x => [x],
    actionsOf: () => ['hop'],
    actionTypeOf: () => 0,
    actionKeyOf: a => a,
    transition: x => (x === 1n ? 4n : null),
    stepCost: () => c(1n),
    maxExpansions: 16n,
  }
  const audit = auditRrtnAdmissibility(shiftedProb, trainedRrtn, [
    { state: 1n, trueDist: 1n },
    { state: 4n, trueDist: 0n },
  ])
  assert.equal(audit.admissible, true)
  assert.equal(audit.violations, 0)

  // 2. Online edge-consistency guard in rrtnGuidedAStar on non-uniform weighted graph (cost=2 vs 10)
  // Optimal path: S -> A (cost 1) -> G (cost 1) = total 2.
  // Direct shortcut: S -> G (cost 10) = suboptimal total 10.
  // Corrupted linear channel distMatrix = [[2n]] predicts phi(S)=0, phi(A)=-20, phi(G)=20,
  // violating phi(G) - phi(S) = 20 > 10 on edge S -> G.
  type NodeId = 'S' | 'A' | 'G'
  const weightedGraphProb: GuidedSearchProblem<NodeId, 'to_a' | 'to_g_direct' | 'a_to_g'> = {
    id: 'non_uniform_weighted_guard',
    initial: 'S',
    goal: 'G',
    keyOf: s => s,
    isGoal: s => s === 'G',
    featuresOf: s => (s === 'S' ? [0n] : s === 'A' ? [-10n] : [10n]),
    actionsOf: s => (s === 'S' ? ['to_a', 'to_g_direct'] : s === 'A' ? ['a_to_g'] : []),
    actionTypeOf: () => 0,
    actionKeyOf: a => a,
    transition: (s, a) => {
      if (s === 'S' && a === 'to_a') {
        return 'A'
      }
      if (s === 'S' && a === 'to_g_direct') {
        return 'G'
      }
      if (s === 'A' && a === 'a_to_g') {
        return 'G'
      }
      return null
    },
    stepCost: (s, a) => {
      if (s === 'S' && a === 'to_g_direct') {
        return c(10n)
      }
      return c(1n)
    },
    maxExpansions: 32n,
  }
  const overBase = createDefaultTropicalRrtnWeights({
    dim: 1,
    numEdgeTypes: 1,
    channelMode: 'min_plus',
    distChannels: 1,
    distScaleDen: 1n,
  })
  const overRrtn = new TropicalRrtn({
    ...overBase,
    distMatrix: [[2n]],
  })

  const bfsOpt = uninformedBfsSearch(weightedGraphProb)
  assert.equal(bfsOpt.status, 'solved')
  assert.equal(costEq(bfsOpt.totalCost, c(2n)), true)

  const guarded = rrtnGuidedAStar(weightedGraphProb, overRrtn, 1n, {
    enforceOnlineEdgeConsistency: true,
  })
  assert.equal(guarded.status, 'solved')
  assert.equal(verifyGuidedSearchSolution(weightedGraphProb, guarded).valid, true)
  assert.equal(
    costEq(guarded.totalCost, c(2n)),
    true,
    'Online edge-consistency guard must disable violating channel and recover exact optimal cost 2',
  )
  const guardDisabledCount = guarded.disabledPotentialChannels ?? 0
  assert.ok(
    guardDisabledCount >= 1,
    `Expected disabledPotentialChannels >= 1, got ${guardDisabledCount}`,
  )

  return { guardDisabledCount }
}

function verifyConcavityMazeAndSubgoalTree(): {
  readonly relExp: bigint
  readonly manExp: bigint
} {
  // 1. 21x21 U-trap concavity detour maze benchmark
  const report = runConcavityDetourBenchmark(21n, 5n)
  assert.equal(report.optimalCostMatchesAll, true, 'BFS, Manhattan A*, and Relational RRTN A* must agree on exact optimal cost')
  assert.equal(report.relationalBeatsManhattan, true, 'Recurrent obstacle-aware RRTN must strictly beat wall-blind Manhattan')
  assert.ok(report.relationalRrtnForwardSteps > 0n, 'Must run genuine TropicalRrtn.forwardAdaptive propagation')
  assert.ok(
    report.workspaceNodeCount <= 45,
    `Sparse doorway workspace graph on 21x21 B=5 must have nodes <= 45, got ${report.workspaceNodeCount}`,
  )
  assert.ok(
    report.workspaceEdgeCount <= 200,
    `Sparse doorway workspace graph on 21x21 B=5 must have edges <= 200, got ${report.workspaceEdgeCount}`,
  )
  assert.ok(
    report.relationalRrtnExpansions * 2n <= report.manhattanLinearExpansions,
    `Relational RRTN expansions (${report.relationalRrtnExpansions}) must sharply beat wall-blind Manhattan (${report.manhattanLinearExpansions})`,
  )
  assert.ok(report.relationalRrtnExpansions < report.bfsExpansions)

  // 1b. Exhaustive 0-violation admissibility audit across ALL passable cells of 21x21 U-trap
  //     AND an asymmetric {east:1, west:3, south:2, north:4} 15x15 U-trap detour maze!
  const spec21 = createConcavityTrapGridSpec(21n)
  const specAsym15 = {
    ...createConcavityTrapGridSpec(15n),
    id: 'concavity_u_trap_15_asymmetric',
    moveCosts: { east: 1n, west: 3n, south: 2n, north: 4n },
  }
  const bfCheckRrtn = new TropicalRrtn(createBellmanFordTropicalRrtnWeights(2, 4, 1_000_000n))
  for (const auditSpec of [spec21, specAsym15]) {
    const auditWp = buildGridObstacleWorkspaceGraph(auditSpec, 5n, 1_000_000n, 2)
    assert.ok(auditWp.graph.nodes.length <= 45)
    assert.ok(auditWp.graph.edges.length <= 200)
    const auditFwd = bfCheckRrtn.forwardAdaptive(auditWp.graph, auditWp.graph.nodes.length + 2)
    assert.equal(auditFwd.haltedFixedPoint, true)
    const wallSet = new Set(auditSpec.walls.map(w => `${w.x.toString()},${w.y.toString()}`))
    let cellsChecked = 0
    for (let y = 0n; y < auditSpec.height; y += 1n) {
      for (let x = 0n; x < auditSpec.width; x += 1n) {
        if (wallSet.has(`${x.toString()},${y.toString()}`)) {
          continue
        }
        const cellProb = createDeterministicGridProblem({ ...auditSpec, start: { x, y } })
        const bfsCell = uninformedBfsSearch(cellProb)
        assert.equal(bfsCell.status, 'solved')
        if (!isFiniteCost(bfsCell.totalCost)) {
          assert.fail(`Expected finite BFS cost on ${auditSpec.id} at (${x},${y})`)
        }
        const hCell = auditWp.potentialOfState!(
          { x, y },
          auditFwd.embeddings,
          0,
          1_000_000n,
          bfCheckRrtn.getWeights(),
        )
        assert.ok(
          hCell <= bfsCell.totalCost.value,
          `Admissibility violation on ${auditSpec.id} at (${x},${y}): h=${hCell} > true=${bfsCell.totalCost.value}`,
        )
        cellsChecked += 1
      }
    }
    assert.ok(cellsChecked >= 200, `Expected >= 200 passable cells audited on ${auditSpec.id}, got ${cellsChecked}`)
  }

  // 1c. Genuine workspaceGraphs training from BOTH negative (-10n -> 0n) and positive (+5n -> 0n) msgMinBias,
  //     plus untrained (-10n) stalling vs trained (0n) solving 21x21 U-trap within billed work budget!
  const spec13 = createConcavityTrapGridSpec(13n)
  const trainWp13 = buildGridObstacleWorkspaceGraph(spec13, 5n, 1_000_000n, 2)
  const trueDist13 = computeWorkspaceGraphDistances(
    trainWp13.graph,
    trainWp13.graph.goalNodeIndex!,
    1_000_000n,
  )
  const emptyHindsight: HindsightDataset = {
    tuples: [],
    observedEdges: [],
    sourceTrajectories: 0,
  }
  const makeBiasedWeights = (bias: bigint): TropicalRrtnWeights => {
    const base = createDefaultTropicalRrtnWeights({
      dim: 2,
      numEdgeTypes: 4,
      channelMode: 'min_plus',
      valueBound: 1_000_000n,
      weightBound: 64n,
      distChannels: 4,
      distScaleDen: 1n,
      residualAverage: false,
      clampMinZero: true,
    })
    return {
      ...base,
      queryWeights: [
        [null, null],
        [null, null],
        [null, null],
        [null, null],
      ],
      msgMinBias: [
        [bias, bias],
        [bias, bias],
        [bias, bias],
        [bias, bias],
      ],
    }
  }
  const negInitWeights = makeBiasedWeights(-10n)
  const negTrainRep = trainTropicalRrtnDeterministic(negInitWeights, emptyHindsight, {
    epochs: 16,
    actionMargin: 1n,
    workspaceGraphs: [
      {
        graph: trainWp13.graph,
        targetGoalNode: trainWp13.graph.goalNodeIndex!,
        trueDistByNode: trueDist13,
      },
    ],
  })
  assert.ok(negTrainRep.blockUpdatesApplied > 0, 'Negative-bias workspace training must apply block updates')
  for (let r = 0; r < 4; r += 1) {
    assert.equal(negTrainRep.weights.msgMinBias[r]![0], 0n, `msgMinBias[${r}][0] must converge from -10n to 0n`)
  }

  const posInitWeights = makeBiasedWeights(5n)
  const posTrainRep = trainTropicalRrtnDeterministic(posInitWeights, emptyHindsight, {
    epochs: 10,
    actionMargin: 1n,
    workspaceGraphs: [
      {
        graph: trainWp13.graph,
        targetGoalNode: trainWp13.graph.goalNodeIndex!,
        trueDistByNode: trueDist13,
      },
    ],
  })
  assert.ok(posTrainRep.blockUpdatesApplied > 0, 'Positive-bias workspace training must apply block updates')
  for (let r = 0; r < 4; r += 1) {
    assert.equal(posTrainRep.weights.msgMinBias[r]![0], 0n, `msgMinBias[${r}][0] must converge from +5n to 0n`)
  }

  const prob21Tight = createDeterministicGridProblem({ ...spec21, maxExpansions: 90n })
  const wp21 = buildGridObstacleWorkspaceGraph(spec21, 5n, 1_000_000n, 2)
  const untrainedRes21 = rrtnRelationalGuidedAStar(
    prob21Tight,
    new TropicalRrtn(negInitWeights),
    wp21,
    1n,
    { billWorkspaceAndForwardInBudget: true },
  )
  assert.equal(
    untrainedRes21.status,
    'budget_exhausted',
    'Untrained msgMinBias=-10n weights must stall on 21x21 U-trap under budget 90n',
  )
  const trainedRes21 = rrtnRelationalGuidedAStar(
    prob21Tight,
    new TropicalRrtn(negTrainRep.weights),
    wp21,
    1n,
    { billWorkspaceAndForwardInBudget: true },
  )
  assert.equal(trainedRes21.status, 'solved', 'Trained msgMinBias=0n weights must solve 21x21 U-trap')
  assert.equal(costEq(trainedRes21.totalCost, c(40n)), true)
  const billedWork21 =
    trainedRes21.expansions +
    (trainedRes21.rrtnForwardSteps ?? 0n) +
    BigInt(trainedRes21.workspaceNodeCount ?? 0)
  assert.ok(
    billedWork21 <= 90n,
    `Trained 21x21 billed work (${billedWork21}) must stay <= 90n`,
  )

  // 2. Reachability-checked buildRecursiveSubgoalTree
  // Directed chain n0 -> n1 -> ... -> n16 PLUS unreachable decoy island sitting at midpoint coordinate 8!
  const nodes: WorkspaceNode[] = []
  const edges: WorkspaceEdge[] = []
  const candidates: SubgoalCandidate[] = []
  for (let i = 0; i <= 16; i += 1) {
    nodes.push({ id: `n${i}`, role: 'state', features: [BigInt(i)] })
    candidates.push({ id: `n${i}`, embedding: [BigInt(i)] })
    if (i < 16) {
      edges.push({ src: i, dst: i + 1, edgeType: 0, weight: 1n })
    }
  }
  // Unreachable island node with exact midpoint embedding [8n] and alphabetically smaller id 'a_island'
  nodes.push({ id: 'a_island', role: 'state', features: [8n] })
  const islandCand: SubgoalCandidate = { id: 'a_island', embedding: [8n] }
  candidates.push(islandCand)

  const reachGraph: RelationalWorkspaceGraph = { nodes, edges, goalNodeIndex: 16 }
  const startCand = candidates[0]!
  const goalCand = candidates[16]!

  const tree = buildRecursiveSubgoalTree(startCand, goalCand, candidates, 6, 0, {
    reachabilityGraph: reachGraph,
  })
  assert.equal(tree.reachable, true)
  assert.equal(
    tree.midpointId,
    'n8',
    'Reachability-checked subgoal tree must reject unreachable decoy a_island and pick true midpoint n8',
  )
  assert.equal(isFiniteCost(tree.estimatedDistance) && tree.estimatedDistance.value === 16n, true)
  assert.equal(subgoalRecursionDepthBound(16n), 4n)

  // Unreachable goal returns reachable === false & INF_COST
  const unreachTree = buildRecursiveSubgoalTree(startCand, islandCand, candidates, 4, 0, {
    reachabilityGraph: reachGraph,
  })
  assert.equal(unreachTree.reachable, false)
  assert.equal(costEq(unreachTree.estimatedDistance, INF_COST), true)
  assert.equal(unreachTree.midpointId, null)

  return {
    relExp: report.relationalRrtnExpansions,
    manExp: report.manhattanLinearExpansions,
  }
}

function makeTests(
  fn: (inputs: readonly bigint[]) => bigint,
  inputTuples: readonly (readonly bigint[])[],
): readonly ProgramTestCase[] {
  return inputTuples.map((inputs, idx) => ({
    id: `tc_${idx}`,
    inputs,
    expectedOutput: fn(inputs),
  }))
}

function verifyProgramGraphRepairAndTraining(): {
  readonly trainedUnseenEvals: bigint
  readonly zeroUnseenEvals: bigint
} {
  // 1. Exact mathematical floor division on negative divisor: div_floor(5, -2) === -3n
  const divProg: RepairableProgram = {
    id: 'div_floor_check',
    nodes: [
      { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
      { id: 'q', op: 'div_floor', arg0: 0, arg1: 1, constValue: 0n },
    ],
    outputNodeIndex: 2,
  }
  const dPosNeg = executeRepairableProgram(divProg, [5n, -2n])
  assert.equal(dPosNeg.ok, true)
  assert.equal(dPosNeg.output, -3n, 'div_floor(5, -2) must equal -3n')
  assert.equal(executeRepairableProgram(divProg, [-5n, 2n]).output, -3n)
  assert.equal(executeRepairableProgram(divProg, [-5n, -2n]).output, 2n)
  assert.equal(executeRepairableProgram(divProg, [5n, 0n]).output, 0n)

  // 2. Invalid cyclic applyRepairEdit rejected (returns null)
  const smallProg: RepairableProgram = {
    id: 'dag_cycle_guard',
    nodes: [
      { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'c1', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
      { id: 's', op: 'add', arg0: 0, arg1: 1, constValue: 0n },
    ],
    outputNodeIndex: 2,
  }
  assert.equal(
    applyRepairEdit(smallProg, {
      id: 'bad_self_loop',
      kind: 'rewire_arg',
      targetIndex: 2,
      newArg0: 2,
    }),
    null,
    'Self-loop rewire_arg must be rejected',
  )
  assert.equal(
    applyRepairEdit(smallProg, {
      id: 'bad_fwd_op',
      kind: 'replace_op',
      targetIndex: 2,
      newOp: 'mul',
      newArg1: 3,
    }),
    null,
    'Forward-reference replace_op must be rejected',
  )

  const repairer = new ProgramGraphRepairer(createProgramRepairRrtn(6))

  // 3. trueDeep4Hop: bug sits 4 hops upstream of outputNodeIndex (beyond initial radius 3!)
  // True spec: (((x + 5) + 1) + 1) + 1 = x + 8, buggy has const 1 at node 1 instead of 5
  const deep4Buggy: RepairableProgram = {
    id: 'true_deep_4_hop',
    nodes: [
      { id: 'in0', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'c_bug', op: 'const', arg0: -1, arg1: -1, constValue: 1n },
      { id: 'c_one', op: 'const', arg0: -1, arg1: -1, constValue: 1n },
      { id: 'h1', op: 'add', arg0: 0, arg1: 1, constValue: 0n }, // 4 hops from out (h4->h3->h2->h1->c_bug)
      { id: 'h2', op: 'add', arg0: 3, arg1: 2, constValue: 0n },
      { id: 'h3', op: 'add', arg0: 4, arg1: 2, constValue: 0n },
      { id: 'h4', op: 'add', arg0: 5, arg1: 2, constValue: 0n },
      { id: 'out', op: 'add', arg0: 6, arg1: 2, constValue: 0n },
    ],
    outputNodeIndex: 7,
  }
  const deep4Tests = makeTests(([x]) => x! + 9n, [[0n], [2n], [5n], [-3n]])
  const deep4Res = repairer.repair(deep4Buggy, deep4Tests, {
    maxProgramEvaluations: 120n,
    maxEditDepth: 2,
  })
  assert.equal(deep4Res.status, 'repaired', 'trueDeep4Hop must be repaired via focus-radius widening')
  assert.equal(deep4Res.finalResidual.allPassed, true)

  // 4. mulConst7: prime multiplier 7 (outside canonical [-2..5]) via exact-divisor proposal
  const mul7Buggy: RepairableProgram = {
    id: 'mul_const_7',
    nodes: [
      { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'k', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
      { id: 'p', op: 'mul', arg0: 0, arg1: 1, constValue: 0n },
    ],
    outputNodeIndex: 2,
  }
  const mul7Tests = makeTests(([x]) => x! * 7n, [[1n], [3n], [-2n], [5n]])
  const mul7Res = repairer.repair(mul7Buggy, mul7Tests, {
    maxProgramEvaluations: 40n,
    maxEditDepth: 2,
  })
  assert.equal(mul7Res.status, 'repaired', 'mulConst7 must be repaired cleanly')
  assert.equal(mul7Res.finalResidual.allPassed, true)

  // 5. wireBug: duplicate argument mul(x, x) instead of mul(x, y) repaired via rewire_arg
  const wireBuggy: RepairableProgram = {
    id: 'wire_bug',
    nodes: [
      { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
      { id: 'p', op: 'mul', arg0: 0, arg1: 0, constValue: 0n },
    ],
    outputNodeIndex: 2,
  }
  const wireTests = makeTests(([x, y]) => x! * y!, [
    [2n, 5n],
    [3n, 7n],
    [-4n, 3n],
    [6n, 2n],
  ])
  const wireRes = repairer.repair(wireBuggy, wireTests, {
    maxProgramEvaluations: 40n,
    maxEditDepth: 2,
  })
  assert.equal(wireRes.status, 'repaired', 'wireBug must be repaired via rewire_arg')
  assert.equal(wireRes.finalResidual.allPassed, true)
  assert.ok(wireRes.appliedEdits.some(e => e.kind === 'rewire_arg'))

  // 6. 3-bug DAG repair: target = (x * 7) + (y - 3)
  // Bug 1: const 2 instead of 7 (node 2)
  // Bug 2: sub instead of add at output (node 6)
  // Bug 3: add instead of sub on (y, 3) (node 5)
  const threeBugDag: RepairableProgram = {
    id: 'three_bug_dag',
    nodes: [
      { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
      { id: 'c7', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
      { id: 'c3', op: 'const', arg0: -1, arg1: -1, constValue: 3n },
      { id: 't1', op: 'mul', arg0: 0, arg1: 2, constValue: 0n },
      { id: 't2', op: 'add', arg0: 1, arg1: 3, constValue: 0n },
      { id: 'out', op: 'sub', arg0: 4, arg1: 5, constValue: 0n },
    ],
    outputNodeIndex: 6,
  }
  const threeBugTests = makeTests(([x, y]) => x! * 7n + (y! - 3n), [
    [1n, 5n],
    [2n, 10n],
    [4n, 3n],
    [-2n, 8n],
    [3n, 0n],
  ])
  const threeBugRes = repairer.repair(threeBugDag, threeBugTests, {
    maxProgramEvaluations: 250n,
    maxEditDepth: 4,
    includeInsertDelete: false,
    includeWrapLoop: false,
  })
  assert.equal(threeBugRes.status, 'repaired', '3-bug DAG must be repaired cleanly')
  assert.equal(threeBugRes.finalResidual.allPassed, true)
  assert.ok(threeBugRes.appliedEdits.length >= 3)

  // Contrast with brute-force DAG search under identical evaluation budget
  const bfRes = bruteForceProgramSearch(
    2,
    7,
    ['const', 'add', 'sub', 'mul'],
    [2n, 3n, 7n],
    threeBugTests,
    threeBugRes.programsEvaluated,
  )
  assert.equal(
    bfRes.solved,
    false,
    'Brute-force search from scratch cannot match RRTN 3-bug repair within the same eval budget',
  )

  // 7. trainProgramRepairRrtn from ALL-ZERO weights strictly outperforming zero-RRTN on IDENTICAL UNSEEN buggyPrograms!
  const trainExamples: readonly ProgramRepairTrainingExample[] = [
    {
      id: 'train_op_add_to_mul',
      buggyProgram: {
        id: 't_op1',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
          { id: 'c', op: 'const', arg0: -1, arg1: -1, constValue: 1n },
          { id: 'o', op: 'add', arg0: 0, arg1: 1, constValue: 0n },
        ],
        outputNodeIndex: 3,
      },
      testCases: makeTests(([x, y]) => x! * y!, [
        [2n, 4n],
        [3n, 5n],
        [-2n, 6n],
      ]),
      maxEditDepth: 2,
    },
    {
      id: 'train_wire_dup',
      buggyProgram: {
        id: 't_wire1',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
          { id: 'c', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
          { id: 'o', op: 'add', arg0: 0, arg1: 0, constValue: 0n },
        ],
        outputNodeIndex: 3,
      },
      testCases: makeTests(([x, y]) => x! + y!, [
        [1n, 5n],
        [3n, 8n],
        [-2n, 7n],
      ]),
      maxEditDepth: 2,
    },
    {
      id: 'train_swap_sub',
      buggyProgram: {
        id: 't_swap1',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
          { id: 'c', op: 'const', arg0: -1, arg1: -1, constValue: 3n },
          { id: 'o', op: 'sub', arg0: 1, arg1: 0, constValue: 0n },
        ],
        outputNodeIndex: 3,
      },
      testCases: makeTests(([x, y]) => x! - y!, [
        [10n, 3n],
        [2n, 9n],
        [-4n, 5n],
      ]),
      maxEditDepth: 2,
    },
    {
      id: 'train_const_shift',
      buggyProgram: {
        id: 't_const1',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'c', op: 'const', arg0: -1, arg1: -1, constValue: 1n },
          { id: 'o', op: 'add', arg0: 0, arg1: 1, constValue: 0n },
        ],
        outputNodeIndex: 2,
      },
      testCases: makeTests(([x]) => x! + 9n, [[1n], [4n], [-3n]]),
      maxEditDepth: 2,
    },
  ]

  const trainRep = trainProgramRepairRrtn(trainExamples, {
    dim: 6,
    epochs: 12,
    actionMargin: 4n,
  })
  assert.equal(trainRep.trainingExamplesSolved, trainExamples.length)
  assert.ok(trainRep.tuplesExtracted >= trainExamples.length)
  assert.ok(trainRep.trainingReport.actionUpdatesApplied > 0)
  assert.ok(
    trainRep.trainingReport.actionRankingMistakesFinal <
      trainRep.trainingReport.actionRankingMistakesInitial,
    'Training must strictly reduce action ranking mistakes on extracted repair tuples',
  )

  const zeroWeights = createDefaultTropicalRrtnWeights({
    dim: 6,
    numEdgeTypes: 7,
    channelMode: 'coupled',
    valueBound: 100_000n,
    weightBound: 64n,
    distChannels: 6,
    distScaleDen: 8n,
    residualAverage: false,
  })
  const zeroRepairer = new ProgramGraphRepairer(new TropicalRrtn(zeroWeights))
  const trainedRepairer = new ProgramGraphRepairer(trainRep.rrtn)

  // Held-out UNSEEN buggy programs (different structure & constants from training set!)
  const unseenBenchmarks: readonly {
    readonly program: RepairableProgram
    readonly tests: readonly ProgramTestCase[]
  }[] = [
    {
      // Unseen 1: (x + 2) * (y + 3), buggy has sub instead of mul at output with 2 distractor constants
      program: {
        id: 'unseen_op_bug',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
          { id: 'c2', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
          { id: 'c3', op: 'const', arg0: -1, arg1: -1, constValue: 3n },
          { id: 's1', op: 'add', arg0: 0, arg1: 2, constValue: 0n },
          { id: 's2', op: 'add', arg0: 1, arg1: 3, constValue: 0n },
          { id: 'out', op: 'sub', arg0: 4, arg1: 5, constValue: 0n },
        ],
        outputNodeIndex: 6,
      },
      tests: makeTests(([x, y]) => (x! + 2n) * (y! + 3n), [
        [1n, 2n],
        [3n, 4n],
        [-1n, 5n],
        [4n, -1n],
      ]),
    },
    {
      // Unseen 2: (x + 4) * (y + 5), buggy has duplicate arg mul(s1, s1) at output!
      program: {
        id: 'unseen_wire_bug',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
          { id: 'c4', op: 'const', arg0: -1, arg1: -1, constValue: 4n },
          { id: 'c5', op: 'const', arg0: -1, arg1: -1, constValue: 5n },
          { id: 's1', op: 'add', arg0: 0, arg1: 2, constValue: 0n },
          { id: 's2', op: 'add', arg0: 1, arg1: 3, constValue: 0n },
          { id: 'out', op: 'mul', arg0: 4, arg1: 4, constValue: 0n },
        ],
        outputNodeIndex: 6,
      },
      tests: makeTests(([x, y]) => (x! + 4n) * (y! + 5n), [
        [1n, 2n],
        [2n, 6n],
        [-2n, 3n],
        [5n, 1n],
      ]),
    },
    {
      // Unseen 3: (x + 2) - (y + 3), buggy has swapped args sub(s2, s1) at output!
      program: {
        id: 'unseen_swap_bug',
        nodes: [
          { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
          { id: 'y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
          { id: 'c2', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
          { id: 'c3', op: 'const', arg0: -1, arg1: -1, constValue: 3n },
          { id: 's1', op: 'add', arg0: 0, arg1: 2, constValue: 0n },
          { id: 's2', op: 'add', arg0: 1, arg1: 3, constValue: 0n },
          { id: 'out', op: 'sub', arg0: 5, arg1: 4, constValue: 0n },
        ],
        outputNodeIndex: 6,
      },
      tests: makeTests(([x, y]) => x! + 2n - (y! + 3n), [
        [10n, 1n],
        [2n, 8n],
        [-3n, 4n],
        [7n, 7n],
      ]),
    },
  ]

  let trainedUnseenEvals = 0n
  let zeroUnseenEvals = 0n
  let trainedUnseenSolved = 0
  let zeroUnseenSolved = 0
  const sharedOpts = {
    maxProgramEvaluations: 160n,
    maxEditDepth: 2,
  }
  for (const bench of unseenBenchmarks) {
    const tRes = trainedRepairer.repair(bench.program, bench.tests, sharedOpts)
    const zRes = zeroRepairer.repair(bench.program, bench.tests, sharedOpts)
    assert.equal(tRes.status, 'repaired', `Trained RRTN must repair unseen ${bench.program.id}`)
    assert.equal(tRes.finalResidual.allPassed, true)
    trainedUnseenSolved += 1
    if (zRes.status === 'repaired') {
      zeroUnseenSolved += 1
    }
    assert.ok(
      tRes.programsEvaluated < zRes.programsEvaluated || zRes.status !== 'repaired',
      `Trained RRTN (${tRes.programsEvaluated} evals) must beat zero-RRTN (${zRes.programsEvaluated} evals, status=${zRes.status}) on ${bench.program.id}`,
    )
    trainedUnseenEvals += tRes.programsEvaluated
    zeroUnseenEvals += zRes.programsEvaluated
  }
  assert.equal(trainedUnseenSolved, unseenBenchmarks.length)
  assert.ok(
    trainedUnseenEvals < zeroUnseenEvals && trainedUnseenSolved >= zeroUnseenSolved,
    `Trained RRTN from all-zero weights (${trainedUnseenSolved}/${unseenBenchmarks.length}, ${trainedUnseenEvals} evals) must strictly outperform zero-RRTN (${zeroUnseenSolved}/${unseenBenchmarks.length}, ${zeroUnseenEvals} evals) on identical unseen programs`,
  )

  return { trainedUnseenEvals, zeroUnseenEvals }
}

function verifyInputValidation(): void {
  const validNode: WorkspaceNode = { id: 'n0', role: 'state', features: [0n] }
  assert.throws(
    () =>
      validateWorkspaceGraph({
        nodes: [validNode],
        edges: [{ src: 0, dst: 5, edgeType: 0, weight: 1n }],
      }),
    RangeError,
    'OOB edge dst must throw RangeError',
  )
  assert.throws(
    () =>
      validateWorkspaceGraph({
        nodes: [validNode],
        edges: [{ src: -1, dst: 0, edgeType: 0, weight: 1n }],
      }),
    RangeError,
    'Negative edge src must throw RangeError',
  )
  assert.throws(
    () =>
      validateWorkspaceGraph(
        {
          nodes: [validNode],
          edges: [{ src: 0, dst: 0, edgeType: 2, weight: 1n }],
        },
        2,
      ),
    RangeError,
    'OOB edgeType must throw RangeError',
  )
  assert.throws(
    () =>
      validateWorkspaceGraph({
        nodes: [validNode],
        edges: [],
        goalNodeIndex: 3,
      }),
    RangeError,
    'OOB goalNodeIndex must throw RangeError',
  )
  assert.throws(
    () =>
      createDefaultTropicalRrtnWeights({
        dim: 2,
        numEdgeTypes: 1,
        valueBound: -1n,
      }),
    RangeError,
    'Negative valueBound must throw RangeError',
  )
  assert.throws(
    () =>
      createDefaultTropicalRrtnWeights({
        dim: 2,
        numEdgeTypes: 1,
        weightBound: -1n,
      }),
    RangeError,
    'Negative weightBound must throw RangeError',
  )
  assert.throws(
    () =>
      createDefaultTropicalRrtnWeights({
        dim: 2,
        numEdgeTypes: 1,
        distScaleDen: 0n,
      }),
    RangeError,
    'distScaleDen = 0n must throw RangeError',
  )
  assert.throws(
    () =>
      buildGridObstacleWorkspaceGraph(
        {
          id: 'bad_block',
          width: 4n,
          height: 4n,
          walls: [],
          start: { x: 0n, y: 0n },
          goal: { x: 3n, y: 3n },
        },
        0n,
      ),
    RangeError,
    'blockSize = 0n must throw RangeError',
  )

  // Direct forwardStep must validate edgeType and throw RangeError on -1, >= numEdgeTypes, and NaN
  const stepRrtn = new TropicalRrtn(
    createDefaultTropicalRrtnWeights({ dim: 2, numEdgeTypes: 4 }),
  )
  const twoNodes: readonly WorkspaceNode[] = [
    { id: 'a', role: 'goal', features: [0n, 0n] },
    { id: 'b', role: 'state', features: [5n, 5n] },
  ]
  const initEmb: readonly (readonly bigint[])[] = [
    [0n, 0n],
    [5n, 5n],
  ]
  const nonNumericEdgeType = 0 / 0
  for (const badType of [-1, 9, nonNumericEdgeType]) {
    assert.throws(
      () =>
        stepRrtn.forwardStep(initEmb, {
          nodes: twoNodes,
          edges: [{ src: 0, dst: 1, edgeType: badType, weight: 1n }],
          goalNodeIndex: 0,
        }),
      RangeError,
      `Direct forwardStep must reject invalid edgeType=${String(badType)} with RangeError`,
    )
  }
}

function runNegativeControlMutants(): number {
  let killed = 0

  // Mutant 1: Disabling online edge-consistency guard on the weighted graph returns SUBOPTIMAL cost 10n instead of 2n
  type NodeId = 'S' | 'A' | 'G'
  const weightedProb: GuidedSearchProblem<NodeId, 'to_a' | 'to_g_direct' | 'a_to_g'> = {
    id: 'mutant_unguarded_astar',
    initial: 'S',
    goal: 'G',
    keyOf: s => s,
    isGoal: s => s === 'G',
    featuresOf: s => (s === 'S' ? [0n] : s === 'A' ? [-10n] : [10n]),
    actionsOf: s => (s === 'S' ? ['to_a', 'to_g_direct'] : s === 'A' ? ['a_to_g'] : []),
    actionTypeOf: () => 0,
    actionKeyOf: a => a,
    transition: (s, a) =>
      s === 'S' && a === 'to_a'
        ? 'A'
        : s === 'S' && a === 'to_g_direct'
          ? 'G'
          : s === 'A' && a === 'a_to_g'
            ? 'G'
            : null,
    stepCost: (s, a) => (s === 'S' && a === 'to_g_direct' ? c(10n) : c(1n)),
    maxExpansions: 32n,
  }
  const overBase = createDefaultTropicalRrtnWeights({
    dim: 1,
    numEdgeTypes: 1,
    channelMode: 'min_plus',
    distChannels: 1,
    distScaleDen: 1n,
  })
  const overRrtn = new TropicalRrtn({ ...overBase, distMatrix: [[2n]] })
  const unguarded = rrtnGuidedAStar(weightedProb, overRrtn, 1n, {
    enforceOnlineEdgeConsistency: false,
  })
  assert.equal(unguarded.status, 'solved')
  assert.equal(
    costCmp(unguarded.totalCost, c(10n)) === 0,
    true,
    'Mutant 1: disabling online edge-consistency guard must expose suboptimal cost 10 vs optimal 2',
  )
  killed += 1

  // Mutant 2: Non-1-Lipschitz scaling (x2) violates both L_inf and Lawvere inequalities
  const h0: readonly (readonly bigint[])[] = [[0n, 1n], [2n, 3n]]
  const h1: readonly (readonly bigint[])[] = [[0n, 3n], [2n, 5n]]
  const scaled0 = h0.map(row => row.map(v => v * 2n))
  const scaled1 = h1.map(row => row.map(v => v * 2n))
  assert.ok(
    matrixLinfDistance(scaled0, scaled1) > matrixLinfDistance(h0, h1),
    'Mutant 2: 2x scaling must violate L_inf 1-Lipschitz bound',
  )
  assert.ok(
    matrixLawvereDirectedDistance(scaled0, scaled1) > matrixLawvereDirectedDistance(h0, h1),
    'Mutant 2: 2x scaling must violate Lawvere 1-Lipschitz bound',
  )
  killed += 1

  // Mutant 3: Omitting reachabilityGraph in buildRecursiveSubgoalTree falls for the unreachable decoy a_island
  const decoyCands: readonly SubgoalCandidate[] = [
    { id: 'n0', embedding: [0n] },
    { id: 'n8', embedding: [8n] },
    { id: 'a_island', embedding: [8n] },
    { id: 'n16', embedding: [16n] },
  ]
  const unguardedTree = buildRecursiveSubgoalTree(
    decoyCands[0]!,
    decoyCands[3]!,
    decoyCands,
    4,
    0,
  )
  assert.equal(
    unguardedTree.midpointId,
    'a_island',
    'Mutant 3: without reachability check, lex-smaller unreachable decoy a_island is picked',
  )
  killed += 1

  // Mutant 4: Tight maxProgramEvaluations=1n on buggy program fails closed with budget_exhausted
  const buggy: RepairableProgram = {
    id: 'mut_budget',
    nodes: [
      { id: 'x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'k', op: 'const', arg0: -1, arg1: -1, constValue: 1n },
      { id: 'o', op: 'mul', arg0: 0, arg1: 1, constValue: 0n },
    ],
    outputNodeIndex: 2,
  }
  const tests = makeTests(([x]) => x! * 7n, [[2n], [3n]])
  const resid = evaluateProgramResidual(buggy, tests)
  assert.equal(resid.allPassed, false)
  const repairer = new ProgramGraphRepairer()
  const exhausted = repairer.repair(buggy, tests, {
    maxProgramEvaluations: 1n,
    maxEditDepth: 2,
  })
  assert.equal(
    exhausted.status,
    'budget_exhausted',
    'Mutant 4: tight eval budget must fail closed with budget_exhausted',
  )
  killed += 1

  return killed
}

function main(): void {
  const { totalPairs } = verifyExactLipschitzAllRegimes()
  const { bdlBits } = verifyConstantDescriptionLengthAndHalting()
  const { guardDisabledCount } = verifyResidueAdmissibilityAndOnlineGuard()
  const { relExp, manExp } = verifyConcavityMazeAndSubgoalTree()
  const { trainedUnseenEvals, zeroUnseenEvals } = verifyProgramGraphRepairAndTraining()
  verifyInputValidation()
  const mutantsKilled = runNegativeControlMutants()
  assert.equal(mutantsKilled, 4)

  console.log(
    `PASS tropical-rrtn-and-repair` +
      ` | lipschitz_pairs=${totalPairs}(linf=0,lawvere=0)` +
      ` | B_dl=${bdlBits.toString()}b(N=8..256)` +
      ` | den2_admissible=ok guard_disabled=${guardDisabledCount}` +
      ` | trap21_rel=${relExp.toString()}vs_man=${manExp.toString()}` +
      ` | repair_train=${trainedUnseenEvals.toString()}vs_zero=${zeroUnseenEvals.toString()}` +
      ` | mutants=${mutantsKilled}/4`,
  )
}

main()
