/**
 * Link Pure-Discrete 8-Engine Live Discovery Showcase CLI.
 *
 * Runs live, zero-mock demonstrations across all 8 Link discrete engines:
 *   1. dpo      - Adhesive DPO rewriting, Local Church-Rosser, sleep-set (W, D) plans, cospans
 *   2. psr      - Sparse SE(2) tracking, Active Minimax Ranked PSR, 4-Chart Atlas, analogy
 *   3. tropical - 1-Lipschitz Tropical Max-Plus RRTN, scale transfer, ProgramGraphRepairer
 *   4. evolve   - 5-domain compounding self-improvement (G0..G3) + equal-budget do-ablations
 *   5. vm       - 19-opcode self-hosting Bytecode VM + 5 reflective passes under Ladder gating
 *   6. science  - Ontology induction, invariant discovery/refutation, 1,024-skill index, eviction
 *   7. discover - 4-way Discovery Speed Showdown, lazy k=1 unpack, XOR hard-wall, anti-swamping
 *   8. sense    - CDF 5/3 lifting, causal delay calibration, Tropical H-JEPA, 3D & telemetry worlds
 *
 * Strictly discrete and 100% deterministic:
 * - Pure integer / BigInt arithmetic only (zero float literals, zero Math.*, zero PRNGs).
 * - Zero wall-clock queries, zero localeCompare, zero hardcoded benchmark numbers.
 */

import {
  INF_COST,
  ZERO_COST,
  costEq,
  costFormat,
  finiteCost,
  isFiniteCost,
  ratioFormat,
  type DiscreteCost,
  type ExactRatio,
} from '../code/base/minimal-kernel'
import {
  areGraphsIsomorphic,
  applyDpoRule,
  checkParallelIndependence,
  computeIndependentCompositions,
  computeParallelWaves,
  computeWorkAndDepth,
  emptyTypedGraph,
  executePartialOrderPlan,
  findApplicableDpoMatches,
  makeDpoRule,
  makeTypedGraph,
  planDpoPartialOrder,
  solveDecomposedCospanProblem,
  type CospanSubproblemSpec,
  type DpoRule,
  type GraphCospan,
  type GraphEdge,
  type GraphNode,
  type TypedGraph,
} from '../code/graph/dpo-and-partial-order'
import {
  ActiveRankedPsrLearner,
  GlitchOrContradictionGuard,
  OpaqueHiddenCombinationLockWorld,
  RepresentationalAtlas,
  buildCombinationLockHypothesisSpace,
  createCrossDomainAnalogyPair,
  createDihedralGridNavigationProblem,
  createParityInvariantProblem,
  createRelationalTokenSwapProblem,
  createSymmetricRingPuzzleProblem,
  discoverAtlasAnalogy,
  discoverPersistentObjects,
  type DiscreteGridFrame,
  type FrameObservationStep,
} from '../code/model/ranked-psr-and-atlas'
import {
  ProgramGraphRepairer,
  TropicalRrtn,
  auditRrtnAdmissibility,
  bruteForceProgramSearch,
  createBellmanFordTropicalRrtnWeights,
  createDefaultTropicalRrtnWeights,
  createDeterministicGridProblem,
  evaluateProgramResidual,
  extractHindsightDataset,
  rrtnDescriptionLengthReport,
  rrtnGuidedAStar,
  trainTropicalRrtnDeterministic,
  uninformedBfsSearch,
  verifyExactOneLipschitz,
  verifyGuidedSearchSolution,
  type GridPosition,
  type ProgramTestCase,
  type RelationalWorkspaceGraph,
  type RepairableProgram,
} from '../code/guide/tropical-rrtn-and-repair'
import { runFiveDomainCompoundingBenchmark } from '../code/evolve/self-improving-engine'
import {
  NUM_VM_REGISTERS,
  VM_OPCODES,
  VM_SYSCALLS,
  runReflectiveSelfImprovementLoop,
  validateVmProgram,
} from '../code/vm/self-hosting-vm'
import {
  TropicalSkillIndex,
  createAsymmetricThreeVesselWorld,
  createParityLockedFlipWorld,
  discoverAndCompileInvariants,
  induceOntologyFromRawEpisodes,
  refactorSkillLibraryGlobally,
  runDistributionShiftEvictionBenchmark,
  runUnprunedBfsReachability,
  type ConcreteSkillDefinition,
  type IndexedSkill,
} from '../code/science/ontology-and-skill-index'
import { runDiscoverySpeedShowdown } from '../code/discover/multiscale-renormalization'
import {
  CausalStreamBus,
  computeCensusTransformND,
  discoverCausalChannelDelays,
  extractLiftedSubbandTokensFromResult,
  lifting53ForwardND,
  lifting53InverseND,
  makeDiscreteActionEvent,
  makeDiscreteSignalEvent,
  makeHyperCubeNeighborOffsets,
  type DiscreteActionEvent,
  type DiscreteSignalEvent,
} from '../code/sense/signal-and-lifting'
import {
  compareAgainstPatchAverageJepa,
  runNoisyTextureLeverComparison,
} from '../code/sense/discrete-tropical-jepa'
import {
  PHYSICAL_ACTION_IDLE,
  Physical3DAudiovisualWorld,
  coordVectorL1Distance,
  runNonPhysicalTelemetryBenchmark,
  runPhysical3DWorldBenchmark,
} from '../code/sense/world-map-and-physics'

// ============================================================================
// 0. Pure-Integer Terminal Formatting & Table Rendering Helpers
// ============================================================================

type SceneSlug = 'dpo' | 'psr' | 'tropical' | 'evolve' | 'vm' | 'science' | 'discover' | 'sense'

interface SceneDescriptor {
  readonly index: number
  readonly slug: SceneSlug
  readonly title: string
  readonly engine: string
  readonly run: () => SceneOutcome
}

interface SceneOutcome {
  readonly index: number
  readonly slug: SceneSlug
  readonly title: string
  readonly passed: boolean
  readonly headlineMetric: string
  readonly gateSummary: string
}

const BANNER_WIDTH = 94

function padRight(text: string, width: number): string {
  return text.length >= width ? text : text + ' '.repeat(width - text.length)
}

function padLeft(text: string, width: number): string {
  return text.length >= width ? text : ' '.repeat(width - text.length) + text
}

function maxInt(a: number, b: number): number {
  return a >= b ? a : b
}

function formatBigIntWithCommas(value: bigint): string {
  const negative = value < 0n
  const digits = (negative ? -value : value).toString()
  let out = ''
  const len = digits.length
  for (let i = 0; i < len; i += 1) {
    if (i > 0 && (len - i) % 3 === 0) {
      out += ','
    }
    out += digits[i]!
  }
  return negative ? `-${out}` : out
}

function formatIntPercentTenths(numerator: bigint, denominator: bigint): string {
  if (denominator === 0n) {
    return '0.0%'
  }
  const negative = (numerator < 0n) !== (denominator < 0n)
  const absNum = numerator < 0n ? -numerator : numerator
  const absDen = denominator < 0n ? -denominator : denominator
  const tenths = (absNum * 1000n) / absDen
  const whole = tenths / 10n
  const rem = tenths % 10n
  return `${negative ? '-' : ''}${whole.toString()}.${rem.toString()}%`
}

function formatRatioWithPercent(r: ExactRatio): string {
  return `${ratioFormat(r)} (${formatIntPercentTenths(r.num, r.den)})`
}

function formatIntegerMultipleTenths(numerator: bigint, denominator: bigint): string {
  if (denominator <= 0n) {
    return 'inf'
  }
  const tenths = (numerator * 10n) / denominator
  const whole = tenths / 10n
  const rem = tenths % 10n
  return `${whole.toString()}.${rem.toString()}x`
}

function formatDiscreteCost(cost: DiscreteCost): string {
  return isFiniteCost(cost) ? formatBigIntWithCommas(cost.value) : costFormat(cost)
}

function printBanner(title: string, subtitle: string): void {
  const inner = maxInt(BANNER_WIDTH - 2, maxInt(title.length, subtitle.length) + 2)
  console.log(`╔${'═'.repeat(inner)}╗`)
  console.log(`║ ${padRight(title, inner - 1)}║`)
  console.log(`║ ${padRight(subtitle, inner - 1)}║`)
  console.log(`╚${'═'.repeat(inner)}╝`)
}

function printSceneHeader(index: number, slug: SceneSlug, title: string, engine: string): void {
  const header = `SCENE ${index} [${slug}]  ${title}`
  const engineLine = `Engine: ${engine}`
  const inner = maxInt(BANNER_WIDTH - 2, maxInt(header.length, engineLine.length) + 2)
  console.log('')
  console.log(`┌${'─'.repeat(inner)}┐`)
  console.log(`│ ${padRight(header, inner - 1)}│`)
  console.log(`│ ${padRight(engineLine, inner - 1)}│`)
  console.log(`└${'─'.repeat(inner)}┘`)
}

function printSubhead(label: string): void {
  console.log(`\n  ▸ ${label}`)
}

function printTable(
  headers: readonly string[],
  rows: readonly (readonly string[])[],
  rightAlignCols: ReadonlySet<number> = new Set(),
): void {
  const widths: number[] = headers.map(h => h.length)
  for (const row of rows) {
    for (let i = 0; i < headers.length; i += 1) {
      const cell = row[i] ?? ''
      if (cell.length > (widths[i] ?? 0)) {
        widths[i] = cell.length
      }
    }
  }

  const top = `  ┌${widths.map(w => '─'.repeat(w + 2)).join('┬')}┐`
  const mid = `  ├${widths.map(w => '─'.repeat(w + 2)).join('┼')}┤`
  const bot = `  └${widths.map(w => '─'.repeat(w + 2)).join('┴')}┘`

  const fmtRow = (cells: readonly string[]): string =>
    `  │${cells
      .map((cell, idx) => {
        const w = widths[idx] ?? cell.length
        const aligned = rightAlignCols.has(idx) ? padLeft(cell, w) : padRight(cell, w)
        return ` ${aligned} `
      })
      .join('│')}│`

  console.log(top)
  console.log(fmtRow(headers))
  console.log(mid)
  for (const row of rows) {
    console.log(fmtRow(row))
  }
  console.log(bot)
}

function printGateBanner(index: number, slug: SceneSlug, passed: boolean, detail: string): void {
  const badge = passed ? 'PASS' : 'FAIL'
  console.log(`\n  [GATE ${index}/${slug}: ${badge}] ${detail}`)
}

// ============================================================================
// SCENE 1: Adhesive DPO Graph Rewriting, Partial-Order (W, D) & Cospans
// ============================================================================

function makeActivateStationRule(costVal = 1n): DpoRule {
  const lhs = makeTypedGraph(
    [
      { id: 'h', type: 'hub', attrs: {} },
      { id: 's', type: 'station', attrs: { state: 'raw' } },
    ],
    [{ id: 'e', type: 'wire', src: 'h', dst: 's', attrs: {} }],
  )
  const k = makeTypedGraph(
    [
      { id: 'h', type: 'hub', attrs: {} },
      { id: 's', type: 'station', attrs: {} },
    ],
    [{ id: 'e', type: 'wire', src: 'h', dst: 's', attrs: {} }],
  )
  const rhs = makeTypedGraph(
    [
      { id: 'h', type: 'hub', attrs: {} },
      { id: 's', type: 'station', attrs: { state: 'ready' } },
    ],
    [{ id: 'e', type: 'wire', src: 'h', dst: 's', attrs: {} }],
  )
  return makeDpoRule({
    name: 'activate_station',
    lhs,
    interfaceGraph: k,
    rhs,
    cost: finiteCost(costVal),
  })
}

function makeChainAdvanceRule(fromStage: bigint, toStage: bigint, name: string): DpoRule {
  const lhs = makeTypedGraph(
    [
      { id: 'h', type: 'hub', attrs: {} },
      { id: 's', type: 'station', attrs: { stage: fromStage } },
    ],
    [{ id: 'e', type: 'wire', src: 'h', dst: 's', attrs: {} }],
  )
  const k = makeTypedGraph(
    [
      { id: 'h', type: 'hub', attrs: {} },
      { id: 's', type: 'station', attrs: {} },
    ],
    [{ id: 'e', type: 'wire', src: 'h', dst: 's', attrs: {} }],
  )
  const rhs = makeTypedGraph(
    [
      { id: 'h', type: 'hub', attrs: {} },
      { id: 's', type: 'station', attrs: { stage: toStage } },
    ],
    [{ id: 'e', type: 'wire', src: 'h', dst: 's', attrs: {} }],
  )
  return makeDpoRule({
    name,
    lhs,
    interfaceGraph: k,
    rhs,
    cost: finiteCost(1n),
  })
}

function makeUnsafeDeleteStationRule(): DpoRule {
  const lhs = makeTypedGraph([{ id: 's', type: 'station', attrs: { state: 'raw' } }], [])
  const k = emptyTypedGraph()
  const rhs = emptyTypedGraph()
  return makeDpoRule({
    name: 'unsafe_delete_station',
    lhs,
    interfaceGraph: k,
    rhs,
    cost: finiteCost(1n),
  })
}

function runScene1Dpo(): SceneOutcome {
  printSceneHeader(
    1,
    'dpo',
    'Adhesive DPO Rewriting and Partial-Order Cospan Plans',
    'code/graph/dpo-and-partial-order',
  )

  // 1A. Local Church-Rosser Commutation + Dangling-Edge Gluing Guard
  const activateRule = makeActivateStationRule(1n)
  const deleteRule = makeUnsafeDeleteStationRule()
  const twoStationGraph = makeTypedGraph(
    [
      { id: 'hub', type: 'hub', attrs: {} },
      { id: 's0', type: 'station', attrs: { state: 'raw' } },
      { id: 's1', type: 'station', attrs: { state: 'raw' } },
    ],
    [
      { id: 'w0', type: 'wire', src: 'hub', dst: 's0', attrs: {} },
      { id: 'w1', type: 'wire', src: 'hub', dst: 's1', attrs: {} },
    ],
  )

  const matches = findApplicableDpoMatches(twoStationGraph, activateRule)
  const m0 = matches[0]!
  const m1 = matches[1]!
  const indep = checkParallelIndependence(twoStationGraph, activateRule, m0, activateRule, m1)
  const churchRosser = computeIndependentCompositions(
    twoStationGraph,
    activateRule,
    m0,
    activateRule,
    m1,
  )

  const deleteMatch = {
    nodeMap: new Map<string, string>([['s', 's0']]),
    edgeMap: new Map<string, string>(),
  }
  const danglingAttempt = applyDpoRule(twoStationGraph, deleteRule, deleteMatch)
  const danglingEdgeCount = !danglingAttempt.applied ? danglingAttempt.gluing.danglingEdges.length : 0
  const danglingBlocked =
    !danglingAttempt.applied && !danglingAttempt.gluing.satisfied && danglingEdgeCount > 0

  printSubhead('1A. Adhesive DPO Local Church-Rosser & Dangling-Edge Gluing Guard')
  printTable(
    ['Check', 'Observed Result', 'Status'],
    [
      [
        'Parallel independence m0 || m1',
        `shared_del=${indep.sharedDeletedNodes.length + indep.sharedDeletedEdges.length}, attr_conflicts=${indep.attributeConflicts.length}`,
        indep.independent ? 'PASS' : 'FAIL',
      ],
      [
        'Local Church-Rosser r2(r1(G)) ~= r1(r2(G))',
        `order12=${churchRosser.order12Applied}, order21=${churchRosser.order21Applied}, iso=${churchRosser.isomorphic}`,
        churchRosser.isomorphic ? 'PASS' : 'FAIL',
      ],
      [
        'Gluing guard blocks dangling wire deletion',
        `applied=${danglingAttempt.applied}, dangling_edges=${danglingEdgeCount}`,
        danglingBlocked ? 'PASS' : 'FAIL',
      ],
    ],
  )

  // 1B. Godefroid Sleep-Set (W, D) Partial-Order Compression on 4 Distinct Stations (4! = 24 interleavings)
  const fourNodes: GraphNode[] = [{ id: 'hub', type: 'hub', attrs: {} }]
  const fourEdges: GraphEdge[] = []
  for (let i = 0; i < 4; i += 1) {
    fourNodes.push({ id: `p${i}`, type: 'station', attrs: { slot: BigInt(i), state: 'raw' } })
    fourEdges.push({ id: `e${i}`, type: 'wire', src: 'hub', dst: `p${i}`, attrs: {} })
  }
  const fourStationGraph = makeTypedGraph(fourNodes, fourEdges)
  const allFourReady = (g: TypedGraph): boolean => {
    for (let i = 0; i < 4; i += 1) {
      if (g.nodes.get(`p${i}`)?.attrs.state !== 'ready') {
        return false
      }
    }
    return true
  }

  const unreducedPlan = planDpoPartialOrder({
    initialGraph: fourStationGraph,
    rules: [activateRule],
    isGoal: allFourReady,
    maxExpansions: 512n,
    enableSymmetryReduction: false,
  })
  const sleepSetPlan = planDpoPartialOrder({
    initialGraph: fourStationGraph,
    rules: [activateRule],
    isGoal: allFourReady,
    maxExpansions: 512n,
    enableSymmetryReduction: true,
  })

  const poPlan = sleepSetPlan.plan!
  const wd = computeWorkAndDepth(poPlan)
  const waves = computeParallelWaves(poPlan)
  const execWave = executePartialOrderPlan(fourStationGraph, poPlan, 'wave_parallel')
  const execLexMin = executePartialOrderPlan(fourStationGraph, poPlan, 'lexicographic_min')
  const execLexMax = executePartialOrderPlan(fourStationGraph, poPlan, 'lexicographic_max')
  const ordersIsomorphic =
    areGraphsIsomorphic(execWave.finalGraph, execLexMin.finalGraph) &&
    areGraphsIsomorphic(execWave.finalGraph, execLexMax.finalGraph)

  printSubhead('1B. Godefroid Sleep-Set Partial-Order Compression (4 Distinct Units / 4! = 24 Interleavings)')
  printTable(
    ['Planner Mode', 'Solved', 'Expansions', 'Transitions', 'Symmetry Pruned', 'Work W', 'Depth D', 'ASAP Waves'],
    [
      [
        'Unreduced BFS (no sleep sets)',
        unreducedPlan.solved ? 'yes' : 'no',
        formatBigIntWithCommas(unreducedPlan.expansions),
        formatBigIntWithCommas(unreducedPlan.transitionsApplied),
        formatBigIntWithCommas(unreducedPlan.prunedBySymmetry),
        formatDiscreteCost(unreducedPlan.totalWork),
        formatDiscreteCost(unreducedPlan.criticalPathDepth),
        String(unreducedPlan.plan !== null ? computeParallelWaves(unreducedPlan.plan).length : 0),
      ],
      [
        'Godefroid Sleep-Set DPO',
        sleepSetPlan.solved ? 'yes' : 'no',
        formatBigIntWithCommas(sleepSetPlan.expansions),
        formatBigIntWithCommas(sleepSetPlan.transitionsApplied),
        formatBigIntWithCommas(sleepSetPlan.prunedBySymmetry),
        formatDiscreteCost(wd.totalWork),
        formatDiscreteCost(wd.criticalPathDepth),
        String(waves.length),
      ],
    ],
    new Set([2, 3, 4, 5, 6, 7]),
  )
  console.log(
    `  Topological equivalence: wave_parallel ~= lex_min ~= lex_max -> ${ordersIsomorphic ? 'verified' : 'MISMATCH'}` +
      ` | parallelism W/D = ${wd.parallelismFactorNumerator.toString()}/${wd.parallelismFactorDenominator.toString()}`,
  )

  // 1C. Structured Cospan Boundary-Separated Decomposition
  const emptyB = emptyTypedGraph()
  const sepB = makeTypedGraph([{ id: 'sep', type: 'hub', attrs: {} }], [])
  const step0to1 = makeChainAdvanceRule(0n, 1n, 'stage_0_to_1')
  const step1to2 = makeChainAdvanceRule(1n, 2n, 'stage_1_to_2')

  const leftApex = makeTypedGraph(
    [
      { id: 'sep', type: 'hub', attrs: {} },
      { id: 'l0', type: 'station', attrs: { stage: 0n } },
      { id: 'l1', type: 'station', attrs: { stage: 0n } },
    ],
    [
      { id: 'el0', type: 'wire', src: 'sep', dst: 'l0', attrs: {} },
      { id: 'el1', type: 'wire', src: 'sep', dst: 'l1', attrs: {} },
    ],
  )
  const rightApex = makeTypedGraph(
    [
      { id: 'sep', type: 'hub', attrs: {} },
      { id: 'r0', type: 'station', attrs: { stage: 0n } },
      { id: 'r1', type: 'station', attrs: { stage: 0n } },
    ],
    [
      { id: 'er0', type: 'wire', src: 'sep', dst: 'r0', attrs: {} },
      { id: 'er1', type: 'wire', src: 'sep', dst: 'r1', attrs: {} },
    ],
  )

  const leftCospan: GraphCospan = {
    name: 'left_module',
    leftBoundary: emptyB,
    apex: leftApex,
    rightBoundary: sepB,
    leftMap: new Map<string, string>(),
    rightMap: new Map<string, string>([['sep', 'sep']]),
  }
  const rightCospan: GraphCospan = {
    name: 'right_module',
    leftBoundary: sepB,
    apex: rightApex,
    rightBoundary: emptyB,
    leftMap: new Map<string, string>([['sep', 'sep']]),
    rightMap: new Map<string, string>(),
  }

  const leftSpec: CospanSubproblemSpec = {
    cospan: leftCospan,
    rules: [step0to1, step1to2],
    isGoal: g => g.nodes.get('l0')?.attrs.stage === 2n && g.nodes.get('l1')?.attrs.stage === 2n,
    maxExpansions: 256n,
  }
  const rightSpec: CospanSubproblemSpec = {
    cospan: rightCospan,
    rules: [step0to1, step1to2],
    isGoal: g => g.nodes.get('r0')?.attrs.stage === 2n && g.nodes.get('r1')?.attrs.stage === 2n,
    maxExpansions: 256n,
  }

  const cospanSol = solveDecomposedCospanProblem(leftSpec, rightSpec)
  const cospanDepthParallel =
    isFiniteCost(cospanSol.combinedWork) &&
    isFiniteCost(cospanSol.combinedDepth) &&
    cospanSol.combinedDepth.value < cospanSol.combinedWork.value &&
    costEq(cospanSol.combinedDepth, finiteCost(2n)) &&
    costEq(cospanSol.combinedWork, finiteCost(8n))

  printSubhead('1C. Structured Cospan Boundary-Separated Decomposition (L +_sep R)')
  printTable(
    ['Component', 'Solved', 'Expansions', 'Work W', 'Depth D', 'Glued Match'],
    [
      [
        'Left subproblem (l0, l1: 0->2)',
        cospanSol.leftResult.solved ? 'yes' : 'no',
        formatBigIntWithCommas(cospanSol.leftResult.expansions),
        formatDiscreteCost(cospanSol.leftResult.totalWork),
        formatDiscreteCost(cospanSol.leftResult.criticalPathDepth),
        'separator preserved',
      ],
      [
        'Right subproblem (r0, r1: 0->2)',
        cospanSol.rightResult.solved ? 'yes' : 'no',
        formatBigIntWithCommas(cospanSol.rightResult.expansions),
        formatDiscreteCost(cospanSol.rightResult.totalWork),
        formatDiscreteCost(cospanSol.rightResult.criticalPathDepth),
        'separator preserved',
      ],
      [
        'Glued cospan L +_sep R',
        cospanSol.solved ? 'yes' : 'no',
        formatBigIntWithCommas(cospanSol.leftResult.expansions + cospanSol.rightResult.expansions),
        formatDiscreteCost(cospanSol.combinedWork),
        formatDiscreteCost(cospanSol.combinedDepth),
        cospanSol.executionMatchesGluedFinal ? 'exact iso' : 'MISMATCH',
      ],
    ],
    new Set([2, 3, 4]),
  )

  const passed =
    indep.independent &&
    churchRosser.isomorphic &&
    danglingBlocked &&
    unreducedPlan.solved &&
    sleepSetPlan.solved &&
    sleepSetPlan.prunedBySymmetry > 0n &&
    sleepSetPlan.transitionsApplied < unreducedPlan.transitionsApplied &&
    waves.length === 1 &&
    ordersIsomorphic &&
    cospanSol.solved &&
    cospanSol.executionMatchesGluedFinal &&
    cospanDepthParallel

  const headlineMetric = `transitions ${unreducedPlan.transitionsApplied.toString()}->${sleepSetPlan.transitionsApplied.toString()} (pruned ${sleepSetPlan.prunedBySymmetry.toString()}), cospan W=${formatDiscreteCost(cospanSol.combinedWork)}/D=${formatDiscreteCost(cospanSol.combinedDepth)}`
  const gateSummary = 'Church-Rosser iso, dangling guard, sleep-set reduction, cospan W/D lift'
  printGateBanner(1, 'dpo', passed, headlineMetric)
  return {
    index: 1,
    slug: 'dpo',
    title: 'Adhesive DPO and Partial-Order Cospans',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 2: Sparse SE(2) Perception, Active Minimax Ranked PSR, Atlas & Analogy
// ============================================================================

function makeBlankGrid(height: number, width: number): bigint[][] {
  return Array.from({ length: height }, () => Array.from({ length: width }, () => 0n))
}

function stampCells(
  grid: bigint[][],
  cells: readonly (readonly [number, number])[],
  value: bigint,
): void {
  for (const [r, c] of cells) {
    const row = grid[r]
    if (row !== undefined && c >= 0 && c < row.length) {
      row[c] = value
    }
  }
}

function buildPerceptionStream(): readonly FrameObservationStep[] {
  const landmark: readonly (readonly [number, number])[] = [
    [1, 1],
    [1, 2],
    [2, 1],
    [2, 2],
  ]
  const agentL0: readonly (readonly [number, number])[] = [
    [5, 1],
    [6, 1],
    [6, 2],
  ]
  const agentL1: readonly (readonly [number, number])[] = [
    [5, 2],
    [6, 2],
    [6, 3],
  ]
  const agentL2Rot90: readonly (readonly [number, number])[] = [
    [5, 3],
    [5, 2],
    [6, 2],
  ]
  const agentL3: readonly (readonly [number, number])[] = [
    [5, 4],
    [5, 3],
    [6, 3],
  ]

  const specs: readonly {
    readonly action?: string
    readonly agent: readonly (readonly [number, number])[]
    readonly driftCol: number
  }[] = [
    { agent: agentL0, driftCol: 2 },
    { action: 'wait', agent: agentL0, driftCol: 3 },
    { action: 'move_east', agent: agentL1, driftCol: 4 },
    { action: 'rotate_cw', agent: agentL2Rot90, driftCol: 5 },
    { action: 'move_east', agent: agentL3, driftCol: 6 },
  ]

  const steps: FrameObservationStep[] = []
  for (const spec of specs) {
    const g = makeBlankGrid(10, 10)
    stampCells(g, landmark, 1n)
    stampCells(g, spec.agent, 2n)
    stampCells(
      g,
      [
        [8, spec.driftCol],
        [8, spec.driftCol + 1],
        [8, spec.driftCol + 2],
      ],
      3n,
    )
    const frozenFrame: DiscreteGridFrame = Object.freeze(g.map(r => Object.freeze(r)))
    steps.push(
      spec.action !== undefined
        ? { frame: frozenFrame, actionTakenBefore: spec.action }
        : { frame: frozenFrame },
    )
  }
  return Object.freeze(steps)
}

function runScene2Psr(): SceneOutcome {
  printSceneHeader(
    2,
    'psr',
    'Active Minimax Ranked PSR and 4-Chart Representational Atlas',
    'code/model/ranked-psr-and-atlas',
  )

  // 2A. Sparse Change-Event SE(2) Persistent Object Discovery
  const stream = buildPerceptionStream()
  const perception = discoverPersistentObjects(stream, {
    backgroundValue: 0n,
    waitAction: 'wait',
    allowReflections: false,
  })
  const agentTrack = perception.objects.find(o => o.motionKind === 'agent_controlled')

  printSubhead('2A. Sparse Change-Event SE(2) Persistent Object Discovery (wait != id)')
  printTable(
    ['Metric', 'Observed Value'],
    [
      ['Grid cells scanned across diffs', formatBigIntWithCommas(perception.totalGridCellsScanned)],
      [
        'Sparse change events retained',
        `${formatBigIntWithCommas(perception.totalChangeEvents)} (${formatRatioWithPercent(perception.sparseEventCompressionRatio)})`,
      ],
      [
        'Classified persistent tracks',
        `total=${perception.objects.length}, agent=${perception.agentControlledIds.length}, exogenous_drift=${perception.exogenousDriftIds.length}, landmark=${perception.staticLandmarkIds.length}`,
      ],
      [
        'SE(2) rotation events & wait!=id proof',
        `rotations=${(agentTrack?.rotationEventsObserved ?? 0n).toString()}, wait_eq_id_refuted=${perception.waitEqualsIdRefuted}`,
      ],
    ],
  )

  // 2B. Active Minimax Ranked PSR surviving 1-bit sensor glitch vs Naive Collapse & Passive Sweep
  type LockAct = 'a' | 'b' | 'c'
  const lockActions: readonly LockAct[] = ['a', 'b', 'c']
  const secret: readonly LockAct[] = ['b', 'c', 'a']
  const expectedHypId = 'lock_bca'
  const lockHyps = buildCombinationLockHypothesisSpace(lockActions, 3)
  const learner = new ActiveRankedPsrLearner(lockHyps, lockActions)

  const naiveStrictWorld = new OpaqueHiddenCombinationLockWorld({
    actions: lockActions,
    secretSequence: secret,
    glitchStepIndices: [2n],
  })
  const naiveStrictReport = learner.runActiveMinimaxIdentification(naiveStrictWorld, {
    mode: 'episodic_reset',
    maxProbeLength: 3,
    maxRounds: 40n,
    sensorFaultRank: INF_COST,
    separationMargin: 2n,
  })

  const passiveWorld = new OpaqueHiddenCombinationLockWorld({
    actions: lockActions,
    secretSequence: secret,
    glitchStepIndices: [2n],
  })
  const passiveReport = learner.runPassiveSweepIdentification(passiveWorld, {
    mode: 'episodic_reset',
    maxProbeLength: 3,
    maxRounds: 40n,
    sensorFaultRank: finiteCost(1n),
    separationMargin: 2n,
  })

  const activeWorld = new OpaqueHiddenCombinationLockWorld({
    actions: lockActions,
    secretSequence: secret,
    glitchStepIndices: [2n],
  })
  const activeReport = learner.runActiveMinimaxIdentification(activeWorld, {
    mode: 'episodic_reset',
    maxProbeLength: 3,
    maxRounds: 40n,
    sensorFaultRank: finiteCost(1n),
    separationMargin: 2n,
  })

  // Spohn Glitch vs Structural Contradiction Guard direct demonstration
  const guard = new GlitchOrContradictionGuard({ repeatThreshold: 2n, glitchRankStep: 1n })
  const dGlitch = guard.observeOutcome({
    tick: 1n,
    contextKey: 'lock_stage_1',
    action: 'b',
    expectedObsKey: 'click',
    observedObsKey: 'clunk',
  })
  const dReprobeConfirm = guard.observeOutcome({
    tick: 2n,
    contextKey: 'lock_stage_1',
    action: 'b',
    expectedObsKey: 'click',
    observedObsKey: 'click',
    isActiveReprobe: true,
  })
  const dStructural = guard.observeOutcome({
    tick: 3n,
    contextKey: 'lock_stage_2',
    action: 'c',
    expectedObsKey: 'click',
    observedObsKey: 'clunk',
    isActiveReprobe: true,
  })

  printSubhead('2B. Active Minimax Ranked PSR under 1-Bit Glitch (27 Hypotheses, Glitch at Step 2)')
  printTable(
    ['Strategy', 'Identified', 'Winner', 'Probes', 'World Steps', 'Glitches Survived', 'Collapsed'],
    [
      [
        'Naive strict (fault=INF)',
        naiveStrictReport.identified ? 'yes' : 'NO',
        naiveStrictReport.identifiedHypothesisId ?? 'NONE',
        formatBigIntWithCommas(naiveStrictReport.probesExecuted),
        formatBigIntWithCommas(naiveStrictReport.totalWorldSteps),
        formatBigIntWithCommas(naiveStrictReport.survivedSensorGlitches),
        naiveStrictReport.collapsedToEmpty ? 'EMPTY' : 'no',
      ],
      [
        'Passive sweep (Spohn r=1)',
        passiveReport.identified ? 'yes' : 'no',
        passiveReport.identifiedHypothesisId ?? 'NONE',
        formatBigIntWithCommas(passiveReport.probesExecuted),
        formatBigIntWithCommas(passiveReport.totalWorldSteps),
        formatBigIntWithCommas(passiveReport.survivedSensorGlitches),
        passiveReport.collapsedToEmpty ? 'EMPTY' : 'no',
      ],
      [
        'Active minimax (Spohn r=1)',
        activeReport.identified ? 'yes' : 'no',
        activeReport.identifiedHypothesisId ?? 'NONE',
        formatBigIntWithCommas(activeReport.probesExecuted),
        formatBigIntWithCommas(activeReport.totalWorldSteps),
        formatBigIntWithCommas(activeReport.survivedSensorGlitches),
        activeReport.collapsedToEmpty ? 'EMPTY' : 'no',
      ],
    ],
    new Set([3, 4, 5]),
  )
  console.log(
    `  Glitch guard verdicts: 1-tick=${dGlitch.verdict}, reprobe=${dReprobeConfirm.verdict}, reproduced=${dStructural.verdict} (split=${dStructural.triggerOntologySplit})`,
  )

  // 2C. Dynamic 4-Chart Representational Atlas
  const ringReport = new RepresentationalAtlas(createSymmetricRingPuzzleProblem(12)).solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 32n,
    maxExpansions: 1024n,
  })
  const dihedralReport = new RepresentationalAtlas(
    createDihedralGridNavigationProblem(5),
  ).solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 40n,
    maxExpansions: 1024n,
  })
  const routingReport = new RepresentationalAtlas(
    createRelationalTokenSwapProblem(5),
  ).solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 48n,
    maxExpansions: 1024n,
  })
  const parityReport = new RepresentationalAtlas(
    createParityInvariantProblem(),
  ).solveWithAdaptiveAtlas({
    initialChart: 'grid_factored',
    stallExpansionLimit: 32n,
    maxExpansions: 1024n,
  })

  printSubhead('2C. Dynamic 4-Chart Representational Atlas (Stall-Triggered Chart Switching)')
  printTable(
    ['Problem', 'Chart Switch', 'Init Exp', 'Win Exp', 'C_total', 'Outcome', 'Ground Verified'],
    [
      [
        'C_12 Symmetric Ring (288 st)',
        `${ringReport.initialChart} -> ${ringReport.selectedChart}`,
        formatBigIntWithCommas(ringReport.initialAttempt.statesExpanded),
        formatBigIntWithCommas(ringReport.winningAttempt.statesExpanded),
        formatBigIntWithCommas(ringReport.winningAttempt.totalCost),
        `SOLVED (${ringReport.plan.length} steps)`,
        ringReport.verifiedOnGround ? 'yes' : 'NO',
      ],
      [
        'D_4 Dihedral Grid (242 st)',
        `${dihedralReport.initialChart} -> ${dihedralReport.selectedChart}`,
        formatBigIntWithCommas(dihedralReport.initialAttempt.statesExpanded),
        formatBigIntWithCommas(dihedralReport.winningAttempt.statesExpanded),
        formatBigIntWithCommas(dihedralReport.winningAttempt.totalCost),
        `SOLVED (${dihedralReport.plan.length} steps)`,
        dihedralReport.verifiedOnGround ? 'yes' : 'NO',
      ],
      [
        '5-Carrier Routing (1,024 st)',
        `${routingReport.initialChart} -> ${routingReport.selectedChart}`,
        formatBigIntWithCommas(routingReport.initialAttempt.statesExpanded),
        formatBigIntWithCommas(routingReport.winningAttempt.statesExpanded),
        formatBigIntWithCommas(routingReport.winningAttempt.totalCost),
        `SOLVED (${routingReport.plan.length} steps)`,
        routingReport.verifiedOnGround ? 'yes' : 'NO',
      ],
      [
        'Parity Conservation Lattice',
        `${parityReport.initialChart} -> ${parityReport.selectedChart}`,
        formatBigIntWithCommas(parityReport.initialAttempt.statesExpanded),
        formatBigIntWithCommas(parityReport.winningAttempt.statesExpanded),
        formatBigIntWithCommas(parityReport.winningAttempt.totalCost),
        parityReport.provedUnreachable ? 'PROVED UNREACHABLE' : 'unresolved',
        parityReport.verifiedOnGround ? 'yes' : 'NO',
      ],
    ],
    new Set([2, 3, 4]),
  )

  const routingRelAlt = routingReport.evaluatedAlternatives.find(
    a => a.chartId === 'relational_graph',
  )
  const routingRelSummary =
    routingRelAlt !== undefined
      ? ` (1-WL relational_graph: ${routingRelAlt.statesExpanded.toString()} exp, C_total=${formatBigIntWithCommas(routingRelAlt.totalCost)})`
      : ''
  console.log(`  Routing chart trade-off: argmin C_total picked ${routingReport.selectedChart}${routingRelSummary}`)

  // 2D. Label-Blind Cross-Domain Structural Analogy
  const { circuitDomain, chemistryDomain, circuitPlan } = createCrossDomainAnalogyPair()
  const analogy = discoverAtlasAnalogy(circuitDomain, chemistryDomain, circuitPlan)

  printSubhead('2D. Label-Blind Cross-Domain Analogy (Boolean Circuit -> Chemical Vessels)')
  console.log(
    `  Source plan: [${circuitPlan.join(' -> ')}]  ==>  Transferred plan: [${analogy.transferredPlan.join(' -> ')}]`,
  )
  console.log(
    `  Isomorphism verified: ${analogy.isomorphismVerified} | Target plan verified: ${analogy.transferredPlanVerifiedOnTarget}` +
      ` | Target re-search expansions: ${analogy.targetReSearchExpansions.toString()}`,
  )

  const passed =
    perception.agentControlledIds.length === 1 &&
    perception.exogenousDriftIds.length === 1 &&
    perception.staticLandmarkIds.length === 1 &&
    perception.waitEqualsIdRefuted &&
    (agentTrack?.rotationEventsObserved ?? 0n) >= 1n &&
    naiveStrictReport.collapsedToEmpty &&
    !naiveStrictReport.identified &&
    activeReport.identified &&
    activeReport.identifiedHypothesisId === expectedHypId &&
    !activeReport.collapsedToEmpty &&
    activeReport.survivedSensorGlitches >= 1n &&
    activeReport.totalWorldSteps < passiveReport.totalWorldSteps &&
    dGlitch.verdict === 'spohn_glitch_absorbed' &&
    dStructural.triggerOntologySplit &&
    ringReport.verifiedOnGround &&
    ringReport.selectedChart === 'symmetry_orbit' &&
    dihedralReport.verifiedOnGround &&
    dihedralReport.selectedChart === 'symmetry_orbit' &&
    routingReport.verifiedOnGround &&
    routingReport.switchTriggered &&
    routingReport.selectedChart !== 'grid_factored' &&
    (routingRelAlt?.verifiedOnGround ?? false) &&
    parityReport.verifiedOnGround &&
    parityReport.provedUnreachable &&
    parityReport.selectedChart === 'algebraic_rewrite' &&
    analogy.found &&
    analogy.isomorphismVerified &&
    analogy.transferredPlanVerifiedOnTarget &&
    analogy.targetReSearchExpansions === 0n

  const headlineMetric = `PSR ${activeReport.totalWorldSteps.toString()} vs ${passiveReport.totalWorldSteps.toString()} passive steps (naive collapsed), 4/4 atlas charts, 0-expansion analogy`
  const gateSummary = 'SE(2) drift, glitch-safe minimax PSR, 4-chart Atlas, 0-search analogy'
  printGateBanner(2, 'psr', passed, headlineMetric)
  return {
    index: 2,
    slug: 'psr',
    title: 'Ranked PSR and 4-Chart Atlas',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 3: 1-Lipschitz Tropical Max-Plus RRTN, Scale Transfer & Program Repair
// ============================================================================

function makeBarrierWalls(width: bigint, height: bigint): readonly GridPosition[] {
  const walls: GridPosition[] = []
  const midX = width / 2n
  for (let y = 0n; y < height - 2n; y += 1n) {
    walls.push({ x: midX, y })
  }
  return Object.freeze(walls)
}

function runScene3Tropical(): SceneOutcome {
  printSceneHeader(
    3,
    'tropical',
    '1-Lipschitz Tropical Max-Plus RRTN and Program Graph Repair',
    'code/guide/tropical-rrtn-and-repair',
  )

  // 3A. Exact 1-Lipschitz Non-Expansiveness & Constant B_dl Across Adaptive Depth
  const bfWeights = createBellmanFordTropicalRrtnWeights(4, 2, 100_000n)
  const bfRrtn = new TropicalRrtn(bfWeights)
  const dlReport = rrtnDescriptionLengthReport(bfWeights)

  const workspace6: RelationalWorkspaceGraph = {
    nodes: [
      { id: 'n0', role: 'state', features: [0n, 10n, 20n, 30n] },
      { id: 'n1', role: 'state', features: [50n, 40n, 30n, 20n] },
      { id: 'n2', role: 'state', features: [90n, 80n, 70n, 60n] },
      { id: 'n3', role: 'state', features: [120n, 100n, 80n, 40n] },
      { id: 'n4', role: 'state', features: [150n, 130n, 110n, 90n] },
      { id: 'goal', role: 'goal', features: [200n, 180n, 160n, 140n] },
    ],
    edges: [
      { src: 0, dst: 1, edgeType: 0, weight: 3n },
      { src: 1, dst: 2, edgeType: 0, weight: 4n },
      { src: 2, dst: 3, edgeType: 1, weight: 2n },
      { src: 3, dst: 4, edgeType: 1, weight: 5n },
      { src: 4, dst: 5, edgeType: 0, weight: 3n },
      { src: 0, dst: 3, edgeType: 1, weight: 12n },
    ],
    goalNodeIndex: 5,
  }

  const fwdAdaptive = bfRrtn.forwardAdaptive(workspace6, 12)
  const perturbations: (readonly (readonly bigint[])[])[] = [
    workspace6.nodes.map((n, idx) => n.features.map(v => v + (idx % 2 === 0 ? 5n : -3n))),
    workspace6.nodes.map((n, idx) => n.features.map((v, k) => v + BigInt(((idx + k) % 7) - 3))),
    workspace6.nodes.map(n => n.features.map(v => v + 11n)),
  ]
  const lipschitz = verifyExactOneLipschitz(bfRrtn, workspace6, perturbations, 10)

  printSubhead('3A. 1-Lipschitz Tropical Max-Plus / Min-Plus RRTN & Constant B_dl')
  printTable(
    ['Check', 'Observed Value', 'Status'],
    [
      [
        'Adaptive-depth fixed point convergence',
        `steps=${fwdAdaptive.stepsExecuted}/12, halted_fixed_point=${fwdAdaptive.haltedFixedPoint}`,
        fwdAdaptive.haltedFixedPoint ? 'PASS' : 'FAIL',
      ],
      [
        'Exact 1-Lipschitz ||F^T(H) - F^T(H\')||_inf <= ||H - H\'||_inf',
        `pairs=${lipschitz.pairsTested}, max_in=${lipschitz.worstInputDistance.toString()}, max_out=${lipschitz.worstOutputDistance.toString()}, violations=${lipschitz.violations}`,
        lipschitz.passed ? 'PASS' : 'FAIL',
      ],
      [
        'Graph-size-independent weight B_dl',
        `${formatBigIntWithCommas(dlReport.totalBits)} bits (${dlReport.activeParameterCount.toString()} active / ${dlReport.parameterCount.toString()} params)`,
        'CONSTANT',
      ],
    ],
  )

  // 3B. Hindsight Training on Small Grids (6x6..8x8) -> Zero-Shot Transfer to Unseen 24x24 Grid
  const trainGrids = [
    createDeterministicGridProblem({
      id: 'train_6x6',
      width: 6n,
      height: 6n,
      walls: makeBarrierWalls(6n, 6n),
      start: { x: 0n, y: 0n },
      goal: { x: 5n, y: 1n },
    }),
    createDeterministicGridProblem({
      id: 'train_7x7',
      width: 7n,
      height: 7n,
      walls: makeBarrierWalls(7n, 7n),
      start: { x: 1n, y: 0n },
      goal: { x: 6n, y: 2n },
    }),
    createDeterministicGridProblem({
      id: 'train_8x8',
      width: 8n,
      height: 8n,
      walls: makeBarrierWalls(8n, 8n),
      start: { x: 0n, y: 1n },
      goal: { x: 7n, y: 0n },
    }),
  ]

  const hindsight = extractHindsightDataset(trainGrids)
  const initWeights = createDefaultTropicalRrtnWeights({
    dim: 2,
    numEdgeTypes: 4,
    distChannels: 4,
    distScaleDen: 1n,
  })
  const trainReport = trainTropicalRrtnDeterministic(initWeights, hindsight, {
    epochs: 6,
    actionMargin: 1n,
    maxWeightMagnitude: 8n,
  })
  const trainedRrtn = new TropicalRrtn(trainReport.weights)

  // Completely unseen 24x24 grid (16x larger state space than training grids)
  const unseenLargeGrid = createDeterministicGridProblem({
    id: 'unseen_24x24_transfer',
    width: 24n,
    height: 24n,
    walls: [
      { x: 8n, y: 4n },
      { x: 8n, y: 5n },
      { x: 8n, y: 6n },
      { x: 16n, y: 15n },
      { x: 16n, y: 16n },
      { x: 16n, y: 17n },
    ],
    start: { x: 1n, y: 1n },
    goal: { x: 22n, y: 21n },
    maxExpansions: 4_096n,
  })

  const bfsLarge = uninformedBfsSearch(unseenLargeGrid)
  const rrtnLarge = rrtnGuidedAStar(unseenLargeGrid, trainedRrtn, 1n)
  const solutionCheck = verifyGuidedSearchSolution(unseenLargeGrid, rrtnLarge)
  const pathPairs: { readonly state: GridPosition; readonly trueDist: bigint }[] = []
  const pathLen = rrtnLarge.actions.length
  for (let i = 0; i < rrtnLarge.states.length; i += 1) {
    const st = rrtnLarge.states[i]
    if (st !== undefined) {
      pathPairs.push({ state: st, trueDist: BigInt(pathLen - i) })
    }
  }
  const admissibility = auditRrtnAdmissibility(unseenLargeGrid, trainedRrtn, pathPairs)
  const optimalMatch = costEq(bfsLarge.totalCost, rrtnLarge.totalCost)

  printSubhead('3B. Hindsight Trajectory Learning (6x6..8x8) -> Zero-Shot Transfer to Unseen 24x24 Grid')
  console.log(
    `  Hindsight tuples: ${hindsight.tuples.length} from ${hindsight.sourceTrajectories} small trajectories` +
      ` | Dist updates: ${trainReport.distUpdatesAccepted}` +
      ` | Action mistakes: ${trainReport.actionRankingMistakesInitial} -> ${trainReport.actionRankingMistakesFinal}` +
      ` | Constant B_dl: ${trainReport.descriptionBits.toString()} bits`,
  )
  printTable(
    ['Solver on Unseen 24x24 Grid', 'Status', 'Path Cost', 'Expansions', 'Speedup', 'Admissible'],
    [
      [
        'Uninformed BFS / Uniform-Cost',
        bfsLarge.status,
        formatDiscreteCost(bfsLarge.totalCost),
        formatBigIntWithCommas(bfsLarge.expansions),
        '1.0x',
        'exact',
      ],
      [
        'Trained Tropical RRTN A* (zero-shot)',
        rrtnLarge.status,
        formatDiscreteCost(rrtnLarge.totalCost),
        formatBigIntWithCommas(rrtnLarge.expansions),
        formatIntegerMultipleTenths(bfsLarge.expansions, rrtnLarge.expansions),
        admissibility.admissible ? `yes (0/${admissibility.statesChecked} viol)` : 'NO',
      ],
    ],
    new Set([2, 3, 4]),
  )

  // 3C. ProgramGraphRepairer repairing a 3-bug DAG vs Equal-Budget Brute-Force Exhaustion
  // Target specification: f(x, y) = (x * 3) + (y - 2)
  // Buggy DAG has 3 simultaneous defects:
  //   Bug 1: node 2 constValue is 4n instead of 3n
  //   Bug 2: node 3 op is 'add' instead of 'mul'
  //   Bug 3: node 6 op is 'sub' instead of 'add'
  const buggyProgram: RepairableProgram = {
    id: 'buggy_3_defect_dag',
    nodes: [
      { id: 'in_x', op: 'input', arg0: 0, arg1: -1, constValue: 0n },
      { id: 'in_y', op: 'input', arg0: 1, arg1: -1, constValue: 0n },
      { id: 'c_k', op: 'const', arg0: -1, arg1: -1, constValue: 4n },
      { id: 'term_x', op: 'add', arg0: 0, arg1: 2, constValue: 0n },
      { id: 'c_two', op: 'const', arg0: -1, arg1: -1, constValue: 2n },
      { id: 'term_y', op: 'sub', arg0: 1, arg1: 4, constValue: 0n },
      { id: 'out', op: 'sub', arg0: 3, arg1: 5, constValue: 0n },
    ],
    outputNodeIndex: 6,
  }

  const testCases: readonly ProgramTestCase[] = [
    { id: 'tc0', inputs: [1n, 5n], expectedOutput: 6n },
    { id: 'tc1', inputs: [2n, 4n], expectedOutput: 8n },
    { id: 'tc2', inputs: [4n, 7n], expectedOutput: 17n },
    { id: 'tc3', inputs: [0n, 10n], expectedOutput: 8n },
    { id: 'tc4', inputs: [5n, 2n], expectedOutput: 15n },
  ]

  const evalBudget = 800n
  const initResidual = evaluateProgramResidual(buggyProgram, testCases)
  const repairer = new ProgramGraphRepairer()
  const repairResult = repairer.repair(buggyProgram, testCases, {
    maxProgramEvaluations: evalBudget,
    maxEditDepth: 4,
    includeInsertDelete: false,
    includeWrapLoop: false,
  })

  const bruteForce = bruteForceProgramSearch(
    2,
    buggyProgram.nodes.length,
    ['add', 'sub', 'mul', 'div_floor', 'min', 'max'],
    [0n, 1n, 2n, 3n, 4n],
    testCases,
    evalBudget,
  )

  printSubhead('3C. Iterative ProgramGraphRepairer (3-Bug DAG) vs Equal-Budget Brute-Force Enumeration')
  printTable(
    [`Method (Budget = ${evalBudget.toString()} Program Evals)`, 'Status', 'Passed Cases', 'Programs Eval', 'Edits / Space'],
    [
      [
        'Initial buggy DAG (3 injected bugs)',
        'unrepaired',
        `${initResidual.passedCases}/${initResidual.totalCases}`,
        '1',
        `abs_err=${formatBigIntWithCommas(initResidual.totalAbsError)}`,
      ],
      [
        'Brute-force DAG enumeration',
        bruteForce.solved ? 'solved' : 'BUDGET EXHAUSTED',
        bruteForce.solved ? `${testCases.length}/${testCases.length}` : `0/${testCases.length}`,
        formatBigIntWithCommas(bruteForce.programsEvaluated),
        `space~${formatBigIntWithCommas(bruteForce.estimatedSearchSpaceSize)}`,
      ],
      [
        'Tropical RRTN ProgramGraphRepairer',
        repairResult.status.toUpperCase(),
        `${repairResult.finalResidual.passedCases}/${repairResult.finalResidual.totalCases}`,
        formatBigIntWithCommas(repairResult.programsEvaluated),
        `${repairResult.appliedEdits.length} edits applied`,
      ],
    ],
    new Set([2, 3]),
  )

  const passed =
    fwdAdaptive.haltedFixedPoint &&
    lipschitz.passed &&
    lipschitz.violations === 0 &&
    bfsLarge.status === 'solved' &&
    rrtnLarge.status === 'solved' &&
    solutionCheck.valid &&
    optimalMatch &&
    admissibility.admissible &&
    rrtnLarge.expansions < bfsLarge.expansions &&
    repairResult.status === 'repaired' &&
    repairResult.finalResidual.allPassed &&
    !bruteForce.solved

  const headlineMetric = `1-Lip 0 viol, 24x24 transfer ${bfsLarge.expansions.toString()}->${rrtnLarge.expansions.toString()} exp (${formatIntegerMultipleTenths(bfsLarge.expansions, rrtnLarge.expansions)}), 3-bug repair in ${repairResult.programsEvaluated.toString()} evals`
  const gateSummary = '1-Lipschitz, optimal 24x24 zero-shot transfer, 3-bug DAG repair vs brute force'
  printGateBanner(3, 'tropical', passed, headlineMetric)
  return {
    index: 3,
    slug: 'tropical',
    title: 'Tropical RRTN and Program Repair',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 4: 5-Domain Compounding Self-Improvement (G0 -> G3) & do-Ablations
// ============================================================================

function runScene4Evolve(): SceneOutcome {
  printSceneHeader(
    4,
    'evolve',
    '5-Domain Compounding Self-Improvement (G0 -> G3) & Equal-Budget do-Ablations',
    'code/evolve/self-improving-engine',
  )

  const report = runFiveDomainCompoundingBenchmark()
  const g0 = report.generations[0]!
  const g3 = report.generations[report.generations.length - 1]!

  printSubhead('4A. Sealed Split Isolation & Generation Trajectory (G0 -> G1 -> G2 -> G3)')
  console.log(
    `  Disjointness audit: valid=${report.disjointness.valid} ` +
      `(train=${report.disjointness.trainCount}, val=${report.disjointness.valCount}, eval=${report.disjointness.evalCount}, overlaps=0)` +
      ` | F_eval reads during training: ${report.evalReadCountDuringTraining.toString()}`,
  )
  printTable(
    ['Gen', 'Promoted', 'F_eval Solved', 'F_eval Steps', 'Lib Size', 'Stacked', 'Stitch Saved', 'RevCurr', 'Kraft'],
    report.generations.map(gen => [
      `G${gen.generation}`,
      gen.promoted ? 'yes' : 'no',
      `${gen.evalSnapshot.solvedCount}/${gen.evalSnapshot.totalCount}`,
      formatBigIntWithCommas(gen.evalSnapshot.totalSteps),
      String(gen.librarySize),
      `${gen.stackedAbstractionsCount} (d=${gen.maxAbstractionStackDepth})`,
      `${formatBigIntWithCommas(gen.stitchDlSaved)} b`,
      String(gen.reverseCurriculumRescues),
      gen.kraftValid ? 'ok' : 'FAIL',
    ]),
    new Set([2, 3, 4, 6, 7]),
  )
  console.log(
    `  Shared-task C_solve drop (G0 -> G3 across ${report.sharedTasksSolvedInG0AndG3} tasks): ` +
      `${formatBigIntWithCommas(report.sharedCsolveG0)} -> ${formatBigIntWithCommas(report.sharedCsolveG3)} steps` +
      ` | Bloat candidate rejected by Ladder: ${!report.bloatRejectionDecision.promoted}`,
  )

  printSubhead('4B. Equal-Budget Causal do-Ablations on Sealed F_eval')
  printTable(
    ['Configuration', 'F_eval Solved', 'Delta vs G3', 'Total Steps', 'Strictly Worse'],
    report.ablations.map(ab => [
      ab.name,
      `${ab.snapshot.solvedCount}/${ab.snapshot.totalCount}`,
      ab.solvedDeltaVsFull === 0 ? '0' : `${ab.solvedDeltaVsFull}`,
      formatBigIntWithCommas(ab.snapshot.totalSteps),
      ab.name === 'full_g3' ? 'baseline' : ab.strictlyWorseThanFull ? 'YES (causal +)' : 'NO',
    ]),
    new Set([1, 2, 3]),
  )

  printSubhead('4C. Empowerment and Open Games and Kraft Library Merge')
  printTable(
    ['Subsystem', 'Live Metric', 'Gate'],
    [
      [
        'Deterministic Empowerment',
        `hub=${report.empowermentCheck.hubReachable.toString()} > corridor=${report.empowermentCheck.corridorReachable.toString()} > dead_end=${report.empowermentCheck.deadEndReachable.toString()}`,
        report.empowermentCheck.hubStrictlyBeatsDeadEnd ? 'PASS' : 'FAIL',
      ],
      [
        'Compositional Open Games',
        `seq_eq=${report.openGamesCheck.sequentialEquilibriumKeys.length}, par_eq=${report.openGamesCheck.parallelEquilibriumCount}, matching_pennies_pure=${report.openGamesCheck.matchingPenniesPureEquilibria}`,
        report.openGamesCheck.sequentialEquilibriumKeys.length >= 1 &&
        report.openGamesCheck.matchingPenniesPureEquilibria === 0
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'Kraft .link Library Merge',
        `in=${report.linkLibraryMergeCheck.inputCountA}+${report.linkLibraryMergeCheck.inputCountB}, dedup=${report.linkLibraryMergeCheck.deduplicatedCount}, final=${report.linkLibraryMergeCheck.finalCount}, kraft=${report.linkLibraryMergeCheck.kraftValid}`,
        report.linkLibraryMergeCheck.kraftValid ? 'PASS' : 'FAIL',
      ],
      [
        '7-Domain Typed Pure-Data IR',
        `domains_verified=${report.sevenDomainIrTypesVerified}/7 (L_P..L_G)`,
        report.sevenDomainIrTypesVerified === 7 ? 'PASS' : 'FAIL',
      ],
    ],
  )

  const passed =
    report.disjointness.valid &&
    report.evalReadCountDuringTraining === 0n &&
    g3.evalSnapshot.solvedCount > g0.evalSnapshot.solvedCount &&
    !report.bloatRejectionDecision.promoted &&
    report.csolveDroppedOnShared &&
    report.allFourEnginesCausallyPositive &&
    report.empowermentCheck.hubStrictlyBeatsDeadEnd &&
    report.openGamesCheck.sequentialEquilibriumKeys.length >= 1 &&
    report.openGamesCheck.matchingPenniesPureEquilibria === 0 &&
    report.linkLibraryMergeCheck.kraftValid &&
    report.sevenDomainIrTypesVerified === 7

  const headlineMetric = `F_eval ${g0.evalSnapshot.solvedCount}/${g0.evalSnapshot.totalCount} -> ${g3.evalSnapshot.solvedCount}/${g3.evalSnapshot.totalCount}, 4/4 do-ablations causal +, 0 eval leaks`
  const gateSummary = 'Disjoint splits, G0->G3 compounding, bloat rejection, 4/4 causal ablations'
  printGateBanner(4, 'evolve', passed, headlineMetric)
  return {
    index: 4,
    slug: 'evolve',
    title: '5-Domain Compounding Self-Improvement',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 5: Self-Hosting 19-Opcode Pure-Data Bytecode VM & Reflective Rewrites
// ============================================================================

function runScene5Vm(): SceneOutcome {
  printSceneHeader(
    5,
    'vm',
    'Self-Hosting 19-Opcode Pure-Data Bytecode VM & Reflective Rewriting Tower',
    'code/vm/self-hosting-vm',
  )

  const report = runReflectiveSelfImprovementLoop()
  const finalValid = validateVmProgram(report.finalProgram, report.budget.maxDescriptionBits)

  printSubhead('5A. Pure-Data VM ISA & Budget Contract')
  console.log(
    `  ISA: ${VM_OPCODES.length} opcodes, ${VM_SYSCALLS.length} syscalls, ${NUM_VM_REGISTERS} registers` +
      ` | Budget: B_instr=${formatBigIntWithCommas(report.budget.maxInstructions)},` +
      ` B_mem=${formatBigIntWithCommas(report.budget.maxMemWords)},` +
      ` B_call=${report.budget.maxCallDepth.toString()},` +
      ` B_dl=${formatBigIntWithCommas(report.budget.maxDescriptionBits)} bits`,
  )
  console.log(
    `  Sealed 1-bit Blum-Hardt Ladder (F_val): promotions=${report.ladderPromotionCount.toString()}` +
      ` | Champion hash=${report.finalChampionHash.slice(0, 16)}` +
      ` | Validated=${finalValid.valid}`,
  )

  printSubhead('5B. Reflective Bytecode-to-Bytecode Self-Rewriting Passes (R1..R5)')
  printTable(
    ['Rnd', 'Pass', 'Accepted', 'Ladder', 'Insts', 'B_dl (bits)', 'Train Exec'],
    report.iterations.map(it => [
      `R${it.round}`,
      it.pass,
      it.accepted ? 'yes' : 'no',
      it.ladderPromoted ? 'PROMOTED' : 'held',
      `${it.beforeInstCount}->${it.afterInstCount}`,
      `${it.beforeDescriptionBits.toString()}->${it.afterDescriptionBits.toString()}`,
      `${formatBigIntWithCommas(it.trainInstructionsBefore)}->${formatBigIntWithCommas(it.trainInstructionsAfter)}`,
    ]),
    new Set([4, 5, 6]),
  )

  const acceptedCount = report.iterations.filter(i => i.accepted).length

  printSubhead('5C. Single-Shot Held-Out F_eval Comparison (Baseline A_0 vs Reflective Champion A*)')
  printTable(
    ['Program', 'F_eval Solved', 'Solve Rate', 'VM Instructions', 'Env Steps', 'Peak Mem', 'B_dl'],
    [
      [
        `Baseline A_0 (${report.baselineEval.programHash.slice(0, 10)})`,
        `${report.baselineEval.solvedCount.toString()}/${report.baselineEval.totalProblems.toString()}`,
        formatRatioWithPercent(report.baselineEval.solveRate),
        formatBigIntWithCommas(report.baselineEval.totalInstructionsExecuted),
        formatBigIntWithCommas(report.baselineEval.totalEnvStepsUsed),
        formatBigIntWithCommas(report.baselineEval.totalPeakMemWords),
        formatBigIntWithCommas(report.baselineEval.descriptionBits),
      ],
      [
        `Champion A* (${report.finalEval.programHash.slice(0, 10)}, ${acceptedCount} passes)`,
        `${report.finalEval.solvedCount.toString()}/${report.finalEval.totalProblems.toString()}`,
        formatRatioWithPercent(report.finalEval.solveRate),
        formatBigIntWithCommas(report.finalEval.totalInstructionsExecuted),
        formatBigIntWithCommas(report.finalEval.totalEnvStepsUsed),
        formatBigIntWithCommas(report.finalEval.totalPeakMemWords),
        formatBigIntWithCommas(report.finalEval.descriptionBits),
      ],
    ],
    new Set([1, 2, 3, 4, 5, 6]),
  )

  const passed =
    VM_OPCODES.length === 19 &&
    finalValid.valid &&
    acceptedCount >= 4 &&
    report.ladderPromotionCount >= 1n &&
    report.finalEval.solvedCount > report.baselineEval.solvedCount &&
    report.evalInstructionsSaved > 0n &&
    report.evalEnvStepsSaved > 0n

  const headlineMetric = `F_eval ${report.baselineEval.solvedCount.toString()}/${report.baselineEval.totalProblems.toString()} -> ${report.finalEval.solvedCount.toString()}/${report.finalEval.totalProblems.toString()}, saved ${formatBigIntWithCommas(report.evalInstructionsSaved)} VM instrs, ${report.ladderPromotionCount.toString()} Ladder promotions`
  const gateSummary = '19-opcode VM valid, reflective passes certified, unseen F_eval gain'
  printGateBanner(5, 'vm', passed, headlineMetric)
  return {
    index: 5,
    slug: 'vm',
    title: 'Self-Hosting 19-Opcode Reflective VM',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 6: Ontology Induction, Invariants, 1,024-Skill Index & Regime Eviction
// ============================================================================

function buildRawOntologyEpisodes(): readonly (readonly (readonly bigint[])[])[] {
  // 6 untyped channels with zero schema hints (staggered clocks so only ch4/ch5 co-mutate):
  //   ch0: constant structure (7)
  //   ch1: cyclic modular ring mod 8 (advances every 2nd tick, wrapping 7 -> 0)
  //   ch2: finite categorical enum {10, 20, 30} (updates every 3rd tick)
  //   ch3: monotone counter (0, 1, 2, ...)
  //   ch4, ch5: symmetric coupled conserved pair (ch4 + ch5 = 10, co-mutating on ticks t % 5 === 0)
  const enumVals: readonly bigint[] = [10n, 20n, 30n]
  const ep1: (readonly bigint[])[] = []
  const ep2: (readonly bigint[])[] = []
  const pairStates: readonly (readonly [bigint, bigint])[] = [
    [2n, 8n],
    [3n, 7n],
    [4n, 6n],
    [5n, 5n],
    [6n, 4n],
    [7n, 3n],
    [8n, 2n],
    [7n, 3n],
    [6n, 4n],
    [5n, 5n],
    [4n, 6n],
    [3n, 7n],
  ]

  let modVal = 0n
  let enumIdx = 0
  let pairIdx = 0

  for (let t = 0; t < 56; t += 1) {
    if (t > 0 && t % 2 === 0) {
      modVal = (modVal + 1n) % 8n
    }
    if (t > 0 && t % 3 === 0) {
      enumIdx = (enumIdx + 1) % enumVals.length
    }
    if (t > 0 && t % 5 === 0) {
      pairIdx = (pairIdx + 1) % pairStates.length
    }
    const [a, b] = pairStates[pairIdx]!
    const ev = enumVals[enumIdx]!
    ep1.push([7n, modVal, ev, BigInt(t), a, b])
    ep2.push([7n, modVal, ev, BigInt(t), b, a])
  }
  return Object.freeze([Object.freeze(ep1), Object.freeze(ep2)])
}

function build1024SkillCorpus(): {
  readonly skills: readonly IndexedSkill<number>[]
  readonly queries: readonly (readonly bigint[])[]
} {
  const skills: IndexedSkill<number>[] = []
  // 4 x 4 x 4 x 4 x 4 = 1,024 deterministic points in 6D integer feature space
  let idx = 0
  for (let a = 0; a < 4; a += 1) {
    for (let b = 0; b < 4; b += 1) {
      for (let c = 0; c < 4; c += 1) {
        for (let d = 0; d < 4; d += 1) {
          for (let e = 0; e < 4; e += 1) {
            const f = (a * 3 + b * 5 + c * 7 + d * 11 + e * 13) % 16
            skills.push({
              id: `skill_${idx.toString().padStart(4, '0')}`,
              signature: [
                BigInt(a * 25),
                BigInt(b * 25),
                BigInt(c * 25),
                BigInt(d * 25),
                BigInt(e * 25),
                BigInt(f * 6),
              ],
              descriptionLength: 16n,
              payload: idx,
            })
            idx += 1
          }
        }
      }
    }
  }

  const queries: (readonly bigint[])[] = []
  for (let q = 0; q < 32; q += 1) {
    queries.push([
      BigInt((q * 19) % 100),
      BigInt((q * 31 + 7) % 100),
      BigInt((q * 43 + 13) % 100),
      BigInt((q * 59 + 17) % 100),
      BigInt((q * 71 + 23) % 100),
      BigInt((q * 29 + 5) % 96),
    ])
  }
  return { skills, queries }
}

function buildRefactorSkillDefinitions(): {
  readonly skills: readonly ConcreteSkillDefinition[]
  readonly testInputs: readonly (readonly bigint[])[]
} {
  const skills: ConcreteSkillDefinition[] = []
  // Family 1: 8 affine programs (x * a) + b
  for (let i = 1; i <= 8; i += 1) {
    skills.push({
      id: `affine_${i}`,
      program: {
        kind: 'op',
        op: 'add',
        left: {
          kind: 'op',
          op: 'mul',
          left: { kind: 'input', index: 0 },
          right: { kind: 'const', value: BigInt(i + 1) },
        },
        right: { kind: 'const', value: BigInt(i * 3) },
      },
    })
  }
  // Family 2: 8 clamp programs min(max(x, lo), hi)
  for (let i = 1; i <= 8; i += 1) {
    skills.push({
      id: `clamp_${i}`,
      program: {
        kind: 'op',
        op: 'min',
        left: {
          kind: 'op',
          op: 'max',
          left: { kind: 'input', index: 0 },
          right: { kind: 'const', value: BigInt(i) },
        },
        right: { kind: 'const', value: BigInt(i + 10) },
      },
    })
  }
  // Family 3: 8 modular-shift programs (x + k) mod m
  for (let i = 1; i <= 8; i += 1) {
    skills.push({
      id: `modshift_${i}`,
      program: {
        kind: 'op',
        op: 'mod',
        left: {
          kind: 'op',
          op: 'add',
          left: { kind: 'input', index: 0 },
          right: { kind: 'const', value: BigInt(i) },
        },
        right: { kind: 'const', value: BigInt(i + 4) },
      },
    })
  }
  // 2 distinct singletons
  skills.push({
    id: 'solo_xor',
    program: {
      kind: 'op',
      op: 'xor',
      left: { kind: 'input', index: 0 },
      right: { kind: 'input', index: 1 },
    },
  })
  skills.push({
    id: 'solo_sub',
    program: {
      kind: 'op',
      op: 'sub',
      left: { kind: 'input', index: 1 },
      right: { kind: 'input', index: 0 },
    },
  })

  const testInputs: readonly (readonly bigint[])[] = [
    [0n, 3n],
    [5n, 9n],
    [12n, 4n],
    [25n, 17n],
  ]
  return { skills, testInputs }
}

function runScene6Science(): SceneOutcome {
  printSceneHeader(
    6,
    'science',
    'Scientific Invariants and Tropical Metric Skill Index',
    'code/science/ontology-and-skill-index',
  )

  // 6A. From-Scratch Ontology Induction
  const episodes = buildRawOntologyEpisodes()
  const ontology = induceOntologyFromRawEpisodes(episodes)
  const modCh = ontology.channels.find(c => c.modularDomain !== null)
  const blockLawCount = ontology.blocks.reduce((acc, b) => acc + b.exactLinearLaws.length, 0)

  printSubhead('6A. From-Scratch Ontology & Type-Schema Invention from Raw Integer Streams')
  printTable(
    ['Recovered Property', 'Observed Result'],
    [
      [
        'Channel roles recovered (6 raw channels)',
        ontology.channels.map(c => `ch${c.channel}:${c.domainKind}`).join(', '),
      ],
      [
        'Cyclic modular domain & symmetry group',
        `mod=${modCh?.modularDomain?.modulus.toString() ?? 'none'}, sym_group_order=${ontology.symmetryGroup.groupOrder.toString()}, block_laws=${blockLawCount}`,
      ],
      [
        'Two-part MDL compression gain',
        `${formatBigIntWithCommas(ontology.rawFlatBits)} -> ${formatBigIntWithCommas(ontology.totalInducedBits)} bits (saved ${formatBigIntWithCommas(ontology.compressionGainBits)} bits, ratio ${formatRatioWithPercent(ontology.compressionRatio)})`,
      ],
    ],
  )

  // 6B. Closed-Loop Scientific Invariant Discovery, Counterexample Refutation & O(1) Pruning
  const vesselWorld = createAsymmetricThreeVesselWorld()
  const vesselReport = discoverAndCompileInvariants(vesselWorld)
  const vesselGoal = [10n, 10n, 5n, 0n] as const
  const vesselPruner = vesselReport.pruner.canReachGoal([24n, 0n, 0n, 0n], vesselGoal)
  const vesselBfs = runUnprunedBfsReachability(vesselWorld, [24n, 0n, 0n, 0n], vesselGoal, 500n)

  const parityWorld = createParityLockedFlipWorld()
  const parityReport = discoverAndCompileInvariants(parityWorld)
  const parityGoal = [1n, 0n, 0n, 0n] as const
  const parityPruner = parityReport.pruner.canReachGoal([0n, 0n, 0n, 0n], parityGoal)
  const parityBfs = runUnprunedBfsReachability(parityWorld, [0n, 0n, 0n, 0n], parityGoal, 500n)

  printSubhead('6B. Closed-Loop Scientific Invariant Discovery and O(1) Unreachability Pruning')
  printTable(
    ['World', 'Global Laws', 'Refuted', 'k=1 Refined', 'Pruner Steps', 'Unpruned BFS', 'Obstructing Law'],
    [
      [
        '3-Vessel Valve',
        String(vesselReport.verifiedGlobalInvariants.length),
        String(vesselReport.refutedConjectures.length),
        String(vesselReport.verifiedConditionalInvariants.length),
        vesselPruner.stepsUsed.toString(),
        `${vesselBfs.stepsExpanded.toString()} (${vesselBfs.exhaustedBudget ? 'exhausted' : 'done'})`,
        vesselPruner.obstructingFormula ?? 'none',
      ],
      [
        'Parity-Locked Flip',
        String(parityReport.verifiedGlobalInvariants.length),
        String(parityReport.refutedConjectures.length),
        String(parityReport.verifiedConditionalInvariants.length),
        parityPruner.stepsUsed.toString(),
        `${parityBfs.stepsExpanded.toString()} (${parityBfs.exhaustedBudget ? 'exhausted' : 'done'})`,
        parityPruner.obstructingFormula ?? 'none',
      ],
    ],
    new Set([1, 2, 3, 4]),
  )

  // 6C. 1,024-Skill TropicalSkillIndex Exact Recall + Global Refactoring + Online Regime Eviction
  const { skills: skillCorpus, queries } = build1024SkillCorpus()
  const skillIndex = new TropicalSkillIndex(skillCorpus, {
    metric: 'tropical_asymmetric',
    leafCapacity: 8,
  })
  const recallReport = skillIndex.verifyExactRecallAgainstBruteForce(queries, 5)

  const refactorSetup = buildRefactorSkillDefinitions()
  const refactorReport = refactorSkillLibraryGlobally(
    refactorSetup.skills,
    refactorSetup.testInputs,
  )

  const evictionReport = runDistributionShiftEvictionBenchmark()

  printSubhead('6C. 1,024-Skill Tropical Index and Online Non-Stationary Regime Eviction')
  printTable(
    ['Subsystem', 'Observed Metric', 'Gate'],
    [
      [
        'TropicalSkillIndex (|L|=1,024, top-5)',
        `exact_recall=${recallReport.exactBitIdenticalMatches.toString()}/${recallReport.queriesTested.toString()}, evals=${formatBigIntWithCommas(recallReport.totalTreeSkillsEvaluated)}/${formatBigIntWithCommas(recallReport.totalBruteForceEvaluated)} (${formatIntPercentTenths(recallReport.totalTreeSkillsEvaluated, recallReport.totalBruteForceEvaluated)}), pruned=${formatBigIntWithCommas(recallReport.totalSubtreesPruned)}`,
        recallReport.recallExact ? 'PASS' : 'FAIL',
      ],
      [
        'Global Parametric Refactoring',
        `skills=${refactorReport.originalSkillCount.toString()} -> ${refactorReport.refactoredTemplateCount.toString()} templates + ${refactorReport.singletonSkillCount.toString()} solo, saved=${formatBigIntWithCommas(refactorReport.bitsSaved)} bits, kraft=${refactorReport.kraftAfter.valid}, exact=${refactorReport.behavioralPreservationVerified}`,
        refactorReport.strictMdlReduction &&
        refactorReport.kraftAfter.valid &&
        refactorReport.behavioralPreservationVerified
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'Online Regime-Shift Eviction (100 steps)',
        `Regime-B hits: Evictor=${evictionReport.evictorRegimeBHits.toString()} vs Static=${evictionReport.staticRegimeBHits.toString()} vs FIFO=${evictionReport.fifoRegimeBHits.toString()} (total cost=${evictionReport.evictor.totalCost.toString()})`,
        evictionReport.evictorBeatsStatic && evictionReport.evictorBeatsFifo ? 'PASS' : 'FAIL',
      ],
    ],
  )

  const passed =
    ontology.schemaUpgradeAccepted &&
    ontology.compressionGainBits > 0n &&
    modCh?.modularDomain?.modulus === 8n &&
    ontology.symmetryGroup.groupOrder >= 2n &&
    vesselReport.verifiedGlobalInvariants.length >= 1 &&
    vesselReport.refutedConjectures.length >= 1 &&
    vesselReport.verifiedConditionalInvariants.length >= 1 &&
    !vesselPruner.reachable &&
    vesselPruner.stepsUsed === 1n &&
    vesselBfs.exhaustedBudget &&
    !parityPruner.reachable &&
    parityPruner.stepsUsed === 1n &&
    parityBfs.exhaustedBudget &&
    skillIndex.size() === 1024 &&
    recallReport.recallExact &&
    recallReport.totalTreeSkillsEvaluated < recallReport.totalBruteForceEvaluated &&
    refactorReport.strictMdlReduction &&
    refactorReport.kraftAfter.valid &&
    refactorReport.behavioralPreservationVerified &&
    refactorReport.refactoredTemplateCount === 3n &&
    evictionReport.evictorBeatsStatic &&
    evictionReport.evictorBeatsFifo

  const headlineMetric = `MDL -${ontology.compressionGainBits.toString()}b, O(1) vs 500 BFS, 1,024-index 100% recall (${formatIntPercentTenths(recallReport.totalTreeSkillsEvaluated, recallReport.totalBruteForceEvaluated)} work), Regime-B ${evictionReport.evictorRegimeBHits.toString()} vs ${evictionReport.staticRegimeBHits.toString()}`
  const gateSummary = 'Ontology MDL, refutation+O(1) prune, 1,024-index recall, refactor, eviction'
  printGateBanner(6, 'science', passed, headlineMetric)
  return {
    index: 6,
    slug: 'science',
    title: 'Invariants and Tropical Skill Index',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 7: Discovery Speed Frontier (4-Way Showdown, Lazy k=1 Unpack & F_B)
// ============================================================================

function runScene7Discover(): SceneOutcome {
  printSceneHeader(
    7,
    'discover',
    'Multi-Scale Renormalization Discovery Speed Frontier',
    'code/discover/multiscale-renormalization',
  )

  const showdown = runDiscoverySpeedShowdown(1_200n)
  const w1 = showdown.world1
  const w2 = showdown.world2
  const w3 = showdown.world3
  const anti = showdown.antiSwamping

  printSubhead(
    `7A. World 1: 4-Way Showdown on 2^16 = ${formatBigIntWithCommas(w1.flatStateSpaceSize)}-State 4-Scale Permuted Hierarchy (B_steps = ${formatBigIntWithCommas(w1.fuelBudget)})`,
  )
  const w1Solvers = [
    w1.flatSearch,
    w1.naiveUnrefactored,
    w1.eagerCoarseGrainer,
    w1.fullMultiScaleSolver,
  ]
  printTable(
    ['Solver', 'Solved', 'Verified', 'Steps Used', 'Plan Len', 'Branch', 'Scales', 'Proto', 'F_B (bits)'],
    w1Solvers.map(s => [
      s.solverName,
      s.solved ? 'SOLVED' : 'FAILED',
      s.planVerified ? 'yes' : 'no',
      formatBigIntWithCommas(s.stepsUsed),
      formatBigIntWithCommas(s.planLength),
      s.branchingFactor.toString(),
      String(s.scalesClimbed),
      String(s.prototypeCount),
      formatBigIntWithCommas(s.freeEnergyBits),
    ]),
    new Set([3, 4, 5, 6, 7, 8]),
  )
  console.log(
    `  Exact modules recovered: ${w1.fullSolverRecoveredExactModules} | Prototypes collapsed: ${w1.fullSolverCollapsedPrototypes}` +
      ` | Delta F_B vs flat: -${formatBigIntWithCommas(w1.freeEnergyDropVsFlatBits)} bits` +
      ` | Step speedup vs flat budget: ${formatIntegerMultipleTenths(w1.stepSpeedupRatioVsFlatBudget.num, w1.stepSpeedupRatioVsFlatBudget.den)}`,
  )

  printSubhead('7B. World 2 (Micro-Leakage Lazy k = 1 Unpack) & World 3 (Cryptographic XOR Hard-Wall)')
  printTable(
    ['Adversarial Test', 'Observed Behavior', 'Gate'],
    [
      [
        'World 2: Eager irreversible coarse-grainer',
        `solved=${w2.eagerCoarseGrainer.solved}, reason=${w2.eagerCoarseGrainer.failureReason ?? 'none'}`,
        w2.eagerFailedOnLeak ? 'TRAPPED (expected)' : 'UNEXPECTED',
      ],
      [
        'World 2: Full solver lazy k = 1 unpack',
        `solved=${w2.fullMultiScaleSolver.solved}, steps=${formatBigIntWithCommas(w2.fullMultiScaleSolver.stepsUsed)}, unpacks=${w2.lazyUnpackCount.toString()}, leak_bit_exact=${w2.discoveredLeakBitMatchesGroundTruth} (raw bit ${w2.groundTruthLeakRawBit}), others_compressed=${w2.otherModulesKeptCompressed}`,
        w2.fullSolverSolvedViaLazyUnpack && w2.discoveredLeakBitMatchesGroundTruth && w2.otherModulesKeptCompressed
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'World 3: 12-bit global XOR hard-wall control',
        `status=${w3.status}, max_pairwise_gain=${w3.maxPairwiseCausalGainBits.toString()} bits, modules=${w3.discoveredModulesCount}, bluffed=${w3.bluffed}`,
        w3.status === 'hard_wall_no_local_signal' && !w3.bluffed && w3.maxPairwiseCausalGainBits === 0n
          ? 'PASS'
          : 'FAIL',
      ],
    ],
  )

  printSubhead('7C. 40 -> 3 Skill Anti-Swamping Refactor under Pure-BigInt Levin-MDL Free Energy F_B')
  printTable(
    ['Stage', 'Active Skills', 'Branching Factor', 'F_B (bits)', 'Coverage / Kraft'],
    [
      [
        'Initial flooded library (12 copies + 28 decoys)',
        anti.initialSkillCount.toString(),
        anti.branchingBefore.toString(),
        formatBigIntWithCommas(anti.freeEnergyBefore),
        'swamped',
      ],
      [
        'After global anti-unification refactor',
        anti.afterRefactorSkillCount.toString(),
        '-',
        formatBigIntWithCommas(anti.freeEnergyAfterRefactor),
        `families=${anti.collapsedFamilyCount.toString()}`,
      ],
      [
        'After F_B-driven eviction',
        anti.finalSkillCount.toString(),
        anti.branchingAfter.toString(),
        formatBigIntWithCommas(anti.freeEnergyFinal),
        `coverage=${anti.allTasksRetainedCoverage}, kraft=${anti.kraftValidFinal}`,
      ],
    ],
    new Set([1, 2, 3]),
  )
  console.log(
    `  Total F_B reduction: -${formatBigIntWithCommas(anti.freeEnergyReductionBits)} bits | Surviving prototypes: [${anti.survivingSkillIds.join(', ')}]`,
  )

  const passed = showdown.allGatesPassed
  const headlineMetric = `W1 solved in ${w1.fullMultiScaleSolver.stepsUsed.toString()}/${w1.fuelBudget.toString()} steps (4 scales, 1 proto), W2 k=1 unpack bit ${w2.groundTruthLeakRawBit}, W3 0-bit honest wall, 40->3 (-${anti.freeEnergyReductionBits.toString()}b F_B)`
  const gateSummary = '4-way W1 win, W2 lazy k=1 unpack, W3 honest hard-wall, 40->3 F_B refactor'
  printGateBanner(7, 'discover', passed, headlineMetric)
  return {
    index: 7,
    slug: 'discover',
    title: 'Multi-Scale Renormalization Frontier',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// SCENE 8: Modality-Agnostic Sensory Lifting, Tropical H-JEPA & World Mapping
// ============================================================================

function formatSignedBigInt(v: bigint): string {
  return v >= 0n ? `+${v.toString()}` : v.toString()
}

function formatTuple(vals: readonly bigint[]): string {
  return `[${vals.map(v => v.toString()).join(', ')}]`
}

function runScene8Sense(): SceneOutcome {
  printSceneHeader(
    8,
    'sense',
    'Modality-Agnostic Sensory Grounding',
    'code/sense/{signal-and-lifting,discrete-tropical-jepa,world-map-and-physics}',
  )

  // 8A. Live 3D Raycast Audiovisual Frame + Stereo PCM + IMU -> 2D CDF 5/3 Lifting, Census & Delay Calibration
  const previewWorld = new Physical3DAudiovisualWorld()
  previewWorld.triggerRearAcousticKnock(true)
  const previewFrame = previewWorld.step(PHYSICAL_ACTION_IDLE, true)
  const gridShape: readonly number[] = [previewFrame.height, previewFrame.width]

  const lifted2d = lifting53ForwardND(previewFrame.lumaPlane, gridShape, 2)
  const restored2d = lifting53InverseND(lifted2d)
  let maxLiftingDiff = 0n
  for (let i = 0; i < previewFrame.lumaPlane.length; i += 1) {
    const d = restored2d[i]! - previewFrame.lumaPlane[i]!
    const absD = d < 0n ? -d : d
    if (absD > maxLiftingDiff) {
      maxLiftingDiff = absD
    }
  }
  const sparseSubband = extractLiftedSubbandTokensFromResult(
    lifted2d,
    4n,
    1n,
    previewFrame.state.tick,
  )

  const offsets2d = makeHyperCubeNeighborOffsets(2, 1)
  const baseCensus = computeCensusTransformND(previewFrame.lumaPlane, gridShape, offsets2d)
  const affineLuma = previewFrame.lumaPlane.map(v => 3n * v + 17n)
  const cubicLuma = previewFrame.lumaPlane.map(v => v * v * v + v)
  const affineCensus = computeCensusTransformND(affineLuma, gridShape, offsets2d)
  const cubicCensus = computeCensusTransformND(cubicLuma, gridShape, offsets2d)
  let affineCensusMismatches = 0
  let cubicCensusMismatches = 0
  for (let i = 0; i < baseCensus.length; i += 1) {
    if (affineCensus[i] !== baseCensus[i]) {
      affineCensusMismatches += 1
    }
    if (cubicCensus[i] !== baseCensus[i]) {
      cubicCensusMismatches += 1
    }
  }

  // Multi-rate asynchronous causal channel delay discovery over 3 anonymous delayed channels
  const delayBus = new CausalStreamBus({
    windowTicks: 4n,
    originTick: 0n,
    maxRingWindows: 8,
    maxRingEvents: 128,
  })
  const delayActions: DiscreteActionEvent[] = []
  const delaySignals: DiscreteSignalEvent[] = []
  const totalDelayTicks = 64
  for (let t = 0; t < totalDelayTicks; t += 1) {
    const tick = BigInt(t)
    const actVal =
      (tick * 17n + (tick / 3n) * 5n + (tick / 7n) * 11n + ((tick * tick) / 13n) * 3n) % 5n
    delayActions.push(makeDiscreteActionEvent(1n, actVal, tick))
    // Channel 10 (delay 0), Channel 20 (delay 2), Channel 30 (delay 5)
    delaySignals.push(makeDiscreteSignalEvent(10n, [0n], actVal * 7n + 3n, tick))
    delaySignals.push(makeDiscreteSignalEvent(20n, [0n], actVal * actVal * 3n + 5n, tick + 2n))
    delaySignals.push(makeDiscreteSignalEvent(30n, [0n], actVal * 11n - 4n, tick + 5n))
  }
  delayBus.ingestActions(delayActions)
  delayBus.ingestEvents(delaySignals)
  delayBus.sliceWindows()
  const ringStats = delayBus.ringMemoryStats()
  const delayReport = discoverCausalChannelDelays(delayActions, delaySignals, {
    maxLagTicks: 8n,
    minMatchedSamples: 10,
  })
  const dCh10 = delayReport.channelDelays.get(10n)
  const dCh20 = delayReport.channelDelays.get(20n)
  const dCh30 = delayReport.channelDelays.get(30n)
  const zeroDelayContradictions = delayReport.channels.every(c => c.contradictionCountAtBest === 0n)
  const delaysExact =
    delayReport.allUniquelyIdentified &&
    dCh10 === 0n &&
    dCh20 === 2n &&
    dCh30 === 5n &&
    zeroDelayContradictions &&
    ringStats.windowCount <= ringStats.maxRingWindows &&
    ringStats.eventCount <= ringStats.maxRingEvents

  printSubhead(
    '8A. Pure-Discrete 3D Audiovisual Signal Front-End (2D CDF 5/3 Lifting, Census, Delay Calibration)',
  )
  printTable(
    ['Front-End Kernel', 'Live Pure-Discrete Observation', 'Gate'],
    [
      [
        '3D DDA RGB + Stereo PCM + IMU',
        `${previewFrame.width}x${previewFrame.height} RGB (${previewFrame.rgbPixels.length} ints), stereo PCM=${previewFrame.stereoLeftPcm.length}x2, IMU=${formatTuple(previewFrame.imuDelta)}`,
        previewFrame.rgbPixels.length === previewFrame.width * previewFrame.height * 3 &&
        previewFrame.stereoLeftPcm.length === 64
          ? 'PASS'
          : 'FAIL',
      ],
      [
        '2-Level 2D CDF 5/3 Lifting',
        `max_recon_err=${maxLiftingDiff.toString()}, sparse_tokens=${sparseSubband.tokens.length}/${sparseSubband.totalCoefficients} (${formatIntegerMultipleTenths(sparseSubband.compressionRatio.num, sparseSubband.compressionRatio.den)} compact)`,
        maxLiftingDiff === 0n && sparseSubband.tokens.length < sparseSubband.totalCoefficients
          ? 'PASS'
          : 'FAIL',
      ],
      [
        '2D Ternary Census Invariance',
        `affine(3v+17) mismatches=${affineCensusMismatches}/${baseCensus.length}, cubic(v^3+v) mismatches=${cubicCensusMismatches}/${baseCensus.length}`,
        affineCensusMismatches === 0 && cubicCensusMismatches === 0 ? 'PASS' : 'FAIL',
      ],
      [
        'Multi-Rate Causal Delay + Ring Bus',
        `delays=[ch10:${dCh10?.toString() ?? '?'}, ch20:${dCh20?.toString() ?? '?'}, ch30:${dCh30?.toString() ?? '?'}] (true [0,2,5]), contra=0, ring=${ringStats.windowCount}/${ringStats.maxRingWindows}w ${ringStats.eventCount}/${ringStats.maxRingEvents}ev`,
        delaysExact ? 'PASS' : 'FAIL',
      ],
    ],
  )

  // 8B. Discrete Tropical H-JEPA + Spohn k=1 Lazy Unpack vs Naive Patch-Average JEPA
  const jepaComp = compareAgainstPatchAverageJepa()
  const leverComp = runNoisyTextureLeverComparison()

  printSubhead(
    '8B. Discrete Tropical H-JEPA & Spohn k = 1 Lazy Unpack vs Naive Patch-Average JEPA (99% Noise)',
  )
  printTable(
    ['Method / Structural Test', 'Live Pure-Discrete Metrics', 'Gate'],
    [
      [
        'Irreversible Arrow of Time',
        `Lawvere fwd=${formatDiscreteCost(jepaComp.irreversibility.forwardLawvereEnergy)} < rev=${formatDiscreteCost(jepaComp.irreversibility.reverseLawvereEnergy)} (graph ${formatDiscreteCost(jepaComp.irreversibility.forwardGraphCost)} vs ${formatDiscreteCost(jepaComp.irreversibility.reverseGraphCost)}) vs Sym-L1 asym=${jepaComp.irreversibility.symmetricL1Asymmetry.toString()}`,
        jepaComp.irreversibilityTheoremHolds ? 'PASS' : 'FAIL',
      ],
      [
        'Multi-Modal Branching (Spohn z)',
        `Tropical JEPA: ${jepaComp.multimodalBranching.branchCount} branches, err=${jepaComp.multimodalBranching.tropicalJepaTotalError.toString()} vs Naive Mean-Latent: err=${jepaComp.multimodalBranching.naiveMeanTotalError.toString()} (invalid midpoint=${jepaComp.multimodalBranching.naiveMeanIsInvalidMidpoint})`,
        jepaComp.multimodalBranchingTheoremHolds && jepaComp.antiCollapsePassed ? 'PASS' : 'FAIL',
      ],
      [
        'Naive Patch-Average JEPA (99% noise)',
        `coarse_states=${leverComp.naiveCoarseDistinctStates.toString()}, contradictions=${leverComp.naiveCoarseContradictions.toString()} (permanently blind to 1-site lever)`,
        leverComp.naiveCoarseRemainsContradicted ? 'BLIND (expected)' : 'UNEXPECTED',
      ],
      [
        'Raw Site Memorizer (99% noise)',
        `distinct_states=${leverComp.rawMemorizerDistinctStates.toString()}/${leverComp.totalSteps} steps, hits=${leverComp.rawMemorizerPredictionHits.toString()} (state explosion)`,
        leverComp.compactQuotientBeatsRawMemorizer ? 'BLOWUP (expected)' : 'UNEXPECTED',
      ],
      [
        'Spohn k = 1 Lazy Unpack Bridge',
        `pre_flip_unpacked=${leverComp.bridgePreFlipUnpackedCount}, trigger=t${leverComp.bridgeTriggerStep}, isolated=ch${leverComp.bridgeIsolatedChannelId?.toString() ?? '?'}${formatTuple(leverComp.bridgeIsolatedCoords ?? [])} in ${leverComp.bridgeRefinementSteps} dyadic steps (<=log2=${leverComp.bridgeTheoreticalLog2Bound.toString()}), post_contra=${leverComp.bridgePostSplitContradictions.toString()}, states=${leverComp.bridgeRefinedDistinctStates.toString()}`,
        leverComp.allCriteriaPassed ? 'PASS' : 'FAIL',
      ],
    ],
  )

  // 8C & 8D. Dual-Domain Zero-Modality-Hardcoding Proof: Physical 3D World vs Asynchronous Telemetry World
  const phys = runPhysical3DWorldBenchmark()
  const tele = runNonPhysicalTelemetryBenchmark()

  printSubhead(
    '8C. Physical 3D Audiovisual World (GenericWorldMapEngine + HybridPhysicsDiscoverer + Anytime Tier-1)',
  )
  printTable(
    ['Physical 3D Capability', 'Live Verified Result', 'Gate'],
    [
      [
        'Σ₀/Σ₁ Static-Dynamic + Pillar Occlusion Re-ID',
        `static=${phys.staticLandmarksMapped}, dynamic=${phys.dynamicEntitiesTracked}, re_id=${phys.occludedEntityReidentified} (entity #${phys.reidentifiedEntityId?.toString() ?? '?'}), 1px_lever=${phys.leverSinglePixelDetected} (${phys.leverChangedPixelCount}px)`,
        phys.staticLandmarksMapped >= 4 &&
        phys.dynamicEntitiesTracked >= 1 &&
        phys.occludedEntityReidentified &&
        phys.leverSinglePixelDetected &&
        phys.liftingLosslessVerified
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'Rear Acoustic Knock Active-Sensing Look',
        `probe_triggered=${phys.acousticProbeTriggered}, stereo_ITD_lag=${formatSignedBigInt(phys.acousticEstimatedLag)}, rear_target_in_RGB_FOV=${phys.rearTargetBroughtIntoView}`,
        phys.acousticProbeTriggered && phys.acousticEstimatedLag !== 0n && phys.rearTargetBroughtIntoView
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'Σ₂ TropicalSkillIndex 3-Room Loop Closure',
        `closed=${phys.loopClosureDetected}, drift_before=${formatTuple(phys.loopClosureDriftBefore)} -> residual_after=${phys.loopClosureResidualAfter.toString()}`,
        phys.loopClosureDetected &&
        coordVectorL1Distance(phys.loopClosureDriftBefore, [0n, 0n]) > 0n &&
        phys.loopClosureResidualAfter === 0n
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'Hybrid Gravity + Bounce Law Discovery',
        `Δ²z=${phys.discoveredGravitySecondDiff.toString()}, bounce=${phys.discoveredFloorBounceScaleNum.toString()}/${phys.discoveredFloorBounceScaleDen.toString()}, heldout_err=${phys.heldOutGravityReplayError.toString()}, MDL=${formatRatioWithPercent(phys.physicsMdlCompressionRatio)}`,
        phys.discoveredGravitySecondDiff === -2n &&
        phys.discoveredFloorBounceScaleNum === -1n &&
        phys.discoveredFloorBounceScaleDen === 2n &&
        phys.heldOutGravityReplayError === 0n
          ? 'PASS'
          : 'FAIL',
      ],
      [
        'Three-Tier Anytime Tier-1 Wall Barrier',
        `collision_blocked=${phys.tier1CollisionBlocked}, tier1_max_steps=${phys.tier1MaxStepsObserved.toString()}, budget_respected=${phys.tier3BudgetNeverExceeded}`,
        phys.tier1CollisionBlocked && phys.tier3BudgetNeverExceeded ? 'PASS' : 'FAIL',
      ],
    ],
  )

  printSubhead(
    '8D. Zero-Modality-Hardcoding Proof: EXACT SAME Core on Non-Spatial AsynchronousTelemetryWorld',
  )
  printTable(
    ['Shared Unchanged Core Engine', 'Physical3DAudiovisualWorld', 'AsynchronousTelemetryWorld', 'Gate'],
    [
      [
        'Σ₀/Σ₁ Static/Dynamic + Occlusion Re-ID',
        `static=${phys.staticLandmarksMapped}, sphere_re_id=#${phys.reidentifiedEntityId?.toString() ?? '?'}`,
        `anchors=${tele.staticNodesMapped}, fault_blackout_re_id=#${tele.reidentifiedFaultId?.toString() ?? '?'}`,
        phys.occludedEntityReidentified && tele.occludedFaultReidentified ? 'PASS' : 'FAIL',
      ],
      [
        'Cross-Channel Active-Sensing Probe',
        `rear_knock lag=${formatSignedBigInt(phys.acousticEstimatedLag)} -> in_FOV=${phys.rearTargetBroughtIntoView}`,
        `replica_alert lag=${formatSignedBigInt(tele.alertEstimatedLag)} -> shard_inspected=${tele.alertShardInspected}`,
        phys.rearTargetBroughtIntoView && tele.alertShardInspected ? 'PASS' : 'FAIL',
      ],
      [
        'Σ₂ TropicalSkillIndex Loop Closure',
        `3-room drift ${formatTuple(phys.loopClosureDriftBefore)} -> ${phys.loopClosureResidualAfter.toString()}`,
        `3-regime drift ${formatTuple(tele.loopClosureDriftBefore)} -> ${tele.loopClosureResidualAfter.toString()}`,
        phys.loopClosureResidualAfter === 0n && tele.loopClosureResidualAfter === 0n ? 'PASS' : 'FAIL',
      ],
      [
        'HybridPhysicsDiscoverer Held-Out Replay',
        `Δ²z=${phys.discoveredGravitySecondDiff.toString()}, bounce=${phys.discoveredFloorBounceScaleNum.toString()}/${phys.discoveredFloorBounceScaleDen.toString()}, err=${phys.heldOutGravityReplayError.toString()}`,
        `Δ²q=${tele.discoveredQueueSecondDiff.toString()}, ovf=${tele.discoveredOverflowRuleBias.toString()}, rst=${formatSignedBigInt(tele.discoveredResetRuleBias)}, err=${tele.heldOutQueueReplayError.toString()}`,
        phys.heldOutGravityReplayError === 0n && tele.heldOutQueueReplayError === 0n ? 'PASS' : 'FAIL',
      ],
      [
        'ThreeTierAnytimeController Tier-1 Gate',
        `wall_blocked=${phys.tier1CollisionBlocked}, steps=${phys.tier1MaxStepsObserved.toString()}`,
        `overload_blocked=${tele.tier1OverloadBlocked}, steps=${tele.tier1MaxStepsObserved.toString()}`,
        phys.tier1CollisionBlocked && tele.tier1OverloadBlocked ? 'PASS' : 'FAIL',
      ],
    ],
  )

  const passed =
    maxLiftingDiff === 0n &&
    affineCensusMismatches === 0 &&
    cubicCensusMismatches === 0 &&
    delaysExact &&
    jepaComp.allTheoremsHold &&
    leverComp.allCriteriaPassed &&
    phys.allChecksPassed &&
    tele.allChecksPassed

  const headlineMetric = `5/3 err=0, delays=[0,2,5], k=1 lever ${formatTuple(leverComp.bridgeIsolatedCoords ?? [])} in ${leverComp.bridgeRefinementSteps} steps, 3D+Telemetry drift->0 & err=0`
  const gateSummary = 'CDF 5/3, Census, delays, Tropical H-JEPA + k=1 unpack, 3D + Telemetry dual-world'
  printGateBanner(8, 'sense', passed, headlineMetric)
  return {
    index: 8,
    slug: 'sense',
    title: 'Modality-Agnostic Sensory Grounding',
    passed,
    headlineMetric,
    gateSummary,
  }
}

// ============================================================================
// CLI Registry, Argument Parsing & Final Scorecard
// ============================================================================

const SCENES: readonly SceneDescriptor[] = Object.freeze([
  {
    index: 1,
    slug: 'dpo',
    title: 'Adhesive DPO and Partial-Order Cospans',
    engine: 'code/graph/dpo-and-partial-order',
    run: runScene1Dpo,
  },
  {
    index: 2,
    slug: 'psr',
    title: 'Ranked PSR and 4-Chart Atlas',
    engine: 'code/model/ranked-psr-and-atlas',
    run: runScene2Psr,
  },
  {
    index: 3,
    slug: 'tropical',
    title: 'Tropical RRTN and Program Repair',
    engine: 'code/guide/tropical-rrtn-and-repair',
    run: runScene3Tropical,
  },
  {
    index: 4,
    slug: 'evolve',
    title: '5-Domain Compounding Self-Improvement',
    engine: 'code/evolve/self-improving-engine',
    run: runScene4Evolve,
  },
  {
    index: 5,
    slug: 'vm',
    title: 'Self-Hosting 19-Opcode Reflective VM',
    engine: 'code/vm/self-hosting-vm',
    run: runScene5Vm,
  },
  {
    index: 6,
    slug: 'science',
    title: 'Invariants and Tropical Skill Index',
    engine: 'code/science/ontology-and-skill-index',
    run: runScene6Science,
  },
  {
    index: 7,
    slug: 'discover',
    title: 'Multi-Scale Renormalization Frontier',
    engine: 'code/discover/multiscale-renormalization',
    run: runScene7Discover,
  },
  {
    index: 8,
    slug: 'sense',
    title: 'Modality-Agnostic Sensory Grounding',
    engine: 'code/sense/{signal-and-lifting,discrete-tropical-jepa,world-map-and-physics}',
    run: runScene8Sense,
  },
])

function printUsage(): void {
  console.log('Usage: tsx task/demo-discovery.ts [--scene=all | 1..8 | dpo|psr|tropical|evolve|vm|science|discover|sense] [--help]')
  console.log('')
  console.log('Scenes:')
  for (const s of SCENES) {
    console.log(`  ${s.index} | ${padRight(s.slug, 9)} ${s.title} (${s.engine})`)
  }
}

function parseSelectedScenes(argv: readonly string[]): readonly SceneDescriptor[] | 'help' | null {
  let rawSelector = 'all'
  for (let i = 0; i < argv.length; i += 1) {
    const arg = argv[i]!
    if (arg === '--') {
      continue
    }
    if (arg === '--help' || arg === '-h') {
      return 'help'
    }
    if (arg.startsWith('--scene=')) {
      rawSelector = arg.slice('--scene='.length)
      continue
    }
    if (arg === '--scene' && i + 1 < argv.length) {
      rawSelector = argv[i + 1]!
      i += 1
      continue
    }
    return null
  }

  const normalized = rawSelector.trim().toLowerCase()
  if (normalized === 'all') {
    return SCENES
  }
  const matched = SCENES.filter(s => String(s.index) === normalized || s.slug === normalized)
  return matched.length > 0 ? matched : null
}

function main(): void {
  const selected = parseSelectedScenes(process.argv.slice(2))
  if (selected === 'help') {
    printUsage()
    return
  }
  if (selected === null) {
    console.error('Error: unrecognized arguments or scene selector.')
    printUsage()
    process.exit(1)
  }

  printBanner(
    'LINK PURE-DISCRETE 8-ENGINE LIVE DISCOVERY SHOWCASE',
    'Zero floats | Zero Math.* | Zero PRNGs | Zero wall-clock gates | Live verified engines',
  )

  const outcomes: SceneOutcome[] = []
  for (const scene of selected) {
    outcomes.push(scene.run())
  }

  console.log('')
  printBanner(
    'SUMMARY SCORECARD',
    `Executed ${outcomes.length} of ${SCENES.length} live discrete discovery scenes`,
  )
  printTable(
    ['#', 'Scene', 'Title', 'Gate', 'Key Live Metric'],
    outcomes.map(o => [
      String(o.index),
      o.slug,
      o.title,
      o.passed ? 'PASS' : 'FAIL',
      o.headlineMetric,
    ]),
    new Set([0]),
  )

  const passedCount = outcomes.filter(o => o.passed).length
  const allPassed = passedCount === outcomes.length
  console.log(
    `\n  OVERALL: ${allPassed ? 'PASS' : 'FAIL'} (${passedCount}/${outcomes.length} scenes passed all gates)`,
  )

  if (!allPassed) {
    process.exit(1)
  }
}

main()
