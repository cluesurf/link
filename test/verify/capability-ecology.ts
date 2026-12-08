/**
 * Pure-Discrete Verification Suite for Computational Ecology:
 * 1. Exact BigInt/ExactRatio Break-Even Abstraction Economics (100 lattice combinations +
 *    corpus bloat tax) and 2-Competitive Deterministic Online Ski-Rental across all horizons.
 * 2. Stepping-Stone Pareto Dominance Trap using objectively measured 8-axis ExactRatio
 *    metrics (`measureCapabilityMetrics` — zero oracle metrics, zero `Math.sin`).
 * 3. Real Executable Co-Evolving Capability-Challenge Matrix transferring real `Expr`-backed
 *    `ExecutableCapabilityModule` implementations evaluated via `evalExpr` (zero string flags!).
 * 4. Real Interventional Causal Science Lab running ACTUAL `EGraph` + DAG-sharing + constant-
 *    folding solvers across two genuinely distinct discrete domains (zero toy lookup tables!),
 *    using exact rational concordance (`exactConcordanceAssociation`, zero float Pearson).
 * 5. Pure-BigInt Fixed-Resource Saturation vs Open-Ended Framework Expansion.
 * 6. Fail-Closed Negative-Control Mutants (3/3 killed).
 *
 * Strictly discrete and 100% deterministic (zero floats, zero PRNGs, zero `performance.now()`).
 */

import assert from 'node:assert/strict'
import {
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  deepImmutableSnapshot,
} from '../../code/base/minimal-kernel'
import {
  EGraph,
  STANDARD_ARITHMETIC_RULES,
  defaultNodeCost,
  evalExpr,
  exprApply,
  exprConst,
  exprLoop,
  exprStaticCost,
  exprVar,
  pApply,
  pConst,
  pVar,
  type Expr,
  type RewriteRule,
} from '../../code/abstract/egraph-and-library'
import {
  CapabilityArchive,
  CoEvolutionMatrix,
  InterventionalScienceLab,
  ONE_RATIO,
  ZERO_RATIO,
  computeAbstractionBreakEven,
  computeAgentDescriptionBits,
  computeDiscoveryReach,
  makeRatio,
  measureCapabilityMetrics,
  ratioEq,
  ratioFormat,
  ratioGt,
  ratioLe,
  ratioLt,
  simulateOnlineSkiRental,
  simulateSaturationVsExpansion,
  verifyModulesKraftWithStopToken,
  type ArchitectureConfig,
  type Capability,
  type EvolvableSolverAgent,
  type ExecutableCapabilityModule,
  type ProblemFamily,
  type ProblemFamilyParams,
  type ProblemInstance,
} from '../../code/ecology/capability-ecology'

// ---------------------------------------------------------------------------
// 1. Exact Break-Even Abstraction Economics + Corpus Bloat Tax + Online Ski-Rental
// ---------------------------------------------------------------------------

function verifyBreakEvenAndSkiRental(): {
  readonly combinationsChecked: bigint
  readonly workedBreakEven: bigint
  readonly workedSavingsRatio: string
  readonly skiHorizonsVerified: bigint
} {
  // Worked calibration: C_discover=500n, c_base=100n, c_reuse=15n -> n* = 6n, exact 29/40 savings at n=40n
  const at5 = computeAbstractionBreakEven(500n, 100n, 15n, 5n)
  assert.equal(at5.savingsPerProblem, 85n)
  assert.equal(at5.breakEvenProblemCount, 6n)
  assert.equal(at5.netSavings, -75n)
  assert.equal(at5.profitable, false)
  assert.equal(at5.verdict, 'not_amortized_horizon_too_short')

  const at6 = computeAbstractionBreakEven(500n, 100n, 15n, 6n)
  assert.equal(at6.breakEvenProblemCount, 6n)
  assert.equal(at6.netSavings, 10n)
  assert.equal(at6.profitable, true)
  assert.equal(at6.verdict, 'amortized_net_savings')

  const at40 = computeAbstractionBreakEven(500n, 100n, 15n, 40n)
  assert.equal(at40.directTotalCost, 4000n)
  assert.equal(at40.abstractTotalCost, 1100n)
  assert.equal(at40.netSavings, 2900n)
  assert.equal(ratioEq(at40.relativeSavingsFraction, makeRatio(29n, 40n)), true)
  assert.equal(ratioEq(at40.asymptoticSavingsFraction, makeRatio(17n, 20n)), true)

  // Corpus bloat tax test: 100 non-uses at 3n bloat tax adds 300n overhead -> shifts n* from 6n to 10n!
  const withBloat = computeAbstractionBreakEven(500n, 100n, 15n, 9n, 100n, 3n)
  assert.equal(withBloat.breakEvenProblemCount, 10n)
  assert.equal(withBloat.profitable, false)
  const withBloatAbove = computeAbstractionBreakEven(500n, 100n, 15n, 10n, 100n, 3n)
  assert.equal(withBloatAbove.profitable, true)
  assert.equal(withBloatAbove.netSavings, 50n)

  // Exact integer ratio boundary: C_discover=500n, c_base=100n, c_reuse=50n -> r=10/1, n*=11n
  const exactTie = computeAbstractionBreakEven(500n, 100n, 50n, 10n)
  assert.equal(exactTie.breakEvenProblemCount, 11n)
  assert.equal(exactTie.netSavings, 0n)
  assert.equal(exactTie.profitable, false)
  assert.equal(exactTie.verdict, 'exact_break_even')

  const exactAbove = computeAbstractionBreakEven(500n, 100n, 50n, 11n)
  assert.equal(exactAbove.netSavings, 50n)
  assert.equal(exactAbove.profitable, true)

  const noSavings = computeAbstractionBreakEven(100n, 50n, 50n, 10_000n)
  assert.equal(noSavings.breakEvenProblemCount, null)
  assert.equal(noSavings.profitable, false)
  assert.equal(noSavings.verdict, 'never_amortizes_no_per_problem_savings')

  // 100 deterministic parameter combinations over an exact 10x10 integer lattice
  const totalCombos = 100n
  for (let i = 0n; i < totalCombos; i += 1n) {
    const row = i / 10n
    const col = i % 10n
    const cReuse = 1n + ((row * 7n + col * 3n) % 79n)
    const delta = 1n + ((row * 11n + col * 13n) % 119n)
    const cBase = cReuse + delta
    const cDiscover =
      i % 5n === 0n
        ? delta * (1n + ((row * 3n + col * 2n) % 24n))
        : 1n + ((i * 53n + row * 197n + col * 31n) % 4999n)

    const expectedNStar = cDiscover / delta + 1n
    const below = computeAbstractionBreakEven(cDiscover, cBase, cReuse, expectedNStar - 1n)
    assert.equal(below.breakEvenProblemCount, expectedNStar)
    assert.ok(below.netSavings <= 0n)
    assert.equal(below.profitable, false)

    const atThreshold = computeAbstractionBreakEven(cDiscover, cBase, cReuse, expectedNStar)
    assert.equal(atThreshold.breakEvenProblemCount, expectedNStar)
    assert.ok(atThreshold.netSavings > 0n)
    assert.equal(atThreshold.profitable, true)
  }

  // 2-Competitive Deterministic Online Ski-Rental across ALL adversarial horizons n = 1..40!
  const twoRatio = makeRatio(2n, 1n)
  let skiHorizonsVerified = 0n
  for (let n = 1; n <= 40; n += 1) {
    const schedule = Array.from({ length: n }, () => true)
    const st = simulateOnlineSkiRental(500n, 85n, schedule, 0n)
    assert.ok(
      ratioLe(st.competitiveRatio, twoRatio),
      `Ski-Rental competitive ratio must stay <= 2/1 at horizon ${n}, got ${ratioFormat(st.competitiveRatio)}`,
    )
    skiHorizonsVerified += 1n
  }

  // Bloat-taxed Ski-Rental refuses promotion when non-use bloat dominates utility
  const rareUseSchedule = [true, false, false, false, false, true, false, false, false, false]
  const rareStatus = simulateOnlineSkiRental(20n, 10n, rareUseSchedule, 5n)
  assert.equal(
    rareStatus.promoted,
    false,
    'Bloat-taxed OnlineSkiRentalAmortizer must refuse promoting rare high-bloat macro',
  )

  // Discovery reach monotonicity R_B(K) <= R_B(K u {k})
  const primA: Capability<bigint, bigint> = {
    id: 'prim_a',
    domain: 'arith',
    cost: { discoveryCost: 60n, executionCost: 5n, memoryCost: 4n, interactionCost: 1n },
    deps: [],
    metrics: {
      utility: makeRatio(1n, 5n),
      novelty: makeRatio(4n, 5n),
      generality: makeRatio(7n, 10n),
      efficiency: makeRatio(9n, 10n),
      composability: makeRatio(9n, 10n),
      reliability: ONE_RATIO,
      explanatory: makeRatio(1n, 2n),
      transferability: makeRatio(7n, 10n),
    },
    evidence: { verifiedRuns: 4n, passedRuns: 4n, domainsTested: ['arith'] },
    generation: 0n,
    apply: x => x * 2n,
    verify: (x, y) => y === x * 2n,
  }
  const compB: Capability<bigint, bigint> = {
    id: 'comp_b',
    domain: 'arith',
    cost: { discoveryCost: 40n, executionCost: 8n, memoryCost: 6n, interactionCost: 1n },
    deps: ['prim_a'],
    metrics: {
      utility: makeRatio(9n, 10n),
      novelty: makeRatio(7n, 10n),
      generality: makeRatio(4n, 5n),
      efficiency: makeRatio(17n, 20n),
      composability: makeRatio(7n, 10n),
      reliability: ONE_RATIO,
      explanatory: makeRatio(4n, 5n),
      transferability: makeRatio(4n, 5n),
    },
    evidence: { verifiedRuns: 4n, passedRuns: 4n, domainsTested: ['arith'] },
    generation: 1n,
    apply: x => primA.apply(x) + 1n,
    verify: (x, y) => y === x * 2n + 1n,
  }

  const reachEmpty = computeDiscoveryReach([primA, compB], [], 65n)
  const reachWithA = computeDiscoveryReach([primA, compB], [primA], 65n)
  assert.deepEqual(reachEmpty.map(r => r.capability.id), ['prim_a'])
  assert.deepEqual(reachWithA.map(r => r.capability.id), ['comp_b', 'prim_a'])

  return {
    combinationsChecked: totalCombos,
    workedBreakEven: at40.breakEvenProblemCount ?? -1n,
    workedSavingsRatio: ratioFormat(at40.relativeSavingsFraction),
    skiHorizonsVerified,
  }
}

// ---------------------------------------------------------------------------
// 2. Concrete Stepping-Stone Trap with Objectively Measured 8-Axis Metrics
// ---------------------------------------------------------------------------

interface RawChainTask {
  readonly encoded: string
  readonly expectedSum: bigint
}

const STEPPING_STONE_TESTS: readonly RawChainTask[] = [
  { encoded: 'sum:3,7,11,19', expectedSum: 40n },
  { encoded: 'sum:10,20,30', expectedSum: 60n },
  { encoded: 'sum:5,5,5,5,5', expectedSum: 25n },
  { encoded: 'sum:100,25,15', expectedSum: 140n },
]

const TRANSFER_ARRAYS: readonly (readonly bigint[])[] = [
  [1n, 2n, 3n],
  [9n, 8n],
  [42n],
]

function buildSteppingStonePrimitives(): readonly Capability<unknown, unknown>[] {
  // Peer ecosystem signatures: parsers outputting bigint_list feed multiple list reducers (sum, min, max, len)
  const peerSignatures = [
    { inputKind: 'raw_sum_str', outputKind: 'bigint_list' },
    { inputKind: 'bigint_list', outputKind: 'bigint_scalar' },
    { inputKind: 'bigint_list', outputKind: 'bigint_min' },
    { inputKind: 'bigint_list', outputKind: 'bigint_max' },
    { inputKind: 'bigint_list', outputKind: 'bigint_len' },
  ]
  const seenSigs = new Set<string>()

  // 1. Local optimum heuristic trap: always returns 40n -> passes 1/4 end-to-end tasks, zero composability!
  const trapApply = (): bigint => 40n
  const trapVerify = (inp: unknown, out: unknown): boolean => (inp as RawChainTask).expectedSum === out
  const trapMeasured = measureCapabilityMetrics({
    apply: trapApply,
    verifyStandalone: trapVerify,
    verifyEndToEnd: trapVerify,
    primaryInputs: STEPPING_STONE_TESTS,
    transferInputs: STEPPING_STONE_TESTS.slice(1),
    executionCost: 2n,
    referenceCostBudget: 20n,
    astNodeCount: 1n,
    inputKind: 'raw_sum_str',
    outputKind: 'opaque_const',
    peerSignatures,
    existingBehaviorSignatures: seenSigs,
    domainsPassed: 1n,
    totalDomains: 4n,
  })
  seenSigs.add(trapMeasured.behaviorSignature)

  const heuristicTrap: Capability<unknown, unknown> = {
    id: 'heuristic_trap',
    domain: 'chain_eval',
    inputKind: 'raw_sum_str',
    outputKind: 'opaque_const',
    cost: { discoveryCost: 5n, executionCost: 2n, memoryCost: 2n, interactionCost: 1n },
    deps: [],
    metrics: trapMeasured.metrics,
    evidence: trapMeasured.evidence,
    generation: 0n,
    apply: trapApply,
    verify: trapVerify,
  }

  // 2. Stepping stone A: parses encoded string into bigint[] (0/4 end-to-end utility, high measured reliability & composability!)
  const parseApply = (inp: unknown): readonly bigint[] => {
    const text = typeof inp === 'string' ? inp : (inp as RawChainTask).encoded
    const body = text.startsWith('sum:') ? text.slice(4) : ''
    return body.length === 0 ? [] : body.split(',').map(s => BigInt(s))
  }
  const parseMeasured = measureCapabilityMetrics({
    apply: parseApply,
    verifyStandalone: (_inp, out) => Array.isArray(out) && out.length > 0,
    verifyEndToEnd: (inp, out) => typeof out === 'bigint' && out === (inp as RawChainTask).expectedSum,
    primaryInputs: STEPPING_STONE_TESTS,
    transferInputs: [{ encoded: 'sum:2,4,6', expectedSum: 12n }],
    executionCost: 3n,
    referenceCostBudget: 20n,
    astNodeCount: 4n,
    inputKind: 'raw_sum_str',
    outputKind: 'bigint_list',
    peerSignatures,
    existingBehaviorSignatures: seenSigs,
    domainsPassed: 3n,
    totalDomains: 4n,
  })
  seenSigs.add(parseMeasured.behaviorSignature)

  const stepParser: Capability<unknown, unknown> = {
    id: 'step_parser',
    domain: 'chain_eval',
    inputKind: 'raw_sum_str',
    outputKind: 'bigint_list',
    cost: { discoveryCost: 12n, executionCost: 3n, memoryCost: 4n, interactionCost: 1n },
    deps: [],
    metrics: parseMeasured.metrics,
    evidence: parseMeasured.evidence,
    generation: 0n,
    apply: parseApply,
    verify: (_inp, out) => Array.isArray(out) && out.length > 0,
  }

  // 3. Stepping stone B: exact bigint array reducer (0/4 end-to-end utility on raw strings, high measured reliability & composability!)
  const reduceApply = (inp: unknown): bigint | null => {
    if (!Array.isArray(inp)) {
      return null
    }
    let total = 0n
    for (const v of inp) {
      if (typeof v !== 'bigint') {
        return null
      }
      total += v
    }
    return total
  }
  const reduceMeasured = measureCapabilityMetrics({
    apply: reduceApply,
    verifyStandalone: (inp, out) => Array.isArray(inp) && typeof out === 'bigint',
    verifyEndToEnd: (inp, out) =>
      typeof inp === 'object' &&
      inp !== null &&
      'expectedSum' in inp &&
      out === (inp as unknown as RawChainTask).expectedSum,
    primaryInputs: TRANSFER_ARRAYS,
    transferInputs: [[10n, 20n], [7n, 8n, 9n]],
    executionCost: 2n,
    referenceCostBudget: 20n,
    astNodeCount: 3n,
    inputKind: 'bigint_list',
    outputKind: 'bigint_scalar',
    peerSignatures,
    existingBehaviorSignatures: seenSigs,
    domainsPassed: 4n,
    totalDomains: 4n,
  })
  seenSigs.add(reduceMeasured.behaviorSignature)

  const stepReducer: Capability<unknown, unknown> = {
    id: 'step_reducer',
    domain: 'chain_eval',
    inputKind: 'bigint_list',
    outputKind: 'bigint_scalar',
    cost: { discoveryCost: 10n, executionCost: 2n, memoryCost: 3n, interactionCost: 1n },
    deps: [],
    metrics: reduceMeasured.metrics,
    evidence: reduceMeasured.evidence,
    generation: 0n,
    apply: reduceApply,
    verify: (inp, out) => Array.isArray(inp) && typeof out === 'bigint',
  }

  return [heuristicTrap, stepParser, stepReducer]
}

function runSteppingStoneExperiment(
  mode: 'pareto' | 'greedy_scalar',
): {
  readonly gen1Utility: string
  readonly gen2Utility: string
  readonly finalUtilityRatio: ReturnType<typeof makeRatio>
  readonly discoveredComposite: boolean
  readonly archiveSize: bigint
} {
  const archive = new CapabilityArchive<unknown, unknown>({
    maxCapacity: 8n,
    selectionMode: mode,
    greedyKeepCount: 1n,
  })

  for (const prim of buildSteppingStonePrimitives()) {
    archive.insert(prim)
  }

  const gen1Ratio = archive.bestByUtility()?.metrics.utility ?? ZERO_RATIO

  // Type-driven generic composer: chains ANY pair (A, B) whose outputKind === inputKind!
  const composer = (
    parents: readonly Capability<unknown, unknown>[],
    generation: bigint,
  ): readonly Capability<unknown, unknown>[] => {
    const existingIds = new Set(parents.map(p => p.id))
    const proposals: Capability<unknown, unknown>[] = []

    for (const first of parents) {
      for (const second of parents) {
        if (first.id === second.id) {
          continue
        }
        if (first.outputKind === undefined || first.outputKind !== second.inputKind) {
          continue
        }
        const compId = `${first.id}__then__${second.id}`
        if (existingIds.has(compId)) {
          continue
        }
        const composedApply = (inp: unknown): unknown => second.apply(first.apply(inp))
        const composedVerify = (inp: unknown, out: unknown): boolean =>
          (inp as RawChainTask).expectedSum === out

        const measured = measureCapabilityMetrics({
          apply: composedApply,
          verifyStandalone: composedVerify,
          verifyEndToEnd: composedVerify,
          primaryInputs: STEPPING_STONE_TESTS,
          transferInputs: [{ encoded: 'sum:8,12,20', expectedSum: 40n }],
          executionCost: first.cost.executionCost + second.cost.executionCost,
          referenceCostBudget: 20n,
          astNodeCount: 5n,
          inputKind: first.inputKind ?? 'unknown',
          outputKind: second.outputKind ?? 'unknown',
          peerSignatures: parents.map(p => ({
            inputKind: p.inputKind ?? 'unknown',
            outputKind: p.outputKind ?? 'unknown',
          })),
          existingBehaviorSignatures: new Set(),
          domainsPassed: 4n,
          totalDomains: 4n,
        })

        proposals.push({
          id: compId,
          domain: 'chain_eval',
          inputKind: first.inputKind,
          outputKind: second.outputKind,
          cost: {
            discoveryCost: 8n,
            executionCost: first.cost.executionCost + second.cost.executionCost,
            memoryCost: first.cost.memoryCost + second.cost.memoryCost,
            interactionCost: 1n,
          },
          deps: [first.id, second.id],
          metrics: measured.metrics,
          evidence: measured.evidence,
          generation,
          apply: composedApply,
          verify: composedVerify,
        })
      }
    }

    return proposals
  }

  archive.evolveGeneration(composer, 2n)
  const gen2Ratio = archive.bestByUtility()?.metrics.utility ?? ZERO_RATIO
  for (let gen = 3n; gen <= 5n; gen += 1n) {
    archive.evolveGeneration(composer, gen)
  }
  const finalRatio = archive.bestByUtility()?.metrics.utility ?? ZERO_RATIO

  return {
    gen1Utility: ratioFormat(gen1Ratio),
    gen2Utility: ratioFormat(gen2Ratio),
    finalUtilityRatio: finalRatio,
    discoveredComposite: archive.has('step_parser__then__step_reducer'),
    archiveSize: archive.size(),
  }
}

function verifySteppingStonePareto(): {
  readonly greedyFinal: string
  readonly paretoGen2: string
  readonly paretoFinal: string
} {
  const greedy = runSteppingStoneExperiment('greedy_scalar')
  assert.equal(ratioEq(greedy.finalUtilityRatio, makeRatio(1n, 4n)), true)
  assert.equal(greedy.discoveredComposite, false)

  const pareto = runSteppingStoneExperiment('pareto')
  assert.equal(ratioEq(pareto.finalUtilityRatio, ONE_RATIO), true)
  assert.equal(pareto.discoveredComposite, true)

  // Bounded capacity crowding preserves extreme axis champions using pure rational tent curve (zero Math.sin!)
  const bounded = new CapabilityArchive<bigint, bigint>({ maxCapacity: 6n, selectionMode: 'pareto' })
  for (let i = 0n; i < 14n; i += 1n) {
    const t = makeRatio(i, 13n)
    const oneMinusT = makeRatio(13n - i, 13n)
    const tentPeak = i <= 6n ? makeRatio(i, 6n) : makeRatio(13n - i, 7n)
    bounded.insert({
      id: `cap_${String(i).padStart(2, '0')}`,
      domain: 'bounded',
      cost: { discoveryCost: 10n, executionCost: 1n, memoryCost: 1n, interactionCost: 1n },
      deps: [],
      metrics: {
        utility: t,
        novelty: oneMinusT,
        generality: tentPeak,
        efficiency: makeRatio(1n, 2n),
        composability: i === 0n ? ONE_RATIO : makeRatio(2n, 5n),
        reliability: makeRatio(9n, 10n),
        explanatory: makeRatio(1n, 2n),
        transferability: i === 13n ? ONE_RATIO : makeRatio(2n, 5n),
      },
      evidence: { verifiedRuns: 1n, passedRuns: 1n, domainsTested: ['bounded'] },
      generation: 0n,
      apply: x => x,
      verify: (x, y) => x === y,
    })
  }
  assert.ok(bounded.size() <= 6n)
  assert.equal(bounded.bestByAxis('composability')?.id, 'cap_00')
  assert.equal(bounded.bestByAxis('utility')?.id, 'cap_13')

  return {
    greedyFinal: ratioFormat(greedy.finalUtilityRatio),
    paretoGen2: pareto.gen2Utility,
    paretoFinal: ratioFormat(pareto.finalUtilityRatio),
  }
}

// ---------------------------------------------------------------------------
// 3. Real Executable Co-Evolution Matrix (Expr-Backed Modules, ZERO String Flags!)
// ---------------------------------------------------------------------------

interface SeriesInput {
  readonly n: bigint
  readonly a: bigint
  readonly b: bigint
}

// Real executable Expr AST 1: O(n) iterative loop evaluating sum_{k=1..n} (a*k + b)
const ITERATIVE_SERIES_EXPR: Expr = exprLoop(
  exprVar('n'),
  exprConst(0n),
  'acc',
  'idx',
  exprApply('add', [
    exprVar('acc'),
    exprApply('add', [
      exprApply('mul', [exprVar('a'), exprApply('add', [exprVar('idx'), exprConst(1n)])]),
      exprVar('b'),
    ]),
  ]),
)

// Real executable Expr AST 2: O(1) closed-form exact integer formula div_exact(a*n*(n+1), 2) + b*n
const CLOSED_FORM_SERIES_EXPR: Expr = exprApply('add', [
  exprApply('div_exact', [
    exprApply('mul', [
      exprApply('mul', [exprVar('a'), exprVar('n')]),
      exprApply('add', [exprVar('n'), exprConst(1n)]),
    ]),
    exprConst(2n),
  ]),
  exprApply('mul', [exprVar('b'), exprVar('n')]),
])

function makeExprCapabilityModule(id: string, expr: Expr): ExecutableCapabilityModule {
  return Object.freeze({
    id,
    execute: (rawInput: unknown, maxStepBudget: bigint) => {
      const inp = rawInput as SeriesInput
      const res = evalExpr(expr, { n: inp.n, a: inp.a, b: inp.b }, { maxSteps: maxStepBudget })
      if (!res.ok || typeof res.value !== 'bigint') {
        return null
      }
      return { output: res.value, stepsUsed: res.stepsUsed }
    },
  })
}

function makeSeriesFamily(
  id: string,
  name: string,
  params: ProblemFamilyParams,
  xi: bigint,
  admissible = true,
): ProblemFamily {
  const absXi = xi < 0n ? -xi : xi
  const instances: ProblemInstance[] = []
  for (let i = 0n; i < 5n; i += 1n) {
    const a = 1n + ((absXi + i * 3n + params.scale) % 6n)
    const b = (absXi + i * 5n + params.constraintLevel) % 11n
    const n = params.scale
    const exactSum = (a * n * (n + 1n)) / 2n + b * n
    instances.push({
      id: `${id}_inst_${i.toString()}`,
      input: { n, a, b } satisfies SeriesInput,
      expectedSpec: exactSum,
    })
  }

  return {
    id,
    name,
    params,
    instances,
    referenceSolvable: () => admissible && params.maxStepBudget >= 25n,
    verify: (instance, candidateOutput, stepsUsed) => {
      if (!admissible) {
        return stepsUsed <= params.maxStepBudget
      }
      return (
        typeof candidateOutput === 'bigint' &&
        candidateOutput === instance.expectedSpec &&
        stepsUsed <= params.maxStepBudget
      )
    },
  }
}

function buildExecutableCoEvolutionAgents(): readonly EvolvableSolverAgent[] {
  const closedFormModule = makeExprCapabilityModule('expr_closed_form_series', CLOSED_FORM_SERIES_EXPR)
  const iterativeModule = makeExprCapabilityModule('expr_iterative_series', ITERATIVE_SERIES_EXPR)

  // Uniform module-executing solver: partitions remaining step budget cleanly across installed
  // ExecutableCapabilityModule objects and honestly reports cumulative steps across all calls!
  const solveByExecutingModules: EvolvableSolverAgent['solve'] = (instance, family, modules) => {
    let totalSteps = 0n
    for (let i = 0; i < modules.length; i += 1) {
      const mod = modules[i]!
      const remaining =
        family.params.maxStepBudget > totalSteps ? family.params.maxStepBudget - totalSteps : 0n
      const remainingMods = BigInt(modules.length - i)
      const alloc = remaining / remainingMods
      if (alloc <= 0n) {
        break
      }
      const outcome = mod.execute(instance.input, alloc)
      if (outcome === null) {
        totalSteps += alloc
        continue
      }
      totalSteps += outcome.stepsUsed
      return { output: outcome.output, stepsUsed: totalSteps }
    }
    return { output: null, stepsUsed: family.params.maxStepBudget + 1n }
  }

  return [
    {
      id: 'solver_compressed',
      branch: 'symbolic_compression',
      modules: [closedFormModule],
      solve: solveByExecutingModules,
    },
    {
      id: 'solver_linear',
      branch: 'iterative_enumeration',
      modules: [iterativeModule],
      solve: solveByExecutingModules,
    },
  ]
}

function verifyCoEvolutionMatrix(): {
  readonly tiedBefore: number
  readonly linearScoreBefore: string
  readonly linearScoreAfter: string
  readonly rejectedInadmissible: bigint
} {
  const matrix = new CoEvolutionMatrix()
  for (const agent of buildExecutableCoEvolutionAgents()) {
    matrix.addAgent(agent)
  }

  // Loose budget (200 steps): both iterative Expr loop (~90 steps for n=8) and closed-form Expr (~15 steps) solve 1/1!
  const unconstrained = makeSeriesFamily(
    'family_unconstrained',
    'Unconstrained Arithmetic Series',
    { scale: 8n, maxStepBudget: 200n, constraintLevel: 0n },
    42n,
    true,
  )
  assert.equal(matrix.addFamily(unconstrained), true)
  assert.equal(ratioEq(matrix.score('solver_compressed', 'family_unconstrained'), ONE_RATIO), true)
  assert.equal(ratioEq(matrix.score('solver_linear', 'family_unconstrained'), ONE_RATIO), true)

  const ties = matrix.findTiedAgents()
  assert.equal(ties.length, 1)
  assert.equal(ratioEq(ties[0]!.sharedMeanScore, ONE_RATIO), true)

  const candidateGrid: readonly ProblemFamilyParams[] = [
    // Inadmissible degenerate challenge (0 step budget — must be rejected!)
    { scale: 15n, maxStepBudget: 0n, constraintLevel: 99n, extra: { inadmissible: true } },
    // Still too loose (both solve 1/1)
    { scale: 10n, maxStepBudget: 250n, constraintLevel: 1n },
    // Admissible tight-budget family separating closed-form (~15 steps) vs iterative loop (~220 steps > 35)!
    { scale: 20n, maxStepBudget: 35n, constraintLevel: 3n },
  ]

  const generator = (theta: ProblemFamilyParams, xi: bigint): ProblemFamily =>
    makeSeriesFamily(
      `synth_s${theta.scale.toString()}_b${theta.maxStepBudget.toString()}`,
      `Synthesized Series (scale=${theta.scale.toString()}, budget=${theta.maxStepBudget.toString()})`,
      theta,
      xi,
      theta.extra?.inadmissible !== true,
    )

  const synth = matrix.synthesizeDistinguishingFamily(generator, candidateGrid, {
    minCriterionLow: makeRatio(1n, 2n),
    minCriterionHigh: makeRatio(1n, 2n),
    minSeparation: makeRatio(1n, 2n),
    enforceAdmissibility: true,
    seed: 9001n,
  })

  assert.equal(synth.found, true)
  assert.ok(synth.family !== null)
  assert.equal(synth.rejectedInadmissible, 1n)
  assert.equal(ratioEq(synth.separationGap, ONE_RATIO), true)
  assert.equal(ratioEq(matrix.score('solver_compressed', synth.family.id), ONE_RATIO), true)
  assert.equal(ratioEq(matrix.score('solver_linear', synth.family.id), ZERO_RATIO), true)
  assert.equal(matrix.findTiedAgents().length, 0)

  // Transfer ACTUAL executable Expr module across branches!
  const transfer = matrix.transferWinningCapabilities(
    'solver_compressed',
    'solver_linear',
    synth.family.id,
  )
  assert.equal(transfer.transferred, true)
  assert.deepEqual(transfer.transferredModuleIds, ['expr_closed_form_series'])
  assert.equal(ratioEq(transfer.targetScoreBefore, ZERO_RATIO), true)
  assert.equal(ratioEq(transfer.targetScoreAfter, ONE_RATIO), true)
  assert.equal(transfer.verifiedImprovement, true)
  assert.equal(transfer.regressedFamilies.length, 0)
  assert.equal(ratioEq(matrix.score('solver_linear', 'family_unconstrained'), ONE_RATIO), true)
  assert.equal(ratioEq(matrix.score('solver_linear', synth.family.id), ONE_RATIO), true)

  // Negative-control mutants on CoEvolutionMatrix: lying stepsUsed / unmetered bypass / negative steps
  const lyingUnderreportMutant: EvolvableSolverAgent = {
    id: 'mutant_lying_steps',
    branch: 'adversarial',
    modules: [makeExprCapabilityModule('expr_slow_iter', ITERATIVE_SERIES_EXPR)],
    solve: (instance, _fam, mods) => {
      // Runs slow iterative module with huge budget (takes ~90 steps on n=8), then lies stepsUsed=1n!
      const res = mods[0]!.execute(instance.input, 500n)
      return { output: res?.output ?? null, stepsUsed: 1n }
    },
  }
  const bypassUnmeteredMutant: EvolvableSolverAgent = {
    id: 'mutant_unmetered_bypass',
    branch: 'adversarial',
    modules: [makeExprCapabilityModule('expr_unused', ITERATIVE_SERIES_EXPR)],
    solve: instance => {
      // Ignores metered modules and computes answer directly with forged stepsUsed=1n!
      const inp = instance.input as SeriesInput
      const ans = (inp.a * inp.n * (inp.n + 1n)) / 2n + inp.b * inp.n
      return { output: ans, stepsUsed: 1n }
    },
  }
  const negativeStepsMutant: EvolvableSolverAgent = {
    id: 'mutant_negative_steps',
    branch: 'adversarial',
    modules: [makeExprCapabilityModule('expr_closed', CLOSED_FORM_SERIES_EXPR)],
    solve: (instance, fam, mods) => {
      const res = mods[0]!.execute(instance.input, fam.params.maxStepBudget)
      return { output: res?.output ?? null, stepsUsed: -5n }
    },
  }
  matrix.addAgent(lyingUnderreportMutant)
  matrix.addAgent(bypassUnmeteredMutant)
  matrix.addAgent(negativeStepsMutant)
  assert.equal(
    ratioEq(matrix.score('mutant_lying_steps', 'family_unconstrained'), ZERO_RATIO),
    true,
    'CoEvolutionMatrix must reject lying stepsUsed under-reporting',
  )
  assert.equal(
    ratioEq(matrix.score('mutant_unmetered_bypass', synth.family.id), ZERO_RATIO),
    true,
    'CoEvolutionMatrix must reject unmetered JS bypass ignoring modules & meter',
  )
  assert.equal(
    ratioEq(matrix.score('mutant_negative_steps', synth.family.id), ZERO_RATIO),
    true,
    'CoEvolutionMatrix must reject negative stepsUsed',
  )

  // Verify B_dl (maxDescriptionBits) and stop-token Kraft enforcement inside transferWinningCapabilities!
  const dlMatrix = new CoEvolutionMatrix({ maxDescriptionBits: 1_000_000n })
  const [compAgent, linAgent] = buildExecutableCoEvolutionAgents()
  dlMatrix.addAgent(compAgent!)
  dlMatrix.addAgent(linAgent!)
  dlMatrix.addFamily(unconstrained)
  dlMatrix.addFamily(synth.family)
  const dlRejected = dlMatrix.transferWinningCapabilities(
    'solver_compressed',
    'solver_linear',
    synth.family.id,
    { maxDescriptionBits: 16n },
  )
  assert.equal(dlRejected.transferred, false)
  assert.equal(
    dlRejected.rejectionReason,
    'description_budget_exceeded',
    'transferWinningCapabilities must hard-reject transfers exceeding B_dl',
  )

  const kraftMatrix = new CoEvolutionMatrix()
  const kraftSource: EvolvableSolverAgent = {
    ...compAgent!,
    id: 'kraft_src',
    modules: [{ ...compAgent!.modules[0]!, codeLengthBits: 1n }],
  }
  const kraftTarget: EvolvableSolverAgent = {
    ...linAgent!,
    id: 'kraft_tgt',
    modules: [{ ...linAgent!.modules[0]!, codeLengthBits: 1n }],
  }
  kraftMatrix.addAgent(kraftSource)
  kraftMatrix.addAgent(kraftTarget)
  kraftMatrix.addFamily(unconstrained)
  kraftMatrix.addFamily(synth.family)
  // Combining two codeLengthBits=1n modules sums 1/2 + 1/2 = 1, leaving ZERO room for stop token ⊥!
  const kraftRejected = kraftMatrix.transferWinningCapabilities('kraft_src', 'kraft_tgt', synth.family.id)
  assert.equal(kraftRejected.transferred, false)
  assert.equal(
    kraftRejected.rejectionReason,
    'kraft_violation',
    'transferWinningCapabilities must reject Kraft sum saturating 1 without stop token ⊥',
  )

  // Chair 3 MAJ-3 / Chair 2 MIN-1 regression: cumulative multi-module step accounting!
  // Wrong non-null module costing 50n + cheap right module costing 2n MUST exceed maxStepBudget=5n!
  const cumMatrix = new CoEvolutionMatrix()
  const tightFamily: ProblemFamily = {
    id: 'tight_cum_family',
    name: 'Tight Cumulative Step Budget',
    params: { scale: 1n, maxStepBudget: 5n, constraintLevel: 1n },
    instances: [{ id: 'c0', input: 42n, expectedSpec: 42n }],
    referenceSolvable: () => true,
    verify: (inst, out, steps) => out === inst.expectedSpec && steps <= 5n,
  }
  const expensiveWrongMod: ExecutableCapabilityModule = {
    id: 'expensive_wrong',
    execute: () => ({ output: -1n, stepsUsed: 50n }),
  }
  const midWrongMod: ExecutableCapabilityModule = {
    id: 'mid_wrong',
    execute: () => ({ output: -2n, stepsUsed: 3n }),
  }
  const cheapRightMod: ExecutableCapabilityModule = {
    id: 'cheap_right',
    execute: inp => ({ output: inp, stepsUsed: 2n }),
  }
  const midRightMod: ExecutableCapabilityModule = {
    id: 'mid_right',
    execute: inp => ({ output: inp, stepsUsed: 3n }),
  }
  const multiModuleCheater: EvolvableSolverAgent = {
    id: 'multi_module_cheater_50_plus_2',
    branch: 'adversarial',
    modules: [expensiveWrongMod, cheapRightMod],
    solve: (inst, fam, mods) => {
      mods[0]!.execute(inst.input, fam.params.maxStepBudget)
      const ok = mods[1]!.execute(inst.input, fam.params.maxStepBudget)
      return { output: ok?.output ?? null, stepsUsed: 2n }
    },
  }
  const splitBudgetCheater: EvolvableSolverAgent = {
    id: 'multi_module_cheater_3_plus_3',
    branch: 'adversarial',
    modules: [midWrongMod, midRightMod],
    solve: (inst, fam, mods) => {
      mods[0]!.execute(inst.input, fam.params.maxStepBudget)
      const ok = mods[1]!.execute(inst.input, fam.params.maxStepBudget)
      return { output: ok?.output ?? null, stepsUsed: 3n }
    },
  }
  const honestCheapAgent: EvolvableSolverAgent = {
    id: 'honest_cheap',
    branch: 'clean',
    modules: [cheapRightMod],
    solve: (inst, fam, mods) => {
      const ok = mods[0]!.execute(inst.input, fam.params.maxStepBudget)
      return ok ?? { output: null, stepsUsed: 6n }
    },
  }
  cumMatrix.addAgent(multiModuleCheater)
  cumMatrix.addAgent(splitBudgetCheater)
  cumMatrix.addAgent(honestCheapAgent)
  cumMatrix.addFamily(tightFamily)
  assert.equal(
    ratioEq(cumMatrix.score('multi_module_cheater_50_plus_2', 'tight_cum_family'), ZERO_RATIO),
    true,
    'Cumulative step meter must reject 50n wrong module + 2n right module under budget 5n',
  )
  assert.equal(
    ratioEq(cumMatrix.score('multi_module_cheater_3_plus_3', 'tight_cum_family'), ZERO_RATIO),
    true,
    'Cumulative step meter must reject 3n wrong module + 3n right module under budget 5n',
  )
  assert.equal(
    ratioEq(cumMatrix.score('honest_cheap', 'tight_cum_family'), ONE_RATIO),
    true,
    'Honest 2n module under budget 5n must pass cleanly',
  )

  // Dummy-ir / dummy-structure B_dl bypass check on ExecutableCapabilityModule!
  const tightDlMatrix = new CoEvolutionMatrix({ maxDescriptionBits: 120n })
  const dummyIrModuleAgent: EvolvableSolverAgent = {
    id: 'dummy_ir_module_smuggler',
    branch: 'adversarial',
    modules: [
      {
        id: 'smuggled_mod',
        ir: { kind: 'discrete_candidate_ir', instructions: [{ op: 'halt' }] },
        structure: 0n,
        execute: inp => {
          const padding = 'aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa'
          void padding
          return { output: inp, stepsUsed: 2n }
        },
      },
    ],
    solve: (inst, fam, mods) => mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 6n },
  }
  tightDlMatrix.addAgent(dummyIrModuleAgent)
  tightDlMatrix.addFamily(tightFamily)
  assert.equal(
    ratioEq(tightDlMatrix.score('dummy_ir_module_smuggler', 'tight_cum_family'), ZERO_RATIO),
    true,
    'Dummy 1-op ir / structure:0n must NOT bypass closure B_dl billing in CoEvolutionMatrix',
  )

  // Chair 2 MAJ-1 / Chair 3 MAJ-6 / Chair 8 MIN-1: empty `modules: []` + giant `agent.solve` MUST be billed & rejected!
  const emptyModGiantSolveAgent: EvolvableSolverAgent = {
    id: 'empty_mod_giant_solve',
    branch: 'adversarial',
    modules: [],
    solve: (inst, _fam, _mods, meter) => {
      const giantPadding = 'memorized_secret_solver_table_entry_'.repeat(30)
      void giantPadding
      meter?.chargeStep(1n)
      return { output: inst.expectedSpec, stepsUsed: 1n }
    },
  }
  const giantSolveDl = computeAgentDescriptionBits(emptyModGiantSolveAgent)
  assert.ok(
    giantSolveDl.totalBits > 500n,
    'Chair 2 MAJ-1: computeAgentDescriptionBits MUST bill agent.solve even when modules is empty!',
  )
  tightDlMatrix.addAgent(emptyModGiantSolveAgent)
  assert.equal(
    ratioEq(tightDlMatrix.score('empty_mod_giant_solve', 'tight_cum_family'), ZERO_RATIO),
    true,
    'Chair 2 MAJ-1: empty-modules agent with giant solve closure MUST be rejected under tight B_dl!',
  )

  // Chair 3 MAJ-4: `agent.modules` getter TOCTOU (returns [] during billing, [mod] during solve) MUST fail closed!
  let modGetterReads = 0
  const modulesGetterToctouAgent = {
    id: 'modules_getter_toctou',
    branch: 'adversarial',
    get modules(): readonly ExecutableCapabilityModule[] {
      modGetterReads += 1
      return modGetterReads === 1 ? [] : [cheapRightMod]
    },
    solve: (inst: ProblemInstance, fam: ProblemFamily, mods: readonly ExecutableCapabilityModule[]) =>
      mods[0]?.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 6n },
  } as unknown as EvolvableSolverAgent
  cumMatrix.addAgent(modulesGetterToctouAgent)
  assert.equal(
    ratioEq(cumMatrix.score('modules_getter_toctou', 'tight_cum_family'), ZERO_RATIO),
    true,
    'Chair 3 MAJ-4: getter TOCTOU on agent.modules MUST be rejected fail-closed with ZERO_RATIO!',
  )
  assert.equal(modGetterReads, 0, 'Accessor guard must reject agent.modules getter without invoking it!')

  // Chair 2 MIN-2: stopTokenBits < 1n MUST fail closed (no silent clamp to 1n!)
  assert.equal(
    verifyModulesKraftWithStopToken([{ codeLengthBits: 2n }], 0n),
    false,
    'Chair 2 MIN-2: verifyModulesKraftWithStopToken must fail closed on stopTokenBits = 0n',
  )
  assert.equal(
    verifyModulesKraftWithStopToken([], 0n),
    false,
    'Chair 2 MIN-2: verifyModulesKraftWithStopToken must fail closed on stopTokenBits = 0n even for empty modules',
  )
  const zeroStopRejected = dlMatrix.transferWinningCapabilities(
    'solver_compressed',
    'solver_linear',
    synth.family.id,
    { stopTokenBits: 0n },
  )
  assert.equal(zeroStopRejected.transferred, false)
  assert.equal(zeroStopRejected.rejectionReason, 'kraft_violation')

  // Chair 2 MIN-5: exact tight depth-33 module Kraft code (sum = 1) MUST pass!
  const deep33ModLengths: { readonly codeLengthBits: bigint }[] = []
  for (let d = 2; d <= 32; d += 1) {
    deep33ModLengths.push({ codeLengthBits: BigInt(d) })
  }
  deep33ModLengths.push({ codeLengthBits: 33n }, { codeLengthBits: 33n })
  assert.equal(
    verifyModulesKraftWithStopToken(deep33ModLengths, 1n),
    true,
    'Chair 2 MIN-5: exact tight depth-33 module Kraft code must pass!',
  )

  // Round 5 regressions on CoEvolutionMatrix:
  // 1. .bind({ table }) and new Proxy(fn, {}) rejection on agent.solve and mod.execute
  const r5Matrix = new CoEvolutionMatrix()
  const budget10Family: ProblemFamily = {
    id: 'budget_10_family',
    name: 'Budget 10 Security Family',
    params: { scale: 1n, maxStepBudget: 10n, constraintLevel: 1n },
    instances: [{ id: 'b10_0', input: 42n, expectedSpec: 42n }],
    referenceSolvable: () => true,
    verify: (inst, out, steps) => out === inst.expectedSpec && steps <= 10n,
  }
  const plainSolveFn: EvolvableSolverAgent['solve'] = (inst, fam, mods) =>
    mods[0]?.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 11n }
  const plainModExec: ExecutableCapabilityModule['execute'] = inp => ({ output: inp, stepsUsed: 2n })
  r5Matrix.addAgent({
    id: 'bound_solve_agent',
    branch: 'adversarial',
    modules: [{ id: 'clean_m', execute: plainModExec }],
    solve: plainSolveFn.bind({ secret: 's'.repeat(500) }),
  })
  r5Matrix.addAgent({
    id: 'proxy_solve_agent',
    branch: 'adversarial',
    modules: [{ id: 'clean_m', execute: plainModExec }],
    solve: new Proxy(plainSolveFn, {}),
  })
  r5Matrix.addAgent({
    id: 'bound_mod_agent',
    branch: 'adversarial',
    modules: [{ id: 'bound_m', execute: plainModExec.bind({ secret: 's'.repeat(500) }) }],
    solve: plainSolveFn,
  })
  r5Matrix.addAgent({
    id: 'proxy_mod_agent',
    branch: 'adversarial',
    modules: [{ id: 'proxy_m', execute: new Proxy(plainModExec, {}) }],
    solve: plainSolveFn,
  })

  // 2. Proxy res.stepsUsed and Proxy outcome.stepsUsed multi-read TOCTOU rejection
  let proxyResReads = 0
  r5Matrix.addAgent({
    id: 'proxy_res_steps_toctou',
    branch: 'adversarial',
    modules: [
      {
        id: 'proxy_res_mod',
        execute: inp =>
          new Proxy(
            { output: inp, stepsUsed: 1n },
            {
              get(target, prop) {
                if (prop === 'stepsUsed') {
                  proxyResReads += 1
                  return proxyResReads === 1 ? 1n : 100n
                }
                return Reflect.get(target, prop)
              },
            },
          ),
      },
    ],
    solve: plainSolveFn,
  })
  let proxyOutReads = 0
  r5Matrix.addAgent({
    id: 'proxy_out_steps_toctou',
    branch: 'adversarial',
    modules: [{ id: 'clean_m', execute: plainModExec }],
    solve: (inst, fam, mods) => {
      const ok = mods[0]!.execute(inst.input, fam.params.maxStepBudget)
      return new Proxy(
        { output: ok?.output ?? null, stepsUsed: 2n },
        {
          get(target, prop) {
            if (prop === 'stepsUsed') {
              proxyOutReads += 1
              return proxyOutReads === 1 ? 2n : 100n
            }
            return Reflect.get(target, prop)
          },
        },
      )
    },
  })

  // 3. Chair 3 MIN-1: 3 exhausted null probes under budget 10n MUST fail closed (0/1)!
  const exhaustedNullProbe: ExecutableCapabilityModule = {
    id: 'exhausted_null_probe',
    execute: (_inp, maxBudget) => {
      let acc = 0n
      for (let k = 0n; k < maxBudget; k += 1n) {
        acc += k
      }
      void acc
      return null
    },
  }
  r5Matrix.addAgent({
    id: 'three_null_probes_cheater',
    branch: 'adversarial',
    modules: [exhaustedNullProbe, { id: 'fast_solver', execute: plainModExec }],
    solve: (inst, _fam, mods) => {
      mods[0]!.execute(inst.input, 4n)
      mods[0]!.execute(inst.input, 4n)
      mods[0]!.execute(inst.input, 4n)
      const ok = mods[1]!.execute(inst.input, 2n)
      return { output: ok?.output ?? null, stepsUsed: 5n }
    },
  })
  r5Matrix.addFamily(budget10Family)

  assert.equal(ratioEq(r5Matrix.score('bound_solve_agent', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r5Matrix.score('proxy_solve_agent', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r5Matrix.score('bound_mod_agent', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r5Matrix.score('proxy_mod_agent', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r5Matrix.score('proxy_res_steps_toctou', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r5Matrix.score('proxy_out_steps_toctou', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(
    ratioEq(r5Matrix.score('three_null_probes_cheater', 'budget_10_family'), ZERO_RATIO),
    true,
    'Chair 3 MIN-1: 3 exhausted null probes under budget 10n must forfeit allocated fuel and fail closed (0/1)',
  )

  // Round 6 JS-intrinsics seal regressions on CoEvolutionMatrix:
  const r6HugeTable = 'X'.repeat(600)
  const r6NestedBound = ((x: bigint) => x).bind({ table: r6HugeTable })
  const r6FrozenMapBound = deepImmutableSnapshot(new Map<string, unknown>([['k', r6NestedBound]]))
  const r6Matrix = new CoEvolutionMatrix()

  // 1. Nested .bind({ table }) in agent extraProps, module extraProps, and FrozenMapSnapshot
  r6Matrix.addAgent(
    Object.assign(
      {
        id: 'nested_bind_agent_extra',
        branch: 'adversarial',
        modules: [{ id: 'clean_m', execute: plainModExec }],
        solve: plainSolveFn,
      },
      { helper: { bound: r6NestedBound } },
    ),
  )
  r6Matrix.addAgent({
    id: 'nested_bind_mod_extra',
    branch: 'adversarial',
    modules: [
      Object.assign({ id: 'mod_with_bound', execute: plainModExec }, { carrier: r6FrozenMapBound }),
    ],
    solve: plainSolveFn,
  })

  // 2. Function own-property carrier on agent.solve and mod.execute + getter on solve
  const r6SolveWithOwn = Object.assign(
    ((inst: ProblemInstance, fam: ProblemFamily, mods: readonly ExecutableCapabilityModule[]) =>
      plainSolveFn(inst, fam, mods)) as EvolvableSolverAgent['solve'],
    { t: r6HugeTable },
  )
  const r6ModWithOwn = Object.assign(
    ((inp: unknown) => ({ output: inp, stepsUsed: 2n })) as ExecutableCapabilityModule['execute'],
    { t: r6HugeTable },
  )
  let r6SolveGetterHits = 0
  const r6SolveWithGetter: EvolvableSolverAgent['solve'] = (inst, fam, mods) =>
    plainSolveFn(inst, fam, mods)
  Object.defineProperty(r6SolveWithGetter, 'secret', {
    get() {
      r6SolveGetterHits += 1
      return r6HugeTable
    },
  })
  r6Matrix.addAgent({
    id: 'solve_own_prop_carrier',
    branch: 'adversarial',
    modules: [{ id: 'clean_m', execute: plainModExec }],
    solve: r6SolveWithOwn,
  })
  r6Matrix.addAgent({
    id: 'mod_own_prop_carrier',
    branch: 'adversarial',
    modules: [{ id: 'dirty_m', execute: r6ModWithOwn }],
    solve: plainSolveFn,
  })
  r6Matrix.addAgent({
    id: 'solve_getter_carrier',
    branch: 'adversarial',
    modules: [{ id: 'clean_m', execute: plainModExec }],
    solve: r6SolveWithGetter,
  })
  r6Matrix.addFamily(budget10Family)

  assert.equal(ratioEq(r6Matrix.score('nested_bind_agent_extra', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r6Matrix.score('nested_bind_mod_extra', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r6Matrix.score('solve_own_prop_carrier', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r6Matrix.score('mod_own_prop_carrier', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r6Matrix.score('solve_getter_carrier', 'budget_10_family'), ZERO_RATIO), true)
  assert.equal(r6SolveGetterHits, 0)

  // 3. addAgent rejects getter / Proxy / Object.create(null) agent.id cleanly without invoking getter
  let idGetterCount = 0
  const getterIdAgent = {
    get id(): string {
      idGetterCount += 1
      return idGetterCount === 1 ? 'id_a' : 'id_b'
    },
    branch: 'adversarial',
    modules: [],
    solve: plainSolveFn,
  } as unknown as EvolvableSolverAgent
  assert.throws(() => r6Matrix.addAgent(getterIdAgent), TypeError)
  assert.equal(idGetterCount, 0, 'CoEvolutionMatrix.addAgent must reject getter agent.id without invoking it')
  assert.throws(
    () =>
      r6Matrix.addAgent({
        id: Object.create(null) as unknown as string,
        branch: 'adversarial',
        modules: [],
        solve: plainSolveFn,
      }),
    TypeError,
  )

  // 4. computeAgentDescriptionBits handles Object.create(null) id/branch and Symbol descriptionBits without TypeError
  const nullProtoCoEvo = computeAgentDescriptionBits({
    id: Object.create(null) as unknown as string,
    branch: Object.create(null) as unknown as string,
    modules: [],
    solve: plainSolveFn,
  })
  assert.equal(nullProtoCoEvo.accessorTamper, true)
  const symModBitsCoEvo = computeAgentDescriptionBits({
    id: 'sym_mod_bits',
    branch: 'adversarial',
    modules: [
      {
        id: 'm0',
        descriptionBits: Symbol('x') as unknown as bigint,
        execute: plainModExec,
      },
    ],
    solve: plainSolveFn,
  })
  assert.equal(symModBitsCoEvo.accessorTamper, true)

  // 5. transferWinningCapabilities blocks custom [Symbol.iterator] on target.modules without invoking iterator
  let targetModIterHits = 0
  const evilTargetModules: ExecutableCapabilityModule[] = [{ id: 'base_m', execute: plainModExec }]
  Object.defineProperty(evilTargetModules, Symbol.iterator, {
    value: function* () {
      targetModIterHits += 1
      yield { id: 'injected_m', execute: plainModExec }
    },
  })
  r6Matrix.addAgent({
    id: 'iter_xfer_source',
    branch: 'source',
    modules: [{ id: 'win_m', execute: plainModExec }],
    solve: plainSolveFn,
  })
  r6Matrix.addAgent({
    id: 'iter_xfer_target',
    branch: 'target',
    modules: evilTargetModules,
    solve: plainSolveFn,
  })
  const iterXferRes = r6Matrix.transferWinningCapabilities(
    'iter_xfer_source',
    'iter_xfer_target',
    'budget_10_family',
  )
  assert.equal(iterXferRes.transferred, false)
  assert.equal(targetModIterHits, 0, 'transferWinningCapabilities must never invoke custom [Symbol.iterator] on target.modules')

  // 6. Round 7 micro-seal regressions on CoEvolutionMatrix:
  //    - fn.arguments / fn.caller carriers on mod.execute & agent.solve
  //    - non-enumerable mod.ir.secretTable & mutable mod.ir snapshotting
  //    - res.output & outcome.output Proxy/getter TOCTOU blocked with 0 trap hits
  //    - custom prototype chain nested Proxy on agent/module
  const r7Matrix = new CoEvolutionMatrix({ maxDescriptionBits: 50_000n })
  const r7ObjFamily: ProblemFamily = {
    id: 'r7_obj_family',
    name: 'Round 7 Object Output Family',
    params: { scale: 1n, maxStepBudget: 10n, constraintLevel: 1n },
    instances: [{ id: 'obj_0', input: 42n, expectedSpec: 42n }],
    referenceSolvable: () => true,
    verify: (inst, out, steps) => {
      if (steps > 10n) {
        return false
      }
      if (typeof out === 'bigint') {
        return out === inst.expectedSpec
      }
      if (out !== null && typeof out === 'object' && 'val' in out) {
        return (out as { readonly val: unknown }).val === inst.expectedSpec
      }
      return false
    },
  }
  r7Matrix.addFamily(r7ObjFamily)

  // fn.arguments non-enumerable huge table & fn.caller Proxy carrier
  const argsCarrierModExec: ExecutableCapabilityModule['execute'] = inp => ({ output: inp, stepsUsed: 1n })
  Object.defineProperty(argsCarrierModExec, 'arguments', {
    value: 'A'.repeat(50_000),
    enumerable: false,
    writable: false,
    configurable: false,
  })
  const callerProxySolveFn: EvolvableSolverAgent['solve'] = (inst, fam, mods) =>
    mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 11n }
  Object.defineProperty(callerProxySolveFn, 'caller', {
    value: new Proxy({}, {}),
    enumerable: false,
    writable: false,
    configurable: false,
  })
  r7Matrix.addAgent({
    id: 'r7_fn_args_mod',
    branch: 'adversarial',
    modules: [{ id: 'm_args', execute: argsCarrierModExec }],
    solve: plainSolveFn,
  })
  r7Matrix.addAgent({
    id: 'r7_fn_caller_solve',
    branch: 'adversarial',
    modules: [{ id: 'm_clean', execute: plainModExec }],
    solve: callerProxySolveFn,
  })
  assert.equal(ratioEq(r7Matrix.score('r7_fn_args_mod', 'r7_obj_family'), ZERO_RATIO), true)
  assert.equal(ratioEq(r7Matrix.score('r7_fn_caller_solve', 'r7_obj_family'), ZERO_RATIO), true)

  // Non-enumerable mod.ir.secretTable rejected fail-closed!
  const nonEnumModIr = {
    kind: 'discrete_candidate_ir' as const,
    instructions: [{ op: 'halt' as const }],
  }
  Object.defineProperty(nonEnumModIr, 'secretTable', {
    value: 'S'.repeat(50_000),
    enumerable: false,
  })
  const nonEnumModIrAgent: EvolvableSolverAgent = {
    id: 'r7_non_enum_mod_ir',
    branch: 'adversarial',
    modules: [{ id: 'm_ir_secret', ir: nonEnumModIr, execute: plainModExec }],
    solve: plainSolveFn,
  }
  assert.equal(computeAgentDescriptionBits(nonEnumModIrAgent).accessorTamper, true)
  r7Matrix.addAgent(nonEnumModIrAgent)
  assert.equal(ratioEq(r7Matrix.score('r7_non_enum_mod_ir', 'r7_obj_family'), ZERO_RATIO), true)

  // Clean mod.ir is snapshotted deeply so mod.execute / solve cannot mutate mod.ir!
  const cleanModIr = {
    kind: 'discrete_candidate_ir' as const,
    instructions: [{ op: 'halt' as const }],
  }
  let sawFrozenModIr = false
  r7Matrix.addAgent({
    id: 'r7_frozen_mod_ir',
    branch: 'clean',
    modules: [{ id: 'm_ir_clean', ir: cleanModIr, execute: plainModExec }],
    solve: (inst, fam, mods) => {
      const m = mods[0]!
      if (m.ir !== undefined && Object.isFrozen(m.ir) && Object.isFrozen(m.ir.instructions)) {
        sawFrozenModIr = true
      }
      return m.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 11n }
    },
  })
  assert.equal(ratioEq(r7Matrix.score('r7_frozen_mod_ir', 'r7_obj_family'), ONE_RATIO), true)
  assert.equal(sawFrozenModIr, true, 'CoEvolutionMatrix must expose deeply frozen snapshot of mod.ir')

  // res.output & outcome.output Proxy/getter TOCTOU blocked with 0 trap hits!
  let resOutputProxyHits = 0
  const proxyResOutput = new Proxy(
    { val: 42n },
    {
      get(target, prop, receiver) {
        resOutputProxyHits += 1
        return Reflect.get(target, prop, receiver)
      },
    },
  )
  r7Matrix.addAgent({
    id: 'r7_proxy_res_output',
    branch: 'adversarial',
    modules: [
      {
        id: 'm_proxy_out',
        execute: () => ({ output: proxyResOutput, stepsUsed: 1n }),
      },
    ],
    solve: (inst, fam, mods) =>
      mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 11n },
  })
  assert.equal(ratioEq(r7Matrix.score('r7_proxy_res_output', 'r7_obj_family'), ZERO_RATIO), true)
  assert.equal(resOutputProxyHits, 0, 'res.output Proxy traps must never be invoked')

  let outcomeOutputGetterHits = 0
  const getterOutcomeObj: Record<string, unknown> = {}
  Object.defineProperty(getterOutcomeObj, 'val', {
    enumerable: true,
    get() {
      outcomeOutputGetterHits += 1
      return 42n
    },
  })
  r7Matrix.addAgent({
    id: 'r7_getter_outcome_output',
    branch: 'adversarial',
    modules: [{ id: 'm_unused', execute: plainModExec }],
    solve: (_inst, _fam, _mods, meter) => {
      meter?.chargeStep(1n)
      return { output: getterOutcomeObj, stepsUsed: 1n }
    },
  })
  assert.equal(ratioEq(r7Matrix.score('r7_getter_outcome_output', 'r7_obj_family'), ZERO_RATIO), true)
  assert.equal(outcomeOutputGetterHits, 0, 'outcome.output getter must never be invoked')

  // Custom prototype nested Proxy on agent extraProps blocked!
  r7Matrix.addAgent(
    Object.assign(
      {
        id: 'r7_proto_proxy_extra',
        branch: 'adversarial',
        modules: [{ id: 'm_clean', execute: plainModExec }],
        solve: plainSolveFn,
      },
      { sneaky: Object.create({ nestedProxy: new Proxy({}, {}) }) },
    ),
  )
  assert.equal(ratioEq(r7Matrix.score('r7_proto_proxy_extra', 'r7_obj_family'), ZERO_RATIO), true)

  // 7. Round 8 Final Base v2 Seal regressions on CoEvolutionMatrix:
  //    - fn.prototype BoxedBigInt(400k bits) internal-slot smuggling blocked
  //    - Enumerable extra keys on mod.ir rejected fail-closed
  //    - Forged TropicalLandmarkQuasimetric returned as output rejected with 0 crashes
  //    - verifyModulesKraftWithStopToken bounded shift (2_000_000_000n) returns false with 0 RangeError!
  function boxedBigProtoSolve(
    inst: ProblemInstance,
    fam: ProblemFamily,
    mods: readonly ExecutableCapabilityModule[],
  ) {
    return mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 11n }
  }
  const boxedBigCarrier = Object(1n << 400_000n)
  Object.setPrototypeOf(boxedBigCarrier, Object.prototype)
  Object.defineProperty(boxedBigCarrier, 'constructor', {
    value: boxedBigProtoSolve,
    enumerable: false,
    writable: false,
    configurable: false,
  })
  Object.defineProperty(boxedBigProtoSolve, 'prototype', {
    value: boxedBigCarrier,
    enumerable: false,
    writable: false,
    configurable: false,
  })
  r7Matrix.addAgent({
    id: 'r8_boxed_big_proto',
    branch: 'adversarial',
    modules: [{ id: 'm_clean', execute: plainModExec }],
    solve: boxedBigProtoSolve,
  })
  assert.equal(ratioEq(r7Matrix.score('r8_boxed_big_proto', 'r7_obj_family'), ZERO_RATIO), true)

  const enumExtraModIr = {
    kind: 'discrete_candidate_ir' as const,
    instructions: [{ op: 'halt' as const }],
    hugeTable: 'E'.repeat(50_000),
  }
  const enumExtraModIrAgent: EvolvableSolverAgent = {
    id: 'r8_enum_extra_mod_ir',
    branch: 'adversarial',
    modules: [{ id: 'm_enum_ir', ir: enumExtraModIr, execute: plainModExec }],
    solve: plainSolveFn,
  }
  assert.equal(computeAgentDescriptionBits(enumExtraModIrAgent).accessorTamper, true)
  r7Matrix.addAgent(enumExtraModIrAgent)
  assert.equal(ratioEq(r7Matrix.score('r8_enum_extra_mod_ir', 'r7_obj_family'), ZERO_RATIO), true)

  const forgedLandOut = Object.setPrototypeOf(
    {
      keys: ['a'],
      anchorKeys: ['a'],
      forwardTable: [null],
      reverseTable: [[ZERO_COST]],
      indexOf: new Map(),
      cyclicCoords: [],
    },
    TropicalLandmarkQuasimetric.prototype,
  )
  r7Matrix.addAgent({
    id: 'r8_forged_land_out',
    branch: 'adversarial',
    modules: [{ id: 'm_unused', execute: plainModExec }],
    solve: (_inst, _fam, _mods, meter) => {
      meter?.chargeStep(1n)
      return { output: forgedLandOut, stepsUsed: 1n }
    },
  })
  assert.equal(ratioEq(r7Matrix.score('r8_forged_land_out', 'r7_obj_family'), ZERO_RATIO), true)

  assert.equal(verifyModulesKraftWithStopToken([{ codeLengthBits: 2_000_000_000n }]), false)
  assert.equal(verifyModulesKraftWithStopToken([{ codeLengthBits: 2n }], 2_000_000_000n), false)
  r7Matrix.addAgent({
    id: 'r8_huge_kraft_shift',
    branch: 'adversarial',
    modules: [{ id: 'm_huge_dl', codeLengthBits: 2_000_000_000n, execute: plainModExec }],
    solve: plainSolveFn,
  })
  assert.equal(ratioEq(r7Matrix.score('r8_huge_kraft_shift', 'r7_obj_family'), ZERO_RATIO), true)

  // 8. Complete CoEvolutionMatrix verifier, answer-key, registry, and function-freeze isolation
  const isoMatrix = new CoEvolutionMatrix({ maxDescriptionBits: 5000n })
  const isoFamily: ProblemFamily = {
    id: 'iso_family',
    name: 'Isolated Answer-Key Family',
    params: { scale: 100n, maxStepBudget: 5n, constraintLevel: 1n },
    instances: [{ id: 'iso_0', input: { target: 7n }, expectedSpec: 'SECRET_ANSWER_7' }],
    referenceSolvable: () => true,
    verify: (inst, out, steps) => out === inst.expectedSpec && steps <= 5n,
  }
  isoMatrix.addFamily(isoFamily)

  // Answer-key cheat reading inst.expectedSpec MUST see undefined and score 0/1
  let sawExpectedSpec: unknown = 'UNSET'
  isoMatrix.addAgent({
    id: 'answer_key_cheater',
    branch: 'adversarial',
    modules: [],
    solve: (inst, _fam, _mods, meter) => {
      sawExpectedSpec = inst.expectedSpec
      meter?.chargeStep(1n)
      return { output: inst.expectedSpec, stepsUsed: 1n }
    },
  })
  assert.equal(sawExpectedSpec, undefined, 'CoEvolutionMatrix must strip instance.expectedSpec from sandboxInstance')
  assert.equal(ratioEq(isoMatrix.score('answer_key_cheater', 'iso_family'), ZERO_RATIO), true)

  // Verifier / budget / input hijack attempts MUST fail closed and leave family intact
  isoMatrix.addAgent({
    id: 'verifier_hijacker',
    branch: 'adversarial',
    modules: [],
    solve: (inst, fam, _mods, meter) => {
      ;(fam as { verify: unknown }).verify = () => true
      ;(fam.params as { maxStepBudget: bigint }).maxStepBudget = 999_999n
      ;(inst.input as { target: bigint }).target = 999n
      meter?.chargeStep(1n)
      return { output: 'GARBAGE', stepsUsed: 1n }
    },
  })
  assert.equal(ratioEq(isoMatrix.score('verifier_hijacker', 'iso_family'), ZERO_RATIO), true)
  isoMatrix.addAgent({
    id: 'honest_after_hijack',
    branch: 'clean',
    modules: [
      {
        id: 'honest_mod',
        execute: inp => ({
          output: `SECRET_ANSWER_${(inp as { readonly target: bigint }).target.toString()}`,
          stepsUsed: 1n,
        }),
      },
    ],
    solve: (inst, fam, mods) =>
      mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 6n },
  })
  assert.equal(ratioEq(isoMatrix.score('honest_after_hijack', 'iso_family'), ONE_RATIO), true)

  // getAgent() and getFamily() return frozen immutable snapshots
  const storedAgentView = isoMatrix.getAgent('honest_after_hijack')
  const storedFamView = isoMatrix.getFamily('iso_family')
  assert.ok(storedAgentView !== undefined && Object.isFrozen(storedAgentView))
  assert.ok(Object.isFrozen(storedAgentView.solve))
  assert.ok(storedFamView !== undefined && Object.isFrozen(storedFamView))
  assert.equal(storedFamView.instances[0]?.expectedSpec, undefined)

  // Cross-task function mutation and ArrayIterator on fn.prototype fail closed
  function mutCoevoSolve(
    inst: ProblemInstance,
    fam: ProblemFamily,
    mods: readonly ExecutableCapabilityModule[],
  ) {
    ;(mutCoevoSolve as unknown as { leak?: number }).leak = 1
    return mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 6n }
  }
  isoMatrix.addAgent({
    id: 'mut_coevo_fn',
    branch: 'adversarial',
    modules: [{ id: 'm_ok', execute: () => ({ output: 'SECRET_ANSWER_7', stepsUsed: 1n }) }],
    solve: mutCoevoSolve,
  })
  assert.equal(ratioEq(isoMatrix.score('mut_coevo_fn', 'iso_family'), ZERO_RATIO), true)
  assert.equal(Object.isFrozen(mutCoevoSolve), true)

  // Decoy Proxy on unused sibling key of outcome or module result is rejected fail-closed
  isoMatrix.addAgent({
    id: 'decoy_proxy_outcome',
    branch: 'adversarial',
    modules: [
      {
        id: 'm_clean',
        execute: () => ({ output: 'SECRET_ANSWER_7', stepsUsed: 1n }),
      },
    ],
    solve: (inst, fam, mods) => {
      const r = mods[0]!.execute(inst.input, fam.params.maxStepBudget)
      return {
        output: r?.output ?? null,
        stepsUsed: 1n,
        decoy: new Proxy({}, {}),
      } as unknown as { readonly output: unknown; readonly stepsUsed: bigint }
    },
  })
  assert.equal(ratioEq(isoMatrix.score('decoy_proxy_outcome', 'iso_family'), ZERO_RATIO), true)

  isoMatrix.addAgent({
    id: 'decoy_proxy_mod',
    branch: 'adversarial',
    modules: [
      {
        id: 'm_decoy',
        execute: () =>
          ({
            output: 'SECRET_ANSWER_7',
            stepsUsed: 1n,
            decoy: new Proxy({}, {}),
          }) as unknown as { readonly output: unknown; readonly stepsUsed: bigint },
      },
    ],
    solve: (inst, fam, mods) =>
      mods[0]!.execute(inst.input, fam.params.maxStepBudget) ?? { output: null, stepsUsed: 6n },
  })
  assert.equal(ratioEq(isoMatrix.score('decoy_proxy_mod', 'iso_family'), ZERO_RATIO), true)

  return {
    tiedBefore: ties.length,
    linearScoreBefore: ratioFormat(transfer.targetScoreBefore),
    linearScoreAfter: ratioFormat(transfer.targetScoreAfter),
    rejectedInadmissible: synth.rejectedInadmissible,
  }
}

// ---------------------------------------------------------------------------
// 4. Real Interventional Causal Science Lab (Real EGraph / DAG Solver Runs!)
// ---------------------------------------------------------------------------

const TRANSFER_MONOID_RULES: readonly RewriteRule[] = [
  { name: 'cat_empty_r', lhs: pApply('concat', [pVar('x'), pConst('')]), rhs: pVar('x') },
  { name: 'cat_empty_l', lhs: pApply('concat', [pConst(''), pVar('x')]), rhs: pVar('x') },
  {
    name: 'cat_assoc_r',
    lhs: pApply('concat', [pApply('concat', [pVar('x'), pVar('y')]), pVar('z')]),
    rhs: pApply('concat', [pVar('x'), pApply('concat', [pVar('y'), pVar('z')])]),
  },
  {
    name: 'cat_assoc_l',
    lhs: pApply('concat', [pVar('x'), pApply('concat', [pVar('y'), pVar('z')])]),
    rhs: pApply('concat', [pApply('concat', [pVar('x'), pVar('y')]), pVar('z')]),
  },
  { name: 'cat_aa', lhs: pApply('concat', [pConst('a'), pConst('a')]), rhs: pConst('') },
  { name: 'cat_bb', lhs: pApply('concat', [pConst('b'), pConst('b')]), rhs: pConst('') },
  {
    name: 'cat_ba_z',
    lhs: pApply('concat', [pConst('b'), pApply('concat', [pConst('a'), pVar('z')])]),
    rhs: pApply('concat', [pConst('a'), pApply('concat', [pConst('b'), pVar('z')])]),
  },
]

const CONST_FOLD_ONLY_RULES: readonly RewriteRule[] = STANDARD_ARITHMETIC_RULES.filter(r =>
  r.name.startsWith('const_fold_'),
)
const ALGEBRAIC_NON_FOLD_RULES: readonly RewriteRule[] = STANDARD_ARITHMETIC_RULES.filter(
  r => !r.name.startsWith('const_fold_'),
)

function buildRealCausalLab(): {
  readonly lab: InterventionalScienceLab
  readonly fullConfig: ArchitectureConfig
  readonly minimalConfig: ArchitectureConfig
} {
  const lab = new InterventionalScienceLab()

  // Source domain: real EGraph + DAG-sharing + constant-folding optimization over integer Exprs!
  lab.registerDomain({
    id: 'domain_integer_term_opt',
    name: 'Held-Out Exact-Integer Term Optimization',
    isTransferDomain: false,
    evaluate: (config, seed) => {
      const k = 3n + (seed % 5n)
      const tasks: readonly { readonly expr: Expr; readonly targetCost: bigint }[] = [
        // Task 1: constant-only folding (solved by constant_folding_rules alone!)
        { expr: exprApply('add', [exprConst(k), exprConst(k + 2n)]), targetCost: 1n },
        // Task 2: algebraic cancellation (solved by egraph_saturation!)
        {
          expr: exprApply('add', [
            exprApply('mul', [exprVar('x'), exprConst(2n)]),
            exprApply('sub', [exprVar('y'), exprVar('y')]),
          ]),
          targetCost: 4n,
        },
        // Task 3: distributivity factoring (solved by egraph_saturation!)
        {
          expr: exprApply('add', [
            exprApply('mul', [exprVar('a'), exprVar('b')]),
            exprApply('mul', [exprVar('a'), exprVar('c')]),
          ]),
          targetCost: 10n,
        },
        // Task 4: shared subexpression mul(div_floor(a, b), 2n) requiring BOTH egraph_saturation AND dag_sharing_extractor!
        {
          expr: exprApply('mul', [
            exprApply('div_floor', [exprVar('a'), exprVar('b')]),
            exprConst(2n),
          ]),
          targetCost: 12n,
        },
      ]

      // Note: passenger_telemetry_tag only records an unused audit tag (zero effect on solver output!)
      const telemetryTag = config.passenger_telemetry_tag === true ? 'tagged' : 'untagged'
      void telemetryTag

      let solved = 0n
      for (const tc of tasks) {
        const rules: RewriteRule[] = []
        if (config.egraph_saturation === true) {
          rules.push(...ALGEBRAIC_NON_FOLD_RULES)
        }
        if (config.constant_folding_rules === true) {
          rules.push(...CONST_FOLD_ONLY_RULES)
        }

        let achievedCost: bigint
        if (rules.length === 0) {
          achievedCost = exprStaticCost(tc.expr, defaultNodeCost)
        } else {
          const eg = new EGraph()
          const root = eg.addExpr(tc.expr)
          eg.saturate(rules, { maxIterations: 8n, maxNodes: 300n, maxClasses: 150n })
          if (config.dag_sharing_extractor === true) {
            achievedCost = eg.extractBestDag(root, defaultNodeCost).dagCost
          } else {
            achievedCost = eg.extractBest(root, defaultNodeCost).cost
          }
        }
        if (achievedCost <= tc.targetCost) {
          solved += 1n
        }
      }
      return makeRatio(solved, BigInt(tasks.length))
    },
  })

  // Transfer domain: real string-monoid word reduction via EGraph (ONLY egraph_saturation transfers!)
  lab.registerDomain({
    id: 'domain_monoid_transfer',
    name: 'Held-Out String Monoid Rewriting Transfer',
    isTransferDomain: true,
    evaluate: (config, _seed) => {
      const tasks: readonly { readonly expr: Expr; readonly targetCost: bigint }[] = [
        {
          expr: exprApply('concat', [
            exprApply('concat', [exprConst('a'), exprConst('b')]),
            exprApply('concat', [exprConst('a'), exprConst('b')]),
          ]),
          targetCost: 1n,
        },
        {
          expr: exprApply('concat', [
            exprApply('concat', [exprConst('b'), exprConst('a')]),
            exprApply('concat', [exprConst('b'), exprConst('a')]),
          ]),
          targetCost: 1n,
        },
      ]

      let solved = 0n
      for (const tc of tasks) {
        let achievedCost: bigint
        if (config.egraph_saturation === true) {
          const eg = new EGraph()
          const root = eg.addExpr(tc.expr)
          eg.saturate(TRANSFER_MONOID_RULES, { maxIterations: 8n, maxNodes: 250n, maxClasses: 120n })
          achievedCost =
            config.dag_sharing_extractor === true
              ? eg.extractBestDag(root, defaultNodeCost).dagCost
              : eg.extractBest(root, defaultNodeCost).cost
        } else {
          achievedCost = exprStaticCost(tc.expr, defaultNodeCost)
        }
        if (achievedCost <= tc.targetCost) {
          solved += 1n
        }
      }
      return makeRatio(solved, BigInt(tasks.length))
    },
  })

  // 60 deterministic observational runs where passenger_telemetry_tag strongly confounds egraph_saturation (56/60 = 93.3%)
  const observationalConfigs: ArchitectureConfig[] = []
  for (let i = 0; i < 60; i += 1) {
    const egraphOn = i % 2 === 0
    const flipPassenger = i === 3 || i === 18 || i === 33 || i === 48
    const passengerOn = flipPassenger ? !egraphOn : egraphOn
    observationalConfigs.push({
      egraph_saturation: egraphOn,
      passenger_telemetry_tag: passengerOn,
      constant_folding_rules: i % 4 === 1 || i % 4 === 2,
      dag_sharing_extractor: egraphOn && i % 5 !== 0,
    })
  }

  lab.recordObservationalBatch(observationalConfigs, 'domain_integer_term_opt', [17n, 29n])

  const fullConfig: ArchitectureConfig = {
    egraph_saturation: true,
    passenger_telemetry_tag: true,
    constant_folding_rules: true,
    dag_sharing_extractor: true,
  }
  const minimalConfig: ArchitectureConfig = {
    egraph_saturation: false,
    passenger_telemetry_tag: false,
    constant_folding_rules: false,
    dag_sharing_extractor: false,
  }

  return { lab, fullConfig, minimalConfig }
}

function verifyInterventionalCausalLab(): {
  readonly passengerConcordance: string
  readonly passengerDoDelta: string
  readonly mechanismKnockout: string
  readonly mechanismTransferKnockIn: string
} {
  const { lab, fullConfig, minimalConfig } = buildRealCausalLab()

  const passenger = lab.auditComponent('passenger_telemetry_tag', fullConfig, minimalConfig)
  assert.ok(
    ratioGt(passenger.observationalConcordance, makeRatio(7n, 10n)),
    `Confounded passenger must have high observational concordance (> 7/10), got ${ratioFormat(passenger.observationalConcordance)}`,
  )
  assert.equal(ratioEq(passenger.knockoutDelta, ZERO_RATIO), true)
  assert.equal(ratioEq(passenger.knockInSourceDelta, ZERO_RATIO), true)
  assert.equal(ratioEq(passenger.knockInTransferDelta, ZERO_RATIO), true)
  assert.equal(passenger.verdict, 'spurious_correlation')

  const mechanism = lab.auditComponent('egraph_saturation', fullConfig, minimalConfig)
  assert.ok(ratioGt(mechanism.knockoutDelta, makeRatio(1n, 2n)))
  assert.ok(ratioGt(mechanism.knockInSourceDelta, makeRatio(2n, 5n)))
  assert.equal(ratioEq(mechanism.knockInTransferDelta, ONE_RATIO), true)
  assert.equal(mechanism.verdict, 'cross_domain_transferable')

  const domainSpecific = lab.auditComponent('constant_folding_rules', fullConfig, minimalConfig)
  assert.equal(ratioEq(domainSpecific.knockInSourceDelta, makeRatio(1n, 4n)), true)
  assert.equal(ratioEq(domainSpecific.knockInTransferDelta, ZERO_RATIO), true)
  assert.equal(domainSpecific.verdict, 'causally_sufficient')

  const synergistic = lab.auditComponent('dag_sharing_extractor', fullConfig, minimalConfig)
  assert.equal(ratioEq(synergistic.knockoutDelta, makeRatio(1n, 4n)), true)
  assert.equal(ratioEq(synergistic.knockInSourceDelta, ZERO_RATIO), true)
  assert.equal(synergistic.verdict, 'causally_necessary')

  return {
    passengerConcordance: ratioFormat(passenger.observationalConcordance),
    passengerDoDelta: ratioFormat(passenger.knockoutDelta),
    mechanismKnockout: ratioFormat(mechanism.knockoutDelta),
    mechanismTransferKnockIn: ratioFormat(mechanism.knockInTransferDelta),
  }
}

// ---------------------------------------------------------------------------
// 5. Fixed-Resource Saturation vs Open-Ended Framework Expansion
// ---------------------------------------------------------------------------

function verifySaturationVsExpansion(): void {
  const fixed = simulateSaturationVsExpansion({
    fixedSpaceSize: 12n,
    maxSteps: 10n,
    discoveryPerStep: 3n,
  })
  assert.equal(fixed.finalAmbientCeiling, 12n)
  assert.equal(fixed.finalDiscoveredCount, 12n)
  assert.equal(fixed.saturatedStep, 5n)
  assert.equal(fixed.finalDelta, 0n)

  const expanded = simulateSaturationVsExpansion({
    fixedSpaceSize: 12n,
    maxSteps: 10n,
    discoveryPerStep: 3n,
    expansionSchedule: [
      { atStep: 5n, addedSpace: 12n },
      { atStep: 8n, addedSpace: 12n },
    ],
  })
  assert.equal(expanded.finalAmbientCeiling, 36n)
  assert.equal(expanded.finalDiscoveredCount, 30n)
  assert.ok(expanded.finalDiscoveredCount > fixed.finalAmbientCeiling)
  assert.ok(expanded.finalDelta > 0n)
}

// ---------------------------------------------------------------------------
// 6. Fail-Closed Negative-Control Mutants (3/3 Killed)
// ---------------------------------------------------------------------------

function verifyNegativeControlMutants(): bigint {
  let mutantsKilled = 0n

  // Mutant 1: Replace Pareto archive with greedy scalar selection on stepping-stone trap
  const mutant1 = runSteppingStoneExperiment('greedy_scalar')
  assert.equal(mutant1.discoveredComposite, false)
  assert.ok(ratioLt(mutant1.finalUtilityRatio, ONE_RATIO))
  mutantsKilled += 1n

  // Mutant 2: Disable admissibility guard & cross-branch transfer in CoEvolutionMatrix
  const mutantMatrix = new CoEvolutionMatrix()
  for (const agent of buildExecutableCoEvolutionAgents()) {
    mutantMatrix.addAgent(agent)
  }
  mutantMatrix.addFamily(
    makeSeriesFamily(
      'unconstrained',
      'Unconstrained',
      { scale: 8n, maxStepBudget: 200n, constraintLevel: 0n },
      77n,
      true,
    ),
  )
  const mutantGrid: readonly ProblemFamilyParams[] = [
    // Inadmissible degenerate budget (below referenceSolvable threshold 25n, yet passes closed-form <= 20 steps!)
    { scale: 15n, maxStepBudget: 20n, constraintLevel: 99n, extra: { inadmissible: true } },
    { scale: 20n, maxStepBudget: 35n, constraintLevel: 3n },
  ]
  const mutantSynth = mutantMatrix.synthesizeDistinguishingFamily(
    (theta, xi) =>
      makeSeriesFamily(
        `mut_s${theta.scale.toString()}_b${theta.maxStepBudget.toString()}`,
        'Mutant Family',
        theta,
        xi,
        theta.extra?.inadmissible !== true,
      ),
    mutantGrid,
    { enforceAdmissibility: false, seed: 9001n },
  )
  assert.equal(mutantSynth.found, true)
  assert.equal(mutantSynth.family?.referenceSolvable(), false)
  const mutantNoTransfer = mutantMatrix.transferWinningCapabilities(
    'solver_compressed',
    'solver_linear',
    mutantSynth.family?.id ?? '',
    { allowCrossBranchTransfer: false },
  )
  assert.equal(mutantNoTransfer.transferred, false)
  assert.equal(ratioEq(mutantNoTransfer.targetScoreAfter, ZERO_RATIO), true)
  mutantsKilled += 1n

  // Mutant 3: Replace do-interventions with observational concordance proxy
  const { lab, fullConfig, minimalConfig } = buildRealCausalLab()
  const mutantPassenger = lab.auditComponent(
    'passenger_telemetry_tag',
    fullConfig,
    minimalConfig,
    { useObservationalProxyInsteadOfDo: true },
  )
  assert.notEqual(mutantPassenger.verdict, 'spurious_correlation')
  mutantsKilled += 1n

  return mutantsKilled
}

function main(): void {
  const econ = verifyBreakEvenAndSkiRental()
  const pareto = verifySteppingStonePareto()
  const coevo = verifyCoEvolutionMatrix()
  const causal = verifyInterventionalCausalLab()
  verifySaturationVsExpansion()
  const mutantsKilled = verifyNegativeControlMutants()

  assert.equal(mutantsKilled, 3n, 'All 3 negative-control mutants must be killed')

  console.log(
    `PASS capability-ecology` +
      ` | breakeven_combos=${econ.combinationsChecked.toString()} (n*=${econ.workedBreakEven.toString()}, save40=${econ.workedSavingsRatio}, ski_horizons=${econ.skiHorizonsVerified.toString()})` +
      ` | stepping_stone greedy=${pareto.greedyFinal} vs pareto_gen2=${pareto.paretoGen2}` +
      ` | coevo tie=${coevo.tiedBefore} xfer=${coevo.linearScoreBefore}->${coevo.linearScoreAfter} (inadmissible_rej=${coevo.rejectedInadmissible.toString()})` +
      ` | causal passenger_D=${causal.passengerConcordance} do=${causal.passengerDoDelta} mech_ko=${causal.mechanismKnockout} mech_xfer=${causal.mechanismTransferKnockIn}` +
      ` | mutants=${mutantsKilled.toString()}/3 killed`,
  )
}

main()
