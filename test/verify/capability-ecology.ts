/**
 * Deterministic verification suite:
 * 1. Exact Break-Even Abstraction Economics Theorem across 100 parameter combinations.
 * 2. Stepping-Stone Pareto Dominance Trap (Greedy top-1 trapped at 0.25 vs Pareto reaching 1.00).
 * 3. POET-Style Co-Evolving Capability-Challenge Matrix (tie detection, distinguishing challenge
 *    synthesis with independent admissibility, and cross-branch capability transfer).
 * 4. Interventional Causal Science Lab separating confounded passengers (corr > 0.8, do delta = 0)
 *    from causally necessary, causally sufficient, and cross-domain transferable mechanisms.
 * 5. Fixed-Resource Saturation vs Open-Ended Framework Expansion.
 * 6. Fail-Closed Negative-Control Mutants (3/3 killed).
 *
 * Strictly deterministic (zero random numbers, zero PRNGs).
 */

import assert from 'node:assert/strict'
import {
  type ArchitectureConfig,
  type Capability,
  CapabilityArchive,
  CoEvolutionMatrix,
  type EvolvableSolverAgent,
  InterventionalScienceLab,
  type ProblemFamily,
  type ProblemFamilyParams,
  type ProblemInstance,
  computeAbstractionBreakEven,
  computeDiscoveryReach,
  simulateSaturationVsExpansion,
} from '../../code/ecology/capability-ecology'

// ---------------------------------------------------------------------------
// 1. Exact Break-Even Abstraction Economics (100 Combinations + Worked Cases)
// ---------------------------------------------------------------------------

function verifyBreakEvenEconomics(): {
  readonly combinationsChecked: number
  readonly workedBreakEven: number
  readonly workedSavingsPct: number
} {
  // Worked calibration: C_discover=500, c_base=100, c_reuse=15 -> n* = 6, 72.5% savings at n = 40
  const at5 = computeAbstractionBreakEven(500, 100, 15, 5)
  assert.equal(at5.savingsPerProblem, 85)
  assert.equal(at5.breakEvenProblemCount, 6)
  assert.equal(at5.netSavings, -75)
  assert.equal(at5.profitable, false)
  assert.equal(at5.verdict, 'not_amortized_horizon_too_short')

  const at6 = computeAbstractionBreakEven(500, 100, 15, 6)
  assert.equal(at6.breakEvenProblemCount, 6)
  assert.equal(at6.netSavings, 10)
  assert.equal(at6.profitable, true)
  assert.equal(at6.verdict, 'amortized_net_savings')

  const at40 = computeAbstractionBreakEven(500, 100, 15, 40)
  assert.equal(at40.directTotalCost, 4000)
  assert.equal(at40.abstractTotalCost, 1100)
  assert.equal(at40.netSavings, 2900)
  assert.ok(
    Math.abs(at40.relativeSavingsFraction - 0.725) < 1e-12,
    `Expected 72.5% net savings at n=40, got ${(at40.relativeSavingsFraction * 100).toFixed(4)}%`,
  )
  assert.ok(Math.abs(at40.asymptoticSavingsFraction - 0.85) < 1e-12)

  // Exact integer ratio boundary: C_discover=500, c_base=100, c_reuse=50 -> r=10, n*=11
  const exactTie = computeAbstractionBreakEven(500, 100, 50, 10)
  assert.equal(exactTie.breakEvenProblemCount, 11)
  assert.equal(exactTie.netSavings, 0)
  assert.equal(exactTie.profitable, false)
  assert.equal(exactTie.verdict, 'exact_break_even')

  const exactAbove = computeAbstractionBreakEven(500, 100, 50, 11)
  assert.equal(exactAbove.netSavings, 50)
  assert.equal(exactAbove.profitable, true)
  assert.equal(exactAbove.verdict, 'amortized_net_savings')

  // Non-positive per-problem savings never amortize
  const noSavings = computeAbstractionBreakEven(100, 50, 50, 10_000)
  assert.equal(noSavings.breakEvenProblemCount, null)
  assert.equal(noSavings.profitable, false)
  assert.equal(noSavings.verdict, 'never_amortizes_no_per_problem_savings')

  // 100 deterministic parameter combinations over an exact 10x10 arithmetic lattice
  // testing exact threshold n* = floor(C / delta) + 1
  const totalCombos = 100
  for (let i = 0; i < totalCombos; i += 1) {
    const row = Math.floor(i / 10)
    const col = i % 10
    const cReuse = 1 + ((row * 7 + col * 3) % 79)
    const delta = 1 + ((row * 11 + col * 13) % 119)
    const cBase = cReuse + delta
    // Mix exact multiples and fractional ratios deterministically
    const cDiscover =
      i % 5 === 0
        ? delta * (1 + ((row * 3 + col * 2) % 24))
        : 1 + ((i * 53 + row * 197 + col * 31) % 4999)

    const expectedNStar = Math.floor(cDiscover / delta) + 1

    const below = computeAbstractionBreakEven(cDiscover, cBase, cReuse, expectedNStar - 1)
    assert.equal(below.breakEvenProblemCount, expectedNStar)
    assert.ok(
      below.netSavings <= 0,
      `Combo ${i}: horizon n*-1=${expectedNStar - 1} must have non-positive net savings, got ${below.netSavings}`,
    )
    assert.equal(below.profitable, false)

    const atThreshold = computeAbstractionBreakEven(cDiscover, cBase, cReuse, expectedNStar)
    assert.equal(atThreshold.breakEvenProblemCount, expectedNStar)
    assert.ok(
      atThreshold.netSavings > 0,
      `Combo ${i}: horizon n*=${expectedNStar} must have strictly positive net savings, got ${atThreshold.netSavings}`,
    )
    assert.equal(atThreshold.profitable, true)
  }

  // Verify discovery reach monotonicity R_B(K) <= R_B(K u {k})
  const primA: Capability<number, number> = {
    id: 'prim_a',
    domain: 'arith',
    cost: { discoveryCost: 60, executionCost: 5, memoryCost: 4, interactionCost: 1 },
    deps: [],
    metrics: {
      utility: 0.2,
      novelty: 0.8,
      generality: 0.7,
      efficiency: 0.9,
      composability: 0.9,
      reliability: 1,
      explanatory: 0.5,
      transferability: 0.7,
    },
    evidence: { verifiedRuns: 4, passedRuns: 4, domainsTested: ['arith'] },
    generation: 0,
    apply: x => x * 2,
    verify: (x, y) => y === x * 2,
  }
  const compB: Capability<number, number> = {
    id: 'comp_b',
    domain: 'arith',
    cost: { discoveryCost: 40, executionCost: 8, memoryCost: 6, interactionCost: 1 },
    deps: ['prim_a'],
    metrics: {
      utility: 0.9,
      novelty: 0.7,
      generality: 0.8,
      efficiency: 0.85,
      composability: 0.7,
      reliability: 1,
      explanatory: 0.8,
      transferability: 0.8,
    },
    evidence: { verifiedRuns: 4, passedRuns: 4, domainsTested: ['arith'] },
    generation: 1,
    apply: x => primA.apply(x) + 1,
    verify: (x, y) => y === x * 2 + 1,
  }

  const reachEmpty = computeDiscoveryReach([primA, compB], [], 65)
  const reachWithA = computeDiscoveryReach([primA, compB], [primA], 65)
  assert.deepEqual(
    reachEmpty.map(r => r.capability.id),
    ['prim_a'],
    'Under budget 65 without prim_a, comp_b (cost 60+40+8=108) must remain unreachable',
  )
  assert.deepEqual(
    reachWithA.map(r => r.capability.id),
    ['comp_b', 'prim_a'],
    'Adding prim_a lowers comp_b conditional cost to 48 <= 65, strictly expanding discovery reach',
  )

  return {
    combinationsChecked: totalCombos,
    workedBreakEven: at40.breakEvenProblemCount ?? -1,
    workedSavingsPct: at40.relativeSavingsFraction * 100,
  }
}

// ---------------------------------------------------------------------------
// 2. Concrete Stepping-Stone Trap Test (Greedy Top-1 vs Pareto Archive)
// ---------------------------------------------------------------------------

interface RawChainTask {
  readonly encoded: string
  readonly expectedSum: number
}

const STEPPING_STONE_TESTS: readonly RawChainTask[] = [
  { encoded: 'sum:3,7,11,19', expectedSum: 40 },
  { encoded: 'sum:10,20,30', expectedSum: 60 },
  { encoded: 'sum:5,5,5,5,5', expectedSum: 25 },
  { encoded: 'sum:100,25,15', expectedSum: 140 },
]

function buildSteppingStonePrimitives(): readonly Capability<unknown, unknown>[] {
  const heuristicTrap: Capability<unknown, unknown> = {
    id: 'heuristic_trap',
    domain: 'chain_eval',
    cost: { discoveryCost: 5, executionCost: 2, memoryCost: 2, interactionCost: 1 },
    deps: [],
    metrics: {
      utility: 0.25,
      novelty: 0.1,
      generality: 0.1,
      efficiency: 0.5,
      composability: 0.05,
      reliability: 0.25,
      explanatory: 0.1,
      transferability: 0.1,
    },
    evidence: { verifiedRuns: 4, passedRuns: 1, domainsTested: ['chain_eval'] },
    generation: 0,
    apply: () => 40,
    verify: (inp, out) => (inp as RawChainTask).expectedSum === out,
  }

  // Stepping stone A: parses encoded string into integer list (0 standalone end-to-end utility)
  const stepParser: Capability<unknown, unknown> = {
    id: 'step_parser',
    domain: 'chain_eval',
    cost: { discoveryCost: 12, executionCost: 3, memoryCost: 4, interactionCost: 1 },
    deps: [],
    metrics: {
      utility: 0.0,
      novelty: 0.92,
      generality: 0.84,
      efficiency: 0.85,
      composability: 0.96,
      reliability: 1.0,
      explanatory: 0.88,
      transferability: 0.82,
    },
    evidence: { verifiedRuns: 4, passedRuns: 4, domainsTested: ['chain_eval'] },
    generation: 0,
    apply: inp => {
      const text = typeof inp === 'string' ? inp : (inp as RawChainTask).encoded
      const body = text.startsWith('sum:') ? text.slice(4) : ''
      return body.length === 0 ? [] : body.split(',').map(s => Number(s))
    },
    verify: (inp, out) => Array.isArray(out) && out.length > 0 && typeof inp === 'object',
  }

  // Stepping stone B: exact reducer over integer arrays (0 standalone utility on raw strings)
  const stepReducer: Capability<unknown, unknown> = {
    id: 'step_reducer',
    domain: 'chain_eval',
    cost: { discoveryCost: 10, executionCost: 2, memoryCost: 3, interactionCost: 1 },
    deps: [],
    metrics: {
      utility: 0.0,
      novelty: 0.88,
      generality: 0.94,
      efficiency: 0.92,
      composability: 0.93,
      reliability: 1.0,
      explanatory: 0.85,
      transferability: 0.91,
    },
    evidence: { verifiedRuns: 4, passedRuns: 4, domainsTested: ['chain_eval'] },
    generation: 0,
    apply: inp => {
      if (!Array.isArray(inp)) {
        return Number.NaN
      }
      let total = 0
      for (const n of inp) {
        if (typeof n !== 'number' || !Number.isFinite(n)) {
          return Number.NaN
        }
        total += n
      }
      return total
    },
    verify: (inp, out) => Array.isArray(inp) && typeof out === 'number' && Number.isFinite(out),
  }

  return [heuristicTrap, stepParser, stepReducer]
}

function runSteppingStoneExperiment(
  mode: 'pareto' | 'greedy_scalar',
): {
  readonly gen1Utility: number
  readonly gen2Utility: number
  readonly finalUtility: number
  readonly discoveredComposite: boolean
  readonly archiveSize: number
} {
  const archive = new CapabilityArchive<unknown, unknown>({
    maxCapacity: 8,
    selectionMode: mode,
    greedyKeepCount: 1,
  })

  for (const prim of buildSteppingStonePrimitives()) {
    archive.insert(prim)
  }

  const gen1Utility = archive.bestByUtility()?.metrics.utility ?? 0

  const composer = (
    parents: readonly Capability<unknown, unknown>[],
    generation: number,
  ): readonly Capability<unknown, unknown>[] => {
    const byId = new Map(parents.map(p => [p.id, p]))
    const proposals: Capability<unknown, unknown>[] = []

    const parser = byId.get('step_parser')
    const reducer = byId.get('step_reducer')
    if (parser !== undefined && reducer !== undefined && !byId.has('composite_exact_pipeline')) {
      const composedApply = (inp: unknown): unknown => reducer.apply(parser.apply(inp))
      const composedVerify = (inp: unknown, out: unknown): boolean =>
        (inp as RawChainTask).expectedSum === out

      let passed = 0
      for (const tc of STEPPING_STONE_TESTS) {
        const result = composedApply(tc)
        if (composedVerify(tc, result)) {
          passed += 1
        }
      }
      const utility = passed / STEPPING_STONE_TESTS.length

      proposals.push({
        id: 'composite_exact_pipeline',
        domain: 'chain_eval',
        cost: {
          discoveryCost: 8,
          executionCost: parser.cost.executionCost + reducer.cost.executionCost,
          memoryCost: parser.cost.memoryCost + reducer.cost.memoryCost,
          interactionCost: 1,
        },
        deps: ['step_parser', 'step_reducer'],
        metrics: {
          utility,
          novelty: 0.95,
          generality: 0.95,
          efficiency: 0.9,
          composability: 0.94,
          reliability: utility,
          explanatory: 0.93,
          transferability: 0.92,
        },
        evidence: {
          verifiedRuns: STEPPING_STONE_TESTS.length,
          passedRuns: passed,
          domainsTested: ['chain_eval'],
        },
        generation,
        apply: composedApply,
        verify: composedVerify,
      })
    }

    const trap = byId.get('heuristic_trap')
    if (trap !== undefined) {
      proposals.push({
        id: `trap_variant_g${generation}`,
        domain: 'chain_eval',
        cost: { discoveryCost: 3, executionCost: 2, memoryCost: 2, interactionCost: 1 },
        deps: ['heuristic_trap'],
        metrics: {
          utility: 0.25,
          novelty: 0.08,
          generality: 0.1,
          efficiency: 0.5,
          composability: 0.04,
          reliability: 0.25,
          explanatory: 0.1,
          transferability: 0.1,
        },
        evidence: { verifiedRuns: 4, passedRuns: 1, domainsTested: ['chain_eval'] },
        generation,
        apply: trap.apply,
        verify: trap.verify,
      })
    }

    return proposals
  }

  archive.evolveGeneration(composer, 2)
  const gen2Utility = archive.bestByUtility()?.metrics.utility ?? 0

  for (let gen = 3; gen <= 5; gen += 1) {
    archive.evolveGeneration(composer, gen)
  }

  return {
    gen1Utility,
    gen2Utility,
    finalUtility: archive.bestByUtility()?.metrics.utility ?? 0,
    discoveredComposite: archive.has('composite_exact_pipeline'),
    archiveSize: archive.size(),
  }
}

function verifySteppingStonePareto(): {
  readonly greedyFinal: number
  readonly paretoGen2: number
  readonly paretoFinal: number
} {
  const greedy = runSteppingStoneExperiment('greedy_scalar')
  assert.equal(greedy.gen1Utility, 0.25)
  assert.equal(greedy.gen2Utility, 0.25)
  assert.equal(greedy.finalUtility, 0.25, 'Greedy top-1 archive must remain trapped at 0.25')
  assert.equal(greedy.discoveredComposite, false)

  const pareto = runSteppingStoneExperiment('pareto')
  assert.equal(pareto.gen1Utility, 0.25)
  assert.equal(
    pareto.gen2Utility,
    1.0,
    'Pareto archive must preserve zero-utility stepping stones and hit 1.00 in generation 2',
  )
  assert.equal(pareto.finalUtility, 1.0)
  assert.equal(pareto.discoveredComposite, true)

  // Verify bounded crowding capacity preserves extreme axis champions
  const bounded = new CapabilityArchive<number, number>({ maxCapacity: 6, selectionMode: 'pareto' })
  for (let i = 0; i < 14; i += 1) {
    const t = i / 13
    bounded.insert({
      id: `cap_${String(i).padStart(2, '0')}`,
      domain: 'bounded',
      cost: { discoveryCost: 10, executionCost: 1, memoryCost: 1, interactionCost: 1 },
      deps: [],
      metrics: {
        utility: t,
        novelty: 1 - t,
        generality: Math.abs(Math.sin(t * Math.PI)),
        efficiency: 0.5,
        composability: i === 0 ? 1.0 : 0.4,
        reliability: 0.9,
        explanatory: 0.5,
        transferability: i === 13 ? 1.0 : 0.4,
      },
      evidence: { verifiedRuns: 1, passedRuns: 1, domainsTested: ['bounded'] },
      generation: 0,
      apply: x => x,
      verify: (x, y) => x === y,
    })
  }
  assert.ok(bounded.size() <= 6, `Bounded archive must never exceed capacity 6, got ${bounded.size()}`)
  assert.equal(bounded.bestByAxis('composability')?.id, 'cap_00')
  assert.equal(bounded.bestByAxis('utility')?.id, 'cap_13')

  return {
    greedyFinal: greedy.finalUtility,
    paretoGen2: pareto.gen2Utility,
    paretoFinal: pareto.finalUtility,
  }
}

// ---------------------------------------------------------------------------
// 3. Co-Evolving Capability-Challenge Matrix + Cross-Branch Transfer
// ---------------------------------------------------------------------------

interface SeriesInput {
  readonly n: number
  readonly a: number
  readonly b: number
}

function makeSeriesFamily(
  id: string,
  name: string,
  params: ProblemFamilyParams,
  xi: number,
  admissible = true,
): ProblemFamily {
  const instances: ProblemInstance[] = []
  for (let i = 0; i < 5; i += 1) {
    const a = 1 + ((Math.abs(xi) + i * 3 + params.scale) % 6)
    const b = (Math.abs(xi) + i * 5 + params.constraintLevel) % 11
    const n = params.scale
    const exactSum = Math.trunc((a * n * (n + 1)) / 2 + b * n)
    instances.push({
      id: `${id}_inst_${i}`,
      input: { n, a, b } satisfies SeriesInput,
      expectedSpec: exactSum,
    })
  }

  return {
    id,
    name,
    params,
    instances,
    referenceSolvable: () => admissible && params.maxStepBudget >= 3,
    verify: (instance, candidateOutput, stepsUsed) => {
      if (!admissible) {
        // Simulated broken degenerate oracle that would falsely separate if admissibility is bypassed
        return stepsUsed <= 3
      }
      return (
        typeof candidateOutput === 'number' &&
        candidateOutput === instance.expectedSpec &&
        stepsUsed <= params.maxStepBudget
      )
    },
  }
}

function buildCoEvolutionAgents(): readonly EvolvableSolverAgent[] {
  const solveSeries: EvolvableSolverAgent['solve'] = (instance, _family, capabilities) => {
    const inp = instance.input as SeriesInput
    if (capabilities.has('gauss_closed_form')) {
      const total = Math.trunc((inp.a * inp.n * (inp.n + 1)) / 2 + inp.b * inp.n)
      return { output: total, stepsUsed: 3 }
    }
    let total = 0
    for (let k = 1; k <= inp.n; k += 1) {
      total += inp.a * k + inp.b
    }
    return { output: total, stepsUsed: inp.n }
  }

  return [
    {
      id: 'solver_compressed',
      branch: 'symbolic_compression',
      capabilityIds: ['gauss_closed_form'],
      solve: solveSeries,
    },
    {
      id: 'solver_linear',
      branch: 'iterative_enumeration',
      capabilityIds: ['unit_iteration'],
      solve: solveSeries,
    },
  ]
}

function verifyCoEvolutionMatrix(): {
  readonly tiedBefore: number
  readonly compactScore: number
  readonly linearScoreBefore: number
  readonly linearScoreAfter: number
  readonly rejectedInadmissible: number
} {
  const matrix = new CoEvolutionMatrix()
  for (const agent of buildCoEvolutionAgents()) {
    matrix.addAgent(agent)
  }

  const unconstrained = makeSeriesFamily(
    'family_unconstrained',
    'Unconstrained Arithmetic Series',
    { scale: 10, maxStepBudget: 50, constraintLevel: 0 },
    42,
    true,
  )
  assert.equal(matrix.addFamily(unconstrained), true)
  assert.equal(matrix.score('solver_compressed', 'family_unconstrained'), 1.0)
  assert.equal(matrix.score('solver_linear', 'family_unconstrained'), 1.0)

  const ties = matrix.findTiedAgents()
  assert.equal(ties.length, 1, 'Matrix must detect tied pair on unconstrained tasks')
  assert.equal(ties[0]?.sharedMeanScore, 1.0)

  const candidateGrid: readonly ProblemFamilyParams[] = [
    // Inadmissible degenerate challenge (must be rejected when enforceAdmissibility=true)
    { scale: 15, maxStepBudget: 0, constraintLevel: 99, extra: { inadmissible: true } },
    // Still too loose (both solve at 1.00)
    { scale: 12, maxStepBudget: 30, constraintLevel: 1 },
    // Admissible tight-budget family separating compressed (3 steps) vs linear (20 steps)
    { scale: 20, maxStepBudget: 5, constraintLevel: 3 },
  ]

  const generator = (theta: ProblemFamilyParams, xi: number): ProblemFamily => {
    const isInadmissible = theta.extra?.inadmissible === true
    return makeSeriesFamily(
      `synth_s${theta.scale}_b${theta.maxStepBudget}`,
      `Synthesized Series (scale=${theta.scale}, budget=${theta.maxStepBudget})`,
      theta,
      xi,
      !isInadmissible,
    )
  }

  const synth = matrix.synthesizeDistinguishingFamily(generator, candidateGrid, {
    minCriterionLow: 0.5,
    minCriterionHigh: 0.5,
    minSeparation: 0.5,
    enforceAdmissibility: true,
    seed: 9001,
  })

  assert.equal(synth.found, true, 'Generator must synthesize a distinguishing problem family')
  assert.ok(synth.family !== null)
  assert.equal(synth.rejectedInadmissible, 1, 'Inadmissible degenerate family must be rejected')
  assert.equal(synth.separationGap, 1.0, 'Distinguishing family must cleanly separate 1.00 vs 0.00')
  assert.equal(matrix.score('solver_compressed', synth.family.id), 1.0)
  assert.equal(matrix.score('solver_linear', synth.family.id), 0.0)
  assert.equal(matrix.findTiedAgents().length, 0, 'Tie must be broken after adding distinguishing family')

  // Cross-branch capability transfer
  const transfer = matrix.transferWinningCapabilities(
    'solver_compressed',
    'solver_linear',
    synth.family.id,
  )
  assert.equal(transfer.transferred, true)
  assert.deepEqual(transfer.transferredCapabilities, ['gauss_closed_form'])
  assert.equal(transfer.targetScoreBefore, 0.0)
  assert.equal(transfer.targetScoreAfter, 1.0)
  assert.equal(transfer.verifiedImprovement, true)
  assert.equal(transfer.regressedFamilies.length, 0)
  assert.equal(matrix.score('solver_linear', 'family_unconstrained'), 1.0)
  assert.equal(matrix.score('solver_linear', synth.family.id), 1.0)

  return {
    tiedBefore: ties.length,
    compactScore: 1.0,
    linearScoreBefore: transfer.targetScoreBefore,
    linearScoreAfter: transfer.targetScoreAfter,
    rejectedInadmissible: synth.rejectedInadmissible,
  }
}

// ---------------------------------------------------------------------------
// 4. Interventional Causal Science Lab (Confounded Passenger vs True Mechanism)
// ---------------------------------------------------------------------------

function buildCausalLab(): {
  readonly lab: InterventionalScienceLab
  readonly fullConfig: ArchitectureConfig
  readonly minimalConfig: ArchitectureConfig
} {
  const lab = new InterventionalScienceLab()

  lab.registerDomain({
    id: 'domain_graph_planning',
    name: 'Held-Out Graph Planning',
    isTransferDomain: false,
    evaluate: (config, seed) => {
      const taskOffset = (((seed % 5) - 2) * 0.004)
      let score = 0.15 + taskOffset
      // True cross-domain causal mechanism
      if (config.macro_abstraction) {
        score += 0.48
      }
      // Synergistic mechanism (causally necessary inside fullConfig, ineffective alone)
      if (config.macro_abstraction && config.macro_pruner) {
        score += 0.18
      }
      // Domain-specific mechanism (causally sufficient on primary, zero on transfer)
      if (config.graph_cache_index) {
        score += 0.16
      }
      // Note: passenger_telemetry_tag is intentionally ignored (zero causal effect)
      return Math.max(0, Math.min(1, score))
    },
  })

  lab.registerDomain({
    id: 'domain_symbolic_transfer',
    name: 'Held-Out Symbolic Rewriting Transfer',
    isTransferDomain: true,
    evaluate: (config, seed) => {
      const taskOffset = ((((seed + 2) % 5) - 2) * 0.004)
      let score = 0.12 + taskOffset
      // Only macro_abstraction transfers across domains
      if (config.macro_abstraction) {
        score += 0.52
      }
      return Math.max(0, Math.min(1, score))
    },
  })

  // Generate 60 deterministic observational logs where passenger_telemetry_tag strongly confounds macro_abstraction
  const observationalConfigs: ArchitectureConfig[] = []
  for (let i = 0; i < 60; i += 1) {
    const macroOn = i % 2 === 0
    // 56/60 co-occurrence (93.3%) creates high spurious correlation r > 0.85
    const flipPassenger = i === 3 || i === 18 || i === 33 || i === 48
    const passengerOn = flipPassenger ? !macroOn : macroOn
    observationalConfigs.push({
      macro_abstraction: macroOn,
      passenger_telemetry_tag: passengerOn,
      graph_cache_index: i % 4 === 1 || i % 4 === 2,
      macro_pruner: macroOn && i % 5 !== 0,
    })
  }

  lab.recordObservationalBatch(observationalConfigs, 'domain_graph_planning', [17, 29])

  const fullConfig: ArchitectureConfig = {
    macro_abstraction: true,
    passenger_telemetry_tag: true,
    graph_cache_index: true,
    macro_pruner: true,
  }
  const minimalConfig: ArchitectureConfig = {
    macro_abstraction: false,
    passenger_telemetry_tag: false,
    graph_cache_index: false,
    macro_pruner: false,
  }

  return { lab, fullConfig, minimalConfig }
}

function verifyInterventionalCausalLab(): {
  readonly passengerCorr: number
  readonly passengerDoDelta: number
  readonly mechanismKnockout: number
  readonly mechanismTransferKnockIn: number
} {
  const { lab, fullConfig, minimalConfig } = buildCausalLab()

  const passenger = lab.auditComponent('passenger_telemetry_tag', fullConfig, minimalConfig)
  assert.ok(
    passenger.observationalCorrelation > 0.8,
    `Passenger must have high confounded observational correlation (>0.8), got ${passenger.observationalCorrelation.toFixed(4)}`,
  )
  assert.equal(passenger.knockoutDelta, 0, 'Passenger knockout do-delta must be exact 0')
  assert.equal(passenger.knockInSourceDelta, 0, 'Passenger source knock-in do-delta must be exact 0')
  assert.equal(passenger.knockInTransferDelta, 0, 'Passenger transfer knock-in do-delta must be exact 0')
  assert.equal(passenger.verdict, 'spurious_correlation')

  const mechanism = lab.auditComponent('macro_abstraction', fullConfig, minimalConfig)
  assert.ok(
    mechanism.knockoutDelta > 0.4,
    `True mechanism knockout delta must exceed 0.4, got ${mechanism.knockoutDelta.toFixed(4)}`,
  )
  assert.ok(
    mechanism.knockInSourceDelta > 0.4,
    `True mechanism source knock-in delta must exceed 0.4, got ${mechanism.knockInSourceDelta.toFixed(4)}`,
  )
  assert.ok(
    mechanism.knockInTransferDelta > 0.4,
    `True mechanism cross-domain knock-in delta must exceed 0.4, got ${mechanism.knockInTransferDelta.toFixed(4)}`,
  )
  assert.equal(mechanism.verdict, 'cross_domain_transferable')

  const domainSpecific = lab.auditComponent('graph_cache_index', fullConfig, minimalConfig)
  assert.ok(domainSpecific.knockInSourceDelta > 0.1)
  assert.equal(domainSpecific.knockInTransferDelta, 0)
  assert.equal(domainSpecific.verdict, 'causally_sufficient')

  const synergistic = lab.auditComponent('macro_pruner', fullConfig, minimalConfig)
  assert.ok(synergistic.knockoutDelta > 0.1)
  assert.equal(synergistic.knockInSourceDelta, 0)
  assert.equal(synergistic.verdict, 'causally_necessary')

  return {
    passengerCorr: passenger.observationalCorrelation,
    passengerDoDelta: passenger.knockoutDelta,
    mechanismKnockout: mechanism.knockoutDelta,
    mechanismTransferKnockIn: mechanism.knockInTransferDelta,
  }
}

// ---------------------------------------------------------------------------
// 5. Fixed-Resource Saturation vs Open-Ended Framework Expansion
// ---------------------------------------------------------------------------

function verifySaturationVsExpansion(): void {
  const fixed = simulateSaturationVsExpansion({
    fixedSpaceSize: 12,
    maxSteps: 10,
    discoveryPerStep: 3,
  })
  assert.equal(fixed.finalAmbientCeiling, 12)
  assert.equal(fixed.finalDiscoveredCount, 12)
  assert.equal(fixed.saturatedStep, 5)
  assert.equal(fixed.finalDelta, 0, 'Fixed finite space must saturate to delta = 0')

  const expanded = simulateSaturationVsExpansion({
    fixedSpaceSize: 12,
    maxSteps: 10,
    discoveryPerStep: 3,
    expansionSchedule: [
      { atStep: 5, addedSpace: 12 },
      { atStep: 8, addedSpace: 12 },
    ],
  })
  assert.equal(expanded.finalAmbientCeiling, 36)
  assert.equal(expanded.finalDiscoveredCount, 30)
  assert.ok(expanded.finalDiscoveredCount > fixed.finalAmbientCeiling)
  assert.ok(expanded.finalDelta > 0, 'Framework expansion must sustain positive discovery past fixed ceiling')
}

// ---------------------------------------------------------------------------
// 6. Fail-Closed Negative-Control Mutants (3/3 Killed)
// ---------------------------------------------------------------------------

function verifyNegativeControlMutants(): number {
  let mutantsKilled = 0

  // Mutant 1: Replace Pareto archive with greedy scalar selection on stepping-stone trap
  const mutant1 = runSteppingStoneExperiment('greedy_scalar')
  assert.equal(mutant1.discoveredComposite, false)
  assert.ok(
    mutant1.finalUtility < 1.0,
    'Mutant 1: disabling Pareto stepping-stone retention must fail to reach 1.00',
  )
  mutantsKilled += 1

  // Mutant 2: Disable admissibility guard and cross-branch transfer in CoEvolutionMatrix
  const mutantMatrix = new CoEvolutionMatrix()
  for (const agent of buildCoEvolutionAgents()) {
    mutantMatrix.addAgent(agent)
  }
  mutantMatrix.addFamily(
    makeSeriesFamily(
      'unconstrained',
      'Unconstrained',
      { scale: 10, maxStepBudget: 50, constraintLevel: 0 },
      77,
      true,
    ),
  )
  const mutantGrid: readonly ProblemFamilyParams[] = [
    { scale: 15, maxStepBudget: 0, constraintLevel: 99, extra: { inadmissible: true } },
    { scale: 20, maxStepBudget: 5, constraintLevel: 3 },
  ]
  const mutantSynth = mutantMatrix.synthesizeDistinguishingFamily(
    (theta, xi) =>
      makeSeriesFamily(
        `mut_s${theta.scale}_b${theta.maxStepBudget}`,
        'Mutant Family',
        theta,
        xi,
        theta.extra?.inadmissible !== true,
      ),
    mutantGrid,
    {
      enforceAdmissibility: false,
      seed: 9001,
    },
  )
  assert.equal(mutantSynth.found, true)
  assert.equal(
    mutantSynth.family?.referenceSolvable(),
    false,
    'Mutant 2a: disabling admissibility guard must accept unsolvable degenerate challenge',
  )
  const mutantNoTransfer = mutantMatrix.transferWinningCapabilities(
    'solver_compressed',
    'solver_linear',
    mutantSynth.family?.id ?? '',
    { allowCrossBranchTransfer: false },
  )
  assert.equal(mutantNoTransfer.transferred, false)
  assert.equal(
    mutantNoTransfer.targetScoreAfter,
    0.0,
    'Mutant 2b: disabling cross-branch transfer must leave losing branch stuck at 0.00',
  )
  mutantsKilled += 1

  // Mutant 3: Replace do-interventions with observational correlation proxy
  const { lab, fullConfig, minimalConfig } = buildCausalLab()
  const mutantPassenger = lab.auditComponent(
    'passenger_telemetry_tag',
    fullConfig,
    minimalConfig,
    { useObservationalProxyInsteadOfDo: true },
  )
  assert.notEqual(
    mutantPassenger.verdict,
    'spurious_correlation',
    'Mutant 3: observational proxy must misclassify confounded passenger as causal',
  )
  mutantsKilled += 1

  return mutantsKilled
}

function main(): void {
  const t0 = performance.now()

  const econ = verifyBreakEvenEconomics()
  const pareto = verifySteppingStonePareto()
  const coevo = verifyCoEvolutionMatrix()
  const causal = verifyInterventionalCausalLab()
  verifySaturationVsExpansion()
  const mutantsKilled = verifyNegativeControlMutants()

  assert.equal(mutantsKilled, 3, 'All 3 negative-control mutants must be killed')

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS capability-ecology | breakeven_combos=${econ.combinationsChecked} (n*=${econ.workedBreakEven}, save40=${econ.workedSavingsPct.toFixed(1)}%)` +
      ` | stepping_stone greedy=${pareto.greedyFinal.toFixed(2)} vs pareto_gen2=${pareto.paretoGen2.toFixed(2)}` +
      ` | coevo tie=${coevo.tiedBefore} sep=${coevo.compactScore.toFixed(2)}v${coevo.linearScoreBefore.toFixed(2)} transfer->${coevo.linearScoreAfter.toFixed(2)} (inadmissible_rej=${coevo.rejectedInadmissible})` +
      ` | causal passenger_r=${causal.passengerCorr.toFixed(3)} do=${causal.passengerDoDelta.toFixed(2)} mech_ko=${causal.mechanismKnockout.toFixed(2)} mech_xfer=${causal.mechanismTransferKnockIn.toFixed(2)}` +
      ` | mutants=${mutantsKilled}/3 killed | ${elapsedMs}ms`,
  )
}

main()
