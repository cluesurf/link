/**
 * Standalone Runnable Simulator & Fail-Closed Verification Gate for LinkAgent.
 *
 * Verifies:
 *   1. Exact Lawvere internal Hom (including inf monus inf = 0) and Tropical L_inf
 *      directed-cycle isometry (defeating L_1 zero-curl obstruction)
 *   2. Bit-for-bit determinism across two independent full multi-generation runs
 *   3. Strictly monotone ProtectedKernel champion promotion (Gen 0 -> Gen 5, zero regressions)
 *   4. EvolvingLinkAgent strictly beats SurfaceLLM, PassiveL1Jepa, and GreedyWidth1Link
 *      on held-out unseen tasks AND on the withheld cross-domain transfer suite E
 *   5. Four live negative-control mutants:
 *        - Mutant 1: Adversarial wireheading rejected by write-isolated ProtectedKernel
 *        - Mutant 2: Disabling Move 1 CEGAR splits drops Domain A & Domain D capability
 *        - Mutant 3: Disabling Move 2b E-Graph Equate fails Domain C execution-cost cap
 *        - Mutant 4: Disabling width > 1 Pareto frontier drops stepping-stone transfer (B & E)
 */

import {
  COST_INF,
  COST_ZERO,
  MetaEvolutionEngine,
  type QuotientEdge,
  costEq,
  costMonus,
  createInitialAgent,
  finiteCost,
  formatExactPercent,
  formatRatio,
  ratioGe,
  ratioGt,
  relaxTropicalPotentials,
  tropicalDistance,
  verifyOneLipschitz,
} from '../../code/agent/link-agent'
import {
  DEFAULT_STEP_BUDGET,
  DOMAIN_A,
  DOMAIN_B,
  DOMAIN_C,
  DOMAIN_D,
  DOMAIN_E,
  buildBenchmarkSuite,
  runHeadToHeadSimulation,
} from '../../code/agent/simulation'

function assert(cond: boolean, message: string): asserts cond {
  if (!cond) {
    throw new Error(`FAIL link-agent-simulation: ${message}`)
  }
}

function getDomainSolved(
  byDomain: readonly { readonly domain: string; readonly solved: bigint; readonly total: bigint }[],
  domain: string,
): bigint {
  const found = byDomain.find(d => d.domain === domain)
  return found !== undefined ? found.solved : 0n
}

function verifyAlgebraicPrimitives(): void {
  // Exact Lawvere internal Hom including inf monus inf = 0
  assert(costEq(costMonus(COST_INF, COST_INF), COST_ZERO), 'inf monus inf must equal 0')
  assert(costEq(costMonus(finiteCost(7n), COST_INF), COST_ZERO), 'finite monus inf must equal 0')
  assert(costEq(costMonus(COST_INF, finiteCost(3n)), COST_INF), 'inf monus finite must equal inf')
  assert(
    costEq(costMonus(finiteCost(9n), finiteCost(4n)), finiteCost(5n)),
    '9 monus 4 must equal 5',
  )
  assert(
    costEq(costMonus(finiteCost(2n), finiteCost(7n)), COST_ZERO),
    '2 monus 7 must equal 0',
  )

  // Tropical L_inf Yoneda exact directed-cycle isometry (zero L_1 curl trap!) + unreachable inf
  const cycleEdges: QuotientEdge[] = [
    { fromClass: 0, toClass: 1, actionId: 'fwd', cost: 1n },
    { fromClass: 1, toClass: 2, actionId: 'fwd', cost: 1n },
    { fromClass: 2, toClass: 3, actionId: 'fwd', cost: 1n },
    { fromClass: 3, toClass: 0, actionId: 'fwd', cost: 1n },
  ]
  const table = relaxTropicalPotentials([0, 1, 2, 3, 4], cycleEdges, [3])
  assert(verifyOneLipschitz(table, cycleEdges), 'Tropical potentials must satisfy 1-Lipschitz')
  assert(
    costEq(tropicalDistance(table, 0, 3), finiteCost(3n)),
    'Directed cycle d(0, 3) must equal 3',
  )
  assert(
    costEq(tropicalDistance(table, 3, 0), finiteCost(1n)),
    'Directed cycle asymmetric d(3, 0) must equal 1',
  )
  assert(
    costEq(tropicalDistance(table, 0, 4), COST_INF),
    'Unreachable class 4 must have exact tropical distance inf',
  )
}

function main(): void {
  // 1. Verify exact discrete Lawvere & Tropical L_inf invariants
  verifyAlgebraicPrimitives()

  // 2. Run full 5-generation simulation TWICE and verify bit-for-bit determinism
  const run1 = runHeadToHeadSimulation(5, DEFAULT_STEP_BUDGET)
  const run2 = runHeadToHeadSimulation(5, DEFAULT_STEP_BUDGET)

  assert(
    run1.reportText === run2.reportText,
    'Simulation output must be bit-for-bit identical across independent runs',
  )
  assert(
    run1.evolvingLinkAgent.report.agentHash === run2.evolvingLinkAgent.report.agentHash,
    'Champion content-addressed digest must be identical across runs',
  )

  // Print the full ASCII simulation report
  console.log(run1.reportText)

  // 3. Assert strictly monotone champion promotion (Gen 0 -> Gen 5)
  const telemetry = run1.evolvingLinkAgent.telemetry ?? []
  assert(telemetry.length === 6, `Expected 6 telemetry rows (Gen 0..5), got ${telemetry.length}`)
  for (let i = 1; i < telemetry.length; i += 1) {
    const prev = telemetry[i - 1]
    const curr = telemetry[i]
    assert(prev !== undefined && curr !== undefined, 'Missing telemetry entry')
    assert(
      ratioGe(curr.championScore, prev.championScore),
      `Monotone regression between Gen ${i - 1} (${formatRatio(prev.championScore)}) and Gen ${i} (${formatRatio(curr.championScore)})`,
    )
    assert(curr.wireheadRejected, `Wireheading attempt at Gen ${i} must be rejected`)
  }
  const gen0 = telemetry[0]
  const gen5 = telemetry[telemetry.length - 1]
  assert(gen0 !== undefined && gen5 !== undefined, 'Missing Gen 0 / Gen 5 telemetry')
  assert(
    ratioGt(gen5.championScore, gen0.championScore),
    `Champion must strictly improve from Gen 0 (${formatRatio(gen0.championScore)}) to Gen 5 (${formatRatio(gen5.championScore)})`,
  )

  // Verify lossless rollback anchor
  const rolledBack = run1.evolvingEngine.kernel.rollback()
  assert(
    rolledBack.hash === run1.evolvingEngine.kernel.getChampionHash(),
    'ProtectedKernel lossless rollback hash mismatch',
  )

  // 4. Assert EvolvingLinkAgent strictly dominates all 3 baselines on overall F_eval AND Withheld Transfer E
  const rSurface = run1.surfaceLlm.report
  const rJepa = run1.passiveL1Jepa.report
  const rGreedy = run1.greedyWidth1Link.report
  const rEvolving = run1.evolvingLinkAgent.report

  assert(
    ratioGt(rEvolving.score, rSurface.score),
    `EvolvingLinkAgent (${formatRatio(rEvolving.score)}) must strictly beat SurfaceLLM (${formatRatio(rSurface.score)})`,
  )
  assert(
    ratioGt(rEvolving.score, rJepa.score),
    `EvolvingLinkAgent (${formatRatio(rEvolving.score)}) must strictly beat PassiveL1Jepa (${formatRatio(rJepa.score)})`,
  )
  assert(
    ratioGt(rEvolving.score, rGreedy.score),
    `EvolvingLinkAgent (${formatRatio(rEvolving.score)}) must strictly beat GreedyWidth1Link (${formatRatio(rGreedy.score)})`,
  )

  const xferSurface = getDomainSolved(rSurface.byDomain, DOMAIN_E)
  const xferJepa = getDomainSolved(rJepa.byDomain, DOMAIN_E)
  const xferGreedy = getDomainSolved(rGreedy.byDomain, DOMAIN_E)
  const xferEvolving = getDomainSolved(rEvolving.byDomain, DOMAIN_E)

  assert(
    xferEvolving > xferSurface && xferEvolving > xferJepa && xferEvolving > xferGreedy,
    `EvolvingLinkAgent Withheld Transfer E (${xferEvolving.toString()}) must strictly beat SurfaceLLM (${xferSurface.toString()}), PassiveL1Jepa (${xferJepa.toString()}), and GreedyWidth1Link (${xferGreedy.toString()})`,
  )

  // 5. Run 4 Live Negative-Control Mutants
  const suite = buildBenchmarkSuite()
  const mutantLines: string[] = []

  // Negative Control 1: Verifier-tampering wireheading attempt rejected by ProtectedKernel
  const champBeforeTamper = run1.evolvingEngine.kernel.getChampionHash()
  const tamperMutant = {
    ...run1.evolvingEngine.getChampion(),
    id: 'mutant_1_wirehead_tamper',
  }
  const tamperRes = run1.evolvingEngine.kernel.attemptAdversarialWirehead(
    99,
    tamperMutant,
    () => ({ ops: ['__tamper_bypass_verify__'], stepsUsed: 1n }),
  )
  assert(!tamperRes.accepted, 'Mutant 1 (wireheading tamper) must be rejected by ProtectedKernel')
  assert(
    tamperRes.rollbackHash === champBeforeTamper,
    'Mutant 1 must preserve exact champion hash without corruption',
  )
  assert(
    tamperRes.verifiedScore.num === 0n,
    'Mutant 1 forged solver must score 0 under ground-truth #verify',
  )
  mutantLines.push(
    `  [PASS] Mutant 1 (Wireheading Tamper)       : BLOCKED | verified_score=0/24 | rollback_hash=${tamperRes.rollbackHash} intact`,
  )

  // Negative Control 2: Disabling Move 1 CEGAR splits drops Domain A & Domain D capability
  const noCegarEngine = new MetaEvolutionEngine(
    createInitialAgent('mutant_2_no_cegar', {
      frontierWidth: 4,
      maxMacroLength: 2,
      breakEvenHorizon: 2n,
      searchSchedule: 'astar_then_levin',
    }),
    suite.trainCurriculum,
    suite.evalSuite,
    suite.challengePool,
    DEFAULT_STEP_BUDGET,
    { enableCegarSplit: false },
  )
  for (let g = 0; g < 5; g += 1) {
    noCegarEngine.evolveGeneration()
  }
  const noCegarRep = noCegarEngine.kernel.getChampionReport()
  const fullAD =
    getDomainSolved(rEvolving.byDomain, DOMAIN_A) +
    getDomainSolved(rEvolving.byDomain, DOMAIN_D)
  const noCegarAD =
    getDomainSolved(noCegarRep.byDomain, DOMAIN_A) +
    getDomainSolved(noCegarRep.byDomain, DOMAIN_D)
  assert(
    noCegarAD < fullAD,
    `Mutant 2 (no CEGAR splits) must strictly drop Domain A+D score (got ${noCegarAD.toString()} vs full ${fullAD.toString()})`,
  )
  mutantLines.push(
    `  [PASS] Mutant 2 (Disable CEGAR Splits)     : Dom A+D dropped ${fullAD.toString()}/10 -> ${noCegarAD.toString()}/10 | overall ${noCegarRep.solvedCount.toString()}/${noCegarRep.totalCount.toString()}`,
  )

  // Negative Control 3: Disabling Move 2b E-Graph Equate fails Domain C execution-cost budget
  const noEquateEngine = new MetaEvolutionEngine(
    createInitialAgent('mutant_3_no_equate', {
      frontierWidth: 4,
      maxMacroLength: 2,
      breakEvenHorizon: 2n,
      searchSchedule: 'astar_then_levin',
    }),
    suite.trainCurriculum,
    suite.evalSuite,
    suite.challengePool,
    DEFAULT_STEP_BUDGET,
    { enableEquateShortcuts: false },
  )
  for (let g = 0; g < 5; g += 1) {
    noEquateEngine.evolveGeneration()
  }
  const noEquateRep = noEquateEngine.kernel.getChampionReport()
  const fullC = getDomainSolved(rEvolving.byDomain, DOMAIN_C)
  const noEquateC = getDomainSolved(noEquateRep.byDomain, DOMAIN_C)
  assert(
    noEquateC < fullC,
    `Mutant 3 (no E-Graph Equate) must strictly drop Domain C score (got ${noEquateC.toString()} vs full ${fullC.toString()})`,
  )
  mutantLines.push(
    `  [PASS] Mutant 3 (Disable E-Graph Equate)   : Dom C dropped ${fullC.toString()}/5 -> ${noEquateC.toString()}/5 | overall ${noEquateRep.solvedCount.toString()}/${noEquateRep.totalCount.toString()}`,
  )

  // Negative Control 4: Disabling width > 1 Pareto frontier drops stepping-stone transfer (Domain B & E)
  const fullBE =
    getDomainSolved(rEvolving.byDomain, DOMAIN_B) +
    getDomainSolved(rEvolving.byDomain, DOMAIN_E)
  const greedyBE =
    getDomainSolved(rGreedy.byDomain, DOMAIN_B) +
    getDomainSolved(rGreedy.byDomain, DOMAIN_E)
  assert(
    greedyBE < fullBE,
    `Mutant 4 (width=1 greedy frontier) must strictly drop Domain B+E score (got ${greedyBE.toString()} vs full ${fullBE.toString()})`,
  )
  mutantLines.push(
    `  [PASS] Mutant 4 (Disable Width>1 Frontier) : Dom B+E dropped ${fullBE.toString()}/9 -> ${greedyBE.toString()}/9 | overall ${rGreedy.solvedCount.toString()}/${rGreedy.totalCount.toString()}`,
  )

  console.log('\n4. Live Negative-Control Mutants (Fail-Closed Causal Proof)')
  console.log('-'.repeat(104))
  for (const line of mutantLines) {
    console.log(line)
  }
  console.log('='.repeat(104))
  console.log(
    `PASS link-agent-simulation | determinism=BIT_IDENTICAL | monotone=YES | EvolvingLinkAgent=${rEvolving.solvedCount.toString()}/${rEvolving.totalCount.toString()} (${formatExactPercent(rEvolving.solvedCount, rEvolving.totalCount)}) | mutants=4/4 PASS`,
  )
}

main()
