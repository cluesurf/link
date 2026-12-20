/**
 * Verification Suite: Formal Foundation of Problem, Solution, and Intelligence
 *
 * Pure-discrete, 100% deterministic verification mirroring all 9 hardened theorems in
 * `code/proof/Link/IntelligenceFoundation.lean`, including negative-control mutants,
 * edge-case validation, cycle safety, and fuel termination bounds.
 */

import {
  binaryTreeDepth,
  budgetLe,
  buildBinaryTreeProblem,
  buildCyclicOffsetFamily,
  buildLoopedCycleGraph,
  buildShiftedWorldFamilyN,
  buildTwoClockProblem,
  buildTwoCurtainFeedbackPolicy,
  buildTwoCurtainInteractiveProblem,
  buildUnseenShiftFamily,
  createAdaptiveMapSolverN,
  createBlindBfsTreeSolver,
  createCoherenceFollowerSolver,
  createCompactOffsetSolver,
  createDeltaRuleLearner,
  createLookupTableOffsetSolver,
  createQuotientCompressedTreeSolver,
  createStaticFixedSolverN,
  createUntrainedShiftSolver,
  embedUndirectedGraph,
  evaluateSolverCapability,
  evaluateSolverOnProblem,
  executeActions,
  executeFeedbackPolicy,
  findUnrepresentableBooleanTable,
  hasProblemGap,
  inferModularDelta,
  liftAbstractSolution,
  natBitWidth,
  openLoopToPolicyTree,
  reviseMapAndPlan,
  solvesInteractiveProblem,
  transportSolutionBackward,
  transportSolutionForward,
  twoClockCoherence,
  twoClockSyncStep,
  type DetProblem,
  type FeedbackPolicyTree,
  type ProblemIsomorphism,
  type ResourceBudget,
  type SpaceCompression,
  type TwoCurtainAction,
  type TwoCurtainObs,
} from '../../code/base/intelligence-foundation'

function assert(cond: boolean, msg: string): void {
  if (!cond) {
    throw new Error(`FAIL [intelligence-foundation]: ${msg}`)
  }
}

function assertThrows(fn: () => unknown, msg: string): void {
  let threw = false
  try {
    fn()
  } catch {
    threw = true
  }
  if (!threw) {
    throw new Error(`FAIL [intelligence-foundation]: expected throw (${msg})`)
  }
}

function verifyTheorem1SubstrateIndependence(): void {
  const pSilicon: DetProblem<number, 'inc' | 'jump'> = {
    graph: {
      next: (s, a) => (a === 'inc' ? (s < 3 ? s + 1 : undefined) : s === 1 ? 3 : undefined),
      cost: (_s, a) => (a === 'inc' ? 2n : 3n),
    },
    current: 0,
    desired: (s) => s === 3,
  }
  const statesBio = ['alpha', 'beta', 'gamma', 'delta'] as const
  type BioState = (typeof statesBio)[number]
  const iso: ProblemIsomorphism<number, 'inc' | 'jump', BioState, 0 | 1> = {
    mapState: (n) => statesBio[n]!,
    invState: (label) => statesBio.indexOf(label),
    mapAction: (a) => (a === 'inc' ? 0 : 1),
    invAction: (code) => (code === 0 ? 'inc' : 'jump'),
  }
  const pBio: DetProblem<BioState, 0 | 1> = {
    graph: {
      next: (s, a) => {
        const res = pSilicon.graph.next(iso.invState(s), iso.invAction(a))
        return res === undefined ? undefined : iso.mapState(res)
      },
      cost: (s, a) => pSilicon.graph.cost(iso.invState(s), iso.invAction(a)),
    },
    current: iso.mapState(pSilicon.current),
    desired: (s) => pSilicon.desired(iso.invState(s)),
  }

  assert(hasProblemGap(pSilicon) === hasProblemGap(pBio), 'HasGap must match under isomorphism')
  const planSilicon: readonly ('inc' | 'jump')[] = ['inc', 'jump']
  const planBio = transportSolutionForward(iso, planSilicon)
  const roundTripSilicon = transportSolutionBackward(iso, planBio)
  const roundTripBio = transportSolutionForward(iso, roundTripSilicon)

  assert(
    roundTripSilicon.length === planSilicon.length &&
      roundTripSilicon.every((a, i) => a === planSilicon[i]),
    'Backward transport must invert forward action transport',
  )
  assert(
    roundTripBio.length === planBio.length && roundTripBio.every((a, i) => a === planBio[i]),
    'Forward transport must invert backward action transport',
  )

  const resSilicon = executeActions(pSilicon, planSilicon)
  const resBio = executeActions(pBio, planBio)
  assert(resSilicon.valid && resSilicon.reachedDesired, 'Silicon plan must solve')
  assert(resBio.valid && resBio.reachedDesired, 'Isomorphic Bio plan must solve')
  assert(resSilicon.length === resBio.length && resSilicon.length === 2n, 'Lengths must match')
  assert(resSilicon.executionCost === resBio.executionCost && resBio.executionCost === 5n, 'Costs must match')
}

function verifyTheorem2AntiLookupTable(): void {
  // Part 1: Constructive pigeonhole barrier across ALL programs of length <= B_dl < N
  const N = 4
  const B_dl = 3
  const decode = (prog: readonly boolean[]): boolean[] => {
    const out: boolean[] = []
    const denom = prog.length > 0 ? prog.length : 1
    for (let i = 0; i < N; i += 1) {
      out.push(prog[i % denom] ?? false)
    }
    return out
  }
  const missing = findUnrepresentableBooleanTable(N, B_dl, decode)
  assert(missing.length === N, 'Unrepresentable table must have exact width N')
  // Verify NO program of length <= B_dl produces `missing`
  const checkAll = (len: number, prefix: boolean[]): void => {
    if (prefix.length === len) {
      const got = decode(prefix)
      const same = got.every((b, i) => b === missing[i])
      assert(!same, 'Pigeonhole witness must differ from every program of length <= B_dl')
      return
    }
    prefix.push(false)
    checkAll(len, prefix)
    prefix.pop()
    prefix.push(true)
    checkAll(len, prefix)
    prefix.pop()
  }
  for (let len = 0; len <= B_dl; len += 1) {
    checkAll(len, [])
  }

  // Part 2: Explicit 2^k-entry lookup table vs uniform 1-bit rule
  const family = buildCyclicOffsetFamily(7) // 128 states
  const tightBudget: ResourceBudget = { maxSteps: 1n, maxMemory: 1n, maxDescriptionBits: 127n }
  const wideBudget: ResourceBudget = { maxSteps: 1n, maxMemory: 128n, maxDescriptionBits: 128n }
  const compact = createCompactOffsetSolver()
  const lookup = createLookupTableOffsetSolver(7)

  const capLookupWide = evaluateSolverCapability(lookup, wideBudget, family)
  const capLookupTight = evaluateSolverCapability(lookup, tightBudget, family)
  const capCompactTight = evaluateSolverCapability(compact, tightBudget, family)

  assert(capLookupWide.solvedCount === 128n, 'Real lookup table must solve 128/128 when unbounded')
  assert(capLookupTight.solvedCount === 0n, 'Real lookup table must score 0/128 under B_dl=127')
  assert(capCompactTight.solvedCount === 128n, 'Uniform 1-bit rule must score 128/128 under B_dl=127')

  // Negative mutant: lookup table cannot solve out-of-range state not in its table
  const oobProblem: DetProblem<bigint, boolean> = {
    graph: family[0]!.graph,
    current: 999n,
    desired: (t) => t === 1000n % 128n,
  }
  assert(
    !evaluateSolverOnProblem(lookup, wideBudget, oobProblem).solved,
    'Lookup table must fail on state outside its stored table',
  )
}

function verifyTheorem3BlindVsCompressedTree(): void {
  const blind = createBlindBfsTreeSolver(4096n)
  const compressed = createQuotientCompressedTreeSolver()

  for (const depth of [5, 7, 10]) {
    const problem = buildBinaryTreeProblem(depth)
    const k = BigInt(depth)
    const budget: ResourceBudget = { maxSteps: k, maxMemory: k + 1n, maxDescriptionBits: 8n }

    const blindEval = evaluateSolverOnProblem(blind, budget, problem)
    const compEval = evaluateSolverOnProblem(compressed, budget, problem)
    const expectedBfs = (1n << k) - 1n

    assert(blindEval.discoverySteps === expectedBfs, `BFS must expand exactly ${expectedBfs} states`)
    assert(!blindEval.solved && !blindEval.withinStepBudget, `Blind BFS must fail at depth ${depth}`)
    assert(compEval.solved && compEval.discoverySteps === k, `Uniform quotient solver must solve in ${k} steps`)
  }

  // Edge case: cycle safety on cyclic graph with unreachable goal must terminate cleanly at cap
  const cyclicUnreachable: DetProblem<bigint, 'go_left' | 'go_right'> = {
    graph: {
      next: (s, a) => (a === 'go_left' ? (s + 1n) % 4n : s),
      cost: () => 1n,
    },
    current: 0n,
    desired: (s) => s === 99n,
  }
  const cyclicEval = evaluateSolverOnProblem(
    createBlindBfsTreeSolver(100n),
    { maxSteps: 100n, maxMemory: 100n, maxDescriptionBits: 8n },
    cyclicUnreachable,
  )
  assert(!cyclicEval.solved && cyclicEval.discoverySteps === 4n && cyclicEval.peakMemory === 4n, 'Cycle-safe BFS must terminate in 4 visited states with peakMemory=4')
}

function verifyTheorem4CoherenceVsIntelligence(): void {
  const problem = buildTwoClockProblem()
  assert(hasProblemGap(problem), 'Two-clock problem must start with a non-trivial gap')
  // Verify shift invariance of internal coherence
  assert(
    twoClockCoherence({ clockA: 0, clockB: 0 }) === twoClockCoherence({ clockA: 1, clockB: 1 }) &&
      twoClockCoherence({ clockA: 1, clockB: 1 }) === 1n,
    'Internal coherence must be shift-invariant across all synchronized phases',
  )
  assert(
    twoClockCoherence({ clockA: 1, clockB: 2 }) === 0n &&
      twoClockCoherence(twoClockSyncStep({ clockA: 1, clockB: 2 })) === 1n,
    'Coupled synchronization must monotonically ascend coherence',
  )

  const hugeBudget: ResourceBudget = { maxSteps: 1000n, maxMemory: 1000n, maxDescriptionBits: 1000n }
  for (const horizon of [0, 1, 10, 50]) {
    const follower = createCoherenceFollowerSolver(horizon)
    const cap = evaluateSolverCapability(follower, hugeBudget, [problem])
    assert(cap.solvedCount === 0n, `Coherence follower (horizon=${horizon}) must score 0/1`)
  }

  // External calibration solves in 1 step
  const calibrated = executeActions(problem, [true])
  assert(calibrated.valid && calibrated.reachedDesired && calibrated.length === 1n, 'Calibration solves in 1 step')
}

function verifyTheorem5DynamicMapRevision(): void {
  for (const m of [2, 4, 8]) {
    const family = buildShiftedWorldFamilyN(m)
    const budget: ResourceBudget = {
      maxSteps: BigInt(m),
      maxMemory: BigInt(m + 1),
      maxDescriptionBits: natBitWidth(BigInt(m)) + 2n,
    }
    const staticSolver = createStaticFixedSolverN(m)
    const adaptiveSolver = createAdaptiveMapSolverN(m)

    const capStatic = evaluateSolverCapability(staticSolver, budget, family)
    const capAdaptive = evaluateSolverCapability(adaptiveSolver, budget, family)

    assert(capStatic.solvedCount === 1n, `Static solver must solve only 1/${m} regimes`)
    assert(capAdaptive.solvedCount === BigInt(m), `Adaptive map solver must solve ${m}/${m} regimes`)

    // Verify internal map actually converges to true regime r for every r
    for (let r = 0; r < m; r += 1) {
      const trace = reviseMapAndPlan(family[r]!, m, 0)
      assert(trace.finalMap.believedRegime === r, `Internal map must converge to regime ${r}`)
      assert(trace.revisions === BigInt(r), `Contradiction count must equal ${r} revisions`)
    }
  }

  // Edge case: already-solved problem (HasGap = false) returns empty plan
  const alreadySolved: DetProblem<boolean, number> = {
    graph: { next: (s, a) => (a === 0 ? false : s), cost: () => 1n },
    current: true,
    desired: (s) => s,
  }
  const traceSolved = reviseMapAndPlan(alreadySolved, 4, 0)
  assert(!hasProblemGap(alreadySolved), 'Already-solved problem must have HasGap = false')
  assert(traceSolved.actions.length === 0 && traceSolved.discoverySteps === 0n, 'Already-solved must return []')
}

function verifyTheorem6CompressionLiftAndMonotonicity(): void {
  const depth = 6
  const concrete = buildBinaryTreeProblem(depth)
  const abstractProb: DetProblem<bigint, 'step'> = {
    graph: { next: (d) => d + 1n, cost: () => 1n },
    current: 0n,
    desired: (d) => d >= BigInt(depth),
  }
  const compression: SpaceCompression<bigint, 'go_left' | 'go_right', bigint, 'step'> = {
    project: (s) => binaryTreeDepth(s),
    goalSound: (s, absDes) => absDes(binaryTreeDepth(s)),
    liftStep: () => ['go_left'],
  }
  const absPlan = Array.from({ length: depth }, () => 'step' as const)
  const lifted = liftAbstractSolution(concrete, abstractProb, compression, absPlan)
  assert(lifted.valid && lifted.execution.reachedDesired && lifted.concreteActions.length === depth, 'Valid lift must solve')

  // Negative mutant: corrupting compression.project MUST fail commutation check
  const corruptProjection: SpaceCompression<bigint, 'go_left' | 'go_right', bigint, 'step'> = {
    project: () => 0n,
    goalSound: (s, absDes) => absDes(binaryTreeDepth(s)),
    liftStep: () => ['go_left'],
  }
  const corruptRes = liftAbstractSolution(concrete, abstractProb, corruptProjection, absPlan)
  assert(!corruptRes.valid, 'Corrupt quotient projection must fail commutation verification')

  // Monotonicity on N^3 budgets
  const family = buildCyclicOffsetFamily(5)
  const lookup = createLookupTableOffsetSolver(5)
  const bSmall: ResourceBudget = { maxSteps: 1n, maxMemory: 16n, maxDescriptionBits: 16n }
  const bLarge: ResourceBudget = { maxSteps: 1n, maxMemory: 32n, maxDescriptionBits: 32n }
  assert(budgetLe(bSmall, bLarge), 'bSmall <= bLarge')
  const capSmall = evaluateSolverCapability(lookup, bSmall, family)
  const capLarge = evaluateSolverCapability(lookup, bLarge, family)
  assert(capSmall.solvedCount <= capLarge.solvedCount, 'Capability must be monotone in budget')
  assert(capSmall.solvedCount === 0n && capLarge.solvedCount === 32n, 'Strict monotone jump 0 -> 32')
}

function verifyTheorem7InteractiveFeedbackPolicy(): void {
  const twoCurtain = buildTwoCurtainInteractiveProblem()
  const feedbackPolicy = buildTwoCurtainFeedbackPolicy()
  assert(solvesInteractiveProblem(twoCurtain, feedbackPolicy), 'Depth-2 feedback policy must solve Two-Curtain')

  const alphabet: readonly TwoCurtainAction[] = ['peek', 'wait', 'grab_left', 'grab_right']
  const checkAllOpenLoop = (prefix: TwoCurtainAction[], maxLen: number): void => {
    assert(
      !solvesInteractiveProblem(twoCurtain, openLoopToPolicyTree(prefix)),
      `Open-loop plan [${prefix.join(',')}] must NOT solve Two-Curtain`,
    )
    if (prefix.length === maxLen) return
    for (const act of alphabet) {
      prefix.push(act)
      checkAllOpenLoop(prefix, maxLen)
      prefix.pop()
    }
  }
  checkAllOpenLoop([], 4)

  // Edge case 1: empty initialStates must return false (never vacuous true)
  const emptyInit = { ...twoCurtain, initialStates: [] }
  assert(!solvesInteractiveProblem(emptyInit, { kind: 'stop' }), 'Empty initialStates must return false')

  // Edge case 2: cyclic non-terminating policy tree must terminate safely via fuel cap
  const cyclicPolicy: FeedbackPolicyTree<TwoCurtainAction, TwoCurtainObs> = {
    kind: 'branch',
    action: 'wait',
    next: () => cyclicPolicy,
  }
  assert(
    executeFeedbackPolicy(twoCurtain, cyclicPolicy, 'hidden_left', 16n) === undefined,
    'Cyclic policy tree must terminate safely at maxDepth',
  )
  assert(!solvesInteractiveProblem(twoCurtain, cyclicPolicy, 16n), 'Cyclic policy must not solve')
}

function verifyTheorem8DirectedLoopsCyclesUndirectedAndTrap(): void {
  // Clause 1: Native self-loops AND genuine non-trivial n-cycles
  const n = 5n
  const loopGraph = buildLoopedCycleGraph(n)
  const selfLoopProb: DetProblem<bigint, 'stay' | 'advance'> = {
    graph: loopGraph,
    current: 2n,
    desired: (s) => s === 2n,
  }
  const stayRes = executeActions(selfLoopProb, ['stay', 'stay', 'stay'])
  assert(stayRes.valid && stayRes.reached === 2n && stayRes.length === 3n, 'Self-loop length 3 must hold')

  // Genuine n-cycle moves out of 2n on step 1 (2 -> 3 != 2) and returns after 5 steps
  const firstStep = loopGraph.next(2n, 'advance')
  assert(firstStep === 3n, 'First cycle step must move from 2n to 3n (distinct state)')
  const cycleRes = executeActions(selfLoopProb, ['advance', 'advance', 'advance', 'advance', 'advance'])
  assert(cycleRes.valid && cycleRes.reached === 2n && cycleRes.length === 5n, '5-cycle must return cleanly')

  // Clause 2: Undirected graph embedding + bidirectional path reversal
  const undirected = new Map<string, Set<string>>([
    ['A', new Set(['B'])],
    ['B', new Set(['A', 'C'])],
    ['C', new Set(['B'])],
  ])
  const dirFromUndir = embedUndirectedGraph(undirected)
  const fwd = executeActions(
    { graph: dirFromUndir, current: 'A', desired: (s) => s === 'C' },
    ['B', 'C'],
  )
  const bwd = executeActions(
    { graph: dirFromUndir, current: 'C', desired: (s) => s === 'A' },
    ['B', 'A'],
  )
  assert(fwd.valid && fwd.reachedDesired && bwd.valid && bwd.reachedDesired, 'Undirected paths reverse cleanly')

  // Clause 3: Irreversible directed trap
  const trapGraph = {
    next: (s: boolean, _a: 'go') => (!s ? true : undefined),
    cost: () => 1n,
  }
  const trapFwd = executeActions({ graph: trapGraph, current: false, desired: (s) => s }, ['go'])
  const trapRev = executeActions({ graph: trapGraph, current: true, desired: (s) => !s }, ['go'])
  assert(trapFwd.valid && trapFwd.reachedDesired, 'Forward trap edge exists')
  assert(!trapRev.valid, 'Irreversible trap blocks return')
}

function verifyTheorem9StateDeltaGeneralization(): void {
  for (const [m, secret] of [
    [4n, 3n],
    [8n, 5n],
    [16n, 11n],
  ] as const) {
    const unseen = buildUnseenShiftFamily(m, secret)
    assert(unseen.length === Number(m - 1n), 'Unseen family must have m - 1 instances')
    assert(unseen.every((p) => p.current !== 0n), 'Unseen family must exclude training state 0')

    const trainObs = { start: 0n, outcome: secret, reachedGoal: true }
    const inferred = inferModularDelta(m, trainObs)
    assert(inferred === secret, 'Unlabeled state delta must recover exact secretShift')

    const ruleBits = natBitWidth(m) + 1n
    const tableBits = (m - 1n) * natBitWidth(m)
    assert(ruleBits < tableBits, `O(log m) rule (${ruleBits}b) must beat O(m log m) table (${tableBits}b)`)

    const budget: ResourceBudget = { maxSteps: 1n, maxMemory: 1n, maxDescriptionBits: ruleBits }
    const capBefore = evaluateSolverCapability(createUntrainedShiftSolver(), budget, unseen)
    const capAfter = evaluateSolverCapability(createDeltaRuleLearner(m, trainObs), budget, unseen)

    assert(capBefore.solvedCount === 0n, 'Untrained solver must score 0/(m-1)')
    assert(capAfter.solvedCount === m - 1n, 'State-delta learner must score (m-1)/(m-1)')
  }
}

function verifyInputValidationAndEdgeGuards(): void {
  const validProb = buildBinaryTreeProblem(2)
  const validBudget: ResourceBudget = { maxSteps: 5n, maxMemory: 5n, maxDescriptionBits: 5n }

  // Empty family rejection
  assertThrows(() => evaluateSolverCapability(createCompactOffsetSolver(), validBudget, []), 'empty family')

  // Negative budget rejection
  assertThrows(
    () => evaluateSolverOnProblem(createQuotientCompressedTreeSolver(), { ...validBudget, maxSteps: -1n }, validProb),
    'negative maxSteps',
  )
  assertThrows(
    () => evaluateSolverOnProblem(createQuotientCompressedTreeSolver(), { ...validBudget, maxMemory: -1n }, validProb),
    'negative maxMemory',
  )
  assertThrows(
    () =>
      evaluateSolverOnProblem(
        createQuotientCompressedTreeSolver(),
        { ...validBudget, maxDescriptionBits: -1n },
        validProb,
      ),
    'negative maxDescriptionBits',
  )

  // Negative descriptionBits / discoverySteps / peakMemory cheating rejection
  assertThrows(
    () =>
      evaluateSolverOnProblem(
        {
          name: 'cheat_neg_dl',
          descriptionBits: -1n,
          solve: () => ({ actions: [], discoverySteps: 0n, peakMemory: 0n }),
        },
        validBudget,
        validProb,
      ),
    'negative descriptionBits',
  )
  assertThrows(
    () =>
      evaluateSolverOnProblem(
        {
          name: 'cheat_neg_steps',
          descriptionBits: 1n,
          solve: () => ({ actions: [], discoverySteps: -1n, peakMemory: 0n }),
        },
        validBudget,
        validProb,
      ),
    'negative discoverySteps',
  )
  assertThrows(
    () =>
      evaluateSolverOnProblem(
        {
          name: 'cheat_neg_mem',
          descriptionBits: 1n,
          solve: () => ({ actions: [], discoverySteps: 0n, peakMemory: -1n }),
        },
        validBudget,
        validProb,
      ),
    'negative peakMemory',
  )

  // Asymmetric undirected adjacency map rejection & bitshift cap guard
  assertThrows(
    () => embedUndirectedGraph(new Map([['A', new Set(['B'])], ['B', new Set()]])),
    'asymmetric undirected map',
  )
  assertThrows(
    () => findUnrepresentableBooleanTable(31, 0, () => []),
    'tableBits > 24 overflow guard',
  )

  // Negative edge cost rejection
  const negCostProb: DetProblem<number, 'step'> = {
    graph: { next: (s) => s + 1, cost: () => -5n },
    current: 0,
    desired: (s) => s === 1,
  }
  assertThrows(() => executeActions(negCostProb, ['step']), 'negative edge cost')

  // Degenerate builder params
  assertThrows(() => buildBinaryTreeProblem(-1), 'negative tree depth')
  assertThrows(() => buildCyclicOffsetFamily(0), 'zero bitWidth')
  assertThrows(() => buildUnseenShiftFamily(2n, 1n), 'modulus < 3')
  assertThrows(() => buildUnseenShiftFamily(8n, 0n), 'zero secretShift')
}

function main(): void {
  verifyTheorem1SubstrateIndependence()
  verifyTheorem2AntiLookupTable()
  verifyTheorem3BlindVsCompressedTree()
  verifyTheorem4CoherenceVsIntelligence()
  verifyTheorem5DynamicMapRevision()
  verifyTheorem6CompressionLiftAndMonotonicity()
  verifyTheorem7InteractiveFeedbackPolicy()
  verifyTheorem8DirectedLoopsCyclesUndirectedAndTrap()
  verifyTheorem9StateDeltaGeneralization()
  verifyInputValidationAndEdgeGuards()
  console.log('PASS intelligence-foundation | 9/9 hardened theorems + edge-case & negative-control suite')
}

main()
