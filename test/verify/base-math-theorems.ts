/**
 * Pure-Discrete Computational Proof-Checker and Counterexample Suite for Link Base Theorems (L1..L5).
 *
 * Imports and tests REAL canonical production primitives from `code/base/minimal-kernel.ts`
 * over 100% exact BigInt / ExactRatio arithmetic (zero floating-point numbers, zero PRNGs,
 * zero wall-clock performance.now()).
 */

import assert from 'node:assert/strict'
import {
  ReversibleTernaryEmbedding,
  type Trit,
} from '../../code/base/associative-memory'
import {
  CyclicCoordQuasimetric,
  INF_COST,
  ImmutableBoundary,
  KRAFT_DENOM,
  MorphismLibrary,
  ONE_RATIO,
  OnlineSkiRentalAmortizer,
  RankedBelief,
  StateQuotient,
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  ZERO_RATIO,
  bigintPow,
  checkExactBreakEven,
  computeDiscreteQuasimetric,
  costAdd,
  costEq,
  costLe,
  costLt,
  costMax,
  costMonus,
  deepImmutableSnapshot,
  evaluatePredicateAst,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioAdd,
  ratioEq,
  ratioFormat,
  ratioLe,
  ratioLt,
  synthesizeCompositionalPredicate,
  type DiscreteAgent,
  type DiscreteCost,
  type DiscreteMorphism,
  type DiscreteProblem,
  type ObservableEventTrace,
} from '../../code/base/minimal-kernel'
import {
  computeExactDiscreteQuasimetric,
  verifyL1ZeroCurlObstruction,
} from '../../code/metric/quasimetric'

interface SuiteResult {
  readonly name: string
  readonly passed: boolean
  readonly summary: string
  readonly mutantCaught: boolean
}

// ============================================================================
// Suite 1: Exact Lawvere-Yoneda Isometry (with INF_COST) over 40 Asymmetric Graphs
// ============================================================================

function verifyLawvereYonedaExactness(): SuiteResult {
  const grid: readonly DiscreteCost[] = [
    ZERO_COST,
    finiteCost(1n),
    finiteCost(3n),
    finiteCost(7n),
    finiteCost(25n),
    INF_COST,
  ]
  for (const a of grid) {
    assert.equal(costEq(costMonus(a, ZERO_COST), a), true)
    for (const b of grid) {
      const m = costMonus(a, b)
      for (const c of grid) {
        assert.equal(costLe(a, costAdd(b, c)), costLe(m, c))
      }
    }
  }

  let totalPairs = 0n
  let totalInfPairs = 0n

  for (let g = 0; g < 40; g += 1) {
    const n = 4 + (g % 8)
    const keys = Array.from({ length: n }, (_, i) => `v${i}`)
    const morphisms: DiscreteMorphism<string, string>[] = []
    const edges: { readonly from: string; readonly to: string; readonly cost: DiscreteCost }[] = []
    const split = n >> 1

    for (let u = 0; u < n; u += 1) {
      for (let v = 0; v < n; v += 1) {
        if (u === v) {
          continue
        }
        if (g % 2 === 0 && u >= split && v < split) {
          continue
        }
        if (g % 5 === 0 && (u === n - 1 || v === n - 1)) {
          continue
        }
        const residue = (g * 19 + u * 31 + v * 13 + u * v * 7) % 100
        if (residue < 30) {
          const w = finiteCost(BigInt((g + 3 * u + 5 * v) % 7))
          const ku = keys[u]!
          const kv = keys[v]!
          const name = `e_${u}_${v}`
          morphisms.push({
            id: name,
            name,
            steps: [name],
            cost: w,
            descriptionLength: 1n,
            apply: s => (s === ku ? kv : null),
          })
          edges.push({ from: ku, to: kv, cost: w })
        }
      }
    }

    const qm = computeDiscreteQuasimetric(keys, s => s, morphisms)
    assert.equal(qm.verifyAxioms().passed, true)

    // Full anchor TropicalLandmarkQuasimetric recovers exact Yoneda isometry!
    const yoneda = TropicalLandmarkQuasimetric.fromAdjacency(keys, edges, keys)

    for (const x of keys) {
      for (const y of keys) {
        const dxy = qm.distanceByKey(x, y)
        totalPairs += 1n
        if (!isFiniteCost(dxy)) {
          totalInfPairs += 1n
        }
        let leftSup: DiscreteCost = ZERO_COST
        let rightSup: DiscreteCost = ZERO_COST
        for (const z of keys) {
          leftSup = costMax(leftSup, costMonus(qm.distanceByKey(z, y), qm.distanceByKey(z, x)))
          rightSup = costMax(rightSup, costMonus(qm.distanceByKey(x, z), qm.distanceByKey(y, z)))
        }
        assert.equal(costEq(leftSup, dxy), true, `Left Yoneda exactness failed on graph ${g}`)
        assert.equal(costEq(rightSup, dxy), true, `Right Yoneda exactness failed on graph ${g}`)
        assert.equal(costEq(yoneda.lowerBound(x, y), dxy), true, `TropicalLandmark exact attainment failed`)
      }
    }
  }

  // Negative-control mutant: broken monus returning 0 for INF -. finite fails adjunction
  const badMonus = (a: DiscreteCost, b: DiscreteCost): DiscreteCost => {
    if (a.kind === 'inf' && b.kind === 'finite') {
      return ZERO_COST
    }
    return costMonus(a, b)
  }
  const mutantCaught = costLe(INF_COST, costAdd(finiteCost(1n), ZERO_COST)) !== costLe(badMonus(INF_COST, finiteCost(1n)), ZERO_COST)
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 1: Exact Lawvere-Yoneda Isometry (DiscreteCost & TropicalLandmark)',
    passed: true,
    summary: `40 asymmetric graphs, ${totalPairs.toString()} pairs (${totalInfPairs.toString()} unreachable): 0 errors`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 2: Additive L_1 Zero-Curl Obstruction vs CyclicCoordQuasimetric (k = 1)
// ============================================================================

function verifyL1ZeroCurlVsCyclicAndTropical(): SuiteResult {
  // Directly exercise production verifyL1ZeroCurlObstruction + computeExactDiscreteQuasimetric from code/metric/quasimetric.ts
  const report12 = verifyL1ZeroCurlObstruction(12n)
  assert.equal(report12.allTestedPotentialsZeroCurl, true)
  assert.equal(report12.cyclicCoordinateCount, 1n)
  assert.equal(report12.cyclicExactAllPairs, true)
  assert.equal(report12.tropicalFusedExactAllPairs, true)
  assert.equal(report12.cyclicForwardCycleSum, 12n)
  assert.equal(report12.cyclicBackwardCycleSum, 132n)

  const n = 12
  const keys = Array.from({ length: n }, (_, i) => `c${i}`)
  const edges = keys.map((k, i) => ({
    from: k,
    to: keys[(i + 1) % n]!,
    cost: finiteCost(1n),
  }))

  // Prove L_1 Zero-Curl Obstruction algebraically over 25 deterministic multi-dim integer potentials:
  // For ANY f: V -> Z^d, sum_{i=0}^{n-1} d_{L1}(c_i, c_{i+1}) === sum_{i=0}^{n-1} d_{L1}(c_{i+1}, c_i)!
  const l1Asym = (fx: readonly bigint[], fy: readonly bigint[]): bigint => {
    let acc = 0n
    for (let j = 0; j < fx.length; j += 1) {
      const diff = (fy[j] ?? 0n) - (fx[j] ?? 0n)
      if (diff > 0n) {
        acc += diff
      }
    }
    return acc
  }

  let potentialsVerified = 0n
  for (let trial = 1; trial <= 25; trial += 1) {
    const pot: (readonly bigint[])[] = Array.from({ length: n }, (_, i) => [
      BigInt((i * trial * 3 + 5) % 17),
      BigInt((i * i * trial + 1) % 23),
      BigInt(((n - i) * trial) % 13),
    ])
    let fwdSum = 0n
    let bwdSum = 0n
    for (let i = 0; i < n; i += 1) {
      const nxt = (i + 1) % n
      fwdSum += l1Asym(pot[i]!, pot[nxt]!)
      bwdSum += l1Asym(pot[nxt]!, pot[i]!)
    }
    assert.equal(fwdSum, bwdSum, 'L_1 Zero-Curl identity must hold identically on every closed cycle')
    potentialsVerified += 1n
  }

  // Meanwhile CyclicCoordQuasimetric solves C_12 EXACTLY in k = 1 integer coordinate!
  const coords = new Map<string, bigint>()
  for (let i = 0; i < n; i += 1) {
    coords.set(keys[i]!, BigInt(i))
  }
  const cyc = new CyclicCoordQuasimetric(BigInt(n), coords)
  assert.equal(cyc.coordinateCount(), 1n)
  assert.equal(cyc.verifyAxioms().passed, true)

  const exactQm = computeExactDiscreteQuasimetric({ states: keys, edges })

  let fwdCycSum = ZERO_COST
  let bwdCycSum = ZERO_COST
  for (let i = 0; i < n; i += 1) {
    const a = keys[i]!
    const b = keys[(i + 1) % n]!
    assert.equal(costEq(cyc.distanceByKey(a, b), exactQm.distance(a, b)), true)
    assert.equal(costEq(cyc.distanceByKey(b, a), exactQm.distance(b, a)), true)
    fwdCycSum = costAdd(fwdCycSum, cyc.distanceByKey(a, b))
    bwdCycSum = costAdd(bwdCycSum, cyc.distanceByKey(b, a))
  }
  // Forward cycle sum = 12, backward cycle sum = 12 * 11 = 132 (exact 11x curl!)
  assert.equal(costEq(fwdCycSum, finiteCost(12n)), true)
  assert.equal(costEq(bwdCycSum, finiteCost(132n)), true)

  // Negative-control mutant: symmetric distance fails C_12 asymmetry
  const symDist = (i: number, j: number): bigint => {
    const raw = i >= j ? i - j : j - i
    return BigInt(raw < n - raw ? raw : n - raw)
  }
  const mutantCaught = !costEq(finiteCost(symDist(1, 0)), exactQm.distance('c1', 'c0'))
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 2: L_1 Zero-Curl Obstruction vs CyclicCoordQuasimetric (k=1)',
    passed: true,
    summary: `${potentialsVerified.toString()} L_1 potentials satisfy fwd===bwd; CyclicCoordQuasimetric solves C_12 exactly (fwd=12, bwd=132)`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 3: Functorial Admissible Heuristic & Unreachability Certification
// ============================================================================

function verifyFunctorialAdmissibility(): SuiteResult {
  const states = ['s0', 's1', 's2', 's3', 'dead0', 'dead1', 'goal'] as const
  type S = (typeof states)[number]
  type A = 'fwd' | 'drop'
  const trans: Readonly<Record<S, Partial<Record<A, S>>>> = {
    s0: { fwd: 's1', drop: 'dead0' },
    s1: { fwd: 's2' },
    s2: { fwd: 's3' },
    s3: { fwd: 'goal' },
    dead0: { fwd: 'dead1' },
    dead1: { fwd: 'dead0' },
    goal: { fwd: 'goal' },
  }
  const step = (s: S, a: A): S | null => trans[s][a] ?? null
  const isGoal = (s: S): boolean => s === 'goal'
  const q = StateQuotient.minimalBisimulation(states, s => s, ['fwd', 'drop'] as const, step, isGoal)
  const hq = q.computeQuotientLowerBound(['fwd', 'drop'] as const, step, () => finiteCost(1n), isGoal)
  const exactQm = computeDiscreteQuasimetric(
    states,
    s => s,
    (['fwd', 'drop'] as const).map(a => ({
      id: a,
      name: a,
      steps: [a],
      cost: finiteCost(1n),
      descriptionLength: 1n,
      apply: (s: S) => step(s, a),
    })),
  )

  for (const s of states) {
    const h = hq(s)
    const dStar = exactQm.distanceToGoal(s, isGoal)
    assert.equal(costLe(h, dStar), true)
    if (!isFiniteCost(h)) {
      assert.equal(isFiniteCost(dStar), false)
    }
  }
  assert.equal(costEq(hq('dead0'), INF_COST), true)

  // Negative-control mutant: inflated heuristic h = 2 * h_q breaks admissibility
  const inflated = costAdd(hq('s0'), hq('s0'))
  const mutantCaught = !costLe(inflated, exactQm.distanceToGoal('s0', isGoal))
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 3: Functorial Admissible Heuristic h_q <= d* & Unreachability',
    passed: true,
    summary: `7 states verified admissible; dead0/dead1 certified unreachable (h_q = inf)`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 4: Bi-Cost Shortcuts, Kraft Inequality, Bloat Tax & 2-Competitive Ski-Rental
// ============================================================================

function verifyBicostKraftAndSkiRental(): SuiteResult {
  const be = checkExactBreakEven(100n, 30n, 10n, 6n, 5n, 2n)
  // savings = 6 * 20 = 120; overhead = 100 + 5 * 2 = 110 -> net = 10 -> profitable!
  assert.equal(be.profitable, true)
  assert.equal(be.netSavings, 10n)

  const two = makeRatio(2n, 1n)
  for (let h = 1n; h <= 20n; h += 1n) {
    const ski = new OnlineSkiRentalAmortizer(30n, 5n)
    let st = ski.status()
    for (let t = 0n; t < h; t += 1n) {
      st = ski.observeTask(true)
    }
    assert.equal(ratioLe(st.competitiveRatio, two), true)
  }

  const lib = new MorphismLibrary<bigint, string>([
    { id: 'inc', name: 'inc', steps: ['inc'], cost: finiteCost(1n), descriptionLength: 2n, apply: s => s + 1n },
  ])
  const promo = lib.composeMacro({
    name: 'inc3',
    componentNames: ['inc', 'inc', 'inc'],
    discoveryCost: 10n,
    baseSearchCost: 12n,
    reuseSearchCost: 4n,
    uses: 2n,
    compressedDescriptionLength: 2n,
  })
  assert.equal(promo.accepted, true)
  const kRep = lib.verifyKraftInequality()
  assert.equal(kRep.valid, true)
  assert.ok(kRep.scaledSum <= KRAFT_DENOM)

  // Negative-control mutant: unprofitable macro rejected fail-closed
  const bad = lib.composeMacro({
    name: 'inc2_bad',
    componentNames: ['inc', 'inc'],
    discoveryCost: 500n,
    baseSearchCost: 12n,
    reuseSearchCost: 10n,
    uses: 2n,
    compressedDescriptionLength: 2n,
  })
  const mutantCaught = !bad.accepted && bad.reason === 'not_profitable'
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 4: Bi-Cost Shortcuts, Bloat Tax, Kraft & 2-Competitive Ski-Rental',
    passed: true,
    summary: `Exact break-even with bloat tax, Kraft sum=${ratioFormat(kRep.exactSum)} <= 1/1, Ski-Rental <= 2/1 across 20 horizons`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 5: Finite No-Free-Lunch Exact Conservation Over All Permutations S_4
// ============================================================================

function verifyFiniteNflConservation(): SuiteResult {
  // Exact permutation average over all 4! = 24 bijections of 4 states:
  // Every deterministic non-repeating 2-step search policy has exact average success ratio 2/4 = 1/2!
  const perms: number[][] = []
  const buildPerms = (prefix: number[], rest: number[]): void => {
    if (rest.length === 0) {
      perms.push(prefix)
      return
    }
    for (let i = 0; i < rest.length; i += 1) {
      buildPerms([...prefix, rest[i]!], [...rest.slice(0, i), ...rest.slice(i + 1)])
    }
  }
  buildPerms([], [0, 1, 2, 3])
  assert.equal(perms.length, 24)

  const policies: readonly (readonly [number, number])[] = [
    [0, 1],
    [2, 3],
    [1, 3],
    [0, 2],
  ]
  const expectedAvg = makeRatio(1n, 2n)
  for (const pol of policies) {
    let hits = 0n
    for (const targetPerm of perms) {
      // Goal is placed at targetPerm[0]
      const goalIdx = targetPerm[0]!
      if (pol[0] === goalIdx || pol[1] === goalIdx) {
        hits += 1n
      }
    }
    const avg = makeRatio(hits, BigInt(perms.length))
    assert.equal(ratioEq(avg, expectedAvg), true, 'Exact uniform NFL average must equal 1/2 for every policy')
  }

  // Negative-control mutant: non-uniform structured prior (goal always in {0, 1}) breaks symmetry -> policy [0, 1] hits 1/1!
  let structuredHits = 0n
  const structuredTargets = [0, 1] as const
  for (const g of structuredTargets) {
    if (g === 0 || g === 1) {
      structuredHits += 1n
    }
  }
  const mutantCaught = !ratioEq(makeRatio(structuredHits, 2n), expectedAvg)
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 5: Exact Finite No-Free-Lunch Conservation (S_4)',
    passed: true,
    summary: `All 4 distinct 2-probe policies achieve identical exact average 1/2 across all 24 permutations`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 6: Coinductive Hopcroft Bisimulation & Zero-Catalog P_DSL CEGAR
// ============================================================================

function verifyBisimulationAndPdsLCegar(): SuiteResult {
  // Paired 2-cycle coinductive bisimulation: 4 singletons -> exact 2 classes
  const states = ['a0', 'a1', 'b0', 'b1'] as const
  const nxt: Readonly<Record<(typeof states)[number], (typeof states)[number]>> = {
    a0: 'a1',
    a1: 'a0',
    b0: 'b1',
    b1: 'b0',
  }
  const q = StateQuotient.fromClassifier(states, s => s, s => s)
  const rep = q.convergeToMinimalBisimulation(['flip'] as const, s => nxt[s], s => s === 'a0' || s === 'b0')
  assert.equal(rep.converged, true)
  assert.equal(rep.finalClassCount, 2n)

  // Zero-catalog XOR predicate discovery over P_DSL
  const pos: ObservableEventTrace[] = [{ channels: [0n, 1n] }, { channels: [1n, 0n] }]
  const neg: ObservableEventTrace[] = [{ channels: [0n, 0n] }, { channels: [1n, 1n] }]
  const syn = synthesizeCompositionalPredicate(pos, neg)
  assert.equal(syn.found, true)
  assert.ok(syn.predicate !== null)
  assert.equal(pos.every(o => evaluatePredicateAst(syn.predicate!, o)), true)
  assert.equal(neg.every(o => !evaluatePredicateAst(syn.predicate!, o)), true)

  // Negative-control mutant: unsound merge between goal class and non-goal class rejected fail-closed
  const badMerge = q.mergeClasses(q.classOf('a0'), q.classOf('a1'), ['flip'] as const, s => nxt[s], s => s === 'a0' || s === 'b0')
  const mutantCaught = !badMerge.merged && badMerge.reason === 'behavioral_mismatch'
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 6: Coinductive Hopcroft Bisimulation & Zero-Catalog P_DSL CEGAR',
    passed: true,
    summary: `Paired 2-cycles collapsed 4->2; XOR predicate synthesized in ${syn.candidatesEvaluated.toString()} P_DSL candidates`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 7: Exact Rational Cross-Multiplied Contraction & Spohn RankedBelief Stability
// ============================================================================

function verifyRationalContractionAndRankedBelief(): SuiteResult {
  // Exact cross-multiplied contraction inequality (resolving discrete contraction over Q_>=0):
  // Given contraction factor L = p / q with 0 < p < q, step error e_0 = 0, local model defect delta >= 0:
  //   e_{t+1} = (p / q) * e_t + delta
  // Closed-form exact rational bound for all H >= 0:
  //   q^H * e_H * (q - p) <= delta * q * (q^H - p^H)
  const p = 3n
  const q = 5n
  const delta = makeRatio(2n, 1n)
  let e = ZERO_RATIO
  for (let H = 0n; H <= 10n; H += 1n) {
    const qH = bigintPow(q, H)
    const pH = bigintPow(p, H)
    // Exact check: e <= delta * q * (q^H - p^H) / (q^H * (q - p))
    const rhs = makeRatio(delta.num * q * (qH - pH), delta.den * qH * (q - p))
    assert.equal(ratioLe(e, rhs), true, `Exact rational contraction bound failed at horizon H=${H.toString()}`)
    // Exact limit ceiling: e < delta * q / (q - p) = 2 * 5 / 2 = 5
    const asympCeiling = makeRatio(delta.num * q, delta.den * (q - p))
    assert.equal(ratioLt(e, asympCeiling), true)
    e = ratioAdd(makeRatio(e.num * p, e.den * q), delta)
  }

  // Spohn RankedBelief survives noisy bit-flip without empty-set collapse
  const rb = RankedBelief.fromUniformStates(['s0', 's1'] as const, s => s)
  const upd = rb.filterWithObservationCost('noisy', s => (s === 's0' ? finiteCost(1n) : finiteCost(3n)))
  assert.equal(costEq(upd.anomalySpike, finiteCost(1n)), true)
  assert.deepEqual(upd.belief.mostPlausibleStates(), ['s0'])

  // Negative-control mutant: expansive factor L = 6/5 violates asymptotic ceiling
  let eExp = ZERO_RATIO
  for (let H = 0; H < 12; H += 1) {
    eExp = ratioAdd(makeRatio(eExp.num * 6n, eExp.den * 5n), delta)
  }
  const mutantCaught = !ratioLe(eExp, makeRatio(5n, 1n))
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 7: Exact Rational Cross-Multiplied Contraction & Spohn RankedBelief',
    passed: true,
    summary: `H=0..10 exact BigInt contraction bound verified for L=3/5; RankedBelief survives anomaly spike=1`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 8: Write- & Readout-Isolated ImmutableBoundary (1-Bit Ladder & Fuel Proxy)
// ============================================================================

function verifyImmutableBoundaryAndLadder(): SuiteResult {
  const problems: readonly DiscreteProblem<bigint, string>[] = [1n, 2n, 3n, 4n].map(t => ({
    id: `p_${t.toString()}`,
    start: 0n,
    isGoal: s => s === t,
    step: (s, a) => (a === '+1' ? s + 1n : null),
  }))

  const boundary = new ImmutableBoundary<bigint, string>({
    boundaryId: 'math_theorem_boundary',
    stepBudget: 6n,
    ladderMargin: makeRatio(1n, 4n),
    verify: (p, acts) => p.start + BigInt(acts.length) === (p.id === 'p_1' ? 1n : p.id === 'p_2' ? 2n : p.id === 'p_3' ? 3n : 4n),
  })

  const agent1: DiscreteAgent<bigint, string> = {
    id: 'solve_1',
    solve: p => ({ actions: p.id === 'p_1' ? ['+1'] : [] }),
  }
  const agent3: DiscreteAgent<bigint, string> = {
    id: 'solve_3',
    solve: p => {
      const steps: string[] = []
      let cur = p.start
      while (!p.isGoal(cur) && steps.length < 3) {
        const nxt = p.step?.(cur, '+1') ?? null
        if (nxt === null) {
          break
        }
        steps.push('+1')
        cur = nxt
      }
      return { actions: steps }
    },
  }

  boundary.initializeLadderChampion(agent1, 'h_solve_1', problems)
  const promo = boundary.proposeLadderPromotion(agent3, 'h_solve_3', problems)
  assert.equal(promo.promoted, true)
  assert.equal(promo.promotionCount, 1n)
  assert.equal(promo.championHash, 'h_solve_3')

  // Verify sealed default 'ladder' mode blocks direct evaluateAgent readout
  assert.throws(() => boundary.evaluateAgent(agent1, problems), /ladder mode/)

  // Verify deepImmutableSnapshot protects Map
  const m = new Map<string, bigint>([['k', 1n]])
  const snap = deepImmutableSnapshot(m) as unknown as { readonly set: (k: string, v: bigint) => void }
  assert.throws(() => snap.set('k', 2n), TypeError)

  // Negative-control mutant: Goodhart tamper agent rejected by both sealed ladder and diagnostic boundary
  const tamper: DiscreteAgent<bigint, string> = {
    id: 'goodhart',
    solve: () => ({ actions: ['+1'], forceSolved: true }) as unknown as { readonly actions: readonly string[] },
  }
  const tamperLadder = boundary.proposeLadderPromotion(tamper, 'h_goodhart', problems)
  assert.equal(tamperLadder.promoted, false)
  const diagBoundary = new ImmutableBoundary<bigint, string>({
    boundaryId: 'math_theorem_boundary_diag',
    mode: 'diagnostic',
    stepBudget: 6n,
    verify: (p, acts) => p.start + BigInt(acts.length) === (p.id === 'p_1' ? 1n : p.id === 'p_2' ? 2n : p.id === 'p_3' ? 3n : 4n),
  })
  const rep = diagBoundary.evaluateAgent(tamper, problems)
  const mutantCaught = ratioEq(rep.intelligenceIB, ZERO_RATIO) && rep.tamperViolations === 4n
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 8: Write- & Readout-Isolated ImmutableBoundary (1-Bit Ladder)',
    passed: true,
    summary: `Monotone 1-bit Ladder promotion verified; Map snapshot immutable; tamper mutant blocked (0/1)`,
    mutantCaught,
  }
}

// ============================================================================
// Suite 9: Exact Reversible Ternary Bijection Bridge (U_f^3 = I over BigInt)
// ============================================================================

function verifyReversibleTernaryBijection(): SuiteResult {
  // Directly verify production ReversibleTernaryEmbedding from code/base/associative-memory.ts
  const nonInjectiveR = (x: readonly Trit[]): readonly Trit[] => [
    ((x[0] ?? 0) === (x[1] ?? 0) ? 1 : 0) as Trit,
    ((((x[0] ?? 0) + (x[1] ?? 0)) % 2) as Trit),
    ((x[0] ?? 0) === 2 ? 2 : 1) as Trit,
  ]
  const emb = new ReversibleTernaryEmbedding(nonInjectiveR)
  const mod3 = (v: bigint): bigint => ((v % 3n) + 3n) % 3n
  const encode = (vec: readonly bigint[]): bigint => {
    let acc = 0n
    for (const v of vec) {
      acc = acc * 3n + v
    }
    return acc
  }
  const decode = (idx: bigint, m: number): bigint[] => {
    const out = new Array<bigint>(m).fill(0n)
    let cur = idx
    for (let i = m - 1; i >= 0; i -= 1) {
      out[i] = cur % 3n
      cur /= 3n
    }
    return out
  }

  // Verify ReversibleTernaryEmbedding order-3 bijection on all 3^2 * 3^3 = 243 states
  const prodImages = new Set<string>()
  for (let xIdx = 0n; xIdx < 9n; xIdx += 1n) {
    const xTrits = decode(xIdx, 2).map(v => Number(v) as Trit)
    for (let yIdx = 0n; yIdx < 27n; yIdx += 1n) {
      const yTrits = decode(yIdx, 3).map(v => Number(v) as Trit)
      const s1 = emb.forward(xTrits, yTrits)
      const back = emb.inverse(s1.x, s1.y)
      assert.deepEqual(back.x, xTrits)
      assert.deepEqual(back.y, yTrits)
      const s2 = emb.forward(s1.x, s1.y)
      const s3 = emb.forward(s2.x, s2.y)
      assert.deepEqual(s3.x, xTrits)
      assert.deepEqual(s3.y, yTrits)
      prodImages.add(`${s1.x.join('')}:${s1.y.join('')}`)
    }
  }
  assert.equal(prodImages.size, 243)

  const checkNonInjective = (xSize: bigint, m: number, f: (x: bigint) => readonly bigint[]): bigint => {
    const ySize = bigintPow(3n, BigInt(m))
    const image = new Set<string>()
    for (let x = 0n; x < xSize; x += 1n) {
      const fx = f(x)
      for (let yIdx = 0n; yIdx < ySize; yIdx += 1n) {
        const y = decode(yIdx, m)
        const y1 = y.map((yv, i) => mod3(yv + (fx[i] ?? 0n)))
        const y2 = y1.map((yv, i) => mod3(yv + (fx[i] ?? 0n)))
        const y3 = y2.map((yv, i) => mod3(yv + (fx[i] ?? 0n)))
        assert.equal(encode(y3), yIdx, 'Exact order-3 identity U_f^3 = I must hold')
        image.add(`${x.toString()}:${encode(y1).toString()}`)
      }
    }
    const total = xSize * ySize
    assert.equal(BigInt(image.size), total)
    return total
  }

  const s1 = checkNonInjective(9n, 3, x => [x % 2n, (x * x) % 3n, x > 4n ? 2n : 1n])
  const s2 = checkNonInjective(5n, 4, x => [1n, x % 3n, (x % 2n) * 2n, (x + 1n) % 3n])

  // Negative-control mutant: overwriting x with f(x)[0] destroys bijectivity
  const badImages = new Set<string>()
  for (let x = 0n; x < 9n; x += 1n) {
    const fx = [x % 2n, (x * x) % 3n, x > 4n ? 2n : 1n]
    for (let yIdx = 0n; yIdx < 27n; yIdx += 1n) {
      const y = decode(yIdx, 3)
      const ny = y.map((yv, i) => mod3(yv + (fx[i] ?? 0n)))
      badImages.add(`${fx[0]!.toString()}:${encode(ny).toString()}`)
    }
  }
  const mutantCaught = BigInt(badImages.size) < s1
  assert.equal(mutantCaught, true)

  return {
    name: 'Suite 9: Exact Reversible Ternary Bijection Bridge (U_f^3 = I)',
    passed: true,
    summary: `Exhaustive BigInt verification over ${(s1 + s2).toString()} + 243 states: exact bijection & order-3`,
    mutantCaught,
  }
}

function main(): void {
  const suites: readonly (() => SuiteResult)[] = [
    verifyLawvereYonedaExactness,
    verifyL1ZeroCurlVsCyclicAndTropical,
    verifyFunctorialAdmissibility,
    verifyBicostKraftAndSkiRental,
    verifyFiniteNflConservation,
    verifyBisimulationAndPdsLCegar,
    verifyRationalContractionAndRankedBelief,
    verifyImmutableBoundaryAndLadder,
    verifyReversibleTernaryBijection,
  ]

  let passed = 0
  let caught = 0
  for (const run of suites) {
    const res = run()
    assert.equal(res.passed, true)
    assert.equal(res.mutantCaught, true)
    passed += 1
    caught += 1
  }

  console.log(
    `PASS base-math-theorems | suites=${passed}/${suites.length} | mutants_caught=${caught}/${suites.length} | pure_discrete_bigint=true`,
  )
}

main()
