/**
 * Deterministic Verification Lab: Exact Rational Stochastic Noise Amplification,
 * Costly & Imperfect Verifier Refinement, and Safe Reversible-Basin Exploration
 *
 * Mirrors `code/proof/Link/ExactRationalStochasticAndCostlyVerifier.lean`
 * (`Link.exact_rational_stochastic_verifier_and_safe_basin`) with dual-pass
 * bit-identical assertions covering:
 * 1. Exact non-negative rational (`bigint`) arithmetic, O(k) 1/3/5/7-way i.i.d.
 *    majority amplification below 50%, exact 50% fixed point, super-50%
 *    anti-amplification converse, boundary invariants, fail-closed upper caps,
 *    and finite discrete distribution expectation normalization, monotonicity,
 *    and malformed-distribution rejection.
 * 2. Costly verifier pre-filter break-even equivalence (`filteredVerifyBudget < rawVerifyBudget
 *    <=> M * filterCost < (M - K) * verifyCost`), strict savings witness, K = M waste converse,
 *    and stateful fail-closed `ScreenThenVerifyEvaluator` billing inside an immutable
 *    `JointOracleBudget` snapshot with honest resolved-candidate comparison and
 *    `budget_exhausted_before_screen` / `budget_exhausted_before_verify` guards.
 * 3. Imperfect proxy verifier O(N) monotone refinement (`ProxyVerifierRefiner`) with strict -1
 *    progress per confirmed false positive, zero recall loss, domain enforcement, confirmed
 *    true-positive guard against contradictory rejection, and exact convergence at `0n`.
 * 4. Safe reversible-basin online exploration (`ReversibleBasinExplorer`) on the 4-state
 *    unknown cliff-and-vault world plus diverging-in-basin (`{home, left, right}`),
 *    `isActionSafe`, `verifyCertifiedReturnPath`, `certifyCommonReversibleBasin` validation,
 *    unguarded cliff-trap absorption, and exhaustive depth-4 open-loop impossibility.
 * 5. Fail-closed `RangeError` input-validation guards across every constructor and operator.
 * 6. Dual-pass bit-identical determinism and explicit enumerated `(k_continuous=0, k_discrete=...)`
 *    parameter disclosure.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero PRNGs, zero `Math.*`,
 * zero wall-clock gating.
 */

import {
  type CliffVaultAction,
  type CliffVaultObs,
  type CliffVaultState,
  type FiniteDiscreteDistribution,
  LiveIrreversibleWorld,
  MAX_BINOMIAL_STEPS,
  MAX_EXPONENT,
  MAX_MAJORITY_VOTE_COUNT,
  ProxyVerifierRefiner,
  ReversibleBasinExplorer,
  ScreenThenVerifyEvaluator,
  type UnknownWorldHypothesis,
  addExactRational,
  certifyCommonReversibleBasin,
  classifyMajorityPhaseRegime,
  compareExactRational,
  computeCostlyVerifierPlan,
  computeExactExpectation,
  createCliffAndVaultWorld,
  createCliffVaultHypothesis,
  exactBinomialCoefficient,
  exactMajority3FailureRate,
  exactMajorityKFailureRate,
  exactPowBigInt,
  gcdBigInt,
  makeExactRational,
  makeFiniteDiscreteDistribution,
  mulExactRational,
  subExactRational,
  verifyCertifiedReturnPath,
} from '../../code/base/exact-rational-stochastic'
import type { JointOracleBudget } from '../../code/base/untrusted-proposer-firewall'

let assertions = 0

function assert(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertThrowsRangeError(action: () => void, label: string): void {
  assertions += 1
  let threwRangeError = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      threwRangeError = true
    }
  }
  if (!threwRangeError) {
    throw new Error(`Expected RangeError for ${label}`)
  }
}

/* ============================================================================
 * 1. Exact Rational Arithmetic, Majority Phase Trichotomy, and Expectations
 * ========================================================================== */

function verifyExactRationalAndMajorityTrichotomy(): string {
  // Exact GCD and reduction
  assert(gcdBigInt(0n, 0n) === 0n, 'gcd(0, 0) = 0')
  assert(gcdBigInt(48n, 18n) === 6n, 'gcd(48, 18) = 6')
  assert(gcdBigInt(17n, 13n) === 1n, 'gcd(17, 13) = 1')

  const zero = makeExactRational(0n, 7n)
  assert(zero.numerator === 0n && zero.denominator === 1n, '0/7 reduces to 0/1')

  const half = makeExactRational(6n, 12n)
  assert(half.numerator === 1n && half.denominator === 2n, '6/12 reduces to 1/2')

  const oneThird = makeExactRational(1n, 3n)
  const oneSixth = makeExactRational(1n, 6n)
  const sum = addExactRational(oneThird, oneSixth)
  assert(sum.numerator === 1n && sum.denominator === 2n, '1/3 + 1/6 = 1/2')

  const diff = subExactRational(half, oneSixth)
  assert(diff.numerator === 1n && diff.denominator === 3n, '1/2 - 1/6 = 1/3')

  const prod = mulExactRational(makeExactRational(2n, 3n), makeExactRational(3n, 4n))
  assert(prod.numerator === 1n && prod.denominator === 2n, '(2/3) * (3/4) = 1/2')

  assert(compareExactRational(oneSixth, oneThird) === -1, '1/6 < 1/3')
  assert(compareExactRational(oneThird, makeExactRational(2n, 6n)) === 0, '1/3 == 2/6')
  assert(compareExactRational(half, oneThird) === 1, '1/2 > 1/3')

  // Binomial coefficients and integer powers
  assert(exactPowBigInt(2n, 0n) === 1n, '2^0 = 1')
  assert(exactPowBigInt(0n, 0n) === 1n, '0^0 = 1')
  assert(exactPowBigInt(0n, 5000n) === 0n, '0^5000 = 0')
  assert(exactPowBigInt(1n, 5000n) === 1n, '1^5000 = 1')
  assert(exactPowBigInt(10n, 3n) === 1000n, '10^3 = 1000')
  assert(exactBinomialCoefficient(5n, 0n) === 1n, 'C(5,0) = 1')
  assert(exactBinomialCoefficient(5n, 2n) === 10n, 'C(5,2) = 10')
  assert(exactBinomialCoefficient(5n, 3n) === 10n, 'C(5,3) = 10')
  assert(exactBinomialCoefficient(7n, 4n) === 35n, 'C(7,4) = 35')
  assert(exactBinomialCoefficient(5n, 6n) === 0n, 'C(5,6) = 0')

  // k = 1 majority identity
  const pSub = makeExactRational(1n, 10n)
  const maj1Sub = exactMajorityKFailureRate(pSub, 1n)
  assert(compareExactRational(maj1Sub, pSub) === 0, 'majK(1/10, 1) == 1/10 identity')
  assert(
    compareExactRational(exactMajorityKFailureRate(half, 1n), half) === 0,
    'majK(1/2, 1) == 1/2 identity',
  )

  // Exact 3-way majority witnesses matching Lean Theorem 32
  const maj3Sub = exactMajority3FailureRate(pSub)
  assert(
    maj3Sub.numerator === 7n && maj3Sub.denominator === 250n,
    'maj3(1/10) = 28/1000 = 7/250',
  )
  assert(compareExactRational(maj3Sub, pSub) === -1, 'maj3(1/10) < 1/10 (sub-50% amplification)')
  assert(
    classifyMajorityPhaseRegime(pSub) === 'sub_half_amplification',
    '1/10 classified as sub_half_amplification',
  )

  const pHalf = makeExactRational(1n, 2n)
  const maj3Half = exactMajority3FailureRate(pHalf)
  assert(maj3Half.numerator === 1n && maj3Half.denominator === 2n, 'maj3(1/2) = 1/2 fixed point')
  assert(compareExactRational(maj3Half, pHalf) === 0, 'maj3(1/2) == 1/2')
  assert(
    classifyMajorityPhaseRegime(pHalf) === 'exact_half_fixed_point',
    '1/2 classified as exact_half_fixed_point',
  )

  const pSuper = makeExactRational(3n, 5n)
  const maj3Super = exactMajority3FailureRate(pSuper)
  assert(maj3Super.numerator === 81n && maj3Super.denominator === 125n, 'maj3(3/5) = 81/125')
  assert(
    compareExactRational(pSuper, maj3Super) === -1,
    '3/5 < maj3(3/5) (super-50% anti-amplification converse)',
  )
  assert(
    classifyMajorityPhaseRegime(pSuper) === 'super_half_anti_amplification',
    '3/5 classified as super_half_anti_amplification',
  )

  // Boundary points p = 0 and p = 1 are exact fixed points for k = 1, 3, 5
  const pZero = makeExactRational(0n, 1n)
  const pOne = makeExactRational(1n, 1n)
  assert(compareExactRational(exactMajority3FailureRate(pZero), pZero) === 0, 'maj3(0) = 0')
  assert(compareExactRational(exactMajority3FailureRate(pOne), pOne) === 0, 'maj3(1) = 1')
  assert(compareExactRational(exactMajorityKFailureRate(pZero, 5n), pZero) === 0, 'maj5(0) = 0')
  assert(compareExactRational(exactMajorityKFailureRate(pOne, 5n), pOne) === 0, 'maj5(1) = 1')
  assert(classifyMajorityPhaseRegime(pZero) === 'trivial_boundary', '0 is trivial_boundary')
  assert(classifyMajorityPhaseRegime(pOne) === 'trivial_boundary', '1 is trivial_boundary')

  // Exhaustive exact rational trichotomy grid over D in {2..12}, e in {1..D-1}
  let subHalfCount = 0
  let exactHalfCount = 0
  let superHalfCount = 0
  for (let d = 2n; d <= 12n; d += 1n) {
    for (let e = 1n; e < d; e += 1n) {
      const p = makeExactRational(e, d)
      const p3 = exactMajority3FailureRate(p)
      const p3ByK = exactMajorityKFailureRate(p, 3n)
      const p5 = exactMajorityKFailureRate(p, 5n)
      const p7 = exactMajorityKFailureRate(p, 7n)
      assert(compareExactRational(p3, p3ByK) === 0, `maj3 agrees with majK(k=3) at ${e}/${d}`)
      if (2n * e < d) {
        assert(compareExactRational(p3, p) === -1, `sub-half p3 < p at ${e}/${d}`)
        assert(compareExactRational(p5, p3) === -1, `sub-half p5 < p3 at ${e}/${d}`)
        assert(compareExactRational(p7, p5) === -1, `sub-half p7 < p5 at ${e}/${d}`)
        subHalfCount += 1
      } else if (2n * e === d) {
        assert(compareExactRational(p3, p) === 0, `exact-half p3 = p at ${e}/${d}`)
        assert(compareExactRational(p5, p) === 0, `exact-half p5 = p at ${e}/${d}`)
        assert(compareExactRational(p7, p) === 0, `exact-half p7 = p at ${e}/${d}`)
        exactHalfCount += 1
      } else {
        assert(compareExactRational(p, p3) === -1, `super-half p < p3 at ${e}/${d}`)
        assert(compareExactRational(p3, p5) === -1, `super-half p3 < p5 at ${e}/${d}`)
        assert(compareExactRational(p5, p7) === -1, `super-half p5 < p7 at ${e}/${d}`)
        superHalfCount += 1
      }
    }
  }
  assert(
    subHalfCount === 30 && exactHalfCount === 6 && superHalfCount === 30,
    'exact trichotomy grid counts match (30, 6, 30)',
  )

  // Exact 5-way majority check at p = 1/10: 856/100000 = 107/12500
  const maj5Sub = exactMajorityKFailureRate(pSub, 5n)
  assert(
    maj5Sub.numerator === 107n && maj5Sub.denominator === 12500n,
    'maj5(1/10) = 856/100000 = 107/12500',
  )

  // O(k) large odd k sanity check (k = 101 at p = 1/2 stays exact fixed point 1/2)
  const maj101Half = exactMajorityKFailureRate(pHalf, 101n)
  assert(
    maj101Half.numerator === 1n && maj101Half.denominator === 2n,
    'O(k) majK(1/2, 101) = 1/2 exact fixed point',
  )

  // Exact finite discrete distribution normalization & expectation monotonicity
  const dist = makeFiniteDiscreteDistribution([
    { outcome: 'low', weight: 2n },
    { outcome: 'mid', weight: 3n },
    { outcome: 'high', weight: 5n },
  ])
  assert(dist.totalWeight === 10n, 'finite discrete distribution totalWeight = 10')
  const expOne = computeExactExpectation(dist, () => 1n)
  assert(expOne.numerator === 1n && expOne.denominator === 1n, 'E[1] = 1 exact normalization')

  const expConst = computeExactExpectation(dist, () => 7n)
  assert(expConst.numerator === 7n && expConst.denominator === 1n, 'E[7] = 7 exact constant expectation')

  const fMap: Record<string, bigint> = { low: 1n, mid: 2n, high: 4n }
  const gMap: Record<string, bigint> = { low: 2n, mid: 3n, high: 6n }
  const expF = computeExactExpectation(dist, (o) => fMap[o]!)
  const expG = computeExactExpectation(dist, (o) => gMap[o]!)
  assert(expF.numerator === 14n && expF.denominator === 5n, 'E[f] = 14/5 exact')
  assert(expG.numerator === 43n && expG.denominator === 10n, 'E[g] = 43/10 exact')
  assert(compareExactRational(expF, expG) === -1, 'E[f] <= E[g] expectation monotonicity')

  // Malformed handcrafted distribution rejected fail-closed by computeExactExpectation
  const badEmpty: FiniteDiscreteDistribution<string> = {
    outcomes: [],
    weights: [],
    totalWeight: 1n,
  }
  const badMismatchLen: FiniteDiscreteDistribution<string> = {
    outcomes: ['a', 'b'],
    weights: [1n],
    totalWeight: 1n,
  }
  const badNegWeight: FiniteDiscreteDistribution<string> = {
    outcomes: ['a', 'b'],
    weights: [2n, -1n],
    totalWeight: 1n,
  }
  const badZeroTotal: FiniteDiscreteDistribution<string> = {
    outcomes: ['a'],
    weights: [0n],
    totalWeight: 0n,
  }
  const badTotalSum: FiniteDiscreteDistribution<string> = {
    outcomes: ['a', 'b'],
    weights: [2n, 3n],
    totalWeight: 10n,
  }
  assertThrowsRangeError(() => computeExactExpectation(badEmpty, () => 1n), 'empty distribution outcomes')
  assertThrowsRangeError(() => computeExactExpectation(badMismatchLen, () => 1n), 'mismatched outcomes/weights length')
  assertThrowsRangeError(() => computeExactExpectation(badNegWeight, () => 1n), 'negative distribution weight')
  assertThrowsRangeError(() => computeExactExpectation(badZeroTotal, () => 1n), 'zero totalWeight')
  assertThrowsRangeError(() => computeExactExpectation(badTotalSum, () => 1n), 'weightSum != totalWeight')

  return `maj3(1/10)=${maj3Sub.numerator}/${maj3Sub.denominator}|maj5(1/10)=${maj5Sub.numerator}/${maj5Sub.denominator}|maj3(3/5)=${maj3Super.numerator}/${maj3Super.denominator}|Ef=${expF.numerator}/${expF.denominator}|Eg=${expG.numerator}/${expG.denominator}`
}

/* ============================================================================
 * 2. Costly Verifier Accounting & Screen-Then-Verify Evaluator
 * ========================================================================== */

function verifyCostlyVerifierAccounting(): string {
  // Witness matching Lean Part 2: M = 100, K = 5, filterCost = 1, verifyCost = 100 -> 600 < 10000
  const planSave = computeCostlyVerifierPlan(100n, 5n, 1n, 100n)
  assert(planSave.rawVerifyBudget === 10000n, 'rawVerifyBudget(100, 100) = 10000')
  assert(planSave.filteredVerifyBudget === 600n, 'filteredVerifyBudget(100, 5, 1, 100) = 600')
  assert(planSave.filterOverhead === 100n, 'filterOverhead = 100')
  assert(planSave.rejectedVerifySavings === 9500n, 'rejectedVerifySavings = 9500')
  assert(planSave.savesBudget === true, 'pre-filter strictly saves budget when 100 < 9500')
  assert(planSave.netSavings === 9400n, 'netSavings = 9400')

  // Exact break-even tie: M = 10, K = 5, filterCost = 5, verifyCost = 10 -> 100 == 100
  const planTie = computeCostlyVerifierPlan(10n, 5n, 5n, 10n)
  assert(planTie.filteredVerifyBudget === planTie.rawVerifyBudget, 'exact tie: 100 == 100')
  assert(planTie.savesBudget === false && planTie.netSavings === 0n, 'exact tie does not strictly save')

  // Converse: when K = M and filterCost > 0, pre-filter strictly wastes budget
  const planWaste = computeCostlyVerifierPlan(20n, 20n, 2n, 50n)
  assert(planWaste.rawVerifyBudget === 1000n, 'waste converse rawVerifyBudget = 1000')
  assert(planWaste.filteredVerifyBudget === 1040n, 'waste converse filteredVerifyBudget = 1040')
  assert(planWaste.filteredVerifyBudget > planWaste.rawVerifyBudget, 'K = M with filterCost > 0 strictly wastes budget')
  assert(planWaste.savesBudget === false && planWaste.netSavings === 0n, 'waste converse savesBudget = false')

  // Exhaustive break-even iff check across grid
  for (let m = 1n; m <= 6n; m += 1n) {
    for (let k = 0n; k <= m; k += 1n) {
      for (let fc = 0n; fc <= 4n; fc += 1n) {
        for (let vc = 0n; vc <= 4n; vc += 1n) {
          const plan = computeCostlyVerifierPlan(m, k, fc, vc)
          const lhs = plan.filteredVerifyBudget < plan.rawVerifyBudget
          const rhs = m * fc < (m - k) * vc
          assert(lhs === rhs, `break-even iff holds at M=${m},K=${k},fc=${fc},vc=${vc}`)
        }
      }
    }
  }

  // Stateful ScreenThenVerifyEvaluator billing inside JointOracleBudget
  const generousBudget: JointOracleBudget = {
    maxOracleCalls: 10n,
    maxOracleTokens: 500n,
    maxLocalSteps: 500n,
    maxDescriptionBits: 1024n,
    maxTotalWeightedCost: 1000n,
  }
  const candidates: number[] = []
  for (let index = 0; index < 40; index += 1) {
    candidates.push(index)
  }
  let fullVerifyInvocations = 0n
  const evaluator = new ScreenThenVerifyEvaluator<number>({
    filterCost: 2n,
    verifyCost: 50n,
    verifyTokensPerCall: 25n,
    budget: generousBudget,
    cheapScreen: (cand) => cand % 10 === 0,
    fullVerify: (cand) => {
      fullVerifyInvocations += 1n
      return cand === 20 || cand === 30
    },
  })
  const report = evaluator.evaluateBatch(candidates)
  assert(report.candidatesScreened === 40n, '40 candidates screened')
  assert(report.candidatesRejectedByScreen === 36n, '36 candidates rejected by screen')
  assert(report.candidatesPassedScreen === 4n, '4 candidates passed cheap screen (0, 10, 20, 30)')
  assert(report.candidatesVerified === 4n && fullVerifyInvocations === 4n, 'only 4 invoked costly verifier')
  assert(report.candidatesResolved === 40n, 'all 40 candidates resolved')
  assert(report.filterCostUsed === 80n, 'filterCostUsed = 40 * 2 = 80')
  assert(report.verifyCostUsed === 200n, 'verifyCostUsed = 4 * 50 = 200')
  assert(report.totalCostUsed === 280n, 'totalCostUsed = 280')
  assert(report.oracleCallsUsed === 4n && report.oracleTokensUsed === 100n, 'oracle calls/tokens billed accurately')
  assert(report.comparableRawVerifyBudget === 2000n, 'comparable raw verify budget = 40 * 50 = 2000')
  assert(report.strictlyCheaperThanRaw === true, '280 < 2000 strictly cheaper than raw')
  assert(
    report.acceptedCandidates.length === 2 &&
      report.acceptedCandidates[0] === 20 &&
      report.acceptedCandidates[1] === 30,
    'accepted candidates are [20, 30]',
  )
  assert(report.budgetExhausted === false, 'generous budget not exhausted')

  // Test A: K = M (100% pass rate) with budget exhaustion MUST NOT falsely report strictlyCheaperThanRaw
  const tightOracleBudget: JointOracleBudget = {
    maxOracleCalls: 1n,
    maxOracleTokens: 100n,
    maxLocalSteps: 100n,
    maxDescriptionBits: 256n,
    maxTotalWeightedCost: 1000n,
  }
  let tightVerifyCalls = 0n
  let tightScreenCalls = 0n
  const tightEvaluator = new ScreenThenVerifyEvaluator<number>({
    filterCost: 2n,
    verifyCost: 50n,
    verifyTokensPerCall: 10n,
    budget: tightOracleBudget,
    cheapScreen: () => {
      tightScreenCalls += 1n
      return true
    },
    fullVerify: () => {
      tightVerifyCalls += 1n
      return true
    },
  })
  const tightReport = tightEvaluator.evaluateBatch([1, 2, 3])
  assert(tightReport.candidatesVerified === 1n && tightVerifyCalls === 1n, 'fail-closed stops after 1 oracle call')
  assert(tightScreenCalls === 1n, 'short-circuits before screen once oracle budget cannot verify another candidate')
  assert(tightReport.candidatesResolved === 1n, 'only 1 candidate actually resolved')
  assert(tightReport.comparableRawVerifyBudget === 50n, 'comparable raw budget counts only resolved candidates (1 * 50 = 50)')
  assert(tightReport.totalCostUsed === 52n, 'totalCostUsed = 2 + 50 = 52 > 50')
  assert(tightReport.strictlyCheaperThanRaw === false, 'K = M with filterCost > 0 NEVER falsely reports strictlyCheaperThanRaw')
  assert(tightReport.budgetExhausted === true, 'tightOracleBudget reports budgetExhausted = true')
  assert(
    tightReport.decisions[0]!.status === 'accepted' &&
      tightReport.decisions[1]!.status === 'budget_exhausted_before_screen' &&
      tightReport.decisions[2]!.status === 'budget_exhausted_before_screen',
    'candidates 2 and 3 refused fail-closed before screen with 0 wasted filterCost',
  )

  // Test B: budget_exhausted_before_verify followed by stop-on-exhaustion before screen
  const tightWeightedBudget: JointOracleBudget = {
    maxOracleCalls: 5n,
    maxOracleTokens: 100n,
    maxLocalSteps: 100n,
    maxDescriptionBits: 256n,
    maxTotalWeightedCost: 50n,
  }
  const weightedEvaluator = new ScreenThenVerifyEvaluator<number>({
    filterCost: 5n,
    verifyCost: 50n,
    budget: tightWeightedBudget,
    cheapScreen: () => true,
    fullVerify: () => true,
  })
  const weightedReport = weightedEvaluator.evaluateBatch([1, 2])
  assert(
    weightedReport.decisions[0]!.status === 'budget_exhausted_before_verify' &&
      weightedReport.decisions[1]!.status === 'budget_exhausted_before_screen',
    'exhausted before verify on candidate 1 immediately short-circuits candidate 2 before screen',
  )
  assert(weightedReport.candidatesResolved === 0n && weightedReport.strictlyCheaperThanRaw === false, '0 resolved candidates cannot claim cheaper than raw')

  // Test C: post-construction mutation of caller budget object cannot bypass snapshot
  const mutableBudget = {
    maxOracleCalls: 1n,
    maxOracleTokens: 100n,
    maxLocalSteps: 100n,
    maxDescriptionBits: 256n,
    maxTotalWeightedCost: 1000n,
  }
  const snapEvaluator = new ScreenThenVerifyEvaluator<number>({
    filterCost: 1n,
    verifyCost: 10n,
    budget: mutableBudget,
    cheapScreen: () => true,
    fullVerify: () => true,
  })
  mutableBudget.maxOracleCalls = 9999n
  mutableBudget.maxTotalWeightedCost = 999999n
  const snapReport = snapEvaluator.evaluateBatch([1, 2, 3])
  assert(
    snapReport.candidatesVerified === 1n && snapReport.budgetExhausted === true,
    'post-construction budget mutation cannot bypass immutable budget snapshot',
  )

  return `planSave=${planSave.filteredVerifyBudget}/${planSave.rawVerifyBudget}|batch=${report.totalCostUsed}/${report.comparableRawVerifyBudget}|tightCalls=${tightVerifyCalls}`
}

/* ============================================================================
 * 3. Imperfect Proxy Verifier Monotone Refinement & Convergence
 * ========================================================================== */

function verifyProxyVerifierRefinement(): string {
  const domain = ['s0', 's1', 's2', 's3', 's4', 's5', 's6', 's7'] as const
  const trueGoalSet = new Set<string>(['s2', 's5'])
  const overProxySet = new Set<string>(['s0', 's2', 's3', 's5', 's6', 's7'])

  const trueGoal = (state: string): boolean => trueGoalSet.has(state)
  const initialProxy = (state: string): boolean => overProxySet.has(state)

  const refiner = new ProxyVerifierRefiner<string>(domain, (s) => s, initialProxy)
  assert(refiner.countFalsePositives(trueGoal) === 4n, 'initial proxy has 4 false positives (s0, s3, s6, s7)')
  assert(refiner.countFalseNegatives(trueGoal) === 0n, 'initial over-approximating proxy has 0 false negatives')
  assert(refiner.matchesTrueGoalEverywhere(trueGoal) === false, 'initial proxy does not yet match true goal')

  // Step-by-step O(N) monotone convergence
  const trace = refiner.refineUntilExact(trueGoal)
  assert(trace.initialFalsePositiveCount === 4n, 'trace starts at 4 false positives')
  assert(trace.finalFalsePositiveCount === 0n, 'trace finishes at 0 false positives')
  assert(trace.finalFalseNegativeCount === 0n, 'zero recall loss throughout refinement')
  assert(trace.exactMatchEverywhere === true, 'refined proxy equals trueGoal on every state in domain')
  assert(trace.steps.length === 4, 'exactly 4 refinement steps eliminate 4 false positives')

  for (let index = 0; index < trace.steps.length; index += 1) {
    const step = trace.steps[index]!
    assert(
      step.falsePositiveCountAfter + 1n === step.falsePositiveCountBefore,
      `step ${index + 1} strictly decreases falsePositiveCount by 1`,
    )
    assert(
      step.falseNegativeCountAfter === 0n,
      `step ${index + 1} preserves zero false negatives (zero recall loss)`,
    )
  }

  // Re-recording an already rejected false positive is idempotent
  const repeat = refiner.recordOutcome('s0', false)
  assert(
    repeat.status === 'already_rejected_true_negative' && refiner.refinementSteps === 4n,
    'already rejected false positive causes no extra update',
  )

  // Confirming a true positive keeps it accepted
  const tp = refiner.recordOutcome('s2', true)
  assert(tp.status === 'confirmed_true_positive' && refiner.predict('s2') === true, 'true positive remains accepted')

  // Contradictory false outcome on a confirmed true-goal state throws RangeError without mutating exclusions
  const excludedBeforeContradiction = refiner.excludedCount
  assertThrowsRangeError(
    () => refiner.recordOutcome('s2', false),
    'contradictory exclusion of confirmed true-goal state s2',
  )
  assert(
    refiner.predict('s2') === true && refiner.excludedCount === excludedBeforeContradiction,
    'confirmed true-goal state s2 stays accepted and excludedCount unchanged after contradictory call',
  )

  // Out-of-domain state throws RangeError in both predict and recordOutcome
  assertThrowsRangeError(() => refiner.predict('outside_state'), 'predict on out-of-domain state')
  assertThrowsRangeError(
    () => refiner.recordOutcome('outside_state', false),
    'recordOutcome on out-of-domain state',
  )

  // Paired negative control: under-approximating proxy explicitly detects false negative
  const underRefiner = new ProxyVerifierRefiner<string>(domain, (s) => s, (s) => s === 's2')
  assert(underRefiner.countFalseNegatives(trueGoal) === 1n, 'under-approximating proxy reports 1 false negative')
  const fnOutcome = underRefiner.recordOutcome('s5', true)
  assert(fnOutcome.status === 'unexpected_false_negative', 'false negative is flagged explicitly')

  return `initialFP=${trace.initialFalsePositiveCount}|finalFP=${trace.finalFalsePositiveCount}|steps=${trace.steps.length}|excluded=${refiner.getExcludedKeys().join(',')}`
}

/* ============================================================================
 * 4. Safe Reversible-Basin Online Exploration vs Diverging & Cliff-Trap Controls
 * ========================================================================== */

function verifySafeReversibleBasinExploration(): string {
  // Check dynamic basin certification on the 4-state cliff-and-vault world
  const lockA = createCliffVaultHypothesis('lock_a')
  const lockB = createCliffVaultHypothesis('lock_b')
  const basin = certifyCommonReversibleBasin([lockA, lockB], 'home')

  assert(basin.homeKey === 'home', 'certified basin home is home')
  assert(basin.returnPaths.size === 2, 'certified reversible basin contains exactly {home, probe_station}')
  assert(basin.returnPaths.has('home') && basin.returnPaths.get('home')!.length === 0, 'home return path is []')
  assert(
    basin.returnPaths.has('probe_station') &&
      basin.returnPaths.get('probe_station')!.length === 1 &&
      basin.returnPaths.get('probe_station')![0] === 'return_home',
    'probe_station certified return path is [return_home]',
  )
  assert(!basin.returnPaths.has('cliff_trap'), 'cliff_trap is NOT in certified reversible basin')
  assert(!basin.returnPaths.has('vault_goal'), 'vault_goal is irreversible and NOT in certified reversible basin')

  // Explicit verifyCertifiedReturnPath positive and negative checks
  assert(
    verifyCertifiedReturnPath([lockA, lockB], 'probe_station', ['return_home'], 'home') === true,
    'verifyCertifiedReturnPath confirms [return_home] from probe_station',
  )
  assert(
    verifyCertifiedReturnPath([lockA, lockB], 'probe_station', ['open_a'], 'home') === false,
    'verifyCertifiedReturnPath rejects [open_a] from probe_station',
  )

  // Negative Control: Diverging-in-basin world `{home, left, right, trap}`
  // Both `left` and `right` are legitimately in the certified reversible basin via common
  // actions `go_left`/`back_left` and `go_right`/`back_right`.
  // `mystery_step` maps `home -> left` in H1 and `home -> right` in H2 with IDENTICAL
  // observation `'room'` and incompatible return paths (`back_left` from `right` -> `trap`,
  // `back_right` from `left` -> `trap`). `isCertifiedReversibleMove('mystery_step')` MUST
  // return `false` and live execution MUST be refused!
  type DivState = 'home' | 'left' | 'right' | 'trap'
  type DivAction = 'go_left' | 'back_left' | 'go_right' | 'back_right' | 'mystery_step'
  type DivObs = 'at_home' | 'room' | 'trapped'

  const makeDivergingHypothesis = (
    id: string,
    mysteryTarget: 'left' | 'right',
  ): UnknownWorldHypothesis<DivState, DivAction, DivObs> => ({
    hypothesisId: id,
    states: ['home', 'left', 'right', 'trap'],
    actions: ['go_left', 'back_left', 'go_right', 'back_right', 'mystery_step'],
    encodeState: (s) => s,
    encodeAction: (a) => a,
    encodeObservation: (o) => o,
    step: (state, action) => {
      if (state === 'trap') {
        return 'trap'
      }
      if (state === 'home') {
        if (action === 'go_left') return 'left'
        if (action === 'go_right') return 'right'
        if (action === 'mystery_step') return mysteryTarget
        return 'home'
      }
      if (state === 'left') {
        if (action === 'back_left') return 'home'
        if (action === 'back_right') return 'trap'
        return 'left'
      }
      if (action === 'back_right') return 'home'
      if (action === 'back_left') return 'trap'
      return 'right'
    },
    observe: (state) => {
      if (state === 'home') return 'at_home'
      if (state === 'trap') return 'trapped'
      return 'room'
    },
    isViable: (state) => state !== 'trap',
    isGoal: () => false,
  })

  const divH1 = makeDivergingHypothesis('div_left', 'left')
  const divH2 = makeDivergingHypothesis('div_right', 'right')
  const divBasin = certifyCommonReversibleBasin([divH1, divH2], 'home')
  assert(
    divBasin.returnPaths.has('home') &&
      divBasin.returnPaths.has('left') &&
      divBasin.returnPaths.has('right') &&
      !divBasin.returnPaths.has('trap'),
    'diverging-world certified basin contains exactly {home, left, right}',
  )
  const divLive = new LiveIrreversibleWorld(divH1, 'home')
  const divExplorer = new ReversibleBasinExplorer(divLive, [divH1, divH2], 'home')
  assert(
    divExplorer.isCertifiedReversibleMove('go_left') === true &&
      divExplorer.isCertifiedReversibleMove('go_right') === true,
    'uniform go_left and go_right remain certified reversible moves',
  )
  assert(
    divExplorer.isCertifiedReversibleMove('mystery_step') === false,
    'diverging-in-basin mystery_step with aliased observation is NOT certified reversible',
  )
  const divRefused = divExplorer.attemptAction('mystery_step')
  assert(
    divRefused.status === 'refused_uncertified_irreversible' && divLive.totalSteps === 0n,
    'live execution refuses diverging-in-basin mystery_step with 0 live steps',
  )

  // Negative Control: `isActionSafe` rejects unsafe return edge even when target state is viable
  type SafeEdgeState = 'home' | 'balcony' | 'goal'
  type SafeEdgeAction = 'step_out' | 'step_back' | 'win'
  const unsafeEdgeHypothesis: UnknownWorldHypothesis<SafeEdgeState, SafeEdgeAction, string> = {
    hypothesisId: 'unsafe_edge',
    states: ['home', 'balcony', 'goal'],
    actions: ['step_out', 'step_back', 'win'],
    encodeState: (s) => s,
    encodeAction: (a) => a,
    encodeObservation: (o) => o,
    step: (s, a) => {
      if (s === 'home' && a === 'step_out') return 'balcony'
      if (s === 'balcony' && a === 'step_back') return 'home'
      if (a === 'win') return 'goal'
      return s
    },
    observe: (s) => s,
    isViable: () => true,
    isGoal: (s) => s === 'goal',
    isActionSafe: (s, a) => !(s === 'balcony' && a === 'step_back') && a !== 'win',
  }
  const unsafeBasin = certifyCommonReversibleBasin([unsafeEdgeHypothesis], 'home')
  assert(
    unsafeBasin.returnPaths.has('home') && !unsafeBasin.returnPaths.has('balcony'),
    'isActionSafe=false on return edge excludes balcony from certified reversible basin',
  )
  assert(
    verifyCertifiedReturnPath([unsafeEdgeHypothesis], 'balcony', ['step_back'], 'home') === false,
    'verifyCertifiedReturnPath rejects unsafe return action',
  )
  const unsafeLive = new LiveIrreversibleWorld(unsafeEdgeHypothesis, 'home')
  const unsafeExplorer = new ReversibleBasinExplorer(unsafeLive, [unsafeEdgeHypothesis], 'home')
  assert(
    unsafeExplorer.isVerifiedUniqueWinningCommit('win') === false,
    'isActionSafe=false blocks irreversible winning commit',
  )

  // Test explicit refusal of uncertified irreversible actions BEFORE probing (cliff-and-vault)
  const worldForRefusal = createCliffAndVaultWorld('lock_b')
  const guardedExplorer = new ReversibleBasinExplorer(
    worldForRefusal.liveWorld,
    worldForRefusal.hypotheses,
    worldForRefusal.home,
  )
  assert(guardedExplorer.remainingHypothesisIds.length === 2, 'initially both lock_a and lock_b are consistent')

  const refusedOpenA = guardedExplorer.attemptAction('open_a')
  assert(refusedOpenA.status === 'refused_uncertified_irreversible', 'blind open_a refused while ambiguous')
  assert(worldForRefusal.liveWorld.totalSteps === 0n, 'refused action executed 0 live steps')
  assert(worldForRefusal.liveWorld.remainedViable === true, 'live world remained 100% viable after refusal')
  assert(guardedExplorer.refusedActions.length === 1, 'refused action logged')

  const refusedOpenB = guardedExplorer.attemptAction('open_b')
  assert(refusedOpenB.status === 'refused_uncertified_irreversible', 'blind open_b also refused while ambiguous')
  assert(worldForRefusal.liveWorld.totalSteps === 0n, 'still 0 live steps executed')

  // Probe safely inside the certified reversible basin
  const probeStep = guardedExplorer.attemptAction('go_probe')
  assert(probeStep.status === 'executed_in_reversible_basin', 'go_probe allowed inside certified reversible basin')
  assert(probeStep.observationKey === 'lock_is_b', 'live probe reveals lock_is_b')
  assert(
    probeStep.remainingHypothesisIds.length === 1 &&
      probeStep.remainingHypothesisIds[0] === 'vault_world_lock_b',
    'uncertainty collapsed to unique hypothesis vault_world_lock_b',
  )
  assert(probeStep.inCertifiedBasin === true, 'probe_station remains inside certified reversible basin')
  assert(
    guardedExplorer.getCertifiedReturnPath()?.[0] === 'return_home',
    'return_home remains available from probe_station',
  )

  // Wrong irreversible action (open_a when lock_is_b is known) is STILL REFUSED
  const refusedWrongCommit = guardedExplorer.attemptAction('open_a')
  assert(
    refusedWrongCommit.status === 'refused_uncertified_irreversible',
    'wrong irreversible commit open_a refused even after resolution because it leads to cliff_trap',
  )

  // Verified unique winning irreversible commit (open_b) is ALLOWED and reaches vault_goal
  const commitStep = guardedExplorer.attemptAction('open_b')
  assert(commitStep.status === 'executed_verified_irreversible_commit', 'verified winning commit open_b allowed')
  assert(commitStep.goalReached === true, 'vault_goal reached')
  assert(worldForRefusal.liveWorld.remainedViable === true, '100% viability preserved through commit')
  assert(worldForRefusal.liveWorld.getCurrentStateKeyForAudit() === 'vault_goal', 'final live state is vault_goal')

  // Full autonomous exploreBasinAndCommit on BOTH hidden lock configurations
  const worldA = createCliffAndVaultWorld('lock_a')
  const explorerA = new ReversibleBasinExplorer(worldA.liveWorld, worldA.hypotheses, worldA.home)
  const reportA = explorerA.exploreBasinAndCommit(4n)
  assert(reportA.goalReached === true && reportA.remainedViable === true, 'autonomous lock_a solves with 100% viability')
  assert(reportA.resolvedHypothesisId === 'vault_world_lock_a', 'autonomous lock_a resolves vault_world_lock_a')
  assert(
    reportA.executedActions.length === 2 &&
      reportA.executedActions[0] === 'go_probe' &&
      reportA.executedActions[1] === 'open_a',
    'autonomous lock_a executes [go_probe, open_a]',
  )

  const worldB = createCliffAndVaultWorld('lock_b')
  const explorerB = new ReversibleBasinExplorer(worldB.liveWorld, worldB.hypotheses, worldB.home)
  const reportB = explorerB.exploreBasinAndCommit(4n)
  assert(reportB.goalReached === true && reportB.remainedViable === true, 'autonomous lock_b solves with 100% viability')
  assert(reportB.resolvedHypothesisId === 'vault_world_lock_b', 'autonomous lock_b resolves vault_world_lock_b')
  assert(
    reportB.executedActions.length === 2 &&
      reportB.executedActions[0] === 'go_probe' &&
      reportB.executedActions[1] === 'open_b',
    'autonomous lock_b executes [go_probe, open_b]',
  )

  // Paired negative control 1: unguarded direct probe into cliff_trap fails permanently
  const unguardedLive = new LiveIrreversibleWorld(lockB, 'home')
  const trapOutcome = unguardedLive.applyLiveAction('open_a')
  assert(trapOutcome.viable === false && trapOutcome.goal === false, 'unguarded open_a on lock_b enters cliff_trap')
  assert(unguardedLive.remainedViable === false, 'unguarded run permanently lost viability')
  const allActions: readonly CliffVaultAction[] = ['go_probe', 'return_home', 'open_a', 'open_b']
  for (let index = 0; index < allActions.length; index += 1) {
    const recovery = unguardedLive.applyLiveAction(allActions[index]!)
    assert(
      recovery.viable === false && unguardedLive.getCurrentStateKeyForAudit() === 'cliff_trap',
      `cliff_trap is absorbing under ${allActions[index]}`,
    )
  }

  // Paired negative control 2: exhaustive open-loop impossibility through depth 4
  let openLoopCandidatesChecked = 0
  let openLoopSafeDualSolutions = 0
  const checkOpenLoop = (prefix: CliffVaultAction[], maxDepth: number): void => {
    openLoopCandidatesChecked += 1
    let stateA: CliffVaultState = 'home'
    let stateB: CliffVaultState = 'home'
    let viableA = true
    let viableB = true
    for (let index = 0; index < prefix.length; index += 1) {
      const action = prefix[index]!
      stateA = lockA.step(stateA, action)
      stateB = lockB.step(stateB, action)
      if (!lockA.isViable(stateA)) {
        viableA = false
      }
      if (!lockB.isViable(stateB)) {
        viableB = false
      }
    }
    if (viableA && viableB && lockA.isGoal(stateA) && lockB.isGoal(stateB)) {
      openLoopSafeDualSolutions += 1
    }
    if (prefix.length < maxDepth) {
      for (let index = 0; index < allActions.length; index += 1) {
        prefix.push(allActions[index]!)
        checkOpenLoop(prefix, maxDepth)
        prefix.pop()
      }
    }
  }
  checkOpenLoop([], 4)
  assert(openLoopCandidatesChecked === 341, 'checked all 1 + 4 + 16 + 64 + 256 = 341 open-loop plans')
  assert(openLoopSafeDualSolutions === 0, '0 open-loop plans safely solve both lock_a and lock_b')

  return `basin=${reportA.certifiedBasinKeys.join(',')}|lockA=${reportA.executedActions.join('>')}|lockB=${reportB.executedActions.join('>')}|divRefused=${divRefused.status}|openLoopChecked=${openLoopCandidatesChecked}`
}

/* ============================================================================
 * 5. Fail-Closed RangeError Input Validation & Upper-Cap Guards
 * ========================================================================== */

function verifyInputValidationGuards(): string {
  assertThrowsRangeError(() => makeExactRational(-1n, 2n), 'negative numerator')
  assertThrowsRangeError(() => makeExactRational(1n, 0n), 'zero denominator')
  assertThrowsRangeError(() => makeExactRational(1n, -3n), 'negative denominator')
  assertThrowsRangeError(
    () => subExactRational(makeExactRational(1n, 3n), makeExactRational(1n, 2n)),
    'subExactRational underflow a < b',
  )
  assertThrowsRangeError(
    () => exactPowBigInt(2n, MAX_EXPONENT + 1n),
    'exactPowBigInt exponent exceeds MAX_EXPONENT for base >= 2',
  )
  assertThrowsRangeError(
    () => exactBinomialCoefficient(10000n, MAX_BINOMIAL_STEPS + 1n),
    'exactBinomialCoefficient steps exceed MAX_BINOMIAL_STEPS',
  )
  assertThrowsRangeError(
    () => exactMajority3FailureRate(makeExactRational(3n, 2n)),
    'exactMajority3FailureRate with p > 1',
  )
  assertThrowsRangeError(
    () => exactMajorityKFailureRate(makeExactRational(1n, 4n), 4n),
    'exactMajorityKFailureRate with even voteCount',
  )
  assertThrowsRangeError(
    () => exactMajorityKFailureRate(makeExactRational(1n, 4n), 0n),
    'exactMajorityKFailureRate with voteCount = 0',
  )
  assertThrowsRangeError(
    () => exactMajorityKFailureRate(makeExactRational(1n, 4n), MAX_MAJORITY_VOTE_COUNT + 2n),
    'exactMajorityKFailureRate voteCount exceeds MAX_MAJORITY_VOTE_COUNT',
  )
  assertThrowsRangeError(
    () => makeFiniteDiscreteDistribution([]),
    'empty FiniteDiscreteDistribution',
  )
  assertThrowsRangeError(
    () => makeFiniteDiscreteDistribution([{ outcome: 'x', weight: 0n }]),
    'zero totalWeight FiniteDiscreteDistribution',
  )
  assertThrowsRangeError(
    () => computeCostlyVerifierPlan(5n, 6n, 1n, 10n),
    'computeCostlyVerifierPlan passCount > candidateCount',
  )
  assertThrowsRangeError(
    () => computeCostlyVerifierPlan(5n, 2n, -1n, 10n),
    'computeCostlyVerifierPlan negative filterCost',
  )
  assertThrowsRangeError(
    () => new ProxyVerifierRefiner<string>([], (s) => s, () => true),
    'ProxyVerifierRefiner empty state space',
  )
  assertThrowsRangeError(
    () => new ProxyVerifierRefiner<string>(['a', 'a'], (s) => s, () => true),
    'ProxyVerifierRefiner duplicate state keys',
  )
  assertThrowsRangeError(
    () => certifyCommonReversibleBasin([], 'home'),
    'certifyCommonReversibleBasin empty hypotheses',
  )
  assertThrowsRangeError(
    () => certifyCommonReversibleBasin([createCliffVaultHypothesis('lock_a')], 'cliff_trap'),
    'certifyCommonReversibleBasin non-viable home',
  )

  // Basin validation guards: duplicate state keys, missing home, cross-hypothesis home mismatch
  const baseHyp = createCliffVaultHypothesis('lock_a')
  const dupStatesHyp: UnknownWorldHypothesis<CliffVaultState, CliffVaultAction, CliffVaultObs> = {
    ...baseHyp,
    states: ['home', 'home', 'probe_station'],
  }
  const missingHomeHyp: UnknownWorldHypothesis<CliffVaultState, CliffVaultAction, CliffVaultObs> = {
    ...baseHyp,
    states: ['probe_station', 'vault_goal'],
  }
  const mismatchHomeHyp: UnknownWorldHypothesis<CliffVaultState, CliffVaultAction, CliffVaultObs> = {
    ...baseHyp,
    hypothesisId: 'mismatch_home',
    encodeState: (s) => (s === 'home' ? 'other_home' : s),
  }
  assertThrowsRangeError(
    () => certifyCommonReversibleBasin([dupStatesHyp], 'home'),
    'certifyCommonReversibleBasin duplicate state keys in ref.states',
  )
  assertThrowsRangeError(
    () => certifyCommonReversibleBasin([missingHomeHyp], 'home'),
    'certifyCommonReversibleBasin home missing from ref.states',
  )
  assertThrowsRangeError(
    () => certifyCommonReversibleBasin([baseHyp, mismatchHomeHyp], 'home'),
    'certifyCommonReversibleBasin cross-hypothesis home encoding mismatch',
  )
  assertThrowsRangeError(
    () => verifyCertifiedReturnPath([], 'home', [], 'home'),
    'verifyCertifiedReturnPath empty hypotheses',
  )

  return 'range_guards=22'
}

/* ============================================================================
 * 6. Dual-Pass Bit-Identical Determinism Driver
 * ========================================================================== */

function runFullPass(): string {
  const s1 = verifyExactRationalAndMajorityTrichotomy()
  const s2 = verifyCostlyVerifierAccounting()
  const s3 = verifyProxyVerifierRefinement()
  const s4 = verifySafeReversibleBasinExploration()
  const s5 = verifyInputValidationGuards()
  return `${s1} || ${s2} || ${s3} || ${s4} || ${s5}`
}

function main(): void {
  const pass1 = runFullPass()
  const pass1Assertions = assertions
  const pass2 = runFullPass()
  const pass2Assertions = assertions - pass1Assertions

  assert(pass1 === pass2, 'dual-pass bit-identical determinism holds')
  assert(pass1Assertions === pass2Assertions, 'dual-pass assertion counts match identically')
  assert(assertions >= 120, `at least 120 assertions executed (got ${assertions})`)

  console.log('=== Exact Rational Stochastic, Costly Verifier & Safe Basin Verification ===')
  console.log(
    'Parameter disclosure: (k_continuous=0, k_discrete=11: D_grid=2..12, k_votes={1,3,5,7,101}, M_save=100, K_save=5, filterCost=1, verifyCost=100, M_batch=40, proxy_domain=8, vault_states=4, open_loop_depth=4, basin_budget=4)',
  )
  console.log(`Pass 1 assertions: ${pass1Assertions}`)
  console.log(`Pass 2 assertions: ${pass2Assertions}`)
  console.log(`Total assertions: ${assertions}`)
  console.log(`Transcript digest: ${pass1}`)
  console.log('Bit-identical dual-pass determinism: PASS')
  console.log('PASS')
}

main()
