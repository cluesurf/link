/**
 * Exact Rational Stochastic Noise Amplification, Costly & Imperfect Verifier
 * Refinement, and Safe Reversible-Basin Exploration (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime mirroring
 * `code/proof/Link/ExactRationalStochasticAndCostlyVerifier.lean`
 * (`Link.exact_rational_stochastic_verifier_and_safe_basin`).
 *
 * Provides four tightly coupled modules with zero floats, zero `Math.*`, zero PRNGs,
 * and zero wall-clock calls:
 * 1. Exact non-negative rational (`bigint`) arithmetic (`ExactRational`), O(k) exact
 *    3-way and arbitrary odd `k`-way i.i.d. majority failure probability via incremental
 *    binomial `bigint` combinations with fail-closed upper caps, sharp 50% phase
 *    transition, and exact finite discrete expectation over integer-weighted distributions.
 * 2. Explicit costly-verifier budgeting (`computeCostlyVerifierPlan`) and fail-closed
 *    `ScreenThenVerifyEvaluator` billing screening and verification costs inside an
 *    immutable snapshot of `JointOracleBudget` with honest resolved-candidate comparison.
 * 3. `ProxyVerifierRefiner` with domain enforcement, confirmed true-positive guard,
 *    and O(N) monotone refinement of an over-approximating proxy predicate with zero
 *    recall loss until `falsePositiveCount === 0n`.
 * 4. `ReversibleBasinExplorer` dynamically certifying viable and action-safe return paths
 *    back to `home`, refusing any uncertified or diverging-in-basin move while hidden-world
 *    uncertainty persists, and committing to an irreversible winning action only once live
 *    observations collapse uncertainty to a unique verified winning state.
 *
 * Scope & Non-Coverage:
 * - Covers exact non-negative rational arithmetic (`Q >= 0`) and finite discrete
 *   distributions; does not model continuous measures or correlated vote noise.
 * - `ProxyVerifierRefiner` assumes an over-approximating initial proxy (false
 *   positives only, zero initial false negatives).
 * - `ReversibleBasinExplorer` certifies return paths over known safe local edges
 *   before executing irreversible transitions; it does not learn unknown hazards
 *   without local safety certification.
 *
 * Strictly pure discrete `bigint` arithmetic: zero floats, zero PRNGs, zero `Math.*`,
 * zero wall-clock calls, zero `.js` import extensions, zero imports outside `./`.
 */

import type { JointOracleBudget } from './untrusted-proposer-firewall'

/* ============================================================================
 * 0. Fail-Closed Caps & Validation Helpers (RangeError Guards)
 * ========================================================================== */

/** Fail-closed upper cap on odd majority vote count to prevent unbounded bigint growth. */
export const MAX_MAJORITY_VOTE_COUNT = 2001n

/** Fail-closed upper cap on binomial steps `min(k, n - k)`. */
export const MAX_BINOMIAL_STEPS = 4096n

/** Fail-closed upper cap on integer exponentiation when `base >= 2n`. */
export const MAX_EXPONENT = 4096n

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertValidJointBudget(budget: JointOracleBudget): void {
  assertNonNegativeBigInt(budget.maxOracleCalls, 'budget.maxOracleCalls')
  assertNonNegativeBigInt(budget.maxOracleTokens, 'budget.maxOracleTokens')
  assertNonNegativeBigInt(budget.maxLocalSteps, 'budget.maxLocalSteps')
  assertNonNegativeBigInt(budget.maxDescriptionBits, 'budget.maxDescriptionBits')
  assertNonNegativeBigInt(budget.maxTotalWeightedCost, 'budget.maxTotalWeightedCost')
}

/* ============================================================================
 * 1. Exact Non-Negative Rational Arithmetic & Exact Odd-k Majority Amplification
 * ========================================================================== */

/** Exact reduced non-negative rational number `numerator / denominator` (`denominator >= 1n`). */
export interface ExactRational {
  readonly numerator: bigint
  readonly denominator: bigint
}

/** Exact Euclidean greatest common divisor over non-negative `bigint` integers. */
export function gcdBigInt(a: bigint, b: bigint): bigint {
  assertNonNegativeBigInt(a, 'a')
  assertNonNegativeBigInt(b, 'b')
  let x = a
  let y = b
  while (y !== 0n) {
    const remainder = x % y
    x = y
    y = remainder
  }
  return x
}

/** Construct a reduced non-negative `ExactRational` with strictly positive denominator. */
export function makeExactRational(numerator: bigint, denominator: bigint): ExactRational {
  assertNonNegativeBigInt(numerator, 'numerator')
  assertPositiveBigInt(denominator, 'denominator')
  if (numerator === 0n) {
    return { numerator: 0n, denominator: 1n }
  }
  const divisor = gcdBigInt(numerator, denominator)
  return {
    numerator: numerator / divisor,
    denominator: denominator / divisor,
  }
}

/** Exact rational comparison via integer cross-multiplication (`-1 | 0 | 1`). */
export function compareExactRational(a: ExactRational, b: ExactRational): -1 | 0 | 1 {
  assertNonNegativeBigInt(a.numerator, 'a.numerator')
  assertPositiveBigInt(a.denominator, 'a.denominator')
  assertNonNegativeBigInt(b.numerator, 'b.numerator')
  assertPositiveBigInt(b.denominator, 'b.denominator')
  const lhs = a.numerator * b.denominator
  const rhs = b.numerator * a.denominator
  if (lhs < rhs) {
    return -1
  }
  if (lhs > rhs) {
    return 1
  }
  return 0
}

/** Exact rational addition `a + b` reduced to lowest terms. */
export function addExactRational(a: ExactRational, b: ExactRational): ExactRational {
  assertNonNegativeBigInt(a.numerator, 'a.numerator')
  assertPositiveBigInt(a.denominator, 'a.denominator')
  assertNonNegativeBigInt(b.numerator, 'b.numerator')
  assertPositiveBigInt(b.denominator, 'b.denominator')
  const numerator = a.numerator * b.denominator + b.numerator * a.denominator
  const denominator = a.denominator * b.denominator
  return makeExactRational(numerator, denominator)
}

/** Exact rational multiplication `a * b` reduced to lowest terms. */
export function mulExactRational(a: ExactRational, b: ExactRational): ExactRational {
  assertNonNegativeBigInt(a.numerator, 'a.numerator')
  assertPositiveBigInt(a.denominator, 'a.denominator')
  assertNonNegativeBigInt(b.numerator, 'b.numerator')
  assertPositiveBigInt(b.denominator, 'b.denominator')
  return makeExactRational(a.numerator * b.numerator, a.denominator * b.denominator)
}

/**
 * Exact non-negative rational subtraction `a - b` reduced to lowest terms.
 * Throws `RangeError` if `a < b` (fail-closed on non-negative domain `Q >= 0`).
 */
export function subExactRational(a: ExactRational, b: ExactRational): ExactRational {
  assertNonNegativeBigInt(a.numerator, 'a.numerator')
  assertPositiveBigInt(a.denominator, 'a.denominator')
  assertNonNegativeBigInt(b.numerator, 'b.numerator')
  assertPositiveBigInt(b.denominator, 'b.denominator')
  const lhs = a.numerator * b.denominator
  const rhs = b.numerator * a.denominator
  if (lhs < rhs) {
    throw new RangeError(
      `subExactRational requires a >= b (got ${a.numerator}/${a.denominator} < ${b.numerator}/${b.denominator})`,
    )
  }
  return makeExactRational(lhs - rhs, a.denominator * b.denominator)
}

/**
 * Exact integer exponentiation `base ^ exponent` over non-negative `bigint`.
 * Enforces fail-closed `exponent <= MAX_EXPONENT` whenever `base >= 2n`.
 */
export function exactPowBigInt(base: bigint, exponent: bigint): bigint {
  assertNonNegativeBigInt(base, 'base')
  assertNonNegativeBigInt(exponent, 'exponent')
  if (exponent === 0n) {
    return 1n
  }
  if (base === 0n) {
    return 0n
  }
  if (base === 1n) {
    return 1n
  }
  if (exponent > MAX_EXPONENT) {
    throw new RangeError(
      `exponent (${exponent.toString()}) exceeds MAX_EXPONENT (${MAX_EXPONENT.toString()}) for base >= 2`,
    )
  }
  let result = 1n
  let factor = base
  let remaining = exponent
  while (remaining > 0n) {
    if ((remaining & 1n) === 1n) {
      result *= factor
    }
    remaining >>= 1n
    if (remaining > 0n) {
      factor *= factor
    }
  }
  return result
}

/**
 * Exact binomial coefficient `C(n, k)` over `bigint` with zero floats.
 * Enforces fail-closed `min(k, n - k) <= MAX_BINOMIAL_STEPS`.
 */
export function exactBinomialCoefficient(n: bigint, k: bigint): bigint {
  assertNonNegativeBigInt(n, 'n')
  assertNonNegativeBigInt(k, 'k')
  if (k > n) {
    return 0n
  }
  const effectiveK = k > n - k ? n - k : k
  if (effectiveK > MAX_BINOMIAL_STEPS) {
    throw new RangeError(
      `binomial step count (${effectiveK.toString()}) exceeds MAX_BINOMIAL_STEPS (${MAX_BINOMIAL_STEPS.toString()})`,
    )
  }
  let result = 1n
  for (let step = 1n; step <= effectiveK; step += 1n) {
    result = (result * (n - effectiveK + step)) / step
  }
  return result
}

/**
 * Exact 3-way i.i.d. majority failure probability `p_3 = 3 p^2 (1 - p) + p^3 = e^2 (3D - 2e) / D^3`.
 * Matches `Link.maj3ErrorRat` in `ExactRationalStochasticAndCostlyVerifier.lean`.
 */
export function exactMajority3FailureRate(errorRate: ExactRational): ExactRational {
  const normalized = makeExactRational(errorRate.numerator, errorRate.denominator)
  if (normalized.numerator > normalized.denominator) {
    throw new RangeError(
      `errorRate must satisfy 0 <= p <= 1 (got ${normalized.numerator}/${normalized.denominator})`,
    )
  }
  const e = normalized.numerator
  const d = normalized.denominator
  const numerator = e * e * (3n * d - 2n * e)
  const denominator = d * d * d
  return makeExactRational(numerator, denominator)
}

/**
 * Exact odd `k`-way i.i.d. majority failure probability computed in `O(k)` incremental steps:
 * `P(Binomial(k, p) >= (k + 1) / 2) = sum_{j=(k+1)/2}^{k} C(k, j) * e^j * (D - e)^(k - j) / D^k`.
 * Enforces fail-closed `voteCount <= MAX_MAJORITY_VOTE_COUNT`.
 */
export function exactMajorityKFailureRate(
  errorRate: ExactRational,
  voteCount: bigint,
): ExactRational {
  const normalized = makeExactRational(errorRate.numerator, errorRate.denominator)
  if (normalized.numerator > normalized.denominator) {
    throw new RangeError(
      `errorRate must satisfy 0 <= p <= 1 (got ${normalized.numerator}/${normalized.denominator})`,
    )
  }
  assertPositiveBigInt(voteCount, 'voteCount')
  if (voteCount % 2n === 0n) {
    throw new RangeError(`voteCount must be an odd positive integer (got ${voteCount.toString()})`)
  }
  if (voteCount > MAX_MAJORITY_VOTE_COUNT) {
    throw new RangeError(
      `voteCount (${voteCount.toString()}) exceeds MAX_MAJORITY_VOTE_COUNT (${MAX_MAJORITY_VOTE_COUNT.toString()})`,
    )
  }
  if (voteCount === 1n) {
    return normalized
  }
  const e = normalized.numerator
  const d = normalized.denominator
  if (e === 0n) {
    return { numerator: 0n, denominator: 1n }
  }
  if (e === d) {
    return { numerator: 1n, denominator: 1n }
  }

  const complement = d - e
  const majorityThreshold = (voteCount + 1n) / 2n
  const maxPassCount = voteCount - majorityThreshold

  // Precompute complement^0 .. complement^maxPassCount in O(k)
  const passPowers: bigint[] = [1n]
  for (let passCount = 1n; passCount <= maxPassCount; passCount += 1n) {
    passPowers.push(passPowers[passPowers.length - 1]! * complement)
  }

  // Incremental O(k) recurrence: C(k, j + 1) = C(k, j) * (k - j) / (j + 1)
  let coeff = exactBinomialCoefficient(voteCount, majorityThreshold)
  let failPower = exactPowBigInt(e, majorityThreshold)
  let numeratorSum = 0n
  for (let failures = majorityThreshold; failures <= voteCount; failures += 1n) {
    const passIndex = Number(voteCount - failures)
    numeratorSum += coeff * failPower * passPowers[passIndex]!
    if (failures < voteCount) {
      coeff = (coeff * (voteCount - failures)) / (failures + 1n)
      failPower *= e
    }
  }
  const denominator = exactPowBigInt(d, voteCount)
  return makeExactRational(numeratorSum, denominator)
}

/** Classification of the sharp 50% majority-voting phase transition. */
export type MajorityPhaseRegime =
  | 'trivial_boundary'
  | 'sub_half_amplification'
  | 'exact_half_fixed_point'
  | 'super_half_anti_amplification'

/** Classify the exact phase regime of `errorRate` relative to `1/2`. */
export function classifyMajorityPhaseRegime(errorRate: ExactRational): MajorityPhaseRegime {
  const normalized = makeExactRational(errorRate.numerator, errorRate.denominator)
  if (normalized.numerator > normalized.denominator) {
    throw new RangeError(
      `errorRate must satisfy 0 <= p <= 1 (got ${normalized.numerator}/${normalized.denominator})`,
    )
  }
  if (normalized.numerator === 0n || normalized.numerator === normalized.denominator) {
    return 'trivial_boundary'
  }
  const twiceNumerator = 2n * normalized.numerator
  if (twiceNumerator < normalized.denominator) {
    return 'sub_half_amplification'
  }
  if (twiceNumerator === normalized.denominator) {
    return 'exact_half_fixed_point'
  }
  return 'super_half_anti_amplification'
}

/** Exact integer-weighted finite discrete probability distribution (zero floats). */
export interface FiniteDiscreteDistribution<Outcome> {
  readonly outcomes: readonly Outcome[]
  readonly weights: readonly bigint[]
  readonly totalWeight: bigint
}

/** Construct and validate a normalized exact finite discrete probability distribution. */
export function makeFiniteDiscreteDistribution<Outcome>(
  entries: readonly { readonly outcome: Outcome; readonly weight: bigint }[],
): FiniteDiscreteDistribution<Outcome> {
  if (entries.length === 0) {
    throw new RangeError('FiniteDiscreteDistribution requires at least one entry')
  }
  const outcomes: Outcome[] = []
  const weights: bigint[] = []
  let totalWeight = 0n
  for (let index = 0; index < entries.length; index += 1) {
    const entry = entries[index]!
    assertNonNegativeBigInt(entry.weight, `entries[${index}].weight`)
    outcomes.push(entry.outcome)
    weights.push(entry.weight)
    totalWeight += entry.weight
  }
  assertPositiveBigInt(totalWeight, 'totalWeight')
  return {
    outcomes,
    weights,
    totalWeight,
  }
}

/**
 * Compute exact rational expectation `E_d[value]` over a finite discrete distribution.
 * Validates the distribution invariants fail-closed even for caller-constructed objects.
 */
export function computeExactExpectation<Outcome>(
  distribution: FiniteDiscreteDistribution<Outcome>,
  valueOf: (outcome: Outcome) => bigint,
): ExactRational {
  if (distribution.outcomes.length === 0) {
    throw new RangeError('distribution.outcomes must be non-empty')
  }
  if (distribution.outcomes.length !== distribution.weights.length) {
    throw new RangeError(
      `distribution.outcomes.length (${distribution.outcomes.length}) must equal distribution.weights.length (${distribution.weights.length})`,
    )
  }
  assertPositiveBigInt(distribution.totalWeight, 'distribution.totalWeight')

  let weightSum = 0n
  let weightedSum = 0n
  for (let index = 0; index < distribution.outcomes.length; index += 1) {
    const outcome = distribution.outcomes[index]!
    const weight = distribution.weights[index]!
    assertNonNegativeBigInt(weight, `distribution.weights[${index}]`)
    const value = valueOf(outcome)
    assertNonNegativeBigInt(value, `valueOf(outcomes[${index}])`)
    weightSum += weight
    weightedSum += weight * value
  }
  if (weightSum !== distribution.totalWeight) {
    throw new RangeError(
      `distribution weight sum (${weightSum.toString()}) does not equal totalWeight (${distribution.totalWeight.toString()})`,
    )
  }
  return makeExactRational(weightedSum, distribution.totalWeight)
}

/* ============================================================================
 * 2. Costly Verifier Accounting & Screen-Then-Verify Evaluator
 * ========================================================================== */

/** Exact accounting comparison between raw verification and pre-filtered verification. */
export interface CostlyVerifierPlan {
  readonly candidateCount: bigint
  readonly passCount: bigint
  readonly filterCost: bigint
  readonly verifyCost: bigint
  readonly rawVerifyBudget: bigint
  readonly filteredVerifyBudget: bigint
  readonly filterOverhead: bigint
  readonly rejectedVerifySavings: bigint
  readonly savesBudget: boolean
  readonly netSavings: bigint
}

/**
 * Compute exact verification budget accounting matching Lean's `rawVerifyBudget`,
 * `filteredVerifyBudget`, and `prefilter_breakeven_iff`.
 */
export function computeCostlyVerifierPlan(
  candidateCount: bigint,
  passCount: bigint,
  filterCost: bigint,
  verifyCost: bigint,
): CostlyVerifierPlan {
  assertNonNegativeBigInt(candidateCount, 'candidateCount')
  assertNonNegativeBigInt(passCount, 'passCount')
  assertNonNegativeBigInt(filterCost, 'filterCost')
  assertNonNegativeBigInt(verifyCost, 'verifyCost')
  if (passCount > candidateCount) {
    throw new RangeError(
      `passCount (${passCount.toString()}) cannot exceed candidateCount (${candidateCount.toString()})`,
    )
  }
  const rawVerifyBudget = candidateCount * verifyCost
  const filteredVerifyBudget = candidateCount * filterCost + passCount * verifyCost
  const filterOverhead = candidateCount * filterCost
  const rejectedVerifySavings = (candidateCount - passCount) * verifyCost
  const savesBudget = filteredVerifyBudget < rawVerifyBudget
  const netSavings = savesBudget ? rawVerifyBudget - filteredVerifyBudget : 0n
  return {
    candidateCount,
    passCount,
    filterCost,
    verifyCost,
    rawVerifyBudget,
    filteredVerifyBudget,
    filterOverhead,
    rejectedVerifySavings,
    savesBudget,
    netSavings,
  }
}

export interface ScreenThenVerifyOptions<Candidate> {
  readonly filterCost: bigint
  readonly verifyCost: bigint
  readonly verifyTokensPerCall?: bigint
  readonly budget: JointOracleBudget
  readonly cheapScreen: (candidate: Candidate) => boolean
  readonly fullVerify: (candidate: Candidate) => boolean
}

export type ScreenVerifyStatus =
  | 'accepted'
  | 'rejected_by_screen'
  | 'rejected_by_verifier'
  | 'budget_exhausted_before_screen'
  | 'budget_exhausted_before_verify'

export interface ScreenVerifyDecision<Candidate> {
  readonly candidate: Candidate
  readonly status: ScreenVerifyStatus
  readonly filterCostBilled: bigint
  readonly verifyCostBilled: bigint
}

export interface ScreenVerifyBatchReport<Candidate> {
  readonly decisions: readonly ScreenVerifyDecision<Candidate>[]
  readonly acceptedCandidates: readonly Candidate[]
  readonly candidatesScreened: bigint
  readonly candidatesRejectedByScreen: bigint
  readonly candidatesPassedScreen: bigint
  readonly candidatesVerified: bigint
  readonly candidatesResolved: bigint
  readonly filterCostUsed: bigint
  readonly verifyCostUsed: bigint
  readonly totalCostUsed: bigint
  readonly oracleCallsUsed: bigint
  readonly oracleTokensUsed: bigint
  readonly budgetExhausted: boolean
  readonly comparableRawVerifyBudget: bigint
  readonly strictlyCheaperThanRaw: boolean
}

/**
 * Stateful fail-closed screen-then-verify evaluator billing both `filterCost` and
 * `verifyCost` directly inside an immutable snapshot of `JointOracleBudget`.
 */
export class ScreenThenVerifyEvaluator<Candidate> {
  private readonly filterCost: bigint
  private readonly verifyCost: bigint
  private readonly verifyTokensPerCall: bigint
  private readonly budget: JointOracleBudget
  private readonly cheapScreen: (candidate: Candidate) => boolean
  private readonly fullVerify: (candidate: Candidate) => boolean

  private candidatesScreenedCount = 0n
  private candidatesRejectedByScreenCount = 0n
  private candidatesPassedScreenCount = 0n
  private candidatesVerifiedCount = 0n
  private filterCostUsedTotal = 0n
  private verifyCostUsedTotal = 0n
  private oracleCallsUsedTotal = 0n
  private oracleTokensUsedTotal = 0n
  private exhausted = false

  constructor(options: ScreenThenVerifyOptions<Candidate>) {
    assertNonNegativeBigInt(options.filterCost, 'filterCost')
    assertNonNegativeBigInt(options.verifyCost, 'verifyCost')
    const tokensPerCall = options.verifyTokensPerCall ?? 0n
    assertNonNegativeBigInt(tokensPerCall, 'verifyTokensPerCall')
    const budgetSnapshot: JointOracleBudget = {
      maxOracleCalls: options.budget.maxOracleCalls,
      maxOracleTokens: options.budget.maxOracleTokens,
      maxLocalSteps: options.budget.maxLocalSteps,
      maxDescriptionBits: options.budget.maxDescriptionBits,
      maxTotalWeightedCost: options.budget.maxTotalWeightedCost,
    }
    assertValidJointBudget(budgetSnapshot)
    this.filterCost = options.filterCost
    this.verifyCost = options.verifyCost
    this.verifyTokensPerCall = tokensPerCall
    this.budget = budgetSnapshot
    this.cheapScreen = options.cheapScreen
    this.fullVerify = options.fullVerify
  }

  public get totalCostUsed(): bigint {
    return this.filterCostUsedTotal + this.verifyCostUsedTotal
  }

  public get filterCostUsed(): bigint {
    return this.filterCostUsedTotal
  }

  public get verifyCostUsed(): bigint {
    return this.verifyCostUsedTotal
  }

  public get oracleCallsUsed(): bigint {
    return this.oracleCallsUsedTotal
  }

  public get oracleTokensUsed(): bigint {
    return this.oracleTokensUsedTotal
  }

  public get isBudgetExhausted(): boolean {
    return this.exhausted
  }

  /**
   * Evaluate one candidate while enforcing every `JointOracleBudget` cap fail-closed.
   * Short-circuits with `'budget_exhausted_before_screen'` before billing `filterCost`
   * if budget is already exhausted or cannot verify any candidate.
   */
  public evaluateCandidate(candidate: Candidate): ScreenVerifyDecision<Candidate> {
    if (
      this.exhausted ||
      this.filterCostUsedTotal + this.filterCost > this.budget.maxLocalSteps ||
      this.totalCostUsed + this.filterCost > this.budget.maxTotalWeightedCost ||
      this.oracleCallsUsedTotal + 1n > this.budget.maxOracleCalls ||
      this.oracleTokensUsedTotal + this.verifyTokensPerCall > this.budget.maxOracleTokens ||
      this.totalCostUsed + this.verifyCost > this.budget.maxTotalWeightedCost
    ) {
      this.exhausted = true
      return {
        candidate,
        status: 'budget_exhausted_before_screen',
        filterCostBilled: 0n,
        verifyCostBilled: 0n,
      }
    }

    this.filterCostUsedTotal += this.filterCost
    this.candidatesScreenedCount += 1n
    const passedScreen = this.cheapScreen(candidate)
    if (!passedScreen) {
      this.candidatesRejectedByScreenCount += 1n
      return {
        candidate,
        status: 'rejected_by_screen',
        filterCostBilled: this.filterCost,
        verifyCostBilled: 0n,
      }
    }

    this.candidatesPassedScreenCount += 1n

    if (
      this.oracleCallsUsedTotal + 1n > this.budget.maxOracleCalls ||
      this.oracleTokensUsedTotal + this.verifyTokensPerCall > this.budget.maxOracleTokens ||
      this.totalCostUsed + this.verifyCost > this.budget.maxTotalWeightedCost
    ) {
      this.exhausted = true
      return {
        candidate,
        status: 'budget_exhausted_before_verify',
        filterCostBilled: this.filterCost,
        verifyCostBilled: 0n,
      }
    }

    this.oracleCallsUsedTotal += 1n
    this.oracleTokensUsedTotal += this.verifyTokensPerCall
    this.verifyCostUsedTotal += this.verifyCost
    this.candidatesVerifiedCount += 1n

    const verified = this.fullVerify(candidate)
    return {
      candidate,
      status: verified ? 'accepted' : 'rejected_by_verifier',
      filterCostBilled: this.filterCost,
      verifyCostBilled: this.verifyCost,
    }
  }

  /** Evaluate an entire batch of candidates sequentially under the joint budget. */
  public evaluateBatch(candidates: readonly Candidate[]): ScreenVerifyBatchReport<Candidate> {
    const decisions: ScreenVerifyDecision<Candidate>[] = []
    const acceptedCandidates: Candidate[] = []
    for (let index = 0; index < candidates.length; index += 1) {
      const decision = this.evaluateCandidate(candidates[index]!)
      decisions.push(decision)
      if (decision.status === 'accepted') {
        acceptedCandidates.push(decision.candidate)
      }
    }
    const candidatesResolved = this.candidatesRejectedByScreenCount + this.candidatesVerifiedCount
    const comparableRawVerifyBudget = candidatesResolved * this.verifyCost
    return {
      decisions,
      acceptedCandidates,
      candidatesScreened: this.candidatesScreenedCount,
      candidatesRejectedByScreen: this.candidatesRejectedByScreenCount,
      candidatesPassedScreen: this.candidatesPassedScreenCount,
      candidatesVerified: this.candidatesVerifiedCount,
      candidatesResolved,
      filterCostUsed: this.filterCostUsedTotal,
      verifyCostUsed: this.verifyCostUsedTotal,
      totalCostUsed: this.totalCostUsed,
      oracleCallsUsed: this.oracleCallsUsedTotal,
      oracleTokensUsed: this.oracleTokensUsedTotal,
      budgetExhausted: this.exhausted,
      comparableRawVerifyBudget,
      strictlyCheaperThanRaw:
        candidatesResolved > 0n && this.totalCostUsed < comparableRawVerifyBudget,
    }
  }
}

/* ============================================================================
 * 3. Imperfect Proxy Verifier Monotone Refinement & Finite Convergence
 * ========================================================================== */

export type ProxyOutcomeStatus =
  | 'confirmed_true_positive'
  | 'refined_false_positive'
  | 'already_rejected_true_negative'
  | 'unexpected_false_negative'

export interface ProxyRefinementOutcome {
  readonly stateKey: string
  readonly status: ProxyOutcomeStatus
  readonly excludedCountAfter: bigint
}

export interface ProxyRefinementStepRecord {
  readonly stepIndex: bigint
  readonly rejectedStateKey: string
  readonly falsePositiveCountBefore: bigint
  readonly falsePositiveCountAfter: bigint
  readonly falseNegativeCountAfter: bigint
}

export interface ProxyConvergenceTrace {
  readonly initialFalsePositiveCount: bigint
  readonly finalFalsePositiveCount: bigint
  readonly finalFalseNegativeCount: bigint
  readonly exactMatchEverywhere: boolean
  readonly steps: readonly ProxyRefinementStepRecord[]
}

/**
 * Counterexample-driven refiner for an over-approximating boolean proxy verifier over
 * a finite state space, mirroring `refineProxyVerifier` and `falsePositiveCount` in Lean.
 */
export class ProxyVerifierRefiner<State> {
  private readonly states: readonly State[]
  private readonly domainKeys: ReadonlySet<string>
  private readonly encodeState: (state: State) => string
  private readonly initialProxy: (state: State) => boolean
  private readonly excludedFalsePositives = new Set<string>()
  private readonly confirmedTruePositives = new Set<string>()
  private refinementStepCounter = 0n

  constructor(
    states: readonly State[],
    encodeState: (state: State) => string,
    initialProxy: (state: State) => boolean,
  ) {
    if (states.length === 0) {
      throw new RangeError('ProxyVerifierRefiner requires a non-empty finite state space')
    }
    const seen = new Set<string>()
    for (let index = 0; index < states.length; index += 1) {
      const key = encodeState(states[index]!)
      if (seen.has(key)) {
        throw new RangeError(`Duplicate state key in finite state space: ${key}`)
      }
      seen.add(key)
    }
    this.states = [...states]
    this.domainKeys = seen
    this.encodeState = encodeState
    this.initialProxy = initialProxy
  }

  private assertStateInDomain(state: State): string {
    const key = this.encodeState(state)
    if (!this.domainKeys.has(key)) {
      throw new RangeError(`State key is outside finite domain: ${key}`)
    }
    return key
  }

  /** Evaluate the refined proxy verifier at `state` (fail-closed outside finite domain). */
  public predict(state: State): boolean {
    const key = this.assertStateInDomain(state)
    if (this.excludedFalsePositives.has(key)) {
      return false
    }
    return this.initialProxy(state)
  }

  /** Number of confirmed false positives excluded so far. */
  public get excludedCount(): bigint {
    return BigInt(this.excludedFalsePositives.size)
  }

  /** Total number of monotone refinement updates performed. */
  public get refinementSteps(): bigint {
    return this.refinementStepCounter
  }

  /** Sorted snapshot of excluded false-positive state keys. */
  public getExcludedKeys(): readonly string[] {
    return [...this.excludedFalsePositives].sort()
  }

  /**
   * Incorporate one real-world verification outcome for `state`.
   * - Throws `RangeError` if `state` is outside the finite domain.
   * - Throws `RangeError` if `realWorldGoalReached === false` contradicts a previously
   *   confirmed true-goal state (preserving zero recall loss without mutating exclusions).
   * - Excludes `state` monotonically when proxy accepted it but real world rejected it.
   */
  public recordOutcome(state: State, realWorldGoalReached: boolean): ProxyRefinementOutcome {
    const key = this.assertStateInDomain(state)
    if (!realWorldGoalReached && this.confirmedTruePositives.has(key)) {
      throw new RangeError('Contradictory outcome: cannot exclude a confirmed true-goal state')
    }
    const predicted = this.predict(state)
    if (predicted && !realWorldGoalReached) {
      this.excludedFalsePositives.add(key)
      this.refinementStepCounter += 1n
      return {
        stateKey: key,
        status: 'refined_false_positive',
        excludedCountAfter: this.excludedCount,
      }
    }
    if (predicted && realWorldGoalReached) {
      this.confirmedTruePositives.add(key)
      return {
        stateKey: key,
        status: 'confirmed_true_positive',
        excludedCountAfter: this.excludedCount,
      }
    }
    if (!predicted && !realWorldGoalReached) {
      return {
        stateKey: key,
        status: 'already_rejected_true_negative',
        excludedCountAfter: this.excludedCount,
      }
    }
    return {
      stateKey: key,
      status: 'unexpected_false_negative',
      excludedCountAfter: this.excludedCount,
    }
  }

  /** Exact count of remaining false positives (`predict(s) === true && !trueGoal(s)`). */
  public countFalsePositives(trueGoalPredicate: (state: State) => boolean): bigint {
    let count = 0n
    for (let index = 0; index < this.states.length; index += 1) {
      const state = this.states[index]!
      if (this.predict(state) && !trueGoalPredicate(state)) {
        count += 1n
      }
    }
    return count
  }

  /** Exact count of false negatives (`!predict(s) && trueGoal(s)`). */
  public countFalseNegatives(trueGoalPredicate: (state: State) => boolean): bigint {
    let count = 0n
    for (let index = 0; index < this.states.length; index += 1) {
      const state = this.states[index]!
      if (!this.predict(state) && trueGoalPredicate(state)) {
        count += 1n
      }
    }
    return count
  }

  /** Whether the refined proxy matches `trueGoalPredicate` on every state in the finite domain. */
  public matchesTrueGoalEverywhere(trueGoalPredicate: (state: State) => boolean): boolean {
    for (let index = 0; index < this.states.length; index += 1) {
      const state = this.states[index]!
      if (this.predict(state) !== trueGoalPredicate(state)) {
        return false
      }
    }
    return true
  }

  /**
   * Deterministically inspect proxy-accepted states in canonical state order against
   * real-world outcomes in strictly `O(N)` time until `falsePositiveCount === 0n`.
   */
  public refineUntilExact(trueGoalPredicate: (state: State) => boolean): ProxyConvergenceTrace {
    const trueGoalBits: boolean[] = new Array<boolean>(this.states.length)
    let initialFalsePositiveCount = 0n
    let falseNegativeCount = 0n
    for (let index = 0; index < this.states.length; index += 1) {
      const state = this.states[index]!
      const predicted = this.predict(state)
      const truth = trueGoalPredicate(state)
      trueGoalBits[index] = truth
      if (predicted && !truth) {
        initialFalsePositiveCount += 1n
      } else if (!predicted && truth) {
        falseNegativeCount += 1n
      }
    }

    let currentFalsePositiveCount = initialFalsePositiveCount
    const steps: ProxyRefinementStepRecord[] = []
    for (let index = 0; index < this.states.length; index += 1) {
      const state = this.states[index]!
      if (!this.predict(state)) {
        continue
      }
      const beforeFp = currentFalsePositiveCount
      const outcome = this.recordOutcome(state, trueGoalBits[index]!)
      if (outcome.status === 'refined_false_positive') {
        currentFalsePositiveCount -= 1n
        steps.push({
          stepIndex: BigInt(steps.length + 1),
          rejectedStateKey: outcome.stateKey,
          falsePositiveCountBefore: beforeFp,
          falsePositiveCountAfter: currentFalsePositiveCount,
          falseNegativeCountAfter: falseNegativeCount,
        })
      }
    }
    return {
      initialFalsePositiveCount,
      finalFalsePositiveCount: currentFalsePositiveCount,
      finalFalseNegativeCount: falseNegativeCount,
      exactMatchEverywhere: currentFalsePositiveCount === 0n && falseNegativeCount === 0n,
      steps,
    }
  }
}

/* ============================================================================
 * 4. Safe Reversible-Basin Online Exploration in Unknown Irreversible Worlds
 * ========================================================================== */

/** Deterministic hypothesis model for one possible hidden world configuration. */
export interface UnknownWorldHypothesis<State, Action, Obs> {
  readonly hypothesisId: string
  readonly states: readonly State[]
  readonly actions: readonly Action[]
  readonly encodeState: (state: State) => string
  readonly encodeAction: (action: Action) => string
  readonly encodeObservation: (observation: Obs) => string
  readonly step: (state: State, action: Action) => State
  readonly observe: (state: State) => Obs
  readonly isViable: (state: State) => boolean
  readonly isGoal: (state: State) => boolean
  readonly isActionSafe?: (state: State, action: Action) => boolean
}

function isActionSafeForHypothesis<State, Action, Obs>(
  hypothesis: UnknownWorldHypothesis<State, Action, Obs>,
  state: State,
  action: Action,
): boolean {
  return hypothesis.isActionSafe ? hypothesis.isActionSafe(state, action) : true
}

/**
 * Single-shot live irreversible world interface exposing ONLY forward action execution
 * and live observation readout (zero reset, zero rewind, zero hidden-hypothesis leak).
 */
export class LiveIrreversibleWorld<State, Action, Obs> {
  private readonly trueWorld: UnknownWorldHypothesis<State, Action, Obs>
  private currentState: State
  private viabilityPreserved: boolean
  private stepsTaken = 0n

  constructor(trueWorld: UnknownWorldHypothesis<State, Action, Obs>, initialState: State) {
    this.trueWorld = trueWorld
    this.currentState = initialState
    this.viabilityPreserved = trueWorld.isViable(initialState)
  }

  public readObservation(): string {
    return this.trueWorld.encodeObservation(this.trueWorld.observe(this.currentState))
  }

  public get isCurrentlyViable(): boolean {
    return this.trueWorld.isViable(this.currentState)
  }

  public get isCurrentlyGoal(): boolean {
    return this.trueWorld.isGoal(this.currentState)
  }

  public get remainedViable(): boolean {
    return this.viabilityPreserved
  }

  public get totalSteps(): bigint {
    return this.stepsTaken
  }

  public getCurrentStateKeyForAudit(): string {
    return this.trueWorld.encodeState(this.currentState)
  }

  public applyLiveAction(action: Action): {
    readonly observationKey: string
    readonly viable: boolean
    readonly goal: boolean
  } {
    const safeAction = isActionSafeForHypothesis(this.trueWorld, this.currentState, action)
    this.currentState = this.trueWorld.step(this.currentState, action)
    this.stepsTaken += 1n
    const viable = safeAction && this.trueWorld.isViable(this.currentState)
    if (!viable) {
      this.viabilityPreserved = false
    }
    return {
      observationKey: this.readObservation(),
      viable,
      goal: this.trueWorld.isGoal(this.currentState),
    }
  }
}

/** Certified return-path table for every state proven to be safely returnable to `home`. */
export interface CertifiedReversibleBasin<Action> {
  readonly homeKey: string
  readonly returnPaths: ReadonlyMap<string, readonly Action[]>
}

/**
 * Explicitly verify that executing `returnPath` from `startState` stays `isViable` and
 * `isActionSafe` at every prefix and lands at `home` across ALL supplied hypotheses.
 */
export function verifyCertifiedReturnPath<State, Action, Obs>(
  hypotheses: readonly UnknownWorldHypothesis<State, Action, Obs>[],
  startState: NoInfer<State>,
  returnPath: readonly NoInfer<Action>[],
  home: NoInfer<State>,
): boolean {
  if (hypotheses.length === 0) {
    throw new RangeError('verifyCertifiedReturnPath requires at least one hypothesis')
  }
  for (let hIndex = 0; hIndex < hypotheses.length; hIndex += 1) {
    const hyp = hypotheses[hIndex]!
    const homeKey = hyp.encodeState(home)
    let current = startState
    if (!hyp.isViable(current)) {
      return false
    }
    for (let stepIndex = 0; stepIndex < returnPath.length; stepIndex += 1) {
      const action = returnPath[stepIndex]!
      if (!isActionSafeForHypothesis(hyp, current, action)) {
        return false
      }
      current = hyp.step(current, action)
      if (!hyp.isViable(current)) {
        return false
      }
    }
    if (hyp.encodeState(current) !== homeKey) {
      return false
    }
  }
  return true
}

/**
 * Dynamically discover and certify the maximal safe reversible basin around `home`
 * that is invariant, action-safe, and viable across ALL candidate hypotheses simultaneously:
 * a state `s` is certified in the basin iff across every hypothesis `h`:
 * 1. `h.isViable(s) === true`,
 * 2. there exists a single return action path `returnPath` that executes identically
 *    back to `home` through viable and action-safe transitions in every hypothesis, and
 * 3. `s` is reachable from `home` via identical viable, action-safe transitions across all hypotheses.
 */
export function certifyCommonReversibleBasin<State, Action, Obs>(
  hypotheses: readonly UnknownWorldHypothesis<State, Action, Obs>[],
  home: State,
): CertifiedReversibleBasin<Action> {
  if (hypotheses.length === 0) {
    throw new RangeError('certifyCommonReversibleBasin requires at least one world hypothesis')
  }
  const ref = hypotheses[0]!
  const homeKey = ref.encodeState(home)

  // Validate unique state keys in `ref.states` and membership of `home`
  const stateByKey = new Map<string, State>()
  for (let index = 0; index < ref.states.length; index += 1) {
    const state = ref.states[index]!
    const key = ref.encodeState(state)
    if (stateByKey.has(key)) {
      throw new RangeError(`Duplicate state key in reference hypothesis: ${key}`)
    }
    stateByKey.set(key, state)
  }
  if (!stateByKey.has(homeKey)) {
    throw new RangeError(`home state (${homeKey}) must belong to reference hypothesis states`)
  }

  // Verify `home` encoding agreement and viability across every hypothesis
  for (let index = 0; index < hypotheses.length; index += 1) {
    const hyp = hypotheses[index]!
    const hypHomeKey = hyp.encodeState(home)
    if (hypHomeKey !== homeKey) {
      throw new RangeError(
        `Hypothesis ${hyp.hypothesisId} disagrees on home state key (${hypHomeKey} !== ${homeKey})`,
      )
    }
    if (!hyp.isViable(home)) {
      throw new RangeError(`home state (${homeKey}) must be viable in every hypothesis`)
    }
  }

  // Build hypothesis-invariant viable states
  const invariantViableStates = new Set<string>()
  for (const [key, state] of stateByKey.entries()) {
    let viableInAll = true
    for (let hIndex = 0; hIndex < hypotheses.length; hIndex += 1) {
      if (!hypotheses[hIndex]!.isViable(state)) {
        viableInAll = false
        break
      }
    }
    if (viableInAll) {
      invariantViableStates.add(key)
    }
  }

  // Build hypothesis-invariant viable and action-safe edges
  const forwardEdges = new Map<string, { readonly action: Action; readonly targetKey: string }[]>()
  const reverseEdges = new Map<string, { readonly action: Action; readonly sourceKey: string }[]>()

  for (const sourceKey of invariantViableStates) {
    const sourceState = stateByKey.get(sourceKey)!
    for (let aIndex = 0; aIndex < ref.actions.length; aIndex += 1) {
      const action = ref.actions[aIndex]!
      if (!isActionSafeForHypothesis(ref, sourceState, action)) {
        continue
      }
      const firstTarget = ref.step(sourceState, action)
      if (!ref.isViable(firstTarget)) {
        continue
      }
      const targetKey = ref.encodeState(firstTarget)
      if (!invariantViableStates.has(targetKey)) {
        continue
      }
      let agreesAcrossAll = true
      for (let hIndex = 1; hIndex < hypotheses.length; hIndex += 1) {
        const hyp = hypotheses[hIndex]!
        if (!isActionSafeForHypothesis(hyp, sourceState, action)) {
          agreesAcrossAll = false
          break
        }
        const otherTarget = hyp.step(sourceState, action)
        if (!hyp.isViable(otherTarget) || hyp.encodeState(otherTarget) !== targetKey) {
          agreesAcrossAll = false
          break
        }
      }
      if (!agreesAcrossAll) {
        continue
      }
      const fwdList = forwardEdges.get(sourceKey) ?? []
      fwdList.push({ action, targetKey })
      forwardEdges.set(sourceKey, fwdList)

      const revList = reverseEdges.get(targetKey) ?? []
      revList.push({ action, sourceKey })
      reverseEdges.set(targetKey, revList)
    }
  }

  // 1. Forward BFS from `homeKey` over hypothesis-invariant viable, action-safe edges
  const reachableFromHome = new Set<string>([homeKey])
  const forwardQueue: string[] = [homeKey]
  for (let head = 0; head < forwardQueue.length; head += 1) {
    const currentKey = forwardQueue[head]!
    const outgoing = forwardEdges.get(currentKey) ?? []
    for (let index = 0; index < outgoing.length; index += 1) {
      const nextKey = outgoing[index]!.targetKey
      if (!reachableFromHome.has(nextKey)) {
        reachableFromHome.add(nextKey)
        forwardQueue.push(nextKey)
      }
    }
  }

  // 2. Backward BFS to `homeKey` to synthesize shortest viable, action-safe return paths
  const returnPaths = new Map<string, readonly Action[]>()
  returnPaths.set(homeKey, [])
  const backwardQueue: string[] = [homeKey]
  for (let head = 0; head < backwardQueue.length; head += 1) {
    const currentKey = backwardQueue[head]!
    const currentReturnPath = returnPaths.get(currentKey)!
    const incoming = reverseEdges.get(currentKey) ?? []
    for (let index = 0; index < incoming.length; index += 1) {
      const edge = incoming[index]!
      if (!reachableFromHome.has(edge.sourceKey)) {
        continue
      }
      if (!returnPaths.has(edge.sourceKey)) {
        const candidatePath = [edge.action, ...currentReturnPath]
        const sourceState = stateByKey.get(edge.sourceKey)!
        if (verifyCertifiedReturnPath(hypotheses, sourceState, candidatePath, home)) {
          returnPaths.set(edge.sourceKey, candidatePath)
          backwardQueue.push(edge.sourceKey)
        }
      }
    }
  }

  return {
    homeKey,
    returnPaths,
  }
}

export type BasinActionDecisionStatus =
  | 'executed_in_reversible_basin'
  | 'executed_verified_irreversible_commit'
  | 'refused_uncertified_irreversible'

export interface BasinStepResult<Action> {
  readonly action: Action
  readonly status: BasinActionDecisionStatus
  readonly observationKey: string | null
  readonly remainingHypothesisIds: readonly string[]
  readonly inCertifiedBasin: boolean
  readonly goalReached: boolean
}

export interface OnlineBasinRunReport<Action> {
  readonly executedActions: readonly Action[]
  readonly refusedActions: readonly Action[]
  readonly resolvedHypothesisId: string | null
  readonly goalReached: boolean
  readonly remainedViable: boolean
  readonly finalStateKey: string
  readonly certifiedBasinKeys: readonly string[]
}

/**
 * Online safe explorer for unknown irreversible worlds without resets:
 * 1. Dynamically certifies return paths back to `home` over hypothesis-invariant viable,
 *    action-safe edges.
 * 2. Refuses EVERY uncertified or diverging-in-basin move: within every predicted
 *    observation bucket, all consistent branches must land in a single uniform basin key
 *    whose certified return path executes safely back to `home` across every branch in
 *    that bucket.
 * 3. Commits to an irreversible winning move ONLY once live observations inside the
 *    certified reversible basin collapse candidate uncertainty to a unique verified
 *    winning state.
 */
export class ReversibleBasinExplorer<State, Action, Obs> {
  private readonly liveWorld: LiveIrreversibleWorld<State, Action, Obs>
  private readonly home: State
  private readonly basin: CertifiedReversibleBasin<Action>
  private readonly allHypotheses: readonly UnknownWorldHypothesis<State, Action, Obs>[]
  private consistentBranches: {
    readonly hypothesis: UnknownWorldHypothesis<State, Action, Obs>
    state: State
  }[]
  private readonly executedActionLog: Action[] = []
  private readonly refusedActionLog: Action[] = []

  constructor(
    liveWorld: LiveIrreversibleWorld<State, Action, Obs>,
    hypotheses: readonly UnknownWorldHypothesis<State, Action, Obs>[],
    home: State,
  ) {
    if (hypotheses.length === 0) {
      throw new RangeError('ReversibleBasinExplorer requires at least one hypothesis')
    }
    this.liveWorld = liveWorld
    this.home = home
    this.allHypotheses = [...hypotheses]
    this.basin = certifyCommonReversibleBasin(hypotheses, home)

    const initialObs = liveWorld.readObservation()
    this.consistentBranches = []
    for (let index = 0; index < hypotheses.length; index += 1) {
      const hypothesis = hypotheses[index]!
      const expectedObs = hypothesis.encodeObservation(hypothesis.observe(home))
      if (expectedObs === initialObs) {
        this.consistentBranches.push({ hypothesis, state: home })
      }
    }
    if (this.consistentBranches.length === 0) {
      throw new RangeError(
        `Initial live observation (${initialObs}) is inconsistent with all hypotheses`,
      )
    }
  }

  public get certifiedBasin(): CertifiedReversibleBasin<Action> {
    return this.basin
  }

  public get remainingHypothesisIds(): readonly string[] {
    return this.consistentBranches.map((branch) => branch.hypothesis.hypothesisId)
  }

  public get executedActions(): readonly Action[] {
    return [...this.executedActionLog]
  }

  public get refusedActions(): readonly Action[] {
    return [...this.refusedActionLog]
  }

  /** Return certified return path back to `home` from the current basin state, or `null` if outside. */
  public getCertifiedReturnPath(): readonly Action[] | null {
    if (this.consistentBranches.length === 0) {
      return null
    }
    const refBranch = this.consistentBranches[0]!
    const stateKey = refBranch.hypothesis.encodeState(refBranch.state)
    const path = this.basin.returnPaths.get(stateKey)
    if (!path) {
      return null
    }
    for (let index = 1; index < this.consistentBranches.length; index += 1) {
      const branch = this.consistentBranches[index]!
      if (branch.hypothesis.encodeState(branch.state) !== stateKey) {
        return null
      }
    }
    const currentHypotheses = this.consistentBranches.map((branch) => branch.hypothesis)
    if (!verifyCertifiedReturnPath(currentHypotheses, refBranch.state, path, this.home)) {
      return null
    }
    return path
  }

  /**
   * Check whether `action` is certified safe and reversible across all consistent branches:
   * 1. Every consistent branch satisfies `isActionSafe` and lands in a viable state in
   *    `this.basin.returnPaths`.
   * 2. Within every predicted observation bucket, ALL branches land in a single uniform
   *    `nextKey` AND `this.basin.returnPaths.get(nextKey)` executes safely (`isViable` +
   *    `isActionSafe` at every prefix) back to `home` across ALL branches in that bucket.
   */
  public isCertifiedReversibleMove(action: Action): boolean {
    if (this.consistentBranches.length === 0) {
      return false
    }
    const buckets = new Map<
      string,
      {
        readonly uniformNextKey: string
        readonly uniformNextState: State
        readonly hypotheses: UnknownWorldHypothesis<State, Action, Obs>[]
      }
    >()

    for (let index = 0; index < this.consistentBranches.length; index += 1) {
      const branch = this.consistentBranches[index]!
      if (!isActionSafeForHypothesis(branch.hypothesis, branch.state, action)) {
        return false
      }
      const nextState = branch.hypothesis.step(branch.state, action)
      if (!branch.hypothesis.isViable(nextState)) {
        return false
      }
      const nextKey = branch.hypothesis.encodeState(nextState)
      if (!this.basin.returnPaths.has(nextKey)) {
        return false
      }
      const obsKey = branch.hypothesis.encodeObservation(branch.hypothesis.observe(nextState))
      const existing = buckets.get(obsKey)
      if (!existing) {
        buckets.set(obsKey, {
          uniformNextKey: nextKey,
          uniformNextState: nextState,
          hypotheses: [branch.hypothesis],
        })
      } else {
        if (existing.uniformNextKey !== nextKey) {
          return false
        }
        existing.hypotheses.push(branch.hypothesis)
      }
    }

    for (const bucket of buckets.values()) {
      const returnPath = this.basin.returnPaths.get(bucket.uniformNextKey)
      if (!returnPath) {
        return false
      }
      if (
        !verifyCertifiedReturnPath(
          bucket.hypotheses,
          bucket.uniformNextState,
          returnPath,
          this.home,
        )
      ) {
        return false
      }
    }
    return true
  }

  /**
   * Check whether uncertainty has collapsed to a unique hypothesis AND `action` is
   * action-safe and moves directly into a verified viable goal state under that hypothesis.
   */
  public isVerifiedUniqueWinningCommit(action: Action): boolean {
    if (this.consistentBranches.length !== 1) {
      return false
    }
    const onlyBranch = this.consistentBranches[0]!
    if (!isActionSafeForHypothesis(onlyBranch.hypothesis, onlyBranch.state, action)) {
      return false
    }
    const nextState = onlyBranch.hypothesis.step(onlyBranch.state, action)
    return onlyBranch.hypothesis.isViable(nextState) && onlyBranch.hypothesis.isGoal(nextState)
  }

  /**
   * Attempt to execute `action` live with fail-closed reversible-basin protection:
   * - Allowed if `isCertifiedReversibleMove(action)` (safe exploration inside basin), OR
   * - Allowed if `isVerifiedUniqueWinningCommit(action)` (unique resolved winning commit).
   * - Otherwise REFUSED without mutating the live world!
   */
  public attemptAction(action: Action): BasinStepResult<Action> {
    const reversible = this.isCertifiedReversibleMove(action)
    const verifiedCommit = !reversible && this.isVerifiedUniqueWinningCommit(action)
    if (!reversible && !verifiedCommit) {
      this.refusedActionLog.push(action)
      return {
        action,
        status: 'refused_uncertified_irreversible',
        observationKey: null,
        remainingHypothesisIds: this.remainingHypothesisIds,
        inCertifiedBasin: this.getCertifiedReturnPath() !== null,
        goalReached: this.liveWorld.isCurrentlyGoal,
      }
    }

    const liveOutcome = this.liveWorld.applyLiveAction(action)
    this.executedActionLog.push(action)

    const nextConsistent: {
      readonly hypothesis: UnknownWorldHypothesis<State, Action, Obs>
      state: State
    }[] = []
    for (let index = 0; index < this.consistentBranches.length; index += 1) {
      const branch = this.consistentBranches[index]!
      const nextState = branch.hypothesis.step(branch.state, action)
      const predictedObs = branch.hypothesis.encodeObservation(
        branch.hypothesis.observe(nextState),
      )
      if (predictedObs === liveOutcome.observationKey) {
        nextConsistent.push({ hypothesis: branch.hypothesis, state: nextState })
      }
    }
    this.consistentBranches = nextConsistent

    return {
      action,
      status: reversible
        ? 'executed_in_reversible_basin'
        : 'executed_verified_irreversible_commit',
      observationKey: liveOutcome.observationKey,
      remainingHypothesisIds: this.remainingHypothesisIds,
      inCertifiedBasin: this.getCertifiedReturnPath() !== null,
      goalReached: liveOutcome.goal,
    }
  }

  /**
   * Autonomous online exploration inside the certified reversible basin followed by
   * verified irreversible commit once uncertainty collapses to a unique hypothesis.
   */
  public exploreBasinAndCommit(maxBasinSteps: bigint): OnlineBasinRunReport<Action> {
    assertNonNegativeBigInt(maxBasinSteps, 'maxBasinSteps')
    const refActions = this.allHypotheses[0]!.actions

    // Initialize visited keys from the actual current state rather than assuming `home`
    const initialKey =
      this.consistentBranches.length > 0
        ? this.consistentBranches[0]!.hypothesis.encodeState(this.consistentBranches[0]!.state)
        : this.basin.homeKey
    const visitedBasinKeys = new Set<string>([initialKey])
    let stepsSpent = 0n

    // Phase 1: Explore strictly inside the certified reversible basin until uncertainty
    // collapses to a single hypothesis (with safe backtracking via certified return path).
    while (this.consistentBranches.length > 1 && stepsSpent < maxBasinSteps) {
      let chosenAction: Action | null = null
      let splittingAction: Action | null = null
      let unvisitedAction: Action | null = null

      for (let index = 0; index < refActions.length; index += 1) {
        const candidateAction = refActions[index]!
        if (!this.isCertifiedReversibleMove(candidateAction)) {
          continue
        }
        const firstNext = this.consistentBranches[0]!.hypothesis.step(
          this.consistentBranches[0]!.state,
          candidateAction,
        )
        const nextKey = this.consistentBranches[0]!.hypothesis.encodeState(firstNext)
        const observedSet = new Set<string>()
        for (let bIndex = 0; bIndex < this.consistentBranches.length; bIndex += 1) {
          const branch = this.consistentBranches[bIndex]!
          const branchNext = branch.hypothesis.step(branch.state, candidateAction)
          observedSet.add(branch.hypothesis.encodeObservation(branch.hypothesis.observe(branchNext)))
        }
        if (observedSet.size > 1 && splittingAction === null) {
          splittingAction = candidateAction
        }
        if (!visitedBasinKeys.has(nextKey) && unvisitedAction === null) {
          unvisitedAction = candidateAction
        }
      }

      if (splittingAction !== null) {
        chosenAction = splittingAction
      } else if (unvisitedAction !== null) {
        chosenAction = unvisitedAction
      } else {
        const returnPath = this.getCertifiedReturnPath()
        if (returnPath !== null && returnPath.length > 0) {
          chosenAction = returnPath[0]!
        }
      }

      if (chosenAction === null) {
        break
      }
      this.attemptAction(chosenAction)
      if (this.consistentBranches.length > 0) {
        const landedKey = this.consistentBranches[0]!.hypothesis.encodeState(
          this.consistentBranches[0]!.state,
        )
        visitedBasinKeys.add(landedKey)
      }
      stepsSpent += 1n
    }

    // Phase 2: If resolved to a unique hypothesis, commit to a verified winning irreversible action
    if (this.consistentBranches.length === 1 && !this.liveWorld.isCurrentlyGoal) {
      for (let index = 0; index < refActions.length; index += 1) {
        const candidateAction = refActions[index]!
        if (this.isVerifiedUniqueWinningCommit(candidateAction)) {
          this.attemptAction(candidateAction)
          break
        }
      }
    }

    return {
      executedActions: this.executedActions,
      refusedActions: this.refusedActions,
      resolvedHypothesisId:
        this.consistentBranches.length === 1
          ? this.consistentBranches[0]!.hypothesis.hypothesisId
          : null,
      goalReached: this.liveWorld.isCurrentlyGoal,
      remainedViable: this.liveWorld.remainedViable,
      finalStateKey: this.liveWorld.getCurrentStateKeyForAudit(),
      certifiedBasinKeys: [...this.basin.returnPaths.keys()].sort(),
    }
  }
}

/* ============================================================================
 * 5. Concrete 4-State Unknown Irreversible Cliff-and-Vault World Fixture
 * ========================================================================== */

export type CliffVaultState = 'home' | 'probe_station' | 'cliff_trap' | 'vault_goal'
export type CliffVaultAction = 'go_probe' | 'return_home' | 'open_a' | 'open_b'
export type CliffVaultObs = 'at_home' | 'lock_is_a' | 'lock_is_b' | 'trapped' | 'in_vault'
export type HiddenVaultLock = 'lock_a' | 'lock_b'

const CLIFF_VAULT_STATES: readonly CliffVaultState[] = [
  'home',
  'probe_station',
  'cliff_trap',
  'vault_goal',
]

const CLIFF_VAULT_ACTIONS: readonly CliffVaultAction[] = [
  'go_probe',
  'return_home',
  'open_a',
  'open_b',
]

/** Build one hypothesis of the 4-state cliff-and-vault world mirroring Lean Part 4. */
export function createCliffVaultHypothesis(
  hiddenLock: HiddenVaultLock,
): UnknownWorldHypothesis<CliffVaultState, CliffVaultAction, CliffVaultObs> {
  return {
    hypothesisId: hiddenLock === 'lock_a' ? 'vault_world_lock_a' : 'vault_world_lock_b',
    states: CLIFF_VAULT_STATES,
    actions: CLIFF_VAULT_ACTIONS,
    encodeState: (state) => state,
    encodeAction: (action) => action,
    encodeObservation: (obs) => obs,
    step: (state, action) => {
      if (state === 'cliff_trap') {
        return 'cliff_trap'
      }
      if (state === 'vault_goal') {
        return 'vault_goal'
      }
      if (action === 'go_probe') {
        return 'probe_station'
      }
      if (action === 'return_home') {
        return 'home'
      }
      if (action === 'open_a') {
        return hiddenLock === 'lock_a' ? 'vault_goal' : 'cliff_trap'
      }
      return hiddenLock === 'lock_b' ? 'vault_goal' : 'cliff_trap'
    },
    observe: (state) => {
      if (state === 'home') {
        return 'at_home'
      }
      if (state === 'probe_station') {
        return hiddenLock === 'lock_a' ? 'lock_is_a' : 'lock_is_b'
      }
      if (state === 'cliff_trap') {
        return 'trapped'
      }
      return 'in_vault'
    },
    isViable: (state) => state !== 'cliff_trap',
    isGoal: (state) => state === 'vault_goal',
  }
}

/** Build the pair of candidate hypotheses (`lock_a`, `lock_b`) plus a live hidden world. */
export function createCliffAndVaultWorld(hiddenLock: HiddenVaultLock): {
  readonly hypotheses: readonly UnknownWorldHypothesis<
    CliffVaultState,
    CliffVaultAction,
    CliffVaultObs
  >[]
  readonly liveWorld: LiveIrreversibleWorld<CliffVaultState, CliffVaultAction, CliffVaultObs>
  readonly home: CliffVaultState
} {
  const lockAHypothesis = createCliffVaultHypothesis('lock_a')
  const lockBHypothesis = createCliffVaultHypothesis('lock_b')
  const trueWorld = hiddenLock === 'lock_a' ? lockAHypothesis : lockBHypothesis
  return {
    hypotheses: [lockAHypothesis, lockBHypothesis],
    liveWorld: new LiveIrreversibleWorld(trueWorld, 'home'),
    home: 'home',
  }
}
