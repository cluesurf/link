/**
 * Strictly discrete, 100% deterministic (zero PRNG, zero floating-point)
 * exact integer formalization of Organizational Scaling:
 * - Competence vs coordination scaling exponent `gamma` (expressed in
 *   exact basis points where `10000n` equals `1`)
 * - Mosaic Intelligence specialist ensembles vs monolithic uniform models
 * - Exact `gamma = 1` (`10000n` bps) supercooperation Herfindahl-Hirschman
 *   Index (HHI) phase transition
 * - Reorganization wage reversal (rigid substitution vs complementary
 *   orchestration)
 */

export const BASIS_SCALE = 10000n

export interface ExactRational {
  readonly numerator: bigint
  readonly denominator: bigint
}

export interface OrganizationModelParameters {
  readonly agentCount: bigint
  /** Agent competence in basis points (`10000n` = 1). */
  readonly competenceBps: bigint
  /** Coordination scaling exponent `gamma` in basis points (`10000n` = 1). */
  readonly coordinationGammaBps: bigint
  /** Pairwise coordination overhead rate in basis points (`10000n` = 1). */
  readonly coordinationOverheadBps: bigint
  /** Specialist diversity boost in basis points (`10000n` = 1). */
  readonly specializationDiversityBps: bigint
  /** Human baseline skill in basis points (`10000n` = 1). */
  readonly humanBaselineSkillBps: bigint
}

export interface OrganizationOutput {
  readonly monolithicBps: bigint
  readonly mosaicBps: bigint
}

export interface OrganizationScalingOutcome {
  readonly monolithicOutputBps: bigint
  readonly mosaicOutputBps: bigint
  readonly mosaicDominates: boolean
  readonly supercooperationRegime: boolean
  readonly equilibriumHerfindahl: ExactRational
  readonly equilibriumHerfindahlBps: bigint
  readonly optimalTeamSize: bigint
  readonly reorganizationWageDeltaBps: bigint
  readonly wageReversalOccurred: boolean
}

function greatestCommonDivisor(left: bigint, right: bigint): bigint {
  let a = left < 0n ? -left : left
  let b = right < 0n ? -right : right
  while (b !== 0n) {
    const remainder = a % b
    a = b
    b = remainder
  }
  return a === 0n ? 1n : a
}

export function reduceRational(
  numerator: bigint,
  denominator: bigint,
): ExactRational {
  if (denominator === 0n) {
    return { numerator: 0n, denominator: 1n }
  }
  const sign = denominator < 0n ? -1n : 1n
  const num = numerator * sign
  const den = denominator * sign
  const divisor = greatestCommonDivisor(num, den)
  return {
    numerator: num / divisor,
    denominator: den / divisor,
  }
}

/**
 * Exact discrete monotone coordination multiplier `S(N, gammaBps)` in
 * basis points (`10000n` = 1):
 * - For `gamma == 1` (`10000n`): linear scaling `N * BASIS_SCALE`
 * - For `gamma < 1`: sublinear scaling `N * BASIS_SCALE - deficit * N * (N - 1) / 4`
 *   floored at `BASIS_SCALE`
 * - For `gamma > 1`: superlinear scaling `N * BASIS_SCALE + surplus * N * (N - 1) / 2`
 */
export function discreteScaleMultiplierBps(
  agentCount: bigint,
  coordinationGammaBps: bigint,
): bigint {
  const n = agentCount < 1n ? 1n : agentCount
  const linear = n * BASIS_SCALE
  const pairs = (n * (n - 1n)) / 2n
  if (coordinationGammaBps >= BASIS_SCALE) {
    const surplus = coordinationGammaBps - BASIS_SCALE
    return linear + (surplus * pairs * 2n) / 1n
  }
  const deficit = BASIS_SCALE - coordinationGammaBps
  const reduction = (deficit * pairs) / 2n
  const scaled = linear - reduction
  return scaled < BASIS_SCALE ? BASIS_SCALE : scaled
}

/**
 * Evaluates exact discrete organizational output in basis points:
 *
 *   Y_mono(N)   = C * S(N, gamma) / 10000 - kappa * N * (N - 1) / 2
 *   Y_mosaic(N) = C * (10000 + delta * (N - 1) / N) * S(N, gamma) / 10000^2
 *                 - kappa * N * (N - 1) / 2
 */
export function evaluateOrganizationOutput(
  agentCount: bigint,
  competenceBps: bigint,
  coordinationGammaBps: bigint,
  coordinationOverheadBps: bigint,
  specializationDiversityBps: bigint,
): OrganizationOutput {
  const n = agentCount < 1n ? 1n : agentCount
  const scaleBps = discreteScaleMultiplierBps(n, coordinationGammaBps)
  const congestionBps = (coordinationOverheadBps * n * (n - 1n)) / 2n
  const baseProduct = (competenceBps * scaleBps) / BASIS_SCALE
  const monolithicBps = baseProduct - congestionBps
  const diversityFactorBps =
    BASIS_SCALE + (specializationDiversityBps * (n - 1n)) / n
  const mosaicProduct = (baseProduct * diversityFactorBps) / BASIS_SCALE
  const mosaicBps = mosaicProduct - congestionBps
  return { monolithicBps, mosaicBps }
}

/**
 * Computes the exact rational Herfindahl-Hirschman Index `sum(w_i^2) / (sum(w_i))^2`
 * from non-negative integer coalition weights (zero floating-point error).
 */
export function computeHerfindahlIndex(
  weights: readonly bigint[],
): ExactRational {
  let total = 0n
  let sumSquares = 0n
  for (const rawWeight of weights) {
    const w = rawWeight > 0n ? rawWeight : 0n
    total += w
    sumSquares += w * w
  }
  if (total === 0n) {
    return { numerator: 0n, denominator: 1n }
  }
  return reduceRational(sumSquares, total * total)
}

/**
 * Evaluates the full discrete organizational scaling regime across team
 * sizes `1..maximumTeamSize` and computes exact Mosaic dominance, the
 * `gamma > 1` supercooperation HHI phase transition, and workflow
 * reorganization wage reversal.
 */
export function analyzeOrganizationalScaling(
  parameters: OrganizationModelParameters,
  maximumTeamSize = 32n,
): OrganizationScalingOutcome {
  const current = evaluateOrganizationOutput(
    parameters.agentCount,
    parameters.competenceBps,
    parameters.coordinationGammaBps,
    parameters.coordinationOverheadBps,
    parameters.specializationDiversityBps,
  )

  const upperN = maximumTeamSize < 1n ? 1n : maximumTeamSize
  let bestTeamSize = 1n
  let bestMosaicBps = evaluateOrganizationOutput(
    1n,
    parameters.competenceBps,
    parameters.coordinationGammaBps,
    parameters.coordinationOverheadBps,
    parameters.specializationDiversityBps,
  ).mosaicBps

  for (let n = 2n; n <= upperN; n += 1n) {
    const candidate = evaluateOrganizationOutput(
      n,
      parameters.competenceBps,
      parameters.coordinationGammaBps,
      parameters.coordinationOverheadBps,
      parameters.specializationDiversityBps,
    )
    if (candidate.mosaicBps > bestMosaicBps) {
      bestMosaicBps = candidate.mosaicBps
      bestTeamSize = n
    }
  }

  const supercooperationRegime = parameters.coordinationGammaBps > BASIS_SCALE
  const coalitionWeights: bigint[] = []
  const coalitionCount = 8n
  if (supercooperationRegime) {
    const excess = parameters.coordinationGammaBps - BASIS_SCALE
    // Leading coalition captures superlinear compounding factor while trailing
    // coalitions decay geometrically by exact integer power of 4.
    const leaderBoost = 64n + (excess * 32n) / BASIS_SCALE
    coalitionWeights.push(leaderBoost * 16n)
    let trailing = 32n
    for (let i = 1n; i < coalitionCount; i += 1n) {
      coalitionWeights.push(trailing > 1n ? trailing : 1n)
      trailing = trailing / 4n
    }
  } else {
    // Sublinear dispersion: balanced integer weights across 8 firms.
    for (let i = 0n; i < coalitionCount; i += 1n) {
      coalitionWeights.push(100n - i * 4n)
    }
  }

  const equilibriumHerfindahl = computeHerfindahlIndex(coalitionWeights)
  const equilibriumHerfindahlBps =
    (equilibriumHerfindahl.numerator * BASIS_SCALE) /
    equilibriumHerfindahl.denominator

  // Reorganization wage effect (exact basis points):
  // - Rigid substitution: higher competence displaces 35% of baseline skill.
  // - Reorganized complementary orchestration: human marginal product scales
  //   with `(competence * gamma * (4500 + diversity)) / 10000^2`.
  const rigidSubstitutionWageBps =
    parameters.humanBaselineSkillBps - (3500n * parameters.competenceBps) / BASIS_SCALE
  const complementaryGainBps =
    (parameters.competenceBps *
      parameters.coordinationGammaBps *
      (4500n + parameters.specializationDiversityBps)) /
    (BASIS_SCALE * BASIS_SCALE)
  const reorganizedComplementWageBps =
    parameters.humanBaselineSkillBps + complementaryGainBps
  const reorganizationWageDeltaBps =
    reorganizedComplementWageBps - rigidSubstitutionWageBps

  return {
    monolithicOutputBps: current.monolithicBps,
    mosaicOutputBps: current.mosaicBps,
    mosaicDominates: current.mosaicBps > current.monolithicBps,
    supercooperationRegime,
    equilibriumHerfindahl,
    equilibriumHerfindahlBps,
    optimalTeamSize: bestTeamSize,
    reorganizationWageDeltaBps,
    wageReversalOccurred:
      rigidSubstitutionWageBps < parameters.humanBaselineSkillBps &&
      reorganizedComplementWageBps > parameters.humanBaselineSkillBps,
  }
}
