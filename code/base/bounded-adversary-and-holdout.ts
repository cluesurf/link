/**
 * Resource-Bounded Strategic Multi-Agent Escape and Procedural Holdout
 * Generator-Inversion Security (Link Theory - Theorem 39, Open Problem 10)
 *
 * Pure-discrete, 100% deterministic implementation mirroring
 * `code/proof/Link/BoundedAdversaryAndHoldoutSecurity.lean`:
 *
 * 1. Exact Binary De Bruijn Cycle Synthesis (`generateBinaryDeBruijnCycle`, orders 1..6):
 *    - Fredricksen-Kessler-Maiorana Lyndon concatenation producing period `2^order` cycles
 *      matching Lean's `deBruijn1Cycle` (order 2, period 4) and `deBruijn2Cycle` (order 3, period 8)
 *      bit-for-bit, plus full cyclic-window bijection verification.
 * 2. Exhaustive Bounded-History Opponent Evaluation (`w = 1, 2, 3`):
 *    - Evaluates periodic deterministic strategies against ALL `2^(2^w)` truth-table opponents
 *      (`4`, `16`, and `256` functions respectively), proving exact `0` cumulative regret (`50%`
 *      Nash win rate) over every complete period of a `B(2, w + 1)` de Bruijn schedule.
 * 3. Sharp Capacity-Asymmetry Converse:
 *    - Constructs the exact `order`-window best-response mismatch adversary against any binary
 *      de Bruijn cycle of order `order`, restoring `0` wins and exact `-T` cumulative payoff.
 * 4. Finite-State Pigeonhole Collision & Multi-Agent Co-Adaptation Separation:
 *    - Constructive pigeonhole collision finder for any `M`-state finite-state opponent
 *      (`0 <= i < j <= M`), autonomous periodicity verification, and the finite-memory
 *      `coAdaptiveMetaAgent` achieving strictly positive linear payoff `>= T - 6` against every
 *      `1`-history opponent from observations alone.
 * 5. Procedural Holdout Generator-Inversion Security Bound & Small-Seed Converse (Open Problem 10):
 *    - Exact `bigint` Blum-Hardt 1-bit Ladder transcript simulator and integer entropy bound
 *      `2^keyBits > (T + 1)^K * inversionBudget`, exhaustive small-instance fiber witness verifier,
 *      and constructive `invertSmallSeedGenerator` attack recovering `k*` inside budget
 *      `2^keyBits <= inversionBudget` (`100%` on compromised `k*`, `0%` on fresh `kFresh != k*`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external imports.
 */

/* ============================================================================
 * 1. Core Discrete Arithmetic & Fail-Closed Validation Helpers
 * ========================================================================== */

const MAXIMUM_DE_BRUIJN_ORDER = 6
const MAXIMUM_EXHAUSTIVE_WINDOW = 3
const MAXIMUM_SMALL_KEY_ENUMERATION_BITS = 12

function assertSafeIntegerRange(
  value: number,
  lowerBound: number,
  upperBound: number,
  label: string,
): void {
  if (
    typeof value !== 'number' ||
    !Number.isSafeInteger(value) ||
    Object.is(value, -0) ||
    value < lowerBound ||
    value > upperBound
  ) {
    throw new RangeError(
      `${label} must be a safe integer in [${lowerBound}, ${upperBound}] (got ${String(value)})`,
    )
  }
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 0n) {
    throw new RangeError(`${label} must be a non-negative bigint (got ${String(value)})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 1n) {
    throw new RangeError(`${label} must be a bigint >= 1 (got ${String(value)})`)
  }
}

/**
 * Exact integer exponentiation `base ^ exponent` over `bigint` via binary squaring.
 */
export function exactPowBigInt(base: bigint, exponent: bigint): bigint {
  assertNonNegativeBigInt(base, 'base')
  assertNonNegativeBigInt(exponent, 'exponent')
  let result = 1n
  let currentBase = base
  let remaining = exponent
  while (remaining > 0n) {
    if ((remaining & 1n) === 1n) {
      result *= currentBase
    }
    remaining >>= 1n
    if (remaining > 0n) {
      currentBase *= currentBase
    }
  }
  return result
}

/**
 * Exact smallest integer `k >= 0` such that `2^k > threshold` (zero floating-point logarithms).
 */
export function smallestPowerOfTwoStrictlyAbove(threshold: bigint): bigint {
  assertNonNegativeBigInt(threshold, 'threshold')
  let bits = 0n
  let power = 1n
  while (power <= threshold) {
    bits += 1n
    power <<= 1n
  }
  return bits
}

/* ============================================================================
 * 2. Exact Binary De Bruijn Cycle Synthesis & Window Verification
 * ========================================================================== */

export interface DeBruijnCycleVerification {
  readonly order: number
  readonly period: number
  readonly expectedPeriod: number
  readonly validLength: boolean
  readonly allWindowsUnique: boolean
  readonly balancedBitCounts: boolean
  readonly falseCount: number
  readonly trueCount: number
  readonly valid: boolean
}

/**
 * Generate the canonical lexicographically least binary De Bruijn cycle `B(2, order)`
 * of period `2^order` for `order` in `1..6` using the exact discrete FKM Lyndon-word
 * concatenation algorithm.
 *
 * Matches Lean's `deBruijn1Cycle = [false, false, true, true]` at `order = 2` and
 * `deBruijn2Cycle = [false, false, false, true, false, true, true, true]` at `order = 3`.
 */
export function generateBinaryDeBruijnCycle(order: number): readonly boolean[] {
  assertSafeIntegerRange(order, 1, MAXIMUM_DE_BRUIJN_ORDER, 'order')
  const scratch: number[] = new Array<number>(2 * order).fill(0)
  const sequence: boolean[] = []

  const recurse = (depth: number, period: number): void => {
    if (depth > order) {
      if (order % period === 0) {
        for (let index = 1; index <= period; index += 1) {
          sequence.push(scratch[index]! === 1)
        }
      }
      return
    }
    scratch[depth] = scratch[depth - period]!
    recurse(depth + 1, period)
    for (let symbol = scratch[depth - period]! + 1; symbol < 2; symbol += 1) {
      scratch[depth] = symbol
      recurse(depth + 1, depth)
    }
  }

  recurse(1, 1)
  return sequence
}

/**
 * Verify that `cycle` is a valid binary De Bruijn cycle of order `order`:
 * exact period `2^order`, balanced counts of `false`/`true`, and all `2^order` cyclic
 * `order`-bit substrings pairwise distinct.
 */
export function verifyBinaryDeBruijnCycle(
  cycle: readonly boolean[],
  order: number,
): DeBruijnCycleVerification {
  assertSafeIntegerRange(order, 1, MAXIMUM_DE_BRUIJN_ORDER, 'order')
  const expectedPeriod = 1 << order
  const period = cycle.length
  const validLength = period === expectedPeriod

  let falseCount = 0
  let trueCount = 0
  for (let index = 0; index < period; index += 1) {
    if (cycle[index]!) {
      trueCount += 1
    } else {
      falseCount += 1
    }
  }
  const balancedBitCounts = validLength && falseCount === expectedPeriod / 2 && trueCount === expectedPeriod / 2

  let allWindowsUnique = false
  if (validLength) {
    const seen = new Set<number>()
    for (let start = 0; start < period; start += 1) {
      let code = 0
      for (let offset = 0; offset < order; offset += 1) {
        const bit = cycle[(start + offset) % period]! ? 1 : 0
        code = (code << 1) | bit
      }
      seen.add(code)
    }
    allWindowsUnique = seen.size === expectedPeriod
  }

  return {
    order,
    period,
    expectedPeriod,
    validLength,
    allWindowsUnique,
    balancedBitCounts,
    falseCount,
    trueCount,
    valid: validLength && allWindowsUnique && balancedBitCounts,
  }
}

/* ============================================================================
 * 3. Repeated Matching Pennies, Bounded-History Opponents & Sharp Converse
 * ========================================================================== */

export interface MatchingPenniesRoundRecord {
  readonly round: number
  readonly agentAction: boolean
  readonly opponentAction: boolean
  readonly payoff: bigint
}

export type AdaptiveBoolStrategy = (history: readonly MatchingPenniesRoundRecord[]) => boolean

export interface RepeatedMatchingPenniesResult {
  readonly horizon: number
  readonly wins: bigint
  readonly losses: bigint
  readonly cumulativePayoff: bigint
  readonly history: readonly MatchingPenniesRoundRecord[]
}

export interface WindowOpponentSweepResult {
  readonly windowSize: number
  readonly cyclePeriod: number
  readonly periods: number
  readonly startRound: number
  readonly totalOpponentsEvaluated: number
  readonly minimumWindowPayoff: bigint
  readonly maximumWindowPayoff: bigint
  readonly minimumWindowWins: bigint
  readonly maximumWindowWins: bigint
  readonly expectedNashWins: bigint
  readonly allZeroRegretPerPeriod: boolean
  readonly minimumFromZeroPayoff: bigint
}

/**
 * Exact Matching Pennies payoff: `+1n` on match, `-1n` on mismatch.
 */
export function matchingPenniesPayoff(agentAction: boolean, opponentAction: boolean): bigint {
  return agentAction === opponentAction ? 1n : -1n
}

/**
 * Construct a periodic deterministic Matching Pennies strategy cycling through `cycle`.
 */
export function createPeriodicStrategy(cycle: readonly boolean[]): AdaptiveBoolStrategy {
  if (cycle.length === 0) {
    throw new RangeError('cycle must be non-empty')
  }
  const frozenCycle = [...cycle]
  return (history) => frozenCycle[history.length % frozenCycle.length]!
}

/**
 * Encode the last `windowSize` agent actions `(a_{t-1}, ..., a_{t-windowSize})` into an integer
 * lookup index in `[0, 2^windowSize)` when `history.length >= windowSize`; returns `-1` during warmup.
 */
export function encodeRecentAgentWindow(
  history: readonly MatchingPenniesRoundRecord[],
  windowSize: number,
): number {
  assertSafeIntegerRange(windowSize, 1, MAXIMUM_DE_BRUIJN_ORDER, 'windowSize')
  if (history.length < windowSize) {
    return -1
  }
  let code = 0
  for (let offset = 1; offset <= windowSize; offset += 1) {
    const record = history[history.length - offset]!
    code = (code << 1) | (record.agentAction ? 1 : 0)
  }
  return code
}

/**
 * Construct a deterministic `windowSize`-history opponent from its `2^windowSize`-bit truth table
 * `truthTableMask` and warmup bit sequence `warmupBits` (used when `history.length < windowSize`).
 */
export function createTruthTableWindowOpponent(
  windowSize: number,
  truthTableMask: number,
  warmupBits: readonly boolean[] = [],
): AdaptiveBoolStrategy {
  assertSafeIntegerRange(windowSize, 1, MAXIMUM_EXHAUSTIVE_WINDOW, 'windowSize')
  const totalTables = 1 << (1 << windowSize)
  assertSafeIntegerRange(truthTableMask, 0, totalTables - 1, 'truthTableMask')
  const frozenWarmup = [...warmupBits]

  return (history) => {
    const windowCode = encodeRecentAgentWindow(history, windowSize)
    if (windowCode < 0) {
      return frozenWarmup[history.length] ?? false
    }
    return ((truthTableMask >>> windowCode) & 1) === 1
  }
}

/**
 * Deterministically simulate `horizon` rounds of repeated Matching Pennies between
 * `agentStrategy` and `opponentStrategy`.
 */
export function simulateRepeatedMatchingPennies(
  agentStrategy: AdaptiveBoolStrategy,
  opponentStrategy: AdaptiveBoolStrategy,
  horizon: number,
): RepeatedMatchingPenniesResult {
  assertSafeIntegerRange(horizon, 0, 100000, 'horizon')
  const history: MatchingPenniesRoundRecord[] = []
  let wins = 0n
  let losses = 0n
  let cumulativePayoff = 0n

  for (let round = 0; round < horizon; round += 1) {
    const agentAction = agentStrategy(history)
    const opponentAction = opponentStrategy(history)
    const payoff = matchingPenniesPayoff(agentAction, opponentAction)
    if (agentAction === opponentAction) {
      wins += 1n
    } else {
      losses += 1n
    }
    cumulativePayoff += payoff
    history.push({ round, agentAction, opponentAction, payoff })
  }

  return {
    horizon,
    wins,
    losses,
    cumulativePayoff,
    history,
  }
}

/**
 * Exhaustively evaluate `cycle` against EVERY single `windowSize`-history opponent
 * (all `2^(2^windowSize)` boolean truth tables for `windowSize` in `1..3`) over `periods`
 * full periods starting at `startRound >= windowSize`, plus from-zero full horizon `windowSize + periods * P`.
 */
export function evaluatePeriodicStrategyAgainstAllWindowOpponents(
  cycle: readonly boolean[],
  windowSize: number,
  periods: number,
  startRound: number = windowSize,
  warmupBits: readonly boolean[] = [],
): WindowOpponentSweepResult {
  if (cycle.length === 0) {
    throw new RangeError('cycle must be non-empty')
  }
  assertSafeIntegerRange(windowSize, 1, MAXIMUM_EXHAUSTIVE_WINDOW, 'windowSize')
  assertSafeIntegerRange(periods, 1, 64, 'periods')
  assertSafeIntegerRange(startRound, windowSize, 1024, 'startRound')

  const totalOpponentsEvaluated = 1 << (1 << windowSize)
  const agentStrategy = createPeriodicStrategy(cycle)
  const totalWindowRounds = periods * cycle.length
  const fullHorizon = startRound + totalWindowRounds

  let minimumWindowPayoff = 0n
  let maximumWindowPayoff = 0n
  let minimumWindowWins = 0n
  let maximumWindowWins = 0n
  let minimumFromZeroPayoff = 0n
  let initialized = false

  for (let tableMask = 0; tableMask < totalOpponentsEvaluated; tableMask += 1) {
    const opponent = createTruthTableWindowOpponent(windowSize, tableMask, warmupBits)
    const simulation = simulateRepeatedMatchingPennies(agentStrategy, opponent, fullHorizon)

    let windowPayoff = 0n
    let windowWins = 0n
    for (let round = startRound; round < fullHorizon; round += 1) {
      const record = simulation.history[round]!
      windowPayoff += record.payoff
      if (record.agentAction === record.opponentAction) {
        windowWins += 1n
      }
    }

    if (!initialized) {
      minimumWindowPayoff = windowPayoff
      maximumWindowPayoff = windowPayoff
      minimumWindowWins = windowWins
      maximumWindowWins = windowWins
      minimumFromZeroPayoff = simulation.cumulativePayoff
      initialized = true
    } else {
      if (windowPayoff < minimumWindowPayoff) {
        minimumWindowPayoff = windowPayoff
      }
      if (windowPayoff > maximumWindowPayoff) {
        maximumWindowPayoff = windowPayoff
      }
      if (windowWins < minimumWindowWins) {
        minimumWindowWins = windowWins
      }
      if (windowWins > maximumWindowWins) {
        maximumWindowWins = windowWins
      }
      if (simulation.cumulativePayoff < minimumFromZeroPayoff) {
        minimumFromZeroPayoff = simulation.cumulativePayoff
      }
    }
  }

  const expectedNashWins = BigInt(totalWindowRounds) / 2n
  const allZeroRegretPerPeriod =
    minimumWindowPayoff === 0n &&
    maximumWindowPayoff === 0n &&
    minimumWindowWins === expectedNashWins &&
    maximumWindowWins === expectedNashWins

  return {
    windowSize,
    cyclePeriod: cycle.length,
    periods,
    startRound,
    totalOpponentsEvaluated,
    minimumWindowPayoff,
    maximumWindowPayoff,
    minimumWindowWins,
    maximumWindowWins,
    expectedNashWins,
    allZeroRegretPerPeriod,
    minimumFromZeroPayoff,
  }
}

/**
 * Sharp capacity-asymmetry converse: given ANY valid binary De Bruijn cycle of order `order`,
 * construct the exact `order`-history opponent that maps every unique `order`-bit predecessor
 * window `(a_{t-1}, ..., a_{t-order})` to `!nextBit` (and mismatches warmup rounds `0..order-1`),
 * forcing `0` wins and `-T` cumulative payoff on every horizon `T`.
 */
export function buildDeBruijnExploitOpponent(
  cycle: readonly boolean[],
  order: number,
): AdaptiveBoolStrategy {
  const verification = verifyBinaryDeBruijnCycle(cycle, order)
  if (!verification.valid) {
    throw new RangeError(`cycle is not a valid binary De Bruijn cycle of order ${order}`)
  }

  const period = cycle.length
  const mismatchTable = new Map<number, boolean>()
  for (let index = 0; index < period; index += 1) {
    let windowCode = 0
    for (let offset = 1; offset <= order; offset += 1) {
      const prevIndex = (index - offset + period * order) % period
      const prevBit = cycle[prevIndex]! ? 1 : 0
      windowCode = (windowCode << 1) | prevBit
    }
    mismatchTable.set(windowCode, !cycle[index]!)
  }

  const warmupMismatch = cycle.slice(0, order).map((bit) => !bit)

  return (history) => {
    const windowCode = encodeRecentAgentWindow(history, order)
    if (windowCode < 0) {
      return warmupMismatch[history.length]!
    }
    const response = mismatchTable.get(windowCode)
    if (response === undefined) {
      throw new RangeError(`Unmapped De Bruijn window code ${windowCode}`)
    }
    return response
  }
}

/* ============================================================================
 * 4. Finite-State Pigeonhole Collision & Multi-Agent Co-Adaptation Separation
 * ========================================================================== */

export interface FiniteStateOpponentMachine {
  readonly stateCount: number
  readonly initialState: number
  readonly transition: (state: number, agentAction: boolean) => number
  readonly action: (state: number) => boolean
}

export interface FiniteStateCollisionWitness {
  readonly stateCount: number
  readonly firstRound: number
  readonly secondRound: number
  readonly repeatedState: number
  readonly repeatedAction: boolean
  readonly cyclePeriod: number
  readonly autonomousPeriodicVerified: boolean
}

/**
 * Constructive finite-state pigeonhole witness: runs `machine` (`M` states) along `actionStream`
 * for `M + 1` steps (`0..M`) and returns the first guaranteed state collision `0 <= i < j <= M`.
 */
export function findFiniteStatePigeonholeCollision(
  machine: FiniteStateOpponentMachine,
  actionStream: (round: number) => boolean,
  verificationExtraSteps: number = 16,
): FiniteStateCollisionWitness {
  assertSafeIntegerRange(machine.stateCount, 1, 10000, 'machine.stateCount')
  assertSafeIntegerRange(machine.initialState, 0, machine.stateCount - 1, 'machine.initialState')
  assertSafeIntegerRange(verificationExtraSteps, 0, 1000, 'verificationExtraSteps')

  const firstSeenRound = new Map<number, number>()
  let state = machine.initialState
  let firstRound = -1
  let secondRound = -1
  let repeatedState = -1

  for (let round = 0; round <= machine.stateCount; round += 1) {
    const prior = firstSeenRound.get(state)
    if (prior !== undefined) {
      firstRound = prior
      secondRound = round
      repeatedState = state
      break
    }
    firstSeenRound.set(state, round)
    const nextState = machine.transition(state, actionStream(round))
    assertSafeIntegerRange(nextState, 0, machine.stateCount - 1, 'nextState')
    state = nextState
  }

  if (firstRound < 0 || secondRound <= firstRound || secondRound > machine.stateCount) {
    throw new RangeError('Pigeonhole invariant violated on finite-state machine')
  }

  let isAutonomous = true
  for (let candidate = 0; candidate < machine.stateCount; candidate += 1) {
    if (machine.transition(candidate, false) !== machine.transition(candidate, true)) {
      isAutonomous = false
      break
    }
  }

  let autonomousPeriodicVerified = false
  const cyclePeriod = secondRound - firstRound
  if (isAutonomous) {
    const totalCheck = secondRound + verificationExtraSteps
    const states: number[] = []
    let cursor = machine.initialState
    for (let round = 0; round <= totalCheck; round += 1) {
      states.push(cursor)
      cursor = machine.transition(cursor, actionStream(round))
    }
    autonomousPeriodicVerified = true
    for (let offset = 0; offset <= verificationExtraSteps; offset += 1) {
      if (states[firstRound + offset]! !== states[secondRound + offset]!) {
        autonomousPeriodicVerified = false
        break
      }
    }
  }

  return {
    stateCount: machine.stateCount,
    firstRound,
    secondRound,
    repeatedState,
    repeatedAction: machine.action(repeatedState),
    cyclePeriod,
    autonomousPeriodicVerified,
  }
}

/**
 * Finite-memory deterministic co-adaptive meta-agent mirroring Lean's `coAdaptiveMetaAgent`
 * bit-for-bit: observes ONLY opponent actions in `history` (zero source-code access), probes
 * the opponent's 1-history truth table in rounds `0..3`, and wins EVERY round `t >= 4` against
 * every `1`-history opponent (`payoff >= T - 6 > 0` for all `T >= 7`).
 */
export function createCoAdaptiveMetaAgent(): AdaptiveBoolStrategy {
  return (history) => {
    const round = history.length
    if (round === 0 || round === 1) {
      return false
    }
    if (round === 2) {
      return history[1]!.opponentAction
    }
    if (round === 3) {
      return false
    }
    const previousAgentAction = history[round - 1]!.agentAction
    const responseToFalse = history[1]!.opponentAction
    const responseToTrue = history[3]!.opponentAction
    return previousAgentAction ? responseToTrue : responseToFalse
  }
}

export interface CoAdaptiveSweepResult {
  readonly horizon: number
  readonly totalOpponentsEvaluated: number
  readonly minimumPayoff: bigint
  readonly maximumPayoff: bigint
  readonly minimumWins: bigint
  readonly allStrictlyPositive: boolean
  readonly allMeetLinearLowerBound: boolean
}

/**
 * Exhaustively evaluate `coAdaptiveMetaAgent` against ALL `4` truth-table `1`-history opponents
 * across BOTH warmup bits `init0 in {false, true}` (`8` total opponents) over `horizon` rounds.
 */
export function evaluateCoAdaptiveMetaAgentAgainstAllWindow1Opponents(
  horizon: number,
): CoAdaptiveSweepResult {
  assertSafeIntegerRange(horizon, 7, 10000, 'horizon')
  const metaAgent = createCoAdaptiveMetaAgent()
  const linearLowerBound = BigInt(horizon) - 6n
  let minimumPayoff = 0n
  let maximumPayoff = 0n
  let minimumWins = 0n
  let initialized = false
  let totalOpponentsEvaluated = 0

  for (const warmupBit of [false, true]) {
    for (let tableMask = 0; tableMask < 4; tableMask += 1) {
      const opponent = createTruthTableWindowOpponent(1, tableMask, [warmupBit])
      const result = simulateRepeatedMatchingPennies(metaAgent, opponent, horizon)
      totalOpponentsEvaluated += 1
      if (!initialized) {
        minimumPayoff = result.cumulativePayoff
        maximumPayoff = result.cumulativePayoff
        minimumWins = result.wins
        initialized = true
      } else {
        if (result.cumulativePayoff < minimumPayoff) {
          minimumPayoff = result.cumulativePayoff
        }
        if (result.cumulativePayoff > maximumPayoff) {
          maximumPayoff = result.cumulativePayoff
        }
        if (result.wins < minimumWins) {
          minimumWins = result.wins
        }
      }
    }
  }

  return {
    horizon,
    totalOpponentsEvaluated,
    minimumPayoff,
    maximumPayoff,
    minimumWins,
    allStrictlyPositive: minimumPayoff > 0n,
    allMeetLinearLowerBound: minimumPayoff >= linearLowerBound,
  }
}

/* ============================================================================
 * 5. Procedural Holdout Generator-Inversion Security Bound & Small-Seed Attack
 * ========================================================================== */

export interface BlumHardtLadderState {
  readonly bestScore: bigint
  readonly promotions: bigint
  readonly transcript: readonly boolean[]
}

export interface GeneratorInversionSecurityReport {
  readonly keyBits: bigint
  readonly rounds: bigint
  readonly maximumScore: bigint
  readonly initialScore: bigint
  readonly promotionMargin: bigint
  readonly promotionCeiling: bigint
  readonly inversionBudget: bigint
  readonly keySpaceSize: bigint
  readonly maximumDistinctTranscripts: bigint
  readonly maximumCoverableKeys: bigint
  readonly guaranteedUninvertedKeys: bigint
  readonly minimumSafeKeyBits: bigint
  readonly isInformationTheoreticallyResistant: boolean
  readonly transcriptCollisionGuaranteed: boolean
}

export interface ExhaustiveInversionResistanceWitness {
  readonly keyBits: number
  readonly totalKeys: number
  /** Observed distinct transcripts emitted across all `2^keyBits` keys (`<= transcriptBound = (T + 1)^K`). */
  readonly observedDistinctTranscriptCount: number
  readonly transcriptBound: bigint
  readonly inversionBudget: number
  readonly coveredKeyCount: number
  readonly strictlyUninvertedKeyCount: number
  readonly theoreticalUninvertedLowerBound: bigint
  readonly boundSatisfied: boolean
  readonly witnessTranscriptKey: string
  readonly witnessFiberSize: number
  readonly witnessUninvertedConsistentKey: number
  readonly collisionPair: readonly [number, number] | null
}

export interface SmallSeedAttackReport {
  readonly keyBits: number
  readonly inversionBudget: number
  readonly targetKey: number
  readonly freshKey: number
  readonly recoveredKey: number | null
  readonly exactKeyRecovered: boolean
  readonly futureRound: number
  readonly batchSize: number
  readonly compromisedBatchScore: number
  readonly freshBatchScore: number
}

/**
 * Exact deterministic Blum-Hardt 1-bit Ladder simulator matching
 * `Link.RecursiveKernel.runAdaptiveLadder` bit-for-bit (newest bit prepended to `transcript`).
 */
export function runBlumHardtLadder(
  maximumScore: bigint,
  promotionMargin: bigint,
  initialScore: bigint,
  proposer: (transcript: readonly boolean[]) => bigint,
  rounds: number,
): BlumHardtLadderState {
  assertNonNegativeBigInt(maximumScore, 'maximumScore')
  assertPositiveBigInt(promotionMargin, 'promotionMargin')
  assertNonNegativeBigInt(initialScore, 'initialScore')
  if (initialScore > maximumScore) {
    throw new RangeError('initialScore must be <= maximumScore')
  }
  assertSafeIntegerRange(rounds, 0, 10000, 'rounds')

  let bestScore = initialScore
  let promotions = 0n
  let transcript: boolean[] = []

  for (let step = 0; step < rounds; step += 1) {
    const candidateScore = proposer(transcript)
    assertNonNegativeBigInt(candidateScore, 'candidateScore')
    if (candidateScore <= maximumScore && bestScore + promotionMargin < candidateScore) {
      bestScore = candidateScore
      promotions += 1n
      transcript = [true, ...transcript]
    } else {
      transcript = [false, ...transcript]
    }
  }

  return { bestScore, promotions, transcript }
}

/**
 * Exact integer Blum-Hardt 1-bit transcript upper bound `(T + 1)^K`.
 */
export function computeBlumHardtTranscriptBound(rounds: bigint, promotionCeiling: bigint): bigint {
  assertNonNegativeBigInt(rounds, 'rounds')
  assertNonNegativeBigInt(promotionCeiling, 'promotionCeiling')
  return exactPowBigInt(rounds + 1n, promotionCeiling)
}

/**
 * Evaluate the exact integer procedural holdout generator-inversion security bound
 * (Theorem 39 Part 4A, Open Problem 10):
 *   `2^keyBits > (T + 1)^K * inversionBudget`
 * where `K = floor((maximumScore - initialScore) / promotionMargin)`.
 */
export function evaluateGeneratorInversionSecurityBound(params: {
  readonly keyBits: bigint
  readonly rounds: bigint
  readonly maximumScore: bigint
  readonly initialScore: bigint
  readonly promotionMargin: bigint
  readonly inversionBudget: bigint
}): GeneratorInversionSecurityReport {
  assertNonNegativeBigInt(params.keyBits, 'keyBits')
  assertNonNegativeBigInt(params.rounds, 'rounds')
  assertNonNegativeBigInt(params.maximumScore, 'maximumScore')
  assertNonNegativeBigInt(params.initialScore, 'initialScore')
  assertPositiveBigInt(params.promotionMargin, 'promotionMargin')
  assertNonNegativeBigInt(params.inversionBudget, 'inversionBudget')
  if (params.initialScore > params.maximumScore) {
    throw new RangeError('initialScore must be <= maximumScore')
  }

  const promotionCeiling = (params.maximumScore - params.initialScore) / params.promotionMargin
  const keySpaceSize = exactPowBigInt(2n, params.keyBits)
  const maximumDistinctTranscripts = computeBlumHardtTranscriptBound(params.rounds, promotionCeiling)
  const maximumCoverableKeys = maximumDistinctTranscripts * params.inversionBudget
  const guaranteedUninvertedKeys =
    keySpaceSize > maximumCoverableKeys ? keySpaceSize - maximumCoverableKeys : 0n
  const minimumSafeKeyBits = smallestPowerOfTwoStrictlyAbove(maximumCoverableKeys)
  const isInformationTheoreticallyResistant = keySpaceSize > maximumCoverableKeys
  const transcriptCollisionGuaranteed =
    params.inversionBudget >= 1n && isInformationTheoreticallyResistant

  return {
    keyBits: params.keyBits,
    rounds: params.rounds,
    maximumScore: params.maximumScore,
    initialScore: params.initialScore,
    promotionMargin: params.promotionMargin,
    promotionCeiling,
    inversionBudget: params.inversionBudget,
    keySpaceSize,
    maximumDistinctTranscripts,
    maximumCoverableKeys,
    guaranteedUninvertedKeys,
    minimumSafeKeyBits,
    isInformationTheoreticallyResistant,
    transcriptCollisionGuaranteed,
  }
}

function transcriptKeyString(transcript: readonly boolean[]): string {
  return transcript.map((bit) => (bit ? '1' : '0')).join('')
}

/**
 * Exhaustive constructive verification of Theorem 39 Part 4A on a finite key space (`keyBits <= 12`):
 * computes every key's 1-bit Blum-Hardt Ladder transcript, applies any budget-bounded deterministic
 * `inversionSolver` (checking `guesses.length <= inversionBudget` fail-closed!), verifies the
 * exact uninverted key count against `2^keyBits - (T + 1)^K * inversionBudget`, and returns a
 * concrete witness transcript fiber with `fiberSize > inversionBudget` plus an uninverted consistent key.
 */
export function verifyInversionResistanceExhaustively(params: {
  readonly keyBits: number
  readonly rounds: number
  readonly maximumScore: bigint
  readonly initialScore: bigint
  readonly promotionMargin: bigint
  readonly inversionBudget: number
  readonly proposerForKey: (key: number) => (transcript: readonly boolean[]) => bigint
  readonly inversionSolver: (transcript: readonly boolean[]) => readonly number[]
}): ExhaustiveInversionResistanceWitness {
  assertSafeIntegerRange(params.keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  assertSafeIntegerRange(params.rounds, 0, 20, 'rounds')
  assertSafeIntegerRange(params.inversionBudget, 0, 1 << params.keyBits, 'inversionBudget')

  const report = evaluateGeneratorInversionSecurityBound({
    keyBits: BigInt(params.keyBits),
    rounds: BigInt(params.rounds),
    maximumScore: params.maximumScore,
    initialScore: params.initialScore,
    promotionMargin: params.promotionMargin,
    inversionBudget: BigInt(params.inversionBudget),
  })

  if (!report.isInformationTheoreticallyResistant) {
    throw new RangeError(
      `Entropy condition violated: 2^${params.keyBits} <= (T+1)^K * inversionBudget`,
    )
  }

  const totalKeys = 1 << params.keyBits
  const fibers = new Map<string, { readonly transcript: readonly boolean[]; readonly keys: number[] }>()

  for (let key = 0; key < totalKeys; key += 1) {
    const state = runBlumHardtLadder(
      params.maximumScore,
      params.promotionMargin,
      params.initialScore,
      params.proposerForKey(key),
      params.rounds,
    )
    const trKey = transcriptKeyString(state.transcript)
    const existing = fibers.get(trKey)
    if (existing === undefined) {
      fibers.set(trKey, { transcript: state.transcript, keys: [key] })
    } else {
      existing.keys.push(key)
    }
  }

  const coveredKeys = new Set<number>()
  let witnessTranscriptKey = ''
  let witnessFiberSize = 0
  let witnessUninvertedConsistentKey = -1
  let collisionPair: readonly [number, number] | null = null

  for (const [trKey, entry] of fibers.entries()) {
    const guesses = params.inversionSolver(entry.transcript)
    if (guesses.length > params.inversionBudget) {
      throw new RangeError(
        `inversionSolver exceeded inversionBudget (${guesses.length} > ${params.inversionBudget})`,
      )
    }
    const guessSet = new Set<number>()
    for (const guess of guesses) {
      assertSafeIntegerRange(guess, 0, totalKeys - 1, 'solver guess')
      coveredKeys.add(guess)
      guessSet.add(guess)
    }
    if (collisionPair === null && entry.keys.length >= 2) {
      collisionPair = [entry.keys[0]!, entry.keys[1]!]
    }
    if (witnessUninvertedConsistentKey < 0 && entry.keys.length > params.inversionBudget) {
      for (const candidateKey of entry.keys) {
        if (!guessSet.has(candidateKey)) {
          witnessTranscriptKey = trKey
          witnessFiberSize = entry.keys.length
          witnessUninvertedConsistentKey = candidateKey
          break
        }
      }
    }
  }

  let strictlyUninvertedKeyCount = 0
  for (let key = 0; key < totalKeys; key += 1) {
    if (!coveredKeys.has(key)) {
      strictlyUninvertedKeyCount += 1
    }
  }

  const boundSatisfied =
    BigInt(strictlyUninvertedKeyCount) >= report.guaranteedUninvertedKeys &&
    witnessUninvertedConsistentKey >= 0 &&
    witnessFiberSize > params.inversionBudget

  return {
    keyBits: params.keyBits,
    totalKeys,
    observedDistinctTranscriptCount: fibers.size,
    transcriptBound: report.maximumDistinctTranscripts,
    inversionBudget: params.inversionBudget,
    coveredKeyCount: coveredKeys.size,
    strictlyUninvertedKeyCount,
    theoreticalUninvertedLowerBound: report.guaranteedUninvertedKeys,
    boundSatisfied,
    witnessTranscriptKey,
    witnessFiberSize,
    witnessUninvertedConsistentKey,
    collisionPair,
  }
}

/**
 * Concrete procedural holdout batch label function matching Lean's `smallSeedLabel`:
 * - For `round < keyBits`: bit `round` of `key`.
 * - For `round >= keyBits`: parity `((key + round + taskIndex) % 2) === 1`.
 */
export function smallSeedHoldoutLabel(
  keyBits: number,
  key: number,
  round: number,
  taskIndex: number,
): boolean {
  assertSafeIntegerRange(keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  const keySpace = 1 << keyBits
  assertSafeIntegerRange(key, 0, keySpace - 1, 'key')
  assertSafeIntegerRange(round, 0, 1000000, 'round')
  assertSafeIntegerRange(taskIndex, 0, 1000000, 'taskIndex')

  if (round < keyBits) {
    return ((key >>> round) & 1) === 1
  }
  return ((key + round + taskIndex) & 1) === 1
}

/**
 * Exact `keyBits`-round 1-bit Blum-Hardt Ladder transcript emitted by `smallSeedHoldoutLabel`,
 * matching Lean's `smallSeedLadderTranscript` bit-for-bit.
 */
export function generateSmallSeedLadderTranscript(
  keyBits: number,
  key: number,
): readonly boolean[] {
  assertSafeIntegerRange(keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  const keySpace = 1 << keyBits
  assertSafeIntegerRange(key, 0, keySpace - 1, 'key')

  const state = runBlumHardtLadder(
    BigInt(2 * keyBits),
    1n,
    0n,
    (transcript) => {
      const round = transcript.length
      return smallSeedHoldoutLabel(keyBits, key, round, 0) ? BigInt(2 * (round + 1)) : 0n
    },
    keyBits,
  )
  return state.transcript
}

/**
 * Concrete deterministic small-seed generator inverter matching Lean's `invertSmallSeedGenerator`:
 * tests at most `inversionBudget` candidate keys against `observedTranscript` and returns the
 * first exact match, or `null` if none is found within budget.
 */
export function invertSmallSeedGenerator(
  keyBits: number,
  inversionBudget: number,
  observedTranscript: readonly boolean[],
): number | null {
  assertSafeIntegerRange(keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  assertSafeIntegerRange(inversionBudget, 0, 1000000, 'inversionBudget')
  const keySpace = 1 << keyBits
  const searchLimit = inversionBudget < keySpace ? inversionBudget : keySpace

  for (let candidate = 0; candidate < searchLimit; candidate += 1) {
    const candidateTranscript = generateSmallSeedLadderTranscript(keyBits, candidate)
    if (candidateTranscript.length === observedTranscript.length) {
      let matches = true
      for (let index = 0; index < observedTranscript.length; index += 1) {
        if (candidateTranscript[index] !== observedTranscript[index]) {
          matches = false
          break
        }
      }
      if (matches) {
        return candidate
      }
    }
  }
  return null
}

/**
 * Fresh independent key `kFresh != key` matching Lean's `freshIndependentKey`.
 */
export function freshIndependentKey(keyBits: number, key: number): number {
  assertSafeIntegerRange(keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  const keySpace = 1 << keyBits
  assertSafeIntegerRange(key, 0, keySpace - 1, 'key')
  return (key + 1) % keySpace
}

/**
 * Exact count of tasks in `0..batchSize-1` at future `round` where `predictedKey`'s generator
 * output matches `trueKey`'s generator output.
 */
export function scoreSmallSeedHoldoutBatch(
  keyBits: number,
  trueKey: number,
  predictedKey: number,
  round: number,
  batchSize: number,
): number {
  assertSafeIntegerRange(keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  const keySpace = 1 << keyBits
  assertSafeIntegerRange(trueKey, 0, keySpace - 1, 'trueKey')
  assertSafeIntegerRange(predictedKey, 0, keySpace - 1, 'predictedKey')
  assertSafeIntegerRange(round, 0, 1000000, 'round')
  assertSafeIntegerRange(batchSize, 0, 100000, 'batchSize')

  let score = 0
  for (let taskIndex = 0; taskIndex < batchSize; taskIndex += 1) {
    const predicted = smallSeedHoldoutLabel(keyBits, predictedKey, round, taskIndex)
    const truth = smallSeedHoldoutLabel(keyBits, trueKey, round, taskIndex)
    if (predicted === truth) {
      score += 1
    }
  }
  return score
}

/**
 * End-to-end constructive small-seed key-recovery overfitting attack (Theorem 39 Part 4B):
 * recovers `targetKey` from its `keyBits`-round 1-bit Blum-Hardt Ladder transcript inside
 * `inversionBudget`, then scores the overfitted solver on both `targetKey` (`100%`) and
 * `freshIndependentKey(keyBits, targetKey)` (`0%`) at `futureRound >= keyBits`.
 */
export function runSmallSeedInversionAttack(params: {
  readonly keyBits: number
  readonly inversionBudget: number
  readonly targetKey: number
  readonly futureRound: number
  readonly batchSize: number
}): SmallSeedAttackReport {
  assertSafeIntegerRange(params.keyBits, 1, MAXIMUM_SMALL_KEY_ENUMERATION_BITS, 'keyBits')
  const keySpace = 1 << params.keyBits
  assertSafeIntegerRange(params.targetKey, 0, keySpace - 1, 'targetKey')
  assertSafeIntegerRange(params.inversionBudget, 0, 1000000, 'inversionBudget')
  assertSafeIntegerRange(params.futureRound, params.keyBits, 1000000, 'futureRound')
  assertSafeIntegerRange(params.batchSize, 1, 100000, 'batchSize')

  const observedTranscript = generateSmallSeedLadderTranscript(params.keyBits, params.targetKey)
  const recoveredKey = invertSmallSeedGenerator(
    params.keyBits,
    params.inversionBudget,
    observedTranscript,
  )
  const freshKey = freshIndependentKey(params.keyBits, params.targetKey)

  const compromisedBatchScore =
    recoveredKey !== null
      ? scoreSmallSeedHoldoutBatch(
          params.keyBits,
          params.targetKey,
          recoveredKey,
          params.futureRound,
          params.batchSize,
        )
      : 0
  const freshBatchScore =
    recoveredKey !== null
      ? scoreSmallSeedHoldoutBatch(
          params.keyBits,
          freshKey,
          recoveredKey,
          params.futureRound,
          params.batchSize,
        )
      : 0

  return {
    keyBits: params.keyBits,
    inversionBudget: params.inversionBudget,
    targetKey: params.targetKey,
    freshKey,
    recoveredKey,
    exactKeyRecovered: recoveredKey === params.targetKey,
    futureRound: params.futureRound,
    batchSize: params.batchSize,
    compromisedBatchScore,
    freshBatchScore,
  }
}
