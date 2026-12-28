/**
 * Deterministic Verification Lab: Resource-Bounded Strategic Multi-Agent Escape and
 * Procedural Holdout Generator-Inversion Security (Link Theory - Theorem 39, Open Problem 10)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/bounded-adversary-and-holdout.ts`:
 *
 * 1. Exact Binary De Bruijn Cycle Synthesis & Bijection Audit (`orders 1..6`, periods `2..64`):
 *    - Matches Lean's `deBruijn1Cycle` (`[0, 0, 1, 1]`) and `deBruijn2Cycle`
 *      (`[0, 0, 0, 1, 0, 1, 1, 1]`) bit-for-bit,
 *    - Verifies balanced bit counts and pairwise-distinct cyclic `order`-bit windows,
 *    - Rejects corrupted non-De-Bruijn cycles as negative controls.
 * 2. Exhaustive Bounded-History Opponent Escape (`w = 1, 2, 3`, `4 + 16 + 256 = 276` opponents):
 *    - Proves exact `0` cumulative regret and exact `50%` Nash win rate across every complete
 *      period and multiple start phases against ALL `2^(2^w)` truth-table opponents,
 *    - Pairs with a negative control showing naive `[0, 1]` alternation is linearly exploited
 *      to `-T` by a `1`-history opponent.
 * 3. Sharp Capacity-Asymmetry Converse (`orders 2..6`):
 *    - Proves matching the cycle's disambiguating order `w = order` restores exact `0` wins
 *      and `-T` linear exploitation across all horizons.
 * 4. Finite-State Pigeonhole Separation & Multi-Agent Co-Adaptation Payoff Separation:
 *    - Verifies `0 <= i < j <= M` state collisions for both autonomous periodic and reactive
 *      finite-state opponents across `M in {1, 3, 5, 7, 13}`,
 *    - Evaluates `coAdaptiveMetaAgent` (observations only, zero opponent source code) against
 *      ALL `8` `1`-history opponents (`4` truth tables x `2` warmup bits), verifying every
 *      round `t >= 4` is a win and `payoff >= T - 6 > 0` for `T in {7, 15, 40, 100}`.
 * 5. Procedural Holdout Generator-Inversion Security Bound (Open Problem 10):
 *    - Verifies exact integer `bigint` entropy threshold `2^keyBits > (T + 1)^K * inversionBudget`
 *      up to `256`-bit keys and sharp boundary transition `minimumSafeKeyBits - 1 -> minimumSafeKeyBits`,
 *    - Exhaustively verifies surviving uninverted key counts, `fiberSize > inversionBudget`
 *      consistent-transcript witness, and transcript collision pairs across `keyBits in {6, 8, 10}`
 *      and multiple adversarial budget-bounded solvers.
 * 6. Constructive Small-Seed Key-Recovery Overfitting Converse:
 *    - Exhaustively recovers EVERY key across `keyBits in {1, 2, 3, 4, 5}` (`62` keys) from the
 *      exact 1-bit Blum-Hardt Ladder transcript inside budget `2^keyBits`, achieving `100%`
 *      on every compromised future batch and `0%` on `freshIndependentKey != targetKey`,
 *    - Verifies fail-closed `null` recovery when `inversionBudget` is too small.
 * 7. Fail-Closed `RangeError` Input Guards & Dual-Pass Bit-Identical Replay.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  type FiniteStateOpponentMachine,
  buildDeBruijnExploitOpponent,
  computeBlumHardtTranscriptBound,
  createCoAdaptiveMetaAgent,
  createPeriodicStrategy,
  createTruthTableWindowOpponent,
  evaluateCoAdaptiveMetaAgentAgainstAllWindow1Opponents,
  evaluateGeneratorInversionSecurityBound,
  evaluatePeriodicStrategyAgainstAllWindowOpponents,
  exactPowBigInt,
  findFiniteStatePigeonholeCollision,
  freshIndependentKey,
  generateBinaryDeBruijnCycle,
  generateSmallSeedLadderTranscript,
  invertSmallSeedGenerator,
  matchingPenniesPayoff,
  runBlumHardtLadder,
  runSmallSeedInversionAttack,
  scoreSmallSeedHoldoutBatch,
  simulateRepeatedMatchingPennies,
  smallestPowerOfTwoStrictlyAbove,
  smallSeedHoldoutLabel,
  verifyBinaryDeBruijnCycle,
  verifyInversionResistanceExhaustively,
} from '../../code/base/bounded-adversary-and-holdout'

let assertions = 0

function check(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function checkRangeError(action: () => void, label: string): void {
  assertions += 1
  let caught = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      caught = true
    } else {
      throw new Error(`Expected RangeError for ${label}, got ${String(error)}`)
    }
  }
  if (!caught) {
    throw new Error(`Expected RangeError for ${label}, but nothing was thrown`)
  }
}

interface VerificationSnapshot {
  readonly deBruijnPeriods: string
  readonly deBruijnOrder2Bits: string
  readonly deBruijnOrder3Bits: string
  readonly exhaustiveWindowSweeps: string
  readonly converseExploitSummary: string
  readonly fsmCollisionSummary: string
  readonly coAdaptiveSummary: string
  readonly securityBoundSummary: string
  readonly exhaustiveFiberSummary: string
  readonly smallSeedAttackSummary: string
}

function formatBits(bits: readonly boolean[]): string {
  return bits.map((bit) => (bit ? '1' : '0')).join('')
}

function runVerificationPass(): VerificationSnapshot {
  /* ==========================================================================
   * 1. Binary De Bruijn Cycle Synthesis & Bijection Audit (orders 1..6)
   * ======================================================================== */
  const cyclesByOrder = new Map<number, readonly boolean[]>()
  const periodsSummary: string[] = []

  for (let order = 1; order <= 6; order += 1) {
    const cycle = generateBinaryDeBruijnCycle(order)
    const audit = verifyBinaryDeBruijnCycle(cycle, order)
    cyclesByOrder.set(order, cycle)
    periodsSummary.push(`B(2,${order})=${audit.period}`)

    check(audit.valid, `B(2,${order}) passes full De Bruijn verification`)
    check(audit.validLength && audit.period === 1 << order, `B(2,${order}) has exact period 2^${order}`)
    check(audit.allWindowsUnique, `B(2,${order}) visits all 2^${order} windows once`)
    check(
      audit.balancedBitCounts && audit.falseCount === audit.trueCount,
      `B(2,${order}) has exact 50/50 bit balance`,
    )
  }

  const cycleOrder2 = cyclesByOrder.get(2)!
  const cycleOrder3 = cyclesByOrder.get(3)!
  check(
    formatBits(cycleOrder2) === '0011',
    `B(2,2) matches Lean deBruijn1Cycle [0,0,1,1] (got ${formatBits(cycleOrder2)})`,
  )
  check(
    formatBits(cycleOrder3) === '00010111',
    `B(2,3) matches Lean deBruijn2Cycle [0,0,0,1,0,1,1,1] (got ${formatBits(cycleOrder3)})`,
  )

  // Negative controls: defective cycles fail verifyBinaryDeBruijnCycle
  const duplicateWindowCycle = [false, true, false, true]
  const badAudit2 = verifyBinaryDeBruijnCycle(duplicateWindowCycle, 2)
  check(!badAudit2.valid && !badAudit2.allWindowsUnique, 'alternating [0,1,0,1] rejected as order-2 De Bruijn')
  const wrongLengthAudit = verifyBinaryDeBruijnCycle([false, false, true], 2)
  check(!wrongLengthAudit.valid && !wrongLengthAudit.validLength, 'length-3 cycle rejected for order 2')
  const unbalancedAudit = verifyBinaryDeBruijnCycle([false, false, false, true], 2)
  check(!unbalancedAudit.valid && !unbalancedAudit.balancedBitCounts, 'unbalanced [0,0,0,1] rejected')

  /* ==========================================================================
   * 2. Exhaustive Bounded-History Escape (w = 1, 2, 3 -> 4, 16, 256 opponents)
   * ======================================================================== */
  const sweepSummaries: string[] = []
  for (let windowSize = 1; windowSize <= 3; windowSize += 1) {
    const escapeCycle = cyclesByOrder.get(windowSize + 1)!
    const expectedOpponents = 1 << (1 << windowSize)
    const adversarialWarmup = Array.from({ length: windowSize }, () => true)

    for (const periods of [1, 3]) {
      for (const startOffset of [0, 1, 2]) {
        const startRound = windowSize + startOffset
        const sweep = evaluatePeriodicStrategyAgainstAllWindowOpponents(
          escapeCycle,
          windowSize,
          periods,
          startRound,
        )
        check(
          sweep.totalOpponentsEvaluated === expectedOpponents,
          `w=${windowSize} evaluated all ${expectedOpponents} opponents`,
        )
        check(
          sweep.allZeroRegretPerPeriod,
          `B(2,${windowSize + 1}) achieves exact 0 regret per period against ALL ${expectedOpponents} w=${windowSize} opponents (periods=${periods}, start=${startRound})`,
        )
        check(
          sweep.minimumWindowPayoff === 0n && sweep.maximumWindowPayoff === 0n,
          `w=${windowSize} window payoff identically 0`,
        )
        check(
          sweep.minimumWindowWins === sweep.expectedNashWins &&
            sweep.maximumWindowWins === sweep.expectedNashWins,
          `w=${windowSize} wins identically 50% Nash value`,
        )
        check(
          sweep.minimumFromZeroPayoff >= -BigInt(startRound),
          `w=${windowSize} from-zero payoff bounded below by -startRound`,
        )
      }
    }

    // Adversarial warmup pass (all-true mismatches leading false prefix of B(2, w + 1)) verifying tight -w bound
    const adversarialWarmupSweep = evaluatePeriodicStrategyAgainstAllWindowOpponents(
      escapeCycle,
      windowSize,
      2,
      windowSize,
      adversarialWarmup,
    )
    check(
      adversarialWarmupSweep.allZeroRegretPerPeriod &&
        adversarialWarmupSweep.minimumFromZeroPayoff === -BigInt(windowSize),
      `w=${windowSize} adversarial all-true warmup attains exact tight from-zero bound -${windowSize} with 0 per-period regret`,
    )

    const canonicalSweep = evaluatePeriodicStrategyAgainstAllWindowOpponents(
      escapeCycle,
      windowSize,
      2,
      windowSize,
    )
    sweepSummaries.push(
      `w=${windowSize}:opps=${canonicalSweep.totalOpponentsEvaluated}:payoff=${canonicalSweep.minimumWindowPayoff.toString()}..${canonicalSweep.maximumWindowPayoff.toString()}:advWarm=${adversarialWarmupSweep.minimumFromZeroPayoff.toString()}:wins=${canonicalSweep.minimumWindowWins.toString()}/${(2 * escapeCycle.length).toString()}`,
    )
  }

  // Negative control: naive alternating [false, true] is completely exploited by w=1 opponent
  const naiveAlternatingSweep = evaluatePeriodicStrategyAgainstAllWindowOpponents(
    [false, true],
    1,
    10,
    1,
  )
  check(
    !naiveAlternatingSweep.allZeroRegretPerPeriod && naiveAlternatingSweep.minimumWindowPayoff === -20n,
    'negative control: naive [0,1] alternation loses -20 against w=1 copy opponent',
  )

  /* ==========================================================================
   * 3. Sharp Capacity-Asymmetry Converse (orders 2..6)
   * ======================================================================== */
  const converseSummaries: string[] = []
  for (let order = 2; order <= 6; order += 1) {
    const cycle = cyclesByOrder.get(order)!
    const agent = createPeriodicStrategy(cycle)
    const exploiter = buildDeBruijnExploitOpponent(cycle, order)

    for (const horizon of [1, order, 17, 64]) {
      const sim = simulateRepeatedMatchingPennies(agent, exploiter, horizon)
      check(
        sim.wins === 0n && sim.losses === BigInt(horizon),
        `order=${order} exploiter forces 0 wins at horizon=${horizon}`,
      )
      check(
        sim.cumulativePayoff === -BigInt(horizon),
        `order=${order} exploiter forces -${horizon} payoff at horizon=${horizon}`,
      )
    }
    converseSummaries.push(`ord=${order}:w=${order}:wins=0/64:payoff=-64`)
  }

  // Verify exact single-shot matchingPenniesPayoff symmetry
  check(matchingPenniesPayoff(true, true) === 1n, 'payoff(true, true) = +1')
  check(matchingPenniesPayoff(false, false) === 1n, 'payoff(false, false) = +1')
  check(matchingPenniesPayoff(true, false) === -1n, 'payoff(true, false) = -1')
  check(matchingPenniesPayoff(false, true) === -1n, 'payoff(false, true) = -1')

  /* ==========================================================================
   * 4. Finite-State Pigeonhole Collision & Multi-Agent Co-Adaptation Separation
   * ======================================================================== */
  const fsmSummaries: string[] = []
  const machineSizes = [1, 3, 5, 7, 13]
  for (const stateCount of machineSizes) {
    // Autonomous M-state clock machine (transition independent of agentAction)
    const autonomousMachine: FiniteStateOpponentMachine = {
      stateCount,
      initialState: 0,
      transition: (state, _agentAction) => (state + 1) % stateCount,
      action: (state) => (state & 1) === 1,
    }
    const autoWitness = findFiniteStatePigeonholeCollision(
      autonomousMachine,
      (round) => (round % 3) === 0,
      24,
    )
    check(
      autoWitness.firstRound >= 0 &&
        autoWitness.firstRound < autoWitness.secondRound &&
        autoWitness.secondRound <= stateCount,
      `autonomous M=${stateCount} collides within M rounds`,
    )
    check(
      autoWitness.cyclePeriod === stateCount && autoWitness.autonomousPeriodicVerified,
      `autonomous M=${stateCount} verified periodic with period ${stateCount}`,
    )

    // Non-degenerate reactive M-state machine depending on agent actions (no trivial 0 -> 0 self-loop)
    const reactiveMachine: FiniteStateOpponentMachine = {
      stateCount,
      initialState: 0,
      transition: (state, agentAction) => (state * 2 + (agentAction ? 2 : 1)) % stateCount,
      action: (state) => state % 2 === 0,
    }
    const reactiveWitness = findFiniteStatePigeonholeCollision(
      reactiveMachine,
      (round) => cycleOrder3[round % cycleOrder3.length]!,
      16,
    )
    check(
      reactiveWitness.firstRound >= 0 &&
        reactiveWitness.firstRound < reactiveWitness.secondRound &&
        reactiveWitness.secondRound <= stateCount,
      `reactive M=${stateCount} collides within M rounds`,
    )
    if (stateCount >= 3) {
      check(
        reactiveWitness.secondRound >= 2,
        `reactive M=${stateCount} exercises multi-step trajectory before colliding (secondRound=${reactiveWitness.secondRound})`,
      )
    }
    fsmSummaries.push(`M=${stateCount}:auto=${autoWitness.firstRound}->${autoWitness.secondRound}:react=${reactiveWitness.firstRound}->${reactiveWitness.secondRound}`)
  }

  // Multi-agent co-adaptation separation: coAdaptiveMetaAgent exploits ALL 8 w=1 opponents
  const coAdaptiveSummaries: string[] = []
  for (const horizon of [7, 15, 40, 100]) {
    const sweep = evaluateCoAdaptiveMetaAgentAgainstAllWindow1Opponents(horizon)
    check(sweep.totalOpponentsEvaluated === 8, `coAdaptive evaluated all 8 w=1 opponents at T=${horizon}`)
    check(sweep.allStrictlyPositive, `coAdaptive strictly positive payoff against all w=1 opponents at T=${horizon}`)
    check(sweep.allMeetLinearLowerBound, `coAdaptive meets payoff >= T - 6 at T=${horizon}`)
    check(sweep.minimumWins >= BigInt(horizon - 3), `coAdaptive wins >= T - 3 at T=${horizon}`)
    coAdaptiveSummaries.push(`T=${horizon}:minPay=${sweep.minimumPayoff.toString()}:minWin=${sweep.minimumWins.toString()}`)
  }

  // Verify round-by-round win guarantee for EVERY round t >= 4 across all 8 w=1 opponents
  const metaAgent = createCoAdaptiveMetaAgent()
  for (const warmupBit of [false, true]) {
    for (let tableMask = 0; tableMask < 4; tableMask += 1) {
      const opp = createTruthTableWindowOpponent(1, tableMask, [warmupBit])
      const sim = simulateRepeatedMatchingPennies(metaAgent, opp, 24)
      for (let round = 4; round < 24; round += 1) {
        check(
          sim.history[round]!.payoff === 1n,
          `coAdaptive wins round ${round} vs mask=${tableMask} warmup=${String(warmupBit)}`,
        )
      }
    }
  }

  /* ==========================================================================
   * 5. Procedural Holdout Generator-Inversion Security Bound (Open Problem 10)
   * ======================================================================== */
  const boundCases = [
    { keyBits: 12n, rounds: 10n, maximumScore: 20n, initialScore: 0n, promotionMargin: 10n, inversionBudget: 16n },
    { keyBits: 64n, rounds: 100n, maximumScore: 100n, initialScore: 0n, promotionMargin: 20n, inversionBudget: 1024n },
    { keyBits: 256n, rounds: 10000n, maximumScore: 1000n, initialScore: 0n, promotionMargin: 100n, inversionBudget: exactPowBigInt(2n, 40n) },
  ]
  const boundSummaries: string[] = []
  for (const spec of boundCases) {
    const report = evaluateGeneratorInversionSecurityBound(spec)
    const expectedK = (spec.maximumScore - spec.initialScore) / spec.promotionMargin
    const expectedTranscriptBound = computeBlumHardtTranscriptBound(spec.rounds, expectedK)
    check(report.promotionCeiling === expectedK, `K matches floor((max-s0)/delta) for keyBits=${spec.keyBits.toString()}`)
    check(report.maximumDistinctTranscripts === expectedTranscriptBound, 'transcript bound matches (T+1)^K')
    check(report.isInformationTheoreticallyResistant, `keyBits=${spec.keyBits.toString()} is resistant`)
    check(report.guaranteedUninvertedKeys >= 1n, `guaranteedUninvertedKeys >= 1 for keyBits=${spec.keyBits.toString()}`)
    check(report.transcriptCollisionGuaranteed, `transcript collision guaranteed for keyBits=${spec.keyBits.toString()}`)
    check(report.keyBits >= report.minimumSafeKeyBits, 'keyBits >= minimumSafeKeyBits')

    // Sharp entropy threshold test: minimumSafeKeyBits - 1 fails, minimumSafeKeyBits succeeds
    if (report.minimumSafeKeyBits >= 1n) {
      const belowThreshold = evaluateGeneratorInversionSecurityBound({
        ...spec,
        keyBits: report.minimumSafeKeyBits - 1n,
      })
      const atThreshold = evaluateGeneratorInversionSecurityBound({
        ...spec,
        keyBits: report.minimumSafeKeyBits,
      })
      check(!belowThreshold.isInformationTheoreticallyResistant, 'minimumSafeKeyBits - 1 fails resistance')
      check(belowThreshold.guaranteedUninvertedKeys === 0n, 'below threshold has 0 guaranteed uninverted keys')
      check(atThreshold.isInformationTheoreticallyResistant, 'minimumSafeKeyBits achieves resistance')
      check(atThreshold.guaranteedUninvertedKeys >= 1n, 'at threshold has >= 1 guaranteed uninverted keys')
    }
    boundSummaries.push(
      `k=${spec.keyBits.toString()}:K=${report.promotionCeiling.toString()}:minSafe=${report.minimumSafeKeyBits.toString()}`,
    )
  }

  check(smallestPowerOfTwoStrictlyAbove(0n) === 0n, '2^0 = 1 > 0')
  check(smallestPowerOfTwoStrictlyAbove(1n) === 1n, '2^1 = 2 > 1')
  check(smallestPowerOfTwoStrictlyAbove(7n) === 3n, '2^3 = 8 > 7')
  check(smallestPowerOfTwoStrictlyAbove(8n) === 4n, '2^4 = 16 > 8')

  // Exhaustive constructive fiber witness verification across keyBits in {6, 8, 10}
  // Non-degenerate Blum-Hardt Ladder configs driving genuine multi-round promotion branching:
  //   k=6:  T=4, maxScore=3, delta=2 -> K=1, step=+3 -> 5 distinct transcripts (100% of weight<=1 pool)
  //   k=8:  T=5, maxScore=8, delta=3 -> K=2, step=+4 -> 16 distinct transcripts (100% of weight<=2 pool)
  //   k=10: T=6, maxScore=8, delta=3 -> K=2, step=+4 -> 22 distinct transcripts (100% of weight<=2 pool)
  const fiberSummaries: string[] = []
  const exhaustiveConfigs = [
    { keyBits: 6, rounds: 4, maximumScore: 3n, promotionMargin: 2n, inversionBudget: 4, expectedTranscripts: 5 },
    { keyBits: 8, rounds: 5, maximumScore: 8n, promotionMargin: 3n, inversionBudget: 4, expectedTranscripts: 16 },
    { keyBits: 10, rounds: 6, maximumScore: 8n, promotionMargin: 3n, inversionBudget: 8, expectedTranscripts: 22 },
  ]
  for (const cfg of exhaustiveConfigs) {
    const keySpace = 1 << cfg.keyBits
    const proposerForKey = (key: number) => (transcript: readonly boolean[]) => {
      const round = transcript.length
      let promotionsSoFar = 0n
      for (let index = 0; index < transcript.length; index += 1) {
        if (transcript[index]!) {
          promotionsSoFar += 1n
        }
      }
      // Adaptive key-dependent proposal triggering a strict promotion (+delta+1) whenever key bit activates
      const bit = ((key >>> (round % cfg.keyBits)) ^ (round & 1)) & 1
      return bit === 1 ? (promotionsSoFar + 1n) * (cfg.promotionMargin + 1n) : 0n
    }

    // Test 3 distinct budget-bounded deterministic inversion solvers
    const solvers: readonly { readonly name: string; readonly fn: (tr: readonly boolean[]) => readonly number[] }[] = [
      {
        name: 'first_b',
        fn: (_tr) => Array.from({ length: cfg.inversionBudget }, (_, idx) => idx),
      },
      {
        name: 'last_b',
        fn: (_tr) => Array.from({ length: cfg.inversionBudget }, (_, idx) => keySpace - 1 - idx),
      },
      {
        name: 'transcript_indexed_b',
        fn: (tr) => {
          let seed = 0
          for (let i = 0; i < tr.length; i += 1) {
            seed = (seed * 3 + (tr[i]! ? 1 : 0)) % keySpace
          }
          return Array.from({ length: cfg.inversionBudget }, (_, idx) => (seed + idx * 7) % keySpace)
        },
      },
    ]

    for (const solverSpec of solvers) {
      const witness = verifyInversionResistanceExhaustively({
        keyBits: cfg.keyBits,
        rounds: cfg.rounds,
        maximumScore: cfg.maximumScore,
        initialScore: 0n,
        promotionMargin: cfg.promotionMargin,
        inversionBudget: cfg.inversionBudget,
        proposerForKey,
        inversionSolver: solverSpec.fn,
      })

      check(
        witness.boundSatisfied,
        `exhaustive resistance holds for keyBits=${cfg.keyBits} solver=${solverSpec.name}`,
      )
      check(
        BigInt(witness.strictlyUninvertedKeyCount) >= witness.theoreticalUninvertedLowerBound,
        `uninverted count ${witness.strictlyUninvertedKeyCount} >= bound ${witness.theoreticalUninvertedLowerBound.toString()}`,
      )
      check(
        witness.observedDistinctTranscriptCount >= 4 &&
          witness.observedDistinctTranscriptCount === cfg.expectedTranscripts &&
          witness.observedDistinctTranscriptCount <= Number(witness.transcriptBound),
        `non-degenerate transcript branching: observed=${witness.observedDistinctTranscriptCount} (expected ${cfg.expectedTranscripts}, >= 4, <= (T+1)^K=${witness.transcriptBound.toString()})`,
      )
      check(
        witness.witnessFiberSize > cfg.inversionBudget,
        `witness fiber size ${witness.witnessFiberSize} > budget ${cfg.inversionBudget}`,
      )
      check(witness.collisionPair !== null, `transcript collision pair found for keyBits=${cfg.keyBits}`)
      if (witness.collisionPair !== null) {
        const [k1, k2] = witness.collisionPair
        check(k1 !== k2, 'collision keys are strictly distinct')
        const tr1 = runBlumHardtLadder(cfg.maximumScore, cfg.promotionMargin, 0n, proposerForKey(k1), cfg.rounds).transcript
        const tr2 = runBlumHardtLadder(cfg.maximumScore, cfg.promotionMargin, 0n, proposerForKey(k2), cfg.rounds).transcript
        check(formatBits(tr1) === formatBits(tr2), 'collision keys emit identical 1-bit ladder transcripts')
      }

      if (solverSpec.name === 'transcript_indexed_b') {
        fiberSummaries.push(
          `k=${cfg.keyBits}:tr=${witness.observedDistinctTranscriptCount}/${witness.transcriptBound.toString()}:uninv=${witness.strictlyUninvertedKeyCount}>=${witness.theoreticalUninvertedLowerBound.toString()}:fiber=${witness.witnessFiberSize}>${cfg.inversionBudget}`,
        )
      }
    }
  }

  /* ==========================================================================
   * 6. Constructive Small-Seed Key-Recovery Overfitting Converse
   * ======================================================================== */
  let totalSmallKeysRecovered = 0
  let totalCompromisedCorrect = 0
  let totalFreshCorrect = 0
  const batchSize = 16

  for (let keyBits = 1; keyBits <= 5; keyBits += 1) {
    const keySpace = 1 << keyBits
    const futureRound = keyBits + 7

    for (let targetKey = 0; targetKey < keySpace; targetKey += 1) {
      const attack = runSmallSeedInversionAttack({
        keyBits,
        inversionBudget: keySpace,
        targetKey,
        futureRound,
        batchSize,
      })
      check(attack.exactKeyRecovered && attack.recoveredKey === targetKey, `recovered exact key ${targetKey} (keyBits=${keyBits})`)
      check(attack.freshKey !== targetKey, `freshKey != targetKey (keyBits=${keyBits}, key=${targetKey})`)
      check(attack.compromisedBatchScore === batchSize, `100% score on compromised key ${targetKey}`)
      check(attack.freshBatchScore === 0, `0% score on fresh independent key ${attack.freshKey}`)

      totalSmallKeysRecovered += 1
      totalCompromisedCorrect += attack.compromisedBatchScore
      totalFreshCorrect += attack.freshBatchScore
    }
  }

  check(totalSmallKeysRecovered === 62, 'exhaustively recovered all 2+4+8+16+32 = 62 keys across keyBits 1..5')
  check(totalCompromisedCorrect === 62 * batchSize, '100% aggregate accuracy on compromised generator keys')
  check(totalFreshCorrect === 0, '0% aggregate accuracy on fresh independent generator keys')

  // Negative control: insufficient inversionBudget fails closed (returns null)
  const obsKey15 = generateSmallSeedLadderTranscript(4, 15)
  check(invertSmallSeedGenerator(4, 15, obsKey15) === null, 'budget 15 < 16 fails to invert key 15')
  check(invertSmallSeedGenerator(4, 16, obsKey15) === 15, 'budget 16 recovers exact key 15')
  check(freshIndependentKey(4, 15) === 0, 'freshIndependentKey wraps mod 16 cleanly')
  check(
    scoreSmallSeedHoldoutBatch(4, 15, 15, 10, 8) === 8 &&
      scoreSmallSeedHoldoutBatch(4, 0, 15, 10, 8) === 0,
    'direct batch score check: 8/8 compromised vs 0/8 fresh',
  )
  check(smallSeedHoldoutLabel(4, 5, 0, 0) === true && smallSeedHoldoutLabel(4, 5, 1, 0) === false, 'smallSeedHoldoutLabel bit extraction exact')

  /* ==========================================================================
   * 7. Fail-Closed RangeError Input Validation Guards
   * ======================================================================== */
  checkRangeError(() => generateBinaryDeBruijnCycle(0), 'De Bruijn order=0')
  checkRangeError(() => generateBinaryDeBruijnCycle(7), 'De Bruijn order=7')
  checkRangeError(() => generateBinaryDeBruijnCycle(-1), 'De Bruijn order=-1')
  checkRangeError(() => createPeriodicStrategy([]), 'empty periodic cycle')
  checkRangeError(() => createTruthTableWindowOpponent(0, 0), 'windowSize=0')
  checkRangeError(() => createTruthTableWindowOpponent(4, 0), 'windowSize=4')
  checkRangeError(() => createTruthTableWindowOpponent(1, 4), 'truthTableMask out of bounds')
  checkRangeError(() => simulateRepeatedMatchingPennies(metaAgent, metaAgent, -1), 'negative horizon')
  checkRangeError(
    () => evaluatePeriodicStrategyAgainstAllWindowOpponents(cycleOrder2, 1, 0, 1),
    'periods=0',
  )
  checkRangeError(
    () => evaluatePeriodicStrategyAgainstAllWindowOpponents(cycleOrder2, 2, 1, 1),
    'startRound < windowSize',
  )
  checkRangeError(
    () => buildDeBruijnExploitOpponent([false, true, false, true], 2),
    'exploit on invalid De Bruijn cycle',
  )
  checkRangeError(
    () => evaluateCoAdaptiveMetaAgentAgainstAllWindow1Opponents(6),
    'coAdaptive horizon < 7',
  )
  checkRangeError(() => exactPowBigInt(-1n, 2n), 'negative base in exactPowBigInt')
  checkRangeError(() => exactPowBigInt(2n, -1n), 'negative exponent in exactPowBigInt')
  checkRangeError(() => smallestPowerOfTwoStrictlyAbove(-1n), 'negative threshold')
  checkRangeError(
    () =>
      evaluateGeneratorInversionSecurityBound({
        keyBits: 8n,
        rounds: 4n,
        maximumScore: 10n,
        initialScore: 0n,
        promotionMargin: 0n,
        inversionBudget: 1n,
      }),
    'promotionMargin=0',
  )
  checkRangeError(
    () =>
      evaluateGeneratorInversionSecurityBound({
        keyBits: 8n,
        rounds: 4n,
        maximumScore: 5n,
        initialScore: 10n,
        promotionMargin: 1n,
        inversionBudget: 1n,
      }),
    'initialScore > maximumScore',
  )
  checkRangeError(
    () =>
      verifyInversionResistanceExhaustively({
        keyBits: 4,
        rounds: 4,
        maximumScore: 10n,
        initialScore: 0n,
        promotionMargin: 10n,
        inversionBudget: 4,
        proposerForKey: () => () => 0n,
        inversionSolver: () => [0, 1, 2, 3, 4],
      }),
    'entropy violated / solver over budget',
  )
  checkRangeError(
    () =>
      verifyInversionResistanceExhaustively({
        keyBits: 6,
        rounds: 4,
        maximumScore: 10n,
        initialScore: 0n,
        promotionMargin: 10n,
        inversionBudget: 2,
        proposerForKey: () => () => 0n,
        inversionSolver: () => [0, 1, 2],
      }),
    'inversionSolver exceeding inversionBudget fails closed',
  )
  checkRangeError(
    () =>
      runSmallSeedInversionAttack({
        keyBits: 4,
        inversionBudget: 16,
        targetKey: 16,
        futureRound: 4,
        batchSize: 8,
      }),
    'targetKey out of range',
  )
  checkRangeError(
    () =>
      runSmallSeedInversionAttack({
        keyBits: 4,
        inversionBudget: 16,
        targetKey: 0,
        futureRound: 3,
        batchSize: 8,
      }),
    'futureRound < keyBits',
  )

  return {
    deBruijnPeriods: periodsSummary.join(','),
    deBruijnOrder2Bits: formatBits(cycleOrder2),
    deBruijnOrder3Bits: formatBits(cycleOrder3),
    exhaustiveWindowSweeps: sweepSummaries.join(' | '),
    converseExploitSummary: converseSummaries.join(' | '),
    fsmCollisionSummary: fsmSummaries.join(' | '),
    coAdaptiveSummary: coAdaptiveSummaries.join(' | '),
    securityBoundSummary: boundSummaries.join(' | '),
    exhaustiveFiberSummary: fiberSummaries.join(' | '),
    smallSeedAttackSummary: `recovered=${totalSmallKeysRecovered}/62:compromised=${totalCompromisedCorrect}/${62 * batchSize}:fresh=${totalFreshCorrect}/${62 * batchSize}`,
  }
}

function main(): void {
  const pass1 = runVerificationPass()
  const assertionsAfterPass1 = assertions
  const pass2 = runVerificationPass()

  nodeAssert.deepStrictEqual(pass1, pass2)
  check(assertions === assertionsAfterPass1 * 2, 'dual-pass assertion count parity')
  check(assertions >= 200, `assertion count ${assertions} >= 200`)

  console.log('PASS test/verify/bounded-adversary-and-holdout.ts')
  console.log(`  De Bruijn cycles        | ${pass1.deBruijnPeriods} | B2=${pass1.deBruijnOrder2Bits} | B3=${pass1.deBruijnOrder3Bits}`)
  console.log(`  Bounded-history escape  | ${pass1.exhaustiveWindowSweeps}`)
  console.log(`  Capacity converse       | ${pass1.converseExploitSummary}`)
  console.log(`  FSM pigeonhole          | ${pass1.fsmCollisionSummary}`)
  console.log(`  Co-adaptive separation  | ${pass1.coAdaptiveSummary}`)
  console.log(`  Holdout entropy bounds  | ${pass1.securityBoundSummary}`)
  console.log(`  Exhaustive fiber proof  | ${pass1.exhaustiveFiberSummary}`)
  console.log(`  Small-seed attack       | ${pass1.smallSeedAttackSummary}`)
  console.log(
    `DISCLOSURE | k_continuous=0 | k_discrete=13 (de_bruijn_orders=1..6,window_sizes=1..3,sweep_periods=1/2/3,sweep_start_offsets=0/1/2,converse_horizons=1/order/17/64,fsm_sizes=1/3/5/7/13,coadaptive_horizons=7/15/40/100,bound_key_bits=12/64/256,exhaustive_key_bits=6/8/10,exhaustive_rounds=4/5/6,exhaustive_budgets=4/4/8,small_seed_key_bits=1..5,small_seed_batch_size=16) | assertions=${assertions} | dual_pass_bit_identical=true`,
  )
}

main()
