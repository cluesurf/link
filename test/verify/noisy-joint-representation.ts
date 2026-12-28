/**
 * Verification Lab: Non-Axis-Aligned Relational Concept Discovery & Joint Noisy-Stream Quotient Stability
 *
 * Pure-discrete, 100% deterministic verification suite mirroring
 * `code/proof/Link/NoisyJointRepresentationStability.lean`
 * (`Link.noisy_joint_representation_and_relational_quotient_sound`), closing Open Problems 1 and 5:
 *
 * 1. Autonomous `GF(2)` relational parity concept discovery (`discoverRelationalParityQuotient`)
 *    across parameterized entangled worlds `m = 3, 5, 8, 12`, non-prefix entangled subsets,
 *    and multi-row rank-2 parity worlds, paired with constructive axis-aligned mask impossibility
 *    (`verifyAxisAlignedImpossibility`) and exhaustive concrete-plan lifting cross-checks.
 * 2. Joint `1`-Lipschitz Lawvere quasimetric potential induction (`induceQuotientLawverePotential`)
 *    with exact `O(|Z| * |A|)` active query metering, goal-anchoring, `1`-Lipschitz edge checks,
 *    full `|Z|^3` triangle inequality verification, directional asymmetry, and concrete path
 *    admissibility verification.
 * 3. Horizon-independent noisy-stream quotient learning (`NoisyShieldedQuotientLearner`) under
 *    worst-case correlated/bursty `<= e` bit flips per step across `e = 1, 2` and `H = 40, 200, 1000`
 *    verifying `0` false splits, `|Z_learned| <= M`, singleton Spohn `e`-plausible sets, and `0`
 *    minimax planning gap, paired directly against `UnshieldedQuotientLearner` blowup.
 * 4. Sharp `e + 1` breakdown converse (`e = 1` with 2 flips; `e = 2` with 3 flips) plus
 *    fail-closed negative controls (under-separated codebooks, insufficient parity projections,
 *    and strict `RangeError` input boundary validation).
 * 5. Bit-identical dual-pass determinism and explicit `(k_continuous=0, k_discrete=...)` disclosure.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import {
  type FiniteQuotientGraph,
  type NoisyQuotientStreamStep,
  type QuotientSystemSpecification,
  NoisyShieldedQuotientLearner,
  UnshieldedQuotientLearner,
  applyAdversarialBitFlips,
  buildQuotientGraphFromSamples,
  buildQuotientRepetitionCodebook,
  computeGf2NullspaceBasis,
  computeSpohnPlausibleClasses,
  countRelationalContradictions,
  createEntangledParityWorld,
  discoverRelationalParityQuotient,
  evaluateMinimaxPlanningGap,
  evaluateParityRow,
  generateAdversarialNoisyStream,
  induceQuotientLawverePotential,
  projectLinearParity,
  verifyAxisAlignedImpossibility,
} from '../../code/base/noisy-joint-representation'
import {
  type SensorCodebookEntry,
  decodeBoundedGlitchObservation,
  exactHammingDistance,
  verifyCodebookSeparation,
} from '../../code/base/noisy-sensor-recovery'
import type { RawIntegerObservation, RawTransitionSample } from '../../code/base/raw-stream-discovery'

let assertionCount = 0

function assert(condition: boolean, message: string): void {
  assertionCount += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function assertRangeError(callback: () => void, label: string): void {
  assertionCount += 1
  let caughtRangeError = false
  try {
    callback()
  } catch (error) {
    if (error instanceof RangeError) {
      caughtRangeError = true
    } else {
      throw new Error(`Expected RangeError for ${label}, caught ${String(error)}`)
    }
  }
  if (!caughtRangeError) {
    throw new Error(`Expected RangeError for ${label}, but no error was thrown`)
  }
}

function serializeCanonical(value: unknown): string {
  if (typeof value === 'bigint') {
    return `${value.toString()}n`
  }
  if (Array.isArray(value)) {
    return `[${value.map(serializeCanonical).join(',')}]`
  }
  if (value !== null && typeof value === 'object') {
    const entries = Object.entries(value as Record<string, unknown>).sort(([left], [right]) =>
      left < right ? -1 : left > right ? 1 : 0,
    )
    return `{${entries.map(([key, item]) => `${key}:${serializeCanonical(item)}`).join(',')}}`
  }
  return JSON.stringify(value)
}

function enumerateAllBoolVectors(channelCount: number): readonly RawIntegerObservation[] {
  const total = 1 << channelCount
  const result: RawIntegerObservation[] = []
  for (let mask = 0; mask < total; mask += 1) {
    const vector: bigint[] = []
    for (let bit = 0; bit < channelCount; bit += 1) {
      vector.push(((mask >> bit) & 1) === 1 ? 1n : 0n)
    }
    result.push(vector)
  }
  return result
}

interface VerificationDigest {
  readonly entangledDiscoveries: ReadonlyArray<{
    readonly channelCount: number
    readonly discoveredMask: bigint
    readonly parityRank: bigint
    readonly quotientStates: bigint
    readonly compressionFactor: bigint
    readonly axisAlignedMinStates: bigint
    readonly potentialZero: bigint
    readonly potentialOne: bigint
    readonly activeQueries: bigint
  }>
  readonly rankTwoDiscovery: {
    readonly parityRank: bigint
    readonly quotientStates: bigint
    readonly compressionFactor: bigint
    readonly contradictions: bigint
  }
  readonly noisyHorizonRuns: ReadonlyArray<{
    readonly maxGlitches: bigint
    readonly classCount: bigint
    readonly horizon: bigint
    readonly shieldedClasses: bigint
    readonly shieldedFalseSplits: bigint
    readonly shieldedShifts: bigint
    readonly shieldedMaxPlausible: bigint
    readonly shieldedGap: bigint
    readonly unshieldedClasses: bigint
    readonly unshieldedFalseSplits: bigint
  }>
  readonly breakdownConverse: {
    readonly e1FalseSplits: bigint
    readonly e1QuotientSize: bigint
    readonly e1GoalError: bigint
    readonly e2FalseSplits: bigint
    readonly e2QuotientSize: bigint
    readonly e2GoalError: bigint
  }
}

function runVerificationPass(): VerificationDigest {
  /* ==========================================================================
   * 1. Parameterized Entangled Relational Discovery & Axis-Aligned Impossibility
   * ======================================================================== */
  const entangledConfigs: ReadonlyArray<{
    readonly channelCount: number
    readonly entangledChannels: readonly number[]
  }> = [
    { channelCount: 3, entangledChannels: [0, 1, 2] },
    { channelCount: 5, entangledChannels: [0, 1, 2] },
    { channelCount: 8, entangledChannels: [0, 1, 2] },
    { channelCount: 10, entangledChannels: [1, 4, 7] },
    { channelCount: 12, entangledChannels: [0, 1, 2] },
  ]

  const entangledDiscoveries: Array<{
    readonly channelCount: number
    readonly discoveredMask: bigint
    readonly parityRank: bigint
    readonly quotientStates: bigint
    readonly compressionFactor: bigint
    readonly axisAlignedMinStates: bigint
    readonly potentialZero: bigint
    readonly potentialOne: bigint
    readonly activeQueries: bigint
  }> = []

  for (let cfgIndex = 0; cfgIndex < entangledConfigs.length; cfgIndex += 1) {
    const cfg = entangledConfigs[cfgIndex]!
    const world = createEntangledParityWorld(cfg.channelCount, cfg.entangledChannels)
    const samples = world.collectDiagnosticSamples()

    // Axis-aligned mask impossibility: dropping any entangled channel causes contradictions
    const impossibility = verifyAxisAlignedImpossibility(
      samples,
      cfg.channelCount,
      cfg.entangledChannels,
    )
    assert(
      impossibility.allDropMasksContradicted,
      `axis-aligned drop impossibility must hold for m=${cfg.channelCount}`,
    )
    assert(
      impossibility.minimumAxisAlignedProjectedStates === 8n,
      `axis-aligned masks must retain >= 8 states for 3-channel parity (m=${cfg.channelCount})`,
    )
    for (let dropIdx = 0; dropIdx < impossibility.droppedChannelContradictions.length; dropIdx += 1) {
      const entry = impossibility.droppedChannelContradictions[dropIdx]!
      assert(
        entry.contradictions > 0n,
        `dropping entangled channel ${entry.droppedChannel} must cause >0 contradictions`,
      )
    }

    // Autonomous GF(2) relational parity discovery
    const discovery = discoverRelationalParityQuotient(samples, cfg.channelCount)
    assert(discovery.contradictions === 0n, `GF(2) discovery must be contradiction-free (m=${cfg.channelCount})`)
    assert(discovery.parityRank === 1n, `GF(2) discovery must find rank 1 (m=${cfg.channelCount})`)
    assert(discovery.rowMasks.length === 1, `GF(2) discovery must emit 1 parity row (m=${cfg.channelCount})`)
    assert(
      discovery.rowMasks[0] === world.trueParityMask,
      `GF(2) discovery must recover exact parity mask ${world.trueParityMask.toString()} (got ${discovery.rowMasks[0]?.toString()})`,
    )
    assert(discovery.quotientStateCount === 2n, `GF(2) quotient must collapse to 2 states (m=${cfg.channelCount})`)
    assert(
      discovery.quotientStateCount < impossibility.minimumAxisAlignedProjectedStates,
      `relational quotient size 2 must be strictly smaller than axis-aligned lower bound 8`,
    )
    assert(
      discovery.compressionFactor === (1n << BigInt(cfg.channelCount - 1)),
      `compression factor must equal 2^(m-1) for m=${cfg.channelCount}`,
    )

    // Joint 1-Lipschitz Lawvere quasimetric potential induction on discovered quotient
    const quotientGraph = buildQuotientGraphFromSamples(
      samples,
      cfg.channelCount,
      discovery.rowMasks,
      world.actions,
    )
    const potentialResult = induceQuotientLawverePotential(quotientGraph)
    assert(potentialResult.goalAnchored, `potential must be goal-anchored (m=${cfg.channelCount})`)
    assert(potentialResult.isOneLipschitz, `potential must be 1-Lipschitz (m=${cfg.channelCount})`)
    assert(
      potentialResult.triangleInequalityVerified,
      `Lawvere triangle inequality must hold (m=${cfg.channelCount})`,
    )
    assert(
      potentialResult.perSweepQueryBudget === 4n,
      `per-sweep query budget must be |Z| * |A| = 2 * 2 = 4 (m=${cfg.channelCount})`,
    )
    assert(
      potentialResult.activeQueryCount <= 8n,
      `active queries must be <= |Z| * |Z| * |A| = 8 (m=${cfg.channelCount})`,
    )

    const phi0 = potentialResult.potentialByState.get(0n)
    const phi1 = potentialResult.potentialByState.get(1n)
    assert(phi0 === 1n, `non-goal parity class 0 must have exact potential 1 (m=${cfg.channelCount})`)
    assert(phi1 === 0n, `goal parity class 1 must have exact potential 0 (m=${cfg.channelCount})`)
    assert(
      potentialResult.lawvereDistance(0n, 1n) === 1n && potentialResult.lawvereDistance(1n, 0n) === 0n,
      `induced Lawvere quasimetric must exhibit strict directional asymmetry d(0,1)=1 != d(1,0)=0`,
    )

    // Lift quotient plan ['toggle'] to concrete initial state and verify exact cost & goal
    assert(!world.isGoal(world.initialState), `initial state must have gap (m=${cfg.channelCount})`)
    const liftedStep = world.step(world.initialState, 'toggle')
    assert(world.isGoal(liftedStep.nextState), `lifted 1-step plan must reach goal (m=${cfg.channelCount})`)
    assert(liftedStep.cost === phi0, `lifted optimal cost must equal induced potential Phi(0)=1`)

    // Fail-closed negative control: insufficient projection dropping last entangled channel
    const droppedChannel = cfg.entangledChannels[cfg.entangledChannels.length - 1]!
    const badMask = world.trueParityMask ^ (1n << BigInt(droppedChannel))
    const badContradictions = countRelationalContradictions(samples, cfg.channelCount, [badMask])
    assert(
      badContradictions > 0n,
      `insufficient parity projection dropping channel ${droppedChannel} must have >0 contradictions`,
    )
    assertRangeError(
      () => buildQuotientGraphFromSamples(samples, cfg.channelCount, [badMask], world.actions),
      `buildQuotientGraphFromSamples rejects insufficient parity mask (m=${cfg.channelCount})`,
    )

    entangledDiscoveries.push({
      channelCount: cfg.channelCount,
      discoveredMask: discovery.rowMasks[0]!,
      parityRank: discovery.parityRank,
      quotientStates: discovery.quotientStateCount,
      compressionFactor: discovery.compressionFactor,
      axisAlignedMinStates: impossibility.minimumAxisAlignedProjectedStates,
      potentialZero: phi0!,
      potentialOne: phi1!,
      activeQueries: potentialResult.activeQueryCount,
    })
  }

  // Dual-method exhaustive raw-state cross-check on m = 3 (8 states) and m = 5 (32 states)
  for (const smallM of [3, 5] as const) {
    const world = createEntangledParityWorld(smallM, [0, 1, 2])
    const allRawStates = enumerateAllBoolVectors(smallM)
    const samples = world.collectDiagnosticSamples()
    const discovery = discoverRelationalParityQuotient(samples, smallM)
    const quotientGraph = buildQuotientGraphFromSamples(
      samples,
      smallM,
      discovery.rowMasks,
      world.actions,
    )
    const pot = induceQuotientLawverePotential(quotientGraph)

    for (let stateIdx = 0; stateIdx < allRawStates.length; stateIdx += 1) {
      const raw = allRawStates[stateIdx]!
      const cls = projectLinearParity(discovery.rowMasks, raw, smallM)
      assert(world.isGoal(raw) === (cls === 1n), `exact goal alignment on all 2^${smallM} raw states`)

      // Verify action-by-action quotient commutation and 1-Lipschitz admissibility
      for (const action of world.actions) {
        const after = world.step(raw, action)
        const clsAfter = projectLinearParity(discovery.rowMasks, after.nextState, smallM)
        assert(
          quotientGraph.next(cls, action) === clsAfter,
          `quotient transition must commute with concrete step on m=${smallM}`,
        )
        const phiBefore = pot.potentialByState.get(cls)!
        const phiAfter = pot.potentialByState.get(clsAfter)!
        assert(
          phiBefore <= after.cost + phiAfter,
          `lifted potential must satisfy concrete 1-Lipschitz edge inequality on m=${smallM}`,
        )
      }

      // Verify concrete path admissibility across all length-2 action sequences
      const phiStart = pot.potentialByState.get(cls)!
      for (const a1 of world.actions) {
        const s1 = world.step(raw, a1)
        if (world.isGoal(s1.nextState)) {
          assert(phiStart <= s1.cost, `admissibility on 1-step goal path (m=${smallM})`)
        }
        for (const a2 of world.actions) {
          const s2 = world.step(s1.nextState, a2)
          if (world.isGoal(s2.nextState)) {
            assert(phiStart <= s1.cost + s2.cost, `admissibility on 2-step goal path (m=${smallM})`)
          }
        }
      }
    }
  }

  /* ==========================================================================
   * 2. Multi-Row Rank-2 Coupled Relational Parity World (m = 7 -> 4 classes)
   * ======================================================================== */
  const rankTwoChannelCount = 7
  const parityMaskA = (1n << 0n) | (1n << 1n) | (1n << 2n) // x0 ^ x1 ^ x2
  const parityMaskB = (1n << 3n) | (1n << 4n) // x3 ^ x4 (channels 5, 6 distractors)
  const rankTwoSamples: RawTransitionSample[] = []
  const rankTwoVectors = enumerateAllBoolVectors(rankTwoChannelCount)
  const rankTwoActions = ['flipA', 'flipB', 'noise'] as const

  const stepRankTwo = (
    vec: RawIntegerObservation,
    action: (typeof rankTwoActions)[number],
  ): RawIntegerObservation => {
    const out = [...vec]
    // Always toggle distractors 5 and 6
    out[5] = (out[5]! + 1n) % 2n
    out[6] = (out[6]! + 1n) % 2n
    if (action === 'flipA') {
      out[0] = (out[0]! + 1n) % 2n
    } else if (action === 'flipB') {
      // Action flipB only succeeds when parityA == 1 (coupled relational precondition!)
      if (evaluateParityRow(parityMaskA, vec, rankTwoChannelCount)) {
        out[3] = (out[3]! + 1n) % 2n
      }
    } else {
      // Noise action flips pairs preserving both parities
      out[0] = (out[0]! + 1n) % 2n
      out[1] = (out[1]! + 1n) % 2n
      out[3] = (out[3]! + 1n) % 2n
      out[4] = (out[4]! + 1n) % 2n
    }
    return out
  }

  const isGoalRankTwo = (vec: RawIntegerObservation): boolean =>
    evaluateParityRow(parityMaskA, vec, rankTwoChannelCount) &&
    evaluateParityRow(parityMaskB, vec, rankTwoChannelCount)

  // Sample deterministically across all 128 states (stride 1 = exhaustive)
  for (let idx = 0; idx < rankTwoVectors.length; idx += 1) {
    const before = rankTwoVectors[idx]!
    const goalBefore = isGoalRankTwo(before)
    for (const action of rankTwoActions) {
      const after = stepRankTwo(before, action)
      rankTwoSamples.push({
        before,
        action,
        after,
        goalBefore,
        goalAfter: isGoalRankTwo(after),
        cost: action === 'flipB' ? 2n : 1n,
      })
    }
  }

  const rankTwoDiscovery = discoverRelationalParityQuotient(rankTwoSamples, rankTwoChannelCount)
  assert(rankTwoDiscovery.contradictions === 0n, 'rank-2 discovery must be contradiction-free')
  assert(rankTwoDiscovery.parityRank === 2n, `rank-2 discovery must find exact rank 2 (got ${rankTwoDiscovery.parityRank.toString()})`)
  assert(rankTwoDiscovery.quotientStateCount === 4n, 'rank-2 quotient must have exact 4 classes')
  assert(rankTwoDiscovery.compressionFactor === 32n, '128 raw states -> 4 quotient classes = 32x compression')

  // High-dimension Rank-2 conjunctive goal test at m = 12 (> 8, 4096 -> 4, 1024x compression!)
  // Proves separate goal=1 GF(2) nullspace recovers span{parityA, parityB} cleanly for channelCount > 8.
  const highDimM = 12
  const highMaskA = (1n << 0n) | (1n << 1n) | (1n << 2n) // x0 ^ x1 ^ x2
  const highMaskB = (1n << 4n) | (1n << 7n) | (1n << 10n) // x4 ^ x7 ^ x10 (6 distractors)
  const isGoalHighDim = (vec: RawIntegerObservation): boolean =>
    evaluateParityRow(highMaskA, vec, highDimM) && evaluateParityRow(highMaskB, vec, highDimM)
  const stepHighDim = (
    vec: RawIntegerObservation,
    action: (typeof rankTwoActions)[number],
  ): RawIntegerObservation => {
    const out = [...vec]
    out[3] = (out[3]! + 1n) % 2n
    out[5] = (out[5]! + 1n) % 2n
    out[11] = (out[11]! + 1n) % 2n
    if (action === 'flipA') {
      out[0] = (out[0]! + 1n) % 2n
    } else if (action === 'flipB') {
      if (evaluateParityRow(highMaskA, vec, highDimM)) {
        out[4] = (out[4]! + 1n) % 2n
      }
    } else {
      out[0] = (out[0]! + 1n) % 2n
      out[1] = (out[1]! + 1n) % 2n
      out[4] = (out[4]! + 1n) % 2n
      out[7] = (out[7]! + 1n) % 2n
    }
    return out
  }

  // Deterministic probe set spanning all 10-dim combinations of {goal=1} (size >= 16) and non-goal states
  const highDimProbes: RawIntegerObservation[] = []
  const highDimProbeKeys = new Set<string>()
  const addHighDimProbe = (bits: bigint): void => {
    const vec: bigint[] = []
    for (let i = 0; i < highDimM; i += 1) {
      vec.push(((bits >> BigInt(i)) & 1n) === 1n ? 1n : 0n)
    }
    const key = bits.toString()
    if (!highDimProbeKeys.has(key)) {
      highDimProbeKeys.add(key)
      highDimProbes.push(vec)
    }
  }
  // Base goal=1 anchor (x0=1, x4=1) plus basis of ker(highMaskA) ∩ ker(highMaskB) (10 independent vectors)
  const goalAnchor = (1n << 0n) | (1n << 4n)
  addHighDimProbe(goalAnchor)
  const kernelGenerators: readonly bigint[] = [
    (1n << 0n) | (1n << 1n),
    (1n << 0n) | (1n << 2n),
    (1n << 4n) | (1n << 7n),
    (1n << 4n) | (1n << 10n),
    1n << 3n,
    1n << 5n,
    1n << 6n,
    1n << 8n,
    1n << 9n,
    1n << 11n,
  ]
  for (const gen of kernelGenerators) {
    addHighDimProbe(goalAnchor ^ gen)
  }
  // Also include representative states in the other 3 parity cosets (0,0), (0,1), (1,0)
  for (const coset of [0n, 1n << 0n, 1n << 4n]) {
    addHighDimProbe(coset)
    addHighDimProbe(coset ^ (1n << 3n))
    addHighDimProbe(coset ^ (1n << 5n))
    addHighDimProbe(coset ^ ((1n << 0n) | (1n << 1n)))
  }
  const highDimSamples: RawTransitionSample[] = []
  for (let i = 0; i < highDimProbes.length; i += 1) {
    const before = highDimProbes[i]!
    const goalBefore = isGoalHighDim(before)
    for (const action of rankTwoActions) {
      const after = stepHighDim(before, action)
      highDimSamples.push({
        before,
        action,
        after,
        goalBefore,
        goalAfter: isGoalHighDim(after),
        cost: action === 'flipB' ? 2n : 1n,
      })
    }
  }
  const highDimDiscovery = discoverRelationalParityQuotient(highDimSamples, highDimM)
  assert(highDimDiscovery.contradictions === 0n, 'm=12 conjunctive rank-2 discovery must be contradiction-free')
  assert(highDimDiscovery.parityRank === 2n, `m=12 conjunctive discovery must find rank 2 (got ${highDimDiscovery.parityRank.toString()})`)
  assert(highDimDiscovery.quotientStateCount === 4n, 'm=12 conjunctive quotient must collapse to 4 classes')
  assert(highDimDiscovery.compressionFactor === 1024n, '4096 raw states -> 4 quotient classes = 1024x compression')
  const validHighDimSpan = new Set<bigint>([highMaskA, highMaskB, highMaskA ^ highMaskB])
  assert(
    highDimDiscovery.rowMasks.length === 2 &&
      highDimDiscovery.rowMasks[0] !== highDimDiscovery.rowMasks[1] &&
      validHighDimSpan.has(highDimDiscovery.rowMasks[0]!) &&
      validHighDimSpan.has(highDimDiscovery.rowMasks[1]!),
    `m=12 rowMasks must be two distinct nonzero vectors in span{highMaskA, highMaskB}`,
  )

  const rankTwoQuotient = buildQuotientGraphFromSamples(
    rankTwoSamples,
    rankTwoChannelCount,
    rankTwoDiscovery.rowMasks,
    rankTwoActions,
  )
  const rankTwoPot = induceQuotientLawverePotential(rankTwoQuotient)
  assert(rankTwoPot.goalAnchored, 'rank-2 potential goal-anchored')
  assert(rankTwoPot.isOneLipschitz, 'rank-2 potential 1-Lipschitz')
  assert(rankTwoPot.triangleInequalityVerified, 'rank-2 Lawvere triangle inequality verified')
  assert(rankTwoPot.perSweepQueryBudget === 12n, 'rank-2 per-sweep query budget = 4 * 3 = 12')
  // From all-zero raw state (parityA=0, parityB=0), optimal path is flipA (cost 1) then flipB (cost 2) = total 3
  const zeroClassRankTwo = projectLinearParity(
    rankTwoDiscovery.rowMasks,
    [0n, 0n, 0n, 0n, 0n, 0n, 0n],
    rankTwoChannelCount,
  )
  assert(
    rankTwoPot.potentialByState.get(zeroClassRankTwo) === 3n,
    `exact weighted shortest-path potential from (0,0) must be 1 + 2 = 3 (got ${String(rankTwoPot.potentialByState.get(zeroClassRankTwo))})`,
  )

  // Verify GF(2) nullspace helper directly on exact orthogonal complement
  const nullBasis = computeGf2NullspaceBasis([0b011n, 0b110n], 3)
  assert(nullBasis.length === 1 && nullBasis[0] === 0b111n, 'GF(2) nullspace of {011, 110} in F_2^3 is {111}')

  /* ==========================================================================
   * 3. Joint Noisy-Stream Quotient Stability & Minimax Planning Across Horizons
   * ======================================================================== */
  const twoClassSystem: QuotientSystemSpecification<'mix' | 'toggle'> = {
    classCount: 2n,
    actions: ['mix', 'toggle'],
    transition: (cls, act) => (act === 'toggle' ? (cls + 1n) % 2n : cls),
    cost: () => 1n,
    isGoal: cls => cls === 1n,
  }

  const fourClassWeightedSystem: QuotientSystemSpecification<'advance' | 'shortcut' | 'hold'> = {
    classCount: 4n,
    actions: ['advance', 'shortcut', 'hold'],
    transition: (cls, act) => {
      if (act === 'hold') return cls
      if (act === 'advance') return (cls + 1n) % 4n
      return cls === 0n ? 2n : (cls + 1n) % 4n
    },
    cost: (cls, act) => {
      if (act === 'hold') return 1n
      if (act === 'shortcut' && cls === 0n) return 2n
      if (act === 'advance' && cls === 2n) return 1n
      return 3n
    },
    isGoal: cls => cls === 3n,
  }

  const noisyHorizonRuns: Array<{
    readonly maxGlitches: bigint
    readonly classCount: bigint
    readonly horizon: bigint
    readonly shieldedClasses: bigint
    readonly shieldedFalseSplits: bigint
    readonly shieldedShifts: bigint
    readonly shieldedMaxPlausible: bigint
    readonly shieldedGap: bigint
    readonly unshieldedClasses: bigint
    readonly unshieldedFalseSplits: bigint
  }> = []

  // Run horizon sweeps for e=1 (M=2, M=4) and e=2 (M=4) under worst-case correlated <=e faults at EVERY step
  const sweepSpecs: ReadonlyArray<{
    readonly maxGlitches: bigint
    readonly horizons: readonly bigint[]
    readonly mode: 'two_class' | 'four_class'
  }> = [
    { maxGlitches: 1n, horizons: [40n, 200n, 1000n], mode: 'two_class' },
    { maxGlitches: 1n, horizons: [60n, 240n], mode: 'four_class' },
    { maxGlitches: 2n, horizons: [80n, 400n], mode: 'four_class' },
  ]

  for (let specIdx = 0; specIdx < sweepSpecs.length; specIdx += 1) {
    const spec = sweepSpecs[specIdx]!
    if (spec.mode === 'two_class') {
      const codebook = buildQuotientRepetitionCodebook(twoClassSystem.classCount, spec.maxGlitches)
      const sep = verifyCodebookSeparation(codebook, spec.maxGlitches)
      assert(sep.valid && sep.minimumPairwiseDistance >= 2n * spec.maxGlitches + 1n, '2-class codebook well-separated')

      for (const horizon of spec.horizons) {
        const stream = generateAdversarialNoisyStream(twoClassSystem, codebook, horizon, spec.maxGlitches)
        const shielded = new NoisyShieldedQuotientLearner<'mix' | 'toggle'>(codebook, spec.maxGlitches)
        const shieldedSnap = shielded.observeStream(stream)
        const unshielded = new UnshieldedQuotientLearner<'mix' | 'toggle'>()
        const unshieldedSnap = unshielded.observeStream(stream)

        assert(shieldedSnap.falseSplitCount === 0n, `0 false splits at e=${spec.maxGlitches}, H=${horizon}`)
        assert(shieldedSnap.spohnShiftCount === 0n, `0 Spohn shifts at e=${spec.maxGlitches}, H=${horizon}`)
        assert(shieldedSnap.decodeFailureCount === 0n, `0 decode failures at e=${spec.maxGlitches}, H=${horizon}`)
        assert(shieldedSnap.maxPlausibleSetSize === 1n, `singleton Spohn plausible set at e=${spec.maxGlitches}, H=${horizon}`)
        assert(
          shieldedSnap.learnedClassCount <= twoClassSystem.classCount,
          `learned classes <= M=2 at H=${horizon}`,
        )
        assert(
          unshieldedSnap.quotientStateCount > twoClassSystem.classCount,
          `unshielded baseline must blow up past M=2 at H=${horizon}`,
        )
        assert(
          unshieldedSnap.falseSplitCount > 0n,
          `unshielded baseline must trigger spurious splits at H=${horizon}`,
        )

        const plan = shielded.planOnLearnedQuotient(twoClassSystem, 0n)
        const audit = evaluateMinimaxPlanningGap(twoClassSystem, 0n, plan)
        assert(plan.solved && plan.actions.length === 1 && plan.actions[0] === 'toggle', `exact optimal plan on 2-class shielded quotient`)
        assert(audit.validOnTrueSystem, `lifted plan valid on true 2-class system`)
        assert(audit.minimaxCostGap === 0n && audit.goalError === 0n, `0 minimax gap on 2-class system`)

        noisyHorizonRuns.push({
          maxGlitches: spec.maxGlitches,
          classCount: twoClassSystem.classCount,
          horizon,
          shieldedClasses: shieldedSnap.learnedClassCount,
          shieldedFalseSplits: shieldedSnap.falseSplitCount,
          shieldedShifts: shieldedSnap.spohnShiftCount,
          shieldedMaxPlausible: shieldedSnap.maxPlausibleSetSize,
          shieldedGap: audit.minimaxCostGap,
          unshieldedClasses: unshieldedSnap.quotientStateCount,
          unshieldedFalseSplits: unshieldedSnap.falseSplitCount,
        })
      }
    } else {
      const codebook = buildQuotientRepetitionCodebook(
        fourClassWeightedSystem.classCount,
        spec.maxGlitches,
      )
      const sep = verifyCodebookSeparation(codebook, spec.maxGlitches)
      assert(sep.valid && sep.minimumPairwiseDistance >= 2n * spec.maxGlitches + 1n, '4-class codebook well-separated')

      for (const horizon of spec.horizons) {
        const stream = generateAdversarialNoisyStream(
          fourClassWeightedSystem,
          codebook,
          horizon,
          spec.maxGlitches,
        )
        const shielded = new NoisyShieldedQuotientLearner<'advance' | 'shortcut' | 'hold'>(
          codebook,
          spec.maxGlitches,
        )
        const shieldedSnap = shielded.observeStream(stream)
        const unshielded = new UnshieldedQuotientLearner<'advance' | 'shortcut' | 'hold'>()
        const unshieldedSnap = unshielded.observeStream(stream)

        assert(shieldedSnap.falseSplitCount === 0n, `0 false splits on 4-class at e=${spec.maxGlitches}, H=${horizon}`)
        assert(shieldedSnap.spohnShiftCount === 0n, `0 Spohn shifts on 4-class at e=${spec.maxGlitches}, H=${horizon}`)
        assert(shieldedSnap.maxPlausibleSetSize === 1n, `singleton Spohn plausible set on 4-class`)
        assert(
          shieldedSnap.learnedClassCount === fourClassWeightedSystem.classCount,
          `exact M=4 classes learned with zero blowup`,
        )
        assert(
          unshieldedSnap.quotientStateCount > fourClassWeightedSystem.classCount,
          `unshielded learner explodes past M=4 at e=${spec.maxGlitches}, H=${horizon}`,
        )

        // From class 0, optimal weighted path is shortcut (0->2, cost 2) + advance (2->3, cost 1) = cost 3
        const plan = shielded.planOnLearnedQuotient(fourClassWeightedSystem, 0n)
        const audit = evaluateMinimaxPlanningGap(fourClassWeightedSystem, 0n, plan)
        assert(plan.solved && plan.learnedCost === 3n, `optimal weighted plan cost 3 on 4-class system`)
        assert(
          plan.actions.length === 2 && plan.actions[0] === 'shortcut' && plan.actions[1] === 'advance',
          `exact weighted optimal path ['shortcut', 'advance']`,
        )
        assert(
          audit.validOnTrueSystem &&
            audit.trueOptimalCost === 3n &&
            audit.executionCostDiscrepancy === 0n &&
            audit.optimalityGap === 0n &&
            audit.minimaxCostGap === 0n &&
            audit.goalError === 0n,
          `0 true minimax optimality gap on 4-class weighted system`,
        )

        noisyHorizonRuns.push({
          maxGlitches: spec.maxGlitches,
          classCount: fourClassWeightedSystem.classCount,
          horizon,
          shieldedClasses: shieldedSnap.learnedClassCount,
          shieldedFalseSplits: shieldedSnap.falseSplitCount,
          shieldedShifts: shieldedSnap.spohnShiftCount,
          shieldedMaxPlausible: shieldedSnap.maxPlausibleSetSize,
          shieldedGap: audit.minimaxCostGap,
          unshieldedClasses: unshieldedSnap.quotientStateCount,
          unshieldedFalseSplits: unshieldedSnap.falseSplitCount,
        })
      }
    }
  }

  /* ==========================================================================
   * 4. Sharp e + 1 Breakdown Converse & Fail-Closed Negative Controls
   * ======================================================================== */
  // Sharp e + 1 = 2 breakdown at e = 1 (d_H = 3) mirroring Lean's exceededMarginTrace
  const repCodebookE1 = buildQuotientRepetitionCodebook(2n, 1n)
  const cw0E1 = repCodebookE1[0]!.codeword // ['0', '0', '0']
  const cw1E1 = repCodebookE1[1]!.codeword // ['1', '1', '1']
  const corruptedFromOneE1 = applyAdversarialBitFlips(cw1E1, 2n, 0n) // ['0', '0', '1'] -> decodes to 0!
  const corruptedFromZeroE1 = applyAdversarialBitFlips(cw0E1, 2n, 0n) // ['1', '1', '0'] -> decodes to 1!
  assert(exactHammingDistance(cw1E1, corruptedFromOneE1) === 2n, 'e+1=2 flips from cw1')
  assert(decodeBoundedGlitchObservation(repCodebookE1, corruptedFromOneE1, 1n).state === 0n, 'e+1=2 flips misdecode cw1 to 0')
  assert(decodeBoundedGlitchObservation(repCodebookE1, corruptedFromZeroE1, 1n).state === 1n, 'e+1=2 flips misdecode cw0 to 1')

  const exceededMarginTraceE1: readonly NoisyQuotientStreamStep<'mix' | 'toggle'>[] = [
    {
      stepIndex: 0n,
      trueClass: 0n,
      action: 'toggle',
      nextTrueClass: 1n,
      receivedBefore: cw0E1,
      receivedAfter: cw1E1,
      injectedBeforeFaults: 0n,
      injectedAfterFaults: 0n,
    },
    {
      stepIndex: 1n,
      trueClass: 0n,
      action: 'toggle',
      nextTrueClass: 1n,
      receivedBefore: cw0E1,
      receivedAfter: corruptedFromOneE1,
      injectedBeforeFaults: 0n,
      injectedAfterFaults: 2n,
    },
  ]
  const learnerExceededE1 = new NoisyShieldedQuotientLearner<'mix' | 'toggle'>(repCodebookE1, 1n)
  const snapExceededE1 = learnerExceededE1.observeStream(exceededMarginTraceE1)
  assert(snapExceededE1.falseSplitCount === 1n, 'e+1=2 corruption must trigger 1 false split')
  assert(
    snapExceededE1.unshieldedEquivalentQuotientSize === 3n &&
      snapExceededE1.unshieldedEquivalentQuotientSize > 2n,
    'spurious split expands quotient strictly past M=2',
  )
  // Planning from misdecoded start class 1 (true class 0) yields empty plan [] with goalError = 1 > 0
  const misdecodedStartE1 = decodeBoundedGlitchObservation(repCodebookE1, corruptedFromZeroE1, 1n).state!
  const corruptedPlanE1 = learnerExceededE1.planOnLearnedQuotient(twoClassSystem, misdecodedStartE1)
  const corruptedAuditE1 = evaluateMinimaxPlanningGap(twoClassSystem, 0n, corruptedPlanE1)
  assert(corruptedPlanE1.actions.length === 0, 'misdecoded goal class 1 returns empty plan []')
  assert(
    !corruptedAuditE1.validOnTrueSystem && corruptedAuditE1.goalError === 1n,
    'e+1=2 misdecoded plan must incur strictly positive goalError=1 on true state 0',
  )

  // Sharp e + 1 = 3 breakdown at e = 2 (d_H = 5)
  const repCodebookE2 = buildQuotientRepetitionCodebook(2n, 2n)
  const cw0E2 = repCodebookE2[0]!.codeword
  const cw1E2 = repCodebookE2[1]!.codeword
  const corruptedFromOneE2 = applyAdversarialBitFlips(cw1E2, 3n, 0n)
  const corruptedFromZeroE2 = applyAdversarialBitFlips(cw0E2, 3n, 0n)
  assert(exactHammingDistance(cw1E2, corruptedFromOneE2) === 3n, 'e+1=3 flips from cw1 (e=2)')
  assert(decodeBoundedGlitchObservation(repCodebookE2, corruptedFromOneE2, 2n).state === 0n, 'e+1=3 flips misdecode cw1 to 0')
  const learnerExceededE2 = new NoisyShieldedQuotientLearner<'mix' | 'toggle'>(repCodebookE2, 2n)
  const snapExceededE2 = learnerExceededE2.observeStream([
    {
      stepIndex: 0n,
      trueClass: 0n,
      action: 'toggle',
      nextTrueClass: 1n,
      receivedBefore: cw0E2,
      receivedAfter: cw1E2,
      injectedBeforeFaults: 0n,
      injectedAfterFaults: 0n,
    },
    {
      stepIndex: 1n,
      trueClass: 0n,
      action: 'toggle',
      nextTrueClass: 1n,
      receivedBefore: cw0E2,
      receivedAfter: corruptedFromOneE2,
      injectedBeforeFaults: 0n,
      injectedAfterFaults: 3n,
    },
  ])
  assert(snapExceededE2.falseSplitCount === 1n, 'e+1=3 corruption must trigger 1 false split')
  assert(snapExceededE2.unshieldedEquivalentQuotientSize === 3n, 'e=2 spurious split expands quotient to 3 > 2')
  const misdecodedStartE2 = decodeBoundedGlitchObservation(repCodebookE2, corruptedFromZeroE2, 2n).state!
  const corruptedAuditE2 = evaluateMinimaxPlanningGap(
    twoClassSystem,
    0n,
    learnerExceededE2.planOnLearnedQuotient(twoClassSystem, misdecodedStartE2),
  )
  assert(corruptedAuditE2.goalError === 1n, 'e+1=3 misdecoded plan incurs goalError=1')

  // Under-separated codebook fail-closed negative controls (d_H = 2 < 3 for e=1; d_H = 4 < 5 for e=2)
  const underSepE1: readonly SensorCodebookEntry<bigint>[] = [
    { stateKey: 'class_0', state: 0n, codeword: ['0', '0'] },
    { stateKey: 'class_1', state: 1n, codeword: ['1', '1'] },
  ]
  const underSepReportE1 = verifyCodebookSeparation(underSepE1, 1n)
  assert(!underSepReportE1.valid && underSepReportE1.minimumPairwiseDistance === 2n, 'd_H=2 fails e=1 separation')
  assert(
    decodeBoundedGlitchObservation(underSepE1, ['1', '0'], 1n).status === 'ambiguous',
    'midpoint corruption on d_H=2 fails closed as ambiguous',
  )
  assert(
    computeSpohnPlausibleClasses(underSepE1, ['1', '0'], 1n).length === 2,
    'under-separated midpoint has 2 plausible classes instead of singleton',
  )
  assertRangeError(
    () => new NoisyShieldedQuotientLearner(underSepE1, 1n),
    'NoisyShieldedQuotientLearner rejects under-separated d_H=2 codebook for e=1',
  )

  const underSepE2: readonly SensorCodebookEntry<bigint>[] = [
    { stateKey: 'class_0', state: 0n, codeword: ['0', '0', '0', '0'] },
    { stateKey: 'class_1', state: 1n, codeword: ['1', '1', '1', '1'] },
  ]
  assert(!verifyCodebookSeparation(underSepE2, 2n).valid, 'd_H=4 fails e=2 separation')
  assertRangeError(
    () => new NoisyShieldedQuotientLearner(underSepE2, 2n),
    'NoisyShieldedQuotientLearner rejects under-separated d_H=4 codebook for e=2',
  )

  // Negative control: learner missing the shortcut edge reports exact execution fidelity (0n)
  // but strictly positive true optimalityGap (4n) and minimaxCostGap (4n)
  const codebook4E1 = buildQuotientRepetitionCodebook(4n, 1n)
  const partialLearner = new NoisyShieldedQuotientLearner<'advance' | 'shortcut' | 'hold'>(
    codebook4E1,
    1n,
  )
  const fullStream4 = generateAdversarialNoisyStream(fourClassWeightedSystem, codebook4E1, 48n, 1n)
  const noShortcutStream = fullStream4.filter(step => step.action !== 'shortcut')
  const partialSnap = partialLearner.observeStream(noShortcutStream)
  assert(partialSnap.falseSplitCount === 0n, 'partial stream without shortcut still has 0 false splits')
  const suboptimalPlan = partialLearner.planOnLearnedQuotient(fourClassWeightedSystem, 0n)
  const suboptimalAudit = evaluateMinimaxPlanningGap(fourClassWeightedSystem, 0n, suboptimalPlan)
  assert(suboptimalPlan.solved && suboptimalPlan.learnedCost === 7n, 'missing shortcut yields suboptimal advance*3 plan of cost 7')
  assert(suboptimalAudit.validOnTrueSystem, 'suboptimal plan still reaches true goal')
  assert(suboptimalAudit.trueCost === 7n && suboptimalAudit.trueOptimalCost === 3n, 'trueCost=7 vs trueOptimalCost=3')
  assert(suboptimalAudit.executionCostDiscrepancy === 0n, 'subgraph execution cost discrepancy is 0')
  assert(suboptimalAudit.optimalityGap === 4n, 'missing shortcut incurs strictly positive optimalityGap = 4')
  assert(suboptimalAudit.minimaxCostGap === 4n, 'minimaxCostGap reflects true optimalityGap = 4 > 0')

  // Decode-failure Spohn shield parity (exact 1:1 match to Lean `spohnShieldStep`):
  // (a) e = 1n: 2 consecutive out_of_radius steps -> spohnShiftCount = 1n, followed by 1 clean
  //     0-fault step keeps spohnShiftCount = 1n (no false shift on post-reset clean step);
  // (b) e = 1n: 4 consecutive out_of_radius steps -> spohnShiftCount = 2n;
  // (c) e = 0n: 1 single out_of_radius step -> spohnShiftCount = 1n (no double-counting).
  const outOfRadiusVec = ['1', '0', '0', '1', '0', '0']
  assert(
    decodeBoundedGlitchObservation(codebook4E1, outOfRadiusVec, 1n).status === 'out_of_radius',
    'outOfRadiusVec fails closed with out_of_radius',
  )
  const decodeFailStep: NoisyQuotientStreamStep<'advance' | 'shortcut' | 'hold'> = {
    stepIndex: 0n,
    trueClass: 0n,
    action: 'advance',
    nextTrueClass: 1n,
    receivedBefore: outOfRadiusVec,
    receivedAfter: outOfRadiusVec,
    injectedBeforeFaults: 2n,
    injectedAfterFaults: 2n,
  }
  const cleanStep4: NoisyQuotientStreamStep<'advance' | 'shortcut' | 'hold'> = {
    stepIndex: 2n,
    trueClass: 0n,
    action: 'advance',
    nextTrueClass: 1n,
    receivedBefore: codebook4E1[0]!.codeword,
    receivedAfter: codebook4E1[1]!.codeword,
    injectedBeforeFaults: 0n,
    injectedAfterFaults: 0n,
  }

  // (a) e = 1n: 2 consecutive failures + 1 clean step
  const decodeFailLearnerA = new NoisyShieldedQuotientLearner<'advance' | 'shortcut' | 'hold'>(
    codebook4E1,
    1n,
  )
  decodeFailLearnerA.observeStep(decodeFailStep)
  assert(
    decodeFailLearnerA.snapshot().decodeFailureCount === 1n &&
      decodeFailLearnerA.snapshot().spohnShiftCount === 0n,
    'e=1: first decode failure (1 <= e) absorbed with 0 shifts',
  )
  decodeFailLearnerA.observeStep(decodeFailStep)
  assert(
    decodeFailLearnerA.snapshot().decodeFailureCount === 2n &&
      decodeFailLearnerA.snapshot().spohnShiftCount === 1n,
    'e=1: second consecutive decode failure (e+1=2) triggers spohnShiftCount = 1',
  )
  decodeFailLearnerA.observeStep(cleanStep4)
  assert(
    decodeFailLearnerA.snapshot().spohnShiftCount === 1n,
    'e=1: clean 0-fault step after shift reset keeps spohnShiftCount = 1 (zero false shift)',
  )

  // (b) e = 1n: 4 consecutive out_of_radius steps -> spohnShiftCount = 2n
  const decodeFailLearnerB = new NoisyShieldedQuotientLearner<'advance' | 'shortcut' | 'hold'>(
    codebook4E1,
    1n,
  )
  for (let i = 0; i < 4; i += 1) {
    decodeFailLearnerB.observeStep(decodeFailStep)
  }
  assert(
    decodeFailLearnerB.snapshot().decodeFailureCount === 4n &&
      decodeFailLearnerB.snapshot().spohnShiftCount === 2n,
    'e=1: 4 consecutive out_of_radius steps yields exact spohnShiftCount = 2',
  )

  // (c) e = 0n: 1 single out_of_radius step -> exact spohnShiftCount = 1n
  const codebook2E0: readonly SensorCodebookEntry<bigint>[] = [
    { stateKey: 'class_0', state: 0n, codeword: ['0', '0'] },
    { stateKey: 'class_1', state: 1n, codeword: ['1', '1'] },
  ]
  const decodeFailLearnerE0 = new NoisyShieldedQuotientLearner<'mix' | 'toggle'>(codebook2E0, 0n)
  decodeFailLearnerE0.observeStep({
    stepIndex: 0n,
    trueClass: 0n,
    action: 'toggle',
    nextTrueClass: 1n,
    receivedBefore: ['1', '0'],
    receivedAfter: ['1', '0'],
    injectedBeforeFaults: 1n,
    injectedAfterFaults: 1n,
  })
  assert(
    decodeFailLearnerE0.snapshot().decodeFailureCount === 1n &&
      decodeFailLearnerE0.snapshot().spohnShiftCount === 1n,
    'e=0: 1 single out_of_radius step yields exact spohnShiftCount = 1 (no double-counting)',
  )

  // Strict RangeError boundary validation across all exported APIs
  assertRangeError(() => evaluateParityRow(0n, [0n, 1n, 0n], 3), 'zero rowMask')
  assertRangeError(() => evaluateParityRow(1n, new Array<bigint>(65).fill(0n), 65), 'channelCount > MAX_DISCOVERY_CHANNELS')
  assertRangeError(() => evaluateParityRow(8n, [0n, 1n, 0n], 3), 'out-of-range rowMask')
  assertRangeError(() => evaluateParityRow(1n, [0n, 1n], 3), 'mismatched vector length')
  assertRangeError(() => projectLinearParity([1n], [0n, 1n], 0), 'zero channelCount')
  assertRangeError(() => countRelationalContradictions([], 3, [1n]), 'empty samples')
  assertRangeError(() => discoverRelationalParityQuotient([], 3), 'discover empty samples')
  assertRangeError(() => createEntangledParityWorld(2), 'entangled world channelCount < 3')
  assertRangeError(() => createEntangledParityWorld(65), 'entangled world channelCount > MAX_DISCOVERY_CHANNELS')
  assertRangeError(() => createEntangledParityWorld(4, [0, 1]), 'even/short entangledChannels')
  assertRangeError(() => createEntangledParityWorld(4, [0, 1, 1]), 'duplicate entangledChannels')
  assertRangeError(() => createEntangledParityWorld(4, [0, 1, 5]), 'out-of-bounds entangledChannels')
  const sampleWorld3 = createEntangledParityWorld(3)
  assertRangeError(
    () => verifyAxisAlignedImpossibility(sampleWorld3.collectDiagnosticSamples(), 3, [0, 0, 1]),
    'duplicate entangledChannels in verifyAxisAlignedImpossibility',
  )
  assertRangeError(
    () =>
      evaluateMinimaxPlanningGap(
        {
          classCount: 2n,
          actions: ['jump'],
          transition: () => 5n,
          cost: () => 1n,
          isGoal: cls => cls === 1n,
        },
        0n,
        { solved: true, actions: ['jump'], targetClass: 1n, learnedCost: 1n },
      ),
    'out-of-bounds system.transition in computeTrueOptimalCost',
  )
  assertRangeError(
    () =>
      induceQuotientLawverePotential({
        states: [],
        actions: ['a'],
        next: () => undefined,
        cost: () => 1n,
        isGoal: () => false,
      }),
    'empty quotient states',
  )
  assertRangeError(
    () =>
      induceQuotientLawverePotential({
        states: [0n, 0n],
        actions: ['a'],
        next: () => 0n,
        cost: () => 1n,
        isGoal: () => true,
      }),
    'duplicate quotient states',
  )
  assertRangeError(
    () =>
      induceQuotientLawverePotential({
        states: [0n, 1n],
        actions: ['a'],
        next: () => 1n,
        cost: () => -1n,
        isGoal: s => s === 1n,
      }),
    'negative quotient step cost',
  )
  assertRangeError(
    () =>
      induceQuotientLawverePotential({
        states: [0n, 1n],
        actions: ['a'],
        next: () => 99n,
        cost: () => 1n,
        isGoal: s => s === 1n,
      }),
    'quotient nextState outside quotient.states',
  )
  assertRangeError(
    () => {
      const validPot = induceQuotientLawverePotential({
        states: [0n, 1n],
        actions: ['a'],
        next: () => 1n,
        cost: () => 1n,
        isGoal: s => s === 1n,
      })
      validPot.lawvereDistance(0n, 99n)
    },
    'lawvereDistance queried outside quotient.states',
  )
  assertRangeError(() => buildQuotientRepetitionCodebook(1n, 1n), 'classCount < 2')
  assertRangeError(() => buildQuotientRepetitionCodebook(2048n, 1n), 'classCount > MAX_CODEBOOK_CLASSES')
  assertRangeError(() => buildQuotientRepetitionCodebook(2n, -1n), 'negative maxGlitches')
  assertRangeError(() => buildQuotientRepetitionCodebook(2n, 33n), 'maxGlitches > MAX_CODEBOOK_GLITCHES')
  assertRangeError(
    () =>
      learnerExceededE1.planOnLearnedQuotient(
        {
          classCount: 2n,
          actions: ['toggle'],
          transition: cls => (cls + 1n) % 2n,
          cost: () => -5n,
          isGoal: cls => cls === 1n,
        },
        0n,
      ),
    'negative system step cost in planOnLearnedQuotient',
  )
  assertRangeError(() => applyAdversarialBitFlips(['0', '1'], 3n, 0n), 'faultCount > codeword length')
  assertRangeError(() => applyAdversarialBitFlips([], 0n, 0n), 'empty codeword')
  assertRangeError(
    () => generateAdversarialNoisyStream(twoClassSystem, repCodebookE1, 0n, 1n),
    'zero horizon',
  )
  assertRangeError(
    () => generateAdversarialNoisyStream(twoClassSystem, repCodebookE1, 10n, -1n),
    'negative faultsPerStep',
  )

  // Verify unreachable state handling in induceQuotientLawverePotential (cost = undefined / inf)
  const disconnectedQuotient: FiniteQuotientGraph<'stay'> = {
    states: [0n, 1n],
    actions: ['stay'],
    next: s => s,
    cost: () => 1n,
    isGoal: s => s === 1n,
  }
  const disconnectedPot = induceQuotientLawverePotential(disconnectedQuotient)
  assert(disconnectedPot.goalAnchored && disconnectedPot.isOneLipschitz && disconnectedPot.triangleInequalityVerified, 'disconnected quotient preserves Lawvere invariants')
  assert(disconnectedPot.potentialByState.get(0n) === undefined, 'unreachable class has potential undefined (inf)')
  assert(disconnectedPot.potentialByState.get(1n) === 0n, 'goal class has potential 0')
  assert(disconnectedPot.lawvereDistance(0n, 1n) === undefined, 'distance from unreachable to goal is inf')

  return {
    entangledDiscoveries,
    rankTwoDiscovery: {
      parityRank: rankTwoDiscovery.parityRank,
      quotientStates: rankTwoDiscovery.quotientStateCount,
      compressionFactor: rankTwoDiscovery.compressionFactor,
      contradictions: rankTwoDiscovery.contradictions,
    },
    noisyHorizonRuns,
    breakdownConverse: {
      e1FalseSplits: snapExceededE1.falseSplitCount,
      e1QuotientSize: snapExceededE1.unshieldedEquivalentQuotientSize,
      e1GoalError: corruptedAuditE1.goalError,
      e2FalseSplits: snapExceededE2.falseSplitCount,
      e2QuotientSize: snapExceededE2.unshieldedEquivalentQuotientSize,
      e2GoalError: corruptedAuditE2.goalError,
    },
  }
}

function main(): void {
  const passOne = runVerificationPass()
  const assertionsAfterPassOne = assertionCount
  const passTwo = runVerificationPass()

  const digestOne = serializeCanonical(passOne)
  const digestTwo = serializeCanonical(passTwo)
  assert(digestOne === digestTwo, 'dual-pass digests must be bit-for-bit identical')
  assert(
    assertionsAfterPassOne >= 200,
    `single pass must execute >= 200 assertions (got ${assertionsAfterPassOne.toString()})`,
  )

  // Explicit parameter-count disclosure: zero continuous parameters, 5 explicit discrete sweep knobs
  // (entangled channel dims, entangled subset arity, rank-2 dims, glitch radii e in {1,2}, horizons H).
  const kContinuous = 0
  const kDiscrete = 5

  console.log(
    `PASS noisy-joint-representation` +
      ` | assertions_pass1=${assertionsAfterPassOne}` +
      ` | assertions_total=${assertionCount}` +
      ` | dual_pass_identical=true` +
      ` | k_continuous=${kContinuous}` +
      ` | k_discrete=${kDiscrete}` +
      ` | max_compression=${passOne.entangledDiscoveries[passOne.entangledDiscoveries.length - 1]!.compressionFactor.toString()}x` +
      ` | rank2_compression=${passOne.rankTwoDiscovery.compressionFactor.toString()}x` +
      ` | noisy_horizon_max=1000` +
      ` | shielded_false_splits=0` +
      ` | shielded_minimax_gap=0` +
      ` | e_plus_1_breakdown_verified=true`,
  )
}

main()
