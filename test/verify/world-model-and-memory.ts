/**
 * Fail-Closed Pure-Discrete Deterministic Verification Suite for:
 * - DiscreteFactoredWorldModel (factored transition/inverse/reachability, Anti-Collapse Gate,
 *   white-box vs black-box closure, RankedBelief anomaly spike & witness revision, discrete planning)
 * - DiscreteMdlCausalReconstructor (pure-integer MDL + ExactRatio L1/TV CSSR on Golden Mean,
 *   Even Process, Even-Pair-Reset, Periodic Shift, and Hidden-Door Transducer)
 * - CoinductiveBisimulationReducer (StateQuotient delegation on symmetric clones, deceptive traps,
 *   paired 2-cycles, DiscreteCost edge weights, and multi-goal signatures)
 * - TernaryVsa (pure-BigInt balanced ternary {-1n, 0n, 1n}^D algebraic binding/unbinding/bundling)
 * - DiscreteAssociativeMemory (pure-BigInt margin attention, ExactRatio weights, monotonic Lyapunov)
 * - NineSystemMemory (all 9 stores, ExactRatio R(k, P) retrieval, StateQuotient consolidation,
 *   counterexample-preserving failure store)
 *
 * Strictly discrete, 100% deterministic, zero floats, zero PRNGs, zero wall-clock gating.
 */

import assert from 'node:assert/strict'
import {
  INF_COST,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  costEq,
  costLt,
  finiteCost,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMul,
  ratioSub,
  type DiscreteCost,
  type ExactRatio,
} from '../../code/base/minimal-kernel'
import {
  CoinductiveBisimulationReducer,
  DiscreteFactoredWorldModel,
  DiscreteMdlCausalReconstructor,
  reconstructCausalStates,
  reduceBisimulation,
  type DiscreteLtsInput,
  type DiscreteReachabilitySample,
  type DiscreteTransitionSample,
  type StreamEvent,
} from '../../code/model/world-model'
import {
  DiscreteAssociativeMemory,
  NineSystemMemory,
  TernaryVsa,
  type BalancedTrit,
} from '../../code/memory/nine-system'

/**
 * Exact combinatorial De Bruijn sequence B(alphabetSize, order) via the
 * Fredricksen-Kessler-Maiorana Lyndon word algorithm (zero random numbers).
 */
function deBruijnSequence(alphabetSize: number, order: number): readonly bigint[] {
  const a = new Array<number>(alphabetSize * order).fill(0)
  const sequence: bigint[] = []
  const generate = (t: number, p: number): void => {
    if (t > order) {
      if (order % p === 0) {
        for (let i = 1; i <= p; i += 1) {
          sequence.push(BigInt(a[i] ?? 0))
        }
      }
    } else {
      a[t] = a[t - p] ?? 0
      generate(t + 1, p)
      for (let j = (a[t - p] ?? 0) + 1; j < alphabetSize; j += 1) {
        a[t] = j
        generate(t + 1, t)
      }
    }
  }
  generate(1, 1)
  return sequence
}

const BINARY_DE_BRUIJN_10 = deBruijnSequence(2, 10)
const TERNARY_DE_BRUIJN_6 = deBruijnSequence(3, 6)

function absRatioDiff(a: ExactRatio, b: ExactRatio): ExactRatio {
  return ratioCmp(a, b) >= 0 ? ratioSub(a, b) : ratioSub(b, a)
}

function ratioNear(actual: ExactRatio, target: ExactRatio, tol: ExactRatio): boolean {
  return ratioLe(absRatioDiff(actual, target), tol)
}

// ============================================================================
// 1. DiscreteFactoredWorldModel (Factored Dynamics, Anti-Collapse, RankedBelief)
// ============================================================================

interface GridCoord {
  readonly x: bigint
  readonly y: bigint
}

function encodeGridObs(coord: GridCoord): readonly bigint[] {
  const gateZone = coord.x >= 2n ? 1n : 0n
  return [coord.x, coord.y, gateZone]
}

function stepGridWorld(coord: GridCoord, action: string): GridCoord {
  if (action === 'up') {
    return { x: coord.x, y: coord.y > 0n ? coord.y - 1n : 0n }
  }
  if (action === 'down') {
    return { x: coord.x, y: coord.y < 3n ? coord.y + 1n : 3n }
  }
  if (action === 'left') {
    // One-way gate blocks crossing x: 2 -> 1
    if (coord.x === 2n) {
      return coord
    }
    return { x: coord.x > 0n ? coord.x - 1n : 0n, y: coord.y }
  }
  if (action === 'right') {
    return { x: coord.x < 3n ? coord.x + 1n : 3n, y: coord.y }
  }
  return coord
}

function verifyDiscreteFactoredWorldModel(): {
  latentClasses: bigint
  refinementsApplied: bigint
  planSteps: number
  oodSpike: DiscreteCost
} {
  const actions = ['up', 'down', 'left', 'right'] as const
  const allCoords: GridCoord[] = []
  const transitions: DiscreteTransitionSample[] = []

  for (let y = 0n; y < 4n; y += 1n) {
    for (let x = 0n; x < 4n; x += 1n) {
      const cur = { x, y }
      allCoords.push(cur)
      const obs = encodeGridObs(cur)
      for (const act of actions) {
        const nxt = stepGridWorld(cur, act)
        transitions.push({
          obs,
          action: act,
          nextObs: encodeGridObs(nxt),
          stepCost: finiteCost(1n),
        })
      }
    }
  }

  const reachabilitySamples: DiscreteReachabilitySample[] = []
  for (const a of allCoords) {
    for (const b of allCoords) {
      const reachable = !(a.x >= 2n && b.x <= 1n)
      const dx = a.x >= b.x ? a.x - b.x : b.x - a.x
      const dy = a.y >= b.y ? a.y - b.y : b.y - a.y
      reachabilitySamples.push({
        fromObs: encodeGridObs(a),
        toObs: encodeGridObs(b),
        reachable,
        minCost: reachable ? finiteCost(dx + dy) : INF_COST,
      })
    }
  }

  // 1a. Black-box empirical model learned solely from discrete stream
  const empirical = new DiscreteFactoredWorldModel({
    factorCount: 3,
    actions,
    enableAntiCollapse: true,
  })
  const empMetrics = empirical.fit(transitions, { reachabilitySamples })
  assert.equal(empMetrics.isSoundClosed, false, 'Empirical stream-fit model must explicitly report isSoundClosed=false')
  assert.equal(ratioEq(empMetrics.forwardAccuracy, ONE_RATIO), true, 'Empirical deterministic forward accuracy must be 1/1')
  assert.equal(ratioEq(empMetrics.inverseAccuracy, ONE_RATIO), true, 'Empirical deterministic inverse accuracy must be 1/1')
  assert.equal(ratioEq(empMetrics.reachabilityAccuracy, ONE_RATIO), true, 'Empirical reachability accuracy must be 1/1')
  assert.equal(costEq(empMetrics.inDistMaxAnomalyRank, ZERO_COST), true, 'In-distribution transitions must have 0 anomaly rank')
  assert.equal(empMetrics.antiCollapseDiagnostics.isCollapsed, false, 'Factored model must not collapse')
  assert.equal(empMetrics.antiCollapseDiagnostics.latentClassCount, 16n)
  assert.equal(empMetrics.antiCollapseDiagnostics.achievedBits, 4n)
  assert.equal(empMetrics.antiCollapseDiagnostics.transitionConsistencyCollisions, 0n)

  // Verify exact causal factor parents: factor 0 (x) depends on 0, factor 1 (y) depends on 1, factor 2 (gateZone) depends on 0
  assert.equal(empirical.causalParents[0]?.includes(0), true, 'x must depend on x')
  assert.equal(empirical.causalParents[0]?.includes(1), false, 'x must not depend on y')
  assert.equal(empirical.causalParents[1]?.includes(1), true, 'y must depend on y')
  assert.equal(empirical.causalParents[1]?.includes(0), false, 'y must not depend on x')
  assert.equal(empirical.causalParents[2]?.includes(0), true, 'gateZone must depend on x')

  // Verify asymmetric directed reachability across the one-way gate
  const zLeft = empirical.encode(encodeGridObs({ x: 0n, y: 1n }))
  const zRight = empirical.encode(encodeGridObs({ x: 3n, y: 1n }))
  const reachLR = empirical.predictReachability(zLeft, zRight)
  const reachRL = empirical.predictReachability(zRight, zLeft)
  assert.equal(reachLR.reachable, true)
  assert.equal(costEq(reachLR.minCost, finiteCost(3n)), true)
  assert.equal(reachLR.isAsymmetric, true)
  assert.equal(reachRL.reachable, false)
  assert.equal(costEq(reachRL.minCost, INF_COST), true)

  // Verify exact discrete optimal planning solves (0,0) -> (3,2) in 5 steps
  const startCoord: GridCoord = { x: 0n, y: 0n }
  const goalCoord: GridCoord = { x: 3n, y: 2n }
  const plan = empirical.planDiscrete(encodeGridObs(startCoord), encodeGridObs(goalCoord))
  assert.equal(plan.found, true)
  assert.equal(plan.actions.length, 5)
  assert.equal(costEq(plan.totalCost, finiteCost(5n)), true)
  let simCoord = startCoord
  for (const act of plan.actions) {
    simCoord = stepGridWorld(simCoord, act)
  }
  assert.equal(simCoord.x === goalCoord.x && simCoord.y === goalCoord.y, true)

  // 1b. Certified white-box transition closure
  const allObs = allCoords.map(encodeGridObs)
  const whiteBox = DiscreteFactoredWorldModel.fromWhiteBoxClosure({
    factorCount: 3,
    states: allObs,
    actions,
    transition: (obs, act) => encodeGridObs(stepGridWorld({ x: obs[0] ?? 0n, y: obs[1] ?? 0n }, act)),
  })
  assert.equal(whiteBox.model.isSoundClosed, true, 'White-box closure must certify isSoundClosed=true')
  assert.equal(whiteBox.metrics.isSoundClosed, true)

  // 1c. Anti-Collapse Structural Gate rescues a degenerate constant encoder via P_DSL predicate synthesis
  const rescued = new DiscreteFactoredWorldModel({
    factorCount: 3,
    actions,
    enableAntiCollapse: true,
    factorEncoder: () => [0n],
  })
  const rescuedMetrics = rescued.fit(transitions, { reachabilitySamples })
  assert.equal(rescuedMetrics.antiCollapseDiagnostics.isCollapsed, false, 'Anti-Collapse Gate must prevent single-class collapse')
  assert.ok(rescuedMetrics.collapseRefinementsApplied > 0n, 'Anti-Collapse Gate must apply structural witness splits')
  assert.ok(
    rescued.refinementPredicates.length > 0,
    'Anti-Collapse Gate must synthesize genuine compositional P_DSL predicates (ZERO raw-key memorization)',
  )
  assert.equal(ratioEq(rescuedMetrics.forwardAccuracy, ONE_RATIO), true, 'Refined quotient must achieve 1/1 forward accuracy')
  assert.equal(ratioEq(rescuedMetrics.reachabilityAccuracy, ONE_RATIO), true, 'Refined quotient must achieve 1/1 reachability accuracy')

  // Negative-control mutant 1: disabling Anti-Collapse Gate allows trivial classCount=1n collapse
  const collapsed = new DiscreteFactoredWorldModel({
    factorCount: 3,
    actions,
    enableAntiCollapse: false,
    factorEncoder: () => [0n],
  })
  const colMetrics = collapsed.fit(transitions, { reachabilitySamples })
  assert.equal(colMetrics.antiCollapseDiagnostics.isCollapsed, true, 'Mutant 1: disabling anti-collapse must collapse')
  assert.equal(colMetrics.antiCollapseDiagnostics.latentClassCount, 1n)
  assert.equal(
    colMetrics.antiCollapseDiagnostics.collapseReason,
    'trivial_single_class_collapse_on_distinct_futures',
  )
  assert.ok(colMetrics.antiCollapseDiagnostics.achievedBits < colMetrics.antiCollapseDiagnostics.minRequiredBits)

  // 1d. RankedBelief filtering: 0 anomaly on in-distribution transition, spike > 0 + witness revision on OOD shift
  const startState = whiteBox.model.encode(encodeGridObs({ x: 1n, y: 1n }))
  const belief0 = whiteBox.model.createRankedBelief([startState])
  const inDistStep = whiteBox.model.stepRankedBelief(belief0, 'right', encodeGridObs({ x: 2n, y: 1n }))
  assert.equal(inDistStep.anomalyDetected, false)
  assert.equal(costEq(inDistStep.update.anomalySpike, ZERO_COST), true)

  // OOD shift: unexpected teleport from (1,1) --right--> (3,3) contradicts learned transition (2,1)
  const oodObs = encodeGridObs({ x: 3n, y: 3n })
  const oodStep = whiteBox.model.stepRankedBelief(belief0, 'right', oodObs)
  assert.equal(oodStep.anomalyDetected, true, 'OOD transition shift must trigger RankedBelief anomaly spike')
  assert.equal(oodStep.revisionTriggered, true)
  assert.equal(costLt(ZERO_COST, oodStep.update.anomalySpike), true)
  assert.ok(oodStep.witness !== null)
  assert.equal(whiteBox.model.anomalyWitnesses.length, 1)

  // Triggering witness revision invalidates white-box sound closure and incorporates the new outcome
  whiteBox.model.reviseWithWitness({
    obs: encodeGridObs({ x: 1n, y: 1n }),
    action: 'right',
    nextObs: oodObs,
    stepCost: finiteCost(1n),
  })
  assert.equal(whiteBox.model.isSoundClosed, false, 'Empirical witness revision must drop white-box closure flag')
  const postRevStep = whiteBox.model.stepRankedBelief(
    whiteBox.model.createRankedBelief([whiteBox.model.encode(encodeGridObs({ x: 1n, y: 1n }))]),
    'right',
    oodObs,
  )
  assert.equal(
    costEq(postRevStep.update.anomalySpike, ZERO_COST),
    true,
    'Post-revision transition must now be explained with zero anomaly spike',
  )

  // 1e. Held-out unseen factor-combination generalization test (Chair 5 MAJ-5):
  //     3 independent factors (a, b, c) in {0, 1, 2}^3. Hold out ALL states with (a === 2 && b === 2)!
  //     A flat tabular lookup fails completely on unseen (2, 2, 0) -> (2, 2, 1) -> (2, 2, 2),
  //     whereas the factored world model discovers sparse causal parents [[0], [1], [2]] and
  //     generalizes cleanly across predictModalNext, predictTransitions, stepRankedBelief, and planDiscrete!
  const factActions = ['inc_a', 'inc_b', 'inc_c'] as const
  const step3Factor = (obs: readonly bigint[], act: string): readonly bigint[] => {
    const a = obs[0] ?? 0n
    const b = obs[1] ?? 0n
    const c = obs[2] ?? 0n
    if (act === 'inc_a') return [a < 2n ? a + 1n : 2n, b, c]
    if (act === 'inc_b') return [a, b < 2n ? b + 1n : 2n, c]
    return [a, b, c < 2n ? c + 1n : 2n]
  }
  const trainFactored: DiscreteTransitionSample[] = []
  const flatTabularLookup = new Map<string, string>()
  for (let a = 0n; a <= 2n; a += 1n) {
    for (let b = 0n; b <= 2n; b += 1n) {
      for (let c = 0n; c <= 2n; c += 1n) {
        // Hold out the entire unseen corner (a === 2n && b === 2n)
        if (a === 2n && b === 2n) {
          continue
        }
        const cur: readonly bigint[] = [a, b, c]
        for (const act of factActions) {
          const nxt = step3Factor(cur, act)
          // Also hold out transitions entering the unseen corner from training data
          if (nxt[0] === 2n && nxt[1] === 2n) {
            continue
          }
          trainFactored.push({ obs: cur, action: act, nextObs: nxt, stepCost: finiteCost(1n) })
          flatTabularLookup.set(`${a},${b},${c}|${act}`, `${nxt[0]},${nxt[1]},${nxt[2]}`)
        }
      }
    }
  }
  const factoredModel = new DiscreteFactoredWorldModel({
    factorCount: 3,
    actions: factActions,
    enableAntiCollapse: true,
  })
  factoredModel.fit(trainFactored)
  assert.deepEqual(factoredModel.causalParents[0], [0], 'Factor 0 depends solely on factor 0')
  assert.deepEqual(factoredModel.causalParents[1], [1], 'Factor 1 depends solely on factor 1')
  assert.deepEqual(factoredModel.causalParents[2], [2], 'Factor 2 depends solely on factor 2')

  // Flat tabular baseline FAILS on unseen (2, 2, 0) --inc_c--> (2, 2, 1)
  assert.equal(flatTabularLookup.has('2,2,0|inc_c'), false, 'Flat tabular baseline has zero entry for unseen combination')
  const unseen220 = factoredModel.encode([2n, 2n, 0n])
  const pred221 = factoredModel.predictModalNext(unseen220, 'inc_c')
  assert.ok(pred221 !== null, 'Factored model must predict modal next state on unseen factor combination')
  assert.deepEqual(pred221.factors, [2n, 2n, 1n])
  assert.equal(factoredModel.predictTransitions(unseen220, 'inc_c').length, 1)

  // RankedBelief accepts generalized factored transition with 0 anomaly, while still flagging real physics break!
  const unseenBelief = factoredModel.createRankedBelief([unseen220])
  const genStep = factoredModel.stepRankedBelief(unseenBelief, 'inc_c', [2n, 2n, 1n])
  assert.equal(genStep.anomalyDetected, false, 'Generalized factored transition must incur 0 anomaly')
  const brokenUnseenStep = factoredModel.stepRankedBelief(unseenBelief, 'inc_c', [0n, 0n, 0n])
  assert.equal(brokenUnseenStep.anomalyDetected, true, 'Contradicted physics on unseen combination must still trigger anomaly')

  // Discrete planner plans all the way from (0,0,0) into held-out unseen target (2,2,2) in 6 optimal steps!
  const unseenPlan = factoredModel.planDiscrete([0n, 0n, 0n], [2n, 2n, 2n])
  assert.equal(unseenPlan.found, true, 'Factored planner must synthesize optimal plan to held-out unseen factor combination')
  assert.equal(unseenPlan.actions.length, 6)
  let sim3: readonly bigint[] = [0n, 0n, 0n]
  for (const act of unseenPlan.actions) {
    sim3 = step3Factor(sim3, act)
  }
  assert.deepEqual(sim3, [2n, 2n, 2n])

  return {
    latentClasses: empMetrics.antiCollapseDiagnostics.latentClassCount,
    refinementsApplied: rescuedMetrics.collapseRefinementsApplied,
    planSteps: plan.actions.length,
    oodSpike: oodStep.update.anomalySpike,
  }
}

// ============================================================================
// 2. Pure-Discrete Integer MDL Crutchfield CSSR
// ============================================================================

function generateGoldenMeanStream(length: number, phaseOffset: number): StreamEvent[] {
  const out: StreamEvent[] = []
  const seq = BINARY_DE_BRUIJN_10
  let cursor = phaseOffset % seq.length
  let state: 'A' | 'B' = 'A'
  for (let t = 0; t < length; t += 1) {
    if (state === 'A') {
      const bit = seq[cursor] ?? 0n
      cursor = (cursor + 1) % seq.length
      if (bit === 0n) {
        out.push({ observation: 0n })
        state = 'B'
      } else {
        out.push({ observation: 1n })
        state = 'A'
      }
    } else {
      out.push({ observation: 1n })
      state = 'A'
    }
  }
  return out
}

function generateEvenProcessStream(length: number, phaseOffset: number): StreamEvent[] {
  const out: StreamEvent[] = []
  const seq = BINARY_DE_BRUIJN_10
  let cursor = phaseOffset % seq.length
  let state: 'EVEN' | 'ODD' = 'EVEN'
  for (let t = 0; t < length; t += 1) {
    if (state === 'EVEN') {
      const bit = seq[cursor] ?? 0n
      cursor = (cursor + 1) % seq.length
      if (bit === 0n) {
        out.push({ observation: 0n })
        state = 'EVEN'
      } else {
        out.push({ observation: 1n })
        state = 'ODD'
      }
    } else {
      out.push({ observation: 1n })
      state = 'EVEN'
    }
  }
  return out
}

function generateThreeStateEvenPairStream(length: number, phaseOffset: number): StreamEvent[] {
  const out: StreamEvent[] = []
  const seq = BINARY_DE_BRUIJN_10
  let cursor = phaseOffset % seq.length
  let state: 0 | 1 | 2 = 0
  for (let t = 0; t < length; t += 1) {
    if (state === 0) {
      const bit = seq[cursor] ?? 0n
      cursor = (cursor + 1) % seq.length
      if (bit === 0n) {
        out.push({ observation: 0n })
        state = 0
      } else {
        out.push({ observation: 1n })
        state = 1
      }
    } else if (state === 1) {
      out.push({ observation: 1n })
      state = 2
    } else {
      out.push({ observation: 0n })
      state = 0
    }
  }
  return out
}

function generatePeriodicShiftStream(length: number, period: bigint): StreamEvent[] {
  const out: StreamEvent[] = []
  for (let t = 0n; t < BigInt(length); t += 1n) {
    out.push({ observation: t % period })
  }
  return out
}

function generateHiddenDoorStream(length: number, phaseOffset: number): StreamEvent[] {
  const out: StreamEvent[] = []
  const seq = TERNARY_DE_BRUIJN_6
  let cursor = phaseOffset % seq.length
  let hidden: 'LOCKED' | 'ARMED' | 'UNLOCKED' = 'LOCKED'
  const actions = ['turn', 'push', 'reset'] as const

  for (let t = 0; t < length; t += 1) {
    const actIdx = Number(seq[cursor] ?? 0n)
    cursor = (cursor + 1) % seq.length
    const act = actions[actIdx] ?? 'reset'
    let obs = 'hall'
    if (hidden === 'LOCKED') {
      if (act === 'turn') {
        obs = 'click'
        hidden = 'ARMED'
      } else if (act === 'push') {
        obs = 'thud'
        hidden = 'LOCKED'
      } else {
        obs = 'hall'
        hidden = 'LOCKED'
      }
    } else if (hidden === 'ARMED') {
      if (act === 'turn') {
        obs = 'click'
        hidden = 'UNLOCKED'
      } else if (act === 'push') {
        obs = 'thud'
        hidden = 'LOCKED'
      } else {
        obs = 'hall'
        hidden = 'LOCKED'
      }
    } else {
      if (act === 'turn') {
        obs = 'beep'
        hidden = 'UNLOCKED'
      } else if (act === 'push') {
        obs = 'open'
        hidden = 'LOCKED'
      } else {
        obs = 'hall'
        hidden = 'LOCKED'
      }
    }
    out.push({ action: act, observation: obs })
  }
  return out
}

function verifyDiscreteMdlCssr(): {
  goldenMeanStates: bigint
  evenHorizonStates: bigint
  evenPairStates: bigint
  periodicStates: bigint
  hiddenDoorStates: bigint
} {
  const reconstructor = new DiscreteMdlCausalReconstructor()

  // 2a. 2-state Golden Mean Process
  const gmStream = generateGoldenMeanStream(18_000, 101)
  const gmMachine = reconstructor.reconstruct(gmStream, {
    maxHistoryLength: 3,
    l1Threshold: makeRatio(2n, 25n),
    minHistoryCount: 25n,
  })
  assert.equal(gmMachine.recurrentStateCount, 2n, `Golden Mean must recover 2 recurrent states, got ${gmMachine.recurrentStateCount}`)
  assert.equal(gmMachine.totalStateCount, 2n)
  assert.equal(gmMachine.isDeterministic, true)

  const gmP0s = gmMachine.states
    .map(s => s.actionMorphs['*']?.['0'] ?? ZERO_RATIO)
    .sort((a, b) => ratioCmp(a, b))
  assert.equal(ratioEq(gmP0s[0] ?? ONE_RATIO, ZERO_RATIO), true, 'Golden Mean state B must forbid 0 exactly')
  assert.equal(
    ratioNear(gmP0s[1] ?? ZERO_RATIO, makeRatio(1n, 2n), makeRatio(3n, 100n)),
    true,
    `Golden Mean state A must have P(0) ~ 1/2, got ${ratioFormat(gmP0s[1] ?? ZERO_RATIO)}`,
  )
  // Theoretical C_mu = H(2/3, 1/3) ~ 9183/10000 bits, h_mu = 2/3 bits
  assert.equal(
    ratioNear(gmMachine.statisticalComplexityBits, makeRatio(9183n, 10000n), makeRatio(4n, 100n)),
    true,
    `Golden Mean C_mu must be ~9183/10000 bits, got ${ratioFormat(gmMachine.statisticalComplexityBits)}`,
  )
  assert.equal(
    ratioNear(gmMachine.entropyRateBits, makeRatio(2n, 3n), makeRatio(4n, 100n)),
    true,
    `Golden Mean h_mu must be ~2/3 bits, got ${ratioFormat(gmMachine.entropyRateBits)}`,
  )

  // 2b. 3-state finite-horizon Even Process (L = 2)
  const evenStream = generateEvenProcessStream(22_000, 202)
  const evenMachine = reconstructCausalStates(evenStream, {
    maxHistoryLength: 2,
    l1Threshold: makeRatio(7n, 100n),
    minHistoryCount: 30n,
  })
  assert.equal(evenMachine.totalStateCount, 3n, `L=2 Even Process must recover 3 states, got ${evenMachine.totalStateCount}`)
  assert.equal(evenMachine.isDeterministic, true)
  const evenP0s = evenMachine.states
    .map(s => s.actionMorphs['*']?.['0'] ?? ZERO_RATIO)
    .sort((a, b) => ratioCmp(a, b))
  assert.equal(ratioEq(evenP0s[0] ?? ONE_RATIO, ZERO_RATIO), true)
  assert.equal(ratioNear(evenP0s[1] ?? ZERO_RATIO, makeRatio(1n, 3n), makeRatio(7n, 200n)), true)
  assert.equal(ratioNear(evenP0s[2] ?? ZERO_RATIO, makeRatio(1n, 2n), makeRatio(7n, 200n)), true)

  // 2c. 3-state Even-Pair-Reset Process (L = 3)
  const evenPairStream = generateThreeStateEvenPairStream(18_000, 203)
  const evenPairMachine = reconstructCausalStates(evenPairStream, {
    maxHistoryLength: 3,
    l1Threshold: makeRatio(2n, 25n),
    minHistoryCount: 25n,
  })
  assert.equal(evenPairMachine.recurrentStateCount, 3n)
  assert.equal(evenPairMachine.isDeterministic, true)

  // 2d. Period-3 deterministic periodic shift (0 -> 1 -> 2 -> 0 -> ...)
  const periodicStream = generatePeriodicShiftStream(3_000, 3n)
  const periodicMachine = reconstructor.reconstruct(periodicStream, {
    maxHistoryLength: 2,
    l1Threshold: makeRatio(1n, 25n),
    minHistoryCount: 10n,
  })
  assert.equal(periodicMachine.recurrentStateCount, 3n, `Period-3 shift must recover 3 recurrent states, got ${periodicMachine.recurrentStateCount}`)
  assert.equal(periodicMachine.totalStateCount, 3n)
  assert.equal(periodicMachine.isDeterministic, true)
  assert.equal(ratioEq(periodicMachine.entropyRateBits, ZERO_RATIO), true, 'Periodic shift has 0 entropy rate')
  assert.equal(
    ratioNear(periodicMachine.statisticalComplexityBits, makeRatio(1585n, 1000n), makeRatio(1n, 50n)),
    true,
    `Period-3 shift C_mu must be ~log2(3), got ${ratioFormat(periodicMachine.statisticalComplexityBits)}`,
  )
  for (const st of periodicMachine.states) {
    const dist = st.actionMorphs['*'] ?? {}
    const probs = Object.values(dist)
    assert.equal(probs.length, 1, 'Each periodic state must emit a single deterministic symbol')
    assert.equal(ratioEq(probs[0] ?? ZERO_RATIO, ONE_RATIO), true)
  }

  // 2e. Action-conditioned 3-state Hidden-Door epsilon-transducer
  const doorStream = generateHiddenDoorStream(22_000, 303)
  const doorMachine = reconstructor.reconstruct(doorStream, {
    maxHistoryLength: 2,
    l1Threshold: makeRatio(2n, 25n),
    minHistoryCount: 20n,
  })
  assert.equal(doorMachine.recurrentStateCount, 3n)
  assert.equal(doorMachine.isDeterministic, true)
  const sLocked = doorMachine.classifyHistory([
    { action: 'reset', observation: 'hall' },
    { action: 'reset', observation: 'hall' },
  ])
  const sArmed = doorMachine.classifyHistory([
    { action: 'reset', observation: 'hall' },
    { action: 'turn', observation: 'click' },
  ])
  const sUnlocked = doorMachine.classifyHistory([
    { action: 'turn', observation: 'click' },
    { action: 'turn', observation: 'click' },
  ])
  assert.ok(sLocked !== null && sArmed !== null && sUnlocked !== null)
  assert.equal(new Set([sLocked, sArmed, sUnlocked]).size, 3)
  assert.equal(ratioEq(doorMachine.predictDistribution(sUnlocked, 'push')['open'] ?? ZERO_RATIO, ONE_RATIO), true)
  assert.equal(ratioEq(doorMachine.predictDistribution(sArmed, 'push')['thud'] ?? ZERO_RATIO, ONE_RATIO), true)
  assert.equal(ratioEq(doorMachine.predictDistribution(sUnlocked, 'turn')['beep'] ?? ZERO_RATIO, ONE_RATIO), true)

  // Negative-control mutant 2: L=1 truncation on Even Process fails to isolate P(0)=0 odd state
  const truncatedEven = reconstructor.reconstruct(evenStream, {
    maxHistoryLength: 1,
    l1Threshold: makeRatio(7n, 100n),
    minHistoryCount: 30n,
  })
  const truncP0s = truncatedEven.states
    .map(s => s.actionMorphs['*']?.['0'] ?? ONE_RATIO)
    .sort((a, b) => ratioCmp(a, b))
  assert.equal(
    ratioGt(truncP0s[0] ?? ZERO_RATIO, makeRatio(3n, 20n)),
    true,
    'Mutant 2: L=1 truncation on Even Process must fail to isolate P(0)=0 odd state',
  )

  return {
    goldenMeanStates: gmMachine.recurrentStateCount,
    evenHorizonStates: evenMachine.totalStateCount,
    evenPairStates: evenPairMachine.recurrentStateCount,
    periodicStates: periodicMachine.recurrentStateCount,
    hiddenDoorStates: doorMachine.recurrentStateCount,
  }
}

// ============================================================================
// 3. CoinductiveBisimulationReducer (StateQuotient Delegation + Paired 2-Cycles)
// ============================================================================

function verifyCoinductiveBisimulation(): {
  cloneReduction: string
  pairedCycleBlocks: bigint
  multiGoalBlocks: bigint
} {
  const reducer = new CoinductiveBisimulationReducer()

  // 3a. 14-state LTS with symmetric clones + deceptive observation-identical trap + DiscreteCost edges
  const states = [
    'start_a', 'start_b', 'start_c',
    'locked_a', 'locked_b',
    'unlocked_a', 'unlocked_b', 'unlocked_c',
    'trap_a', 'trap_b',
    'dead_a', 'dead_b',
    'goal_a', 'goal_b',
  ]
  const obsMap = new Map<string, string>([
    ['start_a', 'entry'], ['start_b', 'entry'], ['start_c', 'entry'],
    ['locked_a', 'hall_closed'], ['locked_b', 'hall_closed'],
    ['unlocked_a', 'hall_open'], ['unlocked_b', 'hall_open'], ['unlocked_c', 'hall_open'],
    ['trap_a', 'hall_open'], ['trap_b', 'hall_open'],
    ['dead_a', 'pit'], ['dead_b', 'pit'],
    ['goal_a', 'vault'], ['goal_b', 'vault'],
  ])
  const goalSet = new Set<string>(['goal_a', 'goal_b'])
  const transMap = new Map<string, { readonly to: string; readonly cost: DiscreteCost }>([
    ['start_a|move', { to: 'locked_a', cost: finiteCost(2n) }],
    ['start_b|move', { to: 'locked_b', cost: finiteCost(2n) }],
    ['start_c|move', { to: 'locked_a', cost: finiteCost(2n) }],
    ['start_a|bait', { to: 'trap_a', cost: finiteCost(1n) }],
    ['start_b|bait', { to: 'trap_b', cost: finiteCost(1n) }],
    ['start_c|bait', { to: 'trap_a', cost: finiteCost(1n) }],
    ['locked_a|unlock', { to: 'unlocked_a', cost: finiteCost(3n) }],
    ['locked_b|unlock', { to: 'unlocked_c', cost: finiteCost(3n) }],
    ['locked_a|enter', { to: 'locked_b', cost: finiteCost(1n) }],
    ['locked_b|enter', { to: 'locked_a', cost: finiteCost(1n) }],
    ['unlocked_a|enter', { to: 'goal_a', cost: finiteCost(1n) }],
    ['unlocked_b|enter', { to: 'goal_b', cost: finiteCost(1n) }],
    ['unlocked_c|enter', { to: 'goal_a', cost: finiteCost(1n) }],
    ['trap_a|enter', { to: 'dead_a', cost: finiteCost(1n) }],
    ['trap_b|enter', { to: 'dead_b', cost: finiteCost(1n) }],
    ['dead_a|move', { to: 'dead_b', cost: finiteCost(1n) }],
    ['dead_b|move', { to: 'dead_a', cost: finiteCost(1n) }],
    ['goal_a|move', { to: 'goal_b', cost: finiteCost(1n) }],
    ['goal_b|move', { to: 'goal_a', cost: finiteCost(1n) }],
  ])

  const lts: DiscreteLtsInput<string, string> = {
    states,
    keyOf: s => s,
    actions: ['move', 'unlock', 'enter', 'bait'],
    actionKey: a => a,
    transition: (s, a) => transMap.get(`${s}|${a}`)?.to ?? null,
    edgeCost: (s, a) => transMap.get(`${s}|${a}`)?.cost ?? INF_COST,
    observationOf: s => obsMap.get(s) ?? '',
    isGoal: s => goalSet.has(s),
  }

  const res = reducer.reduce(lts)
  assert.equal(res.convergenceReport.converged, true)
  assert.equal(res.originalStateCount, 14n)
  assert.equal(res.quotientStateCount, 6n, `Expected 14->6 exact quotient blocks, got ${res.quotientStateCount}`)
  assert.equal(ratioEq(res.compressionRatio, makeRatio(7n, 3n)), true)
  assert.equal(res.stateToBlock.get('start_a'), res.stateToBlock.get('start_c'))
  assert.equal(res.stateToBlock.get('unlocked_a'), res.stateToBlock.get('unlocked_c'))
  assert.equal(res.stateToBlock.get('trap_a'), res.stateToBlock.get('trap_b'))
  assert.notEqual(res.stateToBlock.get('unlocked_a'), res.stateToBlock.get('trap_a'))

  const hom = res.verifyHomomorphism(lts)
  assert.equal(hom.commutingDiagramValid, true)
  assert.equal(hom.goalPreservationValid, true)
  assert.equal(hom.edgeCostPreservationValid, true)
  assert.equal(hom.violations.length, 0)

  const distCheck = res.verifyGoalDistancePreservation(lts, 0)
  assert.equal(distCheck.allPreserved, true)
  assert.equal(distCheck.checkedStartStates, 14n)

  // 3b. Paired 2-cycles (isomorphic cycles A & B collapse simultaneously; cost-distinct cycle C stays separate)
  const cycleTrans = new Map<string, { readonly to: string; readonly cost: DiscreteCost }>([
    ['a0|step', { to: 'a1', cost: finiteCost(2n) }],
    ['a1|step', { to: 'a0', cost: finiteCost(3n) }],
    ['b0|step', { to: 'b1', cost: finiteCost(2n) }],
    ['b1|step', { to: 'b0', cost: finiteCost(3n) }],
    ['c0|step', { to: 'c1', cost: finiteCost(2n) }],
    ['c1|step', { to: 'c0', cost: finiteCost(5n) }],
  ])
  const cycleObs = new Map<string, string>([
    ['a0', 'X'], ['a1', 'Y'],
    ['b0', 'X'], ['b1', 'Y'],
    ['c0', 'X'], ['c1', 'Y'],
  ])
  const cycleLts: DiscreteLtsInput<string, string> = {
    states: ['a0', 'a1', 'b0', 'b1', 'c0', 'c1'],
    keyOf: s => s,
    actions: ['step'],
    actionKey: a => a,
    transition: (s, a) => cycleTrans.get(`${s}|${a}`)?.to ?? null,
    edgeCost: (s, a) => cycleTrans.get(`${s}|${a}`)?.cost ?? INF_COST,
    observationOf: s => cycleObs.get(s) ?? '',
    isGoal: s => s.endsWith('1'),
  }
  const cycleRes = reduceBisimulation(cycleLts)
  assert.equal(cycleRes.quotientStateCount, 4n, `Paired 2-cycles A~B + distinct C must yield 4 blocks, got ${cycleRes.quotientStateCount}`)
  assert.equal(cycleRes.stateToBlock.get('a0'), cycleRes.stateToBlock.get('b0'), 'Paired 2-cycle nodes a0 and b0 must merge coinductively')
  assert.equal(cycleRes.stateToBlock.get('a1'), cycleRes.stateToBlock.get('b1'), 'Paired 2-cycle nodes a1 and b1 must merge coinductively')
  assert.notEqual(cycleRes.stateToBlock.get('a0'), cycleRes.stateToBlock.get('c0'), 'Different edge cost cycle c0 must stay separated')
  assert.equal(cycleRes.verifyHomomorphism(cycleLts).commutingDiagramValid, true)
  assert.equal(cycleRes.verifyHomomorphism(cycleLts).edgeCostPreservationValid, true)

  // 3c. Multi-goal signature separation & multi-goal distance preservation
  const mgTrans = new Map<string, string>([
    ['s0|go', 'g_only0'],
    ['s1|go', 'g_both'],
    ['s2|go', 'g_only0'],
    ['g_only0|go', 'g_only0'],
    ['g_both|go', 'g_both'],
  ])
  const mgLts: DiscreteLtsInput<string, string> = {
    states: ['s0', 's1', 's2', 'g_only0', 'g_both'],
    keyOf: s => s,
    actions: ['go'],
    actionKey: a => a,
    transition: (s, a) => mgTrans.get(`${s}|${a}`) ?? null,
    observationOf: () => 'same',
    goalPredicates: [
      s => s === 'g_only0' || s === 'g_both',
      s => s === 'g_both',
    ],
  }
  const mgRes = reduceBisimulation(mgLts)
  assert.equal(mgRes.quotientStateCount, 4n, 'Multi-goal signatures must merge s0~s2 while separating g_only0 vs g_both and s0 vs s1')
  assert.equal(mgRes.stateToBlock.get('s0'), mgRes.stateToBlock.get('s2'))
  assert.notEqual(mgRes.stateToBlock.get('s0'), mgRes.stateToBlock.get('s1'))
  assert.notEqual(mgRes.stateToBlock.get('g_only0'), mgRes.stateToBlock.get('g_both'))
  assert.equal(mgRes.verifyGoalDistancePreservation(mgLts, 0).allPreserved, true)
  assert.equal(mgRes.verifyGoalDistancePreservation(mgLts, 1).allPreserved, true)

  // Negative-control mutant 3: break one concrete transition and verify homomorphism fails closed
  const mutatedLts: DiscreteLtsInput<string, string> = {
    ...lts,
    transition: (s, a) =>
      s === 'unlocked_b' && a === 'enter' ? 'dead_a' : (transMap.get(`${s}|${a}`)?.to ?? null),
  }
  const badHom = res.verifyHomomorphism(mutatedLts)
  assert.equal(badHom.commutingDiagramValid, false, 'Mutant 3: corrupted transition must fail homomorphism check')
  assert.ok(badHom.violations.length > 0)

  return {
    cloneReduction: `${res.originalStateCount}->${res.quotientStateCount}`,
    pairedCycleBlocks: cycleRes.quotientStateCount,
    multiGoalBlocks: mgRes.quotientStateCount,
  }
}

// ============================================================================
// 4. DiscreteAssociativeMemory (Exact-Integer Attention & Monotonic Lyapunov)
// ============================================================================

function verifyDiscreteAssociativeMemory(): {
  exactRecallCount: bigint
  totalPatterns: bigint
  sharpLowTop: ExactRatio
  sharpHighTop: ExactRatio
} {
  const dim = 64
  const patternCount = 12
  const mem = new DiscreteAssociativeMemory(4n)
  const stored: { readonly id: string; readonly vec: readonly bigint[] }[] = []

  // Generate 12 mutually orthogonal Sylvester Walsh-Hadamard bipolar patterns over {-1n, +1n}^64
  for (let p = 0; p < patternCount; p += 1) {
    const row = p + 1
    const vec: bigint[] = []
    for (let i = 0; i < dim; i += 1) {
      let bits = row & i
      let parity = 0
      while (bits > 0) {
        parity ^= bits & 1
        bits >>>= 1
      }
      vec.push(parity === 0 ? 1n : -1n)
    }
    const id = `pat_${p}`
    stored.push({ id, vec })
    mem.store(id, vec, `memory_${p}`)
  }

  // Test 30% corruption (19 of 64 signs flipped) across ALL 12 patterns
  const corruptCount = 19
  let exactMatches = 0n
  for (let p = 0; p < patternCount; p += 1) {
    const entry = stored[p]
    assert.ok(entry !== undefined)
    const cue = [...entry.vec]
    for (let i = 0; i < corruptCount; i += 1) {
      const idx = (i * 3 + p * 5) % dim
      cue[idx] = -(cue[idx] ?? 0n)
    }
    const res = mem.retrieve(cue, { sharpness: 6n, maxSteps: 10n })
    assert.equal(res.energyMonotonic, true, `Lyapunov energy must be monotonically non-increasing for ${entry.id}`)
    for (let t = 1; t < res.energies.length; t += 1) {
      const prev = res.energies[t - 1]
      const cur = res.energies[t]
      assert.ok(prev !== undefined && cur !== undefined && cur <= prev)
    }

    // Verify exact ExactRatio attention weights sum identically to 1/1
    let weightSum = ZERO_RATIO
    for (const w of res.weights) {
      weightSum = ratioAdd(weightSum, w)
    }
    assert.equal(ratioEq(weightSum, ONE_RATIO), true, 'ExactRatio attention weights must sum identically to 1/1')

    if (
      res.matchedId === entry.id &&
      res.squaredL2Error === 0n &&
      res.matchedHammingAgreement === BigInt(dim) &&
      ratioEq(res.cosineSquaredRatio, ONE_RATIO)
    ) {
      exactMatches += 1n
    }
  }
  assert.equal(exactMatches, BigInt(patternCount), `Expected 12/12 exact noisy recall, got ${exactMatches}/${patternCount}`)

  // Verify strict monotonic sharpening with integer sharpness p = 1n < 2n < 4n < 8n
  const testEntry = stored[0]
  assert.ok(testEntry !== undefined)
  const probeCue = [...testEntry.vec]
  for (let i = 0; i < corruptCount; i += 1) {
    probeCue[i] = -(probeCue[i] ?? 0n)
  }
  const s1 = mem.step(probeCue, 1n)
  const s2 = mem.step(probeCue, 2n)
  const s4 = mem.step(probeCue, 4n)
  const s8 = mem.step(probeCue, 8n)
  assert.equal(ratioLt(s1.topWeight, s2.topWeight), true, 'Sharpness 1 -> 2 must strictly increase topWeight')
  assert.equal(ratioLt(s2.topWeight, s4.topWeight), true, 'Sharpness 2 -> 4 must strictly increase topWeight')
  assert.equal(ratioLt(s4.topWeight, s8.topWeight), true, 'Sharpness 4 -> 8 must strictly increase topWeight')
  assert.equal(ratioLt(s1.concentration, s4.concentration), true, 'Concentration must increase strictly with sharpness')
  assert.equal(ratioLt(s4.concentration, s8.concentration), true)
  assert.equal(ratioGt(s8.topWeight, makeRatio(99n, 100n)), true, 'Sharpness 8 must concentrate >99/100 mass on target')

  // Negative-control mutant 4: 65%-inverted cue (41/64 flipped) must NOT recover original pattern
  const invertedCue = [...testEntry.vec]
  for (let i = 0; i < 41; i += 1) {
    invertedCue[i] = -(invertedCue[i] ?? 0n)
  }
  const badRes = mem.retrieve(invertedCue, { sharpness: 6n, maxSteps: 10n })
  assert.equal(badRes.energyMonotonic, true, 'Even inverted cues must preserve monotonic integer Lyapunov descent')
  assert.ok(
    badRes.matchedId !== testEntry.id || badRes.squaredL2Error > 0n,
    'Mutant 4: 65%-inverted cue must not recover original pattern',
  )

  return {
    exactRecallCount: exactMatches,
    totalPatterns: BigInt(patternCount),
    sharpLowTop: s1.topWeight,
    sharpHighTop: s8.topWeight,
  }
}

// ============================================================================
// 5. Pure-BigInt TernaryVsa {-1n, 0n, 1n}^D
// ============================================================================

function verifyTernaryVsa(): {
  twoRoleMinMargin: ExactRatio
  fourRoleMinMargin: ExactRatio
} {
  const vsa = new TernaryVsa(2048, 9001n)
  const vocab = [
    'color', 'shape', 'size', 'material', 'temperature',
    'red', 'blue', 'green', 'yellow',
    'triangle', 'circle', 'square', 'hexagon',
    'large', 'small', 'medium',
    'wood', 'stone', 'iron', 'glass',
    'open_box', 'take_key', 'unlock_door', 'enter_goal',
  ]
  for (const word of vocab) {
    vsa.symbol(word)
  }

  // Exact 2-role record: color (x) red + shape (x) triangle
  const rec2 = vsa.encodeRecord([
    ['color', 'red'],
    ['shape', 'triangle'],
  ])
  let zeroCount = 0n
  for (const t of rec2) {
    assert.ok(t === -1n || t === 0n || t === 1n, 'Bundled trit must remain in {-1n, 0n, 1n}')
    if (t === 0n) {
      zeroCount += 1n
    }
  }
  assert.ok(zeroCount > 500n, `2-term balanced ternary bundle must exhibit neutral 0n ties, got ${zeroCount}`)

  const qColor = vsa.queryRole(rec2, 'color')
  const qShape = vsa.queryRole(rec2, 'shape')
  assert.equal(qColor.bestMatch?.name, 'red')
  assert.equal(qShape.bestMatch?.name, 'triangle')
  assert.equal(ratioGt(qColor.separationMargin, makeRatio(2n, 5n)), true, `Expected 2-role cos^2 margin > 2/5, got ${ratioFormat(qColor.separationMargin)}`)
  assert.equal(ratioGt(qShape.separationMargin, makeRatio(2n, 5n)), true)

  // 4-role composite record
  const rec4 = vsa.encodeRecord([
    ['color', 'red'],
    ['shape', 'triangle'],
    ['size', 'large'],
    ['material', 'wood'],
  ])
  const checks4: readonly (readonly [string, string])[] = [
    ['color', 'red'],
    ['shape', 'triangle'],
    ['size', 'large'],
    ['material', 'wood'],
  ]
  let minMargin4: ExactRatio | null = null
  for (const [role, expectedFiller] of checks4) {
    const q = vsa.queryRole(rec4, role)
    assert.equal(q.bestMatch?.name, expectedFiller, `4-role unbind(${role}) must recover ${expectedFiller}`)
    if (minMargin4 === null || ratioLt(q.separationMargin, minMargin4)) {
      minMargin4 = q.separationMargin
    }
  }
  assert.ok(minMargin4 !== null)
  assert.equal(
    ratioGt(minMargin4, makeRatio(1n, 10n)),
    true,
    `4-role exact cosine-squared margin must exceed 1/10, got ${ratioFormat(minMargin4)}`,
  )

  // Cyclic permutation ordered sequence encoding (permute / unpermute)
  const seqActions = ['open_box', 'take_key', 'unlock_door', 'enter_goal']
  const seqVec = vsa.encodeSequence(seqActions)
  for (let pos = 0; pos < seqActions.length; pos += 1) {
    const q = vsa.querySequencePosition(seqVec, pos)
    assert.equal(q.bestMatch?.name, seqActions[pos])
  }
  const reversedSeqVec = vsa.encodeSequence([...seqActions].reverse())
  assert.equal(
    ratioLt(vsa.exactCosineSquaredRatio(seqVec, reversedSeqVec), makeRatio(1n, 40n)),
    true,
    'Reversed sequence must stay nearly orthogonal under exactCosineSquaredRatio',
  )

  // Bijective Z_3 modular binding on sparse balanced ternary vectors containing 0n
  const sparseRole = vsa.sparseSymbol('sparse_role', makeRatio(3n, 5n))
  const sparseFiller = vsa.sparseSymbol('sparse_filler', makeRatio(3n, 5n))
  const boundMod = vsa.bindModular(sparseRole, sparseFiller)
  const recoveredMod = vsa.unbindModular(boundMod, sparseRole)
  assert.equal(vsa.hammingAgreement(recoveredMod, sparseFiller), BigInt(vsa.dimension))

  // Negative-control mutant 5: absent role 'temperature' stays at noise floor
  const wrongRoleQuery = vsa.queryRole(rec2, 'temperature', ['red', 'triangle', 'blue', 'circle'])
  const noiseCosSq = wrongRoleQuery.bestMatch?.cosineSquaredRatio ?? ZERO_RATIO
  assert.equal(
    ratioLt(noiseCosSq, makeRatio(1n, 50n)),
    true,
    `Mutant 5: absent-role unbinding must stay at noise floor (< 1/50), got ${ratioFormat(noiseCosSq)}`,
  )

  const twoRoleMinMargin =
    ratioLt(qColor.separationMargin, qShape.separationMargin) ? qColor.separationMargin : qShape.separationMargin
  return {
    twoRoleMinMargin,
    fourRoleMinMargin: minMargin4,
  }
}

// ============================================================================
// 6. NineSystemMemory (All 9 Stores, StateQuotient Consolidation, ExactRatio R)
// ============================================================================

function verifyNineSystemMemory(): {
  conceptsMerged: bigint
  quotientBlocks: bigint
  quotientStatesBefore: bigint
  skillsPromoted: bigint
  failuresRetained: bigint
  associativeIndexed: bigint
} {
  const mem = new NineSystemMemory({
    sensoryCapacity: 4,
    workingCapacity: 3,
    vsaDimension: 512,
    associativeSharpness: 4n,
  })

  // 1. Sensory ring buffer (push 6 entries into capacity 4 -> retains latest 4)
  for (let t = 0n; t < 6n; t += 1n) {
    mem.recordSensory({
      id: `sens_${t.toString()}`,
      tick: t,
      domain: 'key_door',
      observationChannels: [t, t % 2n, 1n],
      featureVector: [100n, 0n, 0n, 0n, 0n, 0n, 0n, 0n],
      structuralTags: ['grid', 'door'],
      salience: makeRatio(4n + t, 10n),
      reliability: makeRatio(9n, 10n),
      retrievalCost: makeRatio(1n, 20n),
      expectedUtility: makeRatio(3n, 10n),
    })
  }
  assert.equal(mem.sensory.length, 4)
  assert.equal(mem.sensory[0]?.id, 'sens_2')

  // 2. Working memory capacity (push 5 slots into capacity 3 -> retains top 3 focus priorities)
  const vsaSlotVec: readonly BalancedTrit[] = mem.vsa.encodeRecord([
    ['role_goal', 'open_vault'],
    ['role_blocker', 'locked_door'],
  ])
  for (let i = 0n; i < 5n; i += 1n) {
    mem.putWorking({
      id: `wm_${i.toString()}`,
      label: `slot_${i.toString()}`,
      domain: 'key_door',
      activeGoal: 'reach_vault',
      focusPriority: makeRatio(i, 5n),
      featureVector: [0n, 100n, 0n, 0n, 0n, 0n, 0n, 0n],
      structuralTags: ['key', 'door'],
      vsaBinding: i === 4n ? vsaSlotVec : undefined,
      reliability: makeRatio(19n, 20n),
      retrievalCost: makeRatio(1n, 50n),
      expectedUtility: makeRatio(7n, 10n),
    })
  }
  assert.equal(mem.working.length, 3)
  assert.equal(mem.working[0]?.id, 'wm_4')

  // 3. Episodic memory: 3 verified successful runs across bisimilar redundant concrete states + 1 failed run
  const unlockTrace = ['go_south', 'push_block_to_switch', 'enter_unlocked_door', 'reach_goal']
  const cloneStatePaths: readonly (readonly string[])[] = [
    ['s0_a', 's1_a', 's2_a', 's3_a', 'goal_a'],
    ['s0_b', 's1_b', 's2_b', 's3_b', 'goal_b'],
    ['s0_a', 's1_a', 's2_a', 's3_a', 'goal_a'],
  ]
  for (let e = 0; e < cloneStatePaths.length; e += 1) {
    mem.recordEpisode({
      id: `ep_ok_${e}`,
      problemId: 'prob_key_door',
      domain: 'key_door',
      states: cloneStatePaths[e] ?? [],
      actions: unlockTrace,
      totalCost: finiteCost(4n),
      succeeded: true,
      verified: true,
      tick: BigInt(10 + e),
      featureVector: [20n, 80n, 50n, 10n, 0n, 0n, 0n, 0n],
      structuralTags: ['key', 'switch', 'door', 'asymmetric_gate'],
      reliability: makeRatio(19n, 20n),
      retrievalCost: makeRatio(3n, 25n),
      expectedUtility: makeRatio(17n, 20n),
    })
  }
  mem.recordEpisode({
    id: 'ep_fail_0',
    problemId: 'prob_key_door',
    domain: 'key_door',
    states: ['s0_fail', 's1_locked'],
    actions: ['rush_door', 'ram_door'],
    totalCost: finiteCost(2n),
    succeeded: false,
    verified: false,
    tick: 14n,
    featureVector: [90n, 10n, 0n, 0n, 0n, 0n, 0n, 0n],
    structuralTags: ['door', 'blocked'],
    reliability: makeRatio(1n, 10n),
    retrievalCost: makeRatio(1n, 10n),
    expectedUtility: makeRatio(1n, 5n),
  })

  // 4. Semantic memory: 3 redundant switch concepts + 1 distinct cross-domain concept
  mem.addSemanticConcept({
    id: 'sem_switch_1',
    conceptName: 'switch_unlocks_door',
    canonicalSignature: 'causal:block_on_switch=>door_open',
    predicateDescription: 'Placing movable block onto switch tile opens locked door',
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'causal_unlock', 'asymmetric_gate'],
    featureVector: [0n, 0n, 100n, 0n, 0n, 0n, 0n, 0n],
    confidence: makeRatio(17n, 20n),
    supportCount: 2n,
    retrievalCost: makeRatio(2n, 25n),
    expectedUtility: makeRatio(9n, 10n),
    mergedFromIds: [],
  })
  mem.addSemanticConcept({
    id: 'sem_switch_2',
    conceptName: 'pressure_plate_opens_gate',
    canonicalSignature: 'causal:block_on_switch=>door_open',
    predicateDescription: 'Duplicate formulation of switch unlocking door',
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'pressure_plate'],
    featureVector: [0n, 0n, 99n, 2n, 0n, 0n, 0n, 0n],
    confidence: makeRatio(9n, 10n),
    supportCount: 3n,
    retrievalCost: makeRatio(3n, 50n),
    expectedUtility: makeRatio(23n, 25n),
    mergedFromIds: [],
  })
  mem.addSemanticConcept({
    id: 'sem_switch_3',
    conceptName: 'switch_unlock_near_dup',
    canonicalSignature: 'causal:switch_near_dup',
    predicateDescription: 'Near-duplicate integer vector concept in same domain',
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'causal_unlock'],
    featureVector: [0n, 0n, 98n, 1n, 0n, 0n, 0n, 0n],
    confidence: makeRatio(22n, 25n),
    supportCount: 1n,
    retrievalCost: makeRatio(9n, 100n),
    expectedUtility: makeRatio(43n, 50n),
    mergedFromIds: [],
  })
  mem.addSemanticConcept({
    id: 'sem_graph_analog',
    conceptName: 'dependency_prereq_unlock',
    canonicalSignature: 'graph:prereq_enables_edge',
    predicateDescription: 'Cross-domain prerequisite node unlocks gated transition edge',
    domain: 'software_build_graph',
    structuralTags: ['asymmetric_gate', 'causal_unlock', 'prereq', 'door'],
    featureVector: [0n, 0n, 0n, 100n, 0n, 0n, 0n, 0n],
    confidence: makeRatio(47n, 50n),
    supportCount: 5n,
    retrievalCost: makeRatio(1n, 20n),
    expectedUtility: makeRatio(19n, 20n),
    mergedFromIds: [],
  })

  // 5. Procedural memory (unreliable failure-colliding skill)
  mem.addProceduralSkill({
    id: 'proc_naive_ram',
    skillName: 'naive_ram_locked_door',
    actionSequence: ['ram_door', 'step_east'],
    preconditionTags: ['door'],
    effectTags: ['door'],
    domain: 'key_door',
    structuralTags: ['door'],
    featureVector: [0n, 0n, 0n, 0n, 100n, 0n, 0n, 0n],
    successCount: 1n,
    attemptCount: 6n,
    reliability: makeRatio(1n, 4n),
    averageCost: makeRatio(9n, 1n),
    retrievalCost: makeRatio(1n, 5n),
    expectedUtility: makeRatio(1n, 5n),
    promotedFromEpisodes: [],
  })

  // 6. Predictive memory
  mem.recordPredictiveRule({
    id: 'pred_switch',
    domain: 'key_door',
    preStateSignature: 'agent=4,block=5',
    action: 'push_block_to_switch',
    predictedNextSignature: 'agent=5,block=6,door=open',
    meanErrorRatio: makeRatio(1n, 100n),
    observationCount: 12n,
    structuralTags: ['switch', 'door'],
    featureVector: [0n, 0n, 0n, 0n, 0n, 100n, 0n, 0n],
    reliability: makeRatio(49n, 50n),
    retrievalCost: makeRatio(1n, 25n),
    expectedUtility: makeRatio(4n, 5n),
  })

  // 7. Problem memory
  mem.registerProblem({
    id: 'prob_key_door',
    problemClass: 'hidden_predicate_grid',
    domain: 'key_door',
    initialSignature: 'agent=0,block=5,door=closed',
    goalSignature: 'agent=3',
    structuralTags: ['key', 'switch', 'door', 'asymmetric_gate'],
    featureVector: [0n, 0n, 0n, 0n, 0n, 0n, 100n, 0n],
    solvedCount: 3n,
    attemptCount: 4n,
    bestCost: finiteCost(4n),
    linkedSkillIds: [],
    linkedFailureIds: [],
    reliability: makeRatio(3n, 4n),
    retrievalCost: makeRatio(1n, 20n),
    expectedUtility: makeRatio(4n, 5n),
  })

  // 8. Failure memory: 3 distinct counterexamples + 1 repeated occurrence of fail_locked_door
  mem.recordFailure({
    id: 'fail_locked_door',
    problemId: 'prob_key_door',
    domain: 'key_door',
    violatedPredicate: 'door_must_be_open_before_entry',
    failingTrace: ['step_east', 'ram_door'],
    failingStateSignature: 'pos=1,door=closed',
    attemptedAction: 'ram_door',
    rootCause: 'Abstract planner omitted hidden door-latch state variable',
    structuralTags: ['door', 'asymmetric_gate', 'spurious_plan'],
    featureVector: [0n, 0n, 0n, 0n, 0n, 0n, 0n, 100n],
    reliability: ONE_RATIO,
    retrievalCost: makeRatio(3n, 100n),
    expectedUtility: makeRatio(49n, 50n),
  })
  mem.recordFailure({
    id: 'fail_locked_door_repeat',
    problemId: 'prob_key_door',
    domain: 'key_door',
    violatedPredicate: 'door_must_be_open_before_entry',
    failingTrace: ['step_east', 'wait', 'ram_door'],
    failingStateSignature: 'pos=1,door=closed',
    attemptedAction: 'ram_door',
    rootCause: 'Repeated collision with closed door',
    structuralTags: ['door', 'asymmetric_gate'],
    featureVector: [0n, 0n, 0n, 0n, 0n, 0n, 0n, 100n],
    reliability: ONE_RATIO,
    retrievalCost: makeRatio(3n, 100n),
    expectedUtility: makeRatio(49n, 50n),
  })
  mem.recordFailure({
    id: 'fail_corner_deadlock',
    problemId: 'prob_key_door',
    domain: 'key_door',
    violatedPredicate: 'block_must_not_enter_corner_deadlock',
    failingTrace: ['push_block_north', 'push_block_west'],
    failingStateSignature: 'block=0,corner=true',
    attemptedAction: 'push_block_west',
    rootCause: 'Irreversible corner trap prevents reaching switch',
    structuralTags: ['block', 'deadlock', 'irreversible'],
    featureVector: [50n, 50n, 0n, 0n, 0n, 0n, 0n, 70n],
    reliability: ONE_RATIO,
    retrievalCost: makeRatio(1n, 25n),
    expectedUtility: makeRatio(19n, 20n),
  })
  mem.recordFailure({
    id: 'fail_budget_exceeded',
    problemId: 'prob_key_door',
    domain: 'key_door',
    violatedPredicate: 'blind_bfs_exceeded_expansion_budget',
    failingTrace: ['bfs_depth_12'],
    failingStateSignature: 'depth=12',
    attemptedAction: 'blind_bfs',
    rootCause: 'Uninformed search exhausted expansion cap without heuristic',
    structuralTags: ['budget', 'search_timeout'],
    featureVector: [0n, 70n, 70n, 0n, 0n, 0n, 0n, 0n],
    reliability: ONE_RATIO,
    retrievalCost: makeRatio(1n, 25n),
    expectedUtility: makeRatio(9n, 10n),
  })

  // 9. Metacognitive memory
  mem.recordMetacognitive({
    id: 'meta_bfs',
    solverName: 'blind_bfs',
    representationName: 'raw_grid',
    problemClass: 'hidden_predicate_grid',
    domain: 'key_door',
    solveSuccessRate: makeRatio(7n, 20n),
    meanExpansions: makeRatio(480n, 1n),
    meanOperations: makeRatio(960n, 1n),
    calibrationError: makeRatio(1n, 4n),
    sampleCount: 10n,
    structuralTags: ['solver', 'hidden_predicate_grid'],
    featureVector: [70n, 70n, 0n, 0n, 0n, 0n, 0n, 0n],
    reliability: makeRatio(17n, 20n),
    retrievalCost: makeRatio(1n, 50n),
    expectedUtility: makeRatio(2n, 5n),
  })
  mem.recordMetacognitive({
    id: 'meta_cegar_astar',
    solverName: 'cegar_quasimetric_astar',
    representationName: 'bisimulation_quotient',
    problemClass: 'hidden_predicate_grid',
    domain: 'key_door',
    solveSuccessRate: makeRatio(49n, 50n),
    meanExpansions: makeRatio(18n, 1n),
    meanOperations: makeRatio(42n, 1n),
    calibrationError: makeRatio(3n, 100n),
    sampleCount: 10n,
    structuralTags: ['solver', 'hidden_predicate_grid'],
    featureVector: [0n, 70n, 70n, 0n, 0n, 0n, 0n, 0n],
    reliability: makeRatio(49n, 50n),
    retrievalCost: makeRatio(1n, 50n),
    expectedUtility: makeRatio(19n, 20n),
  })

  // Verify all 9 stores are populated
  const counts = mem.countsBySystem()
  for (const [sysName, count] of Object.entries(counts)) {
    assert.ok(count > 0n, `Memory system '${sysName}' must be populated`)
  }
  assert.equal(mem.recommendSolver('hidden_predicate_grid')?.solverName, 'cegar_quasimetric_astar')

  // Run wake-sleep consolidation powered by StateQuotient
  const report = mem.consolidate({
    semanticMergeCosineSquared: makeRatio(9n, 10n),
    minEpisodeSupportForSkill: 2n,
    minSuccessRateForSkill: makeRatio(3n, 4n),
  })

  assert.equal(report.semanticBefore, 4n)
  assert.equal(report.conceptsMerged, 2n, `Expected 2 redundant semantic concepts merged, got ${report.conceptsMerged}`)
  assert.ok(
    report.episodicQuotientBlocks < report.episodicStatesBeforeQuotient,
    `StateQuotient must collapse bisimilar episodic states (${report.episodicStatesBeforeQuotient} -> ${report.episodicQuotientBlocks})`,
  )
  assert.ok(report.quotientSemanticConceptsAdded >= 1n, 'Quotient consolidation must record merged state equivalence classes')
  assert.equal(report.skillsPromoted, 1n, 'Quotient-unified verified episodes must promote 1 procedural skill')
  assert.equal(report.proceduralAfter, report.proceduralBefore + 1n)
  assert.equal(report.allFailureCounterexamplesRetained, true)
  assert.equal(report.distinctFailureKeysBefore, 3n)
  assert.equal(report.distinctFailureKeysAfter, 3n)
  assert.ok(report.associativePatternsIndexed >= 6n)

  // Verify every violated predicate survived consolidation with all witness traces intact
  const predicates = new Set(mem.failure.map(f => f.violatedPredicate))
  assert.equal(predicates.has('door_must_be_open_before_entry'), true)
  assert.equal(predicates.has('block_must_not_enter_corner_deadlock'), true)
  assert.equal(predicates.has('blind_bfs_exceeded_expansion_budget'), true)
  const lockedFail = mem.failure.find(f => f.violatedPredicate === 'door_must_be_open_before_entry')
  assert.equal(lockedFail?.occurrenceCount, 2n)
  assert.equal(lockedFail?.witnessTraces.length, 2)

  // Verify exact rational retrieval formula R(k, P)
  const weights = {
    similarity: makeRatio(3n, 10n),
    applicability: makeRatio(1n, 4n),
    reliability: makeRatio(1n, 5n),
    expectedUtility: makeRatio(1n, 5n),
    retrievalCost: makeRatio(1n, 20n),
  }
  const retrieved = mem.retrieveRelevant({
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'asymmetric_gate', 'causal_unlock'],
    requiredTags: ['door'],
    featureVector: [0n, 0n, 100n, 0n, 0n, 0n, 0n, 0n],
    systems: ['semantic', 'procedural', 'failure'],
    weights,
    topK: 12,
  })
  assert.ok(retrieved.length >= 4)

  for (const r of retrieved) {
    const pos = ratioAdd(
      ratioAdd(ratioMul(weights.similarity, r.score.similarity), ratioMul(weights.applicability, r.score.applicability)),
      ratioAdd(ratioMul(weights.reliability, r.score.reliability), ratioMul(weights.expectedUtility, r.score.expectedUtility)),
    )
    const recomputed = ratioSub(pos, ratioMul(weights.retrievalCost, r.score.retrievalCost))
    assert.equal(
      ratioEq(recomputed, r.score.totalScore),
      true,
      `ExactRatio retrieval identity R(k, P) must hold exactly for ${r.id}`,
    )
  }

  // Promoted verified skill must strictly outrank failure-colliding naive ram skill
  const promotedResult = retrieved.find(r => r.system === 'procedural' && r.id !== 'proc_naive_ram')
  const naiveResult = retrieved.find(r => r.id === 'proc_naive_ram')
  assert.ok(promotedResult !== undefined && naiveResult !== undefined)
  assert.equal(ratioGt(promotedResult.score.totalScore, naiveResult.score.totalScore), true)

  // Internal DiscreteAssociativeMemory recalls consolidated switch concept from a noisy integer cue
  const noisySwitchCue = [5n, -5n, 92n, 5n, -5n, 5n, -5n, 5n]
  const assocRecall = mem.associative.retrieve(noisySwitchCue, { sharpness: 4n })
  assert.equal(assocRecall.energyMonotonic, true)
  assert.equal(assocRecall.matchedId, 'semantic:sem_switch_1')

  return {
    conceptsMerged: report.conceptsMerged,
    quotientBlocks: report.episodicQuotientBlocks,
    quotientStatesBefore: report.episodicStatesBeforeQuotient,
    skillsPromoted: report.skillsPromoted,
    failuresRetained: report.distinctFailureKeysAfter,
    associativeIndexed: report.associativePatternsIndexed,
  }
}

function main(): void {
  const wm = verifyDiscreteFactoredWorldModel()
  const cssr = verifyDiscreteMdlCssr()
  const bisim = verifyCoinductiveBisimulation()
  const assoc = verifyDiscreteAssociativeMemory()
  const vsa = verifyTernaryVsa()
  const nine = verifyNineSystemMemory()

  console.log(
    `PASS world-model-and-memory` +
      ` | wm classes=${wm.latentClasses} anti_collapse_splits=${wm.refinementsApplied} plan=${wm.planSteps}steps ood_spike=${wm.oodSpike.kind === 'finite' ? wm.oodSpike.value.toString() : 'inf'}` +
      ` | cssr gm=${cssr.goldenMeanStates} even=${cssr.evenHorizonStates}/${cssr.evenPairStates} per3=${cssr.periodicStates} door=${cssr.hiddenDoorStates}` +
      ` | bisim clones=${bisim.cloneReduction} paired2cyc=${bisim.pairedCycleBlocks} multigoal=${bisim.multiGoalBlocks}` +
      ` | assoc recall=${assoc.exactRecallCount}/${assoc.totalPatterns} w1=${ratioFormat(assoc.sharpLowTop)}->w8=${ratioFormat(assoc.sharpHighTop)}` +
      ` | vsa margin2=${ratioFormat(vsa.twoRoleMinMargin)} margin4=${ratioFormat(vsa.fourRoleMinMargin)}` +
      ` | 9mem merged=${nine.conceptsMerged} q=${nine.quotientStatesBefore}->${nine.quotientBlocks} skills=${nine.skillsPromoted} fail=${nine.failuresRetained}/3 idx=${nine.associativeIndexed}` +
      ` | mutants=5/5 killed | pure_discrete=true`,
  )
}

main()
