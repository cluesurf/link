/**
 * Fail-Closed Deterministic Verification Suite for:
 * - Action-Conditioned Latent World Model (V-JEPA 2 + LeJEPA anti-collapse + MPC)
 * - Crutchfield Computational Mechanics Causal-State Reconstruction (CSSR)
 * - Exact Behavioral Bisimulation Quotient Reduction
 * - Modern Hopfield Network, Balanced Ternary VSA, and Nine-System Memory Consolidation
 *
 * Strictly deterministic across every execution.
 */

import assert from 'node:assert/strict'
import {
  LatentWorldModel,
  computeBisimulationQuotient,
  reconstructCausalStates,
  type LabeledTransitionSystem,
  type LatentTransition,
  type ReachabilitySample,
  type StreamEvent,
} from '../../code/model/world-model'
import {
  ModernHopfieldMemory,
  NineSystemMemory,
  TernaryVsa,
  type BalancedTrit,
} from '../../code/memory/nine-system'

/**
 * Exact combinatorial De Bruijn sequence B(alphabetSize, order) via the
 * Fredricksen-Kessler-Maiorana Lyndon word algorithm (zero random numbers, zero PRNGs).
 * Every k-tuple over {0..alphabetSize-1}^order occurs with exact uniform frequency.
 */
function deBruijnSequence(alphabetSize: number, order: number): readonly number[] {
  const a = new Array<number>(alphabetSize * order).fill(0)
  const sequence: number[] = []
  const generate = (t: number, p: number): void => {
    if (t > order) {
      if (order % p === 0) {
        for (let i = 1; i <= p; i += 1) {
          sequence.push(a[i] ?? 0)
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

// ============================================================================
// 1. LatentWorldModel (V-JEPA 2 + LeJEPA anti-collapse + MPC)
// ============================================================================

interface GridCoord {
  readonly x: number
  readonly y: number
}

function encodeGridObservation(coord: GridCoord): readonly number[] {
  // Smooth nonlinear 8D sensory encoding of a 4x4 grid coordinate
  const nx = (coord.x - 1.5) / 1.5
  const ny = (coord.y - 1.5) / 1.5
  return [
    nx,
    ny,
    Math.sin(nx * 1.4),
    Math.cos(ny * 1.4),
    Math.sin((nx + ny) * 1.1),
    Math.cos((nx - ny) * 1.1),
    nx * ny,
    0.5 * (nx * nx - ny * ny),
  ]
}

function stepGridWorld(coord: GridCoord, action: number): GridCoord {
  // Actions: 0=up, 1=down, 2=left, 3=right on a 4x4 grid with a one-way barrier at x: 1 -> 2 (cannot cross 2 -> 1)
  if (action === 0) {
    return { x: coord.x, y: Math.max(0, coord.y - 1) }
  }
  if (action === 1) {
    return { x: coord.x, y: Math.min(3, coord.y + 1) }
  }
  if (action === 2) {
    // One-way gate prevents moving left from x=2 to x=1
    if (coord.x === 2) {
      return coord
    }
    return { x: Math.max(0, coord.x - 1), y: coord.y }
  }
  return { x: Math.min(3, coord.x + 1), y: coord.y }
}

function verifyLatentWorldModel(): {
  regularizedRank: number
  collapsedRank: number
  inverseAcc: number
  reachAcc: number
  mpcSteps: number
} {
  const transitions: LatentTransition[] = []
  const allCoords: GridCoord[] = []
  for (let y = 0; y < 4; y += 1) {
    for (let x = 0; x < 4; x += 1) {
      allCoords.push({ x, y })
      const cur = { x, y }
      const obs = encodeGridObservation(cur)
      for (let a = 0; a < 4; a += 1) {
        const nxt = stepGridWorld(cur, a)
        // Include only genuine state-changing transitions so inverse dynamics is well-defined
        if (nxt.x !== cur.x || nxt.y !== cur.y) {
          transitions.push({
            obs,
            action: a,
            nextObs: encodeGridObservation(nxt),
          })
        }
      }
    }
  }

  // Asymmetric reachability dataset: left half (x <= 1) can reach right half (x >= 2),
  // but right half (x >= 2) can NEVER reach left half (x <= 1) across the one-way gate!
  const reachabilitySamples: ReachabilitySample[] = []
  for (const a of allCoords) {
    for (const b of allCoords) {
      const reachable = !(a.x >= 2 && b.x <= 1)
      const dist = reachable ? Math.abs(a.x - b.x) + Math.abs(a.y - b.y) : 20
      reachabilitySamples.push({
        fromObs: encodeGridObservation(a),
        toObs: encodeGridObservation(b),
        reachable,
        distance: dist,
      })
    }
  }

  const regularized = new LatentWorldModel({
    obsDim: 8,
    latentDim: 4,
    actionCount: 4,
    encoderHiddenDim: 16,
    predictorHiddenDim: 24,
    headHiddenDim: 20,
    seed: 4242,
    enableAntiCollapse: true,
    lambdaPred: 1.0,
    lambdaVar: 2.5,
    lambdaCov: 1.2,
    lambdaSigreg: 1.5,
    learningRate: 0.015,
    weightDecay: 1e-3,
  })

  const regMetrics = regularized.train(transitions, {
    epochs: 260,
    headEpochs: 200,
    reachabilitySamples,
  })

  const regDiag = regMetrics.embeddingDiagnostics
  assert.equal(regDiag.isCollapsed, false, 'Regularized LeJEPA model must NOT collapse')
  assert.equal(
    regDiag.activeDimensions,
    4,
    `Regularized model must keep all 4 latent dimensions active, got ${regDiag.activeDimensions}`,
  )
  assert.ok(
    regDiag.effectiveRank >= 3.6,
    `Regularized model must maintain near-full effective rank (>= 3.6/4), got ${regDiag.effectiveRank.toFixed(3)}`,
  )
  assert.ok(
    regDiag.meanStd >= 0.75,
    `Regularized model must maintain unit-scale std (>= 0.75), got ${regDiag.meanStd.toFixed(3)}`,
  )
  assert.ok(
    regDiag.offDiagCovNorm < 0.25,
    `Off-diagonal covariance norm must stay small (< 0.25), got ${regDiag.offDiagCovNorm.toFixed(3)}`,
  )
  assert.ok(
    regMetrics.normalizedPredError < 0.08,
    `Normalized forward prediction MSE must be < 0.08, got ${regMetrics.normalizedPredError.toFixed(4)}`,
  )
  assert.ok(
    regMetrics.inverseAccuracy >= 0.95,
    `Inverse dynamics accuracy must be >= 95%, got ${(regMetrics.inverseAccuracy * 100).toFixed(1)}%`,
  )
  assert.ok(
    regMetrics.reachabilityAccuracy >= 0.92,
    `Asymmetric reachability accuracy must be >= 92%, got ${(regMetrics.reachabilityAccuracy * 100).toFixed(1)}%`,
  )

  // Verify asymmetric reachability head specifically respects the one-way gate (0,1)->(3,1) vs (3,1)->(0,1)
  const zLeft = regularized.encode(encodeGridObservation({ x: 0, y: 1 }))
  const zRight = regularized.encode(encodeGridObservation({ x: 3, y: 1 }))
  const reachLR = regularized.predictReachability(zLeft, zRight)
  const reachRL = regularized.predictReachability(zRight, zLeft)
  assert.equal(reachLR.reachable, true, 'Left -> Right across one-way gate must be predicted reachable')
  assert.equal(reachRL.reachable, false, 'Right -> Left against one-way gate must be predicted unreachable')

  // Verify uncertainty head distinguishes in-distribution states from out-of-distribution states
  const oodObs = [4.5, -4.2, 3.0, -3.5, 2.8, -2.9, 5.0, -5.0]
  const zOod = regularized.encode(oodObs)
  const uncOod = regularized.predictUncertainty(zOod, 0).totalUncertainty
  assert.ok(
    uncOod > regMetrics.meanUncertaintyInDist * 2.0,
    `OOD uncertainty (${uncOod.toFixed(3)}) must strictly exceed 2x in-distribution mean (${regMetrics.meanUncertaintyInDist.toFixed(3)})`,
  )

  // Verify latent-space MPC planning solves a multi-step goal in the true ground-truth environment
  const startCoord: GridCoord = { x: 0, y: 0 }
  const goalCoord: GridCoord = { x: 3, y: 2 }
  const plan = regularized.planMpc(encodeGridObservation(startCoord), encodeGridObservation(goalCoord), {
    horizon: 6,
    beamWidth: 64,
    goalTolerance: 0.2,
  })
  assert.ok(plan.actions.length >= 4 && plan.actions.length <= 6, `Expected 4..6 MPC steps, got ${plan.actions.length}`)
  let simCoord = startCoord
  for (const act of plan.actions) {
    simCoord = stepGridWorld(simCoord, act)
  }
  assert.equal(
    simCoord.x === goalCoord.x && simCoord.y === goalCoord.y,
    true,
    `MPC latent plan must reach exact ground-truth goal (${goalCoord.x},${goalCoord.y}), landed at (${simCoord.x},${simCoord.y})`,
  )

  // Negative-control mutant 1: disable LeJEPA/VICReg anti-collapse regularization
  const collapsed = new LatentWorldModel({
    obsDim: 8,
    latentDim: 4,
    actionCount: 4,
    encoderHiddenDim: 16,
    predictorHiddenDim: 24,
    headHiddenDim: 20,
    seed: 4242,
    enableAntiCollapse: false,
    lambdaPred: 1.0,
    learningRate: 0.015,
    weightDecay: 1e-3,
  })
  const colMetrics = collapsed.train(transitions, {
    epochs: 260,
    headEpochs: 200,
    reachabilitySamples,
  })
  const colDiag = colMetrics.embeddingDiagnostics
  assert.equal(colDiag.isCollapsed, true, 'Mutant 1: disabling anti-collapse must induce representation collapse')
  assert.ok(
    colDiag.meanStd < 0.08,
    `Mutant 1: collapsed meanStd must fall below 0.08, got ${colDiag.meanStd.toFixed(4)}`,
  )
  assert.ok(
    colDiag.activeDimensions < regDiag.activeDimensions,
    `Mutant 1: collapsed active dimensions (${colDiag.activeDimensions}) must drop strictly below regularized (${regDiag.activeDimensions})`,
  )

  return {
    regularizedRank: regDiag.effectiveRank,
    collapsedRank: colDiag.activeDimensions,
    inverseAcc: regMetrics.inverseAccuracy,
    reachAcc: regMetrics.reachabilityAccuracy,
    mpcSteps: plan.actions.length,
  }
}

// ============================================================================
// 2. Crutchfield Computational Mechanics CSSR
// ============================================================================

function generateGoldenMeanStream(length: number, phaseOffset: number): StreamEvent[] {
  const out: StreamEvent[] = []
  const seq = BINARY_DE_BRUIJN_10
  let cursor = Math.abs(phaseOffset) % seq.length
  let state: 'A' | 'B' = 'A' // A: last was 1 (P(0)=0.5, P(1)=0.5); B: last was 0 (P(1)=1.0)
  for (let t = 0; t < length; t += 1) {
    if (state === 'A') {
      const bit = seq[cursor] ?? 0
      cursor = (cursor + 1) % seq.length
      if (bit === 0) {
        out.push({ observation: '0' })
        state = 'B'
      } else {
        out.push({ observation: '1' })
        state = 'A'
      }
    } else {
      out.push({ observation: '1' })
      state = 'A'
    }
  }
  return out
}

function generateEvenProcessStream(length: number, phaseOffset: number): StreamEvent[] {
  // Standard Even Process: runs of '1' between '0's always have even length
  const out: StreamEvent[] = []
  const seq = BINARY_DE_BRUIJN_10
  let cursor = Math.abs(phaseOffset) % seq.length
  let state: 'EVEN' | 'ODD' = 'EVEN'
  for (let t = 0; t < length; t += 1) {
    if (state === 'EVEN') {
      const bit = seq[cursor] ?? 0
      cursor = (cursor + 1) % seq.length
      if (bit === 0) {
        out.push({ observation: '0' })
        state = 'EVEN'
      } else {
        out.push({ observation: '1' })
        state = 'ODD'
      }
    } else {
      out.push({ observation: '1' })
      state = 'EVEN'
    }
  }
  return out
}

function generateThreeStateEvenPairStream(length: number, phaseOffset: number): StreamEvent[] {
  // 3-state Even-Pair-Reset process: S0 -0(0.5)-> S0, S0 -1(0.5)-> S1 -1(1.0)-> S2 -0(1.0)-> S0
  const out: StreamEvent[] = []
  const seq = BINARY_DE_BRUIJN_10
  let cursor = Math.abs(phaseOffset) % seq.length
  let state: 0 | 1 | 2 = 0
  for (let t = 0; t < length; t += 1) {
    if (state === 0) {
      const bit = seq[cursor] ?? 0
      cursor = (cursor + 1) % seq.length
      if (bit === 0) {
        out.push({ observation: '0' })
        state = 0
      } else {
        out.push({ observation: '1' })
        state = 1
      }
    } else if (state === 1) {
      out.push({ observation: '1' })
      state = 2
    } else {
      out.push({ observation: '0' })
      state = 0
    }
  }
  return out
}

function generateHiddenDoorStream(length: number, phaseOffset: number): StreamEvent[] {
  // 3-state action-conditioned combination-lock hidden-door automaton: LOCKED -> ARMED -> UNLOCKED.
  // Driven by the exact ternary De Bruijn sequence B(3, 6) visiting every 6-action tuple uniformly.
  const out: StreamEvent[] = []
  const seq = TERNARY_DE_BRUIJN_6
  let cursor = Math.abs(phaseOffset) % seq.length
  let hidden: 'LOCKED' | 'ARMED' | 'UNLOCKED' = 'LOCKED'
  const actions = ['turn', 'push', 'reset'] as const

  for (let t = 0; t < length; t += 1) {
    const actIdx = seq[cursor] ?? 0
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

function verifyCssr(): {
  goldenMeanStates: number
  evenHorizonStates: number
  evenPairStates: number
  hiddenDoorStates: number
} {
  // 2a. 2-state Golden Mean Process
  const gmStream = generateGoldenMeanStream(24_000, 101)
  const gmMachine = reconstructCausalStates(gmStream, {
    maxHistoryLength: 3,
    l1Threshold: 0.08,
    minHistoryCount: 25,
  })
  assert.equal(gmMachine.recurrentStateCount, 2, `Golden Mean must recover exact 2 recurrent states, got ${gmMachine.recurrentStateCount}`)
  assert.equal(gmMachine.totalStateCount, 2, `Golden Mean must recover exact 2 total states, got ${gmMachine.totalStateCount}`)
  assert.equal(gmMachine.isDeterministic, true, 'Golden Mean epsilon-machine must be strictly unifilar/deterministic')

  const gmP0s = gmMachine.states
    .map(s => s.actionMorphs['*']?.['0'] ?? 0)
    .sort((a, b) => a - b)
  assert.ok((gmP0s[0] ?? 1) < 0.01, `Golden Mean state B must forbid 0, got P(0)=${gmP0s[0]}`)
  assert.ok(Math.abs((gmP0s[1] ?? 0) - 0.5) < 0.03, `Golden Mean state A must have P(0)~0.5, got ${gmP0s[1]}`)
  // Theoretical statistical complexity C_mu = H(2/3, 1/3) = 0.9183 bits, entropy rate h_mu = 2/3 = 0.6667 bits
  assert.ok(
    Math.abs(gmMachine.statisticalComplexityBits - 0.9183) < 0.04,
    `Golden Mean C_mu must be ~0.9183 bits, got ${gmMachine.statisticalComplexityBits.toFixed(4)}`,
  )
  assert.ok(
    Math.abs(gmMachine.entropyRateBits - 0.6667) < 0.04,
    `Golden Mean entropy rate h_mu must be ~0.6667 bits, got ${gmMachine.entropyRateBits.toFixed(4)}`,
  )

  // 2b. 3-state Even Process (finite-horizon L=2 standard Even Process -> 3 deterministic causal states: even, odd, unsync)
  const evenStream = generateEvenProcessStream(30_000, 202)
  const evenMachine = reconstructCausalStates(evenStream, {
    maxHistoryLength: 2,
    l1Threshold: 0.07,
    minHistoryCount: 30,
  })
  assert.equal(
    evenMachine.totalStateCount,
    3,
    `Finite-horizon L=2 Even Process must recover exact 3 deterministic states (even, odd, unsync), got ${evenMachine.totalStateCount}`,
  )
  assert.equal(evenMachine.isDeterministic, true, 'Even Process finite-horizon machine must be strictly deterministic')
  const evenP0s = evenMachine.states
    .map(s => s.actionMorphs['*']?.['0'] ?? 0)
    .sort((a, b) => a - b)
  assert.ok((evenP0s[0] ?? 1) < 0.01, `Even Process odd state must have P(0)=0, got ${evenP0s[0]}`)
  assert.ok(Math.abs((evenP0s[1] ?? 0) - 1 / 3) < 0.035, `Even Process unsync state must have P(0)~1/3, got ${evenP0s[1]}`)
  assert.ok(Math.abs((evenP0s[2] ?? 0) - 0.5) < 0.035, `Even Process even state must have P(0)~0.5, got ${evenP0s[2]}`)

  // 2b-ii. 3-state Even-Pair-Reset Process (exact 3 recurrent states at L=3)
  const evenPairStream = generateThreeStateEvenPairStream(24_000, 203)
  const evenPairMachine = reconstructCausalStates(evenPairStream, {
    maxHistoryLength: 3,
    l1Threshold: 0.08,
    minHistoryCount: 25,
  })
  assert.equal(
    evenPairMachine.recurrentStateCount,
    3,
    `3-state Even-Pair process must recover exact 3 recurrent states, got ${evenPairMachine.recurrentStateCount}`,
  )
  assert.equal(evenPairMachine.isDeterministic, true, '3-state Even-Pair machine must be deterministic')
  const epP0s = evenPairMachine.states
    .map(s => s.actionMorphs['*']?.['0'] ?? 0)
    .sort((a, b) => a - b)
  assert.ok((epP0s[0] ?? 1) < 0.01 && Math.abs((epP0s[1] ?? 0) - 0.5) < 0.03 && (epP0s[2] ?? 0) > 0.99)

  // 2c. Action-conditioned 3-state Hidden-Door Automaton (epsilon-transducer)
  const doorStream = generateHiddenDoorStream(30_000, 303)
  const doorMachine = reconstructCausalStates(doorStream, {
    maxHistoryLength: 2,
    l1Threshold: 0.08,
    minHistoryCount: 20,
  })
  assert.equal(
    doorMachine.recurrentStateCount,
    3,
    `Hidden-door transducer must recover exact 3 recurrent causal states, got ${doorMachine.recurrentStateCount}`,
  )
  assert.equal(doorMachine.isDeterministic, true, 'Hidden-door transducer must be strictly deterministic')

  // Verify history splitting resolved ambiguous '(turn, click)' across LOCKED, ARMED, and UNLOCKED:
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
  assert.ok(
    sLocked !== null && sArmed !== null && sUnlocked !== null,
    'LOCKED, ARMED, and UNLOCKED histories must all classify cleanly',
  )
  assert.equal(
    new Set([sLocked, sArmed, sUnlocked]).size,
    3,
    'CSSR must separate LOCKED, ARMED (1 turn), and UNLOCKED (2 turns) into 3 distinct causal states',
  )
  const pushDistUnlocked = doorMachine.predictDistribution(sUnlocked, 'push')
  const pushDistArmed = doorMachine.predictDistribution(sArmed, 'push')
  const turnDistUnlocked = doorMachine.predictDistribution(sUnlocked, 'turn')
  assert.equal(pushDistUnlocked['open'], 1, 'UNLOCKED causal state must predict push -> open with prob 1')
  assert.equal(pushDistArmed['thud'], 1, 'ARMED causal state must predict push -> thud with prob 1')
  assert.equal(turnDistUnlocked['beep'], 1, 'UNLOCKED causal state must predict turn -> beep with prob 1')

  // Negative-control mutant 2: insufficient history length L=1 on Even Process misses the forbidden-0 odd state
  const truncatedEven = reconstructCausalStates(evenStream, {
    maxHistoryLength: 1,
    l1Threshold: 0.07,
    minHistoryCount: 30,
  })
  const minP0Truncated = Math.min(...truncatedEven.states.map(s => s.actionMorphs['*']?.['0'] ?? 1))
  assert.ok(
    minP0Truncated > 0.15,
    `Mutant 2: L=1 truncation on Even Process must fail to isolate P(0)=0 odd state, got min P(0)=${minP0Truncated}`,
  )

  return {
    goldenMeanStates: gmMachine.recurrentStateCount,
    evenHorizonStates: evenMachine.totalStateCount,
    evenPairStates: evenPairMachine.recurrentStateCount,
    hiddenDoorStates: doorMachine.recurrentStateCount,
  }
}

// ============================================================================
// 3. Exact Behavioral Bisimulation Quotient Reduction
// ============================================================================

function verifyBisimulationQuotient(): {
  originalStates: number
  quotientStates: number
  compressionRatio: number
} {
  // 14-state LTS with redundant symmetric copies PLUS a deceptive observation-identical trap state!
  // Clones:
  // - start_a, start_b, start_c (3 bisimilar copies)
  // - locked_a, locked_b (2 bisimilar copies)
  // - unlocked_a, unlocked_b, unlocked_c (3 bisimilar copies -> lead to goal)
  // - trap_a, trap_b (2 bisimilar copies with SAME observation 'hall_open' as unlocked, but 'enter' leads to dead!)
  // - dead_a, dead_b (2 bisimilar copies)
  // - goal_a, goal_b (2 bisimilar goal copies)
  // Exact minimal bisimulation quotient MUST have exactly 6 blocks (14 -> 6)!
  const states = [
    'start_a', 'start_b', 'start_c',
    'locked_a', 'locked_b',
    'unlocked_a', 'unlocked_b', 'unlocked_c',
    'trap_a', 'trap_b',
    'dead_a', 'dead_b',
    'goal_a', 'goal_b',
  ]
  const obs = new Map<string, string>([
    ['start_a', 'entry'], ['start_b', 'entry'], ['start_c', 'entry'],
    ['locked_a', 'hall_closed'], ['locked_b', 'hall_closed'],
    ['unlocked_a', 'hall_open'], ['unlocked_b', 'hall_open'], ['unlocked_c', 'hall_open'],
    ['trap_a', 'hall_open'], ['trap_b', 'hall_open'], // Identical local obs to unlocked!
    ['dead_a', 'pit'], ['dead_b', 'pit'],
    ['goal_a', 'vault'], ['goal_b', 'vault'],
  ])
  const goals = new Set<string>(['goal_a', 'goal_b'])

  const lts: LabeledTransitionSystem = {
    states,
    actions: ['move', 'unlock', 'enter', 'bait'],
    observationOf: obs,
    goalStates: goals,
    transitions: [
      // start clones -> locked clones on move, trap clones on bait
      { from: 'start_a', action: 'move', to: 'locked_a' },
      { from: 'start_b', action: 'move', to: 'locked_b' },
      { from: 'start_c', action: 'move', to: 'locked_a' },
      { from: 'start_a', action: 'bait', to: 'trap_a' },
      { from: 'start_b', action: 'bait', to: 'trap_b' },
      { from: 'start_c', action: 'bait', to: 'trap_a' },

      // locked clones -> unlocked clones on unlock, stay locked on enter
      { from: 'locked_a', action: 'unlock', to: 'unlocked_a' },
      { from: 'locked_b', action: 'unlock', to: 'unlocked_c' },
      { from: 'locked_a', action: 'enter', to: 'locked_b' },
      { from: 'locked_b', action: 'enter', to: 'locked_a' },

      // unlocked clones -> goal clones on enter
      { from: 'unlocked_a', action: 'enter', to: 'goal_a' },
      { from: 'unlocked_b', action: 'enter', to: 'goal_b' },
      { from: 'unlocked_c', action: 'enter', to: 'goal_a' },

      // trap clones -> dead clones on enter (distinguishing them behaviorally from unlocked!)
      { from: 'trap_a', action: 'enter', to: 'dead_a' },
      { from: 'trap_b', action: 'enter', to: 'dead_b' },

      // dead clones loop to dead
      { from: 'dead_a', action: 'move', to: 'dead_b' },
      { from: 'dead_b', action: 'move', to: 'dead_a' },

      // goal clones loop to goal
      { from: 'goal_a', action: 'move', to: 'goal_b' },
      { from: 'goal_b', action: 'move', to: 'goal_a' },
    ],
  }

  const quotient = computeBisimulationQuotient(lts)
  assert.equal(quotient.originalStateCount, 14)
  assert.equal(
    quotient.quotientStateCount,
    6,
    `Bisimulation quotient must compress 14 redundant states to exact 6 behavioral blocks, got ${quotient.quotientStateCount}`,
  )
  assert.ok(quotient.compressionRatio > 2.3, 'Compression ratio must strictly exceed 2.3x')

  // Verify symmetric copies merged while deceptive trap stayed separated from unlocked
  assert.equal(quotient.stateToBlock.get('start_a'), quotient.stateToBlock.get('start_b'))
  assert.equal(quotient.stateToBlock.get('start_b'), quotient.stateToBlock.get('start_c'))
  assert.equal(quotient.stateToBlock.get('unlocked_a'), quotient.stateToBlock.get('unlocked_c'))
  assert.equal(quotient.stateToBlock.get('trap_a'), quotient.stateToBlock.get('trap_b'))
  assert.notEqual(
    quotient.stateToBlock.get('unlocked_a'),
    quotient.stateToBlock.get('trap_a'),
    'Bisimulation must strictly separate observationally identical trap states from goal-reaching unlocked states',
  )

  const homCheck = quotient.verifyQuotientHomomorphism(lts)
  assert.equal(homCheck.commutingDiagramValid, true, `Homomorphism must commute: ${homCheck.violations.join('; ')}`)
  assert.equal(homCheck.goalPreservationValid, true)
  assert.equal(homCheck.violations.length, 0)

  const reachCheck = quotient.verifyGoalReachabilityPreservation(lts)
  assert.equal(reachCheck.allPreserved, true, `Goal reachability must be 100% preserved: ${reachCheck.mismatches.join('; ')}`)
  assert.equal(reachCheck.checkedStartStates, 14)

  // Probabilistic bisimulation test (Larsen-Skou block-mass conservation): 6 states -> 3 blocks
  const probLts: LabeledTransitionSystem = {
    states: ['p0', 'p1', 'q0', 'q1', 'r0', 'r1'],
    actions: ['step'],
    observationOf: new Map([
      ['p0', 'start'], ['p1', 'start'],
      ['q0', 'mid'], ['q1', 'mid'],
      ['r0', 'end'], ['r1', 'end'],
    ]),
    goalStates: new Set(['r0', 'r1']),
    transitions: [
      // p0 splits 0.3 -> q0, 0.2 -> q1 (total 0.5 into q-block), 0.5 -> r0
      { from: 'p0', action: 'step', to: 'q0', probability: 0.3 },
      { from: 'p0', action: 'step', to: 'q1', probability: 0.2 },
      { from: 'p0', action: 'step', to: 'r0', probability: 0.5 },
      // p1 sends 0.5 -> q1, 0.5 -> r1 (same block-mass distribution!)
      { from: 'p1', action: 'step', to: 'q1', probability: 0.5 },
      { from: 'p1', action: 'step', to: 'r1', probability: 0.5 },
      { from: 'q0', action: 'step', to: 'r0', probability: 1.0 },
      { from: 'q1', action: 'step', to: 'r1', probability: 1.0 },
    ],
  }
  const probQuotient = computeBisimulationQuotient(probLts)
  assert.equal(probQuotient.quotientStateCount, 3, 'Probabilistic bisimulation must merge 6 states to 3 exact blocks')
  assert.equal(probQuotient.verifyQuotientHomomorphism(probLts).commutingDiagramValid, true)

  // Negative-control mutant 3: break one concrete transition and verify homomorphism check fails closed
  const mutatedLts: LabeledTransitionSystem = {
    ...lts,
    transitions: lts.transitions.map(t =>
      t.from === 'unlocked_b' && t.action === 'enter' ? { ...t, to: 'dead_a' } : t,
    ),
  }
  const badHom = quotient.verifyQuotientHomomorphism(mutatedLts)
  assert.equal(badHom.commutingDiagramValid, false, 'Mutant 3: corrupted transition must fail homomorphism check')
  assert.ok(badHom.violations.length > 0)

  return {
    originalStates: quotient.originalStateCount,
    quotientStates: quotient.quotientStateCount,
    compressionRatio: quotient.compressionRatio,
  }
}

// ============================================================================
// 4. Modern Hopfield Network, Ternary VSA, and Nine-System Memory
// ============================================================================

function verifyHopfieldMemory(): { exactRecallRate: number; betaSeparationLow: number; betaSeparationHigh: number } {
  const dim = 64
  const patternCount = 12
  const hopfield = new ModernHopfieldMemory(16.0)
  const stored: { id: string; vec: number[] }[] = []

  // Generate 12 exact mutually orthogonal Sylvester Walsh-Hadamard bipolar patterns (rows 1..12)
  const scale = 1 / Math.sqrt(dim)
  for (let p = 0; p < patternCount; p += 1) {
    const row = p + 1
    const vec: number[] = []
    for (let i = 0; i < dim; i += 1) {
      let bits = row & i
      let parity = 0
      while (bits > 0) {
        parity ^= bits & 1
        bits >>>= 1
      }
      vec.push(parity === 0 ? scale : -scale)
    }
    const id = `pat_${p}`
    stored.push({ id, vec })
    hopfield.store(id, vec, `memory_${p}`)
  }

  // Test 30% corruption (19 of 64 signs flipped) across ALL 12 patterns
  const corruptCount = Math.floor(dim * 0.30)
  let exactMatches = 0
  for (let p = 0; p < patternCount; p += 1) {
    const entry = stored[p]
    assert.ok(entry !== undefined)
    const cue = [...entry.vec]
    for (let i = 0; i < corruptCount; i += 1) {
      const idx = (i * 3 + p * 5) % dim
      cue[idx] = -(cue[idx] ?? 0)
    }
    const res = hopfield.retrieve(cue, { beta: 20.0, maxSteps: 10 })
    assert.equal(res.energyMonotonic, true, `Hopfield energy must be monotonically non-increasing for ${entry.id}`)
    if (res.matchedId === entry.id && res.l2Error < 1e-4 && res.cosineSimilarity > 0.99999) {
      exactMatches += 1
    }
  }
  const exactRecallRate = exactMatches / patternCount
  assert.equal(exactRecallRate, 1, `Modern Hopfield must achieve 100% exact recall from 30%-corrupted cues, got ${exactMatches}/${patternCount}`)

  // Verify exponential sharpening with inverse temperature beta
  const testEntry = stored[0]
  assert.ok(testEntry !== undefined)
  const probeCue = [...testEntry.vec]
  for (let i = 0; i < corruptCount; i += 1) {
    probeCue[i] = -(probeCue[i] ?? 0)
  }
  const stepLow = hopfield.step(probeCue, 2.0)
  const stepMid = hopfield.step(probeCue, 10.0)
  const stepHigh = hopfield.step(probeCue, 30.0)
  assert.ok(
    stepLow.topWeight < stepMid.topWeight && stepMid.topWeight < stepHigh.topWeight,
    `Softmax sharpness must increase strictly with beta: ${stepLow.topWeight.toFixed(4)} < ${stepMid.topWeight.toFixed(4)} < ${stepHigh.topWeight.toFixed(4)}`,
  )
  assert.ok(
    stepHigh.entropy < stepMid.entropy && stepMid.entropy < stepLow.entropy,
    'Attention entropy must decrease strictly as beta rises',
  )
  assert.ok(stepHigh.topWeight > 0.995, `High beta=30 must concentrate >99.5% mass on target, got ${stepHigh.topWeight.toFixed(4)}`)

  // Negative-control mutant 4: 60% sign flip (anti-correlated cue) must NOT recover exact original pattern
  const invertedCue = [...testEntry.vec]
  for (let i = 0; i < Math.floor(dim * 0.65); i += 1) {
    invertedCue[i] = -(invertedCue[i] ?? 0)
  }
  const badRes = hopfield.retrieve(invertedCue, { beta: 20.0, maxSteps: 10 })
  assert.ok(
    badRes.matchedId !== testEntry.id || badRes.l2Error > 0.5,
    'Mutant 4: 65%-inverted cue must fail to recall original pattern',
  )

  return {
    exactRecallRate,
    betaSeparationLow: stepLow.topWeight,
    betaSeparationHigh: stepHigh.topWeight,
  }
}

function verifyTernaryVsa(): { twoRoleMinMargin: number; fourRoleMinMargin: number } {
  const vsa = new TernaryVsa(2048, 9001)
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
  let zeroCount = 0
  for (const t of rec2) {
    assert.ok(t === -1 || t === 0 || t === 1, 'Bundled VSA entry must stay in balanced ternary {-1, 0, +1}')
    if (t === 0) {
      zeroCount += 1
    }
  }
  assert.ok(zeroCount > 500, `2-term balanced ternary bundle must exhibit neutral 0 ties, got ${zeroCount}`)

  const qColor = vsa.queryRole(rec2, 'color')
  const qShape = vsa.queryRole(rec2, 'shape')
  assert.equal(qColor.bestMatch?.name, 'red', `Unbinding color must recover red, got ${qColor.bestMatch?.name}`)
  assert.equal(qShape.bestMatch?.name, 'triangle', `Unbinding shape must recover triangle, got ${qShape.bestMatch?.name}`)
  assert.ok(qColor.separationMargin > 0.45, `Color separation margin must be > 0.45, got ${qColor.separationMargin.toFixed(3)}`)
  assert.ok(qShape.separationMargin > 0.45, `Shape separation margin must be > 0.45, got ${qShape.separationMargin.toFixed(3)}`)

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
  let minMargin4 = Number.POSITIVE_INFINITY
  for (const [role, expectedFiller] of checks4) {
    const q = vsa.queryRole(rec4, role)
    assert.equal(q.bestMatch?.name, expectedFiller, `4-role unbind(${role}) must recover ${expectedFiller}`)
    if (q.separationMargin < minMargin4) {
      minMargin4 = q.separationMargin
    }
  }
  assert.ok(minMargin4 > 0.25, `4-role unbinding min separation margin must exceed 0.25, got ${minMargin4.toFixed(3)}`)

  // Cyclic permutation ordered sequence encoding
  const seqActions = ['open_box', 'take_key', 'unlock_door', 'enter_goal']
  const seqVec = vsa.encodeSequence(seqActions)
  for (let pos = 0; pos < seqActions.length; pos += 1) {
    const q = vsa.querySequencePosition(seqVec, pos)
    assert.equal(q.bestMatch?.name, seqActions[pos], `Sequence position ${pos} must recover ${seqActions[pos]}`)
  }
  const reversedSeqVec = vsa.encodeSequence([...seqActions].reverse())
  assert.ok(
    Math.abs(vsa.cosineSimilarity(seqVec, reversedSeqVec)) < 0.15,
    'Permuted sequences with different order must remain nearly orthogonal',
  )

  // Exact bijective Z_3 modular binding on sparse balanced ternary vectors containing zeros
  const sparseRole = vsa.sparseSymbol('sparse_role', 0.6)
  const sparseFiller = vsa.sparseSymbol('sparse_filler', 0.6)
  const boundMod = vsa.bindModular(sparseRole, sparseFiller)
  const recoveredMod = vsa.unbindModular(boundMod, sparseRole)
  for (let i = 0; i < vsa.dimension; i += 1) {
    assert.equal(recoveredMod[i], sparseFiller[i], `Modular Z_3 unbinding must be exact at coordinate ${i}`)
  }

  // Negative-control mutant 5: unbinding with an absent role ('temperature') produces noise-floor similarity
  const wrongRoleQuery = vsa.queryRole(rec2, 'temperature', ['red', 'triangle', 'blue', 'circle'])
  const maxNoiseSim = Math.abs(wrongRoleQuery.bestMatch?.cosineSimilarity ?? 0)
  assert.ok(
    maxNoiseSim < 0.12,
    `Mutant 5: wrong-role unbinding must stay at noise floor (< 0.12), got ${maxNoiseSim.toFixed(4)}`,
  )

  return {
    twoRoleMinMargin: Math.min(qColor.separationMargin, qShape.separationMargin),
    fourRoleMinMargin: minMargin4,
  }
}

function verifyNineSystemMemory(): {
  conceptsMerged: number
  skillsPromoted: number
  failuresRetained: number
  hopfieldIndexed: number
} {
  const mem = new NineSystemMemory({
    sensoryCapacity: 4,
    workingCapacity: 3,
    vsaDimension: 512,
    hopfieldBeta: 14.0,
  })

  // 1. Sensory ring buffer (push 6 entries into capacity 4 -> retains latest 4)
  for (let t = 0; t < 6; t += 1) {
    mem.recordSensory({
      id: `sens_${t}`,
      tick: t,
      domain: 'key_door',
      observationChannels: [t, t % 2, 1],
      featureVector: [1, 0, 0, 0, 0, 0, 0, 0],
      structuralTags: ['grid', 'door'],
      salience: 0.4 + 0.1 * t,
      reliability: 0.9,
      retrievalCost: 0.05,
      expectedUtility: 0.3,
    })
  }
  assert.equal(mem.sensory.length, 4, 'Sensory ring buffer must respect capacity 4')
  assert.equal(mem.sensory[0]?.id, 'sens_2', 'Sensory ring buffer must retain newest entries')

  // 2. Working memory priority capacity (push 5 slots into capacity 3 -> retains top 3 focus priorities)
  const vsaSlotVec: readonly BalancedTrit[] = mem.vsa.encodeRecord([
    ['role_goal', 'open_vault'],
    ['role_blocker', 'locked_door'],
  ])
  for (let i = 0; i < 5; i += 1) {
    mem.putWorking({
      id: `wm_${i}`,
      label: `slot_${i}`,
      domain: 'key_door',
      activeGoal: 'reach_vault',
      focusPriority: i * 0.2,
      featureVector: [0, 1, 0, 0, 0, 0, 0, 0],
      structuralTags: ['key', 'door'],
      vsaBinding: i === 4 ? vsaSlotVec : undefined,
      reliability: 0.95,
      retrievalCost: 0.02,
      expectedUtility: 0.7,
    })
  }
  assert.equal(mem.working.length, 3, 'Working memory must cap at capacity 3')
  assert.equal(mem.working[0]?.id, 'wm_4', 'Working memory must retain highest focus priority slot first')

  // 3. Episodic memory: 3 verified successful runs of the same macro trace + 1 failed run
  const unlockTrace = ['go_south', 'push_block_to_switch', 'enter_unlocked_door', 'reach_goal']
  for (let e = 0; e < 3; e += 1) {
    mem.recordEpisode({
      id: `ep_ok_${e}`,
      problemId: 'prob_key_door',
      domain: 'key_door',
      states: ['s0', 's1', 's2', 's3', 'goal'],
      actions: unlockTrace,
      totalCost: 4,
      succeeded: true,
      verified: true,
      tick: 10 + e,
      featureVector: [0.2, 0.8, 0.5, 0.1, 0, 0, 0, 0],
      structuralTags: ['key', 'switch', 'door', 'asymmetric_gate'],
      reliability: 0.95,
      retrievalCost: 0.12,
      expectedUtility: 0.85,
    })
  }
  mem.recordEpisode({
    id: 'ep_fail_0',
    problemId: 'prob_key_door',
    domain: 'key_door',
    states: ['s0', 's1_locked'],
    actions: ['rush_door', 'ram_door'],
    totalCost: 2,
    succeeded: false,
    verified: false,
    tick: 14,
    featureVector: [0.9, 0.1, 0, 0, 0, 0, 0, 0],
    structuralTags: ['door', 'blocked'],
    reliability: 0.1,
    retrievalCost: 0.1,
    expectedUtility: 0.2,
  })

  // 4. Semantic memory: 2 duplicate concepts with identical canonical signature + 2 near-identical vectors + 1 distinct concept
  mem.addSemanticConcept({
    id: 'sem_switch_1',
    conceptName: 'switch_unlocks_door',
    canonicalSignature: 'causal:block_on_switch=>door_open',
    predicateDescription: 'Placing movable block onto switch tile opens locked door',
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'causal_unlock', 'asymmetric_gate'],
    featureVector: [0, 0, 1, 0, 0, 0, 0, 0],
    confidence: 0.85,
    supportCount: 2,
    retrievalCost: 0.08,
    expectedUtility: 0.9,
    mergedFromIds: [],
  })
  mem.addSemanticConcept({
    id: 'sem_switch_2',
    conceptName: 'pressure_plate_opens_gate',
    canonicalSignature: 'causal:block_on_switch=>door_open',
    predicateDescription: 'Duplicate formulation of switch unlocking door',
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'pressure_plate'],
    featureVector: [0, 0, 0.99, 0.02, 0, 0, 0, 0],
    confidence: 0.90,
    supportCount: 3,
    retrievalCost: 0.06,
    expectedUtility: 0.92,
    mergedFromIds: [],
  })
  mem.addSemanticConcept({
    id: 'sem_switch_3',
    conceptName: 'switch_unlock_near_dup',
    canonicalSignature: 'causal:switch_near_dup',
    predicateDescription: 'Near-duplicate vector concept in same domain',
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'causal_unlock'],
    featureVector: [0, 0, 0.998, 0.01, 0, 0, 0, 0],
    confidence: 0.88,
    supportCount: 1,
    retrievalCost: 0.09,
    expectedUtility: 0.86,
    mergedFromIds: [],
  })
  mem.addSemanticConcept({
    id: 'sem_graph_analog',
    conceptName: 'dependency_prereq_unlock',
    canonicalSignature: 'graph:prereq_enables_edge',
    predicateDescription: 'Cross-domain prerequisite node unlocks gated transition edge',
    domain: 'software_build_graph',
    structuralTags: ['asymmetric_gate', 'causal_unlock', 'prereq', 'door'],
    featureVector: [0, 0, 0, 1, 0, 0, 0, 0],
    confidence: 0.94,
    supportCount: 5,
    retrievalCost: 0.05,
    expectedUtility: 0.95,
    mergedFromIds: [],
  })

  // 5. Procedural memory (add one unreliable skill that collides with a known failure action)
  mem.addProceduralSkill({
    id: 'proc_naive_ram',
    skillName: 'naive_ram_locked_door',
    actionSequence: ['ram_door', 'step_east'],
    preconditionTags: ['door'],
    effectTags: ['door'],
    domain: 'key_door',
    structuralTags: ['door'],
    featureVector: [0, 0, 0, 0, 1, 0, 0, 0],
    successCount: 1,
    attemptCount: 6,
    reliability: 0.25,
    averageCost: 9,
    retrievalCost: 0.2,
    expectedUtility: 0.2,
    promotedFromEpisodes: [],
  })

  // 6. Predictive memory
  mem.recordPredictiveRule({
    id: 'pred_switch',
    domain: 'key_door',
    preStateSignature: 'agent=4,block=5',
    action: 'push_block_to_switch',
    predictedNextSignature: 'agent=5,block=6,door=open',
    meanPredictionError: 0.01,
    observationCount: 12,
    structuralTags: ['switch', 'door'],
    featureVector: [0, 0, 0, 0, 0, 1, 0, 0],
    reliability: 0.98,
    retrievalCost: 0.04,
    expectedUtility: 0.8,
  })

  // 7. Problem memory
  mem.registerProblem({
    id: 'prob_key_door',
    problemClass: 'hidden_predicate_grid',
    domain: 'key_door',
    initialSignature: 'agent=0,block=5,door=closed',
    goalSignature: 'agent=3',
    structuralTags: ['key', 'switch', 'door', 'asymmetric_gate'],
    featureVector: [0, 0, 0, 0, 0, 0, 1, 0],
    solvedCount: 3,
    attemptCount: 4,
    bestCost: 4,
    linkedSkillIds: [],
    linkedFailureIds: [],
    reliability: 0.75,
    retrievalCost: 0.05,
    expectedUtility: 0.8,
  })

  // 8. Failure memory: 3 distinct structured counterexamples + 1 duplicate occurrence of fail_1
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
    featureVector: [0, 0, 0, 0, 0, 0, 0, 1],
    reliability: 1.0,
    retrievalCost: 0.03,
    expectedUtility: 0.98,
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
    featureVector: [0, 0, 0, 0, 0, 0, 0, 1],
    reliability: 1.0,
    retrievalCost: 0.03,
    expectedUtility: 0.98,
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
    featureVector: [0.5, 0.5, 0, 0, 0, 0, 0, 0.7],
    reliability: 1.0,
    retrievalCost: 0.04,
    expectedUtility: 0.95,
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
    featureVector: [0, 0.7, 0.7, 0, 0, 0, 0, 0],
    reliability: 1.0,
    retrievalCost: 0.04,
    expectedUtility: 0.9,
  })

  // 9. Metacognitive memory: compare blind BFS vs CEGAR-A* on hidden_predicate_grid
  mem.recordMetacognitive({
    id: 'meta_bfs',
    solverName: 'blind_bfs',
    representationName: 'raw_grid',
    problemClass: 'hidden_predicate_grid',
    domain: 'key_door',
    solveSuccessRate: 0.35,
    meanExpansions: 480,
    meanWallMs: 12.5,
    calibrationError: 0.25,
    sampleCount: 10,
    structuralTags: ['solver', 'hidden_predicate_grid'],
    featureVector: [1, 1, 0, 0, 0, 0, 0, 0],
    reliability: 0.85,
    retrievalCost: 0.02,
    expectedUtility: 0.4,
  })
  mem.recordMetacognitive({
    id: 'meta_cegar_astar',
    solverName: 'cegar_quasimetric_astar',
    representationName: 'bisimulation_quotient',
    problemClass: 'hidden_predicate_grid',
    domain: 'key_door',
    solveSuccessRate: 0.98,
    meanExpansions: 18,
    meanWallMs: 1.2,
    calibrationError: 0.03,
    sampleCount: 10,
    structuralTags: ['solver', 'hidden_predicate_grid'],
    featureVector: [0, 1, 1, 0, 0, 0, 0, 0],
    reliability: 0.98,
    retrievalCost: 0.02,
    expectedUtility: 0.95,
  })

  // Verify all 9 memory systems are populated
  const counts = mem.countsBySystem()
  for (const [sysName, count] of Object.entries(counts)) {
    assert.ok(count > 0, `Memory system '${sysName}' must be populated, got count=${count}`)
  }

  // Verify metacognitive solver recommendation selects CEGAR-A* over blind BFS
  const recommended = mem.recommendSolver('hidden_predicate_grid')
  assert.equal(recommended?.solverName, 'cegar_quasimetric_astar')

  // Run wake-sleep consolidation
  const report = mem.consolidate({
    semanticMergeSimilarity: 0.96,
    minEpisodeSupportForSkill: 2,
    minSuccessRateForSkill: 0.75,
  })

  assert.equal(report.semanticBefore, 4)
  assert.equal(report.semanticAfter, 2, `Expected 3 equivalent semantic concepts merged into 1 (+1 distinct = 2), got ${report.semanticAfter}`)
  assert.equal(report.conceptsMerged, 2)
  assert.equal(report.skillsPromoted, 1, `Expected recurring verified unlock trace promoted to 1 skill, got ${report.skillsPromoted}`)
  assert.equal(report.proceduralAfter, report.proceduralBefore + 1)
  assert.equal(report.allFailureCounterexamplesRetained, true, 'Consolidation must retain 100% of distinct failure counterexamples')
  assert.equal(report.distinctFailureKeysBefore, 3)
  assert.equal(report.distinctFailureKeysAfter, 3)
  assert.ok(report.hopfieldPatternsIndexed >= 6, 'Consolidation must populate internal Hopfield associative index')

  // Verify every violated predicate survived consolidation and duplicate failure preserved both witness traces
  const predicates = new Set(mem.failure.map(f => f.violatedPredicate))
  assert.equal(predicates.has('door_must_be_open_before_entry'), true)
  assert.equal(predicates.has('block_must_not_enter_corner_deadlock'), true)
  assert.equal(predicates.has('blind_bfs_exceeded_expansion_budget'), true)
  const lockedFail = mem.failure.find(f => f.violatedPredicate === 'door_must_be_open_before_entry')
  assert.equal(lockedFail?.occurrenceCount, 2, 'Duplicate failure occurrence must accumulate occurrenceCount=2')
  assert.equal(lockedFail?.witnessTraces.length, 2, 'Duplicate failure must retain all witness traces')

  // Verify structural case-based retrieval formula R(k, P) = w1*Sim + w2*App + w3*Rel + w4*Util - w5*Cost
  const weights = {
    similarity: 0.30,
    applicability: 0.25,
    reliability: 0.20,
    expectedUtility: 0.20,
    retrievalCost: 0.05,
  }
  const retrieved = mem.retrieveRelevant({
    domain: 'key_door',
    structuralTags: ['switch', 'door', 'asymmetric_gate', 'causal_unlock'],
    requiredTags: ['door'],
    featureVector: [0, 0, 1, 0, 0, 0, 0, 0],
    systems: ['semantic', 'procedural', 'failure'],
    weights,
    topK: 10,
  })
  assert.ok(retrieved.length >= 4)

  // Verify exact algebraic scoring identity on every returned item
  for (const r of retrieved) {
    const recomputed =
      weights.similarity * r.score.similarity +
      weights.applicability * r.score.applicability +
      weights.reliability * r.score.reliability +
      weights.expectedUtility * r.score.expectedUtility -
      weights.retrievalCost * r.score.retrievalCost
    assert.ok(
      Math.abs(recomputed - r.score.totalScore) < 1e-12,
      `Retrieval score breakdown must match R(k, P) exactly for ${r.id}`,
    )
  }

  // Verify promoted reliable unlock skill strictly outranks the unreliable failure-colliding naive ram skill
  const promotedResult = retrieved.find(r => r.system === 'procedural' && r.id !== 'proc_naive_ram')
  const naiveResult = retrieved.find(r => r.id === 'proc_naive_ram')
  assert.ok(promotedResult !== undefined && naiveResult !== undefined)
  assert.ok(
    promotedResult.score.totalScore > naiveResult.score.totalScore,
    'Promoted verified skill must strictly outrank unreliable failure-colliding skill',
  )

  // Verify internal Hopfield memory retrieves consolidated concept from a noisy cue
  const noisySwitchCue = [0.05, -0.05, 0.92, 0.05, -0.05, 0.05, -0.05, 0.05]
  const hopRecall = mem.hopfield.retrieve(noisySwitchCue, { beta: 14.0 })
  assert.equal(hopRecall.matchedId, 'semantic:sem_switch_1', `Hopfield cue must recall consolidated switch concept, got ${hopRecall.matchedId}`)

  return {
    conceptsMerged: report.conceptsMerged,
    skillsPromoted: report.skillsPromoted,
    failuresRetained: report.distinctFailureKeysAfter,
    hopfieldIndexed: report.hopfieldPatternsIndexed,
  }
}

function main(): void {
  const t0 = performance.now()

  const wm = verifyLatentWorldModel()
  const cssr = verifyCssr()
  const bisim = verifyBisimulationQuotient()
  const hop = verifyHopfieldMemory()
  const vsa = verifyTernaryVsa()
  const nine = verifyNineSystemMemory()

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS world-model-and-memory` +
      ` | jepa rank=${wm.regularizedRank.toFixed(2)}/4 (mutant_active=${wm.collapsedRank}) inv=${(wm.inverseAcc * 100).toFixed(0)}% reach=${(wm.reachAcc * 100).toFixed(0)}% mpc=${wm.mpcSteps}steps` +
      ` | cssr gm=${cssr.goldenMeanStates} even=${cssr.evenHorizonStates}/${cssr.evenPairStates} door=${cssr.hiddenDoorStates}` +
      ` | bisim ${bisim.originalStates}->${bisim.quotientStates} (${bisim.compressionRatio.toFixed(2)}x)` +
      ` | hopfield recall=${(hop.exactRecallRate * 100).toFixed(0)}% beta_w=${hop.betaSeparationLow.toFixed(2)}->${hop.betaSeparationHigh.toFixed(3)}` +
      ` | vsa margin2=${vsa.twoRoleMinMargin.toFixed(2)} margin4=${vsa.fourRoleMinMargin.toFixed(2)}` +
      ` | 9mem merged=${nine.conceptsMerged} promoted=${nine.skillsPromoted} fail_retained=${nine.failuresRetained}/3 hop=${nine.hopfieldIndexed}` +
      ` | mutants=5/5 killed | ${elapsedMs}ms`,
  )
}

main()
