/**
 * Deterministic verification suite: Universal Associative Operator R(q) = V sigma(K^T q),
 * Modern Hopfield Energy Descent E(q), Order-3 Reversible Ternary Embedding U_R^3 = I,
 * Fixed-Law Tripartite Learning s = (x, m, w), Partial-Observation Local Branching,
 * and Negative-Control Mutants.
 *
 * Strictly deterministic (zero Math.random).
 */

import assert from 'node:assert/strict'
import {
  FixedLawTripartiteSystem,
  ReversibleTernaryEmbedding,
  mod3Add,
  observeCoarseWorkingState,
  runModernHopfieldDescent,
  statesEqual,
  universalAssociativeRecall,
  type TripartiteState,
  type Trit,
} from '../../code/base/associative-memory'

function allTritVectors(dim: number): Trit[][] {
  if (dim === 0) {
    return [[]]
  }
  const smaller = allTritVectors(dim - 1)
  const out: Trit[][] = []
  for (const prefix of smaller) {
    for (const t of [0, 1, 2] as const) {
      out.push([...prefix, t])
    }
  }
  return out
}

function l2Dist(a: readonly number[], b: readonly number[]): number {
  let acc = 0
  for (let i = 0; i < a.length; i += 1) {
    const d = (a[i] ?? 0) - (b[i] ?? 0)
    acc += d * d
  }
  return Math.sqrt(acc)
}

function main(): void {
  const t0 = performance.now()

  // 1. Universal Associative Operator R(q) = V softmax(beta K^T q)
  const keys: readonly (readonly number[])[] = [
    [1, 0, 0, 0],
    [0, 1, 0, 0],
    [0, 0, 1, 0],
    [0, 0, 0, 1],
  ]
  const values: readonly (readonly number[])[] = [
    [2, -1, 0],
    [-1, 3, 1],
    [0, 1, 4],
    [1, 0, -2],
  ]
  const query = [0.85, 0.2, 0.05, -0.1]

  const lowBeta = universalAssociativeRecall(query, keys, values, 0.5)
  const highBeta = universalAssociativeRecall(query, keys, values, 30.0)
  assert.ok(Math.abs(lowBeta.weightSum - 1) < 1e-12, 'Low-beta simplex sum must equal 1')
  assert.ok(Math.abs(highBeta.weightSum - 1) < 1e-12, 'High-beta simplex sum must equal 1')
  assert.ok(highBeta.entropy < lowBeta.entropy, 'Higher inverse temperature beta must sharpen retrieval entropy')
  assert.ok(l2Dist(highBeta.output, values[0] ?? []) < 1e-5, 'High-beta query must recover exact associated value')

  // 2. Modern Hopfield Energy Descent E(q)
  const patterns: readonly (readonly number[])[] = [
    [1, 1, -1, -1],
    [-1, 1, 1, -1],
    [-1, -1, 1, 1],
  ]
  const corruptedQuery = [0.65, 0.55, -0.45, -0.75]
  const descent = runModernHopfieldDescent(corruptedQuery, patterns, 6.0, 8)
  assert.equal(descent.monotonicNonIncreasing, true, 'Modern Hopfield energy must never increase')
  const finalState = descent.states[descent.states.length - 1] ?? []
  const firstEnergy = descent.energies[0] ?? 0
  const lastEnergy = descent.energies[descent.energies.length - 1] ?? 0
  assert.ok(lastEnergy < firstEnergy, 'Hopfield energy must strictly decrease from corrupted query')
  assert.ok(l2Dist(finalState, patterns[0] ?? []) < 1e-5, 'Hopfield descent must converge to clean stored attractor')

  // 3. Exact Order-3 Reversible Ternary Embedding U_R on strictly many-to-one non-injective R: Z_3^3 -> Z_3^2
  const manyToOneR = (x: readonly Trit[]): readonly Trit[] => {
    const sum = ((x[0] ?? 0) + (x[1] ?? 0) + (x[2] ?? 0)) % 3
    const collapse: Trit = sum === 0 ? 1 : 2
    const second: Trit = (x[0] ?? 0) === 2 ? 2 : 0
    return [collapse, second]
  }
  const embed = new ReversibleTernaryEmbedding(manyToOneR)
  const xAll = allTritVectors(3) // 27 inputs
  const yAll = allTritVectors(2) // 9 targets -> 243 joint states

  const imageOfR = new Set<string>()
  for (const x of xAll) {
    imageOfR.add(manyToOneR(x).join(','))
  }
  assert.ok(imageOfR.size < xAll.length, 'R must be strictly many-to-one (non-injective)')

  const jointImages = new Set<string>()
  let invErrors = 0
  let order3Errors = 0
  for (const x of xAll) {
    for (const y of yAll) {
      const fwd = embed.forward(x, y)
      jointImages.add(`${fwd.x.join(',')}|${fwd.y.join(',')}`)
      const back = embed.inverse(fwd.x, fwd.y)
      if (back.x.join(',') !== x.join(',') || back.y.join(',') !== y.join(',')) {
        invErrors += 1
      }
      const cubed = embed.applyPower(x, y, 3)
      if (cubed.x.join(',') !== x.join(',') || cubed.y.join(',') !== y.join(',')) {
        order3Errors += 1
      }
    }
  }
  assert.equal(jointImages.size, xAll.length * yAll.length, 'U_R must be a strict bijection over all 243 joint states')
  assert.equal(invErrors, 0, 'U_R^{-1} o U_R must have 0 errors')
  assert.equal(order3Errors, 0, 'U_R^3 = I must have 0 errors across all 243 states')

  // 4. Fixed-Law Tripartite System F(x, m, w) on d = 2 (729 full states)
  const tri = new FixedLawTripartiteSystem()
  const vecs2 = allTritVectors(2) // 9 vectors -> 9^3 = 729 states
  const triImages = new Set<string>()
  let triInvErrors = 0
  let slowWeightChanges = 0

  for (const x of vecs2) {
    for (const m of vecs2) {
      for (const w of vecs2) {
        const s: TripartiteState = { x, m, w }
        const nxt = tri.step(s)
        triImages.add(`${nxt.x.join(',')}|${nxt.m.join(',')}|${nxt.w.join(',')}`)
        const rec = tri.stepInverse(nxt)
        if (!statesEqual(s, rec)) {
          triInvErrors += 1
        }
        if (nxt.w.join(',') !== s.w.join(',')) {
          slowWeightChanges += 1
        }
      }
    }
  }
  assert.equal(triImages.size, 729, 'Fixed-law tripartite F must be a strict bijection over all 729 states')
  assert.equal(triInvErrors, 0, 'F^{-1}(F(s)) = s must hold with 0 errors')
  assert.ok(slowWeightChanges > 0, 'Slow coupling register w must dynamically adapt under fixed F')

  // Exact 50-step rollout + 50-step rewind reversibility
  const seedState: TripartiteState = { x: [1, 2], m: [0, 1], w: [1, 2] }
  const after50 = tri.rollout(seedState, 50)
  const rewound50 = tri.rewind(after50, 50)
  assert.equal(statesEqual(seedState, rewound50), true, '50-step forward + 50-step rewind must recover exact state')

  // Distinct effective computations C_{w1} != C_{w2} under the SAME immutable rule F
  const sW0: TripartiteState = { x: [0, 1], m: [0, 0], w: [0, 0] }
  const sW1: TripartiteState = { x: [0, 1], m: [0, 0], w: [1, 2] }
  const outW0 = tri.step(sW0)
  const outW1 = tri.step(sW1)
  assert.notEqual(
    outW0.x.join(','),
    outW1.x.join(','),
    'Changing only coupling register w under fixed F must realize distinct effective computations',
  )

  // Local partial-observation branching from globally deterministic bijection F
  assert.equal(observeCoarseWorkingState(sW0), observeCoarseWorkingState(sW1))
  assert.notEqual(
    observeCoarseWorkingState(outW0),
    observeCoarseWorkingState(outW1),
    'Coarse observation O(x,m,w)=x must exhibit local branching from identical observation',
  )

  // 5. Negative-control mutants (fail-closed)
  // Mutant 1: corrupted inverse using + instead of - fails inversion
  let mutant1Caught = false
  const sampleX: readonly Trit[] = [0, 0, 0]
  const sampleY: readonly Trit[] = [1, 0]
  const fwdSample = embed.forward(sampleX, sampleY)
  const corruptedBackY = fwdSample.y.map((yi, idx) => mod3Add(yi, manyToOneR(sampleX)[idx] ?? 0))
  if (corruptedBackY.join(',') !== sampleY.join(',')) {
    mutant1Caught = true
  }
  assert.equal(mutant1Caught, true, 'Mutant 1: sign-corrupted U_R inverse must fail exact recovery')

  // Mutant 2: U_R^2 != I for non-zero R(x)
  const squaredSample = embed.applyPower(sampleX, sampleY, 2)
  assert.notEqual(squaredSample.y.join(','), sampleY.join(','), 'Mutant 2: U_R^2 must not falsely equal I')

  // Mutant 3: perturbing one trit before 50-step rewind breaks exact trajectory recovery
  const perturbedAfter50: TripartiteState = {
    x: [mod3Add(after50.x[0] ?? 0, 1), after50.x[1] ?? 0],
    m: after50.m,
    w: after50.w,
  }
  const corruptedRewind = tri.rewind(perturbedAfter50, 50)
  assert.equal(statesEqual(seedState, corruptedRewind), false, 'Mutant 3: perturbed rewind must fail recovery')

  const elapsedMs = (performance.now() - t0).toFixed(2)
  console.log(
    `PASS reversible-ternary-associative | Hopfield E: ${firstEnergy.toFixed(3)}->${lastEnergy.toFixed(3)}` +
      ` | U_R bijection=243/243 (Im(R)=${imageOfR.size}<27, U_R^3=I err=0)` +
      ` | Tripartite F=729/729 (50-step rev err=0) | mutants=3/3 killed | ${elapsedMs}ms`,
  )
}

main()
