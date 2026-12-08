/**
 * Deterministic verification suite: Pure Exact-Integer Associative Recall (ExactRatio simplex),
 * Exact-Integer Lyapunov Energy & Finite-Step Monotonic Descent, Order-3 Reversible Ternary
 * Embedding U_R^3 = I on strictly non-injective R, Fixed-Law Tripartite Learning s = (x, m, w),
 * Partial-Observation Local Branching, and Negative-Control Mutants.
 *
 * Strictly discrete and deterministic: zero floats, zero transcendental math, zero Math.random, zero performance.now.
 */

import assert from 'node:assert/strict'
import {
  ONE_RATIO,
  makeRatio,
  ratioEq,
  ratioGt,
  ratioLt,
  ratioSub,
} from '../../code/base/minimal-kernel'
import {
  FixedLawTripartiteSystem,
  ReversibleTernaryEmbedding,
  discreteAssociativeEnergy,
  discreteAssociativeRecall,
  discreteHammingEnergy,
  discreteNegativeInnerProductEnergy,
  dotProduct,
  hammingDistance,
  mod3Add,
  observeCoarseWorkingState,
  runDiscreteAssociativeDescent,
  squaredNorm,
  statesEqual,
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

function bigintVecEqual(a: readonly bigint[], b: readonly bigint[]): boolean {
  if (a.length !== b.length) {
    return false
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) {
      return false
    }
  }
  return true
}

function main(): void {
  // 1. Exact-Integer Associative Recall with ExactRatio simplex weights (zero Math.exp / Math.log)
  const keys: readonly (readonly bigint[])[] = [
    [1n, 0n, 0n, 0n],
    [0n, 1n, 0n, 0n],
    [0n, 0n, 1n, 0n],
    [0n, 0n, 0n, 1n],
  ]
  const values: readonly (readonly bigint[])[] = [
    [2n, -1n, 0n],
    [-1n, 3n, 1n],
    [0n, 1n, 4n],
    [1n, 0n, -2n],
  ]
  const query: readonly bigint[] = [17n, 4n, 1n, -2n]

  assert.equal(dotProduct(keys[0]!, query), 17n)
  assert.equal(squaredNorm(keys[0]!), 1n)
  assert.equal(hammingDistance(keys[0]!, keys[1]!), 2n)

  const lowScale = discreteAssociativeRecall(query, keys, values, 1n)
  const highScale = discreteAssociativeRecall(query, keys, values, 6n)

  assert.equal(ratioEq(lowScale.weightSum, ONE_RATIO), true, 'Low-scale ExactRatio simplex sum must equal 1/1')
  assert.equal(ratioEq(highScale.weightSum, ONE_RATIO), true, 'High-scale ExactRatio simplex sum must equal 1/1')
  assert.equal(lowScale.bestIndex, 0, 'Exact integer argmax must select pattern 0')
  assert.equal(lowScale.margin, 13n, 'Exact top1 - top2 margin must equal 17n - 4n = 13n')
  assert.equal(bigintVecEqual(highScale.exactOutput, values[0]!), true, 'Exact hard recall must recover values[0]')
  assert.equal(
    ratioGt(highScale.concentration, lowScale.concentration),
    true,
    'Higher integer sharpening scale must strictly increase ExactRatio Simpson concentration',
  )
  // Verify exact rational weighted output converges within 1/100 of exact values[0]
  const tol = makeRatio(1n, 100n)
  for (let j = 0; j < values[0]!.length; j += 1) {
    const target = makeRatio(values[0]![j]!, 1n)
    const diff = ratioSub(highScale.weightedOutput[j]!, target)
    const absDiff = diff.num < 0n ? makeRatio(-diff.num, diff.den) : diff
    assert.equal(
      ratioLt(absDiff, tol),
      true,
      `High-scale rational weighted output coord ${j} must lie within 1/100 of values[0]`,
    )
  }

  // Exact tie check yields margin === 0n and both tied indices
  const tieRecall = discreteAssociativeRecall([5n, 5n, 0n, 0n], keys, values, 2n)
  assert.equal(tieRecall.margin, 0n, 'Exact tie must yield margin 0n')
  assert.deepEqual(tieRecall.bestIndices, [0, 1])

  // 2. Exact-Integer Lyapunov Energy & Finite-Step Monotonic Descent
  const patterns: readonly (readonly bigint[])[] = [
    [1n, 1n, -1n, -1n],
    [-1n, 1n, 1n, -1n],
    [-1n, -1n, 1n, 1n],
  ]
  const corruptedQuery: readonly bigint[] = [3n, 0n, 1n, -3n]
  const descent = runDiscreteAssociativeDescent(corruptedQuery, patterns, 16n)
  assert.equal(descent.monotonicNonIncreasing, true, 'Discrete associative energy must never increase')
  assert.equal(descent.converged, true, 'Discrete associative descent must converge in finite steps')
  const firstEnergy = descent.energies[0] ?? 0n
  const lastEnergy = descent.energies[descent.energies.length - 1] ?? 0n
  assert.equal(firstEnergy, 13n, 'Initial squared-distance Lyapunov energy must be exact 13n')
  assert.equal(lastEnergy, 0n, 'Converged Lyapunov energy must be exact 0n')
  assert.ok(lastEnergy < firstEnergy, 'Energy must strictly decrease from corrupted query')
  assert.equal(
    bigintVecEqual(descent.states[descent.states.length - 1]!, patterns[0]!),
    true,
    'Descent must converge to exact clean stored attractor patterns[0]',
  )

  // Balanced ternary {-1n, 0n, 1n}^4 descent: verifies L2, Hamming, AND -max_i <p_i, q> all strictly drop
  const ternaryQuery: readonly bigint[] = [1n, 0n, -1n, 0n]
  const ternaryDescent = runDiscreteAssociativeDescent(ternaryQuery, patterns, 8n)
  assert.equal(ternaryDescent.converged, true)
  assert.equal(discreteAssociativeEnergy(ternaryQuery, patterns), 2n)
  assert.equal(discreteHammingEnergy(ternaryQuery, patterns), 2n)
  assert.equal(discreteNegativeInnerProductEnergy(ternaryQuery, patterns), -2n)
  const ternaryFinal = ternaryDescent.states[ternaryDescent.states.length - 1]!
  assert.equal(discreteAssociativeEnergy(ternaryFinal, patterns), 0n)
  assert.equal(discreteHammingEnergy(ternaryFinal, patterns), 0n)
  assert.equal(discreteNegativeInnerProductEnergy(ternaryFinal, patterns), -4n)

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
  let invErrors = 0n
  let order3Errors = 0n
  for (const x of xAll) {
    for (const y of yAll) {
      const fwd = embed.forward(x, y)
      jointImages.add(`${fwd.x.join(',')}|${fwd.y.join(',')}`)
      const back = embed.inverse(fwd.x, fwd.y)
      if (back.x.join(',') !== x.join(',') || back.y.join(',') !== y.join(',')) {
        invErrors += 1n
      }
      const cubed = embed.applyPower(x, y, 3n)
      if (cubed.x.join(',') !== x.join(',') || cubed.y.join(',') !== y.join(',')) {
        order3Errors += 1n
      }
    }
  }
  assert.equal(jointImages.size, xAll.length * yAll.length, 'U_R must be a strict bijection over all 243 joint states')
  assert.equal(invErrors, 0n, 'U_R^{-1} o U_R must have 0 errors')
  assert.equal(order3Errors, 0n, 'U_R^3 = I must have 0 errors across all 243 states')

  // 4. Fixed-Law Tripartite System F(x, m, w) on d = 2 (729 full states)
  const tri = new FixedLawTripartiteSystem()
  const vecs2 = allTritVectors(2) // 9 vectors -> 9^3 = 729 states
  const triImages = new Set<string>()
  let triInvErrors = 0n
  let slowWeightChanges = 0n

  for (const x of vecs2) {
    for (const m of vecs2) {
      for (const w of vecs2) {
        const s: TripartiteState = { x, m, w }
        const nxt = tri.step(s)
        triImages.add(`${nxt.x.join(',')}|${nxt.m.join(',')}|${nxt.w.join(',')}`)
        const rec = tri.stepInverse(nxt)
        if (!statesEqual(s, rec)) {
          triInvErrors += 1n
        }
        if (nxt.w.join(',') !== s.w.join(',')) {
          slowWeightChanges += 1n
        }
      }
    }
  }
  assert.equal(triImages.size, 729, 'Fixed-law tripartite F must be a strict bijection over all 729 states')
  assert.equal(triInvErrors, 0n, 'F^{-1}(F(s)) = s must hold with 0 errors')
  assert.ok(slowWeightChanges > 0n, 'Slow coupling register w must dynamically adapt under fixed F')

  // Exact 50-step rollout + 50-step rewind reversibility
  const seedState: TripartiteState = { x: [1, 2], m: [0, 1], w: [1, 2] }
  const after50 = tri.rollout(seedState, 50n)
  const rewound50 = tri.rewind(after50, 50n)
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
  const sampleX: readonly Trit[] = [0, 0, 0]
  const sampleY: readonly Trit[] = [1, 0]
  const fwdSample = embed.forward(sampleX, sampleY)
  const corruptedBackY = fwdSample.y.map((yi, idx) => mod3Add(yi, manyToOneR(sampleX)[idx] ?? 0))
  assert.notEqual(corruptedBackY.join(','), sampleY.join(','), 'Mutant 1: sign-corrupted U_R inverse must fail')

  // Mutant 2: U_R^2 != I for non-zero R(x)
  const squaredSample = embed.applyPower(sampleX, sampleY, 2n)
  assert.notEqual(squaredSample.y.join(','), sampleY.join(','), 'Mutant 2: U_R^2 must not falsely equal I')

  // Mutant 3: perturbing one trit before 50-step rewind breaks exact trajectory recovery
  const perturbedAfter50: TripartiteState = {
    x: [mod3Add(after50.x[0] ?? 0, 1), after50.x[1] ?? 0],
    m: after50.m,
    w: after50.w,
  }
  const corruptedRewind = tri.rewind(perturbedAfter50, 50n)
  assert.equal(statesEqual(seedState, corruptedRewind), false, 'Mutant 3: perturbed rewind must fail recovery')

  // Mutant 4: invalid scale (< 1n) rejected fail-closed
  let badScaleRejected = false
  try {
    discreteAssociativeRecall(query, keys, values, 0n)
  } catch {
    badScaleRejected = true
  }
  assert.equal(badScaleRejected, true, 'Mutant 4: scale < 1n must be rejected fail-closed')

  console.log(
    `PASS reversible-ternary-associative | integer E: ${firstEnergy.toString()}->${lastEnergy.toString()} (steps=${descent.states.length - 1})` +
      ` | U_R bijection=243/243 (Im(R)=${imageOfR.size}<27, U_R^3=I err=0)` +
      ` | Tripartite F=729/729 (50-step rev err=0) | mutants=4/4 killed`,
  )
}

main()
