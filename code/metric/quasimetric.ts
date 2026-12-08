/**
 * Pure-discrete asymmetric problem-solving geometry for @cluesurf/link:
 *   1. ExactDiscreteQuasimetric: exact all-pairs directed shortest-path quasimetric
 *      over DiscreteCost in N u {inf} via deterministic multi-source Dijkstra +
 *      BinaryMinHeap, explicit asymmetry witnesses (ExactRatio), and exhaustive
 *      reflexivity / non-negativity / directed triangle axiom verification.
 *   2. TropicalPotentialQuasimetric: node-major [N][K] forward/reverse Tropical L_inf
 *      potentials d_hat(x, y) = max(max_k (f_k(y) -. f_k(x)), max_k (g_k(x) -. g_k(y)))
 *      trained via exact integer Bellman-Ford / min-plus fixed-point relaxation
 *      (monotonically exact, always admissible d_hat <= d*), optionally fused with
 *      CyclicCoordQuasimetric coordinates ((theta(y) - theta(x)) mod m) solving C_n
 *      in k = 1 integer coordinate.
 *   3. verifyL1ZeroCurlObstruction: exact discrete witness proving that ANY additive
 *      L_1 potential sum_i max(0, f_i(y) - f_i(x)) on directed cycle C_n satisfies
 *      sum_fwd === sum_bwd, blocking asymmetric directed cycles while Tropical L_inf
 *      + CyclicCoordQuasimetric represents them with zero error.
 *   4. DiscreteSuccessorMatrix: exact rational (ExactRatio) discounted successor
 *      representation M = (I - gamma * P)^{-1} via exact BigInt Gauss-Jordan
 *      elimination AND exact BigInt finite-horizon path-count occupancy sum_{t=0}^H P^t.
 *
 * Strictly discrete and 100% deterministic: zero floats, zero random numbers, zero wall-clock gating.
 */

import {
  BinaryMinHeap,
  CyclicCoordQuasimetric,
  type DiscreteCost,
  type ExactRatio,
  INF_COST,
  ONE_RATIO,
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  costAdd,
  costCmp,
  costEq,
  costLe,
  costLt,
  costMax,
  costMin,
  costMonus,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioLe,
  ratioLt,
  ratioMul,
  ratioSub,
} from '../base/minimal-kernel'

export interface WeightedDirectedEdge {
  readonly from: string
  readonly to: string
  readonly cost: DiscreteCost
  readonly action?: string
}

export interface DirectedWeightedGraph {
  readonly states: readonly string[]
  readonly edges: readonly WeightedDirectedEdge[]
}

export interface ProblemGraphLike {
  states(): readonly string[]
  outgoing(state: string): readonly WeightedDirectedEdge[]
}

export type DirectedWeightedGraphInput = DirectedWeightedGraph | ProblemGraphLike

export interface DiscreteAsymmetryWitness {
  readonly from: string
  readonly to: string
  readonly forward: DiscreteCost
  readonly backward: DiscreteCost
  readonly difference: DiscreteCost
  /** Exact backward / forward ratio when both are finite and forward > 0; null denotes infinite ratio. */
  readonly ratio: ExactRatio | null
}

export interface DiscreteQuasimetricAxiomReport {
  readonly passed: boolean
  readonly stateCount: bigint
  readonly totalTriples: bigint
  readonly reflexivityViolations: bigint
  readonly nonNegativityViolations: bigint
  readonly triangleViolations: bigint
}

export interface ExactDiscreteQuasimetric {
  readonly states: readonly string[]
  readonly indexOf: ReadonlyMap<string, number>
  readonly matrix: readonly (readonly DiscreteCost[])[]
  readonly isSymmetric: boolean
  readonly maxAsymmetry: DiscreteCost
  readonly asymmetryWitnesses: readonly DiscreteAsymmetryWitness[]
  readonly firstAsymmetryWitness: DiscreteAsymmetryWitness | null
  distance(from: string, to: string): DiscreteCost
  verifyAxioms(): DiscreteQuasimetricAxiomReport
}

export interface DiscreteQuasimetricTransition {
  readonly from: string
  readonly to: string
  readonly action: string
  readonly cost: DiscreteCost
}

export interface DiscreteQuasimetricTrajectory {
  readonly transitions: readonly DiscreteQuasimetricTransition[]
}

export interface BellmanRelaxationReport {
  readonly sweepsRun: bigint
  readonly relaxationsPerformed: bigint
  readonly converged: boolean
  readonly isBellmanFixedPoint: boolean
  readonly edgeViolations: bigint
}

export interface AdmissibilityAuditReport {
  readonly admissible: boolean
  readonly totalPairsChecked: bigint
  readonly finitePairsChecked: bigint
  readonly exactMatches: bigint
  readonly violations: bigint
  readonly maxGap: DiscreteCost
  readonly meanFiniteGap: ExactRatio
}

export interface TropicalPotentialOptions {
  readonly anchorKeys?: readonly string[]
  readonly anchorCount?: number
  readonly maxSweeps?: bigint
  readonly cyclicCoords?: readonly CyclicCoordQuasimetric[]
}

export interface L1PotentialCheck {
  readonly label: string
  readonly dimension: bigint
  readonly sumForward: bigint
  readonly sumBackward: bigint
  readonly curlResidual: bigint
  readonly maxEdgeError: ExactRatio
  readonly lowerBoundSatisfied: boolean
}

export interface L1ZeroCurlObstructionReport {
  readonly cycleLength: bigint
  readonly trueForwardCycleSum: bigint
  readonly trueBackwardCycleSum: bigint
  readonly theoreticalMinAdditiveError: ExactRatio
  readonly theoreticalMinMultiplicativeDistortion: ExactRatio
  readonly allTestedPotentialsZeroCurl: boolean
  readonly allTestedPotentialsViolateErrorBound: boolean
  readonly l1Checks: readonly L1PotentialCheck[]
  readonly cyclicCoordinateCount: bigint
  readonly cyclicForwardCycleSum: bigint
  readonly cyclicBackwardCycleSum: bigint
  readonly cyclicExactAllPairs: boolean
  readonly tropicalFusedExactAllPairs: boolean
}

export interface FiniteHorizonOccupancyMatrix {
  readonly dimension: number
  readonly horizon: bigint
  readonly occupancy: readonly (readonly bigint[])[]
  readonly terminalPower: readonly (readonly bigint[])[]
  pathCount(fromIndex: number, targetIndex: number): bigint
  totalPathsFrom(fromIndex: number): bigint
  valueUnderIntegerRewards(rewards: readonly bigint[]): readonly bigint[]
}

function assertValidDiscreteCost(cost: DiscreteCost, label: string): DiscreteCost {
  if (isFiniteCost(cost) && cost.value < 0n) {
    throw new Error(`${label} must be non-negative, received ${cost.value.toString()}`)
  }
  return cost
}

function isProblemGraphLike(input: DirectedWeightedGraphInput): input is ProblemGraphLike {
  return typeof (input as ProblemGraphLike).states === 'function'
}

interface NormalizedGraph {
  readonly states: readonly string[]
  readonly indexOf: ReadonlyMap<string, number>
  readonly minEdges: readonly { readonly fromIdx: number; readonly toIdx: number; readonly cost: DiscreteCost }[]
  readonly fwdAdj: readonly (readonly { readonly to: number; readonly cost: DiscreteCost }[])[]
  readonly revAdj: readonly (readonly { readonly to: number; readonly cost: DiscreteCost }[])[]
}

function normalizeGraph(input: DirectedWeightedGraphInput): NormalizedGraph {
  const stateSet = new Set<string>()
  const rawEdges: WeightedDirectedEdge[] = []

  if (isProblemGraphLike(input)) {
    const rawStates = input.states()
    for (const s of rawStates) {
      stateSet.add(s)
    }
    for (const s of rawStates) {
      for (const edge of input.outgoing(s)) {
        assertValidDiscreteCost(edge.cost, `Directed edge cost ${edge.from} -> ${edge.to}`)
        stateSet.add(edge.from)
        stateSet.add(edge.to)
        rawEdges.push(edge)
      }
    }
  } else {
    for (const s of input.states) {
      stateSet.add(s)
    }
    for (const edge of input.edges) {
      assertValidDiscreteCost(edge.cost, `Directed edge cost ${edge.from} -> ${edge.to}`)
      stateSet.add(edge.from)
      stateSet.add(edge.to)
      rawEdges.push(edge)
    }
  }

  const states = [...stateSet].sort()
  const n = states.length
  const indexOf = new Map<string, number>()
  for (let i = 0; i < n; i += 1) {
    const s = states[i]
    if (s !== undefined) {
      indexOf.set(s, i)
    }
  }

  const minEdgeCost = new Map<string, { fromIdx: number; toIdx: number; cost: DiscreteCost }>()
  for (const e of rawEdges) {
    if (!isFiniteCost(e.cost)) {
      continue
    }
    const u = indexOf.get(e.from)
    const v = indexOf.get(e.to)
    if (u === undefined || v === undefined) {
      continue
    }
    const pairKey = `${u}:${v}`
    const prev = minEdgeCost.get(pairKey)
    if (prev === undefined || costLt(e.cost, prev.cost)) {
      minEdgeCost.set(pairKey, { fromIdx: u, toIdx: v, cost: e.cost })
    }
  }

  const minEdges = [...minEdgeCost.values()].sort((a, b) =>
    a.fromIdx !== b.fromIdx ? a.fromIdx - b.fromIdx : a.toIdx - b.toIdx,
  )

  const fwdAdj: { to: number; cost: DiscreteCost }[][] = Array.from({ length: n }, () => [])
  const revAdj: { to: number; cost: DiscreteCost }[][] = Array.from({ length: n }, () => [])

  for (const e of minEdges) {
    fwdAdj[e.fromIdx]?.push({ to: e.toIdx, cost: e.cost })
    revAdj[e.toIdx]?.push({ to: e.fromIdx, cost: e.cost })
  }

  return { states, indexOf, minEdges, fwdAdj, revAdj }
}

function runSingleSourceDijkstra(
  src: number,
  nodeCount: number,
  adj: readonly (readonly { readonly to: number; readonly cost: DiscreteCost }[])[],
): DiscreteCost[] {
  const dist: DiscreteCost[] = Array.from({ length: nodeCount }, () => INF_COST)
  dist[src] = ZERO_COST
  const heap = new BinaryMinHeap<{ readonly node: number; readonly d: DiscreteCost }>((a, b) => {
    const cmp = costCmp(a.d, b.d)
    return cmp !== 0 ? cmp : a.node - b.node
  })
  heap.push({ node: src, d: ZERO_COST })

  while (!heap.isEmpty()) {
    const top = heap.pop()
    if (top === undefined) {
      break
    }
    const best = dist[top.node] ?? INF_COST
    if (costLt(best, top.d)) {
      continue
    }
    const neighbors = adj[top.node]
    if (neighbors === undefined) {
      continue
    }
    for (const edge of neighbors) {
      const cand = costAdd(top.d, edge.cost)
      const curBest = dist[edge.to] ?? INF_COST
      if (costLt(cand, curBest)) {
        dist[edge.to] = cand
        heap.push({ node: edge.to, d: cand })
      }
    }
  }
  return dist
}

// ---------------------------------------------------------------------------
// 1. ExactDiscreteQuasimetric
// ---------------------------------------------------------------------------

/**
 * Computes the exact all-pairs directed shortest-path quasimetric d*(u, v) in N u {inf}
 * via deterministic multi-source Dijkstra using BinaryMinHeap, recording explicit
 * ExactRatio asymmetry witnesses and an exhaustive N^3 axiom verifier.
 */
export function computeExactDiscreteQuasimetric(
  graph: DirectedWeightedGraphInput,
): ExactDiscreteQuasimetric {
  const norm = normalizeGraph(graph)
  const { states, indexOf, fwdAdj } = norm
  const n = states.length

  const matrix: DiscreteCost[][] = Array.from({ length: n }, (_, src) =>
    runSingleSourceDijkstra(src, n, fwdAdj),
  )

  const witnesses: DiscreteAsymmetryWitness[] = []
  let maxAsymmetry: DiscreteCost = ZERO_COST

  for (let i = 0; i < n; i += 1) {
    const si = states[i]
    const rowI = matrix[i]
    if (si === undefined || rowI === undefined) {
      continue
    }
    for (let j = i + 1; j < n; j += 1) {
      const sj = states[j]
      const rowJ = matrix[j]
      if (sj === undefined || rowJ === undefined) {
        continue
      }
      const dIJ = rowI[j] ?? INF_COST
      const dJI = rowJ[i] ?? INF_COST
      if (costEq(dIJ, dJI)) {
        continue
      }
      const ijSmaller = costLt(dIJ, dJI)
      const forward = ijSmaller ? dIJ : dJI
      const backward = ijSmaller ? dJI : dIJ
      const from = ijSmaller ? si : sj
      const to = ijSmaller ? sj : si
      const difference = costMonus(backward, forward)
      const ratio: ExactRatio | null =
        isFiniteCost(backward) && isFiniteCost(forward) && forward.value > 0n
          ? makeRatio(backward.value, forward.value)
          : null

      witnesses.push({ from, to, forward, backward, difference, ratio })
      maxAsymmetry = costMax(maxAsymmetry, difference)
    }
  }

  witnesses.sort((a, b) => {
    const cmpDiff = costCmp(b.difference, a.difference)
    if (cmpDiff !== 0) {
      return cmpDiff
    }
    if (a.from !== b.from) {
      return a.from < b.from ? -1 : 1
    }
    return a.to < b.to ? -1 : a.to > b.to ? 1 : 0
  })

  const distance = (from: string, to: string): DiscreteCost => {
    const i = indexOf.get(from)
    const j = indexOf.get(to)
    if (i === undefined || j === undefined) {
      return from === to ? ZERO_COST : INF_COST
    }
    return matrix[i]?.[j] ?? INF_COST
  }

  const verifyAxioms = (): DiscreteQuasimetricAxiomReport => {
    let reflexivityViolations = 0n
    let nonNegativityViolations = 0n
    let triangleViolations = 0n

    for (let i = 0; i < n; i += 1) {
      const rowI = matrix[i]
      if (rowI === undefined) {
        continue
      }
      const dII = rowI[i] ?? INF_COST
      if (!costEq(dII, ZERO_COST)) {
        reflexivityViolations += 1n
      }
      for (let j = 0; j < n; j += 1) {
        const dIJ = rowI[j] ?? INF_COST
        if (isFiniteCost(dIJ) && dIJ.value < 0n) {
          nonNegativityViolations += 1n
        }
      }
    }

    for (let i = 0; i < n; i += 1) {
      const rowI = matrix[i]
      if (rowI === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const dIJ = rowI[j] ?? INF_COST
        const rowJ = matrix[j]
        if (rowJ === undefined) {
          continue
        }
        for (let k = 0; k < n; k += 1) {
          const dJK = rowJ[k] ?? INF_COST
          const dIK = rowI[k] ?? INF_COST
          if (!costLe(dIK, costAdd(dIJ, dJK))) {
            triangleViolations += 1n
          }
        }
      }
    }

    const bigN = BigInt(n)
    return {
      passed:
        reflexivityViolations === 0n &&
        nonNegativityViolations === 0n &&
        triangleViolations === 0n,
      stateCount: bigN,
      totalTriples: bigN * bigN * bigN,
      reflexivityViolations,
      nonNegativityViolations,
      triangleViolations,
    }
  }

  return {
    states: Object.freeze([...states]),
    indexOf,
    matrix: Object.freeze(matrix.map(r => Object.freeze([...r]))),
    isSymmetric: witnesses.length === 0,
    maxAsymmetry,
    asymmetryWitnesses: Object.freeze(witnesses),
    firstAsymmetryWitness: witnesses[0] ?? null,
    distance,
    verifyAxioms,
  }
}

// ---------------------------------------------------------------------------
// 2. TropicalPotentialQuasimetric (Integer Bellman-Ford + Cyclic Coordinates)
// ---------------------------------------------------------------------------

/**
 * Deterministic farthest-point landmark anchor selector (pure BigInt, zero randomness).
 * Picks the lexicographically first state as anchor 0, then greedily selects each next
 * anchor maximizing the minimum symmetric reachability gap to already-chosen anchors.
 */
export function selectDeterministicAnchors(
  graph: DirectedWeightedGraphInput,
  count: number,
): readonly string[] {
  if (!Number.isInteger(count) || count < 0) {
    throw new Error(`Anchor count must be a non-negative integer, received ${count}`)
  }
  const norm = normalizeGraph(graph)
  const n = norm.states.length
  if (n === 0 || count === 0) {
    return []
  }
  const targetK = count < n ? count : n
  const chosenIndices: number[] = [0]
  const chosenSet = new Set<number>([0])

  const minDistToAnchors: DiscreteCost[] = Array.from({ length: n }, () => INF_COST)

  const updateWithAnchor = (anchorIdx: number): void => {
    const fwd = runSingleSourceDijkstra(anchorIdx, n, norm.fwdAdj)
    const rev = runSingleSourceDijkstra(anchorIdx, n, norm.revAdj)
    for (let u = 0; u < n; u += 1) {
      const symmetricStep = costMin(fwd[u] ?? INF_COST, rev[u] ?? INF_COST)
      const prev = minDistToAnchors[u] ?? INF_COST
      minDistToAnchors[u] = costMin(prev, symmetricStep)
    }
  }

  updateWithAnchor(0)

  while (chosenIndices.length < targetK) {
    let bestIdx = -1
    let bestDist: DiscreteCost = ZERO_COST
    let foundFinite = false

    for (let u = 0; u < n; u += 1) {
      if (chosenSet.has(u)) {
        continue
      }
      const d = minDistToAnchors[u] ?? INF_COST
      if (!isFiniteCost(d)) {
        // Prefer covering disconnected components first (lexicographically smallest)
        bestIdx = u
        foundFinite = false
        break
      }
      if (!foundFinite || costLt(bestDist, d)) {
        bestIdx = u
        bestDist = d
        foundFinite = true
      }
    }

    if (bestIdx === -1) {
      break
    }
    chosenIndices.push(bestIdx)
    chosenSet.add(bestIdx)
    updateWithAnchor(bestIdx)
  }

  return chosenIndices
    .map(idx => norm.states[idx])
    .filter((s): s is string => s !== undefined)
}

/**
 * Helper constructing a 1-coordinate CyclicCoordQuasimetric for a directed cycle
 * s_0 -> s_1 -> ... -> s_{m-1} -> s_0 of unit edges.
 */
export function buildCyclicCoordForCycle(
  orderedCycleStates: readonly string[],
): CyclicCoordQuasimetric {
  if (orderedCycleStates.length < 1) {
    throw new Error('Cycle must contain at least 1 state')
  }
  const coords = new Map<string, bigint>()
  for (let i = 0; i < orderedCycleStates.length; i += 1) {
    const st = orderedCycleStates[i]
    if (st !== undefined) {
      coords.set(st, BigInt(i))
    }
  }
  return new CyclicCoordQuasimetric(BigInt(orderedCycleStates.length), coords)
}

/**
 * Pure-integer node-major [N][K] forward/reverse Tropical L_inf quasimetric:
 *   d_hat(x, y) = max( max_k (f_k(y) -. f_k(x)), max_k (g_k(x) -. g_k(y)), max_c d_cyc_c(x, y) )
 *
 * Potentials f[u][k] (from anchor_k to u) and g[u][k] (from u to anchor_k) are trained
 * strictly via exact integer Bellman-Ford / min-plus fixed-point relaxation:
 *   f[v][k] <- min(f[v][k], f[u][k] + c(u, v))
 *   g[u][k] <- min(g[u][k], g[v][k] + c(u, v))
 *
 * At fixed point:
 *   - Satisfies all quasimetric axioms on 100% of triples (zero floats, zero tolerance).
 *   - Strictly admissible: d_hat(x, y) <= d*(x, y) for every pair (x, y).
 *   - Monotonically exact on anchor rows/columns and exact everywhere when K = N
 *     or when cyclic sub-manifolds carry a valid 1-coordinate CyclicCoordQuasimetric.
 */
export class TropicalPotentialQuasimetric {
  readonly states: readonly string[]
  readonly anchorKeys: readonly string[]
  private readonly indexOf: ReadonlyMap<string, number>
  private readonly forwardPotentials: DiscreteCost[][]
  private readonly reversePotentials: DiscreteCost[][]
  private readonly cyclicCoords: readonly CyclicCoordQuasimetric[]
  private cyclicCoordsCertified: boolean
  private bellmanCertified: boolean

  constructor(options: {
    readonly states: readonly string[]
    readonly anchorKeys: readonly string[]
    readonly forwardPotentials?: readonly (readonly DiscreteCost[])[]
    readonly reversePotentials?: readonly (readonly DiscreteCost[])[]
    readonly cyclicCoords?: readonly CyclicCoordQuasimetric[]
  }) {
    const sortedStates = [...new Set(options.states)].sort()
    const n = sortedStates.length
    const idxMap = new Map<string, number>()
    for (let i = 0; i < n; i += 1) {
      const s = sortedStates[i]
      if (s !== undefined) {
        idxMap.set(s, i)
      }
    }

    const validAnchors: string[] = []
    const seenAnchors = new Set<string>()
    for (const ak of options.anchorKeys) {
      if (idxMap.has(ak) && !seenAnchors.has(ak)) {
        seenAnchors.add(ak)
        validAnchors.push(ak)
      }
    }

    const k = validAnchors.length
    const fwd: DiscreteCost[][] = Array.from({ length: n }, (_, u) =>
      Array.from({ length: k }, (__, a) => {
        const provided = options.forwardPotentials?.[u]?.[a]
        if (provided !== undefined) {
          return assertValidDiscreteCost(provided, `forwardPotentials[${u}][${a}]`)
        }
        return sortedStates[u] === validAnchors[a] ? ZERO_COST : INF_COST
      }),
    )
    const rev: DiscreteCost[][] = Array.from({ length: n }, (_, u) =>
      Array.from({ length: k }, (__, a) => {
        const provided = options.reversePotentials?.[u]?.[a]
        if (provided !== undefined) {
          return assertValidDiscreteCost(provided, `reversePotentials[${u}][${a}]`)
        }
        return sortedStates[u] === validAnchors[a] ? ZERO_COST : INF_COST
      }),
    )

    this.states = Object.freeze(sortedStates)
    this.anchorKeys = Object.freeze(validAnchors)
    this.indexOf = idxMap
    this.forwardPotentials = fwd
    this.reversePotentials = rev
    this.cyclicCoords = Object.freeze([...(options.cyclicCoords ?? [])])
    this.cyclicCoordsCertified = this.cyclicCoords.length === 0
    this.bellmanCertified = false
  }

  get landmarkCount(): bigint {
    return BigInt(this.anchorKeys.length)
  }

  get cyclicCoordinateCount(): bigint {
    let total = 0n
    for (const c of this.cyclicCoords) {
      total += c.coordinateCount()
    }
    return total
  }

  getForwardTable(): readonly (readonly DiscreteCost[])[] {
    return this.forwardPotentials.map(row => Object.freeze([...row]))
  }

  getReverseTable(): readonly (readonly DiscreteCost[])[] {
    return this.reversePotentials.map(row => Object.freeze([...row]))
  }

  /**
   * Exact integer Bellman-Ford / min-plus fixed-point relaxation over directed edges.
   * Each sweep relaxes all [N][K] forward and reverse potentials in deterministic order
   * until fixed point (0 updates) or maxSweeps is reached.
   */
  relaxBellmanFixedPoint(
    edges: readonly WeightedDirectedEdge[],
    maxSweeps?: bigint,
  ): BellmanRelaxationReport {
    const n = this.states.length
    const k = this.anchorKeys.length
    const limit = maxSweeps ?? (n > 0 ? BigInt(n) : 1n)

    const compiled: { readonly u: number; readonly v: number; readonly cost: DiscreteCost }[] = []
    for (const e of edges) {
      assertValidDiscreteCost(e.cost, `Relaxation edge ${e.from} -> ${e.to}`)
      if (!isFiniteCost(e.cost)) {
        continue
      }
      const u = this.indexOf.get(e.from)
      const v = this.indexOf.get(e.to)
      if (u !== undefined && v !== undefined) {
        compiled.push({ u, v, cost: e.cost })
      }
    }
    compiled.sort((a, b) =>
      a.u !== b.u ? a.u - b.u : a.v !== b.v ? a.v - b.v : costCmp(a.cost, b.cost),
    )

    let sweepsRun = 0n
    let relaxationsPerformed = 0n
    let converged = false

    if (k === 0 || compiled.length === 0) {
      converged = true
    } else {
      for (let sweep = 1n; sweep <= limit; sweep += 1n) {
        sweepsRun = sweep
        let changed = false
        for (const edge of compiled) {
          const fwdU = this.forwardPotentials[edge.u]
          const fwdV = this.forwardPotentials[edge.v]
          const revU = this.reversePotentials[edge.u]
          const revV = this.reversePotentials[edge.v]
          if (
            fwdU === undefined ||
            fwdV === undefined ||
            revU === undefined ||
            revV === undefined
          ) {
            continue
          }
          for (let a = 0; a < k; a += 1) {
            // Forward min-plus relaxation: f_a(v) <= f_a(u) + c(u, v)
            const fu = fwdU[a] ?? INF_COST
            if (isFiniteCost(fu)) {
              const candF = costAdd(fu, edge.cost)
              if (costLt(candF, fwdV[a] ?? INF_COST)) {
                fwdV[a] = candF
                changed = true
                relaxationsPerformed += 1n
              }
            }
            // Reverse min-plus relaxation: g_a(u) <= g_a(v) + c(u, v)
            const gv = revV[a] ?? INF_COST
            if (isFiniteCost(gv)) {
              const candG = costAdd(gv, edge.cost)
              if (costLt(candG, revU[a] ?? INF_COST)) {
                revU[a] = candG
                changed = true
                relaxationsPerformed += 1n
              }
            }
          }
        }
        if (!changed) {
          converged = true
          break
        }
      }
    }

    // Verify exact 1-Lipschitz Bellman fixed-point invariant on every edge
    // and fail-closed total-domain coverage + 1-Lipschitz validity for all CyclicCoordQuasimetrics.
    let edgeViolations = 0n
    const edgeRecords = compiled.map(edge => ({
      from: this.states[edge.u] ?? '',
      to: this.states[edge.v] ?? '',
      cost: edge.cost,
    }))
    let allCyclicValid = true
    for (const cyc of this.cyclicCoords) {
      const audit = cyc.validateAgainstGraph(this.states, edgeRecords)
      if (!audit.valid) {
        allCyclicValid = false
        edgeViolations += BigInt(audit.missingKeys.length) + audit.violatedEdgeCount
      }
    }
    for (const edge of compiled) {
      const fwdU = this.forwardPotentials[edge.u]
      const fwdV = this.forwardPotentials[edge.v]
      const revU = this.reversePotentials[edge.u]
      const revV = this.reversePotentials[edge.v]
      if (fwdU === undefined || fwdV === undefined || revU === undefined || revV === undefined) {
        continue
      }
      for (let a = 0; a < k; a += 1) {
        const fu = fwdU[a] ?? INF_COST
        const fv = fwdV[a] ?? INF_COST
        if (!costLe(fv, costAdd(fu, edge.cost))) {
          edgeViolations += 1n
        }
        const gu = revU[a] ?? INF_COST
        const gv = revV[a] ?? INF_COST
        if (!costLe(gu, costAdd(gv, edge.cost))) {
          edgeViolations += 1n
        }
      }
    }

    this.cyclicCoordsCertified = allCyclicValid && edgeViolations === 0n
    this.bellmanCertified = converged && allCyclicValid && edgeViolations === 0n

    return {
      sweepsRun,
      relaxationsPerformed,
      converged: converged && edgeViolations === 0n,
      isBellmanFixedPoint: edgeViolations === 0n,
      edgeViolations,
    }
  }

  /**
   * Evaluates the pure-integer Tropical L_inf + cyclic coordinate lower bound:
   *   d_hat(x, y) = max( max_k (f_k(y) -. f_k(x)), max_k (g_k(x) -. g_k(y)), max_c d_cyc_c(x, y) )
   */
  distance(from: string, to: string): DiscreteCost {
    if (from === to) {
      return ZERO_COST
    }
    let best: DiscreteCost = ZERO_COST
    const u = this.indexOf.get(from)
    const v = this.indexOf.get(to)

    if (u !== undefined && v !== undefined) {
      const fwdU = this.forwardPotentials[u]
      const fwdV = this.forwardPotentials[v]
      const revU = this.reversePotentials[u]
      const revV = this.reversePotentials[v]
      const k = this.anchorKeys.length
      if (fwdU !== undefined && fwdV !== undefined && revU !== undefined && revV !== undefined) {
        for (let a = 0; a < k; a += 1) {
          const dFwd = costMonus(fwdV[a] ?? INF_COST, fwdU[a] ?? INF_COST)
          if (costLt(best, dFwd)) {
            best = dFwd
          }
          const dRev = costMonus(revU[a] ?? INF_COST, revV[a] ?? INF_COST)
          if (costLt(best, dRev)) {
            best = dRev
          }
        }
      }
      for (const cyc of this.cyclicCoords) {
        const dc = cyc.distanceByKey(from, to)
        if (costLt(best, dc)) {
          best = dc
        }
      }
    }

    return best
  }

  /** Exports into the canonical minimal-kernel TropicalLandmarkQuasimetric representation. */
  toLandmarkQuasimetric(): TropicalLandmarkQuasimetric {
    if (this.cyclicCoords.length > 0 && !this.cyclicCoordsCertified) {
      throw new Error(
        'TropicalPotentialQuasimetric cannot export uncertified CyclicCoordQuasimetric (must pass relaxBellmanFixedPoint with 0 edgeViolations)',
      )
    }
    if (!this.bellmanCertified) {
      throw new Error(
        'TropicalPotentialQuasimetric cannot export uncertified potentials (must converge in relaxBellmanFixedPoint with 0 edgeViolations)',
      )
    }
    return new TropicalLandmarkQuasimetric({
      keys: this.states,
      anchorKeys: this.anchorKeys,
      forwardTable: this.forwardPotentials,
      reverseTable: this.reversePotentials,
      cyclicCoords: this.cyclicCoords,
    })
  }

  clone(): TropicalPotentialQuasimetric {
    const copy = new TropicalPotentialQuasimetric({
      states: this.states,
      anchorKeys: this.anchorKeys,
      forwardPotentials: this.forwardPotentials,
      reversePotentials: this.reversePotentials,
      cyclicCoords: this.cyclicCoords,
    })
    copy.cyclicCoordsCertified = this.cyclicCoordsCertified
    copy.bellmanCertified = this.bellmanCertified
    return copy
  }

  /** Exhaustive O(N^3) verification of reflexivity, non-negativity, and directed triangle inequality. */
  verifyAxioms(states: readonly string[] = this.states): DiscreteQuasimetricAxiomReport {
    const unique = [...new Set(states)].sort()
    const n = unique.length
    const dMatrix: DiscreteCost[][] = Array.from({ length: n }, () =>
      Array.from({ length: n }, () => ZERO_COST),
    )

    let reflexivityViolations = 0n
    let nonNegativityViolations = 0n
    let triangleViolations = 0n

    for (let i = 0; i < n; i += 1) {
      const si = unique[i]
      const rowI = dMatrix[i]
      if (si === undefined || rowI === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const sj = unique[j]
        if (sj === undefined) {
          continue
        }
        const d = this.distance(si, sj)
        rowI[j] = d
        if (i === j && !costEq(d, ZERO_COST)) {
          reflexivityViolations += 1n
        }
        if (isFiniteCost(d) && d.value < 0n) {
          nonNegativityViolations += 1n
        }
      }
    }

    for (let i = 0; i < n; i += 1) {
      const rowI = dMatrix[i]
      if (rowI === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const dIJ = rowI[j] ?? INF_COST
        const rowJ = dMatrix[j]
        if (rowJ === undefined) {
          continue
        }
        for (let k = 0; k < n; k += 1) {
          const dJK = rowJ[k] ?? INF_COST
          const dIK = rowI[k] ?? INF_COST
          if (!costLe(dIK, costAdd(dIJ, dJK))) {
            triangleViolations += 1n
          }
        }
      }
    }

    const bigN = BigInt(n)
    return {
      passed:
        reflexivityViolations === 0n &&
        nonNegativityViolations === 0n &&
        triangleViolations === 0n,
      stateCount: bigN,
      totalTriples: bigN * bigN * bigN,
      reflexivityViolations,
      nonNegativityViolations,
      triangleViolations,
    }
  }

  /** Audits strict admissibility d_hat(u, v) <= d*(u, v) and exactness against an exact oracle. */
  verifyAdmissibility(exact: ExactDiscreteQuasimetric): AdmissibilityAuditReport {
    const states = exact.states
    const n = states.length
    let totalPairsChecked = 0n
    let finitePairsChecked = 0n
    let exactMatches = 0n
    let violations = 0n
    let maxGap: DiscreteCost = ZERO_COST
    let sumFiniteGap = 0n

    for (let i = 0; i < n; i += 1) {
      const u = states[i]
      if (u === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const v = states[j]
        if (v === undefined) {
          continue
        }
        totalPairsChecked += 1n
        const est = this.distance(u, v)
        const truth = exact.distance(u, v)
        if (!costLe(est, truth)) {
          violations += 1n
        }
        if (costEq(est, truth)) {
          exactMatches += 1n
        }
        if (isFiniteCost(truth)) {
          finitePairsChecked += 1n
          const gap = isFiniteCost(est)
            ? costMonus(truth, est)
            : INF_COST
          maxGap = costMax(maxGap, gap)
          if (isFiniteCost(gap)) {
            sumFiniteGap += gap.value
          }
        }
      }
    }

    const meanFiniteGap =
      finitePairsChecked > 0n ? makeRatio(sumFiniteGap, finitePairsChecked) : ZERO_RATIO

    return {
      admissible: violations === 0n,
      totalPairsChecked,
      finitePairsChecked,
      exactMatches,
      violations,
      maxGap,
      meanFiniteGap,
    }
  }

  /** Builds and relaxes a TropicalPotentialQuasimetric to exact integer Bellman-Ford fixed point. */
  static fromGraph(
    graph: DirectedWeightedGraphInput,
    options: TropicalPotentialOptions = {},
  ): { readonly model: TropicalPotentialQuasimetric; readonly relaxation: BellmanRelaxationReport } {
    const norm = normalizeGraph(graph)
    const edges: WeightedDirectedEdge[] = norm.minEdges.map(e => ({
      from: norm.states[e.fromIdx] ?? '',
      to: norm.states[e.toIdx] ?? '',
      cost: e.cost,
    }))

    // Fail-closed validation of every CyclicCoordQuasimetric (total coverage + edge 1-Lipschitzness)
    for (const cyc of options.cyclicCoords ?? []) {
      const audit = cyc.validateAgainstGraph(norm.states, edges)
      if (!audit.valid) {
        throw new Error(
          `Inadmissible CyclicCoordQuasimetric rejected fail-closed in TropicalPotentialQuasimetric.fromGraph ` +
            `(missingKeys=${audit.missingKeys.length}, violatedEdges=${audit.violatedEdgeCount.toString()})`,
        )
      }
    }

    const anchors =
      options.anchorKeys !== undefined
        ? options.anchorKeys
        : selectDeterministicAnchors(graph, options.anchorCount ?? norm.states.length)

    const model = new TropicalPotentialQuasimetric({
      states: norm.states,
      anchorKeys: anchors,
      cyclicCoords: options.cyclicCoords,
    })

    const relaxation = model.relaxBellmanFixedPoint(edges, options.maxSweeps)
    return { model, relaxation }
  }
}

export interface TrainTropicalReport {
  readonly model: TropicalPotentialQuasimetric
  readonly relaxation: BellmanRelaxationReport
  readonly stateCount: bigint
  readonly uniqueEdgeCount: bigint
  readonly transitionCount: bigint
}

/**
 * Trains a TropicalPotentialQuasimetric directly from deterministic trajectory transitions
 * using exact integer Bellman-Ford min-plus fixed-point relaxation (zero Adam, zero floats).
 */
export function trainTropicalPotentialFromTrajectories(
  trajectories: readonly DiscreteQuasimetricTrajectory[],
  options: TropicalPotentialOptions = {},
): TrainTropicalReport {
  const stateSet = new Set<string>()
  const edgeMap = new Map<string, WeightedDirectedEdge>()
  let transitionCount = 0n

  for (const traj of trajectories) {
    for (const step of traj.transitions) {
      assertValidDiscreteCost(step.cost, `Trajectory transition ${step.from} -> ${step.to}`)
      transitionCount += 1n
      stateSet.add(step.from)
      stateSet.add(step.to)
      if (!isFiniteCost(step.cost)) {
        continue
      }
      const key = `${step.from}\u001f${step.to}`
      const prev = edgeMap.get(key)
      if (prev === undefined || costLt(step.cost, prev.cost)) {
        edgeMap.set(key, {
          from: step.from,
          to: step.to,
          action: step.action,
          cost: step.cost,
        })
      }
    }
  }

  const states = [...stateSet].sort()
  const edges = [...edgeMap.values()]
  const graph: DirectedWeightedGraph = { states, edges }
  const { model, relaxation } = TropicalPotentialQuasimetric.fromGraph(graph, options)

  return {
    model,
    relaxation,
    stateCount: BigInt(states.length),
    uniqueEdgeCount: BigInt(edges.length),
    transitionCount,
  }
}

// ---------------------------------------------------------------------------
// 3. Exact Discrete L_1 Zero-Curl Obstruction Witness on Directed Cycle C_n
// ---------------------------------------------------------------------------

function evaluateL1CycleCheck(
  label: string,
  cycleLength: bigint,
  potentials: readonly (readonly bigint[])[],
): L1PotentialCheck {
  const n = Number(cycleLength)
  const k = potentials.length
  for (const ch of potentials) {
    if (ch.length !== n) {
      throw new Error(`Potential channel length ${ch.length} does not match cycle length ${n}`)
    }
  }

  const distL1 = (u: number, v: number): bigint => {
    let total = 0n
    for (let i = 0; i < k; i += 1) {
      const ch = potentials[i]
      if (ch === undefined) {
        continue
      }
      const diff = (ch[v] ?? 0n) - (ch[u] ?? 0n)
      if (diff > 0n) {
        total += diff
      }
    }
    return total
  }

  let sumForward = 0n
  let sumBackward = 0n
  let maxErr = 0n
  const trueBackCost = cycleLength - 1n

  for (let r = 0; r < n; r += 1) {
    const next = (r + 1) % n
    const fwd = distL1(r, next)
    const bwd = distL1(next, r)
    sumForward += fwd
    sumBackward += bwd
    const errFwd = bigintAbs(fwd - 1n)
    const errBwd = bigintAbs(bwd - trueBackCost)
    if (errFwd > maxErr) {
      maxErr = errFwd
    }
    if (errBwd > maxErr) {
      maxErr = errBwd
    }
  }

  const minBound = makeRatio(cycleLength - 2n, 2n)
  const maxEdgeError = makeRatio(maxErr, 1n)

  return {
    label,
    dimension: BigInt(k),
    sumForward,
    sumBackward,
    curlResidual: sumForward - sumBackward,
    maxEdgeError,
    lowerBoundSatisfied: ratioGe(maxEdgeError, minBound),
  }
}

/**
 * Exact discrete proof witness for the Additive L_1 Zero-Curl Obstruction on C_n (n >= 3):
 *   1. For ANY finite bank of integer potentials f_0..f_{k-1} : Z/nZ -> Z,
 *      sum_{r=0}^{n-1} d_{L1}(r, r+1) === sum_{r=0}^{n-1} d_{L1}(r+1, r),
 *      forcing max edge error >= (n - 2)/2 and multiplicative distortion >= n - 1.
 *   2. By contrast, a single k = 1 CyclicCoordQuasimetric (standalone or fused into
 *      TropicalPotentialQuasimetric) represents all n^2 ordered distances on C_n
 *      with 0 error, sum_fwd = n, and sum_bwd = n*(n - 1).
 */
export function verifyL1ZeroCurlObstruction(
  cycleLength: bigint,
  extraPotentials: readonly { readonly label: string; readonly channels: readonly (readonly bigint[])[] }[] = [],
): L1ZeroCurlObstructionReport {
  if (cycleLength < 3n) {
    throw new Error(`Directed cycle asymmetry requires cycleLength >= 3, received ${cycleLength.toString()}`)
  }
  const n = Number(cycleLength)
  if (!Number.isSafeInteger(n) || n > 10_000) {
    throw new Error(`cycleLength out of finite witness bounds [3, 10000]: ${cycleLength.toString()}`)
  }

  const states = Array.from({ length: n }, (_, i) => `c${i}`)
  const edges: WeightedDirectedEdge[] = Array.from({ length: n }, (_, i) => ({
    from: `c${i}`,
    to: `c${(i + 1) % n}`,
    action: `step_${i}`,
    cost: finiteCost(1n),
  }))
  const exactCycle = computeExactDiscreteQuasimetric({ states, edges })

  let trueForwardCycleSum = 0n
  let trueBackwardCycleSum = 0n
  for (let i = 0; i < n; i += 1) {
    const u = states[i]!
    const v = states[(i + 1) % n]!
    const df = exactCycle.distance(u, v)
    const db = exactCycle.distance(v, u)
    if (isFiniteCost(df)) {
      trueForwardCycleSum += df.value
    }
    if (isFiniteCost(db)) {
      trueBackwardCycleSum += db.value
    }
  }

  // Deterministic diverse bank of L_1 integer potentials proving telescoping zero-curl
  const ramp = Array.from({ length: n }, (_, i) => BigInt(i))
  const weightedRamp = Array.from({ length: n }, (_, i) => BigInt(i * (n - 1)))
  const sawtooth = Array.from({ length: n }, (_, i) => BigInt((i * 3) % n))
  const alternating = Array.from({ length: n }, (_, i) => (i % 2 === 0 ? BigInt(n) : 0n))
  const quadratic = Array.from({ length: n }, (_, i) => BigInt(i * i))
  const unitSpike = Array.from({ length: n }, (_, i) => (i === 0 ? BigInt(n - 1) : 0n))

  const families: { readonly label: string; readonly channels: readonly (readonly bigint[])[] }[] = [
    { label: 'linear_ramp_1d', channels: [ramp] },
    { label: 'scaled_asymmetric_1d', channels: [weightedRamp] },
    { label: 'multi_channel_3d', channels: [ramp, sawtooth, alternating] },
    { label: 'high_curvature_4d', channels: [weightedRamp, quadratic, unitSpike, sawtooth] },
    ...extraPotentials,
  ]

  const l1Checks = families.map(f => evaluateL1CycleCheck(f.label, cycleLength, f.channels))
  const allTestedPotentialsZeroCurl = l1Checks.every(c => c.sumForward === c.sumBackward && c.curlResidual === 0n)
  const allTestedPotentialsViolateErrorBound = l1Checks.every(c => c.lowerBoundSatisfied)

  // Construct exact k = 1 CyclicCoordQuasimetric and fuse into TropicalPotentialQuasimetric (0 anchors)
  const cyc = buildCyclicCoordForCycle(states)
  const { model: tropicalFused } = TropicalPotentialQuasimetric.fromGraph(
    { states, edges },
    { anchorKeys: [], cyclicCoords: [cyc] },
  )

  let cyclicForwardCycleSum = 0n
  let cyclicBackwardCycleSum = 0n
  let cyclicExactAllPairs = true
  let tropicalFusedExactAllPairs = true

  for (let i = 0; i < n; i += 1) {
    const u = states[i]!
    const next = states[(i + 1) % n]!
    const cf = cyc.distanceByKey(u, next)
    const cb = cyc.distanceByKey(next, u)
    if (isFiniteCost(cf)) {
      cyclicForwardCycleSum += cf.value
    }
    if (isFiniteCost(cb)) {
      cyclicBackwardCycleSum += cb.value
    }
    for (let j = 0; j < n; j += 1) {
      const v = states[j]!
      const truth = exactCycle.distance(u, v)
      if (!costEq(cyc.distanceByKey(u, v), truth)) {
        cyclicExactAllPairs = false
      }
      if (!costEq(tropicalFused.distance(u, v), truth)) {
        tropicalFusedExactAllPairs = false
      }
    }
  }

  return {
    cycleLength,
    trueForwardCycleSum,
    trueBackwardCycleSum,
    theoreticalMinAdditiveError: makeRatio(cycleLength - 2n, 2n),
    theoreticalMinMultiplicativeDistortion: makeRatio(cycleLength - 1n, 1n),
    allTestedPotentialsZeroCurl,
    allTestedPotentialsViolateErrorBound,
    l1Checks: Object.freeze(l1Checks),
    cyclicCoordinateCount: cyc.coordinateCount(),
    cyclicForwardCycleSum,
    cyclicBackwardCycleSum,
    cyclicExactAllPairs,
    tropicalFusedExactAllPairs,
  }
}

// ---------------------------------------------------------------------------
// 4. DiscreteSuccessorMatrix: Exact Rational (I - gamma * P)^{-1} & BigInt sum_{t=0}^H P^t
// ---------------------------------------------------------------------------

/**
 * Exact rational discounted Successor Representation M = (I - gamma * P)^{-1}
 * computed strictly via exact BigInt Gauss-Jordan elimination over ExactRatio
 * (literally 0/1 residual, zero floating-point rounding error).
 */
export class DiscreteSuccessorMatrix {
  readonly dimension: number
  readonly gamma: ExactRatio
  readonly matrix: readonly (readonly ExactRatio[])[]
  readonly maxResidual: ExactRatio
  readonly exactIdentityVerified: boolean

  private constructor(
    dimension: number,
    gamma: ExactRatio,
    matrix: readonly (readonly ExactRatio[])[],
    maxResidual: ExactRatio,
  ) {
    this.dimension = dimension
    this.gamma = gamma
    this.matrix = Object.freeze(matrix.map(r => Object.freeze([...r])))
    this.maxResidual = maxResidual
    this.exactIdentityVerified = ratioEq(maxResidual, ZERO_RATIO)
  }

  /**
   * Computes M = (I - gamma * P)^{-1} exactly over Q for rational 0 <= gamma < 1
   * and non-negative row-(sub)stochastic rational transition matrix P.
   */
  static fromRationalKernel(
    transitionMatrix: readonly (readonly ExactRatio[])[],
    gamma: ExactRatio,
  ): DiscreteSuccessorMatrix {
    if (!ratioGe(gamma, ZERO_RATIO) || !ratioLt(gamma, ONE_RATIO)) {
      throw new Error(`Discount factor gamma must lie in [0, 1), received ${ratioFormat(gamma)}`)
    }
    const n = transitionMatrix.length
    if (n === 0) {
      throw new Error('transitionMatrix must be non-empty')
    }

    const aOrig: ExactRatio[][] = Array.from({ length: n }, () =>
      Array.from({ length: n }, () => ZERO_RATIO),
    )
    const aug: ExactRatio[][] = Array.from({ length: n }, () =>
      Array.from({ length: 2 * n }, () => ZERO_RATIO),
    )

    for (let i = 0; i < n; i += 1) {
      const row = transitionMatrix[i]
      const aRow = aOrig[i]
      const augRow = aug[i]
      if (row === undefined || row.length !== n || aRow === undefined || augRow === undefined) {
        throw new Error(`transitionMatrix must be square (${n}x${n})`)
      }
      let rowSum: ExactRatio = ZERO_RATIO
      for (let j = 0; j < n; j += 1) {
        const pIJ = row[j]
        if (pIJ === undefined || !ratioGe(pIJ, ZERO_RATIO)) {
          throw new Error(`transitionMatrix entry (${i}, ${j}) must be non-negative`)
        }
        rowSum = ratioAdd(rowSum, pIJ)
        const idEntry = i === j ? ONE_RATIO : ZERO_RATIO
        const aIJ = ratioSub(idEntry, ratioMul(gamma, pIJ))
        aRow[j] = aIJ
        augRow[j] = aIJ
        augRow[n + j] = idEntry
      }
      if (!ratioLe(rowSum, ONE_RATIO)) {
        throw new Error(`transitionMatrix row ${i} sum exceeds 1: ${ratioFormat(rowSum)}`)
      }
    }

    // Exact BigInt Gauss-Jordan elimination over Q (selecting compact non-zero pivot)
    for (let col = 0; col < n; col += 1) {
      let pivotRow = -1
      let bestPivotComplexity = -1n
      for (let r = col; r < n; r += 1) {
        const entry = aug[r]?.[col]
        if (entry === undefined || entry.num === 0n) {
          continue
        }
        const complexity = bigintAbs(entry.num) + entry.den
        if (pivotRow === -1 || complexity < bestPivotComplexity) {
          pivotRow = r
          bestPivotComplexity = complexity
        }
      }
      if (pivotRow === -1) {
        throw new Error(`Matrix (I - gamma * P) is singular at column ${col}`)
      }
      if (pivotRow !== col) {
        const tmp = aug[col]
        const swapped = aug[pivotRow]
        if (tmp !== undefined && swapped !== undefined) {
          aug[col] = swapped
          aug[pivotRow] = tmp
        }
      }

      const pRow = aug[col]
      if (pRow === undefined) {
        continue
      }
      const pivotVal = pRow[col] ?? ONE_RATIO
      for (let c = col; c < 2 * n; c += 1) {
        pRow[c] = ratioDiv(pRow[c] ?? ZERO_RATIO, pivotVal)
      }

      for (let r = 0; r < n; r += 1) {
        if (r === col) {
          continue
        }
        const targetRow = aug[r]
        if (targetRow === undefined) {
          continue
        }
        const factor = targetRow[col] ?? ZERO_RATIO
        if (factor.num === 0n) {
          continue
        }
        for (let c = col; c < 2 * n; c += 1) {
          targetRow[c] = ratioSub(
            targetRow[c] ?? ZERO_RATIO,
            ratioMul(factor, pRow[c] ?? ZERO_RATIO),
          )
        }
      }
    }

    const inv: ExactRatio[][] = Array.from({ length: n }, (_, i) => {
      const augRow = aug[i]
      const out: ExactRatio[] = []
      for (let j = 0; j < n; j += 1) {
        out.push(augRow?.[n + j] ?? ZERO_RATIO)
      }
      return out
    })

    // Exact residual check ||(I - gamma * P) * M - I||_inf in ExactRatio (must be 0/1)
    let maxResidual: ExactRatio = ZERO_RATIO
    for (let i = 0; i < n; i += 1) {
      const aRow = aOrig[i]
      if (aRow === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        let prod: ExactRatio = ZERO_RATIO
        for (let k = 0; k < n; k += 1) {
          prod = ratioAdd(prod, ratioMul(aRow[k] ?? ZERO_RATIO, inv[k]?.[j] ?? ZERO_RATIO))
        }
        const expected = i === j ? ONE_RATIO : ZERO_RATIO
        const diff = ratioSub(prod, expected)
        const absDiff = makeRatio(bigintAbs(diff.num), diff.den)
        if (ratioCmp(absDiff, maxResidual) > 0) {
          maxResidual = absDiff
        }
      }
    }

    return new DiscreteSuccessorMatrix(n, gamma, inv, maxResidual)
  }

  expectedOccupancy(fromIndex: number, targetIndex: number): ExactRatio {
    if (
      fromIndex < 0 ||
      fromIndex >= this.dimension ||
      targetIndex < 0 ||
      targetIndex >= this.dimension
    ) {
      throw new Error(
        `State index out of bounds [0, ${this.dimension - 1}]: (${fromIndex}, ${targetIndex})`,
      )
    }
    return this.matrix[fromIndex]?.[targetIndex] ?? ZERO_RATIO
  }

  /** Exact rational Bellman value vector V = M * r solving V = r + gamma * P * V identically. */
  valueUnderRewards(rewards: readonly ExactRatio[]): readonly ExactRatio[] {
    if (rewards.length !== this.dimension) {
      throw new Error(
        `Reward vector length must equal ${this.dimension}, received ${rewards.length}`,
      )
    }
    const values: ExactRatio[] = []
    for (let i = 0; i < this.dimension; i += 1) {
      const mRow = this.matrix[i]
      let sum: ExactRatio = ZERO_RATIO
      if (mRow !== undefined) {
        for (let j = 0; j < this.dimension; j += 1) {
          sum = ratioAdd(sum, ratioMul(mRow[j] ?? ZERO_RATIO, rewards[j] ?? ZERO_RATIO))
        }
      }
      values.push(sum)
    }
    return Object.freeze(values)
  }

  /**
   * Computes exact BigInt finite-horizon path-count occupancy O_H = sum_{t=0}^H A^t
   * and terminal power A^H in O(n^3 log H) matrix multiplications with zero floats.
   */
  static computeFiniteHorizonOccupancy(
    adjacencyCounts: readonly (readonly bigint[])[],
    horizon: bigint,
  ): FiniteHorizonOccupancyMatrix {
    if (horizon < 0n) {
      throw new Error(`Horizon must be non-negative, received ${horizon.toString()}`)
    }
    const n = adjacencyCounts.length
    if (n === 0) {
      throw new Error('adjacencyCounts matrix must be non-empty')
    }
    const matA: bigint[][] = Array.from({ length: n }, (_, i) => {
      const row = adjacencyCounts[i]
      if (row === undefined || row.length !== n) {
        throw new Error(`adjacencyCounts must be square (${n}x${n})`)
      }
      return row.map((v, j) => {
        if (v < 0n) {
          throw new Error(`adjacencyCounts entry (${i}, ${j}) must be non-negative: ${v.toString()}`)
        }
        return v
      })
    })

    const identity = (): bigint[][] =>
      Array.from({ length: n }, (_, i) => Array.from({ length: n }, (__, j) => (i === j ? 1n : 0n)))

    const matAdd = (lhs: readonly (readonly bigint[])[], rhs: readonly (readonly bigint[])[]): bigint[][] =>
      Array.from({ length: n }, (_, i) =>
        Array.from({ length: n }, (__, j) => (lhs[i]?.[j] ?? 0n) + (rhs[i]?.[j] ?? 0n)),
      )

    const matMul = (lhs: readonly (readonly bigint[])[], rhs: readonly (readonly bigint[])[]): bigint[][] => {
      const out: bigint[][] = Array.from({ length: n }, () => Array.from({ length: n }, () => 0n))
      for (let i = 0; i < n; i += 1) {
        const outRow = out[i]!
        const lRow = lhs[i]!
        for (let k = 0; k < n; k += 1) {
          const lik = lRow[k] ?? 0n
          if (lik === 0n) {
            continue
          }
          const rRow = rhs[k]!
          for (let j = 0; j < n; j += 1) {
            outRow[j] = (outRow[j] ?? 0n) + lik * (rRow[j] ?? 0n)
          }
        }
      }
      return out
    }

    // Returns { power: A^h, sum: sum_{t=0}^h A^t } in O(n^3 log h)
    const powerAndSum = (h: bigint): { readonly power: bigint[][]; readonly sum: bigint[][] } => {
      if (h === 0n) {
        return { power: identity(), sum: identity() }
      }
      if ((h & 1n) === 1n) {
        const half = (h - 1n) >> 1n
        const sub = powerAndSum(half)
        const aHalfPlus1 = matMul(sub.power, matA)
        const sum = matAdd(sub.sum, matMul(aHalfPlus1, sub.sum))
        const power = matMul(aHalfPlus1, sub.power)
        return { power, sum }
      }
      const prev = powerAndSum(h - 1n)
      const power = matMul(prev.power, matA)
      const sum = matAdd(prev.sum, power)
      return { power, sum }
    }

    const { power, sum } = powerAndSum(horizon)
    const frozenOccupancy = Object.freeze(sum.map(r => Object.freeze([...r])))
    const frozenPower = Object.freeze(power.map(r => Object.freeze([...r])))

    return {
      dimension: n,
      horizon,
      occupancy: frozenOccupancy,
      terminalPower: frozenPower,
      pathCount: (fromIndex: number, targetIndex: number): bigint => {
        if (fromIndex < 0 || fromIndex >= n || targetIndex < 0 || targetIndex >= n) {
          throw new Error(`State index out of bounds [0, ${n - 1}]: (${fromIndex}, ${targetIndex})`)
        }
        return frozenOccupancy[fromIndex]?.[targetIndex] ?? 0n
      },
      totalPathsFrom: (fromIndex: number): bigint => {
        if (fromIndex < 0 || fromIndex >= n) {
          throw new Error(`State index out of bounds [0, ${n - 1}]: ${fromIndex}`)
        }
        let total = 0n
        for (const c of frozenOccupancy[fromIndex] ?? []) {
          total += c
        }
        return total
      },
      valueUnderIntegerRewards: (rewards: readonly bigint[]): readonly bigint[] => {
        if (rewards.length !== n) {
          throw new Error(`Reward vector length must equal ${n}, received ${rewards.length}`)
        }
        const out: bigint[] = []
        for (let i = 0; i < n; i += 1) {
          let acc = 0n
          const row = frozenOccupancy[i] ?? []
          for (let j = 0; j < n; j += 1) {
            acc += (row[j] ?? 0n) * (rewards[j] ?? 0n)
          }
          out.push(acc)
        }
        return Object.freeze(out)
      },
    }
  }
}
