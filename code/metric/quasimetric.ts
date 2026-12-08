/**
 * Asymmetric problem-solving geometry: exact finite directed shortest-path quasimetrics,
 * parametric asymmetric quasimetrics d_theta(x, y) = sum_i max(0, f_i(y) - f_i(x))
 * trained via deterministic Bellman + Hindsight Experience Replay (HER),
 * and analytical / incremental TD(0) Successor Representations M^pi = (I - gamma P^pi)^{-1}.
 *
 * Strictly deterministic (zero Math.random).
 */

export interface WeightedDirectedEdge {
  readonly from: string
  readonly to: string
  readonly cost: number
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

export interface AsymmetryWitness {
  readonly from: string
  readonly to: string
  readonly forward: number
  readonly backward: number
  readonly difference: number
  readonly ratio: number
}

export interface QuasimetricAxiomReport {
  readonly passed: boolean
  readonly stateCount: number
  readonly totalTriples: number
  readonly reflexivityViolations: number
  readonly nonNegativityViolations: number
  readonly triangleViolations: number
  readonly maxTriangleExcess: number
}

export interface ExactQuasimetric {
  readonly states: readonly string[]
  readonly indexOf: ReadonlyMap<string, number>
  readonly matrix: readonly (readonly number[])[]
  readonly isSymmetric: boolean
  readonly maxAsymmetry: number
  readonly asymmetryWitnesses: readonly AsymmetryWitness[]
  readonly firstAsymmetryWitness: AsymmetryWitness | null
  distance(from: string, to: string): number
  verifyAxioms(tolerance?: number): QuasimetricAxiomReport
}

export interface QuasimetricTransition {
  readonly from: string
  readonly to: string
  readonly action: string
  readonly cost: number
}

export interface QuasimetricTrajectory {
  readonly transitions: readonly QuasimetricTransition[]
}

export interface AsymmetricQuasimetricOptions {
  readonly embeddingDim?: number
  readonly initScale?: number
  readonly seed?: number
  readonly featureExtractor?: (state: string) => readonly number[]
  readonly featureDim?: number
}

export interface TrainQuasimetricOptions {
  readonly model?: AsymmetricQuasimetric
  readonly embeddingDim?: number
  readonly initScale?: number
  readonly seed?: number
  readonly featureExtractor?: (state: string) => readonly number[]
  readonly featureDim?: number
  readonly epochs?: number
  readonly learningRate?: number
  readonly huberDelta?: number
  readonly herMaxHorizon?: number
  readonly bellmanTargetSyncInterval?: number
  readonly bellmanWarmupEpochs?: number
  readonly weightDecay?: number
  readonly excludePairs?: ReadonlySet<string>
}

export interface TrainQuasimetricReport {
  readonly model: AsymmetricQuasimetric
  readonly epochs: number
  readonly trainingPairCount: number
  readonly transitionCount: number
  readonly stateCount: number
  readonly initialTrainMae: number
  readonly finalTrainMae: number
  readonly epochMaeHistory: readonly number[]
}

export interface SuccessorRepresentationResult {
  readonly matrix: readonly (readonly number[])[]
  readonly gamma: number
  readonly dimension: number
  readonly maxResidual: number
  expectedOccupancy(fromIndex: number, targetIndex: number): number
  valueUnderRewards(rewards: readonly number[]): readonly number[]
}

export interface SuccessorTdStepResult {
  readonly matrix: number[][]
  readonly tdErrorLInf: number
  readonly tdErrorL2: number
}

interface HeapNode {
  readonly priority: number
  readonly index: number
}

class IndexMinHeap {
  private readonly items: HeapNode[] = []

  get size(): number {
    return this.items.length
  }

  push(priority: number, index: number): void {
    this.items.push({ priority, index })
    this.siftUp(this.items.length - 1)
  }

  pop(): HeapNode | undefined {
    if (this.items.length === 0) {
      return undefined
    }
    const top = this.items[0]
    const last = this.items.pop()
    if (this.items.length > 0 && last !== undefined) {
      this.items[0] = last
      this.siftDown(0)
    }
    return top
  }

  private less(i: number, j: number): boolean {
    const a = this.items[i]
    const b = this.items[j]
    if (a === undefined || b === undefined) {
      return false
    }
    if (a.priority !== b.priority) {
      return a.priority < b.priority
    }
    return a.index < b.index
  }

  private siftUp(pos: number): void {
    let idx = pos
    while (idx > 0) {
      const parent = (idx - 1) >> 1
      if (!this.less(idx, parent)) {
        break
      }
      const cur = this.items[idx]
      const par = this.items[parent]
      if (cur !== undefined && par !== undefined) {
        this.items[idx] = par
        this.items[parent] = cur
      }
      idx = parent
    }
  }

  private siftDown(pos: number): void {
    let idx = pos
    const n = this.items.length
    while (true) {
      const left = idx * 2 + 1
      const right = left + 1
      let smallest = idx
      if (left < n && this.less(left, smallest)) {
        smallest = left
      }
      if (right < n && this.less(right, smallest)) {
        smallest = right
      }
      if (smallest === idx) {
        break
      }
      const cur = this.items[idx]
      const sm = this.items[smallest]
      if (cur !== undefined && sm !== undefined) {
        this.items[idx] = sm
        this.items[smallest] = cur
      }
      idx = smallest
    }
  }
}

function fnv1a32(input: string, seed = 0x811c9dc5): number {
  let hash = seed >>> 0
  for (let i = 0; i < input.length; i += 1) {
    hash ^= input.charCodeAt(i)
    hash = Math.imul(hash, 0x01000193) >>> 0
  }
  return hash >>> 0
}

function deterministicUnitSigned(key: string, dimIndex: number, seed: number): number {
  const h = fnv1a32(`${key}#${dimIndex}`, (seed ^ 0x9e3779b9) >>> 0)
  // Mix bits with Murmur3 finalizer for uniform deterministic spread in [-1, 1]
  let z = h
  z ^= z >>> 16
  z = Math.imul(z, 0x85ebca6b) >>> 0
  z ^= z >>> 13
  z = Math.imul(z, 0xc2b2ae35) >>> 0
  z ^= z >>> 16
  return (z / 0xffffffff) * 2 - 1
}

function isProblemGraphLike(input: DirectedWeightedGraphInput): input is ProblemGraphLike {
  return typeof (input as ProblemGraphLike).states === 'function'
}

function normalizeGraph(input: DirectedWeightedGraphInput): {
  states: string[]
  edges: WeightedDirectedEdge[]
} {
  const stateSet = new Set<string>()
  const edges: WeightedDirectedEdge[] = []

  if (isProblemGraphLike(input)) {
    const rawStates = input.states()
    for (const s of rawStates) {
      stateSet.add(s)
    }
    for (const s of rawStates) {
      for (const edge of input.outgoing(s)) {
        if (!Number.isFinite(edge.cost) || edge.cost < 0) {
          throw new Error(`Directed edge cost must be finite and non-negative: ${edge.from} -> ${edge.to} (${edge.cost})`)
        }
        stateSet.add(edge.from)
        stateSet.add(edge.to)
        edges.push(edge)
      }
    }
  } else {
    for (const s of input.states) {
      stateSet.add(s)
    }
    for (const edge of input.edges) {
      if (!Number.isFinite(edge.cost) || edge.cost < 0) {
        throw new Error(`Directed edge cost must be finite and non-negative: ${edge.from} -> ${edge.to} (${edge.cost})`)
      }
      stateSet.add(edge.from)
      stateSet.add(edge.to)
      edges.push(edge)
    }
  }

  const states = [...stateSet].sort()
  return { states, edges }
}

/**
 * Computes the exact all-pairs directed shortest-path quasimetric d*(u, v)
 * over a finite directed non-negative weighted graph using deterministic
 * All-Pairs Dijkstra, returning Infinity for unreachable ordered pairs
 * and explicit asymmetry witnesses wherever d(u, v) != d(v, u).
 */
export function computeExactQuasimetric(graph: DirectedWeightedGraphInput): ExactQuasimetric {
  const { states, edges } = normalizeGraph(graph)
  const n = states.length
  const indexOf = new Map<string, number>()
  for (let i = 0; i < n; i += 1) {
    const s = states[i]
    if (s !== undefined) {
      indexOf.set(s, i)
    }
  }

  // Build deduplicated minimum-cost adjacency lists
  const adj: { to: number; cost: number }[][] = Array.from({ length: n }, () => [])
  const minEdgeCost = new Map<string, number>()
  for (const e of edges) {
    const u = indexOf.get(e.from)
    const v = indexOf.get(e.to)
    if (u === undefined || v === undefined) {
      continue
    }
    const pairKey = `${u}:${v}`
    const prev = minEdgeCost.get(pairKey)
    if (prev === undefined || e.cost < prev) {
      minEdgeCost.set(pairKey, e.cost)
    }
  }
  for (const [pairKey, cost] of minEdgeCost.entries()) {
    const parts = pairKey.split(':')
    const u = Number(parts[0])
    const v = Number(parts[1])
    const row = adj[u]
    if (row !== undefined) {
      row.push({ to: v, cost })
    }
  }
  for (const row of adj) {
    row.sort((a, b) => a.to - b.to)
  }

  const matrix: number[][] = Array.from({ length: n }, () => Array<number>(n).fill(Number.POSITIVE_INFINITY))

  for (let src = 0; src < n; src += 1) {
    const dist = matrix[src]
    if (dist === undefined) {
      continue
    }
    dist[src] = 0
    const settled = new Uint8Array(n)
    const heap = new IndexMinHeap()
    heap.push(0, src)

    while (heap.size > 0) {
      const top = heap.pop()
      if (top === undefined) {
        break
      }
      const u = top.index
      if (settled[u] === 1) {
        continue
      }
      settled[u] = 1
      const du = dist[u]
      if (du === undefined || !Number.isFinite(du)) {
        continue
      }
      const neighbors = adj[u]
      if (neighbors === undefined) {
        continue
      }
      for (const edge of neighbors) {
        if (settled[edge.to] === 1) {
          continue
        }
        const cand = du + edge.cost
        const curBest = dist[edge.to]
        if (curBest === undefined || cand < curBest) {
          dist[edge.to] = cand
          heap.push(cand, edge.to)
        }
      }
    }
  }

  const witnesses: AsymmetryWitness[] = []
  let maxAsymmetry = 0
  const eps = 1e-12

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
      const dIJ = rowI[j] ?? Number.POSITIVE_INFINITY
      const dJI = rowJ[i] ?? Number.POSITIVE_INFINITY

      if (dIJ === dJI) {
        continue
      }
      const bothFinite = Number.isFinite(dIJ) && Number.isFinite(dJI)
      const diff = bothFinite ? Math.abs(dIJ - dJI) : Number.POSITIVE_INFINITY
      if (bothFinite && diff <= eps) {
        continue
      }

      // Orient witness so forward < backward
      const forward = dIJ < dJI ? dIJ : dJI
      const backward = dIJ < dJI ? dJI : dIJ
      const from = dIJ < dJI ? si : sj
      const to = dIJ < dJI ? sj : si
      const ratio =
        !Number.isFinite(backward)
          ? Number.POSITIVE_INFINITY
          : forward === 0
            ? Number.POSITIVE_INFINITY
            : backward / forward

      witnesses.push({ from, to, forward, backward, difference: diff, ratio })
      if (diff > maxAsymmetry) {
        maxAsymmetry = diff
      }
    }
  }

  witnesses.sort((a, b) => {
    const aInf = !Number.isFinite(a.difference)
    const bInf = !Number.isFinite(b.difference)
    if (aInf !== bInf) {
      return aInf ? -1 : 1
    }
    if (a.difference !== b.difference) {
      return b.difference - a.difference
    }
    if (a.from !== b.from) {
      return a.from < b.from ? -1 : 1
    }
    return a.to < b.to ? -1 : a.to > b.to ? 1 : 0
  })

  const distance = (from: string, to: string): number => {
    const i = indexOf.get(from)
    const j = indexOf.get(to)
    if (i === undefined || j === undefined) {
      return from === to ? 0 : Number.POSITIVE_INFINITY
    }
    return matrix[i]?.[j] ?? Number.POSITIVE_INFINITY
  }

  const verifyAxioms = (tolerance = 1e-12): QuasimetricAxiomReport => {
    let reflexivityViolations = 0
    let nonNegativityViolations = 0
    let triangleViolations = 0
    let maxTriangleExcess = 0

    for (let i = 0; i < n; i += 1) {
      const rowI = matrix[i]
      if (rowI === undefined) {
        continue
      }
      const dII = rowI[i] ?? Number.POSITIVE_INFINITY
      if (dII !== 0) {
        reflexivityViolations += 1
      }
      for (let j = 0; j < n; j += 1) {
        const dIJ = rowI[j] ?? Number.POSITIVE_INFINITY
        if (Number.isNaN(dIJ) || dIJ < -tolerance) {
          nonNegativityViolations += 1
        }
      }
    }

    for (let i = 0; i < n; i += 1) {
      const rowI = matrix[i]
      if (rowI === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const dIJ = rowI[j] ?? Number.POSITIVE_INFINITY
        const rowJ = matrix[j]
        if (rowJ === undefined || !Number.isFinite(dIJ)) {
          continue
        }
        for (let k = 0; k < n; k += 1) {
          const dJK = rowJ[k] ?? Number.POSITIVE_INFINITY
          if (!Number.isFinite(dJK)) {
            continue
          }
          const dIK = rowI[k] ?? Number.POSITIVE_INFINITY
          const rhs = dIJ + dJK
          if (!Number.isFinite(dIK)) {
            triangleViolations += 1
            maxTriangleExcess = Number.POSITIVE_INFINITY
          } else if (dIK > rhs + tolerance) {
            triangleViolations += 1
            const excess = dIK - rhs
            if (excess > maxTriangleExcess) {
              maxTriangleExcess = excess
            }
          }
        }
      }
    }

    return {
      passed: reflexivityViolations === 0 && nonNegativityViolations === 0 && triangleViolations === 0,
      stateCount: n,
      totalTriples: n * n * n,
      reflexivityViolations,
      nonNegativityViolations,
      triangleViolations,
      maxTriangleExcess,
    }
  }

  return {
    states,
    indexOf,
    matrix,
    isSymmetric: witnesses.length === 0,
    maxAsymmetry,
    asymmetryWitnesses: witnesses,
    firstAsymmetryWitness: witnesses[0] ?? null,
    distance,
    verifyAxioms,
  }
}

/**
 * Parametric asymmetric quasimetric:
 *   d_theta(x, y) = sum_{i=0}^{k-1} max(0, f_i(y) - f_i(x))
 *
 * Guarantees by construction for every parameter vector theta:
 *   1. Reflexivity: d_theta(x, x) === 0
 *   2. Non-negativity: d_theta(x, y) >= 0
 *   3. Directed triangle inequality: d_theta(x, z) <= d_theta(x, y) + d_theta(y, z)
 *   4. Strict asymmetry: permits d_theta(x, y) != d_theta(y, x)
 */
export class AsymmetricQuasimetric {
  readonly embeddingDim: number
  readonly initScale: number
  readonly seed: number
  private readonly featureExtractor?: (state: string) => readonly number[]
  private featureDim: number | null
  private weights: Float64Array | null = null
  private readonly tabular = new Map<string, Float64Array>()

  constructor(options: AsymmetricQuasimetricOptions = {}) {
    const dim = options.embeddingDim ?? 16
    if (!Number.isInteger(dim) || dim < 1) {
      throw new Error(`embeddingDim must be a positive integer, received ${dim}`)
    }
    const initScale = options.initScale ?? 0.25
    if (!Number.isFinite(initScale) || initScale < 0) {
      throw new Error(`initScale must be finite and non-negative, received ${initScale}`)
    }
    this.embeddingDim = dim
    this.initScale = initScale
    this.seed = options.seed ?? 0x517cc1b7
    this.featureExtractor = options.featureExtractor
    this.featureDim = options.featureDim ?? null

    if (this.featureExtractor !== undefined && this.featureDim !== null) {
      this.initWeights(this.featureDim)
    }
  }

  get isFeaturized(): boolean {
    return this.featureExtractor !== undefined
  }

  knownStates(): readonly string[] {
    return [...this.tabular.keys()].sort()
  }

  private initWeights(fDim: number): Float64Array {
    if (!Number.isInteger(fDim) || fDim < 1) {
      throw new Error(`featureDim must be a positive integer, received ${fDim}`)
    }
    this.featureDim = fDim
    const w = new Float64Array(this.embeddingDim * fDim)
    for (let i = 0; i < this.embeddingDim; i += 1) {
      for (let j = 0; j < fDim; j += 1) {
        w[i * fDim + j] = deterministicUnitSigned(`w:${i}:${j}`, i * fDim + j, this.seed) * this.initScale
      }
    }
    this.weights = w
    return w
  }

  private ensureWeights(features: readonly number[]): Float64Array {
    if (this.weights === null) {
      return this.initWeights(features.length)
    }
    if (this.featureDim !== features.length) {
      throw new Error(`Feature dimension mismatch: expected ${this.featureDim}, received ${features.length}`)
    }
    return this.weights
  }

  private getOrCreateTabular(state: string): Float64Array {
    const existing = this.tabular.get(state)
    if (existing !== undefined) {
      return existing
    }
    const vec = new Float64Array(this.embeddingDim)
    for (let i = 0; i < this.embeddingDim; i += 1) {
      vec[i] = deterministicUnitSigned(state, i, this.seed) * this.initScale
    }
    this.tabular.set(state, vec)
    return vec
  }

  /** Computes the latent potential vector f(s) in R^k. */
  embed(state: string): readonly number[] {
    if (this.featureExtractor !== undefined) {
      const phi = this.featureExtractor(state)
      const w = this.ensureWeights(phi)
      const fDim = phi.length
      const out = new Array<number>(this.embeddingDim)
      for (let i = 0; i < this.embeddingDim; i += 1) {
        let sum = 0
        const rowOffset = i * fDim
        for (let j = 0; j < fDim; j += 1) {
          sum += (w[rowOffset + j] ?? 0) * (phi[j] ?? 0)
        }
        out[i] = sum
      }
      return out
    }
    return Array.from(this.getOrCreateTabular(state))
  }

  /** Sets an explicit tabular latent vector f(state) (tabular mode only). */
  setEmbedding(state: string, values: readonly number[]): void {
    if (this.featureExtractor !== undefined) {
      throw new Error('Cannot call setEmbedding on a featurized AsymmetricQuasimetric')
    }
    if (values.length !== this.embeddingDim) {
      throw new Error(`Embedding length mismatch: expected ${this.embeddingDim}, received ${values.length}`)
    }
    const vec = new Float64Array(this.embeddingDim)
    for (let i = 0; i < this.embeddingDim; i += 1) {
      const val = values[i]
      if (val === undefined || !Number.isFinite(val)) {
        throw new Error(`Embedding values must be finite numbers`)
      }
      vec[i] = val
    }
    this.tabular.set(state, vec)
  }

  /** Evaluates d_theta(from, to) = sum_i max(0, f_i(to) - f_i(from)). */
  distance(from: string, to: string): number {
    if (from === to) {
      return 0
    }
    if (this.featureExtractor !== undefined) {
      const phiFrom = this.featureExtractor(from)
      const phiTo = this.featureExtractor(to)
      const w = this.ensureWeights(phiFrom)
      const fDim = phiFrom.length
      let total = 0
      for (let i = 0; i < this.embeddingDim; i += 1) {
        let diff = 0
        const rowOffset = i * fDim
        for (let j = 0; j < fDim; j += 1) {
          diff += (w[rowOffset + j] ?? 0) * ((phiTo[j] ?? 0) - (phiFrom[j] ?? 0))
        }
        if (diff > 0) {
          total += diff
        }
      }
      return total
    }

    const fx = this.getOrCreateTabular(from)
    const fy = this.getOrCreateTabular(to)
    let total = 0
    for (let i = 0; i < this.embeddingDim; i += 1) {
      const diff = (fy[i] ?? 0) - (fx[i] ?? 0)
      if (diff > 0) {
        total += diff
      }
    }
    return total
  }

  /** Deep deterministic snapshot used as a frozen Bellman target network. */
  clone(): AsymmetricQuasimetric {
    const copy = new AsymmetricQuasimetric({
      embeddingDim: this.embeddingDim,
      initScale: this.initScale,
      seed: this.seed,
      featureExtractor: this.featureExtractor,
      featureDim: this.featureDim ?? undefined,
    })
    if (this.weights !== null && copy.weights !== null) {
      copy.weights.set(this.weights)
    } else if (this.weights !== null && this.featureDim !== null) {
      copy.initWeights(this.featureDim)
      copy.weights?.set(this.weights)
    }
    for (const [k, vec] of this.tabular.entries()) {
      copy.tabular.set(k, new Float64Array(vec))
    }
    return copy
  }

  /**
   * Runtime check of all three quasimetric axioms across every triple in `states`:
   * reflexivity d(x, x) === 0, non-negativity d(x, y) >= 0, and
   * directed triangle inequality d(x, z) <= d(x, y) + d(y, z) + tolerance.
   */
  verifyAxioms(states: readonly string[], tolerance = 1e-12): QuasimetricAxiomReport {
    const unique = [...new Set(states)].sort()
    const n = unique.length
    const dMatrix: number[][] = Array.from({ length: n }, () => new Array<number>(n).fill(0))

    let reflexivityViolations = 0
    let nonNegativityViolations = 0
    let triangleViolations = 0
    let maxTriangleExcess = 0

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
        if (i === j && d !== 0) {
          reflexivityViolations += 1
        }
        if (!Number.isFinite(d) || d < 0) {
          nonNegativityViolations += 1
        }
      }
    }

    for (let i = 0; i < n; i += 1) {
      const rowI = dMatrix[i]
      if (rowI === undefined) {
        continue
      }
      for (let j = 0; j < n; j += 1) {
        const dIJ = rowI[j] ?? 0
        const rowJ = dMatrix[j]
        if (rowJ === undefined) {
          continue
        }
        for (let k = 0; k < n; k += 1) {
          const dIK = rowI[k] ?? 0
          const dJK = rowJ[k] ?? 0
          const excess = dIK - (dIJ + dJK)
          if (excess > tolerance) {
            triangleViolations += 1
            if (excess > maxTriangleExcess) {
              maxTriangleExcess = excess
            }
          }
        }
      }
    }

    return {
      passed: reflexivityViolations === 0 && nonNegativityViolations === 0 && triangleViolations === 0,
      stateCount: n,
      totalTriples: n * n * n,
      reflexivityViolations,
      nonNegativityViolations,
      triangleViolations,
      maxTriangleExcess,
    }
  }

  /** Internal parameter accessors for deterministic training. */
  getInternalTabularMap(): Map<string, Float64Array> {
    return this.tabular
  }

  getInternalWeightsFor(sampleState: string): { weights: Float64Array; featureDim: number } | null {
    if (this.featureExtractor === undefined) {
      return null
    }
    const phi = this.featureExtractor(sampleState)
    const weights = this.ensureWeights(phi)
    return { weights, featureDim: phi.length }
  }

  extractFeatures(state: string): readonly number[] | null {
    if (this.featureExtractor === undefined) {
      return null
    }
    return this.featureExtractor(state)
  }

  ensureTabularState(state: string): Float64Array {
    return this.getOrCreateTabular(state)
  }
}

interface HerTrainingPair {
  readonly from: string
  readonly to: string
  readonly upperBoundCost: number
}

function pairId(from: string, to: string): string {
  return `${from}->${to}`
}

function huberGrad(residual: number, delta: number): number {
  if (residual > delta) {
    return delta
  }
  if (residual < -delta) {
    return -delta
  }
  return residual
}

/**
 * Deterministic online Bellman + Hindsight Experience Replay (HER) trainer
 * for `AsymmetricQuasimetric`.
 *
 * Extracts direct transitions and hindsight future-goal pairs from trajectories,
 * computes Bellman optimality backups over known reachable transitions using a
 * periodically synchronized target snapshot, and updates latent coordinates via
 * deterministic Adam with dead-coordinate revival.
 */
export function trainQuasimetricFromTrajectories(
  trajectories: readonly QuasimetricTrajectory[],
  options: TrainQuasimetricOptions = {},
): TrainQuasimetricReport {
  const model =
    options.model ??
    new AsymmetricQuasimetric({
      embeddingDim: options.embeddingDim ?? 16,
      initScale: options.initScale ?? 0.25,
      seed: options.seed ?? 0x517cc1b7,
      featureExtractor: options.featureExtractor,
      featureDim: options.featureDim,
    })

  const epochs = options.epochs ?? 160
  const learningRate = options.learningRate ?? 0.08
  const huberDelta = options.huberDelta ?? 8.0
  const herMaxHorizon = options.herMaxHorizon ?? 12
  const bellmanSyncInterval = Math.max(1, options.bellmanTargetSyncInterval ?? 4)
  const bellmanWarmupEpochs = options.bellmanWarmupEpochs ?? 8
  const weightDecay = options.weightDecay ?? 1e-5
  const excludePairs = options.excludePairs

  const observedOutgoing = new Map<string, Map<string, number>>()
  const herBestCost = new Map<string, number>()
  const herPairLookup = new Map<string, { from: string; to: string }>()
  const stateSet = new Set<string>()
  let transitionCount = 0

  for (const traj of trajectories) {
    const steps = traj.transitions
    const len = steps.length
    if (len === 0) {
      continue
    }

    // Build prefix state and cumulative cost arrays for exact O(1) HER slice cost
    const prefixStates: string[] = []
    const prefixCosts: number[] = [0]
    const first = steps[0]
    if (first === undefined) {
      continue
    }
    prefixStates.push(first.from)
    stateSet.add(first.from)

    for (let t = 0; t < len; t += 1) {
      const step = steps[t]
      if (step === undefined) {
        continue
      }
      if (!Number.isFinite(step.cost) || step.cost < 0) {
        throw new Error(`Trajectory transition cost must be finite and non-negative: ${step.cost}`)
      }
      transitionCount += 1
      stateSet.add(step.from)
      stateSet.add(step.to)
      prefixStates.push(step.to)
      const prevCum = prefixCosts[prefixCosts.length - 1] ?? 0
      prefixCosts.push(prevCum + step.cost)

      let outMap = observedOutgoing.get(step.from)
      if (outMap === undefined) {
        outMap = new Map<string, number>()
        observedOutgoing.set(step.from, outMap)
      }
      const prevEdge = outMap.get(step.to)
      if (prevEdge === undefined || step.cost < prevEdge) {
        outMap.set(step.to, step.cost)
      }
    }

    // Extract Hindsight Experience Replay (HER) pairs along each trajectory
    for (let i = 0; i < len; i += 1) {
      const startState = prefixStates[i]
      const startCum = prefixCosts[i]
      if (startState === undefined || startCum === undefined) {
        continue
      }
      const maxJ = Math.min(len, i + herMaxHorizon)
      for (let j = i + 1; j <= maxJ; j += 1) {
        const goalState = prefixStates[j]
        const goalCum = prefixCosts[j]
        if (goalState === undefined || goalCum === undefined || startState === goalState) {
          continue
        }
        const key = pairId(startState, goalState)
        if (excludePairs !== undefined && excludePairs.has(key)) {
          continue
        }
        const segCost = goalCum - startCum
        const prevCost = herBestCost.get(key)
        if (prevCost === undefined || segCost < prevCost) {
          herBestCost.set(key, segCost)
          herPairLookup.set(key, { from: startState, to: goalState })
        }
      }
    }
  }

  const states = [...stateSet].sort()
  const pairs: HerTrainingPair[] = []
  for (const [key, cost] of herBestCost.entries()) {
    const endpoints = herPairLookup.get(key)
    if (endpoints !== undefined) {
      pairs.push({ from: endpoints.from, to: endpoints.to, upperBoundCost: cost })
    }
  }
  pairs.sort((a, b) => (a.from !== b.from ? (a.from < b.from ? -1 : 1) : a.to < b.to ? -1 : a.to > b.to ? 1 : 0))

  if (pairs.length === 0 || states.length === 0) {
    return {
      model,
      epochs: 0,
      trainingPairCount: 0,
      transitionCount,
      stateCount: states.length,
      initialTrainMae: 0,
      finalTrainMae: 0,
      epochMaeHistory: [],
    }
  }

  // Deterministic Adam optimizer state
  const beta1 = 0.9
  const beta2 = 0.999
  const adamEps = 1e-8
  const k = model.embeddingDim
  const isFeaturized = model.isFeaturized

  let weightRef: Float64Array | null = null
  let fDim = 0
  let weightGrad: Float64Array | null = null
  let weightM: Float64Array | null = null
  let weightV: Float64Array | null = null
  const featureCache = new Map<string, readonly number[]>()

  const tabGrad = new Map<string, Float64Array>()
  const tabM = new Map<string, Float64Array>()
  const tabV = new Map<string, Float64Array>()

  if (isFeaturized) {
    const sampleState = states[0]
    if (sampleState !== undefined) {
      const info = model.getInternalWeightsFor(sampleState)
      if (info !== null) {
        weightRef = info.weights
        fDim = info.featureDim
        weightGrad = new Float64Array(weightRef.length)
        weightM = new Float64Array(weightRef.length)
        weightV = new Float64Array(weightRef.length)
      }
    }
    for (const s of states) {
      const phi = model.extractFeatures(s)
      if (phi !== null) {
        featureCache.set(s, phi)
      }
    }
  } else {
    for (const s of states) {
      model.ensureTabularState(s)
      tabGrad.set(s, new Float64Array(k))
      tabM.set(s, new Float64Array(k))
      tabV.set(s, new Float64Array(k))
    }
  }

  const computeTrainMae = (): number => {
    let errSum = 0
    for (const p of pairs) {
      errSum += Math.abs(model.distance(p.from, p.to) - p.upperBoundCost)
    }
    return errSum / pairs.length
  }

  const initialTrainMae = computeTrainMae()
  const epochMaeHistory: number[] = []
  let targetModel = model.clone()

  const computeBellmanTarget = (p: HerTrainingPair, useBellman: boolean): number => {
    let target = p.upperBoundCost
    if (!useBellman) {
      return target
    }
    const outgoing = observedOutgoing.get(p.from)
    if (outgoing === undefined) {
      return target
    }
    for (const [nextState, stepCost] of outgoing.entries()) {
      if (nextState === p.to) {
        if (stepCost < target) {
          target = stepCost
        }
        continue
      }
      // Restrict Bellman backup to transitions whose continuation is HER-known reachable
      // so unvisited dead ends cannot inject phantom zero targets.
      if (herBestCost.has(pairId(nextState, p.to))) {
        const cand = stepCost + targetModel.distance(nextState, p.to)
        if (cand < target) {
          target = cand
        }
      }
    }
    return target
  }

  const tabMap = model.getInternalTabularMap()
  const scaleNorm = 1 / pairs.length

  for (let epoch = 1; epoch <= epochs; epoch += 1) {
    if (epoch > bellmanWarmupEpochs && (epoch - bellmanWarmupEpochs) % bellmanSyncInterval === 1) {
      targetModel = model.clone()
    }
    const useBellman = epoch > bellmanWarmupEpochs

    if (isFeaturized && weightGrad !== null) {
      weightGrad.fill(0)
    } else {
      for (const g of tabGrad.values()) {
        g.fill(0)
      }
    }

    let epochAbsErr = 0

    for (const p of pairs) {
      const target = computeBellmanTarget(p, useBellman)

      if (isFeaturized && weightRef !== null && weightGrad !== null) {
        const phiFrom = featureCache.get(p.from)
        const phiTo = featureCache.get(p.to)
        if (phiFrom === undefined || phiTo === undefined) {
          continue
        }

        let pred = 0
        let activeCount = 0
        let bestIdx = 0
        let bestDiff = Number.NEGATIVE_INFINITY
        const diffs = new Float64Array(k)

        for (let i = 0; i < k; i += 1) {
          let diff = 0
          const rowOffset = i * fDim
          for (let j = 0; j < fDim; j += 1) {
            diff += (weightRef[rowOffset + j] ?? 0) * ((phiTo[j] ?? 0) - (phiFrom[j] ?? 0))
          }
          diffs[i] = diff
          if (diff > 0) {
            pred += diff
            activeCount += 1
          }
          if (diff > bestDiff) {
            bestDiff = diff
            bestIdx = i
          }
        }

        const residual = pred - target
        epochAbsErr += Math.abs(residual)
        const gScalar = huberGrad(residual, huberDelta) * scaleNorm

        if (activeCount > 0) {
          const perActive = gScalar / Math.sqrt(activeCount)
          for (let i = 0; i < k; i += 1) {
            if ((diffs[i] ?? 0) > 0) {
              const rowOffset = i * fDim
              for (let j = 0; j < fDim; j += 1) {
                const deltaPhi = (phiTo[j] ?? 0) - (phiFrom[j] ?? 0)
                weightGrad[rowOffset + j] = (weightGrad[rowOffset + j] ?? 0) + perActive * deltaPhi
              }
            }
          }
        } else if (residual < 0) {
          // Dead-channel revival when prediction collapsed to 0 while target > 0
          const reviveIdx = bestDiff > -1e-12 ? fnv1a32(pairId(p.from, p.to)) % k : bestIdx
          const rowOffset = reviveIdx * fDim
          for (let j = 0; j < fDim; j += 1) {
            const deltaPhi = (phiTo[j] ?? 0) - (phiFrom[j] ?? 0)
            weightGrad[rowOffset + j] = (weightGrad[rowOffset + j] ?? 0) + gScalar * deltaPhi
          }
        }
      } else {
        const fx = tabMap.get(p.from)
        const fy = tabMap.get(p.to)
        const gx = tabGrad.get(p.from)
        const gy = tabGrad.get(p.to)
        if (fx === undefined || fy === undefined || gx === undefined || gy === undefined) {
          continue
        }

        let pred = 0
        let activeCount = 0
        let bestIdx = 0
        let bestDiff = Number.NEGATIVE_INFINITY

        for (let i = 0; i < k; i += 1) {
          const diff = (fy[i] ?? 0) - (fx[i] ?? 0)
          if (diff > 0) {
            pred += diff
            activeCount += 1
          }
          if (diff > bestDiff) {
            bestDiff = diff
            bestIdx = i
          }
        }

        const residual = pred - target
        epochAbsErr += Math.abs(residual)
        const gScalar = huberGrad(residual, huberDelta) * scaleNorm

        if (activeCount > 0) {
          const perActive = gScalar / Math.sqrt(activeCount)
          for (let i = 0; i < k; i += 1) {
            if ((fy[i] ?? 0) - (fx[i] ?? 0) > 0) {
              gy[i] = (gy[i] ?? 0) + perActive
              gx[i] = (gx[i] ?? 0) - perActive
            }
          }
        } else if (residual < 0) {
          const reviveIdx = bestDiff > -1e-12 ? fnv1a32(pairId(p.from, p.to)) % k : bestIdx
          gy[reviveIdx] = (gy[reviveIdx] ?? 0) + gScalar
          gx[reviveIdx] = (gx[reviveIdx] ?? 0) - gScalar
        }
      }
    }

    const biasCorr1 = 1 - Math.pow(beta1, epoch)
    const biasCorr2 = 1 - Math.pow(beta2, epoch)
    const stepLr = learningRate / (1 + 0.005 * (epoch - 1))

    if (isFeaturized && weightRef !== null && weightGrad !== null && weightM !== null && weightV !== null) {
      for (let idx = 0; idx < weightRef.length; idx += 1) {
        const g = (weightGrad[idx] ?? 0) + weightDecay * (weightRef[idx] ?? 0)
        const mNext = beta1 * (weightM[idx] ?? 0) + (1 - beta1) * g
        const vNext = beta2 * (weightV[idx] ?? 0) + (1 - beta2) * g * g
        weightM[idx] = mNext
        weightV[idx] = vNext
        const mHat = mNext / biasCorr1
        const vHat = vNext / biasCorr2
        weightRef[idx] = (weightRef[idx] ?? 0) - (stepLr * mHat) / (Math.sqrt(vHat) + adamEps)
      }
    } else {
      for (const s of states) {
        const vec = tabMap.get(s)
        const grad = tabGrad.get(s)
        const mVec = tabM.get(s)
        const vVec = tabV.get(s)
        if (vec === undefined || grad === undefined || mVec === undefined || vVec === undefined) {
          continue
        }
        for (let i = 0; i < k; i += 1) {
          const g = (grad[i] ?? 0) + weightDecay * (vec[i] ?? 0)
          const mNext = beta1 * (mVec[i] ?? 0) + (1 - beta1) * g
          const vNext = beta2 * (vVec[i] ?? 0) + (1 - beta2) * g * g
          mVec[i] = mNext
          vVec[i] = vNext
          const mHat = mNext / biasCorr1
          const vHat = vNext / biasCorr2
          vec[i] = (vec[i] ?? 0) - (stepLr * mHat) / (Math.sqrt(vHat) + adamEps)
        }
      }
    }

    epochMaeHistory.push(epochAbsErr / pairs.length)
  }

  const finalTrainMae = computeTrainMae()

  return {
    model,
    epochs,
    trainingPairCount: pairs.length,
    transitionCount,
    stateCount: states.length,
    initialTrainMae,
    finalTrainMae,
    epochMaeHistory,
  }
}

/**
 * Computes the exact Successor Representation:
 *   M^pi = (I - gamma * P^pi)^{-1}
 * using Gaussian elimination with partial pivoting on the augmented system [A | I].
 */
export function computeSuccessorRepresentation(
  transitionMatrix: readonly (readonly number[])[],
  gamma: number,
): SuccessorRepresentationResult {
  if (!Number.isFinite(gamma) || gamma < 0 || gamma >= 1) {
    throw new Error(`Discount factor gamma must lie in [0, 1), received ${gamma}`)
  }
  const n = transitionMatrix.length
  if (n === 0) {
    throw new Error('transitionMatrix must be non-empty')
  }

  // Validate square row-(sub)stochastic matrix and form A = I - gamma * P
  const aOrig: number[][] = Array.from({ length: n }, () => new Array<number>(n).fill(0))
  const aug: number[][] = Array.from({ length: n }, () => new Array<number>(2 * n).fill(0))

  for (let i = 0; i < n; i += 1) {
    const row = transitionMatrix[i]
    const aRow = aOrig[i]
    const augRow = aug[i]
    if (row === undefined || row.length !== n || aRow === undefined || augRow === undefined) {
      throw new Error(`transitionMatrix must be square (${n}x${n})`)
    }
    let rowSum = 0
    for (let j = 0; j < n; j += 1) {
      const pIJ = row[j]
      if (pIJ === undefined || !Number.isFinite(pIJ) || pIJ < -1e-12) {
        throw new Error(`transitionMatrix entry (${i}, ${j}) must be finite and non-negative: ${pIJ}`)
      }
      rowSum += pIJ
      const aIJ = (i === j ? 1 : 0) - gamma * pIJ
      aRow[j] = aIJ
      augRow[j] = aIJ
      augRow[n + j] = i === j ? 1 : 0
    }
    if (rowSum > 1 + 1e-9) {
      throw new Error(`transitionMatrix row ${i} sum exceeds 1: ${rowSum}`)
    }
  }

  // Gauss-Jordan elimination with partial pivoting
  const pivotTol = 1e-14
  for (let col = 0; col < n; col += 1) {
    let pivotRow = col
    let maxAbs = Math.abs(aug[col]?.[col] ?? 0)
    for (let r = col + 1; r < n; r += 1) {
      const val = Math.abs(aug[r]?.[col] ?? 0)
      if (val > maxAbs) {
        maxAbs = val
        pivotRow = r
      }
    }
    if (maxAbs <= pivotTol) {
      throw new Error(`Matrix (I - gamma * P) is singular at column ${col} (max pivot=${maxAbs})`)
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
    const pivotVal = pRow[col] ?? 1
    for (let c = col; c < 2 * n; c += 1) {
      pRow[c] = (pRow[c] ?? 0) / pivotVal
    }

    for (let r = 0; r < n; r += 1) {
      if (r === col) {
        continue
      }
      const targetRow = aug[r]
      if (targetRow === undefined) {
        continue
      }
      const factor = targetRow[col] ?? 0
      if (factor === 0) {
        continue
      }
      for (let c = col; c < 2 * n; c += 1) {
        targetRow[c] = (targetRow[c] ?? 0) - factor * (pRow[c] ?? 0)
      }
    }
  }

  const inv: number[][] = Array.from({ length: n }, (_, i) => {
    const augRow = aug[i]
    const out = new Array<number>(n)
    for (let j = 0; j < n; j += 1) {
      out[j] = augRow?.[n + j] ?? 0
    }
    return out
  })

  // Compute exact max-abs residual ||(I - gamma * P) * M - I||_inf
  let maxResidual = 0
  for (let i = 0; i < n; i += 1) {
    const aRow = aOrig[i]
    if (aRow === undefined) {
      continue
    }
    for (let j = 0; j < n; j += 1) {
      let prod = 0
      for (let k = 0; k < n; k += 1) {
        prod += (aRow[k] ?? 0) * (inv[k]?.[j] ?? 0)
      }
      const err = Math.abs(prod - (i === j ? 1 : 0))
      if (err > maxResidual) {
        maxResidual = err
      }
    }
  }

  return {
    matrix: inv,
    gamma,
    dimension: n,
    maxResidual,
    expectedOccupancy: (fromIndex: number, targetIndex: number): number => {
      if (fromIndex < 0 || fromIndex >= n || targetIndex < 0 || targetIndex >= n) {
        throw new Error(`State index out of bounds [0, ${n - 1}]: (${fromIndex}, ${targetIndex})`)
      }
      return inv[fromIndex]?.[targetIndex] ?? 0
    },
    valueUnderRewards: (rewards: readonly number[]): readonly number[] => {
      if (rewards.length !== n) {
        throw new Error(`Reward vector length must equal ${n}, received ${rewards.length}`)
      }
      const values = new Array<number>(n).fill(0)
      for (let i = 0; i < n; i += 1) {
        const mRow = inv[i]
        if (mRow === undefined) {
          continue
        }
        let sum = 0
        for (let j = 0; j < n; j += 1) {
          sum += (mRow[j] ?? 0) * (rewards[j] ?? 0)
        }
        values[i] = sum
      }
      return values
    },
  }
}

/** Allocates a fresh n x n zero-initialized Successor Representation table for TD learning. */
export function createZeroSuccessorMatrix(dimension: number): number[][] {
  if (!Number.isInteger(dimension) || dimension < 1) {
    throw new Error(`dimension must be a positive integer, received ${dimension}`)
  }
  return Array.from({ length: dimension }, () => new Array<number>(dimension).fill(0))
}

/**
 * Single-step incremental TD(0) update for the Successor Representation:
 *   delta_k = 1[k === fromState] + gamma * M[nextState][k] - M[fromState][k]
 *   M[fromState][k] <- M[fromState][k] + learningRate * delta_k
 *
 * Updates `matrix[fromState]` in place and returns exact TD error norms.
 */
export function updateSuccessorTD(
  matrix: number[][],
  fromState: number,
  nextState: number | null,
  gamma: number,
  learningRate: number,
): SuccessorTdStepResult {
  const n = matrix.length
  if (n === 0) {
    throw new Error('Successor matrix must be non-empty')
  }
  if (!Number.isInteger(fromState) || fromState < 0 || fromState >= n) {
    throw new Error(`fromState out of bounds [0, ${n - 1}]: ${fromState}`)
  }
  if (nextState !== null && (!Number.isInteger(nextState) || nextState < 0 || nextState >= n)) {
    throw new Error(`nextState out of bounds [0, ${n - 1}]: ${nextState}`)
  }
  if (!Number.isFinite(gamma) || gamma < 0 || gamma >= 1) {
    throw new Error(`gamma must lie in [0, 1), received ${gamma}`)
  }
  if (!Number.isFinite(learningRate) || learningRate <= 0 || learningRate > 1) {
    throw new Error(`learningRate must lie in (0, 1], received ${learningRate}`)
  }

  const fromRow = matrix[fromState]
  if (fromRow === undefined || fromRow.length !== n) {
    throw new Error(`Successor matrix row ${fromState} must have length ${n}`)
  }
  const nextRow = nextState !== null ? matrix[nextState] : undefined
  if (nextState !== null && (nextRow === undefined || nextRow.length !== n)) {
    throw new Error(`Successor matrix row ${nextState} must have length ${n}`)
  }

  // Snapshot nextRow when self-looping (nextState === fromState) so updates use pre-step values
  const bootstrappedRow = nextState === fromState && nextRow !== undefined ? [...nextRow] : nextRow

  let tdErrorLInf = 0
  let tdErrorSqSum = 0

  for (let k = 0; k < n; k += 1) {
    const oneHot = k === fromState ? 1 : 0
    const nextVal = bootstrappedRow !== undefined ? (bootstrappedRow[k] ?? 0) : 0
    const curVal = fromRow[k] ?? 0
    const delta = oneHot + gamma * nextVal - curVal
    fromRow[k] = curVal + learningRate * delta
    const absDelta = Math.abs(delta)
    if (absDelta > tdErrorLInf) {
      tdErrorLInf = absDelta
    }
    tdErrorSqSum += delta * delta
  }

  return {
    matrix,
    tdErrorLInf,
    tdErrorL2: Math.sqrt(tdErrorSqSum),
  }
}
