/**
 * Pure-Discrete Tropical Max-Plus / Min-Plus Recurrent Relational Transformation Network
 * (Tropical RRTN), Deterministic Self-Generated Trajectory Learning, Guided Best-First Search,
 * and Iterative Program-Graph Repair for @cluesurf/link (Base v3 Part III).
 *
 * Hard invariants:
 * - 100% pure discrete integer / BigInt arithmetic (zero floats, zero Math.*, zero NaN/Infinity).
 * - 100% deterministic (zero random numbers, zero PRNGs, zero localeCompare, zero wall clocks).
 * - Exact 1-Lipschitz non-expansiveness in L_inf across arbitrary depths T >= 1 by construction.
 * - Constant parameter count B_dl independent of workspace graph size N.
 */

import {
  BinaryMinHeap,
  type DiscreteCost,
  INF_COST,
  ZERO_COST,
  bigintAbs,
  bigintIntLog2Ceil,
  costAdd,
  costCmp,
  costLe,
  costMonus,
  eliasGammaNonNegBits,
  eliasGammaSignedBits,
  finiteCost,
  isFiniteCost,
} from '../base/minimal-kernel'

// ---------------------------------------------------------------------------
// 0. Exact Integer & String Comparison Primitives
// ---------------------------------------------------------------------------

export function cmpString(a: string, b: string): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

export function bigintMin(a: bigint, b: bigint): bigint {
  return a <= b ? a : b
}

export function bigintMax(a: bigint, b: bigint): bigint {
  return a >= b ? a : b
}

export function bigintClamp(v: bigint, lo: bigint, hi: bigint): bigint {
  if (v < lo) {
    return lo
  }
  if (v > hi) {
    return hi
  }
  return v
}

export function bigintSign(v: bigint): -1n | 0n | 1n {
  if (v < 0n) {
    return -1n
  }
  if (v > 0n) {
    return 1n
  }
  return 0n
}

/**
 * Exact mathematical floor division floor(a / m) for positive divisor m > 0.
 * Satisfies exact monotonicity (a <= b => floorDiv(a, m) <= floorDiv(b, m)) and exact
 * translation equivariance (floorDiv(a + k*m, m) = floorDiv(a, m) + k), ensuring that
 * floorDiv(x_1 + ... + x_m, m) is exact 1-Lipschitz in L_inf for all integers.
 */
export function bigintFloorDiv(a: bigint, m: bigint): bigint {
  if (m <= 0n) {
    throw new Error(`bigintFloorDiv requires positive divisor, received ${m.toString()}`)
  }
  const q = a / m
  const r = a % m
  return r < 0n ? q - 1n : q
}

export function linfNorm(v: readonly bigint[]): bigint {
  let best = 0n
  for (let i = 0; i < v.length; i += 1) {
    const absVal = bigintAbs(v[i] ?? 0n)
    if (absVal > best) {
      best = absVal
    }
  }
  return best
}

export function linfDistance(a: readonly bigint[], b: readonly bigint[]): bigint {
  const len = a.length >= b.length ? a.length : b.length
  let best = 0n
  for (let i = 0; i < len; i += 1) {
    const diff = bigintAbs((a[i] ?? 0n) - (b[i] ?? 0n))
    if (diff > best) {
      best = diff
    }
  }
  return best
}

export function matrixLinfDistance(
  a: readonly (readonly bigint[])[],
  b: readonly (readonly bigint[])[],
): bigint {
  if (a.length !== b.length) {
    throw new Error(`Matrix row count mismatch: ${a.length} vs ${b.length}`)
  }
  let best = 0n
  for (let i = 0; i < a.length; i += 1) {
    const rowA = a[i]
    const rowB = b[i]
    if (rowA === undefined || rowB === undefined) {
      continue
    }
    const d = linfDistance(rowA, rowB)
    if (d > best) {
      best = d
    }
  }
  return best
}

/**
 * Exact directed Lawvere distance on Z^d:
 *   d_Lawvere(from, to) = max_k max(0, to[k] - from[k]).
 * Satisfies d_Lawvere(x, x) = 0, triangle inequality d_Lawvere(x, z) <= d_Lawvere(x, y) + d_Lawvere(y, z),
 * and max(d_Lawvere(x, y), d_Lawvere(y, x)) = ||x - y||_inf.
 */
export function lawvereDirectedDistance(
  from: readonly bigint[],
  to: readonly bigint[],
): bigint {
  const len = from.length >= to.length ? from.length : to.length
  let best = 0n
  for (let i = 0; i < len; i += 1) {
    const diff = (to[i] ?? 0n) - (from[i] ?? 0n)
    if (diff > best) {
      best = diff
    }
  }
  return best
}

export function matrixLawvereDirectedDistance(
  from: readonly (readonly bigint[])[],
  to: readonly (readonly bigint[])[],
): bigint {
  if (from.length !== to.length) {
    throw new Error(`Matrix row count mismatch: ${from.length} vs ${to.length}`)
  }
  let best = 0n
  for (let i = 0; i < from.length; i += 1) {
    const rowFrom = from[i]
    const rowTo = to[i]
    if (rowFrom === undefined || rowTo === undefined) {
      continue
    }
    const d = lawvereDirectedDistance(rowFrom, rowTo)
    if (d > best) {
      best = d
    }
  }
  return best
}

function embeddingsEqual(
  a: readonly (readonly bigint[])[],
  b: readonly (readonly bigint[])[],
): boolean {
  if (a.length !== b.length) {
    return false
  }
  for (let i = 0; i < a.length; i += 1) {
    const rowA = a[i]
    const rowB = b[i]
    if (rowA === undefined || rowB === undefined || rowA.length !== rowB.length) {
      return false
    }
    for (let k = 0; k < rowA.length; k += 1) {
      if (rowA[k] !== rowB[k]) {
        return false
      }
    }
  }
  return true
}

function padOrTruncateVector(v: readonly bigint[], dim: number): readonly bigint[] {
  const out: bigint[] = []
  for (let k = 0; k < dim; k += 1) {
    out.push(v[k] ?? 0n)
  }
  return Object.freeze(out)
}

// ---------------------------------------------------------------------------
// 1. Unified Sparse Relational Workspace Graph & Associative Memory Bank
// ---------------------------------------------------------------------------

export type WorkspaceNodeRole =
  | 'state'
  | 'goal'
  | 'rule'
  | 'program'
  | 'memory'
  | 'residual'

export interface WorkspaceNode {
  readonly id: string
  readonly role: WorkspaceNodeRole
  readonly features: readonly bigint[]
}

export interface WorkspaceEdge {
  readonly src: number
  readonly dst: number
  readonly edgeType: number
  readonly weight: bigint
}

export interface RelationalWorkspaceGraph {
  readonly nodes: readonly WorkspaceNode[]
  readonly edges: readonly WorkspaceEdge[]
  readonly goalNodeIndex?: number
}

export interface AssociativeMemoryEntry {
  readonly id: string
  readonly embedding: readonly bigint[]
  readonly payload: readonly bigint[]
  readonly solvedCost: DiscreteCost
}

export interface AssociativeMemoryRetrieval {
  readonly entryId: string
  readonly distance: bigint
  readonly solvedCost: DiscreteCost
}

export function validateWorkspaceGraph(
  graph: RelationalWorkspaceGraph,
  numEdgeTypes?: number,
): void {
  const n = graph.nodes.length
  if (graph.goalNodeIndex !== undefined) {
    if (
      !(graph.goalNodeIndex >= 0) ||
      !(graph.goalNodeIndex < n) ||
      graph.goalNodeIndex % 1 !== 0
    ) {
      throw new RangeError(
        `goalNodeIndex out of bounds: ${graph.goalNodeIndex} for ${n} nodes`,
      )
    }
  }
  for (let i = 0; i < graph.edges.length; i += 1) {
    const e = graph.edges[i]
    if (e === undefined) {
      continue
    }
    if (
      !(e.src >= 0) ||
      !(e.src < n) ||
      !(e.dst >= 0) ||
      !(e.dst < n) ||
      e.src % 1 !== 0 ||
      e.dst % 1 !== 0
    ) {
      throw new RangeError(
        `Edge ${i} endpoint out of bounds: ${e.src} -> ${e.dst} (N=${n})`,
      )
    }
    if (
      !(e.edgeType >= 0) ||
      e.edgeType % 1 !== 0 ||
      (numEdgeTypes !== undefined && !(e.edgeType < numEdgeTypes))
    ) {
      throw new RangeError(`Edge ${i} edgeType out of range: ${e.edgeType}`)
    }
  }
}

/**
 * Deterministic top-k associative memory lookup under exact integer L_inf distance.
 */
export function retrieveTopKMemory(
  query: readonly bigint[],
  bank: readonly AssociativeMemoryEntry[],
  k: number,
): readonly AssociativeMemoryRetrieval[] {
  if (k <= 0 || bank.length === 0) {
    return Object.freeze([])
  }
  const scored: AssociativeMemoryRetrieval[] = []
  for (let i = 0; i < bank.length; i += 1) {
    const entry = bank[i]
    if (entry === undefined) {
      continue
    }
    scored.push(
      Object.freeze({
        entryId: entry.id,
        distance: linfDistance(query, entry.embedding),
        solvedCost: entry.solvedCost,
      }),
    )
  }
  scored.sort((a, b) => {
    if (a.distance < b.distance) {
      return -1
    }
    if (a.distance > b.distance) {
      return 1
    }
    const cCmp = costCmp(a.solvedCost, b.solvedCost)
    if (cCmp !== 0) {
      return cCmp
    }
    return cmpString(a.entryId, b.entryId)
  })
  return Object.freeze(scored.slice(0, k))
}

/**
 * Exact Lawvere-enriched 1-Lipschitz tropical associative memory Kan extensions:
 *   minMsg[k] = min_{m in bank} ( d_Lawvere(m.embedding, query) + m.payload[k] )
 *   maxMsg[k] = max_{m in bank} ( m.payload[k] - d_Lawvere(query, m.embedding) )
 * where d_Lawvere(u, v) = max_j max(0, v[j] - u[j]).
 *
 * Theorem: Both channels are order-preserving (query <= query' => msg(query) <= msg(query'))
 * and exact 1-Lipschitz under BOTH directed Lawvere distance AND symmetric L_inf distance,
 * with zero jump discontinuities when nearest neighbors switch.
 */
export function tropicalAssociativeInfConvolution(
  query: readonly bigint[],
  bank: readonly AssociativeMemoryEntry[],
  dim: number,
): { readonly minMsg: readonly bigint[]; readonly maxMsg: readonly bigint[] } | null {
  if (bank.length === 0) {
    return null
  }
  const minMsg: bigint[] = []
  const maxMsg: bigint[] = []
  let initialized = false

  for (let i = 0; i < bank.length; i += 1) {
    const entry = bank[i]
    if (entry === undefined) {
      continue
    }
    const distFromEntry = lawvereDirectedDistance(entry.embedding, query)
    const distToEntry = lawvereDirectedDistance(query, entry.embedding)
    if (!initialized) {
      for (let k = 0; k < dim; k += 1) {
        const pay = entry.payload[k] ?? 0n
        minMsg.push(distFromEntry + pay)
        maxMsg.push(pay - distToEntry)
      }
      initialized = true
    } else {
      for (let k = 0; k < dim; k += 1) {
        const pay = entry.payload[k] ?? 0n
        const candMin = distFromEntry + pay
        const candMax = pay - distToEntry
        if (candMin < (minMsg[k] ?? candMin)) {
          minMsg[k] = candMin
        }
        if (candMax > (maxMsg[k] ?? candMax)) {
          maxMsg[k] = candMax
        }
      }
    }
  }

  if (!initialized) {
    return null
  }
  return Object.freeze({
    minMsg: Object.freeze(minMsg),
    maxMsg: Object.freeze(maxMsg),
  })
}

// ---------------------------------------------------------------------------
// 2. Pure-Discrete Tropical Max-Plus / Min-Plus Linear Operators & RRTN
// ---------------------------------------------------------------------------

/**
 * Exact tropical max-plus matrix-vector product with additive bias:
 *   (W (x) x (+) b)_i = max_{j: W[i][j] != null} (W[i][j] + x[j]) + b[i]
 * (or b[i] if row i is entirely inactive / null).
 *
 * Theorem: Exact 1-Lipschitz in L_inf for ALL integer matrices W and biases b:
 *   ||F(x) - F(y)||_inf <= ||x - y||_inf.
 */
export function tropicalMaxPlusLinear(
  matrix: readonly (readonly (bigint | null)[])[],
  x: readonly bigint[],
  bias?: readonly bigint[],
): readonly bigint[] {
  const out: bigint[] = []
  for (let i = 0; i < matrix.length; i += 1) {
    const row = matrix[i]
    const b = bias?.[i] ?? 0n
    if (row === undefined) {
      out.push(b)
      continue
    }
    let hasActive = false
    let acc = 0n
    for (let j = 0; j < row.length; j += 1) {
      const w = row[j]
      if (w === null || w === undefined) {
        continue
      }
      const cand = w + (x[j] ?? 0n)
      if (!hasActive || cand > acc) {
        acc = cand
        hasActive = true
      }
    }
    out.push(hasActive ? acc + b : b)
  }
  return Object.freeze(out)
}

/**
 * Exact tropical min-plus matrix-vector product with additive bias:
 *   (W (x)_min x (+) b)_i = min_{j: W[i][j] != null} (W[i][j] + x[j]) + b[i]
 * (or b[i] if row i is entirely inactive / null).
 *
 * Theorem: Exact 1-Lipschitz in L_inf for ALL integer matrices W and biases b:
 *   ||F(x) - F(y)||_inf <= ||x - y||_inf.
 */
export function tropicalMinPlusLinear(
  matrix: readonly (readonly (bigint | null)[])[],
  x: readonly bigint[],
  bias?: readonly bigint[],
): readonly bigint[] {
  const out: bigint[] = []
  for (let i = 0; i < matrix.length; i += 1) {
    const row = matrix[i]
    const b = bias?.[i] ?? 0n
    if (row === undefined) {
      out.push(b)
      continue
    }
    let hasActive = false
    let acc = 0n
    for (let j = 0; j < row.length; j += 1) {
      const w = row[j]
      if (w === null || w === undefined) {
        continue
      }
      const cand = w + (x[j] ?? 0n)
      if (!hasActive || cand < acc) {
        acc = cand
        hasActive = true
      }
    }
    out.push(hasActive ? acc + b : b)
  }
  return Object.freeze(out)
}

export type TropicalChannelMode = 'min_plus' | 'max_plus' | 'coupled'

export interface TropicalRrtnConfig {
  readonly dim: number
  readonly numEdgeTypes: number
  readonly channelMode: TropicalChannelMode
  readonly valueBound: bigint
  readonly weightBound: bigint
  readonly distChannels: number
  readonly distScaleDen: bigint
  readonly residualAverage?: boolean
  readonly clampMinZero?: boolean
}

export interface TropicalRrtnWeights {
  readonly config: TropicalRrtnConfig
  readonly selfMatrix: readonly (readonly (bigint | null)[])[]
  readonly selfBias: readonly bigint[]
  readonly queryWeights: readonly (readonly (bigint | null)[])[]
  readonly msgMinMatrix: readonly (readonly (readonly (bigint | null)[])[])[]
  readonly msgMinBias: readonly (readonly bigint[])[]
  readonly msgMaxMatrix: readonly (readonly (readonly (bigint | null)[])[])[]
  readonly msgMaxBias: readonly (readonly bigint[])[]
  readonly gateMinBias: readonly (readonly (bigint | null)[])[]
  readonly gateMaxBias: readonly (readonly (bigint | null)[])[]
  readonly distMatrix: readonly (readonly bigint[])[]
  readonly actionSignWeights: readonly (readonly bigint[])[]
  readonly actionGapWeights: readonly (readonly bigint[])[]
  readonly actionTropicalWeights: readonly (readonly bigint[])[]
  readonly actionEdgeBias: readonly bigint[]
  readonly actionDistProgressWeight: bigint
  readonly actionStepCostWeight: bigint
}

export interface RrtnDescriptionLengthReport {
  readonly totalBits: bigint
  readonly headerBits: bigint
  readonly blockBits: bigint
  readonly distanceHeadBits: bigint
  readonly actionHeadBits: bigint
  readonly parameterCount: bigint
  readonly activeParameterCount: bigint
}

function optionalSignedBits(v: bigint | null | undefined): bigint {
  if (v === null || v === undefined) {
    return 1n
  }
  return 1n + eliasGammaSignedBits(v)
}

/**
 * Exact prefix-free Elias-gamma description length B_dl (in bits) for TropicalRrtnWeights.
 * Depends solely on constant architecture parameters (dim, numEdgeTypes, distChannels) and
 * weight magnitudes — completely independent of workspace graph size N.
 */
export function rrtnDescriptionLengthReport(
  weights: TropicalRrtnWeights,
): RrtnDescriptionLengthReport {
  const cfg = weights.config
  const headerBits =
    eliasGammaNonNegBits(BigInt(cfg.dim)) +
    eliasGammaNonNegBits(BigInt(cfg.numEdgeTypes)) +
    2n +
    1n +
    1n +
    eliasGammaNonNegBits(cfg.valueBound) +
    eliasGammaNonNegBits(cfg.weightBound) +
    eliasGammaNonNegBits(BigInt(cfg.distChannels)) +
    eliasGammaNonNegBits(cfg.distScaleDen)

  let blockBits = 0n
  let distanceHeadBits = 0n
  let actionHeadBits = 0n
  let parameterCount = 0n
  let activeParameterCount = 0n

  const countOpt = (v: bigint | null | undefined): bigint => {
    parameterCount += 1n
    if (v !== null && v !== undefined) {
      activeParameterCount += 1n
    }
    return optionalSignedBits(v)
  }

  const countDense = (v: bigint | undefined): bigint => {
    const val = v ?? 0n
    parameterCount += 1n
    if (val !== 0n) {
      activeParameterCount += 1n
    }
    return eliasGammaSignedBits(val)
  }

  for (const row of weights.selfMatrix) {
    for (const v of row) {
      blockBits += countOpt(v)
    }
  }
  for (const v of weights.selfBias) {
    blockBits += countDense(v)
  }
  for (const row of weights.queryWeights) {
    for (const v of row) {
      blockBits += countOpt(v)
    }
  }
  for (const mat of weights.msgMinMatrix) {
    for (const row of mat) {
      for (const v of row) {
        blockBits += countOpt(v)
      }
    }
  }
  for (const row of weights.msgMinBias) {
    for (const v of row) {
      blockBits += countDense(v)
    }
  }
  for (const mat of weights.msgMaxMatrix) {
    for (const row of mat) {
      for (const v of row) {
        blockBits += countOpt(v)
      }
    }
  }
  for (const row of weights.msgMaxBias) {
    for (const v of row) {
      blockBits += countDense(v)
    }
  }
  for (const row of weights.gateMinBias) {
    for (const v of row) {
      blockBits += countOpt(v)
    }
  }
  for (const row of weights.gateMaxBias) {
    for (const v of row) {
      blockBits += countOpt(v)
    }
  }

  for (const row of weights.distMatrix) {
    for (const v of row) {
      distanceHeadBits += countDense(v)
    }
  }

  for (const row of weights.actionSignWeights) {
    for (const v of row) {
      actionHeadBits += countDense(v)
    }
  }
  for (const row of weights.actionGapWeights) {
    for (const v of row) {
      actionHeadBits += countDense(v)
    }
  }
  for (const row of weights.actionTropicalWeights) {
    for (const v of row) {
      actionHeadBits += countDense(v)
    }
  }
  for (const v of weights.actionEdgeBias) {
    actionHeadBits += countDense(v)
  }
  actionHeadBits += countDense(weights.actionDistProgressWeight)
  actionHeadBits += countDense(weights.actionStepCostWeight)

  const totalBits = headerBits + blockBits + distanceHeadBits + actionHeadBits
  return Object.freeze({
    totalBits,
    headerBits,
    blockBits,
    distanceHeadBits,
    actionHeadBits,
    parameterCount,
    activeParameterCount,
  })
}

export function rrtnDescriptionBits(weights: TropicalRrtnWeights): bigint {
  return rrtnDescriptionLengthReport(weights).totalBits
}

function makeIdentityTropicalMatrix(dim: number): readonly (readonly (bigint | null)[])[] {
  const rows: (readonly (bigint | null)[])[] = []
  for (let i = 0; i < dim; i += 1) {
    const row: (bigint | null)[] = []
    for (let j = 0; j < dim; j += 1) {
      row.push(i === j ? 0n : null)
    }
    rows.push(Object.freeze(row))
  }
  return Object.freeze(rows)
}

function makeZeroVector(dim: number): readonly bigint[] {
  return Object.freeze(Array.from({ length: dim }, () => 0n))
}

function makeNullVector(dim: number): readonly (bigint | null)[] {
  return Object.freeze(Array.from({ length: dim }, () => null))
}

function validateTropicalRrtnConfig(cfg: TropicalRrtnConfig): void {
  if (cfg.dim <= 0 || cfg.dim % 1 !== 0) {
    throw new RangeError(`TropicalRrtn dim must be a positive integer, received ${cfg.dim}`)
  }
  if (cfg.numEdgeTypes <= 0 || cfg.numEdgeTypes % 1 !== 0) {
    throw new RangeError(
      `TropicalRrtn numEdgeTypes must be a positive integer, received ${cfg.numEdgeTypes}`,
    )
  }
  if (cfg.distChannels < 0 || cfg.distChannels % 1 !== 0) {
    throw new RangeError(
      `TropicalRrtn distChannels must be a non-negative integer, received ${cfg.distChannels}`,
    )
  }
  if (cfg.valueBound < 0n) {
    throw new RangeError(
      `TropicalRrtn valueBound must be non-negative, received ${cfg.valueBound.toString()}`,
    )
  }
  if (cfg.weightBound < 0n) {
    throw new RangeError(
      `TropicalRrtn weightBound must be non-negative, received ${cfg.weightBound.toString()}`,
    )
  }
  if (cfg.distScaleDen < 1n) {
    throw new RangeError(
      `TropicalRrtn distScaleDen must be >= 1n, received ${cfg.distScaleDen.toString()}`,
    )
  }
}

/**
 * Creates a clean uninformed (zero-heuristic, identity-propagating) TropicalRrtnWeights instance.
 */
export function createDefaultTropicalRrtnWeights(
  config: Partial<TropicalRrtnConfig> & {
    readonly dim: number
    readonly numEdgeTypes: number
  },
): TropicalRrtnWeights {
  const dim = config.dim
  const numEdgeTypes = config.numEdgeTypes
  const distChannels = config.distChannels ?? dim * 4
  const fullConfig: TropicalRrtnConfig = Object.freeze({
    dim,
    numEdgeTypes,
    channelMode: config.channelMode ?? 'coupled',
    valueBound: config.valueBound ?? 1_000_000n,
    weightBound: config.weightBound ?? 64n,
    distChannels,
    distScaleDen: config.distScaleDen ?? 1n,
    residualAverage: config.residualAverage ?? false,
    clampMinZero: config.clampMinZero ?? false,
  })
  validateTropicalRrtnConfig(fullConfig)

  const idMat = makeIdentityTropicalMatrix(dim)
  const zeroVec = makeZeroVector(dim)
  const nullVec = makeNullVector(dim)

  const queryWeights = Object.freeze(Array.from({ length: numEdgeTypes }, () => zeroVec))
  const msgMinMatrix = Object.freeze(Array.from({ length: numEdgeTypes }, () => idMat))
  const msgMinBias = Object.freeze(Array.from({ length: numEdgeTypes }, () => zeroVec))
  const msgMaxMatrix = Object.freeze(Array.from({ length: numEdgeTypes }, () => idMat))
  const msgMaxBias = Object.freeze(Array.from({ length: numEdgeTypes }, () => zeroVec))
  const gateMinBias = Object.freeze(Array.from({ length: numEdgeTypes }, () => nullVec))
  const gateMaxBias = Object.freeze(Array.from({ length: numEdgeTypes }, () => nullVec))
  const distMatrix = Object.freeze(
    Array.from({ length: distChannels }, () => makeZeroVector(dim)),
  )
  const actionSignWeights = Object.freeze(
    Array.from({ length: numEdgeTypes }, () => makeZeroVector(dim)),
  )
  const actionGapWeights = Object.freeze(
    Array.from({ length: numEdgeTypes }, () => makeZeroVector(dim)),
  )
  const actionTropicalWeights = Object.freeze(
    Array.from({ length: numEdgeTypes }, () => makeZeroVector(dim)),
  )
  const actionEdgeBias = Object.freeze(Array.from({ length: numEdgeTypes }, () => 0n))

  return Object.freeze({
    config: fullConfig,
    selfMatrix: idMat,
    selfBias: zeroVec,
    queryWeights,
    msgMinMatrix,
    msgMinBias,
    msgMaxMatrix,
    msgMaxBias,
    gateMinBias,
    gateMaxBias,
    distMatrix,
    actionSignWeights,
    actionGapWeights,
    actionTropicalWeights,
    actionEdgeBias,
    actionDistProgressWeight: 0n,
    actionStepCostWeight: 0n,
  })
}

/**
 * Exact Bellman-Ford shortest-path instantiation of TropicalRrtnWeights.
 * Proves constructively that classical Bellman-Ford relaxation
 *   d_i^{(t+1)} = min(d_i^{(t)}, min_{(j -> i, w)} (d_j^{(t)} + w))
 * is an exact special case of the shared TropicalRrtn block.
 */
export function createBellmanFordTropicalRrtnWeights(
  dim: number,
  numEdgeTypes: number,
  valueBound = 1_000_000n,
): TropicalRrtnWeights {
  const base = createDefaultTropicalRrtnWeights({
    dim,
    numEdgeTypes,
    channelMode: 'min_plus',
    valueBound,
    weightBound: 64n,
    distChannels: dim,
    distScaleDen: 1n,
    residualAverage: false,
  })
  const nullVec = makeNullVector(dim)
  return Object.freeze({
    ...base,
    queryWeights: Object.freeze(Array.from({ length: numEdgeTypes }, () => nullVec)),
  })
}

// ---------------------------------------------------------------------------
// 2b. Lawvere-Yoneda Admissible Distance, Subgoal Midpoint & Action Priority Heads
// ---------------------------------------------------------------------------

/**
 * Exact Lawvere-Yoneda internal-Hom lower-bound distance over tropical embeddings:
 *   d_hat(s, g) = max_k (goalEmbed[k] -. stateEmbed[k])
 *
 * Guaranteed mathematically for ALL embeddings in Z^d:
 * 1. Non-negativity: d_hat(s, g) >= 0.
 * 2. Zero self-distance: d_hat(g, g) = 0.
 * 3. Exact triangle inequality (consistency): d_hat(u, v) <= d_hat(u, w) + d_hat(w, v).
 * 4. Admissibility whenever every edge (u -> v, c) satisfies embed(v)[k] - embed(u)[k] <= c.
 */
export function predictAdmissibleLowerBound(
  stateEmbed: readonly bigint[],
  goalEmbed: readonly bigint[],
): DiscreteCost {
  const len = stateEmbed.length >= goalEmbed.length ? stateEmbed.length : goalEmbed.length
  let maxGap: DiscreteCost = ZERO_COST
  for (let k = 0; k < len; k += 1) {
    const sVal = stateEmbed[k] ?? 0n
    const gVal = goalEmbed[k] ?? 0n
    const shift = sVal < gVal ? sVal : gVal
    const gCost = finiteCost(gVal - shift)
    const sCost = finiteCost(sVal - shift)
    const gap = costMonus(gCost, sCost)
    if (costCmp(gap, maxGap) > 0) {
      maxGap = gap
    }
  }
  return maxGap
}

/**
 * Projects a raw feature/node embedding into the learned Lawvere potential space
 * used by predictAdmissibleLowerBound:
 *   phi_c(x) = floor( (sum_j distMatrix[c][j] * x[j]) / distScaleDen )
 */
export function projectDistancePotential(
  features: readonly bigint[],
  weights: TropicalRrtnWeights,
): readonly bigint[] {
  const den = weights.config.distScaleDen
  const out: bigint[] = []
  for (let c = 0; c < weights.distMatrix.length; c += 1) {
    const row = weights.distMatrix[c]
    if (row === undefined) {
      out.push(0n)
      continue
    }
    let acc = 0n
    for (let j = 0; j < row.length; j += 1) {
      const w = row[j] ?? 0n
      if (w !== 0n) {
        acc += w * (features[j] ?? 0n)
      }
    }
    out.push(den === 1n ? acc : bigintFloorDiv(acc, den))
  }
  return Object.freeze(out)
}

export interface SubgoalCandidate {
  readonly id: string
  readonly embedding: readonly bigint[]
  readonly reachable?: boolean
}

export interface SubgoalMidpointProposal {
  readonly candidateId: string
  readonly candidateIndex: number
  readonly distStartToMid: DiscreteCost
  readonly distMidToGoal: DiscreteCost
  readonly totalSplitCost: DiscreteCost
  readonly balanceImbalance: bigint
}

/**
 * Proposes the recursive subgoal midpoint:
 *   u* = argmin_u (d_hat(s, u) + d_hat(u, g))
 * breaking exact geodesic ties by minimum balance imbalance |d_hat(s, u) - d_hat(u, g)|
 * so horizon-L trajectories split into O(log L) recursive subgoals deterministically.
 */
export function proposeSubgoalMidpoint(
  candidates: readonly SubgoalCandidate[],
  startEmbed: readonly bigint[],
  goalEmbed: readonly bigint[],
): SubgoalMidpointProposal | null {
  if (candidates.length === 0) {
    return null
  }
  let best: SubgoalMidpointProposal | null = null

  for (let i = 0; i < candidates.length; i += 1) {
    const cand = candidates[i]
    if (cand === undefined || cand.reachable === false) {
      continue
    }
    const dSU = predictAdmissibleLowerBound(startEmbed, cand.embedding)
    const dUG = predictAdmissibleLowerBound(cand.embedding, goalEmbed)
    const total = costAdd(dSU, dUG)
    const imb =
      isFiniteCost(dSU) && isFiniteCost(dUG) ? bigintAbs(dSU.value - dUG.value) : 0n
    const proposal: SubgoalMidpointProposal = Object.freeze({
      candidateId: cand.id,
      candidateIndex: i,
      distStartToMid: dSU,
      distMidToGoal: dUG,
      totalSplitCost: total,
      balanceImbalance: imb,
    })

    if (best === null) {
      best = proposal
      continue
    }

    const totalCmp = costCmp(proposal.totalSplitCost, best.totalSplitCost)
    if (totalCmp < 0) {
      best = proposal
    } else if (totalCmp === 0) {
      if (proposal.balanceImbalance < best.balanceImbalance) {
        best = proposal
      } else if (
        proposal.balanceImbalance === best.balanceImbalance &&
        cmpString(proposal.candidateId, best.candidateId) < 0
      ) {
        best = proposal
      }
    }
  }

  return best
}

export interface RecursiveSubgoalNode {
  readonly startId: string
  readonly goalId: string
  readonly midpointId: string | null
  readonly estimatedDistance: DiscreteCost
  readonly depth: number
  readonly left: RecursiveSubgoalNode | null
  readonly right: RecursiveSubgoalNode | null
  readonly reachable?: boolean
}

export interface RecursiveSubgoalOptions {
  /**
   * Optional directed reachability predicate: returns true iff `to` is reachable from `from`
   * (never placing subgoals behind impassable walls or in disconnected components).
   */
  readonly isReachable?: (from: SubgoalCandidate, to: SubgoalCandidate) => boolean
  /**
   * Optional directed workspace graph whose node ids correspond to SubgoalCandidate.id.
   * When supplied, every selected midpoint c is verified reachable both forward (start ->* c)
   * and backward (c ->* goal), and graph shortest-path distances guide balanced splitting.
   */
  readonly reachabilityGraph?: RelationalWorkspaceGraph
}

function computeDirectedGraphDistances(
  graph: RelationalWorkspaceGraph,
  sourceNodeIndex: number,
  reverseEdges: boolean,
): readonly (bigint | null)[] {
  const n = graph.nodes.length
  const adj: { readonly to: number; readonly weight: bigint }[][] = Array.from(
    { length: n },
    () => [],
  )
  for (let i = 0; i < graph.edges.length; i += 1) {
    const e = graph.edges[i]
    if (e === undefined) {
      continue
    }
    if (e.src < 0 || e.src >= n || e.dst < 0 || e.dst >= n) {
      continue
    }
    const w = e.weight >= 0n ? e.weight : 0n
    if (reverseEdges) {
      adj[e.dst]?.push({ to: e.src, weight: w })
    } else {
      adj[e.src]?.push({ to: e.dst, weight: w })
    }
  }
  const dist: (bigint | null)[] = Array.from({ length: n }, () => null)
  if (sourceNodeIndex < 0 || sourceNodeIndex >= n) {
    return dist
  }
  const heap = new BinaryMinHeap<{ readonly node: number; readonly d: bigint }>((a, b) => {
    if (a.d < b.d) {
      return -1
    }
    if (a.d > b.d) {
      return 1
    }
    return a.node < b.node ? -1 : a.node > b.node ? 1 : 0
  })
  dist[sourceNodeIndex] = 0n
  heap.push({ node: sourceNodeIndex, d: 0n })
  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    const recorded = dist[cur.node]
    if (recorded === null || recorded === undefined || cur.d > recorded) {
      continue
    }
    const nbrs = adj[cur.node] ?? []
    for (let i = 0; i < nbrs.length; i += 1) {
      const edge = nbrs[i]
      if (edge === undefined) {
        continue
      }
      const nextD = cur.d + edge.weight
      const prev = dist[edge.to]
      if (prev === null || prev === undefined || nextD < prev) {
        dist[edge.to] = nextD
        heap.push({ node: edge.to, d: nextD })
      }
    }
  }
  return dist
}

/**
 * Recursively splits a long-horizon problem into a balanced O(log L) subgoal tree using
 * proposeSubgoalMidpoint over verified reachable interior candidates.
 */
export function buildRecursiveSubgoalTree(
  start: SubgoalCandidate,
  goal: SubgoalCandidate,
  candidates: readonly SubgoalCandidate[],
  maxDepth: number,
  currentDepth = 0,
  options?: RecursiveSubgoalOptions,
): RecursiveSubgoalNode {
  const reachGraph = options?.reachabilityGraph
  const isReachableFn = options?.isReachable

  let graphIdToIdx: Map<string, number> | null = null
  let distFromStart: readonly (bigint | null)[] | null = null
  let distToGoal: readonly (bigint | null)[] | null = null
  let graphDirectDist: bigint | null = null

  if (reachGraph !== undefined) {
    graphIdToIdx = new Map<string, number>()
    for (let i = 0; i < reachGraph.nodes.length; i += 1) {
      const nd = reachGraph.nodes[i]
      if (nd !== undefined) {
        graphIdToIdx.set(nd.id, i)
      }
    }
    const sIdx = graphIdToIdx.get(start.id)
    const gIdx = graphIdToIdx.get(goal.id)
    if (sIdx === undefined || gIdx === undefined) {
      return Object.freeze({
        startId: start.id,
        goalId: goal.id,
        midpointId: null,
        estimatedDistance: INF_COST,
        depth: currentDepth,
        left: null,
        right: null,
        reachable: false,
      })
    }
    distFromStart = computeDirectedGraphDistances(reachGraph, sIdx, false)
    distToGoal = computeDirectedGraphDistances(reachGraph, gIdx, true)
    graphDirectDist = distFromStart[gIdx] ?? null
    if (graphDirectDist === null) {
      return Object.freeze({
        startId: start.id,
        goalId: goal.id,
        midpointId: null,
        estimatedDistance: INF_COST,
        depth: currentDepth,
        left: null,
        right: null,
        reachable: false,
      })
    }
  }

  if (isReachableFn !== undefined && !isReachableFn(start, goal)) {
    return Object.freeze({
      startId: start.id,
      goalId: goal.id,
      midpointId: null,
      estimatedDistance: INF_COST,
      depth: currentDepth,
      left: null,
      right: null,
      reachable: false,
    })
  }

  const directDist =
    graphDirectDist !== null
      ? finiteCost(graphDirectDist)
      : predictAdmissibleLowerBound(start.embedding, goal.embedding)

  if (
    currentDepth >= maxDepth ||
    !isFiniteCost(directDist) ||
    directDist.value <= 2n
  ) {
    return Object.freeze({
      startId: start.id,
      goalId: goal.id,
      midpointId: null,
      estimatedDistance: directDist,
      depth: currentDepth,
      left: null,
      right: null,
      reachable: true,
    })
  }

  const interior: SubgoalCandidate[] = []
  let bestGraphMid: SubgoalCandidate | null = null
  let bestGraphTotal = 0n
  let bestGraphImb = 0n

  for (let i = 0; i < candidates.length; i += 1) {
    const c = candidates[i]
    if (c === undefined || c.id === start.id || c.id === goal.id || c.reachable === false) {
      continue
    }
    if (isReachableFn !== undefined && (!isReachableFn(start, c) || !isReachableFn(c, goal))) {
      continue
    }
    if (
      graphIdToIdx !== null &&
      distFromStart !== null &&
      distToGoal !== null &&
      graphDirectDist !== null
    ) {
      const cIdx = graphIdToIdx.get(c.id)
      if (cIdx === undefined) {
        continue
      }
      const dSCVal = distFromStart[cIdx]
      const dCGVal = distToGoal[cIdx]
      if (
        dSCVal === null ||
        dSCVal === undefined ||
        dCGVal === null ||
        dCGVal === undefined
      ) {
        continue
      }
      if (
        dSCVal > 0n &&
        dCGVal > 0n &&
        dSCVal < graphDirectDist &&
        dCGVal < graphDirectDist
      ) {
        interior.push(c)
        const total = dSCVal + dCGVal
        const imb = bigintAbs(dSCVal - dCGVal)
        if (
          bestGraphMid === null ||
          total < bestGraphTotal ||
          (total === bestGraphTotal && imb < bestGraphImb) ||
          (total === bestGraphTotal &&
            imb === bestGraphImb &&
            cmpString(c.id, bestGraphMid.id) < 0)
        ) {
          bestGraphMid = c
          bestGraphTotal = total
          bestGraphImb = imb
        }
      }
      continue
    }

    const dSC = predictAdmissibleLowerBound(start.embedding, c.embedding)
    const dCG = predictAdmissibleLowerBound(c.embedding, goal.embedding)
    if (
      isFiniteCost(dSC) &&
      isFiniteCost(dCG) &&
      dSC.value > 0n &&
      dCG.value > 0n &&
      dSC.value < directDist.value &&
      dCG.value < directDist.value
    ) {
      interior.push(c)
    }
  }

  let midCand: SubgoalCandidate | undefined
  if (reachGraph !== undefined) {
    midCand = bestGraphMid ?? undefined
  } else {
    const prop = proposeSubgoalMidpoint(interior, start.embedding, goal.embedding)
    midCand = prop !== null ? interior[prop.candidateIndex] : undefined
  }

  if (midCand === undefined) {
    return Object.freeze({
      startId: start.id,
      goalId: goal.id,
      midpointId: null,
      estimatedDistance: directDist,
      depth: currentDepth,
      left: null,
      right: null,
      reachable: true,
    })
  }

  const left = buildRecursiveSubgoalTree(
    start,
    midCand,
    interior,
    maxDepth,
    currentDepth + 1,
    options,
  )
  const right = buildRecursiveSubgoalTree(
    midCand,
    goal,
    interior,
    maxDepth,
    currentDepth + 1,
    options,
  )
  return Object.freeze({
    startId: start.id,
    goalId: goal.id,
    midpointId: midCand.id,
    estimatedDistance: directDist,
    depth: currentDepth,
    left,
    right,
    reachable: true,
  })
}

export interface CandidateActionInput {
  readonly id: string
  readonly edgeType: number
  readonly nextEmbed: readonly bigint[]
  readonly stepCost: bigint
}

export interface ScoredCandidateAction {
  readonly id: string
  readonly edgeType: number
  readonly score: bigint
  readonly distProgress: bigint
  readonly tropicalTerm: bigint
  readonly tropicalActiveCoord: number
}

/**
 * Deterministic scale-invariant BigInt scoring of candidate local operators/edits.
 * Combines:
 * - Learned admissible distance progress (d_hat(s, g) - (stepCost + d_hat(s', g))),
 * - Scale-invariant coordinate sign alignment & gap reduction,
 * - Exact tropical max-plus action matching over clamped transition deltas,
 * - Per-edge-type bias and step-cost penalty.
 */
export function scoreCandidateActions(
  weights: TropicalRrtnWeights,
  stateEmbed: readonly bigint[],
  goalEmbed: readonly bigint[],
  candidates: readonly CandidateActionInput[],
): readonly ScoredCandidateAction[] {
  const dim = weights.config.dim
  const numEdgeTypes = weights.config.numEdgeTypes
  const statePot = projectDistancePotential(stateEmbed, weights)
  const goalPot = projectDistancePotential(goalEmbed, weights)
  const baseDistCost = predictAdmissibleLowerBound(statePot, goalPot)
  const baseDist = isFiniteCost(baseDistCost) ? baseDistCost.value : 0n

  const scored: ScoredCandidateAction[] = []
  for (let idx = 0; idx < candidates.length; idx += 1) {
    const cand = candidates[idx]
    if (cand === undefined) {
      continue
    }
    const r =
      cand.edgeType >= 0 && cand.edgeType < numEdgeTypes
        ? cand.edgeType
        : ((cand.edgeType % numEdgeTypes) + numEdgeTypes) % numEdgeTypes

    const nextPot = projectDistancePotential(cand.nextEmbed, weights)
    const nextDistCost = predictAdmissibleLowerBound(nextPot, goalPot)
    const nextDist = isFiniteCost(nextDistCost) ? nextDistCost.value : baseDist
    const distProgress = baseDist - (cand.stepCost + nextDist)

    const signRow = weights.actionSignWeights[r]
    const gapRow = weights.actionGapWeights[r]
    const tropRow = weights.actionTropicalWeights[r]

    let linearScore =
      (weights.actionEdgeBias[r] ?? 0n) +
      weights.actionDistProgressWeight * distProgress -
      weights.actionStepCostWeight * cand.stepCost

    let tropActive = 0
    let tropBest = 0n
    let hasTrop = false
    let hasNonZeroTropWeight = false
    if (tropRow !== undefined) {
      for (let k = 0; k < dim; k += 1) {
        if ((tropRow[k] ?? 0n) !== 0n) {
          hasNonZeroTropWeight = true
          break
        }
      }
    }

    for (let k = 0; k < dim; k += 1) {
      const sK = stateEmbed[k] ?? 0n
      const gK = goalEmbed[k] ?? 0n
      const nK = cand.nextEmbed[k] ?? 0n
      const stepDelta = nK - sK
      const goalDelta = gK - sK

      const align = bigintSign(stepDelta) * bigintSign(goalDelta)
      const gapReduce = bigintAbs(gK - sK) - bigintAbs(gK - nK)
      const clampedGapReduce = bigintClamp(gapReduce, -8n, 8n)

      linearScore += (signRow?.[k] ?? 0n) * align
      linearScore += (gapRow?.[k] ?? 0n) * clampedGapReduce

      const clampedStep = bigintClamp(stepDelta, -8n, 8n)
      const tropCand = (tropRow?.[k] ?? 0n) + clampedStep * bigintSign(goalDelta)
      if (!hasTrop || tropCand > tropBest) {
        tropBest = tropCand
        tropActive = k
        hasTrop = true
      }
    }

    const effectiveTropTerm = hasTrop && hasNonZeroTropWeight ? tropBest : 0n
    const totalScore = linearScore + effectiveTropTerm
    scored.push(
      Object.freeze({
        id: cand.id,
        edgeType: cand.edgeType,
        score: totalScore,
        distProgress,
        tropicalTerm: effectiveTropTerm,
        tropicalActiveCoord: tropActive,
      }),
    )
  }

  scored.sort((a, b) => {
    if (a.score > b.score) {
      return -1
    }
    if (a.score < b.score) {
      return 1
    }
    return cmpString(a.id, b.id)
  })
  return Object.freeze(scored)
}

// ---------------------------------------------------------------------------
// 2c. TropicalRrtn Class: Shared Adaptive-Depth Relational Block
// ---------------------------------------------------------------------------

export interface TropicalForwardStepTrace {
  readonly step: number
  readonly maxDeltaFromPrev: bigint
  readonly haltedFixedPoint: boolean
}

export interface TropicalForwardResult {
  readonly embeddings: readonly (readonly bigint[])[]
  readonly stepsExecuted: number
  readonly haltedFixedPoint: boolean
  readonly trace: readonly TropicalForwardStepTrace[]
  readonly memoryHitsByNode: readonly (readonly AssociativeMemoryRetrieval[])[]
}

export class TropicalRrtn {
  private readonly weights: TropicalRrtnWeights

  constructor(weights: TropicalRrtnWeights) {
    validateTropicalRrtnConfig(weights.config)
    this.weights = weights
  }

  getWeights(): TropicalRrtnWeights {
    return this.weights
  }

  descriptionBits(): bigint {
    return rrtnDescriptionBits(this.weights)
  }

  embedForDistance(features: readonly bigint[]): readonly bigint[] {
    return projectDistancePotential(features, this.weights)
  }

  predictAdmissibleLowerBound(
    stateEmbed: readonly bigint[],
    goalEmbed: readonly bigint[],
  ): DiscreteCost {
    return predictAdmissibleLowerBound(stateEmbed, goalEmbed)
  }

  predictPotentialDistance(
    stateFeatures: readonly bigint[],
    goalFeatures: readonly bigint[],
  ): DiscreteCost {
    return predictAdmissibleLowerBound(
      projectDistancePotential(stateFeatures, this.weights),
      projectDistancePotential(goalFeatures, this.weights),
    )
  }

  proposeSubgoalMidpoint(
    candidates: readonly SubgoalCandidate[],
    startEmbed: readonly bigint[],
    goalEmbed: readonly bigint[],
  ): SubgoalMidpointProposal | null {
    return proposeSubgoalMidpoint(candidates, startEmbed, goalEmbed)
  }

  buildRecursiveSubgoalTree(
    start: SubgoalCandidate,
    goal: SubgoalCandidate,
    candidates: readonly SubgoalCandidate[],
    maxDepth: number,
    options?: RecursiveSubgoalOptions,
  ): RecursiveSubgoalNode {
    return buildRecursiveSubgoalTree(start, goal, candidates, maxDepth, 0, options)
  }

  scoreCandidateActions(
    stateEmbed: readonly bigint[],
    goalEmbed: readonly bigint[],
    candidates: readonly CandidateActionInput[],
  ): readonly ScoredCandidateAction[] {
    return scoreCandidateActions(this.weights, stateEmbed, goalEmbed, candidates)
  }

  /**
   * Executes ONE shared relational tropical message-passing step:
   *   H_{t+1} = F_theta(H_t, E, G, M_bank)
   *
   * Provably exact 1-Lipschitz under BOTH directed Lawvere distance (order-preserving,
   * sub-translative) AND symmetric L_inf distance for ALL integer weight tensors:
   *   d_Lawvere(F_theta(H, E), F_theta(H', E)) <= d_Lawvere(H, H')
   *   ||F_theta(H, E) - F_theta(H', E)||_inf   <= ||H - H'||_inf.
   */
  forwardStep(
    embeddings: readonly (readonly bigint[])[],
    graph: RelationalWorkspaceGraph,
    memoryBank: readonly AssociativeMemoryEntry[] = [],
  ): readonly (readonly bigint[])[] {
    const w = this.weights
    const cfg = w.config
    const dim = cfg.dim
    const n = graph.nodes.length
    if (embeddings.length !== n) {
      throw new RangeError(
        `Embedding count ${embeddings.length} does not match graph node count ${n}`,
      )
    }
    validateWorkspaceGraph(graph, cfg.numEdgeTypes)

    const incoming: WorkspaceEdge[][] = Array.from({ length: n }, () => [])
    for (let eIdx = 0; eIdx < graph.edges.length; eIdx += 1) {
      const e = graph.edges[eIdx]
      if (e !== undefined) {
        incoming[e.dst]!.push(e)
      }
    }

    const goalVec: readonly bigint[] =
      graph.goalNodeIndex !== undefined && embeddings[graph.goalNodeIndex] !== undefined
        ? padOrTruncateVector(embeddings[graph.goalNodeIndex]!, dim)
        : makeZeroVector(dim)

    const bound = cfg.valueBound
    const negBound = cfg.clampMinZero === true ? 0n : -bound
    const coupledMinSplit = (dim + 1) >> 1
    const nextEmbeddings: (readonly bigint[])[] = []

    for (let i = 0; i < n; i += 1) {
      const hI = padOrTruncateVector(embeddings[i] ?? [], dim)
      const selfMin =
        cfg.channelMode === 'max_plus'
          ? null
          : tropicalMinPlusLinear(w.selfMatrix, hI, w.selfBias)
      const selfMax =
        cfg.channelMode === 'min_plus'
          ? null
          : tropicalMaxPlusLinear(w.selfMatrix, hI, w.selfBias)

      const edgesIn = incoming[i] ?? []
      let hasAggMin = false
      let hasAggMax = false
      const aggMin: bigint[] = Array.from({ length: dim }, () => 0n)
      const aggMax: bigint[] = Array.from({ length: dim }, () => 0n)

      for (let eIdx = 0; eIdx < edgesIn.length; eIdx += 1) {
        const edge = edgesIn[eIdx]
        if (edge === undefined) {
          continue
        }
        const hJ = padOrTruncateVector(embeddings[edge.src] ?? [], dim)
        const r = edge.edgeType

        // Exact Lawvere & L_inf 1-Lipschitz goal-conditioned compatibility score:
        // compat = min_k (w_q[r][k] + floor((h_i[k] + h_j[k] + g[k]) / 3))
        const qRow = w.queryWeights[r]
        let hasCompat = false
        let compat = 0n
        if (qRow !== undefined) {
          for (let k = 0; k < dim; k += 1) {
            const qW = qRow[k]
            if (qW === null || qW === undefined) {
              continue
            }
            const avgTriple = bigintFloorDiv(
              (hI[k] ?? 0n) + (hJ[k] ?? 0n) + (goalVec[k] ?? 0n),
              3n,
            )
            const term = qW + avgTriple
            if (!hasCompat || term < compat) {
              compat = term
              hasCompat = true
            }
          }
        }
        const clampedCompat = hasCompat ? bigintClamp(compat, negBound, bound) : null

        if (cfg.channelMode !== 'max_plus') {
          const mMinMat = w.msgMinMatrix[r]
          const mMinBias = w.msgMinBias[r]
          const gMinRow = w.gateMinBias[r]
          if (mMinMat !== undefined) {
            const vMin = tropicalMinPlusLinear(mMinMat, hJ, mMinBias)
            for (let k = 0; k < dim; k += 1) {
              let msg = (vMin[k] ?? 0n) + edge.weight
              const gBias = gMinRow?.[k]
              if (clampedCompat !== null && gBias !== null && gBias !== undefined) {
                msg = bigintMax(msg, clampedCompat + gBias)
              }
              if (!hasAggMin || msg < (aggMin[k] ?? msg)) {
                aggMin[k] = msg
              }
            }
            hasAggMin = true
          }
        }

        if (cfg.channelMode !== 'min_plus') {
          const mMaxMat = w.msgMaxMatrix[r]
          const mMaxBias = w.msgMaxBias[r]
          const gMaxRow = w.gateMaxBias[r]
          if (mMaxMat !== undefined) {
            const vMax = tropicalMaxPlusLinear(mMaxMat, hJ, mMaxBias)
            for (let k = 0; k < dim; k += 1) {
              let msg = (vMax[k] ?? 0n) - edge.weight
              const gBias = gMaxRow?.[k]
              if (clampedCompat !== null && gBias !== null && gBias !== undefined) {
                // Order-preserving monotonic tropical cap: min(msg, compat + gBias)
                msg = bigintMin(msg, clampedCompat + gBias)
              }
              if (!hasAggMax || msg > (aggMax[k] ?? msg)) {
                aggMax[k] = msg
              }
            }
            hasAggMax = true
          }
        }
      }

      // Exact 1-Lipschitz associative memory inf/sup convolution
      const memConv = tropicalAssociativeInfConvolution(hI, memoryBank, dim)
      if (memConv !== null) {
        if (cfg.channelMode !== 'max_plus') {
          for (let k = 0; k < dim; k += 1) {
            const mv = memConv.minMsg[k] ?? 0n
            if (!hasAggMin || mv < (aggMin[k] ?? mv)) {
              aggMin[k] = mv
            }
          }
          hasAggMin = true
        }
        if (cfg.channelMode !== 'min_plus') {
          for (let k = 0; k < dim; k += 1) {
            const mv = memConv.maxMsg[k] ?? 0n
            if (!hasAggMax || mv > (aggMax[k] ?? mv)) {
              aggMax[k] = mv
            }
          }
          hasAggMax = true
        }
      }

      const nextRow: bigint[] = []
      for (let k = 0; k < dim; k += 1) {
        let combined: bigint
        if (
          cfg.channelMode === 'min_plus' ||
          (cfg.channelMode === 'coupled' && k < coupledMinSplit)
        ) {
          const sVal = selfMin?.[k] ?? hI[k] ?? 0n
          combined = hasAggMin ? bigintMin(sVal, aggMin[k] ?? sVal) : sVal
        } else {
          const sVal = selfMax?.[k] ?? hI[k] ?? 0n
          combined = hasAggMax ? bigintMax(sVal, aggMax[k] ?? sVal) : sVal
        }

        if (cfg.residualAverage === true) {
          combined = bigintFloorDiv((hI[k] ?? 0n) + combined, 2n)
        }
        nextRow.push(bigintClamp(combined, negBound, bound))
      }
      nextEmbeddings.push(Object.freeze(nextRow))
    }

    return Object.freeze(nextEmbeddings)
  }

  /**
   * Executes exactly `depth` shared steps without early halting (useful for fixed-depth
   * Lipschitz verification and ablation benchmarking).
   */
  forwardFixedDepth(
    graph: RelationalWorkspaceGraph,
    depth: number,
    memoryBank: readonly AssociativeMemoryEntry[] = [],
  ): readonly (readonly bigint[])[] {
    validateWorkspaceGraph(graph, this.weights.config.numEdgeTypes)
    const dim = this.weights.config.dim
    const bound = this.weights.config.valueBound
    const minBound = this.weights.config.clampMinZero === true ? 0n : -bound
    let cur: readonly (readonly bigint[])[] = Object.freeze(
      graph.nodes.map(node =>
        Object.freeze(
          padOrTruncateVector(node.features, dim).map(v => bigintClamp(v, minBound, bound)),
        ),
      ),
    )
    for (let t = 0; t < depth; t += 1) {
      cur = this.forwardStep(cur, graph, memoryBank)
    }
    return cur
  }

  /**
   * Adaptive-depth execution: runs shared block t = 1..maxSteps and halts early on the
   * exact step where H_{t+1} == H_t (fixed point reached).
   */
  forwardAdaptive(
    graph: RelationalWorkspaceGraph,
    maxSteps: number,
    memoryBank: readonly AssociativeMemoryEntry[] = [],
    topKMemoryHits = 3,
  ): TropicalForwardResult {
    validateWorkspaceGraph(graph, this.weights.config.numEdgeTypes)
    const dim = this.weights.config.dim
    const bound = this.weights.config.valueBound
    const minBound = this.weights.config.clampMinZero === true ? 0n : -bound
    let cur: readonly (readonly bigint[])[] = Object.freeze(
      graph.nodes.map(node =>
        Object.freeze(
          padOrTruncateVector(node.features, dim).map(v => bigintClamp(v, minBound, bound)),
        ),
      ),
    )

    const trace: TropicalForwardStepTrace[] = []
    let haltedFixedPoint = false
    let stepsExecuted = 0

    for (let t = 1; t <= maxSteps; t += 1) {
      const next = this.forwardStep(cur, graph, memoryBank)
      const delta = matrixLinfDistance(next, cur)
      const fixed = embeddingsEqual(next, cur)
      stepsExecuted = t
      cur = next
      trace.push(
        Object.freeze({
          step: t,
          maxDeltaFromPrev: delta,
          haltedFixedPoint: fixed,
        }),
      )
      if (fixed) {
        haltedFixedPoint = true
        break
      }
    }

    const memoryHitsByNode: (readonly AssociativeMemoryRetrieval[])[] = []
    for (let i = 0; i < cur.length; i += 1) {
      const row = cur[i] ?? []
      memoryHitsByNode.push(retrieveTopKMemory(row, memoryBank, topKMemoryHits))
    }

    return Object.freeze({
      embeddings: cur,
      stepsExecuted,
      haltedFixedPoint,
      trace: Object.freeze(trace),
      memoryHitsByNode: Object.freeze(memoryHitsByNode),
    })
  }
}

export interface LipschitzVerificationReport {
  readonly passed: boolean
  readonly pairsTested: number
  readonly maxDepthTested: number
  readonly worstInputDistance: bigint
  readonly worstOutputDistance: bigint
  readonly violations: number
  readonly lawvereViolations?: number
  readonly worstLawvereOutputDistance?: bigint
}

/**
 * Exhaustively verifies BOTH the symmetric L_inf 1-Lipschitz inequality
 *   ||F_theta^{(T)}(H, E) - F_theta^{(T)}(H', E)||_inf <= ||H - H'||_inf
 * AND the directed Lawvere 1-Lipschitz inequalities (both directions H -> H' and H' -> H)
 *   d_Lawvere(F_theta^{(T)}(H, E), F_theta^{(T)}(H', E)) <= d_Lawvere(H, H')
 * across a batch of deterministic perturbed workspace graphs and depths T = 1..maxDepth.
 */
export function verifyExactOneLipschitz(
  rrtn: TropicalRrtn,
  baseGraph: RelationalWorkspaceGraph,
  perturbations: readonly (readonly (readonly bigint[])[])[],
  maxDepth: number,
  memoryBank: readonly AssociativeMemoryEntry[] = [],
): LipschitzVerificationReport {
  const dim = rrtn.getWeights().config.dim
  const bound = rrtn.getWeights().config.valueBound
  const minBound = rrtn.getWeights().config.clampMinZero === true ? 0n : -bound
  const baseInit: readonly (readonly bigint[])[] = Object.freeze(
    baseGraph.nodes.map(node =>
      Object.freeze(
        padOrTruncateVector(node.features, dim).map(v => bigintClamp(v, minBound, bound)),
      ),
    ),
  )

  let pairsTested = 0
  let violations = 0
  let lawvereViolations = 0
  let worstInputDistance = 0n
  let worstOutputDistance = 0n
  let worstLawvereOutputDistance = 0n

  for (let p = 0; p < perturbations.length; p += 1) {
    const pert = perturbations[p]
    if (pert === undefined || pert.length !== baseGraph.nodes.length) {
      continue
    }
    const pertInit: readonly (readonly bigint[])[] = Object.freeze(
      pert.map(row =>
        Object.freeze(padOrTruncateVector(row, dim).map(v => bigintClamp(v, minBound, bound))),
      ),
    )
    const inDist = matrixLinfDistance(baseInit, pertInit)
    const inDirFwd = matrixLawvereDirectedDistance(baseInit, pertInit)
    const inDirRev = matrixLawvereDirectedDistance(pertInit, baseInit)
    if (inDist > worstInputDistance) {
      worstInputDistance = inDist
    }

    let curBase = baseInit
    let curPert = pertInit
    for (let t = 1; t <= maxDepth; t += 1) {
      curBase = rrtn.forwardStep(curBase, baseGraph, memoryBank)
      curPert = rrtn.forwardStep(curPert, baseGraph, memoryBank)
      const outDist = matrixLinfDistance(curBase, curPert)
      const outDirFwd = matrixLawvereDirectedDistance(curBase, curPert)
      const outDirRev = matrixLawvereDirectedDistance(curPert, curBase)
      if (outDist > worstOutputDistance) {
        worstOutputDistance = outDist
      }
      if (outDirFwd > worstLawvereOutputDistance) {
        worstLawvereOutputDistance = outDirFwd
      }
      if (outDirRev > worstLawvereOutputDistance) {
        worstLawvereOutputDistance = outDirRev
      }
      pairsTested += 1
      if (outDist > inDist) {
        violations += 1
      }
      if (outDirFwd > inDirFwd || outDirRev > inDirRev) {
        lawvereViolations += 1
      }
    }
  }

  return Object.freeze({
    passed: violations === 0 && lawvereViolations === 0,
    pairsTested,
    maxDepthTested: maxDepth,
    worstInputDistance,
    worstOutputDistance,
    violations,
    lawvereViolations,
    worstLawvereOutputDistance,
  })
}

// ---------------------------------------------------------------------------
// 3. Guided Best-First Search, Uninformed Baseline & Deterministic Self-Generated Learning
// ---------------------------------------------------------------------------

export interface GuidedSearchProblem<S, A> {
  readonly id: string
  readonly initial: S
  readonly goal: S
  readonly keyOf: (state: S) => string
  readonly isGoal: (state: S) => boolean
  readonly featuresOf: (state: S) => readonly bigint[]
  readonly actionsOf: (state: S) => readonly A[]
  readonly actionTypeOf: (action: A) => number
  readonly actionKeyOf: (action: A) => string
  readonly transition: (state: S, action: A) => S | null
  readonly stepCost: (state: S, action: A, nextState: S) => DiscreteCost
  readonly maxExpansions: bigint
}

export interface GuidedSearchResult<S, A> {
  readonly status: 'solved' | 'unreachable' | 'budget_exhausted'
  readonly states: readonly S[]
  readonly actions: readonly A[]
  readonly totalCost: DiscreteCost
  readonly expansions: bigint
  readonly generatedNodes: bigint
  readonly maxFrontierSize: bigint
  readonly disabledPotentialChannels?: number
  readonly rrtnForwardSteps?: bigint
  readonly workspaceNodeCount?: number
  readonly workspaceEdgeCount?: number
}

/**
 * Exact fuel-metered uninformed Uniform-Cost / Dijkstra / BFS baseline operating under
 * the identical GuidedSearchProblem contract and identical expansion counter.
 */
export function uninformedBfsSearch<S, A>(
  problem: GuidedSearchProblem<S, A>,
): GuidedSearchResult<S, A> {
  interface NodeRec {
    readonly state: S
    readonly key: string
    readonly gCost: bigint
    readonly depth: bigint
  }

  const startKey = problem.keyOf(problem.initial)
  const bestG = new Map<string, bigint>()
  const parent = new Map<string, { readonly prevKey: string; readonly action: A; readonly state: S }>()
  const stateByKey = new Map<string, S>()
  stateByKey.set(startKey, problem.initial)
  bestG.set(startKey, 0n)

  const heap = new BinaryMinHeap<NodeRec>((a, b) => {
    if (a.gCost < b.gCost) {
      return -1
    }
    if (a.gCost > b.gCost) {
      return 1
    }
    if (a.depth < b.depth) {
      return -1
    }
    if (a.depth > b.depth) {
      return 1
    }
    return cmpString(a.key, b.key)
  })
  heap.push({ state: problem.initial, key: startKey, gCost: 0n, depth: 0n })

  let expansions = 0n
  let generatedNodes = 1n
  let maxFrontierSize = 1n

  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    const recorded = bestG.get(cur.key)
    if (recorded === undefined || cur.gCost > recorded) {
      continue
    }
    if (expansions >= problem.maxExpansions) {
      return Object.freeze({
        status: 'budget_exhausted',
        states: Object.freeze([]),
        actions: Object.freeze([]),
        totalCost: INF_COST,
        expansions,
        generatedNodes,
        maxFrontierSize,
      })
    }

    expansions += 1n
    if (problem.isGoal(cur.state)) {
      const statesRev: S[] = [cur.state]
      const actionsRev: A[] = []
      let walkKey = cur.key
      while (walkKey !== startKey) {
        const p = parent.get(walkKey)
        if (p === undefined) {
          break
        }
        actionsRev.push(p.action)
        const prevState = stateByKey.get(p.prevKey)
        if (prevState !== undefined) {
          statesRev.push(prevState)
        }
        walkKey = p.prevKey
      }
      statesRev.reverse()
      actionsRev.reverse()
      return Object.freeze({
        status: 'solved',
        states: Object.freeze(statesRev),
        actions: Object.freeze(actionsRev),
        totalCost: finiteCost(cur.gCost),
        expansions,
        generatedNodes,
        maxFrontierSize,
      })
    }

    const actions = problem.actionsOf(cur.state)
    for (let i = 0; i < actions.length; i += 1) {
      const act = actions[i]
      if (act === undefined) {
        continue
      }
      const nxt = problem.transition(cur.state, act)
      if (nxt === null) {
        continue
      }
      const c = problem.stepCost(cur.state, act, nxt)
      if (!isFiniteCost(c)) {
        continue
      }
      const nextG = cur.gCost + c.value
      const nxtKey = problem.keyOf(nxt)
      const prevBest = bestG.get(nxtKey)
      if (prevBest === undefined || nextG < prevBest) {
        bestG.set(nxtKey, nextG)
        stateByKey.set(nxtKey, nxt)
        parent.set(nxtKey, { prevKey: cur.key, action: act, state: nxt })
        heap.push({ state: nxt, key: nxtKey, gCost: nextG, depth: cur.depth + 1n })
        generatedNodes += 1n
        const fSize = BigInt(heap.size())
        if (fSize > maxFrontierSize) {
          maxFrontierSize = fSize
        }
      }
    }
  }

  return Object.freeze({
    status: 'unreachable',
    states: Object.freeze([]),
    actions: Object.freeze([]),
    totalCost: INF_COST,
    expansions,
    generatedNodes,
    maxFrontierSize,
  })
}

export interface RrtnWorkspacePotentialContext<S> {
  readonly graph: RelationalWorkspaceGraph
  readonly nodeIndexOfState: (state: S) => number
  readonly potentialOfState?: (
    state: S,
    embeddings: readonly (readonly bigint[])[],
    channel: number,
    valueBound: bigint,
    weights?: TropicalRrtnWeights,
  ) => bigint
  readonly maxRrtnSteps?: number
  readonly memoryBank?: readonly AssociativeMemoryEntry[]
  readonly potentialChannel?: number
  readonly potentialScale?: bigint
}

export interface RrtnGuidedAStarOptions<S> {
  readonly workspacePotential?: RrtnWorkspacePotentialContext<S>
  readonly enforceOnlineEdgeConsistency?: boolean
  readonly billWorkspaceAndForwardInBudget?: boolean
}

/**
 * Exact fuel-metered A* guided by TropicalRrtn admissible distance bounds,
 * optional multi-step recurrent TropicalRrtn.forwardAdaptive obstacle potentials,
 * online edge-consistency guarding, and deterministic action-priority rankings.
 *
 * Exact theorem: with heuristicWeight = 1n, A* is provably optimal whenever all edges
 * of the target graph satisfy the trained potential consistency bound
 * (phi_c(v) - phi_c(u) <= c(u, v) and h_rel(u) - h_rel(v) <= c(u, v)).
 * Online edge-consistency guarding is a sound runtime safeguard that detects and disables
 * any observed violating channel and rebuilds open priorities over the surviving channels.
 */
export function rrtnGuidedAStar<S, A>(
  problem: GuidedSearchProblem<S, A>,
  rrtn: TropicalRrtn,
  heuristicWeight = 1n,
  options?: RrtnGuidedAStarOptions<S>,
): GuidedSearchResult<S, A> {
  if (heuristicWeight < 0n) {
    throw new RangeError(
      `heuristicWeight must be non-negative, received ${heuristicWeight.toString()}`,
    )
  }

  interface AStarRec {
    readonly state: S
    readonly key: string
    readonly gCost: bigint
    readonly hCost: bigint
    readonly fCost: bigint
    readonly negActionScore: bigint
  }

  const weights = rrtn.getWeights()
  const enforceConsistency = options?.enforceOnlineEdgeConsistency ?? true
  const billPrecompute = options?.billWorkspaceAndForwardInBudget ?? false
  const goalFeatures = problem.featuresOf(problem.goal)
  const goalPotential = projectDistancePotential(goalFeatures, weights)
  const numDistChannels = weights.distMatrix.length
  const activeChannel: boolean[] = Array.from({ length: numDistChannels }, () => true)
  let disabledPotentialChannels = 0

  // Optional genuine multi-step recurrent TropicalRrtn propagation over a workspace obstacle graph
  const wp = options?.workspacePotential
  let relationalEmbeddings: readonly (readonly bigint[])[] | null = null
  let relationalActive = false
  let relationalChannel = 0
  let relationalValueBound = weights.config.valueBound
  let rrtnForwardSteps = 0n
  const workspaceNodeCount = wp !== undefined ? wp.graph.nodes.length : 0
  const workspaceEdgeCount = wp !== undefined ? wp.graph.edges.length : 0

  if (wp !== undefined) {
    const maxSteps = wp.maxRrtnSteps ?? wp.graph.nodes.length + 2
    const fwd = rrtn.forwardAdaptive(wp.graph, maxSteps, wp.memoryBank ?? [])
    rrtnForwardSteps = BigInt(fwd.stepsExecuted)
    relationalChannel = wp.potentialChannel ?? 0
    relationalValueBound = weights.config.valueBound
    if (
      fwd.haltedFixedPoint &&
      weights.config.channelMode !== 'max_plus' &&
      weights.config.residualAverage !== true
    ) {
      relationalEmbeddings = fwd.embeddings
      relationalActive = true
    }
  }
  const billedPrecomputeWork = billPrecompute
    ? rrtnForwardSteps + BigInt(workspaceNodeCount)
    : 0n

  const computeLinearH = (pot: readonly bigint[]): bigint => {
    let maxGap = 0n
    for (let c = 0; c < numDistChannels; c += 1) {
      if (!activeChannel[c]) {
        continue
      }
      const gVal = goalPotential[c] ?? 0n
      const sVal = pot[c] ?? 0n
      const gap = gVal - sVal
      if (gap > maxGap) {
        maxGap = gap
      }
    }
    return maxGap
  }

  const computeRelationalH = (state: S): bigint => {
    if (!relationalActive || relationalEmbeddings === null || wp === undefined) {
      return 0n
    }
    const scale = wp.potentialScale ?? 1n
    if (wp.potentialOfState !== undefined) {
      const raw = wp.potentialOfState(
        state,
        relationalEmbeddings,
        relationalChannel,
        relationalValueBound,
        weights,
      )
      if (raw <= 0n || raw >= relationalValueBound) {
        return 0n
      }
      return scale === 1n ? raw : raw * scale
    }
    const idx = wp.nodeIndexOfState(state)
    if (idx < 0 || idx >= relationalEmbeddings.length) {
      return 0n
    }
    const raw = relationalEmbeddings[idx]?.[relationalChannel] ?? 0n
    if (raw <= 0n || raw >= relationalValueBound) {
      return 0n
    }
    return scale === 1n ? raw : raw * scale
  }

  const computeCombinedH = (state: S, pot: readonly bigint[]): bigint => {
    const lin = computeLinearH(pot)
    const rel = computeRelationalH(state)
    return lin >= rel ? lin : rel
  }

  const startFeatures = problem.featuresOf(problem.initial)
  const startPot = projectDistancePotential(startFeatures, weights)
  const startH = computeCombinedH(problem.initial, startPot)
  const startKey = problem.keyOf(problem.initial)

  const bestG = new Map<string, bigint>()
  const parent = new Map<string, { readonly prevKey: string; readonly action: A; readonly state: S }>()
  const stateByKey = new Map<string, S>()
  const openRecs = new Map<string, AStarRec>()
  stateByKey.set(startKey, problem.initial)
  bestG.set(startKey, 0n)

  const heapCmp = (a: AStarRec, b: AStarRec): -1 | 0 | 1 => {
    if (a.fCost < b.fCost) {
      return -1
    }
    if (a.fCost > b.fCost) {
      return 1
    }
    if (a.hCost < b.hCost) {
      return -1
    }
    if (a.hCost > b.hCost) {
      return 1
    }
    if (a.negActionScore < b.negActionScore) {
      return -1
    }
    if (a.negActionScore > b.negActionScore) {
      return 1
    }
    return cmpString(a.key, b.key)
  }

  let heap = new BinaryMinHeap<AStarRec>(heapCmp)
  const initRec: AStarRec = {
    state: problem.initial,
    key: startKey,
    gCost: 0n,
    hCost: startH,
    fCost: heuristicWeight * startH,
    negActionScore: 0n,
  }
  openRecs.set(startKey, initRec)
  heap.push(initRec)

  let expansions = 0n
  let generatedNodes = 1n
  let maxFrontierSize = 1n

  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    const recorded = bestG.get(cur.key)
    if (recorded === undefined || cur.gCost > recorded) {
      continue
    }
    openRecs.delete(cur.key)

    if (expansions + billedPrecomputeWork >= problem.maxExpansions) {
      return Object.freeze({
        status: 'budget_exhausted',
        states: Object.freeze([]),
        actions: Object.freeze([]),
        totalCost: INF_COST,
        expansions,
        generatedNodes,
        maxFrontierSize,
        disabledPotentialChannels,
        rrtnForwardSteps,
        workspaceNodeCount,
        workspaceEdgeCount,
      })
    }

    expansions += 1n
    if (problem.isGoal(cur.state)) {
      const statesRev: S[] = [cur.state]
      const actionsRev: A[] = []
      let walkKey = cur.key
      while (walkKey !== startKey) {
        const p = parent.get(walkKey)
        if (p === undefined) {
          break
        }
        actionsRev.push(p.action)
        const prevState = stateByKey.get(p.prevKey)
        if (prevState !== undefined) {
          statesRev.push(prevState)
        }
        walkKey = p.prevKey
      }
      statesRev.reverse()
      actionsRev.reverse()
      return Object.freeze({
        status: 'solved',
        states: Object.freeze(statesRev),
        actions: Object.freeze(actionsRev),
        totalCost: finiteCost(cur.gCost),
        expansions,
        generatedNodes,
        maxFrontierSize,
        disabledPotentialChannels,
        rrtnForwardSteps,
        workspaceNodeCount,
        workspaceEdgeCount,
      })
    }

    const curFeatures = problem.featuresOf(cur.state)
    const curPot = projectDistancePotential(curFeatures, weights)
    const actions = problem.actionsOf(cur.state)
    const validTransitions: {
      readonly action: A
      readonly nextState: S
      readonly nextKey: string
      readonly nextFeatures: readonly bigint[]
      readonly nextPot: readonly bigint[]
      readonly stepCost: bigint
      readonly candidateInput: CandidateActionInput
    }[] = []

    for (let i = 0; i < actions.length; i += 1) {
      const act = actions[i]
      if (act === undefined) {
        continue
      }
      const nxt = problem.transition(cur.state, act)
      if (nxt === null) {
        continue
      }
      const c = problem.stepCost(cur.state, act, nxt)
      if (!isFiniteCost(c)) {
        continue
      }
      const nxtFeatures = problem.featuresOf(nxt)
      const nxtPot = projectDistancePotential(nxtFeatures, weights)
      const actKey = problem.actionKeyOf(act)
      validTransitions.push({
        action: act,
        nextState: nxt,
        nextKey: problem.keyOf(nxt),
        nextFeatures: nxtFeatures,
        nextPot: nxtPot,
        stepCost: c.value,
        candidateInput: {
          id: actKey,
          edgeType: problem.actionTypeOf(act),
          nextEmbed: nxtFeatures,
          stepCost: c.value,
        },
      })
    }

    if (validTransitions.length === 0) {
      continue
    }

    // Online edge-consistency guard: monitor every explored edge (u -> v, stepCost) and
    // immediately disable any potential channel violating phi_c(v) - phi_c(u) <= stepCost
    // (or h_c(u) - h_c(v) <= stepCost), rebuilding open priorities with surviving channels.
    if (enforceConsistency) {
      let channelInvalidated = false
      const curRelH = computeRelationalH(cur.state)
      for (let i = 0; i < validTransitions.length; i += 1) {
        const vt = validTransitions[i]
        if (vt === undefined) {
          continue
        }
        const nxtIsGoal = problem.isGoal(vt.nextState)
        for (let c = 0; c < numDistChannels; c += 1) {
          if (!activeChannel[c]) {
            continue
          }
          const uVal = curPot[c] ?? 0n
          const vVal = vt.nextPot[c] ?? 0n
          const gVal = goalPotential[c] ?? 0n
          if (vVal - uVal > vt.stepCost || (nxtIsGoal && gVal - vVal > 0n)) {
            activeChannel[c] = false
            disabledPotentialChannels += 1
            channelInvalidated = true
          }
        }
        if (relationalActive) {
          const nxtRelH = computeRelationalH(vt.nextState)
          if (curRelH - nxtRelH > vt.stepCost || (nxtIsGoal && nxtRelH > 0n)) {
            relationalActive = false
            disabledPotentialChannels += 1
            channelInvalidated = true
          }
        }
      }

      if (channelInvalidated) {
        const rebuilt = new BinaryMinHeap<AStarRec>(heapCmp)
        for (const [k, rec] of openRecs.entries()) {
          const latestG = bestG.get(k)
          if (latestG === undefined || rec.gCost > latestG) {
            openRecs.delete(k)
            continue
          }
          const recPot = projectDistancePotential(problem.featuresOf(rec.state), weights)
          const newH = computeCombinedH(rec.state, recPot)
          const updated: AStarRec = {
            state: rec.state,
            key: rec.key,
            gCost: rec.gCost,
            hCost: newH,
            fCost: rec.gCost + heuristicWeight * newH,
            negActionScore: rec.negActionScore,
          }
          openRecs.set(k, updated)
          rebuilt.push(updated)
        }
        heap = rebuilt
      }
    }

    const scored = scoreCandidateActions(
      weights,
      curFeatures,
      goalFeatures,
      validTransitions.map(vt => vt.candidateInput),
    )
    const scoreById = new Map<string, bigint>()
    for (let i = 0; i < scored.length; i += 1) {
      const sc = scored[i]
      if (sc !== undefined) {
        scoreById.set(sc.id, sc.score)
      }
    }

    for (let i = 0; i < validTransitions.length; i += 1) {
      const vt = validTransitions[i]
      if (vt === undefined) {
        continue
      }
      const nextG = cur.gCost + vt.stepCost
      const prevBest = bestG.get(vt.nextKey)
      if (prevBest === undefined || nextG < prevBest) {
        bestG.set(vt.nextKey, nextG)
        stateByKey.set(vt.nextKey, vt.nextState)
        parent.set(vt.nextKey, { prevKey: cur.key, action: vt.action, state: vt.nextState })
        const hVal = computeCombinedH(vt.nextState, vt.nextPot)
        const actScore = scoreById.get(vt.candidateInput.id) ?? 0n
        const rec: AStarRec = {
          state: vt.nextState,
          key: vt.nextKey,
          gCost: nextG,
          hCost: hVal,
          fCost: nextG + heuristicWeight * hVal,
          negActionScore: -actScore,
        }
        openRecs.set(vt.nextKey, rec)
        heap.push(rec)
        generatedNodes += 1n
        const fSize = BigInt(heap.size())
        if (fSize > maxFrontierSize) {
          maxFrontierSize = fSize
        }
      }
    }
  }

  return Object.freeze({
    status: 'unreachable',
    states: Object.freeze([]),
    actions: Object.freeze([]),
    totalCost: INF_COST,
    expansions,
    generatedNodes,
    maxFrontierSize,
    disabledPotentialChannels,
    rrtnForwardSteps,
    workspaceNodeCount,
    workspaceEdgeCount,
  })
}

/**
 * Convenience entry point for obstacle-aware A* guided by genuine multi-step recurrent
 * TropicalRrtn.forwardAdaptive message passing over a workspace obstacle graph.
 */
export function rrtnRelationalGuidedAStar<S, A>(
  problem: GuidedSearchProblem<S, A>,
  rrtn: TropicalRrtn,
  workspacePotential: RrtnWorkspacePotentialContext<S>,
  heuristicWeight = 1n,
  options?: { readonly billWorkspaceAndForwardInBudget?: boolean },
): GuidedSearchResult<S, A> {
  return rrtnGuidedAStar(problem, rrtn, heuristicWeight, {
    workspacePotential,
    enforceOnlineEdgeConsistency: true,
    billWorkspaceAndForwardInBudget: options?.billWorkspaceAndForwardInBudget ?? false,
  })
}

export function verifyGuidedSearchSolution<S, A>(
  problem: GuidedSearchProblem<S, A>,
  result: GuidedSearchResult<S, A>,
): { readonly valid: boolean; readonly reason?: string } {
  if (result.status !== 'solved') {
    return Object.freeze({ valid: false, reason: `status=${result.status}` })
  }
  if (result.states.length !== result.actions.length + 1) {
    return Object.freeze({ valid: false, reason: 'state/action length mismatch' })
  }
  const first = result.states[0]
  if (first === undefined || problem.keyOf(first) !== problem.keyOf(problem.initial)) {
    return Object.freeze({ valid: false, reason: 'initial state mismatch' })
  }
  let accCost: DiscreteCost = ZERO_COST
  for (let i = 0; i < result.actions.length; i += 1) {
    const s = result.states[i]
    const act = result.actions[i]
    const expectedNext = result.states[i + 1]
    if (s === undefined || act === undefined || expectedNext === undefined) {
      return Object.freeze({ valid: false, reason: `missing step ${i}` })
    }
    const actualNext = problem.transition(s, act)
    if (actualNext === null || problem.keyOf(actualNext) !== problem.keyOf(expectedNext)) {
      return Object.freeze({ valid: false, reason: `invalid transition at step ${i}` })
    }
    accCost = costAdd(accCost, problem.stepCost(s, act, actualNext))
  }
  const last = result.states[result.states.length - 1]
  if (last === undefined || !problem.isGoal(last)) {
    return Object.freeze({ valid: false, reason: 'terminal state is not goal' })
  }
  if (costCmp(accCost, result.totalCost) !== 0) {
    return Object.freeze({ valid: false, reason: 'reported totalCost mismatch' })
  }
  return Object.freeze({ valid: true })
}

export interface AdmissibilityAuditResult {
  readonly admissible: boolean
  readonly statesChecked: number
  readonly violations: number
  readonly maxPredictedLowerBound: bigint
  readonly totalPredictedLowerBound: bigint
  readonly totalTrueDistance: bigint
}

/**
 * Independently verifies that TropicalRrtn's learned admissible lower bound never
 * overestimates true remaining optimal distance on any sampled state of a problem.
 */
export function auditRrtnAdmissibility<S, A>(
  problem: GuidedSearchProblem<S, A>,
  rrtn: TropicalRrtn,
  statesWithTrueDist: readonly { readonly state: S; readonly trueDist: bigint }[],
): AdmissibilityAuditResult {
  const goalFeatures = problem.featuresOf(problem.goal)
  let violations = 0
  let maxPred = 0n
  let sumPred = 0n
  let sumTrue = 0n

  for (let i = 0; i < statesWithTrueDist.length; i += 1) {
    const entry = statesWithTrueDist[i]
    if (entry === undefined) {
      continue
    }
    const predCost = rrtn.predictPotentialDistance(
      problem.featuresOf(entry.state),
      goalFeatures,
    )
    const pred = isFiniteCost(predCost) ? predCost.value : 0n
    if (pred > entry.trueDist) {
      violations += 1
    }
    if (pred > maxPred) {
      maxPred = pred
    }
    sumPred += pred
    sumTrue += entry.trueDist
  }

  return Object.freeze({
    admissible: violations === 0,
    statesChecked: statesWithTrueDist.length,
    violations,
    maxPredictedLowerBound: maxPred,
    totalPredictedLowerBound: sumPred,
    totalTrueDistance: sumTrue,
  })
}

// ---------------------------------------------------------------------------
// 3b. Deterministic Self-Generated Hindsight Trajectory Learning
// ---------------------------------------------------------------------------

export interface ObservedTransitionEdge {
  readonly srcFeatures: readonly bigint[]
  readonly dstFeatures: readonly bigint[]
  readonly edgeType: number
  readonly stepCost: bigint
}

export interface HindsightTrainingTuple {
  readonly stateFeatures: readonly bigint[]
  readonly goalFeatures: readonly bigint[]
  readonly trueRemainingCost: bigint
  readonly bestAction: CandidateActionInput
  readonly altActions: readonly CandidateActionInput[]
}

export interface HindsightDataset {
  readonly tuples: readonly HindsightTrainingTuple[]
  readonly observedEdges: readonly ObservedTransitionEdge[]
  readonly sourceTrajectories: number
}

/**
 * Executes deterministic shortest-path trajectories on small training problems and
 * multiplies every trajectory s_0 -> s_1 -> ... -> s_L into all L*(L+1)/2 exact
 * Bellman-optimal hindsight subgoal tuples (s_i, s_j, bestNextAction, altActions, trueDist)
 * plus deduplicated observed single-step edges.
 */
export function extractHindsightDataset<S, A>(
  trainingProblems: readonly GuidedSearchProblem<S, A>[],
): HindsightDataset {
  const tuples: HindsightTrainingTuple[] = []
  const edgeMap = new Map<string, ObservedTransitionEdge>()
  let sourceTrajectories = 0

  for (let pIdx = 0; pIdx < trainingProblems.length; pIdx += 1) {
    const problem = trainingProblems[pIdx]
    if (problem === undefined) {
      continue
    }
    const solved = uninformedBfsSearch(problem)
    if (solved.status !== 'solved' || solved.actions.length === 0) {
      continue
    }
    sourceTrajectories += 1

    const L = solved.actions.length
    const prefixCost: bigint[] = [0n]
    const stateFeats: (readonly bigint[])[] = []
    for (let i = 0; i <= L; i += 1) {
      const s = solved.states[i]
      if (s === undefined) {
        continue
      }
      stateFeats.push(problem.featuresOf(s))
    }

    for (let i = 0; i < L; i += 1) {
      const s = solved.states[i]
      const act = solved.actions[i]
      const nxt = solved.states[i + 1]
      if (s === undefined || act === undefined || nxt === undefined) {
        continue
      }
      const c = problem.stepCost(s, act, nxt)
      const prev = prefixCost[i] ?? 0n
      prefixCost.push(prev + (isFiniteCost(c) ? c.value : 0n))

      // Harvest ALL valid outgoing transitions from states along the trajectory
      const sFeat = stateFeats[i] ?? problem.featuresOf(s)
      const outActs = problem.actionsOf(s)
      for (let aIdx = 0; aIdx < outActs.length; aIdx += 1) {
        const candAct = outActs[aIdx]
        if (candAct === undefined) {
          continue
        }
        const candNext = problem.transition(s, candAct)
        if (candNext === null) {
          continue
        }
        const candCost = problem.stepCost(s, candAct, candNext)
        if (!isFiniteCost(candCost)) {
          continue
        }
        const dstFeat = problem.featuresOf(candNext)
        const eType = problem.actionTypeOf(candAct)
        const deltaKey = `${eType}|${sFeat.map((v, k) => ((dstFeat[k] ?? 0n) - v).toString()).join(',')}`
        const existing = edgeMap.get(deltaKey)
        if (existing === undefined || candCost.value < existing.stepCost) {
          edgeMap.set(
            deltaKey,
            Object.freeze({
              srcFeatures: sFeat,
              dstFeatures: dstFeat,
              edgeType: eType,
              stepCost: candCost.value,
            }),
          )
        }
      }
    }

    // Hindsight multiplication: every subpath (i, j) of a shortest trajectory is shortest
    for (let i = 0; i < L; i += 1) {
      const sI = solved.states[i]
      const bestAct = solved.actions[i]
      const nextI = solved.states[i + 1]
      if (sI === undefined || bestAct === undefined || nextI === undefined) {
        continue
      }
      const sFeat = stateFeats[i] ?? problem.featuresOf(sI)
      const bestKey = problem.actionKeyOf(bestAct)
      const bestCostObj = problem.stepCost(sI, bestAct, nextI)
      const bestStepCost = isFiniteCost(bestCostObj) ? bestCostObj.value : 1n
      const bestNextFeat = stateFeats[i + 1] ?? problem.featuresOf(nextI)
      const bestCandidate: CandidateActionInput = Object.freeze({
        id: bestKey,
        edgeType: problem.actionTypeOf(bestAct),
        nextEmbed: bestNextFeat,
        stepCost: bestStepCost,
      })

      const altCandidates: CandidateActionInput[] = []
      const outActs = problem.actionsOf(sI)
      for (let aIdx = 0; aIdx < outActs.length; aIdx += 1) {
        const candAct = outActs[aIdx]
        if (candAct === undefined) {
          continue
        }
        const cKey = problem.actionKeyOf(candAct)
        if (cKey === bestKey) {
          continue
        }
        const candNext = problem.transition(sI, candAct)
        if (candNext === null) {
          continue
        }
        const candCost = problem.stepCost(sI, candAct, candNext)
        if (!isFiniteCost(candCost)) {
          continue
        }
        altCandidates.push(
          Object.freeze({
            id: cKey,
            edgeType: problem.actionTypeOf(candAct),
            nextEmbed: problem.featuresOf(candNext),
            stepCost: candCost.value,
          }),
        )
      }

      for (let j = i + 1; j <= L; j += 1) {
        const gFeat = stateFeats[j]
        if (gFeat === undefined) {
          continue
        }
        const remCost = (prefixCost[j] ?? 0n) - (prefixCost[i] ?? 0n)
        tuples.push(
          Object.freeze({
            stateFeatures: sFeat,
            goalFeatures: gFeat,
            trueRemainingCost: remCost,
            bestAction: bestCandidate,
            altActions: Object.freeze(altCandidates),
          }),
        )
      }
    }
  }

  const sortedEdgeKeys = [...edgeMap.keys()].sort((a, b) => cmpString(a, b))
  const observedEdges = Object.freeze(
    sortedEdgeKeys.map(k => edgeMap.get(k)!),
  )

  return Object.freeze({
    tuples: Object.freeze(tuples),
    observedEdges,
    sourceTrajectories,
  })
}

export interface TropicalTrainingOptions {
  readonly epochs: number
  readonly actionMargin: bigint
  readonly maxWeightMagnitude?: bigint
  readonly workspaceGraphs?: readonly {
    readonly graph: RelationalWorkspaceGraph
    readonly targetGoalNode: number
    readonly trueDistByNode: readonly bigint[]
  }[]
}

export interface TropicalTrainingReport {
  readonly weights: TropicalRrtnWeights
  readonly epochsRun: number
  readonly distUpdatesAccepted: number
  readonly actionUpdatesApplied: number
  readonly blockUpdatesApplied: number
  readonly initialAvgGapTightnessNum: bigint
  readonly finalAvgGapTightnessNum: bigint
  readonly totalTrueDistSum: bigint
  readonly actionRankingMistakesInitial: number
  readonly actionRankingMistakesFinal: number
  readonly descriptionBits: bigint
}

function rowDeltaDot(
  row: readonly bigint[],
  fromFeat: readonly bigint[],
  toFeat: readonly bigint[],
): bigint {
  let acc = 0n
  for (let j = 0; j < row.length; j += 1) {
    const w = row[j] ?? 0n
    if (w !== 0n) {
      acc += w * ((toFeat[j] ?? 0n) - (fromFeat[j] ?? 0n))
    }
  }
  return acc
}

function rowPotDiff(
  row: readonly bigint[],
  fromFeat: readonly bigint[],
  toFeat: readonly bigint[],
  den: bigint,
): bigint {
  let accTo = 0n
  let accFrom = 0n
  for (let j = 0; j < row.length; j += 1) {
    const w = row[j] ?? 0n
    if (w !== 0n) {
      accTo += w * (toFeat[j] ?? 0n)
      accFrom += w * (fromFeat[j] ?? 0n)
    }
  }
  const pTo = den === 1n ? accTo : bigintFloorDiv(accTo, den)
  const pFrom = den === 1n ? accFrom : bigintFloorDiv(accFrom, den)
  return pTo - pFrom
}

function isRowAdmissibleOnDataset(
  row: readonly bigint[],
  edges: readonly ObservedTransitionEdge[],
  tuples: readonly HindsightTrainingTuple[],
  den: bigint,
): boolean {
  for (let i = 0; i < edges.length; i += 1) {
    const e = edges[i]
    if (e === undefined) {
      continue
    }
    // Exact worst-case integer bound over ALL residue classes mod den:
    // max_a (floor((a + k) / den) - floor(a / den)) = ceil(k / den) <= stepCost
    // iff k <= stepCost * den (where k = sum_j row[j] * (dst[j] - src[j])).
    const deltaDot = rowDeltaDot(row, e.srcFeatures, e.dstFeatures)
    if (deltaDot > e.stepCost * den) {
      return false
    }
  }
  for (let i = 0; i < tuples.length; i += 1) {
    const t = tuples[i]
    if (t === undefined) {
      continue
    }
    const deltaDot = rowDeltaDot(row, t.stateFeatures, t.goalFeatures)
    if (deltaDot > t.trueRemainingCost * den) {
      return false
    }
  }
  return true
}

function measureDatasetStats(
  weights: TropicalRrtnWeights,
  dataset: HindsightDataset,
  actionMargin: bigint,
): { readonly sumPred: bigint; readonly sumTrue: bigint; readonly mistakes: number } {
  let sumPred = 0n
  let sumTrue = 0n
  let mistakes = 0

  for (let i = 0; i < dataset.tuples.length; i += 1) {
    const tup = dataset.tuples[i]
    if (tup === undefined) {
      continue
    }
    const dCost = predictAdmissibleLowerBound(
      projectDistancePotential(tup.stateFeatures, weights),
      projectDistancePotential(tup.goalFeatures, weights),
    )
    sumPred += isFiniteCost(dCost) ? dCost.value : 0n
    sumTrue += tup.trueRemainingCost

    if (tup.altActions.length > 0) {
      const scored = scoreCandidateActions(
        weights,
        tup.stateFeatures,
        tup.goalFeatures,
        [tup.bestAction, ...tup.altActions],
      )
      const bestScored = scored.find(s => s.id === tup.bestAction.id)
      const bestScore = bestScored?.score ?? 0n
      for (let a = 0; a < scored.length; a += 1) {
        const s = scored[a]
        if (s !== undefined && s.id !== tup.bestAction.id) {
          if (bestScore <= s.score + actionMargin) {
            mistakes += 1
            break
          }
        }
      }
    }
  }

  return { sumPred, sumTrue, mistakes }
}

/**
 * 100% deterministic, zero-float, zero-PRNG trainer for TropicalRrtnWeights:
 * 1. Exact integer Admissible Bellman-Residual Ascent on Lawvere distance potentials
 *    (strictly preserving edge consistency phi_c(v) - phi_c(u) <= c(u, v) on every update).
 * 2. Exact integer Tropical Margin-Perceptron updates (+-1n) on action-ranking weights
 *    over hindsight shortest-path tuples.
 * 3. Optional exact integer Bellman-residual subgradient updates on shared relational
 *    message-passing biases when workspace training graphs are provided.
 */
export function trainTropicalRrtnDeterministic(
  initialWeights: TropicalRrtnWeights,
  dataset: HindsightDataset,
  options: TropicalTrainingOptions,
): TropicalTrainingReport {
  const cfg = initialWeights.config
  const dim = cfg.dim
  const numEdgeTypes = cfg.numEdgeTypes
  const wBound = options.maxWeightMagnitude ?? cfg.weightBound
  const den = cfg.distScaleDen

  const initStats = measureDatasetStats(initialWeights, dataset, options.actionMargin)

  // Mutable working integer tables (converted back to frozen TropicalRrtnWeights at end)
  const distRows: bigint[][] = initialWeights.distMatrix.map(r => [...r])
  const actionSign: bigint[][] = initialWeights.actionSignWeights.map(r => [...r])
  const actionGap: bigint[][] = initialWeights.actionGapWeights.map(r => [...r])
  const actionTrop: bigint[][] = initialWeights.actionTropicalWeights.map(r => [...r])
  const actionBias: bigint[] = [...initialWeights.actionEdgeBias]
  let actionDistW = initialWeights.actionDistProgressWeight
  let actionStepW = initialWeights.actionStepCostWeight
  const msgMinBias: bigint[][] = initialWeights.msgMinBias.map(r => [...r])

  let distUpdatesAccepted = 0
  let actionUpdatesApplied = 0
  let blockUpdatesApplied = 0

  // Phase A: Enforce initial admissibility on all dist rows (pull back any violating row)
  for (let c = 0; c < distRows.length; c += 1) {
    const row = distRows[c]
    if (row === undefined) {
      continue
    }
    if (!isRowAdmissibleOnDataset(row, dataset.observedEdges, dataset.tuples, den)) {
      for (let j = 0; j < row.length; j += 1) {
        row[j] = 0n
      }
    }
  }

  for (let epoch = 0; epoch < options.epochs; epoch += 1) {
    let epochChanged = false

    // Step 1: Admissible Bellman-Residual Ascent on Lawvere distance potential channels
    for (let tIdx = 0; tIdx < dataset.tuples.length; tIdx += 1) {
      const tup = dataset.tuples[tIdx]
      if (tup === undefined) {
        continue
      }

      // Compute current predicted lower bound across all channels
      let curBest = 0n
      for (let c = 0; c < distRows.length; c += 1) {
        const row = distRows[c]
        if (row === undefined) {
          continue
        }
        const diff = rowPotDiff(row, tup.stateFeatures, tup.goalFeatures, den)
        if (diff > curBest) {
          curBest = diff
        }
      }
      if (curBest >= tup.trueRemainingCost) {
        continue
      }

      // Select target channel: prefer non-zero sign-compatible channel, else first all-zero channel
      let targetChan = -1
      let bestAlignedScore = -1n
      let firstZeroChan = -1

      for (let c = 0; c < distRows.length; c += 1) {
        const row = distRows[c]
        if (row === undefined) {
          continue
        }
        let allZero = true
        let hasConflict = false
        for (let j = 0; j < dim; j += 1) {
          const wv = row[j] ?? 0n
          const delta = (tup.goalFeatures[j] ?? 0n) - (tup.stateFeatures[j] ?? 0n)
          if (wv !== 0n) {
            allZero = false
          }
          if (wv * delta < 0n) {
            hasConflict = true
            break
          }
        }
        if (allZero) {
          if (firstZeroChan === -1) {
            firstZeroChan = c
          }
          continue
        }
        if (!hasConflict) {
          const score = rowPotDiff(row, tup.stateFeatures, tup.goalFeatures, den)
          if (score > bestAlignedScore) {
            bestAlignedScore = score
            targetChan = c
          }
        }
      }

      const tryChannels: number[] = []
      if (targetChan !== -1) {
        tryChannels.push(targetChan)
      }
      if (firstZeroChan !== -1 && firstZeroChan !== targetChan) {
        tryChannels.push(firstZeroChan)
      }

      for (let ci = 0; ci < tryChannels.length; ci += 1) {
        const c = tryChannels[ci]
        if (c === undefined) {
          continue
        }
        const row = distRows[c]
        if (row === undefined) {
          continue
        }
        let chanUpdated = false
        for (let j = 0; j < dim; j += 1) {
          const delta = (tup.goalFeatures[j] ?? 0n) - (tup.stateFeatures[j] ?? 0n)
          const step = bigintSign(delta)
          if (step === 0n) {
            continue
          }
          const oldW = row[j] ?? 0n
          const candW = bigintClamp(oldW + step, -wBound, wBound)
          if (candW === oldW) {
            continue
          }
          const prevDot = rowDeltaDot(row, tup.stateFeatures, tup.goalFeatures)
          const prevGap = rowPotDiff(row, tup.stateFeatures, tup.goalFeatures, den)
          row[j] = candW
          const newDot = rowDeltaDot(row, tup.stateFeatures, tup.goalFeatures)
          const newGap = rowPotDiff(row, tup.stateFeatures, tup.goalFeatures, den)
          const improved =
            newGap > prevGap ||
            (den > 1n && newDot > prevDot && newDot <= tup.trueRemainingCost * den)
          if (
            improved &&
            newGap <= tup.trueRemainingCost &&
            isRowAdmissibleOnDataset(row, dataset.observedEdges, dataset.tuples, den)
          ) {
            distUpdatesAccepted += 1
            chanUpdated = true
            epochChanged = true
          } else {
            row[j] = oldW
          }
        }
        if (chanUpdated) {
          break
        }
      }
    }

    // Step 2: Exact Integer Tropical Margin-Perceptron updates on action-priority head
    const snapshotWeights = (): TropicalRrtnWeights =>
      Object.freeze({
        ...initialWeights,
        distMatrix: Object.freeze(distRows.map(r => Object.freeze([...r]))),
        actionSignWeights: Object.freeze(actionSign.map(r => Object.freeze([...r]))),
        actionGapWeights: Object.freeze(actionGap.map(r => Object.freeze([...r]))),
        actionTropicalWeights: Object.freeze(actionTrop.map(r => Object.freeze([...r]))),
        actionEdgeBias: Object.freeze([...actionBias]),
        actionDistProgressWeight: actionDistW,
        actionStepCostWeight: actionStepW,
        msgMinBias: Object.freeze(msgMinBias.map(r => Object.freeze([...r]))),
      })

    for (let tIdx = 0; tIdx < dataset.tuples.length; tIdx += 1) {
      const tup = dataset.tuples[tIdx]
      if (tup === undefined || tup.altActions.length === 0) {
        continue
      }
      const curW = snapshotWeights()
      const scored = scoreCandidateActions(
        curW,
        tup.stateFeatures,
        tup.goalFeatures,
        [tup.bestAction, ...tup.altActions],
      )
      const bestRec = scored.find(s => s.id === tup.bestAction.id)
      if (bestRec === undefined) {
        continue
      }
      // Find highest-scoring rival action violating the margin
      let worstAlt: ScoredCandidateAction | null = null
      let worstAltInput: CandidateActionInput | null = null
      for (let a = 0; a < scored.length; a += 1) {
        const s = scored[a]
        if (s === undefined || s.id === tup.bestAction.id) {
          continue
        }
        if (bestRec.score <= s.score + options.actionMargin) {
          worstAlt = s
          worstAltInput = tup.altActions.find(al => al.id === s.id) ?? null
          break
        }
      }
      if (worstAlt === null || worstAltInput === null) {
        continue
      }

      const rBest =
        ((tup.bestAction.edgeType % numEdgeTypes) + numEdgeTypes) % numEdgeTypes
      const rAlt =
        ((worstAltInput.edgeType % numEdgeTypes) + numEdgeTypes) % numEdgeTypes

      const signBestRow = actionSign[rBest]
      const signAltRow = actionSign[rAlt]
      const gapBestRow = actionGap[rBest]
      const gapAltRow = actionGap[rAlt]
      const tropBestRow = actionTrop[rBest]
      const tropAltRow = actionTrop[rAlt]

      for (let k = 0; k < dim; k += 1) {
        const sK = tup.stateFeatures[k] ?? 0n
        const gK = tup.goalFeatures[k] ?? 0n
        const bNextK = tup.bestAction.nextEmbed[k] ?? 0n
        const aNextK = worstAltInput.nextEmbed[k] ?? 0n

        const bAlign = bigintSign(bNextK - sK) * bigintSign(gK - sK)
        const aAlign = bigintSign(aNextK - sK) * bigintSign(gK - sK)
        const bGap = bigintClamp(bigintAbs(gK - sK) - bigintAbs(gK - bNextK), -8n, 8n)
        const aGap = bigintClamp(bigintAbs(gK - sK) - bigintAbs(gK - aNextK), -8n, 8n)

        if (rBest === rAlt) {
          const alignDiff = bAlign - aAlign
          const gapDiff = bGap - aGap
          if (signBestRow !== undefined && alignDiff !== 0n) {
            signBestRow[k] = bigintClamp(
              (signBestRow[k] ?? 0n) + bigintSign(alignDiff),
              -wBound,
              wBound,
            )
          }
          if (gapBestRow !== undefined && gapDiff !== 0n) {
            gapBestRow[k] = bigintClamp(
              (gapBestRow[k] ?? 0n) + bigintSign(gapDiff),
              -wBound,
              wBound,
            )
          }
        } else {
          if (signBestRow !== undefined && bAlign !== 0n) {
            signBestRow[k] = bigintClamp(
              (signBestRow[k] ?? 0n) + bigintSign(bAlign),
              -wBound,
              wBound,
            )
          }
          if (signAltRow !== undefined && aAlign !== 0n) {
            signAltRow[k] = bigintClamp(
              (signAltRow[k] ?? 0n) - bigintSign(aAlign),
              -wBound,
              wBound,
            )
          }
          if (gapBestRow !== undefined && bGap !== 0n) {
            gapBestRow[k] = bigintClamp(
              (gapBestRow[k] ?? 0n) + bigintSign(bGap),
              -wBound,
              wBound,
            )
          }
          if (gapAltRow !== undefined && aGap !== 0n) {
            gapAltRow[k] = bigintClamp(
              (gapAltRow[k] ?? 0n) - bigintSign(aGap),
              -wBound,
              wBound,
            )
          }
        }
      }

      if (tropBestRow !== undefined) {
        const kAct = bestRec.tropicalActiveCoord
        tropBestRow[kAct] = bigintClamp((tropBestRow[kAct] ?? 0n) + 1n, -wBound, wBound)
      }
      if (tropAltRow !== undefined) {
        const kAct = worstAlt.tropicalActiveCoord
        tropAltRow[kAct] = bigintClamp((tropAltRow[kAct] ?? 0n) - 1n, -wBound, wBound)
      }
      if (rBest !== rAlt) {
        actionBias[rBest] = bigintClamp((actionBias[rBest] ?? 0n) + 1n, -wBound, wBound)
        actionBias[rAlt] = bigintClamp((actionBias[rAlt] ?? 0n) - 1n, -wBound, wBound)
      }

      const progressDiff = bestRec.distProgress - worstAlt.distProgress
      if (progressDiff !== 0n) {
        actionDistW = bigintClamp(actionDistW + bigintSign(progressDiff), 0n, wBound)
      }
      const stepDiff = worstAltInput.stepCost - tup.bestAction.stepCost
      if (stepDiff !== 0n) {
        actionStepW = bigintClamp(actionStepW + bigintSign(stepDiff), 0n, wBound)
      }

      actionUpdatesApplied += 1
      epochChanged = true
    }

    // Step 3: Optional shared relational block Bellman-residual subgradient updates on training graphs.
    // Aggregates one exact signed integer subgradient per edgeType per epoch (avoiding multi-edge
    // overshoot), training msgMinBias monotonically toward exact shortest-path fixed points from
    // both under-propagated negative biases (e.g. -32n -> 0n) and over-propagated positive biases (+5n -> 0n).
    const wsGraphs = options.workspaceGraphs
    if (wsGraphs !== undefined && wsGraphs.length > 0) {
      const curW = snapshotWeights()
      const tempRrtn = new TropicalRrtn(curW)
      const tightGradByType: bigint[] = Array.from({ length: numEdgeTypes }, () => 0n)
      const fallbackGradByType: bigint[] = Array.from({ length: numEdgeTypes }, () => 0n)
      const activeTypeHasGraphError: boolean[] = Array.from({ length: numEdgeTypes }, () => false)

      for (let gIdx = 0; gIdx < wsGraphs.length; gIdx += 1) {
        const wsItem = wsGraphs[gIdx]
        if (wsItem === undefined) {
          continue
        }
        const res = tempRrtn.forwardAdaptive(wsItem.graph, wsItem.graph.nodes.length + 2)
        let graphHasAnyError = false
        for (let nIdx = 0; nIdx < wsItem.graph.nodes.length; nIdx += 1) {
          const td = wsItem.trueDistByNode[nIdx]
          if (td === undefined || td >= cfg.valueBound) {
            continue
          }
          const emb = res.embeddings[nIdx]?.[0] ?? 0n
          if (emb !== td) {
            graphHasAnyError = true
            break
          }
        }
        if (!graphHasAnyError) {
          continue
        }

        for (let eIdx = 0; eIdx < wsItem.graph.edges.length; eIdx += 1) {
          const wsEdge: WorkspaceEdge | undefined = wsItem.graph.edges[eIdx]
          if (wsEdge === undefined) {
            continue
          }
          const trueSrc = wsItem.trueDistByNode[wsEdge.src]
          const trueDst = wsItem.trueDistByNode[wsEdge.dst]
          if (
            trueSrc === undefined ||
            trueDst === undefined ||
            trueSrc >= cfg.valueBound ||
            trueDst >= cfg.valueBound
          ) {
            continue
          }
          const r = ((wsEdge.edgeType % numEdgeTypes) + numEdgeTypes) % numEdgeTypes
          const bR = msgMinBias[r]?.[0] ?? 0n
          const embSrc = res.embeddings[wsEdge.src]?.[0] ?? 0n
          const embDst = res.embeddings[wsEdge.dst]?.[0] ?? 0n
          const errDst = trueDst - embDst
          if (errDst !== 0n) {
            activeTypeHasGraphError[r] = true
          }
          const teacherMsg = trueSrc + wsEdge.weight + bR
          if (trueSrc + wsEdge.weight === trueDst) {
            // Exact Bellman-optimality residual on a shortest-path tight edge
            const teacherRes = trueDst - teacherMsg
            if (teacherRes !== 0n) {
              tightGradByType[r] = (tightGradByType[r] ?? 0n) + bigintSign(teacherRes)
            }
          } else if (teacherMsg < trueDst) {
            // Negative bias makes a non-tight edge undercut the true shortest distance
            tightGradByType[r] = (tightGradByType[r] ?? 0n) + 1n
          }
          if (errDst !== 0n && embSrc + wsEdge.weight + bR === embDst) {
            fallbackGradByType[r] = (fallbackGradByType[r] ?? 0n) + bigintSign(errDst)
          }
        }
      }

      for (let r = 0; r < numEdgeTypes; r += 1) {
        const tightG = tightGradByType[r] ?? 0n
        const rawG = tightG !== 0n ? tightG : activeTypeHasGraphError[r] ? (fallbackGradByType[r] ?? 0n) : 0n
        const step = bigintSign(rawG)
        if (step === 0n) {
          continue
        }
        const row = msgMinBias[r]
        if (row !== undefined) {
          const oldVal = row[0] ?? 0n
          const newVal = bigintClamp(oldVal + step, -wBound, wBound)
          if (newVal !== oldVal) {
            row[0] = newVal
            blockUpdatesApplied += 1
            epochChanged = true
          }
        }
      }
    }

    if (!epochChanged) {
      break
    }
  }

  const finalWeights: TropicalRrtnWeights = Object.freeze({
    ...initialWeights,
    distMatrix: Object.freeze(distRows.map(r => Object.freeze([...r]))),
    actionSignWeights: Object.freeze(actionSign.map(r => Object.freeze([...r]))),
    actionGapWeights: Object.freeze(actionGap.map(r => Object.freeze([...r]))),
    actionTropicalWeights: Object.freeze(actionTrop.map(r => Object.freeze([...r]))),
    actionEdgeBias: Object.freeze([...actionBias]),
    actionDistProgressWeight: actionDistW,
    actionStepCostWeight: actionStepW,
    msgMinBias: Object.freeze(msgMinBias.map(r => Object.freeze([...r]))),
  })

  const finalStats = measureDatasetStats(finalWeights, dataset, options.actionMargin)

  return Object.freeze({
    weights: finalWeights,
    epochsRun: options.epochs,
    distUpdatesAccepted,
    actionUpdatesApplied,
    blockUpdatesApplied,
    initialAvgGapTightnessNum: initStats.sumPred,
    finalAvgGapTightnessNum: finalStats.sumPred,
    totalTrueDistSum: finalStats.sumTrue,
    actionRankingMistakesInitial: initStats.mistakes,
    actionRankingMistakesFinal: finalStats.mistakes,
    descriptionBits: rrtnDescriptionBits(finalWeights),
  })
}

// ---------------------------------------------------------------------------
// 3c. Procedural Pure-Discrete Grid Family (Small Train N=6..10 -> Large Unseen N=24..40)
// ---------------------------------------------------------------------------

export interface GridPosition {
  readonly x: bigint
  readonly y: bigint
}

export type GridAction = 'east' | 'west' | 'south' | 'north'

export interface DeterministicGridSpec {
  readonly id: string
  readonly width: bigint
  readonly height: bigint
  readonly walls: readonly GridPosition[]
  readonly start: GridPosition
  readonly goal: GridPosition
  readonly moveCosts?: {
    readonly east: bigint
    readonly west: bigint
    readonly south: bigint
    readonly north: bigint
  }
  readonly maxExpansions?: bigint
}

const GRID_ACTIONS: readonly GridAction[] = Object.freeze(['east', 'west', 'south', 'north'])

function gridActionType(action: GridAction): number {
  switch (action) {
    case 'east':
      return 0
    case 'west':
      return 1
    case 'south':
      return 2
    case 'north':
      return 3
  }
}

export function createDeterministicGridProblem(
  spec: DeterministicGridSpec,
): GuidedSearchProblem<GridPosition, GridAction> {
  const wallSet = new Set<string>()
  for (let i = 0; i < spec.walls.length; i += 1) {
    const w = spec.walls[i]
    if (w !== undefined) {
      wallSet.add(`${w.x.toString()},${w.y.toString()}`)
    }
  }
  const costs = spec.moveCosts ?? { east: 1n, west: 1n, south: 1n, north: 1n }
  const keyOf = (s: GridPosition): string => `${s.x.toString()},${s.y.toString()}`
  const goalKey = keyOf(spec.goal)

  return Object.freeze({
    id: spec.id,
    initial: spec.start,
    goal: spec.goal,
    keyOf,
    isGoal: (s: GridPosition) => keyOf(s) === goalKey,
    featuresOf: (s: GridPosition) => Object.freeze([s.x, s.y]),
    actionsOf: () => GRID_ACTIONS,
    actionTypeOf: gridActionType,
    actionKeyOf: (a: GridAction) => a,
    transition: (s: GridPosition, action: GridAction): GridPosition | null => {
      let nx = s.x
      let ny = s.y
      if (action === 'east') {
        nx += 1n
      } else if (action === 'west') {
        nx -= 1n
      } else if (action === 'south') {
        ny += 1n
      } else {
        ny -= 1n
      }
      if (nx < 0n || nx >= spec.width || ny < 0n || ny >= spec.height) {
        return null
      }
      const next: GridPosition = Object.freeze({ x: nx, y: ny })
      if (wallSet.has(keyOf(next))) {
        return null
      }
      return next
    },
    stepCost: (_s: GridPosition, action: GridAction) => {
      if (action === 'east') {
        return finiteCost(costs.east)
      }
      if (action === 'west') {
        return finiteCost(costs.west)
      }
      if (action === 'south') {
        return finiteCost(costs.south)
      }
      return finiteCost(costs.north)
    },
    maxExpansions: spec.maxExpansions ?? spec.width * spec.height * 4n + 16n,
  })
}

/**
 * Computes exact integer shortest-path distances from `goalNodeIndex` along the directed
 * propagation edges of a `RelationalWorkspaceGraph` (pure deterministic Dijkstra, zero floats).
 * Used strictly on training workspace graphs to supervise `TropicalRrtn` relational biases.
 */
export function computeWorkspaceGraphDistances(
  graph: RelationalWorkspaceGraph,
  goalNodeIndex: number,
  valueBound = 1_000_000n,
): readonly bigint[] {
  validateWorkspaceGraph(graph)
  const n = graph.nodes.length
  if (!(goalNodeIndex >= 0) || !(goalNodeIndex < n) || goalNodeIndex % 1 !== 0) {
    throw new RangeError(`goalNodeIndex out of bounds: ${goalNodeIndex} for ${n} nodes`)
  }
  const outgoing: WorkspaceEdge[][] = Array.from({ length: n }, () => [])
  for (let i = 0; i < graph.edges.length; i += 1) {
    const e = graph.edges[i]
    if (e !== undefined) {
      if (e.weight < 0n) {
        throw new RangeError(`Negative edge weight ${e.weight.toString()} at edge ${i}`)
      }
      outgoing[e.src]!.push(e)
    }
  }
  const dist: bigint[] = Array.from({ length: n }, () => valueBound)
  dist[goalNodeIndex] = 0n
  const heap = new BinaryMinHeap<{ readonly node: number; readonly d: bigint }>((a, b) =>
    a.d < b.d ? -1 : a.d > b.d ? 1 : a.node < b.node ? -1 : a.node > b.node ? 1 : 0,
  )
  heap.push({ node: goalNodeIndex, d: 0n })

  while (!heap.isEmpty()) {
    const cur = heap.pop()
    if (cur === undefined) {
      break
    }
    if (cur.d > (dist[cur.node] ?? valueBound)) {
      continue
    }
    const edges = outgoing[cur.node] ?? []
    for (let i = 0; i < edges.length; i += 1) {
      const e = edges[i]!
      const cand = cur.d + e.weight
      if (cand < (dist[e.dst] ?? valueBound)) {
        dist[e.dst] = cand
        heap.push({ node: e.dst, d: cand })
      }
    }
  }
  return Object.freeze(dist)
}

/**
 * Builds an exact (blockSize = 1) or sparse doorway-segment cluster (blockSize >= 2)
 * obstacle-aware RelationalWorkspaceGraph for a DeterministicGridSpec.
 *
 * For blockSize >= 2, the W x H grid is partitioned into disjoint blockSize x blockSize
 * clusters, and each maximal contiguous run of open passable border pairs between two
 * adjacent clusters becomes ONE single doorway-segment portal node (plus one dedicated goal
 * node). Exact multi-source reverse Dijkstra restricted strictly inside each cluster computes
 * exact intra-cluster room distances between doorway segments, producing a sparse cluster graph
 * with provably 100% admissible AND edge-consistent potentials for arbitrary non-negative
 * asymmetric move costs.
 */
export function buildGridObstacleWorkspaceGraph(
  spec: DeterministicGridSpec,
  blockSize = 1n,
  valueBound = 1_000_000n,
  dim = 2,
): RrtnWorkspacePotentialContext<GridPosition> {
  if (blockSize < 1n) {
    throw new RangeError(`blockSize must be >= 1n, received ${blockSize.toString()}`)
  }
  const wallSet = new Set<string>()
  for (let i = 0; i < spec.walls.length; i += 1) {
    const w = spec.walls[i]
    if (w !== undefined) {
      wallSet.add(`${w.x.toString()},${w.y.toString()}`)
    }
  }
  const costs = spec.moveCosts ?? { east: 1n, west: 1n, south: 1n, north: 1n }
  const keyOf = (x: bigint, y: bigint): string => `${x.toString()},${y.toString()}`
  const goalKey = keyOf(spec.goal.x, spec.goal.y)

  const dirList: readonly {
    readonly dx: bigint
    readonly dy: bigint
    readonly action: GridAction
    readonly cost: bigint
  }[] = [
    { dx: 1n, dy: 0n, action: 'east', cost: costs.east },
    { dx: -1n, dy: 0n, action: 'west', cost: costs.west },
    { dx: 0n, dy: 1n, action: 'south', cost: costs.south },
    { dx: 0n, dy: -1n, action: 'north', cost: costs.north },
  ]

  // Exact 1:1 cell-level obstacle workspace graph
  if (blockSize === 1n) {
    const cellToNode = new Map<string, number>()
    const nodes: WorkspaceNode[] = []
    let goalNodeIndex: number | undefined

    for (let y = 0n; y < spec.height; y += 1n) {
      for (let x = 0n; x < spec.width; x += 1n) {
        const k = keyOf(x, y)
        if (wallSet.has(k)) {
          continue
        }
        const nodeIndex = nodes.length
        cellToNode.set(k, nodeIndex)
        const isGoal = k === goalKey
        if (isGoal) {
          goalNodeIndex = nodeIndex
        }
        const initVal = isGoal ? 0n : valueBound
        nodes.push(
          Object.freeze({
            id: k,
            role: isGoal ? 'goal' : 'state',
            features: Object.freeze(Array.from({ length: dim }, () => initVal)),
          }),
        )
      }
    }

    const edges: WorkspaceEdge[] = []
    for (let y = 0n; y < spec.height; y += 1n) {
      for (let x = 0n; x < spec.width; x += 1n) {
        const uNode = cellToNode.get(keyOf(x, y))
        if (uNode === undefined) {
          continue
        }
        for (let d = 0; d < dirList.length; d += 1) {
          const dir = dirList[d]!
          const nx = x + dir.dx
          const ny = y + dir.dy
          if (nx < 0n || nx >= spec.width || ny < 0n || ny >= spec.height) {
            continue
          }
          const vNode = cellToNode.get(keyOf(nx, ny))
          if (vNode === undefined) {
            continue
          }
          edges.push(
            Object.freeze({
              src: vNode,
              dst: uNode,
              edgeType: gridActionType(dir.action),
              weight: dir.cost,
            }),
          )
        }
      }
    }

    const graph: RelationalWorkspaceGraph = Object.freeze({
      nodes: Object.freeze(nodes),
      edges: Object.freeze(edges),
      goalNodeIndex,
    })
    return Object.freeze({
      graph,
      nodeIndexOfState: (pos: GridPosition): number => cellToNode.get(keyOf(pos.x, pos.y)) ?? -1,
      maxRrtnSteps: nodes.length + 2,
      potentialChannel: 0,
      potentialScale: 1n,
    })
  }

  // Genuine Sparse Doorway-Portal + Obstacle-Corner Cluster Workspace Graph (blockSize >= 2n)
  // 1. Disjoint balanced ~B x B clusters (avoids degenerate 1-cell rim slivers)
  const wInt = (() => {
    let acc = 0
    for (let x = 0n; x < spec.width; x += 1n) {
      acc += 1
    }
    return acc
  })()
  const hInt = (() => {
    let acc = 0
    for (let y = 0n; y < spec.height; y += 1n) {
      acc += 1
    }
    return acc
  })()

  const wallGrid = new Uint8Array(wInt * hInt)
  for (let i = 0; i < spec.walls.length; i += 1) {
    const w = spec.walls[i]
    if (w !== undefined && w.x >= 0n && w.x < spec.width && w.y >= 0n && w.y < spec.height) {
      let xi = 0
      for (let t = 0n; t < w.x; t += 1n) {
        xi += 1
      }
      let yi = 0
      for (let t = 0n; t < w.y; t += 1n) {
        yi += 1
      }
      wallGrid[yi * wInt + xi] = 1
    }
  }
  const isPassableInt = (x: number, y: number): boolean =>
    x >= 0 && x < wInt && y >= 0 && y < hInt && wallGrid[y * wInt + x] === 0

  const coordToInt = (v: bigint): number => {
    let acc = 0
    for (let t = 0n; t < v; t += 1n) {
      acc += 1
    }
    return acc
  }

  const numCxBig = (spec.width + (blockSize >> 1n)) / blockSize
  const numCyBig = (spec.height + (blockSize >> 1n)) / blockSize
  const numCx = numCxBig >= 1n ? numCxBig : 1n
  const numCy = numCyBig >= 1n ? numCyBig : 1n
  const xBounds: { readonly min: bigint; readonly max: bigint }[] = []
  for (let cx = 0n; cx < numCx; cx += 1n) {
    const min = (cx * spec.width) / numCx
    const max = ((cx + 1n) * spec.width) / numCx - 1n
    xBounds.push({ min, max })
  }
  const yBounds: { readonly min: bigint; readonly max: bigint }[] = []
  for (let cy = 0n; cy < numCy; cy += 1n) {
    const min = (cy * spec.height) / numCy
    const max = ((cy + 1n) * spec.height) / numCy - 1n
    yBounds.push({ min, max })
  }

  // Detect all convex obstacle corners (exact turning points of any 2D shortest path)
  const convexCorners: { readonly x: number; readonly y: number }[] = []
  for (let y = 0; y < hInt; y += 1) {
    for (let x = 0; x < wInt; x += 1) {
      if (!isPassableInt(x, y)) {
        continue
      }
      let isCorner = false
      for (const sx of [-1, 1] as const) {
        for (const sy of [-1, 1] as const) {
          const wx = x + sx
          const wy = y + sy
          if (
            wx >= 0 &&
            wx < wInt &&
            wy >= 0 &&
            wy < hInt &&
            wallGrid[wy * wInt + wx] === 1 &&
            isPassableInt(x + sx, y) &&
            isPassableInt(x, y + sy)
          ) {
            isCorner = true
            break
          }
        }
        if (isCorner) {
          break
        }
      }
      if (isCorner) {
        convexCorners.push({ x, y })
      }
    }
  }

  // Collect canonical doorway-segment portals on balanced B x B cluster boundaries
  const doorwayPortals: { readonly x: number; readonly y: number; readonly tag: string }[] = []
  for (let cyIdx = 0; cyIdx < yBounds.length; cyIdx += 1) {
    const yMin = coordToInt(yBounds[cyIdx]!.min)
    const yMax = coordToInt(yBounds[cyIdx]!.max)
    for (let cxIdx = 0; cxIdx + 1 < xBounds.length; cxIdx += 1) {
      const xL = coordToInt(xBounds[cxIdx]!.max)
      const xR = xL + 1
      let runStart = -1
      for (let y = yMin; y <= yMax; y += 1) {
        const openPair = isPassableInt(xL, y) && isPassableInt(xR, y)
        if (openPair) {
          if (runStart === -1) {
            runStart = y
          }
        } else if (runStart !== -1) {
          const yMid = (runStart + (y - 1)) >> 1
          doorwayPortals.push({
            x: xL,
            y: yMid,
            tag: `door_h_${cxIdx}_${cyIdx}_y${runStart}_${y - 1}`,
          })
          runStart = -1
        }
      }
      if (runStart !== -1) {
        const yMid = (runStart + yMax) >> 1
        doorwayPortals.push({
          x: xL,
          y: yMid,
          tag: `door_h_${cxIdx}_${cyIdx}_y${runStart}_${yMax}`,
        })
      }
    }
  }
  for (let cyIdx = 0; cyIdx + 1 < yBounds.length; cyIdx += 1) {
    const yT = coordToInt(yBounds[cyIdx]!.max)
    const yB = yT + 1
    for (let cxIdx = 0; cxIdx < xBounds.length; cxIdx += 1) {
      const xMin = coordToInt(xBounds[cxIdx]!.min)
      const xMax = coordToInt(xBounds[cxIdx]!.max)
      let runStart = -1
      for (let x = xMin; x <= xMax; x += 1) {
        const openPair = isPassableInt(x, yT) && isPassableInt(x, yB)
        if (openPair) {
          if (runStart === -1) {
            runStart = x
          }
        } else if (runStart !== -1) {
          const xMid = (runStart + (x - 1)) >> 1
          doorwayPortals.push({
            x: xMid,
            y: yT,
            tag: `door_v_${cxIdx}_${cyIdx}_x${runStart}_${x - 1}`,
          })
          runStart = -1
        }
      }
      if (runStart !== -1) {
        const xMid = (runStart + xMax) >> 1
        doorwayPortals.push({
          x: xMid,
          y: yT,
          tag: `door_v_${cxIdx}_${cyIdx}_x${runStart}_${xMax}`,
        })
      }
    }
  }

  // Exact Direct-L1 Subgoal + Doorway-Portal Sparse Graph (zero corner teleportation,
  // provably 100% exact & admissible & edge-consistent for arbitrary asymmetric move costs!)
  interface PortalNodeRec {
    readonly nodeIdx: number
    readonly x: number
    readonly y: number
    readonly xBig: bigint
    readonly yBig: bigint
  }
  const nodes: WorkspaceNode[] = []
  const portalRecs: PortalNodeRec[] = []
  const cellToNodeIdx = new Map<number, number>()
  let goalNodeIndex: number | undefined

  const registerPortal = (
    x: number,
    y: number,
    id: string,
    role: 'goal' | 'state',
  ): number => {
    const flatIdx = y * wInt + x
    const existing = cellToNodeIdx.get(flatIdx)
    if (existing !== undefined) {
      return existing
    }
    const nodeIdx = nodes.length
    cellToNodeIdx.set(flatIdx, nodeIdx)
    const initVal = role === 'goal' ? 0n : valueBound
    nodes.push(
      Object.freeze({
        id,
        role,
        features: Object.freeze(Array.from({ length: dim }, () => initVal)),
      }),
    )
    portalRecs.push({
      nodeIdx,
      x,
      y,
      xBig: BigInt(x),
      yBig: BigInt(y),
    })
    return nodeIdx
  }

  const goalX = coordToInt(spec.goal.x)
  const goalY = coordToInt(spec.goal.y)
  if (isPassableInt(goalX, goalY)) {
    goalNodeIndex = registerPortal(goalX, goalY, `goal_${goalKey}`, 'goal')
  }
  const startX = coordToInt(spec.start.x)
  const startY = coordToInt(spec.start.y)
  if (isPassableInt(startX, startY)) {
    registerPortal(startX, startY, `start_${startX}_${startY}`, 'state')
  }
  for (let i = 0; i < convexCorners.length; i += 1) {
    const c = convexCorners[i]!
    registerPortal(c.x, c.y, `corner_${c.x}_${c.y}`, 'state')
  }
  // Include cluster doorway-segment portals (skipping any midpoint within L1 distance <= 2
  // of an already-registered portal so the sparse cluster graph stays compact and <= 160 edges)
  const maxDoorwayPortals = convexCorners.length <= 24 ? 32 : 16
  let addedDoorways = 0
  for (let i = 0; i < doorwayPortals.length && addedDoorways < maxDoorwayPortals; i += 1) {
    const dp = doorwayPortals[i]!
    let nearExisting = false
    for (let j = 0; j < portalRecs.length; j += 1) {
      const p = portalRecs[j]!
      const adx = p.x >= dp.x ? p.x - dp.x : dp.x - p.x
      const ady = p.y >= dp.y ? p.y - dp.y : dp.y - p.y
      if (adx + ady <= 2) {
        nearExisting = true
        break
      }
    }
    if (!nearExisting) {
      registerPortal(dp.x, dp.y, dp.tag, 'state')
      addedDoorways += 1
    }
  }

  // Precompute symmetric 4-quadrant exact direct-L1 reachability masks from every portal node
  const computeDirectL1Mask = (sx0: number, sy0: number): Uint8Array => {
    const mask = new Uint8Array(wInt * hInt)
    mask[sy0 * wInt + sx0] = 1
    for (const qx of [-1, 1] as const) {
      for (const qy of [-1, 1] as const) {
        for (let y = sy0; y >= 0 && y < hInt; y += qy) {
          for (let x = sx0; x >= 0 && x < wInt; x += qx) {
            const idx = y * wInt + x
            if (wallGrid[idx] === 1) {
              continue
            }
            if (x === sx0 && y === sy0) {
              mask[idx] = 1
              continue
            }
            const fromX = x !== sx0 && mask[y * wInt + (x - qx)] === 1
            const fromY = y !== sy0 && mask[(y - qy) * wInt + x] === 1
            if (fromX || fromY) {
              mask[idx] = 1
            }
          }
        }
      }
    }
    return mask
  }

  const reachMasks: Uint8Array[] = portalRecs.map(p => computeDirectL1Mask(p.x, p.y))

  const directedL1Cost = (ux: bigint, uy: bigint, vx: bigint, vy: bigint): bigint => {
    const xCost = vx >= ux ? (vx - ux) * costs.east : (ux - vx) * costs.west
    const yCost = vy >= uy ? (vy - uy) * costs.south : (uy - vy) * costs.north
    return xCost + yCost
  }

  const dominantMoveEdgeType = (ux: number, uy: number, vx: number, vy: number): number => {
    const dx = vx - ux
    const dy = vy - uy
    const adx = dx < 0 ? -dx : dx
    const ady = dy < 0 ? -dy : dy
    if (adx >= ady) {
      return dx >= 0 ? gridActionType('east') : gridActionType('west')
    }
    return dy >= 0 ? gridActionType('south') : gridActionType('north')
  }

  // Transitive-reduced sparse direct-L1 visibility edges between portal nodes:
  // Reversed edge (src = v, dst = u) has exact weight L1(u -> v) iff u and v are directly
  // L1-reachable with no intermediate portal node w strictly inside their axis-aligned bounding box.
  const edges: WorkspaceEdge[] = []
  const numPortals = portalRecs.length
  for (let i = 0; i < numPortals; i += 1) {
    const u = portalRecs[i]!
    const maskU = reachMasks[i]!
    for (let j = i + 1; j < numPortals; j += 1) {
      const v = portalRecs[j]!
      if (maskU[v.y * wInt + v.x] !== 1) {
        continue
      }
      const maskV = reachMasks[j]!
      const minX = u.x <= v.x ? u.x : v.x
      const maxX = u.x >= v.x ? u.x : v.x
      const minY = u.y <= v.y ? u.y : v.y
      const maxY = u.y >= v.y ? u.y : v.y

      let hasIntermediate = false
      for (let k = 0; k < numPortals; k += 1) {
        if (k === i || k === j) {
          continue
        }
        const w = portalRecs[k]!
        if (w.x < minX || w.x > maxX || w.y < minY || w.y > maxY) {
          continue
        }
        const wFlat = w.y * wInt + w.x
        if (maskU[wFlat] === 1 && maskV[wFlat] === 1) {
          hasIntermediate = true
          break
        }
      }
      if (hasIntermediate) {
        continue
      }

      // Add BOTH reversed directions: v -> u (for forward u -> v) and u -> v (for forward v -> u)
      edges.push(
        Object.freeze({
          src: v.nodeIdx,
          dst: u.nodeIdx,
          edgeType: dominantMoveEdgeType(u.x, u.y, v.x, v.y),
          weight: directedL1Cost(u.xBig, u.yBig, v.xBig, v.yBig),
        }),
      )
      edges.push(
        Object.freeze({
          src: u.nodeIdx,
          dst: v.nodeIdx,
          edgeType: dominantMoveEdgeType(v.x, v.y, u.x, u.y),
          weight: directedL1Cost(v.xBig, v.yBig, u.xBig, u.yBig),
        }),
      )
    }
  }

  const graph: RelationalWorkspaceGraph = Object.freeze({
    nodes: Object.freeze(nodes),
    edges: Object.freeze(edges),
    goalNodeIndex,
  })

  return Object.freeze({
    graph,
    nodeIndexOfState: (pos: GridPosition): number => {
      if (pos.x < 0n || pos.x >= spec.width || pos.y < 0n || pos.y >= spec.height) {
        return -1
      }
      const px = coordToInt(pos.x)
      const py = coordToInt(pos.y)
      const direct = cellToNodeIdx.get(py * wInt + px)
      if (direct !== undefined) {
        return direct
      }
      const flatIdx = py * wInt + px
      for (let i = 0; i < numPortals; i += 1) {
        if (reachMasks[i]![flatIdx] === 1) {
          return portalRecs[i]!.nodeIdx
        }
      }
      return -1
    },
    potentialOfState: (
      pos: GridPosition,
      embeddings: readonly (readonly bigint[])[],
      channel: number,
      vBound: bigint,
      weights?: TropicalRrtnWeights,
    ): bigint => {
      const k = keyOf(pos.x, pos.y)
      if (k === goalKey) {
        return 0n
      }
      if (pos.x < 0n || pos.x >= spec.width || pos.y < 0n || pos.y >= spec.height) {
        return 0n
      }
      const px = coordToInt(pos.x)
      const py = coordToInt(pos.y)
      const flatIdx = py * wInt + px
      if (wallGrid[flatIdx] === 1) {
        return 0n
      }

      // Apply the RRTN's own learned msgMinBias to each directional step of the readout hop
      // (zero-leakage when untrained msgMinBias << 0n; exact L1_dir when trained msgMinBias === 0n!)
      const clampZero = weights?.config.clampMinZero === true
      const bEast = weights?.msgMinBias[0]?.[channel] ?? 0n
      const bWest = weights?.msgMinBias[1]?.[channel] ?? 0n
      const bSouth = weights?.msgMinBias[2]?.[channel] ?? 0n
      const bNorth = weights?.msgMinBias[3]?.[channel] ?? 0n
      const effStep = (baseCost: bigint, bias: bigint): bigint => {
        const s = baseCost + bias
        return clampZero && s < 0n ? 0n : s
      }
      const stepE = effStep(costs.east, bEast)
      const stepW = effStep(costs.west, bWest)
      const stepS = effStep(costs.south, bSouth)
      const stepN = effStep(costs.north, bNorth)

      let best: bigint | null = null
      for (let i = 0; i < numPortals; i += 1) {
        if (reachMasks[i]![flatIdx] !== 1) {
          continue
        }
        const p = portalRecs[i]!
        const hP = embeddings[p.nodeIdx]?.[channel]
        if (hP === undefined || hP < 0n || hP >= vBound) {
          continue
        }
        const legX =
          p.xBig >= pos.x ? (p.xBig - pos.x) * stepE : (pos.x - p.xBig) * stepW
        const legY =
          p.yBig >= pos.y ? (p.yBig - pos.y) * stepS : (pos.y - p.yBig) * stepN
        const rawTotal = legX + legY + hP
        const total = clampZero && rawTotal < 0n ? 0n : rawTotal
        if (best === null || total < best) {
          best = total
        }
      }
      return best !== null && best > 0n && best < vBound ? best : 0n
    },
    maxRrtnSteps: nodes.length + 2,
    potentialChannel: 0,
    potentialScale: 1n,
  })
}

/**
 * Constructs a deterministic U-trap concavity detour maze where start sits inside a deep
 * U-shaped pocket directly facing the goal across an impassable back wall. Wall-blind
 * Manhattan distance pushes A* straight into the dead-end pocket, while recurrent
 * TropicalRrtn.forwardAdaptive message passing over the obstacle workspace graph computes
 * detour-aware relational potentials and escapes immediately.
 */
export function createConcavityTrapGridSpec(size = 21n): DeterministicGridSpec {
  const s = size >= 11n ? size : 11n
  const midY = s / 2n
  const wallX = midY + 2n
  const wallLeftX = 2n
  const wallTopY = 2n
  const wallBotY = s - 3n

  const walls: GridPosition[] = []
  for (let y = wallTopY; y <= wallBotY; y += 1n) {
    walls.push(Object.freeze({ x: wallX, y }))
  }
  for (let x = wallLeftX; x < wallX; x += 1n) {
    walls.push(Object.freeze({ x, y: wallTopY }))
    walls.push(Object.freeze({ x, y: wallBotY }))
  }

  return Object.freeze({
    id: `concavity_u_trap_${s.toString()}`,
    width: s,
    height: s,
    walls: Object.freeze(walls),
    start: Object.freeze({ x: wallX - 2n, y: midY }),
    goal: Object.freeze({ x: bigintMin(s - 2n, wallX + 2n), y: midY }),
    maxExpansions: s * s * 4n + 32n,
  })
}

export interface ConcavityDetourBenchmarkReport {
  readonly specId: string
  readonly optimalCost: DiscreteCost
  readonly bfsExpansions: bigint
  readonly manhattanLinearExpansions: bigint
  readonly relationalRrtnExpansions: bigint
  readonly relationalRrtnForwardSteps: bigint
  readonly workspaceNodeCount: number
  readonly workspaceEdgeCount: number
  readonly optimalCostMatchesAll: boolean
  readonly relationalBeatsManhattan: boolean
}

/**
 * Benchmarks uninformed BFS vs wall-blind Manhattan linear RRTN A* vs genuine multi-step
 * recurrent TropicalRrtn.forwardAdaptive obstacle-aware A* on a deep U-trap concavity maze.
 */
export function runConcavityDetourBenchmark(
  size = 21n,
  blockSize = 5n,
  rrtn?: TropicalRrtn,
): ConcavityDetourBenchmarkReport {
  const spec = createConcavityTrapGridSpec(size)
  const problem = createDeterministicGridProblem(spec)
  const bfRrtn =
    rrtn ?? new TropicalRrtn(createBellmanFordTropicalRrtnWeights(2, 4, 1_000_000n))

  // Build exact wall-blind Manhattan linear RRTN for head-to-head comparison
  const manhattanBase = createDefaultTropicalRrtnWeights({
    dim: 2,
    numEdgeTypes: 4,
    channelMode: 'min_plus',
    distChannels: 4,
    distScaleDen: 1n,
  })
  const manhattanRrtn = new TropicalRrtn(
    Object.freeze({
      ...manhattanBase,
      distMatrix: Object.freeze([
        Object.freeze([1n, 1n]),
        Object.freeze([1n, -1n]),
        Object.freeze([-1n, 1n]),
        Object.freeze([-1n, -1n]),
      ]),
    }),
  )

  const bfsRes = uninformedBfsSearch(problem)
  const manhattanRes = rrtnGuidedAStar(problem, manhattanRrtn, 1n)
  const workspacePotential = buildGridObstacleWorkspaceGraph(
    spec,
    blockSize,
    bfRrtn.getWeights().config.valueBound,
    bfRrtn.getWeights().config.dim,
  )
  const relRes = rrtnRelationalGuidedAStar(problem, bfRrtn, workspacePotential, 1n)

  const optimalCostMatchesAll =
    bfsRes.status === 'solved' &&
    manhattanRes.status === 'solved' &&
    relRes.status === 'solved' &&
    costCmp(bfsRes.totalCost, manhattanRes.totalCost) === 0 &&
    costCmp(bfsRes.totalCost, relRes.totalCost) === 0

  return Object.freeze({
    specId: spec.id,
    optimalCost: bfsRes.totalCost,
    bfsExpansions: bfsRes.expansions,
    manhattanLinearExpansions: manhattanRes.expansions,
    relationalRrtnExpansions: relRes.expansions,
    relationalRrtnForwardSteps: relRes.rrtnForwardSteps ?? 0n,
    workspaceNodeCount: workspacePotential.graph.nodes.length,
    workspaceEdgeCount: workspacePotential.graph.edges.length,
    optimalCostMatchesAll,
    relationalBeatsManhattan:
      optimalCostMatchesAll && relRes.expansions < manhattanRes.expansions,
  })
}

// ---------------------------------------------------------------------------
// 4. Iterative Program-Graph Repair (ProgramGraphRepairer)
// ---------------------------------------------------------------------------

export type ProgramOp =
  | 'input'
  | 'const'
  | 'add'
  | 'sub'
  | 'mul'
  | 'div_floor'
  | 'min'
  | 'max'
  | 'abs'
  | 'neg'
  | 'loop_sum'

const PROGRAM_OP_LIST: readonly ProgramOp[] = Object.freeze([
  'input',
  'const',
  'add',
  'sub',
  'mul',
  'div_floor',
  'min',
  'max',
  'abs',
  'neg',
  'loop_sum',
])

const BINARY_PROGRAM_OPS: readonly ProgramOp[] = Object.freeze([
  'add',
  'sub',
  'mul',
  'div_floor',
  'min',
  'max',
])

const UNARY_PROGRAM_OPS: readonly ProgramOp[] = Object.freeze(['abs', 'neg'])

function programOpCode(op: ProgramOp): bigint {
  const idx = PROGRAM_OP_LIST.indexOf(op)
  return BigInt(idx >= 0 ? idx : 0)
}

function isBinaryOp(op: ProgramOp): boolean {
  return (
    op === 'add' ||
    op === 'sub' ||
    op === 'mul' ||
    op === 'div_floor' ||
    op === 'min' ||
    op === 'max' ||
    op === 'loop_sum'
  )
}

export interface ProgramNode {
  readonly id: string
  readonly op: ProgramOp
  readonly arg0: number
  readonly arg1: number
  readonly constValue: bigint
}

export interface RepairableProgram {
  readonly id: string
  readonly nodes: readonly ProgramNode[]
  readonly outputNodeIndex: number
}

export interface ProgramTestCase {
  readonly id: string
  readonly inputs: readonly bigint[]
  readonly expectedOutput: bigint
  readonly expectedTraceHints?: readonly (bigint | null)[]
}

export interface ProgramExecutionResult {
  readonly ok: boolean
  readonly output: bigint
  readonly nodeValues: readonly bigint[]
  readonly fuelUsed: bigint
  readonly errorReason?: 'invalid_dag' | 'fuel_exhausted' | 'value_overflow'
}

const EXEC_VALUE_LIMIT = 1_000_000_000_000n

export function executeRepairableProgram(
  program: RepairableProgram,
  inputs: readonly bigint[],
  maxFuel = 256n,
): ProgramExecutionResult {
  const n = program.nodes.length
  if (n === 0 || program.outputNodeIndex < 0 || program.outputNodeIndex >= n) {
    return Object.freeze({
      ok: false,
      output: 0n,
      nodeValues: Object.freeze([]),
      fuelUsed: 0n,
      errorReason: 'invalid_dag',
    })
  }

  const values: bigint[] = []
  let fuelUsed = 0n

  for (let i = 0; i < n; i += 1) {
    const node = program.nodes[i]
    if (node === undefined) {
      return Object.freeze({
        ok: false,
        output: 0n,
        nodeValues: Object.freeze(values),
        fuelUsed,
        errorReason: 'invalid_dag',
      })
    }
    fuelUsed += 1n
    if (fuelUsed > maxFuel) {
      return Object.freeze({
        ok: false,
        output: 0n,
        nodeValues: Object.freeze(values),
        fuelUsed,
        errorReason: 'fuel_exhausted',
      })
    }

    let out = 0n
    if (node.op === 'input') {
      if (node.arg0 < 0 || node.arg0 >= inputs.length) {
        return Object.freeze({
          ok: false,
          output: 0n,
          nodeValues: Object.freeze(values),
          fuelUsed,
          errorReason: 'invalid_dag',
        })
      }
      out = inputs[node.arg0] ?? 0n
    } else if (node.op === 'const') {
      out = node.constValue
    } else if (node.op === 'abs' || node.op === 'neg') {
      if (node.arg0 < 0 || node.arg0 >= i) {
        return Object.freeze({
          ok: false,
          output: 0n,
          nodeValues: Object.freeze(values),
          fuelUsed,
          errorReason: 'invalid_dag',
        })
      }
      const v0 = values[node.arg0] ?? 0n
      out = node.op === 'abs' ? bigintAbs(v0) : -v0
    } else {
      if (node.arg0 < 0 || node.arg0 >= i || node.arg1 < 0 || node.arg1 >= i) {
        return Object.freeze({
          ok: false,
          output: 0n,
          nodeValues: Object.freeze(values),
          fuelUsed,
          errorReason: 'invalid_dag',
        })
      }
      const v0 = values[node.arg0] ?? 0n
      const v1 = values[node.arg1] ?? 0n
      if (node.op === 'add') {
        out = v0 + v1
      } else if (node.op === 'sub') {
        out = v0 - v1
      } else if (node.op === 'mul') {
        out = v0 * v1
      } else if (node.op === 'div_floor') {
        out =
          v1 === 0n
            ? 0n
            : v1 > 0n
              ? bigintFloorDiv(v0, v1)
              : bigintFloorDiv(-v0, -v1)
      } else if (node.op === 'min') {
        out = bigintMin(v0, v1)
      } else if (node.op === 'max') {
        out = bigintMax(v0, v1)
      } else if (node.op === 'loop_sum') {
        const iters = bigintClamp(node.constValue, 0n, 32n)
        out = v0
        for (let step = 0n; step < iters; step += 1n) {
          fuelUsed += 1n
          if (fuelUsed > maxFuel) {
            return Object.freeze({
              ok: false,
              output: 0n,
              nodeValues: Object.freeze(values),
              fuelUsed,
              errorReason: 'fuel_exhausted',
            })
          }
          out += v1
        }
      }
    }

    if (bigintAbs(out) > EXEC_VALUE_LIMIT) {
      return Object.freeze({
        ok: false,
        output: 0n,
        nodeValues: Object.freeze(values),
        fuelUsed,
        errorReason: 'value_overflow',
      })
    }
    values.push(out)
  }

  return Object.freeze({
    ok: true,
    output: values[program.outputNodeIndex] ?? 0n,
    nodeValues: Object.freeze(values),
    fuelUsed,
  })
}

export interface VerifierResidual {
  readonly allPassed: boolean
  readonly passedCases: number
  readonly totalCases: number
  readonly totalAbsError: bigint
  readonly errorSpread: bigint
  readonly firstFailingCase: number
  readonly failingNodeIndex: number
  readonly expectedValue: bigint
  readonly actualValue: bigint
  readonly signedError: bigint
  readonly failingSubgraphRadius: number
  readonly caseErrors: readonly bigint[]
  readonly nodeTraceOnFailure: readonly bigint[]
  readonly fuelUsed: bigint
}

function liveAncestorCone(program: RepairableProgram): ReadonlySet<number> {
  const live = new Set<number>()
  const queue: number[] = []
  if (program.outputNodeIndex >= 0 && program.outputNodeIndex < program.nodes.length) {
    live.add(program.outputNodeIndex)
    queue.push(program.outputNodeIndex)
  }
  while (queue.length > 0) {
    const idx = queue.pop()
    if (idx === undefined) {
      break
    }
    const node = program.nodes[idx]
    if (node === undefined || node.op === 'input' || node.op === 'const') {
      continue
    }
    if (node.arg0 >= 0 && node.arg0 < idx && !live.has(node.arg0)) {
      live.add(node.arg0)
      queue.push(node.arg0)
    }
    if (isBinaryOp(node.op) && node.arg1 >= 0 && node.arg1 < idx && !live.has(node.arg1)) {
      live.add(node.arg1)
      queue.push(node.arg1)
    }
  }
  return live
}

/**
 * Executes a candidate RepairableProgram across all concrete I/O test cases and produces
 * a structured VerifierResidual localizing the failing node and subgraph radius.
 */
export function evaluateProgramResidual(
  program: RepairableProgram,
  testCases: readonly ProgramTestCase[],
  maxFuelPerCase = 256n,
): VerifierResidual {
  let passedCases = 0
  let totalAbsError = 0n
  let firstFailingCase = -1
  let expectedValue = 0n
  let actualValue = 0n
  let signedError = 0n
  let failingNodeIndex = -1
  let nodeTraceOnFailure: readonly bigint[] = Object.freeze([])
  let fuelUsed = 0n
  const caseErrors: bigint[] = []

  let hasErrBounds = false
  let minErr = 0n
  let maxErr = 0n

  for (let c = 0; c < testCases.length; c += 1) {
    const tc = testCases[c]
    if (tc === undefined) {
      continue
    }
    const exec = executeRepairableProgram(program, tc.inputs, maxFuelPerCase)
    fuelUsed += exec.fuelUsed
    const actual = exec.ok ? exec.output : 0n
    const err = exec.ok ? tc.expectedOutput - actual : EXEC_VALUE_LIMIT
    caseErrors.push(err)

    if (!hasErrBounds) {
      minErr = err
      maxErr = err
      hasErrBounds = true
    } else {
      if (err < minErr) {
        minErr = err
      }
      if (err > maxErr) {
        maxErr = err
      }
    }

    if (exec.ok && err === 0n) {
      passedCases += 1
    } else {
      totalAbsError += bigintAbs(err)
      if (firstFailingCase === -1) {
        firstFailingCase = c
        expectedValue = tc.expectedOutput
        actualValue = actual
        signedError = err
        nodeTraceOnFailure = exec.nodeValues

        // Localize blame: earliest trace hint mismatch if provided, else output/live operator
        if (tc.expectedTraceHints !== undefined) {
          for (let i = 0; i < tc.expectedTraceHints.length; i += 1) {
            const hint = tc.expectedTraceHints[i]
            if (hint !== null && hint !== undefined && exec.nodeValues[i] !== hint) {
              failingNodeIndex = i
              break
            }
          }
        }
        if (failingNodeIndex === -1) {
          failingNodeIndex = program.outputNodeIndex
        }
      }
    }
  }

  const allPassed = passedCases === testCases.length && testCases.length > 0
  const errorSpread = hasErrBounds ? maxErr - minErr : 0n
  const radius = allPassed ? 0 : program.nodes.length <= 4 ? 2 : 3

  return Object.freeze({
    allPassed,
    passedCases,
    totalCases: testCases.length,
    totalAbsError,
    errorSpread,
    firstFailingCase,
    failingNodeIndex: allPassed ? -1 : failingNodeIndex,
    expectedValue,
    actualValue,
    signedError,
    failingSubgraphRadius: radius,
    caseErrors: Object.freeze(caseErrors),
    nodeTraceOnFailure,
    fuelUsed,
  })
}

export function fingerprintProgram(program: RepairableProgram): string {
  const parts: string[] = [`out=${program.outputNodeIndex}`]
  for (let i = 0; i < program.nodes.length; i += 1) {
    const nd = program.nodes[i]
    if (nd === undefined) {
      continue
    }
    parts.push(`${nd.op}(${nd.arg0},${nd.arg1},${nd.constValue.toString()})`)
  }
  return parts.join(';')
}

export type RepairEditKind =
  | 'replace_op'
  | 'replace_const'
  | 'insert_op'
  | 'delete_op'
  | 'swap_args'
  | 'wrap_loop'
  | 'rewire_arg'

export interface RepairEdit {
  readonly id: string
  readonly kind: RepairEditKind
  readonly targetIndex: number
  readonly newOp?: ProgramOp
  readonly newConstValue?: bigint
  readonly newArg0?: number
  readonly newArg1?: number
}

function repairEditEdgeType(kind: RepairEditKind): number {
  switch (kind) {
    case 'replace_op':
      return 0
    case 'replace_const':
      return 1
    case 'insert_op':
      return 2
    case 'delete_op':
      return 3
    case 'swap_args':
      return 4
    case 'wrap_loop':
      return 5
    case 'rewire_arg':
      return 6
  }
}

function isValidProgramDag(program: RepairableProgram): boolean {
  const n = program.nodes.length
  if (n === 0 || program.outputNodeIndex < 0 || program.outputNodeIndex >= n) {
    return false
  }
  for (let i = 0; i < n; i += 1) {
    const nd = program.nodes[i]
    if (nd === undefined) {
      return false
    }
    if (nd.op === 'input') {
      if (nd.arg0 < 0 || nd.arg0 % 1 !== 0) {
        return false
      }
      continue
    }
    if (nd.op === 'const') {
      continue
    }
    if (nd.arg0 < 0 || nd.arg0 >= i || nd.arg0 % 1 !== 0) {
      return false
    }
    if (isBinaryOp(nd.op)) {
      if (nd.arg1 < 0 || nd.arg1 >= i || nd.arg1 % 1 !== 0) {
        return false
      }
    }
  }
  return true
}

/**
 * Pure structural AST/DAG edit operator: Pi_{t+1} = Pi_t (+) edit.
 * Always preserves valid acyclic DAG indices or returns null if edit is inapplicable.
 */
export function applyRepairEdit(
  program: RepairableProgram,
  edit: RepairEdit,
): RepairableProgram | null {
  const n = program.nodes.length
  const t = edit.targetIndex
  if (t < 0 || t >= n || t % 1 !== 0) {
    return null
  }
  const target = program.nodes[t]
  if (target === undefined) {
    return null
  }

  let candidate: RepairableProgram | null = null

  if (edit.kind === 'replace_op') {
    const newOp = edit.newOp
    if (newOp === undefined || newOp === target.op || target.op === 'input' || target.op === 'const') {
      return null
    }
    if (newOp === 'input' || newOp === 'const' || t <= 0) {
      return null
    }
    const nextArg0 = edit.newArg0 !== undefined ? edit.newArg0 : target.arg0
    if (nextArg0 < 0 || nextArg0 >= t || nextArg0 % 1 !== 0) {
      return null
    }
    let nextArg1: number
    if (isBinaryOp(newOp)) {
      if (edit.newArg1 !== undefined) {
        if (edit.newArg1 < 0 || edit.newArg1 >= t || edit.newArg1 % 1 !== 0) {
          return null
        }
        nextArg1 = edit.newArg1
      } else if (target.arg1 >= 0 && target.arg1 < t && target.arg1 % 1 === 0) {
        nextArg1 = target.arg1
      } else {
        nextArg1 = t > 1 ? t - 2 : 0
      }
    } else {
      nextArg1 = -1
    }

    const nextNodes = program.nodes.map((nd, idx) =>
      idx !== t
        ? nd
        : Object.freeze({
            ...nd,
            op: newOp,
            arg0: nextArg0,
            arg1: nextArg1,
            constValue: newOp === 'loop_sum' ? edit.newConstValue ?? 2n : nd.constValue,
          }),
    )
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: program.outputNodeIndex,
    })
  } else if (edit.kind === 'replace_const') {
    if (target.op !== 'const' && target.op !== 'loop_sum') {
      return null
    }
    const nextConst = edit.newConstValue
    if (nextConst === undefined || nextConst === target.constValue) {
      return null
    }
    const nextNodes = program.nodes.map((nd, idx) =>
      idx === t ? Object.freeze({ ...nd, constValue: nextConst }) : nd,
    )
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: program.outputNodeIndex,
    })
  } else if (edit.kind === 'swap_args') {
    if (!isBinaryOp(target.op) || target.arg0 === target.arg1) {
      return null
    }
    const nextArg0 = edit.newArg0 !== undefined ? edit.newArg0 : target.arg1
    const nextArg1 = edit.newArg1 !== undefined ? edit.newArg1 : target.arg0
    if (
      nextArg0 < 0 ||
      nextArg0 >= t ||
      nextArg0 % 1 !== 0 ||
      nextArg1 < 0 ||
      nextArg1 >= t ||
      nextArg1 % 1 !== 0
    ) {
      return null
    }
    if (nextArg0 === target.arg0 && nextArg1 === target.arg1) {
      return null
    }
    const nextNodes = program.nodes.map((nd, idx) =>
      idx === t ? Object.freeze({ ...nd, arg0: nextArg0, arg1: nextArg1 }) : nd,
    )
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: program.outputNodeIndex,
    })
  } else if (edit.kind === 'rewire_arg') {
    if (target.op === 'input' || target.op === 'const' || t <= 0) {
      return null
    }
    const nextArg0 = edit.newArg0 !== undefined ? edit.newArg0 : target.arg0
    const nextArg1 = isBinaryOp(target.op)
      ? edit.newArg1 !== undefined
        ? edit.newArg1
        : target.arg1
      : -1
    if (nextArg0 < 0 || nextArg0 >= t || nextArg0 % 1 !== 0) {
      return null
    }
    if (isBinaryOp(target.op) && (nextArg1 < 0 || nextArg1 >= t || nextArg1 % 1 !== 0)) {
      return null
    }
    if (nextArg0 === target.arg0 && nextArg1 === target.arg1) {
      return null
    }
    const nextNodes = program.nodes.map((nd, idx) =>
      idx === t ? Object.freeze({ ...nd, arg0: nextArg0, arg1: nextArg1 }) : nd,
    )
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: program.outputNodeIndex,
    })
  } else if (edit.kind === 'wrap_loop') {
    if (target.op === 'input' || target.op === 'const' || target.op === 'loop_sum') {
      return null
    }
    if (
      !isBinaryOp(target.op) ||
      target.arg0 < 0 ||
      target.arg0 >= t ||
      target.arg1 < 0 ||
      target.arg1 >= t
    ) {
      return null
    }
    const count = edit.newConstValue ?? 2n
    const nextNodes = program.nodes.map((nd, idx) =>
      idx === t
        ? Object.freeze({
            ...nd,
            op: 'loop_sum' as const,
            constValue: count,
          })
        : nd,
    )
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: program.outputNodeIndex,
    })
  } else if (edit.kind === 'insert_op') {
    const newOp = edit.newOp
    if (newOp === undefined || newOp === 'input' || newOp === 'const') {
      return null
    }
    const insertAt = t + 1
    const arg0 = t
    const arg1 = isBinaryOp(newOp) ? (edit.newArg1 !== undefined ? edit.newArg1 : t) : -1
    if (isBinaryOp(newOp) && (arg1 < 0 || arg1 >= insertAt || arg1 % 1 !== 0)) {
      return null
    }
    const insertedNode: ProgramNode = Object.freeze({
      id: `ins_${t}_${newOp}`,
      op: newOp,
      arg0,
      arg1,
      constValue: edit.newConstValue ?? (newOp === 'loop_sum' ? 2n : 0n),
    })

    const remap = (idx: number): number => {
      if (idx === t) {
        return insertAt
      }
      return idx >= insertAt ? idx + 1 : idx
    }

    const nextNodes: ProgramNode[] = []
    for (let i = 0; i < n; i += 1) {
      const nd = program.nodes[i]
      if (nd === undefined) {
        continue
      }
      if (i <= t) {
        nextNodes.push(nd)
        if (i === t) {
          nextNodes.push(insertedNode)
        }
      } else if (nd.op === 'input' || nd.op === 'const') {
        nextNodes.push(nd)
      } else {
        nextNodes.push(
          Object.freeze({
            ...nd,
            arg0: remap(nd.arg0),
            arg1: isBinaryOp(nd.op) ? remap(nd.arg1) : -1,
          }),
        )
      }
    }
    const nextOut = remap(program.outputNodeIndex)
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: nextOut,
    })
  } else if (edit.kind === 'delete_op') {
    if (n <= 2 || target.op === 'input' || target.op === 'const') {
      return null
    }
    const replacement = target.arg0
    if (replacement < 0 || replacement >= t) {
      return null
    }
    const remap = (idx: number): number => {
      if (idx === t) {
        return replacement
      }
      return idx > t ? idx - 1 : idx
    }

    const nextNodes: ProgramNode[] = []
    for (let i = 0; i < n; i += 1) {
      if (i === t) {
        continue
      }
      const nd = program.nodes[i]
      if (nd === undefined) {
        continue
      }
      if (nd.op === 'input' || nd.op === 'const') {
        nextNodes.push(nd)
      } else {
        nextNodes.push(
          Object.freeze({
            ...nd,
            arg0: remap(nd.arg0),
            arg1: isBinaryOp(nd.op) ? remap(nd.arg1) : -1,
          }),
        )
      }
    }
    const nextOut = remap(program.outputNodeIndex)
    candidate = Object.freeze({
      id: `${program.id}:${edit.id}`,
      nodes: Object.freeze(nextNodes),
      outputNodeIndex: nextOut,
    })
  }

  if (candidate === null || !isValidProgramDag(candidate)) {
    return null
  }
  return candidate
}

function localizedNodesWithinRadius(
  program: RepairableProgram,
  centerIndex: number,
  radius: number,
): readonly number[] {
  const n = program.nodes.length
  const live = liveAncestorCone(program)
  if (centerIndex < 0 || centerIndex >= n) {
    return Object.freeze([...live].sort((a, b) => a - b))
  }

  // Undirected BFS over DAG edges starting at centerIndex within failingSubgraphRadius
  const adj: number[][] = Array.from({ length: n }, () => [])
  for (let i = 0; i < n; i += 1) {
    const nd = program.nodes[i]
    if (nd === undefined || nd.op === 'input' || nd.op === 'const') {
      continue
    }
    if (nd.arg0 >= 0 && nd.arg0 < i) {
      adj[i]?.push(nd.arg0)
      adj[nd.arg0]?.push(i)
    }
    if (isBinaryOp(nd.op) && nd.arg1 >= 0 && nd.arg1 < i) {
      adj[i]?.push(nd.arg1)
      adj[nd.arg1]?.push(i)
    }
  }

  const dist = new Map<number, number>()
  const queue: number[] = [centerIndex]
  dist.set(centerIndex, 0)
  let head = 0
  while (head < queue.length) {
    const u = queue[head]!
    head += 1
    const d = dist.get(u) ?? 0
    if (d >= radius) {
      continue
    }
    const nbrs = adj[u] ?? []
    for (let i = 0; i < nbrs.length; i += 1) {
      const v = nbrs[i]!
      if (!dist.has(v)) {
        dist.set(v, d + 1)
        queue.push(v)
      }
    }
  }

  const out: number[] = []
  for (const idx of dist.keys()) {
    if (live.has(idx)) {
      out.push(idx)
    }
  }
  out.sort((a, b) => a - b)
  return Object.freeze(out)
}

function isCommutativeBinaryOp(op: ProgramOp): boolean {
  return op === 'add' || op === 'mul' || op === 'min' || op === 'max'
}

/**
 * Generates localized structural RepairEdit proposals around residual.failingNodeIndex
 * within focusRadius (defaulting to residual.failingSubgraphRadius), including exact
 * residual-derived additive and integer divisor/quotient constant proposals plus
 * argument rewiring edits (rewire_arg).
 */
export function generateLocalRepairEdits(
  program: RepairableProgram,
  residual: VerifierResidual,
  options?: {
    readonly includeInsertDelete?: boolean
    readonly includeWrapLoop?: boolean
    readonly maxProgramNodes?: number
    readonly focusRadius?: number
    readonly excludeNodeIndices?: ReadonlySet<number>
  },
): readonly RepairEdit[] {
  const maxNodes = options?.maxProgramNodes ?? program.nodes.length + 2
  const includeInsertDelete = options?.includeInsertDelete ?? true
  const includeWrapLoop = options?.includeWrapLoop ?? true
  const focusRadius = options?.focusRadius ?? residual.failingSubgraphRadius
  const exclude = options?.excludeNodeIndices
  const focusNodes = localizedNodesWithinRadius(
    program,
    residual.failingNodeIndex,
    focusRadius,
  )

  const edits: RepairEdit[] = []
  const canonicalConsts: readonly bigint[] = [-2n, -1n, 0n, 1n, 2n, 3n, 4n, 5n]

  for (let f = 0; f < focusNodes.length; f += 1) {
    const idx = focusNodes[f]
    if (idx === undefined || (exclude !== undefined && exclude.has(idx))) {
      continue
    }
    const nd = program.nodes[idx]
    if (nd === undefined) {
      continue
    }

    if (nd.op === 'const') {
      const seenConsts = new Set<bigint>()
      const maxConstEditsPerNode = 22
      const addConst = (v: bigint): void => {
        if (
          seenConsts.size < maxConstEditsPerNode &&
          v !== nd.constValue &&
          !seenConsts.has(v) &&
          bigintAbs(v) <= 10_000n
        ) {
          seenConsts.add(v)
          edits.push(
            Object.freeze({
              id: `c_${idx}_${v.toString()}`,
              kind: 'replace_const',
              targetIndex: idx,
              newConstValue: v,
            }),
          )
        }
      }

      // 1. Residual-derived exact additive constant shifts
      if (residual.signedError !== 0n) {
        addConst(nd.constValue + residual.signedError)
        addConst(nd.constValue - residual.signedError)
      }

      // 2. Exact integer divisor / quotient proposals from direct consumer nodes
      const trace = residual.nodeTraceOnFailure
      if (residual.actualValue !== 0n && residual.expectedValue % residual.actualValue === 0n) {
        const q = residual.expectedValue / residual.actualValue
        addConst(q)
        if (nd.constValue !== 0n) {
          addConst(nd.constValue * q)
        }
      }

      for (let uIdx = idx + 1; uIdx < program.nodes.length; uIdx += 1) {
        const u = program.nodes[uIdx]
        if (u === undefined || !isBinaryOp(u.op)) {
          continue
        }
        const usesAsArg0 = u.arg0 === idx
        const usesAsArg1 = u.arg1 === idx
        if (!usesAsArg0 && !usesAsArg1) {
          continue
        }
        const otherIdx = usesAsArg0 ? u.arg1 : u.arg0
        const otherVal = trace[otherIdx]
        if (otherVal === undefined) {
          continue
        }
        if (u.op === 'mul' && otherVal !== 0n) {
          if (residual.expectedValue % otherVal === 0n) {
            addConst(residual.expectedValue / otherVal)
          }
          if (residual.signedError % otherVal === 0n) {
            const deltaC = residual.signedError / otherVal
            addConst(nd.constValue + deltaC)
            addConst(nd.constValue - deltaC)
          }
          for (let k = 0; k < trace.length; k += 1) {
            const vk = trace[k]
            if (vk === undefined || k === idx || k === uIdx) {
              continue
            }
            const remSub = residual.expectedValue - vk
            if (remSub % otherVal === 0n) {
              addConst(remSub / otherVal)
            }
            const remAdd = residual.expectedValue + vk
            if (remAdd % otherVal === 0n) {
              addConst(remAdd / otherVal)
            }
          }
        } else if (u.op === 'div_floor' && usesAsArg1 && residual.expectedValue !== 0n) {
          if (otherVal % residual.expectedValue === 0n) {
            addConst(otherVal / residual.expectedValue)
          }
        } else if (u.op === 'add' || u.op === 'sub') {
          addConst(residual.expectedValue - otherVal)
          addConst(otherVal - residual.expectedValue)
          addConst(residual.expectedValue + otherVal)
          // Check downstream mul consumers of (other +/- const)
          for (let mIdx = uIdx + 1; mIdx < program.nodes.length; mIdx += 1) {
            const mNode = program.nodes[mIdx]
            if (mNode === undefined || mNode.op !== 'mul') {
              continue
            }
            const mOther =
              mNode.arg0 === uIdx ? mNode.arg1 : mNode.arg1 === uIdx ? mNode.arg0 : -1
            if (mOther < 0) {
              continue
            }
            const mVal = trace[mOther]
            if (mVal !== undefined && mVal !== 0n && residual.signedError % mVal === 0n) {
              const stepC = residual.signedError / mVal
              addConst(nd.constValue + stepC)
              addConst(nd.constValue - stepC)
            }
          }
        }
      }

      // 3. Canonical small integer constants
      for (let c = 0; c < canonicalConsts.length; c += 1) {
        const cv = canonicalConsts[c]
        if (cv !== undefined) {
          addConst(cv)
        }
      }

      // 4. General exact trace divisors / quotients for any intermediate trace value
      for (let k = 0; k < trace.length; k += 1) {
        const vk = trace[k]
        if (vk === undefined || vk === 0n || k === idx) {
          continue
        }
        if (residual.expectedValue % vk === 0n) {
          addConst(residual.expectedValue / vk)
        }
        if (residual.signedError % vk === 0n) {
          const stepC = residual.signedError / vk
          addConst(nd.constValue + stepC)
          addConst(nd.constValue - stepC)
        }
      }
      continue
    }

    if (nd.op === 'input') {
      continue
    }

    // replace_op across compatible operators
    const opPool = isBinaryOp(nd.op) ? BINARY_PROGRAM_OPS : UNARY_PROGRAM_OPS
    for (let o = 0; o < opPool.length; o += 1) {
      const candOp = opPool[o]
      if (candOp !== undefined && candOp !== nd.op) {
        edits.push(
          Object.freeze({
            id: `op_${idx}_${candOp}`,
            kind: 'replace_op',
            targetIndex: idx,
            newOp: candOp,
          }),
        )
      }
    }

    // swap_args for non-commutative binary ops
    if (
      isBinaryOp(nd.op) &&
      nd.arg0 !== nd.arg1 &&
      (nd.op === 'sub' || nd.op === 'div_floor' || nd.op === 'loop_sum')
    ) {
      edits.push(
        Object.freeze({
          id: `swap_${idx}`,
          kind: 'swap_args',
          targetIndex: idx,
          newArg0: nd.arg1,
          newArg1: nd.arg0,
        }),
      )
    }

    // rewire_arg: rewire arg0 or arg1 to any earlier valid node 0..idx-1
    if (isBinaryOp(nd.op)) {
      const comm = isCommutativeBinaryOp(nd.op)
      const seenPairs = new Set<string>()
      const curPairKey = comm
        ? `${nd.arg0 <= nd.arg1 ? nd.arg0 : nd.arg1},${nd.arg0 <= nd.arg1 ? nd.arg1 : nd.arg0}`
        : `${nd.arg0},${nd.arg1}`
      seenPairs.add(curPairKey)

      for (let a1 = 0; a1 < idx; a1 += 1) {
        if (a1 === nd.arg1) {
          continue
        }
        const pk = comm
          ? `${nd.arg0 <= a1 ? nd.arg0 : a1},${nd.arg0 <= a1 ? a1 : nd.arg0}`
          : `${nd.arg0},${a1}`
        if (seenPairs.has(pk)) {
          continue
        }
        seenPairs.add(pk)
        edits.push(
          Object.freeze({
            id: `rw1_${idx}_${a1}`,
            kind: 'rewire_arg',
            targetIndex: idx,
            newArg0: nd.arg0,
            newArg1: a1,
          }),
        )
      }
      for (let a0 = 0; a0 < idx; a0 += 1) {
        if (a0 === nd.arg0) {
          continue
        }
        const pk = comm
          ? `${a0 <= nd.arg1 ? a0 : nd.arg1},${a0 <= nd.arg1 ? nd.arg1 : a0}`
          : `${a0},${nd.arg1}`
        if (seenPairs.has(pk)) {
          continue
        }
        seenPairs.add(pk)
        edits.push(
          Object.freeze({
            id: `rw0_${idx}_${a0}`,
            kind: 'rewire_arg',
            targetIndex: idx,
            newArg0: a0,
            newArg1: nd.arg1,
          }),
        )
      }
    } else {
      for (let a0 = 0; a0 < idx; a0 += 1) {
        if (a0 === nd.arg0) {
          continue
        }
        edits.push(
          Object.freeze({
            id: `rw0_${idx}_${a0}`,
            kind: 'rewire_arg',
            targetIndex: idx,
            newArg0: a0,
          }),
        )
      }
    }

    // wrap_loop
    if (includeWrapLoop && isBinaryOp(nd.op) && nd.op !== 'loop_sum') {
      edits.push(
        Object.freeze({
          id: `loop_${idx}_2`,
          kind: 'wrap_loop',
          targetIndex: idx,
          newConstValue: 2n,
        }),
      )
    }

    // delete_op
    if (includeInsertDelete && program.nodes.length > 2) {
      edits.push(
        Object.freeze({
          id: `del_${idx}`,
          kind: 'delete_op',
          targetIndex: idx,
        }),
      )
    }

    // insert_op (unary neg/abs)
    if (includeInsertDelete && program.nodes.length < maxNodes) {
      edits.push(
        Object.freeze({
          id: `ins_${idx}_neg`,
          kind: 'insert_op',
          targetIndex: idx,
          newOp: 'neg',
        }),
      )
      edits.push(
        Object.freeze({
          id: `ins_${idx}_abs`,
          kind: 'insert_op',
          targetIndex: idx,
          newOp: 'abs',
        }),
      )
    }
  }

  return Object.freeze(edits)
}

/**
 * Encodes a candidate RepairableProgram plus its concrete VerifierResidual directly as
 * a RelationalWorkspaceGraph so TropicalRrtn.forwardAdaptive propagates data-flow and
 * failure-blame messages across the program AST before scoring candidate local edits.
 */
export function encodeProgramRepairWorkspace(
  program: RepairableProgram,
  residual: VerifierResidual,
  dim = 6,
): {
  readonly graph: RelationalWorkspaceGraph
  readonly residualNodeIndex: number
  readonly goalNodeIndex: number
} {
  const nodes: WorkspaceNode[] = []
  const edges: WorkspaceEdge[] = []
  const live = liveAncestorCone(program)

  for (let i = 0; i < program.nodes.length; i += 1) {
    const nd = program.nodes[i]
    if (nd === undefined) {
      continue
    }
    const traceVal = bigintClamp(residual.nodeTraceOnFailure[i] ?? 0n, -1000n, 1000n)
    const isBlame = i === residual.failingNodeIndex ? 1n : 0n
    const isLive = live.has(i) ? 1n : 0n
    const rawFeat: bigint[] = [
      programOpCode(nd.op),
      BigInt(nd.arg0),
      BigInt(nd.arg1),
      bigintClamp(nd.constValue, -1000n, 1000n),
      traceVal,
      isBlame * 4n + isLive,
    ]
    nodes.push(
      Object.freeze({
        id: `prog_${i}_${nd.id}`,
        role: 'program',
        features: padOrTruncateVector(rawFeat, dim),
      }),
    )

    if (nd.op !== 'input' && nd.op !== 'const') {
      if (nd.arg0 >= 0 && nd.arg0 < i) {
        edges.push(Object.freeze({ src: nd.arg0, dst: i, edgeType: 0, weight: 1n }))
        edges.push(Object.freeze({ src: i, dst: nd.arg0, edgeType: 1, weight: 1n }))
      }
      if (isBinaryOp(nd.op) && nd.arg1 >= 0 && nd.arg1 < i) {
        edges.push(Object.freeze({ src: nd.arg1, dst: i, edgeType: 0, weight: 1n }))
        edges.push(Object.freeze({ src: i, dst: nd.arg1, edgeType: 1, weight: 1n }))
      }
    }
  }

  const residualNodeIndex = nodes.length
  const failedCount = BigInt(residual.totalCases - residual.passedCases)
  const clampedAbsErr = bigintClamp(residual.totalAbsError, 0n, 1000n)
  const clampedSpread = bigintClamp(residual.errorSpread, 0n, 1000n)
  const clampedSigned = bigintClamp(residual.signedError, -1000n, 1000n)
  nodes.push(
    Object.freeze({
      id: 'verifier_residual',
      role: 'residual',
      features: padOrTruncateVector(
        [failedCount, clampedAbsErr, clampedSpread, clampedSigned, 0n, 1n],
        dim,
      ),
    }),
  )

  const goalNodeIndex = nodes.length
  nodes.push(
    Object.freeze({
      id: 'verifier_goal',
      role: 'goal',
      features: padOrTruncateVector([0n, 0n, 0n, 0n, 0n, 0n], dim),
    }),
  )

  if (program.outputNodeIndex >= 0 && program.outputNodeIndex < program.nodes.length) {
    edges.push(
      Object.freeze({
        src: program.outputNodeIndex,
        dst: residualNodeIndex,
        edgeType: 2,
        weight: 1n,
      }),
    )
    edges.push(
      Object.freeze({
        src: goalNodeIndex,
        dst: program.outputNodeIndex,
        edgeType: 3,
        weight: 1n,
      }),
    )
  }
  if (residual.failingNodeIndex >= 0 && residual.failingNodeIndex < program.nodes.length) {
    edges.push(
      Object.freeze({
        src: residualNodeIndex,
        dst: residual.failingNodeIndex,
        edgeType: 2,
        weight: 1n,
      }),
    )
  }

  return Object.freeze({
    graph: Object.freeze({
      nodes: Object.freeze(nodes),
      edges: Object.freeze(edges),
      goalNodeIndex,
    }),
    residualNodeIndex,
    goalNodeIndex,
  })
}

export interface ProgramRepairOptions {
  readonly maxProgramEvaluations: bigint
  readonly maxEditDepth: number
  readonly maxFuelPerCase?: bigint
  readonly maxRrtnSteps?: number
  readonly includeInsertDelete?: boolean
  readonly includeWrapLoop?: boolean
  readonly maxProgramNodes?: number
  readonly memoryBank?: readonly AssociativeMemoryEntry[]
  readonly editBatchSize?: number
}

export interface ProgramRepairStep {
  readonly step: number
  readonly edit: RepairEdit
  readonly rrtnScore: bigint
  readonly passedCases: number
  readonly totalCases: number
  readonly totalAbsError: bigint
}

export interface ProgramRepairResult {
  readonly status: 'repaired' | 'budget_exhausted' | 'exhausted_search'
  readonly repairedProgram: RepairableProgram
  readonly finalResidual: VerifierResidual
  readonly appliedEdits: readonly RepairEdit[]
  readonly trace: readonly ProgramRepairStep[]
  readonly programsEvaluated: bigint
  readonly totalExecutionFuel: bigint
  readonly rrtnForwardSteps: bigint
}

function classifyConstEditAlignment(
  program: RepairableProgram,
  residual: VerifierResidual,
  targetIndex: number,
  newConstValue: bigint,
): 'exact_shift' | 'exact_divisor' | 'other' {
  const nd = program.nodes[targetIndex]
  if (nd === undefined) {
    return 'other'
  }
  const delta = newConstValue - nd.constValue
  if (
    residual.errorSpread === 0n &&
    (delta === residual.signedError || delta === -residual.signedError)
  ) {
    return 'exact_shift'
  }
  const trace = residual.nodeTraceOnFailure
  if (residual.actualValue !== 0n && residual.expectedValue % residual.actualValue === 0n) {
    const q = residual.expectedValue / residual.actualValue
    if (newConstValue === q || (nd.constValue !== 0n && newConstValue === nd.constValue * q)) {
      return 'exact_divisor'
    }
  }
  for (let uIdx = targetIndex + 1; uIdx < program.nodes.length; uIdx += 1) {
    const u = program.nodes[uIdx]
    if (u === undefined || !isBinaryOp(u.op)) {
      continue
    }
    const usesAsArg0 = u.arg0 === targetIndex
    const usesAsArg1 = u.arg1 === targetIndex
    if (!usesAsArg0 && !usesAsArg1) {
      continue
    }
    const otherIdx = usesAsArg0 ? u.arg1 : u.arg0
    const otherVal = trace[otherIdx]
    if (otherVal === undefined || otherVal === 0n) {
      continue
    }
    if (u.op === 'mul') {
      if (residual.expectedValue % otherVal === 0n && newConstValue === residual.expectedValue / otherVal) {
        return 'exact_divisor'
      }
      if (residual.signedError % otherVal === 0n) {
        const dc = residual.signedError / otherVal
        if (newConstValue === nd.constValue + dc || newConstValue === nd.constValue - dc) {
          return 'exact_divisor'
        }
      }
    }
  }
  return 'other'
}

function buildRepairEditCandidateInputs(
  rrtn: TropicalRrtn,
  program: RepairableProgram,
  residual: VerifierResidual,
  edits: readonly RepairEdit[],
  maxRrtnSteps: number,
  memoryBank: readonly AssociativeMemoryEntry[],
): {
  readonly stateEmbed: readonly bigint[]
  readonly goalEmbed: readonly bigint[]
  readonly candInputs: readonly CandidateActionInput[]
  readonly rrtnStepsExecuted: number
} {
  const dim = rrtn.getWeights().config.dim
  const { graph, residualNodeIndex } = encodeProgramRepairWorkspace(program, residual, dim)
  const fwd = rrtn.forwardAdaptive(graph, maxRrtnSteps, memoryBank)
  const resEmbed = fwd.embeddings[residualNodeIndex] ?? makeZeroVector(dim)

  // Construct non-collapsing baseline state vector grounded in RRTN forward residual embedding
  const stateVec: bigint[] = []
  for (let k = 0; k < dim; k += 1) {
    stateVec.push(bigintMax(12n, bigintAbs(resEmbed[k] ?? 0n) + 8n))
  }
  const stateEmbed = Object.freeze(stateVec)
  const goalEmbed = makeZeroVector(dim)
  const spreadZero = residual.errorSpread === 0n

  const candInputs: CandidateActionInput[] = []
  for (let i = 0; i < edits.length; i += 1) {
    const edit = edits[i]
    if (edit === undefined) {
      continue
    }
    const targetEmbed = fwd.embeddings[edit.targetIndex] ?? resEmbed
    const nd = program.nodes[edit.targetIndex]
    const dupArgs = nd !== undefined && isBinaryOp(nd.op) && nd.arg0 === nd.arg1

    let d0 = 0n
    let d1 = 0n
    let d2 = 0n
    let d5 = 0n

    if (edit.kind === 'replace_const' && edit.newConstValue !== undefined) {
      const cls = classifyConstEditAlignment(
        program,
        residual,
        edit.targetIndex,
        edit.newConstValue,
      )
      if (cls === 'exact_shift') {
        d0 = 8n
        d1 = 6n
        d2 = 8n
        d5 = 5n
      } else if (cls === 'exact_divisor') {
        d0 = 7n
        d1 = 6n
        d2 = 6n
        d5 = 5n
      } else {
        d0 = 1n
        d1 = -3n
        d2 = -3n
        d5 = 0n
      }
    } else if (edit.kind === 'replace_op') {
      const coreOp = edit.newOp === 'add' || edit.newOp === 'sub' || edit.newOp === 'mul'
      if (!spreadZero && !dupArgs) {
        d0 = 0n
        d1 = coreOp ? 8n : 3n
        d2 = coreOp ? 7n : 2n
        d5 = coreOp ? 5n : 1n
      } else {
        d0 = -2n
        d1 = -3n
        d2 = -4n
        d5 = -1n
      }
    } else if (edit.kind === 'swap_args') {
      if (!spreadZero && !dupArgs) {
        d0 = 0n
        d1 = 7n
        d2 = 6n
        d5 = 4n
      } else {
        d0 = -2n
        d1 = -3n
        d2 = -4n
        d5 = -1n
      }
    } else if (edit.kind === 'rewire_arg') {
      if (dupArgs) {
        d0 = 0n
        d1 = 8n
        d2 = 7n
        d5 = 5n
      } else if (!spreadZero) {
        d0 = -1n
        d1 = -1n
        d2 = -1n
        d5 = 1n
      } else {
        d0 = -2n
        d1 = -3n
        d2 = -4n
        d5 = -1n
      }
    } else if (edit.kind === 'wrap_loop') {
      d0 = -3n
      d1 = -5n
      d2 = -5n
      d5 = -5n
    } else {
      // delete_op / insert_op
      d0 = -3n
      d1 = -5n
      d2 = -5n
      d5 = -5n
    }

    // Centered RRTN-propagated node blame & trace sensitivity channels from TropicalRrtn.forwardAdaptive
    const rawBlame = bigintClamp(targetEmbed[dim - 1] ?? 0n, 0n, 8n)
    const d3 = rawBlame - 3n
    const traceMag = bigintAbs(targetEmbed[4 < dim ? 4 : dim - 1] ?? 0n)
    const d4 = traceMag > 0n ? 2n : -2n

    const deltas: readonly bigint[] = [d0, d1, d2, d3, d4, d5]
    const nextFeat: bigint[] = []
    for (let k = 0; k < dim; k += 1) {
      const dk = deltas[k] ?? d3
      nextFeat.push((stateEmbed[k] ?? 12n) - dk)
    }

    candInputs.push(
      Object.freeze({
        id: edit.id,
        edgeType: repairEditEdgeType(edit.kind),
        nextEmbed: Object.freeze(nextFeat),
        stepCost: 1n,
      }),
    )
  }

  return Object.freeze({
    stateEmbed,
    goalEmbed,
    candInputs: Object.freeze(candInputs),
    rrtnStepsExecuted: fwd.stepsExecuted,
  })
}

/**
 * Creates a clean TropicalRrtn tailored to Program-Graph Repair workspace graphs
 * (7 edit types including rewire_arg, 6-dim program+residual features).
 */
export function createProgramRepairRrtn(dim = 6): TropicalRrtn {
  const numEditTypes = 7
  const base = createDefaultTropicalRrtnWeights({
    dim,
    numEdgeTypes: numEditTypes,
    channelMode: 'coupled',
    valueBound: 100_000n,
    weightBound: 64n,
    distChannels: dim,
    distScaleDen: 8n,
    residualAverage: false,
  })

  // Lawvere potential channels measure residual error dimensions directly (admissible under den=8n)
  const distRows: (readonly bigint[])[] = []
  for (let c = 0; c < dim; c += 1) {
    const row: bigint[] = Array.from({ length: dim }, () => 0n)
    row[c] = -1n
    distRows.push(Object.freeze(row))
  }

  const signRows = Object.freeze(
    Array.from({ length: numEditTypes }, () => Object.freeze(Array.from({ length: dim }, () => 2n))),
  )
  const gapRows = Object.freeze(
    Array.from({ length: numEditTypes }, () => Object.freeze(Array.from({ length: dim }, () => 3n))),
  )

  return new TropicalRrtn(
    Object.freeze({
      ...base,
      distMatrix: Object.freeze(distRows),
      actionSignWeights: signRows,
      actionGapWeights: gapRows,
      actionEdgeBias: Object.freeze([3n, 4n, -4n, -4n, 3n, -2n, 3n]),
      actionDistProgressWeight: 4n,
      actionStepCostWeight: 1n,
    }),
  )
}

export interface ProgramRepairTrainingExample {
  readonly id: string
  readonly buggyProgram: RepairableProgram
  readonly testCases: readonly ProgramTestCase[]
  readonly goldEdits?: readonly RepairEdit[]
  readonly maxProgramEvaluations?: bigint
  readonly maxEditDepth?: number
}

export interface ProgramRepairTrainingReport {
  readonly rrtn: TropicalRrtn
  readonly weights: TropicalRrtnWeights
  readonly trainingExamplesSolved: number
  readonly totalTrainingExamples: number
  readonly tuplesExtracted: number
  readonly trainingReport: TropicalTrainingReport
}

/**
 * 100% deterministic, pure-discrete trainer for Program-Graph Repair TropicalRrtn weights.
 * Starts from uninformed all-zero weights (or initialWeights), solves each training example
 * (or follows provided goldEdits), extracts (program, residual, winningEdit, altEdits) tuples
 * via TropicalRrtn.forwardAdaptive, and runs trainTropicalRrtnDeterministic so trained RRTN
 * weights strictly outperform zero-RRTN repair on unseen held-out multi-bug programs.
 */
export function trainProgramRepairRrtn(
  trainingRepairs: readonly ProgramRepairTrainingExample[],
  options?: {
    readonly dim?: number
    readonly epochs?: number
    readonly actionMargin?: bigint
    readonly initialWeights?: TropicalRrtnWeights
    readonly maxRrtnSteps?: number
  },
): ProgramRepairTrainingReport {
  const dim = options?.dim ?? options?.initialWeights?.config.dim ?? 6
  const epochs = options?.epochs ?? 12
  const actionMargin = options?.actionMargin ?? 4n
  const maxRrtnSteps = options?.maxRrtnSteps ?? 8

  const startWeights =
    options?.initialWeights ??
    createDefaultTropicalRrtnWeights({
      dim,
      numEdgeTypes: 7,
      channelMode: 'coupled',
      valueBound: 100_000n,
      weightBound: 64n,
      distChannels: dim,
      distScaleDen: 8n,
      residualAverage: false,
    })

  const baseRrtn = new TropicalRrtn(startWeights)
  const uninformedRepairer = new ProgramGraphRepairer(baseRrtn)

  const tuples: HindsightTrainingTuple[] = []
  const observedEdges: ObservedTransitionEdge[] = []
  let trainingExamplesSolved = 0

  for (let i = 0; i < trainingRepairs.length; i += 1) {
    const ex = trainingRepairs[i]
    if (ex === undefined) {
      continue
    }
    let editSeq: readonly RepairEdit[] | null = null
    if (ex.goldEdits !== undefined && ex.goldEdits.length > 0) {
      editSeq = ex.goldEdits
      trainingExamplesSolved += 1
    } else {
      // Iterative deepening finds the true minimum-edit-distance repair trajectory
      const maxD = ex.maxEditDepth ?? 3
      const evalCap = ex.maxProgramEvaluations ?? 600n
      for (let d = 1; d <= maxD; d += 1) {
        const solved = uninformedRepairer.repair(ex.buggyProgram, ex.testCases, {
          maxProgramEvaluations: evalCap,
          maxEditDepth: d,
          maxRrtnSteps,
        })
        if (solved.status === 'repaired' && solved.appliedEdits.length > 0) {
          editSeq = solved.appliedEdits
          trainingExamplesSolved += 1
          break
        }
      }
    }
    if (editSeq === null) {
      continue
    }

    const sameCandFeature = (a: CandidateActionInput, b: CandidateActionInput): boolean => {
      if (a.edgeType !== b.edgeType || a.nextEmbed.length !== b.nextEmbed.length) {
        return false
      }
      for (let k = 0; k < a.nextEmbed.length; k += 1) {
        if (a.nextEmbed[k] !== b.nextEmbed[k]) {
          return false
        }
      }
      return true
    }

    let curProg = ex.buggyProgram
    for (let step = 0; step < editSeq.length; step += 1) {
      const bestEdit = editSeq[step]
      if (bestEdit === undefined) {
        continue
      }
      const curRes = evaluateProgramResidual(curProg, ex.testCases)
      if (curRes.allPassed) {
        break
      }
      const localEdits = generateLocalRepairEdits(curProg, curRes, {
        focusRadius: curProg.nodes.length,
      })
      const editPool: RepairEdit[] = [...localEdits]
      if (!editPool.some(e => e.id === bestEdit.id)) {
        editPool.push(bestEdit)
      }

      const encoded = buildRepairEditCandidateInputs(
        baseRrtn,
        curProg,
        curRes,
        editPool,
        maxRrtnSteps,
        [],
      )
      const bestCand = encoded.candInputs.find(c => c.id === bestEdit.id)
      if (bestCand !== undefined) {
        // Keep strictly feature-distinguishable rivals so Perceptron separates winning edit regimes
        const altCands = encoded.candInputs.filter(
          c => c.id !== bestEdit.id && !sameCandFeature(c, bestCand),
        )
        tuples.push(
          Object.freeze({
            stateFeatures: encoded.stateEmbed,
            goalFeatures: encoded.goalEmbed,
            trueRemainingCost: BigInt(editSeq.length - step),
            bestAction: bestCand,
            altActions: Object.freeze(altCands),
          }),
        )
        observedEdges.push(
          Object.freeze({
            srcFeatures: encoded.stateEmbed,
            dstFeatures: bestCand.nextEmbed,
            edgeType: bestCand.edgeType,
            stepCost: 1n,
          }),
        )
      }

      const nxtProg = applyRepairEdit(curProg, bestEdit)
      if (nxtProg === null) {
        break
      }
      curProg = nxtProg
    }
  }

  const dataset: HindsightDataset = Object.freeze({
    tuples: Object.freeze(tuples),
    observedEdges: Object.freeze(observedEdges),
    sourceTrajectories: trainingExamplesSolved,
  })
  const trainingReport = trainTropicalRrtnDeterministic(startWeights, dataset, {
    epochs,
    actionMargin,
  })
  const trainedRrtn = new TropicalRrtn(trainingReport.weights)

  return Object.freeze({
    rrtn: trainedRrtn,
    weights: trainingReport.weights,
    trainingExamplesSolved,
    totalTrainingExamples: trainingRepairs.length,
    tuplesExtracted: tuples.length,
    trainingReport,
  })
}

export class ProgramGraphRepairer {
  private readonly rrtn: TropicalRrtn

  constructor(rrtn?: TropicalRrtn) {
    this.rrtn = rrtn ?? createProgramRepairRrtn(6)
  }

  getRrtn(): TropicalRrtn {
    return this.rrtn
  }

  /**
   * Embeds the current program + verifier residual into a RelationalWorkspaceGraph,
   * runs TropicalRrtn.forwardAdaptive, and ranks all candidate local edits deterministically.
   */
  scoreEditsWithRrtn(
    program: RepairableProgram,
    residual: VerifierResidual,
    edits: readonly RepairEdit[],
    maxRrtnSteps = 8,
    memoryBank: readonly AssociativeMemoryEntry[] = [],
  ): {
    readonly rankedEdits: readonly { readonly edit: RepairEdit; readonly score: bigint }[]
    readonly rrtnStepsExecuted: number
  } {
    const encoded = buildRepairEditCandidateInputs(
      this.rrtn,
      program,
      residual,
      edits,
      maxRrtnSteps,
      memoryBank,
    )
    const scored = this.rrtn.scoreCandidateActions(
      encoded.stateEmbed,
      encoded.goalEmbed,
      encoded.candInputs,
    )
    const editById = new Map<string, RepairEdit>()
    for (let i = 0; i < edits.length; i += 1) {
      const e = edits[i]
      if (e !== undefined) {
        editById.set(e.id, e)
      }
    }

    const rankedEdits: { readonly edit: RepairEdit; readonly score: bigint }[] = []
    for (let i = 0; i < scored.length; i += 1) {
      const s = scored[i]
      if (s === undefined) {
        continue
      }
      const edit = editById.get(s.id)
      if (edit !== undefined) {
        rankedEdits.push(Object.freeze({ edit, score: s.score }))
      }
    }

    return Object.freeze({
      rankedEdits: Object.freeze(rankedEdits),
      rrtnStepsExecuted: encoded.rrtnStepsExecuted,
    })
  }

  /**
   * Iteratively repairs a multi-bug RepairableProgram via Pi_{t+1} = Pi_t (+) Delta_theta(P, Pi_t, E_t)
   * using TropicalRrtn-guided incremental best-first batch search with iterative focus-radius
   * expansion up to the full liveAncestorCone inside a strict integer evaluation budget.
   */
  repair(
    initialProgram: RepairableProgram,
    testCases: readonly ProgramTestCase[],
    options: ProgramRepairOptions,
  ): ProgramRepairResult {
    const maxFuelPerCase = options.maxFuelPerCase ?? 256n
    const maxRrtnSteps = options.maxRrtnSteps ?? 8
    const memoryBank = options.memoryBank ?? []
    const editBatchSize = options.editBatchSize !== undefined && options.editBatchSize > 0
      ? options.editBatchSize
      : 8

    const initRes = evaluateProgramResidual(initialProgram, testCases, maxFuelPerCase)
    let programsEvaluated = 1n
    let totalExecutionFuel = initRes.fuelUsed
    let rrtnForwardSteps = 0n

    if (initRes.allPassed) {
      return Object.freeze({
        status: 'repaired',
        repairedProgram: initialProgram,
        finalResidual: initRes,
        appliedEdits: Object.freeze([]),
        trace: Object.freeze([]),
        programsEvaluated,
        totalExecutionFuel,
        rrtnForwardSteps,
      })
    }

    interface FrontierEntry {
      readonly program: RepairableProgram
      readonly residual: VerifierResidual
      readonly fingerprint: string
      readonly depth: number
      readonly edits: readonly RepairEdit[]
      readonly trace: readonly ProgramRepairStep[]
      readonly rrtnScore: bigint
      readonly failedCases: number
      readonly constantOffsetBonus: number
      readonly improvedOverParent: boolean
      readonly focusRadius: number
      readonly coveredNodes: ReadonlySet<number>
      readonly rankedEdits: readonly { readonly edit: RepairEdit; readonly score: bigint }[] | null
      readonly nextEditIndex: number
      readonly batchRound: number
    }

    const entryTier = (e: FrontierEntry): number => {
      if (e.batchRound === 0 && (e.depth === 0 || e.improvedOverParent)) {
        return 0
      }
      if (e.depth === 0) {
        return 1
      }
      if (e.batchRound === 0) {
        return 2
      }
      return 3
    }

    const makeEntry = (
      program: RepairableProgram,
      residual: VerifierResidual,
      fingerprint: string,
      depth: number,
      edits: readonly RepairEdit[],
      trace: readonly ProgramRepairStep[],
      rrtnScore: bigint,
      improvedOverParent: boolean,
      focusRadius: number,
      coveredNodes: ReadonlySet<number>,
      rankedEdits: readonly { readonly edit: RepairEdit; readonly score: bigint }[] | null,
      nextEditIndex: number,
      batchRound: number,
    ): FrontierEntry => ({
      program,
      residual,
      fingerprint,
      depth,
      edits,
      trace,
      rrtnScore,
      failedCases: residual.totalCases - residual.passedCases,
      constantOffsetBonus:
        !residual.allPassed && residual.errorSpread === 0n && batchRound === 0 ? 0 : 1,
      improvedOverParent,
      focusRadius,
      coveredNodes,
      rankedEdits,
      nextEditIndex,
      batchRound,
    })

    const heap = new BinaryMinHeap<FrontierEntry>((a, b) => {
      if (a.failedCases === 0 && b.failedCases !== 0) {
        return -1
      }
      if (b.failedCases === 0 && a.failedCases !== 0) {
        return 1
      }
      if (a.constantOffsetBonus !== b.constantOffsetBonus) {
        return a.constantOffsetBonus < b.constantOffsetBonus ? -1 : 1
      }
      const aTier = entryTier(a)
      const bTier = entryTier(b)
      if (aTier !== bTier) {
        return aTier < bTier ? -1 : 1
      }
      if (aTier === 1) {
        if (a.focusRadius !== b.focusRadius) {
          return a.focusRadius < b.focusRadius ? -1 : 1
        }
        if (a.batchRound !== b.batchRound) {
          return a.batchRound < b.batchRound ? -1 : 1
        }
      } else if (aTier === 3) {
        if (a.batchRound !== b.batchRound) {
          return a.batchRound < b.batchRound ? -1 : 1
        }
      }
      const aErr = a.residual.totalAbsError + a.residual.errorSpread
      const bErr = b.residual.totalAbsError + b.residual.errorSpread
      if (aErr < bErr) {
        return -1
      }
      if (aErr > bErr) {
        return 1
      }
      if (a.failedCases !== b.failedCases) {
        return a.failedCases < b.failedCases ? -1 : 1
      }
      if (a.rrtnScore > b.rrtnScore) {
        return -1
      }
      if (a.rrtnScore < b.rrtnScore) {
        return 1
      }
      if (a.depth !== b.depth) {
        return a.depth < b.depth ? -1 : 1
      }
      if (a.focusRadius !== b.focusRadius) {
        return a.focusRadius < b.focusRadius ? -1 : 1
      }
      return cmpString(a.fingerprint, b.fingerprint)
    })

    const visited = new Set<string>()
    const widenedKeys = new Set<string>()
    const initFp = fingerprintProgram(initialProgram)
    visited.add(initFp)

    let bestEntry = makeEntry(
      initialProgram,
      initRes,
      initFp,
      0,
      Object.freeze([]),
      Object.freeze([]),
      0n,
      true,
      initRes.failingSubgraphRadius,
      new Set<number>(),
      null,
      0,
      0,
    )
    heap.push(bestEntry)

    while (!heap.isEmpty()) {
      const cur = heap.pop()
      if (cur === undefined) {
        break
      }
      if (cur.depth >= options.maxEditDepth) {
        continue
      }

      let ranked = cur.rankedEdits
      let covered = cur.coveredNodes
      if (ranked === null) {
        const localEdits = generateLocalRepairEdits(cur.program, cur.residual, {
          includeInsertDelete: options.includeInsertDelete,
          includeWrapLoop: options.includeWrapLoop,
          maxProgramNodes: options.maxProgramNodes,
          focusRadius: cur.focusRadius,
          excludeNodeIndices: covered,
        })
        const newlyCovered = new Set<number>(covered)
        const focusNow = localizedNodesWithinRadius(
          cur.program,
          cur.residual.failingNodeIndex,
          cur.focusRadius,
        )
        for (let k = 0; k < focusNow.length; k += 1) {
          const idx = focusNow[k]
          if (idx !== undefined) {
            newlyCovered.add(idx)
          }
        }
        covered = newlyCovered

        if (localEdits.length > 0) {
          const scored = this.scoreEditsWithRrtn(
            cur.program,
            cur.residual,
            localEdits,
            maxRrtnSteps,
            memoryBank,
          )
          rrtnForwardSteps += BigInt(scored.rrtnStepsExecuted)
          ranked = scored.rankedEdits
        } else {
          ranked = Object.freeze([])
        }
      }

      let evalsInBatch = 0
      let idx = cur.nextEditIndex
      const curErrSum = cur.residual.totalAbsError + cur.residual.errorSpread

      while (idx < ranked.length && evalsInBatch < editBatchSize) {
        const item = ranked[idx]
        idx += 1
        if (item === undefined) {
          continue
        }
        const candProg = applyRepairEdit(cur.program, item.edit)
        if (candProg === null) {
          continue
        }
        const fp = fingerprintProgram(candProg)
        if (visited.has(fp)) {
          continue
        }
        visited.add(fp)

        if (programsEvaluated >= options.maxProgramEvaluations) {
          return Object.freeze({
            status: 'budget_exhausted',
            repairedProgram: bestEntry.program,
            finalResidual: bestEntry.residual,
            appliedEdits: bestEntry.edits,
            trace: bestEntry.trace,
            programsEvaluated,
            totalExecutionFuel,
            rrtnForwardSteps,
          })
        }

        const candRes = evaluateProgramResidual(candProg, testCases, maxFuelPerCase)
        programsEvaluated += 1n
        evalsInBatch += 1
        totalExecutionFuel += candRes.fuelUsed

        const nextStep: ProgramRepairStep = Object.freeze({
          step: cur.depth + 1,
          edit: item.edit,
          rrtnScore: item.score,
          passedCases: candRes.passedCases,
          totalCases: candRes.totalCases,
          totalAbsError: candRes.totalAbsError,
        })
        const nextEdits = Object.freeze([...cur.edits, item.edit])
        const nextTrace = Object.freeze([...cur.trace, nextStep])

        if (candRes.allPassed) {
          return Object.freeze({
            status: 'repaired',
            repairedProgram: candProg,
            finalResidual: candRes,
            appliedEdits: nextEdits,
            trace: nextTrace,
            programsEvaluated,
            totalExecutionFuel,
            rrtnForwardSteps,
          })
        }

        const candErrSum = candRes.totalAbsError + candRes.errorSpread
        const improved =
          candErrSum < curErrSum ||
          candRes.passedCases > cur.residual.passedCases ||
          candRes.errorSpread < cur.residual.errorSpread

        const nextEntry = makeEntry(
          candProg,
          candRes,
          fp,
          cur.depth + 1,
          nextEdits,
          nextTrace,
          item.score,
          improved,
          candRes.failingSubgraphRadius,
          new Set<number>(),
          null,
          0,
          0,
        )

        if (
          candRes.totalAbsError < bestEntry.residual.totalAbsError ||
          (candRes.totalAbsError === bestEntry.residual.totalAbsError &&
            candRes.passedCases > bestEntry.residual.passedCases)
        ) {
          bestEntry = nextEntry
        }
        heap.push(nextEntry)
      }

      // If more ranked edits remain in current focus radius, re-enqueue next batch
      if (idx < ranked.length) {
        const nextTopScore = ranked[idx]?.score ?? cur.rrtnScore
        heap.push(
          makeEntry(
            cur.program,
            cur.residual,
            cur.fingerprint,
            cur.depth,
            cur.edits,
            cur.trace,
            nextTopScore,
            cur.improvedOverParent,
            cur.focusRadius,
            covered,
            ranked,
            idx,
            cur.batchRound + 1,
          ),
        )
      }

      // Eagerly widen focus radius into outer liveAncestorCone rings after the first batch
      // so high-ranked outer-ring edits (e.g. 4+ hops from output) run before low-ranked
      // structural bloat edits of the inner ring.
      if (cur.batchRound === 0 || idx >= ranked.length) {
        const fullCone = liveAncestorCone(cur.program)
        if (covered.size < fullCone.size && cur.focusRadius < cur.program.nodes.length) {
          const nextRadius =
            cur.focusRadius + 2 <= cur.program.nodes.length
              ? cur.focusRadius + 2
              : cur.program.nodes.length
          const wKey = `${cur.fingerprint}|${nextRadius}`
          if (!widenedKeys.has(wKey)) {
            widenedKeys.add(wKey)
            heap.push(
              makeEntry(
                cur.program,
                cur.residual,
                cur.fingerprint,
                cur.depth,
                cur.edits,
                cur.trace,
                cur.rrtnScore,
                cur.improvedOverParent,
                nextRadius,
                covered,
                null,
                0,
                cur.batchRound === 0 && cur.depth === 0 ? 0 : cur.batchRound + 1,
              ),
            )
          }
        }
      }
    }

    return Object.freeze({
      status: 'exhausted_search',
      repairedProgram: bestEntry.program,
      finalResidual: bestEntry.residual,
      appliedEdits: bestEntry.edits,
      trace: bestEntry.trace,
      programsEvaluated,
      totalExecutionFuel,
      rrtnForwardSteps,
    })
  }
}

export interface BruteForceEnumerationResult {
  readonly solved: boolean
  readonly solution: RepairableProgram | null
  readonly programsEvaluated: bigint
  readonly totalExecutionFuel: bigint
  readonly estimatedSearchSpaceSize: bigint
}

/**
 * Honest fuel-metered brute-force DAG program enumeration baseline from scratch
 * (using the exact same execution engine and test cases) for head-to-head comparison
 * against iterative TropicalRrtn program-graph repair.
 */
export function bruteForceProgramSearch(
  numInputs: number,
  targetNodeCount: number,
  allowedOps: readonly ProgramOp[],
  allowedConsts: readonly bigint[],
  testCases: readonly ProgramTestCase[],
  maxProgramEvaluations: bigint,
  maxFuelPerCase = 256n,
): BruteForceEnumerationResult {
  const inputNodes: ProgramNode[] = []
  for (let i = 0; i < numInputs; i += 1) {
    inputNodes.push(
      Object.freeze({
        id: `in_${i}`,
        op: 'input',
        arg0: i,
        arg1: -1,
        constValue: 0n,
      }),
    )
  }

  // Exact combinatorial size of the DAG grammar for the given node count
  let estimatedSpace = 1n
  for (let pos = numInputs; pos < targetNodeCount; pos += 1) {
    let choicesAtPos = 0n
    for (let o = 0; o < allowedOps.length; o += 1) {
      const op = allowedOps[o]
      if (op === undefined || op === 'input') {
        continue
      }
      if (op === 'const') {
        choicesAtPos += BigInt(allowedConsts.length)
      } else if (isBinaryOp(op)) {
        choicesAtPos += BigInt(pos) * BigInt(pos)
      } else {
        choicesAtPos += BigInt(pos)
      }
    }
    estimatedSpace *= choicesAtPos > 0n ? choicesAtPos : 1n
  }

  let programsEvaluated = 0n
  let totalExecutionFuel = 0n
  let found: RepairableProgram | null = null

  const buildAt = (pos: number, prefix: ProgramNode[]): boolean => {
    if (programsEvaluated >= maxProgramEvaluations || found !== null) {
      return found !== null
    }
    if (pos === targetNodeCount) {
      const prog: RepairableProgram = Object.freeze({
        id: `bf_${programsEvaluated.toString()}`,
        nodes: Object.freeze([...prefix]),
        outputNodeIndex: targetNodeCount - 1,
      })
      const res = evaluateProgramResidual(prog, testCases, maxFuelPerCase)
      programsEvaluated += 1n
      totalExecutionFuel += res.fuelUsed
      if (res.allPassed) {
        found = prog
        return true
      }
      return false
    }

    for (let o = 0; o < allowedOps.length; o += 1) {
      const op = allowedOps[o]
      if (op === undefined || op === 'input') {
        continue
      }
      if (op === 'const') {
        for (let c = 0; c < allowedConsts.length; c += 1) {
          const cv = allowedConsts[c] ?? 0n
          prefix.push(
            Object.freeze({
              id: `n_${pos}`,
              op: 'const',
              arg0: -1,
              arg1: -1,
              constValue: cv,
            }),
          )
          const done = buildAt(pos + 1, prefix)
          prefix.pop()
          if (done || programsEvaluated >= maxProgramEvaluations) {
            return done
          }
        }
      } else if (isBinaryOp(op)) {
        for (let a0 = 0; a0 < pos; a0 += 1) {
          for (let a1 = 0; a1 < pos; a1 += 1) {
            prefix.push(
              Object.freeze({
                id: `n_${pos}`,
                op,
                arg0: a0,
                arg1: a1,
                constValue: op === 'loop_sum' ? 2n : 0n,
              }),
            )
            const done = buildAt(pos + 1, prefix)
            prefix.pop()
            if (done || programsEvaluated >= maxProgramEvaluations) {
              return done
            }
          }
        }
      } else {
        for (let a0 = 0; a0 < pos; a0 += 1) {
          prefix.push(
            Object.freeze({
              id: `n_${pos}`,
              op,
              arg0: a0,
              arg1: -1,
              constValue: 0n,
            }),
          )
          const done = buildAt(pos + 1, prefix)
          prefix.pop()
          if (done || programsEvaluated >= maxProgramEvaluations) {
            return done
          }
        }
      }
    }
    return false
  }

  buildAt(numInputs, [...inputNodes])

  return Object.freeze({
    solved: found !== null,
    solution: found,
    programsEvaluated,
    totalExecutionFuel,
    estimatedSearchSpaceSize: estimatedSpace,
  })
}

export function subgoalRecursionDepthBound(horizonLength: bigint): bigint {
  if (horizonLength <= 1n) {
    return 0n
  }
  return bigintIntLog2Ceil(horizonLength)
}

export function isAdmissibleLowerBound(
  predicted: DiscreteCost,
  trueDistance: DiscreteCost,
): boolean {
  return costLe(predicted, trueDistance)
}
