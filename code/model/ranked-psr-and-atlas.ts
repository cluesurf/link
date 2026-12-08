/**
 * Base v3 Engine 2: Sparse Event Perception, Active Minimax Ranked PSRs,
 * and Dynamic Representational Atlas for @cluesurf/link.
 *
 * Implements Part II of the Link Unified General Architecture:
 *   1. Sparse Change-Event Perception, Discrete SE(2)/D4 Symmetry-Bound Persistent
 *      Object Discovery (separating agent-controlled motion from exogenous wait != id
 *      drift), and the Spohn Glitch vs Structural Contradiction Guard.
 *   2. Active Minimax Causal Discovery (`argmin_e max_o |{H : H(e) = o}|`), Spohn /
 *      Tropical Ranked Predictive State Representations (`RankedPsrModel`,
 *      `ActiveRankedPsrLearner`) over finite deterministic / finitely-ambiguous
 *      automaton hypotheses (explicitly documenting Krob's 1994 tropical-NFA
 *      undecidability scope boundary), deterministic Eluder-driven core-test basis
 *      expansion, and opaque zero-oracle benchmark worlds.
 *   3. Dynamic Representational Atlas (`RepresentationalAtlas`) spanning four concrete
 *      discrete charts (`grid_factored`, `relational_graph`, `symmetry_orbit`,
 *      `algebraic_rewrite`), verified bidirectional partial translation morphisms
 *      with round-trip soundness checks, exact total-cost selection
 *      `C_total = C_translate + C_solve + C_lift + C_verify`, stall-triggered chart
 *      switching with certified ground lifting, and zero-re-search cross-domain
 *      structural analogy discovery (`discoverAtlasAnalogy`).
 *
 * Strictly discrete, 100% deterministic, zero floating-point arithmetic,
 * zero Math.*, zero random numbers/PRNGs, and zero wall-clock gating.
 */

import {
  INF_COST,
  RankedBelief,
  ZERO_COST,
  bigintAbs,
  costAdd,
  costEq,
  costFormat,
  costLe,
  costLt,
  costMonus,
  finiteCost,
  isFiniteCost,
  makeRatio,
  type DiscreteCost,
  type ExactRatio,
  type RankedBeliefUpdateResult,
  type WeightedTransitionOutcome,
} from '../base/minimal-kernel'

// ============================================================================
// 0. Pure-Discrete Deterministic Helpers & Scope Boundary Metadata
// ============================================================================

function compareStrings(a: string, b: string): -1 | 0 | 1 {
  return a < b ? -1 : a > b ? 1 : 0
}

function absInt(x: number): number {
  return x < 0 ? -x : x
}

function minInt(a: number, b: number): number {
  return a <= b ? a : b
}

function maxInt(a: number, b: number): number {
  return a >= b ? a : b
}

function maxBigInt(a: bigint, b: bigint): bigint {
  return a >= b ? a : b
}

function minBigInt(a: bigint, b: bigint): bigint {
  return a <= b ? a : b
}

function bigintGcd(a: bigint, b: bigint): bigint {
  let x = bigintAbs(a)
  let y = bigintAbs(b)
  while (y !== 0n) {
    const r = x % y
    x = y
    y = r
  }
  return x
}

function modPos(a: bigint, m: bigint): bigint {
  return ((a % m) + m) % m
}

function modInversePrime(a: bigint, p: bigint): bigint {
  let t = 0n
  let newT = 1n
  let r = p
  let newR = modPos(a, p)
  while (newR !== 0n) {
    const q = r / newR
    const nextT = t - q * newT
    t = newT
    newT = nextT
    const nextR = r - q * newR
    r = newR
    newR = nextR
  }
  if (r !== 1n) {
    throw new Error(`No modular inverse for ${a.toString()} mod ${p.toString()}`)
  }
  return modPos(t, p)
}

function encodeStringSequence(items: readonly string[]): string {
  return items.join('\u001f')
}

function compareBigIntArrays(a: readonly bigint[], b: readonly bigint[]): -1 | 0 | 1 {
  const len = minInt(a.length, b.length)
  for (let i = 0; i < len; i += 1) {
    const av = a[i] ?? 0n
    const bv = b[i] ?? 0n
    if (av < bv) {
      return -1
    }
    if (av > bv) {
      return 1
    }
  }
  if (a.length < b.length) {
    return -1
  }
  if (a.length > b.length) {
    return 1
  }
  return 0
}

/**
 * Explicit formal decidability scope boundary for Ranked PSRs and minimax identification.
 *
 * By Krob (1994), equivalence of general nondeterministic weighted automata over the
 * tropical semiring (N u {inf}, min, +) is undecidable. This module therefore restricts
 * its active hypothesis space strictly to finite deterministic Moore/Mealy automata and
 * finitely-ambiguous discrete transition systems under bounded sensor-fault discrepancy
 * ranks r_fault, where minimax partition selection and Eluder-bounded core-test expansion
 * are exact and guaranteed to terminate deterministically.
 */
export const RANKED_PSR_SCOPE_BOUNDARY = Object.freeze({
  decidableClass: 'finite_deterministic_and_finitely_ambiguous_ranked_automata',
  undecidableBoundary: 'general_nondeterministic_tropical_weighted_automata_krob_1994',
  faultModel: 'bounded_integer_spohn_discrepancy_rank',
  guaranteesFiniteTermination: true,
})

// ============================================================================
// 1. Sparse Change-Event Perception, SE(2)/D4 Object Discovery & Glitch Guard
// ============================================================================

export type DiscreteGridFrame = readonly (readonly bigint[])[]

export interface SparseChangeEvent {
  readonly row: number
  readonly col: number
  readonly prevValue: bigint
  readonly nextValue: bigint
}

export interface FrameDiffSummary {
  readonly height: number
  readonly width: number
  readonly totalCells: bigint
  readonly changedCellCount: bigint
  readonly staticCellsCollapsed: bigint
  readonly compressionRatio: ExactRatio
  readonly events: readonly SparseChangeEvent[]
}

export function extractChangeEvents(
  prevFrame: DiscreteGridFrame,
  nextFrame: DiscreteGridFrame,
): FrameDiffSummary {
  const height = prevFrame.length
  if (nextFrame.length !== height) {
    throw new Error(
      `Frame height mismatch in extractChangeEvents: ${height} vs ${nextFrame.length}`,
    )
  }
  if (height === 0) {
    return Object.freeze({
      height: 0,
      width: 0,
      totalCells: 0n,
      changedCellCount: 0n,
      staticCellsCollapsed: 0n,
      compressionRatio: makeRatio(0n, 1n),
      events: Object.freeze([]),
    })
  }
  const width = prevFrame[0]?.length ?? 0
  const events: SparseChangeEvent[] = []
  for (let r = 0; r < height; r += 1) {
    const prevRow = prevFrame[r]
    const nextRow = nextFrame[r]
    if (prevRow === undefined || nextRow === undefined) {
      throw new Error(`Missing row ${r} in extractChangeEvents`)
    }
    if (prevRow.length !== width || nextRow.length !== width) {
      throw new Error(
        `Non-rectangular grid row ${r} in extractChangeEvents: expected width ${width}`,
      )
    }
    for (let c = 0; c < width; c += 1) {
      const prevValue = prevRow[c] ?? 0n
      const nextValue = nextRow[c] ?? 0n
      if (prevValue !== nextValue) {
        events.push(Object.freeze({ row: r, col: c, prevValue, nextValue }))
      }
    }
  }
  const totalCells = BigInt(height) * BigInt(width)
  const changedCellCount = BigInt(events.length)
  const staticCellsCollapsed = totalCells - changedCellCount
  const compressionRatio = makeRatio(changedCellCount, totalCells > 0n ? totalCells : 1n)

  return Object.freeze({
    height,
    width,
    totalCells,
    changedCellCount,
    staticCellsCollapsed,
    compressionRatio,
    events: Object.freeze(events),
  })
}

export function extractChangeEventStream(
  frames: readonly DiscreteGridFrame[],
): readonly FrameDiffSummary[] {
  const diffs: FrameDiffSummary[] = []
  for (let i = 1; i < frames.length; i += 1) {
    const prev = frames[i - 1]
    const next = frames[i]
    if (prev !== undefined && next !== undefined) {
      diffs.push(extractChangeEvents(prev, next))
    }
  }
  return Object.freeze(diffs)
}

export type DiscreteSymmetryTransformName =
  | 'rot0'
  | 'rot90'
  | 'rot180'
  | 'rot270'
  | 'flipH_rot0'
  | 'flipH_rot90'
  | 'flipH_rot180'
  | 'flipH_rot270'

interface DiscreteCell {
  readonly row: number
  readonly col: number
  readonly value: bigint
}

interface TransformSpec {
  readonly name: DiscreteSymmetryTransformName
  readonly properRotation: boolean
  readonly map: (r: number, c: number) => readonly [number, number]
}

const DISCRETE_D4_TRANSFORMS: readonly TransformSpec[] = Object.freeze([
  { name: 'rot0', properRotation: true, map: (r, c) => [r, c] as const },
  { name: 'rot90', properRotation: true, map: (r, c) => [c, -r] as const },
  { name: 'rot180', properRotation: true, map: (r, c) => [-r, -c] as const },
  { name: 'rot270', properRotation: true, map: (r, c) => [-c, r] as const },
  { name: 'flipH_rot0', properRotation: false, map: (r, c) => [r, -c] as const },
  { name: 'flipH_rot90', properRotation: false, map: (r, c) => [-c, -r] as const },
  { name: 'flipH_rot180', properRotation: false, map: (r, c) => [-r, c] as const },
  { name: 'flipH_rot270', properRotation: false, map: (r, c) => [c, r] as const },
])

export interface CanonicalShapeSignatures {
  readonly translationSignature: string
  readonly se2CanonicalSignature: string
  readonly d4CanonicalSignature: string
  readonly se2Transform: DiscreteSymmetryTransformName
  readonly d4Transform: DiscreteSymmetryTransformName
}

function encodeNormalizedCells(
  cells: readonly DiscreteCell[],
  transform: (r: number, c: number) => readonly [number, number],
): string {
  if (cells.length === 0) {
    return ''
  }
  let minR = 0
  let minC = 0
  const mapped: { r: number; c: number; v: bigint }[] = []
  for (let i = 0; i < cells.length; i += 1) {
    const cell = cells[i]
    if (cell === undefined) {
      continue
    }
    const [nr, nc] = transform(cell.row, cell.col)
    if (i === 0) {
      minR = nr
      minC = nc
    } else {
      minR = minInt(minR, nr)
      minC = minInt(minC, nc)
    }
    mapped.push({ r: nr, c: nc, v: cell.value })
  }
  mapped.sort((a, b) => {
    const dr = (a.r - minR) - (b.r - minR)
    if (dr !== 0) {
      return dr < 0 ? -1 : 1
    }
    const dc = (a.c - minC) - (b.c - minC)
    if (dc !== 0) {
      return dc < 0 ? -1 : 1
    }
    if (a.v < b.v) {
      return -1
    }
    if (a.v > b.v) {
      return 1
    }
    return 0
  })
  const parts: string[] = []
  for (const m of mapped) {
    parts.push(`${m.r - minR},${m.c - minC}:${m.v.toString()}`)
  }
  return parts.join(';')
}

export function computeCanonicalShapeSignatures(
  cells: readonly { readonly row: number; readonly col: number; readonly value: bigint }[],
): CanonicalShapeSignatures {
  const translationSignature = encodeNormalizedCells(cells, (r, c) => [r, c])
  let bestSe2Sig = translationSignature
  let bestSe2Transform: DiscreteSymmetryTransformName = 'rot0'
  let bestD4Sig = translationSignature
  let bestD4Transform: DiscreteSymmetryTransformName = 'rot0'

  for (const spec of DISCRETE_D4_TRANSFORMS) {
    const sig = encodeNormalizedCells(cells, spec.map)
    if (spec.properRotation) {
      if (compareStrings(sig, bestSe2Sig) < 0) {
        bestSe2Sig = sig
        bestSe2Transform = spec.name
      }
    }
    if (compareStrings(sig, bestD4Sig) < 0) {
      bestD4Sig = sig
      bestD4Transform = spec.name
    }
  }

  return Object.freeze({
    translationSignature,
    se2CanonicalSignature: bestSe2Sig,
    d4CanonicalSignature: bestD4Sig,
    se2Transform: bestSe2Transform,
    d4Transform: bestD4Transform,
  })
}

export interface ObjectPose {
  readonly anchorRow: number
  readonly anchorCol: number
  readonly maxRow: number
  readonly maxCol: number
  readonly centroidRow: ExactRatio
  readonly centroidCol: ExactRatio
  readonly orientation: DiscreteSymmetryTransformName
}

export interface LocalSpritePatch {
  readonly cells: readonly DiscreteCell[]
  readonly cellCount: bigint
  readonly pose: ObjectPose
  readonly signatures: CanonicalShapeSignatures
}

export interface SpriteExtractionOptions {
  readonly backgroundValue?: bigint
  readonly groupByValue?: boolean
  readonly allowReflections?: boolean
}

const FOUR_NEIGHBORS: readonly (readonly [number, number])[] = Object.freeze([
  [-1, 0],
  [0, -1],
  [0, 1],
  [1, 0],
])

export function extractConnectedSprites(
  frame: DiscreteGridFrame,
  options: SpriteExtractionOptions = {},
): readonly LocalSpritePatch[] {
  const backgroundValue = options.backgroundValue ?? 0n
  const groupByValue = options.groupByValue ?? false
  const allowReflections = options.allowReflections ?? false
  const height = frame.length
  if (height === 0) {
    return Object.freeze([])
  }
  const width = frame[0]?.length ?? 0
  if (width === 0) {
    return Object.freeze([])
  }

  const visited = new Uint8Array(height * width)
  const patches: LocalSpritePatch[] = []

  for (let r = 0; r < height; r += 1) {
    const row = frame[r]
    if (row === undefined) {
      continue
    }
    for (let c = 0; c < width; c += 1) {
      const idx = r * width + c
      if (visited[idx] === 1) {
        continue
      }
      const val = row[c] ?? backgroundValue
      if (val === backgroundValue) {
        visited[idx] = 1
        continue
      }

      // 4-connected BFS with deterministic neighbor order
      const queueR: number[] = [r]
      const queueC: number[] = [c]
      visited[idx] = 1
      let head = 0
      const cells: DiscreteCell[] = []
      let minR = r
      let maxR = r
      let minC = c
      let maxC = c
      let sumR = 0n
      let sumC = 0n

      while (head < queueR.length) {
        const cr = queueR[head]!
        const cc = queueC[head]!
        head += 1
        const cVal = frame[cr]?.[cc] ?? backgroundValue
        cells.push(Object.freeze({ row: cr, col: cc, value: cVal }))
        minR = minInt(minR, cr)
        maxR = maxInt(maxR, cr)
        minC = minInt(minC, cc)
        maxC = maxInt(maxC, cc)
        sumR += BigInt(cr)
        sumC += BigInt(cc)

        for (const [dr, dc] of FOUR_NEIGHBORS) {
          const nr = cr + dr
          const nc = cc + dc
          if (nr < 0 || nr >= height || nc < 0 || nc >= width) {
            continue
          }
          const nIdx = nr * width + nc
          if (visited[nIdx] === 1) {
            continue
          }
          const nVal = frame[nr]?.[nc] ?? backgroundValue
          if (nVal === backgroundValue) {
            continue
          }
          if (groupByValue && nVal !== val) {
            continue
          }
          visited[nIdx] = 1
          queueR.push(nr)
          queueC.push(nc)
        }
      }

      const cellCount = BigInt(cells.length)
      const signatures = computeCanonicalShapeSignatures(cells)
      const pose: ObjectPose = Object.freeze({
        anchorRow: minR,
        anchorCol: minC,
        maxRow: maxR,
        maxCol: maxC,
        centroidRow: makeRatio(sumR, cellCount),
        centroidCol: makeRatio(sumC, cellCount),
        orientation: allowReflections ? signatures.d4Transform : signatures.se2Transform,
      })

      patches.push(
        Object.freeze({
          cells: Object.freeze(cells),
          cellCount,
          pose,
          signatures,
        }),
      )
    }
  }

  patches.sort((a, b) => {
    if (a.pose.anchorRow !== b.pose.anchorRow) {
      return a.pose.anchorRow < b.pose.anchorRow ? -1 : 1
    }
    if (a.pose.anchorCol !== b.pose.anchorCol) {
      return a.pose.anchorCol < b.pose.anchorCol ? -1 : 1
    }
    return compareStrings(a.signatures.d4CanonicalSignature, b.signatures.d4CanonicalSignature)
  })

  return Object.freeze(patches)
}

export type ObjectMotionKind =
  | 'agent_controlled'
  | 'exogenous_drift'
  | 'hybrid_controlled_with_drift'
  | 'static_landmark'
  | 'unobserved_motion'
  | 'unobserved_wait'

export interface ObjectTransitionStep {
  readonly tick: bigint
  readonly action: string
  readonly dRow: number
  readonly dCol: number
  readonly orientationChanged: boolean
  readonly fromPose: ObjectPose
  readonly toPose: ObjectPose
}

export interface ExogenousDriftRule {
  readonly objectId: string
  readonly canonicalSignature: string
  readonly waitAction: string
  readonly observedWaitMotions: readonly string[]
  readonly waitMovedTicks: bigint
}

export interface PersistentObjectTrack {
  readonly id: string
  readonly canonicalSignature: string
  readonly firstTick: bigint
  readonly lastTick: bigint
  readonly posesByTick: ReadonlyMap<bigint, ObjectPose>
  readonly transitions: readonly ObjectTransitionStep[]
  readonly motionKind: ObjectMotionKind
  readonly actionToMotionVectors: ReadonlyMap<string, readonly string[]>
  readonly waitMovedTicks: bigint
  readonly waitStaticTicks: bigint
  readonly rotationEventsObserved: bigint
}

export interface ObjectDiscoveryConfig {
  readonly backgroundValue?: bigint
  readonly allowReflections?: boolean
  readonly groupByValue?: boolean
  readonly waitAction?: string
  readonly maxMatchManhattanDistance?: bigint
}

export interface FrameObservationStep {
  readonly frame: DiscreteGridFrame
  readonly actionTakenBefore?: string
}

export interface ObjectDiscoveryResult {
  readonly frameCount: bigint
  readonly diffs: readonly FrameDiffSummary[]
  readonly totalGridCellsScanned: bigint
  readonly totalChangeEvents: bigint
  readonly sparseEventCompressionRatio: ExactRatio
  readonly objects: readonly PersistentObjectTrack[]
  readonly agentControlledIds: readonly string[]
  readonly exogenousDriftIds: readonly string[]
  readonly staticLandmarkIds: readonly string[]
  readonly unobservedWaitIds?: readonly string[]
  readonly waitEqualsIdRefuted: boolean
  readonly exogenousRules: readonly ExogenousDriftRule[]
}

function encodeMotionVector(dRow: number, dCol: number, orientationChanged: boolean): string {
  return `${dRow},${dCol},${orientationChanged ? 'rot' : 'norot'}`
}

function manhattanPoseDistance(a: ObjectPose, b: ObjectPose): bigint {
  return BigInt(absInt(a.anchorRow - b.anchorRow) + absInt(a.anchorCol - b.anchorCol))
}

/**
 * Exact pure-BigInt minimum-cost bipartite matching (Kuhn-Munkres / Hungarian algorithm)
 * for any rectangular cost matrix with rows <= cols.
 */
function solveMinCostBipartiteMatchingBigInt(
  costMatrix: readonly (readonly bigint[])[],
): readonly number[] {
  const rows = costMatrix.length
  if (rows === 0) {
    return []
  }
  const cols = costMatrix[0]?.length ?? 0
  if (cols < rows) {
    throw new Error(`Hungarian matching requires rows <= cols, received ${rows}x${cols}`)
  }

  let maxAbs = 1n
  for (let i = 0; i < rows; i += 1) {
    const row = costMatrix[i]!
    for (let j = 0; j < cols; j += 1) {
      const a = bigintAbs(row[j] ?? 0n)
      if (a > maxAbs) {
        maxAbs = a
      }
    }
  }
  const bigInf = maxAbs * BigInt(4 * (rows + cols) + 16) + 10n

  const u = new Array<bigint>(rows + 1).fill(0n)
  const v = new Array<bigint>(cols + 1).fill(0n)
  const p = new Array<number>(cols + 1).fill(0)
  const way = new Array<number>(cols + 1).fill(0)

  for (let i = 1; i <= rows; i += 1) {
    p[0] = i
    let j0 = 0
    const minv = new Array<bigint>(cols + 1).fill(bigInf)
    const used = new Uint8Array(cols + 1)

    do {
      used[j0] = 1
      const i0 = p[j0]!
      let delta = bigInf
      let j1 = 0
      const rowCost = costMatrix[i0 - 1]!
      const ui0 = u[i0]!
      for (let j = 1; j <= cols; j += 1) {
        if (used[j] === 0) {
          const cur = (rowCost[j - 1] ?? 0n) - ui0 - v[j]!
          if (cur < minv[j]!) {
            minv[j] = cur
            way[j] = j0
          }
          if (minv[j]! < delta) {
            delta = minv[j]!
            j1 = j
          }
        }
      }
      for (let j = 0; j <= cols; j += 1) {
        if (used[j] === 1) {
          u[p[j]!] = u[p[j]!]! + delta
          v[j] = v[j]! - delta
        } else {
          minv[j] = minv[j]! - delta
        }
      }
      j0 = j1
    } while (p[j0]! !== 0)

    do {
      const j1 = way[j0]!
      p[j0] = p[j1]!
      j0 = j1
    } while (j0 !== 0)
  }

  const rowToCol = new Array<number>(rows).fill(-1)
  for (let j = 1; j <= cols; j += 1) {
    const r = p[j]!
    if (r > 0) {
      rowToCol[r - 1] = j - 1
    }
  }
  return rowToCol
}

/**
 * Computes connected components of actions linked by shared observed motion vectors.
 * Returns a map from action name -> deterministic component ID.
 */
function computeActionMotionComponents(
  actionSets: ReadonlyMap<string, ReadonlySet<string>>,
  ignoreVector?: string,
): ReadonlyMap<string, number> {
  const actions = [...actionSets.keys()].sort(compareStrings)
  const compByAction = new Map<string, number>()
  let nextComp = 0

  for (const startAct of actions) {
    if (compByAction.has(startAct)) {
      continue
    }
    const compId = nextComp
    nextComp += 1
    const queue: string[] = [startAct]
    compByAction.set(startAct, compId)
    let head = 0

    while (head < queue.length) {
      const curAct = queue[head]!
      head += 1
      const curSet = actionSets.get(curAct)
      if (curSet === undefined) {
        continue
      }
      for (const otherAct of actions) {
        if (compByAction.has(otherAct)) {
          continue
        }
        const otherSet = actionSets.get(otherAct)
        if (otherSet === undefined) {
          continue
        }
        let sharesMotion = false
        for (const vec of curSet) {
          if (ignoreVector !== undefined && vec === ignoreVector) {
            continue
          }
          if (otherSet.has(vec)) {
            sharesMotion = true
            break
          }
        }
        if (sharesMotion) {
          compByAction.set(otherAct, compId)
          queue.push(otherAct)
        }
      }
    }
  }

  return compByAction
}

interface MutableTrack {
  readonly id: string
  readonly canonicalSignature: string
  readonly firstTick: bigint
  lastTick: bigint
  lastPose: ObjectPose
  readonly posesByTick: Map<bigint, ObjectPose>
  readonly transitions: ObjectTransitionStep[]
  rotationEventsObserved: bigint
}

export function discoverPersistentObjects(
  steps: readonly FrameObservationStep[],
  config: ObjectDiscoveryConfig = {},
): ObjectDiscoveryResult {
  const backgroundValue = config.backgroundValue ?? 0n
  const allowReflections = config.allowReflections ?? false
  const groupByValue = config.groupByValue ?? false
  const waitAction = config.waitAction ?? 'wait'
  const maxMatchDist = config.maxMatchManhattanDistance

  const spriteSigOf = (patch: LocalSpritePatch): string =>
    allowReflections ? patch.signatures.d4CanonicalSignature : patch.signatures.se2CanonicalSignature

  const diffs: FrameDiffSummary[] = []
  let totalGridCellsScanned = 0n
  let totalChangeEvents = 0n
  let waitEqualsIdRefuted = false

  const tracks: MutableTrack[] = []
  let nextTrackNumber = 0n

  for (let t = 0; t < steps.length; t += 1) {
    const tick = BigInt(t)
    const step = steps[t]
    if (step === undefined) {
      continue
    }

    const action = step.actionTakenBefore ?? waitAction
    if (t > 0) {
      const prevStep = steps[t - 1]
      if (prevStep !== undefined) {
        const diff = extractChangeEvents(prevStep.frame, step.frame)
        diffs.push(diff)
        totalGridCellsScanned += diff.totalCells
        totalChangeEvents += diff.changedCellCount
        if (action === waitAction && diff.changedCellCount > 0n) {
          waitEqualsIdRefuted = true
        }
      }
    }

    const patches = extractConnectedSprites(step.frame, {
      backgroundValue,
      groupByValue,
      allowReflections,
    })

    if (t === 0) {
      for (const patch of patches) {
        const id = `obj_${nextTrackNumber.toString()}`
        nextTrackNumber += 1n
        const posesByTick = new Map<bigint, ObjectPose>()
        posesByTick.set(tick, patch.pose)
        tracks.push({
          id,
          canonicalSignature: spriteSigOf(patch),
          firstTick: tick,
          lastTick: tick,
          lastPose: patch.pose,
          posesByTick,
          transitions: [],
          rotationEventsObserved: 0n,
        })
      }
      continue
    }

    // Group existing tracks and new patches by SE(2)/D4 canonical shape signature
    const tracksBySig = new Map<string, number[]>()
    for (let ti = 0; ti < tracks.length; ti += 1) {
      const sig = tracks[ti]!.canonicalSignature
      let arr = tracksBySig.get(sig)
      if (arr === undefined) {
        arr = []
        tracksBySig.set(sig, arr)
      }
      arr.push(ti)
    }

    const patchesBySig = new Map<string, number[]>()
    for (let pi = 0; pi < patches.length; pi += 1) {
      const sig = spriteSigOf(patches[pi]!)
      let arr = patchesBySig.get(sig)
      if (arr === undefined) {
        arr = []
        patchesBySig.set(sig, arr)
      }
      arr.push(pi)
    }

    const matchedPatches = new Set<number>()
    const matchedPairs: { readonly trackIdx: number; readonly patchIdx: number }[] = []

    // Exact pure-BigInt minimum-cost bipartite matching (Hungarian algorithm) per shape class
    for (const sig of [...tracksBySig.keys()].sort(compareStrings)) {
      const classTracks = tracksBySig.get(sig)!
      const classPatches = patchesBySig.get(sig)
      if (classPatches === undefined || classPatches.length === 0) {
        continue
      }
      const m = classTracks.length
      const n = classPatches.length
      const rotScale = BigInt(maxInt(m, n)) + 2n

      let maxValidCost = 0n
      const validCosts: (bigint | null)[][] = []
      for (let i = 0; i < m; i += 1) {
        const tr = tracks[classTracks[i]!]!
        const row: (bigint | null)[] = []
        for (let j = 0; j < n; j += 1) {
          const patch = patches[classPatches[j]!]!
          const dist = manhattanPoseDistance(tr.lastPose, patch.pose)
          if (maxMatchDist !== undefined && dist > maxMatchDist) {
            row.push(null)
          } else {
            const rotPenalty = tr.lastPose.orientation === patch.pose.orientation ? 0n : 1n
            const edgeCost = dist * rotScale + rotPenalty
            if (edgeCost > maxValidCost) {
              maxValidCost = edgeCost
            }
            row.push(edgeCost)
          }
        }
        validCosts.push(row)
      }

      // Pad with m dummy "leave track unmatched" columns so maximum valid cardinality is strictly preferred
      const unmatchedCost = BigInt(minInt(m, n) + 1) * (maxValidCost + 1n) + 1n
      const forbiddenCost = BigInt(m + 1) * unmatchedCost + 1n
      const costMatrix: bigint[][] = []
      for (let i = 0; i < m; i += 1) {
        const row = new Array<bigint>(n + m)
        for (let j = 0; j < n; j += 1) {
          const vc = validCosts[i]![j]
          row[j] = vc === null || vc === undefined ? forbiddenCost : vc
        }
        for (let j = 0; j < m; j += 1) {
          row[n + j] = unmatchedCost
        }
        costMatrix.push(row)
      }

      const assignment = solveMinCostBipartiteMatchingBigInt(costMatrix)
      for (let i = 0; i < m; i += 1) {
        const col = assignment[i]!
        if (col >= 0 && col < n && validCosts[i]![col] !== null) {
          const trackIdx = classTracks[i]!
          const patchIdx = classPatches[col]!
          matchedPatches.add(patchIdx)
          matchedPairs.push({ trackIdx, patchIdx })
        }
      }
    }

    for (const pair of matchedPairs) {
      const tr = tracks[pair.trackIdx]!
      const patch = patches[pair.patchIdx]!
      const prevPose = tr.lastPose
      const nextPose = patch.pose
      const dRow = nextPose.anchorRow - prevPose.anchorRow
      const dCol = nextPose.anchorCol - prevPose.anchorCol
      const orientationChanged = prevPose.orientation !== nextPose.orientation

      if (tr.lastTick === tick - 1n) {
        tr.transitions.push(
          Object.freeze({
            tick,
            action,
            dRow,
            dCol,
            orientationChanged,
            fromPose: prevPose,
            toPose: nextPose,
          }),
        )
        if (orientationChanged) {
          tr.rotationEventsObserved += 1n
        }
      }
      tr.lastTick = tick
      tr.lastPose = nextPose
      tr.posesByTick.set(tick, nextPose)
    }

    // Unmatched patches register as newly appeared persistent objects
    for (let pi = 0; pi < patches.length; pi += 1) {
      if (matchedPatches.has(pi)) {
        continue
      }
      const patch = patches[pi]!
      const id = `obj_${nextTrackNumber.toString()}`
      nextTrackNumber += 1n
      const posesByTick = new Map<bigint, ObjectPose>()
      posesByTick.set(tick, patch.pose)
      tracks.push({
        id,
        canonicalSignature: spriteSigOf(patch),
        firstTick: tick,
        lastTick: tick,
        lastPose: patch.pose,
        posesByTick,
        transitions: [],
        rotationEventsObserved: 0n,
      })
    }
  }

  // Classify causal control vs exogenous drift for each discovered object
  const ZERO_MOTION_VEC = encodeMotionVector(0, 0, false)
  const finalObjects: PersistentObjectTrack[] = []
  const agentControlledIds: string[] = []
  const exogenousDriftIds: string[] = []
  const staticLandmarkIds: string[] = []
  const unobservedWaitIds: string[] = []
  const exogenousRules: ExogenousDriftRule[] = []

  for (const tr of tracks) {
    const actionMap = new Map<string, Set<string>>()
    let waitMovedTicks = 0n
    let waitStaticTicks = 0n
    let anyMoved = false
    const waitMotionSet = new Set<string>()

    for (const trans of tr.transitions) {
      const moved = trans.dRow !== 0 || trans.dCol !== 0 || trans.orientationChanged
      if (moved) {
        anyMoved = true
      }
      const vec = encodeMotionVector(trans.dRow, trans.dCol, trans.orientationChanged)
      let set = actionMap.get(trans.action)
      if (set === undefined) {
        set = new Set<string>()
        actionMap.set(trans.action, set)
      }
      set.add(vec)

      if (trans.action === waitAction) {
        if (moved) {
          waitMovedTicks += 1n
          waitMotionSet.add(vec)
          waitEqualsIdRefuted = true
        } else {
          waitStaticTicks += 1n
        }
      }
    }

    const frozenActionMap = new Map<string, readonly string[]>()
    for (const key of [...actionMap.keys()].sort(compareStrings)) {
      const vecs = [...(actionMap.get(key) ?? new Set<string>())].sort(compareStrings)
      frozenActionMap.set(key, Object.freeze(vecs))
    }

    // Determine whether distinct actions genuinely induce functionally distinct motion sets
    const waitObserved = waitMovedTicks > 0n || waitStaticTicks > 0n
    const nonWaitActionNames = [...actionMap.keys()].filter(k => k !== waitAction).sort(compareStrings)
    let actionInducesDistinctMotion = false

    if (anyMoved && nonWaitActionNames.length > 0) {
      if (waitMovedTicks > 0n) {
        // Exogenous drift is already confirmed on wait; require at least one non-wait action
        // to occupy a strictly disjoint overlap component from waitAction (separating genuine
        // hybrid control from exogenous bouncing/two-velocity drift).
        const comps = computeActionMotionComponents(actionMap)
        const waitComp = comps.get(waitAction)
        for (const actName of nonWaitActionNames) {
          if (comps.get(actName) !== waitComp) {
            actionInducesDistinctMotion = true
            break
          }
        }
      } else if (waitObserved) {
        // Wait was observed and NEVER moved the object, while at least one non-wait action moved it.
        for (const actName of nonWaitActionNames) {
          const actVecs = actionMap.get(actName)
          if (actVecs !== undefined) {
            for (const v of actVecs) {
              if (v !== ZERO_MOTION_VEC) {
                actionInducesDistinctMotion = true
                break
              }
            }
          }
          if (actionInducesDistinctMotion) {
            break
          }
        }
      } else if (nonWaitActionNames.length >= 2) {
        // Wait was never observed: require distinct actions to lie in >= 2 disjoint motion
        // components (testing both full motion sets and non-zero motion sets to tolerate wall blocks).
        const fullComps = computeActionMotionComponents(actionMap)
        const uniqueFull = new Set<number>(fullComps.values())
        if (uniqueFull.size >= 2) {
          actionInducesDistinctMotion = true
        } else {
          const nonZeroActionMap = new Map<string, Set<string>>()
          for (const actName of nonWaitActionNames) {
            const nz = new Set<string>()
            for (const v of actionMap.get(actName) ?? new Set<string>()) {
              if (v !== ZERO_MOTION_VEC) {
                nz.add(v)
              }
            }
            if (nz.size > 0) {
              nonZeroActionMap.set(actName, nz)
            }
          }
          if (nonZeroActionMap.size >= 2) {
            const nzComps = computeActionMotionComponents(nonZeroActionMap)
            if (new Set<number>(nzComps.values()).size >= 2) {
              actionInducesDistinctMotion = true
            }
          }
        }
      }
    }

    let motionKind: ObjectMotionKind
    if (tr.transitions.length === 0) {
      motionKind = 'unobserved_motion'
    } else if (!anyMoved) {
      motionKind = 'static_landmark'
      staticLandmarkIds.push(tr.id)
    } else if (waitMovedTicks > 0n && !actionInducesDistinctMotion) {
      motionKind = 'exogenous_drift'
      exogenousDriftIds.push(tr.id)
      exogenousRules.push(
        Object.freeze({
          objectId: tr.id,
          canonicalSignature: tr.canonicalSignature,
          waitAction,
          observedWaitMotions: Object.freeze([...waitMotionSet].sort(compareStrings)),
          waitMovedTicks,
        }),
      )
    } else if (waitMovedTicks > 0n && actionInducesDistinctMotion) {
      motionKind = 'hybrid_controlled_with_drift'
      agentControlledIds.push(tr.id)
      exogenousDriftIds.push(tr.id)
      exogenousRules.push(
        Object.freeze({
          objectId: tr.id,
          canonicalSignature: tr.canonicalSignature,
          waitAction,
          observedWaitMotions: Object.freeze([...waitMotionSet].sort(compareStrings)),
          waitMovedTicks,
        }),
      )
    } else if (!waitObserved && !actionInducesDistinctMotion) {
      motionKind = 'unobserved_wait'
      unobservedWaitIds.push(tr.id)
    } else {
      motionKind = 'agent_controlled'
      agentControlledIds.push(tr.id)
    }

    finalObjects.push(
      Object.freeze({
        id: tr.id,
        canonicalSignature: tr.canonicalSignature,
        firstTick: tr.firstTick,
        lastTick: tr.lastTick,
        posesByTick: tr.posesByTick,
        transitions: Object.freeze(tr.transitions),
        motionKind,
        actionToMotionVectors: frozenActionMap,
        waitMovedTicks,
        waitStaticTicks,
        rotationEventsObserved: tr.rotationEventsObserved,
      }),
    )
  }

  return Object.freeze({
    frameCount: BigInt(steps.length),
    diffs: Object.freeze(diffs),
    totalGridCellsScanned,
    totalChangeEvents,
    sparseEventCompressionRatio: makeRatio(
      totalChangeEvents,
      totalGridCellsScanned > 0n ? totalGridCellsScanned : 1n,
    ),
    objects: Object.freeze(finalObjects),
    agentControlledIds: Object.freeze(agentControlledIds),
    exogenousDriftIds: Object.freeze(exogenousDriftIds),
    staticLandmarkIds: Object.freeze(staticLandmarkIds),
    unobservedWaitIds: Object.freeze(unobservedWaitIds),
    waitEqualsIdRefuted,
    exogenousRules: Object.freeze(exogenousRules),
  })
}

// ----------------------------------------------------------------------------
// 1b. Noise Glitch vs Structural Contradiction Guard (Spohn Rank +1 vs k=1 Split)
// ----------------------------------------------------------------------------

export interface GlitchGuardObservation {
  readonly tick: bigint
  readonly contextKey: string
  readonly action: string
  readonly expectedObsKey: string
  readonly observedObsKey: string
  readonly isActiveReprobe?: boolean
}

export type GlitchGuardVerdict =
  | 'consistent'
  | 'spohn_glitch_absorbed'
  | 'structural_contradiction'

export interface MismatchRecord {
  readonly signatureKey: string
  readonly contextKey: string
  readonly action: string
  readonly expectedObsKey: string
  readonly observedObsKey: string
  readonly firstTick: bigint
  readonly lastTick: bigint
  readonly occurrences: bigint
  readonly activelyReproduced: boolean
  readonly spohnDiscrepancyRank: DiscreteCost
}

export interface OntologySplitTrigger {
  readonly splitIndex: bigint
  readonly tick: bigint
  readonly contextKey: string
  readonly action: string
  readonly expectedObsKey: string
  readonly observedObsKey: string
  readonly cause: 'repeated_deterministic_contradiction' | 'actively_reproduced_contradiction'
}

export interface GlitchGuardDecision {
  readonly verdict: GlitchGuardVerdict
  readonly spohnPenalty: DiscreteCost
  readonly triggerOntologySplit: boolean
  readonly recommendReprobe: boolean
  readonly splitTrigger: OntologySplitTrigger | null
  readonly reason: string
}

export interface GuardedNormalizationResult {
  readonly normalized: ReadonlyMap<string, DiscreteCost>
  readonly rawMin: DiscreteCost
  readonly collapsedToEmpty: boolean
}

interface MutableMismatch {
  readonly signatureKey: string
  readonly contextKey: string
  readonly action: string
  readonly expectedObsKey: string
  readonly observedObsKey: string
  readonly firstTick: bigint
  lastTick: bigint
  occurrences: bigint
  activelyReproduced: boolean
  spohnDiscrepancyRank: DiscreteCost
}

/**
 * Separates transient single-tick sensor glitches (absorbed as Spohn rank +1 without
 * ontology thrashing) from repeatable deterministic contradictions (triggering immediate
 * k = 1 structural refinement when repeated or actively reproduced by re-probing).
 */
export class GlitchOrContradictionGuard {
  readonly repeatThreshold: bigint
  readonly glitchRankStep: DiscreteCost

  private readonly mismatches = new Map<string, MutableMismatch>()
  private readonly pendingReprobes = new Set<string>()
  private readonly splits: OntologySplitTrigger[] = []
  private cumulativeGlitchRank: DiscreteCost = ZERO_COST

  constructor(options: { readonly repeatThreshold?: bigint; readonly glitchRankStep?: bigint } = {}) {
    const threshold = options.repeatThreshold ?? 2n
    if (threshold < 2n) {
      throw new Error(`repeatThreshold must be >= 2 to absorb 1-tick glitches, received ${threshold.toString()}`)
    }
    this.repeatThreshold = threshold
    this.glitchRankStep = finiteCost(options.glitchRankStep ?? 1n)
  }

  private contextActionKey(contextKey: string, action: string): string {
    return `${contextKey}\u001f${action}`
  }

  private mismatchKey(
    contextKey: string,
    action: string,
    expectedObsKey: string,
    observedObsKey: string,
  ): string {
    return `${contextKey}\u001f${action}\u001f${expectedObsKey}\u001f${observedObsKey}`
  }

  observeOutcome(event: GlitchGuardObservation): GlitchGuardDecision {
    const caKey = this.contextActionKey(event.contextKey, event.action)
    if (event.expectedObsKey === event.observedObsKey) {
      if (event.isActiveReprobe) {
        this.pendingReprobes.delete(caKey)
      }
      return Object.freeze({
        verdict: 'consistent',
        spohnPenalty: ZERO_COST,
        triggerOntologySplit: false,
        recommendReprobe: false,
        splitTrigger: null,
        reason: event.isActiveReprobe
          ? 'reprobe_confirmed_prior_mismatch_was_transient_glitch'
          : 'matches_predicted_observation',
      })
    }

    const mKey = this.mismatchKey(
      event.contextKey,
      event.action,
      event.expectedObsKey,
      event.observedObsKey,
    )
    const existing = this.mismatches.get(mKey)
    if (existing === undefined) {
      const created: MutableMismatch = {
        signatureKey: mKey,
        contextKey: event.contextKey,
        action: event.action,
        expectedObsKey: event.expectedObsKey,
        observedObsKey: event.observedObsKey,
        firstTick: event.tick,
        lastTick: event.tick,
        occurrences: 1n,
        activelyReproduced: event.isActiveReprobe === true,
        spohnDiscrepancyRank: this.glitchRankStep,
      }
      this.mismatches.set(mKey, created)

      if (event.isActiveReprobe === true) {
        this.pendingReprobes.delete(caKey)
        const trigger: OntologySplitTrigger = Object.freeze({
          splitIndex: BigInt(this.splits.length + 1),
          tick: event.tick,
          contextKey: event.contextKey,
          action: event.action,
          expectedObsKey: event.expectedObsKey,
          observedObsKey: event.observedObsKey,
          cause: 'actively_reproduced_contradiction',
        })
        this.splits.push(trigger)
        return Object.freeze({
          verdict: 'structural_contradiction',
          spohnPenalty: INF_COST,
          triggerOntologySplit: true,
          recommendReprobe: false,
          splitTrigger: trigger,
          reason: 'active_reprobe_reproduced_divergence_triggering_k1_split',
        })
      }

      this.cumulativeGlitchRank = costAdd(this.cumulativeGlitchRank, this.glitchRankStep)
      this.pendingReprobes.add(caKey)
      return Object.freeze({
        verdict: 'spohn_glitch_absorbed',
        spohnPenalty: this.glitchRankStep,
        triggerOntologySplit: false,
        recommendReprobe: true,
        splitTrigger: null,
        reason: 'unrepeated_single_tick_mismatch_absorbed_as_spohn_rank_plus_1',
      })
    }

    // Repeated mismatch on identical (context, action, expected, observed)
    existing.lastTick = event.tick
    existing.occurrences += 1n
    if (event.isActiveReprobe === true) {
      existing.activelyReproduced = true
    }
    existing.spohnDiscrepancyRank = costAdd(existing.spohnDiscrepancyRank, this.glitchRankStep)

    if (existing.activelyReproduced || existing.occurrences >= this.repeatThreshold) {
      this.pendingReprobes.delete(caKey)
      const cause = existing.activelyReproduced
        ? 'actively_reproduced_contradiction'
        : 'repeated_deterministic_contradiction'
      const trigger: OntologySplitTrigger = Object.freeze({
        splitIndex: BigInt(this.splits.length + 1),
        tick: event.tick,
        contextKey: event.contextKey,
        action: event.action,
        expectedObsKey: event.expectedObsKey,
        observedObsKey: event.observedObsKey,
        cause,
      })
      this.splits.push(trigger)
      return Object.freeze({
        verdict: 'structural_contradiction',
        spohnPenalty: INF_COST,
        triggerOntologySplit: true,
        recommendReprobe: false,
        splitTrigger: trigger,
        reason:
          cause === 'actively_reproduced_contradiction'
            ? 'active_reprobe_reproduced_divergence_triggering_k1_split'
            : 'repeated_deterministic_contradiction_triggering_k1_split',
      })
    }

    this.cumulativeGlitchRank = costAdd(this.cumulativeGlitchRank, this.glitchRankStep)
    return Object.freeze({
      verdict: 'spohn_glitch_absorbed',
      spohnPenalty: this.glitchRankStep,
      triggerOntologySplit: false,
      recommendReprobe: true,
      splitTrigger: null,
      reason: 'below_repeat_threshold_absorbed_as_spohn_glitch',
    })
  }

  confirmReprobeConsistent(contextKey: string, action: string): boolean {
    return this.pendingReprobes.delete(this.contextActionKey(contextKey, action))
  }

  /**
   * Guarded Spohn normalization enforcing the fail-closed invariant:
   *   if min_u r(u) = inf, every entry remains inf (never inf -. inf = 0).
   */
  static applyGuardedSpohnNormalization(
    rawRanks: ReadonlyMap<string, DiscreteCost>,
  ): GuardedNormalizationResult {
    let rawMin: DiscreteCost = INF_COST
    for (const r of rawRanks.values()) {
      if (costLt(r, rawMin)) {
        rawMin = r
      }
    }
    if (!isFiniteCost(rawMin)) {
      return Object.freeze({
        normalized: new Map<string, DiscreteCost>(),
        rawMin: INF_COST,
        collapsedToEmpty: true,
      })
    }
    const normalized = new Map<string, DiscreteCost>()
    const keys = [...rawRanks.keys()].sort(compareStrings)
    for (const k of keys) {
      const r = rawRanks.get(k) ?? INF_COST
      if (isFiniteCost(r)) {
        normalized.set(k, costMonus(r, rawMin))
      }
    }
    return Object.freeze({
      normalized,
      rawMin,
      collapsedToEmpty: false,
    })
  }

  getCumulativeGlitchRank(): DiscreteCost {
    return this.cumulativeGlitchRank
  }

  getOntologySplitCount(): bigint {
    return BigInt(this.splits.length)
  }

  getSplitTriggers(): readonly OntologySplitTrigger[] {
    return Object.freeze([...this.splits])
  }

  getPendingReprobes(): readonly string[] {
    return Object.freeze([...this.pendingReprobes].sort(compareStrings))
  }

  getMismatchRecords(): readonly MismatchRecord[] {
    const out: MismatchRecord[] = []
    for (const key of [...this.mismatches.keys()].sort(compareStrings)) {
      const rec = this.mismatches.get(key)
      if (rec !== undefined) {
        out.push(Object.freeze({ ...rec }))
      }
    }
    return Object.freeze(out)
  }
}

// ============================================================================
// 2. Active Minimax Causal Discovery & Ranked Predictive State Representations
// ============================================================================

/**
 * Strictly opaque partially observable discrete world interface.
 * The learner has ZERO access to hidden state S or true (tau, lambda), only reset/step.
 */
export interface OpaquePomdpWorld<A extends string = string, O extends string = string> {
  readonly id: string
  readonly actions: readonly A[]
  readonly observationAlphabet: readonly O[]
  reset(): O
  step(action: A): O
}

export interface DiscreteAutomatonHypothesis<A extends string = string, O extends string = string> {
  readonly id: string
  readonly states: readonly string[]
  readonly initialState: string
  readonly initialObservation: O
  readonly transition: (state: string, action: A) => string
  readonly observe: (state: string, action?: A) => O
  readonly descriptionLengthBits?: bigint
}

export interface HypothesisStatePair {
  readonly hypId: string
  readonly state: string
}

export function keyOfHypothesisStatePair(pair: HypothesisStatePair): string {
  return `${pair.hypId}\u001e${pair.state}`
}

export interface ProbeSimulationResult<O extends string = string> {
  readonly finalState: string
  readonly observations: readonly O[]
  readonly traceKey: string
}

export function simulateAutomatonProbe<A extends string, O extends string>(
  hypothesis: DiscreteAutomatonHypothesis<A, O>,
  probe: readonly A[],
  startState?: string,
): ProbeSimulationResult<O> {
  let cur = startState ?? hypothesis.initialState
  const observations: O[] = []
  for (let i = 0; i < probe.length; i += 1) {
    const act = probe[i]!
    cur = hypothesis.transition(cur, act)
    observations.push(hypothesis.observe(cur, act))
  }
  return Object.freeze({
    finalState: cur,
    observations: Object.freeze(observations),
    traceKey: encodeStringSequence(observations),
  })
}

export interface MinimaxProbeCandidate<A extends string, O extends string> {
  readonly hypothesis: DiscreteAutomatonHypothesis<A, O>
  readonly currentState?: string
}

export interface MinimaxProbeSelection<A extends string = string> {
  readonly probe: readonly A[]
  readonly worstCaseRemaining: bigint
  readonly currentActiveCount: bigint
  readonly distinctOutcomeBuckets: bigint
  readonly evaluatedProbeCount: bigint
  readonly guaranteesUniqueIdentification: boolean
}

export interface SelectMinimaxProbeOptions {
  readonly maxProbeLength?: number
  readonly startFromInitial?: boolean
  readonly maxEvaluatedProbes?: bigint
  /**
   * When true, counts distinct hypothesis IDs per outcome bucket (best for model identification);
   * when false, counts distinct (hypothesis, state) pairs (best for joint state+model localization).
   */
  readonly countDistinctHypothesesOnly?: boolean
}

/**
 * Exact minimax distinguishing probe selection:
 *   e* = argmin_e max_o |{ H in H_active : H(e) = o }|
 * Tie-breaks strictly by shortest probe length |e|, then largest number of distinct
 * outcome buckets, then canonical lexicographic order.
 */
export function selectMinimaxDistinguishingProbe<A extends string, O extends string>(
  activeCandidates: readonly MinimaxProbeCandidate<A, O>[],
  actions: readonly A[],
  options: SelectMinimaxProbeOptions = {},
): MinimaxProbeSelection<A> {
  const sortedActions = [...new Set(actions)].sort(compareStrings)
  if (sortedActions.length === 0) {
    throw new Error('selectMinimaxDistinguishingProbe requires at least one action')
  }
  const maxLen = maxInt(1, options.maxProbeLength ?? 4)
  const startFromInitial = options.startFromInitial ?? true
  const maxEvaluated = options.maxEvaluatedProbes ?? 16384n
  const countHypsOnly = options.countDistinctHypothesesOnly ?? false

  const activeCount = countHypsOnly
    ? BigInt(new Set(activeCandidates.map(c => c.hypothesis.id)).size)
    : BigInt(activeCandidates.length)

  if (activeCount <= 1n) {
    return Object.freeze({
      probe: Object.freeze([sortedActions[0]!]),
      worstCaseRemaining: activeCount,
      currentActiveCount: activeCount,
      distinctOutcomeBuckets: activeCount,
      evaluatedProbeCount: 0n,
      guaranteesUniqueIdentification: true,
    })
  }

  let bestProbe: readonly A[] = [sortedActions[0]!]
  let bestWorstCase = activeCount + 1n
  let bestBuckets = 0n
  let bestLen = maxLen + 1
  let evaluatedCount = 0n

  // BFS-style enumeration by exact length l = 1..maxLen in canonical lexicographic order
  let frontier: readonly (readonly A[])[] = [[]]

  for (let len = 1; len <= maxLen; len += 1) {
    const nextFrontier: (readonly A[])[] = []
    let foundOptimalAtThisLen = false

    for (const prefix of frontier) {
      for (const act of sortedActions) {
        if (evaluatedCount >= maxEvaluated) {
          break
        }
        const probe: readonly A[] = [...prefix, act]
        nextFrontier.push(probe)
        evaluatedCount += 1n

        const buckets = new Map<string, Set<string>>()
        for (let i = 0; i < activeCandidates.length; i += 1) {
          const cand = activeCandidates[i]!
          const s0 = startFromInitial
            ? cand.hypothesis.initialState
            : (cand.currentState ?? cand.hypothesis.initialState)
          const sim = simulateAutomatonProbe(cand.hypothesis, probe, s0)
          const memberId = countHypsOnly
            ? cand.hypothesis.id
            : `${cand.hypothesis.id}\u001e${s0}`
          let bucket = buckets.get(sim.traceKey)
          if (bucket === undefined) {
            bucket = new Set<string>()
            buckets.set(sim.traceKey, bucket)
          }
          bucket.add(memberId)
        }

        let worstCase = 0n
        for (const members of buckets.values()) {
          const sz = BigInt(members.size)
          if (sz > worstCase) {
            worstCase = sz
          }
        }
        const bucketCount = BigInt(buckets.size)

        const isBetter =
          worstCase < bestWorstCase ||
          (worstCase === bestWorstCase && len < bestLen) ||
          (worstCase === bestWorstCase && len === bestLen && bucketCount > bestBuckets)

        if (isBetter) {
          bestProbe = Object.freeze(probe)
          bestWorstCase = worstCase
          bestBuckets = bucketCount
          bestLen = len
          if (worstCase === 1n) {
            // Theoretical global optimum at shortest possible length in lex order
            foundOptimalAtThisLen = true
            break
          }
        }
      }
      if (foundOptimalAtThisLen || evaluatedCount >= maxEvaluated) {
        break
      }
    }

    if (foundOptimalAtThisLen || evaluatedCount >= maxEvaluated) {
      break
    }
    frontier = nextFrontier
  }

  return Object.freeze({
    probe: bestProbe,
    worstCaseRemaining: bestWorstCase,
    currentActiveCount: activeCount,
    distinctOutcomeBuckets: bestBuckets,
    evaluatedProbeCount: evaluatedCount,
    guaranteesUniqueIdentification: bestWorstCase <= 1n,
  })
}

export interface RankedPsrCoreTestPrediction<A extends string = string> {
  readonly testActions: readonly A[]
  readonly testKey: string
  readonly outcomeRanks: ReadonlyMap<string, DiscreteCost>
  readonly modalOutcomeKey: string | null
}

export interface RankedPsrState<A extends string = string> {
  readonly stepIndex: bigint
  readonly coreTests: readonly (readonly A[])[]
  readonly predictions: readonly RankedPsrCoreTestPrediction<A>[]
  readonly canonicalVectorKey: string
  readonly activeRankZeroCount: bigint
  readonly retainedSupportCount: bigint
}

export interface BasisExpansionResult<A extends string = string> {
  readonly expanded: boolean
  readonly addedTests: readonly (readonly A[])[]
  readonly coreTests: readonly (readonly A[])[]
  readonly separatedAllDistinguishablePairs: boolean
  readonly eluderWitnessCount: bigint
}

/**
 * Deterministic Eluder-dimension / contradiction-driven core-test basis expansion.
 * Starts from current core test basis Q and checks whether any two plausible
 * (hypothesis, state) pairs share identical predictions on all tests in Q yet diverge
 * on a future action suffix. Appends the shortest lexicographic distinguishing suffix
 * until every distinguishable pair is separated (bounded by finite state rank).
 */
export function expandCoreTestBasis<A extends string, O extends string>(
  currentBasis: readonly (readonly A[])[],
  candidates: readonly {
    readonly hypothesis: DiscreteAutomatonHypothesis<A, O>
    readonly state: string
  }[],
  actions: readonly A[],
  options: { readonly maxTestLength?: number; readonly maxCoreTests?: number } = {},
): BasisExpansionResult<A> {
  const sortedActions = [...new Set(actions)].sort(compareStrings)
  const maxLen = maxInt(1, options.maxTestLength ?? 5)
  const maxCoreTests = maxInt(sortedActions.length, options.maxCoreTests ?? 32)

  const basis: (readonly A[])[] = currentBasis.map(t => Object.freeze([...t]))
  const existingKeys = new Set<string>(basis.map(t => encodeStringSequence(t)))
  const addedTests: (readonly A[])[] = []

  // Ensure length-1 single-action tests Q_0 are present
  for (const act of sortedActions) {
    const k = encodeStringSequence([act])
    if (!existingKeys.has(k) && basis.length < maxCoreTests) {
      const t = Object.freeze([act])
      basis.push(t)
      existingKeys.add(k)
      addedTests.push(t)
    }
  }

  const signatureOfCandidate = (
    cand: { readonly hypothesis: DiscreteAutomatonHypothesis<A, O>; readonly state: string },
  ): string => {
    const parts: string[] = []
    for (const test of basis) {
      parts.push(simulateAutomatonProbe(cand.hypothesis, test, cand.state).traceKey)
    }
    return parts.join('\u001d')
  }

  const findShortestDistinguishingSuffix = (
    left: { readonly hypothesis: DiscreteAutomatonHypothesis<A, O>; readonly state: string },
    right: { readonly hypothesis: DiscreteAutomatonHypothesis<A, O>; readonly state: string },
  ): readonly A[] | null => {
    // Exact BFS over product state (sL, sR) avoiding redundant loops!
    const visited = new Set<string>()
    const queue: { sL: string; sR: string; seq: readonly A[] }[] = [
      { sL: left.state, sR: right.state, seq: [] },
    ]
    visited.add(`${left.state}\u001e${right.state}`)
    let head = 0

    while (head < queue.length) {
      const cur = queue[head]!
      head += 1
      if (cur.seq.length >= maxLen) {
        continue
      }
      for (const act of sortedActions) {
        const nextL = left.hypothesis.transition(cur.sL, act)
        const nextR = right.hypothesis.transition(cur.sR, act)
        const obsL = left.hypothesis.observe(nextL, act)
        const obsR = right.hypothesis.observe(nextR, act)
        const nextSeq = [...cur.seq, act]
        if (obsL !== obsR) {
          return Object.freeze(nextSeq)
        }
        const pairKey = `${nextL}\u001e${nextR}`
        if (!visited.has(pairKey)) {
          visited.add(pairKey)
          queue.push({ sL: nextL, sR: nextR, seq: nextSeq })
        }
      }
    }
    return null
  }

  let allSeparated = true
  while (basis.length < maxCoreTests) {
    // Group candidates by current Q-signature
    const groups = new Map<
      string,
      { readonly hypothesis: DiscreteAutomatonHypothesis<A, O>; readonly state: string }[]
    >()
    for (const cand of candidates) {
      const sig = signatureOfCandidate(cand)
      let grp = groups.get(sig)
      if (grp === undefined) {
        grp = []
        groups.set(sig, grp)
      }
      grp.push(cand)
    }

    let shortestNewTest: readonly A[] | null = null
    let shortestNewKey = ''

    for (const sigKey of [...groups.keys()].sort(compareStrings)) {
      const grp = groups.get(sigKey)!
      if (grp.length <= 1) {
        continue
      }
      for (let i = 0; i < grp.length; i += 1) {
        for (let j = i + 1; j < grp.length; j += 1) {
          const witness = findShortestDistinguishingSuffix(grp[i]!, grp[j]!)
          if (witness === null) {
            continue
          }
          const wKey = encodeStringSequence(witness)
          if (existingKeys.has(wKey)) {
            continue
          }
          if (
            shortestNewTest === null ||
            witness.length < shortestNewTest.length ||
            (witness.length === shortestNewTest.length && compareStrings(wKey, shortestNewKey) < 0)
          ) {
            shortestNewTest = witness
            shortestNewKey = wKey
          }
        }
      }
    }

    if (shortestNewTest === null) {
      break
    }

    basis.push(shortestNewTest)
    existingKeys.add(shortestNewKey)
    addedTests.push(shortestNewTest)
  }

  // Verify whether any distinguishable pair remains colliding on basis Q
  const finalGroups = new Map<
    string,
    { readonly hypothesis: DiscreteAutomatonHypothesis<A, O>; readonly state: string }[]
  >()
  for (const cand of candidates) {
    const sig = signatureOfCandidate(cand)
    let grp = finalGroups.get(sig)
    if (grp === undefined) {
      grp = []
      finalGroups.set(sig, grp)
    }
    grp.push(cand)
  }
  for (const grp of finalGroups.values()) {
    if (grp.length <= 1) {
      continue
    }
    for (let i = 0; i < grp.length; i += 1) {
      for (let j = i + 1; j < grp.length; j += 1) {
        if (findShortestDistinguishingSuffix(grp[i]!, grp[j]!) !== null) {
          allSeparated = false
          break
        }
      }
      if (!allSeparated) {
        break
      }
    }
    if (!allSeparated) {
      break
    }
  }

  return Object.freeze({
    expanded: addedTests.length > 0,
    addedTests: Object.freeze(addedTests),
    coreTests: Object.freeze(basis),
    separatedAllDistinguishablePairs: allSeparated,
    eluderWitnessCount: BigInt(basis.length),
  })
}

export interface RankedPsrModelConfig<A extends string, O extends string> {
  readonly hypotheses: readonly DiscreteAutomatonHypothesis<A, O>[]
  readonly actions: readonly A[]
  /** Discrepancy penalty for a 1-step observation mismatch (default: finiteCost(1n)). */
  readonly sensorFaultRank?: DiscreteCost
  /** Maximum retained Spohn rank above 0 (default: finiteCost(6n)). */
  readonly maxRetainedRank?: DiscreteCost
  readonly maxCoreTestLength?: number
  readonly maxCoreTests?: number
}

/**
 * Spohn / Tropical Ranked Predictive State Representation over a finite version space H.
 * Tracks exact min-plus Viterbi belief over (H, s) pairs using Base v2's `RankedBelief`,
 * computes exact core-test predictive rank vectors z(h) = (r(e_1, o | h), ..., r(e_m, o | h)),
 * expands the core-test basis Q deterministically on prediction collisions, and routes
 * anomaly spikes through `GlitchOrContradictionGuard`.
 */
export class RankedPsrModel<A extends string = string, O extends string = string> {
  readonly actions: readonly A[]
  readonly sensorFaultRank: DiscreteCost
  readonly maxRetainedRank: DiscreteCost
  readonly glitchGuard: GlitchOrContradictionGuard

  private readonly hypothesesById = new Map<string, DiscreteAutomatonHypothesis<A, O>>()
  private readonly sortedHypIds: readonly string[]
  private belief: RankedBelief<HypothesisStatePair>
  private coreTests: readonly (readonly A[])[]
  private stepCount = 0n
  private survivedGlitches = 0n
  private maxObservedAnomalySpike: DiscreteCost = ZERO_COST
  private readonly maxCoreTestLength: number
  private readonly maxCoreTests: number

  constructor(config: RankedPsrModelConfig<A, O>) {
    if (config.hypotheses.length === 0) {
      throw new Error('RankedPsrModel requires at least one hypothesis')
    }
    this.actions = Object.freeze([...new Set(config.actions)].sort(compareStrings))
    this.sensorFaultRank = config.sensorFaultRank ?? finiteCost(1n)
    this.maxRetainedRank = config.maxRetainedRank ?? finiteCost(6n)
    this.maxCoreTestLength = config.maxCoreTestLength ?? 5
    this.maxCoreTests = config.maxCoreTests ?? 32
    this.glitchGuard = new GlitchOrContradictionGuard({ repeatThreshold: 2n, glitchRankStep: 1n })

    for (const hyp of config.hypotheses) {
      this.hypothesesById.set(hyp.id, hyp)
    }
    this.sortedHypIds = Object.freeze([...this.hypothesesById.keys()].sort(compareStrings))

    // Initialize Q_0 to length-1 single-action tests
    this.coreTests = Object.freeze(this.actions.map(a => Object.freeze([a])))

    // Initialize uniform rank-0 belief over all (H, initialState)
    const initPairs: HypothesisStatePair[] = []
    for (const id of this.sortedHypIds) {
      const hyp = this.hypothesesById.get(id)!
      initPairs.push(Object.freeze({ hypId: id, state: hyp.initialState }))
    }
    this.belief = RankedBelief.fromUniformStates(initPairs, keyOfHypothesisStatePair)
  }

  getBelief(): RankedBelief<HypothesisStatePair> {
    return this.belief
  }

  getCoreTests(): readonly (readonly A[])[] {
    return this.coreTests
  }

  getSurvivedGlitchCount(): bigint {
    return this.survivedGlitches
  }

  getMaxAnomalySpike(): DiscreteCost {
    return this.maxObservedAnomalySpike
  }

  getHypothesis(id: string): DiscreteAutomatonHypothesis<A, O> | undefined {
    return this.hypothesesById.get(id)
  }

  /**
   * Initializes belief over ALL states of all hypotheses (for unknown initial latent state)
   * filtered by the initial observation o_0 under `sensorFaultRank`.
   */
  initializeFromUnknownState(initialObs: O): RankedBeliefUpdateResult<HypothesisStatePair> {
    const allPairs: HypothesisStatePair[] = []
    for (const id of this.sortedHypIds) {
      const hyp = this.hypothesesById.get(id)!
      for (const s of [...hyp.states].sort(compareStrings)) {
        allPairs.push(Object.freeze({ hypId: id, state: s }))
      }
    }
    const uniform = RankedBelief.fromUniformStates(allPairs, keyOfHypothesisStatePair)
    const update = uniform.filterWithObservationCost(
      initialObs,
      (pair, obs) => {
        const hyp = this.hypothesesById.get(pair.hypId)
        if (hyp === undefined) {
          return INF_COST
        }
        return hyp.observe(pair.state) === obs ? ZERO_COST : this.sensorFaultRank
      },
      this.maxRetainedRank,
    )
    this.belief = update.belief
    return update
  }

  /**
   * Filters initial-state belief on initial observation o_0.
   */
  filterInitialObservation(initialObs: O): RankedBeliefUpdateResult<HypothesisStatePair> {
    const update = this.belief.filterWithObservationCost(
      initialObs,
      (pair, obs) => {
        const hyp = this.hypothesesById.get(pair.hypId)
        if (hyp === undefined) {
          return INF_COST
        }
        return hyp.initialObservation === obs ? ZERO_COST : this.sensorFaultRank
      },
      this.maxRetainedRank,
    )
    this.belief = update.belief
    return update
  }

  /**
   * Steps the Ranked PSR belief on one live (action, observation) transition using exact
   * min-plus Viterbi filtering + guarded costMonus normalization.
   */
  stepObservation(
    action: A,
    observedObs: O,
    options: { readonly isActiveReprobe?: boolean } = {},
  ): {
    readonly update: RankedBeliefUpdateResult<HypothesisStatePair>
    readonly glitchDecision: GlitchGuardDecision
    readonly basisExpanded: boolean
  } {
    const priorPsrKey = this.computeRankedPsrState().canonicalVectorKey
    const modalExpected = this.predictModalNextObservation(action)
    this.stepCount += 1n

    const update = this.belief.stepWithDiscrepancy(
      action,
      (pair, act): readonly WeightedTransitionOutcome<HypothesisStatePair>[] => {
        const hyp = this.hypothesesById.get(pair.hypId)
        if (hyp === undefined) {
          return []
        }
        const nextState = hyp.transition(pair.state, act)
        return [
          Object.freeze({
            next: Object.freeze({ hypId: pair.hypId, state: nextState }),
            transCost: ZERO_COST,
          }),
        ]
      },
      observedObs,
      (nextPair, obs, act): DiscreteCost => {
        const hyp = this.hypothesesById.get(nextPair.hypId)
        if (hyp === undefined) {
          return INF_COST
        }
        return hyp.observe(nextPair.state, act) === obs ? ZERO_COST : this.sensorFaultRank
      },
      this.maxRetainedRank,
    )

    this.belief = update.belief

    const hasAnomalySpike = costLt(ZERO_COST, update.anomalySpike)
    if (isFiniteCost(update.anomalySpike) && hasAnomalySpike) {
      this.survivedGlitches += 1n
      if (costLt(this.maxObservedAnomalySpike, update.anomalySpike)) {
        this.maxObservedAnomalySpike = update.anomalySpike
      }
    }

    const expectedForGuard = hasAnomalySpike
      ? (modalExpected !== null && modalExpected !== observedObs
          ? modalExpected
          : '__rank0_divergent_prediction__')
      : observedObs

    const glitchDecision = this.glitchGuard.observeOutcome({
      tick: this.stepCount,
      contextKey: priorPsrKey,
      action,
      expectedObsKey: expectedForGuard,
      observedObsKey: observedObs,
      isActiveReprobe: options.isActiveReprobe,
    })

    // Deterministic basis expansion whenever rank-0 plausible pairs collide on Q
    let basisExpanded = false
    const rankZeroPairs = this.belief.mostPlausibleStates()
    if (rankZeroPairs.length > 1) {
      const cands = rankZeroPairs
        .map(p => {
          const hyp = this.hypothesesById.get(p.hypId)
          return hyp === undefined ? null : { hypothesis: hyp, state: p.state }
        })
        .filter(
          (x): x is { readonly hypothesis: DiscreteAutomatonHypothesis<A, O>; readonly state: string } =>
            x !== null,
        )
      const exp = expandCoreTestBasis(this.coreTests, cands, this.actions, {
        maxTestLength: this.maxCoreTestLength,
        maxCoreTests: this.maxCoreTests,
      })
      if (exp.expanded) {
        this.coreTests = exp.coreTests
        basisExpanded = true
      }
    }

    return Object.freeze({
      update,
      glitchDecision,
      basisExpanded,
    })
  }

  predictModalNextObservation(action: A): O | null {
    const rankZero = this.belief.mostPlausibleStates()
    if (rankZero.length === 0) {
      return null
    }
    const counts = new Map<O, bigint>()
    for (const pair of rankZero) {
      const hyp = this.hypothesesById.get(pair.hypId)
      if (hyp === undefined) {
        continue
      }
      const nextState = hyp.transition(pair.state, action)
      const obs = hyp.observe(nextState, action)
      counts.set(obs, (counts.get(obs) ?? 0n) + 1n)
    }
    let bestObs: O | null = null
    let bestCount = -1n
    for (const obs of [...counts.keys()].sort(compareStrings)) {
      const c = counts.get(obs) ?? 0n
      if (c > bestCount) {
        bestCount = c
        bestObs = obs
      }
    }
    return bestObs
  }

  /**
   * Computes the exact Ranked PSR predictive state vector z(h) over the current core-test basis Q:
   *   r(e_i, o | h) = min_{(H, s)} [ beta(H, s) + obsCost(H(s, e_i), o) ]
   */
  computeRankedPsrState(): RankedPsrState<A> {
    const entries = this.belief.entries()
    const predictions: RankedPsrCoreTestPrediction<A>[] = []
    const vectorParts: string[] = []

    for (const test of this.coreTests) {
      const testKey = encodeStringSequence(test)
      const rawOutcomeRanks = new Map<string, DiscreteCost>()

      for (const entry of entries) {
        const hyp = this.hypothesesById.get(entry.state.hypId)
        if (hyp === undefined) {
          continue
        }
        const sim = simulateAutomatonProbe(hyp, test, entry.state.state)
        const prev = rawOutcomeRanks.get(sim.traceKey)
        if (prev === undefined || costLt(entry.rank, prev)) {
          rawOutcomeRanks.set(sim.traceKey, entry.rank)
        }
      }

      const normRes = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawOutcomeRanks)
      const sortedOutcomes = [...normRes.normalized.keys()].sort(compareStrings)
      let modalOutcomeKey: string | null = null
      const outcomeParts: string[] = []
      for (const ok of sortedOutcomes) {
        const rk = normRes.normalized.get(ok) ?? INF_COST
        if (modalOutcomeKey === null && costEq(rk, ZERO_COST)) {
          modalOutcomeKey = ok
        }
        outcomeParts.push(`${ok}=${costFormat(rk)}`)
      }

      predictions.push(
        Object.freeze({
          testActions: test,
          testKey,
          outcomeRanks: normRes.normalized,
          modalOutcomeKey,
        }),
      )
      vectorParts.push(`${testKey}->[${outcomeParts.join(',')}]`)
    }

    return Object.freeze({
      stepIndex: this.stepCount,
      coreTests: this.coreTests,
      predictions: Object.freeze(predictions),
      canonicalVectorKey: vectorParts.join('|'),
      activeRankZeroCount: BigInt(this.belief.mostPlausibleStates().length),
      retainedSupportCount: this.belief.size(),
    })
  }

  /**
   * Queries exact Spohn plausibility rank r(e_i, o | h) for a core test outcome:
   *   min_{(H, s)} [ beta(H, s) + sum_k (H(s, e_i)[k] !== o[k] ? sensorFaultRank : 0) ]
   */
  queryTestOutcomeRank(
    psrState: RankedPsrState<A>,
    testIndex: number,
    outcomeKey: string,
  ): DiscreteCost {
    const pred = psrState.predictions[testIndex]
    if (pred === undefined || pred.outcomeRanks.size === 0) {
      return INF_COST
    }
    const testLen = pred.testActions.length
    const obsParts = testLen === 0 ? [] : outcomeKey.split('\u001f')
    if (obsParts.length !== testLen) {
      return INF_COST
    }

    let best: DiscreteCost = INF_COST
    for (const [traceKey, baseRank] of pred.outcomeRanks.entries()) {
      if (!isFiniteCost(baseRank)) {
        continue
      }
      const traceParts = testLen === 0 ? [] : traceKey.split('\u001f')
      if (traceParts.length !== testLen) {
        continue
      }
      let discrepancy: DiscreteCost = ZERO_COST
      for (let k = 0; k < testLen; k += 1) {
        if (traceParts[k] !== obsParts[k]) {
          discrepancy = costAdd(discrepancy, this.sensorFaultRank)
        }
      }
      const totalRank = costAdd(baseRank, discrepancy)
      if (costLt(totalRank, best)) {
        best = totalRank
        if (costEq(best, ZERO_COST)) {
          return ZERO_COST
        }
      }
    }
    return best
  }

  /**
   * Computes exact per-hypothesis minimum rank across all tracked latent states.
   */
  hypothesisRankSummary(): ReadonlyMap<string, DiscreteCost> {
    const bestByHyp = new Map<string, DiscreteCost>()
    for (const entry of this.belief.entries()) {
      const prev = bestByHyp.get(entry.state.hypId)
      if (prev === undefined || costLt(entry.rank, prev)) {
        bestByHyp.set(entry.state.hypId, entry.rank)
      }
    }
    return bestByHyp
  }
}

export interface ExecutedProbeLog<A extends string, O extends string> {
  readonly round: bigint
  readonly probe: readonly A[]
  readonly observations: readonly O[]
  readonly worstCasePredicted: bigint
  readonly anomalySpike: DiscreteCost
  readonly rankZeroHypothesesAfter: readonly string[]
}

export interface RankedPsrIdentificationReport<A extends string = string, O extends string = string> {
  readonly strategy: 'active_minimax' | 'passive_sweep'
  readonly mode: 'episodic_reset' | 'online_continuous'
  readonly identified: boolean
  readonly identifiedHypothesisId: string | null
  readonly runnerUpRank: DiscreteCost
  readonly probesExecuted: bigint
  readonly totalWorldSteps: bigint
  readonly survivedSensorGlitches: bigint
  readonly collapsedToEmpty: boolean
  readonly maxAnomalySpike: DiscreteCost
  readonly finalCoreTestCount: bigint
  readonly finalPsrState: RankedPsrState<A>
  readonly hypothesisRanks: ReadonlyMap<string, DiscreteCost>
  readonly probeLog: readonly ExecutedProbeLog<A, O>[]
}

export interface ActiveRankedPsrConfig {
  readonly mode?: 'episodic_reset' | 'online_continuous'
  readonly maxProbeLength?: number
  readonly maxRounds?: bigint
  /** Discrepancy penalty per mismatched observation step (default: finiteCost(1n)). */
  readonly sensorFaultRank?: DiscreteCost
  /**
   * Transient sensor-glitch tolerance budget used to derive the default separation margin
   * `(glitchBudget + 1n) * sensorFaultRank` (default: 1n -> default separationMargin = 2n).
   */
  readonly glitchBudget?: bigint
  /**
   * Required rank gap between rank-0 winner and best runner-up
   * (default: `(glitchBudget + 1n) * sensorFaultRank`, i.e., 2n).
   */
  readonly separationMargin?: bigint
  readonly maxRetainedRank?: DiscreteCost
  /** In online_continuous mode, whether initial state inside each hypothesis is unknown. */
  readonly unknownInitialState?: boolean
}

/**
 * Interactive Active Minimax Ranked PSR Learner operating strictly through `OpaquePomdpWorld`
 * (`reset()` and `step(action)` only — zero oracle access to hidden states or dynamics).
 */
export class ActiveRankedPsrLearner<A extends string = string, O extends string = string> {
  readonly hypotheses: readonly DiscreteAutomatonHypothesis<A, O>[]
  readonly actions: readonly A[]

  constructor(
    hypotheses: readonly DiscreteAutomatonHypothesis<A, O>[],
    actions: readonly A[],
  ) {
    if (hypotheses.length === 0) {
      throw new Error('ActiveRankedPsrLearner requires at least one hypothesis')
    }
    this.hypotheses = Object.freeze([...hypotheses].sort((a, b) => compareStrings(a.id, b.id)))
    this.actions = Object.freeze([...new Set(actions)].sort(compareStrings))
  }

  private evaluateSeparation(
    hypRanks: ReadonlyMap<string, DiscreteCost>,
    separationMargin: bigint,
  ): {
    readonly rankZeroHyps: readonly string[]
    readonly closeContenders: readonly string[]
    readonly winnerId: string | null
    readonly runnerUpRank: DiscreteCost
  } {
    const rankZero: string[] = []
    const contenders: string[] = []
    const marginThreshold = finiteCost(separationMargin)
    let runnerUp: DiscreteCost = INF_COST

    for (const id of [...hypRanks.keys()].sort(compareStrings)) {
      const r = hypRanks.get(id) ?? INF_COST
      if (!isFiniteCost(r)) {
        continue
      }
      if (costEq(r, ZERO_COST)) {
        rankZero.push(id)
        contenders.push(id)
      } else {
        if (costLt(r, runnerUp)) {
          runnerUp = r
        }
        if (costLt(r, marginThreshold)) {
          contenders.push(id)
        }
      }
    }

    const winnerId =
      rankZero.length === 1 && !costLt(runnerUp, marginThreshold) ? rankZero[0]! : null

    return {
      rankZeroHyps: Object.freeze(rankZero),
      closeContenders: Object.freeze(contenders),
      winnerId,
      runnerUpRank: runnerUp,
    }
  }

  /**
   * Runs active minimax hypothesis identification against an opaque POMDP world.
   */
  runActiveMinimaxIdentification(
    world: OpaquePomdpWorld<A, O>,
    config: ActiveRankedPsrConfig = {},
  ): RankedPsrIdentificationReport<A, O> {
    return this.runIdentificationLoop(world, 'active_minimax', config)
  }

  /**
   * Runs passive fixed-order sweep identification under the identical Ranked PSR updater
   * and stopping criterion, providing an honest baseline comparison against active minimax.
   */
  runPassiveSweepIdentification(
    world: OpaquePomdpWorld<A, O>,
    config: ActiveRankedPsrConfig = {},
  ): RankedPsrIdentificationReport<A, O> {
    return this.runIdentificationLoop(world, 'passive_sweep', config)
  }

  private enumeratePassiveProbes(length: number, limit: bigint): readonly (readonly A[])[] {
    const out: (readonly A[])[] = []
    const recurse = (prefix: readonly A[]): void => {
      if (BigInt(out.length) >= limit) {
        return
      }
      if (prefix.length === length) {
        out.push(Object.freeze(prefix))
        return
      }
      for (const act of this.actions) {
        recurse([...prefix, act])
        if (BigInt(out.length) >= limit) {
          return
        }
      }
    }
    recurse([])
    return Object.freeze(out)
  }

  /**
   * Exact product-automaton BFS finding the shortest action sequence (unbounded by short
   * `maxProbeLength`) that yields distinct observations between two plausible candidates.
   * Prevents horizon-limited deadlocks in `online_continuous` mode when distinguishing
   * observations lie beyond `maxProbeLength`.
   */
  private findShortestDistinguishingPath(
    candidates: readonly MinimaxProbeCandidate<A, O>[],
  ): readonly A[] | null {
    const maxVisitedPairs = 65536
    const shortestBetween = (
      left: MinimaxProbeCandidate<A, O>,
      right: MinimaxProbeCandidate<A, O>,
    ): readonly A[] | null => {
      const sL0 = left.currentState ?? left.hypothesis.initialState
      const sR0 = right.currentState ?? right.hypothesis.initialState
      const visited = new Set<string>([`${sL0}\u001e${sR0}`])
      const queue: { readonly sL: string; readonly sR: string; readonly seq: readonly A[] }[] = [
        { sL: sL0, sR: sR0, seq: [] },
      ]
      let head = 0

      while (head < queue.length) {
        const cur = queue[head]!
        head += 1
        for (const act of this.actions) {
          const nextL = left.hypothesis.transition(cur.sL, act)
          const nextR = right.hypothesis.transition(cur.sR, act)
          const obsL = left.hypothesis.observe(nextL, act)
          const obsR = right.hypothesis.observe(nextR, act)
          const nextSeq = [...cur.seq, act]
          if (obsL !== obsR) {
            return Object.freeze(nextSeq)
          }
          const pairKey = `${nextL}\u001e${nextR}`
          if (!visited.has(pairKey) && visited.size < maxVisitedPairs) {
            visited.add(pairKey)
            queue.push({ sL: nextL, sR: nextR, seq: nextSeq })
          }
        }
      }
      return null
    }

    const searchPairs = (crossHypothesisOnly: boolean): readonly A[] | null => {
      let bestPath: readonly A[] | null = null
      let bestKey = ''
      for (let i = 0; i < candidates.length; i += 1) {
        const left = candidates[i]!
        for (let j = i + 1; j < candidates.length; j += 1) {
          const right = candidates[j]!
          if (crossHypothesisOnly && left.hypothesis.id === right.hypothesis.id) {
            continue
          }
          const path = shortestBetween(left, right)
          if (path === null) {
            continue
          }
          const pKey = encodeStringSequence(path)
          if (
            bestPath === null ||
            path.length < bestPath.length ||
            (path.length === bestPath.length && compareStrings(pKey, bestKey) < 0)
          ) {
            bestPath = path
            bestKey = pKey
          }
        }
      }
      return bestPath
    }

    return searchPairs(true) ?? searchPairs(false)
  }

  private runIdentificationLoop(
    world: OpaquePomdpWorld<A, O>,
    strategy: 'active_minimax' | 'passive_sweep',
    config: ActiveRankedPsrConfig,
  ): RankedPsrIdentificationReport<A, O> {
    const mode = config.mode ?? 'episodic_reset'
    const maxProbeLength = maxInt(1, config.maxProbeLength ?? 4)
    const maxRounds = config.maxRounds ?? 64n
    const sensorFaultRank = config.sensorFaultRank ?? finiteCost(1n)
    const faultUnit =
      isFiniteCost(sensorFaultRank) && sensorFaultRank.value > 0n ? sensorFaultRank.value : 1n
    const glitchBudget = maxBigInt(0n, config.glitchBudget ?? 1n)
    const separationMargin = config.separationMargin ?? (glitchBudget + 1n) * faultUnit
    const minRetainedRankValue = separationMargin + faultUnit
    const maxRetainedRank =
      config.maxRetainedRank === undefined
        ? finiteCost(maxBigInt(8n, minRetainedRankValue))
        : isFiniteCost(config.maxRetainedRank) && config.maxRetainedRank.value < separationMargin
          ? finiteCost(minRetainedRankValue)
          : config.maxRetainedRank

    const psrModel = new RankedPsrModel<A, O>({
      hypotheses: this.hypotheses,
      actions: this.actions,
      sensorFaultRank,
      maxRetainedRank,
      maxCoreTestLength: maxProbeLength,
    })

    const probeLog: ExecutedProbeLog<A, O>[] = []
    let probesExecuted = 0n
    let totalWorldSteps = 0n

    if (mode === 'episodic_reset') {
      // Track exact cumulative Spohn discrepancy per hypothesis across resettable episodes
      const rawScores = new Map<string, DiscreteCost>()
      for (const h of this.hypotheses) {
        rawScores.set(h.id, ZERO_COST)
      }

      const passiveProbes =
        strategy === 'passive_sweep'
          ? this.enumeratePassiveProbes(maxProbeLength, maxRounds + 4n)
          : []
      let passiveIdx = 0

      let survivedGlitches = 0n
      let maxAnomalySpike: DiscreteCost = ZERO_COST
      let collapsedToEmpty = false

      const getNormalizedHypRanks = (): ReadonlyMap<string, DiscreteCost> => {
        const res = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
        return res.normalized
      }

      // Capture and score the initial reset() observation so hypotheses differing in
      // initialObservation are separated cleanly without discarding reset output.
      const initialResetObs = world.reset()
      for (const hyp of this.hypotheses) {
        if (hyp.initialObservation !== initialResetObs) {
          rawScores.set(hyp.id, costAdd(rawScores.get(hyp.id) ?? ZERO_COST, sensorFaultRank))
        }
      }
      const initNorm = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
      if (isFiniteCost(initNorm.rawMin) && costLt(ZERO_COST, initNorm.rawMin)) {
        survivedGlitches += 1n
        if (costLt(maxAnomalySpike, initNorm.rawMin)) {
          maxAnomalySpike = initNorm.rawMin
        }
      }
      if (initNorm.collapsedToEmpty) {
        collapsedToEmpty = true
      }

      const probeExecutionCounts = new Map<string, bigint>()
      let pendingReprobeProbe: readonly A[] | null = null
      let needReprobeConfirmation = false

      for (let round = 1n; round <= maxRounds; round += 1n) {
        const normRanks = getNormalizedHypRanks()
        if (normRanks.size === 0) {
          collapsedToEmpty = true
          break
        }
        const sep = this.evaluateSeparation(normRanks, separationMargin)
        if (sep.winnerId !== null && !needReprobeConfirmation) {
          break
        }

        const focusIds =
          sep.rankZeroHyps.length > 1 ? sep.rankZeroHyps : sep.closeContenders
        const focusCandidates: MinimaxProbeCandidate<A, O>[] = []
        for (const id of focusIds) {
          const hyp = psrModel.getHypothesis(id)
          if (hyp !== undefined) {
            focusCandidates.push({ hypothesis: hyp, currentState: hyp.initialState })
          }
        }

        let chosenProbe: readonly A[]
        let worstCasePredicted: bigint
        let isReprobeRound = false
        if (strategy === 'active_minimax') {
          if (pendingReprobeProbe !== null) {
            // Confirm an unconfirmed single-step drop or anomaly spike by active reprobing
            const reprobeBuckets = new Set<string>()
            for (const cand of focusCandidates) {
              reprobeBuckets.add(
                simulateAutomatonProbe(cand.hypothesis, pendingReprobeProbe, cand.hypothesis.initialState)
                  .traceKey,
              )
            }
            if (reprobeBuckets.size >= 2 || focusCandidates.length <= 1) {
              chosenProbe = pendingReprobeProbe
              worstCasePredicted = BigInt(maxInt(1, focusCandidates.length))
              isReprobeRound = true
            } else {
              const sel = selectMinimaxDistinguishingProbe(focusCandidates, this.actions, {
                maxProbeLength,
                startFromInitial: true,
                countDistinctHypothesesOnly: true,
              })
              chosenProbe = sel.probe
              worstCasePredicted = sel.worstCaseRemaining
              isReprobeRound = true
            }
            pendingReprobeProbe = null
          } else {
            const sel = selectMinimaxDistinguishingProbe(focusCandidates, this.actions, {
              maxProbeLength,
              startFromInitial: true,
              countDistinctHypothesesOnly: true,
            })
            chosenProbe = sel.probe
            worstCasePredicted = sel.worstCaseRemaining
          }
        } else {
          chosenProbe = passiveProbes[passiveIdx % passiveProbes.length] ?? [this.actions[0]!]
          passiveIdx += 1
          worstCasePredicted = BigInt(focusCandidates.length)
        }

        // Execute probe cleanly on the opaque world after reset() (round 1 reuses initialResetObs)
        const episodeResetObs = round === 1n ? initialResetObs : world.reset()
        const scoreResetObsThisRound = round > 1n
        const actualObs: O[] = []
        for (const act of chosenProbe) {
          actualObs.push(world.step(act))
          totalWorldSteps += 1n
        }
        probesExecuted += 1n

        const probeKey = encodeStringSequence(chosenProbe)
        const priorProbeCount = probeExecutionCounts.get(probeKey) ?? 0n
        probeExecutionCounts.set(probeKey, priorProbeCount + 1n)

        // Update exact min-plus discrepancy scores over every hypothesis in H
        const prevMinRes = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
        const prevMin = prevMinRes.rawMin
        const prevRankZeroSet = new Set<string>(sep.rankZeroHyps)
        let bestEpisodeDelta: DiscreteCost = INF_COST
        let droppedRankZeroBySingleFault = false

        for (const hyp of this.hypotheses) {
          const prevRank = rawScores.get(hyp.id) ?? INF_COST
          if (!isFiniteCost(prevRank)) {
            continue
          }
          const sim = simulateAutomatonProbe(hyp, chosenProbe, hyp.initialState)
          let probeDiscrepancy: DiscreteCost = ZERO_COST
          if (scoreResetObsThisRound && hyp.initialObservation !== episodeResetObs) {
            probeDiscrepancy = costAdd(probeDiscrepancy, sensorFaultRank)
          }
          for (let i = 0; i < actualObs.length; i += 1) {
            if (sim.observations[i] !== actualObs[i]) {
              probeDiscrepancy = costAdd(probeDiscrepancy, sensorFaultRank)
            }
          }
          const updated = costAdd(prevRank, probeDiscrepancy)
          rawScores.set(hyp.id, updated)
          if (costEq(prevRank, prevMin) && costLt(probeDiscrepancy, bestEpisodeDelta)) {
            bestEpisodeDelta = probeDiscrepancy
          }
          if (
            prevRankZeroSet.has(hyp.id) &&
            costLt(ZERO_COST, probeDiscrepancy) &&
            costLe(probeDiscrepancy, sensorFaultRank)
          ) {
            droppedRankZeroBySingleFault = true
          }
        }

        const afterNorm = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
        const spike = costMonus(afterNorm.rawMin, prevMin)
        const hasSpike = isFiniteCost(spike) && costLt(ZERO_COST, spike)
        if (hasSpike) {
          survivedGlitches += 1n
          if (costLt(maxAnomalySpike, spike)) {
            maxAnomalySpike = spike
          }
        }
        if (afterNorm.collapsedToEmpty) {
          collapsedToEmpty = true
        }

        const actualTraceKey = encodeStringSequence(actualObs)
        psrModel.glitchGuard.observeOutcome({
          tick: probesExecuted,
          contextKey: `ep:${probeKey}`,
          action: chosenProbe[0] ?? 'probe',
          expectedObsKey: hasSpike ? '__episode_rank0_divergence__' : actualTraceKey,
          observedObsKey: actualTraceKey,
          isActiveReprobe: isReprobeRound,
        })

        // Sync RankedPsrModel belief snapshot to normalized episode ranks (initial states)
        const syncedEntries: { readonly state: HypothesisStatePair; readonly rank: DiscreteCost }[] =
          []
        for (const [id, r] of afterNorm.normalized.entries()) {
          const hyp = psrModel.getHypothesis(id)
          if (hyp !== undefined && costLe(r, maxRetainedRank)) {
            syncedEntries.push({
              state: Object.freeze({ hypId: id, state: hyp.initialState }),
              rank: r,
            })
          }
        }

        const sepAfter = this.evaluateSeparation(afterNorm.normalized, separationMargin)
        needReprobeConfirmation = false
        if (
          strategy === 'active_minimax' &&
          round < maxRounds &&
          (hasSpike || (droppedRankZeroBySingleFault && priorProbeCount === 0n)) &&
          (sepAfter.winnerId !== null || (sepAfter.rankZeroHyps.length === 1 && sepAfter.closeContenders.length > 1))
        ) {
          // A single unconfirmed probe dropped a contender or spiked: confirm via active reprobe before terminating
          if (sepAfter.winnerId !== null && (hasSpike || droppedRankZeroBySingleFault)) {
            needReprobeConfirmation = true
            pendingReprobeProbe = chosenProbe
          } else if (sepAfter.closeContenders.length > 1) {
            pendingReprobeProbe = chosenProbe
          }
        }

        probeLog.push(
          Object.freeze({
            round,
            probe: chosenProbe,
            observations: Object.freeze(actualObs),
            worstCasePredicted,
            anomalySpike: spike,
            rankZeroHypothesesAfter: sepAfter.rankZeroHyps,
          }),
        )

        if (collapsedToEmpty) {
          break
        }
        // Keep internal psrModel synchronized for final RankedPsrState reporting
        if (syncedEntries.length > 0 && sepAfter.winnerId !== null && !needReprobeConfirmation) {
          const syncedBelief = RankedBelief.fromEntries(
            syncedEntries,
            keyOfHypothesisStatePair,
            true,
          )
          // Update psrModel basis with distinguishing tests across hypotheses
          const cands = this.hypotheses.map(h => ({ hypothesis: h, state: h.initialState }))
          const exp = expandCoreTestBasis(psrModel.getCoreTests(), cands, this.actions, {
            maxTestLength: maxProbeLength,
          })
          const finalPsr = computePsrStateFromBelief(syncedBelief, this.hypotheses, exp.coreTests, probesExecuted)
          return Object.freeze({
            strategy,
            mode,
            identified: true,
            identifiedHypothesisId: sepAfter.winnerId,
            runnerUpRank: sepAfter.runnerUpRank,
            probesExecuted,
            totalWorldSteps,
            survivedSensorGlitches: survivedGlitches,
            collapsedToEmpty: false,
            maxAnomalySpike,
            finalCoreTestCount: BigInt(exp.coreTests.length),
            finalPsrState: finalPsr,
            hypothesisRanks: afterNorm.normalized,
            probeLog: Object.freeze(probeLog),
          })
        }
      }

      const finalNorm = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
      const finalSep = this.evaluateSeparation(finalNorm.normalized, separationMargin)
      const finalEntries: { readonly state: HypothesisStatePair; readonly rank: DiscreteCost }[] = []
      for (const [id, r] of finalNorm.normalized.entries()) {
        const hyp = psrModel.getHypothesis(id)
        if (hyp !== undefined && costLe(r, maxRetainedRank)) {
          finalEntries.push({
            state: Object.freeze({ hypId: id, state: hyp.initialState }),
            rank: r,
          })
        }
      }
      const finalBelief = RankedBelief.fromEntries(finalEntries, keyOfHypothesisStatePair, true)
      const cands = this.hypotheses.map(h => ({ hypothesis: h, state: h.initialState }))
      const exp = expandCoreTestBasis(psrModel.getCoreTests(), cands, this.actions, {
        maxTestLength: maxProbeLength,
      })
      const finalPsr = computePsrStateFromBelief(finalBelief, this.hypotheses, exp.coreTests, probesExecuted)

      return Object.freeze({
        strategy,
        mode,
        identified: finalSep.winnerId !== null,
        identifiedHypothesisId: finalSep.winnerId,
        runnerUpRank: finalSep.runnerUpRank,
        probesExecuted,
        totalWorldSteps,
        survivedSensorGlitches: survivedGlitches,
        collapsedToEmpty: finalNorm.collapsedToEmpty,
        maxAnomalySpike,
        finalCoreTestCount: BigInt(exp.coreTests.length),
        finalPsrState: finalPsr,
        hypothesisRanks: finalNorm.normalized,
        probeLog: Object.freeze(probeLog),
      })
    }

    // Mode 2: Reset-free online continuous Ranked PSR tracking & active probing
    const initObs = world.reset()
    if (config.unknownInitialState ?? true) {
      psrModel.initializeFromUnknownState(initObs)
    } else {
      psrModel.filterInitialObservation(initObs)
    }

    let passiveActionIdx = 0
    for (let round = 1n; round <= maxRounds; round += 1n) {
      if (psrModel.getBelief().isEmpty()) {
        break
      }
      const hypRanks = psrModel.hypothesisRankSummary()
      const sep = this.evaluateSeparation(hypRanks, separationMargin)
      if (sep.winnerId !== null) {
        break
      }

      const cutRank =
        sep.rankZeroHyps.length > 1 ? ZERO_COST : finiteCost(separationMargin > 0n ? separationMargin - 1n : 0n)
      const plausiblePairs = psrModel.getBelief().plausibleCut(cutRank).states()
      const focusCandidates: MinimaxProbeCandidate<A, O>[] = []
      for (const pair of plausiblePairs) {
        const hyp = psrModel.getHypothesis(pair.hypId)
        if (hyp !== undefined) {
          focusCandidates.push({ hypothesis: hyp, currentState: pair.state })
        }
      }

      let chosenProbe: readonly A[]
      let worstCasePredicted: bigint
      if (strategy === 'active_minimax') {
        const sel = selectMinimaxDistinguishingProbe(focusCandidates, this.actions, {
          maxProbeLength,
          startFromInitial: false,
          countDistinctHypothesesOnly: false,
        })
        if (sel.worstCaseRemaining >= sel.currentActiveCount && focusCandidates.length > 1) {
          // Zero bounded information gain -> exact product-automaton shortest-distinguishing-path BFS
          const steeringPath = this.findShortestDistinguishingPath(focusCandidates)
          if (steeringPath !== null && steeringPath.length > 0) {
            chosenProbe = Object.freeze(steeringPath.slice(0, maxProbeLength))
            worstCasePredicted = sel.worstCaseRemaining
          } else {
            chosenProbe = sel.probe
            worstCasePredicted = sel.worstCaseRemaining
          }
        } else {
          chosenProbe = sel.probe
          worstCasePredicted = sel.worstCaseRemaining
        }
      } else {
        const act = this.actions[passiveActionIdx % this.actions.length]!
        passiveActionIdx += 1
        chosenProbe = Object.freeze([act])
        worstCasePredicted = BigInt(focusCandidates.length)
      }

      const obsSeq: O[] = []
      let roundSpike: DiscreteCost = ZERO_COST
      for (const act of chosenProbe) {
        const obs = world.step(act)
        totalWorldSteps += 1n
        obsSeq.push(obs)
        const stepRes = psrModel.stepObservation(act, obs)
        if (costLt(roundSpike, stepRes.update.anomalySpike)) {
          roundSpike = stepRes.update.anomalySpike
        }
        if (psrModel.getBelief().isEmpty()) {
          break
        }
      }
      probesExecuted += 1n

      const afterRanks = psrModel.hypothesisRankSummary()
      const afterSep = this.evaluateSeparation(afterRanks, separationMargin)
      probeLog.push(
        Object.freeze({
          round,
          probe: chosenProbe,
          observations: Object.freeze(obsSeq),
          worstCasePredicted,
          anomalySpike: roundSpike,
          rankZeroHypothesesAfter: afterSep.rankZeroHyps,
        }),
      )
    }

    const finalRanks = psrModel.hypothesisRankSummary()
    const finalSep = this.evaluateSeparation(finalRanks, separationMargin)
    const finalPsrState = psrModel.computeRankedPsrState()

    return Object.freeze({
      strategy,
      mode,
      identified: finalSep.winnerId !== null,
      identifiedHypothesisId: finalSep.winnerId,
      runnerUpRank: finalSep.runnerUpRank,
      probesExecuted,
      totalWorldSteps,
      survivedSensorGlitches: psrModel.getSurvivedGlitchCount(),
      collapsedToEmpty: psrModel.getBelief().isEmpty(),
      maxAnomalySpike: psrModel.getMaxAnomalySpike(),
      finalCoreTestCount: BigInt(psrModel.getCoreTests().length),
      finalPsrState,
      hypothesisRanks: finalRanks,
      probeLog: Object.freeze(probeLog),
    })
  }
}

function computePsrStateFromBelief<A extends string, O extends string>(
  belief: RankedBelief<HypothesisStatePair>,
  hypotheses: readonly DiscreteAutomatonHypothesis<A, O>[],
  coreTests: readonly (readonly A[])[],
  stepIndex: bigint,
): RankedPsrState<A> {
  const byId = new Map<string, DiscreteAutomatonHypothesis<A, O>>()
  for (const h of hypotheses) {
    byId.set(h.id, h)
  }
  const entries = belief.entries()
  const predictions: RankedPsrCoreTestPrediction<A>[] = []
  const vectorParts: string[] = []

  for (const test of coreTests) {
    const testKey = encodeStringSequence(test)
    const rawRanks = new Map<string, DiscreteCost>()
    for (const entry of entries) {
      const hyp = byId.get(entry.state.hypId)
      if (hyp === undefined) {
        continue
      }
      const sim = simulateAutomatonProbe(hyp, test, entry.state.state)
      const prev = rawRanks.get(sim.traceKey)
      if (prev === undefined || costLt(entry.rank, prev)) {
        rawRanks.set(sim.traceKey, entry.rank)
      }
    }
    const normRes = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawRanks)
    const sortedOutcomes = [...normRes.normalized.keys()].sort(compareStrings)
    let modalOutcomeKey: string | null = null
    const outcomeParts: string[] = []
    for (const ok of sortedOutcomes) {
      const rk = normRes.normalized.get(ok) ?? INF_COST
      if (modalOutcomeKey === null && costEq(rk, ZERO_COST)) {
        modalOutcomeKey = ok
      }
      outcomeParts.push(`${ok}=${costFormat(rk)}`)
    }
    predictions.push(
      Object.freeze({
        testActions: test,
        testKey,
        outcomeRanks: normRes.normalized,
        modalOutcomeKey,
      }),
    )
    vectorParts.push(`${testKey}->[${outcomeParts.join(',')}]`)
  }

  return Object.freeze({
    stepIndex,
    coreTests,
    predictions: Object.freeze(predictions),
    canonicalVectorKey: vectorParts.join('|'),
    activeRankZeroCount: BigInt(belief.mostPlausibleStates().length),
    retainedSupportCount: belief.size(),
  })
}

// ----------------------------------------------------------------------------
// 2b. Built-In Opaque Zero-Oracle Benchmark Worlds
// ----------------------------------------------------------------------------

export type LockObservation = 'idle' | 'click' | 'clunk' | 'open'

export interface CombinationLockWorldConfig<A extends string = string> {
  readonly id?: string
  readonly actions: readonly A[]
  readonly secretSequence: readonly A[]
  /** Deterministic 1-based global step indices on which the sensor flips its output. */
  readonly glitchStepIndices?: readonly bigint[]
}

/**
 * Opaque multi-stage latent combination lock world with aliased intermediate observations
 * (`'click'` is emitted identically at every non-final stage 1..k-1, `'clunk'` resets to 0,
 * `'open'` unlocks at stage k) and optional deterministic sensor-flip noise ticks.
 */
export class OpaqueHiddenCombinationLockWorld<A extends string = string>
  implements OpaquePomdpWorld<A, LockObservation>
{
  readonly id: string
  readonly actions: readonly A[]
  readonly observationAlphabet: readonly LockObservation[] = Object.freeze([
    'idle',
    'click',
    'clunk',
    'open',
  ])

  private readonly secret: readonly A[]
  private readonly glitchSteps: ReadonlySet<bigint>
  private stage = 0
  private globalStep = 0n

  constructor(config: CombinationLockWorldConfig<A>) {
    if (config.secretSequence.length === 0) {
      throw new Error('OpaqueHiddenCombinationLockWorld requires non-empty secretSequence')
    }
    this.id = config.id ?? 'opaque_hidden_combination_lock'
    this.actions = Object.freeze([...new Set(config.actions)].sort(compareStrings))
    this.secret = Object.freeze([...config.secretSequence])
    this.glitchSteps = new Set(config.glitchStepIndices ?? [])
  }

  reset(): LockObservation {
    this.stage = 0
    return 'idle'
  }

  step(action: A): LockObservation {
    this.globalStep += 1n
    let cleanObs: LockObservation
    if (this.stage >= this.secret.length) {
      cleanObs = 'open'
    } else if (this.secret[this.stage] === action) {
      this.stage += 1
      cleanObs = this.stage === this.secret.length ? 'open' : 'click'
    } else {
      this.stage = 0
      cleanObs = 'clunk'
    }

    if (this.glitchSteps.has(this.globalStep)) {
      if (cleanObs === 'click') {
        return 'clunk'
      }
      if (cleanObs === 'clunk') {
        return 'click'
      }
      return 'clunk'
    }
    return cleanObs
  }
}

/**
 * Generates the complete unbiased hypothesis version space of all |A|^L multi-stage
 * combination locks without peering into any opaque world instance.
 */
export function buildCombinationLockHypothesisSpace<A extends string>(
  actions: readonly A[],
  sequenceLength: number,
): readonly DiscreteAutomatonHypothesis<A, LockObservation>[] {
  const sortedActions = [...new Set(actions)].sort(compareStrings)
  const sequences: (readonly A[])[] = []
  const build = (prefix: readonly A[]): void => {
    if (prefix.length === sequenceLength) {
      sequences.push(Object.freeze(prefix))
      return
    }
    for (const act of sortedActions) {
      build([...prefix, act])
    }
  }
  build([])

  const allSingleCharActions = sortedActions.every(a => a.length === 1)
  const hyps: DiscreteAutomatonHypothesis<A, LockObservation>[] = []
  for (const seq of sequences) {
    const id = allSingleCharActions
      ? `lock_${seq.join('')}`
      : `lock_${seq.map(a => `${a.length}:${a}`).join('_')}`
    // States encode (stage, lastOutcome) so Moore observe(state) is exact
    const states: string[] = ['0:idle', '0:clunk']
    for (let s = 1; s < sequenceLength; s += 1) {
      states.push(`${s}:click`)
    }
    states.push(`${sequenceLength}:open`)

    hyps.push(
      Object.freeze({
        id,
        states: Object.freeze(states),
        initialState: '0:idle',
        initialObservation: 'idle',
        transition: (state: string, action: A): string => {
          const colonIdx = state.indexOf(':')
          const curStage = Number.parseInt(state.slice(0, colonIdx), 10)
          if (curStage >= sequenceLength) {
            return `${sequenceLength}:open`
          }
          if (seq[curStage] === action) {
            const nextStage = curStage + 1
            return nextStage === sequenceLength ? `${nextStage}:open` : `${nextStage}:click`
          }
          return '0:clunk'
        },
        observe: (state: string): LockObservation => {
          const colonIdx = state.indexOf(':')
          return state.slice(colonIdx + 1) as LockObservation
        },
        descriptionLengthBits: BigInt(sequenceLength * 2),
      }),
    )
  }

  return Object.freeze(hyps)
}

export type CorridorAction = 'left' | 'right' | 'wait'
export type CorridorObservation = 'left_wall' | 'hallway' | 'right_goal'

export interface CorridorWorldConfig {
  readonly id?: string
  readonly length: number
  readonly initialPosition: number
  /** Exogenous conveyor displacement applied on 'wait' (confirms wait != id when non-zero). */
  readonly conveyorOnWait: -1 | 0 | 1
  /** Deterministic 1-based global step indices on which sensor output flips. */
  readonly glitchStepIndices?: readonly bigint[]
}

/**
 * Opaque partially observable aliased corridor where all interior tiles 1..N-2 emit
 * identical `'hallway'`, `'wait'` activates an unknown exogenous conveyor (`wait != id`),
 * and single-tick deterministic sensor glitches corrupt observations without warning.
 */
export class OpaqueNoisyAliasedCorridorWorld
  implements OpaquePomdpWorld<CorridorAction, CorridorObservation>
{
  readonly id: string
  readonly actions: readonly CorridorAction[] = Object.freeze(['left', 'right', 'wait'])
  readonly observationAlphabet: readonly CorridorObservation[] = Object.freeze([
    'left_wall',
    'hallway',
    'right_goal',
  ])

  private readonly length: number
  private readonly initialPosition: number
  private readonly conveyorOnWait: -1 | 0 | 1
  private readonly glitchSteps: ReadonlySet<bigint>
  private pos: number
  private globalStep = 0n

  constructor(config: CorridorWorldConfig) {
    if (config.length < 3) {
      throw new Error(`Corridor length must be >= 3, received ${config.length}`)
    }
    this.id = config.id ?? 'opaque_noisy_aliased_corridor'
    this.length = config.length
    this.initialPosition = maxInt(0, minInt(config.length - 1, config.initialPosition))
    this.conveyorOnWait = config.conveyorOnWait
    this.glitchSteps = new Set(config.glitchStepIndices ?? [])
    this.pos = this.initialPosition
  }

  private cleanObserve(p: number): CorridorObservation {
    if (p <= 0) {
      return 'left_wall'
    }
    if (p >= this.length - 1) {
      return 'right_goal'
    }
    return 'hallway'
  }

  reset(): CorridorObservation {
    this.pos = this.initialPosition
    return this.cleanObserve(this.pos)
  }

  step(action: CorridorAction): CorridorObservation {
    this.globalStep += 1n
    const delta =
      action === 'left' ? -1 : action === 'right' ? 1 : this.conveyorOnWait
    this.pos = maxInt(0, minInt(this.length - 1, this.pos + delta))
    const clean = this.cleanObserve(this.pos)
    if (this.glitchSteps.has(this.globalStep)) {
      if (clean === 'hallway') {
        return 'left_wall'
      }
      return 'hallway'
    }
    return clean
  }
}

export function buildCorridorHypothesisSpace(
  candidateLengths: readonly number[],
  candidateConveyorDrifts: readonly (-1 | 0 | 1)[] = [-1, 0, 1],
): readonly DiscreteAutomatonHypothesis<CorridorAction, CorridorObservation>[] {
  const hyps: DiscreteAutomatonHypothesis<CorridorAction, CorridorObservation>[] = []
  for (const len of candidateLengths) {
    for (const drift of candidateConveyorDrifts) {
      const driftTag = drift < 0 ? 'm1' : drift > 0 ? 'p1' : '0'
      const id = `corridor_L${len}_D${driftTag}`
      const states: string[] = []
      for (let p = 0; p < len; p += 1) {
        states.push(`p${p}`)
      }
      hyps.push(
        Object.freeze({
          id,
          states: Object.freeze(states),
          initialState: 'p1',
          initialObservation: 'hallway',
          transition: (state: string, action: CorridorAction): string => {
            const p = Number.parseInt(state.slice(1), 10)
            const delta = action === 'left' ? -1 : action === 'right' ? 1 : drift
            const nextP = maxInt(0, minInt(len - 1, p + delta))
            return `p${nextP}`
          },
          observe: (state: string): CorridorObservation => {
            const p = Number.parseInt(state.slice(1), 10)
            if (p <= 0) {
              return 'left_wall'
            }
            if (p >= len - 1) {
              return 'right_goal'
            }
            return 'hallway'
          },
          descriptionLengthBits: BigInt(len + 2),
        }),
      )
    }
  }
  return Object.freeze(hyps)
}

// ============================================================================
// 3. Dynamic Representational Atlas & Cross-Domain Structural Analogy
// ============================================================================

export type AtlasChartId =
  | 'grid_factored'
  | 'relational_graph'
  | 'symmetry_orbit'
  | 'algebraic_rewrite'

export const ATLAS_CHART_ORDER: readonly AtlasChartId[] = Object.freeze([
  'grid_factored',
  'relational_graph',
  'symmetry_orbit',
  'algebraic_rewrite',
])

export interface RelationalEdge {
  readonly subject: string
  readonly relation: string
  readonly object: string
  readonly subjectKind?: string
  readonly objectKind?: string
  readonly subjectFixed?: boolean
  readonly objectFixed?: boolean
}

export interface SymmetryGroupElement<S, A extends string = string> {
  readonly id: string
  readonly inverseId: string
  readonly applyState: (state: S) => S
  readonly applyAction: (action: A) => A
}

export interface AtlasStateDescription {
  readonly coordinates: readonly bigint[]
  readonly relations?: readonly RelationalEdge[]
  readonly algebraicNormalForm?: readonly bigint[]
}

export interface AtlasProblemSpec<S, A extends string = string> {
  readonly id: string
  readonly initialState: S
  readonly actions: readonly A[]
  readonly keyOf: (state: S) => string
  readonly step: (state: S, action: A) => S | null
  readonly isGoal: (state: S) => boolean
  readonly describeState: (state: S) => AtlasStateDescription
  /**
   * Optional explicit finite ground goal set (every element must satisfy `isGoal`).
   * Enables ground-derived modular/linear conservation synthesis without hand-coded oracles.
   */
  readonly goalStates?: readonly S[]
  readonly symmetryGroup?: readonly SymmetryGroupElement<S, A>[]
  readonly algebraicTransition?: (
    normalForm: readonly bigint[],
    action: A,
  ) => readonly bigint[] | null
  readonly algebraicGoalCheck?: (normalForm: readonly bigint[]) => boolean
}

export interface WhiteBoxCoordBounds {
  readonly min?: bigint
  readonly max?: bigint
}

export interface WhiteBoxAdditiveRule<A extends string = string> {
  readonly action: A
  readonly delta: readonly bigint[]
  /**
   * Optional non-clamping per-coordinate bounds: violating a bound either blocks the
   * transition (`null`) or leaves the state unchanged (`delta = 0`), never silently clamping.
   */
  readonly guardBounds?: readonly (WhiteBoxCoordBounds | null | undefined)[]
  /** Optional non-clamping symmetric bound `|next[i]| <= absBound`. */
  readonly absBound?: bigint
}

export interface WhiteBoxAffineAtlasProblemSpec<A extends string = string> {
  readonly id: string
  readonly initialValues: readonly bigint[]
  readonly rules: readonly WhiteBoxAdditiveRule<A>[]
  /** Exact exhaustive set of goal coordinate vectors; `isGoal` is derived solely from this set. */
  readonly goalValues: readonly (readonly bigint[])[]
  readonly globalGuardBounds?: readonly (WhiteBoxCoordBounds | null | undefined)[]
  readonly globalAbsBound?: bigint
  readonly outOfBoundsBehavior?: 'block' | 'self_loop'
}

export interface WhiteBoxVectorState {
  readonly values: readonly bigint[]
}

interface CertifiedWhiteBoxAffineSpec {
  readonly dim: number
  readonly initialValues: readonly bigint[]
  readonly rules: readonly { readonly action: string; readonly delta: readonly bigint[] }[]
  readonly goalValues: readonly (readonly bigint[])[]
  readonly outOfBoundsBehavior: 'block' | 'self_loop'
}

/**
 * Module-private WeakMap binding `createWhiteBoxAffineAtlasProblem` outputs to their
 * immutable, verified pure-data transition specification. Any externally constructed or
 * copied/modified `AtlasProblemSpec` is absent from this registry and treated as an opaque
 * black-box closure (never granted unexhausted unreachability certificates).
 */
const WHITE_BOX_AFFINE_SPEC_REGISTRY = new WeakMap<object, CertifiedWhiteBoxAffineSpec>()

function freezeCoordBounds(
  bounds: readonly (WhiteBoxCoordBounds | null | undefined)[] | undefined,
  dim: number,
): readonly (WhiteBoxCoordBounds | null)[] | undefined {
  if (bounds === undefined) {
    return undefined
  }
  if (bounds.length !== dim) {
    throw new Error(`White-box guardBounds length ${bounds.length} does not match dimension ${dim}`)
  }
  const out: (WhiteBoxCoordBounds | null)[] = []
  for (let i = 0; i < dim; i += 1) {
    const b = bounds[i]
    if (b === null || b === undefined) {
      out.push(null)
    } else {
      if (b.min !== undefined && b.max !== undefined && b.min > b.max) {
        throw new Error(`Invalid white-box bound at coordinate ${i}: min > max`)
      }
      out.push(
        Object.freeze({
          ...(b.min !== undefined ? { min: b.min } : {}),
          ...(b.max !== undefined ? { max: b.max } : {}),
        }),
      )
    }
  }
  return Object.freeze(out)
}

function violatesWhiteBoxBounds(
  values: readonly bigint[],
  guardBounds: readonly (WhiteBoxCoordBounds | null)[] | undefined,
  absBound: bigint | undefined,
): boolean {
  for (let i = 0; i < values.length; i += 1) {
    const v = values[i]!
    if (absBound !== undefined && bigintAbs(v) > absBound) {
      return true
    }
    const b = guardBounds?.[i]
    if (b !== null && b !== undefined) {
      if (b.min !== undefined && v < b.min) {
        return true
      }
      if (b.max !== undefined && v > b.max) {
        return true
      }
    }
  }
  return false
}

/**
 * Canonical single-source-of-truth factory for declarative additive/modular lattice problems.
 * Derives `step`, `isGoal`, `goalStates`, and `describeState` exclusively from a deep-frozen
 * pure-data rule table and registers the resulting frozen `AtlasProblemSpec` in the
 * module-private `WHITE_BOX_AFFINE_SPEC_REGISTRY` so `algebraic_rewrite` can mathematically
 * certify conservation-law unreachability over arbitrarily huge or infinite state spaces.
 */
export function createWhiteBoxAffineAtlasProblem<A extends string = string>(
  input: WhiteBoxAffineAtlasProblemSpec<A>,
): AtlasProblemSpec<WhiteBoxVectorState, A> {
  const dim = input.initialValues.length
  if (dim <= 0) {
    throw new Error('createWhiteBoxAffineAtlasProblem requires non-empty initialValues')
  }
  if (input.rules.length === 0) {
    throw new Error('createWhiteBoxAffineAtlasProblem requires at least one transition rule')
  }
  if (input.globalAbsBound !== undefined && input.globalAbsBound < 0n) {
    throw new Error('globalAbsBound must be non-negative')
  }

  const frozenInitial = Object.freeze([...input.initialValues])
  const frozenGlobalBounds = freezeCoordBounds(input.globalGuardBounds, dim)
  const globalAbsBound = input.globalAbsBound
  const outOfBoundsBehavior: 'block' | 'self_loop' = input.outOfBoundsBehavior ?? 'block'

  const frozenRules: {
    readonly action: A
    readonly delta: readonly bigint[]
    readonly guardBounds: readonly (WhiteBoxCoordBounds | null)[] | undefined
    readonly absBound: bigint | undefined
  }[] = []
  const ruleByAction = new Map<
    A,
    {
      readonly delta: readonly bigint[]
      readonly guardBounds: readonly (WhiteBoxCoordBounds | null)[] | undefined
      readonly absBound: bigint | undefined
    }
  >()

  for (const r of input.rules) {
    if (r.delta.length !== dim) {
      throw new Error(
        `White-box rule "${r.action}" delta length ${r.delta.length} does not match dimension ${dim}`,
      )
    }
    if (ruleByAction.has(r.action)) {
      throw new Error(`Duplicate white-box rule action "${r.action}"`)
    }
    if (r.absBound !== undefined && r.absBound < 0n) {
      throw new Error(`White-box rule "${r.action}" absBound must be non-negative`)
    }
    const frozenDelta = Object.freeze([...r.delta])
    const frozenRuleBounds = freezeCoordBounds(r.guardBounds, dim)
    const entry = Object.freeze({
      action: r.action,
      delta: frozenDelta,
      guardBounds: frozenRuleBounds,
      absBound: r.absBound,
    })
    frozenRules.push(entry)
    ruleByAction.set(r.action, entry)
  }

  const frozenGoalValues: (readonly bigint[])[] = []
  const frozenGoalStates: WhiteBoxVectorState[] = []
  const goalKeySet = new Set<string>()
  for (const g of input.goalValues) {
    if (g.length !== dim) {
      throw new Error(`White-box goal vector length ${g.length} does not match dimension ${dim}`)
    }
    const fg = Object.freeze([...g])
    const gk = encodeBigIntTuple(fg)
    if (!goalKeySet.has(gk)) {
      goalKeySet.add(gk)
      frozenGoalValues.push(fg)
      frozenGoalStates.push(Object.freeze({ values: fg }))
    }
  }

  const frozenActions = Object.freeze(frozenRules.map(r => r.action))
  const frozenSpec: AtlasProblemSpec<WhiteBoxVectorState, A> = Object.freeze({
    id: input.id,
    initialState: Object.freeze({ values: frozenInitial }),
    actions: frozenActions,
    keyOf: (s: WhiteBoxVectorState): string => encodeBigIntTuple(s.values),
    step: (s: WhiteBoxVectorState, act: A): WhiteBoxVectorState | null => {
      const rule = ruleByAction.get(act)
      if (rule === undefined || s.values.length !== dim) {
        return null
      }
      const next: bigint[] = []
      for (let i = 0; i < dim; i += 1) {
        next.push(s.values[i]! + rule.delta[i]!)
      }
      if (
        violatesWhiteBoxBounds(next, rule.guardBounds, rule.absBound) ||
        violatesWhiteBoxBounds(next, frozenGlobalBounds, globalAbsBound)
      ) {
        return outOfBoundsBehavior === 'self_loop' ? s : null
      }
      return Object.freeze({ values: Object.freeze(next) })
    },
    isGoal: (s: WhiteBoxVectorState): boolean =>
      s.values.length === dim && goalKeySet.has(encodeBigIntTuple(s.values)),
    goalStates: Object.freeze(frozenGoalStates),
    describeState: (s: WhiteBoxVectorState): AtlasStateDescription => ({
      coordinates: s.values,
    }),
  })

  WHITE_BOX_AFFINE_SPEC_REGISTRY.set(
    frozenSpec,
    Object.freeze({
      dim,
      initialValues: frozenInitial,
      rules: Object.freeze(
        frozenRules.map(r => Object.freeze({ action: r.action, delta: r.delta })),
      ),
      goalValues: Object.freeze(frozenGoalValues),
      outOfBoundsBehavior,
    }),
  )

  return frozenSpec
}

interface ParsedRelationalGraph {
  readonly nodes: readonly string[]
  readonly nodeInitLabel: ReadonlyMap<string, string>
  readonly outEdges: ReadonlyMap<string, readonly { readonly rel: string; readonly dst: string }[]>
  readonly inEdges: ReadonlyMap<string, readonly { readonly rel: string; readonly src: string }[]>
}

function parseRelationalGraph(edges: readonly RelationalEdge[]): {
  readonly graph: ParsedRelationalGraph
  readonly workUnits: bigint
} {
  let workUnits = 0n
  const nodeFixed = new Map<string, boolean>()
  const nodeObservedKinds = new Map<string, Set<string>>()
  const outEdges = new Map<string, { rel: string; dst: string }[]>()
  const inEdges = new Map<string, { rel: string; src: string }[]>()

  const registerNode = (name: string, kind: string | undefined, fixed: boolean | undefined): void => {
    if (fixed === true) {
      nodeFixed.set(name, true)
    } else if (!nodeFixed.has(name)) {
      nodeFixed.set(name, false)
    }
    let kindSet = nodeObservedKinds.get(name)
    if (kindSet === undefined) {
      kindSet = new Set<string>()
      nodeObservedKinds.set(name, kindSet)
    }
    if (kind !== undefined) {
      kindSet.add(kind)
    }
    if (!outEdges.has(name)) {
      outEdges.set(name, [])
    }
    if (!inEdges.has(name)) {
      inEdges.set(name, [])
    }
  }

  for (const e of edges) {
    workUnits += 1n
    registerNode(e.subject, e.subjectKind, e.subjectFixed)
    registerNode(e.object, e.objectKind, e.objectFixed)
    outEdges.get(e.subject)!.push({ rel: e.relation, dst: e.object })
    inEdges.get(e.object)!.push({ rel: e.relation, src: e.subject })
  }

  const nodes = [...nodeFixed.keys()].sort(compareStrings)
  const nodeInitLabel = new Map<string, string>()
  for (const name of nodes) {
    const isFixed = nodeFixed.get(name) === true
    const kinds = [...(nodeObservedKinds.get(name) ?? [])].sort(compareStrings)
    const effectiveKinds = kinds.length === 0 ? [isFixed ? 'node' : 'entity'] : kinds
    const canonicalKind = `${effectiveKinds.length}:${effectiveKinds.map(k => `${k.length}:${k}`).join('+')}`
    nodeInitLabel.set(name, isFixed ? `F:${canonicalKind}:${name}` : `V:${canonicalKind}`)

    outEdges.get(name)!.sort((a, b) => {
      const rCmp = compareStrings(a.rel, b.rel)
      return rCmp !== 0 ? rCmp : compareStrings(a.dst, b.dst)
    })
    inEdges.get(name)!.sort((a, b) => {
      const rCmp = compareStrings(a.rel, b.rel)
      return rCmp !== 0 ? rCmp : compareStrings(a.src, b.src)
    })
  }

  return {
    graph: { nodes, nodeInitLabel, outEdges, inEdges },
    workUnits,
  }
}

function runFullFixpoint1Wl(
  compNodes: readonly string[],
  initColors: ReadonlyMap<string, string>,
  outEdges: ReadonlyMap<string, readonly { readonly rel: string; readonly dst: string }[]>,
  inEdges: ReadonlyMap<string, readonly { readonly rel: string; readonly src: string }[]>,
): { readonly colors: Map<string, string>; readonly workUnits: bigint } {
  let workUnits = 0n
  let colors = new Map<string, string>()
  for (const n of compNodes) {
    colors.set(n, initColors.get(n) ?? '')
  }

  // Exact full-fixpoint 1-WL: at most compNodes.length refinement steps (zero arbitrary cap!)
  const maxIter = compNodes.length + 1
  for (let iter = 0; iter < maxIter; iter += 1) {
    const rawNext = new Map<string, string>()
    for (const n of compNodes) {
      const outs = (outEdges.get(n) ?? [])
        .map(x => `${x.rel}>${colors.get(x.dst) ?? ''}`)
        .sort(compareStrings)
      const ins = (inEdges.get(n) ?? [])
        .map(x => `${x.rel}<${colors.get(x.src) ?? ''}`)
        .sort(compareStrings)
      rawNext.set(n, `${colors.get(n) ?? ''}|O[${outs.join(',')}]|I[${ins.join(',')}]`)
      workUnits += 1n
    }

    const uniqueSigs = [...new Set(rawNext.values())].sort(compareStrings)
    const sigToRank = new Map<string, string>()
    for (let i = 0; i < uniqueSigs.length; i += 1) {
      sigToRank.set(uniqueSigs[i]!, `C${i}`)
    }

    const compressed = new Map<string, string>()
    const prevUniqueCount = new Set(colors.values()).size
    for (const n of compNodes) {
      compressed.set(n, sigToRank.get(rawNext.get(n)!)!)
    }
    colors = compressed
    if (uniqueSigs.length === prevUniqueCount) {
      break
    }
  }

  return { colors, workUnits }
}

function encodeRelationalComponentKey(
  compNodes: readonly string[],
  compEdges: readonly RelationalEdge[],
  nodeInitLabel: ReadonlyMap<string, string>,
  colors: ReadonlyMap<string, string>,
): string {
  const nodeColorCounts = new Map<string, bigint>()
  for (const n of compNodes) {
    const tag = `${nodeInitLabel.get(n)!}@${colors.get(n)!}`
    nodeColorCounts.set(tag, (nodeColorCounts.get(tag) ?? 0n) + 1n)
  }
  const canonicalEdges: string[] = []
  for (const e of compEdges) {
    const sTag = `${nodeInitLabel.get(e.subject)!}@${colors.get(e.subject)!}`
    const oTag = `${nodeInitLabel.get(e.object)!}@${colors.get(e.object)!}`
    canonicalEdges.push(`${sTag}-${e.relation}->${oTag}`)
  }
  canonicalEdges.sort(compareStrings)

  const nodeParts: string[] = []
  for (const tag of [...nodeColorCounts.keys()].sort(compareStrings)) {
    nodeParts.push(`${tag}x${(nodeColorCounts.get(tag) ?? 0n).toString()}`)
  }
  return `N[${nodeParts.join(',')}]#E[${canonicalEdges.join(';')}]`
}

function canonicalizeComponentWithIr(
  compNodes: readonly string[],
  compEdges: readonly RelationalEdge[],
  nodeInitLabel: ReadonlyMap<string, string>,
  initColors: ReadonlyMap<string, string>,
  outEdges: ReadonlyMap<string, readonly { readonly rel: string; readonly dst: string }[]>,
  inEdges: ReadonlyMap<string, readonly { readonly rel: string; readonly src: string }[]>,
  irDepth: number,
): { readonly key: string; readonly workUnits: bigint } {
  const wl = runFullFixpoint1Wl(compNodes, initColors, outEdges, inEdges)
  let workUnits = wl.workUnits
  const baseKey = encodeRelationalComponentKey(compNodes, compEdges, nodeInitLabel, wl.colors)

  if (irDepth <= 0 || compNodes.length > 64) {
    return { key: baseKey, workUnits }
  }

  // Group nodes by refined color; skip pure twins (unfixed nodes only incident to singleton/fixed nodes)
  const colorClasses = new Map<string, string[]>()
  for (const n of compNodes) {
    const col = wl.colors.get(n)!
    let arr = colorClasses.get(col)
    if (arr === undefined) {
      arr = []
      colorClasses.set(col, arr)
    }
    arr.push(n)
  }

  let bestClass: string[] | null = null
  let bestClassKey = ''
  for (const col of [...colorClasses.keys()].sort(compareStrings)) {
    const members = colorClasses.get(col)!
    if (members.length <= 1) {
      continue
    }
    let hasNonSingletonNeighbor = false
    for (const m of members) {
      for (const e of outEdges.get(m) ?? []) {
        if ((colorClasses.get(wl.colors.get(e.dst)!)?.length ?? 0) > 1) {
          hasNonSingletonNeighbor = true
          break
        }
      }
      if (hasNonSingletonNeighbor) {
        break
      }
      for (const e of inEdges.get(m) ?? []) {
        if ((colorClasses.get(wl.colors.get(e.src)!)?.length ?? 0) > 1) {
          hasNonSingletonNeighbor = true
          break
        }
      }
      if (hasNonSingletonNeighbor) {
        break
      }
    }
    if (!hasNonSingletonNeighbor) {
      continue
    }
    if (
      bestClass === null ||
      members.length < bestClass.length ||
      (members.length === bestClass.length && compareStrings(col, bestClassKey) < 0)
    ) {
      bestClass = members
      bestClassKey = col
    }
  }

  if (bestClass === null) {
    return { key: baseKey, workUnits }
  }

  const branchSigs: string[] = []
  for (const v of bestClass) {
    const nextInit = new Map<string, string>(wl.colors)
    nextInit.set(v, `IND:${irDepth}:${wl.colors.get(v)!}`)
    const sub = canonicalizeComponentWithIr(
      compNodes,
      compEdges,
      nodeInitLabel,
      nextInit,
      outEdges,
      inEdges,
      irDepth - 1,
    )
    workUnits += sub.workUnits
    branchSigs.push(sub.key)
  }
  branchSigs.sort(compareStrings)
  return { key: `${baseKey}|IR[${branchSigs.join('||')}]`, workUnits }
}

/**
 * Permutation-invariant weakly-connected-component + full-fixpoint 1-WL + bounded
 * individualization-refinement canonical graph signature for the `relational_graph` chart.
 * Fixed landmark entities retain their identity while anonymous or typed variable entities
 * collapse cleanly under exact structural automorphism.
 */
export function canonicalizeRelationalGraph(
  edges: readonly RelationalEdge[],
): { readonly canonicalKey: string; readonly workUnits: bigint } {
  if (edges.length === 0) {
    return Object.freeze({ canonicalKey: 'empty_rel_graph', workUnits: 1n })
  }

  const parsed = parseRelationalGraph(edges)
  let workUnits = parsed.workUnits
  const { nodes, nodeInitLabel, outEdges, inEdges } = parsed.graph

  // Decompose into weakly connected components so disconnected graphs (e.g. C_3 + C_3 vs C_6)
  // always produce distinct component multisets.
  const visited = new Set<string>()
  const componentKeys: string[] = []

  for (const startNode of nodes) {
    if (visited.has(startNode)) {
      continue
    }
    const compNodes: string[] = []
    const queue: string[] = [startNode]
    visited.add(startNode)
    let head = 0
    while (head < queue.length) {
      const u = queue[head]!
      head += 1
      compNodes.push(u)
      for (const e of outEdges.get(u) ?? []) {
        if (!visited.has(e.dst)) {
          visited.add(e.dst)
          queue.push(e.dst)
        }
      }
      for (const e of inEdges.get(u) ?? []) {
        if (!visited.has(e.src)) {
          visited.add(e.src)
          queue.push(e.src)
        }
      }
    }
    compNodes.sort(compareStrings)
    const compNodeSet = new Set<string>(compNodes)
    const compEdges = edges.filter(e => compNodeSet.has(e.subject) && compNodeSet.has(e.object))
    const compInit = new Map<string, string>()
    for (const n of compNodes) {
      compInit.set(n, nodeInitLabel.get(n)!)
    }

    const res = canonicalizeComponentWithIr(
      compNodes,
      compEdges,
      nodeInitLabel,
      compInit,
      outEdges,
      inEdges,
      2,
    )
    workUnits += res.workUnits
    componentKeys.push(res.key)
  }

  componentKeys.sort(compareStrings)
  const canonicalKey =
    componentKeys.length === 1 ? componentKeys[0]! : `COMP[${componentKeys.join('&&')}]`

  return Object.freeze({
    canonicalKey,
    workUnits,
  })
}

/**
 * Exact directed labeled multigraph isomorphism check over RelationalEdge graphs
 * (respecting fixed landmarks, node kinds, and parallel edge multiplicities).
 */
function areRelationalGraphsIsomorphic(
  edgesA: readonly RelationalEdge[],
  edgesB: readonly RelationalEdge[],
): boolean {
  if (edgesA.length !== edgesB.length) {
    return false
  }
  if (edgesA.length === 0) {
    return true
  }

  const pA = parseRelationalGraph(edgesA).graph
  const pB = parseRelationalGraph(edgesB).graph
  if (pA.nodes.length !== pB.nodes.length) {
    return false
  }

  const wlA = runFullFixpoint1Wl(pA.nodes, pA.nodeInitLabel, pA.outEdges, pA.inEdges).colors
  const wlB = runFullFixpoint1Wl(pB.nodes, pB.nodeInitLabel, pB.outEdges, pB.inEdges).colors

  const buildMult = (
    nodes: readonly string[],
    edges: readonly RelationalEdge[],
  ): {
    readonly outMult: Map<string, Map<string, number>>
    readonly inMult: Map<string, Map<string, number>>
  } => {
    const outMult = new Map<string, Map<string, number>>()
    const inMult = new Map<string, Map<string, number>>()
    for (const n of nodes) {
      outMult.set(n, new Map<string, number>())
      inMult.set(n, new Map<string, number>())
    }
    for (const e of edges) {
      const ok = `${e.relation}\u001f${e.object}`
      const om = outMult.get(e.subject)!
      om.set(ok, (om.get(ok) ?? 0) + 1)
      const ik = `${e.relation}\u001f${e.subject}`
      const im = inMult.get(e.object)!
      im.set(ik, (im.get(ik) ?? 0) + 1)
    }
    return { outMult, inMult }
  }

  const mA = buildMult(pA.nodes, edgesA)
  const mB = buildMult(pB.nodes, edgesB)

  const bucketsA = new Map<string, string[]>()
  const bucketsB = new Map<string, string[]>()
  for (const n of pA.nodes) {
    const key = `${pA.nodeInitLabel.get(n)!}@${wlA.get(n)!}`
    let arr = bucketsA.get(key)
    if (arr === undefined) {
      arr = []
      bucketsA.set(key, arr)
    }
    arr.push(n)
  }
  for (const n of pB.nodes) {
    const key = `${pB.nodeInitLabel.get(n)!}@${wlB.get(n)!}`
    let arr = bucketsB.get(key)
    if (arr === undefined) {
      arr = []
      bucketsB.set(key, arr)
    }
    arr.push(n)
  }
  if (bucketsA.size !== bucketsB.size) {
    return false
  }
  for (const [k, arrA] of bucketsA.entries()) {
    const arrB = bucketsB.get(k)
    if (arrB === undefined || arrA.length !== arrB.length) {
      return false
    }
  }

  const mapAtoB = new Map<string, string>()
  const mapBtoA = new Map<string, string>()
  const orderedA: string[] = []

  // First pin fixed nodes and singleton color classes deterministically
  const sortedKeys = [...bucketsA.keys()].sort((k1, k2) => {
    const l1 = bucketsA.get(k1)!.length
    const l2 = bucketsA.get(k2)!.length
    if (l1 !== l2) {
      return l1 < l2 ? -1 : 1
    }
    return compareStrings(k1, k2)
  })
  for (const k of sortedKeys) {
    for (const n of bucketsA.get(k)!) {
      orderedA.push(n)
    }
  }

  const isConsistent = (uA: string, uB: string): boolean => {
    const outA = mA.outMult.get(uA)!
    const outB = mB.outMult.get(uB)!
    for (const [key, cnt] of outA.entries()) {
      const sep = key.indexOf('\u001f')
      const rel = key.slice(0, sep)
      const dstA = key.slice(sep + 1)
      const dstB = mapAtoB.get(dstA)
      if (dstB !== undefined && (outB.get(`${rel}\u001f${dstB}`) ?? 0) !== cnt) {
        return false
      }
    }
    for (const [key, cnt] of outB.entries()) {
      const sep = key.indexOf('\u001f')
      const rel = key.slice(0, sep)
      const dstB = key.slice(sep + 1)
      const dstA = mapBtoA.get(dstB)
      if (dstA !== undefined && (outA.get(`${rel}\u001f${dstA}`) ?? 0) !== cnt) {
        return false
      }
    }
    const inA = mA.inMult.get(uA)!
    const inB = mB.inMult.get(uB)!
    for (const [key, cnt] of inA.entries()) {
      const sep = key.indexOf('\u001f')
      const rel = key.slice(0, sep)
      const srcA = key.slice(sep + 1)
      const srcB = mapAtoB.get(srcA)
      if (srcB !== undefined && (inB.get(`${rel}\u001f${srcB}`) ?? 0) !== cnt) {
        return false
      }
    }
    for (const [key, cnt] of inB.entries()) {
      const sep = key.indexOf('\u001f')
      const rel = key.slice(0, sep)
      const srcB = key.slice(sep + 1)
      const srcA = mapBtoA.get(srcB)
      if (srcA !== undefined && (inA.get(`${rel}\u001f${srcA}`) ?? 0) !== cnt) {
        return false
      }
    }
    return true
  }

  let stepsLeft = 4096
  const backtrack = (idx: number): boolean => {
    if (idx === orderedA.length) {
      return true
    }
    if (stepsLeft <= 0) {
      return false
    }
    stepsLeft -= 1
    const uA = orderedA[idx]!
    const bKey = `${pA.nodeInitLabel.get(uA)!}@${wlA.get(uA)!}`
    const candidatesB = bucketsB.get(bKey) ?? []
    for (const uB of candidatesB) {
      if (mapBtoA.has(uB)) {
        continue
      }
      mapAtoB.set(uA, uB)
      mapBtoA.set(uB, uA)
      if (isConsistent(uA, uB) && backtrack(idx + 1)) {
        return true
      }
      mapAtoB.delete(uA)
      mapBtoA.delete(uB)
    }
    return false
  }

  return backtrack(0)
}

interface SynthesizedConservationInvariant {
  readonly weights: readonly bigint[]
  /** 0n for exact integer linear conservation (w . x = c); prime >= 2n for modular conservation (w . x mod p = c). */
  readonly modulus: bigint
  readonly initResidue: bigint
}

function dotBigInt(w: readonly bigint[], x: readonly bigint[]): bigint {
  let acc = 0n
  const n = minInt(w.length, x.length)
  for (let i = 0; i < n; i += 1) {
    acc += (w[i] ?? 0n) * (x[i] ?? 0n)
  }
  return acc
}

function evalConservationInvariant(
  inv: SynthesizedConservationInvariant,
  coords: readonly bigint[],
): bigint {
  const d = dotBigInt(inv.weights, coords)
  return inv.modulus === 0n ? d : modPos(d, inv.modulus)
}

/**
 * Computes exact basis of `{ w in GF(p)^dim : delta . w === 0 (mod p) for all delta }`
 * using pure-BigInt RREF over GF(p).
 */
function computeModularNullspaceBasis(
  deltas: readonly (readonly bigint[])[],
  dim: number,
  prime: bigint,
): readonly (readonly bigint[])[] {
  if (dim <= 0) {
    return []
  }
  const m = deltas.length
  const mat: bigint[][] = []
  for (let r = 0; r < m; r += 1) {
    const row = new Array<bigint>(dim)
    for (let c = 0; c < dim; c += 1) {
      row[c] = modPos(deltas[r]![c] ?? 0n, prime)
    }
    mat.push(row)
  }

  const pivotCols: number[] = []
  const pivotRowByCol = new Map<number, number>()
  let curRow = 0

  for (let col = 0; col < dim && curRow < m; col += 1) {
    let pivotRow = -1
    for (let r = curRow; r < m; r += 1) {
      if (mat[r]![col]! !== 0n) {
        pivotRow = r
        break
      }
    }
    if (pivotRow === -1) {
      continue
    }
    if (pivotRow !== curRow) {
      const tmp = mat[curRow]!
      mat[curRow] = mat[pivotRow]!
      mat[pivotRow] = tmp
    }
    const invPivot = modInversePrime(mat[curRow]![col]!, prime)
    for (let c = col; c < dim; c += 1) {
      mat[curRow]![c] = modPos(mat[curRow]![c]! * invPivot, prime)
    }
    for (let r = 0; r < m; r += 1) {
      if (r === curRow) {
        continue
      }
      const factor = mat[r]![col]!
      if (factor !== 0n) {
        for (let c = col; c < dim; c += 1) {
          mat[r]![c] = modPos(mat[r]![c]! - factor * mat[curRow]![c]!, prime)
        }
      }
    }
    pivotCols.push(col)
    pivotRowByCol.set(col, curRow)
    curRow += 1
  }

  const pivotSet = new Set<number>(pivotCols)
  const basis: (readonly bigint[])[] = []
  for (let freeCol = 0; freeCol < dim; freeCol += 1) {
    if (pivotSet.has(freeCol)) {
      continue
    }
    const w = new Array<bigint>(dim).fill(0n)
    w[freeCol] = 1n
    for (const pc of pivotCols) {
      const pr = pivotRowByCol.get(pc)!
      w[pc] = modPos(-mat[pr]![freeCol]!, prime)
    }
    basis.push(Object.freeze(w))
  }
  return basis
}

/**
 * Computes exact primitive integer basis of `{ w in Z^dim : delta . w === 0 for all delta }`
 * using exact pure-BigInt rational RREF (zero floating-point arithmetic).
 */
function computeIntegerNullspaceBasis(
  deltas: readonly (readonly bigint[])[],
  dim: number,
): readonly (readonly bigint[])[] {
  if (dim <= 0) {
    return []
  }
  interface Rat {
    readonly num: bigint
    readonly den: bigint
  }
  const makeRat = (num: bigint, den: bigint): Rat => {
    if (num === 0n) {
      return { num: 0n, den: 1n }
    }
    const sign = den < 0n ? -1n : 1n
    const g = bigintGcd(num, den)
    return { num: (sign * num) / g, den: (sign * den) / g }
  }
  const ratSub = (a: Rat, b: Rat): Rat => makeRat(a.num * b.den - b.num * a.den, a.den * b.den)
  const ratMul = (a: Rat, b: Rat): Rat => makeRat(a.num * b.num, a.den * b.den)
  const ratDiv = (a: Rat, b: Rat): Rat => makeRat(a.num * b.den, a.den * b.num)

  const m = deltas.length
  const mat: Rat[][] = []
  for (let r = 0; r < m; r += 1) {
    const row = new Array<Rat>(dim)
    for (let c = 0; c < dim; c += 1) {
      row[c] = { num: deltas[r]![c] ?? 0n, den: 1n }
    }
    mat.push(row)
  }

  const pivotCols: number[] = []
  const pivotRowByCol = new Map<number, number>()
  let curRow = 0

  for (let col = 0; col < dim && curRow < m; col += 1) {
    let pivotRow = -1
    for (let r = curRow; r < m; r += 1) {
      if (mat[r]![col]!.num !== 0n) {
        pivotRow = r
        break
      }
    }
    if (pivotRow === -1) {
      continue
    }
    if (pivotRow !== curRow) {
      const tmp = mat[curRow]!
      mat[curRow] = mat[pivotRow]!
      mat[pivotRow] = tmp
    }
    const piv = mat[curRow]![col]!
    for (let c = col; c < dim; c += 1) {
      mat[curRow]![c] = ratDiv(mat[curRow]![c]!, piv)
    }
    for (let r = 0; r < m; r += 1) {
      if (r === curRow) {
        continue
      }
      const factor = mat[r]![col]!
      if (factor.num !== 0n) {
        for (let c = col; c < dim; c += 1) {
          mat[r]![c] = ratSub(mat[r]![c]!, ratMul(factor, mat[curRow]![c]!))
        }
      }
    }
    pivotCols.push(col)
    pivotRowByCol.set(col, curRow)
    curRow += 1
  }

  const pivotSet = new Set<number>(pivotCols)
  const basis: (readonly bigint[])[] = []
  for (let freeCol = 0; freeCol < dim; freeCol += 1) {
    if (pivotSet.has(freeCol)) {
      continue
    }
    const ratVec = new Array<Rat>(dim).fill({ num: 0n, den: 1n })
    ratVec[freeCol] = { num: 1n, den: 1n }
    let lcmDen = 1n
    for (const pc of pivotCols) {
      const pr = pivotRowByCol.get(pc)!
      const entry = mat[pr]![freeCol]!
      const neg: Rat = { num: -entry.num, den: entry.den }
      ratVec[pc] = neg
      lcmDen = (lcmDen / bigintGcd(lcmDen, neg.den)) * neg.den
    }
    const intVec = ratVec.map(v => (v.num * lcmDen) / v.den)
    let vecGcd = 0n
    for (const v of intVec) {
      if (v !== 0n) {
        vecGcd = vecGcd === 0n ? bigintAbs(v) : bigintGcd(vecGcd, v)
      }
    }
    const normVec = vecGcd > 1n ? intVec.map(v => v / vecGcd) : intVec
    basis.push(Object.freeze(normVec))
  }
  return basis
}

export interface AtlasChart<S> {
  readonly id: AtlasChartId
  readonly project: (state: S) => { readonly code: string; readonly translateCost: bigint }
}

export interface ChartMorphism {
  readonly fromChart: AtlasChartId
  readonly toChart: AtlasChartId
  readonly isTotalOnSample: boolean
  readonly isInvertibleOnSample: boolean
  readonly definedCount: bigint
  readonly fiberCollisionCount: bigint
  readonly translationCost: bigint
  readonly translate: (encodedFrom: string) => string | null
}

export interface ChartMorphismRoundTripReport {
  readonly fromChart: AtlasChartId
  readonly toChart: AtlasChartId
  readonly testedStateCount: bigint
  readonly forwardDefinedCount: bigint
  readonly backwardDefinedCount: bigint
  readonly sectionRetractionExactCount: bigint
  readonly isSoundSectionRetraction: boolean
  readonly isExactBijectionOnSample: boolean
  readonly forwardFiberCollisions: bigint
  readonly transitionCommutativityChecked?: bigint
  readonly transitionCommutativityViolations?: bigint
  readonly goalFiberInvarianceViolations?: bigint
  readonly holdoutDefinedCount?: bigint
  readonly holdoutMismatchCount?: bigint
  readonly holdoutForwardAccuracyExact?: boolean
}

export interface AtlasChartCostBreakdown<A extends string = string> {
  readonly chartId: AtlasChartId
  readonly solved: boolean
  readonly verifiedOnGround: boolean
  readonly stalled: boolean
  readonly provedUnreachable: boolean
  readonly translateCost: bigint
  readonly solveCost: bigint
  readonly liftCost: bigint
  readonly verifyCost: bigint
  readonly totalCost: bigint
  readonly statesExpanded: bigint
  readonly plan: readonly A[]
  readonly notes: string
}

export interface AtlasChartSelectionReport<A extends string = string> {
  readonly problemId: string
  readonly optimalChart: AtlasChartId | null
  readonly bestBreakdown: AtlasChartCostBreakdown<A> | null
  readonly allCharts: readonly AtlasChartCostBreakdown<A>[]
}

export interface AdaptiveAtlasSolveReport<A extends string = string> {
  readonly problemId: string
  readonly initialChart: AtlasChartId
  readonly switchTriggered: boolean
  readonly selectedChart: AtlasChartId
  readonly initialAttempt: AtlasChartCostBreakdown<A>
  readonly winningAttempt: AtlasChartCostBreakdown<A>
  readonly evaluatedAlternatives: readonly AtlasChartCostBreakdown<A>[]
  /** Cumulative ground/chart states expanded across initialAttempt and all evaluatedAlternatives. */
  readonly totalStatesExpanded: bigint
  readonly verifiedOnGround: boolean
  readonly provedUnreachable: boolean
  readonly plan: readonly A[]
}

export interface AtlasSolveOptions {
  readonly maxExpansions?: bigint
  readonly initialChart?: AtlasChartId
  readonly stallExpansionLimit?: bigint
}

function defaultAlgebraicNormalForm(coords: readonly bigint[]): readonly bigint[] {
  let sum = 0n
  let nonZeroCount = 0n
  let alternating = 0n
  for (let i = 0; i < coords.length; i += 1) {
    const v = coords[i] ?? 0n
    sum += v
    if (v !== 0n) {
      nonZeroCount += 1n
    }
    alternating += i % 2 === 0 ? v : -v
  }
  const parity = ((sum % 2n) + 2n) % 2n
  return Object.freeze([sum, parity, nonZeroCount, alternating])
}

function deriveRelationsFromCoordinates(coords: readonly bigint[]): readonly RelationalEdge[] {
  const edges: RelationalEdge[] = []
  for (let i = 0; i < coords.length; i += 1) {
    const v = coords[i] ?? 0n
    edges.push({
      subject: `slot_${i}`,
      subjectKind: 'slot',
      subjectFixed: true,
      relation: 'at_val',
      object: `val_${v.toString()}`,
      objectKind: 'value',
      objectFixed: true,
    })
  }
  return Object.freeze(edges)
}

function encodeBigIntTuple(values: readonly bigint[]): string {
  const parts: string[] = []
  for (let i = 0; i < values.length; i += 1) {
    parts.push((values[i] ?? 0n).toString())
  }
  return parts.join(',')
}

/**
 * Dynamic Representational Atlas maintaining four concurrent discrete charts
 * (`grid_factored`, `relational_graph`, `symmetry_orbit`, `algebraic_rewrite`),
 * verified bidirectional partial translation morphisms tau_{ij}, exact total-cost
 * chart selection, and automatic stall-triggered chart switching with certified
 * ground lifting.
 */
export class RepresentationalAtlas<S, A extends string = string> {
  readonly problem: AtlasProblemSpec<S, A>
  readonly charts: ReadonlyMap<AtlasChartId, AtlasChart<S>>

  private readonly symmetryById = new Map<string, SymmetryGroupElement<S, A>>()

  constructor(problem: AtlasProblemSpec<S, A>) {
    this.problem = problem
    if (problem.symmetryGroup !== undefined) {
      for (const g of problem.symmetryGroup) {
        this.symmetryById.set(g.id, g)
      }
    }

    const chartMap = new Map<AtlasChartId, AtlasChart<S>>()
    chartMap.set('grid_factored', {
      id: 'grid_factored',
      project: (s: S) => {
        const desc = problem.describeState(s)
        return {
          code: `grid:${encodeBigIntTuple(desc.coordinates)}`,
          translateCost: maxBigInt(1n, BigInt(desc.coordinates.length)),
        }
      },
    })
    chartMap.set('relational_graph', {
      id: 'relational_graph',
      project: (s: S) => {
        const desc = problem.describeState(s)
        const rels = desc.relations ?? deriveRelationsFromCoordinates(desc.coordinates)
        const canon = canonicalizeRelationalGraph(rels)
        return {
          code: `rel:${canon.canonicalKey}`,
          translateCost: canon.workUnits,
        }
      },
    })
    chartMap.set('symmetry_orbit', {
      id: 'symmetry_orbit',
      project: (s: S) => {
        const orb = this.canonicalizeOrbit(s, null)
        return {
          code: `orb:${orb.canonicalKey}`,
          translateCost: orb.workUnits,
        }
      },
    })
    chartMap.set('algebraic_rewrite', {
      id: 'algebraic_rewrite',
      project: (s: S) => {
        const desc = problem.describeState(s)
        const nf = desc.algebraicNormalForm ?? defaultAlgebraicNormalForm(desc.coordinates)
        return {
          code: `alg:${encodeBigIntTuple(nf)}`,
          translateCost: maxBigInt(1n, BigInt(nf.length)),
        }
      },
    })
    this.charts = chartMap
  }

  private canonicalizeOrbit(
    state: S,
    localCache: Map<
      string,
      {
        readonly canonicalKey: string
        readonly canonicalState: S
        readonly toCanon: SymmetryGroupElement<S, A>
      }
    > | null,
  ): {
    readonly canonicalKey: string
    readonly canonicalState: S
    readonly toCanon: SymmetryGroupElement<S, A> | null
    readonly workUnits: bigint
  } {
    const gKey = this.problem.keyOf(state)
    const cached = localCache?.get(gKey)
    if (cached !== undefined) {
      return {
        canonicalKey: cached.canonicalKey,
        canonicalState: cached.canonicalState,
        toCanon: cached.toCanon,
        workUnits: 1n,
      }
    }

    const group = this.problem.symmetryGroup
    if (group === undefined || group.length === 0) {
      return {
        canonicalKey: gKey,
        canonicalState: state,
        toCanon: null,
        workUnits: 1n,
      }
    }

    let bestKey = gKey
    let bestState = state
    let bestElem: SymmetryGroupElement<S, A> = group[0]!
    let first = true
    let work = 0n

    for (const g of group) {
      work += 1n
      const img = g.applyState(state)
      const imgKey = this.problem.keyOf(img)
      if (first || compareStrings(imgKey, bestKey) < 0) {
        first = false
        bestKey = imgKey
        bestState = img
        bestElem = g
      }
    }

    if (localCache !== null) {
      localCache.set(gKey, {
        canonicalKey: bestKey,
        canonicalState: bestState,
        toCanon: bestElem,
      })
    }

    return {
      canonicalKey: bestKey,
      canonicalState: bestState,
      toCanon: bestElem,
      workUnits: work,
    }
  }

  /**
   * Builds a verified partial translation morphism tau_{from -> to} : Z_from -|-> Z_to
   * over a concrete sample of ground states. Fails closed (returns null) on any fiber
   * where two ground states sharing the same Z_from code diverge under Z_to.
   */
  buildChartMorphism(
    fromChart: AtlasChartId,
    toChart: AtlasChartId,
    sampleStates: readonly S[],
  ): ChartMorphism {
    const fromC = this.charts.get(fromChart)!
    const toC = this.charts.get(toChart)!

    const fiberTargets = new Map<string, Set<string>>()
    const targetSources = new Map<string, Set<string>>()
    let totalWork = 0n

    for (const s of sampleStates) {
      const f = fromC.project(s)
      const t = toC.project(s)
      totalWork += f.translateCost + t.translateCost

      let fSet = fiberTargets.get(f.code)
      if (fSet === undefined) {
        fSet = new Set<string>()
        fiberTargets.set(f.code, fSet)
      }
      fSet.add(t.code)

      let tSet = targetSources.get(t.code)
      if (tSet === undefined) {
        tSet = new Set<string>()
        targetSources.set(t.code, tSet)
      }
      tSet.add(f.code)
    }

    const verifiedTable = new Map<string, string>()
    let fiberCollisionCount = 0n
    for (const [fCode, tCodes] of fiberTargets.entries()) {
      if (tCodes.size === 1) {
        verifiedTable.set(fCode, [...tCodes][0]!)
      } else {
        fiberCollisionCount += 1n
      }
    }

    let isInvertible = fiberCollisionCount === 0n && verifiedTable.size === fiberTargets.size
    if (isInvertible) {
      for (const sources of targetSources.values()) {
        if (sources.size > 1) {
          isInvertible = false
          break
        }
      }
    }

    return Object.freeze({
      fromChart,
      toChart,
      isTotalOnSample: fiberCollisionCount === 0n,
      isInvertibleOnSample: isInvertible,
      definedCount: BigInt(verifiedTable.size),
      fiberCollisionCount,
      translationCost: totalWork,
      translate: (encodedFrom: string): string | null => verifiedTable.get(encodedFrom) ?? null,
    })
  }

  /**
   * Verifies bidirectional partial morphism round-trip soundness between two charts,
   * testing actual retraction identity, goal fiber invariance (`isGoal(rep) === isGoal(s)`),
   * transition commutativity (`toC.project(step(rep, repAct)) === toC.project(step(s, act))`),
   * and deterministic train/holdout split accuracy (zero tautologies).
   */
  verifyChartMorphismRoundTrip(
    fromChart: AtlasChartId,
    toChart: AtlasChartId,
    sampleStates: readonly S[],
  ): ChartMorphismRoundTripReport {
    const forward = this.buildChartMorphism(fromChart, toChart, sampleStates)
    const backward = this.buildChartMorphism(toChart, fromChart, sampleStates)
    const fromC = this.charts.get(fromChart)!
    const toC = this.charts.get(toChart)!
    const actions = [...this.problem.actions].sort(compareStrings)
    const group = this.problem.symmetryGroup

    // Build canonical section sigma_to : Z_to -> S (first lexicographic ground rep)
    const sectionRep = new Map<string, S>()
    const sortedStates = [...sampleStates].sort((a, b) =>
      compareStrings(this.problem.keyOf(a), this.problem.keyOf(b)),
    )
    for (const s of sortedStates) {
      const tCode = toC.project(s).code
      if (!sectionRep.has(tCode)) {
        sectionRep.set(tCode, s)
      }
    }

    const actionSet = new Set<A>(actions)
    const isValidAligningSymmetry = (
      g: SymmetryGroupElement<S, A>,
      s: S,
      rep: S,
    ): boolean => {
      const sKey = this.problem.keyOf(s)
      const repKey = this.problem.keyOf(rep)
      if (this.problem.keyOf(g.applyState(s)) !== repKey) {
        return false
      }
      const mappedActions = new Set<A>()
      for (const act of actions) {
        const imgAct = g.applyAction(act)
        if (!actionSet.has(imgAct) || mappedActions.has(imgAct)) {
          return false
        }
        mappedActions.add(imgAct)
      }
      if (mappedActions.size !== actions.length) {
        return false
      }
      const gInv = this.symmetryById.get(g.inverseId)
      if (gInv === undefined) {
        return false
      }
      for (const act of actions) {
        if (
          gInv.applyAction(g.applyAction(act)) !== act ||
          g.applyAction(gInv.applyAction(act)) !== act
        ) {
          return false
        }
      }
      if (this.problem.keyOf(gInv.applyState(rep)) !== sKey) {
        return false
      }
      return true
    }

    let forwardDefinedCount = 0n
    let backwardDefinedCount = 0n
    let sectionRetractionExactCount = 0n
    let transitionCommutativityChecked = 0n
    let transitionCommutativityViolations = 0n
    let goalFiberInvarianceViolations = 0n

    for (const s of sampleStates) {
      const fCode = fromC.project(s).code
      const tCode = toC.project(s).code
      const mapped = forward.translate(fCode)
      if (mapped !== null && mapped === tCode) {
        forwardDefinedCount += 1n
      }
      const back = backward.translate(tCode)
      if (back !== null && back === fCode) {
        backwardDefinedCount += 1n
      }

      const rep = sectionRep.get(tCode)
      let stateSound = rep !== undefined && toC.project(rep).code === tCode
      if (rep !== undefined) {
        // 1. Verify goal fiber invariance
        if (this.problem.isGoal(rep) !== this.problem.isGoal(s)) {
          goalFiberInvarianceViolations += 1n
          stateSound = false
        }

        // 2. Verify transition commutativity across every action
        let aligningElem: SymmetryGroupElement<S, A> | null = null
        let symmetryAlignmentMissing = false
        if (toChart === 'symmetry_orbit' && group !== undefined && group.length > 0) {
          for (const g of group) {
            if (isValidAligningSymmetry(g, s, rep)) {
              aligningElem = g
              break
            }
          }
          if (aligningElem === null) {
            symmetryAlignmentMissing = true
          }
        }

        for (const act of actions) {
          transitionCommutativityChecked += 1n
          if (symmetryAlignmentMissing) {
            transitionCommutativityViolations += 1n
            stateSound = false
            continue
          }
          const repAct = aligningElem !== null ? aligningElem.applyAction(act) : act
          const nextS = this.problem.step(s, act)
          const nextRep = this.problem.step(rep, repAct)
          if ((nextS === null) !== (nextRep === null)) {
            transitionCommutativityViolations += 1n
            stateSound = false
          } else if (nextS !== null && nextRep !== null) {
            if (toC.project(nextS).code !== toC.project(nextRep).code) {
              transitionCommutativityViolations += 1n
              stateSound = false
            }
          }
        }
      }

      if (stateSound) {
        sectionRetractionExactCount += 1n
      }
    }

    // Deterministic train/holdout split check on forward morphism out-of-sample soundness
    const testedCount = BigInt(sampleStates.length)
    let holdoutDefinedCount = 0n
    let holdoutMismatchCount = 0n
    let trainForwardFiberCollisions = 0n
    const holdoutStates: S[] = []

    const checkRepCommutativity = (s: S, rep: S): boolean => {
      if (this.problem.isGoal(rep) !== this.problem.isGoal(s)) {
        return false
      }
      let aligningElem: SymmetryGroupElement<S, A> | null = null
      if (toChart === 'symmetry_orbit' && group !== undefined && group.length > 0) {
        for (const g of group) {
          if (isValidAligningSymmetry(g, s, rep)) {
            aligningElem = g
            break
          }
        }
        if (aligningElem === null) {
          return false
        }
      }
      for (const act of actions) {
        const repAct = aligningElem !== null ? aligningElem.applyAction(act) : act
        const nextS = this.problem.step(s, act)
        const nextRep = this.problem.step(rep, repAct)
        if ((nextS === null) !== (nextRep === null)) {
          return false
        }
        if (nextS !== null && nextRep !== null) {
          if (toC.project(nextS).code !== toC.project(nextRep).code) {
            return false
          }
        }
      }
      return true
    }

    if (sortedStates.length >= 2) {
      const fromFibers = new Map<string, S[]>()
      const toFibers = new Map<string, S[]>()
      for (const s of sortedStates) {
        const fCode = fromC.project(s).code
        let fArr = fromFibers.get(fCode)
        if (fArr === undefined) {
          fArr = []
          fromFibers.set(fCode, fArr)
        }
        fArr.push(s)

        const tCode = toC.project(s).code
        let tArr = toFibers.get(tCode)
        if (tArr === undefined) {
          tArr = []
          toFibers.set(tCode, tArr)
        }
        tArr.push(s)
      }

      let fromHasMultiFibers = false
      for (const arr of fromFibers.values()) {
        if (arr.length >= 2) {
          fromHasMultiFibers = true
          break
        }
      }
      let toHasMultiFibers = false
      for (const arr of toFibers.values()) {
        if (arr.length >= 2) {
          toHasMultiFibers = true
          break
        }
      }

      const trainStates: S[] = []
      if (fromHasMultiFibers) {
        for (const fKey of [...fromFibers.keys()].sort(compareStrings)) {
          const arr = fromFibers.get(fKey)!
          for (let i = 0; i < arr.length; i += 1) {
            if (i % 2 === 0) {
              trainStates.push(arr[i]!)
            } else {
              holdoutStates.push(arr[i]!)
            }
          }
        }
      } else if (toHasMultiFibers) {
        for (const tKey of [...toFibers.keys()].sort(compareStrings)) {
          const arr = toFibers.get(tKey)!
          for (let i = 0; i < arr.length; i += 1) {
            if (i % 2 === 0) {
              trainStates.push(arr[i]!)
            } else {
              holdoutStates.push(arr[i]!)
            }
          }
        }
      } else {
        for (let i = 0; i < sortedStates.length; i += 1) {
          if (i % 2 === 0) {
            trainStates.push(sortedStates[i]!)
          } else {
            holdoutStates.push(sortedStates[i]!)
          }
        }
      }

      const trainForward = this.buildChartMorphism(fromChart, toChart, trainStates)
      trainForwardFiberCollisions = trainForward.fiberCollisionCount

      const trainToRep = new Map<string, S>()
      for (const ts of trainStates) {
        const tCode = toC.project(ts).code
        if (!trainToRep.has(tCode)) {
          trainToRep.set(tCode, ts)
        }
      }

      const isPureSampleBijection =
        !fromHasMultiFibers &&
        !toHasMultiFibers &&
        forward.isTotalOnSample &&
        forward.isInvertibleOnSample &&
        backward.isInvertibleOnSample &&
        forwardDefinedCount === testedCount &&
        backwardDefinedCount === testedCount &&
        forward.fiberCollisionCount === 0n

      for (const hs of holdoutStates) {
        const fCode = fromC.project(hs).code
        const tCode = toC.project(hs).code
        const pred = fromChart === toChart ? fCode : trainForward.translate(fCode)
        if (pred !== null) {
          holdoutDefinedCount += 1n
          const rep = sectionRep.get(tCode)
          if (
            pred !== tCode ||
            (fromChart === toChart &&
              toChart === 'symmetry_orbit' &&
              (rep === undefined || !checkRepCommutativity(hs, rep)))
          ) {
            holdoutMismatchCount += 1n
          }
        } else if (
          !fromHasMultiFibers &&
          toHasMultiFibers &&
          forward.fiberCollisionCount === 0n &&
          trainForward.fiberCollisionCount === 0n
        ) {
          const tRep = trainToRep.get(tCode)
          if (tRep !== undefined) {
            holdoutDefinedCount += 1n
            if (!checkRepCommutativity(hs, tRep)) {
              holdoutMismatchCount += 1n
            }
          }
        } else if (isPureSampleBijection && trainForward.fiberCollisionCount === 0n) {
          const fwd = forward.translate(fCode)
          const bwd = backward.translate(tCode)
          const rep = sectionRep.get(tCode)
          if (fwd !== null && bwd !== null) {
            holdoutDefinedCount += 1n
            if (fwd !== tCode || bwd !== fCode || rep === undefined || !checkRepCommutativity(hs, rep)) {
              holdoutMismatchCount += 1n
            }
          }
        }
      }
    }

    const holdoutForwardAccuracyExact =
      testedCount > 0n &&
      forward.fiberCollisionCount === 0n &&
      trainForwardFiberCollisions === 0n &&
      !(holdoutStates.length > 0 && holdoutDefinedCount === 0n) &&
      holdoutMismatchCount === 0n

    const isSoundSectionRetraction =
      testedCount > 0n &&
      forward.isTotalOnSample &&
      forwardDefinedCount === testedCount &&
      forward.fiberCollisionCount === 0n &&
      holdoutForwardAccuracyExact &&
      sectionRetractionExactCount === testedCount &&
      transitionCommutativityViolations === 0n &&
      goalFiberInvarianceViolations === 0n

    return Object.freeze({
      fromChart,
      toChart,
      testedStateCount: testedCount,
      forwardDefinedCount,
      backwardDefinedCount,
      sectionRetractionExactCount,
      isSoundSectionRetraction,
      isExactBijectionOnSample:
        testedCount > 0n &&
        forward.isInvertibleOnSample &&
        backward.isInvertibleOnSample &&
        forwardDefinedCount === testedCount &&
        backwardDefinedCount === testedCount,
      forwardFiberCollisions: forward.fiberCollisionCount,
      transitionCommutativityChecked,
      transitionCommutativityViolations,
      goalFiberInvarianceViolations,
      holdoutDefinedCount,
      holdoutMismatchCount,
      holdoutForwardAccuracyExact,
    })
  }

  private verifyPlanOnGround(plan: readonly A[]): { readonly valid: boolean; readonly verifyCost: bigint } {
    let cur = this.problem.initialState
    let cost = 1n
    for (const act of plan) {
      const next = this.problem.step(cur, act)
      cost += 1n
      if (next === null) {
        return { valid: false, verifyCost: cost }
      }
      cur = next
    }
    const reachedGoal = this.problem.isGoal(cur)
    cost += 1n
    return { valid: reachedGoal, verifyCost: cost }
  }

  evaluateChart(
    chartId: AtlasChartId,
    maxExpansions: bigint = 2048n,
  ): AtlasChartCostBreakdown<A> {
    if (chartId === 'symmetry_orbit') {
      return this.solveInSymmetryOrbitChart(maxExpansions)
    }
    if (chartId === 'algebraic_rewrite') {
      return this.solveInAlgebraicRewriteChart(maxExpansions)
    }
    return this.solveInProjectionBfsChart(chartId, maxExpansions)
  }

  private solveInProjectionBfsChart(
    chartId: 'grid_factored' | 'relational_graph',
    maxExpansions: bigint,
  ): AtlasChartCostBreakdown<A> {
    const chart = this.charts.get(chartId)!
    const actions = [...this.problem.actions].sort(compareStrings)
    const projCache = new Map<string, string>()

    const projectCached = (s: S): { readonly code: string; readonly cost: bigint } => {
      const gk = this.problem.keyOf(s)
      const cached = projCache.get(gk)
      if (cached !== undefined) {
        return { code: cached, cost: 1n }
      }
      const res = chart.project(s)
      projCache.set(gk, res.code)
      return { code: res.code, cost: res.translateCost }
    }

    let translateCost = 0n
    let solveCost = 0n
    let statesExpanded = 0n

    const startProj = projectCached(this.problem.initialState)
    translateCost += startProj.cost

    if (this.problem.isGoal(this.problem.initialState)) {
      const ver = this.verifyPlanOnGround([])
      return Object.freeze({
        chartId,
        solved: ver.valid,
        verifiedOnGround: ver.valid,
        stalled: false,
        provedUnreachable: false,
        translateCost,
        solveCost: 1n,
        liftCost: 0n,
        verifyCost: ver.verifyCost,
        totalCost: translateCost + 1n + ver.verifyCost,
        statesExpanded: 0n,
        plan: Object.freeze([]),
        notes: 'initial_state_is_goal',
      })
    }

    interface Node {
      readonly state: S
      readonly code: string
      readonly parentIdx: number
      readonly actionFromParent: A | null
    }

    // For `grid_factored`, deduplicate injectively by `problem.keyOf` so exhaustive
    // traversal is a ground-verified unreachability proof even if coordinates omit state.
    const startKey =
      chartId === 'grid_factored' ? this.problem.keyOf(this.problem.initialState) : startProj.code
    const visited = new Set<string>([startKey])

    // For `relational_graph` with explicit relations, guard 1-WL buckets with exact
    // multigraph isomorphism so distinct non-isomorphic ground states are never discarded.
    const visitedRelBuckets = new Map<string, (readonly RelationalEdge[])[]>()
    if (chartId === 'relational_graph') {
      const initRels = this.problem.describeState(this.problem.initialState).relations
      if (initRels !== undefined) {
        visitedRelBuckets.set(startProj.code, [initRels])
      }
    }

    const queue: Node[] = [
      {
        state: this.problem.initialState,
        code: startKey,
        parentIdx: -1,
        actionFromParent: null,
      },
    ]
    let head = 0

    const reconstructAndVerify = (
      parentIdx: number,
      finalAction: A,
    ): AtlasChartCostBreakdown<A> => {
      const revPlan: A[] = [finalAction]
      let liftCost = 1n
      let trace = parentIdx
      while (trace > 0) {
        const node = queue[trace]!
        if (node.actionFromParent !== null) {
          revPlan.push(node.actionFromParent)
          liftCost += 1n
        }
        trace = node.parentIdx
      }
      revPlan.reverse()
      const ver = this.verifyPlanOnGround(revPlan)
      return Object.freeze({
        chartId,
        solved: ver.valid,
        verifiedOnGround: ver.valid,
        stalled: false,
        provedUnreachable: false,
        translateCost,
        solveCost,
        liftCost,
        verifyCost: ver.verifyCost,
        totalCost: translateCost + solveCost + liftCost + ver.verifyCost,
        statesExpanded,
        plan: Object.freeze(revPlan),
        notes: ver.valid
          ? 'solved_and_verified_on_ground'
          : 'projection_lifted_plan_failed_ground_verification',
      })
    }

    while (head < queue.length) {
      if (statesExpanded >= maxExpansions) {
        return Object.freeze({
          chartId,
          solved: false,
          verifiedOnGround: false,
          stalled: true,
          provedUnreachable: false,
          translateCost,
          solveCost,
          liftCost: 0n,
          verifyCost: 0n,
          totalCost: translateCost + solveCost,
          statesExpanded,
          plan: Object.freeze([]),
          notes: 'hit_expansion_stall_limit',
        })
      }

      const curIdx = head
      const cur = queue[curIdx]!
      head += 1
      statesExpanded += 1n

      for (const act of actions) {
        solveCost += 1n
        const nextState = this.problem.step(cur.state, act)
        if (nextState === null) {
          continue
        }

        // Check ground goal BEFORE projection-fiber deduplication so goals inside
        // already-visited projection fibers are never dropped!
        if (this.problem.isGoal(nextState)) {
          return reconstructAndVerify(curIdx, act)
        }

        const nextProj = projectCached(nextState)
        translateCost += nextProj.cost

        if (chartId === 'grid_factored') {
          const gk = this.problem.keyOf(nextState)
          if (visited.has(gk)) {
            continue
          }
          visited.add(gk)
          queue.push({
            state: nextState,
            code: gk,
            parentIdx: curIdx,
            actionFromParent: act,
          })
        } else {
          const nextRels = this.problem.describeState(nextState).relations
          if (nextRels !== undefined) {
            let bucket = visitedRelBuckets.get(nextProj.code)
            if (bucket !== undefined) {
              let isoFound = false
              for (const prevRels of bucket) {
                if (areRelationalGraphsIsomorphic(prevRels, nextRels)) {
                  isoFound = true
                  break
                }
              }
              if (isoFound) {
                continue
              }
              bucket.push(nextRels)
            } else {
              visitedRelBuckets.set(nextProj.code, [nextRels])
            }
          } else {
            if (visited.has(nextProj.code)) {
              continue
            }
            visited.add(nextProj.code)
          }

          queue.push({
            state: nextState,
            code: nextProj.code,
            parentIdx: curIdx,
            actionFromParent: act,
          })
        }
      }
    }

    const isGroundVerifiedExhaustion = chartId === 'grid_factored'
    const verifyCost = isGroundVerifiedExhaustion ? 1n : 0n
    return Object.freeze({
      chartId,
      solved: false,
      verifiedOnGround: isGroundVerifiedExhaustion,
      stalled: false,
      provedUnreachable: isGroundVerifiedExhaustion,
      translateCost,
      solveCost,
      liftCost: 0n,
      verifyCost,
      totalCost: translateCost + solveCost + verifyCost,
      statesExpanded,
      plan: Object.freeze([]),
      notes: isGroundVerifiedExhaustion
        ? 'exhausted_injective_ground_state_space_unreachable'
        : 'exhausted_reachable_projection_without_goal',
    })
  }

  /**
   * Solves strictly inside the symmetry-orbit quotient G / Aut(G) and lifts the orbit
   * path back to the ground starting state via exact non-abelian group conjugation:
   *   a_ground_t = (g_init^{-1} o g_0^{-1} o ... o g_{t-1}^{-1})(a_t)
   * then certifies every step on the ground problem!
   * Certifies unreachability ONLY after verifying full group equivariance and goal
   * invariance across every reachable orbit representative.
   */
  private solveInSymmetryOrbitChart(maxExpansions: bigint): AtlasChartCostBreakdown<A> {
    const group = this.problem.symmetryGroup
    if (group === undefined || group.length === 0) {
      return Object.freeze({
        chartId: 'symmetry_orbit',
        solved: false,
        verifiedOnGround: false,
        stalled: false,
        provedUnreachable: false,
        translateCost: 1n,
        solveCost: 0n,
        liftCost: 0n,
        verifyCost: 0n,
        totalCost: 1n,
        statesExpanded: 0n,
        plan: Object.freeze([]),
        notes: 'no_symmetry_group_provided',
      })
    }

    const actions = [...this.problem.actions].sort(compareStrings)
    const localOrbitCache = new Map<
      string,
      {
        readonly canonicalKey: string
        readonly canonicalState: S
        readonly toCanon: SymmetryGroupElement<S, A>
      }
    >()
    let translateCost = 0n
    let solveCost = 0n
    let statesExpanded = 0n
    let goalInvarianceViolated = false

    const checkOrbitGoalInvariance = (repState: S): boolean => {
      const baseGoal = this.problem.isGoal(repState)
      for (const g of group) {
        const gs = g.applyState(repState)
        if (this.problem.isGoal(gs) !== baseGoal) {
          goalInvarianceViolated = true
          return false
        }
      }
      return true
    }

    const initOrb = this.canonicalizeOrbit(this.problem.initialState, localOrbitCache)
    translateCost += initOrb.workUnits

    if (this.problem.isGoal(this.problem.initialState)) {
      const ver = this.verifyPlanOnGround([])
      return Object.freeze({
        chartId: 'symmetry_orbit',
        solved: ver.valid,
        verifiedOnGround: ver.valid,
        stalled: false,
        provedUnreachable: false,
        translateCost,
        solveCost: 1n,
        liftCost: 0n,
        verifyCost: ver.verifyCost,
        totalCost: translateCost + 1n + ver.verifyCost,
        statesExpanded: 0n,
        plan: Object.freeze([]),
        notes: 'initial_state_is_goal',
      })
    }
    checkOrbitGoalInvariance(initOrb.canonicalState)

    interface OrbitNode {
      readonly canonicalState: S
      readonly canonicalKey: string
      readonly parentIdx: number
      readonly actionAtParent: A | null
      /** Group element g_t such that g_t(step(z_parent, actionAtParent)) = z_this. */
      readonly stepToCanon: SymmetryGroupElement<S, A> | null
    }

    const visited = new Set<string>([initOrb.canonicalKey])
    const queue: OrbitNode[] = [
      {
        canonicalState: initOrb.canonicalState,
        canonicalKey: initOrb.canonicalKey,
        parentIdx: -1,
        actionAtParent: null,
        stepToCanon: initOrb.toCanon,
      },
    ]
    let head = 0

    const liftAndVerifyChain = (
      parentIdx: number,
      actionAtParent: A,
      stepToCanon: SymmetryGroupElement<S, A> | null,
      canonicalState: S,
      canonicalKey: string,
    ): { readonly valid: boolean; readonly plan: readonly A[]; readonly liftCost: bigint; readonly verifyCost: bigint } => {
      const chain: OrbitNode[] = [
        {
          canonicalState,
          canonicalKey,
          parentIdx,
          actionAtParent,
          stepToCanon,
        },
      ]
      let trace = parentIdx
      while (trace >= 0) {
        chain.push(queue[trace]!)
        trace = queue[trace]!.parentIdx
      }
      chain.reverse()

      const liftedPlan: A[] = []
      const invStack: SymmetryGroupElement<S, A>[] = []
      let liftCost = 0n

      const initG = chain[0]?.stepToCanon
      if (initG !== null && initG !== undefined) {
        const initInv = this.symmetryById.get(initG.inverseId)
        if (initInv !== undefined) {
          invStack.push(initInv)
        }
      }

      for (let i = 1; i < chain.length; i += 1) {
        const node = chain[i]!
        let conjugatedAction = node.actionAtParent!
        for (let k = invStack.length - 1; k >= 0; k -= 1) {
          conjugatedAction = invStack[k]!.applyAction(conjugatedAction)
          liftCost += 1n
        }
        liftedPlan.push(conjugatedAction)

        if (node.stepToCanon !== null) {
          const stepInv = this.symmetryById.get(node.stepToCanon.inverseId)
          if (stepInv !== undefined) {
            invStack.push(stepInv)
          }
        }
      }

      const ver = this.verifyPlanOnGround(liftedPlan)
      return {
        valid: ver.valid,
        plan: Object.freeze(liftedPlan),
        liftCost,
        verifyCost: ver.verifyCost,
      }
    }

    while (head < queue.length) {
      if (statesExpanded >= maxExpansions) {
        return Object.freeze({
          chartId: 'symmetry_orbit',
          solved: false,
          verifiedOnGround: false,
          stalled: true,
          provedUnreachable: false,
          translateCost,
          solveCost,
          liftCost: 0n,
          verifyCost: 0n,
          totalCost: translateCost + solveCost,
          statesExpanded,
          plan: Object.freeze([]),
          notes: 'orbit_chart_hit_stall_limit',
        })
      }

      const curIdx = head
      const cur = queue[curIdx]!
      head += 1
      statesExpanded += 1n

      for (const act of actions) {
        solveCost += 1n
        const rawNext = this.problem.step(cur.canonicalState, act)
        if (rawNext === null) {
          continue
        }
        const nextOrb = this.canonicalizeOrbit(rawNext, localOrbitCache)
        translateCost += nextOrb.workUnits

        const rawIsGoal = this.problem.isGoal(rawNext)
        const canonIsGoal = this.problem.isGoal(nextOrb.canonicalState)
        if (rawIsGoal !== canonIsGoal) {
          goalInvarianceViolated = true
        }
        if (canonIsGoal || rawIsGoal) {
          const lifted = liftAndVerifyChain(
            curIdx,
            act,
            nextOrb.toCanon,
            nextOrb.canonicalState,
            nextOrb.canonicalKey,
          )
          if (lifted.valid) {
            return Object.freeze({
              chartId: 'symmetry_orbit',
              solved: true,
              verifiedOnGround: true,
              stalled: false,
              provedUnreachable: false,
              translateCost,
              solveCost,
              liftCost: lifted.liftCost,
              verifyCost: lifted.verifyCost,
              totalCost: translateCost + solveCost + lifted.liftCost + lifted.verifyCost,
              statesExpanded,
              plan: lifted.plan,
              notes: 'orbit_quotient_solved_and_group_lifted_verified',
            })
          }
          goalInvarianceViolated = true
        }

        if (visited.has(nextOrb.canonicalKey)) {
          continue
        }
        visited.add(nextOrb.canonicalKey)
        checkOrbitGoalInvariance(nextOrb.canonicalState)
        queue.push({
          canonicalState: nextOrb.canonicalState,
          canonicalKey: nextOrb.canonicalKey,
          parentIdx: curIdx,
          actionAtParent: act,
          stepToCanon: nextOrb.toCanon,
        })
      }
    }

    // Before certifying unreachability in symmetry_orbit, verify COMPLETE finite group-action
    // axioms: action bijectivity, left/right inverses on actions and orbit states, full group
    // composition closure, initial-state orbit membership, goal invariance, and exact
    // transition equivariance + visited-orbit closure across every explored orbit state!
    let equivarianceSound =
      !goalInvarianceViolated && group.length > 0 && this.symmetryById.size === group.length
    let verifyCost = 0n

    const encodeLenPrefixed = (parts: readonly string[]): string =>
      parts.map(p => `${p.length}:${p}`).join('|')

    if (equivarianceSound) {
      const actionSet = new Set<A>(actions)
      const invElemByGroupIdx: SymmetryGroupElement<S, A>[] = []

      // 1. Verify action bijectivity onto `actions` and exact left/right action inverses
      for (const g of group) {
        const mappedActions = new Set<A>()
        for (const act of actions) {
          verifyCost += 1n
          const imgAct = g.applyAction(act)
          if (!actionSet.has(imgAct) || mappedActions.has(imgAct)) {
            equivarianceSound = false
            break
          }
          mappedActions.add(imgAct)
        }
        if (!equivarianceSound || mappedActions.size !== actions.length) {
          equivarianceSound = false
          break
        }

        const gInv = this.symmetryById.get(g.inverseId)
        if (gInv === undefined) {
          equivarianceSound = false
          break
        }
        for (const act of actions) {
          verifyCost += 1n
          if (
            gInv.applyAction(g.applyAction(act)) !== act ||
            g.applyAction(gInv.applyAction(act)) !== act
          ) {
            equivarianceSound = false
            break
          }
        }
        if (!equivarianceSound) {
          break
        }
        invElemByGroupIdx.push(gInv)
      }

      // 2. Collect full explored union of orbits U = { g(z) | z in queue, g in group }
      //    and verify initialState in G . queue[0], z in G . z, !isGoal(gz), and state inverses
      const orbitStateByKey = new Map<string, S>()
      const orbitRepByKey = new Map<
        string,
        {
          readonly rep: S
          readonly repKey: string
          readonly fromRepElem: SymmetryGroupElement<S, A>
          readonly fromRepInv: SymmetryGroupElement<S, A>
        }
      >()

      if (equivarianceSound) {
        const initStateKey = this.problem.keyOf(this.problem.initialState)
        const firstRep = queue[0]!.canonicalState
        let initInFirstOrbit = false
        for (const g of group) {
          verifyCost += 1n
          if (this.problem.keyOf(g.applyState(firstRep)) === initStateKey) {
            initInFirstOrbit = true
            break
          }
        }
        if (!initInFirstOrbit) {
          equivarianceSound = false
        }
      }

      if (equivarianceSound) {
        for (const node of queue) {
          const z = node.canonicalState
          const zKey = this.problem.keyOf(z)
          let zInOwnOrbit = false
          for (let gi = 0; gi < group.length; gi += 1) {
            const g = group[gi]!
            const gInv = invElemByGroupIdx[gi]!
            verifyCost += 1n
            const gz = g.applyState(z)
            const gzKey = this.problem.keyOf(gz)
            if (gzKey === zKey) {
              zInOwnOrbit = true
            }
            if (this.problem.isGoal(gz)) {
              equivarianceSound = false
              break
            }
            if (
              this.problem.keyOf(gInv.applyState(gz)) !== zKey ||
              this.problem.keyOf(g.applyState(gInv.applyState(z))) !== zKey
            ) {
              equivarianceSound = false
              break
            }
            if (!orbitStateByKey.has(gzKey)) {
              orbitStateByKey.set(gzKey, gz)
              orbitRepByKey.set(gzKey, {
                rep: z,
                repKey: zKey,
                fromRepElem: g,
                fromRepInv: gInv,
              })
            }
          }
          if (!zInOwnOrbit) {
            equivarianceSound = false
          }
          if (!equivarianceSound) {
            break
          }
        }
      }

      // 3. Verify state inverses, U-closure under G, and full group composition closure on
      //    both actions and every s in U (exists g3 in G with g3 = g1 o g2)
      const sortedOrbitKeys = [...orbitStateByKey.keys()].sort(compareStrings)
      if (equivarianceSound) {
        const groupFullSigs = new Set<string>()
        for (let gi = 0; gi < group.length; gi += 1) {
          const g = group[gi]!
          const gInv = invElemByGroupIdx[gi]!
          const actParts: string[] = []
          for (const act of actions) {
            actParts.push(g.applyAction(act))
          }
          const stateParts: string[] = []
          for (const sKey of sortedOrbitKeys) {
            verifyCost += 1n
            const s = orbitStateByKey.get(sKey)!
            const gs = g.applyState(s)
            const gsKey = this.problem.keyOf(gs)
            if (!orbitStateByKey.has(gsKey)) {
              equivarianceSound = false
              break
            }
            if (
              this.problem.keyOf(gInv.applyState(gs)) !== sKey ||
              this.problem.keyOf(g.applyState(gInv.applyState(s))) !== sKey
            ) {
              equivarianceSound = false
              break
            }
            stateParts.push(gsKey)
          }
          if (!equivarianceSound) {
            break
          }
          groupFullSigs.add(`${encodeLenPrefixed(actParts)}#${encodeLenPrefixed(stateParts)}`)
        }

        if (equivarianceSound) {
          for (const g1 of group) {
            for (const g2 of group) {
              const compActParts: string[] = []
              for (const act of actions) {
                verifyCost += 1n
                compActParts.push(g1.applyAction(g2.applyAction(act)))
              }
              const compStateParts: string[] = []
              for (const sKey of sortedOrbitKeys) {
                verifyCost += 1n
                const s = orbitStateByKey.get(sKey)!
                compStateParts.push(this.problem.keyOf(g1.applyState(g2.applyState(s))))
              }
              const compSig = `${encodeLenPrefixed(compActParts)}#${encodeLenPrefixed(compStateParts)}`
              if (!groupFullSigs.has(compSig)) {
                equivarianceSound = false
                break
              }
            }
            if (!equivarianceSound) {
              break
            }
          }
        }
      }

      // 4. Verify goal invariance and exact transition equivariance + visited-orbit closure
      //    across EVERY state s in orbitStates and EVERY action act in actions
      if (equivarianceSound) {
        for (const sKey of sortedOrbitKeys) {
          const s = orbitStateByKey.get(sKey)!
          const repInfo = orbitRepByKey.get(sKey)!
          const canonS = this.canonicalizeOrbit(s, localOrbitCache)
          verifyCost += 1n
          if (
            !visited.has(canonS.canonicalKey) ||
            this.problem.isGoal(s) ||
            this.problem.isGoal(s) !== this.problem.isGoal(canonS.canonicalState)
          ) {
            equivarianceSound = false
            break
          }

          for (const act of actions) {
            verifyCost += 1n
            const nextS = this.problem.step(s, act)
            const repAct = repInfo.fromRepInv.applyAction(act)
            const nextRep = this.problem.step(repInfo.rep, repAct)
            if ((nextS === null) !== (nextRep === null)) {
              equivarianceSound = false
              break
            }
            if (nextS !== null && nextRep !== null) {
              const nextSKey = this.problem.keyOf(nextS)
              const equivariantImgKey = this.problem.keyOf(repInfo.fromRepElem.applyState(nextRep))
              if (
                nextSKey !== equivariantImgKey ||
                !orbitStateByKey.has(nextSKey) ||
                this.problem.isGoal(nextS)
              ) {
                equivarianceSound = false
                break
              }
              const nextOrb = this.canonicalizeOrbit(nextS, localOrbitCache)
              if (!visited.has(nextOrb.canonicalKey)) {
                equivarianceSound = false
                break
              }
            }
          }
          if (!equivarianceSound) {
            break
          }
        }
      }
    }

    return Object.freeze({
      chartId: 'symmetry_orbit',
      solved: false,
      verifiedOnGround: equivarianceSound,
      stalled: false,
      provedUnreachable: equivarianceSound,
      translateCost,
      solveCost,
      liftCost: 0n,
      verifyCost,
      totalCost: translateCost + solveCost + verifyCost,
      statesExpanded,
      plan: Object.freeze([]),
      notes: equivarianceSound
        ? 'orbit_quotient_equivariance_verified_goal_unreachable'
        : 'symmetry_group_not_goal_invariant_or_equivariant',
    })
  }

  /**
   * Solves or certifies unreachability in the `algebraic_rewrite` chart via:
   *   1. Certified white-box declarative transition conservation proofs (registered via
   *      `createWhiteBoxAffineAtlasProblem` in `WHITE_BOX_AFFINE_SPEC_REGISTRY`), solving
   *      the exact `Z` and `GF(p)` nullspaces directly over the complete white-box rule deltas.
   *   2. Ground-exhausted homomorphism-certified algebraic quotient verification (opaque
   *      external `algebraicTransition` / `algebraicGoalCheck` oracles NEVER get unreachability
   *      certificates unless ground BFS genuinely exhausts the entire reachable ground space!).
   *   3. Ground BFS with exact exhaustion (`gHead >= groundQueue.length && statesExpanded <= maxExpansions`).
   *      Sampled conservation laws over opaque black-box `step(s, a)` closures are strictly
   *      advisory (`provedUnreachable: false, verifiedOnGround: false`).
   */
  private solveInAlgebraicRewriteChart(maxExpansions: bigint): AtlasChartCostBreakdown<A> {
    const actions = [...this.problem.actions].sort(compareStrings)
    const initDesc = this.problem.describeState(this.problem.initialState)
    const initNf = initDesc.algebraicNormalForm ?? defaultAlgebraicNormalForm(initDesc.coordinates)
    let translateCost = maxBigInt(1n, BigInt(initNf.length))
    let solveCost = 0n
    let statesExpanded = 0n

    const normalFormOf = (s: S): readonly bigint[] => {
      const d = this.problem.describeState(s)
      return d.algebraicNormalForm ?? defaultAlgebraicNormalForm(d.coordinates)
    }

    // 1. Certified white-box declarative transition conservation check (100% sound on any space size)
    const whiteBoxCert = WHITE_BOX_AFFINE_SPEC_REGISTRY.get(this.problem)
    if (whiteBoxCert !== undefined) {
      if (this.problem.isGoal(this.problem.initialState)) {
        const ver = this.verifyPlanOnGround([])
        return Object.freeze({
          chartId: 'algebraic_rewrite',
          solved: ver.valid,
          verifiedOnGround: ver.valid,
          stalled: false,
          provedUnreachable: false,
          translateCost,
          solveCost: 1n,
          liftCost: 0n,
          verifyCost: ver.verifyCost,
          totalCost: translateCost + 1n + ver.verifyCost,
          statesExpanded: 0n,
          plan: Object.freeze([]),
          notes: 'initial_state_is_goal',
        })
      }

      if (maxExpansions <= 0n) {
        return Object.freeze({
          chartId: 'algebraic_rewrite',
          solved: false,
          verifiedOnGround: false,
          stalled: true,
          provedUnreachable: false,
          translateCost,
          solveCost: 0n,
          liftCost: 0n,
          verifyCost: 0n,
          totalCost: translateCost,
          statesExpanded: 0n,
          plan: Object.freeze([]),
          notes: 'algebraic_chart_hit_stall_limit',
        })
      }

      if (whiteBoxCert.goalValues.length === 0) {
        return Object.freeze({
          chartId: 'algebraic_rewrite',
          solved: false,
          verifiedOnGround: true,
          stalled: false,
          provedUnreachable: true,
          translateCost,
          solveCost: 1n,
          liftCost: 0n,
          verifyCost: 1n,
          totalCost: translateCost + 2n,
          statesExpanded: 1n,
          plan: Object.freeze([]),
          notes: 'whitebox_empty_goal_set_unreachable',
        })
      }

      const ruleDeltas = whiteBoxCert.rules.map(r => r.delta)
      const wbDim = whiteBoxCert.dim
      solveCost += BigInt(ruleDeltas.length)

      const wbCandidates: SynthesizedConservationInvariant[] = []
      for (const w of computeIntegerNullspaceBasis(ruleDeltas, wbDim)) {
        wbCandidates.push({
          weights: w,
          modulus: 0n,
          initResidue: dotBigInt(w, whiteBoxCert.initialValues),
        })
      }
      const wbModuli: readonly bigint[] = [2n, 3n, 5n, 7n, 11n, 13n]
      for (const p of wbModuli) {
        for (const w of computeModularNullspaceBasis(ruleDeltas, wbDim, p)) {
          wbCandidates.push({
            weights: w,
            modulus: p,
            initResidue: modPos(dotBigInt(w, whiteBoxCert.initialValues), p),
          })
        }
      }

      let wbVerifyCost = 0n
      for (const inv of wbCandidates) {
        let allRulesPreserve = true
        for (const r of whiteBoxCert.rules) {
          wbVerifyCost += 1n
          const deltaRes =
            inv.modulus === 0n
              ? dotBigInt(inv.weights, r.delta)
              : modPos(dotBigInt(inv.weights, r.delta), inv.modulus)
          if (deltaRes !== 0n) {
            allRulesPreserve = false
            break
          }
        }
        if (!allRulesPreserve) {
          continue
        }

        let separatesAllGoals = true
        for (const gv of whiteBoxCert.goalValues) {
          wbVerifyCost += 1n
          if (evalConservationInvariant(inv, gv) === inv.initResidue) {
            separatesAllGoals = false
            break
          }
        }
        if (separatesAllGoals) {
          const note =
            inv.modulus === 0n
              ? `whitebox_linear_conservation_invariant_w=[${encodeBigIntTuple(inv.weights)}]`
              : `whitebox_modular_conservation_invariant_mod_${inv.modulus.toString()}_w=[${encodeBigIntTuple(inv.weights)}]`
          return Object.freeze({
            chartId: 'algebraic_rewrite',
            solved: false,
            verifiedOnGround: true,
            stalled: false,
            provedUnreachable: true,
            translateCost,
            solveCost,
            liftCost: 0n,
            verifyCost: wbVerifyCost,
            totalCost: translateCost + solveCost + wbVerifyCost,
            statesExpanded: 1n,
            plan: Object.freeze([]),
            notes: note,
          })
        }
      }
    }

    if (this.problem.algebraicTransition !== undefined && this.problem.algebraicGoalCheck !== undefined) {
      const algStep = this.problem.algebraicTransition
      const algGoal = this.problem.algebraicGoalCheck

      if (algGoal(initNf) || this.problem.isGoal(this.problem.initialState)) {
        const ver = this.verifyPlanOnGround([])
        if (ver.valid) {
          return Object.freeze({
            chartId: 'algebraic_rewrite',
            solved: true,
            verifiedOnGround: true,
            stalled: false,
            provedUnreachable: false,
            translateCost,
            solveCost: 1n,
            liftCost: 0n,
            verifyCost: ver.verifyCost,
            totalCost: translateCost + 1n + ver.verifyCost,
            statesExpanded: 0n,
            plan: Object.freeze([]),
            notes: 'algebraic_normal_form_initial_goal',
          })
        }
      }

      interface AlgNode {
        readonly nf: readonly bigint[]
        readonly key: string
        readonly parentIdx: number
        readonly actionFromParent: A | null
      }

      const startKey = encodeBigIntTuple(initNf)
      const visited = new Set<string>([startKey])
      const queue: AlgNode[] = [{ nf: initNf, key: startKey, parentIdx: -1, actionFromParent: null }]
      let head = 0

      while (head < queue.length) {
        if (statesExpanded >= maxExpansions) {
          return Object.freeze({
            chartId: 'algebraic_rewrite',
            solved: false,
            verifiedOnGround: false,
            stalled: true,
            provedUnreachable: false,
            translateCost,
            solveCost,
            liftCost: 0n,
            verifyCost: 0n,
            totalCost: translateCost + solveCost,
            statesExpanded,
            plan: Object.freeze([]),
            notes: 'algebraic_chart_hit_stall_limit',
          })
        }

        const curIdx = head
        const cur = queue[curIdx]!
        head += 1
        statesExpanded += 1n

        for (const act of actions) {
          solveCost += 1n
          const nextNf = algStep(cur.nf, act)
          if (nextNf === null) {
            continue
          }
          translateCost += maxBigInt(1n, BigInt(nextNf.length))
          const nk = encodeBigIntTuple(nextNf)
          if (visited.has(nk)) {
            continue
          }
          visited.add(nk)
          const nextIdx = queue.length
          queue.push({ nf: nextNf, key: nk, parentIdx: curIdx, actionFromParent: act })

          if (algGoal(nextNf)) {
            const revPlan: A[] = []
            let trace = nextIdx
            let liftCost = 0n
            while (trace > 0) {
              const node = queue[trace]!
              if (node.actionFromParent !== null) {
                revPlan.push(node.actionFromParent)
                liftCost += 1n
              }
              trace = node.parentIdx
            }
            revPlan.reverse()
            const ver = this.verifyPlanOnGround(revPlan)
            if (ver.valid) {
              return Object.freeze({
                chartId: 'algebraic_rewrite',
                solved: true,
                verifiedOnGround: true,
                stalled: false,
                provedUnreachable: false,
                translateCost,
                solveCost,
                liftCost,
                verifyCost: ver.verifyCost,
                totalCost: translateCost + solveCost + liftCost + ver.verifyCost,
                statesExpanded,
                plan: Object.freeze(revPlan),
                notes: 'algebraic_normal_form_solved_and_verified',
              })
            }
          }
        }
      }

      // Ground-checked homomorphism certificate: verify phi(step(s, a)) === algStep(phi(s), a),
      // isGoal(s) => algGoal(phi(s)), AND genuine ground BFS exhaustion (gHead >= gQueue.length)
      // before certifying unreachability on an opaque black-box oracle!
      const probeLimit = maxExpansions > 0n ? minBigInt(maxExpansions, 24n) : 0n
      const gVisited = new Set<string>([this.problem.keyOf(this.problem.initialState)])
      const gQueue: S[] = [this.problem.initialState]
      let gHead = 0
      let gExpanded = 0n
      let verifyCost = 0n
      let homomorphismValid = true
      let groundGoalFound = false

      while (gHead < gQueue.length && gExpanded < probeLimit && homomorphismValid) {
        const s = gQueue[gHead]!
        gHead += 1
        gExpanded += 1n
        const phiS = normalFormOf(s)

        verifyCost += 1n
        if (this.problem.isGoal(s)) {
          groundGoalFound = true
          if (!algGoal(phiS)) {
            homomorphismValid = false
            break
          }
        }

        for (const act of actions) {
          verifyCost += 1n
          const nextS = this.problem.step(s, act)
          if (nextS === null) {
            continue
          }
          const phiNext = normalFormOf(nextS)
          const algNext = algStep(phiS, act)
          if (algNext === null || compareBigIntArrays(phiNext, algNext) !== 0) {
            homomorphismValid = false
            break
          }
          verifyCost += 1n
          if (this.problem.isGoal(nextS)) {
            groundGoalFound = true
            if (!algGoal(phiNext)) {
              homomorphismValid = false
              break
            }
          }
          const nk = this.problem.keyOf(nextS)
          if (!gVisited.has(nk)) {
            gVisited.add(nk)
            gQueue.push(nextS)
          }
        }
      }

      if (!homomorphismValid || verifyCost === 0n) {
        return Object.freeze({
          chartId: 'algebraic_rewrite',
          solved: false,
          verifiedOnGround: false,
          stalled: false,
          provedUnreachable: false,
          translateCost,
          solveCost,
          liftCost: 0n,
          verifyCost,
          totalCost: translateCost + solveCost + verifyCost,
          statesExpanded,
          plan: Object.freeze([]),
          notes: 'algebraic_oracle_failed_ground_homomorphism_check',
        })
      }

      const groundExhausted = gHead >= gQueue.length && gExpanded > 0n && !groundGoalFound
      if (!groundExhausted) {
        return Object.freeze({
          chartId: 'algebraic_rewrite',
          solved: false,
          verifiedOnGround: false,
          stalled: false,
          provedUnreachable: false,
          translateCost,
          solveCost,
          liftCost: 0n,
          verifyCost,
          totalCost: translateCost + solveCost + verifyCost,
          statesExpanded,
          plan: Object.freeze([]),
          notes: 'algebraic_oracle_unverified_blackbox_unexhausted',
        })
      }

      return Object.freeze({
        chartId: 'algebraic_rewrite',
        solved: false,
        verifiedOnGround: true,
        stalled: false,
        provedUnreachable: true,
        translateCost,
        solveCost,
        liftCost: 0n,
        verifyCost,
        totalCost: translateCost + solveCost + verifyCost,
        statesExpanded,
        plan: Object.freeze([]),
        notes: 'algebraic_homomorphism_verified_unreachability',
      })
    }

    // No external algebraic oracle (and not certified unreachable via white-box rules):
    // check initial state, then run bounded ground BFS before any advisory invariant probe.
    if (this.problem.isGoal(this.problem.initialState)) {
      const ver = this.verifyPlanOnGround([])
      return Object.freeze({
        chartId: 'algebraic_rewrite',
        solved: ver.valid,
        verifiedOnGround: ver.valid,
        stalled: false,
        provedUnreachable: false,
        translateCost,
        solveCost: 1n,
        liftCost: 0n,
        verifyCost: ver.verifyCost,
        totalCost: translateCost + 1n + ver.verifyCost,
        statesExpanded: 0n,
        plan: Object.freeze([]),
        notes: 'initial_state_is_goal',
      })
    }

    interface GroundNode {
      readonly state: S
      readonly coords: readonly bigint[]
      readonly parentIdx: number
      readonly actionFromParent: A | null
    }

    const initCoords = initDesc.coordinates
    const dim = initCoords.length
    const synthProbeCap = minBigInt(maxExpansions, 8n)
    const groundVisited = new Set<string>([this.problem.keyOf(this.problem.initialState)])
    const groundQueue: GroundNode[] = [
      { state: this.problem.initialState, coords: initCoords, parentIdx: -1, actionFromParent: null },
    ]
    let gHead = 0

    const observedDeltaByKey = new Map<string, readonly bigint[]>()
    const firedActions = new Set<A>()
    const sampledEdges: { readonly fromCoords: readonly bigint[]; readonly toCoords: readonly bigint[] }[] = []
    let uniformDimension = dim > 0

    const reconstructGroundPlan = (parentIdx: number, finalAct: A): AtlasChartCostBreakdown<A> => {
      const revPlan: A[] = [finalAct]
      let liftCost = 1n
      let trace = parentIdx
      while (trace > 0) {
        const node = groundQueue[trace]!
        if (node.actionFromParent !== null) {
          revPlan.push(node.actionFromParent)
          liftCost += 1n
        }
        trace = node.parentIdx
      }
      revPlan.reverse()
      const ver = this.verifyPlanOnGround(revPlan)
      return Object.freeze({
        chartId: 'algebraic_rewrite',
        solved: ver.valid,
        verifiedOnGround: ver.valid,
        stalled: false,
        provedUnreachable: false,
        translateCost,
        solveCost,
        liftCost,
        verifyCost: ver.verifyCost,
        totalCost: translateCost + solveCost + liftCost + ver.verifyCost,
        statesExpanded,
        plan: Object.freeze(revPlan),
        notes: ver.valid
          ? 'algebraic_projection_solved_and_verified'
          : 'algebraic_projection_failed_ground_verification',
      })
    }

    while (gHead < groundQueue.length && statesExpanded < synthProbeCap) {
      const curIdx = gHead
      const cur = groundQueue[curIdx]!
      gHead += 1
      statesExpanded += 1n

      for (const act of actions) {
        solveCost += 1n
        const nextState = this.problem.step(cur.state, act)
        if (nextState === null) {
          continue
        }
        if (this.problem.isGoal(nextState)) {
          return reconstructGroundPlan(curIdx, act)
        }
        const nextCoords = this.problem.describeState(nextState).coordinates
        translateCost += maxBigInt(1n, BigInt(nextCoords.length))
        firedActions.add(act)
        if (nextCoords.length !== dim) {
          uniformDimension = false
        } else if (uniformDimension) {
          const delta: bigint[] = []
          for (let i = 0; i < dim; i += 1) {
            delta.push((nextCoords[i] ?? 0n) - (cur.coords[i] ?? 0n))
          }
          const dKey = encodeBigIntTuple(delta)
          if (!observedDeltaByKey.has(dKey)) {
            observedDeltaByKey.set(dKey, Object.freeze(delta))
          }
          sampledEdges.push({ fromCoords: cur.coords, toCoords: nextCoords })
        }

        const nk = this.problem.keyOf(nextState)
        if (!groundVisited.has(nk)) {
          groundVisited.add(nk)
          groundQueue.push({
            state: nextState,
            coords: nextCoords,
            parentIdx: curIdx,
            actionFromParent: act,
          })
        }
      }
    }

    // If bounded ground BFS already exhausted the entire reachable space, unreachability is exact!
    if (gHead >= groundQueue.length && statesExpanded <= maxExpansions) {
      return Object.freeze({
        chartId: 'algebraic_rewrite',
        solved: false,
        verifiedOnGround: true,
        stalled: false,
        provedUnreachable: true,
        translateCost,
        solveCost,
        liftCost: 0n,
        verifyCost: 1n,
        totalCost: translateCost + solveCost + 1n,
        statesExpanded,
        plan: Object.freeze([]),
        notes: 'exhausted_ground_reachable_space_unreachable',
      })
    }

    // Opaque black-box empirical conservation probe: strictly ADVISORY when space is not exhausted!
    // NEVER returns provedUnreachable: true or verifiedOnGround: true on an unexhausted black-box closure.
    const declaredGoals = this.problem.goalStates
    if (
      whiteBoxCert === undefined &&
      uniformDimension &&
      dim > 0 &&
      declaredGoals !== undefined &&
      declaredGoals.length > 0 &&
      firedActions.size === actions.length &&
      observedDeltaByKey.size > 0
    ) {
      let verifyCost = 0n
      let goalsValid = true
      const goalCoordsList: (readonly bigint[])[] = []
      const goalDeltas: (readonly bigint[])[] = []

      for (const g of declaredGoals) {
        verifyCost += 1n
        if (!this.problem.isGoal(g)) {
          goalsValid = false
          break
        }
        const gCoords = this.problem.describeState(g).coordinates
        if (gCoords.length !== dim) {
          goalsValid = false
          break
        }
        goalCoordsList.push(gCoords)
        for (const act of actions) {
          verifyCost += 1n
          const gNext = this.problem.step(g, act)
          if (gNext === null) {
            continue
          }
          const gNextCoords = this.problem.describeState(gNext).coordinates
          if (gNextCoords.length !== dim) {
            goalsValid = false
            break
          }
          const delta: bigint[] = []
          for (let i = 0; i < dim; i += 1) {
            delta.push((gNextCoords[i] ?? 0n) - (gCoords[i] ?? 0n))
          }
          const dKey = encodeBigIntTuple(delta)
          if (!observedDeltaByKey.has(dKey)) {
            observedDeltaByKey.set(dKey, Object.freeze(delta))
          }
          goalDeltas.push(Object.freeze(delta))
        }
        if (!goalsValid) {
          break
        }
      }

      if (goalsValid) {
        const allDeltas = [...observedDeltaByKey.values()]
        const candidates: SynthesizedConservationInvariant[] = []

        for (const w of computeIntegerNullspaceBasis(allDeltas, dim)) {
          candidates.push({
            weights: w,
            modulus: 0n,
            initResidue: dotBigInt(w, initCoords),
          })
        }

        const moduli: readonly bigint[] = [2n, 3n, 5n, 7n, 11n]
        for (const p of moduli) {
          for (const w of computeModularNullspaceBasis(allDeltas, dim, p)) {
            candidates.push({
              weights: w,
              modulus: p,
              initResidue: modPos(dotBigInt(w, initCoords), p),
            })
          }
        }

        for (const inv of candidates) {
          let separatesAllGoals = true
          for (const gc of goalCoordsList) {
            if (evalConservationInvariant(inv, gc) === inv.initResidue) {
              separatesAllGoals = false
              break
            }
          }
          if (!separatesAllGoals) {
            continue
          }

          let preservedEverywhere = true
          for (const edge of sampledEdges) {
            verifyCost += 1n
            if (
              evalConservationInvariant(inv, edge.toCoords) !==
              evalConservationInvariant(inv, edge.fromCoords)
            ) {
              preservedEverywhere = false
              break
            }
          }
          if (preservedEverywhere) {
            for (const gd of goalDeltas) {
              verifyCost += 1n
              const deltaResidue =
                inv.modulus === 0n
                  ? dotBigInt(inv.weights, gd)
                  : modPos(dotBigInt(inv.weights, gd), inv.modulus)
              if (deltaResidue !== 0n) {
                preservedEverywhere = false
                break
              }
            }
          }

          if (preservedEverywhere) {
            return Object.freeze({
              chartId: 'algebraic_rewrite',
              solved: false,
              verifiedOnGround: false,
              stalled: statesExpanded >= maxExpansions,
              provedUnreachable: false,
              translateCost,
              solveCost,
              liftCost: 0n,
              verifyCost,
              totalCost: translateCost + solveCost + verifyCost,
              statesExpanded,
              plan: Object.freeze([]),
              notes: 'advisory_sampled_invariant_unverified_blackbox',
            })
          }
        }
      }
    }

    // Fallback: continue normal-form-deduplicated ground projection BFS within remaining maxExpansions
    const algChart = this.charts.get('algebraic_rewrite')!
    const visitedProj = new Set<string>()
    for (let i = 0; i < gHead; i += 1) {
      visitedProj.add(algChart.project(groundQueue[i]!.state).code)
    }

    while (gHead < groundQueue.length && statesExpanded < maxExpansions) {
      const curIdx = gHead
      const cur = groundQueue[curIdx]!
      gHead += 1
      statesExpanded += 1n

      for (const act of actions) {
        solveCost += 1n
        const nextState = this.problem.step(cur.state, act)
        if (nextState === null) {
          continue
        }
        // Check isGoal BEFORE projection-fiber deduplication
        if (this.problem.isGoal(nextState)) {
          return reconstructGroundPlan(curIdx, act)
        }
        const proj = algChart.project(nextState)
        translateCost += proj.translateCost
        if (visitedProj.has(proj.code)) {
          continue
        }
        visitedProj.add(proj.code)
        groundQueue.push({
          state: nextState,
          coords: this.problem.describeState(nextState).coordinates,
          parentIdx: curIdx,
          actionFromParent: act,
        })
      }
    }

    return Object.freeze({
      chartId: 'algebraic_rewrite',
      solved: false,
      verifiedOnGround: false,
      stalled: gHead < groundQueue.length && statesExpanded >= maxExpansions,
      provedUnreachable: false,
      translateCost,
      solveCost,
      liftCost: 0n,
      verifyCost: 0n,
      totalCost: translateCost + solveCost,
      statesExpanded,
      plan: Object.freeze([]),
      notes: 'algebraic_projection_did_not_reach_goal',
    })
  }

  private pickBestCertifiedChart(
    charts: readonly AtlasChartCostBreakdown<A>[],
  ): AtlasChartCostBreakdown<A> | null {
    // Conflict fail-closed rule: a ground-verified solution ALWAYS strictly dominates
    // any unreachability claim (an unreachable claim can NEVER override a real verified plan).
    const verifiedSolutions = charts.filter(c => c.solved && c.verifiedOnGround)
    const pool =
      verifiedSolutions.length > 0
        ? [...verifiedSolutions]
        : charts.filter(c => c.provedUnreachable && c.verifiedOnGround)

    pool.sort((a, b) => {
      if (a.totalCost !== b.totalCost) {
        return a.totalCost < b.totalCost ? -1 : 1
      }
      if (a.plan.length !== b.plan.length) {
        return a.plan.length < b.plan.length ? -1 : 1
      }
      return compareStrings(a.chartId, b.chartId)
    })

    return pool[0] ?? null
  }

  /**
   * Evaluates all four discrete charts and selects the exact argmin of
   *   C_total(q, P) = C_translate(q, P) + C_solve(q, P) + C_lift(q, P) + C_verify(q, P)
   * among charts that produced a ground-certified solution (or ground-verified
   * unreachability certificate if no chart found a verified plan).
   */
  selectOptimalChart(maxExpansions: bigint = 2048n): AtlasChartSelectionReport<A> {
    const allCharts: AtlasChartCostBreakdown<A>[] = []
    for (const cid of ATLAS_CHART_ORDER) {
      allCharts.push(this.evaluateChart(cid, maxExpansions))
    }

    const winner = this.pickBestCertifiedChart(allCharts)
    return Object.freeze({
      problemId: this.problem.id,
      optimalChart: winner?.chartId ?? null,
      bestBreakdown: winner,
      allCharts: Object.freeze(allCharts),
    })
  }

  /**
   * Adaptive stall-triggered chart switching under ONE shared hard expansion cap `maxExpansions`:
   * Starts in `initialChart` (default `grid_factored`) under `stallExpansionLimit`.
   * Whenever the active chart stalls (or fails to certify), allocates the remaining expansion
   * budget cleanly across structurally applicable charts (100% label-blind), guaranteeing
   * `totalStatesExpanded <= maxExpansions` across all charts tried!
   */
  solveWithAdaptiveAtlas(options: AtlasSolveOptions = {}): AdaptiveAtlasSolveReport<A> {
    const initialChart = options.initialChart ?? 'grid_factored'
    const maxExpansions = maxBigInt(0n, options.maxExpansions ?? 1024n)
    const effectiveStallLimit =
      options.stallExpansionLimit !== undefined
        ? minBigInt(maxBigInt(0n, options.stallExpansionLimit), maxExpansions)
        : maxExpansions <= 4n
          ? maxExpansions
          : maxBigInt(1n, minBigInt(48n, maxExpansions / 4n))

    const initialAttempt = this.evaluateChart(initialChart, effectiveStallLimit)
    let cumulativeExpanded = initialAttempt.statesExpanded

    if (
      (initialAttempt.solved && initialAttempt.verifiedOnGround) ||
      (initialAttempt.provedUnreachable && initialAttempt.verifiedOnGround)
    ) {
      return Object.freeze({
        problemId: this.problem.id,
        initialChart,
        switchTriggered: false,
        selectedChart: initialChart,
        initialAttempt,
        winningAttempt: initialAttempt,
        evaluatedAlternatives: Object.freeze([]),
        totalStatesExpanded: cumulativeExpanded,
        verifiedOnGround: initialAttempt.verifiedOnGround,
        provedUnreachable: initialAttempt.provedUnreachable,
        plan: initialAttempt.plan,
      })
    }

    // Label-blind structural applicability filter (inspecting only AtlasProblemSpec capabilities)
    const initDesc = this.problem.describeState(this.problem.initialState)
    const hasSymmetry = (this.problem.symmetryGroup?.length ?? 0) > 1
    const hasRelations = initDesc.relations !== undefined && initDesc.relations.length > 0
    const hasAlgebraicStructure =
      WHITE_BOX_AFFINE_SPEC_REGISTRY.has(this.problem) ||
      (this.problem.algebraicTransition !== undefined && this.problem.algebraicGoalCheck !== undefined) ||
      initDesc.algebraicNormalForm !== undefined ||
      (this.problem.goalStates !== undefined && this.problem.goalStates.length > 0)

    const applicableAlts: AtlasChartId[] = []
    for (const cid of ATLAS_CHART_ORDER) {
      if (cid === initialChart) {
        continue
      }
      if (cid === 'symmetry_orbit' && hasSymmetry) {
        applicableAlts.push(cid)
      } else if (cid === 'relational_graph' && (hasRelations || initialChart !== 'grid_factored')) {
        applicableAlts.push(cid)
      } else if (cid === 'algebraic_rewrite' && hasAlgebraicStructure) {
        applicableAlts.push(cid)
      } else if (cid === 'grid_factored') {
        applicableAlts.push(cid)
      }
    }

    // Fallback when no specialized structural chart was signaled: slice remaining budget
    // across remaining capable charts (never wasting slices on an empty symmetry_orbit).
    if (applicableAlts.length === 0) {
      for (const cid of ATLAS_CHART_ORDER) {
        if (cid === initialChart) {
          continue
        }
        if (cid === 'symmetry_orbit' && !hasSymmetry) {
          continue
        }
        applicableAlts.push(cid)
      }
    }

    // Shared hard cumulative expansion cap with carry-forward of unused slices
    const alternatives: AtlasChartCostBreakdown<A>[] = []
    for (let i = 0; i < applicableAlts.length; i += 1) {
      const remainingBudget =
        maxExpansions > cumulativeExpanded ? maxExpansions - cumulativeExpanded : 0n
      if (remainingBudget <= 0n) {
        break
      }
      const cid = applicableAlts[i]!
      const chartsLeft = BigInt(applicableAlts.length - i)
      const slice =
        chartsLeft === 1n ? remainingBudget : maxBigInt(1n, remainingBudget / chartsLeft)
      const attempt = this.evaluateChart(cid, slice)
      alternatives.push(attempt)
      cumulativeExpanded += attempt.statesExpanded

      if (attempt.solved && attempt.verifiedOnGround) {
        // Ground-verified solution found within shared budget: stop immediately!
        break
      }
    }

    let certifiedWinner = this.pickBestCertifiedChart(alternatives)
    if (
      certifiedWinner === null &&
      maxExpansions > cumulativeExpanded &&
      !alternatives.some(a => a.chartId === 'grid_factored' && !a.stalled)
    ) {
      const remainingBudget = maxExpansions - cumulativeExpanded
      const groundFallback = this.evaluateChart('grid_factored', remainingBudget)
      alternatives.push(groundFallback)
      cumulativeExpanded += groundFallback.statesExpanded
      certifiedWinner = this.pickBestCertifiedChart(alternatives)
    }

    const winning = certifiedWinner ?? initialAttempt
    return Object.freeze({
      problemId: this.problem.id,
      initialChart,
      switchTriggered: true,
      selectedChart: winning.chartId,
      initialAttempt,
      winningAttempt: winning,
      evaluatedAlternatives: Object.freeze(alternatives),
      totalStatesExpanded: cumulativeExpanded,
      verifiedOnGround: winning.verifiedOnGround,
      provedUnreachable: winning.provedUnreachable,
      plan: winning.plan,
    })
  }
}

export function selectOptimalChart<S, A extends string = string>(
  problem: AtlasProblemSpec<S, A>,
  maxExpansions: bigint = 2048n,
): AtlasChartSelectionReport<A> {
  return new RepresentationalAtlas(problem).selectOptimalChart(maxExpansions)
}

// ----------------------------------------------------------------------------
// 3b. Cross-Domain Structural Analogy Discovery & Zero-Re-Search Policy Transfer
// ----------------------------------------------------------------------------

export interface AtlasDomainTransition<A extends string = string> {
  readonly from: string
  readonly action: A
  readonly to: string
}

export interface AtlasDomainGraph<A extends string = string> {
  readonly id: string
  readonly states: readonly string[]
  readonly actions: readonly A[]
  readonly startState: string
  readonly goalStates: readonly string[]
  readonly transitions: readonly AtlasDomainTransition<A>[]
}

export interface AtlasAnalogyResult<A2 extends string = string> {
  readonly found: boolean
  readonly sourceDomainId: string
  readonly targetDomainId: string
  readonly stateMorphism: ReadonlyMap<string, string>
  readonly actionMorphism: ReadonlyMap<string, A2>
  readonly isomorphismVerified: boolean
  readonly transferredPlan: readonly A2[]
  readonly transferredPlanVerifiedOnTarget: boolean
  readonly targetReSearchExpansions: bigint
  readonly morphismSearchNodes: bigint
}

/**
 * Discovers an exact bijective structure-preserving morphism (phi, psi) between two
 * distinct domain chart graphs (ignoring all state and action names!) and transfers
 * a solved policy from Domain A to unseen Domain B with ZERO re-search expansions.
 */
export function discoverAtlasAnalogy<A1 extends string = string, A2 extends string = string>(
  domainA: AtlasDomainGraph<A1>,
  domainB: AtlasDomainGraph<A2>,
  sourcePlan: readonly A1[],
): AtlasAnalogyResult<A2> {
  const statesA = [...new Set(domainA.states)].sort(compareStrings)
  const statesB = [...new Set(domainB.states)].sort(compareStrings)
  const actionsA = [...new Set(domainA.actions)].sort(compareStrings)
  const actionsB = [...new Set(domainB.actions)].sort(compareStrings)

  const emptyResult = (nodes: bigint): AtlasAnalogyResult<A2> =>
    Object.freeze({
      found: false,
      sourceDomainId: domainA.id,
      targetDomainId: domainB.id,
      stateMorphism: new Map<string, string>(),
      actionMorphism: new Map<string, A2>(),
      isomorphismVerified: false,
      transferredPlan: Object.freeze([]),
      transferredPlanVerifiedOnTarget: false,
      targetReSearchExpansions: 0n,
      morphismSearchNodes: nodes,
    })

  const goalSetA = new Set(domainA.goalStates)
  const goalSetB = new Set(domainB.goalStates)

  if (
    statesA.length !== statesB.length ||
    actionsA.length !== actionsB.length ||
    goalSetA.size !== goalSetB.size ||
    domainA.transitions.length !== domainB.transitions.length
  ) {
    return emptyResult(1n)
  }

  // Build deterministic transition & exact per-(src, act, dst) edge-multiplicity tables
  const buildAdj = <Act extends string>(
    states: readonly string[],
    transitions: readonly AtlasDomainTransition<Act>[],
  ): {
    readonly trans: Map<string, Map<Act, string[]>>
    readonly edgeMult: Map<string, Map<Act, Map<string, number>>>
    readonly outDeg: Map<string, number>
    readonly inDeg: Map<string, number>
    readonly actEdgeCount: Map<Act, number>
    readonly actSelfLoopCount: Map<Act, number>
  } => {
    const trans = new Map<string, Map<Act, string[]>>()
    const edgeMult = new Map<string, Map<Act, Map<string, number>>>()
    const outDeg = new Map<string, number>()
    const inDeg = new Map<string, number>()
    const actEdgeCount = new Map<Act, number>()
    const actSelfLoopCount = new Map<Act, number>()

    for (const s of states) {
      trans.set(s, new Map<Act, string[]>())
      edgeMult.set(s, new Map<Act, Map<string, number>>())
      outDeg.set(s, 0)
      inDeg.set(s, 0)
    }
    for (const tr of transitions) {
      const m = trans.get(tr.from)
      if (m !== undefined) {
        let arr = m.get(tr.action)
        if (arr === undefined) {
          arr = []
          m.set(tr.action, arr)
        }
        arr.push(tr.to)
      }
      const em = edgeMult.get(tr.from)
      if (em !== undefined) {
        let dstCounts = em.get(tr.action)
        if (dstCounts === undefined) {
          dstCounts = new Map<string, number>()
          em.set(tr.action, dstCounts)
        }
        dstCounts.set(tr.to, (dstCounts.get(tr.to) ?? 0) + 1)
      }
      outDeg.set(tr.from, (outDeg.get(tr.from) ?? 0) + 1)
      inDeg.set(tr.to, (inDeg.get(tr.to) ?? 0) + 1)
      actEdgeCount.set(tr.action, (actEdgeCount.get(tr.action) ?? 0) + 1)
      if (tr.from === tr.to) {
        actSelfLoopCount.set(tr.action, (actSelfLoopCount.get(tr.action) ?? 0) + 1)
      }
    }
    for (const m of trans.values()) {
      for (const arr of m.values()) {
        arr.sort(compareStrings)
      }
    }
    return { trans, edgeMult, outDeg, inDeg, actEdgeCount, actSelfLoopCount }
  }

  const adjA = buildAdj(statesA, domainA.transitions)
  const adjB = buildAdj(statesB, domainB.transitions)

  // Verify start-state structural invariant compatibility
  if (
    goalSetA.has(domainA.startState) !== goalSetB.has(domainB.startState) ||
    adjA.outDeg.get(domainA.startState) !== adjB.outDeg.get(domainB.startState) ||
    adjA.inDeg.get(domainA.startState) !== adjB.inDeg.get(domainB.startState)
  ) {
    return emptyResult(1n)
  }

  let searchNodes = 0n
  const actMap = new Map<A1, A2>()
  const usedActB = new Set<A2>()
  const stateMap = new Map<string, string>()
  const invStateMap = new Map<string, string>()

  // State ordering: startState first, then remaining states by descending degree for fast pruning
  const orderedStatesA = [
    domainA.startState,
    ...statesA
      .filter(s => s !== domainA.startState)
      .sort((u, v) => {
        const du = (adjA.outDeg.get(u) ?? 0) + (adjA.inDeg.get(u) ?? 0)
        const dv = (adjA.outDeg.get(v) ?? 0) + (adjA.inDeg.get(v) ?? 0)
        if (du !== dv) {
          return dv < du ? -1 : 1
        }
        return compareStrings(u, v)
      }),
  ]

  const multHistMatches = (
    mA: ReadonlyMap<string, number> | undefined,
    mB: ReadonlyMap<string, number> | undefined,
  ): boolean => {
    const sizeA = mA?.size ?? 0
    const sizeB = mB?.size ?? 0
    if (sizeA !== sizeB) {
      return false
    }
    if (sizeA === 0) {
      return true
    }
    const valsA = [...mA!.values()].sort((x, y) => (x < y ? -1 : x > y ? 1 : 0))
    const valsB = [...mB!.values()].sort((x, y) => (x < y ? -1 : x > y ? 1 : 0))
    for (let i = 0; i < valsA.length; i += 1) {
      if (valsA[i] !== valsB[i]) {
        return false
      }
    }
    return true
  }

  const isStateAssignmentConsistent = (uA: string, uB: string): boolean => {
    const outMultA = adjA.edgeMult.get(uA)
    const outMultB = adjB.edgeMult.get(uB)
    if (outMultA === undefined || outMultB === undefined) {
      return false
    }
    // Check exact outgoing edge multiplicities from uA and uB across every action
    for (const actA of actionsA) {
      const actB = actMap.get(actA)
      if (actB === undefined) {
        return false
      }
      const mA = outMultA.get(actA)
      const mB = outMultB.get(actB)
      if (!multHistMatches(mA, mB)) {
        return false
      }
      if (mA !== undefined) {
        for (const [dstA, countA] of mA.entries()) {
          const mappedDst = stateMap.get(dstA)
          if (mappedDst !== undefined && (mB?.get(mappedDst) ?? 0) !== countA) {
            return false
          }
        }
      }
      if (mB !== undefined) {
        for (const [dstB, countB] of mB.entries()) {
          const origDstA = invStateMap.get(dstB)
          if (origDstA !== undefined && (mA?.get(origDstA) ?? 0) !== countB) {
            return false
          }
        }
      }
    }
    // Check exact incoming edge multiplicities from all already-mapped vertices to (uA, uB)
    for (const [prevA, prevB] of stateMap.entries()) {
      const pMultA = adjA.edgeMult.get(prevA)
      const pMultB = adjB.edgeMult.get(prevB)
      if (pMultA === undefined || pMultB === undefined) {
        continue
      }
      for (const actA of actionsA) {
        const actB = actMap.get(actA)
        if (actB === undefined) {
          return false
        }
        const countA = pMultA.get(actA)?.get(uA) ?? 0
        const countB = pMultB.get(actB)?.get(uB) ?? 0
        if (countA !== countB) {
          return false
        }
      }
    }
    return true
  }

  const searchStates = (idx: number): boolean => {
    searchNodes += 1n
    if (idx === orderedStatesA.length) {
      return true
    }
    const uA = orderedStatesA[idx]!
    const candidatesB = idx === 0 ? [domainB.startState] : statesB

    for (const uB of candidatesB) {
      if (invStateMap.has(uB)) {
        continue
      }
      if (goalSetA.has(uA) !== goalSetB.has(uB)) {
        continue
      }
      if (
        adjA.outDeg.get(uA) !== adjB.outDeg.get(uB) ||
        adjA.inDeg.get(uA) !== adjB.inDeg.get(uB)
      ) {
        continue
      }
      stateMap.set(uA, uB)
      invStateMap.set(uB, uA)
      if (isStateAssignmentConsistent(uA, uB) && searchStates(idx + 1)) {
        return true
      }
      stateMap.delete(uA)
      invStateMap.delete(uB)
    }
    return false
  }

  const searchActions = (idx: number): boolean => {
    searchNodes += 1n
    if (idx === actionsA.length) {
      return searchStates(0)
    }
    const actA = actionsA[idx]!
    const eCountA = adjA.actEdgeCount.get(actA) ?? 0
    const sCountA = adjA.actSelfLoopCount.get(actA) ?? 0

    for (const actB of actionsB) {
      if (usedActB.has(actB)) {
        continue
      }
      if (
        (adjB.actEdgeCount.get(actB) ?? 0) !== eCountA ||
        (adjB.actSelfLoopCount.get(actB) ?? 0) !== sCountA
      ) {
        continue
      }
      actMap.set(actA, actB)
      usedActB.add(actB)
      if (searchActions(idx + 1)) {
        return true
      }
      actMap.delete(actA)
      usedActB.delete(actB)
    }
    return false
  }

  const found = searchActions(0)
  if (!found) {
    return emptyResult(searchNodes)
  }

  // Independently verify exact multigraph isomorphism across every state, action, and edge multiplicity
  let isoValid =
    stateMap.size === statesA.length &&
    invStateMap.size === statesB.length &&
    actMap.size === actionsA.length &&
    usedActB.size === actionsB.length &&
    stateMap.get(domainA.startState) === domainB.startState

  if (isoValid) {
    for (const sA of statesA) {
      const sB = stateMap.get(sA)
      if (sB === undefined || goalSetA.has(sA) !== goalSetB.has(sB)) {
        isoValid = false
        break
      }
    }
  }
  if (isoValid) {
    const mappedEdgeCounts = new Map<string, number>()
    for (const tr of domainA.transitions) {
      const fB = stateMap.get(tr.from)
      const aB = actMap.get(tr.action)
      const tB = stateMap.get(tr.to)
      if (fB === undefined || aB === undefined || tB === undefined) {
        isoValid = false
        break
      }
      const key = `${fB}\u001f${aB}\u001f${tB}`
      mappedEdgeCounts.set(key, (mappedEdgeCounts.get(key) ?? 0) + 1)
    }
    if (isoValid) {
      const targetEdgeCounts = new Map<string, number>()
      for (const tr of domainB.transitions) {
        const key = `${tr.from}\u001f${tr.action}\u001f${tr.to}`
        targetEdgeCounts.set(key, (targetEdgeCounts.get(key) ?? 0) + 1)
      }
      if (mappedEdgeCounts.size !== targetEdgeCounts.size) {
        isoValid = false
      } else {
        for (const [k, cnt] of mappedEdgeCounts.entries()) {
          if (targetEdgeCounts.get(k) !== cnt) {
            isoValid = false
            break
          }
        }
      }
    }
  }

  // Zero-re-search policy transfer via discovered action morphism psi
  const transferredPlan: A2[] = []
  let transferValid = isoValid
  for (const actA of sourcePlan) {
    const actB = actMap.get(actA)
    if (actB === undefined) {
      transferValid = false
      break
    }
    transferredPlan.push(actB)
  }

  // Certify transferred plan directly on unseen target Domain B
  if (transferValid) {
    let curB = domainB.startState
    for (const actB of transferredPlan) {
      const nexts = adjB.trans.get(curB)?.get(actB) ?? []
      if (nexts.length !== 1) {
        transferValid = false
        break
      }
      curB = nexts[0]!
    }
    if (!goalSetB.has(curB)) {
      transferValid = false
    }
  }

  return Object.freeze({
    found: true,
    sourceDomainId: domainA.id,
    targetDomainId: domainB.id,
    stateMorphism: new Map(stateMap),
    actionMorphism: new Map<string, A2>(actMap),
    isomorphismVerified: isoValid,
    transferredPlan: Object.freeze(transferredPlan),
    transferredPlanVerifiedOnTarget: transferValid,
    targetReSearchExpansions: 0n,
    morphismSearchNodes: searchNodes,
  })
}

// ----------------------------------------------------------------------------
// 3c. Built-In Concrete Atlas Benchmark Problems
// ----------------------------------------------------------------------------

export interface SymmetricRingState {
  readonly posA: number
  readonly posB: number
  readonly unlocked: number
}

export type SymmetricRingAction = 'cw_a' | 'ccw_a' | 'cw_both' | 'ccw_both' | 'toggle'

/**
 * Cyclic C_N symmetry puzzle on a ring of size N (default N = 12, 288 ground states):
 * `grid_factored` expands all N rotated copies separately and stalls under tight budgets,
 * whereas `symmetry_orbit` collapses the entire space by factor N (24 orbit states) and
 * lifts the verified plan cleanly back to ground.
 */
export function createSymmetricRingPuzzleProblem(
  ringSize: number = 12,
): AtlasProblemSpec<SymmetricRingState, SymmetricRingAction> {
  if (ringSize < 4 || ringSize % 2 !== 0) {
    throw new Error(`ringSize must be an even integer >= 4, received ${ringSize}`)
  }
  const half = ringSize >> 1
  const mod = (x: number): number => ((x % ringSize) + ringSize) % ringSize

  const symmetryGroup: SymmetryGroupElement<SymmetricRingState, SymmetricRingAction>[] = []
  for (let shift = 0; shift < ringSize; shift += 1) {
    const invShift = mod(-shift)
    symmetryGroup.push(
      Object.freeze({
        id: `rot_${shift}`,
        inverseId: `rot_${invShift}`,
        applyState: (s: SymmetricRingState): SymmetricRingState =>
          Object.freeze({
            posA: mod(s.posA + shift),
            posB: mod(s.posB + shift),
            unlocked: s.unlocked,
          }),
        applyAction: (a: SymmetricRingAction): SymmetricRingAction => a,
      }),
    )
  }

  return Object.freeze({
    id: `symmetric_ring_C${ringSize}`,
    initialState: Object.freeze({ posA: 3, posB: 4, unlocked: 0 }),
    actions: Object.freeze(['cw_a', 'ccw_a', 'cw_both', 'ccw_both', 'toggle'] as const),
    keyOf: (s: SymmetricRingState): string => `${s.posA},${s.posB},${s.unlocked}`,
    step: (s: SymmetricRingState, act: SymmetricRingAction): SymmetricRingState | null => {
      if (act === 'cw_a') {
        return Object.freeze({ posA: mod(s.posA + 1), posB: s.posB, unlocked: s.unlocked })
      }
      if (act === 'ccw_a') {
        return Object.freeze({ posA: mod(s.posA - 1), posB: s.posB, unlocked: s.unlocked })
      }
      if (act === 'cw_both') {
        return Object.freeze({
          posA: mod(s.posA + 1),
          posB: mod(s.posB + 1),
          unlocked: s.unlocked,
        })
      }
      if (act === 'ccw_both') {
        return Object.freeze({
          posA: mod(s.posA - 1),
          posB: mod(s.posB - 1),
          unlocked: s.unlocked,
        })
      }
      if (mod(s.posA - s.posB) === half && s.unlocked === 0) {
        return Object.freeze({ posA: s.posA, posB: s.posB, unlocked: 1 })
      }
      return null
    },
    isGoal: (s: SymmetricRingState): boolean => s.unlocked === 1 && s.posA === s.posB,
    describeState: (s: SymmetricRingState): AtlasStateDescription => ({
      coordinates: Object.freeze([BigInt(s.posA), BigInt(s.posB), BigInt(s.unlocked)]),
    }),
    symmetryGroup: Object.freeze(symmetryGroup),
  })
}

export interface DihedralGridState {
  readonly row: number
  readonly col: number
  readonly checkpoint: number
}

export type DihedralGridAction = 'north' | 'east' | 'south' | 'west'

/**
 * Non-abelian D_4 (8-symmetry) grid navigation puzzle on [-R..R]^2 (default R = 5, 242 states).
 * Actions transform non-trivially under D_4 rotations & reflections, proving exact
 * non-abelian inverse-conjugated action lifting from `symmetry_orbit` back to ground!
 */
export function createDihedralGridNavigationProblem(
  radius: number = 5,
): AtlasProblemSpec<DihedralGridState, DihedralGridAction> {
  if (radius < 2) {
    throw new Error(`radius must be >= 2, received ${radius}`)
  }

  const symmetryGroup: readonly SymmetryGroupElement<DihedralGridState, DihedralGridAction>[] =
    Object.freeze([
      {
        id: 'id',
        inverseId: 'id',
        applyState: s => Object.freeze({ row: s.row, col: s.col, checkpoint: s.checkpoint }),
        applyAction: a => a,
      },
      {
        id: 'rot90',
        inverseId: 'rot270',
        applyState: s => Object.freeze({ row: s.col, col: -s.row, checkpoint: s.checkpoint }),
        applyAction: a =>
          a === 'north' ? 'east' : a === 'east' ? 'south' : a === 'south' ? 'west' : 'north',
      },
      {
        id: 'rot180',
        inverseId: 'rot180',
        applyState: s => Object.freeze({ row: -s.row, col: -s.col, checkpoint: s.checkpoint }),
        applyAction: a =>
          a === 'north' ? 'south' : a === 'south' ? 'north' : a === 'east' ? 'west' : 'east',
      },
      {
        id: 'rot270',
        inverseId: 'rot90',
        applyState: s => Object.freeze({ row: -s.col, col: s.row, checkpoint: s.checkpoint }),
        applyAction: a =>
          a === 'north' ? 'west' : a === 'west' ? 'south' : a === 'south' ? 'east' : 'north',
      },
      {
        id: 'flipH',
        inverseId: 'flipH',
        applyState: s => Object.freeze({ row: s.row, col: -s.col, checkpoint: s.checkpoint }),
        applyAction: a => (a === 'east' ? 'west' : a === 'west' ? 'east' : a),
      },
      {
        id: 'flipV',
        inverseId: 'flipV',
        applyState: s => Object.freeze({ row: -s.row, col: s.col, checkpoint: s.checkpoint }),
        applyAction: a => (a === 'north' ? 'south' : a === 'south' ? 'north' : a),
      },
      {
        id: 'flipDiag',
        inverseId: 'flipDiag',
        applyState: s => Object.freeze({ row: s.col, col: s.row, checkpoint: s.checkpoint }),
        applyAction: a =>
          a === 'north' ? 'west' : a === 'west' ? 'north' : a === 'south' ? 'east' : 'south',
      },
      {
        id: 'flipAnti',
        inverseId: 'flipAnti',
        applyState: s => Object.freeze({ row: -s.col, col: -s.row, checkpoint: s.checkpoint }),
        applyAction: a =>
          a === 'north' ? 'east' : a === 'east' ? 'north' : a === 'south' ? 'west' : 'south',
      },
    ])

  const spec: AtlasProblemSpec<DihedralGridState, DihedralGridAction> = {
    id: `dihedral_D4_grid_R${radius}`,
    initialState: Object.freeze({ row: 0, col: -1, checkpoint: 0 }),
    actions: Object.freeze(['north', 'east', 'south', 'west'] as const),
    keyOf: (s: DihedralGridState) => `${s.row},${s.col},${s.checkpoint}`,
    step: (s: DihedralGridState, act: DihedralGridAction) => {
      const nr = s.row + (act === 'south' ? 1 : act === 'north' ? -1 : 0)
      const nc = s.col + (act === 'east' ? 1 : act === 'west' ? -1 : 0)
      if (nr < -radius || nr > radius || nc < -radius || nc > radius) {
        return null
      }
      const reachedCorner = absInt(nr) === radius && absInt(nc) === radius
      const nextCheckpoint = s.checkpoint === 1 || reachedCorner ? 1 : 0
      return Object.freeze({ row: nr, col: nc, checkpoint: nextCheckpoint })
    },
    isGoal: (s: DihedralGridState) => s.checkpoint === 1 && s.row === 0 && s.col === 0,
    describeState: (s: DihedralGridState) => ({
      coordinates: Object.freeze([BigInt(s.row), BigInt(s.col), BigInt(s.checkpoint)]),
    }),
    symmetryGroup,
  }
  return Object.freeze(spec)
}

export interface RelationalTokenState {
  /** Station index 0..3 for each anonymous interchangeable carrier token. */
  readonly tokenLocations: readonly number[]
}

export type RelationalTokenAction =
  | 'move_0_1'
  | 'move_1_2'
  | 'move_2_3'
  | 'move_2_0'
  | 'move_3_1'
  | 'rotate_ids'

/**
 * Multi-token routing task with N interchangeable carrier entities across 4 stations
 * (default N = 5: 1,024 ground coordinate tuples vs 56 multiset relational graphs):
 * `grid_factored` wastes expansions across redundant carrier-ID permutations, whereas
 * `relational_graph` collapses entity-ID permutations via 1-WL canonicalization.
 */
export function createRelationalTokenSwapProblem(
  carrierCount: number = 5,
): AtlasProblemSpec<RelationalTokenState, RelationalTokenAction> {
  if (carrierCount < 3) {
    throw new Error(`carrierCount must be >= 3, received ${carrierCount}`)
  }
  const moveOne = (
    locs: readonly number[],
    fromStation: number,
    toStation: number,
  ): RelationalTokenState | null => {
    const idx = locs.indexOf(fromStation)
    if (idx < 0) {
      return null
    }
    const next = [...locs]
    next[idx] = toStation
    return Object.freeze({ tokenLocations: Object.freeze(next) })
  }

  const initLocs: number[] = []
  for (let i = 0; i < carrierCount - 1; i += 1) {
    initLocs.push(0)
  }
  initLocs.push(1)

  const spec: AtlasProblemSpec<RelationalTokenState, RelationalTokenAction> = {
    id: `relational_carrier_routing_${carrierCount}x4`,
    initialState: Object.freeze({ tokenLocations: Object.freeze(initLocs) }),
    actions: Object.freeze([
      'move_0_1',
      'move_1_2',
      'move_2_3',
      'move_2_0',
      'move_3_1',
      'rotate_ids',
    ] as const),
    keyOf: (s: RelationalTokenState) => s.tokenLocations.join(','),
    step: (s: RelationalTokenState, act: RelationalTokenAction) => {
      if (act === 'move_0_1') {
        return moveOne(s.tokenLocations, 0, 1)
      }
      if (act === 'move_1_2') {
        return moveOne(s.tokenLocations, 1, 2)
      }
      if (act === 'move_2_3') {
        return moveOne(s.tokenLocations, 2, 3)
      }
      if (act === 'move_2_0') {
        return moveOne(s.tokenLocations, 2, 0)
      }
      if (act === 'move_3_1') {
        return moveOne(s.tokenLocations, 3, 1)
      }
      // Cyclic carrier ID relabeling that changes coordinates while preserving the relational graph
      const rotated: number[] = []
      for (let i = 0; i < s.tokenLocations.length; i += 1) {
        rotated.push(s.tokenLocations[(i + 1) % s.tokenLocations.length] ?? 0)
      }
      return Object.freeze({ tokenLocations: Object.freeze(rotated) })
    },
    isGoal: (s: RelationalTokenState) => {
      let at3 = 0
      for (const loc of s.tokenLocations) {
        if (loc === 3) {
          at3 += 1
        }
      }
      return at3 === carrierCount
    },
    describeState: (s: RelationalTokenState) => {
      const relations: RelationalEdge[] = []
      for (let i = 0; i < s.tokenLocations.length; i += 1) {
        const loc = s.tokenLocations[i] ?? 0
        relations.push({
          subject: `carrier_${i}`,
          subjectKind: 'carrier',
          subjectFixed: false,
          relation: 'docked_at',
          object: `station_${loc}`,
          objectKind: 'station',
          objectFixed: true,
        })
      }
      return {
        coordinates: Object.freeze(s.tokenLocations.map((x: number) => BigInt(x))),
        relations: Object.freeze(relations),
      }
    },
  }
  return Object.freeze(spec)
}

export interface ParityCounterState {
  readonly values: readonly bigint[]
}

export type ParityCounterAction = 'add_pair_01' | 'add_pair_12' | 'sub_pair_02'

/**
 * Conserved-parity problem on a large integer lattice constructed via the single-source-of-truth
 * `createWhiteBoxAffineAtlasProblem` factory (zero hand-coded algebraic oracles or parity hints):
 * `grid_factored` stalls searching the huge lattice, whereas `algebraic_rewrite` derives the
 * exact `GF(2)` nullspace conservation law directly from the certified white-box transition rules
 * and mathematically proves unreachability in 1 expansion.
 */
export function createParityInvariantProblem(): AtlasProblemSpec<
  ParityCounterState,
  ParityCounterAction
> {
  return createWhiteBoxAffineAtlasProblem<ParityCounterAction>({
    id: 'parity_conservation_impossibility',
    initialValues: [0n, 0n, 0n],
    rules: [
      { action: 'add_pair_01', delta: [1n, 1n, 0n] },
      { action: 'add_pair_12', delta: [0n, 1n, 1n] },
      { action: 'sub_pair_02', delta: [-1n, 0n, -1n] },
    ],
    goalValues: [[3n, 2n, 0n]],
    globalAbsBound: 20n,
    outOfBoundsBehavior: 'block',
  })
}

/**
 * Constructs two structurally isomorphic domains with completely disjoint vocabularies
 * (boolean circuit latches vs chemical synthesis vessels) plus a known source policy
 * so `discoverAtlasAnalogy` can demonstrate zero-re-search policy transfer.
 */
export function createCrossDomainAnalogyPair(): {
  readonly circuitDomain: AtlasDomainGraph<'flip_left' | 'flip_right' | 'latch'>
  readonly chemistryDomain: AtlasDomainGraph<'catalyze' | 'heat' | 'cool'>
  readonly circuitPlan: readonly ('flip_left' | 'flip_right' | 'latch')[]
} {
  type CircuitAct = 'flip_left' | 'flip_right' | 'latch'
  type ChemAct = 'catalyze' | 'heat' | 'cool'

  const circuitTransitions: readonly AtlasDomainTransition<CircuitAct>[] = Object.freeze([
    { from: 's00', action: 'flip_left', to: 's10' },
    { from: 's00', action: 'flip_right', to: 's01' },
    { from: 's01', action: 'flip_left', to: 's11' },
    { from: 's01', action: 'flip_right', to: 's00' },
    { from: 's10', action: 'flip_left', to: 's00' },
    { from: 's10', action: 'flip_right', to: 's11' },
    { from: 's11', action: 'flip_left', to: 's01' },
    { from: 's11', action: 'flip_right', to: 's10' },
    { from: 's11', action: 'latch', to: 's_lit' },
    { from: 's_lit', action: 'latch', to: 's_lit' },
  ])

  const circuitDomain: AtlasDomainGraph<CircuitAct> = Object.freeze({
    id: 'boolean_circuit_latches',
    states: Object.freeze(['s00', 's01', 's10', 's11', 's_lit']),
    actions: Object.freeze(['flip_left', 'flip_right', 'latch'] as const),
    startState: 's00',
    goalStates: Object.freeze(['s_lit']),
    transitions: circuitTransitions,
  })

  // Isomorphic structure under state map: s00->v_raw, s01->v_acid, s10->v_base, s11->v_mix, s_lit->v_crystal
  // and action map: flip_left->heat, flip_right->cool, latch->catalyze (completely hidden from solver!)
  const chemistryTransitions: readonly AtlasDomainTransition<ChemAct>[] = Object.freeze([
    { from: 'v_raw', action: 'heat', to: 'v_base' },
    { from: 'v_raw', action: 'cool', to: 'v_acid' },
    { from: 'v_acid', action: 'heat', to: 'v_mix' },
    { from: 'v_acid', action: 'cool', to: 'v_raw' },
    { from: 'v_base', action: 'heat', to: 'v_raw' },
    { from: 'v_base', action: 'cool', to: 'v_mix' },
    { from: 'v_mix', action: 'heat', to: 'v_acid' },
    { from: 'v_mix', action: 'cool', to: 'v_base' },
    { from: 'v_mix', action: 'catalyze', to: 'v_crystal' },
    { from: 'v_crystal', action: 'catalyze', to: 'v_crystal' },
  ])

  const chemistryDomain: AtlasDomainGraph<ChemAct> = Object.freeze({
    id: 'chemical_reaction_vessels',
    states: Object.freeze(['v_raw', 'v_acid', 'v_base', 'v_mix', 'v_crystal']),
    actions: Object.freeze(['catalyze', 'heat', 'cool'] as const),
    startState: 'v_raw',
    goalStates: Object.freeze(['v_crystal']),
    transitions: chemistryTransitions,
  })

  const circuitPlan: readonly CircuitAct[] = Object.freeze([
    'flip_left',
    'flip_right',
    'latch',
  ])

  return Object.freeze({
    circuitDomain,
    chemistryDomain,
    circuitPlan,
  })
}
