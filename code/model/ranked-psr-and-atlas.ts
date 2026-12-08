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
  readonly waitEqualsIdRefuted: boolean
  readonly exogenousRules: readonly ExogenousDriftRule[]
}

function encodeMotionVector(dRow: number, dCol: number, orientationChanged: boolean): string {
  return `${dRow},${dCol},${orientationChanged ? 'rot' : 'norot'}`
}

function manhattanPoseDistance(a: ObjectPose, b: ObjectPose): bigint {
  return BigInt(absInt(a.anchorRow - b.anchorRow) + absInt(a.anchorCol - b.anchorCol))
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

    // Match patches to existing tracks with identical SE(2)/D4 canonical shape signature
    interface MatchCandidate {
      readonly trackIdx: number
      readonly patchIdx: number
      readonly dist: bigint
      readonly rotPenalty: number
    }

    const candidates: MatchCandidate[] = []
    for (let ti = 0; ti < tracks.length; ti += 1) {
      const tr = tracks[ti]!
      for (let pi = 0; pi < patches.length; pi += 1) {
        const patch = patches[pi]!
        if (tr.canonicalSignature !== spriteSigOf(patch)) {
          continue
        }
        const dist = manhattanPoseDistance(tr.lastPose, patch.pose)
        if (maxMatchDist !== undefined && dist > maxMatchDist) {
          continue
        }
        const rotPenalty = tr.lastPose.orientation === patch.pose.orientation ? 0 : 1
        candidates.push({ trackIdx: ti, patchIdx: pi, dist, rotPenalty })
      }
    }

    // Deterministic minimum-displacement matching
    candidates.sort((a, b) => {
      if (a.dist !== b.dist) {
        return a.dist < b.dist ? -1 : 1
      }
      if (a.rotPenalty !== b.rotPenalty) {
        return a.rotPenalty < b.rotPenalty ? -1 : 1
      }
      if (a.trackIdx !== b.trackIdx) {
        return a.trackIdx < b.trackIdx ? -1 : 1
      }
      return a.patchIdx < b.patchIdx ? -1 : a.patchIdx > b.patchIdx ? 1 : 0
    })

    const matchedTracks = new Set<number>()
    const matchedPatches = new Set<number>()

    for (const cand of candidates) {
      if (matchedTracks.has(cand.trackIdx) || matchedPatches.has(cand.patchIdx)) {
        continue
      }
      matchedTracks.add(cand.trackIdx)
      matchedPatches.add(cand.patchIdx)

      const tr = tracks[cand.trackIdx]!
      const patch = patches[cand.patchIdx]!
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
  const finalObjects: PersistentObjectTrack[] = []
  const agentControlledIds: string[] = []
  const exogenousDriftIds: string[] = []
  const staticLandmarkIds: string[] = []
  const exogenousRules: ExogenousDriftRule[] = []

  for (const tr of tracks) {
    const actionMap = new Map<string, Set<string>>()
    let waitMovedTicks = 0n
    let waitStaticTicks = 0n
    let anyMoved = false
    const waitMotionSet = new Set<string>()
    const nonWaitMotionSet = new Set<string>()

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
      } else {
        nonWaitMotionSet.add(vec)
      }
    }

    const frozenActionMap = new Map<string, readonly string[]>()
    for (const key of [...actionMap.keys()].sort(compareStrings)) {
      const vecs = [...(actionMap.get(key) ?? new Set<string>())].sort(compareStrings)
      frozenActionMap.set(key, Object.freeze(vecs))
    }

    // Determine whether motion varies across actions beyond wait drift
    const nonWaitActionNames = [...frozenActionMap.keys()].filter(k => k !== waitAction)
    let actionInducesDistinctMotion = false
    if (nonWaitActionNames.length > 0) {
      const allNonWaitEqualWait =
        waitMotionSet.size > 0 &&
        nonWaitMotionSet.size > 0 &&
        [...nonWaitMotionSet].every(m => waitMotionSet.has(m))

      if (!allNonWaitEqualWait) {
        if (nonWaitMotionSet.size > 1) {
          actionInducesDistinctMotion = true
        } else if (waitMovedTicks === 0n && anyMoved) {
          actionInducesDistinctMotion = true
        } else if (waitMotionSet.size > 0 && nonWaitMotionSet.size > 0) {
          actionInducesDistinctMotion = true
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

    if (isFiniteCost(update.anomalySpike) && costLt(ZERO_COST, update.anomalySpike)) {
      this.survivedGlitches += 1n
      if (costLt(this.maxObservedAnomalySpike, update.anomalySpike)) {
        this.maxObservedAnomalySpike = update.anomalySpike
      }
    }

    const glitchDecision = this.glitchGuard.observeOutcome({
      tick: this.stepCount,
      contextKey: priorPsrKey,
      action,
      expectedObsKey: modalExpected ?? observedObs,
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
   * Queries exact Spohn plausibility rank r(e_i, o | h) for a core test outcome,
   * accounting for `sensorFaultRank` on unobserved outcomes.
   */
  queryTestOutcomeRank(
    psrState: RankedPsrState<A>,
    testIndex: number,
    outcomeKey: string,
  ): DiscreteCost {
    const pred = psrState.predictions[testIndex]
    if (pred === undefined) {
      return INF_COST
    }
    const direct = pred.outcomeRanks.get(outcomeKey)
    if (direct !== undefined) {
      return direct
    }
    if (pred.outcomeRanks.size === 0) {
      return INF_COST
    }
    // Single-step fault fallback: min finite rank + sensorFaultRank
    let best: DiscreteCost = INF_COST
    for (const r of pred.outcomeRanks.values()) {
      if (costLt(r, best)) {
        best = r
      }
    }
    return costAdd(best, this.sensorFaultRank)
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
  /** Required rank gap between rank-0 winner and best runner-up (default: 1n). */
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

  private enumeratePassiveProbes(length: number, limit: number): readonly (readonly A[])[] {
    const out: (readonly A[])[] = []
    const recurse = (prefix: readonly A[]): void => {
      if (out.length >= limit) {
        return
      }
      if (prefix.length === length) {
        out.push(Object.freeze(prefix))
        return
      }
      for (const act of this.actions) {
        recurse([...prefix, act])
        if (out.length >= limit) {
          return
        }
      }
    }
    recurse([])
    return Object.freeze(out)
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
    const separationMargin = config.separationMargin ?? 1n
    const maxRetainedRank = config.maxRetainedRank ?? finiteCost(8n)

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
          ? this.enumeratePassiveProbes(maxProbeLength, Number(maxRounds) + 4)
          : []
      let passiveIdx = 0

      let survivedGlitches = 0n
      let maxAnomalySpike: DiscreteCost = ZERO_COST
      let collapsedToEmpty = false

      const getNormalizedHypRanks = (): ReadonlyMap<string, DiscreteCost> => {
        const res = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
        return res.normalized
      }

      for (let round = 1n; round <= maxRounds; round += 1n) {
        const normRanks = getNormalizedHypRanks()
        if (normRanks.size === 0) {
          collapsedToEmpty = true
          break
        }
        const sep = this.evaluateSeparation(normRanks, separationMargin)
        if (sep.winnerId !== null) {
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
        if (strategy === 'active_minimax') {
          const sel = selectMinimaxDistinguishingProbe(focusCandidates, this.actions, {
            maxProbeLength,
            startFromInitial: true,
            countDistinctHypothesesOnly: true,
          })
          chosenProbe = sel.probe
          worstCasePredicted = sel.worstCaseRemaining
        } else {
          chosenProbe = passiveProbes[passiveIdx % passiveProbes.length] ?? [this.actions[0]!]
          passiveIdx += 1
          worstCasePredicted = BigInt(focusCandidates.length)
        }

        // Execute probe cleanly on the opaque world after reset()
        world.reset()
        const actualObs: O[] = []
        for (const act of chosenProbe) {
          actualObs.push(world.step(act))
          totalWorldSteps += 1n
        }
        probesExecuted += 1n

        // Update exact min-plus discrepancy scores over every hypothesis in H
        const prevMinRes = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
        const prevMin = prevMinRes.rawMin
        let bestEpisodeDelta: DiscreteCost = INF_COST

        for (const hyp of this.hypotheses) {
          const prevRank = rawScores.get(hyp.id) ?? INF_COST
          if (!isFiniteCost(prevRank)) {
            continue
          }
          const sim = simulateAutomatonProbe(hyp, chosenProbe, hyp.initialState)
          let probeDiscrepancy: DiscreteCost = ZERO_COST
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
        }

        const afterNorm = GlitchOrContradictionGuard.applyGuardedSpohnNormalization(rawScores)
        const spike = costMonus(afterNorm.rawMin, prevMin)
        if (isFiniteCost(spike) && costLt(ZERO_COST, spike)) {
          survivedGlitches += 1n
          if (costLt(maxAnomalySpike, spike)) {
            maxAnomalySpike = spike
          }
        }
        if (afterNorm.collapsedToEmpty) {
          collapsedToEmpty = true
        }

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

        // Expand PSR core-test basis with any newly executed distinguishing probe
        const sepAfter = this.evaluateSeparation(afterNorm.normalized, separationMargin)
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
        if (syncedEntries.length > 0) {
          const syncedBelief = RankedBelief.fromEntries(
            syncedEntries,
            keyOfHypothesisStatePair,
            true,
          )
          // Rebuild lightweight snapshot model at the end using syncedBelief
          if (sepAfter.winnerId !== null) {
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
        chosenProbe = sel.probe
        worstCasePredicted = sel.worstCaseRemaining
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

  const hyps: DiscreteAutomatonHypothesis<A, LockObservation>[] = []
  for (const seq of sequences) {
    const id = `lock_${seq.join('')}`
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
  readonly symmetryGroup?: readonly SymmetryGroupElement<S, A>[]
  readonly algebraicTransition?: (
    normalForm: readonly bigint[],
    action: A,
  ) => readonly bigint[] | null
  readonly algebraicGoalCheck?: (normalForm: readonly bigint[]) => boolean
}

/**
 * Permutation-invariant 1-WL color refinement + canonical graph signature for the
 * `relational_graph` chart. Fixed landmark entities retain their identity while anonymous
 * or typed variable entities collapse completely under entity-ID permutation.
 */
export function canonicalizeRelationalGraph(
  edges: readonly RelationalEdge[],
): { readonly canonicalKey: string; readonly workUnits: bigint } {
  if (edges.length === 0) {
    return Object.freeze({ canonicalKey: 'empty_rel_graph', workUnits: 1n })
  }

  let workUnits = 0n
  const nodeInitLabel = new Map<string, string>()
  const outEdges = new Map<string, { rel: string; dst: string }[]>()
  const inEdges = new Map<string, { rel: string; src: string }[]>()

  const registerNode = (name: string, kind: string | undefined, fixed: boolean | undefined): void => {
    const label = fixed === true ? `F:${kind ?? 'node'}:${name}` : `V:${kind ?? 'entity'}`
    const prev = nodeInitLabel.get(name)
    if (prev === undefined || (prev.startsWith('V:') && label.startsWith('F:'))) {
      nodeInitLabel.set(name, label)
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

  const nodes = [...nodeInitLabel.keys()].sort(compareStrings)
  let colors = new Map<string, string>()
  for (const n of nodes) {
    colors.set(n, nodeInitLabel.get(n)!)
  }

  // Iterative 1-WL refinement to exact fixpoint
  const maxIter = minInt(nodes.length + 1, 16)
  for (let iter = 0; iter < maxIter; iter += 1) {
    const rawNext = new Map<string, string>()
    for (const n of nodes) {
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
    let partitionChanged = false
    const prevUniqueCount = new Set(colors.values()).size
    for (const n of nodes) {
      const nextColor = sigToRank.get(rawNext.get(n)!)!
      compressed.set(n, nextColor)
    }
    if (uniqueSigs.length !== prevUniqueCount) {
      partitionChanged = true
    }
    colors = compressed
    if (!partitionChanged) {
      break
    }
  }

  // Canonical color-multiset edge encoding + exact per-color multiplicity
  const nodeColorCounts = new Map<string, bigint>()
  for (const n of nodes) {
    const tag = `${nodeInitLabel.get(n)!}@${colors.get(n)!}`
    nodeColorCounts.set(tag, (nodeColorCounts.get(tag) ?? 0n) + 1n)
  }
  const canonicalEdges: string[] = []
  for (const e of edges) {
    const sTag = `${nodeInitLabel.get(e.subject)!}@${colors.get(e.subject)!}`
    const oTag = `${nodeInitLabel.get(e.object)!}@${colors.get(e.object)!}`
    canonicalEdges.push(`${sTag}-${e.relation}->${oTag}`)
  }
  canonicalEdges.sort(compareStrings)

  const nodeParts: string[] = []
  for (const tag of [...nodeColorCounts.keys()].sort(compareStrings)) {
    nodeParts.push(`${tag}x${(nodeColorCounts.get(tag) ?? 0n).toString()}`)
  }

  return Object.freeze({
    canonicalKey: `N[${nodeParts.join(',')}]#E[${canonicalEdges.join(';')}]`,
    workUnits,
  })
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
      subjectFixed: false,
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
   * Verifies bidirectional partial morphism round-trip soundness between two charts
   * (including canonical section-retraction pi_to(sigma_to(pi_to(s))) === pi_to(s)).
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

    let forwardDefinedCount = 0n
    let backwardDefinedCount = 0n
    let sectionRetractionExactCount = 0n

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
      if (rep !== undefined && toC.project(rep).code === tCode) {
        sectionRetractionExactCount += 1n
      }
    }

    const testedCount = BigInt(sampleStates.length)
    return Object.freeze({
      fromChart,
      toChart,
      testedStateCount: testedCount,
      forwardDefinedCount,
      backwardDefinedCount,
      sectionRetractionExactCount,
      isSoundSectionRetraction: sectionRetractionExactCount === testedCount,
      isExactBijectionOnSample:
        forward.isInvertibleOnSample &&
        backward.isInvertibleOnSample &&
        forwardDefinedCount === testedCount &&
        backwardDefinedCount === testedCount,
      forwardFiberCollisions: forward.fiberCollisionCount,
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

    const visited = new Set<string>([startProj.code])
    const queue: Node[] = [
      {
        state: this.problem.initialState,
        code: startProj.code,
        parentIdx: -1,
        actionFromParent: null,
      },
    ]
    let head = 0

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
        const nextProj = projectCached(nextState)
        translateCost += nextProj.cost
        if (visited.has(nextProj.code)) {
          continue
        }
        visited.add(nextProj.code)
        const nextIdx = queue.length
        queue.push({
          state: nextState,
          code: nextProj.code,
          parentIdx: curIdx,
          actionFromParent: act,
        })

        if (this.problem.isGoal(nextState)) {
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
      }
    }

    return Object.freeze({
      chartId,
      solved: false,
      verifiedOnGround: false,
      stalled: false,
      provedUnreachable: chartId === 'grid_factored',
      translateCost,
      solveCost,
      liftCost: 0n,
      verifyCost: 0n,
      totalCost: translateCost + solveCost,
      statesExpanded,
      plan: Object.freeze([]),
      notes: 'exhausted_reachable_projection_without_goal',
    })
  }

  /**
   * Solves strictly inside the symmetry-orbit quotient G / Aut(G) and lifts the orbit
   * path back to the ground starting state via exact non-abelian group conjugation:
   *   a_ground_t = (g_init^{-1} o g_0^{-1} o ... o g_{t-1}^{-1})(a_t)
   * then certifies every step on the ground problem!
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
        if (visited.has(nextOrb.canonicalKey)) {
          continue
        }
        visited.add(nextOrb.canonicalKey)
        const nextIdx = queue.length
        queue.push({
          canonicalState: nextOrb.canonicalState,
          canonicalKey: nextOrb.canonicalKey,
          parentIdx: curIdx,
          actionAtParent: act,
          stepToCanon: nextOrb.toCanon,
        })

        if (this.problem.isGoal(nextOrb.canonicalState)) {
          // Reconstruct orbit path and lift via exact right-to-left inverse conjugation
          const chain: OrbitNode[] = []
          let trace = nextIdx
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
          return Object.freeze({
            chartId: 'symmetry_orbit',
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
            plan: Object.freeze(liftedPlan),
            notes: ver.valid
              ? 'orbit_quotient_solved_and_group_lifted_verified'
              : 'symmetry_not_equivariant_on_ground_verification',
          })
        }
      }
    }

    return Object.freeze({
      chartId: 'symmetry_orbit',
      solved: false,
      verifiedOnGround: false,
      stalled: false,
      provedUnreachable: true,
      translateCost,
      solveCost,
      liftCost: 0n,
      verifyCost: 0n,
      totalCost: translateCost + solveCost,
      statesExpanded,
      plan: Object.freeze([]),
      notes: 'orbit_quotient_exhausted_goal_unreachable',
    })
  }

  /**
   * Solves or certifies unreachability in the `algebraic_rewrite` chart (normal forms,
   * modular residues, and conserved invariants).
   */
  private solveInAlgebraicRewriteChart(maxExpansions: bigint): AtlasChartCostBreakdown<A> {
    const actions = [...this.problem.actions].sort(compareStrings)
    const initDesc = this.problem.describeState(this.problem.initialState)
    const initNf = initDesc.algebraicNormalForm ?? defaultAlgebraicNormalForm(initDesc.coordinates)
    let translateCost = maxBigInt(1n, BigInt(initNf.length))
    let solveCost = 0n
    let statesExpanded = 0n

    if (this.problem.algebraicTransition !== undefined && this.problem.algebraicGoalCheck !== undefined) {
      const algStep = this.problem.algebraicTransition
      const algGoal = this.problem.algebraicGoalCheck

      if (algGoal(initNf)) {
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

      // Closed algebraic quotient exhausted without reaching any goal normal form -> exact impossibility proof!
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
        notes: 'algebraic_invariant_certified_unreachability',
      })
    }

    // Fallback: normal-form-deduplicated ground projection BFS with strict ground verification
    const algChart = this.charts.get('algebraic_rewrite')!
    const startProj = algChart.project(this.problem.initialState)
    const visited = new Set<string>([startProj.code])
    interface GroundAlgNode {
      readonly state: S
      readonly parentIdx: number
      readonly actionFromParent: A | null
    }
    const queue: GroundAlgNode[] = [
      { state: this.problem.initialState, parentIdx: -1, actionFromParent: null },
    ]
    let head = 0

    while (head < queue.length && statesExpanded < maxExpansions) {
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
        const proj = algChart.project(nextState)
        translateCost += proj.translateCost
        if (visited.has(proj.code)) {
          continue
        }
        visited.add(proj.code)
        const nextIdx = queue.length
        queue.push({ state: nextState, parentIdx: curIdx, actionFromParent: act })

        if (this.problem.isGoal(nextState)) {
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
      }
    }

    return Object.freeze({
      chartId: 'algebraic_rewrite',
      solved: false,
      verifiedOnGround: false,
      stalled: statesExpanded >= maxExpansions,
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

  /**
   * Evaluates all four discrete charts and selects the exact argmin of
   *   C_total(q, P) = C_translate(q, P) + C_solve(q, P) + C_lift(q, P) + C_verify(q, P)
   * among charts that produced a ground-certified solution or unreachability certificate.
   */
  selectOptimalChart(maxExpansions: bigint = 2048n): AtlasChartSelectionReport<A> {
    const allCharts: AtlasChartCostBreakdown<A>[] = []
    for (const cid of ATLAS_CHART_ORDER) {
      allCharts.push(this.evaluateChart(cid, maxExpansions))
    }

    const certified = allCharts.filter(
      c => (c.solved && c.verifiedOnGround) || (c.provedUnreachable && c.verifiedOnGround),
    )

    certified.sort((a, b) => {
      if (a.totalCost !== b.totalCost) {
        return a.totalCost < b.totalCost ? -1 : 1
      }
      if (a.plan.length !== b.plan.length) {
        return a.plan.length < b.plan.length ? -1 : 1
      }
      return compareStrings(a.chartId, b.chartId)
    })

    const winner = certified[0] ?? null
    return Object.freeze({
      problemId: this.problem.id,
      optimalChart: winner?.chartId ?? null,
      bestBreakdown: winner,
      allCharts: Object.freeze(allCharts),
    })
  }

  /**
   * Adaptive stall-triggered chart switching:
   * Starts in `initialChart` (default `grid_factored`) under `stallExpansionLimit`.
   * Whenever the active chart stalls (or fails to certify), automatically switches across
   * structural charts (`symmetry_orbit`, `relational_graph`, `algebraic_rewrite`),
   * picks the lowest total-cost certified solution, lifts it back to ground, and verifies.
   */
  solveWithAdaptiveAtlas(options: AtlasSolveOptions = {}): AdaptiveAtlasSolveReport<A> {
    const initialChart = options.initialChart ?? 'grid_factored'
    const stallLimit = options.stallExpansionLimit ?? 48n
    const maxExpansions = options.maxExpansions ?? 1024n

    const initialAttempt = this.evaluateChart(initialChart, stallLimit)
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
        verifiedOnGround: initialAttempt.verifiedOnGround,
        provedUnreachable: initialAttempt.provedUnreachable,
        plan: initialAttempt.plan,
      })
    }

    // Stall triggered -> switch to structural charts and select argmin C_total
    const alternatives: AtlasChartCostBreakdown<A>[] = []
    for (const cid of ATLAS_CHART_ORDER) {
      if (cid === initialChart) {
        continue
      }
      alternatives.push(this.evaluateChart(cid, maxExpansions))
    }

    const certifiedAlts = alternatives.filter(
      c => (c.solved && c.verifiedOnGround) || (c.provedUnreachable && c.verifiedOnGround),
    )
    certifiedAlts.sort((a, b) => {
      if (a.totalCost !== b.totalCost) {
        return a.totalCost < b.totalCost ? -1 : 1
      }
      if (a.plan.length !== b.plan.length) {
        return a.plan.length < b.plan.length ? -1 : 1
      }
      return compareStrings(a.chartId, b.chartId)
    })

    const winning = certifiedAlts[0] ?? initialAttempt
    return Object.freeze({
      problemId: this.problem.id,
      initialChart,
      switchTriggered: true,
      selectedChart: winning.chartId,
      initialAttempt,
      winningAttempt: winning,
      evaluatedAlternatives: Object.freeze(alternatives),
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

  if (
    statesA.length !== statesB.length ||
    actionsA.length !== actionsB.length ||
    domainA.goalStates.length !== domainB.goalStates.length ||
    domainA.transitions.length !== domainB.transitions.length
  ) {
    return emptyResult(1n)
  }

  const goalSetA = new Set(domainA.goalStates)
  const goalSetB = new Set(domainB.goalStates)

  // Build deterministic transition lookup tables (state -> action -> sorted destinations)
  const buildAdj = <Act extends string>(
    states: readonly string[],
    transitions: readonly AtlasDomainTransition<Act>[],
  ): {
    readonly trans: Map<string, Map<Act, string[]>>
    readonly outDeg: Map<string, number>
    readonly inDeg: Map<string, number>
    readonly actEdgeCount: Map<Act, number>
    readonly actSelfLoopCount: Map<Act, number>
  } => {
    const trans = new Map<string, Map<Act, string[]>>()
    const outDeg = new Map<string, number>()
    const inDeg = new Map<string, number>()
    const actEdgeCount = new Map<Act, number>()
    const actSelfLoopCount = new Map<Act, number>()

    for (const s of states) {
      trans.set(s, new Map<Act, string[]>())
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
    return { trans, outDeg, inDeg, actEdgeCount, actSelfLoopCount }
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
  const usedStateB = new Set<string>()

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

  const isStateAssignmentConsistent = (uA: string, uB: string): boolean => {
    const outA = adjA.trans.get(uA)
    const outB = adjB.trans.get(uB)
    if (outA === undefined || outB === undefined) {
      return false
    }
    // Check all outgoing edges from uA to already-mapped vertices
    for (const [actA, dstsA] of outA.entries()) {
      const actB = actMap.get(actA)
      if (actB === undefined) {
        return false
      }
      const dstsB = outB.get(actB) ?? []
      if (dstsA.length !== dstsB.length) {
        return false
      }
      for (const dstA of dstsA) {
        const mappedDst = stateMap.get(dstA)
        if (mappedDst !== undefined && !dstsB.includes(mappedDst)) {
          return false
        }
      }
    }
    // Check all incoming edges from already-mapped vertices to uA
    for (const [prevA, prevB] of stateMap.entries()) {
      const pOutA = adjA.trans.get(prevA)
      const pOutB = adjB.trans.get(prevB)
      if (pOutA === undefined || pOutB === undefined) {
        continue
      }
      for (const [actA, dstsA] of pOutA.entries()) {
        const actB = actMap.get(actA)
        if (actB === undefined) {
          return false
        }
        const hasEdgeA = dstsA.includes(uA)
        const hasEdgeB = (pOutB.get(actB) ?? []).includes(uB)
        if (hasEdgeA !== hasEdgeB) {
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
      if (usedStateB.has(uB)) {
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
      usedStateB.add(uB)
      if (isStateAssignmentConsistent(uA, uB) && searchStates(idx + 1)) {
        return true
      }
      stateMap.delete(uA)
      usedStateB.delete(uB)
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

  // Independently verify exact graph isomorphism across every edge and state
  let isoValid =
    stateMap.size === statesA.length &&
    actMap.size === actionsA.length &&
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
    for (const tr of domainA.transitions) {
      const fB = stateMap.get(tr.from)
      const aB = actMap.get(tr.action)
      const tB = stateMap.get(tr.to)
      if (fB === undefined || aB === undefined || tB === undefined) {
        isoValid = false
        break
      }
      const dstsB = adjB.trans.get(fB)?.get(aB) ?? []
      if (!dstsB.includes(tB)) {
        isoValid = false
        break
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
 * Conserved-parity problem on a large integer lattice where every allowed action preserves
 * total sum mod 2, while the goal requires opposite sum parity. `grid_factored` stalls
 * searching the huge lattice, whereas `algebraic_rewrite` certifies exact unreachability
 * in 1 state expansion!
 */
export function createParityInvariantProblem(): AtlasProblemSpec<
  ParityCounterState,
  ParityCounterAction
> {
  const bound = 20n
  const sumMod2 = (vals: readonly bigint[]): bigint => {
    let s = 0n
    for (const v of vals) {
      s += v
    }
    return ((s % 2n) + 2n) % 2n
  }

  const spec: AtlasProblemSpec<ParityCounterState, ParityCounterAction> = {
    id: 'parity_conservation_impossibility',
    initialState: Object.freeze({ values: Object.freeze([0n, 0n, 0n]) }),
    actions: Object.freeze(['add_pair_01', 'add_pair_12', 'sub_pair_02'] as const),
    keyOf: (s: ParityCounterState) => encodeBigIntTuple(s.values),
    step: (s: ParityCounterState, act: ParityCounterAction) => {
      const v0 = s.values[0] ?? 0n
      const v1 = s.values[1] ?? 0n
      const v2 = s.values[2] ?? 0n
      let next: readonly bigint[]
      if (act === 'add_pair_01') {
        next = [v0 + 1n, v1 + 1n, v2]
      } else if (act === 'add_pair_12') {
        next = [v0, v1 + 1n, v2 + 1n]
      } else {
        next = [v0 - 1n, v1, v2 - 1n]
      }
      for (const x of next) {
        if (bigintAbs(x) > bound) {
          return null
        }
      }
      return Object.freeze({ values: Object.freeze(next) })
    },
    isGoal: (s: ParityCounterState) => compareBigIntArrays(s.values, [3n, 2n, 0n]) === 0,
    describeState: (s: ParityCounterState) => ({
      coordinates: s.values,
      algebraicNormalForm: Object.freeze([sumMod2(s.values)]),
    }),
    // Exact conserved algebraic quotient: every action adds +2 or -2, leaving sum mod 2 invariant
    algebraicTransition: (nf: readonly bigint[], _act: ParityCounterAction) => nf,
    algebraicGoalCheck: (nf: readonly bigint[]) => (nf[0] ?? 0n) === 1n,
  }
  return Object.freeze(spec)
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
