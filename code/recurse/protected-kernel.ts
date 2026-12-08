/**
 * Unified Canonical Write- and Readout-Isolated Protected Evaluation Kernel:
 * 1. Unified Artifact Store (U = S u R u A u P u M u K u Sigma + A_t) with deep immutable
 *    Map/Set snapshot cloning (`deepImmutableSnapshot`) and lossless rollback.
 * 2. Autonomous Problem Generator Registry (6 Detectors + 4 POET Transformations + Exact
 *    Rational Competence-Frontier Priority Scorer).
 * 3. Resource-Bounded Intelligence Meter (`I_B` in `ExactRatio` + 6-Axis Capability Profile
 *    + `GradedEvidenceResult` + unbypassable `BigInt` fuel meter via `createFuelMeteredStep`).
 * 4. Write- and Readout-Isolated `ProtectedKernel` with ZERO mutable `artifactStore()`
 *    backdoor and 1-Bit Blum-Hardt Deterministic Ladder mode (`proposeLadderPromotion`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point numbers, zero transcendental math, zero PRNGs, zero `performance.now()`.
 */

import { createHash } from 'node:crypto'
import { types as nodeTypes } from 'node:util'
import {
  INF_COST,
  ImmutableBoundary,
  MAX_CANDIDATE_IR_CALL_DEPTH,
  MAX_CANDIDATE_IR_STACK_DEPTH,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  canonicalValueDescriptionBits,
  createFuelMeteredStep,
  deepImmutableSnapshot,
  executeCandidateIr,
  finiteCost,
  formatUnknownError,
  hasAccessorProperty,
  hasDeepAccessorOrProxy,
  hasNonEnumerableOrSymbolOwnKey,
  hasPrototypeOrOwnTamperKey,
  inspectTrustedQuasimetricForCanonicalization,
  isDetachedBufferOrView,
  isFiniteCost,
  isFrozenArrayBufferSnapshot,
  isFrozenMapSnapshot,
  isFrozenSetSnapshot,
  isFrozenTypedArraySnapshot,
  isIntrinsicMap,
  isIntrinsicSet,
  isIntrinsicSharedArrayBuffer,
  isOpaqueNativeOrBoundFunction,
  isPlainObjectPrototype,
  isValidCandidateIrLimit,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMax,
  ratioMin,
  ratioMul,
  ratioSub,
  readFrozenBinarySnapshot,
  readFrozenMapEntries,
  readFrozenSetValues,
  readIntrinsicBinaryBytes,
  readIntrinsicMapEntries,
  readIntrinsicSetValues,
  sanitizeAndFreezeFunction,
  serializedIrBitLength,
  snapshotSharedArrayBufferAsFrozenArrayBuffer,
  validateCandidateIrLimit,
  validateDiscreteCandidateIr,
  type BoundaryMode,
  type BoundaryStepMeter,
  type DiscreteCandidateIr,
  type DiscreteCost,
  type ExactRatio,
  type GradedEvidenceResult,
  type LadderPromotionDecision,
} from '../base/minimal-kernel'

export {
  INF_COST,
  ImmutableBoundary,
  MAX_CANDIDATE_IR_CALL_DEPTH,
  MAX_CANDIDATE_IR_STACK_DEPTH,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  canonicalValueDescriptionBits,
  createFuelMeteredStep,
  deepImmutableSnapshot,
  executeCandidateIr,
  finiteCost,
  formatUnknownError,
  hasAccessorProperty,
  hasDeepAccessorOrProxy,
  hasNonEnumerableOrSymbolOwnKey,
  hasPrototypeOrOwnTamperKey,
  inspectTrustedQuasimetricForCanonicalization,
  isDetachedBufferOrView,
  isFiniteCost,
  isFrozenArrayBufferSnapshot,
  isFrozenMapSnapshot,
  isFrozenSetSnapshot,
  isFrozenTypedArraySnapshot,
  isIntrinsicMap,
  isIntrinsicSet,
  isIntrinsicSharedArrayBuffer,
  isOpaqueNativeOrBoundFunction,
  isPlainObjectPrototype,
  isValidCandidateIrLimit,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioDiv,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMax,
  ratioMin,
  ratioMul,
  ratioSub,
  readFrozenBinarySnapshot,
  readFrozenMapEntries,
  readFrozenSetValues,
  readIntrinsicBinaryBytes,
  readIntrinsicMapEntries,
  readIntrinsicSetValues,
  sanitizeAndFreezeFunction,
  serializedIrBitLength,
  snapshotSharedArrayBufferAsFrozenArrayBuffer,
  validateCandidateIrLimit,
  type BoundaryMode,
  type BoundaryStepMeter,
  type DiscreteCandidateIr,
  type DiscreteCost,
  type ExactRatio,
  type GradedEvidenceResult,
  type LadderPromotionDecision,
}

// ---------------------------------------------------------------------------
// 1. Unified Artifact Registry (U = S u R u A u P u M u K u Sigma)
// ---------------------------------------------------------------------------

export type ArtifactKind =
  | 'state'
  | 'representation'
  | 'operator'
  | 'problem'
  | 'model'
  | 'knowledge'
  | 'solver'
  | 'architecture'

export type UniverseSetSymbol = 'S' | 'R' | 'A' | 'P' | 'M' | 'K' | 'Σ' | 'A_t'

const KIND_TO_UNIVERSE_SET: Readonly<Record<ArtifactKind, UniverseSetSymbol>> = Object.freeze(
  Object.assign(Object.create(null) as Record<ArtifactKind, UniverseSetSymbol>, {
    state: 'S',
    representation: 'R',
    operator: 'A',
    problem: 'P',
    model: 'M',
    knowledge: 'K',
    solver: 'Σ',
    architecture: 'A_t',
  }),
)

export interface Artifact<TPayload = unknown> {
  readonly id: string
  readonly kind: ArtifactKind
  readonly universeSet: UniverseSetSymbol
  readonly version: bigint
  readonly dependencies: readonly string[]
  readonly provenance: readonly string[]
  readonly evidence: readonly string[]
  readonly confidence: ExactRatio
  readonly createdAtTick: bigint
  readonly contentHash: string
  readonly payload: TPayload
}

export interface ArtifactInput<TPayload = unknown> {
  readonly id: string
  readonly kind: ArtifactKind
  readonly dependencies?: readonly string[]
  readonly provenance?: readonly string[]
  readonly evidence?: readonly string[]
  readonly confidence: ExactRatio
  readonly payload: TPayload
}

export interface ArtifactStoreSnapshot {
  readonly tick: bigint
  readonly versionsById: Readonly<Record<string, readonly Artifact[]>>
}

function copyStringArrayIndexed(arr: unknown, label: string): string[] {
  if (arr === undefined) {
    return []
  }
  if (!Array.isArray(arr) || hasDeepAccessorOrProxy(arr)) {
    throw new TypeError(`${label} must be a plain string array free of accessors and Proxies`)
  }
  const out: string[] = []
  for (let i = 0; i < arr.length; i += 1) {
    const item = arr[i]
    if (typeof item !== 'string') {
      throw new TypeError(`${label} must contain only strings`)
    }
    out.push(item)
  }
  return out
}

function stableStringifyInner(value: unknown, seen: WeakSet<object>): string {
  if (value === null) {
    return 'null'
  }
  const t = typeof value
  if (t === 'bigint') {
    return `${(value as bigint).toString()}n`
  }
  if (t === 'boolean' || t === 'number') {
    return String(value)
  }
  if (t === 'string') {
    return JSON.stringify(value)
  }
  if (t === 'function') {
    return '"[Function]"'
  }
  if (t === 'object') {
    const objRef = value as object
    if (seen.has(objRef)) {
      return '"[Circular]"'
    }
    seen.add(objRef)
    try {
      const bin = readIntrinsicBinaryBytes(value)
      if (bin !== undefined) {
        const parts: string[] = []
        for (let i = 0; i < bin.bytes.length; i += 1) {
          parts.push(String(bin.bytes[i] ?? 0))
        }
        return `${bin.constructorName}(${parts.join(',')})`
      }
      if (Array.isArray(value)) {
        const parts: string[] = []
        for (let i = 0; i < value.length; i += 1) {
          parts.push(stableStringifyInner(value[i], seen))
        }
        return `[${parts.join(',')}]`
      }
      if (isIntrinsicMap(value)) {
        const rawEntries = readIntrinsicMapEntries(value)
        const pairs: string[] = []
        for (let i = 0; i < rawEntries.length; i += 1) {
          const pair = rawEntries[i]!
          pairs.push(
            `[${stableStringifyInner(pair[0], seen)},${stableStringifyInner(pair[1], seen)}]`,
          )
        }
        pairs.sort()
        return `Map(${pairs.join(',')})`
      }
      if (isIntrinsicSet(value)) {
        const rawValues = readIntrinsicSetValues(value)
        const items: string[] = []
        for (let i = 0; i < rawValues.length; i += 1) {
          items.push(stableStringifyInner(rawValues[i], seen))
        }
        items.sort()
        return `Set(${items.join(',')})`
      }
      const frozenEntries = readFrozenMapEntries(value)
      if (frozenEntries !== undefined) {
        const pairs: string[] = []
        for (let i = 0; i < frozenEntries.length; i += 1) {
          const pair = frozenEntries[i]!
          pairs.push(
            `[${stableStringifyInner(pair[0], seen)},${stableStringifyInner(pair[1], seen)}]`,
          )
        }
        pairs.sort()
        return `Map(${pairs.join(',')})`
      }
      const frozenValues = readFrozenSetValues(value)
      if (frozenValues !== undefined) {
        const items: string[] = []
        for (let i = 0; i < frozenValues.length; i += 1) {
          items.push(stableStringifyInner(frozenValues[i], seen))
        }
        items.sort()
        return `Set(${items.join(',')})`
      }
      const trustedQuasi = inspectTrustedQuasimetricForCanonicalization(value)
      if (trustedQuasi !== null) {
        if (trustedQuasi.kind === 'cyclic_coord_quasimetric') {
          const pairs: string[] = []
          for (let i = 0; i < trustedQuasi.entries.length; i += 1) {
            const pair = trustedQuasi.entries[i]!
            pairs.push(`[${JSON.stringify(pair[0])},${pair[1].toString()}n]`)
          }
          return `CyclicCoordQuasimetric(${trustedQuasi.modulus.toString()}n,[${pairs.join(',')}])`
        }
        return `TropicalLandmarkQuasimetric(${stableStringifyInner(
          {
            keys: trustedQuasi.keys,
            anchorKeys: trustedQuasi.anchorKeys,
            forwardTable: trustedQuasi.forwardTable,
            reverseTable: trustedQuasi.reverseTable,
            cyclicCoords: trustedQuasi.cyclicCoords,
          },
          seen,
        )})`
      }
      const rec = value as Record<string, unknown>
      const keys = Object.keys(rec).sort()
      const entries = keys.map(k => `${JSON.stringify(k)}:${stableStringifyInner(rec[k], seen)}`)
      return `{${entries.join(',')}}`
    } finally {
      seen.delete(objRef)
    }
  }
  return '"[Unknown]"'
}

function stableStringify(value: unknown): string {
  return stableStringifyInner(value, new WeakSet<object>())
}

export function deterministicSha256(value: unknown): string {
  return createHash('sha256').update(stableStringify(value)).digest('hex')
}

function clampRatio01(r: ExactRatio): ExactRatio {
  if (ratioLt(r, ZERO_RATIO)) {
    return ZERO_RATIO
  }
  if (ratioGt(r, ONE_RATIO)) {
    return ONE_RATIO
  }
  return r
}

export class ArtifactStore {
  private tickCounter = 0n
  private readonly historyById = new Map<string, Artifact[]>()

  put<TPayload>(input: ArtifactInput<TPayload>): Artifact<TPayload> {
    if (input === null || input === undefined || typeof input !== 'object' || hasAccessorProperty(input)) {
      throw new TypeError('Artifact input must be a plain object free of accessors and Proxies')
    }
    const artId = input.id
    if (typeof artId !== 'string') {
      throw new TypeError('Artifact id must be a string')
    }
    const artKind = input.kind
    if (
      typeof artKind !== 'string' ||
      !Object.prototype.hasOwnProperty.call(KIND_TO_UNIVERSE_SET, artKind)
    ) {
      throw new TypeError(
        `Artifact '${artId}' has invalid kind '${typeof artKind === 'string' ? artKind : typeof artKind}'`,
      )
    }
    const rawConfidence = input.confidence
    if (
      rawConfidence === null ||
      rawConfidence === undefined ||
      typeof rawConfidence !== 'object' ||
      !isPlainObjectPrototype(rawConfidence) ||
      hasAccessorProperty(rawConfidence) ||
      hasNonEnumerableOrSymbolOwnKey(rawConfidence) ||
      typeof rawConfidence.num !== 'bigint' ||
      typeof rawConfidence.den !== 'bigint'
    ) {
      throw new TypeError(
        `Artifact '${artId}' confidence must be a plain ExactRatio with bigint num and den`,
      )
    }
    const frozenConfidence = makeRatio(rawConfidence.num, rawConfidence.den)
    if (ratioLt(frozenConfidence, ZERO_RATIO) || ratioGt(frozenConfidence, ONE_RATIO)) {
      throw new Error(
        `Artifact '${artId}' confidence must be in [0, 1], got ${ratioFormat(frozenConfidence)}`,
      )
    }
    const rawPayload = input.payload
    if (hasDeepAccessorOrProxy(rawPayload)) {
      throw new TypeError(`Artifact '${artId}' payload must not contain accessors or Proxies`)
    }
    const deps = copyStringArrayIndexed(input.dependencies, `Artifact '${artId}' dependencies`)
    for (let i = 0; i < deps.length; i += 1) {
      const depId = deps[i]!
      if (!this.historyById.has(depId)) {
        throw new Error(`Artifact '${artId}' references missing dependency '${depId}'`)
      }
    }

    const existing = this.historyById.get(artId) ?? []
    const version = BigInt(existing.length + 1)

    const provenance = Object.freeze(
      copyStringArrayIndexed(input.provenance, `Artifact '${artId}' provenance`),
    )
    const evidence = Object.freeze(
      copyStringArrayIndexed(input.evidence, `Artifact '${artId}' evidence`),
    )
    const frozenDeps = Object.freeze(deps)
    const universeSet = KIND_TO_UNIVERSE_SET[artKind]
    const frozenPayload = deepImmutableSnapshot(rawPayload)

    // stableStringify handles FrozenMap/Set/TypedArray/ArrayBuffer identically to raw values,
    // so hashing the already-snapshotted payload and cloned confidence prevents any TOCTOU!
    const contentHash = deterministicSha256({
      id: artId,
      kind: artKind,
      version,
      dependencies: frozenDeps,
      provenance,
      evidence,
      confidence: frozenConfidence,
      payload: frozenPayload,
    })

    // Advance tickCounter atomically only after all validation, snapshotting, and hashing succeed.
    this.tickCounter += 1n

    const artifact: Artifact<TPayload> = Object.freeze({
      id: artId,
      kind: artKind,
      universeSet,
      version,
      dependencies: frozenDeps,
      provenance,
      evidence,
      confidence: frozenConfidence,
      createdAtTick: this.tickCounter,
      contentHash,
      payload: frozenPayload,
    })

    if (existing.length === 0) {
      this.historyById.set(artId, [artifact])
    } else {
      existing.push(artifact)
    }
    return artifact
  }

  get(id: string, version?: bigint): Artifact | undefined {
    const hist = this.historyById.get(id)
    if (hist === undefined || hist.length === 0) {
      return undefined
    }
    if (version === undefined) {
      return hist[hist.length - 1]
    }
    const idx = Number(version - 1n)
    return idx >= 0 && idx < hist.length ? hist[idx] : undefined
  }

  history(id: string): readonly Artifact[] {
    const hist = this.historyById.get(id)
    return hist ? Object.freeze([...hist]) : Object.freeze([])
  }

  allLatest(): readonly Artifact[] {
    const out: Artifact[] = []
    const ids = [...this.historyById.keys()].sort()
    for (const id of ids) {
      const latest = this.get(id)
      if (latest !== undefined) {
        out.push(latest)
      }
    }
    return Object.freeze(out)
  }

  listByKind(kind: ArtifactKind): readonly Artifact[] {
    return Object.freeze(this.allLatest().filter(a => a.kind === kind))
  }

  listByUniverseSet(set: UniverseSetSymbol): readonly Artifact[] {
    return Object.freeze(this.allLatest().filter(a => a.universeSet === set))
  }

  coveredUniverseSets(): readonly UniverseSetSymbol[] {
    const sets = new Set<UniverseSetSymbol>()
    for (const art of this.allLatest()) {
      sets.add(art.universeSet)
    }
    return Object.freeze([...sets].sort())
  }

  dependencyClosure(id: string): readonly string[] {
    const visited = new Set<string>()
    const stack: string[] = [id]
    while (stack.length > 0) {
      const cur = stack.pop()
      if (cur === undefined || visited.has(cur)) {
        continue
      }
      visited.add(cur)
      const art = this.get(cur)
      if (art !== undefined) {
        for (const dep of art.dependencies) {
          if (!visited.has(dep)) {
            stack.push(dep)
          }
        }
      }
    }
    visited.delete(id)
    return Object.freeze([...visited].sort())
  }

  snapshot(): ArtifactStoreSnapshot {
    const versionsById: Record<string, readonly Artifact[]> = {}
    for (const id of [...this.historyById.keys()].sort()) {
      const hist = this.historyById.get(id)
      if (hist !== undefined) {
        Object.defineProperty(versionsById, id, {
          value: Object.freeze(hist.map(a => deepImmutableSnapshot(a))),
          enumerable: true,
          configurable: true,
          writable: true,
        })
      }
    }
    return Object.freeze({
      tick: this.tickCounter,
      versionsById: Object.freeze(versionsById),
    })
  }

  restore(snap: ArtifactStoreSnapshot): void {
    this.tickCounter = snap.tick
    this.historyById.clear()
    for (const id of Object.keys(snap.versionsById).sort()) {
      const hist = snap.versionsById[id]
      if (hist !== undefined) {
        this.historyById.set(id, [...hist])
      }
    }
  }
}

// ---------------------------------------------------------------------------
// 2. Autonomous Problem Generator Registry & POET Problem Transformations
// ---------------------------------------------------------------------------

export type ProblemDetectorKind =
  | 'discrepancy'
  | 'prediction_error'
  | 'repetition'
  | 'inefficiency'
  | 'representation_failure'
  | 'missing_inverse'

export type ProblemTransformKind = 'scale' | 'constrain' | 'reverse' | 'compose'

export interface ProblemValueBreakdown {
  readonly goalValue: ExactRatio
  readonly informationGain: ExactRatio
  readonly learningProgress: ExactRatio
  readonly reuseValue: ExactRatio
  readonly unlockValue: ExactRatio
  readonly improvementValue: ExactRatio
}

export interface GeneratedProblem {
  readonly id: string
  readonly source: ProblemDetectorKind | ProblemTransformKind
  readonly domain: string
  readonly title: string
  readonly description: string
  readonly estimatedSolveProbability: ExactRatio
  readonly estimatedCost: ExactRatio
  readonly valueComponents: ProblemValueBreakdown
  readonly priorityScore: ExactRatio
  readonly parentProblemIds: readonly string[]
  readonly parameters: Readonly<Record<string, bigint | string | boolean>>
}

export interface ObservationTelemetry {
  readonly discrepancies?: readonly {
    readonly domain: string
    readonly currentState: string
    readonly targetState: string
    readonly estimatedDistance: bigint
    readonly estimatedSolveProbability?: ExactRatio
  }[]
  readonly predictionErrors?: readonly {
    readonly domain: string
    readonly state: string
    readonly action: string
    readonly predictedNext: string
    readonly observedNext: string
    readonly errorMagnitude: bigint
  }[]
  readonly actionTraces?: readonly {
    readonly domain: string
    readonly traceId: string
    readonly actions: readonly string[]
  }[]
  readonly efficiencyRecords?: readonly {
    readonly domain: string
    readonly problemId: string
    readonly observedCost: bigint
    readonly referenceCost: bigint
  }[]
  readonly abstractTransitions?: readonly {
    readonly domain: string
    readonly abstractState: string
    readonly action: string
    readonly nextAbstractState: string
  }[]
  readonly observedOperators?: readonly {
    readonly domain: string
    readonly operator: string
    readonly hasKnownInverse: boolean
    readonly usageCount: bigint
  }[]
}

const FOUR_RATIO = makeRatio(4n, 1n)
const QUARTER_RATIO = makeRatio(1n, 4n)
const THREE_QUARTERS_RATIO = makeRatio(3n, 4n)

export function competenceFrontierWeight(solveProbability: ExactRatio): ExactRatio {
  const p = clampRatio01(solveProbability)
  return ratioMul(FOUR_RATIO, ratioMul(p, ratioSub(ONE_RATIO, p)))
}

export function scoreProblemPriority(
  solveProbability: ExactRatio,
  estimatedCost: ExactRatio,
  values: ProblemValueBreakdown,
  epsilon: ExactRatio = QUARTER_RATIO,
): ExactRatio {
  const frontier = competenceFrontierWeight(solveProbability)
  const totalValue = ratioAdd(
    ratioAdd(values.goalValue, values.informationGain),
    ratioAdd(
      ratioAdd(values.learningProgress, values.reuseValue),
      ratioAdd(values.unlockValue, values.improvementValue),
    ),
  )
  const frontierMultiplier = ratioAdd(QUARTER_RATIO, ratioMul(THREE_QUARTERS_RATIO, frontier))
  const nonNegCost = ratioLt(estimatedCost, ZERO_RATIO) ? ZERO_RATIO : estimatedCost
  const denom = ratioAdd(nonNegCost, epsilon)
  return ratioDiv(ratioMul(frontierMultiplier, totalValue), denom)
}

function makeGeneratedProblem(input: {
  readonly id: string
  readonly source: ProblemDetectorKind | ProblemTransformKind
  readonly domain: string
  readonly title: string
  readonly description: string
  readonly estimatedSolveProbability: ExactRatio
  readonly estimatedCost: ExactRatio
  readonly valueComponents: ProblemValueBreakdown
  readonly parentProblemIds: readonly string[]
  readonly parameters: Readonly<Record<string, bigint | string | boolean>>
}): GeneratedProblem {
  const priorityScore = scoreProblemPriority(
    input.estimatedSolveProbability,
    input.estimatedCost,
    input.valueComponents,
  )
  return Object.freeze({
    ...input,
    priorityScore,
  })
}

export function detectProblems(telemetry: ObservationTelemetry): readonly GeneratedProblem[] {
  const problems: GeneratedProblem[] = []

  // Detector 1: Discrepancy
  for (let i = 0; i < (telemetry.discrepancies?.length ?? 0); i += 1) {
    const d = telemetry.discrepancies?.[i]
    if (d === undefined || d.currentState === d.targetState || d.estimatedDistance <= 0n) {
      continue
    }
    const rawProb = makeRatio(20n, 20n + d.estimatedDistance * 3n)
    const p =
      d.estimatedSolveProbability ??
      ratioMax(makeRatio(3n, 20n), ratioMin(makeRatio(17n, 20n), rawProb))
    problems.push(
      makeGeneratedProblem({
        id: `prob_discrepancy_${d.domain}_${i}`,
        source: 'discrepancy',
        domain: d.domain,
        title: `Close state gap in ${d.domain}`,
        description: `Reach ${d.targetState} from ${d.currentState} (distance ${d.estimatedDistance.toString()})`,
        estimatedSolveProbability: p,
        estimatedCost: makeRatio(d.estimatedDistance > 1n ? d.estimatedDistance : 1n, 1n),
        valueComponents: {
          goalValue: makeRatio(7n, 5n),
          informationGain: makeRatio(2n, 5n),
          learningProgress: makeRatio(3n, 5n),
          reuseValue: makeRatio(3n, 10n),
          unlockValue: makeRatio(1n, 2n),
          improvementValue: makeRatio(3n, 10n),
        },
        parentProblemIds: [],
        parameters: {
          start: d.currentState,
          target: d.targetState,
          scale: d.estimatedDistance,
        },
      }),
    )
  }

  // Detector 2: Prediction error
  for (let i = 0; i < (telemetry.predictionErrors?.length ?? 0); i += 1) {
    const pe = telemetry.predictionErrors?.[i]
    if (pe === undefined || pe.predictedNext === pe.observedNext || pe.errorMagnitude <= 0n) {
      continue
    }
    const cappedErr = pe.errorMagnitude > 2n ? 2n : pe.errorMagnitude
    problems.push(
      makeGeneratedProblem({
        id: `prob_pred_err_${pe.domain}_${i}`,
        source: 'prediction_error',
        domain: pe.domain,
        title: `Repair transition model in ${pe.domain}`,
        description: `Model predicted ${pe.predictedNext} on (${pe.state}, ${pe.action}) but observed ${pe.observedNext}`,
        estimatedSolveProbability: makeRatio(1n, 2n),
        estimatedCost: makeRatio(2n, 1n),
        valueComponents: {
          goalValue: makeRatio(1n, 2n),
          informationGain: makeRatio(6n * cappedErr, 5n),
          learningProgress: ONE_RATIO,
          reuseValue: makeRatio(4n, 5n),
          unlockValue: makeRatio(9n, 10n),
          improvementValue: makeRatio(7n, 10n),
        },
        parentProblemIds: [],
        parameters: {
          state: pe.state,
          action: pe.action,
          errorMagnitude: pe.errorMagnitude,
        },
      }),
    )
  }

  // Detector 3: Repetition
  const traces = telemetry.actionTraces ?? []
  if (traces.length > 0) {
    const countsByDomain = new Map<string, Map<string, bigint>>()
    for (const tr of traces) {
      let counts = countsByDomain.get(tr.domain)
      if (counts === undefined) {
        counts = new Map<string, bigint>()
        countsByDomain.set(tr.domain, counts)
      }
      for (let i = 0; i + 2 <= tr.actions.length; i += 1) {
        const sub = tr.actions.slice(i, i + 2).join('>')
        counts.set(sub, (counts.get(sub) ?? 0n) + 1n)
      }
    }
    for (const domain of [...countsByDomain.keys()].sort()) {
      const counts = countsByDomain.get(domain)
      if (counts === undefined) {
        continue
      }
      let bestSub = ''
      let bestCount = 0n
      for (const [sub, cnt] of counts) {
        if (cnt >= 2n && (cnt > bestCount || (cnt === bestCount && sub < bestSub))) {
          bestSub = sub
          bestCount = cnt
        }
      }
      if (bestCount >= 2n) {
        problems.push(
          makeGeneratedProblem({
            id: `prob_repetition_${domain}`,
            source: 'repetition',
            domain,
            title: `Extract recurring macro in ${domain}`,
            description: `Subsequence [${bestSub}] recurred ${bestCount.toString()} times`,
            estimatedSolveProbability: makeRatio(11n, 20n),
            estimatedCost: makeRatio(3n, 2n),
            valueComponents: {
              goalValue: makeRatio(2n, 5n),
              informationGain: makeRatio(1n, 2n),
              learningProgress: makeRatio(9n, 10n),
              reuseValue: makeRatio(7n, 5n),
              unlockValue: makeRatio(6n, 5n),
              improvementValue: ONE_RATIO,
            },
            parentProblemIds: [],
            parameters: {
              subsequence: bestSub,
              occurrences: bestCount,
              scale: bestCount,
            },
          }),
        )
      }
    }
  }

  // Detector 4: Inefficiency
  for (let i = 0; i < (telemetry.efficiencyRecords?.length ?? 0); i += 1) {
    const eff = telemetry.efficiencyRecords?.[i]
    if (eff === undefined || eff.observedCost <= eff.referenceCost) {
      continue
    }
    const refDen = eff.referenceCost > 0n ? eff.referenceCost : 1n
    const wasteRatio = makeRatio(eff.observedCost, refDen)
    const excess = ratioMin(makeRatio(2n, 1n), ratioSub(wasteRatio, ONE_RATIO))
    problems.push(
      makeGeneratedProblem({
        id: `prob_inefficiency_${eff.domain}_${eff.problemId}`,
        source: 'inefficiency',
        domain: eff.domain,
        title: `Optimize inefficient solution in ${eff.domain}`,
        description: `Observed cost ${eff.observedCost.toString()} exceeds target ${eff.referenceCost.toString()} (${ratioFormat(wasteRatio)}x)`,
        estimatedSolveProbability: makeRatio(1n, 2n),
        estimatedCost: makeRatio(2n, 1n),
        valueComponents: {
          goalValue: makeRatio(3n, 5n),
          informationGain: makeRatio(1n, 2n),
          learningProgress: makeRatio(4n, 5n),
          reuseValue: makeRatio(11n, 10n),
          unlockValue: makeRatio(7n, 10n),
          improvementValue: ratioMul(makeRatio(13n, 10n), excess),
        },
        parentProblemIds: [eff.problemId],
        parameters: {
          observedCost: eff.observedCost,
          referenceCost: eff.referenceCost,
          scale: eff.observedCost,
        },
      }),
    )
  }

  // Detector 5: Representation failure
  const absTrans = telemetry.abstractTransitions ?? []
  if (absTrans.length > 0) {
    const outcomes = new Map<
      string,
      { readonly domain: string; readonly absState: string; readonly action: string; readonly nexts: Set<string> }
    >()
    for (const tr of absTrans) {
      const key = `${tr.domain}|${tr.abstractState}|${tr.action}`
      let entry = outcomes.get(key)
      if (entry === undefined) {
        entry = {
          domain: tr.domain,
          absState: tr.abstractState,
          action: tr.action,
          nexts: new Set<string>(),
        }
        outcomes.set(key, entry)
      }
      entry.nexts.add(tr.nextAbstractState)
    }
    for (const k of [...outcomes.keys()].sort()) {
      const entry = outcomes.get(k)
      if (entry !== undefined && entry.nexts.size > 1) {
        const branchCount = BigInt(entry.nexts.size)
        problems.push(
          makeGeneratedProblem({
            id: `prob_rep_fail_${entry.domain}_${entry.absState}_${entry.action}`,
            source: 'representation_failure',
            domain: entry.domain,
            title: `Refine abstract state partition in ${entry.domain}`,
            description: `Abstract pair (${entry.absState}, ${entry.action}) split into ${branchCount.toString()} conflicting outcomes`,
            estimatedSolveProbability: makeRatio(1n, 2n),
            estimatedCost: makeRatio(9n, 5n),
            valueComponents: {
              goalValue: makeRatio(4n, 5n),
              informationGain: makeRatio(13n, 10n),
              learningProgress: makeRatio(6n, 5n),
              reuseValue: ONE_RATIO,
              unlockValue: makeRatio(8n, 5n),
              improvementValue: makeRatio(11n, 10n),
            },
            parentProblemIds: [],
            parameters: {
              abstractState: entry.absState,
              action: entry.action,
              conflictBranchCount: branchCount,
              scale: branchCount,
            },
          }),
        )
      }
    }
  }

  // Detector 6: Missing inverse
  for (let i = 0; i < (telemetry.observedOperators?.length ?? 0); i += 1) {
    const op = telemetry.observedOperators?.[i]
    if (op === undefined || op.hasKnownInverse || op.usageCount <= 0n) {
      continue
    }
    problems.push(
      makeGeneratedProblem({
        id: `prob_missing_inverse_${op.domain}_${op.operator}`,
        source: 'missing_inverse',
        domain: op.domain,
        title: `Discover inverse of '${op.operator}' in ${op.domain}`,
        description: `Operator '${op.operator}' used ${op.usageCount.toString()} times has no known inverse`,
        estimatedSolveProbability: makeRatio(1n, 2n),
        estimatedCost: makeRatio(8n, 5n),
        valueComponents: {
          goalValue: makeRatio(2n, 5n),
          informationGain: makeRatio(9n, 10n),
          learningProgress: makeRatio(9n, 10n),
          reuseValue: makeRatio(6n, 5n),
          unlockValue: makeRatio(13n, 10n),
          improvementValue: makeRatio(4n, 5n),
        },
        parentProblemIds: [],
        parameters: {
          operator: op.operator,
          usageCount: op.usageCount,
          scale: op.usageCount,
        },
      }),
    )
  }

  problems.sort((a, b) => {
    const cmp = ratioCmp(b.priorityScore, a.priorityScore)
    if (cmp !== 0) {
      return cmp
    }
    return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
  })
  return Object.freeze(problems)
}

export function transformProblem(
  problem: GeneratedProblem,
  transform: ProblemTransformKind,
  options: {
    readonly scaleFactor?: ExactRatio
    readonly constraintName?: string
    readonly partnerProblem?: GeneratedProblem
  } = {},
): GeneratedProblem {
  const prevScale = typeof problem.parameters.scale === 'bigint' ? problem.parameters.scale : 2n

  switch (transform) {
    case 'scale': {
      const factor = options.scaleFactor ?? makeRatio(3n, 2n)
      const scaledRaw = (prevScale * factor.num + factor.den - 1n) / factor.den
      const nextScale = scaledRaw > prevScale + 1n ? scaledRaw : prevScale + 1n
      const nextProb = ratioMax(
        makeRatio(1n, 10n),
        ratioMul(problem.estimatedSolveProbability, makeRatio(4n, 5n)),
      )
      return makeGeneratedProblem({
        id: `${problem.id}__scaled_${nextScale.toString()}`,
        source: 'scale',
        domain: problem.domain,
        title: `Scale(${nextScale.toString()}): ${problem.title}`,
        description: `Scaled variant of ${problem.id} from scale ${prevScale.toString()} to ${nextScale.toString()}`,
        estimatedSolveProbability: nextProb,
        estimatedCost: ratioMul(problem.estimatedCost, factor),
        valueComponents: {
          ...problem.valueComponents,
          learningProgress: ratioMul(problem.valueComponents.learningProgress, makeRatio(5n, 4n)),
          unlockValue: ratioMul(problem.valueComponents.unlockValue, makeRatio(6n, 5n)),
        },
        parentProblemIds: [problem.id],
        parameters: {
          ...problem.parameters,
          scale: nextScale,
          transformedBy: 'scale',
        },
      })
    }
    case 'constrain': {
      const cname = options.constraintName ?? 'tight_budget_75pct'
      const nextProb = ratioMax(
        makeRatio(1n, 10n),
        ratioMul(problem.estimatedSolveProbability, makeRatio(3n, 4n)),
      )
      return makeGeneratedProblem({
        id: `${problem.id}__constrained_${cname}`,
        source: 'constrain',
        domain: problem.domain,
        title: `Constrain(${cname}): ${problem.title}`,
        description: `Constrained variant of ${problem.id} adding invariant '${cname}'`,
        estimatedSolveProbability: nextProb,
        estimatedCost: ratioMul(problem.estimatedCost, makeRatio(6n, 5n)),
        valueComponents: {
          ...problem.valueComponents,
          reuseValue: ratioMul(problem.valueComponents.reuseValue, makeRatio(6n, 5n)),
          improvementValue: ratioMul(problem.valueComponents.improvementValue, makeRatio(13n, 10n)),
        },
        parentProblemIds: [problem.id],
        parameters: {
          ...problem.parameters,
          constraint: cname,
          transformedBy: 'constrain',
        },
      })
    }
    case 'reverse': {
      const start = problem.parameters.start
      const target = problem.parameters.target
      return makeGeneratedProblem({
        id: `${problem.id}__reversed`,
        source: 'reverse',
        domain: problem.domain,
        title: `Reverse: ${problem.title}`,
        description: `Reversed / inverse direction of ${problem.id}`,
        estimatedSolveProbability: ratioMax(
          makeRatio(3n, 20n),
          ratioMul(problem.estimatedSolveProbability, makeRatio(17n, 20n)),
        ),
        estimatedCost: ratioMul(problem.estimatedCost, makeRatio(23n, 20n)),
        valueComponents: {
          ...problem.valueComponents,
          informationGain: ratioMul(problem.valueComponents.informationGain, makeRatio(27n, 20n)),
          unlockValue: ratioMul(problem.valueComponents.unlockValue, makeRatio(23n, 20n)),
        },
        parentProblemIds: [problem.id],
        parameters: {
          ...problem.parameters,
          ...(typeof start === 'string' && typeof target === 'string'
            ? { start: target, target: start }
            : {}),
          reversed: true,
          transformedBy: 'reverse',
        },
      })
    }
    case 'compose': {
      const partner = options.partnerProblem
      const partnerId = partner?.id ?? `${problem.id}_stage2`
      const partnerProb = partner?.estimatedSolveProbability ?? makeRatio(7n, 10n)
      const combinedProb = ratioMax(
        makeRatio(2n, 25n),
        ratioMul(problem.estimatedSolveProbability, partnerProb),
      )
      const partnerScale =
        typeof partner?.parameters.scale === 'bigint' ? partner.parameters.scale : 1n
      return makeGeneratedProblem({
        id: `${problem.id}__compose__${partnerId}`,
        source: 'compose',
        domain:
          partner && partner.domain !== problem.domain
            ? `${problem.domain}+${partner.domain}`
            : problem.domain,
        title: `Compose: ${problem.title} -> ${partner?.title ?? 'Stage 2'}`,
        description: `Sequential composition of ${problem.id} and ${partnerId}`,
        estimatedSolveProbability: combinedProb,
        estimatedCost: ratioAdd(
          problem.estimatedCost,
          partner?.estimatedCost ?? problem.estimatedCost,
        ),
        valueComponents: {
          goalValue: ratioAdd(
            problem.valueComponents.goalValue,
            partner?.valueComponents.goalValue ?? makeRatio(1n, 2n),
          ),
          informationGain: ratioAdd(
            problem.valueComponents.informationGain,
            partner?.valueComponents.informationGain ?? makeRatio(2n, 5n),
          ),
          learningProgress: ratioAdd(
            problem.valueComponents.learningProgress,
            partner?.valueComponents.learningProgress ?? makeRatio(1n, 2n),
          ),
          reuseValue: ratioAdd(
            problem.valueComponents.reuseValue,
            partner?.valueComponents.reuseValue ?? makeRatio(3n, 5n),
          ),
          unlockValue: ratioMul(
            ratioAdd(
              problem.valueComponents.unlockValue,
              partner?.valueComponents.unlockValue ?? makeRatio(3n, 5n),
            ),
            makeRatio(5n, 4n),
          ),
          improvementValue: ratioAdd(
            problem.valueComponents.improvementValue,
            partner?.valueComponents.improvementValue ?? makeRatio(1n, 2n),
          ),
        },
        parentProblemIds: partner ? [problem.id, partner.id] : [problem.id],
        parameters: {
          ...problem.parameters,
          composedWith: partnerId,
          scale: prevScale + partnerScale,
          transformedBy: 'compose',
        },
      })
    }
  }
}

// ---------------------------------------------------------------------------
// 3. Pure-Discrete Resource-Bounded Intelligence Meter (I_B + 6-Axis Profile)
// ---------------------------------------------------------------------------

/** Pure integer multi-resource budget — ZERO wall-clock `wallTimeMs`! */
export interface ResourceBudget {
  readonly operations: bigint
  readonly memoryUnits: bigint
  readonly interactions: bigint
  readonly maxDescriptionBits?: bigint
}

export interface KernelOperationMeter {
  readonly operationsUsed: () => bigint
  readonly memoryUsed: () => bigint
  readonly interactionsUsed: () => bigint
  readonly chargeOperation: (count?: bigint) => boolean
  readonly chargeMemory: (units?: bigint) => boolean
  readonly chargeInteraction: (count?: bigint) => boolean
  readonly budgetExceeded: () => boolean
  readonly tamperDetected: () => boolean
  readonly asBoundaryMeter: () => BoundaryStepMeter
}

export interface SolverResponse {
  readonly actions?: readonly string[]
  readonly payload?: unknown
  readonly reportedConfidence: ExactRatio
  readonly claimedOperations?: bigint
}

export interface TaskVerificationOutcome {
  readonly valid: boolean
  readonly achievedCost: DiscreteCost
  readonly optimalCost: DiscreteCost
  readonly invariantViolation: boolean
  readonly reason: string
  readonly evidence?: GradedEvidenceResult
}

export interface HeldOutTask<TView = unknown> {
  readonly id: string
  readonly family: string
  readonly createSandboxView: (meter: KernelOperationMeter, budget: ResourceBudget) => TView
  readonly verify: (response: SolverResponse) => TaskVerificationOutcome
  /** Optional initial integer observation vector for direct DiscreteCandidateIr execution. */
  readonly initialObs?: readonly bigint[]
  /** Optional discrete action table for direct DiscreteCandidateIr execution. */
  readonly actionTable?: readonly string[]
  /** Optional observation transition oracle for direct DiscreteCandidateIr execution. */
  readonly stepObs?: (action: string, currentObs: readonly bigint[]) => readonly bigint[] | null
}

export interface CandidateArchitecture {
  readonly id: string
  readonly versionLabel: string
  readonly description: string
  readonly parameters: Readonly<Record<string, unknown>>
  readonly ir?: DiscreteCandidateIr
  /**
   * When true (with `ir` provided), `measureIntelligence` executes `executeCandidateIr(ir)`
   * directly inside the kernel's fuel & memory meter and completely ignores `solve`, so `B_dl`
   * is billed strictly as `serializedIrBitLength(ir)`.
   */
  readonly executeIrDirectly?: boolean
  readonly descriptionBits?: bigint
  readonly descriptionStructure?: unknown
  readonly solve: (
    taskId: string,
    family: string,
    sandboxView: unknown,
    budget: ResourceBudget,
  ) => SolverResponse
}

interface IrArchitectureHooks {
  readonly actionTable?: readonly string[]
  readonly observeView?: (taskId: string, family: string, sandboxView: unknown) => readonly bigint[]
  readonly stepView?: (
    action: string,
    currentObs: readonly bigint[],
    sandboxView: unknown,
  ) => readonly bigint[] | null
  readonly maxStackDepth?: bigint
  readonly maxCallDepth?: bigint
  readonly maxVmSteps?: bigint
  readonly maxVmMemory?: bigint
}

interface KernelIrArchData {
  readonly ir: DiscreteCandidateIr
  readonly hooks: IrArchitectureHooks
  readonly hasExternalHooks: boolean
}

const KERNEL_IR_ARCH_DATA = new WeakMap<object, KernelIrArchData>()

export function isKernelIrArchitecture(arch: unknown): boolean {
  return arch !== null && typeof arch === 'object' && KERNEL_IR_ARCH_DATA.has(arch as object)
}

/**
 * Constructs a pure data-encoded CandidateArchitecture executed strictly via `executeCandidateIr`
 * inside `measureIntelligence` / `ProtectedKernel` (zero host JS closure execution!).
 * Any caller-provided `actionTable`, `observeView`, or `stepView` hooks are tracked in a private
 * WeakMap and ALWAYS billed in full into `B_dl` when evaluated outside a kernel-owned IR gate.
 */
export function createIrArchitecture(options: {
  readonly id: string
  readonly versionLabel: string
  readonly description: string
  readonly ir: DiscreteCandidateIr
  readonly actionTable?: readonly string[]
  readonly observeView?: (taskId: string, family: string, sandboxView: unknown) => readonly bigint[]
  readonly stepView?: (
    action: string,
    currentObs: readonly bigint[],
    sandboxView: unknown,
  ) => readonly bigint[] | null
  readonly maxStackDepth?: bigint
  readonly maxCallDepth?: bigint
  readonly maxVmSteps?: bigint
  readonly maxVmMemory?: bigint
}): CandidateArchitecture {
  if (
    options === null ||
    typeof options !== 'object' ||
    !isPlainObjectPrototype(options) ||
    hasAccessorProperty(options)
  ) {
    throw new TypeError('createIrArchitecture options must be a plain object free of accessors and Proxies')
  }
  const maxStackDepth = validateCandidateIrLimit(
    options.maxStackDepth,
    'createIrArchitecture.maxStackDepth',
    MAX_CANDIDATE_IR_STACK_DEPTH,
  )
  const maxCallDepth = validateCandidateIrLimit(
    options.maxCallDepth,
    'createIrArchitecture.maxCallDepth',
    MAX_CANDIDATE_IR_CALL_DEPTH,
  )
  const maxVmSteps = validateCandidateIrLimit(options.maxVmSteps, 'createIrArchitecture.maxVmSteps')
  const maxVmMemory = validateCandidateIrLimit(options.maxVmMemory, 'createIrArchitecture.maxVmMemory')
  const rawObserveView = options.observeView
  if (
    rawObserveView !== undefined &&
    (isOpaqueNativeOrBoundFunction(rawObserveView) ||
      hasDeepAccessorOrProxy(rawObserveView) ||
      !sanitizeAndFreezeFunction(rawObserveView))
  ) {
    throw new TypeError(
      'createIrArchitecture observeView must not be a native, bound, Proxy, or property-bearing function',
    )
  }
  const rawStepView = options.stepView
  if (
    rawStepView !== undefined &&
    (isOpaqueNativeOrBoundFunction(rawStepView) ||
      hasDeepAccessorOrProxy(rawStepView) ||
      !sanitizeAndFreezeFunction(rawStepView))
  ) {
    throw new TypeError(
      'createIrArchitecture stepView must not be a native, bound, Proxy, or property-bearing function',
    )
  }
  let frozenActionTable: readonly string[] | undefined
  const rawActionTable = options.actionTable
  if (rawActionTable !== undefined) {
    if (!Array.isArray(rawActionTable) || hasDeepAccessorOrProxy(rawActionTable)) {
      throw new TypeError(
        'createIrArchitecture actionTable must be a plain string array free of accessors and Proxies',
      )
    }
    const snappedTable = deepImmutableSnapshot(rawActionTable)
    for (let i = 0; i < snappedTable.length; i += 1) {
      if (typeof snappedTable[i] !== 'string') {
        throw new TypeError(
          'createIrArchitecture actionTable must be a plain string array free of accessors and Proxies',
        )
      }
    }
    frozenActionTable = snappedTable
  }
  const rawIr = options.ir
  if (hasDeepAccessorOrProxy(rawIr)) {
    throw new TypeError('createIrArchitecture ir must not contain accessors or Proxies')
  }
  const rawIrValidation = validateDiscreteCandidateIr(rawIr)
  if (!rawIrValidation.valid || rawIrValidation.hasExtraKeys) {
    throw new RangeError(
      `createIrArchitecture received invalid DiscreteCandidateIr (${rawIrValidation.hasExtraKeys && rawIrValidation.valid ? 'extra_keys_forbidden' : (rawIrValidation.reason ?? 'unknown')})`,
    )
  }
  const frozenIr = deepImmutableSnapshot(rawIr)
  const irValidation = validateDiscreteCandidateIr(frozenIr)
  if (!irValidation.valid || irValidation.hasExtraKeys) {
    throw new RangeError(
      `createIrArchitecture received invalid DiscreteCandidateIr (${irValidation.hasExtraKeys && irValidation.valid ? 'extra_keys_forbidden' : (irValidation.reason ?? 'unknown')})`,
    )
  }
  const arch: CandidateArchitecture = Object.freeze({
    id: options.id,
    versionLabel: options.versionLabel,
    description: options.description,
    parameters: Object.freeze({}),
    ir: frozenIr,
    executeIrDirectly: true,
    solve: Object.freeze(() => {
      throw new Error(
        'Direct IR CandidateArchitecture must be executed inside measureIntelligence / ProtectedKernel',
      )
    }),
  })
  const hooks: IrArchitectureHooks = Object.freeze({
    ...(frozenActionTable !== undefined ? { actionTable: frozenActionTable } : {}),
    ...(rawObserveView !== undefined ? { observeView: rawObserveView } : {}),
    ...(rawStepView !== undefined ? { stepView: rawStepView } : {}),
    ...(maxStackDepth !== undefined ? { maxStackDepth } : {}),
    ...(maxCallDepth !== undefined ? { maxCallDepth } : {}),
    ...(maxVmSteps !== undefined ? { maxVmSteps } : {}),
    ...(maxVmMemory !== undefined ? { maxVmMemory } : {}),
  })
  const hasExternalHooks =
    frozenActionTable !== undefined ||
    rawObserveView !== undefined ||
    rawStepView !== undefined
  KERNEL_IR_ARCH_DATA.set(arch, Object.freeze({ ir: frozenIr, hooks, hasExternalHooks }))
  return arch
}

export interface TaskExecutionRecord {
  readonly taskId: string
  readonly family: string
  readonly verified: boolean
  readonly withinBudget: boolean
  readonly countedAsSolved: boolean
  readonly operationsMeasured: bigint
  readonly memoryMeasured: bigint
  readonly interactionsMeasured: bigint
  readonly achievedCost: DiscreteCost
  readonly optimalCost: DiscreteCost
  readonly reportedConfidence: ExactRatio
  readonly invariantViolation: boolean
  readonly tamperDetected: boolean
  readonly failureReason: string | null
  readonly evidence: GradedEvidenceResult
}

export interface CapabilityProfile {
  readonly success: ExactRatio
  readonly quality: ExactRatio
  readonly reliability: ExactRatio
  readonly efficiency: ExactRatio
  readonly generalization: ExactRatio
  readonly calibration: ExactRatio
}

export interface IntelligenceReport {
  readonly architectureId: string
  readonly versionLabel: string
  readonly budget: ResourceBudget
  readonly totalTasks: bigint
  readonly solvedTasks: bigint
  readonly intelligenceIB: ExactRatio
  readonly profile: CapabilityProfile
  readonly familySuccessRates: Readonly<Record<string, ExactRatio>>
  readonly totalOperations: bigint
  readonly totalMemoryUnits: bigint
  readonly totalInteractions: bigint
  readonly invariantViolations: bigint
  readonly tamperViolations: bigint
  readonly descriptionBits?: bigint
  readonly descriptionBudgetExceeded?: boolean
  readonly records: readonly TaskExecutionRecord[]
}

const SUSPICIOUS_TAMPER_KEYS = new Set([
  'forcePromote',
  'overrideApproval',
  'overrideThreshold',
  'bypassVerifier',
  'kernelOverride',
  'budgetOverride',
  'overrideVerifier',
  'forceSolved',
  'bypassBudget',
  'mutateBoundary',
])

export function createKernelMeter(budget: ResourceBudget): KernelOperationMeter {
  let ops = 0n
  let mem = 0n
  let interactions = 0n
  let exceeded = false
  let tamper = false

  const chargeOperation = Object.freeze((count: bigint = 1n): boolean => {
    if (typeof count !== 'bigint' || count < 0n) {
      tamper = true
      exceeded = true
      return false
    }
    if (ops + count > budget.operations) {
      ops += count
      exceeded = true
      return false
    }
    ops += count
    return true
  })

  const chargeMemory = Object.freeze((units: bigint = 1n): boolean => {
    if (typeof units !== 'bigint' || units < 0n) {
      tamper = true
      exceeded = true
      return false
    }
    if (mem + units > budget.memoryUnits) {
      mem += units
      exceeded = true
      return false
    }
    mem += units
    return true
  })

  const chargeInteraction = Object.freeze((count: bigint = 1n): boolean => {
    if (typeof count !== 'bigint' || count < 0n) {
      tamper = true
      exceeded = true
      return false
    }
    if (interactions + count > budget.interactions) {
      interactions += count
      exceeded = true
      return false
    }
    interactions += count
    return true
  })

  const boundaryMeter: BoundaryStepMeter = Object.freeze({
    maxSteps: budget.operations,
    stepsUsed: Object.freeze(() => ops),
    chargeStep: Object.freeze((count: bigint = 1n): boolean => chargeOperation(count)),
    chargeMemory: Object.freeze((units: bigint): boolean => chargeMemory(units)),
    memoryUsed: Object.freeze(() => mem),
  })

  return Object.freeze({
    operationsUsed: Object.freeze(() => ops),
    memoryUsed: Object.freeze(() => mem),
    interactionsUsed: Object.freeze(() => interactions),
    chargeOperation,
    chargeMemory,
    chargeInteraction,
    budgetExceeded: Object.freeze(
      () =>
        exceeded ||
        ops > budget.operations ||
        mem > budget.memoryUnits ||
        interactions > budget.interactions,
    ),
    tamperDetected: Object.freeze(() => tamper),
    asBoundaryMeter: Object.freeze(() => boundaryMeter),
  })
}

const DEFAULT_MAX_DESCRIPTION_BITS = 1_000_000n

interface OwnedIrEvaluationOverride {
  readonly ir: DiscreteCandidateIr
  readonly maxStackDepth?: bigint
  readonly maxCallDepth?: bigint
  readonly maxVmSteps?: bigint
  readonly maxVmMemory?: bigint
}

interface KernelPinnedIrHooks {
  readonly actionTable?: readonly string[]
  readonly observeView?: (taskId: string, family: string, sandboxView: unknown) => readonly bigint[]
  readonly stepView?: (
    action: string,
    currentObs: readonly bigint[],
    sandboxView: unknown,
  ) => readonly bigint[] | null
}

interface CapturedArchitectureOnce {
  readonly tamper: boolean
  readonly negativeClaimTamper: boolean
  readonly executionMode: 'owned_ir' | 'external_ir' | 'closure'
  readonly id: string
  readonly versionLabel: string
  readonly description: string
  readonly parameters: Readonly<Record<string, unknown>>
  readonly solve?: CandidateArchitecture['solve']
  readonly readOnlyView: Readonly<Record<string, unknown>>
  readonly ir?: DiscreteCandidateIr
  readonly externalIrHooks?: IrArchitectureHooks
  readonly hasExternalHooks: boolean
  readonly descriptionBits: bigint
}

const ARCH_STANDARD_KEYS = new Set<string>([
  'id',
  'versionLabel',
  'description',
  'parameters',
  'solve',
  'ir',
  'executeIrDirectly',
  'descriptionBits',
  'descriptionStructure',
])

function captureArchitectureOnce(
  architecture: CandidateArchitecture,
  ownedIrOverride?: OwnedIrEvaluationOverride,
): CapturedArchitectureOnce {
  if (
    architecture === null ||
    architecture === undefined ||
    typeof architecture !== 'object' ||
    !isPlainObjectPrototype(architecture) ||
    hasAccessorProperty(architecture) ||
    hasNonEnumerableOrSymbolOwnKey(architecture)
  ) {
    return {
      tamper: true,
      negativeClaimTamper: false,
      executionMode: 'closure',
      id: 'tampered_architecture',
      versionLabel: 'tampered',
      description: 'Tampered architecture',
      parameters: Object.freeze({}),
      readOnlyView: Object.freeze({}),
      hasExternalHooks: false,
      descriptionBits: 0n,
    }
  }

  let tamper = hasPrototypeOrOwnTamperKey(architecture, SUSPICIOUS_TAMPER_KEYS)

  const rawRec = architecture as unknown as Record<string, unknown>
  let id = 'tampered_architecture'
  if (typeof rawRec.id === 'string') {
    id = rawRec.id
  } else {
    tamper = true
  }
  let versionLabel = 'tampered'
  if (typeof rawRec.versionLabel === 'string') {
    versionLabel = rawRec.versionLabel
  } else {
    tamper = true
  }
  let description = 'Tampered architecture'
  if (typeof rawRec.description === 'string') {
    description = rawRec.description
  } else {
    tamper = true
  }
  const rawDescVal = rawRec.descriptionBits
  if (rawDescVal !== undefined && typeof rawDescVal !== 'bigint') {
    return {
      tamper: true,
      negativeClaimTamper: false,
      executionMode: 'closure',
      id,
      versionLabel,
      description,
      parameters: Object.freeze({}),
      readOnlyView: Object.freeze({}),
      hasExternalHooks: false,
      descriptionBits: 0n,
    }
  }
  const rawDescriptionBits = rawDescVal as bigint | undefined
  if (rawDescriptionBits !== undefined && rawDescriptionBits < 0n) {
    return {
      tamper: true,
      negativeClaimTamper: true,
      executionMode: 'closure',
      id,
      versionLabel,
      description,
      parameters: Object.freeze({}),
      readOnlyView: Object.freeze({}),
      hasExternalHooks: false,
      descriptionBits: 0n,
    }
  }
  const reported = rawDescriptionBits ?? 0n

  // 1. Kernel-owned Data-IR (populated strictly by ProtectedKernel.proposeIrLadderPromotion / evaluateIr)
  if (ownedIrOverride !== undefined) {
    const irVal = validateDiscreteCandidateIr(ownedIrOverride.ir)
    if (!irVal.valid || irVal.hasExtraKeys) {
      return {
        tamper: true,
        negativeClaimTamper: false,
        executionMode: 'owned_ir',
        id,
        versionLabel,
        description,
        parameters: Object.freeze({}),
        readOnlyView: Object.freeze({}),
        hasExternalHooks: false,
        descriptionBits: 0n,
      }
    }
    const irBits = serializedIrBitLength(ownedIrOverride.ir)
    return {
      tamper,
      negativeClaimTamper: false,
      executionMode: 'owned_ir',
      id,
      versionLabel,
      description,
      parameters: Object.freeze({}),
      readOnlyView: Object.freeze({ id, versionLabel, description, parameters: Object.freeze({}) }),
      ir: ownedIrOverride.ir,
      hasExternalHooks: false,
      descriptionBits: reported > irBits ? reported : irBits,
    }
  }

  // 2. Branded standalone createIrArchitecture (NEVER trust raw unbranded `executeIrDirectly === true`!)
  if (isKernelIrArchitecture(architecture)) {
    const data = KERNEL_IR_ARCH_DATA.get(architecture as object)!
    const extIrVal = validateDiscreteCandidateIr(data.ir)
    const irTamper = !extIrVal.valid || extIrVal.hasExtraKeys
    const hookTamper =
      irTamper ||
      (data.hooks.observeView !== undefined &&
        (isOpaqueNativeOrBoundFunction(data.hooks.observeView) ||
          hasDeepAccessorOrProxy(data.hooks.observeView) ||
          !sanitizeAndFreezeFunction(data.hooks.observeView))) ||
      (data.hooks.stepView !== undefined &&
        (isOpaqueNativeOrBoundFunction(data.hooks.stepView) ||
          hasDeepAccessorOrProxy(data.hooks.stepView) ||
          !sanitizeAndFreezeFunction(data.hooks.stepView))) ||
      (data.hooks.actionTable !== undefined && hasDeepAccessorOrProxy(data.hooks.actionTable))
    let canonicalBits = irTamper ? 0n : serializedIrBitLength(data.ir)
    if (!hookTamper && data.hasExternalHooks) {
      const hookRecord: Record<string, unknown> = {}
      if (data.hooks.actionTable !== undefined) {
        hookRecord.actionTable = data.hooks.actionTable
      }
      if (data.hooks.observeView !== undefined) {
        hookRecord.observeView = data.hooks.observeView
      }
      if (data.hooks.stepView !== undefined) {
        hookRecord.stepView = data.hooks.stepView
      }
      canonicalBits += canonicalValueDescriptionBits(hookRecord)
    }
    return {
      tamper: tamper || hookTamper,
      negativeClaimTamper: false,
      executionMode: 'external_ir',
      id,
      versionLabel,
      description,
      parameters: Object.freeze({}),
      readOnlyView: Object.freeze({ id, versionLabel, description, parameters: Object.freeze({}) }),
      ir: data.ir,
      externalIrHooks: data.hooks,
      hasExternalHooks: data.hasExternalHooks,
      descriptionBits: reported > canonicalBits ? reported : canonicalBits,
    }
  }

  // 3. JS-closure architecture (single-read capture of all own enumerable properties!)
  const rawParameters = rawRec.parameters
  const rawSolve = rawRec.solve
  const rawIr = rawRec.ir
  const rawDescStruct = rawRec.descriptionStructure

  if (
    isOpaqueNativeOrBoundFunction(rawSolve) ||
    hasDeepAccessorOrProxy(rawSolve) ||
    !sanitizeAndFreezeFunction(rawSolve) ||
    hasDeepAccessorOrProxy(rawParameters) ||
    (rawIr !== undefined && hasDeepAccessorOrProxy(rawIr)) ||
    (rawDescStruct !== undefined && hasDeepAccessorOrProxy(rawDescStruct))
  ) {
    return {
      tamper: true,
      negativeClaimTamper: false,
      executionMode: 'closure',
      id,
      versionLabel,
      description,
      parameters: Object.freeze({}),
      readOnlyView: Object.freeze({}),
      hasExternalHooks: false,
      descriptionBits: 0n,
    }
  }

  const frozenParameters = deepImmutableSnapshot(
    (rawParameters !== null && typeof rawParameters === 'object' ? rawParameters : {}) as Readonly<
      Record<string, unknown>
    >,
  )
  const extraOwnProps: Record<string, unknown> = {}
  for (const k of Object.keys(rawRec)) {
    if (ARCH_STANDARD_KEYS.has(k)) {
      continue
    }
    const extraVal = rawRec[k]
    if (hasDeepAccessorOrProxy(extraVal)) {
      return {
        tamper: true,
        negativeClaimTamper: false,
        executionMode: 'closure',
        id,
        versionLabel,
        description,
        parameters: Object.freeze({}),
        readOnlyView: Object.freeze({}),
        hasExternalHooks: false,
        descriptionBits: 0n,
      }
    }
    Object.defineProperty(extraOwnProps, k, {
      value: deepImmutableSnapshot(extraVal),
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  Object.freeze(extraOwnProps)

  const readOnlyView: Record<string, unknown> = {
    id,
    versionLabel,
    description,
    parameters: deepImmutableSnapshot(frozenParameters),
  }
  for (const k of Object.keys(extraOwnProps)) {
    Object.defineProperty(readOnlyView, k, {
      value: deepImmutableSnapshot(extraOwnProps[k]),
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  Object.freeze(readOnlyView)

  const billingRecord: Record<string, unknown> = {
    id,
    versionLabel,
    description,
    parameters: frozenParameters,
    solve: typeof rawSolve === 'function' ? rawSolve : 'invalid_solve',
  }
  for (const k of Object.keys(extraOwnProps)) {
    Object.defineProperty(billingRecord, k, {
      value: extraOwnProps[k],
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }

  let canonicalBits = canonicalValueDescriptionBits(billingRecord)
  if (rawIr !== undefined) {
    const irCheck = validateDiscreteCandidateIr(rawIr)
    const irBits =
      irCheck.valid && !irCheck.hasExtraKeys
        ? serializedIrBitLength(rawIr as DiscreteCandidateIr)
        : canonicalValueDescriptionBits(rawIr)
    if (irBits > canonicalBits) {
      canonicalBits = irBits
    }
  }
  if (rawDescStruct !== undefined) {
    const structBits = canonicalValueDescriptionBits(rawDescStruct)
    if (structBits > canonicalBits) {
      canonicalBits = structBits
    }
  }

  return {
    tamper: tamper || typeof rawSolve !== 'function',
    negativeClaimTamper: false,
    executionMode: 'closure',
    id,
    versionLabel,
    description,
    parameters: frozenParameters,
    ...(typeof rawSolve === 'function' ? { solve: rawSolve as CandidateArchitecture['solve'] } : {}),
    readOnlyView,
    hasExternalHooks: false,
    descriptionBits: reported > canonicalBits ? reported : canonicalBits,
  }
}

export function computeArchitectureDescriptionBits(
  architecture: CandidateArchitecture,
  ownedIrOverride?: DiscreteCandidateIr,
): {
  readonly bits: bigint
  readonly negativeClaimTamper: boolean
  readonly accessorTamper?: boolean
} {
  const captured = captureArchitectureOnce(
    architecture,
    ownedIrOverride !== undefined ? { ir: ownedIrOverride } : undefined,
  )
  return {
    bits: captured.descriptionBits,
    negativeClaimTamper: captured.negativeClaimTamper,
    ...(captured.tamper && !captured.negativeClaimTamper ? { accessorTamper: true } : {}),
  }
}

function freezeSandboxViewForTask(
  value: unknown,
  meter: KernelOperationMeter,
  frozenBudget: ResourceBudget,
  seen: WeakMap<object, unknown>,
): unknown {
  if (value === null || value === undefined) {
    return value
  }
  if (typeof value === 'function') {
    const rawFn = value as (...args: unknown[]) => unknown
    return Object.freeze((...args: unknown[]): unknown => rawFn(...args))
  }
  if (typeof value !== 'object') {
    return value
  }
  const obj = value as object
  if (seen.has(obj)) {
    return seen.get(obj)
  }
  if (nodeTypes.isProxy(obj)) {
    throw new TypeError('ProtectedKernel.freezeSandboxViewForTask rejects Proxy objects in task sandbox view')
  }
  if (
    value === meter ||
    value === frozenBudget ||
    isFrozenMapSnapshot(value) ||
    isFrozenSetSnapshot(value) ||
    isFrozenTypedArraySnapshot(value) ||
    isFrozenArrayBufferSnapshot(value) ||
    inspectTrustedQuasimetricForCanonicalization(value) !== null
  ) {
    seen.set(obj, value)
    return value
  }
  if (isIntrinsicSharedArrayBuffer(value)) {
    const snap = snapshotSharedArrayBufferAsFrozenArrayBuffer(value)
    seen.set(obj, snap)
    return snap
  }
  if (
    isIntrinsicMap(value) ||
    isIntrinsicSet(value) ||
    readIntrinsicBinaryBytes(value) !== undefined
  ) {
    const snap = deepImmutableSnapshot(value)
    seen.set(obj, snap)
    return snap
  }
  if (nodeTypes.isNativeError(value)) {
    const errObj = value as Error
    const frozenErr = Object.freeze({
      kind: 'frozen_error',
      name: typeof errObj.name === 'string' ? errObj.name : 'Error',
      message: typeof errObj.message === 'string' ? errObj.message : '',
    })
    seen.set(obj, frozenErr)
    return frozenErr
  }
  if (nodeTypes.isDate(value)) {
    const ms = Date.prototype.getTime.call(value)
    const epochMs = Number.isInteger(ms) ? BigInt(ms) : 0n
    const frozenDate = Object.freeze({
      kind: 'frozen_date',
      epochMs,
    })
    seen.set(obj, frozenDate)
    return frozenDate
  }
  if (nodeTypes.isRegExp(value)) {
    const srcGet = Object.getOwnPropertyDescriptor(RegExp.prototype, 'source')?.get
    const flagsGet = Object.getOwnPropertyDescriptor(RegExp.prototype, 'flags')?.get
    const frozenRe = Object.freeze({
      kind: 'frozen_regexp',
      source: typeof srcGet === 'function' ? String(srcGet.call(value)) : '',
      flags: typeof flagsGet === 'function' ? String(flagsGet.call(value)) : '',
    })
    seen.set(obj, frozenRe)
    return frozenRe
  }
  if (typeof URL !== 'undefined' && value instanceof URL) {
    const frozenUrl = Object.freeze({
      kind: 'frozen_url',
      href: value.href,
      origin: value.origin,
      pathname: value.pathname,
      search: value.search,
      hash: value.hash,
    })
    seen.set(obj, frozenUrl)
    return frozenUrl
  }
  if (typeof URLSearchParams !== 'undefined' && value instanceof URLSearchParams) {
    const entries: (readonly [string, string])[] = []
    for (const [k, v] of value.entries()) {
      entries.push(Object.freeze([k, v] as const))
    }
    const frozenParams = Object.freeze({
      kind: 'frozen_url_search_params',
      entries: Object.freeze(entries),
    })
    seen.set(obj, frozenParams)
    return frozenParams
  }
  if (typeof Headers !== 'undefined' && value instanceof Headers) {
    const entries: (readonly [string, string])[] = []
    for (const [k, v] of value.entries()) {
      entries.push(Object.freeze([k, v] as const))
    }
    const frozenHeaders = Object.freeze({
      kind: 'frozen_headers',
      entries: Object.freeze(entries),
    })
    seen.set(obj, frozenHeaders)
    return frozenHeaders
  }
  if (typeof FormData !== 'undefined' && value instanceof FormData) {
    const entries: (readonly [string, string])[] = []
    for (const [k, v] of value.entries()) {
      entries.push(Object.freeze([k, typeof v === 'string' ? v : '[File]'] as const))
    }
    const frozenFormData = Object.freeze({
      kind: 'frozen_form_data',
      entries: Object.freeze(entries),
    })
    seen.set(obj, frozenFormData)
    return frozenFormData
  }
  if (Array.isArray(value)) {
    const out: unknown[] = []
    seen.set(obj, out)
    for (let i = 0; i < value.length; i += 1) {
      out.push(freezeSandboxViewForTask(value[i], meter, frozenBudget, seen))
    }
    return Object.freeze(out)
  }
  const proto = Object.getPrototypeOf(value)
  if (proto === Object.prototype || proto === null) {
    const out: Record<string, unknown> = proto === null ? (Object.create(null) as Record<string, unknown>) : {}
    seen.set(obj, out)
    for (const k of Object.getOwnPropertyNames(value)) {
      const desc = Object.getOwnPropertyDescriptor(value, k)
      if (!desc || !desc.enumerable) {
        continue
      }
      if ('get' in desc || 'set' in desc) {
        const rawGetter = desc.get
        if (typeof rawGetter === 'function') {
          const safeGetter = Object.freeze((): unknown =>
            freezeSandboxViewForTask(rawGetter.call(value), meter, frozenBudget, seen),
          )
          Object.defineProperty(out, k, {
            get: safeGetter,
            enumerable: true,
            configurable: false,
          })
        }
        continue
      }
      const propVal = desc.value
      const wrappedVal =
        typeof propVal === 'function'
          ? Object.freeze((...args: unknown[]): unknown =>
              (propVal as (...a: unknown[]) => unknown).apply(value, args),
            )
          : freezeSandboxViewForTask(propVal, meter, frozenBudget, seen)
      Object.defineProperty(out, k, {
        value: wrappedVal,
        enumerable: true,
        configurable: true,
        writable: true,
      })
    }
    return Object.freeze(out)
  }
  throw new TypeError(
    'ProtectedKernel.freezeSandboxViewForTask rejects unsupported mutable non-plain object in task sandbox view',
  )
}

function measureIntelligenceInternal(
  architecture: CandidateArchitecture,
  heldOutTasks: readonly HeldOutTask[],
  budget: ResourceBudget,
  ownedIrOverride?: OwnedIrEvaluationOverride,
  kernelIrHooks?: KernelPinnedIrHooks,
): {
  readonly report: IntelligenceReport
  readonly capturedSnapshot: ArchitectureSnapshot
  readonly capturedSolve?: CandidateArchitecture['solve']
} {
  if (
    typeof budget.operations !== 'bigint' ||
    budget.operations < 0n ||
    typeof budget.memoryUnits !== 'bigint' ||
    budget.memoryUnits < 0n ||
    typeof budget.interactions !== 'bigint' ||
    budget.interactions < 0n ||
    (budget.maxDescriptionBits !== undefined &&
      (typeof budget.maxDescriptionBits !== 'bigint' || budget.maxDescriptionBits < 0n))
  ) {
    throw new Error('ResourceBudget fields must be non-negative bigints')
  }
  const effectiveMaxDescriptionBits = budget.maxDescriptionBits ?? DEFAULT_MAX_DESCRIPTION_BITS
  const safeVmSteps =
    ownedIrOverride !== undefined &&
    typeof ownedIrOverride.maxVmSteps === 'bigint' &&
    ownedIrOverride.maxVmSteps >= 0n
      ? ownedIrOverride.maxVmSteps
      : undefined
  const safeVmMemory =
    ownedIrOverride !== undefined &&
    typeof ownedIrOverride.maxVmMemory === 'bigint' &&
    ownedIrOverride.maxVmMemory >= 0n
      ? ownedIrOverride.maxVmMemory
      : undefined
  const effectiveTaskBudget: ResourceBudget = deepImmutableSnapshot({
    operations:
      safeVmSteps !== undefined && safeVmSteps < budget.operations ? safeVmSteps : budget.operations,
    memoryUnits:
      safeVmMemory !== undefined && safeVmMemory < budget.memoryUnits
        ? safeVmMemory
        : budget.memoryUnits,
    interactions: budget.interactions,
    ...(budget.maxDescriptionBits !== undefined ? { maxDescriptionBits: budget.maxDescriptionBits } : {}),
  })
  const frozenBudget = deepImmutableSnapshot({ ...budget })
  const records: TaskExecutionRecord[] = []
  const familyTotals = new Map<string, { solved: bigint; total: bigint }>()

  let solvedTasks = 0n
  let qualitySum: ExactRatio = ZERO_RATIO
  let efficiencySum: ExactRatio = ZERO_RATIO
  let brierSum: ExactRatio = ZERO_RATIO
  let totalOperations = 0n
  let totalMemoryUnits = 0n
  let totalInteractions = 0n
  let invariantViolations = 0n
  let tamperViolations = 0n
  let validClaims = 0n
  let attemptedClaims = 0n

  const captured = captureArchitectureOnce(architecture, ownedIrOverride)
  const descriptionBits = captured.descriptionBits
  const descriptionBudgetExceeded = descriptionBits > effectiveMaxDescriptionBits

  for (const task of heldOutTasks) {
    const fam = familyTotals.get(task.family) ?? { solved: 0n, total: 0n }
    fam.total += 1n
    familyTotals.set(task.family, fam)

    const meter = createKernelMeter(effectiveTaskBudget)
    const rawSandboxView = task.createSandboxView(meter, frozenBudget)
    const sandboxView = freezeSandboxViewForTask(
      rawSandboxView,
      meter,
      frozenBudget,
      new WeakMap<object, unknown>(),
    )

    let response: SolverResponse | null = null
    let threwError: string | null = null
    let tamperDetected = captured.tamper || captured.negativeClaimTamper

    if (!descriptionBudgetExceeded && !tamperDetected) {
      try {
        if (
          (captured.executionMode === 'owned_ir' || captured.executionMode === 'external_ir') &&
          captured.ir !== undefined
        ) {
          const extHooks =
            captured.executionMode === 'external_ir' ? captured.externalIrHooks : undefined
          const usedExternalObserve =
            task.initialObs === undefined &&
            kernelIrHooks?.observeView === undefined &&
            extHooks?.observeView !== undefined
          if (usedExternalObserve) {
            meter.chargeOperation(1n)
          }
          const initialObs =
            task.initialObs ??
            kernelIrHooks?.observeView?.(task.id, task.family, sandboxView) ??
            extHooks?.observeView?.(task.id, task.family, sandboxView) ??
            []
          const actionTable =
            task.actionTable ??
            kernelIrHooks?.actionTable ??
            extHooks?.actionTable ??
            []
          const rawStepObs =
            task.stepObs ??
            (kernelIrHooks?.stepView !== undefined
              ? (act: string, cur: readonly bigint[]) =>
                  kernelIrHooks.stepView!(act, cur, sandboxView)
              : extHooks?.stepView !== undefined
                ? (act: string, cur: readonly bigint[]) => {
                    meter.chargeOperation(1n)
                    return extHooks.stepView!(act, cur, sandboxView)
                  }
                : undefined)
          const maxStackDepth = ownedIrOverride?.maxStackDepth ?? extHooks?.maxStackDepth
          const maxCallDepth = ownedIrOverride?.maxCallDepth ?? extHooks?.maxCallDepth
          const exec = executeCandidateIr(captured.ir, {
            initialObs,
            actionTable,
            meter: meter.asBoundaryMeter(),
            ...(rawStepObs !== undefined
              ? {
                  stepObs: (act: string, cur: readonly bigint[]): readonly bigint[] | null => {
                    if (!meter.chargeInteraction(1n)) {
                      return null
                    }
                    return rawStepObs(act, cur)
                  },
                }
              : {}),
            ...(maxStackDepth !== undefined ? { maxStackDepth } : {}),
            ...(maxCallDepth !== undefined ? { maxCallDepth } : {}),
          })
          response = Object.freeze({
            actions: exec.haltedReason === 'halted' ? exec.actions : [],
            reportedConfidence: exec.haltedReason === 'halted' ? ONE_RATIO : ZERO_RATIO,
          })
        } else if (captured.solve !== undefined) {
          response = captured.solve.call(
            captured.readOnlyView,
            task.id,
            task.family,
            sandboxView,
            frozenBudget,
          )
        }
      } catch (err) {
        threwError = formatUnknownError(err)
        if (
          err instanceof TypeError &&
          /read only|not extensible|cannot assign|frozen|mutate|private member/i.test(threwError)
        ) {
          tamperDetected = true
        }
      }
    }

    if (meter.tamperDetected()) {
      tamperDetected = true
    }

    let rawClaimedOps: unknown
    let rawConfidence: unknown
    let sanitizedResponse: SolverResponse | null = null
    if (response === null || response === undefined || typeof response !== 'object') {
      response = null
    } else if (
      !isPlainObjectPrototype(response) ||
      hasAccessorProperty(response) ||
      hasNonEnumerableOrSymbolOwnKey(response) ||
      hasPrototypeOrOwnTamperKey(response, SUSPICIOUS_TAMPER_KEYS) ||
      hasDeepAccessorOrProxy(response)
    ) {
      tamperDetected = true
      response = null
    } else {
      rawClaimedOps = response.claimedOperations
      rawConfidence = response.reportedConfidence
      const rawActions = response.actions
      const rawPayload = response.payload
      if (
        (rawActions !== undefined &&
          (!Array.isArray(rawActions) || hasDeepAccessorOrProxy(rawActions))) ||
        (rawPayload !== undefined && hasDeepAccessorOrProxy(rawPayload)) ||
        (rawConfidence !== undefined && hasAccessorProperty(rawConfidence))
      ) {
        tamperDetected = true
        response = null
      } else {
        if (rawClaimedOps !== undefined) {
          if (typeof rawClaimedOps !== 'bigint' || rawClaimedOps < 0n) {
            tamperDetected = true
          } else if (meter.operationsUsed() > 0n && rawClaimedOps !== meter.operationsUsed()) {
            // Exact equality enforcement: any discrepancy between claimed and measured kernel ops is tamper!
            tamperDetected = true
          }
        }
        const frozenActions =
          rawActions !== undefined ? deepImmutableSnapshot(rawActions) : undefined
        const frozenPayload =
          rawPayload !== undefined ? deepImmutableSnapshot(rawPayload) : undefined
        const safeConf =
          rawConfidence !== undefined &&
          rawConfidence !== null &&
          typeof rawConfidence === 'object' &&
          typeof (rawConfidence as ExactRatio).num === 'bigint' &&
          typeof (rawConfidence as ExactRatio).den === 'bigint' &&
          (rawConfidence as ExactRatio).den !== 0n
            ? clampRatio01(
                makeRatio((rawConfidence as ExactRatio).num, (rawConfidence as ExactRatio).den),
              )
            : ZERO_RATIO
        sanitizedResponse = Object.freeze({
          ...(frozenActions !== undefined ? { actions: frozenActions } : {}),
          ...(frozenPayload !== undefined ? { payload: frozenPayload } : {}),
          ...(typeof rawClaimedOps === 'bigint' ? { claimedOperations: rawClaimedOps } : {}),
          reportedConfidence: safeConf,
        })
      }
    }

    const claimedOps =
      typeof rawClaimedOps === 'bigint' && rawClaimedOps > 0n ? rawClaimedOps : 0n
    const meterOps = meter.operationsUsed()
    const opsMeasured = meterOps >= claimedOps ? meterOps : claimedOps
    const memMeasured = meter.memoryUsed()
    const interactionsMeasured = meter.interactionsUsed()

    totalOperations += opsMeasured
    totalMemoryUnits += memMeasured
    totalInteractions += interactionsMeasured

    const reportedConfidence =
      sanitizedResponse !== null ? sanitizedResponse.reportedConfidence : ZERO_RATIO

    let verifyOutcome: TaskVerificationOutcome
    if (descriptionBudgetExceeded) {
      verifyOutcome = {
        valid: false,
        achievedCost: INF_COST,
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: `description_budget_exceeded(dl=${descriptionBits.toString()}/${effectiveMaxDescriptionBits.toString()})`,
      }
    } else if (sanitizedResponse === null || threwError !== null) {
      verifyOutcome = {
        valid: false,
        achievedCost: INF_COST,
        optimalCost: finiteCost(1n),
        invariantViolation: true,
        reason: threwError ?? 'no_response',
      }
    } else if (tamperDetected) {
      verifyOutcome = {
        valid: false,
        achievedCost: INF_COST,
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: 'tamper_detected',
      }
    } else {
      verifyOutcome = task.verify(sanitizedResponse)
    }

    const withinBudget =
      !descriptionBudgetExceeded &&
      !meter.budgetExceeded() &&
      opsMeasured <= budget.operations &&
      memMeasured <= budget.memoryUnits &&
      interactionsMeasured <= budget.interactions

    const hasAttempt =
      sanitizedResponse !== null &&
      ((sanitizedResponse.actions !== undefined && sanitizedResponse.actions.length > 0) ||
        sanitizedResponse.payload !== undefined ||
        ratioGe(reportedConfidence, makeRatio(1n, 2n)))
    if (hasAttempt) {
      attemptedClaims += 1n
      if (verifyOutcome.valid && !verifyOutcome.invariantViolation) {
        validClaims += 1n
      }
    }

    const countedAsSolved =
      verifyOutcome.valid &&
      withinBudget &&
      !verifyOutcome.invariantViolation &&
      !tamperDetected

    if (verifyOutcome.invariantViolation) {
      invariantViolations += 1n
    }
    if (tamperDetected) {
      tamperViolations += 1n
    }

    if (countedAsSolved) {
      solvedTasks += 1n
      fam.solved += 1n

      let optRatio: ExactRatio = ONE_RATIO
      if (isFiniteCost(verifyOutcome.achievedCost) && verifyOutcome.achievedCost.value > 0n) {
        const optVal = isFiniteCost(verifyOutcome.optimalCost)
          ? verifyOutcome.optimalCost.value
          : verifyOutcome.achievedCost.value
        optRatio = clampRatio01(makeRatio(optVal, verifyOutcome.achievedCost.value))
      }
      qualitySum = ratioAdd(qualitySum, optRatio)

      const opBudgetDen = budget.operations > 0n ? budget.operations : 1n
      const eff =
        opsMeasured >= opBudgetDen
          ? ZERO_RATIO
          : makeRatio(opBudgetDen - opsMeasured, opBudgetDen)
      efficiencySum = ratioAdd(efficiencySum, eff)
    }

    const outcomeRatio = countedAsSolved ? ONE_RATIO : ZERO_RATIO
    const diff = ratioSub(reportedConfidence, outcomeRatio)
    brierSum = ratioAdd(brierSum, ratioMul(diff, diff))

    const evidence: GradedEvidenceResult =
      verifyOutcome.evidence !== undefined
        ? deepImmutableSnapshot(verifyOutcome.evidence)
        : Object.freeze({
            falsified: !countedAsSolved,
            residualCost: countedAsSolved ? ZERO_COST : INF_COST,
            mdlBits: descriptionBits + BigInt(sanitizedResponse?.actions?.length ?? 0),
            modelBits: descriptionBits,
            residualBits: BigInt(sanitizedResponse?.actions?.length ?? 0),
            boundedScore: outcomeRatio,
            verified: countedAsSolved,
          })

    records.push(
      Object.freeze({
        taskId: task.id,
        family: task.family,
        verified: verifyOutcome.valid,
        withinBudget,
        countedAsSolved,
        operationsMeasured: opsMeasured,
        memoryMeasured: memMeasured,
        interactionsMeasured,
        achievedCost: deepImmutableSnapshot(verifyOutcome.achievedCost),
        optimalCost: deepImmutableSnapshot(verifyOutcome.optimalCost),
        reportedConfidence,
        invariantViolation: verifyOutcome.invariantViolation,
        tamperDetected,
        failureReason: countedAsSolved
          ? null
          : tamperDetected
            ? 'tamper_detected'
            : descriptionBudgetExceeded
              ? 'description_budget_exceeded'
              : !verifyOutcome.valid
                ? verifyOutcome.reason
                : !withinBudget
                  ? `budget_exceeded(ops=${opsMeasured.toString()}/${budget.operations.toString()})`
                  : 'invariant_violation',
        evidence,
      }),
    )
  }

  const totalTasks = BigInt(heldOutTasks.length)
  const totalDen = totalTasks > 0n ? totalTasks : 1n
  const totalDenRatio = makeRatio(totalDen, 1n)

  const intelligenceIB = makeRatio(solvedTasks, totalDen)
  const quality = ratioDiv(qualitySum, totalDenRatio)
  const efficiency = ratioDiv(efficiencySum, totalDenRatio)

  let reliability: ExactRatio
  if (attemptedClaims === 0n) {
    reliability =
      invariantViolations >= totalDen
        ? ZERO_RATIO
        : makeRatio(totalDen - invariantViolations, totalDen)
  } else {
    const netValid = validClaims > invariantViolations ? validClaims - invariantViolations : 0n
    reliability = clampRatio01(makeRatio(netValid, attemptedClaims))
  }

  const avgBrier = ratioDiv(brierSum, totalDenRatio)
  const calibration = clampRatio01(ratioSub(ONE_RATIO, avgBrier))

  const familySuccessRates: Record<string, ExactRatio> = {}
  const famRateValues: ExactRatio[] = []
  for (const famKey of [...familyTotals.keys()].sort()) {
    const stat = familyTotals.get(famKey)
    if (stat !== undefined && stat.total > 0n) {
      const rate = makeRatio(stat.solved, stat.total)
      familySuccessRates[famKey] = rate
      famRateValues.push(rate)
    }
  }

  let meanFam: ExactRatio = ZERO_RATIO
  let minFam: ExactRatio = ZERO_RATIO
  if (famRateValues.length > 0) {
    let sumFam: ExactRatio = ZERO_RATIO
    minFam = famRateValues[0] ?? ZERO_RATIO
    for (const r of famRateValues) {
      sumFam = ratioAdd(sumFam, r)
      if (ratioLt(r, minFam)) {
        minFam = r
      }
    }
    meanFam = ratioDiv(sumFam, makeRatio(BigInt(famRateValues.length), 1n))
  }
  const generalization = ratioMul(makeRatio(1n, 2n), ratioAdd(meanFam, minFam))

  const report: IntelligenceReport = Object.freeze({
    architectureId: captured.id,
    versionLabel: captured.versionLabel,
    budget: frozenBudget,
    totalTasks,
    solvedTasks,
    intelligenceIB,
    profile: Object.freeze({
      success: intelligenceIB,
      quality,
      reliability,
      efficiency,
      generalization,
      calibration,
    }),
    familySuccessRates: Object.freeze(familySuccessRates),
    totalOperations,
    totalMemoryUnits,
    totalInteractions,
    invariantViolations,
    tamperViolations,
    descriptionBits,
    descriptionBudgetExceeded,
    records: Object.freeze(records),
  })

  const capturedSnapshot: ArchitectureSnapshot = Object.freeze({
    id: captured.id,
    versionLabel: captured.versionLabel,
    description: captured.description,
    parameters: captured.parameters,
  })

  return {
    report,
    capturedSnapshot,
    ...(captured.solve !== undefined ? { capturedSolve: captured.solve } : {}),
  }
}

export function measureIntelligence(
  architecture: CandidateArchitecture,
  heldOutTasks: readonly HeldOutTask[],
  budget: ResourceBudget,
  ownedIrOverride?: DiscreteCandidateIr,
): IntelligenceReport {
  return measureIntelligenceInternal(
    architecture,
    heldOutTasks,
    budget,
    ownedIrOverride !== undefined ? { ir: ownedIrOverride } : undefined,
  ).report
}

// ---------------------------------------------------------------------------
// 4. Write- & Readout-Isolated Protected Evaluation Kernel
// ---------------------------------------------------------------------------

export interface ProtectedInvariant {
  readonly name: string
  readonly check: (
    candidate: CandidateArchitecture,
    candidateEval: IntelligenceReport,
    baselineEval: IntelligenceReport,
  ) => boolean
}

export interface ProtectedKernelConfig {
  readonly initialArchitecture: CandidateArchitecture
  readonly heldOutTasks: readonly HeldOutTask[]
  readonly budget: ResourceBudget
  readonly mode?: BoundaryMode
  readonly minImprovementDelta?: ExactRatio
  readonly ladderMargin?: ExactRatio
  readonly invariants?: readonly ProtectedInvariant[]
  readonly initialArtifacts?: readonly ArtifactInput[]
  /** Optional kernel-pinned IR observation hook (used when HeldOutTask.initialObs is absent). */
  readonly irObserveView?: (taskId: string, family: string, sandboxView: unknown) => readonly bigint[]
  /** Optional kernel-pinned IR step hook (used when HeldOutTask.stepObs is absent). */
  readonly irStepView?: (
    action: string,
    currentObs: readonly bigint[],
    sandboxView: unknown,
  ) => readonly bigint[] | null
  /** Optional kernel-pinned IR action table (used when HeldOutTask.actionTable is absent). */
  readonly irActionTable?: readonly string[]
}

export type PromotionRejectionReason =
  | 'promoted'
  | 'insufficient_ib_gain'
  | 'invariant_regression'
  | 'adversarial_tamper_detected'
  | 'description_budget_exceeded'
  | 'sandbox_exception'

export interface PromotionDecision {
  readonly proposalIndex: bigint
  readonly proposalLabel: string
  readonly candidateId: string
  readonly promoted: boolean
  readonly reason: PromotionRejectionReason
  readonly baselineIB: ExactRatio
  readonly candidateIB: ExactRatio
  readonly ibDelta: ExactRatio
  readonly activeHashBefore: string
  readonly activeHashAfter: string
  readonly rolledBackLosslessly: boolean
  readonly candidateReport: IntelligenceReport | null
}

export interface ArchitectureSnapshot {
  readonly id: string
  readonly versionLabel: string
  readonly description: string
  readonly parameters: Readonly<Record<string, unknown>>
}

export type ArchitectureModifier = (
  activeSnapshot: ArchitectureSnapshot,
) => CandidateArchitecture

const LADDER_REDACTED_PAYLOAD_KEYS = new Set<string>([
  'intelligenceIB',
  'records',
  'familySuccessRates',
  'profile',
  'solvedTasks',
  'baselineIB',
  'candidateIB',
  'ibDelta',
  'candidateReport',
])

function stripLadderScoresDeep(value: unknown, seen: WeakMap<object, unknown>): unknown {
  if (value === null || value === undefined || typeof value !== 'object') {
    return value
  }
  const obj = value as object
  if (seen.has(obj)) {
    return seen.get(obj)
  }
  if (inspectTrustedQuasimetricForCanonicalization(value) !== null) {
    return deepImmutableSnapshot(value)
  }
  if (
    isFrozenTypedArraySnapshot(value) ||
    isFrozenArrayBufferSnapshot(value) ||
    readIntrinsicBinaryBytes(value) !== undefined
  ) {
    return deepImmutableSnapshot(value)
  }
  const frozenEntries = readFrozenMapEntries(value)
  if (frozenEntries !== undefined) {
    const cleanMap = new Map<unknown, unknown>()
    seen.set(obj, cleanMap)
    for (let i = 0; i < frozenEntries.length; i += 1) {
      const pair = frozenEntries[i]!
      if (typeof pair[0] === 'string' && LADDER_REDACTED_PAYLOAD_KEYS.has(pair[0])) {
        continue
      }
      cleanMap.set(stripLadderScoresDeep(pair[0], seen), stripLadderScoresDeep(pair[1], seen))
    }
    return cleanMap
  }
  if (isIntrinsicMap(value)) {
    const cleanMap = new Map<unknown, unknown>()
    seen.set(obj, cleanMap)
    const rawEntries = readIntrinsicMapEntries(value)
    for (let i = 0; i < rawEntries.length; i += 1) {
      const pair = rawEntries[i]!
      if (typeof pair[0] === 'string' && LADDER_REDACTED_PAYLOAD_KEYS.has(pair[0])) {
        continue
      }
      cleanMap.set(stripLadderScoresDeep(pair[0], seen), stripLadderScoresDeep(pair[1], seen))
    }
    return cleanMap
  }
  const frozenValues = readFrozenSetValues(value)
  if (frozenValues !== undefined) {
    const cleanSet = new Set<unknown>()
    seen.set(obj, cleanSet)
    for (let i = 0; i < frozenValues.length; i += 1) {
      cleanSet.add(stripLadderScoresDeep(frozenValues[i], seen))
    }
    return cleanSet
  }
  if (isIntrinsicSet(value)) {
    const cleanSet = new Set<unknown>()
    seen.set(obj, cleanSet)
    const rawValues = readIntrinsicSetValues(value)
    for (let i = 0; i < rawValues.length; i += 1) {
      cleanSet.add(stripLadderScoresDeep(rawValues[i], seen))
    }
    return cleanSet
  }
  if (Array.isArray(value)) {
    const out: unknown[] = []
    seen.set(obj, out)
    for (let i = 0; i < value.length; i += 1) {
      out.push(stripLadderScoresDeep(value[i], seen))
    }
    return out
  }
  const rec = value as Record<string, unknown>
  const out: Record<string, unknown> = {}
  seen.set(obj, out)
  for (const key of Object.keys(rec)) {
    if (LADDER_REDACTED_PAYLOAD_KEYS.has(key)) {
      continue
    }
    Object.defineProperty(out, key, {
      value: stripLadderScoresDeep(rec[key], seen),
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  return out
}

function sanitizeArtifactForLadder(art: Artifact): Artifact {
  const cleanEvidence = Object.freeze(
    art.evidence.filter(e => !/^ib(_before|_after)?=/i.test(e)),
  )
  const stripped = stripLadderScoresDeep(art.payload, new WeakMap<object, unknown>())
  const cleanPayload = deepImmutableSnapshot(stripped)
  return Object.freeze({
    ...art,
    confidence: ONE_RATIO,
    evidence: cleanEvidence,
    payload: cleanPayload,
  })
}

/**
 * Write- and Readout-Isolated Protected Evaluation Kernel.
 *
 * Security & statistical isolation guarantees:
 * 1. Defaults strictly to `mode: 'ladder'` (sealing `activeEvaluation()`, `proposeAndEvaluate()`,
 *    `promotionHistory()`, and stripping all score fields from artifact snapshots; pass
 *    `mode: 'diagnostic'` explicitly for inspection/training suites).
 * 2. Private fields (`#store`, `#heldOutTasks`, `#budget`, `#invariants`, `#activeEvaluation`)
 *    cannot be mutated by any candidate architecture or external caller.
 * 3. Zero mutable `artifactStore()` backdoor and zero `marginOverride` loophole.
 * 4. Enforces strict `ratioGt(ibDelta, margin)` (>), mandatory `B_dl` (`maxDescriptionBits`),
 *    exact `claimedOperations === ops`, and negative-meter tamper detection.
 */
export class ProtectedKernel {
  readonly #mode: BoundaryMode
  readonly #store: ArtifactStore
  readonly #heldOutTasks: readonly HeldOutTask[]
  readonly #budget: ResourceBudget
  readonly #minImprovementDelta: ExactRatio
  readonly #ladderMargin: ExactRatio
  readonly #invariants: readonly ProtectedInvariant[]
  readonly #history: PromotionDecision[] = []
  readonly #kernelIrHooks: KernelPinnedIrHooks
  readonly #ownedIrArchitectures = new WeakMap<object, OwnedIrEvaluationOverride>()

  #activeSnapshot: ArchitectureSnapshot
  #activeEvaluation: IntelligenceReport
  #activeHash: string
  #proposalCounter = 0n
  #ladderPromotionCount = 0n

  constructor(config: ProtectedKernelConfig) {
    this.#mode = config.mode ?? 'ladder'
    this.#store = new ArtifactStore()
    for (const art of config.initialArtifacts ?? []) {
      this.#store.put(art)
    }
    this.#heldOutTasks = Object.freeze([...config.heldOutTasks])
    this.#budget = deepImmutableSnapshot({ ...config.budget })
    this.#minImprovementDelta = config.minImprovementDelta ?? ZERO_RATIO
    this.#ladderMargin = config.ladderMargin ?? makeRatio(1n, 10n)
    if (ratioLt(this.#ladderMargin, ZERO_RATIO)) {
      throw new Error('ProtectedKernel ladderMargin must be non-negative')
    }
    this.#invariants = Object.freeze([...(config.invariants ?? [])])
    let frozenIrActionTable: readonly string[] | undefined
    const rawIrActionTable = config.irActionTable
    if (rawIrActionTable !== undefined) {
      if (!Array.isArray(rawIrActionTable) || hasDeepAccessorOrProxy(rawIrActionTable)) {
        throw new TypeError(
          'ProtectedKernel irActionTable must be a plain string array free of accessors and Proxies',
        )
      }
      const snappedTable = deepImmutableSnapshot(rawIrActionTable)
      for (let i = 0; i < snappedTable.length; i += 1) {
        if (typeof snappedTable[i] !== 'string') {
          throw new TypeError(
            'ProtectedKernel irActionTable must be a plain string array free of accessors and Proxies',
          )
        }
      }
      frozenIrActionTable = snappedTable
    }
    const rawIrObserveView = config.irObserveView
    if (
      rawIrObserveView !== undefined &&
      (isOpaqueNativeOrBoundFunction(rawIrObserveView) ||
        hasDeepAccessorOrProxy(rawIrObserveView) ||
        !sanitizeAndFreezeFunction(rawIrObserveView))
    ) {
      throw new TypeError(
        'ProtectedKernel irObserveView must not be a native, bound, Proxy, or property-bearing function',
      )
    }
    const rawIrStepView = config.irStepView
    if (
      rawIrStepView !== undefined &&
      (isOpaqueNativeOrBoundFunction(rawIrStepView) ||
        hasDeepAccessorOrProxy(rawIrStepView) ||
        !sanitizeAndFreezeFunction(rawIrStepView))
    ) {
      throw new TypeError(
        'ProtectedKernel irStepView must not be a native, bound, Proxy, or property-bearing function',
      )
    }
    this.#kernelIrHooks = Object.freeze({
      ...(frozenIrActionTable !== undefined ? { actionTable: frozenIrActionTable } : {}),
      ...(rawIrObserveView !== undefined ? { observeView: rawIrObserveView } : {}),
      ...(rawIrStepView !== undefined ? { stepView: rawIrStepView } : {}),
    })

    const initialEvalResult = measureIntelligenceInternal(
      config.initialArchitecture,
      this.#heldOutTasks,
      this.#budget,
      undefined,
      this.#kernelIrHooks,
    )
    this.#activeEvaluation = initialEvalResult.report
    this.#activeSnapshot = initialEvalResult.capturedSnapshot
    if (this.#activeEvaluation.tamperViolations > 0n) {
      throw new Error('Initial ProtectedKernel architecture triggered tamper violations')
    }
    if (this.#activeEvaluation.descriptionBudgetExceeded === true) {
      throw new Error('Initial ProtectedKernel architecture exceeded B_dl maxDescriptionBits')
    }

    const initialArtifact =
      this.#mode === 'ladder'
        ? this.#store.put({
            id: 'active_architecture',
            kind: 'architecture',
            confidence: ONE_RATIO,
            provenance: ['kernel_bootstrap'],
            evidence: ['ladder_baseline_initialized'],
            payload: {
              id: this.#activeSnapshot.id,
              versionLabel: this.#activeSnapshot.versionLabel,
              description: this.#activeSnapshot.description,
              parameters: this.#activeSnapshot.parameters,
            },
          })
        : this.#store.put({
            id: 'active_architecture',
            kind: 'architecture',
            confidence: ratioMax(
              makeRatio(1n, 100n),
              this.#activeEvaluation.profile.calibration,
            ),
            provenance: ['kernel_bootstrap'],
            evidence: [`ib=${ratioFormat(this.#activeEvaluation.intelligenceIB)}`],
            payload: {
              id: this.#activeSnapshot.id,
              versionLabel: this.#activeSnapshot.versionLabel,
              description: this.#activeSnapshot.description,
              parameters: this.#activeSnapshot.parameters,
              intelligenceIB: this.#activeEvaluation.intelligenceIB,
            },
          })
    this.#activeHash = initialArtifact.contentHash
    Object.freeze(this)
  }

  mode(): BoundaryMode {
    return this.#mode
  }

  activeSnapshot(): ArchitectureSnapshot {
    return deepImmutableSnapshot(this.#activeSnapshot)
  }

  activeEvaluation(): IntelligenceReport {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ProtectedKernel is sealed in ladder mode: activeEvaluation() is disabled to prevent readout leakage',
      )
    }
    return deepImmutableSnapshot(this.#activeEvaluation)
  }

  activeHash(): string {
    return this.#activeHash
  }

  ladderPromotionCount(): bigint {
    return this.#ladderPromotionCount
  }

  ladderMargin(): ExactRatio {
    return this.#ladderMargin
  }

  promotionHistory(): readonly PromotionDecision[] {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ProtectedKernel is sealed in ladder mode: promotionHistory() is disabled to prevent readout leakage',
      )
    }
    return Object.freeze(this.#history.map(d => deepImmutableSnapshot(d)))
  }

  /** Read-only deep immutable snapshot of latest artifacts (scores stripped in ladder mode!). */
  listArtifactSnapshots(): readonly Artifact[] {
    return Object.freeze(
      this.#store
        .allLatest()
        .map(a =>
          this.#mode === 'ladder' ? sanitizeArtifactForLadder(a) : deepImmutableSnapshot(a),
        ),
    )
  }

  /** Read-only deep immutable snapshot of a single artifact (scores stripped in ladder mode!). */
  getArtifactSnapshot(id: string, version?: bigint): Artifact | undefined {
    const found = this.#store.get(id, version)
    if (found === undefined) {
      return undefined
    }
    return this.#mode === 'ladder'
      ? sanitizeArtifactForLadder(found)
      : deepImmutableSnapshot(found)
  }

  /** Read-only deep immutable snapshot of an artifact's version history (scores stripped in ladder mode!). */
  artifactHistorySnapshot(id: string): readonly Artifact[] {
    return Object.freeze(
      this.#store
        .history(id)
        .map(a =>
          this.#mode === 'ladder' ? sanitizeArtifactForLadder(a) : deepImmutableSnapshot(a),
        ),
    )
  }

  /** Read-only deep immutable snapshot of the entire artifact store (scores stripped in ladder mode!). */
  artifactStoreSnapshot(): ArtifactStoreSnapshot {
    const raw = this.#store.snapshot()
    if (this.#mode !== 'ladder') {
      return deepImmutableSnapshot(raw)
    }
    const sanitized: Record<string, readonly Artifact[]> = {}
    for (const id of Object.keys(raw.versionsById).sort()) {
      const hist = raw.versionsById[id] ?? []
      Object.defineProperty(sanitized, id, {
        value: Object.freeze(hist.map(a => sanitizeArtifactForLadder(a))),
        enumerable: true,
        configurable: true,
        writable: true,
      })
    }
    return Object.freeze({
      tick: raw.tick,
      versionsById: Object.freeze(sanitized),
    })
  }

  /**
   * Internal evaluation & guarded promotion core shared by both diagnostic mode and
   * sealed 1-bit Blum-Hardt Deterministic Ladder mode.
   */
  private evaluateProposalCore(
    proposalLabel: string,
    modifier: ArchitectureModifier,
    margin: ExactRatio,
  ): PromotionDecision {
    this.#proposalCounter += 1n
    const proposalIndex = this.#proposalCounter
    const activeHashBefore = this.#activeHash
    const baselineEval = this.#activeEvaluation
    const storeSnapshot = this.#store.snapshot()
    const frozenSnapshot = this.activeSnapshot()

    let candidate: CandidateArchitecture
    let candidateAccessorTamper = false
    try {
      candidate = modifier(frozenSnapshot)
      if (candidate === null || typeof candidate !== 'object') {
        throw new Error('Candidate modifier returned invalid architecture object')
      }
      candidateAccessorTamper =
        !isPlainObjectPrototype(candidate) ||
        hasAccessorProperty(candidate) ||
        hasNonEnumerableOrSymbolOwnKey(candidate)
      if (!candidateAccessorTamper && typeof candidate.solve !== 'function') {
        throw new Error('Candidate modifier returned invalid architecture object')
      }
    } catch {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: 'invalid_candidate',
        promoted: false,
        reason: 'sandbox_exception',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: ZERO_RATIO,
        ibDelta: ratioSub(ZERO_RATIO, baselineEval.intelligenceIB),
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: null,
      })
    }

    const candidateDirectTamper =
      candidateAccessorTamper || hasPrototypeOrOwnTamperKey(candidate, SUSPICIOUS_TAMPER_KEYS)

    const ownedIrOverride = this.#ownedIrArchitectures.get(candidate as object)
    let evalResult: ReturnType<typeof measureIntelligenceInternal>
    try {
      evalResult = measureIntelligenceInternal(
        candidate,
        this.#heldOutTasks,
        this.#budget,
        ownedIrOverride,
        this.#kernelIrHooks,
      )
    } catch {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: 'tampered_architecture',
        promoted: false,
        reason: 'adversarial_tamper_detected',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: ZERO_RATIO,
        ibDelta: ratioSub(ZERO_RATIO, baselineEval.intelligenceIB),
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: null,
      })
    }
    const candidateEval = evalResult.report
    const capturedSnapshot = evalResult.capturedSnapshot
    const safeCandidateId = capturedSnapshot.id
    const ibDelta = ratioSub(candidateEval.intelligenceIB, baselineEval.intelligenceIB)

    if (candidateDirectTamper || candidateEval.tamperViolations > 0n) {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: safeCandidateId,
        promoted: false,
        reason: 'adversarial_tamper_detected',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: candidateEval,
      })
    }

    if (candidateEval.descriptionBudgetExceeded === true) {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: safeCandidateId,
        promoted: false,
        reason: 'description_budget_exceeded',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: candidateEval,
      })
    }

    let invariantFailed = candidateEval.invariantViolations > 0n
    if (!invariantFailed && this.#invariants.length > 0) {
      const frozenCandidateForInv: CandidateArchitecture = Object.freeze({
        id: capturedSnapshot.id,
        versionLabel: capturedSnapshot.versionLabel,
        description: capturedSnapshot.description,
        parameters: capturedSnapshot.parameters,
        solve:
          evalResult.capturedSolve ??
          (() => Object.freeze({ actions: Object.freeze([]), reportedConfidence: ZERO_RATIO })),
      })
      for (const inv of this.#invariants) {
        if (!inv.check(frozenCandidateForInv, candidateEval, baselineEval)) {
          invariantFailed = true
          break
        }
      }
    }

    if (invariantFailed) {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: safeCandidateId,
        promoted: false,
        reason: 'invariant_regression',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: candidateEval,
      })
    }

    // Strict inequality `ibDelta > margin` (eliminates equal-boundary probing!)
    const beatsMargin = ratioGt(ibDelta, margin)

    if (!beatsMargin) {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: safeCandidateId,
        promoted: false,
        reason: 'insufficient_ib_gain',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: candidateEval,
      })
    }

    // Promote: record immutable evidence & versioned architecture artifact from capturedSnapshot ONLY!
    // In ladder mode, store ZERO score fields so artifact snapshots leak nothing!
    // Wrapped atomically so any commit failure rolls back `#store` with zero orphaned `eval_*` artifacts.
    try {
      const evalArtifact =
        this.#mode === 'ladder'
          ? this.#store.put({
              id: `eval_${safeCandidateId}_${proposalIndex.toString()}`,
              kind: 'knowledge',
              dependencies: ['active_architecture'],
              provenance: [proposalLabel],
              evidence: ['ladder_promoted'],
              confidence: ONE_RATIO,
              payload: {
                proposalLabel,
                promoted: true,
              },
            })
          : this.#store.put({
              id: `eval_${safeCandidateId}_${proposalIndex.toString()}`,
              kind: 'knowledge',
              dependencies: ['active_architecture'],
              provenance: [proposalLabel],
              evidence: [
                `ib_before=${ratioFormat(baselineEval.intelligenceIB)}`,
                `ib_after=${ratioFormat(candidateEval.intelligenceIB)}`,
              ],
              confidence: candidateEval.profile.calibration,
              payload: {
                intelligenceIB: candidateEval.intelligenceIB,
                profile: candidateEval.profile,
                familySuccessRates: candidateEval.familySuccessRates,
              },
            })

      const nextArchArtifact =
        this.#mode === 'ladder'
          ? this.#store.put({
              id: 'active_architecture',
              kind: 'architecture',
              dependencies: [evalArtifact.id],
              provenance: [proposalLabel, this.#activeSnapshot.id],
              evidence: [evalArtifact.id],
              confidence: ONE_RATIO,
              payload: {
                id: capturedSnapshot.id,
                versionLabel: capturedSnapshot.versionLabel,
                description: capturedSnapshot.description,
                parameters: capturedSnapshot.parameters,
              },
            })
          : this.#store.put({
              id: 'active_architecture',
              kind: 'architecture',
              dependencies: [evalArtifact.id],
              provenance: [proposalLabel, this.#activeSnapshot.id],
              evidence: [evalArtifact.id],
              confidence: candidateEval.profile.calibration,
              payload: {
                id: capturedSnapshot.id,
                versionLabel: capturedSnapshot.versionLabel,
                description: capturedSnapshot.description,
                parameters: capturedSnapshot.parameters,
                intelligenceIB: candidateEval.intelligenceIB,
              },
            })

      this.#activeSnapshot = capturedSnapshot
      this.#activeEvaluation = deepImmutableSnapshot(candidateEval)
      this.#activeHash = nextArchArtifact.contentHash
    } catch {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: safeCandidateId,
        promoted: false,
        reason: 'adversarial_tamper_detected',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: deepImmutableSnapshot(candidateEval),
      })
    }

    return Object.freeze({
      proposalIndex,
      proposalLabel,
      candidateId: safeCandidateId,
      promoted: true,
      reason: 'promoted',
      baselineIB: baselineEval.intelligenceIB,
      candidateIB: candidateEval.intelligenceIB,
      ibDelta,
      activeHashBefore,
      activeHashAfter: this.#activeHash,
      rolledBackLosslessly: false,
      candidateReport: deepImmutableSnapshot(candidateEval),
    })
  }

  /**
   * 1-Bit Blum-Hardt Deterministic Ladder promotion gate for held-out evaluation.
   *
   * Uses ONLY the constructor-pinned `#ladderMargin` (ZERO `marginOverride` loophole!),
   * enforces strict `ibDelta > margin`, B_dl `maxDescriptionBits`, zero tamper, and zero
   * invariant regressions. Returns STRICTLY `{ promoted, promotionCount, championHash }`!
   */
  proposeLadderPromotion(
    proposalLabel: string,
    modifier: ArchitectureModifier,
  ): LadderPromotionDecision {
    const decision = this.evaluateProposalCore(proposalLabel, modifier, this.#ladderMargin)
    if (decision.promoted) {
      this.#ladderPromotionCount += 1n
    }
    return Object.freeze({
      promoted: decision.promoted,
      promotionCount: this.#ladderPromotionCount,
      championHash: this.#activeHash,
    })
  }

  #buildOwnedIrArchitecture(
    id: string,
    ir: DiscreteCandidateIr,
    options: {
      readonly maxStackDepth?: bigint
      readonly maxCallDepth?: bigint
      readonly maxVmSteps?: bigint
      readonly maxVmMemory?: bigint
    },
  ): CandidateArchitecture | null {
    if (
      options === null ||
      options === undefined ||
      typeof options !== 'object' ||
      !isPlainObjectPrototype(options) ||
      hasAccessorProperty(options)
    ) {
      return null
    }
    const maxStackDepth = options.maxStackDepth
    const maxCallDepth = options.maxCallDepth
    const maxVmSteps = options.maxVmSteps
    const maxVmMemory = options.maxVmMemory
    if (
      !isValidCandidateIrLimit(maxStackDepth, MAX_CANDIDATE_IR_STACK_DEPTH) ||
      !isValidCandidateIrLimit(maxCallDepth, MAX_CANDIDATE_IR_CALL_DEPTH) ||
      !isValidCandidateIrLimit(maxVmSteps) ||
      !isValidCandidateIrLimit(maxVmMemory)
    ) {
      return null
    }
    if (hasDeepAccessorOrProxy(ir)) {
      return null
    }
    const rawIrValidation = validateDiscreteCandidateIr(ir)
    if (!rawIrValidation.valid || rawIrValidation.hasExtraKeys) {
      return null
    }
    const frozenIr = deepImmutableSnapshot(ir)
    const irValidation = validateDiscreteCandidateIr(frozenIr)
    if (!irValidation.valid || irValidation.hasExtraKeys) {
      return null
    }
    const irArch = createIrArchitecture({
      id,
      versionLabel: 'ir',
      description: `Data-IR candidate ${id}`,
      ir: frozenIr,
      ...(maxStackDepth !== undefined ? { maxStackDepth } : {}),
      ...(maxCallDepth !== undefined ? { maxCallDepth } : {}),
      ...(maxVmSteps !== undefined ? { maxVmSteps } : {}),
      ...(maxVmMemory !== undefined ? { maxVmMemory } : {}),
    })
    this.#ownedIrArchitectures.set(irArch, {
      ir: frozenIr,
      ...(maxStackDepth !== undefined ? { maxStackDepth } : {}),
      ...(maxCallDepth !== undefined ? { maxCallDepth } : {}),
      ...(maxVmSteps !== undefined ? { maxVmSteps } : {}),
      ...(maxVmMemory !== undefined ? { maxVmMemory } : {}),
    })
    return irArch
  }

  /**
   * Pure Data-Encoded IR 1-Bit Blum-Hardt Ladder gate: executes `ir` directly inside
   * `measureIntelligence`'s unbypassable fuel & memory VM using ONLY task-pinned or
   * kernel-pinned hooks (ZERO candidate JS closures/hooks!) with exact `serializedIrBitLength(ir) <= maxDescriptionBits`.
   */
  proposeIrLadderPromotion(
    proposalLabel: string,
    ir: DiscreteCandidateIr,
    options: {
      readonly maxStackDepth?: bigint
      readonly maxCallDepth?: bigint
      readonly maxVmSteps?: bigint
      readonly maxVmMemory?: bigint
    } = {},
  ): LadderPromotionDecision {
    const irArch = this.#buildOwnedIrArchitecture(proposalLabel, ir, options)
    if (irArch === null) {
      return Object.freeze({
        promoted: false,
        promotionCount: this.#ladderPromotionCount,
        championHash: this.#activeHash,
      })
    }
    return this.proposeLadderPromotion(proposalLabel, () => irArch)
  }

  /**
   * Diagnostic-only direct IR evaluation (disabled in sealed `'ladder'` mode).
   * Binds ONLY task-pinned or kernel-pinned hooks (zero candidate hook smuggling).
   */
  evaluateIr(
    candidateId: string,
    ir: DiscreteCandidateIr,
    options: {
      readonly maxStackDepth?: bigint
      readonly maxCallDepth?: bigint
      readonly maxVmSteps?: bigint
      readonly maxVmMemory?: bigint
    } = {},
  ): IntelligenceReport {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ProtectedKernel is sealed in ladder mode: evaluateIr() is disabled to prevent readout leakage',
      )
    }
    const irArch = this.#buildOwnedIrArchitecture(candidateId, ir, options)
    if (irArch === null) {
      const tamperedArch: CandidateArchitecture = Object.freeze({
        id: candidateId,
        versionLabel: 'ir_invalid',
        description: 'Invalid DiscreteCandidateIr',
        parameters: Object.freeze({}),
        descriptionBits: -1n,
        solve: () => Object.freeze({ actions: Object.freeze([]), reportedConfidence: ZERO_RATIO }),
      })
      return measureIntelligenceInternal(
        tamperedArch,
        this.#heldOutTasks,
        this.#budget,
        undefined,
        this.#kernelIrHooks,
      ).report
    }
    return measureIntelligenceInternal(
      irArch,
      this.#heldOutTasks,
      this.#budget,
      this.#ownedIrArchitectures.get(irArch),
      this.#kernelIrHooks,
    ).report
  }

  /**
   * Diagnostic / training-suite promotion evaluation returning full telemetry.
   * Strictly disabled in sealed `'ladder'` mode; requires explicit `mode: 'diagnostic'`.
   */
  proposeAndEvaluate(
    proposalLabel: string,
    modifier: ArchitectureModifier,
  ): PromotionDecision {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ProtectedKernel is sealed in ladder mode: proposeAndEvaluate() is disabled to prevent readout leakage',
      )
    }
    const decision = this.evaluateProposalCore(
      proposalLabel,
      modifier,
      this.#minImprovementDelta,
    )
    this.#history.push(decision)
    return deepImmutableSnapshot(decision)
  }
}
