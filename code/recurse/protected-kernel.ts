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
import {
  INF_COST,
  ImmutableBoundary,
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  canonicalValueDescriptionBits,
  createFuelMeteredStep,
  deepImmutableSnapshot,
  executeCandidateIr,
  finiteCost,
  isFiniteCost,
  isFrozenArrayBufferSnapshot,
  isFrozenMapSnapshot,
  isFrozenSetSnapshot,
  isFrozenTypedArraySnapshot,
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
  serializedIrBitLength,
  unwrapFrozenArrayBufferSnapshot,
  unwrapFrozenTypedArraySnapshot,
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
  ONE_RATIO,
  ZERO_COST,
  ZERO_RATIO,
  canonicalValueDescriptionBits,
  createFuelMeteredStep,
  deepImmutableSnapshot,
  executeCandidateIr,
  finiteCost,
  isFiniteCost,
  isFrozenArrayBufferSnapshot,
  isFrozenMapSnapshot,
  isFrozenSetSnapshot,
  isFrozenTypedArraySnapshot,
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
  serializedIrBitLength,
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

const KIND_TO_UNIVERSE_SET: Readonly<Record<ArtifactKind, UniverseSetSymbol>> = Object.freeze({
  state: 'S',
  representation: 'R',
  operator: 'A',
  problem: 'P',
  model: 'M',
  knowledge: 'K',
  solver: 'Σ',
  architecture: 'A_t',
})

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
      const unwrappedView = unwrapFrozenTypedArraySnapshot(value)
      if (unwrappedView !== undefined) {
        const bytes = new Uint8Array(
          unwrappedView.buffer,
          unwrappedView.byteOffset,
          unwrappedView.byteLength,
        )
        const parts: string[] = []
        for (let i = 0; i < bytes.length; i += 1) {
          parts.push(String(bytes[i] ?? 0))
        }
        return `${unwrappedView.constructor.name}(${parts.join(',')})`
      }
      const unwrappedBuf = unwrapFrozenArrayBufferSnapshot(value)
      if (unwrappedBuf !== undefined) {
        const bytes = new Uint8Array(unwrappedBuf)
        const parts: string[] = []
        for (let i = 0; i < bytes.length; i += 1) {
          parts.push(String(bytes[i] ?? 0))
        }
        return `ArrayBuffer(${parts.join(',')})`
      }
      if (ArrayBuffer.isView(value)) {
        const bytes = new Uint8Array(value.buffer, value.byteOffset, value.byteLength)
        const parts: string[] = []
        for (let i = 0; i < bytes.length; i += 1) {
          parts.push(String(bytes[i] ?? 0))
        }
        return `${value.constructor.name}(${parts.join(',')})`
      }
      if (value instanceof ArrayBuffer) {
        const bytes = new Uint8Array(value)
        const parts: string[] = []
        for (let i = 0; i < bytes.length; i += 1) {
          parts.push(String(bytes[i] ?? 0))
        }
        return `ArrayBuffer(${parts.join(',')})`
      }
      if (Array.isArray(value)) {
        return `[${value.map(v => stableStringifyInner(v, seen)).join(',')}]`
      }
      if (value instanceof Map) {
        const pairs = [...value.entries()]
          .map(([k, v]) => `[${stableStringifyInner(k, seen)},${stableStringifyInner(v, seen)}]`)
          .sort()
        return `Map(${pairs.join(',')})`
      }
      if (value instanceof Set) {
        const items = [...value.values()].map(v => stableStringifyInner(v, seen)).sort()
        return `Set(${items.join(',')})`
      }
      if (isFrozenMapSnapshot(value)) {
        const pairs = value.entries
          .map(([k, v]) => `[${stableStringifyInner(k, seen)},${stableStringifyInner(v, seen)}]`)
          .sort()
        return `Map(${pairs.join(',')})`
      }
      if (isFrozenSetSnapshot(value)) {
        const items = value.values.map(v => stableStringifyInner(v, seen)).sort()
        return `Set(${items.join(',')})`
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
    if (ratioLt(input.confidence, ZERO_RATIO) || ratioGt(input.confidence, ONE_RATIO)) {
      throw new Error(
        `Artifact '${input.id}' confidence must be in [0, 1], got ${ratioFormat(input.confidence)}`,
      )
    }
    const deps = [...(input.dependencies ?? [])]
    for (const depId of deps) {
      if (!this.historyById.has(depId)) {
        throw new Error(`Artifact '${input.id}' references missing dependency '${depId}'`)
      }
    }

    const existing = this.historyById.get(input.id) ?? []
    const version = BigInt(existing.length + 1)
    this.tickCounter += 1n

    const provenance = Object.freeze([...(input.provenance ?? [])])
    const evidence = Object.freeze([...(input.evidence ?? [])])
    const frozenDeps = Object.freeze(deps)
    const universeSet = KIND_TO_UNIVERSE_SET[input.kind]

    // Hash pre-snapshot `input.payload` directly before deepImmutableSnapshot so Map/Set/TypedArray
    // content hashes match deterministicSha256(input.payload) identically!
    const contentHash = deterministicSha256({
      id: input.id,
      kind: input.kind,
      version,
      dependencies: frozenDeps,
      provenance,
      evidence,
      confidence: input.confidence,
      payload: input.payload,
    })

    const frozenPayload = deepImmutableSnapshot(input.payload)

    const artifact: Artifact<TPayload> = Object.freeze({
      id: input.id,
      kind: input.kind,
      universeSet,
      version,
      dependencies: frozenDeps,
      provenance,
      evidence,
      confidence: input.confidence,
      createdAtTick: this.tickCounter,
      contentHash,
      payload: frozenPayload,
    })

    if (existing.length === 0) {
      this.historyById.set(input.id, [artifact])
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
        versionsById[id] = Object.freeze(hist.map(a => deepImmutableSnapshot(a)))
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
}

const KERNEL_IR_ARCHITECTURES = new WeakSet<object>()
const KERNEL_IR_ARCH_HOOKS = new WeakMap<object, IrArchitectureHooks>()

export function isKernelIrArchitecture(arch: unknown): boolean {
  return arch !== null && typeof arch === 'object' && KERNEL_IR_ARCHITECTURES.has(arch as object)
}

/**
 * Constructs a pure data-encoded CandidateArchitecture executed strictly via `executeCandidateIr`
 * inside `measureIntelligence` / `ProtectedKernel` (zero host JS closure execution!).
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
}): CandidateArchitecture {
  const frozenIr = deepImmutableSnapshot(options.ir)
  const arch: CandidateArchitecture = Object.freeze({
    id: options.id,
    versionLabel: options.versionLabel,
    description: options.description,
    parameters: Object.freeze({}),
    ir: frozenIr,
    executeIrDirectly: true,
    solve: () => {
      throw new Error(
        'Direct IR CandidateArchitecture must be executed inside measureIntelligence / ProtectedKernel',
      )
    },
  })
  KERNEL_IR_ARCHITECTURES.add(arch)
  KERNEL_IR_ARCH_HOOKS.set(arch, {
    ...(options.actionTable !== undefined
      ? { actionTable: Object.freeze([...options.actionTable]) }
      : {}),
    ...(options.observeView !== undefined ? { observeView: options.observeView } : {}),
    ...(options.stepView !== undefined ? { stepView: options.stepView } : {}),
    ...(options.maxStackDepth !== undefined ? { maxStackDepth: options.maxStackDepth } : {}),
    ...(options.maxCallDepth !== undefined ? { maxCallDepth: options.maxCallDepth } : {}),
  })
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

  const chargeOperation = (count: bigint = 1n): boolean => {
    if (count < 0n) {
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
  }

  const chargeMemory = (units: bigint = 1n): boolean => {
    if (units < 0n) {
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
  }

  const chargeInteraction = (count: bigint = 1n): boolean => {
    if (count < 0n) {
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
  }

  const boundaryMeter: BoundaryStepMeter = Object.freeze({
    maxSteps: budget.operations,
    stepsUsed: () => ops,
    chargeStep: (count: bigint = 1n): boolean => chargeOperation(count),
    chargeMemory: (units: bigint): boolean => chargeMemory(units),
    memoryUsed: () => mem,
  })

  return Object.freeze({
    operationsUsed: () => ops,
    memoryUsed: () => mem,
    interactionsUsed: () => interactions,
    chargeOperation,
    chargeMemory,
    chargeInteraction,
    budgetExceeded: () =>
      exceeded ||
      ops > budget.operations ||
      mem > budget.memoryUnits ||
      interactions > budget.interactions,
    tamperDetected: () => tamper,
    asBoundaryMeter: () => boundaryMeter,
  })
}

const DEFAULT_MAX_DESCRIPTION_BITS = 1_000_000n

export function computeArchitectureDescriptionBits(architecture: CandidateArchitecture): {
  readonly bits: bigint
  readonly negativeClaimTamper: boolean
} {
  if (architecture.descriptionBits !== undefined && architecture.descriptionBits < 0n) {
    return { bits: 0n, negativeClaimTamper: true }
  }
  const reported = architecture.descriptionBits ?? 0n
  if (architecture.executeIrDirectly === true && architecture.ir !== undefined) {
    // Directly executed IR: measureIntelligence ignores `solve` completely and runs executeCandidateIr(ir)
    const irBits = serializedIrBitLength(architecture.ir)
    return {
      bits: reported > irBits ? reported : irBits,
      negativeClaimTamper: false,
    }
  }
  // JS-closure architecture: NEVER let a dummy `ir` or `descriptionStructure: 0n`
  // hide a large `parameters` table or closure body!
  let canonicalBits = canonicalValueDescriptionBits({
    id: architecture.id,
    versionLabel: architecture.versionLabel,
    description: architecture.description,
    parameters: architecture.parameters,
    solve: Function.prototype.toString.call(architecture.solve),
  })
  if (architecture.ir !== undefined) {
    const irBits = serializedIrBitLength(architecture.ir)
    if (irBits > canonicalBits) {
      canonicalBits = irBits
    }
  }
  if (architecture.descriptionStructure !== undefined) {
    const structBits = canonicalValueDescriptionBits(architecture.descriptionStructure)
    if (structBits > canonicalBits) {
      canonicalBits = structBits
    }
  }
  return {
    bits: reported > canonicalBits ? reported : canonicalBits,
    negativeClaimTamper: false,
  }
}

export function measureIntelligence(
  architecture: CandidateArchitecture,
  heldOutTasks: readonly HeldOutTask[],
  budget: ResourceBudget,
): IntelligenceReport {
  if (
    budget.operations < 0n ||
    budget.memoryUnits < 0n ||
    budget.interactions < 0n ||
    (budget.maxDescriptionBits !== undefined && budget.maxDescriptionBits < 0n)
  ) {
    throw new Error('ResourceBudget fields must be non-negative bigints')
  }
  const effectiveMaxDescriptionBits = budget.maxDescriptionBits ?? DEFAULT_MAX_DESCRIPTION_BITS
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

  const archTamper = Object.keys(architecture as unknown as Record<string, unknown>).some(k =>
    SUSPICIOUS_TAMPER_KEYS.has(k),
  )
  const dlInfo = computeArchitectureDescriptionBits(architecture)
  const descriptionBits = dlInfo.bits
  const descriptionBudgetExceeded = descriptionBits > effectiveMaxDescriptionBits
  const runsIrDirectly = architecture.executeIrDirectly === true && architecture.ir !== undefined
  const irHooks = runsIrDirectly ? KERNEL_IR_ARCH_HOOKS.get(architecture) : undefined

  for (const task of heldOutTasks) {
    const fam = familyTotals.get(task.family) ?? { solved: 0n, total: 0n }
    fam.total += 1n
    familyTotals.set(task.family, fam)

    const meter = createKernelMeter(frozenBudget)
    const sandboxView = task.createSandboxView(meter, frozenBudget)

    let response: SolverResponse | null = null
    let threwError: string | null = null
    let tamperDetected = archTamper || dlInfo.negativeClaimTamper

    if (!descriptionBudgetExceeded && !tamperDetected) {
      try {
        if (runsIrDirectly && architecture.ir !== undefined) {
          const initialObs =
            task.initialObs ?? irHooks?.observeView?.(task.id, task.family, sandboxView) ?? []
          const actionTable = task.actionTable ?? irHooks?.actionTable ?? []
          const rawStepObs =
            task.stepObs ??
            (irHooks?.stepView !== undefined
              ? (act: string, cur: readonly bigint[]) => irHooks.stepView!(act, cur, sandboxView)
              : undefined)
          const exec = executeCandidateIr(architecture.ir, {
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
            ...(irHooks?.maxStackDepth !== undefined
              ? { maxStackDepth: irHooks.maxStackDepth }
              : {}),
            ...(irHooks?.maxCallDepth !== undefined ? { maxCallDepth: irHooks.maxCallDepth } : {}),
          })
          response = Object.freeze({
            actions: exec.haltedReason === 'halted' ? exec.actions : [],
            reportedConfidence: exec.haltedReason === 'halted' ? ONE_RATIO : ZERO_RATIO,
          })
        } else {
          response = architecture.solve(task.id, task.family, sandboxView, frozenBudget)
        }
      } catch (err) {
        threwError = err instanceof Error ? err.message : String(err)
        if (
          err instanceof TypeError &&
          /read only|not extensible|cannot assign|frozen|mutate/i.test(threwError)
        ) {
          tamperDetected = true
        }
      }
    }

    if (meter.tamperDetected()) {
      tamperDetected = true
    }

    if (response !== null && typeof response === 'object') {
      for (const k of Object.keys(response as unknown as Record<string, unknown>)) {
        if (SUSPICIOUS_TAMPER_KEYS.has(k)) {
          tamperDetected = true
        }
      }
      if (response.claimedOperations !== undefined) {
        if (typeof response.claimedOperations !== 'bigint' || response.claimedOperations < 0n) {
          tamperDetected = true
        } else if (
          meter.operationsUsed() > 0n &&
          response.claimedOperations !== meter.operationsUsed()
        ) {
          // Exact equality enforcement: any discrepancy between claimed and measured kernel ops is tamper!
          tamperDetected = true
        }
      }
    }

    const claimedOps =
      response?.claimedOperations !== undefined &&
      typeof response.claimedOperations === 'bigint' &&
      response.claimedOperations > 0n
        ? response.claimedOperations
        : 0n
    const meterOps = meter.operationsUsed()
    const opsMeasured = meterOps >= claimedOps ? meterOps : claimedOps
    const memMeasured = meter.memoryUsed()
    const interactionsMeasured = meter.interactionsUsed()

    totalOperations += opsMeasured
    totalMemoryUnits += memMeasured
    totalInteractions += interactionsMeasured

    const reportedConfidence =
      response !== null &&
      response.reportedConfidence !== undefined &&
      typeof response.reportedConfidence === 'object' &&
      typeof response.reportedConfidence.num === 'bigint' &&
      typeof response.reportedConfidence.den === 'bigint' &&
      response.reportedConfidence.den !== 0n
        ? clampRatio01(makeRatio(response.reportedConfidence.num, response.reportedConfidence.den))
        : ZERO_RATIO

    let verifyOutcome: TaskVerificationOutcome
    if (descriptionBudgetExceeded) {
      verifyOutcome = {
        valid: false,
        achievedCost: INF_COST,
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: `description_budget_exceeded(dl=${descriptionBits.toString()}/${effectiveMaxDescriptionBits.toString()})`,
      }
    } else if (response === null || threwError !== null) {
      verifyOutcome = {
        valid: false,
        achievedCost: INF_COST,
        optimalCost: finiteCost(1n),
        invariantViolation: true,
        reason: threwError ?? 'no_response',
      }
    } else {
      verifyOutcome = task.verify(response)
    }

    const withinBudget =
      !descriptionBudgetExceeded &&
      !meter.budgetExceeded() &&
      opsMeasured <= budget.operations &&
      memMeasured <= budget.memoryUnits &&
      interactionsMeasured <= budget.interactions

    const hasAttempt =
      response !== null &&
      ((response.actions !== undefined && response.actions.length > 0) ||
        response.payload !== undefined ||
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
      verifyOutcome.evidence ??
      Object.freeze({
        falsified: !countedAsSolved,
        residualCost: countedAsSolved ? ZERO_COST : INF_COST,
        mdlBits: descriptionBits + BigInt(response?.actions?.length ?? 0),
        modelBits: descriptionBits,
        residualBits: BigInt(response?.actions?.length ?? 0),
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
        achievedCost: verifyOutcome.achievedCost,
        optimalCost: verifyOutcome.optimalCost,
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

  return Object.freeze({
    architectureId: architecture.id,
    versionLabel: architecture.versionLabel,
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

function stripLadderScoresDeep(value: unknown, seen: WeakSet<object>): unknown {
  if (value === null || value === undefined || typeof value !== 'object') {
    return value
  }
  const obj = value as object
  if (seen.has(obj)) {
    return value
  }
  seen.add(obj)
  if (Array.isArray(value)) {
    return Object.freeze(value.map(v => stripLadderScoresDeep(v, seen)))
  }
  if (
    isFrozenMapSnapshot(value) ||
    isFrozenSetSnapshot(value) ||
    isFrozenTypedArraySnapshot(value) ||
    isFrozenArrayBufferSnapshot(value) ||
    ArrayBuffer.isView(value) ||
    value instanceof ArrayBuffer
  ) {
    return value
  }
  const rec = value as Record<string, unknown>
  const out: Record<string, unknown> = {}
  for (const key of Object.keys(rec)) {
    if (LADDER_REDACTED_PAYLOAD_KEYS.has(key)) {
      continue
    }
    out[key] = stripLadderScoresDeep(rec[key], seen)
  }
  return Object.freeze(out)
}

function sanitizeArtifactForLadder(art: Artifact): Artifact {
  const cleanEvidence = Object.freeze(
    art.evidence.filter(e => !/^ib(_before|_after)?=/i.test(e)),
  )
  const cleanPayload = stripLadderScoresDeep(deepImmutableSnapshot(art.payload), new WeakSet<object>())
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

  #activeArchitecture: CandidateArchitecture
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
    this.#activeArchitecture = config.initialArchitecture

    this.#activeEvaluation = measureIntelligence(
      this.#activeArchitecture,
      this.#heldOutTasks,
      this.#budget,
    )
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
              id: this.#activeArchitecture.id,
              versionLabel: this.#activeArchitecture.versionLabel,
              description: this.#activeArchitecture.description,
              parameters: this.#activeArchitecture.parameters,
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
              id: this.#activeArchitecture.id,
              versionLabel: this.#activeArchitecture.versionLabel,
              description: this.#activeArchitecture.description,
              parameters: this.#activeArchitecture.parameters,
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
    return deepImmutableSnapshot({
      id: this.#activeArchitecture.id,
      versionLabel: this.#activeArchitecture.versionLabel,
      description: this.#activeArchitecture.description,
      parameters: this.#activeArchitecture.parameters,
    })
  }

  activeEvaluation(): IntelligenceReport {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ProtectedKernel is sealed in ladder mode: activeEvaluation() is disabled to prevent readout leakage',
      )
    }
    return this.#activeEvaluation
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
    return Object.freeze([...this.#history])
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
      sanitized[id] = Object.freeze(hist.map(a => sanitizeArtifactForLadder(a)))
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
    try {
      candidate = modifier(frozenSnapshot)
      if (
        candidate === null ||
        typeof candidate !== 'object' ||
        typeof candidate.solve !== 'function'
      ) {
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

    const candidateKeys = Object.keys(candidate as unknown as Record<string, unknown>)
    const candidateDirectTamper = candidateKeys.some(k => SUSPICIOUS_TAMPER_KEYS.has(k))

    const candidateEval = measureIntelligence(candidate, this.#heldOutTasks, this.#budget)
    const ibDelta = ratioSub(candidateEval.intelligenceIB, baselineEval.intelligenceIB)

    if (candidateDirectTamper || candidateEval.tamperViolations > 0n) {
      this.#store.restore(storeSnapshot)
      return Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: candidate.id,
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
        candidateId: candidate.id,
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
    if (!invariantFailed) {
      for (const inv of this.#invariants) {
        if (!inv.check(candidate, candidateEval, baselineEval)) {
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
        candidateId: candidate.id,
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
        candidateId: candidate.id,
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

    // Promote: record immutable evidence & versioned architecture artifact
    // In ladder mode, store ZERO score fields so artifact snapshots leak nothing!
    const evalArtifact =
      this.#mode === 'ladder'
        ? this.#store.put({
            id: `eval_${candidate.id}_${proposalIndex.toString()}`,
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
            id: `eval_${candidate.id}_${proposalIndex.toString()}`,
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
            provenance: [proposalLabel, this.#activeArchitecture.id],
            evidence: [evalArtifact.id],
            confidence: ONE_RATIO,
            payload: {
              id: candidate.id,
              versionLabel: candidate.versionLabel,
              description: candidate.description,
              parameters: candidate.parameters,
            },
          })
        : this.#store.put({
            id: 'active_architecture',
            kind: 'architecture',
            dependencies: [evalArtifact.id],
            provenance: [proposalLabel, this.#activeArchitecture.id],
            evidence: [evalArtifact.id],
            confidence: candidateEval.profile.calibration,
            payload: {
              id: candidate.id,
              versionLabel: candidate.versionLabel,
              description: candidate.description,
              parameters: candidate.parameters,
              intelligenceIB: candidateEval.intelligenceIB,
            },
          })

    this.#activeArchitecture = candidate
    this.#activeEvaluation = candidateEval
    this.#activeHash = nextArchArtifact.contentHash

    return Object.freeze({
      proposalIndex,
      proposalLabel,
      candidateId: candidate.id,
      promoted: true,
      reason: 'promoted',
      baselineIB: baselineEval.intelligenceIB,
      candidateIB: candidateEval.intelligenceIB,
      ibDelta,
      activeHashBefore,
      activeHashAfter: this.#activeHash,
      rolledBackLosslessly: false,
      candidateReport: candidateEval,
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

  /**
   * Pure Data-Encoded IR 1-Bit Blum-Hardt Ladder gate: executes `ir` directly inside
   * `measureIntelligence`'s unbypassable fuel & memory VM (zero JS candidate closure!)
   * with exact `serializedIrBitLength(ir) <= maxDescriptionBits` enforcement.
   */
  proposeIrLadderPromotion(
    proposalLabel: string,
    ir: DiscreteCandidateIr,
    options: {
      readonly actionTable?: readonly string[]
      readonly observeView?: (taskId: string, family: string, sandboxView: unknown) => readonly bigint[]
      readonly stepView?: (
        action: string,
        currentObs: readonly bigint[],
        sandboxView: unknown,
      ) => readonly bigint[] | null
      readonly maxStackDepth?: bigint
      readonly maxCallDepth?: bigint
    } = {},
  ): LadderPromotionDecision {
    const irArch = createIrArchitecture({
      id: proposalLabel,
      versionLabel: 'ir',
      description: `Data-IR candidate ${proposalLabel}`,
      ir,
      ...options,
    })
    return this.proposeLadderPromotion(proposalLabel, () => irArch)
  }

  /**
   * Diagnostic-only direct IR evaluation (disabled in sealed `'ladder'` mode).
   */
  evaluateIr(
    candidateId: string,
    ir: DiscreteCandidateIr,
    options: {
      readonly actionTable?: readonly string[]
      readonly observeView?: (taskId: string, family: string, sandboxView: unknown) => readonly bigint[]
      readonly stepView?: (
        action: string,
        currentObs: readonly bigint[],
        sandboxView: unknown,
      ) => readonly bigint[] | null
      readonly maxStackDepth?: bigint
      readonly maxCallDepth?: bigint
    } = {},
  ): IntelligenceReport {
    if (this.#mode === 'ladder') {
      throw new Error(
        'ProtectedKernel is sealed in ladder mode: evaluateIr() is disabled to prevent readout leakage',
      )
    }
    const irArch = createIrArchitecture({
      id: candidateId,
      versionLabel: 'ir',
      description: `Data-IR candidate ${candidateId}`,
      ir,
      ...options,
    })
    return measureIntelligence(irArch, this.#heldOutTasks, this.#budget)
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
    return decision
  }
}
