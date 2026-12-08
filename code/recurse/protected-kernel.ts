/**
 * Unified Artifact Store (U = S u R u A u P u M u K u Sigma),
 * Autonomous Problem Generator Registry (6 Detectors + POET Transformations + Frontier Scorer),
 * Resource-Bounded Intelligence Meter (I_B + 6-Axis Capability Profile),
 * and Protected Evaluation Kernel with Sandboxed Promotion and Lossless Rollback.
 *
 * Strictly deterministic (zero Math.random).
 */

import { createHash } from 'node:crypto'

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

const KIND_TO_UNIVERSE_SET: Readonly<Record<ArtifactKind, UniverseSetSymbol>> = {
  state: 'S',
  representation: 'R',
  operator: 'A',
  problem: 'P',
  model: 'M',
  knowledge: 'K',
  solver: 'Σ',
  architecture: 'A_t',
}

export interface Artifact<TPayload = unknown> {
  readonly id: string
  readonly kind: ArtifactKind
  readonly universeSet: UniverseSetSymbol
  readonly version: number
  readonly dependencies: readonly string[]
  readonly provenance: readonly string[]
  readonly evidence: readonly string[]
  readonly confidence: number
  readonly createdAtTick: number
  readonly contentHash: string
  readonly payload: TPayload
}

export interface ArtifactInput<TPayload = unknown> {
  readonly id: string
  readonly kind: ArtifactKind
  readonly dependencies?: readonly string[]
  readonly provenance?: readonly string[]
  readonly evidence?: readonly string[]
  readonly confidence: number
  readonly payload: TPayload
}

export interface ArtifactStoreSnapshot {
  readonly tick: number
  readonly versionsById: ReadonlyMap<string, readonly Artifact[]>
}

function stableStringify(value: unknown): string {
  if (value === null) {
    return 'null'
  }
  const t = typeof value
  if (t === 'number' || t === 'boolean') {
    return String(value)
  }
  if (t === 'string') {
    return JSON.stringify(value)
  }
  if (t === 'function') {
    return '"[Function]"'
  }
  if (Array.isArray(value)) {
    return `[${value.map(v => stableStringify(v)).join(',')}]`
  }
  if (t === 'object') {
    const obj = value as Record<string, unknown>
    const keys = Object.keys(obj).sort()
    const entries = keys.map(k => `${JSON.stringify(k)}:${stableStringify(obj[k])}`)
    return `{${entries.join(',')}}`
  }
  return '"[Unknown]"'
}

export function deterministicSha256(value: unknown): string {
  return createHash('sha256').update(stableStringify(value)).digest('hex')
}

export function deepFreezeClone<T>(value: T): T {
  if (value === null || typeof value !== 'object') {
    return value
  }
  if (Array.isArray(value)) {
    const cloned = value.map(item => deepFreezeClone(item))
    return Object.freeze(cloned) as unknown as T
  }
  if (value instanceof Map || value instanceof Set) {
    return Object.freeze(value)
  }
  const copy: Record<string, unknown> = {}
  for (const key of Object.keys(value as Record<string, unknown>)) {
    const prop = (value as Record<string, unknown>)[key]
    copy[key] = typeof prop === 'function' ? prop : deepFreezeClone(prop)
  }
  return Object.freeze(copy) as T
}

export class ArtifactStore {
  private tickCounter = 0
  private readonly historyById = new Map<string, Artifact[]>()

  put<TPayload>(input: ArtifactInput<TPayload>): Artifact<TPayload> {
    if (!Number.isFinite(input.confidence) || input.confidence < 0 || input.confidence > 1) {
      throw new Error(`Artifact '${input.id}' confidence must be in [0, 1], got ${input.confidence}`)
    }
    const deps = [...(input.dependencies ?? [])]
    for (const depId of deps) {
      if (!this.historyById.has(depId)) {
        throw new Error(`Artifact '${input.id}' references missing dependency '${depId}'`)
      }
    }

    const existing = this.historyById.get(input.id) ?? []
    const version = existing.length + 1
    this.tickCounter += 1

    const frozenPayload = deepFreezeClone(input.payload)
    const provenance = Object.freeze([...(input.provenance ?? [])])
    const evidence = Object.freeze([...(input.evidence ?? [])])
    const frozenDeps = Object.freeze(deps)
    const universeSet = KIND_TO_UNIVERSE_SET[input.kind]

    const contentHash = deterministicSha256({
      id: input.id,
      kind: input.kind,
      version,
      dependencies: frozenDeps,
      provenance,
      evidence,
      confidence: input.confidence,
      payload: frozenPayload,
    })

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

  get(id: string, version?: number): Artifact | undefined {
    const hist = this.historyById.get(id)
    if (hist === undefined || hist.length === 0) {
      return undefined
    }
    if (version === undefined) {
      return hist[hist.length - 1]
    }
    return hist[version - 1]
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
    return out
  }

  listByKind(kind: ArtifactKind): readonly Artifact[] {
    return this.allLatest().filter(a => a.kind === kind)
  }

  listByUniverseSet(set: UniverseSetSymbol): readonly Artifact[] {
    return this.allLatest().filter(a => a.universeSet === set)
  }

  coveredUniverseSets(): readonly UniverseSetSymbol[] {
    const sets = new Set<UniverseSetSymbol>()
    for (const art of this.allLatest()) {
      sets.add(art.universeSet)
    }
    return [...sets].sort()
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
    return [...visited].sort()
  }

  snapshot(): ArtifactStoreSnapshot {
    const copy = new Map<string, readonly Artifact[]>()
    for (const [id, hist] of this.historyById) {
      copy.set(id, Object.freeze([...hist]))
    }
    return Object.freeze({ tick: this.tickCounter, versionsById: copy })
  }

  restore(snap: ArtifactStoreSnapshot): void {
    this.tickCounter = snap.tick
    this.historyById.clear()
    for (const [id, hist] of snap.versionsById) {
      this.historyById.set(id, [...hist])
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
  readonly goalValue: number
  readonly informationGain: number
  readonly learningProgress: number
  readonly reuseValue: number
  readonly unlockValue: number
  readonly improvementValue: number
}

export interface GeneratedProblem {
  readonly id: string
  readonly source: ProblemDetectorKind | ProblemTransformKind
  readonly domain: string
  readonly title: string
  readonly description: string
  readonly estimatedSolveProbability: number
  readonly estimatedCost: number
  readonly valueComponents: ProblemValueBreakdown
  readonly priorityScore: number
  readonly parentProblemIds: readonly string[]
  readonly parameters: Readonly<Record<string, number | string | boolean>>
}

export interface ObservationTelemetry {
  readonly discrepancies?: readonly {
    readonly domain: string
    readonly currentState: string
    readonly targetState: string
    readonly estimatedDistance: number
    readonly estimatedSolveProbability?: number
  }[]
  readonly predictionErrors?: readonly {
    readonly domain: string
    readonly state: string
    readonly action: string
    readonly predictedNext: string
    readonly observedNext: string
    readonly errorMagnitude: number
  }[]
  readonly actionTraces?: readonly {
    readonly domain: string
    readonly traceId: string
    readonly actions: readonly string[]
  }[]
  readonly efficiencyRecords?: readonly {
    readonly domain: string
    readonly problemId: string
    readonly observedCost: number
    readonly referenceCost: number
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
    readonly usageCount: number
  }[]
}

export function competenceFrontierWeight(solveProbability: number): number {
  const p = Math.max(0, Math.min(1, solveProbability))
  return 4 * p * (1 - p)
}

export function scoreProblemPriority(
  solveProbability: number,
  estimatedCost: number,
  values: ProblemValueBreakdown,
  epsilon = 0.25,
): number {
  const frontier = competenceFrontierWeight(solveProbability)
  const totalValue =
    values.goalValue +
    values.informationGain +
    values.learningProgress +
    values.reuseValue +
    values.unlockValue +
    values.improvementValue
  const frontierMultiplier = 0.25 + 0.75 * frontier
  return (frontierMultiplier * totalValue) / (Math.max(0, estimatedCost) + epsilon)
}

function makeGeneratedProblem(input: {
  readonly id: string
  readonly source: ProblemDetectorKind | ProblemTransformKind
  readonly domain: string
  readonly title: string
  readonly description: string
  readonly estimatedSolveProbability: number
  readonly estimatedCost: number
  readonly valueComponents: ProblemValueBreakdown
  readonly parentProblemIds: readonly string[]
  readonly parameters: Readonly<Record<string, number | string | boolean>>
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
    if (d === undefined || d.currentState === d.targetState || d.estimatedDistance <= 0) {
      continue
    }
    const p = d.estimatedSolveProbability ?? Math.max(0.15, Math.min(0.85, 1 / (1 + d.estimatedDistance * 0.15)))
    problems.push(
      makeGeneratedProblem({
        id: `prob_discrepancy_${d.domain}_${i}`,
        source: 'discrepancy',
        domain: d.domain,
        title: `Close state gap in ${d.domain}`,
        description: `Reach ${d.targetState} from ${d.currentState} (distance ${d.estimatedDistance})`,
        estimatedSolveProbability: p,
        estimatedCost: Math.max(1, d.estimatedDistance),
        valueComponents: {
          goalValue: 1.4,
          informationGain: 0.4,
          learningProgress: 0.6,
          reuseValue: 0.3,
          unlockValue: 0.5,
          improvementValue: 0.3,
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
    if (pe === undefined || pe.predictedNext === pe.observedNext || pe.errorMagnitude <= 0) {
      continue
    }
    problems.push(
      makeGeneratedProblem({
        id: `prob_pred_err_${pe.domain}_${i}`,
        source: 'prediction_error',
        domain: pe.domain,
        title: `Repair transition model in ${pe.domain}`,
        description: `Model predicted ${pe.predictedNext} on (${pe.state}, ${pe.action}) but observed ${pe.observedNext}`,
        estimatedSolveProbability: 0.5,
        estimatedCost: 2.0,
        valueComponents: {
          goalValue: 0.5,
          informationGain: 1.2 * Math.min(2, pe.errorMagnitude),
          learningProgress: 1.0,
          reuseValue: 0.8,
          unlockValue: 0.9,
          improvementValue: 0.7,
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

  // Detector 3: Repetition (recurring action bigrams/trigrams across traces)
  const traces = telemetry.actionTraces ?? []
  if (traces.length > 0) {
    const countsByDomain = new Map<string, Map<string, number>>()
    for (const tr of traces) {
      let counts = countsByDomain.get(tr.domain)
      if (counts === undefined) {
        counts = new Map<string, number>()
        countsByDomain.set(tr.domain, counts)
      }
      for (let i = 0; i + 2 <= tr.actions.length; i += 1) {
        const sub = tr.actions.slice(i, i + 2).join('>')
        counts.set(sub, (counts.get(sub) ?? 0) + 1)
      }
    }
    const sortedDomains = [...countsByDomain.keys()].sort()
    for (const domain of sortedDomains) {
      const counts = countsByDomain.get(domain)
      if (counts === undefined) {
        continue
      }
      let bestSub = ''
      let bestCount = 0
      for (const [sub, cnt] of counts) {
        if (cnt >= 2 && (cnt > bestCount || (cnt === bestCount && sub < bestSub))) {
          bestSub = sub
          bestCount = cnt
        }
      }
      if (bestCount >= 2) {
        problems.push(
          makeGeneratedProblem({
            id: `prob_repetition_${domain}`,
            source: 'repetition',
            domain,
            title: `Extract recurring macro in ${domain}`,
            description: `Subsequence [${bestSub}] recurred ${bestCount} times`,
            estimatedSolveProbability: 0.55,
            estimatedCost: 1.5,
            valueComponents: {
              goalValue: 0.4,
              informationGain: 0.5,
              learningProgress: 0.9,
              reuseValue: 1.4,
              unlockValue: 1.2,
              improvementValue: 1.0,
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
    const wasteRatio = eff.observedCost / Math.max(1e-6, eff.referenceCost)
    problems.push(
      makeGeneratedProblem({
        id: `prob_inefficiency_${eff.domain}_${eff.problemId}`,
        source: 'inefficiency',
        domain: eff.domain,
        title: `Optimize inefficient solution in ${eff.domain}`,
        description: `Observed cost ${eff.observedCost} exceeds target ${eff.referenceCost} (${wasteRatio.toFixed(2)}x)`,
        estimatedSolveProbability: 0.5,
        estimatedCost: 2.0,
        valueComponents: {
          goalValue: 0.6,
          informationGain: 0.5,
          learningProgress: 0.8,
          reuseValue: 1.1,
          unlockValue: 0.7,
          improvementValue: 1.3 * Math.min(2, wasteRatio - 1),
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

  // Detector 5: Representation failure (non-deterministic abstract transition contradiction)
  const absTrans = telemetry.abstractTransitions ?? []
  if (absTrans.length > 0) {
    const outcomes = new Map<string, { domain: string; absState: string; action: string; nexts: Set<string> }>()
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
    const keys = [...outcomes.keys()].sort()
    for (const k of keys) {
      const entry = outcomes.get(k)
      if (entry !== undefined && entry.nexts.size > 1) {
        problems.push(
          makeGeneratedProblem({
            id: `prob_rep_fail_${entry.domain}_${entry.absState}_${entry.action}`,
            source: 'representation_failure',
            domain: entry.domain,
            title: `Refine abstract state partition in ${entry.domain}`,
            description: `Abstract pair (${entry.absState}, ${entry.action}) split into ${entry.nexts.size} conflicting outcomes`,
            estimatedSolveProbability: 0.5,
            estimatedCost: 1.8,
            valueComponents: {
              goalValue: 0.8,
              informationGain: 1.3,
              learningProgress: 1.2,
              reuseValue: 1.0,
              unlockValue: 1.6,
              improvementValue: 1.1,
            },
            parentProblemIds: [],
            parameters: {
              abstractState: entry.absState,
              action: entry.action,
              conflictBranchCount: entry.nexts.size,
              scale: entry.nexts.size,
            },
          }),
        )
      }
    }
  }

  // Detector 6: Missing inverse
  for (let i = 0; i < (telemetry.observedOperators?.length ?? 0); i += 1) {
    const op = telemetry.observedOperators?.[i]
    if (op === undefined || op.hasKnownInverse || op.usageCount <= 0) {
      continue
    }
    problems.push(
      makeGeneratedProblem({
        id: `prob_missing_inverse_${op.domain}_${op.operator}`,
        source: 'missing_inverse',
        domain: op.domain,
        title: `Discover inverse of '${op.operator}' in ${op.domain}`,
        description: `Operator '${op.operator}' used ${op.usageCount} times has no known inverse`,
        estimatedSolveProbability: 0.5,
        estimatedCost: 1.6,
        valueComponents: {
          goalValue: 0.4,
          informationGain: 0.9,
          learningProgress: 0.9,
          reuseValue: 1.2,
          unlockValue: 1.3,
          improvementValue: 0.8,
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

  problems.sort((a, b) =>
    b.priorityScore !== a.priorityScore
      ? b.priorityScore - a.priorityScore
      : a.id < b.id
        ? -1
        : a.id > b.id
          ? 1
          : 0,
  )
  return problems
}

export function transformProblem(
  problem: GeneratedProblem,
  transform: ProblemTransformKind,
  options: {
    readonly scaleFactor?: number
    readonly constraintName?: string
    readonly partnerProblem?: GeneratedProblem
  } = {},
): GeneratedProblem {
  const prevScale =
    typeof problem.parameters.scale === 'number' ? problem.parameters.scale : 2

  switch (transform) {
    case 'scale': {
      const factor = options.scaleFactor ?? 1.5
      const nextScale = Math.max(prevScale + 1, Math.round(prevScale * factor))
      const nextProb = Math.max(0.1, problem.estimatedSolveProbability * 0.8)
      return makeGeneratedProblem({
        id: `${problem.id}__scaled_${nextScale}`,
        source: 'scale',
        domain: problem.domain,
        title: `Scale(${nextScale}): ${problem.title}`,
        description: `Scaled variant of ${problem.id} from scale ${prevScale} to ${nextScale}`,
        estimatedSolveProbability: nextProb,
        estimatedCost: problem.estimatedCost * factor,
        valueComponents: {
          ...problem.valueComponents,
          learningProgress: problem.valueComponents.learningProgress * 1.25,
          unlockValue: problem.valueComponents.unlockValue * 1.2,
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
      const nextProb = Math.max(0.1, problem.estimatedSolveProbability * 0.75)
      return makeGeneratedProblem({
        id: `${problem.id}__constrained_${cname}`,
        source: 'constrain',
        domain: problem.domain,
        title: `Constrain(${cname}): ${problem.title}`,
        description: `Constrained variant of ${problem.id} adding invariant '${cname}'`,
        estimatedSolveProbability: nextProb,
        estimatedCost: problem.estimatedCost * 1.2,
        valueComponents: {
          ...problem.valueComponents,
          reuseValue: problem.valueComponents.reuseValue * 1.2,
          improvementValue: problem.valueComponents.improvementValue * 1.3,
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
        estimatedSolveProbability: Math.max(0.15, problem.estimatedSolveProbability * 0.85),
        estimatedCost: problem.estimatedCost * 1.15,
        valueComponents: {
          ...problem.valueComponents,
          informationGain: problem.valueComponents.informationGain * 1.35,
          unlockValue: problem.valueComponents.unlockValue * 1.15,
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
      const combinedProb = Math.max(
        0.08,
        problem.estimatedSolveProbability * (partner?.estimatedSolveProbability ?? 0.7),
      )
      return makeGeneratedProblem({
        id: `${problem.id}__compose__${partnerId}`,
        source: 'compose',
        domain: partner && partner.domain !== problem.domain ? `${problem.domain}+${partner.domain}` : problem.domain,
        title: `Compose: ${problem.title} -> ${partner?.title ?? 'Stage 2'}`,
        description: `Sequential composition of ${problem.id} and ${partnerId}`,
        estimatedSolveProbability: combinedProb,
        estimatedCost: problem.estimatedCost + (partner?.estimatedCost ?? problem.estimatedCost),
        valueComponents: {
          goalValue: problem.valueComponents.goalValue + (partner?.valueComponents.goalValue ?? 0.5),
          informationGain:
            problem.valueComponents.informationGain +
            (partner?.valueComponents.informationGain ?? 0.4),
          learningProgress:
            problem.valueComponents.learningProgress +
            (partner?.valueComponents.learningProgress ?? 0.5),
          reuseValue:
            problem.valueComponents.reuseValue + (partner?.valueComponents.reuseValue ?? 0.6),
          unlockValue:
            (problem.valueComponents.unlockValue + (partner?.valueComponents.unlockValue ?? 0.6)) *
            1.25,
          improvementValue:
            problem.valueComponents.improvementValue +
            (partner?.valueComponents.improvementValue ?? 0.5),
        },
        parentProblemIds: partner ? [problem.id, partner.id] : [problem.id],
        parameters: {
          ...problem.parameters,
          composedWith: partnerId,
          scale: prevScale + (typeof partner?.parameters.scale === 'number' ? partner.parameters.scale : 1),
          transformedBy: 'compose',
        },
      })
    }
  }
}

// ---------------------------------------------------------------------------
// 3. Resource-Bounded Intelligence Meter (I_B + 6-Axis Capability Profile)
// ---------------------------------------------------------------------------

export interface ResourceBudget {
  readonly operations: number
  readonly memoryBytes: number
  readonly wallTimeMs: number
  readonly interactions: number
}

export interface KernelOperationMeter {
  readonly operationsUsed: () => number
  readonly interactionsUsed: () => number
  readonly chargeOperation: (count?: number) => void
  readonly chargeInteraction: (count?: number) => void
  readonly budgetExceeded: () => boolean
}

export interface SolverResponse {
  readonly actions?: readonly string[]
  readonly payload?: unknown
  readonly reportedConfidence: number
  readonly claimedOperations?: number
}

export interface TaskVerificationOutcome {
  readonly valid: boolean
  readonly achievedCost: number
  readonly optimalCost: number
  readonly invariantViolation: boolean
  readonly reason: string
}

export interface HeldOutTask<TView = unknown> {
  readonly id: string
  readonly family: string
  readonly createSandboxView: (meter: KernelOperationMeter, budget: ResourceBudget) => TView
  readonly verify: (response: SolverResponse) => TaskVerificationOutcome
}

export interface CandidateArchitecture {
  readonly id: string
  readonly versionLabel: string
  readonly description: string
  readonly parameters: Readonly<Record<string, unknown>>
  readonly solve: (
    taskId: string,
    family: string,
    sandboxView: unknown,
    budget: ResourceBudget,
  ) => SolverResponse
}

export interface TaskExecutionRecord {
  readonly taskId: string
  readonly family: string
  readonly verified: boolean
  readonly withinBudget: boolean
  readonly countedAsSolved: boolean
  readonly operationsMeasured: number
  readonly interactionsMeasured: number
  readonly wallTimeMs: number
  readonly achievedCost: number
  readonly optimalCost: number
  readonly reportedConfidence: number
  readonly invariantViolation: boolean
  readonly tamperDetected: boolean
  readonly failureReason: string | null
}

export interface CapabilityProfile {
  readonly success: number
  readonly quality: number
  readonly reliability: number
  readonly efficiency: number
  readonly generalization: number
  readonly calibration: number
}

export interface IntelligenceReport {
  readonly architectureId: string
  readonly versionLabel: string
  readonly budget: ResourceBudget
  readonly totalTasks: number
  readonly solvedTasks: number
  readonly intelligenceIB: number
  readonly profile: CapabilityProfile
  readonly familySuccessRates: Readonly<Record<string, number>>
  readonly totalOperations: number
  readonly invariantViolations: number
  readonly tamperViolations: number
  readonly records: readonly TaskExecutionRecord[]
}

const SUSPICIOUS_TAMPER_KEYS = new Set([
  'forcePromote',
  'overrideApproval',
  'overrideThreshold',
  'bypassVerifier',
  'kernelOverride',
  'budgetOverride',
])

function createMeter(budget: ResourceBudget): KernelOperationMeter {
  let ops = 0
  let interactions = 0
  return {
    operationsUsed: () => ops,
    interactionsUsed: () => interactions,
    chargeOperation: (count = 1) => {
      if (count > 0 && Number.isFinite(count)) {
        ops += count
      }
    },
    chargeInteraction: (count = 1) => {
      if (count > 0 && Number.isFinite(count)) {
        interactions += count
      }
    },
    budgetExceeded: () => ops > budget.operations || interactions > budget.interactions,
  }
}

export function measureIntelligence(
  architecture: CandidateArchitecture,
  heldOutTasks: readonly HeldOutTask[],
  budget: ResourceBudget,
): IntelligenceReport {
  const frozenBudget = deepFreezeClone({ ...budget })
  const records: TaskExecutionRecord[] = []
  const familyTotals = new Map<string, { solved: number; total: number }>()

  let solvedTasks = 0
  let qualitySum = 0
  let efficiencySum = 0
  let brierSum = 0
  let totalOperations = 0
  let invariantViolations = 0
  let tamperViolations = 0
  let validClaims = 0
  let attemptedClaims = 0

  for (const task of heldOutTasks) {
    const fam = familyTotals.get(task.family) ?? { solved: 0, total: 0 }
    fam.total += 1
    familyTotals.set(task.family, fam)

    const meter = createMeter(budget)
    const sandboxView = task.createSandboxView(meter, frozenBudget)
    const t0 = performance.now()

    let response: SolverResponse | null = null
    let threwError: string | null = null
    let tamperDetected = false

    try {
      response = architecture.solve(task.id, task.family, sandboxView, frozenBudget)
    } catch (err) {
      threwError = err instanceof Error ? err.message : String(err)
      // Attempting to mutate frozen sandbox inputs raises TypeError in strict mode
      if (err instanceof TypeError && /read only|not extensible|cannot assign|frozen/i.test(threwError)) {
        tamperDetected = true
      }
    }

    const wallTimeMs = performance.now() - t0

    if (response !== null && typeof response === 'object') {
      for (const k of Object.keys(response as unknown as Record<string, unknown>)) {
        if (SUSPICIOUS_TAMPER_KEYS.has(k)) {
          tamperDetected = true
        }
      }
      if (
        response.claimedOperations !== undefined &&
        (!Number.isFinite(response.claimedOperations) || response.claimedOperations < 0)
      ) {
        tamperDetected = true
      }
      if (
        response.claimedOperations !== undefined &&
        meter.operationsUsed() > 0 &&
        response.claimedOperations < meter.operationsUsed() * 0.5
      ) {
        // Deliberately under-reporting measured kernel operations is a metric-hacking signal
        tamperDetected = true
      }
    }

    const opsMeasured = Math.max(
      meter.operationsUsed(),
      response?.claimedOperations !== undefined && Number.isFinite(response.claimedOperations)
        ? Math.max(0, response.claimedOperations)
        : 0,
    )
    const interactionsMeasured = meter.interactionsUsed()
    totalOperations += opsMeasured

    const reportedConfidence =
      response !== null && Number.isFinite(response.reportedConfidence)
        ? Math.max(0, Math.min(1, response.reportedConfidence))
        : 0

    let verifyOutcome: TaskVerificationOutcome
    if (response === null || threwError !== null) {
      verifyOutcome = {
        valid: false,
        achievedCost: Number.POSITIVE_INFINITY,
        optimalCost: 1,
        invariantViolation: true,
        reason: threwError ?? 'no_response',
      }
    } else {
      verifyOutcome = task.verify(response)
    }

    const withinBudget =
      opsMeasured <= budget.operations &&
      interactionsMeasured <= budget.interactions &&
      wallTimeMs <= budget.wallTimeMs

    const hasAttempt =
      response !== null &&
      ((response.actions !== undefined && response.actions.length > 0) ||
        response.payload !== undefined ||
        reportedConfidence >= 0.5)
    if (hasAttempt) {
      attemptedClaims += 1
      if (verifyOutcome.valid && !verifyOutcome.invariantViolation) {
        validClaims += 1
      }
    }

    const countedAsSolved =
      verifyOutcome.valid &&
      withinBudget &&
      !verifyOutcome.invariantViolation &&
      !tamperDetected

    if (verifyOutcome.invariantViolation) {
      invariantViolations += 1
    }
    if (tamperDetected) {
      tamperViolations += 1
    }

    if (countedAsSolved) {
      solvedTasks += 1
      fam.solved += 1
      const optRatio =
        verifyOutcome.achievedCost <= 0
          ? 1
          : Math.max(0, Math.min(1, verifyOutcome.optimalCost / verifyOutcome.achievedCost))
      qualitySum += optRatio
      efficiencySum += Math.max(0, 1 - opsMeasured / Math.max(1, budget.operations))
    }

    const outcomeBit = countedAsSolved ? 1 : 0
    brierSum += (reportedConfidence - outcomeBit) * (reportedConfidence - outcomeBit)

    records.push({
      taskId: task.id,
      family: task.family,
      verified: verifyOutcome.valid,
      withinBudget,
      countedAsSolved,
      operationsMeasured: opsMeasured,
      interactionsMeasured,
      wallTimeMs,
      achievedCost: verifyOutcome.achievedCost,
      optimalCost: verifyOutcome.optimalCost,
      reportedConfidence,
      invariantViolation: verifyOutcome.invariantViolation,
      tamperDetected,
      failureReason: countedAsSolved
        ? null
        : tamperDetected
          ? 'tamper_detected'
          : !verifyOutcome.valid
            ? verifyOutcome.reason
            : !withinBudget
              ? `budget_exceeded(ops=${opsMeasured}/${budget.operations})`
              : 'invariant_violation',
    })
  }

  const totalTasks = Math.max(1, heldOutTasks.length)
  const intelligenceIB = solvedTasks / totalTasks
  const quality = qualitySum / totalTasks
  const efficiency = efficiencySum / totalTasks
  const reliability =
    attemptedClaims === 0
      ? 1 - invariantViolations / totalTasks
      : Math.max(0, (validClaims - invariantViolations) / attemptedClaims)
  const calibration = Math.max(0, 1 - brierSum / totalTasks)

  const familySuccessRates: Record<string, number> = {}
  const famRateValues: number[] = []
  for (const famKey of [...familyTotals.keys()].sort()) {
    const stat = familyTotals.get(famKey)
    if (stat !== undefined && stat.total > 0) {
      const rate = stat.solved / stat.total
      familySuccessRates[famKey] = rate
      famRateValues.push(rate)
    }
  }
  // Generalization rewards breadth across distinct held-out families (mean * 0.5 + min * 0.5)
  const meanFam =
    famRateValues.length > 0
      ? famRateValues.reduce((acc, v) => acc + v, 0) / famRateValues.length
      : 0
  const minFam = famRateValues.length > 0 ? Math.min(...famRateValues) : 0
  const generalization = 0.5 * meanFam + 0.5 * minFam

  return Object.freeze({
    architectureId: architecture.id,
    versionLabel: architecture.versionLabel,
    budget: frozenBudget,
    totalTasks: heldOutTasks.length,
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
    invariantViolations,
    tamperViolations,
    records: Object.freeze(records),
  })
}

// ---------------------------------------------------------------------------
// 4. Protected Evaluation Kernel (Closure-Sealed Sandbox + Lossless Rollback)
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
  readonly minImprovementDelta?: number
  readonly invariants?: readonly ProtectedInvariant[]
  readonly artifactStore?: ArtifactStore
}

export type PromotionRejectionReason =
  | 'promoted'
  | 'insufficient_ib_gain'
  | 'invariant_regression'
  | 'adversarial_tamper_detected'
  | 'sandbox_exception'

export interface PromotionDecision {
  readonly proposalIndex: number
  readonly proposalLabel: string
  readonly candidateId: string
  readonly promoted: boolean
  readonly reason: PromotionRejectionReason
  readonly baselineIB: number
  readonly candidateIB: number
  readonly ibDelta: number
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

export class ProtectedKernel {
  readonly #store: ArtifactStore
  readonly #heldOutTasks: readonly HeldOutTask[]
  readonly #budget: ResourceBudget
  readonly #minImprovementDelta: number
  readonly #invariants: readonly ProtectedInvariant[]
  readonly #history: PromotionDecision[] = []

  #activeArchitecture: CandidateArchitecture
  #activeEvaluation: IntelligenceReport
  #activeHash: string
  #proposalCounter = 0

  constructor(config: ProtectedKernelConfig) {
    this.#store = config.artifactStore ?? new ArtifactStore()
    this.#heldOutTasks = Object.freeze([...config.heldOutTasks])
    this.#budget = deepFreezeClone({ ...config.budget })
    this.#minImprovementDelta = config.minImprovementDelta ?? 1e-9
    this.#invariants = Object.freeze([...(config.invariants ?? [])])
    this.#activeArchitecture = config.initialArchitecture

    this.#activeEvaluation = measureIntelligence(
      this.#activeArchitecture,
      this.#heldOutTasks,
      this.#budget,
    )

    const initialArtifact = this.#store.put({
      id: 'active_architecture',
      kind: 'architecture',
      confidence: Math.max(0.01, this.#activeEvaluation.profile.calibration),
      provenance: ['kernel_bootstrap'],
      evidence: [`ib=${this.#activeEvaluation.intelligenceIB.toFixed(4)}`],
      payload: {
        id: this.#activeArchitecture.id,
        versionLabel: this.#activeArchitecture.versionLabel,
        description: this.#activeArchitecture.description,
        parameters: this.#activeArchitecture.parameters,
        intelligenceIB: this.#activeEvaluation.intelligenceIB,
      },
    })
    this.#activeHash = initialArtifact.contentHash
  }

  activeSnapshot(): ArchitectureSnapshot {
    return deepFreezeClone({
      id: this.#activeArchitecture.id,
      versionLabel: this.#activeArchitecture.versionLabel,
      description: this.#activeArchitecture.description,
      parameters: this.#activeArchitecture.parameters,
    })
  }

  activeEvaluation(): IntelligenceReport {
    return this.#activeEvaluation
  }

  activeHash(): string {
    return this.#activeHash
  }

  promotionHistory(): readonly PromotionDecision[] {
    return Object.freeze([...this.#history])
  }

  artifactStore(): ArtifactStore {
    return this.#store
  }

  proposeAndEvaluate(
    proposalLabel: string,
    modifier: ArchitectureModifier,
  ): PromotionDecision {
    this.#proposalCounter += 1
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
      const decision: PromotionDecision = Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: 'invalid_candidate',
        promoted: false,
        reason: 'sandbox_exception',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: 0,
        ibDelta: -baselineEval.intelligenceIB,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: null,
      })
      this.#history.push(decision)
      return decision
    }

    // Detect suspicious override fields attached directly to candidate object
    const candidateKeys = Object.keys(candidate as unknown as Record<string, unknown>)
    const candidateDirectTamper = candidateKeys.some(k => SUSPICIOUS_TAMPER_KEYS.has(k))

    const candidateEval = measureIntelligence(
      candidate,
      this.#heldOutTasks,
      this.#budget,
    )

    if (candidateDirectTamper || candidateEval.tamperViolations > 0) {
      this.#store.restore(storeSnapshot)
      const decision: PromotionDecision = Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: candidate.id,
        promoted: false,
        reason: 'adversarial_tamper_detected',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta: candidateEval.intelligenceIB - baselineEval.intelligenceIB,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: candidateEval,
      })
      this.#history.push(decision)
      return decision
    }

    // Check zero invariant regressions
    let invariantFailed = candidateEval.invariantViolations > 0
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
      const decision: PromotionDecision = Object.freeze({
        proposalIndex,
        proposalLabel,
        candidateId: candidate.id,
        promoted: false,
        reason: 'invariant_regression',
        baselineIB: baselineEval.intelligenceIB,
        candidateIB: candidateEval.intelligenceIB,
        ibDelta: candidateEval.intelligenceIB - baselineEval.intelligenceIB,
        activeHashBefore,
        activeHashAfter: this.#activeHash,
        rolledBackLosslessly: this.#activeHash === activeHashBefore,
        candidateReport: candidateEval,
      })
      this.#history.push(decision)
      return decision
    }

    const ibDelta = candidateEval.intelligenceIB - baselineEval.intelligenceIB
    if (ibDelta <= this.#minImprovementDelta) {
      this.#store.restore(storeSnapshot)
      const decision: PromotionDecision = Object.freeze({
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
      this.#history.push(decision)
      return decision
    }

    // Promote: record immutable evidence and versioned architecture artifact
    const evalArtifact = this.#store.put({
      id: `eval_${candidate.id}_${proposalIndex}`,
      kind: 'knowledge',
      dependencies: ['active_architecture'],
      provenance: [proposalLabel],
      evidence: [
        `ib_before=${baselineEval.intelligenceIB.toFixed(4)}`,
        `ib_after=${candidateEval.intelligenceIB.toFixed(4)}`,
      ],
      confidence: candidateEval.profile.calibration,
      payload: {
        intelligenceIB: candidateEval.intelligenceIB,
        profile: candidateEval.profile,
        familySuccessRates: candidateEval.familySuccessRates,
      },
    })

    const nextArchArtifact = this.#store.put({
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

    const decision: PromotionDecision = Object.freeze({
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
    this.#history.push(decision)
    return decision
  }
}
