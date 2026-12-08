/**
 * Pure-Discrete Computational Ecology:
 * 1. Eight-Axis Exact-Rational Pareto Stepping-Stone Archive (`CapabilityArchive`) with
 *    objective executable capability measurement (`measureCapabilityMetrics`).
 * 2. Exact BigInt Break-Even Abstraction Economics (with non-use corpus bloat tax) +
 *    2-Competitive Deterministic Online Ski-Rental (`OnlineSkiRentalAmortizer`).
 * 3. Real Executable Co-Evolving Capability-Challenge Matrix (`CoEvolutionMatrix`) where
 *    agents carry and transfer actual executable `ExecutableCapabilityModule` functions
 *    (ZERO string-flag cheats).
 * 4. Exact-Rational Interventional Causal Science Lab (`InterventionalScienceLab`) using
 *    exact rank-biserial concordance association (`exactConcordanceAssociation`, ZERO
 *    float Pearson / `Math.sqrt`) and true `do()` knockouts/knock-ins.
 * 5. Pure-BigInt Fixed-Space Saturation vs Open-Ended Framework Expansion Dynamics.
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point numbers, zero `1e-12`, zero `Math.*`, zero PRNGs, zero `performance.now()`.
 */

import {
  KRAFT_STOP_TOKEN,
  MAX_KRAFT_CODE_LENGTH_BITS,
  ONE_RATIO,
  OnlineSkiRentalAmortizer,
  ZERO_RATIO,
  bigintAbs,
  canonicalValueDescriptionBits,
  checkExactBreakEven,
  deepImmutableSnapshot,
  hasAccessorProperty,
  hasDeepAccessorOrProxy,
  hasNonEnumerableOrSymbolOwnKey,
  isOpaqueNativeOrBoundFunction,
  isPlainObjectPrototype,
  isValidDiscreteCandidateIr,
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
  readPlainStringProperty,
  sanitizeAndFreezeFunction,
  serializedIrBitLength,
  validateDiscreteCandidateIr,
  type BoundaryStepMeter,
  type DiscreteCandidateIr,
  type ExactBreakEvenResult,
  type ExactRatio,
  type OnlineSkiRentalStatus,
} from '../base/minimal-kernel'

export {
  ONE_RATIO,
  OnlineSkiRentalAmortizer,
  ZERO_RATIO,
  checkExactBreakEven,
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
  type ExactBreakEvenResult,
  type ExactRatio,
  type OnlineSkiRentalStatus,
}

function ratioAbs(r: ExactRatio): ExactRatio {
  return makeRatio(bigintAbs(r.num), r.den)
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

// ---------------------------------------------------------------------------
// 1. Capability Algebra & Eight-Axis Exact-Rational Pareto Archive
// ---------------------------------------------------------------------------

export const CAPABILITY_METRIC_AXES = [
  'utility',
  'novelty',
  'generality',
  'efficiency',
  'composability',
  'reliability',
  'explanatory',
  'transferability',
] as const

export type CapabilityMetricAxis = (typeof CAPABILITY_METRIC_AXES)[number]

export interface CapabilityCostProfile {
  readonly discoveryCost: bigint
  readonly executionCost: bigint
  readonly memoryCost: bigint
  readonly interactionCost: bigint
}

export interface CapabilityMetrics {
  readonly utility: ExactRatio
  readonly novelty: ExactRatio
  readonly generality: ExactRatio
  readonly efficiency: ExactRatio
  readonly composability: ExactRatio
  readonly reliability: ExactRatio
  readonly explanatory: ExactRatio
  readonly transferability: ExactRatio
}

export interface CapabilityEvidence {
  readonly verifiedRuns: bigint
  readonly passedRuns: bigint
  readonly domainsTested: readonly string[]
}

export interface Capability<TInput = unknown, TOutput = unknown> {
  readonly id: string
  readonly domain: string
  readonly inputKind?: string
  readonly outputKind?: string
  readonly cost: CapabilityCostProfile
  readonly deps: readonly string[]
  readonly metrics: CapabilityMetrics
  readonly evidence: CapabilityEvidence
  readonly generation: bigint
  readonly apply: (input: TInput) => TOutput
  readonly verify: (input: TInput, output: TOutput) => boolean
}

export function capabilityMetricVector(metrics: CapabilityMetrics): readonly ExactRatio[] {
  return [
    metrics.utility,
    metrics.novelty,
    metrics.generality,
    metrics.efficiency,
    metrics.composability,
    metrics.reliability,
    metrics.explanatory,
    metrics.transferability,
  ]
}

function assertValidMetrics(id: string, metrics: CapabilityMetrics): void {
  for (const axis of CAPABILITY_METRIC_AXES) {
    const val = metrics[axis]
    if (ratioLt(val, ZERO_RATIO) || ratioGt(val, ONE_RATIO)) {
      throw new Error(
        `Capability '${id}' metric '${axis}' must be in [0, 1], got ${ratioFormat(val)}`,
      )
    }
  }
}

/**
 * Exact multi-objective Pareto dominance over Q^8 (ZERO floating-point epsilon!).
 */
export function paretoDominates(a: CapabilityMetrics, b: CapabilityMetrics): boolean {
  let strictlyBetter = false
  for (const axis of CAPABILITY_METRIC_AXES) {
    const cmp = ratioCmp(a[axis], b[axis])
    if (cmp < 0) {
      return false
    }
    if (cmp > 0) {
      strictlyBetter = true
    }
  }
  return strictlyBetter
}

/**
 * Computes all 8 exact-rational capability axes objectively from concrete discrete execution
 * runs, interface composability across peer capabilities, and description size — ZERO hardcoded
 * oracle metric constants!
 */
export function measureCapabilityMetrics<TInput, TOutput>(options: {
  readonly apply: (input: TInput) => TOutput
  readonly verifyStandalone: (input: TInput, output: TOutput) => boolean
  readonly verifyEndToEnd: (input: TInput, output: TOutput) => boolean
  readonly primaryInputs: readonly TInput[]
  readonly transferInputs: readonly TInput[]
  readonly executionCost: bigint
  readonly referenceCostBudget: bigint
  readonly astNodeCount: bigint
  readonly inputKind: string
  readonly outputKind: string
  readonly peerSignatures: readonly { readonly inputKind: string; readonly outputKind: string }[]
  readonly existingBehaviorSignatures: ReadonlySet<string>
  readonly domainsPassed: bigint
  readonly totalDomains: bigint
}): {
  readonly metrics: CapabilityMetrics
  readonly evidence: CapabilityEvidence
  readonly behaviorSignature: string
} {
  let e2ePassed = 0n
  let standalonePassed = 0n
  const outputTrace: string[] = []

  for (const inp of options.primaryInputs) {
    const out = options.apply(inp)
    outputTrace.push(String(out))
    if (options.verifyStandalone(inp, out)) {
      standalonePassed += 1n
    }
    if (options.verifyEndToEnd(inp, out)) {
      e2ePassed += 1n
    }
  }

  let transferPassed = 0n
  for (const inp of options.transferInputs) {
    const out = options.apply(inp)
    if (options.verifyStandalone(inp, out)) {
      transferPassed += 1n
    }
  }

  const totalPrimary = BigInt(options.primaryInputs.length)
  const totalTransfer = BigInt(options.transferInputs.length)
  const behaviorSignature = `${options.inputKind}->${options.outputKind}|${outputTrace.join(';')}`

  const utility = totalPrimary > 0n ? makeRatio(e2ePassed, totalPrimary) : ZERO_RATIO
  const reliability = totalPrimary > 0n ? makeRatio(standalonePassed, totalPrimary) : ZERO_RATIO
  const novelty = options.existingBehaviorSignatures.has(behaviorSignature)
    ? makeRatio(1n, 10n)
    : ONE_RATIO
  const generality =
    options.totalDomains > 0n
      ? clampRatio01(makeRatio(options.domainsPassed, options.totalDomains))
      : ZERO_RATIO

  const refBudget = options.referenceCostBudget > 0n ? options.referenceCostBudget : 1n
  const efficiency =
    options.executionCost >= refBudget
      ? ZERO_RATIO
      : makeRatio(refBudget - options.executionCost, refBudget)

  // Objective composability: fraction of peer interfaces this capability can chain into or out of
  let compatiblePeers = 0n
  for (const peer of options.peerSignatures) {
    if (peer.inputKind === options.outputKind || peer.outputKind === options.inputKind) {
      compatiblePeers += 1n
    }
  }
  const composability =
    options.peerSignatures.length > 0
      ? makeRatio(compatiblePeers, BigInt(options.peerSignatures.length))
      : ZERO_RATIO

  const astDen = options.astNodeCount > 0n ? options.astNodeCount + 1n : 2n
  const explanatory = makeRatio(2n, astDen > 2n ? astDen : 2n)
  const transferability = totalTransfer > 0n ? makeRatio(transferPassed, totalTransfer) : ZERO_RATIO

  return {
    metrics: Object.freeze({
      utility,
      novelty,
      generality,
      efficiency,
      composability,
      reliability,
      explanatory,
      transferability,
    }),
    evidence: Object.freeze({
      verifiedRuns: totalPrimary,
      passedRuns: standalonePassed,
      domainsTested: Object.freeze([options.inputKind]),
    }),
    behaviorSignature,
  }
}

export interface DiscoveryReachEntry<TInput = unknown, TOutput = unknown> {
  readonly capability: Capability<TInput, TOutput>
  readonly conditionalCost: bigint
  readonly missingDeps: readonly string[]
}

export function computeDiscoveryReach<TInput, TOutput>(
  candidates: readonly Capability<TInput, TOutput>[],
  library: readonly Capability<TInput, TOutput>[],
  budget: bigint,
): readonly DiscoveryReachEntry<TInput, TOutput>[] {
  if (budget < 0n) {
    throw new Error(`Budget must be non-negative bigint, got ${budget.toString()}`)
  }
  const libraryIds = new Set<string>(library.map(c => c.id))
  const catalogById = new Map<string, Capability<TInput, TOutput>>()
  for (const cap of library) {
    catalogById.set(cap.id, cap)
  }
  for (const cap of candidates) {
    catalogById.set(cap.id, cap)
  }

  const reachable: DiscoveryReachEntry<TInput, TOutput>[] = []

  for (const cand of candidates) {
    if (libraryIds.has(cand.id)) {
      const condCost = cand.cost.executionCost
      if (condCost <= budget) {
        reachable.push({
          capability: cand,
          conditionalCost: condCost,
          missingDeps: [],
        })
      }
      continue
    }

    const missing = new Set<string>()
    const stack: string[] = [...cand.deps]
    let unresolvable = false

    while (stack.length > 0) {
      const depId = stack.pop()
      if (depId === undefined || libraryIds.has(depId) || missing.has(depId)) {
        continue
      }
      const depCap = catalogById.get(depId)
      if (depCap === undefined) {
        unresolvable = true
        break
      }
      missing.add(depId)
      for (const transitive of depCap.deps) {
        if (!libraryIds.has(transitive) && !missing.has(transitive)) {
          stack.push(transitive)
        }
      }
    }

    if (unresolvable) {
      continue
    }

    let missingDiscoveryCost = 0n
    for (const depId of missing) {
      const depCap = catalogById.get(depId)
      if (depCap !== undefined) {
        missingDiscoveryCost += depCap.cost.discoveryCost
      }
    }

    const conditionalCost =
      cand.cost.discoveryCost + cand.cost.executionCost + missingDiscoveryCost
    if (conditionalCost <= budget) {
      reachable.push({
        capability: cand,
        conditionalCost,
        missingDeps: [...missing].sort(),
      })
    }
  }

  reachable.sort((a, b) =>
    a.capability.id < b.capability.id ? -1 : a.capability.id > b.capability.id ? 1 : 0,
  )
  return reachable
}

export interface ArchiveOptions {
  readonly maxCapacity?: bigint
  readonly selectionMode?: 'pareto' | 'greedy_scalar'
  readonly greedyKeepCount?: bigint
}

export type ArchiveInsertReason =
  | 'pareto_nondominated'
  | 'greedy_improved'
  | 'dominated'
  | 'below_greedy_threshold'
  | 'duplicate_id'
  | 'missing_dependency'

export interface ArchiveInsertResult {
  readonly id: string
  readonly accepted: boolean
  readonly reason: ArchiveInsertReason
  readonly evictedIds: readonly string[]
}

function l1MetricDistance(a: CapabilityMetrics, b: CapabilityMetrics): ExactRatio {
  let sum: ExactRatio = ZERO_RATIO
  for (const axis of CAPABILITY_METRIC_AXES) {
    sum = ratioAdd(sum, ratioAbs(ratioSub(a[axis], b[axis])))
  }
  return sum
}

export class CapabilityArchive<TInput = unknown, TOutput = unknown> {
  private readonly entries = new Map<string, Capability<TInput, TOutput>>()
  private readonly maxCapacity: bigint
  private readonly selectionMode: 'pareto' | 'greedy_scalar'
  private readonly greedyKeepCount: bigint

  constructor(options: ArchiveOptions = {}) {
    const capacity = options.maxCapacity ?? 32n
    if (capacity < 1n) {
      throw new Error(`Archive maxCapacity must be >= 1n, got ${capacity.toString()}`)
    }
    this.maxCapacity = capacity
    this.selectionMode = options.selectionMode ?? 'pareto'
    const rawKeep = options.greedyKeepCount ?? 1n
    const clampedMin = rawKeep < 1n ? 1n : rawKeep
    this.greedyKeepCount = clampedMin > capacity ? capacity : clampedMin
  }

  mode(): 'pareto' | 'greedy_scalar' {
    return this.selectionMode
  }

  capacity(): bigint {
    return this.maxCapacity
  }

  size(): bigint {
    return BigInt(this.entries.size)
  }

  has(id: string): boolean {
    return this.entries.has(id)
  }

  get(id: string): Capability<TInput, TOutput> | undefined {
    return this.entries.get(id)
  }

  all(): readonly Capability<TInput, TOutput>[] {
    return [...this.entries.values()].sort((a, b) =>
      a.id < b.id ? -1 : a.id > b.id ? 1 : 0,
    )
  }

  bestByAxis(axis: CapabilityMetricAxis): Capability<TInput, TOutput> | undefined {
    const items = this.all()
    if (items.length === 0) {
      return undefined
    }
    let best = items[0]
    for (let i = 1; i < items.length; i += 1) {
      const cand = items[i]
      if (cand === undefined || best === undefined) {
        continue
      }
      const cmpAxis = ratioCmp(cand.metrics[axis], best.metrics[axis])
      if (cmpAxis > 0) {
        best = cand
      } else if (cmpAxis === 0) {
        const cmpUtil = ratioCmp(cand.metrics.utility, best.metrics.utility)
        if (cmpUtil > 0 || (cmpUtil === 0 && cand.id < best.id)) {
          best = cand
        }
      }
    }
    return best
  }

  bestByUtility(): Capability<TInput, TOutput> | undefined {
    return this.bestByAxis('utility')
  }

  paretoFrontier(): readonly Capability<TInput, TOutput>[] {
    const items = this.all()
    return items.filter(
      cand => !items.some(other => other.id !== cand.id && paretoDominates(other.metrics, cand.metrics)),
    )
  }

  insert(capability: Capability<TInput, TOutput>): ArchiveInsertResult {
    assertValidMetrics(capability.id, capability.metrics)

    if (this.entries.has(capability.id)) {
      return {
        id: capability.id,
        accepted: false,
        reason: 'duplicate_id',
        evictedIds: [],
      }
    }

    if (this.selectionMode === 'greedy_scalar') {
      return this.insertGreedyScalar(capability)
    }
    return this.insertPareto(capability)
  }

  private insertGreedyScalar(capability: Capability<TInput, TOutput>): ArchiveInsertResult {
    const combined = [...this.entries.values(), capability]
    combined.sort((a, b) => {
      const uCmp = ratioCmp(b.metrics.utility, a.metrics.utility)
      if (uCmp !== 0) {
        return uCmp
      }
      if (a.cost.executionCost !== b.cost.executionCost) {
        return a.cost.executionCost < b.cost.executionCost ? -1 : 1
      }
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

    const keepNum = Number(this.greedyKeepCount)
    const kept = combined.slice(0, keepNum)
    const dropped = combined.slice(keepNum)
    const keptIds = new Set<string>(kept.map(c => c.id))

    if (!keptIds.has(capability.id)) {
      return {
        id: capability.id,
        accepted: false,
        reason: 'below_greedy_threshold',
        evictedIds: [],
      }
    }

    const evictedIds: string[] = []
    for (const d of dropped) {
      if (this.entries.delete(d.id)) {
        evictedIds.push(d.id)
      }
    }
    this.entries.set(capability.id, capability)
    evictedIds.sort()
    return {
      id: capability.id,
      accepted: true,
      reason: 'greedy_improved',
      evictedIds,
    }
  }

  private insertPareto(capability: Capability<TInput, TOutput>): ArchiveInsertResult {
    for (const existing of this.entries.values()) {
      if (paretoDominates(existing.metrics, capability.metrics)) {
        return {
          id: capability.id,
          accepted: false,
          reason: 'dominated',
          evictedIds: [],
        }
      }
    }

    const evictedIds: string[] = []
    for (const existing of this.entries.values()) {
      if (paretoDominates(capability.metrics, existing.metrics)) {
        this.entries.delete(existing.id)
        evictedIds.push(existing.id)
      }
    }

    this.entries.set(capability.id, capability)

    while (BigInt(this.entries.size) > this.maxCapacity) {
      const victimId = this.selectCrowdingVictim()
      if (victimId === null) {
        break
      }
      this.entries.delete(victimId)
      evictedIds.push(victimId)
    }

    evictedIds.sort()
    return {
      id: capability.id,
      accepted: true,
      reason: 'pareto_nondominated',
      evictedIds,
    }
  }

  private selectCrowdingVictim(): string | null {
    const items = this.all()
    if (items.length <= 1) {
      return null
    }

    // Protect single-axis champions so stepping stones on composability/novelty/generality survive
    const protectedIds = new Set<string>()
    for (const axis of CAPABILITY_METRIC_AXES) {
      const champ = this.bestByAxis(axis)
      if (champ !== undefined) {
        protectedIds.add(champ.id)
      }
    }

    const candidates = items.filter(c => !protectedIds.has(c.id))
    const pool = candidates.length > 0 ? candidates : items

    let victim: Capability<TInput, TOutput> | null = null
    let smallestNearestDist: ExactRatio | null = null

    for (const cand of pool) {
      let nearest: ExactRatio | null = null
      for (const other of items) {
        if (other.id === cand.id) {
          continue
        }
        const d = l1MetricDistance(cand.metrics, other.metrics)
        if (nearest === null || ratioLt(d, nearest)) {
          nearest = d
        }
      }
      if (nearest === null) {
        continue
      }
      if (victim === null || smallestNearestDist === null || ratioLt(nearest, smallestNearestDist)) {
        victim = cand
        smallestNearestDist = nearest
      } else if (ratioEq(nearest, smallestNearestDist)) {
        const uCmp = ratioCmp(cand.metrics.utility, victim.metrics.utility)
        if (uCmp < 0 || (uCmp === 0 && cand.id > victim.id)) {
          victim = cand
        }
      }
    }

    return victim ? victim.id : null
  }

  evolveGeneration(
    composer: (
      parents: readonly Capability<TInput, TOutput>[],
      generation: bigint,
    ) => readonly Capability<TInput, TOutput>[],
    generation: bigint,
  ): readonly ArchiveInsertResult[] {
    const parents = this.all()
    const parentIds = new Set<string>(parents.map(p => p.id))
    const proposals = composer(parents, generation)
    const results: ArchiveInsertResult[] = []

    for (const proposal of proposals) {
      const missingDep = proposal.deps.some(
        dep => !parentIds.has(dep) && !this.entries.has(dep),
      )
      if (missingDep) {
        results.push({
          id: proposal.id,
          accepted: false,
          reason: 'missing_dependency',
          evictedIds: [],
        })
        continue
      }
      results.push(this.insert(proposal))
    }

    return results
  }
}

// ---------------------------------------------------------------------------
// 2. Exact Break-Even Abstraction Economics + Corpus Bloat Tax + Ski-Rental
// ---------------------------------------------------------------------------

export type AmortizationVerdict =
  | 'amortized_net_savings'
  | 'exact_break_even'
  | 'not_amortized_horizon_too_short'
  | 'never_amortizes_no_per_problem_savings'

export interface AbstractionBreakEvenReport {
  readonly discoveryCost: bigint
  readonly independentCostPerProblem: bigint
  readonly abstractCostPerProblem: bigint
  readonly problemCount: bigint
  readonly nonUses: bigint
  readonly bloatTaxPerNonUse: bigint
  readonly savingsPerProblem: bigint
  readonly exactRatio: ExactRatio | null
  readonly breakEvenProblemCount: bigint | null
  readonly directTotalCost: bigint
  readonly abstractTotalCost: bigint
  readonly netSavings: bigint
  readonly relativeSavingsFraction: ExactRatio
  readonly asymptoticSavingsFraction: ExactRatio
  readonly profitable: boolean
  readonly verdict: AmortizationVerdict
}

export function computeAbstractionBreakEven(
  discoveryCost: bigint,
  independentCostPerProblem: bigint,
  abstractCostPerProblem: bigint,
  problemCount: bigint,
  nonUses: bigint = 0n,
  bloatTaxPerNonUse: bigint = 0n,
): AbstractionBreakEvenReport {
  const core: ExactBreakEvenResult = checkExactBreakEven(
    discoveryCost,
    independentCostPerProblem,
    abstractCostPerProblem,
    problemCount,
    nonUses,
    bloatTaxPerNonUse,
  )

  const directTotalCost = problemCount * independentCostPerProblem
  const abstractTotalCost =
    discoveryCost + problemCount * abstractCostPerProblem + nonUses * bloatTaxPerNonUse
  const relativeSavingsFraction =
    directTotalCost > 0n ? makeRatio(core.netSavings, directTotalCost) : ZERO_RATIO
  const asymptoticSavingsFraction =
    independentCostPerProblem > 0n && core.savingsPerUse > 0n
      ? makeRatio(core.savingsPerUse, independentCostPerProblem)
      : ZERO_RATIO

  if (core.savingsPerUse <= 0n) {
    return Object.freeze({
      discoveryCost,
      independentCostPerProblem,
      abstractCostPerProblem,
      problemCount,
      nonUses,
      bloatTaxPerNonUse,
      savingsPerProblem: core.savingsPerUse,
      exactRatio: null,
      breakEvenProblemCount: null,
      directTotalCost,
      abstractTotalCost,
      netSavings: core.netSavings,
      relativeSavingsFraction,
      asymptoticSavingsFraction,
      profitable: false,
      verdict: 'never_amortizes_no_per_problem_savings',
    })
  }

  const effectiveOverhead = discoveryCost + nonUses * bloatTaxPerNonUse
  const exactRatio = makeRatio(effectiveOverhead, core.savingsPerUse)

  let verdict: AmortizationVerdict
  if (core.netSavings > 0n) {
    verdict = 'amortized_net_savings'
  } else if (core.netSavings === 0n) {
    verdict = 'exact_break_even'
  } else {
    verdict = 'not_amortized_horizon_too_short'
  }

  return Object.freeze({
    discoveryCost,
    independentCostPerProblem,
    abstractCostPerProblem,
    problemCount,
    nonUses,
    bloatTaxPerNonUse,
    savingsPerProblem: core.savingsPerUse,
    exactRatio,
    breakEvenProblemCount: core.breakEvenUses,
    directTotalCost,
    abstractTotalCost,
    netSavings: core.netSavings,
    relativeSavingsFraction,
    asymptoticSavingsFraction,
    profitable: core.profitable,
    verdict,
  })
}

export function simulateOnlineSkiRental(
  discoveryCost: bigint,
  savingsPerUse: bigint,
  taskApplicabilitySchedule: readonly boolean[],
  bloatTaxPerNonUse: bigint = 0n,
): OnlineSkiRentalStatus {
  const amortizer = new OnlineSkiRentalAmortizer(
    discoveryCost,
    savingsPerUse,
    bloatTaxPerNonUse,
  )
  for (const applicable of taskApplicabilitySchedule) {
    amortizer.observeTask(applicable)
  }
  return amortizer.status()
}

// ---------------------------------------------------------------------------
// 3. Real Executable Co-Evolving Capability-Challenge Matrix (ZERO String Flags!)
// ---------------------------------------------------------------------------

export interface ProblemFamilyParams {
  readonly scale: bigint
  readonly maxStepBudget: bigint
  readonly constraintLevel: bigint
  readonly extra?: Readonly<Record<string, bigint | string | boolean>>
}

export interface ProblemInstance {
  readonly id: string
  readonly input: unknown
  readonly expectedSpec: unknown
}

export interface ProblemFamily {
  readonly id: string
  readonly name: string
  readonly params: ProblemFamilyParams
  readonly instances: readonly ProblemInstance[]
  readonly verify: (
    instance: ProblemInstance,
    candidateOutput: unknown,
    stepsUsed: bigint,
  ) => boolean
  readonly referenceSolvable: () => boolean
}

export interface SolverExecutionOutcome {
  readonly output: unknown
  readonly stepsUsed: bigint
}

/**
 * Concrete executable capability function carried and transferred across agents
 * (replaces toy string-flag checks like `capabilities.has('gauss_closed_form')`).
 */
export interface ExecutableCapabilityModule {
  readonly id: string
  readonly execute: (input: unknown, maxStepBudget: bigint) => SolverExecutionOutcome | null
  readonly ir?: DiscreteCandidateIr
  readonly descriptionBits?: bigint
  readonly codeLengthBits?: bigint
  readonly structure?: unknown
}

export interface EvolvableSolverAgent {
  readonly id: string
  readonly branch: string
  readonly modules: readonly ExecutableCapabilityModule[]
  readonly solve: (
    instance: ProblemInstance,
    family: ProblemFamily,
    modules: readonly ExecutableCapabilityModule[],
    meter?: BoundaryStepMeter,
  ) => SolverExecutionOutcome
}

export interface TiedAgentPair {
  readonly agentA: string
  readonly agentB: string
  readonly sharedMeanScore: ExactRatio
  readonly maxDiscrepancy: ExactRatio
}

export interface ChallengeSynthesisOptions {
  readonly minCriterionLow?: ExactRatio
  readonly minCriterionHigh?: ExactRatio
  readonly minSeparation?: ExactRatio
  readonly enforceAdmissibility?: boolean
  readonly seed?: bigint
  readonly targetPair?: readonly [string, string]
}

export interface SynthesizedChallengeResult {
  readonly found: boolean
  readonly family: ProblemFamily | null
  readonly targetPair: TiedAgentPair | null
  readonly scoresByAgent: Readonly<Record<string, ExactRatio>>
  readonly separationGap: ExactRatio
  readonly candidatesEvaluated: bigint
  readonly rejectedInadmissible: bigint
  readonly rejectedNonDistinguishing: bigint
}

export interface CrossBranchTransferResult {
  readonly transferred: boolean
  readonly sourceAgentId: string
  readonly targetAgentId: string
  readonly transferredModuleIds: readonly string[]
  readonly familyId: string
  readonly targetScoreBefore: ExactRatio
  readonly targetScoreAfter: ExactRatio
  readonly verifiedImprovement: boolean
  readonly regressedFamilies: readonly string[]
  readonly rejectionReason?: 'disabled' | 'no_new_modules' | 'description_budget_exceeded' | 'kraft_violation' | 'no_improvement_or_regression'
}

interface CapturedCapabilityModule {
  readonly id: string
  readonly execute: ExecutableCapabilityModule['execute']
  readonly ir?: DiscreteCandidateIr
  readonly descriptionBits?: bigint
  readonly codeLengthBits?: bigint
  readonly structure?: unknown
  readonly extraProps: Readonly<Record<string, unknown>>
}

interface CapturedCoEvoAgent {
  readonly tamper: boolean
  readonly negativeTamper: boolean
  readonly totalBits: bigint
  readonly id: string
  readonly branch: string
  readonly solve?: EvolvableSolverAgent['solve']
  readonly modules: readonly CapturedCapabilityModule[]
  readonly extraProps: Readonly<Record<string, unknown>>
  readonly readOnlyView: Readonly<Record<string, unknown>>
}

interface CapturedProblemFamily {
  readonly id: string
  readonly name: string
  readonly params: ProblemFamilyParams
  readonly instances: readonly ProblemInstance[]
  readonly verify: ProblemFamily['verify']
  readonly referenceSolvable: ProblemFamily['referenceSolvable']
  readonly publicView: ProblemFamily
}

interface StoredCoEvoAgent {
  readonly captured: CapturedCoEvoAgent
  readonly frozenAgent: EvolvableSolverAgent
}

const MODULE_STANDARD_KEYS = new Set<string>([
  'id',
  'execute',
  'ir',
  'descriptionBits',
  'codeLengthBits',
  'structure',
])

const AGENT_STANDARD_KEYS = new Set<string>(['id', 'branch', 'modules', 'solve'])

function computeCapturedModuleDescriptionBits(mod: CapturedCapabilityModule): bigint {
  // Always bill at least the JS closure source + all extra own enumerable keys so a dummy `ir`
  // or `structure: 0n` can never lower B_dl below the executed function or attached payload!
  const modBilling: Record<string, unknown> = {
    id: mod.id,
    execute: mod.execute,
  }
  for (const k of Object.keys(mod.extraProps)) {
    Object.defineProperty(modBilling, k, {
      value: mod.extraProps[k],
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  let canonical = canonicalValueDescriptionBits(modBilling)
  if (mod.ir !== undefined) {
    const irCheck = validateDiscreteCandidateIr(mod.ir)
    const irBits =
      irCheck.valid && !irCheck.hasExtraKeys
        ? serializedIrBitLength(mod.ir)
        : canonicalValueDescriptionBits(mod.ir)
    if (irBits > canonical) {
      canonical = irBits
    }
  }
  if (mod.structure !== undefined) {
    const structBits = canonicalValueDescriptionBits(mod.structure)
    if (structBits > canonical) {
      canonical = structBits
    }
  }
  const declared = mod.descriptionBits ?? 0n
  return declared > canonical ? declared : canonical
}

function captureCoEvoAgentOnce(
  agent: EvolvableSolverAgent,
  modulesOverride?: readonly ExecutableCapabilityModule[],
): CapturedCoEvoAgent {
  if (
    agent === null ||
    agent === undefined ||
    typeof agent !== 'object' ||
    !isPlainObjectPrototype(agent) ||
    hasAccessorProperty(agent) ||
    hasNonEnumerableOrSymbolOwnKey(agent)
  ) {
    return {
      tamper: true,
      negativeTamper: false,
      totalBits: 0n,
      id: 'tampered_agent',
      branch: 'tampered',
      modules: Object.freeze([]),
      extraProps: Object.freeze({}),
      readOnlyView: Object.freeze({}),
    }
  }

  const rawRec = agent as unknown as Record<string, unknown>
  if (typeof rawRec.id !== 'string' || typeof rawRec.branch !== 'string') {
    return {
      tamper: true,
      negativeTamper: false,
      totalBits: 0n,
      id: typeof rawRec.id === 'string' ? rawRec.id : 'tampered_agent',
      branch: typeof rawRec.branch === 'string' ? rawRec.branch : 'tampered',
      modules: Object.freeze([]),
      extraProps: Object.freeze({}),
      readOnlyView: Object.freeze({}),
    }
  }
  const id = rawRec.id
  const branch = rawRec.branch
  const solve = rawRec.solve
  const rawModules = modulesOverride ?? rawRec.modules

  if (
    isOpaqueNativeOrBoundFunction(solve) ||
    hasDeepAccessorOrProxy(solve) ||
    !sanitizeAndFreezeFunction(solve) ||
    !Array.isArray(rawModules) ||
    Object.getPrototypeOf(rawModules) !== Array.prototype ||
    Object.getOwnPropertySymbols(rawModules).length > 0 ||
    hasAccessorProperty(rawModules)
  ) {
    return {
      tamper: true,
      negativeTamper: false,
      totalBits: 0n,
      id,
      branch,
      modules: Object.freeze([]),
      extraProps: Object.freeze({}),
      readOnlyView: Object.freeze({}),
    }
  }

  const agentExtraProps: Record<string, unknown> = {}
  for (const k of Object.keys(rawRec)) {
    if (AGENT_STANDARD_KEYS.has(k)) {
      continue
    }
    const val = rawRec[k]
    if (hasDeepAccessorOrProxy(val)) {
      return {
        tamper: true,
        negativeTamper: false,
        totalBits: 0n,
        id,
        branch,
        modules: Object.freeze([]),
        extraProps: Object.freeze({}),
        readOnlyView: Object.freeze({}),
      }
    }
    Object.defineProperty(agentExtraProps, k, {
      value: deepImmutableSnapshot(val),
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  Object.freeze(agentExtraProps)

  const capturedModules: CapturedCapabilityModule[] = []
  for (let i = 0; i < rawModules.length; i += 1) {
    const mod = rawModules[i] as unknown
    if (
      mod === null ||
      mod === undefined ||
      typeof mod !== 'object' ||
      !isPlainObjectPrototype(mod) ||
      hasAccessorProperty(mod) ||
      hasNonEnumerableOrSymbolOwnKey(mod)
    ) {
      return {
        tamper: true,
        negativeTamper: false,
        totalBits: 0n,
        id,
        branch,
        modules: Object.freeze([]),
        extraProps: Object.freeze({}),
        readOnlyView: Object.freeze({}),
      }
    }
    const mRec = mod as Record<string, unknown>
    if (typeof mRec.id !== 'string') {
      return {
        tamper: true,
        negativeTamper: false,
        totalBits: 0n,
        id,
        branch,
        modules: Object.freeze([]),
        extraProps: Object.freeze({}),
        readOnlyView: Object.freeze({}),
      }
    }
    const modId = mRec.id
    const modExec = mRec.execute
    const modIr = mRec.ir as DiscreteCandidateIr | undefined
    const rawModDescBits = mRec.descriptionBits
    const rawModCodeLen = mRec.codeLengthBits
    const modStruct = mRec.structure

    if (
      isOpaqueNativeOrBoundFunction(modExec) ||
      hasDeepAccessorOrProxy(modExec) ||
      !sanitizeAndFreezeFunction(modExec) ||
      (modIr !== undefined &&
        (hasDeepAccessorOrProxy(modIr) ||
          !isPlainObjectPrototype(modIr) ||
          !isValidDiscreteCandidateIr(modIr))) ||
      (modStruct !== undefined && hasDeepAccessorOrProxy(modStruct)) ||
      (rawModDescBits !== undefined && typeof rawModDescBits !== 'bigint') ||
      (rawModCodeLen !== undefined && typeof rawModCodeLen !== 'bigint')
    ) {
      return {
        tamper: true,
        negativeTamper: false,
        totalBits: 0n,
        id,
        branch,
        modules: Object.freeze([]),
        extraProps: Object.freeze({}),
        readOnlyView: Object.freeze({}),
      }
    }
    const modDescBits = rawModDescBits as bigint | undefined
    const modCodeLen = rawModCodeLen as bigint | undefined
    if (modDescBits !== undefined && modDescBits < 0n) {
      return {
        tamper: false,
        negativeTamper: true,
        totalBits: 0n,
        id,
        branch,
        modules: Object.freeze([]),
        extraProps: Object.freeze({}),
        readOnlyView: Object.freeze({}),
      }
    }

    const modExtraProps: Record<string, unknown> = {}
    for (const mk of Object.keys(mRec)) {
      if (MODULE_STANDARD_KEYS.has(mk)) {
        continue
      }
      const mVal = mRec[mk]
      if (hasDeepAccessorOrProxy(mVal)) {
        return {
          tamper: true,
          negativeTamper: false,
          totalBits: 0n,
          id,
          branch,
          modules: Object.freeze([]),
          extraProps: Object.freeze({}),
          readOnlyView: Object.freeze({}),
        }
      }
      Object.defineProperty(modExtraProps, mk, {
        value: deepImmutableSnapshot(mVal),
        enumerable: true,
        configurable: true,
        writable: true,
      })
    }
    Object.freeze(modExtraProps)

    capturedModules.push(
      Object.freeze({
        id: modId,
        execute: modExec as ExecutableCapabilityModule['execute'],
        ...(modIr !== undefined ? { ir: deepImmutableSnapshot(modIr) } : {}),
        ...(modDescBits !== undefined ? { descriptionBits: modDescBits } : {}),
        ...(modCodeLen !== undefined ? { codeLengthBits: modCodeLen } : {}),
        ...(modStruct !== undefined ? { structure: deepImmutableSnapshot(modStruct) } : {}),
        extraProps: modExtraProps,
      }),
    )
  }

  // Bill agent.solve + all extra own enumerable keys on agent + every module!
  const agentBillingRecord: Record<string, unknown> = {
    id,
    branch,
    solve,
  }
  for (const k of Object.keys(agentExtraProps)) {
    Object.defineProperty(agentBillingRecord, k, {
      value: agentExtraProps[k],
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  let totalBits = canonicalValueDescriptionBits(agentBillingRecord)
  for (const mod of capturedModules) {
    totalBits += computeCapturedModuleDescriptionBits(mod)
  }

  const readOnlyView: Record<string, unknown> = { id, branch }
  for (const k of Object.keys(agentExtraProps)) {
    Object.defineProperty(readOnlyView, k, {
      value: agentExtraProps[k],
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  Object.freeze(readOnlyView)

  return {
    tamper: false,
    negativeTamper: false,
    totalBits,
    id,
    branch,
    solve: solve as EvolvableSolverAgent['solve'],
    modules: Object.freeze(capturedModules),
    extraProps: agentExtraProps,
    readOnlyView,
  }
}

export function computeAgentDescriptionBits(agent: EvolvableSolverAgent): {
  readonly totalBits: bigint
  readonly negativeTamper: boolean
  readonly accessorTamper: boolean
} {
  const captured = captureCoEvoAgentOnce(agent)
  return {
    totalBits: captured.totalBits,
    negativeTamper: captured.negativeTamper,
    accessorTamper: captured.tamper,
  }
}

/**
 * Verifies prefix-free Kraft inequality WITH dedicated stop token `⊥` (dl(⊥) >= 1)
 * across all modules that declare explicit `codeLengthBits`.
 * Fails closed on `stopTokenBits < 1n` or any `codeLengthBits < 1n`, and gates validity
 * strictly on exact rational Kraft sum <= 1 (never truncating tight depth >= 33 codes).
 */
export function verifyModulesKraftWithStopToken(
  modules: readonly Pick<ExecutableCapabilityModule, 'codeLengthBits'>[],
  stopTokenBits: bigint = 1n,
): boolean {
  if (
    typeof stopTokenBits !== 'bigint' ||
    stopTokenBits < 1n ||
    stopTokenBits > MAX_KRAFT_CODE_LENGTH_BITS
  ) {
    return false
  }
  const explicit = modules.filter(m => m.codeLengthBits !== undefined)
  if (explicit.length === 0) {
    return true
  }
  let maxDl = stopTokenBits
  for (const m of explicit) {
    const dl = m.codeLengthBits!
    if (typeof dl !== 'bigint' || dl < 1n || dl > MAX_KRAFT_CODE_LENGTH_BITS) {
      return false
    }
    if (dl > maxDl) {
      maxDl = dl
    }
  }
  const commonDen = 1n << maxDl
  let exactNum = 1n << (maxDl - stopTokenBits)
  for (const m of explicit) {
    exactNum += 1n << (maxDl - m.codeLengthBits!)
  }
  void KRAFT_STOP_TOKEN
  return ratioLe(makeRatio(exactNum, commonDen), ONE_RATIO)
}

function captureProblemFamily(family: ProblemFamily): CapturedProblemFamily {
  const frozenParams = deepImmutableSnapshot(family.params)
  const frozenInstances = deepImmutableSnapshot(family.instances)
  const publicInstances = Object.freeze(
    frozenInstances.map(inst =>
      Object.freeze({
        id: inst.id,
        input: deepImmutableSnapshot(inst.input),
        expectedSpec: undefined,
      }),
    ),
  )
  const publicView: ProblemFamily = Object.freeze({
    id: family.id,
    name: family.name,
    params: deepImmutableSnapshot(frozenParams),
    instances: publicInstances,
    verify: Object.freeze((): boolean => false),
    referenceSolvable: Object.freeze((): boolean => false),
  })
  return Object.freeze({
    id: family.id,
    name: family.name,
    params: frozenParams,
    instances: frozenInstances,
    verify: family.verify,
    referenceSolvable: family.referenceSolvable,
    publicView,
  })
}

function buildFrozenCoEvoAgent(captured: CapturedCoEvoAgent): EvolvableSolverAgent {
  if (captured.tamper || captured.negativeTamper || captured.solve === undefined) {
    return Object.freeze({
      id: captured.id,
      branch: captured.branch,
      modules: Object.freeze([]),
      solve: Object.freeze(() => Object.freeze({ output: null, stepsUsed: 0n })),
    })
  }
  const frozenModules: ExecutableCapabilityModule[] = captured.modules.map(mod => {
    const modRec: Record<string, unknown> = {
      id: mod.id,
      execute: mod.execute,
      ...(mod.ir !== undefined ? { ir: deepImmutableSnapshot(mod.ir) } : {}),
      ...(mod.descriptionBits !== undefined ? { descriptionBits: mod.descriptionBits } : {}),
      ...(mod.codeLengthBits !== undefined ? { codeLengthBits: mod.codeLengthBits } : {}),
      ...(mod.structure !== undefined ? { structure: deepImmutableSnapshot(mod.structure) } : {}),
    }
    for (const k of Object.keys(mod.extraProps)) {
      Object.defineProperty(modRec, k, {
        value: deepImmutableSnapshot(mod.extraProps[k]),
        enumerable: true,
        configurable: true,
        writable: true,
      })
    }
    return Object.freeze(modRec) as unknown as ExecutableCapabilityModule
  })
  const agentRec: Record<string, unknown> = {
    id: captured.id,
    branch: captured.branch,
    modules: Object.freeze(frozenModules),
    solve: captured.solve,
  }
  for (const k of Object.keys(captured.extraProps)) {
    Object.defineProperty(agentRec, k, {
      value: deepImmutableSnapshot(captured.extraProps[k]),
      enumerable: true,
      configurable: true,
      writable: true,
    })
  }
  return Object.freeze(agentRec) as unknown as EvolvableSolverAgent
}

export class CoEvolutionMatrix {
  private readonly agents = new Map<string, StoredCoEvoAgent>()
  private readonly families = new Map<string, CapturedProblemFamily>()
  private readonly scores = new Map<string, Map<string, ExactRatio>>()
  private readonly maxDescriptionBits: bigint

  constructor(options: { readonly maxDescriptionBits?: bigint } = {}) {
    const dl = options.maxDescriptionBits ?? 1_000_000n
    if (dl < 0n) {
      throw new Error('CoEvolutionMatrix maxDescriptionBits must be non-negative')
    }
    this.maxDescriptionBits = dl
  }

  private evaluateAgentOnFamily(
    captured: CapturedCoEvoAgent,
    famRec: CapturedProblemFamily,
  ): ExactRatio {
    if (famRec.instances.length === 0) {
      return ZERO_RATIO
    }
    if (
      captured.tamper ||
      captured.negativeTamper ||
      captured.solve === undefined ||
      captured.totalBits > this.maxDescriptionBits
    ) {
      return ZERO_RATIO
    }
    if (!verifyModulesKraftWithStopToken(captured.modules)) {
      return ZERO_RATIO
    }

    let passed = 0n
    for (const privateInstance of famRec.instances) {
      const budget = famRec.params.maxStepBudget
      let meterSteps = 0n
      let meterTamper = false
      let meterExceeded = false
      const meter: BoundaryStepMeter = Object.freeze({
        maxSteps: budget,
        stepsUsed: Object.freeze(() => meterSteps),
        chargeStep: Object.freeze((count = 1n): boolean => {
          if (typeof count !== 'bigint' || count < 0n) {
            meterTamper = true
            return false
          }
          if (meterSteps + count > budget) {
            meterExceeded = true
            return false
          }
          meterSteps += count
          return true
        }),
      })

      const recordedOutputs: { readonly output: unknown; readonly stepsUsed: bigint }[] = []
      let totalModuleSteps = 0n
      let failedProbeSteps = 0n
      let moduleTamper = false

      // Wrap every captured module in an unbypassable cumulative metered proxy so agents cannot
      // under-report stepsUsed, swap modules via getter/Proxy TOCTOU, or hide exhausted null probes!
      const meteredModules: ExecutableCapabilityModule[] = captured.modules.map(mod => {
        const modObj: Record<string, unknown> = {
          id: mod.id,
          ...(mod.ir !== undefined ? { ir: deepImmutableSnapshot(mod.ir) } : {}),
          ...(mod.descriptionBits !== undefined ? { descriptionBits: mod.descriptionBits } : {}),
          ...(mod.codeLengthBits !== undefined ? { codeLengthBits: mod.codeLengthBits } : {}),
          ...(mod.structure !== undefined ? { structure: deepImmutableSnapshot(mod.structure) } : {}),
          execute: Object.freeze(
            (inp: unknown, requestedBudget: bigint): SolverExecutionOutcome | null => {
              if (typeof requestedBudget !== 'bigint' || requestedBudget < 0n) {
                moduleTamper = true
                return null
              }
              const remaining = budget > meterSteps ? budget - meterSteps : 0n
              const cappedBudget = requestedBudget < remaining ? requestedBudget : remaining
              const res = mod.execute(inp, cappedBudget)
              if (res === null) {
                // Opaque null probe forfeits its full allocated cappedBudget (min 1n) so exhausted
                // probes cannot hide full-budget search work as a 1n charge!
                const failedCharge = cappedBudget > 0n ? cappedBudget : 1n
                failedProbeSteps += failedCharge
                meter.chargeStep(failedCharge)
                return null
              }
              if (
                res === undefined ||
                typeof res !== 'object' ||
                !isPlainObjectPrototype(res) ||
                hasAccessorProperty(res) ||
                hasNonEnumerableOrSymbolOwnKey(res) ||
                hasDeepAccessorOrProxy(res)
              ) {
                moduleTamper = true
                return null
              }
              const rawSteps = res.stepsUsed
              const rawOutput = res.output
              if (
                typeof rawSteps !== 'bigint' ||
                rawSteps < 0n ||
                hasDeepAccessorOrProxy(rawOutput)
              ) {
                moduleTamper = true
                return null
              }
              const safeSteps = rawSteps > 0n ? rawSteps : 1n
              const snappedModOutput = deepImmutableSnapshot(rawOutput)
              totalModuleSteps += safeSteps
              meter.chargeStep(safeSteps)
              recordedOutputs.push({ output: snappedModOutput, stepsUsed: safeSteps })
              return Object.freeze({ output: snappedModOutput, stepsUsed: safeSteps })
            },
          ),
        }
        for (const k of Object.keys(mod.extraProps)) {
          Object.defineProperty(modObj, k, {
            value: deepImmutableSnapshot(mod.extraProps[k]),
            enumerable: true,
            configurable: true,
            writable: true,
          })
        }
        return Object.freeze(modObj) as unknown as ExecutableCapabilityModule
      })

      // Sanitized deep-frozen per-call sandbox views: NEVER expose expectedSpec, live family.verify,
      // live family.referenceSolvable, or mutable family.params / family.instances!
      const sandboxInstance: ProblemInstance = Object.freeze({
        id: privateInstance.id,
        input: deepImmutableSnapshot(privateInstance.input),
        expectedSpec: undefined,
      })
      const sandboxFamily: ProblemFamily = Object.freeze({
        id: famRec.id,
        name: famRec.name,
        params: deepImmutableSnapshot(famRec.params),
        instances: Object.freeze([]),
        verify: Object.freeze((): boolean => false),
        referenceSolvable: Object.freeze((): boolean => false),
      })

      let outcome: SolverExecutionOutcome | null = null
      try {
        outcome = captured.solve.call(
          captured.readOnlyView,
          sandboxInstance,
          sandboxFamily,
          Object.freeze(meteredModules),
          meter,
        )
      } catch {
        continue
      }
      if (
        meterTamper ||
        moduleTamper ||
        meterExceeded ||
        outcome === null ||
        outcome === undefined ||
        typeof outcome !== 'object' ||
        !isPlainObjectPrototype(outcome) ||
        hasAccessorProperty(outcome) ||
        hasNonEnumerableOrSymbolOwnKey(outcome) ||
        hasDeepAccessorOrProxy(outcome)
      ) {
        continue
      }
      const outSteps = outcome.stepsUsed
      const outValue = outcome.output
      if (
        typeof outSteps !== 'bigint' ||
        outSteps < 0n ||
        hasDeepAccessorOrProxy(outValue)
      ) {
        continue
      }

      // Verify output came from an executed metered module or direct manual meter charges
      const matchingModuleExists = recordedOutputs.some(rec => Object.is(rec.output, outValue))
      const totalTrackedModuleWork = totalModuleSteps + failedProbeSteps
      const manualMeterSteps = meterSteps > totalTrackedModuleWork ? meterSteps - totalTrackedModuleWork : 0n

      if (!matchingModuleExists && manualMeterSteps === 0n) {
        continue
      }

      // Cumulative multi-module step accounting: every module invocation + failed probe fuel counts!
      const baseMeteredSteps =
        meterSteps >= totalTrackedModuleWork ? meterSteps : totalTrackedModuleWork
      if (outSteps < baseMeteredSteps) {
        continue
      }

      const trustedSteps = outSteps > baseMeteredSteps ? outSteps : baseMeteredSteps
      const snappedOutput = deepImmutableSnapshot(outValue)
      if (trustedSteps <= budget && famRec.verify(privateInstance, snappedOutput, trustedSteps)) {
        passed += 1n
      }
    }
    return makeRatio(passed, BigInt(famRec.instances.length))
  }

  addAgent(agent: EvolvableSolverAgent): void {
    if (agent === null || agent === undefined || typeof agent !== 'object') {
      throw new TypeError('CoEvolutionMatrix.addAgent requires a plain agent object')
    }
    const agentId = readPlainStringProperty(agent, 'id')
    if (agentId === undefined) {
      throw new TypeError('CoEvolutionMatrix.addAgent requires a plain string agent.id free of accessors and Proxies')
    }
    const captured = captureCoEvoAgentOnce(agent)
    const stored: StoredCoEvoAgent = Object.freeze({
      captured,
      frozenAgent: buildFrozenCoEvoAgent(captured),
    })
    this.agents.set(agentId, stored)
    const row = new Map<string, ExactRatio>()
    for (const famRec of this.families.values()) {
      row.set(famRec.id, this.evaluateAgentOnFamily(stored.captured, famRec))
    }
    this.scores.set(agentId, row)
  }

  getAgent(agentId: string): EvolvableSolverAgent | undefined {
    return this.agents.get(agentId)?.frozenAgent
  }

  getFamily(familyId: string): ProblemFamily | undefined {
    return this.families.get(familyId)?.publicView
  }

  agentIds(): readonly string[] {
    return [...this.agents.keys()].sort()
  }

  familyIds(): readonly string[] {
    return [...this.families.keys()].sort()
  }

  addFamily(family: ProblemFamily, enforceAdmissibility = true): boolean {
    const famRec = captureProblemFamily(family)
    if (enforceAdmissibility && !famRec.referenceSolvable()) {
      return false
    }
    this.families.set(famRec.id, famRec)
    for (const [agentId, stored] of this.agents.entries()) {
      let row = this.scores.get(agentId)
      if (row === undefined) {
        row = new Map<string, ExactRatio>()
        this.scores.set(agentId, row)
      }
      row.set(famRec.id, this.evaluateAgentOnFamily(stored.captured, famRec))
    }
    return true
  }

  score(agentId: string, familyId: string): ExactRatio {
    const val = this.scores.get(agentId)?.get(familyId)
    if (val === undefined) {
      throw new Error(`Missing matrix entry for agent '${agentId}' on family '${familyId}'`)
    }
    return val
  }

  matrixSnapshot(): Readonly<Record<string, Readonly<Record<string, ExactRatio>>>> {
    const out: Record<string, Record<string, ExactRatio>> = {}
    for (const agentId of this.agentIds()) {
      const row: Record<string, ExactRatio> = {}
      for (const familyId of this.familyIds()) {
        row[familyId] = this.score(agentId, familyId)
      }
      out[agentId] = row
    }
    return out
  }

  findTiedAgents(tolerance: ExactRatio = ZERO_RATIO): readonly TiedAgentPair[] {
    const ids = this.agentIds()
    const fIds = this.familyIds()
    if (ids.length < 2 || fIds.length === 0) {
      return []
    }

    const pairs: TiedAgentPair[] = []
    for (let i = 0; i < ids.length; i += 1) {
      const idA = ids[i]
      if (idA === undefined) {
        continue
      }
      for (let j = i + 1; j < ids.length; j += 1) {
        const idB = ids[j]
        if (idB === undefined) {
          continue
        }
        let maxDiff: ExactRatio = ZERO_RATIO
        let sumA: ExactRatio = ZERO_RATIO
        for (const fId of fIds) {
          const sA = this.score(idA, fId)
          const sB = this.score(idB, fId)
          sumA = ratioAdd(sumA, sA)
          const diff = ratioAbs(ratioSub(sA, sB))
          if (ratioGt(diff, maxDiff)) {
            maxDiff = diff
          }
        }
        if (ratioLe(maxDiff, tolerance)) {
          pairs.push({
            agentA: idA,
            agentB: idB,
            sharedMeanScore: ratioDiv(sumA, makeRatio(BigInt(fIds.length), 1n)),
            maxDiscrepancy: maxDiff,
          })
        }
      }
    }
    return pairs
  }

  synthesizeDistinguishingFamily(
    generator: (theta: ProblemFamilyParams, xi: bigint) => ProblemFamily,
    candidateGrid: readonly ProblemFamilyParams[],
    options: ChallengeSynthesisOptions = {},
  ): SynthesizedChallengeResult {
    const minLow = options.minCriterionLow ?? makeRatio(1n, 4n)
    const minHigh = options.minCriterionHigh ?? makeRatio(99n, 100n)
    const minSeparation = options.minSeparation ?? makeRatio(1n, 4n)
    const enforceAdmissibility = options.enforceAdmissibility ?? true
    const baseIndex = options.seed ?? 1n

    const tiedPairs = this.findTiedAgents()
    let targetPair: TiedAgentPair | null = null
    if (options.targetPair !== undefined) {
      const [a, b] = options.targetPair
      targetPair =
        tiedPairs.find(
          p => (p.agentA === a && p.agentB === b) || (p.agentA === b && p.agentB === a),
        ) ?? {
          agentA: a,
          agentB: b,
          sharedMeanScore: ZERO_RATIO,
          maxDiscrepancy: ZERO_RATIO,
        }
    } else if (tiedPairs.length > 0) {
      targetPair = tiedPairs[0] ?? null
    }

    let bestFamily: ProblemFamily | null = null
    let bestScores: Record<string, ExactRatio> = {}
    let bestGap: ExactRatio | null = null
    let bestMaxScore: ExactRatio | null = null
    let candidatesEvaluated = 0n
    let rejectedInadmissible = 0n
    let rejectedNonDistinguishing = 0n

    const agentEntries: readonly (readonly [string, StoredCoEvoAgent])[] = this.agentIds()
      .map(id => {
        const a = this.agents.get(id)
        return a !== undefined ? ([id, a] as const) : undefined
      })
      .filter((entry): entry is readonly [string, StoredCoEvoAgent] => entry !== undefined)

    for (const theta of candidateGrid) {
      candidatesEvaluated += 1n
      const xi = baseIndex + candidatesEvaluated
      const candidate = generator(theta, xi)
      const candidateRec = captureProblemFamily(candidate)

      if (enforceAdmissibility && !candidateRec.referenceSolvable()) {
        rejectedInadmissible += 1n
        continue
      }

      const candidateScores: Record<string, ExactRatio> = {}
      let maxScore: ExactRatio | null = null
      let minScore: ExactRatio | null = null
      for (const [agentId, stored] of agentEntries) {
        const sc = this.evaluateAgentOnFamily(stored.captured, candidateRec)
        candidateScores[agentId] = sc
        if (maxScore === null || ratioGt(sc, maxScore)) {
          maxScore = sc
        }
        if (minScore === null || ratioLt(sc, minScore)) {
          minScore = sc
        }
      }

      const resolvedMax = maxScore ?? ZERO_RATIO
      const resolvedMin = minScore ?? ZERO_RATIO
      const gap =
        targetPair !== null
          ? ratioAbs(
              ratioSub(
                candidateScores[targetPair.agentA] ?? ZERO_RATIO,
                candidateScores[targetPair.agentB] ?? ZERO_RATIO,
              ),
            )
          : ratioSub(resolvedMax, resolvedMin)

      const meetsMinimalCriterion = ratioGe(resolvedMax, minLow) && ratioLe(resolvedMin, minHigh)
      const meetsSeparation = ratioGe(gap, minSeparation)

      if (!meetsMinimalCriterion || !meetsSeparation) {
        rejectedNonDistinguishing += 1n
        continue
      }

      const isBetter =
        bestGap === null ||
        ratioGt(gap, bestGap) ||
        (ratioEq(gap, bestGap) && (bestMaxScore === null || ratioGt(resolvedMax, bestMaxScore)))

      if (isBetter) {
        bestFamily = candidate
        bestScores = candidateScores
        bestGap = gap
        bestMaxScore = resolvedMax
      }
    }

    if (bestFamily === null || bestGap === null) {
      return {
        found: false,
        family: null,
        targetPair,
        scoresByAgent: {},
        separationGap: ZERO_RATIO,
        candidatesEvaluated,
        rejectedInadmissible,
        rejectedNonDistinguishing,
      }
    }

    this.addFamily(bestFamily, enforceAdmissibility)

    return {
      found: true,
      family: bestFamily,
      targetPair,
      scoresByAgent: bestScores,
      separationGap: bestGap,
      candidatesEvaluated,
      rejectedInadmissible,
      rejectedNonDistinguishing,
    }
  }

  /**
   * Transfers actual executable `ExecutableCapabilityModule` implementations from
   * `sourceAgentId` into `targetAgentId` and commits ONLY on verified improvement with
   * zero regressions across every problem family.
   */
  transferWinningCapabilities(
    sourceAgentId: string,
    targetAgentId: string,
    familyId: string,
    options: {
      readonly allowCrossBranchTransfer?: boolean
      readonly maxDescriptionBits?: bigint
      readonly stopTokenBits?: bigint
    } = {},
  ): CrossBranchTransferResult {
    const sourceStored = this.agents.get(sourceAgentId)
    const targetStored = this.agents.get(targetAgentId)
    const family = this.families.get(familyId)

    if (sourceStored === undefined || targetStored === undefined || family === undefined) {
      throw new Error(
        `Invalid transfer request (${sourceAgentId} -> ${targetAgentId} on ${familyId})`,
      )
    }

    const beforeScore = this.score(targetAgentId, familyId)

    if (options.allowCrossBranchTransfer === false) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: [],
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
        rejectionReason: 'disabled',
      }
    }

    if (
      sourceStored.captured.tamper ||
      sourceStored.captured.negativeTamper ||
      targetStored.captured.tamper ||
      targetStored.captured.negativeTamper
    ) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: [],
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
        rejectionReason: 'description_budget_exceeded',
      }
    }

    const source = sourceStored.frozenAgent
    const target = targetStored.frozenAgent
    const rawTargetModules = target.modules
    const rawSourceModules = source.modules
    if (
      !Array.isArray(rawTargetModules) ||
      !Array.isArray(rawSourceModules) ||
      hasDeepAccessorOrProxy(rawTargetModules) ||
      hasDeepAccessorOrProxy(rawSourceModules)
    ) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: [],
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
        rejectionReason: 'description_budget_exceeded',
      }
    }

    const targetModulesCopy: ExecutableCapabilityModule[] = []
    const targetModIds = new Set<string>()
    for (let i = 0; i < rawTargetModules.length; i += 1) {
      const m = rawTargetModules[i]
      if (m === null || m === undefined || typeof m !== 'object' || typeof m.id !== 'string') {
        return {
          transferred: false,
          sourceAgentId,
          targetAgentId,
          transferredModuleIds: [],
          familyId,
          targetScoreBefore: beforeScore,
          targetScoreAfter: beforeScore,
          verifiedImprovement: false,
          regressedFamilies: [],
          rejectionReason: 'description_budget_exceeded',
        }
      }
      targetModulesCopy.push(m)
      targetModIds.add(m.id)
    }

    const missingModules: ExecutableCapabilityModule[] = []
    for (let i = 0; i < rawSourceModules.length; i += 1) {
      const m = rawSourceModules[i]
      if (m === null || m === undefined || typeof m !== 'object' || typeof m.id !== 'string') {
        return {
          transferred: false,
          sourceAgentId,
          targetAgentId,
          transferredModuleIds: [],
          familyId,
          targetScoreBefore: beforeScore,
          targetScoreAfter: beforeScore,
          verifiedImprovement: false,
          regressedFamilies: [],
          rejectionReason: 'description_budget_exceeded',
        }
      }
      if (!targetModIds.has(m.id)) {
        missingModules.push(m)
      }
    }

    if (missingModules.length === 0) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: [],
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
        rejectionReason: 'no_new_modules',
      }
    }

    const combinedList: ExecutableCapabilityModule[] = []
    for (let i = 0; i < targetModulesCopy.length; i += 1) {
      combinedList.push(targetModulesCopy[i]!)
    }
    for (let i = 0; i < missingModules.length; i += 1) {
      combinedList.push(missingModules[i]!)
    }
    const combinedModules = Object.freeze(combinedList)
    const effectiveMaxDl = options.maxDescriptionBits ?? this.maxDescriptionBits
    const dlCheck = captureCoEvoAgentOnce(target, combinedModules)
    if (dlCheck.tamper || dlCheck.negativeTamper || dlCheck.totalBits > effectiveMaxDl) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: missingModules.map(m => m.id),
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
        rejectionReason: 'description_budget_exceeded',
      }
    }
    if (!verifyModulesKraftWithStopToken(combinedModules, options.stopTokenBits ?? 1n)) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: missingModules.map(m => m.id),
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
        rejectionReason: 'kraft_violation',
      }
    }

    const upgradedStored: StoredCoEvoAgent = Object.freeze({
      captured: dlCheck,
      frozenAgent: buildFrozenCoEvoAgent(dlCheck),
    })

    const nextScores = new Map<string, ExactRatio>()
    const regressedFamilies: string[] = []
    for (const fId of this.familyIds()) {
      const fam = this.families.get(fId)
      if (fam === undefined) {
        continue
      }
      const prev = this.score(targetAgentId, fId)
      const next = this.evaluateAgentOnFamily(upgradedStored.captured, fam)
      nextScores.set(fId, next)
      if (ratioLt(next, prev)) {
        regressedFamilies.push(fId)
      }
    }

    const afterScore = nextScores.get(familyId) ?? beforeScore
    const verifiedImprovement = ratioGt(afterScore, beforeScore) && regressedFamilies.length === 0

    if (!verifiedImprovement) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredModuleIds: missingModules.map(m => m.id),
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: afterScore,
        verifiedImprovement: false,
        regressedFamilies,
        rejectionReason: 'no_improvement_or_regression',
      }
    }

    this.agents.set(targetAgentId, upgradedStored)
    this.scores.set(targetAgentId, nextScores)

    return {
      transferred: true,
      sourceAgentId,
      targetAgentId,
      transferredModuleIds: missingModules.map(m => m.id),
      familyId,
      targetScoreBefore: beforeScore,
      targetScoreAfter: afterScore,
      verifiedImprovement: true,
      regressedFamilies: [],
    }
  }
}

// ---------------------------------------------------------------------------
// 4. Exact-Rational Interventional Causal Science Lab (ZERO Float Pearson!)
// ---------------------------------------------------------------------------

export type CausalMechanismVerdict =
  | 'spurious_correlation'
  | 'causally_necessary'
  | 'causally_sufficient'
  | 'cross_domain_transferable'

export type ArchitectureConfig = Readonly<Record<string, boolean>>

export interface HeldOutTaskDomain {
  readonly id: string
  readonly name: string
  readonly isTransferDomain: boolean
  readonly evaluate: (config: ArchitectureConfig, seed: bigint) => ExactRatio
}

export interface ObservationalLogEntry {
  readonly runId: string
  readonly config: ArchitectureConfig
  readonly domainId: string
  readonly score: ExactRatio
}

export interface InterventionalReport {
  readonly component: string
  readonly observationalConcordance: ExactRatio
  readonly observationalMeanWhenOn: ExactRatio
  readonly observationalMeanWhenOff: ExactRatio
  readonly knockoutDelta: ExactRatio
  readonly knockInSourceDelta: ExactRatio
  readonly knockInTransferDelta: ExactRatio
  readonly primaryFullScore: ExactRatio
  readonly primaryBaselineScore: ExactRatio
  readonly transferBaselineScore: ExactRatio
  readonly verdict: CausalMechanismVerdict
}

export interface CausalAuditOptions {
  readonly significanceThreshold?: ExactRatio
  readonly seeds?: readonly bigint[]
  readonly useObservationalProxyInsteadOfDo?: boolean
}

/**
 * Exact rational rank-biserial / Somers' D concordance association in [-1, 1] between a
 * binary component indicator and exact rational performance scores (ZERO `Math.sqrt`, ZERO floats!).
 *
 *   D = (concordantPairs - discordantPairs) / (onCount * offCount)
 * where a pair (on_i, off_j) is concordant iff score(on_i) > score(off_j).
 */
export function exactConcordanceAssociation(
  indicators: readonly boolean[],
  scores: readonly ExactRatio[],
): ExactRatio {
  if (indicators.length !== scores.length || indicators.length === 0) {
    return ZERO_RATIO
  }
  const onScores: ExactRatio[] = []
  const offScores: ExactRatio[] = []
  for (let i = 0; i < indicators.length; i += 1) {
    const sc = scores[i]
    if (sc === undefined) {
      continue
    }
    if (indicators[i] === true) {
      onScores.push(sc)
    } else {
      offScores.push(sc)
    }
  }
  if (onScores.length === 0 || offScores.length === 0) {
    return ZERO_RATIO
  }
  let concordant = 0n
  let discordant = 0n
  for (const sOn of onScores) {
    for (const sOff of offScores) {
      const cmp = ratioCmp(sOn, sOff)
      if (cmp > 0) {
        concordant += 1n
      } else if (cmp < 0) {
        discordant += 1n
      }
    }
  }
  const totalPairs = BigInt(onScores.length) * BigInt(offScores.length)
  return makeRatio(concordant - discordant, totalPairs)
}

export class InterventionalScienceLab {
  private readonly domains = new Map<string, HeldOutTaskDomain>()
  private readonly logs: ObservationalLogEntry[] = []

  registerDomain(domain: HeldOutTaskDomain): void {
    this.domains.set(domain.id, domain)
  }

  recordObservation(entry: ObservationalLogEntry): void {
    this.logs.push(entry)
  }

  recordObservationalBatch(
    configs: readonly ArchitectureConfig[],
    domainId: string,
    seeds: readonly bigint[] = [101n],
  ): readonly ObservationalLogEntry[] {
    const domain = this.domains.get(domainId)
    if (domain === undefined) {
      throw new Error(`Unknown domain '${domainId}'`)
    }
    const created: ObservationalLogEntry[] = []
    for (let i = 0; i < configs.length; i += 1) {
      const cfg = configs[i]
      if (cfg === undefined) {
        continue
      }
      let scoreSum: ExactRatio = ZERO_RATIO
      for (const seed of seeds) {
        scoreSum = ratioAdd(scoreSum, domain.evaluate(cfg, seed))
      }
      const avg =
        seeds.length > 0 ? ratioDiv(scoreSum, makeRatio(BigInt(seeds.length), 1n)) : ZERO_RATIO
      const entry: ObservationalLogEntry = {
        runId: `obs_${domainId}_${this.logs.length}_${i}`,
        config: { ...cfg },
        domainId,
        score: avg,
      }
      this.logs.push(entry)
      created.push(entry)
    }
    return created
  }

  runDoIntervention(
    baseConfig: ArchitectureConfig,
    component: string,
    value: boolean,
    domains: readonly HeldOutTaskDomain[],
    seeds: readonly bigint[],
  ): ExactRatio {
    if (domains.length === 0 || seeds.length === 0) {
      return ZERO_RATIO
    }
    const intervenedConfig: ArchitectureConfig = {
      ...baseConfig,
      [component]: value,
    }
    let total: ExactRatio = ZERO_RATIO
    let count = 0n
    for (const domain of domains) {
      for (const seed of seeds) {
        total = ratioAdd(total, domain.evaluate(intervenedConfig, seed))
        count += 1n
      }
    }
    return count > 0n ? ratioDiv(total, makeRatio(count, 1n)) : ZERO_RATIO
  }

  auditComponent(
    component: string,
    fullConfig: ArchitectureConfig,
    minimalConfig: ArchitectureConfig,
    options: CausalAuditOptions = {},
  ): InterventionalReport {
    const threshold = options.significanceThreshold ?? makeRatio(1n, 20n)
    const seeds = options.seeds ?? [11n, 23n, 37n]
    const useObservationalProxy = options.useObservationalProxyInsteadOfDo ?? false

    const sourceDomains = [...this.domains.values()].filter(d => !d.isTransferDomain)
    const transferDomains = [...this.domains.values()].filter(d => d.isTransferDomain)

    const indicators: boolean[] = []
    const scoreYs: ExactRatio[] = []
    let onSum: ExactRatio = ZERO_RATIO
    let onCount = 0n
    let offSum: ExactRatio = ZERO_RATIO
    let offCount = 0n

    for (const entry of this.logs) {
      const isOn = entry.config[component] === true
      indicators.push(isOn)
      scoreYs.push(entry.score)
      if (isOn) {
        onSum = ratioAdd(onSum, entry.score)
        onCount += 1n
      } else {
        offSum = ratioAdd(offSum, entry.score)
        offCount += 1n
      }
    }

    const observationalConcordance = exactConcordanceAssociation(indicators, scoreYs)
    const observationalMeanWhenOn =
      onCount > 0n ? ratioDiv(onSum, makeRatio(onCount, 1n)) : ZERO_RATIO
    const observationalMeanWhenOff =
      offCount > 0n ? ratioDiv(offSum, makeRatio(offCount, 1n)) : ZERO_RATIO

    const primaryFullOn = this.runDoIntervention(
      fullConfig,
      component,
      true,
      sourceDomains,
      seeds,
    )
    const primaryFullOff = this.runDoIntervention(
      fullConfig,
      component,
      false,
      sourceDomains,
      seeds,
    )
    const knockoutDelta = ratioSub(primaryFullOn, primaryFullOff)

    const primaryBaseOn = this.runDoIntervention(
      minimalConfig,
      component,
      true,
      sourceDomains,
      seeds,
    )
    const primaryBaseOff = this.runDoIntervention(
      minimalConfig,
      component,
      false,
      sourceDomains,
      seeds,
    )
    const knockInSourceDelta = ratioSub(primaryBaseOn, primaryBaseOff)

    const transferBaseOn = this.runDoIntervention(
      minimalConfig,
      component,
      true,
      transferDomains,
      seeds,
    )
    const transferBaseOff = this.runDoIntervention(
      minimalConfig,
      component,
      false,
      transferDomains,
      seeds,
    )
    const knockInTransferDelta = ratioSub(transferBaseOn, transferBaseOff)

    let verdict: CausalMechanismVerdict
    if (useObservationalProxy) {
      verdict = ratioGt(observationalConcordance, threshold)
        ? 'causally_necessary'
        : 'spurious_correlation'
    } else if (
      ratioGt(knockInSourceDelta, threshold) &&
      ratioGt(knockInTransferDelta, threshold)
    ) {
      verdict = 'cross_domain_transferable'
    } else if (ratioGt(knockInSourceDelta, threshold)) {
      verdict = 'causally_sufficient'
    } else if (ratioGt(knockoutDelta, threshold)) {
      verdict = 'causally_necessary'
    } else {
      verdict = 'spurious_correlation'
    }

    return Object.freeze({
      component,
      observationalConcordance,
      observationalMeanWhenOn,
      observationalMeanWhenOff,
      knockoutDelta,
      knockInSourceDelta,
      knockInTransferDelta,
      primaryFullScore: primaryFullOn,
      primaryBaselineScore: primaryBaseOff,
      transferBaselineScore: transferBaseOff,
      verdict,
    })
  }
}

// ---------------------------------------------------------------------------
// 5. Pure-BigInt Fixed-Resource Saturation vs Open-Ended Framework Expansion
// ---------------------------------------------------------------------------

export interface SaturationStepTelemetry {
  readonly step: bigint
  readonly ambientCeiling: bigint
  readonly discoveredCount: bigint
  readonly deltaDiscovered: bigint
  readonly regime: 'variation' | 'innovation' | 'transformation'
}

export interface SaturationSimulationResult {
  readonly steps: readonly SaturationStepTelemetry[]
  readonly finalAmbientCeiling: bigint
  readonly finalDiscoveredCount: bigint
  readonly saturatedStep: bigint | null
  readonly finalDelta: bigint
}

export function simulateSaturationVsExpansion(options: {
  readonly fixedSpaceSize: bigint
  readonly maxSteps: bigint
  readonly discoveryPerStep?: bigint
  readonly expansionSchedule?: readonly { readonly atStep: bigint; readonly addedSpace: bigint }[]
}): SaturationSimulationResult {
  const { fixedSpaceSize, maxSteps } = options
  const discoveryPerStep = options.discoveryPerStep ?? 3n
  const schedule = new Map<bigint, bigint>()
  for (const item of options.expansionSchedule ?? []) {
    schedule.set(item.atStep, (schedule.get(item.atStep) ?? 0n) + item.addedSpace)
  }

  let ambientCeiling = fixedSpaceSize
  let discovered = 0n
  let saturatedStep: bigint | null = null
  const steps: SaturationStepTelemetry[] = []

  for (let step = 1n; step <= maxSteps; step += 1n) {
    const added = schedule.get(step) ?? 0n
    if (added > 0n) {
      ambientCeiling += added
      saturatedStep = null
    }

    const remaining = ambientCeiling > discovered ? ambientCeiling - discovered : 0n
    const gain = remaining < discoveryPerStep ? remaining : discoveryPerStep
    discovered += gain

    if (gain === 0n && saturatedStep === null) {
      saturatedStep = step
    }

    const regime: 'variation' | 'innovation' | 'transformation' =
      added > 0n
        ? 'transformation'
        : discovered * 2n <= fixedSpaceSize
          ? 'variation'
          : 'innovation'

    steps.push(
      Object.freeze({
        step,
        ambientCeiling,
        discoveredCount: discovered,
        deltaDiscovered: gain,
        regime,
      }),
    )
  }

  const last = steps[steps.length - 1]
  return Object.freeze({
    steps: Object.freeze(steps),
    finalAmbientCeiling: ambientCeiling,
    finalDiscoveredCount: discovered,
    saturatedStep,
    finalDelta: last ? last.deltaDiscovered : 0n,
  })
}
