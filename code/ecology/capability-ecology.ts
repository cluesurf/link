/**
 * Computational Ecology, Eight-Dimensional Pareto Stepping-Stone Archive,
 * Exact Break-Even Abstraction Economics, POET-Style Co-Evolving Capability-Challenge Matrix,
 * Interventional Causal Science over Solver Architectures,
 * and Fixed-Space Saturation vs Framework Expansion Dynamics.
 *
 * Pure zero-dependency deterministic TypeScript (strictly seeded PRNG).
 */

// ---------------------------------------------------------------------------
// 0. Deterministic Seeded PRNG (Mulberry32)
// ---------------------------------------------------------------------------

export class SeededPrng {
  private state: number

  constructor(seed: number) {
    this.state = seed >>> 0
  }

  nextUint32(): number {
    this.state = (this.state + 0x6d2b79f5) >>> 0
    let t = Math.imul(this.state ^ (this.state >>> 15), 1 | this.state)
    t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t
    return (t ^ (t >>> 14)) >>> 0
  }

  nextFloat(): number {
    return this.nextUint32() / 4294967296
  }

  nextInt(minInclusive: number, maxExclusive: number): number {
    if (maxExclusive <= minInclusive) {
      throw new Error(`Invalid integer range [${minInclusive}, ${maxExclusive})`)
    }
    const span = maxExclusive - minInclusive
    return minInclusive + (this.nextUint32() % span)
  }

  pick<T>(items: readonly T[]): T {
    if (items.length === 0) {
      throw new Error('Cannot pick from an empty array')
    }
    const chosen = items[this.nextInt(0, items.length)]
    if (chosen === undefined) {
      throw new Error('PRNG index out of bounds')
    }
    return chosen
  }

  shuffle<T>(items: readonly T[]): T[] {
    const out = [...items]
    for (let i = out.length - 1; i > 0; i -= 1) {
      const j = this.nextInt(0, i + 1)
      const tmp = out[i]
      const swap = out[j]
      if (tmp !== undefined && swap !== undefined) {
        out[i] = swap
        out[j] = tmp
      }
    }
    return out
  }
}

// ---------------------------------------------------------------------------
// 1. Capability Algebra and Eight-Dimensional Pareto Stepping-Stone Archive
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
  readonly discoveryCost: number
  readonly executionCost: number
  readonly memoryCost: number
  readonly interactionCost: number
}

export interface CapabilityMetrics {
  readonly utility: number
  readonly novelty: number
  readonly generality: number
  readonly efficiency: number
  readonly composability: number
  readonly reliability: number
  readonly explanatory: number
  readonly transferability: number
}

export interface CapabilityEvidence {
  readonly verifiedRuns: number
  readonly passedRuns: number
  readonly domainsTested: readonly string[]
}

export interface Capability<TInput = unknown, TOutput = unknown> {
  readonly id: string
  readonly domain: string
  readonly cost: CapabilityCostProfile
  readonly deps: readonly string[]
  readonly metrics: CapabilityMetrics
  readonly evidence: CapabilityEvidence
  readonly generation: number
  readonly apply: (input: TInput) => TOutput
  readonly verify: (input: TInput, output: TOutput) => boolean
}

export function capabilityMetricVector(metrics: CapabilityMetrics): readonly number[] {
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
    if (!Number.isFinite(val) || val < 0 || val > 1) {
      throw new Error(`Capability '${id}' metric '${axis}' must be in [0, 1], got ${val}`)
    }
  }
}

export function paretoDominates(
  a: CapabilityMetrics,
  b: CapabilityMetrics,
  epsilon = 1e-12,
): boolean {
  let strictlyBetter = false
  for (const axis of CAPABILITY_METRIC_AXES) {
    const va = a[axis]
    const vb = b[axis]
    if (va < vb - epsilon) {
      return false
    }
    if (va > vb + epsilon) {
      strictlyBetter = true
    }
  }
  return strictlyBetter
}

export interface DiscoveryReachEntry<TInput = unknown, TOutput = unknown> {
  readonly capability: Capability<TInput, TOutput>
  readonly conditionalCost: number
  readonly missingDeps: readonly string[]
}

export function computeDiscoveryReach<TInput, TOutput>(
  candidates: readonly Capability<TInput, TOutput>[],
  library: readonly Capability<TInput, TOutput>[],
  budget: number,
): readonly DiscoveryReachEntry<TInput, TOutput>[] {
  if (!Number.isFinite(budget) || budget < 0) {
    throw new Error(`Budget must be finite and non-negative, got ${budget}`)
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
      if (condCost <= budget + 1e-12) {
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

    let missingDiscoveryCost = 0
    for (const depId of missing) {
      const depCap = catalogById.get(depId)
      if (depCap !== undefined) {
        missingDiscoveryCost += depCap.cost.discoveryCost
      }
    }

    const conditionalCost =
      cand.cost.discoveryCost + cand.cost.executionCost + missingDiscoveryCost
    if (conditionalCost <= budget + 1e-12) {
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
  readonly maxCapacity?: number
  readonly selectionMode?: 'pareto' | 'greedy_scalar'
  readonly greedyKeepCount?: number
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

function l1MetricDistance(a: CapabilityMetrics, b: CapabilityMetrics): number {
  let sum = 0
  for (const axis of CAPABILITY_METRIC_AXES) {
    sum += Math.abs(a[axis] - b[axis])
  }
  return sum
}

export class CapabilityArchive<TInput = unknown, TOutput = unknown> {
  private readonly entries = new Map<string, Capability<TInput, TOutput>>()
  private readonly maxCapacity: number
  private readonly selectionMode: 'pareto' | 'greedy_scalar'
  private readonly greedyKeepCount: number

  constructor(options: ArchiveOptions = {}) {
    const capacity = options.maxCapacity ?? 32
    if (!Number.isInteger(capacity) || capacity < 1) {
      throw new Error(`Archive maxCapacity must be a positive integer, got ${capacity}`)
    }
    this.maxCapacity = capacity
    this.selectionMode = options.selectionMode ?? 'pareto'
    this.greedyKeepCount = Math.min(
      this.maxCapacity,
      Math.max(1, options.greedyKeepCount ?? 1),
    )
  }

  mode(): 'pareto' | 'greedy_scalar' {
    return this.selectionMode
  }

  capacity(): number {
    return this.maxCapacity
  }

  size(): number {
    return this.entries.size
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
      const diff = cand.metrics[axis] - best.metrics[axis]
      if (diff > 1e-12) {
        best = cand
      } else if (Math.abs(diff) <= 1e-12) {
        if (cand.metrics.utility > best.metrics.utility + 1e-12) {
          best = cand
        } else if (
          Math.abs(cand.metrics.utility - best.metrics.utility) <= 1e-12 &&
          cand.id < best.id
        ) {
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
      if (Math.abs(b.metrics.utility - a.metrics.utility) > 1e-12) {
        return b.metrics.utility - a.metrics.utility
      }
      if (Math.abs(a.cost.executionCost - b.cost.executionCost) > 1e-12) {
        return a.cost.executionCost - b.cost.executionCost
      }
      return a.id < b.id ? -1 : a.id > b.id ? 1 : 0
    })

    const kept = combined.slice(0, this.greedyKeepCount)
    const dropped = combined.slice(this.greedyKeepCount)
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

    while (this.entries.size > this.maxCapacity) {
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

    // Protect single-axis champions so stepping-stone primitives on composability,
    // novelty, generality, and transferability survive capacity pruning.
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
    let smallestNearestDist = Number.POSITIVE_INFINITY

    for (const cand of pool) {
      let nearest = Number.POSITIVE_INFINITY
      for (const other of items) {
        if (other.id === cand.id) {
          continue
        }
        const d = l1MetricDistance(cand.metrics, other.metrics)
        if (d < nearest) {
          nearest = d
        }
      }
      if (victim === null || nearest < smallestNearestDist - 1e-12) {
        victim = cand
        smallestNearestDist = nearest
      } else if (Math.abs(nearest - smallestNearestDist) <= 1e-12) {
        if (cand.metrics.utility < victim.metrics.utility - 1e-12) {
          victim = cand
        } else if (
          Math.abs(cand.metrics.utility - victim.metrics.utility) <= 1e-12 &&
          cand.id > victim.id
        ) {
          victim = cand
        }
      }
    }

    return victim ? victim.id : null
  }

  evolveGeneration(
    composer: (
      parents: readonly Capability<TInput, TOutput>[],
      generation: number,
    ) => readonly Capability<TInput, TOutput>[],
    generation: number,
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
// 2. Exact Break-Even Abstraction Economics
// ---------------------------------------------------------------------------

export type AmortizationVerdict =
  | 'amortized_net_savings'
  | 'exact_break_even'
  | 'not_amortized_horizon_too_short'
  | 'never_amortizes_no_per_problem_savings'

export interface AbstractionBreakEvenReport {
  readonly discoveryCost: number
  readonly independentCostPerProblem: number
  readonly abstractCostPerProblem: number
  readonly problemCount: number
  readonly savingsPerProblem: number
  readonly exactRatio: number | null
  readonly breakEvenProblemCount: number | null
  readonly directTotalCost: number
  readonly abstractTotalCost: number
  readonly netSavings: number
  readonly relativeSavingsFraction: number
  readonly asymptoticSavingsFraction: number
  readonly profitable: boolean
  readonly verdict: AmortizationVerdict
}

function exactBreakEvenInteger(discoveryCost: number, savingsPerProblem: number): number {
  if (
    Number.isSafeInteger(discoveryCost) &&
    Number.isSafeInteger(savingsPerProblem) &&
    savingsPerProblem > 0
  ) {
    const q = BigInt(discoveryCost) / BigInt(savingsPerProblem)
    return Number(q) + 1
  }

  let nStar = Math.floor(discoveryCost / savingsPerProblem) + 1
  while (nStar > 1 && (nStar - 1) * savingsPerProblem > discoveryCost + 1e-12) {
    nStar -= 1
  }
  while (nStar * savingsPerProblem <= discoveryCost + 1e-12) {
    nStar += 1
  }
  return nStar
}

export function computeAbstractionBreakEven(
  discoveryCost: number,
  independentCostPerProblem: number,
  abstractCostPerProblem: number,
  problemCount: number,
): AbstractionBreakEvenReport {
  if (!Number.isFinite(discoveryCost) || discoveryCost < 0) {
    throw new Error(`discoveryCost must be finite and non-negative, got ${discoveryCost}`)
  }
  if (!Number.isFinite(independentCostPerProblem) || independentCostPerProblem < 0) {
    throw new Error(
      `independentCostPerProblem must be finite and non-negative, got ${independentCostPerProblem}`,
    )
  }
  if (!Number.isFinite(abstractCostPerProblem) || abstractCostPerProblem < 0) {
    throw new Error(
      `abstractCostPerProblem must be finite and non-negative, got ${abstractCostPerProblem}`,
    )
  }
  if (!Number.isInteger(problemCount) || problemCount < 0) {
    throw new Error(`problemCount must be a non-negative integer, got ${problemCount}`)
  }

  const savingsPerProblem = independentCostPerProblem - abstractCostPerProblem
  const directTotalCost = problemCount * independentCostPerProblem
  const abstractTotalCost = discoveryCost + problemCount * abstractCostPerProblem
  const netSavings = directTotalCost - abstractTotalCost
  const relativeSavingsFraction = directTotalCost > 0 ? netSavings / directTotalCost : 0
  const asymptoticSavingsFraction =
    independentCostPerProblem > 0 && savingsPerProblem > 0
      ? savingsPerProblem / independentCostPerProblem
      : 0

  if (savingsPerProblem <= 0) {
    return {
      discoveryCost,
      independentCostPerProblem,
      abstractCostPerProblem,
      problemCount,
      savingsPerProblem,
      exactRatio: null,
      breakEvenProblemCount: null,
      directTotalCost,
      abstractTotalCost,
      netSavings,
      relativeSavingsFraction,
      asymptoticSavingsFraction,
      profitable: false,
      verdict: 'never_amortizes_no_per_problem_savings',
    }
  }

  const exactRatio = discoveryCost / savingsPerProblem
  const breakEvenProblemCount = exactBreakEvenInteger(discoveryCost, savingsPerProblem)

  let verdict: AmortizationVerdict
  let profitable: boolean
  if (netSavings > 1e-12) {
    verdict = 'amortized_net_savings'
    profitable = true
  } else if (Math.abs(netSavings) <= 1e-12) {
    verdict = 'exact_break_even'
    profitable = false
  } else {
    verdict = 'not_amortized_horizon_too_short'
    profitable = false
  }

  return {
    discoveryCost,
    independentCostPerProblem,
    abstractCostPerProblem,
    problemCount,
    savingsPerProblem,
    exactRatio,
    breakEvenProblemCount,
    directTotalCost,
    abstractTotalCost,
    netSavings,
    relativeSavingsFraction,
    asymptoticSavingsFraction,
    profitable,
    verdict,
  }
}

// ---------------------------------------------------------------------------
// 3. POET-Style Co-Evolving Capability-Challenge Matrix
// ---------------------------------------------------------------------------

export interface ProblemFamilyParams {
  readonly scale: number
  readonly maxStepBudget: number
  readonly constraintLevel: number
  readonly extra?: Readonly<Record<string, number | string | boolean>>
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
    stepsUsed: number,
  ) => boolean
  readonly referenceSolvable: () => boolean
}

export interface SolverExecutionOutcome {
  readonly output: unknown
  readonly stepsUsed: number
}

export interface EvolvableSolverAgent {
  readonly id: string
  readonly branch: string
  readonly capabilityIds: readonly string[]
  readonly solve: (
    instance: ProblemInstance,
    family: ProblemFamily,
    capabilities: ReadonlySet<string>,
  ) => SolverExecutionOutcome
}

export interface TiedAgentPair {
  readonly agentA: string
  readonly agentB: string
  readonly sharedMeanScore: number
  readonly maxDiscrepancy: number
}

export interface ChallengeSynthesisOptions {
  readonly minCriterionLow?: number
  readonly minCriterionHigh?: number
  readonly minSeparation?: number
  readonly enforceAdmissibility?: boolean
  readonly seed?: number
  readonly targetPair?: readonly [string, string]
}

export interface SynthesizedChallengeResult {
  readonly found: boolean
  readonly family: ProblemFamily | null
  readonly targetPair: TiedAgentPair | null
  readonly scoresByAgent: Readonly<Record<string, number>>
  readonly separationGap: number
  readonly candidatesEvaluated: number
  readonly rejectedInadmissible: number
  readonly rejectedNonDistinguishing: number
}

export interface CrossBranchTransferResult {
  readonly transferred: boolean
  readonly sourceAgentId: string
  readonly targetAgentId: string
  readonly transferredCapabilities: readonly string[]
  readonly familyId: string
  readonly targetScoreBefore: number
  readonly targetScoreAfter: number
  readonly verifiedImprovement: boolean
  readonly regressedFamilies: readonly string[]
}

export class CoEvolutionMatrix {
  private readonly agents = new Map<string, EvolvableSolverAgent>()
  private readonly families = new Map<string, ProblemFamily>()
  private readonly scores = new Map<string, Map<string, number>>()

  private evaluateAgentOnFamily(
    agent: EvolvableSolverAgent,
    family: ProblemFamily,
  ): number {
    if (family.instances.length === 0) {
      return 0
    }
    const capSet = new Set<string>(agent.capabilityIds)
    let passed = 0
    for (const instance of family.instances) {
      const outcome = agent.solve(instance, family, capSet)
      if (family.verify(instance, outcome.output, outcome.stepsUsed)) {
        passed += 1
      }
    }
    return passed / family.instances.length
  }

  addAgent(agent: EvolvableSolverAgent): void {
    this.agents.set(agent.id, agent)
    const row = new Map<string, number>()
    for (const family of this.families.values()) {
      row.set(family.id, this.evaluateAgentOnFamily(agent, family))
    }
    this.scores.set(agent.id, row)
  }

  getAgent(agentId: string): EvolvableSolverAgent | undefined {
    return this.agents.get(agentId)
  }

  getFamily(familyId: string): ProblemFamily | undefined {
    return this.families.get(familyId)
  }

  agentIds(): readonly string[] {
    return [...this.agents.keys()].sort()
  }

  familyIds(): readonly string[] {
    return [...this.families.keys()].sort()
  }

  addFamily(family: ProblemFamily, enforceAdmissibility = true): boolean {
    if (enforceAdmissibility && !family.referenceSolvable()) {
      return false
    }
    this.families.set(family.id, family)
    for (const agent of this.agents.values()) {
      let row = this.scores.get(agent.id)
      if (row === undefined) {
        row = new Map<string, number>()
        this.scores.set(agent.id, row)
      }
      row.set(family.id, this.evaluateAgentOnFamily(agent, family))
    }
    return true
  }

  score(agentId: string, familyId: string): number {
    const val = this.scores.get(agentId)?.get(familyId)
    if (val === undefined) {
      throw new Error(`Missing matrix entry for agent '${agentId}' on family '${familyId}'`)
    }
    return val
  }

  matrixSnapshot(): Readonly<Record<string, Readonly<Record<string, number>>>> {
    const out: Record<string, Record<string, number>> = {}
    for (const agentId of this.agentIds()) {
      const row: Record<string, number> = {}
      for (const familyId of this.familyIds()) {
        row[familyId] = this.score(agentId, familyId)
      }
      out[agentId] = row
    }
    return out
  }

  findTiedAgents(tolerance = 1e-9): readonly TiedAgentPair[] {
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
        let maxDiff = 0
        let sumA = 0
        for (const fId of fIds) {
          const sA = this.score(idA, fId)
          const sB = this.score(idB, fId)
          sumA += sA
          const diff = Math.abs(sA - sB)
          if (diff > maxDiff) {
            maxDiff = diff
          }
        }
        if (maxDiff <= tolerance) {
          pairs.push({
            agentA: idA,
            agentB: idB,
            sharedMeanScore: sumA / fIds.length,
            maxDiscrepancy: maxDiff,
          })
        }
      }
    }
    return pairs
  }

  synthesizeDistinguishingFamily(
    generator: (theta: ProblemFamilyParams, xi: number) => ProblemFamily,
    candidateGrid: readonly ProblemFamilyParams[],
    options: ChallengeSynthesisOptions = {},
  ): SynthesizedChallengeResult {
    const minLow = options.minCriterionLow ?? 0.25
    const minHigh = options.minCriterionHigh ?? 0.99
    const minSeparation = options.minSeparation ?? 0.25
    const enforceAdmissibility = options.enforceAdmissibility ?? true
    const prng = new SeededPrng(options.seed ?? 1337)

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
          sharedMeanScore: 0,
          maxDiscrepancy: 0,
        }
    } else if (tiedPairs.length > 0) {
      targetPair = tiedPairs[0] ?? null
    }

    let bestFamily: ProblemFamily | null = null
    let bestScores: Record<string, number> = {}
    let bestGap = -1
    let bestMaxScore = -1
    let candidatesEvaluated = 0
    let rejectedInadmissible = 0
    let rejectedNonDistinguishing = 0

    const agentList = this.agentIds()
      .map(id => this.agents.get(id))
      .filter((a): a is EvolvableSolverAgent => a !== undefined)

    for (const theta of candidateGrid) {
      candidatesEvaluated += 1
      const xi = prng.nextUint32()
      const candidate = generator(theta, xi)

      if (enforceAdmissibility && !candidate.referenceSolvable()) {
        rejectedInadmissible += 1
        continue
      }

      const candidateScores: Record<string, number> = {}
      let maxScore = -1
      let minScore = 2
      for (const agent of agentList) {
        const sc = this.evaluateAgentOnFamily(agent, candidate)
        candidateScores[agent.id] = sc
        if (sc > maxScore) {
          maxScore = sc
        }
        if (sc < minScore) {
          minScore = sc
        }
      }

      const gap =
        targetPair !== null
          ? Math.abs(
              (candidateScores[targetPair.agentA] ?? 0) -
                (candidateScores[targetPair.agentB] ?? 0),
            )
          : maxScore - minScore

      const meetsMinimalCriterion =
        maxScore >= minLow - 1e-12 && minScore <= minHigh + 1e-12
      const meetsSeparation = gap >= minSeparation - 1e-12

      if (!meetsMinimalCriterion || !meetsSeparation) {
        rejectedNonDistinguishing += 1
        continue
      }

      if (
        gap > bestGap + 1e-12 ||
        (Math.abs(gap - bestGap) <= 1e-12 && maxScore > bestMaxScore + 1e-12)
      ) {
        bestFamily = candidate
        bestScores = candidateScores
        bestGap = gap
        bestMaxScore = maxScore
      }
    }

    if (bestFamily === null) {
      return {
        found: false,
        family: null,
        targetPair,
        scoresByAgent: {},
        separationGap: 0,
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

  transferWinningCapabilities(
    sourceAgentId: string,
    targetAgentId: string,
    familyId: string,
    options: { readonly allowCrossBranchTransfer?: boolean } = {},
  ): CrossBranchTransferResult {
    const source = this.agents.get(sourceAgentId)
    const target = this.agents.get(targetAgentId)
    const family = this.families.get(familyId)

    if (source === undefined || target === undefined || family === undefined) {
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
        transferredCapabilities: [],
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
      }
    }

    const targetCaps = new Set<string>(target.capabilityIds)
    const missingCaps = source.capabilityIds.filter(c => !targetCaps.has(c))
    if (missingCaps.length === 0) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredCapabilities: [],
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: beforeScore,
        verifiedImprovement: false,
        regressedFamilies: [],
      }
    }

    const upgradedTarget: EvolvableSolverAgent = {
      ...target,
      capabilityIds: [...target.capabilityIds, ...missingCaps],
    }

    const nextScores = new Map<string, number>()
    const regressedFamilies: string[] = []
    for (const fId of this.familyIds()) {
      const fam = this.families.get(fId)
      if (fam === undefined) {
        continue
      }
      const prev = this.score(targetAgentId, fId)
      const next = this.evaluateAgentOnFamily(upgradedTarget, fam)
      nextScores.set(fId, next)
      if (next < prev - 1e-12) {
        regressedFamilies.push(fId)
      }
    }

    const afterScore = nextScores.get(familyId) ?? beforeScore
    const verifiedImprovement =
      afterScore > beforeScore + 1e-12 && regressedFamilies.length === 0

    if (!verifiedImprovement) {
      return {
        transferred: false,
        sourceAgentId,
        targetAgentId,
        transferredCapabilities: missingCaps,
        familyId,
        targetScoreBefore: beforeScore,
        targetScoreAfter: afterScore,
        verifiedImprovement: false,
        regressedFamilies,
      }
    }

    this.agents.set(targetAgentId, upgradedTarget)
    this.scores.set(targetAgentId, nextScores)

    return {
      transferred: true,
      sourceAgentId,
      targetAgentId,
      transferredCapabilities: missingCaps,
      familyId,
      targetScoreBefore: beforeScore,
      targetScoreAfter: afterScore,
      verifiedImprovement: true,
      regressedFamilies: [],
    }
  }
}

// ---------------------------------------------------------------------------
// 4. Interventional Causal Science over Solver Architectures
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
  readonly evaluate: (config: ArchitectureConfig, seed: number) => number
}

export interface ObservationalLogEntry {
  readonly runId: string
  readonly config: ArchitectureConfig
  readonly domainId: string
  readonly score: number
}

export interface InterventionalReport {
  readonly component: string
  readonly observationalCorrelation: number
  readonly observationalMeanWhenOn: number
  readonly observationalMeanWhenOff: number
  readonly knockoutDelta: number
  readonly knockInSourceDelta: number
  readonly knockInTransferDelta: number
  readonly primaryFullScore: number
  readonly primaryBaselineScore: number
  readonly transferBaselineScore: number
  readonly verdict: CausalMechanismVerdict
}

export interface CausalAuditOptions {
  readonly significanceThreshold?: number
  readonly seeds?: readonly number[]
  readonly useObservationalProxyInsteadOfDo?: boolean
}

export function pearsonCorrelation(xs: readonly number[], ys: readonly number[]): number {
  if (xs.length !== ys.length || xs.length === 0) {
    return 0
  }
  const n = xs.length
  let sumX = 0
  let sumY = 0
  for (let i = 0; i < n; i += 1) {
    sumX += xs[i] ?? 0
    sumY += ys[i] ?? 0
  }
  const meanX = sumX / n
  const meanY = sumY / n
  let cov = 0
  let varX = 0
  let varY = 0
  for (let i = 0; i < n; i += 1) {
    const dx = (xs[i] ?? 0) - meanX
    const dy = (ys[i] ?? 0) - meanY
    cov += dx * dy
    varX += dx * dx
    varY += dy * dy
  }
  if (varX <= 1e-15 || varY <= 1e-15) {
    return 0
  }
  return cov / Math.sqrt(varX * varY)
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
    seeds: readonly number[] = [101],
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
      let scoreSum = 0
      for (const seed of seeds) {
        scoreSum += domain.evaluate(cfg, seed)
      }
      const entry: ObservationalLogEntry = {
        runId: `obs_${domainId}_${this.logs.length}_${i}`,
        config: { ...cfg },
        domainId,
        score: seeds.length > 0 ? scoreSum / seeds.length : 0,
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
    seeds: readonly number[],
  ): number {
    if (domains.length === 0 || seeds.length === 0) {
      return 0
    }
    const intervenedConfig: ArchitectureConfig = {
      ...baseConfig,
      [component]: value,
    }
    let total = 0
    let count = 0
    for (const domain of domains) {
      for (const seed of seeds) {
        total += domain.evaluate(intervenedConfig, seed)
        count += 1
      }
    }
    return count > 0 ? total / count : 0
  }

  auditComponent(
    component: string,
    fullConfig: ArchitectureConfig,
    minimalConfig: ArchitectureConfig,
    options: CausalAuditOptions = {},
  ): InterventionalReport {
    const threshold = options.significanceThreshold ?? 0.05
    const seeds = options.seeds ?? [11, 23, 37, 53]
    const useObservationalProxy = options.useObservationalProxyInsteadOfDo ?? false

    const sourceDomains = [...this.domains.values()].filter(d => !d.isTransferDomain)
    const transferDomains = [...this.domains.values()].filter(d => d.isTransferDomain)

    const indicatorXs: number[] = []
    const scoreYs: number[] = []
    let onSum = 0
    let onCount = 0
    let offSum = 0
    let offCount = 0

    for (const entry of this.logs) {
      const isOn = entry.config[component] === true
      indicatorXs.push(isOn ? 1 : 0)
      scoreYs.push(entry.score)
      if (isOn) {
        onSum += entry.score
        onCount += 1
      } else {
        offSum += entry.score
        offCount += 1
      }
    }

    const observationalCorrelation = pearsonCorrelation(indicatorXs, scoreYs)
    const observationalMeanWhenOn = onCount > 0 ? onSum / onCount : 0
    const observationalMeanWhenOff = offCount > 0 ? offSum / offCount : 0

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
    const knockoutDelta = primaryFullOn - primaryFullOff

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
    const knockInSourceDelta = primaryBaseOn - primaryBaseOff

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
    const knockInTransferDelta = transferBaseOn - transferBaseOff

    let verdict: CausalMechanismVerdict
    if (useObservationalProxy) {
      verdict =
        observationalCorrelation > threshold
          ? 'causally_necessary'
          : 'spurious_correlation'
    } else if (knockInSourceDelta > threshold && knockInTransferDelta > threshold) {
      verdict = 'cross_domain_transferable'
    } else if (knockInSourceDelta > threshold) {
      verdict = 'causally_sufficient'
    } else if (knockoutDelta > threshold) {
      verdict = 'causally_necessary'
    } else {
      verdict = 'spurious_correlation'
    }

    return {
      component,
      observationalCorrelation,
      observationalMeanWhenOn,
      observationalMeanWhenOff,
      knockoutDelta,
      knockInSourceDelta,
      knockInTransferDelta,
      primaryFullScore: primaryFullOn,
      primaryBaselineScore: primaryBaseOff,
      transferBaselineScore: transferBaseOff,
      verdict,
    }
  }
}

// ---------------------------------------------------------------------------
// 5. Fixed-Resource Saturation vs Open-Ended Framework Expansion
// ---------------------------------------------------------------------------

export interface SaturationStepTelemetry {
  readonly step: number
  readonly ambientCeiling: number
  readonly discoveredCount: number
  readonly deltaDiscovered: number
  readonly regime: 'variation' | 'innovation' | 'transformation'
}

export interface SaturationSimulationResult {
  readonly steps: readonly SaturationStepTelemetry[]
  readonly finalAmbientCeiling: number
  readonly finalDiscoveredCount: number
  readonly saturatedStep: number | null
  readonly finalDelta: number
}

export function simulateSaturationVsExpansion(options: {
  readonly fixedSpaceSize: number
  readonly maxSteps: number
  readonly discoveryPerStep?: number
  readonly expansionSchedule?: readonly { readonly atStep: number; readonly addedSpace: number }[]
}): SaturationSimulationResult {
  const { fixedSpaceSize, maxSteps } = options
  const discoveryPerStep = options.discoveryPerStep ?? 3
  const schedule = new Map<number, number>()
  for (const item of options.expansionSchedule ?? []) {
    schedule.set(item.atStep, (schedule.get(item.atStep) ?? 0) + item.addedSpace)
  }

  let ambientCeiling = fixedSpaceSize
  let discovered = 0
  let saturatedStep: number | null = null
  const steps: SaturationStepTelemetry[] = []

  for (let step = 1; step <= maxSteps; step += 1) {
    const added = schedule.get(step) ?? 0
    if (added > 0) {
      ambientCeiling += added
      saturatedStep = null
    }

    const remaining = Math.max(0, ambientCeiling - discovered)
    const gain = Math.min(remaining, discoveryPerStep)
    discovered += gain

    if (gain === 0 && saturatedStep === null) {
      saturatedStep = step
    }

    const regime: 'variation' | 'innovation' | 'transformation' =
      added > 0 ? 'transformation' : discovered <= fixedSpaceSize / 2 ? 'variation' : 'innovation'

    steps.push({
      step,
      ambientCeiling,
      discoveredCount: discovered,
      deltaDiscovered: gain,
      regime,
    })
  }

  const last = steps[steps.length - 1]
  return {
    steps,
    finalAmbientCeiling: ambientCeiling,
    finalDiscoveredCount: discovered,
    saturatedStep,
    finalDelta: last ? last.deltaDiscovered : 0,
  }
}
