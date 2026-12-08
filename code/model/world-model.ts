/**
 * Pure-Discrete Factored Causal World Model, Exact Integer MDL Causal-State
 * Reconstruction (CSSR), and Coinductive Bisimulation Quotient Reduction
 * for @cluesurf/link.
 *
 * Strictly discrete, 100% deterministic, zero floating-point arithmetic,
 * zero random numbers, and zero wall-clock gating.
 */

import {
  BinaryMinHeap,
  INF_COST,
  ONE_RATIO,
  RankedBelief,
  StateQuotient,
  ZERO_COST,
  ZERO_RATIO,
  bigintAbs,
  bigintDivCeil,
  bigintIntLog2Ceil,
  bigintIntLog2Floor,
  costAdd,
  costCmp,
  costEq,
  costFormat,
  costLe,
  costLt,
  evaluatePredicateAst,
  finiteCost,
  isFiniteCost,
  makeRatio,
  ratioCmp,
  ratioEq,
  ratioFormat,
  ratioGe,
  ratioLe,
  ratioLt,
  ratioMul,
  synthesizeCompositionalPredicate,
  type BisimulationConvergenceReport,
  type DiscreteCost,
  type DiscretePredicateAst,
  type ExactRatio,
  type ObservableEventTrace,
  type RankedBeliefUpdateResult,
  type WeightedTransitionOutcome,
} from '../base/minimal-kernel'

// ============================================================================
// Pure-BigInt Fixed-Point Log2 & Discrete Serialization Helpers
// ============================================================================

const LOG2_FRAC_BITS = 16n
const LOG2_SCALE = 1n << LOG2_FRAC_BITS
const LOG2_GUARD_BITS = 32n
const LOG2_TWO = 2n << LOG2_GUARD_BITS

/**
 * Pure-BigInt deterministic Q16 binary logarithm floor(2^16 * log2(n)) for n >= 1.
 * Uses only exact bigint shifts, comparisons, and integer squaring.
 */
export function scaledIntLog2(n: bigint): bigint {
  if (n <= 1n) {
    return 0n
  }
  const intPart = bigintIntLog2Floor(n)
  let r = (n << LOG2_GUARD_BITS) >> intPart
  let frac = 0n
  for (let b = 0n; b < LOG2_FRAC_BITS; b += 1n) {
    r = (r * r) >> LOG2_GUARD_BITS
    frac <<= 1n
    if (r >= LOG2_TWO) {
      frac |= 1n
      r >>= 1n
    }
  }
  return (intPart << LOG2_FRAC_BITS) | frac
}

export function encodeObsKey(obs: readonly bigint[]): string {
  const parts: string[] = []
  for (let i = 0; i < obs.length; i += 1) {
    parts.push((obs[i] ?? 0n).toString())
  }
  return parts.join(',')
}

function l1DistanceBigInt(a: readonly bigint[], b: readonly bigint[]): bigint {
  const len = a.length > b.length ? a.length : b.length
  let total = 0n
  for (let i = 0; i < len; i += 1) {
    total += bigintAbs((a[i] ?? 0n) - (b[i] ?? 0n))
  }
  return total
}

function maxBigInt(a: bigint, b: bigint): bigint {
  return a >= b ? a : b
}

function minInt(a: number, b: number): number {
  return a <= b ? a : b
}

function maxInt(a: number, b: number): number {
  return a >= b ? a : b
}

// ============================================================================
// 1. Pure-Discrete Factored Causal World Model + Anti-Collapse Structural Gate
// ============================================================================

export interface DiscreteTransitionSample {
  readonly obs: readonly bigint[]
  readonly action: string
  readonly nextObs: readonly bigint[]
  readonly stepCost?: DiscreteCost
}

export interface DiscreteReachabilitySample {
  readonly fromObs: readonly bigint[]
  readonly toObs: readonly bigint[]
  readonly reachable: boolean
  readonly minCost?: DiscreteCost
}

export interface DiscreteLatentState {
  readonly key: string
  readonly factors: readonly bigint[]
  readonly refinementTag: bigint
}

export interface DiscreteFactoredWorldModelConfig {
  readonly factorCount: number
  readonly actions: readonly string[]
  readonly enableAntiCollapse?: boolean
  readonly factorEncoder?: (obs: readonly bigint[]) => readonly bigint[]
}

export interface DiscreteAntiCollapseDiagnostics {
  readonly sampleCount: bigint
  readonly rawStateCount: bigint
  readonly latentClassCount: bigint
  readonly distinctFutureDistributionCount: bigint
  readonly minRequiredBits: bigint
  readonly achievedBits: bigint
  readonly activeFactorCount: bigint
  readonly transitionConsistencyCollisions: bigint
  readonly classCoverageRatio: ExactRatio
  readonly consistencyRatio: ExactRatio
  readonly isCollapsed: boolean
  readonly collapseReason: string | null
}

export interface DiscreteInversePrediction {
  readonly predictedAction: string | null
  readonly actionDistribution: Readonly<Record<string, ExactRatio>>
  readonly confidence: ExactRatio
  readonly supportCount: bigint
}

export interface DiscreteReachabilityPrediction {
  readonly reachable: boolean
  readonly minSteps: DiscreteCost
  readonly minCost: DiscreteCost
  readonly reverseMinCost: DiscreteCost
  readonly isAsymmetric: boolean
}

export interface DiscreteWorldModelMetrics {
  readonly transitionCount: bigint
  readonly forwardAccuracy: ExactRatio
  readonly inverseAccuracy: ExactRatio
  readonly reachabilityAccuracy: ExactRatio
  readonly inDistMaxAnomalyRank: DiscreteCost
  readonly isSoundClosed: boolean
  readonly collapseRefinementsApplied: bigint
  readonly antiCollapseDiagnostics: DiscreteAntiCollapseDiagnostics
}

export interface DiscreteAnomalyWitness {
  readonly index: bigint
  readonly fromKeys: readonly string[]
  readonly action: string
  readonly observedObs: readonly bigint[]
  readonly anomalySpike: DiscreteCost
  readonly triggeredRevision: boolean
}

export interface DiscreteBeliefStepReport {
  readonly update: RankedBeliefUpdateResult<DiscreteLatentState>
  readonly anomalyDetected: boolean
  readonly revisionTriggered: boolean
  readonly witness: DiscreteAnomalyWitness | null
}

export interface DiscretePlanResult {
  readonly found: boolean
  readonly actions: readonly string[]
  readonly predictedStates: readonly DiscreteLatentState[]
  readonly totalCost: DiscreteCost
  readonly expansions: bigint
}

interface TransitionOutcomeStats {
  readonly nextState: DiscreteLatentState
  count: bigint
  minCost: DiscreteCost
}

interface InverseStats {
  readonly byAction: Map<string, bigint>
  total: bigint
}

interface FactorOutcomeStats {
  count: bigint
  minCost: DiscreteCost
}

interface FactoredPredictedOutcome {
  readonly next: DiscreteLatentState
  readonly transCost: DiscreteCost
  readonly minStepCost: DiscreteCost
}

/**
 * Pure-Discrete Factored Causal World Model:
 * - Learns genuinely factored per-variable transition tables T_j(obs[parents(j)], a) -> nextObs[j]
 *   conditioned on discovered minimal `causalParentsByFactor`, enabling exact zero-shot
 *   generalization to unseen factor combinations across `predictTransitions`, `predictModalNext`,
 *   `stepRankedBelief`, `predictReachability`, and `planDiscrete`.
 * - Learns exact inverse dynamics I_hat(z, z') -> action and asymmetric directed reachability bounds.
 * - Enforces an explicit Anti-Collapse Structural Gate backed by compositional `P_DSL`
 *   predicate synthesis (`synthesizeCompositionalPredicate`) — ZERO raw-key memorization!
 * - Explicitly distinguishes white-box sound transition closure (`isSoundClosed = true`)
 *   from black-box empirical models (`isSoundClosed = false`), triggering witness revision
 *   whenever RankedBelief filtering observes an out-of-distribution anomaly spike > 0.
 */
export class DiscreteFactoredWorldModel {
  readonly factorCount: number
  readonly actions: readonly string[]
  readonly enableAntiCollapse: boolean

  private readonly baseEncoder: (obs: readonly bigint[]) => readonly bigint[]
  private readonly refinementPredicateList: DiscretePredicateAst[] = []
  private readonly statesByKey = new Map<string, DiscreteLatentState>()
  private readonly transitionCounts = new Map<string, Map<string, TransitionOutcomeStats>>()
  private readonly inverseCounts = new Map<string, InverseStats>()
  private readonly observedRawTransitions: DiscreteTransitionSample[] = []
  private readonly anomalyWitnessList: DiscreteAnomalyWitness[] = []

  private soundClosed = false
  private collapseRefinements = 0n
  private causalParentsByFactor: readonly (readonly number[])[] = []
  private factorTransitionTables: Map<string, Map<bigint, FactorOutcomeStats>>[] = []
  private lastDiagnostics: DiscreteAntiCollapseDiagnostics | null = null

  constructor(config: DiscreteFactoredWorldModelConfig) {
    if (config.factorCount < 1) {
      throw new Error(`factorCount must be >= 1, received ${config.factorCount}`)
    }
    this.factorCount = config.factorCount
    this.actions = Object.freeze([...new Set(config.actions)].sort())
    this.enableAntiCollapse = config.enableAntiCollapse ?? true
    this.baseEncoder = config.factorEncoder ?? ((obs: readonly bigint[]) => [...obs])
  }

  get isSoundClosed(): boolean {
    return this.soundClosed
  }

  get anomalyWitnesses(): readonly DiscreteAnomalyWitness[] {
    return this.anomalyWitnessList
  }

  get causalParents(): readonly (readonly number[])[] {
    return this.causalParentsByFactor
  }

  get refinementPredicates(): readonly DiscretePredicateAst[] {
    return Object.freeze([...this.refinementPredicateList])
  }

  private assertObsLength(obs: readonly bigint[]): void {
    if (obs.length !== this.factorCount) {
      throw new Error(`Expected observation length ${this.factorCount}, received ${obs.length}`)
    }
  }

  encode(obs: readonly bigint[]): DiscreteLatentState {
    this.assertObsLength(obs)
    const baseFactors = this.baseEncoder(obs)
    let tag = 0n
    if (this.refinementPredicateList.length > 0) {
      const trace: ObservableEventTrace = { channels: obs }
      for (let i = 0; i < this.refinementPredicateList.length; i += 1) {
        if (evaluatePredicateAst(this.refinementPredicateList[i]!, trace)) {
          tag |= 1n << BigInt(i)
        }
      }
    }
    const baseKey = encodeObsKey(baseFactors)
    const key =
      this.refinementPredicateList.length === 0 ? baseKey : `${baseKey}#p${tag.toString()}`
    const existing = this.statesByKey.get(key)
    if (existing !== undefined) {
      return existing
    }
    return Object.freeze({
      key,
      factors: Object.freeze([...baseFactors]),
      refinementTag: tag,
    })
  }

  static keyOfState(state: DiscreteLatentState): string {
    return state.key
  }

  private transBucketKey(stateKey: string, action: string): string {
    return `${stateKey}\u001f${action}`
  }

  private invBucketKey(fromKey: string, toKey: string): string {
    return `${fromKey}\u001e${toKey}`
  }

  private resetTables(): void {
    this.statesByKey.clear()
    this.transitionCounts.clear()
    this.inverseCounts.clear()
  }

  private registerState(state: DiscreteLatentState): DiscreteLatentState {
    const existing = this.statesByKey.get(state.key)
    if (existing !== undefined) {
      return existing
    }
    this.statesByKey.set(state.key, state)
    return state
  }

  private ingestSingleSample(sample: DiscreteTransitionSample): void {
    this.assertObsLength(sample.obs)
    this.assertObsLength(sample.nextObs)
    const z = this.registerState(this.encode(sample.obs))
    const zNext = this.registerState(this.encode(sample.nextObs))
    const stepCost = sample.stepCost ?? finiteCost(1n)

    const tk = this.transBucketKey(z.key, sample.action)
    let outcomes = this.transitionCounts.get(tk)
    if (outcomes === undefined) {
      outcomes = new Map<string, TransitionOutcomeStats>()
      this.transitionCounts.set(tk, outcomes)
    }
    const existing = outcomes.get(zNext.key)
    if (existing === undefined) {
      outcomes.set(zNext.key, {
        nextState: zNext,
        count: 1n,
        minCost: stepCost,
      })
    } else {
      existing.count += 1n
      if (costLt(stepCost, existing.minCost)) {
        existing.minCost = stepCost
      }
    }

    if (z.key !== zNext.key) {
      const ik = this.invBucketKey(z.key, zNext.key)
      let inv = this.inverseCounts.get(ik)
      if (inv === undefined) {
        inv = { byAction: new Map<string, bigint>(), total: 0n }
        this.inverseCounts.set(ik, inv)
      }
      inv.byAction.set(sample.action, (inv.byAction.get(sample.action) ?? 0n) + 1n)
      inv.total += 1n
    }
  }

  /**
   * Computes exact 1-step raw future transition signature for every observed raw state
   * so the Anti-Collapse Structural Gate can detect any latent class merging distinct futures.
   */
  private computeRawFutureSignatures(
    transitions: readonly DiscreteTransitionSample[],
  ): ReadonlyMap<string, string> {
    const rawOutgoing = new Map<string, Map<string, Set<string>>>()
    for (const tr of transitions) {
      const rk = encodeObsKey(tr.obs)
      const nrk = encodeObsKey(tr.nextObs)
      let actMap = rawOutgoing.get(rk)
      if (actMap === undefined) {
        actMap = new Map<string, Set<string>>()
        rawOutgoing.set(rk, actMap)
      }
      let dsts = actMap.get(tr.action)
      if (dsts === undefined) {
        dsts = new Set<string>()
        actMap.set(tr.action, dsts)
      }
      dsts.add(nrk)
    }

    const sigByRaw = new Map<string, string>()
    for (const [rk, actMap] of rawOutgoing.entries()) {
      const parts: string[] = []
      const sortedActs = [...actMap.keys()].sort()
      for (const act of sortedActs) {
        const dsts = [...(actMap.get(act) ?? new Set<string>())].sort()
        parts.push(`${act}->${dsts.join(';')}`)
      }
      sigByRaw.set(rk, parts.join('|'))
    }
    return sigByRaw
  }

  /**
   * Evaluates exact integer anti-collapse structural diagnostics on the current encoding.
   */
  evaluateAntiCollapse(
    transitions: readonly DiscreteTransitionSample[],
  ): DiscreteAntiCollapseDiagnostics {
    const rawFutureSig = this.computeRawFutureSignatures(transitions)
    const rawKeys = new Set<string>()
    const latentKeys = new Set<string>()
    const latentToFutureSigs = new Map<string, Set<string>>()
    const distinctFutureSigs = new Set<string>()
    const factorValueSets: Set<bigint>[] = []

    for (const tr of transitions) {
      const rk = encodeObsKey(tr.obs)
      const nrk = encodeObsKey(tr.nextObs)
      rawKeys.add(rk)
      rawKeys.add(nrk)

      const z = this.encode(tr.obs)
      const zn = this.encode(tr.nextObs)
      latentKeys.add(z.key)
      latentKeys.add(zn.key)

      for (const state of [z, zn]) {
        while (factorValueSets.length < state.factors.length) {
          factorValueSets.push(new Set<bigint>())
        }
        for (let i = 0; i < state.factors.length; i += 1) {
          factorValueSets[i]?.add(state.factors[i] ?? 0n)
        }
      }

      const fSig = rawFutureSig.get(rk)
      if (fSig !== undefined) {
        distinctFutureSigs.add(fSig)
        let bucket = latentToFutureSigs.get(z.key)
        if (bucket === undefined) {
          bucket = new Set<string>()
          latentToFutureSigs.set(z.key, bucket)
        }
        bucket.add(fSig)
      }
    }

    let collisions = 0n
    let consistentClasses = 0n
    for (const sigs of latentToFutureSigs.values()) {
      if (sigs.size > 1) {
        collisions += BigInt(sigs.size - 1)
      } else {
        consistentClasses += 1n
      }
    }

    let activeFactors = 0n
    for (const vals of factorValueSets) {
      if (vals.size > 1) {
        activeFactors += 1n
      }
    }

    const rawCount = BigInt(rawKeys.size)
    const classCount = BigInt(latentKeys.size)
    const distinctFutures = BigInt(distinctFutureSigs.size)
    const minRequiredBits = distinctFutures > 1n ? bigintIntLog2Ceil(distinctFutures) : 0n
    const achievedBits = classCount > 1n ? bigintIntLog2Ceil(classCount) : 0n

    const coverageDen = distinctFutures > 0n ? distinctFutures : 1n
    const coverageNum = classCount < coverageDen ? classCount : coverageDen
    const classCoverageRatio = makeRatio(coverageNum, coverageDen)

    const evaluatedClasses = BigInt(latentToFutureSigs.size)
    const consistencyRatio =
      evaluatedClasses > 0n ? makeRatio(consistentClasses, evaluatedClasses) : ONE_RATIO

    let collapseReason: string | null = null
    if (classCount <= 1n && distinctFutures > 1n) {
      collapseReason = 'trivial_single_class_collapse_on_distinct_futures'
    } else if (achievedBits < minRequiredBits) {
      collapseReason = 'insufficient_latent_information_bits'
    } else if (collisions > 0n) {
      collapseReason = 'transition_consistency_future_collision'
    }

    return {
      sampleCount: BigInt(transitions.length),
      rawStateCount: rawCount,
      latentClassCount: classCount,
      distinctFutureDistributionCount: distinctFutures,
      minRequiredBits,
      achievedBits,
      activeFactorCount: activeFactors,
      transitionConsistencyCollisions: collisions,
      classCoverageRatio,
      consistencyRatio,
      isCollapsed: collapseReason !== null,
      collapseReason,
    }
  }

  private encodeFactorParentKey(
    factors: readonly bigint[],
    parents: readonly number[],
    action: string,
  ): string {
    const vals: string[] = []
    for (let i = 0; i < parents.length; i += 1) {
      vals.push((factors[parents[i]!] ?? 0n).toString())
    }
    return `${vals.join(',')}\u001f${action}`
  }

  private countFactorContradictions(
    transitions: readonly DiscreteTransitionSample[],
    outIdx: number,
    parents: readonly number[],
  ): bigint {
    const seen = new Map<string, Set<bigint>>()
    for (const tr of transitions) {
      const k = this.encodeFactorParentKey(tr.obs, parents, tr.action)
      let vals = seen.get(k)
      if (vals === undefined) {
        vals = new Set<bigint>()
        seen.set(k, vals)
      }
      vals.add(tr.nextObs[outIdx] ?? 0n)
    }
    let contradictions = 0n
    for (const vals of seen.values()) {
      if (vals.size > 1) {
        contradictions += BigInt(vals.size - 1)
      }
    }
    return contradictions
  }

  /**
   * Infers exact minimal causal parent factor indices for each output factor j
   * across observed discrete transitions (strictly deterministic, zero floats).
   * Combines ceteris-paribus causal influence detection with contradiction-eliminating
   * minimal parent completion so sparse training subsets still generalize accurately.
   */
  private inferCausalParents(
    transitions: readonly DiscreteTransitionSample[],
  ): readonly (readonly number[])[] {
    const parents: (readonly number[])[] = []
    for (let outIdx = 0; outIdx < this.factorCount; outIdx += 1) {
      const relevant: number[] = []
      for (let inIdx = 0; inIdx < this.factorCount; inIdx += 1) {
        // Test whether holding all other input factors + action fixed and varying inIdx changes nextObs[outIdx]
        const contextToPair = new Map<string, { valIn: bigint; valOut: bigint }>()
        let influences = false
        for (const tr of transitions) {
          const ctxParts: string[] = [tr.action]
          for (let k = 0; k < this.factorCount; k += 1) {
            if (k !== inIdx) {
              ctxParts.push((tr.obs[k] ?? 0n).toString())
            }
          }
          const ctxKey = ctxParts.join(',')
          const curIn = tr.obs[inIdx] ?? 0n
          const curOut = tr.nextObs[outIdx] ?? 0n
          const prev = contextToPair.get(ctxKey)
          if (prev === undefined) {
            contextToPair.set(ctxKey, { valIn: curIn, valOut: curOut })
          } else if (prev.valIn !== curIn && prev.valOut !== curOut) {
            influences = true
            break
          }
        }
        if (influences) {
          relevant.push(inIdx)
        }
      }

      // If sparse sampling prevented ceteris-paribus pairs, greedily add minimal parent(s)
      // eliminating deterministic contradictions in T_outIdx(obs[parents], a) -> nextObs[outIdx]
      let currentContradictions = this.countFactorContradictions(transitions, outIdx, relevant)
      while (currentContradictions > 0n && relevant.length < this.factorCount) {
        let bestIdx = -1
        let bestContradictions = currentContradictions
        for (let cand = 0; cand < this.factorCount; cand += 1) {
          if (relevant.includes(cand)) {
            continue
          }
          const trial = [...relevant, cand].sort((a, b) => a - b)
          const c = this.countFactorContradictions(transitions, outIdx, trial)
          if (c < bestContradictions) {
            bestContradictions = c
            bestIdx = cand
          }
        }
        if (bestIdx < 0) {
          break
        }
        relevant.push(bestIdx)
        relevant.sort((a, b) => a - b)
        currentContradictions = bestContradictions
      }

      parents.push(Object.freeze(relevant))
    }
    return Object.freeze(parents)
  }

  /**
   * Builds per-factor transition tables T_j(obs[parents(j)], a) -> nextObs[j]
   * conditioned strictly on the inferred minimal causal parents.
   */
  private buildFactorTransitionTables(
    transitions: readonly DiscreteTransitionSample[],
    parents: readonly (readonly number[])[],
  ): Map<string, Map<bigint, FactorOutcomeStats>>[] {
    const tables: Map<string, Map<bigint, FactorOutcomeStats>>[] = Array.from(
      { length: this.factorCount },
      () => new Map<string, Map<bigint, FactorOutcomeStats>>(),
    )
    for (const tr of transitions) {
      const stepCost = tr.stepCost ?? finiteCost(1n)
      for (let j = 0; j < this.factorCount; j += 1) {
        const pKey = this.encodeFactorParentKey(tr.obs, parents[j] ?? [], tr.action)
        const tbl = tables[j]!
        let valMap = tbl.get(pKey)
        if (valMap === undefined) {
          valMap = new Map<bigint, FactorOutcomeStats>()
          tbl.set(pKey, valMap)
        }
        const nextVal = tr.nextObs[j] ?? 0n
        const prev = valMap.get(nextVal)
        if (prev === undefined) {
          valMap.set(nextVal, { count: 1n, minCost: stepCost })
        } else {
          prev.count += 1n
          if (costLt(stepCost, prev.minCost)) {
            prev.minCost = stepCost
          }
        }
      }
    }
    return tables
  }

  /**
   * Fits an empirical (black-box) discrete factored world model from observation-action streams.
   * Because empirical streams never certify unseen domain closure, isSoundClosed is set to false.
   * When enableAntiCollapse is true, any latent collapse detected by the structural gate triggers
   * deterministic `P_DSL` compositional predicate synthesis (`synthesizeCompositionalPredicate`)
   * until zero future collisions remain — ZERO raw-key memorization!
   */
  fit(
    transitions: readonly DiscreteTransitionSample[],
    options: { readonly reachabilitySamples?: readonly DiscreteReachabilitySample[] } = {},
  ): DiscreteWorldModelMetrics {
    this.soundClosed = false
    this.collapseRefinements = 0n
    this.refinementPredicateList.length = 0
    const snapshot = [...transitions]
    this.observedRawTransitions.length = 0
    for (const tr of snapshot) {
      this.assertObsLength(tr.obs)
      this.assertObsLength(tr.nextObs)
      this.observedRawTransitions.push(tr)
    }

    // Anti-Collapse Structural Gate: synthesize genuine compositional P_DSL predicates
    // separating colliding latent classes (never memorizing raw keys in a lookup map!)
    if (this.enableAntiCollapse && snapshot.length > 0) {
      const rawFutureSig = this.computeRawFutureSignatures(snapshot)
      const uniqueObsByRawKey = new Map<string, readonly bigint[]>()
      for (const tr of snapshot) {
        for (const rawObs of [tr.obs, tr.nextObs]) {
          const rk = encodeObsKey(rawObs)
          if (!uniqueObsByRawKey.has(rk)) {
            uniqueObsByRawKey.set(rk, rawObs)
          }
        }
      }
      const sortedRawKeys = [...uniqueObsByRawKey.keys()].sort()
      const maxCegarRounds = 64

      for (let round = 0; round < maxCegarRounds; round += 1) {
        const classToSigGroups = new Map<string, Map<string, ObservableEventTrace[]>>()
        for (const rk of sortedRawKeys) {
          const rawObs = uniqueObsByRawKey.get(rk)!
          const zKey = this.encode(rawObs).key
          const fs = rawFutureSig.get(rk) ?? 'TERMINAL'
          let sigMap = classToSigGroups.get(zKey)
          if (sigMap === undefined) {
            sigMap = new Map<string, ObservableEventTrace[]>()
            classToSigGroups.set(zKey, sigMap)
          }
          let group = sigMap.get(fs)
          if (group === undefined) {
            group = []
            sigMap.set(fs, group)
          }
          group.push({ channels: rawObs })
        }

        let synthesizedThisRound = false
        for (const zKey of [...classToSigGroups.keys()].sort()) {
          const sigMap = classToSigGroups.get(zKey)!
          if (sigMap.size <= 1) {
            continue
          }
          const sortedSigs = [...sigMap.keys()].sort()
          const posGroup = sigMap.get(sortedSigs[0]!) ?? []
          const allOtherNegs: ObservableEventTrace[] = []
          for (let i = 1; i < sortedSigs.length; i += 1) {
            allOtherNegs.push(...(sigMap.get(sortedSigs[i]!) ?? []))
          }
          let synth = synthesizeCompositionalPredicate(posGroup, allOtherNegs)
          if (!synth.found || synth.predicate === null) {
            const firstNegGroup = sigMap.get(sortedSigs[1]!) ?? []
            synth = synthesizeCompositionalPredicate(posGroup, firstNegGroup)
          }
          if (synth.found && synth.predicate !== null) {
            this.refinementPredicateList.push(synth.predicate)
            this.collapseRefinements += 1n
            synthesizedThisRound = true
            break
          }
        }

        if (!synthesizedThisRound) {
          break
        }
      }
    }

    this.rebuildFromSamples()
    this.causalParentsByFactor = this.inferCausalParents(snapshot)
    this.factorTransitionTables = this.buildFactorTransitionTables(
      snapshot,
      this.causalParentsByFactor,
    )
    return this.computeMetrics(snapshot, options.reachabilitySamples)
  }

  /**
   * Constructs a certified white-box sound transition closure over an exhaustively known
   * finite discrete state space. Sets isSoundClosed = true ONLY if zero collisions exist
   * and every (state, action) pair in the finite domain was exhaustively enumerated.
   */
  static fromWhiteBoxClosure(options: {
    readonly factorCount: number
    readonly states: readonly (readonly bigint[])[]
    readonly actions: readonly string[]
    readonly transition: (obs: readonly bigint[], action: string) => readonly bigint[] | null
    readonly stepCost?: (obs: readonly bigint[], action: string) => DiscreteCost
    readonly factorEncoder?: (obs: readonly bigint[]) => readonly bigint[]
  }): { readonly model: DiscreteFactoredWorldModel; readonly metrics: DiscreteWorldModelMetrics } {
    const model = new DiscreteFactoredWorldModel({
      factorCount: options.factorCount,
      actions: options.actions,
      enableAntiCollapse: true,
      factorEncoder: options.factorEncoder,
    })
    const samples: DiscreteTransitionSample[] = []
    for (const s of options.states) {
      for (const act of options.actions) {
        const nxt = options.transition(s, act)
        if (nxt !== null) {
          samples.push({
            obs: s,
            action: act,
            nextObs: nxt,
            stepCost: options.stepCost ? options.stepCost(s, act) : finiteCost(1n),
          })
        }
      }
    }
    const baseMetrics = model.fit(samples)
    model.soundClosed = !baseMetrics.antiCollapseDiagnostics.isCollapsed
    const certifiedMetrics: DiscreteWorldModelMetrics = {
      ...baseMetrics,
      isSoundClosed: model.soundClosed,
    }
    return { model, metrics: certifiedMetrics }
  }

  private rebuildFromSamples(): void {
    this.resetTables()
    for (const sample of this.observedRawTransitions) {
      this.ingestSingleSample(sample)
    }
  }

  /**
   * Evaluates the factored causal transition tables T_j(obs[parents(j)], a) -> nextObs[j]
   * to predict next latent states even on unseen factor combinations.
   */
  private predictFactoredOutcomes(
    state: DiscreteLatentState,
    action: string,
  ): readonly FactoredPredictedOutcome[] {
    if (
      state.factors.length !== this.factorCount ||
      this.factorTransitionTables.length !== this.factorCount ||
      this.refinementPredicateList.length > 0
    ) {
      return []
    }

    const perFactorChoices: {
      readonly value: bigint
      readonly rank: bigint
      readonly minCost: DiscreteCost
    }[][] = []

    for (let j = 0; j < this.factorCount; j += 1) {
      const tbl = this.factorTransitionTables[j]
      const parents = this.causalParentsByFactor[j] ?? []
      if (tbl === undefined) {
        return []
      }
      const pKey = this.encodeFactorParentKey(state.factors, parents, action)
      const valMap = tbl.get(pKey)
      if (valMap === undefined || valMap.size === 0) {
        return []
      }
      let maxCount = 0n
      for (const stat of valMap.values()) {
        if (stat.count > maxCount) {
          maxCount = stat.count
        }
      }
      const choices: { readonly value: bigint; readonly rank: bigint; readonly minCost: DiscreteCost }[] = []
      const sortedVals = [...valMap.keys()].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
      for (const v of sortedVals) {
        const stat = valMap.get(v)!
        const rank =
          stat.count === maxCount
            ? 0n
            : maxBigInt(1n, bigintIntLog2Ceil(bigintDivCeil(maxCount, stat.count)))
        choices.push({ value: v, rank, minCost: stat.minCost })
      }
      choices.sort((a, b) =>
        a.rank !== b.rank ? (a.rank < b.rank ? -1 : 1) : a.value < b.value ? -1 : a.value > b.value ? 1 : 0,
      )
      perFactorChoices.push(choices.slice(0, 4))
    }

    // Deterministically combine per-factor distributions via bounded rank-ordered product
    interface PartialVec {
      readonly vals: bigint[]
      readonly rank: bigint
      readonly maxStepCost: DiscreteCost | null
    }
    let partials: PartialVec[] = [{ vals: [], rank: 0n, maxStepCost: null }]
    const maxBeam = 32
    for (let j = 0; j < this.factorCount; j += 1) {
      const choices = perFactorChoices[j]!
      const nextPartials: PartialVec[] = []
      for (const p of partials) {
        for (const ch of choices) {
          const stepCost =
            p.maxStepCost === null
              ? ch.minCost
              : costLt(p.maxStepCost, ch.minCost)
                ? ch.minCost
                : p.maxStepCost
          nextPartials.push({
            vals: [...p.vals, ch.value],
            rank: p.rank + ch.rank,
            maxStepCost: stepCost,
          })
        }
      }
      nextPartials.sort((a, b) => {
        if (a.rank !== b.rank) {
          return a.rank < b.rank ? -1 : 1
        }
        const ka = encodeObsKey(a.vals)
        const kb = encodeObsKey(b.vals)
        return ka < kb ? -1 : ka > kb ? 1 : 0
      })
      partials = nextPartials.slice(0, maxBeam)
    }

    const out: FactoredPredictedOutcome[] = []
    const seenKeys = new Set<string>()
    for (const item of partials) {
      const nextState = this.encode(item.vals)
      if (seenKeys.has(nextState.key)) {
        continue
      }
      seenKeys.add(nextState.key)
      out.push({
        next: nextState,
        transCost: item.rank === 0n ? ZERO_COST : finiteCost(item.rank),
        minStepCost:
          item.maxStepCost !== null && isFiniteCost(item.maxStepCost)
            ? item.maxStepCost
            : finiteCost(1n),
      })
    }
    return out
  }

  /**
   * Exact learned transition operator T_hat(z, a) -> WeightedTransitionOutcome<DiscreteLatentState>[].
   * Uses exact tabular counts when `(z, a)` was directly observed, and generalizes via the learned
   * factored causal tables `T_j(obs[parents(j)], a)` on unseen factor combinations!
   */
  predictTransitions(
    state: DiscreteLatentState,
    action: string,
  ): readonly WeightedTransitionOutcome<DiscreteLatentState>[] {
    const outcomes = this.transitionCounts.get(this.transBucketKey(state.key, action))
    if (outcomes === undefined || outcomes.size === 0) {
      return this.predictFactoredOutcomes(state, action).map(o => ({
        next: o.next,
        transCost: o.transCost,
      }))
    }
    let maxCount = 0n
    for (const stat of outcomes.values()) {
      if (stat.count > maxCount) {
        maxCount = stat.count
      }
    }
    const keys = [...outcomes.keys()].sort()
    const result: WeightedTransitionOutcome<DiscreteLatentState>[] = []
    for (const k of keys) {
      const stat = outcomes.get(k)
      if (stat === undefined) {
        continue
      }
      const transCost =
        stat.count === maxCount
          ? ZERO_COST
          : finiteCost(maxBigInt(1n, bigintIntLog2Ceil(bigintDivCeil(maxCount, stat.count))))
      result.push({
        next: stat.nextState,
        transCost,
      })
    }
    return result
  }

  predictModalNext(state: DiscreteLatentState, action: string): DiscreteLatentState | null {
    const outcomes = this.transitionCounts.get(this.transBucketKey(state.key, action))
    if (outcomes === undefined || outcomes.size === 0) {
      const factored = this.predictFactoredOutcomes(state, action)
      return factored[0]?.next ?? null
    }
    let bestKey = ''
    let bestCount = -1n
    let bestState: DiscreteLatentState | null = null
    for (const k of [...outcomes.keys()].sort()) {
      const stat = outcomes.get(k)
      if (stat !== undefined && (stat.count > bestCount || (stat.count === bestCount && k < bestKey))) {
        bestCount = stat.count
        bestKey = k
        bestState = stat.nextState
      }
    }
    return bestState
  }

  predictTransitionStepCost(state: DiscreteLatentState, action: string, nextKey: string): DiscreteCost {
    const outcomes = this.transitionCounts.get(this.transBucketKey(state.key, action))
    const stat = outcomes?.get(nextKey)
    if (stat !== undefined) {
      return stat.minCost
    }
    const factored = this.predictFactoredOutcomes(state, action)
    const match = factored.find(o => o.next.key === nextKey)
    return match !== undefined ? match.minStepCost : INF_COST
  }

  /**
   * Exact inverse dynamics I_hat(z, z') -> predicted action + exact rational distribution.
   */
  predictInverse(fromState: DiscreteLatentState, toState: DiscreteLatentState): DiscreteInversePrediction {
    const inv = this.inverseCounts.get(this.invBucketKey(fromState.key, toState.key))
    if (inv === undefined || inv.total === 0n) {
      return {
        predictedAction: null,
        actionDistribution: {},
        confidence: ZERO_RATIO,
        supportCount: 0n,
      }
    }
    const dist: Record<string, ExactRatio> = {}
    let bestAction: string | null = null
    let bestCount = -1n
    for (const act of [...inv.byAction.keys()].sort()) {
      const cnt = inv.byAction.get(act) ?? 0n
      dist[act] = makeRatio(cnt, inv.total)
      if (cnt > bestCount) {
        bestCount = cnt
        bestAction = act
      }
    }
    return {
      predictedAction: bestAction,
      actionDistribution: dist,
      confidence: bestCount > 0n ? makeRatio(bestCount, inv.total) : ZERO_RATIO,
      supportCount: inv.total,
    }
  }

  /**
   * Exact shortest-path reachability in the learned directed latent graph via BinaryMinHeap Dijkstra,
   * generalizing seamlessly across unseen factor combinations via `predictTransitions`.
   */
  private shortestDirectedDistance(
    fromState: DiscreteLatentState,
    toState: DiscreteLatentState,
    maxExpansions: bigint = 4_096n,
  ): { readonly minSteps: DiscreteCost; readonly minCost: DiscreteCost } {
    if (fromState.key === toState.key) {
      return { minSteps: ZERO_COST, minCost: ZERO_COST }
    }

    interface Node {
      readonly state: DiscreteLatentState
      readonly cost: DiscreteCost
      readonly steps: DiscreteCost
    }

    const bestCost = new Map<string, DiscreteCost>([[fromState.key, ZERO_COST]])
    const bestSteps = new Map<string, DiscreteCost>([[fromState.key, ZERO_COST]])
    const closed = new Set<string>()
    const heap = new BinaryMinHeap<Node>((a, b) => {
      const cCmp = costCmp(a.cost, b.cost)
      if (cCmp !== 0) {
        return cCmp
      }
      const sCmp = costCmp(a.steps, b.steps)
      if (sCmp !== 0) {
        return sCmp
      }
      return a.state.key < b.state.key ? -1 : a.state.key > b.state.key ? 1 : 0
    })
    heap.push({ state: fromState, cost: ZERO_COST, steps: ZERO_COST })

    let expansions = 0n
    while (!heap.isEmpty() && expansions < maxExpansions) {
      const cur = heap.pop()
      if (cur === undefined) {
        break
      }
      if (closed.has(cur.state.key)) {
        continue
      }
      if (cur.state.key === toState.key) {
        return { minSteps: cur.steps, minCost: cur.cost }
      }
      closed.add(cur.state.key)
      expansions += 1n

      for (const act of this.actions) {
        const transitions = this.predictTransitions(cur.state, act)
        for (const tr of transitions) {
          const nk = tr.next.key
          if (closed.has(nk)) {
            continue
          }
          const edgeCost = this.predictTransitionStepCost(cur.state, act, nk)
          if (!isFiniteCost(edgeCost)) {
            continue
          }
          const candCost = costAdd(cur.cost, edgeCost)
          const candSteps = costAdd(cur.steps, finiteCost(1n))
          const prevCost = bestCost.get(nk)
          const prevSteps = bestSteps.get(nk)
          if (
            prevCost === undefined ||
            costLt(candCost, prevCost) ||
            (costEq(candCost, prevCost) && (prevSteps === undefined || costLt(candSteps, prevSteps)))
          ) {
            bestCost.set(nk, candCost)
            bestSteps.set(nk, candSteps)
            heap.push({ state: tr.next, cost: candCost, steps: candSteps })
          }
        }
      }
    }

    return { minSteps: INF_COST, minCost: INF_COST }
  }

  predictReachability(
    fromState: DiscreteLatentState,
    toState: DiscreteLatentState,
  ): DiscreteReachabilityPrediction {
    const fwd = this.shortestDirectedDistance(fromState, toState)
    const rev = this.shortestDirectedDistance(toState, fromState)
    return {
      reachable: isFiniteCost(fwd.minCost),
      minSteps: fwd.minSteps,
      minCost: fwd.minCost,
      reverseMinCost: rev.minCost,
      isAsymmetric: !costEq(fwd.minCost, rev.minCost),
    }
  }

  /**
   * Builds a Spohn/Tropical RankedBelief over either the provided states or all known latent states.
   */
  createRankedBelief(initialStates?: readonly DiscreteLatentState[]): RankedBelief<DiscreteLatentState> {
    const list = initialStates ?? [...this.statesByKey.values()]
    return RankedBelief.fromUniformStates(list, DiscreteFactoredWorldModel.keyOfState)
  }

  /**
   * Filters a RankedBelief through T_hat(z, a) (tabular + factored generalization) and
   * observation discrepancy lambda(z', obs). Out-of-distribution observations or contradicted
   * transitions produce a strictly positive anomalySpike (> 0n), recording a witness.
   */
  stepRankedBelief(
    belief: RankedBelief<DiscreteLatentState>,
    action: string,
    observedNextObs: readonly bigint[],
    options: { readonly maxRetainedRank?: DiscreteCost; readonly strictUnseenPenalty?: DiscreteCost } = {},
  ): DiscreteBeliefStepReport {
    this.assertObsLength(observedNextObs)
    const maxRetained = options.maxRetainedRank ?? finiteCost(16n)
    const unseenPenalty = options.strictUnseenPenalty ?? finiteCost(1n)

    const obsCost = (state: DiscreteLatentState, obs: readonly bigint[]): DiscreteCost => {
      const enc = this.encode(obs)
      if (state.key === enc.key) {
        return ZERO_COST
      }
      const dist = l1DistanceBigInt(state.factors, enc.factors)
      if (dist > 0n) {
        return finiteCost(dist)
      }
      return unseenPenalty
    }

    const update = belief.stepWithDiscrepancy(
      action,
      (s, a) => this.predictTransitions(s, a),
      observedNextObs,
      obsCost,
      maxRetained,
    )

    const effectiveSpike = update.anomalySpike
    const finalUpdate: RankedBeliefUpdateResult<DiscreteLatentState> = {
      belief: update.belief,
      rawMinRank: update.rawMinRank,
      anomalySpike: effectiveSpike,
    }

    const anomalyDetected = costLt(ZERO_COST, effectiveSpike)
    let witness: DiscreteAnomalyWitness | null = null
    if (anomalyDetected) {
      witness = Object.freeze({
        index: BigInt(this.anomalyWitnessList.length),
        fromKeys: Object.freeze(belief.states().map(s => s.key).sort()),
        action,
        observedObs: Object.freeze([...observedNextObs]),
        anomalySpike: effectiveSpike,
        triggeredRevision: true,
      })
      this.anomalyWitnessList.push(witness)
    }

    return {
      update: finalUpdate,
      anomalyDetected,
      revisionTriggered: anomalyDetected,
      witness,
    }
  }

  /**
   * Witness-driven model revision: ingests an out-of-distribution transition witness,
   * invalidates white-box sound closure if contradicted, refines any colliding latent class,
   * and updates T_hat, I_hat, and reachability graphs deterministically.
   */
  reviseWithWitness(sample: DiscreteTransitionSample): DiscreteAntiCollapseDiagnostics {
    this.assertObsLength(sample.obs)
    this.assertObsLength(sample.nextObs)
    this.soundClosed = false
    this.observedRawTransitions.push(sample)
    const metrics = this.fit(this.observedRawTransitions)
    return metrics.antiCollapseDiagnostics
  }

  /**
   * Exact discrete optimal planner over the learned factored world model T_hat using BinaryMinHeap.
   */
  planDiscrete(
    startObs: readonly bigint[],
    goalObs: readonly bigint[],
    maxExpansions: bigint = 10_000n,
  ): DiscretePlanResult {
    const startZ = this.encode(startObs)
    const goalZ = this.encode(goalObs)
    if (startZ.key === goalZ.key) {
      return {
        found: true,
        actions: [],
        predictedStates: [startZ],
        totalCost: ZERO_COST,
        expansions: 0n,
      }
    }

    interface PlanNode {
      readonly state: DiscreteLatentState
      readonly cost: DiscreteCost
      readonly actions: readonly string[]
      readonly trajectory: readonly DiscreteLatentState[]
    }

    const bestCost = new Map<string, DiscreteCost>([[startZ.key, ZERO_COST]])
    const closed = new Set<string>()
    const open = new BinaryMinHeap<PlanNode>((a, b) => {
      const cCmp = costCmp(a.cost, b.cost)
      if (cCmp !== 0) {
        return cCmp
      }
      if (a.actions.length !== b.actions.length) {
        return a.actions.length - b.actions.length
      }
      return a.state.key < b.state.key ? -1 : a.state.key > b.state.key ? 1 : 0
    })

    open.push({
      state: startZ,
      cost: ZERO_COST,
      actions: [],
      trajectory: [startZ],
    })

    let expansions = 0n
    while (!open.isEmpty() && expansions < maxExpansions) {
      const cur = open.pop()
      if (cur === undefined) {
        break
      }
      if (closed.has(cur.state.key)) {
        continue
      }
      if (cur.state.key === goalZ.key) {
        return {
          found: true,
          actions: cur.actions,
          predictedStates: cur.trajectory,
          totalCost: cur.cost,
          expansions,
        }
      }
      closed.add(cur.state.key)
      expansions += 1n

      for (const act of this.actions) {
        const modal = this.predictModalNext(cur.state, act)
        if (modal === null || closed.has(modal.key)) {
          continue
        }
        const edgeCost = this.predictTransitionStepCost(cur.state, act, modal.key)
        if (!isFiniteCost(edgeCost)) {
          continue
        }
        const nextCost = costAdd(cur.cost, edgeCost)
        const prev = bestCost.get(modal.key)
        if (prev === undefined || costLt(nextCost, prev)) {
          bestCost.set(modal.key, nextCost)
          open.push({
            state: modal,
            cost: nextCost,
            actions: [...cur.actions, act],
            trajectory: [...cur.trajectory, modal],
          })
        }
      }
    }

    return {
      found: false,
      actions: [],
      predictedStates: [],
      totalCost: INF_COST,
      expansions,
    }
  }

  private computeMetrics(
    transitions: readonly DiscreteTransitionSample[],
    reachabilitySamples?: readonly DiscreteReachabilitySample[],
  ): DiscreteWorldModelMetrics {
    const diagnostics = this.evaluateAntiCollapse(transitions)
    this.lastDiagnostics = diagnostics

    let fwdCorrect = 0n
    let invCorrect = 0n
    let invTotal = 0n
    let maxInDistAnomaly: DiscreteCost = ZERO_COST

    for (const tr of transitions) {
      const z = this.encode(tr.obs)
      const zNext = this.encode(tr.nextObs)
      const predNext = this.predictModalNext(z, tr.action)
      if (predNext !== null && predNext.key === zNext.key) {
        fwdCorrect += 1n
      }
      if (z.key !== zNext.key) {
        invTotal += 1n
        const invPred = this.predictInverse(z, zNext)
        if (invPred.predictedAction === tr.action) {
          invCorrect += 1n
        }
      }
      const b = RankedBelief.fromUniformStates([z], DiscreteFactoredWorldModel.keyOfState)
      const stepRes = b.stepWithDiscrepancy(
        tr.action,
        (s, a) => this.predictTransitions(s, a),
        tr.nextObs,
        (s, o) => (s.key === this.encode(o).key ? ZERO_COST : finiteCost(1n)),
      )
      if (costLt(maxInDistAnomaly, stepRes.anomalySpike)) {
        maxInDistAnomaly = stepRes.anomalySpike
      }
    }

    const totalTr = BigInt(transitions.length)
    const forwardAccuracy = totalTr > 0n ? makeRatio(fwdCorrect, totalTr) : ZERO_RATIO
    const inverseAccuracy = invTotal > 0n ? makeRatio(invCorrect, invTotal) : ONE_RATIO

    let reachAccuracy = ONE_RATIO
    if (reachabilitySamples !== undefined && reachabilitySamples.length > 0) {
      let reachCorrect = 0n
      for (const rs of reachabilitySamples) {
        const pred = this.predictReachability(this.encode(rs.fromObs), this.encode(rs.toObs))
        const costMatch =
          rs.minCost === undefined || !rs.reachable || costEq(pred.minCost, rs.minCost)
        if (pred.reachable === rs.reachable && costMatch) {
          reachCorrect += 1n
        }
      }
      reachAccuracy = makeRatio(reachCorrect, BigInt(reachabilitySamples.length))
    }

    return {
      transitionCount: totalTr,
      forwardAccuracy,
      inverseAccuracy,
      reachabilityAccuracy: reachAccuracy,
      inDistMaxAnomalyRank: maxInDistAnomaly,
      isSoundClosed: this.soundClosed,
      collapseRefinementsApplied: this.collapseRefinements,
      antiCollapseDiagnostics: diagnostics,
    }
  }

  getLastDiagnostics(): DiscreteAntiCollapseDiagnostics | null {
    return this.lastDiagnostics
  }
}

// ============================================================================
// 2. Pure-Discrete Crutchfield CSSR via Exact Integer MDL & ExactRatio L1/TV
// ============================================================================

export interface StreamEvent {
  readonly action?: string
  readonly observation: string | bigint
}

export interface DiscreteCssrOptions {
  readonly maxHistoryLength: number
  /** Exact rational L1 equivalence threshold (default 2/25). */
  readonly l1Threshold?: ExactRatio
  /** Exact rational MDL parameter penalty multiplier (default 2/1). */
  readonly mdlPenaltyScale?: ExactRatio
  /** Exact rational upper cap on L1 even when MDL permits merging small samples (default 1/2). */
  readonly maxMdlMergeL1?: ExactRatio
  /** Minimum integer history occurrences before evaluating splits (default 8n). */
  readonly minHistoryCount?: bigint
  readonly defaultAction?: string
}

export interface DiscreteCausalState {
  readonly id: string
  readonly histories: readonly string[]
  readonly actionMorphs: Readonly<Record<string, Readonly<Record<string, ExactRatio>>>>
  readonly transitions: Readonly<Record<string, string>>
  readonly isRecurrent: boolean
  readonly empiricalCount: bigint
  readonly empiricalWeight: ExactRatio
}

export interface DiscreteCausalStateMachine {
  readonly states: readonly DiscreteCausalState[]
  readonly recurrentStateCount: bigint
  readonly totalStateCount: bigint
  readonly actionAlphabet: readonly string[]
  readonly observationAlphabet: readonly string[]
  readonly isDeterministic: boolean
  readonly statisticalComplexityBits: ExactRatio
  readonly entropyRateBits: ExactRatio
  readonly mdlTotalDescriptionBits: ExactRatio
  readonly maxHistoryLength: number
  classifyHistory(events: readonly StreamEvent[]): string | null
  predictDistribution(stateId: string, action?: string): Readonly<Record<string, ExactRatio>>
}

const HISTORY_TOKEN_SEP = '\u001f'
const ACTION_OBS_SEP = '\u001e'

function normalizeObsToken(obs: string | bigint): string {
  return typeof obs === 'bigint' ? obs.toString() : obs
}

function formatEventToken(action: string, observation: string): string {
  return `${action}${ACTION_OBS_SEP}${observation}`
}

function historyKey(tokens: readonly string[]): string {
  return tokens.join(HISTORY_TOKEN_SEP)
}

function splitHistoryKey(key: string): string[] {
  return key.length === 0 ? [] : key.split(HISTORY_TOKEN_SEP)
}

interface BigIntActionCounts {
  readonly byAction: Map<string, Map<string, bigint>>
  total: bigint
}

function createEmptyBigIntActionCounts(): BigIntActionCounts {
  return { byAction: new Map<string, Map<string, bigint>>(), total: 0n }
}

function addBigIntObservationCount(
  target: BigIntActionCounts,
  action: string,
  obs: string,
  count = 1n,
): void {
  let row = target.byAction.get(action)
  if (row === undefined) {
    row = new Map<string, bigint>()
    target.byAction.set(action, row)
  }
  row.set(obs, (row.get(obs) ?? 0n) + count)
  target.total += count
}

function mergeBigIntActionCounts(list: readonly BigIntActionCounts[]): BigIntActionCounts {
  const merged = createEmptyBigIntActionCounts()
  for (const item of list) {
    for (const [act, obsMap] of item.byAction.entries()) {
      for (const [obs, cnt] of obsMap.entries()) {
        addBigIntObservationCount(merged, act, obs, cnt)
      }
    }
  }
  return merged
}

function actionBigIntTotal(counts: BigIntActionCounts, action: string): bigint {
  const row = counts.byAction.get(action)
  if (row === undefined) {
    return 0n
  }
  let sum = 0n
  for (const c of row.values()) {
    sum += c
  }
  return sum
}

/**
 * Exact Q16 integer empirical code length N * H_hat(counts) = N * log2(N) - sum c_i * log2(c_i).
 */
function scaledEmpiricalDataBits(counts: readonly bigint[], total: bigint): bigint {
  if (total <= 1n) {
    return 0n
  }
  let bits = total * scaledIntLog2(total)
  for (const c of counts) {
    if (c > 1n) {
      bits -= c * scaledIntLog2(c)
    }
  }
  return bits > 0n ? bits : 0n
}

interface ExactMorphComparison {
  readonly maxL1: ExactRatio
  readonly maxTv: ExactRatio
  readonly mdlExceedsPenalty: boolean
  readonly maxCodingSavingsScaled: bigint
  readonly comparedActions: bigint
}

/**
 * Compares two empirical action-conditioned morphs strictly via:
 * 1. Exact rational L1 and Total Variation distance over Q.
 * 2. Exact Q16 integer Rissanen MDL coding savings vs parameter penalty (zero floats, zero gamma).
 */
function compareMorphsExact(
  a: BigIntActionCounts,
  b: BigIntActionCounts,
  actions: readonly string[],
  observations: readonly string[],
  mdlPenaltyScale: ExactRatio,
): ExactMorphComparison {
  let maxL1: ExactRatio = ZERO_RATIO
  let maxTv: ExactRatio = ZERO_RATIO
  let maxSavings = 0n
  let mdlExceedsPenalty = false
  let comparedActions = 0n

  for (const act of actions) {
    const nA = actionBigIntTotal(a, act)
    const nB = actionBigIntTotal(b, act)
    if (nA === 0n || nB === 0n) {
      continue
    }
    comparedActions += 1n
    const rowA = a.byAction.get(act)
    const rowB = b.byAction.get(act)

    let l1Num = 0n
    const vecA: bigint[] = []
    const vecB: bigint[] = []
    const vecAB: bigint[] = []
    let activeObs = 0n

    for (const obs of observations) {
      const cA = rowA?.get(obs) ?? 0n
      const cB = rowB?.get(obs) ?? 0n
      const cTot = cA + cB
      l1Num += bigintAbs(cA * nB - cB * nA)
      if (cTot > 0n) {
        activeObs += 1n
        vecA.push(cA)
        vecB.push(cB)
        vecAB.push(cTot)
      }
    }

    const den = nA * nB
    const l1 = makeRatio(l1Num, den)
    const tv = makeRatio(l1Num, 2n * den)
    if (ratioCmp(l1, maxL1) > 0) {
      maxL1 = l1
    }
    if (ratioCmp(tv, maxTv) > 0) {
      maxTv = tv
    }

    if (activeObs > 1n) {
      const nTot = nA + nB
      const bitsMerged = scaledEmpiricalDataBits(vecAB, nTot)
      const bitsSplit = scaledEmpiricalDataBits(vecA, nA) + scaledEmpiricalDataBits(vecB, nB)
      const savings = bitsMerged > bitsSplit ? bitsMerged - bitsSplit : 0n
      if (savings > maxSavings) {
        maxSavings = savings
      }
      // Exact Rissanen MDL parameter penalty in Q16 bits: ((K - 1) / 2) * log2(N_tot) * penaltyScale
      const basePenalty = ((activeObs - 1n) * scaledIntLog2(nTot)) >> 1n
      const scaledPenalty = (basePenalty * mdlPenaltyScale.num) / mdlPenaltyScale.den
      if (savings > scaledPenalty) {
        mdlExceedsPenalty = true
      }
    }
  }

  return {
    maxL1,
    maxTv,
    mdlExceedsPenalty,
    maxCodingSavingsScaled: maxSavings,
    comparedActions,
  }
}

function countsToExactMorphRecord(
  counts: BigIntActionCounts,
  actions: readonly string[],
  observations: readonly string[],
): Record<string, Record<string, ExactRatio>> {
  const out: Record<string, Record<string, ExactRatio>> = {}
  for (const act of actions) {
    const total = actionBigIntTotal(counts, act)
    if (total === 0n) {
      continue
    }
    const row = counts.byAction.get(act)
    const dist: Record<string, ExactRatio> = {}
    for (const obs of observations) {
      const c = row?.get(obs) ?? 0n
      if (c > 0n) {
        dist[obs] = makeRatio(c, total)
      }
    }
    out[act] = dist
  }
  return out
}

/**
 * Pure-Discrete Crutchfield CSSR Reconstructor using exact integer MDL and exact
 * rational L1/TV distribution equivalence over Q.
 */
export class DiscreteMdlCausalReconstructor {
  reconstruct(
    stream: readonly StreamEvent[] | readonly (readonly StreamEvent[])[],
    options: DiscreteCssrOptions,
  ): DiscreteCausalStateMachine {
    const maxL = maxInt(1, options.maxHistoryLength)
    const l1Threshold = options.l1Threshold ?? makeRatio(2n, 25n)
    const mdlPenaltyScale = options.mdlPenaltyScale ?? makeRatio(2n, 1n)
    const maxMdlMergeL1 = options.maxMdlMergeL1 ?? makeRatio(1n, 2n)
    const minCount = options.minHistoryCount ?? 8n
    const defaultAction = options.defaultAction ?? '*'

    const episodes: readonly (readonly StreamEvent[])[] =
      stream.length > 0 && Array.isArray(stream[0])
        ? (stream as readonly (readonly StreamEvent[])[])
        : [stream as readonly StreamEvent[]]

    const actionSet = new Set<string>()
    const obsSet = new Set<string>()
    const suffixCounts = new Map<string, BigIntActionCounts>()
    const historyTokensMap = new Map<string, readonly string[]>()
    const lengthBuckets: Set<string>[] = Array.from({ length: maxL + 1 }, () => new Set<string>())

    const ensureSuffix = (tokens: readonly string[]): BigIntActionCounts => {
      const key = historyKey(tokens)
      let entry = suffixCounts.get(key)
      if (entry === undefined) {
        entry = createEmptyBigIntActionCounts()
        suffixCounts.set(key, entry)
        historyTokensMap.set(key, [...tokens])
        lengthBuckets[tokens.length]?.add(key)
      }
      return entry
    }

    // Phase 0: Build exact integer history suffix tree up to maxHistoryLength
    for (const ep of episodes) {
      const tokenStream: string[] = []
      for (let t = 0; t < ep.length; t += 1) {
        const ev = ep[t]
        if (ev === undefined) {
          continue
        }
        const act = ev.action ?? defaultAction
        const obs = normalizeObsToken(ev.observation)
        actionSet.add(act)
        obsSet.add(obs)

        const maxAvail = minInt(maxL, tokenStream.length)
        for (let len = 0; len <= maxAvail; len += 1) {
          const suffix = len === 0 ? [] : tokenStream.slice(tokenStream.length - len)
          const counts = ensureSuffix(suffix)
          addBigIntObservationCount(counts, act, obs, 1n)
        }

        tokenStream.push(formatEventToken(act, obs))
      }
    }

    const actions = [...actionSet].sort()
    const observations = [...obsSet].sort()

    // Phase 1 & 2: Deterministic suffix-tree splitting & exact MDL causal-state merging
    const stateHistories: string[][] = [['']]
    const historyToState = new Map<string, number>([['', 0]])

    const pooledCountsForState = (histories: readonly string[]): BigIntActionCounts => {
      const items: BigIntActionCounts[] = []
      for (const h of histories) {
        const c = suffixCounts.get(h)
        if (c !== undefined) {
          items.push(c)
        }
      }
      return mergeBigIntActionCounts(items)
    }

    const areEquivalent = (c1: BigIntActionCounts, c2: BigIntActionCounts): boolean => {
      const cmp = compareMorphsExact(c1, c2, actions, observations, mdlPenaltyScale)
      if (cmp.comparedActions === 0n) {
        return true
      }
      if (ratioLe(cmp.maxL1, l1Threshold)) {
        return true
      }
      return !cmp.mdlExceedsPenalty && ratioLe(cmp.maxL1, maxMdlMergeL1)
    }

    for (let len = 1; len <= maxL; len += 1) {
      const keysAtLen = [...(lengthBuckets[len] ?? new Set<string>())].sort()
      const snapshotPooled = stateHistories.map(hs => pooledCountsForState(hs))

      for (const key of keysAtLen) {
        const counts = suffixCounts.get(key)
        if (counts === undefined || counts.total < minCount) {
          continue
        }
        const tokens = historyTokensMap.get(key) ?? splitHistoryKey(key)
        const parentKey = historyKey(tokens.slice(1))
        const parentIdx = historyToState.get(parentKey)

        let assignedIdx: number | null = null
        if (parentIdx !== undefined) {
          const parentPooled = snapshotPooled[parentIdx]
          if (parentPooled !== undefined && areEquivalent(counts, parentPooled)) {
            assignedIdx = parentIdx
          }
        }

        if (assignedIdx === null) {
          let bestIdx = -1
          let bestL1: ExactRatio | null = null
          for (let sIdx = 0; sIdx < stateHistories.length; sIdx += 1) {
            const sCounts = pooledCountsForState(stateHistories[sIdx] ?? [])
            const cmp = compareMorphsExact(counts, sCounts, actions, observations, mdlPenaltyScale)
            const equiv =
              cmp.comparedActions > 0n &&
              (ratioLe(cmp.maxL1, l1Threshold) ||
                (!cmp.mdlExceedsPenalty && ratioLe(cmp.maxL1, maxMdlMergeL1)))
            if (equiv && (bestL1 === null || ratioLt(cmp.maxL1, bestL1))) {
              bestL1 = cmp.maxL1
              bestIdx = sIdx
            }
          }
          if (bestIdx >= 0) {
            assignedIdx = bestIdx
          } else {
            assignedIdx = stateHistories.length
            stateHistories.push([])
          }
        }

        stateHistories[assignedIdx]?.push(key)
        historyToState.set(key, assignedIdx)
      }
    }

    // Phase 3a: Retain states populated at maximal reliable history length
    let maxPopulatedLen = 0
    for (const hs of stateHistories) {
      for (const h of hs) {
        const l = splitHistoryKey(h).length
        if (l > maxPopulatedLen) {
          maxPopulatedLen = l
        }
      }
    }

    const activeGroups: string[][] = []
    for (const hs of stateHistories) {
      const maxLenMembers = hs.filter(h => splitHistoryKey(h).length === maxPopulatedLen)
      if (maxLenMembers.length > 0) {
        activeGroups.push(maxLenMembers.sort())
      }
    }

    const activeHistoryToGroup = new Map<string, number>()
    const rebuildActiveMap = (groups: readonly (readonly string[])[]): void => {
      activeHistoryToGroup.clear()
      for (let g = 0; g < groups.length; g += 1) {
        const members = groups[g]
        if (members === undefined) {
          continue
        }
        for (const h of members) {
          activeHistoryToGroup.set(h, g)
        }
      }
    }
    rebuildActiveMap(activeGroups)

    const nextGroupFor = (hKey: string, tok: string): number | null => {
      const sepIdx = tok.indexOf(ACTION_OBS_SEP)
      const tokAct = sepIdx >= 0 ? tok.slice(0, sepIdx) : defaultAction
      const tokObs = sepIdx >= 0 ? tok.slice(sepIdx + ACTION_OBS_SEP.length) : tok
      const hCounts = suffixCounts.get(hKey)
      if ((hCounts?.byAction.get(tokAct)?.get(tokObs) ?? 0n) === 0n) {
        return null
      }
      const baseTokens = splitHistoryKey(hKey)
      const extended = [...baseTokens, tok]
      const trimmed = extended.slice(maxInt(0, extended.length - maxPopulatedLen))
      const direct = activeHistoryToGroup.get(historyKey(trimmed))
      return direct !== undefined ? direct : null
    }

    const observedEventTokens = new Set<string>()
    for (const ep of episodes) {
      for (const ev of ep) {
        observedEventTokens.add(formatEventToken(ev.action ?? defaultAction, normalizeObsToken(ev.observation)))
      }
    }
    const sortedEventTokens = [...observedEventTokens].sort()

    // Phase 3b: Determinization (unifilarity splitting)
    let groups: string[][] = activeGroups
    for (let iter = 0; iter <= 32; iter += 1) {
      rebuildActiveMap(groups)
      const nextGroups: string[][] = []
      let didSplit = false

      for (const members of groups) {
        const byTransitionSig = new Map<string, string[]>()
        for (const h of members) {
          const sigParts: string[] = []
          for (const tok of sortedEventTokens) {
            const nxt = nextGroupFor(h, tok)
            if (nxt !== null) {
              sigParts.push(`${tok}->${nxt}`)
            }
          }
          const sig = sigParts.join('|')
          let bucket = byTransitionSig.get(sig)
          if (bucket === undefined) {
            bucket = []
            byTransitionSig.set(sig, bucket)
          }
          bucket.push(h)
        }
        if (byTransitionSig.size > 1) {
          didSplit = true
        }
        const sortedBuckets = [...byTransitionSig.values()].map(b => b.sort())
        sortedBuckets.sort((a, b) => {
          const sa = a[0] ?? ''
          const sb = b[0] ?? ''
          return sa < sb ? -1 : sa > sb ? 1 : 0
        })
        nextGroups.push(...sortedBuckets)
      }

      groups = nextGroups
      if (!didSplit) {
        break
      }
    }

    // Phase 3c: Exact causal-state merging of equivalent morphs with identical quotient transitions
    for (let iter = 0; iter <= groups.length; iter += 1) {
      rebuildActiveMap(groups)
      const groupCounts = groups.map(g => pooledCountsForState(g))
      const groupTrans = groups.map(g => {
        const m = new Map<string, number>()
        for (const h of g) {
          for (const tok of sortedEventTokens) {
            const nxt = nextGroupFor(h, tok)
            if (nxt !== null && !m.has(tok)) {
              m.set(tok, nxt)
            }
          }
        }
        return m
      })

      let mergedPair: readonly [number, number] | null = null
      outer: for (let i = 0; i < groups.length; i += 1) {
        for (let j = i + 1; j < groups.length; j += 1) {
          const cI = groupCounts[i]
          const cJ = groupCounts[j]
          const tI = groupTrans[i]
          const tJ = groupTrans[j]
          if (cI === undefined || cJ === undefined || tI === undefined || tJ === undefined) {
            continue
          }
          if (!areEquivalent(cI, cJ)) {
            continue
          }
          let transAgree = true
          for (const tok of sortedEventTokens) {
            const dI = tI.get(tok)
            const dJ = tJ.get(tok)
            if (dI !== undefined && dJ !== undefined && dI !== dJ) {
              const normI = dI === j ? i : dI
              const normJ = dJ === j ? i : dJ
              if (normI !== normJ) {
                transAgree = false
                break
              }
            } else if ((dI === undefined) !== (dJ === undefined)) {
              transAgree = false
              break
            }
          }
          if (transAgree) {
            mergedPair = [i, j]
            break outer
          }
        }
      }

      if (mergedPair === null) {
        break
      }
      const [keep, drop] = mergedPair
      const keepGroup = groups[keep]
      const dropGroup = groups[drop]
      if (keepGroup !== undefined && dropGroup !== undefined) {
        groups[keep] = [...keepGroup, ...dropGroup].sort()
        groups.splice(drop, 1)
      }
    }

    groups.sort((a, b) => {
      const sa = a[0] ?? ''
      const sb = b[0] ?? ''
      return sa < sb ? -1 : sa > sb ? 1 : 0
    })
    rebuildActiveMap(groups)

    let isDeterministic = true
    let totalWeight = 0n
    const statePooled = groups.map(g => {
      const c = pooledCountsForState(g)
      totalWeight += c.total
      return c
    })

    const rawTrans: Map<string, number>[] = []
    for (let sIdx = 0; sIdx < groups.length; sIdx += 1) {
      const members = groups[sIdx] ?? []
      const tMap = new Map<string, number>()
      for (const h of members) {
        for (const tok of sortedEventTokens) {
          const nxt = nextGroupFor(h, tok)
          if (nxt === null) {
            continue
          }
          const prev = tMap.get(tok)
          if (prev === undefined) {
            tMap.set(tok, nxt)
          } else if (prev !== nxt) {
            isDeterministic = false
          }
        }
      }
      rawTrans.push(tMap)
    }

    // Closed-SCC recurrence detection
    const nStates = groups.length
    const reachable = (src: number): Set<number> => {
      const vis = new Set<number>()
      const queue: number[] = [src]
      let head = 0
      while (head < queue.length) {
        const cur = queue[head]
        head += 1
        if (cur === undefined) {
          break
        }
        const tMap = rawTrans[cur]
        if (tMap === undefined) {
          continue
        }
        for (const nxt of tMap.values()) {
          if (!vis.has(nxt)) {
            vis.add(nxt)
            queue.push(nxt)
          }
        }
      }
      return vis
    }
    const reachSets = Array.from({ length: nStates }, (_, i) => reachable(i))
    const isRecurrentFlags = Array.from({ length: nStates }, (_, i) => {
      const rI = reachSets[i]
      if (rI === undefined || !rI.has(i)) {
        return false
      }
      for (const j of rI) {
        if (!reachSets[j]?.has(i)) {
          return false
        }
      }
      return true
    })

    // Exact Q16 integer statistical complexity C_mu, entropy rate h_mu, and total MDL code length
    const stateTotals = statePooled.map(c => c.total)
    const cMuScaled = scaledEmpiricalDataBits(stateTotals, totalWeight)
    const statisticalComplexityBits =
      totalWeight > 0n ? makeRatio(cMuScaled, totalWeight * LOG2_SCALE) : ZERO_RATIO

    let totalConditionalDataScaled = 0n
    let totalParamPenaltyScaled = 0n
    const finalStates: DiscreteCausalState[] = []

    for (let i = 0; i < nStates; i += 1) {
      const members = groups[i] ?? []
      const counts = statePooled[i] ?? createEmptyBigIntActionCounts()
      const morphs = countsToExactMorphRecord(counts, actions, observations)
      const empWeight = totalWeight > 0n ? makeRatio(counts.total, totalWeight) : ZERO_RATIO

      for (const act of actions) {
        const nAct = actionBigIntTotal(counts, act)
        if (nAct === 0n) {
          continue
        }
        const row = counts.byAction.get(act)
        const actVec: bigint[] = []
        let activeObs = 0n
        for (const obs of observations) {
          const c = row?.get(obs) ?? 0n
          if (c > 0n) {
            activeObs += 1n
            actVec.push(c)
          }
        }
        totalConditionalDataScaled += scaledEmpiricalDataBits(actVec, nAct)
        if (activeObs > 1n) {
          totalParamPenaltyScaled += ((activeObs - 1n) * scaledIntLog2(nAct)) >> 1n
        }
      }

      const transitions: Record<string, string> = {}
      const tMap = rawTrans[i]
      if (tMap !== undefined) {
        for (const [tok, dstIdx] of tMap.entries()) {
          const prettyKey = tok.startsWith(`${defaultAction}${ACTION_OBS_SEP}`)
            ? tok.slice(defaultAction.length + ACTION_OBS_SEP.length)
            : tok.replace(ACTION_OBS_SEP, ':')
          transitions[prettyKey] = `S${dstIdx}`
        }
      }

      const readableHistories = members.map(h =>
        splitHistoryKey(h)
          .map(tok =>
            tok.startsWith(`${defaultAction}${ACTION_OBS_SEP}`)
              ? tok.slice(defaultAction.length + ACTION_OBS_SEP.length)
              : tok.replace(ACTION_OBS_SEP, ':'),
          )
          .join(' '),
      )

      finalStates.push({
        id: `S${i}`,
        histories: readableHistories,
        actionMorphs: morphs,
        transitions,
        isRecurrent: isRecurrentFlags[i] ?? false,
        empiricalCount: counts.total,
        empiricalWeight: empWeight,
      })
    }

    const entropyRateBits =
      totalWeight > 0n ? makeRatio(totalConditionalDataScaled, totalWeight * LOG2_SCALE) : ZERO_RATIO
    const mdlTotalDescriptionBits = makeRatio(
      totalConditionalDataScaled + totalParamPenaltyScaled,
      LOG2_SCALE,
    )

    const stateById = new Map<string, DiscreteCausalState>()
    for (const s of finalStates) {
      stateById.set(s.id, s)
    }

    const classifyHistory = (events: readonly StreamEvent[]): string | null => {
      const toks = events.map(e => formatEventToken(e.action ?? defaultAction, normalizeObsToken(e.observation)))
      const trimmed = toks.slice(maxInt(0, toks.length - maxPopulatedLen))
      const direct = activeHistoryToGroup.get(historyKey(trimmed))
      if (direct !== undefined) {
        return `S${direct}`
      }
      for (let len = trimmed.length - 1; len >= 1; len -= 1) {
        const sub = historyKey(trimmed.slice(trimmed.length - len))
        const counts = suffixCounts.get(sub)
        if (counts === undefined) {
          continue
        }
        let bestIdx = -1
        let bestL1: ExactRatio | null = null
        for (let i = 0; i < groups.length; i += 1) {
          const cmp = compareMorphsExact(
            counts,
            statePooled[i] ?? createEmptyBigIntActionCounts(),
            actions,
            observations,
            mdlPenaltyScale,
          )
          if (cmp.comparedActions > 0n && (bestL1 === null || ratioLt(cmp.maxL1, bestL1))) {
            bestL1 = cmp.maxL1
            bestIdx = i
          }
        }
        if (bestIdx >= 0) {
          return `S${bestIdx}`
        }
      }
      return null
    }

    const predictDistribution = (
      stateId: string,
      action = defaultAction,
    ): Readonly<Record<string, ExactRatio>> => {
      const st = stateById.get(stateId)
      if (st === undefined) {
        return {}
      }
      return st.actionMorphs[action] ?? {}
    }

    const recurrentStateCount = BigInt(finalStates.filter(s => s.isRecurrent).length)

    return {
      states: finalStates,
      recurrentStateCount,
      totalStateCount: BigInt(finalStates.length),
      actionAlphabet: actions,
      observationAlphabet: observations,
      isDeterministic,
      statisticalComplexityBits,
      entropyRateBits,
      mdlTotalDescriptionBits,
      maxHistoryLength: maxPopulatedLen,
      classifyHistory,
      predictDistribution,
    }
  }
}

export function reconstructCausalStates(
  stream: readonly StreamEvent[] | readonly (readonly StreamEvent[])[],
  options: DiscreteCssrOptions,
): DiscreteCausalStateMachine {
  return new DiscreteMdlCausalReconstructor().reconstruct(stream, options)
}

// ============================================================================
// 3. Coinductive Bisimulation Reducer (Delegating to StateQuotient)
// ============================================================================

export interface DiscreteLtsInput<S, A> {
  readonly states: readonly S[]
  readonly keyOf: (state: S) => string
  readonly actions: readonly A[]
  readonly actionKey: (action: A) => string
  readonly transition: (state: S, action: A) => S | null
  readonly edgeCost?: (state: S, action: A) => DiscreteCost
  readonly observationOf?: (state: S) => string
  readonly isGoal?: (state: S) => boolean
  readonly goalPredicates?: readonly ((state: S) => boolean)[]
}

export interface DiscreteBisimulationBlock<S> {
  readonly id: string
  readonly members: readonly S[]
  readonly memberKeys: readonly string[]
  readonly observation: string
  readonly goalSignature: string
}

export interface DiscreteQuotientTransition<A> {
  readonly fromBlock: string
  readonly action: A
  readonly toBlock: string
  readonly cost: DiscreteCost
}

export interface DiscreteHomomorphismCheck {
  readonly commutingDiagramValid: boolean
  readonly goalPreservationValid: boolean
  readonly edgeCostPreservationValid: boolean
  readonly violations: readonly string[]
}

export interface DiscreteGoalDistanceCheck {
  readonly allPreserved: boolean
  readonly checkedStartStates: bigint
  readonly mismatches: readonly string[]
}

export interface CoinductiveBisimulationResult<S, A> {
  readonly quotient: StateQuotient<S>
  readonly convergenceReport: BisimulationConvergenceReport
  readonly blocks: readonly DiscreteBisimulationBlock<S>[]
  readonly stateToBlock: ReadonlyMap<string, string>
  readonly quotientTransitions: readonly DiscreteQuotientTransition<A>[]
  readonly originalStateCount: bigint
  readonly quotientStateCount: bigint
  readonly compressionRatio: ExactRatio
  verifyHomomorphism(lts: DiscreteLtsInput<S, A>): DiscreteHomomorphismCheck
  verifyGoalDistancePreservation(
    lts: DiscreteLtsInput<S, A>,
    goalIndex?: number,
  ): DiscreteGoalDistanceCheck
}

type AugmentedAction<A> =
  | { readonly kind: 'real'; readonly action: A }
  | { readonly kind: 'signature' }

/**
 * Thin canonical wrapper delegating exact coinductive Hopcroft / Paige-Tarjan
 * bisimulation minimization to StateQuotient.convergeToMinimalBisimulation
 * from ../base/minimal-kernel, cleanly handling paired 2-cycles, DiscreteCost
 * edge weights, observation labels, and multi-goal signatures.
 */
export class CoinductiveBisimulationReducer {
  reduce<S, A>(lts: DiscreteLtsInput<S, A>): CoinductiveBisimulationResult<S, A> {
    const byKey = new Map<string, S>()
    for (const s of lts.states) {
      const k = lts.keyOf(s)
      if (!byKey.has(k)) {
        byKey.set(k, s)
      }
    }
    const sortedKeys = [...byKey.keys()].sort()
    const uniqueStates: S[] = []
    for (const k of sortedKeys) {
      const s = byKey.get(k)
      if (s !== undefined) {
        uniqueStates.push(s)
      }
    }

    const goalPreds: readonly ((state: S) => boolean)[] =
      lts.goalPredicates !== undefined && lts.goalPredicates.length > 0
        ? lts.goalPredicates
        : lts.isGoal !== undefined
          ? [lts.isGoal]
          : [() => false]

    const goalSigOf = (s: S): string => goalPreds.map(pred => (pred(s) ? '1' : '0')).join('')
    const obsOf = (s: S): string => (lts.observationOf !== undefined ? lts.observationOf(s) : '')
    const fullLabelOf = (s: S): string => `${goalSigOf(s)}|${obsOf(s)}`

    // Assign each distinct (multiGoalSignature, observation) a deterministic DiscreteCost tag
    const labelToOrdinal = new Map<string, bigint>()
    for (const s of uniqueStates) {
      const lbl = fullLabelOf(s)
      if (!labelToOrdinal.has(lbl)) {
        labelToOrdinal.set(lbl, BigInt(labelToOrdinal.size))
      }
    }

    const augActions: AugmentedAction<A>[] = [
      ...lts.actions.map(action => ({ kind: 'real' as const, action })),
      { kind: 'signature' as const },
    ]
    const augTransition = (state: S, act: AugmentedAction<A>): S | null =>
      act.kind === 'signature' ? state : lts.transition(state, act.action)
    const augEdgeCost = (state: S, act: AugmentedAction<A>): DiscreteCost => {
      if (act.kind === 'signature') {
        return finiteCost(labelToOrdinal.get(fullLabelOf(state)) ?? 0n)
      }
      return lts.edgeCost !== undefined ? lts.edgeCost(state, act.action) : finiteCost(1n)
    }
    const primaryGoal = (state: S): boolean => goalPreds[0]?.(state) ?? false

    // Canonical delegation to StateQuotient.convergeToMinimalBisimulation
    const quotient = StateQuotient.trivial<S>(uniqueStates, lts.keyOf)
    const convergenceReport = quotient.convergeToMinimalBisimulation(
      augActions,
      augTransition,
      primaryGoal,
      augEdgeCost,
    )

    const classIds = quotient.classIds()
    const blocks: DiscreteBisimulationBlock<S>[] = []
    const stateToBlock = new Map<string, string>()

    for (const cid of classIds) {
      const members = quotient.classMembers(cid)
      const memberKeys = members.map(s => lts.keyOf(s)).sort()
      const rep = members[0]
      for (const mk of memberKeys) {
        stateToBlock.set(mk, cid)
      }
      blocks.push({
        id: cid,
        members,
        memberKeys,
        observation: rep !== undefined ? obsOf(rep) : '',
        goalSignature: rep !== undefined ? goalSigOf(rep) : '',
      })
    }

    const quotientTransitions: DiscreteQuotientTransition<A>[] = []
    for (const blk of blocks) {
      const rep = blk.members[0]
      if (rep === undefined) {
        continue
      }
      for (const act of lts.actions) {
        const nxt = lts.transition(rep, act)
        if (nxt === null) {
          continue
        }
        const dstBlock = quotient.classOf(nxt)
        const cost = lts.edgeCost !== undefined ? lts.edgeCost(rep, act) : finiteCost(1n)
        quotientTransitions.push({
          fromBlock: blk.id,
          action: act,
          toBlock: dstBlock,
          cost,
        })
      }
    }

    const blockById = new Map<string, DiscreteBisimulationBlock<S>>()
    for (const b of blocks) {
      blockById.set(b.id, b)
    }

    const qEdgeLookup = new Map<string, DiscreteQuotientTransition<A>>()
    for (const qt of quotientTransitions) {
      qEdgeLookup.set(`${qt.fromBlock}\u001f${lts.actionKey(qt.action)}`, qt)
    }

    const verifyHomomorphism = (target: DiscreteLtsInput<S, A>): DiscreteHomomorphismCheck => {
      const violations: string[] = []
      let commuteOk = true
      let goalOk = true
      let costOk = true
      const targetPreds: readonly ((state: S) => boolean)[] =
        target.goalPredicates !== undefined && target.goalPredicates.length > 0
          ? target.goalPredicates
          : target.isGoal !== undefined
            ? [target.isGoal]
            : [() => false]

      for (const s of target.states) {
        const sk = target.keyOf(s)
        const blkId = stateToBlock.get(sk)
        if (blkId === undefined) {
          violations.push(`Missing quotient block for concrete state ${sk}`)
          commuteOk = false
          continue
        }
        const blk = blockById.get(blkId)
        const gSig = targetPreds.map(p => (p(s) ? '1' : '0')).join('')
        const oSig = target.observationOf !== undefined ? target.observationOf(s) : ''
        if (blk === undefined || blk.goalSignature !== gSig || blk.observation !== oSig) {
          violations.push(`Goal/observation mismatch at state ${sk} vs block ${blkId}`)
          goalOk = false
        }

        for (const act of target.actions) {
          const ak = target.actionKey(act)
          const qEdge = qEdgeLookup.get(`${blkId}\u001f${ak}`)
          const nxt = target.transition(s, act)
          if (nxt === null) {
            if (qEdge !== undefined) {
              violations.push(`Missing concrete transition at ${sk} on ${ak} expected by ${blkId}`)
              commuteOk = false
            }
            continue
          }
          const nxtBlk = stateToBlock.get(target.keyOf(nxt))
          if (qEdge === undefined || nxtBlk !== qEdge.toBlock) {
            violations.push(
              `Transition mismatch at ${sk} (${blkId}) on ${ak}: got ${nxtBlk ?? 'UNKNOWN'}, expected ${qEdge?.toBlock ?? 'NONE'}`,
            )
            commuteOk = false
            continue
          }
          const cCost = target.edgeCost !== undefined ? target.edgeCost(s, act) : finiteCost(1n)
          if (!costEq(cCost, qEdge.cost)) {
            violations.push(
              `Edge cost mismatch at ${sk} on ${ak}: concrete=${costFormat(cCost)}, quotient=${costFormat(qEdge.cost)}`,
            )
            costOk = false
          }
        }
      }

      return {
        commutingDiagramValid: commuteOk,
        goalPreservationValid: goalOk,
        edgeCostPreservationValid: costOk,
        violations,
      }
    }

    const shortestGoalCost = (
      startKey: string,
      adj: ReadonlyMap<string, readonly { readonly to: string; readonly cost: DiscreteCost }[]>,
      goals: ReadonlySet<string>,
    ): DiscreteCost => {
      if (goals.has(startKey)) {
        return ZERO_COST
      }
      const dist = new Map<string, DiscreteCost>([[startKey, ZERO_COST]])
      const closed = new Set<string>()
      const heap = new BinaryMinHeap<{ readonly key: string; readonly cost: DiscreteCost }>((a, b) => {
        const c = costCmp(a.cost, b.cost)
        return c !== 0 ? c : a.key < b.key ? -1 : a.key > b.key ? 1 : 0
      })
      heap.push({ key: startKey, cost: ZERO_COST })

      while (!heap.isEmpty()) {
        const cur = heap.pop()
        if (cur === undefined) {
          break
        }
        if (closed.has(cur.key)) {
          continue
        }
        if (goals.has(cur.key)) {
          return cur.cost
        }
        closed.add(cur.key)
        for (const e of adj.get(cur.key) ?? []) {
          if (closed.has(e.to) || !isFiniteCost(e.cost)) {
            continue
          }
          const cand = costAdd(cur.cost, e.cost)
          const prev = dist.get(e.to)
          if (prev === undefined || costLt(cand, prev)) {
            dist.set(e.to, cand)
            heap.push({ key: e.to, cost: cand })
          }
        }
      }
      return INF_COST
    }

    const verifyGoalDistancePreservation = (
      target: DiscreteLtsInput<S, A>,
      goalIndex = 0,
    ): DiscreteGoalDistanceCheck => {
      const targetPreds: readonly ((state: S) => boolean)[] =
        target.goalPredicates !== undefined && target.goalPredicates.length > 0
          ? target.goalPredicates
          : target.isGoal !== undefined
            ? [target.isGoal]
            : [() => false]
      const pred = targetPreds[goalIndex] ?? (() => false)

      const concreteAdj = new Map<string, { readonly to: string; readonly cost: DiscreteCost }[]>()
      const concreteGoals = new Set<string>()
      for (const s of target.states) {
        const sk = target.keyOf(s)
        if (pred(s)) {
          concreteGoals.add(sk)
        }
        const edges: { readonly to: string; readonly cost: DiscreteCost }[] = []
        for (const act of target.actions) {
          const nxt = target.transition(s, act)
          if (nxt !== null) {
            edges.push({
              to: target.keyOf(nxt),
              cost: target.edgeCost !== undefined ? target.edgeCost(s, act) : finiteCost(1n),
            })
          }
        }
        concreteAdj.set(sk, edges)
      }

      const quotientAdj = new Map<string, { readonly to: string; readonly cost: DiscreteCost }[]>()
      for (const qt of quotientTransitions) {
        let list = quotientAdj.get(qt.fromBlock)
        if (list === undefined) {
          list = []
          quotientAdj.set(qt.fromBlock, list)
        }
        list.push({ to: qt.toBlock, cost: qt.cost })
      }
      const quotientGoals = new Set<string>()
      for (const blk of blocks) {
        if (blk.goalSignature[goalIndex] === '1') {
          quotientGoals.add(blk.id)
        }
      }

      const mismatches: string[] = []
      for (const s of target.states) {
        const sk = target.keyOf(s)
        const blkId = stateToBlock.get(sk)
        if (blkId === undefined) {
          mismatches.push(`Missing block for start state ${sk}`)
          continue
        }
        const dConcrete = shortestGoalCost(sk, concreteAdj, concreteGoals)
        const dQuotient = shortestGoalCost(blkId, quotientAdj, quotientGoals)
        if (!costEq(dConcrete, dQuotient)) {
          mismatches.push(
            `Goal[${goalIndex}] distance mismatch from ${sk} (${blkId}): concrete=${costFormat(dConcrete)}, quotient=${costFormat(dQuotient)}`,
          )
        }
      }

      return {
        allPreserved: mismatches.length === 0,
        checkedStartStates: BigInt(target.states.length),
        mismatches,
      }
    }

    const origCount = BigInt(uniqueStates.length)
    const quotCount = BigInt(blocks.length)
    const compressionRatio = quotCount > 0n ? makeRatio(origCount, quotCount) : ONE_RATIO

    return {
      quotient,
      convergenceReport,
      blocks,
      stateToBlock,
      quotientTransitions,
      originalStateCount: origCount,
      quotientStateCount: quotCount,
      compressionRatio,
      verifyHomomorphism,
      verifyGoalDistancePreservation,
    }
  }
}

export function reduceBisimulation<S, A>(
  lts: DiscreteLtsInput<S, A>,
): CoinductiveBisimulationResult<S, A> {
  return new CoinductiveBisimulationReducer().reduce(lts)
}

export {
  ratioFormat,
  ratioGe,
  ratioEq,
  ratioMul,
}
