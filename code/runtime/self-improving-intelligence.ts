/**
 * Unified Recursive Self-Improving Intelligence Runtime (Link Theory)
 *
 * Pure-discrete, 100% deterministic, model- and system-agnostic runtime orchestrating
 * Link Theory's three-tier verified problem-solving loop behind a single unified
 * exact-integer budget ledger and deterministic FIFO operation serialization:
 *
 * - Tier 0 (Cached Verified Skills & Parameterized Templates):
 *   Executes previously verified concrete plans, branching `if_obs`/`while_fuel` skills,
 *   and anti-unified parameterized templates locally via `ProposerFirewallAgent.trySolveFromCache`
 *   at `0` oracle calls and `0` tokens, evicting stale skills on live world shifts.
 * - Tier 1 (Optional Exact Local Universal Solver):
 *   When Tier 0 misses and `localUniversalSolverBudget` is enabled, runs Link's
 *   domain-agnostic exact Dijkstra solver (`solveUniversalProblem`) over a safety-filtered,
 *   step-metered problem, charging every search and verification step into the single
 *   unified budget ledger (`chargeExternalLocalSteps`) at `0` oracle calls.
 * - Tier 2 (Sealed Untrusted-Proposer Firewall):
 *   Queries any `AsyncUntrustedModelProposer` (wrapped fail-closed against throws and
 *   malformed envelopes) within exact `bigint` joint oracle-call / token / local-step /
 *   weighted-cost budgets, blocking unsafe actions before execution, rejecting
 *   hallucinations, gating promotions through optional monotone holdout suites, and
 *   automatically anti-unifying recurring traces into reusable parameterized templates
 *   persisted via SHA-256 `SkillStorePersistence`.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 * zero external npm packages, zero file deletion calls.
 */

import {
  type BranchSkillExpr,
} from '../base/branching-parameterized-skills'
import {
  type UniversalDiscreteProblem,
  type UniversalSolverBudget,
  solveUniversalProblem,
} from '../base/universal-solver'
import {
  type ActiveObservationPredicate,
  type AliasContradictionWitness,
  type AliasRefinementResult,
  type AntiUnificationPromotionReport,
  type AsyncUntrustedModelProposer,
  type BudgetExhaustionReason,
  type ContentAddressedSkillStore,
  type FirewallSolveStatus,
  type FirewallTaskRequest,
  type HoldoutTaskSpec,
  type JointBudgetUsage,
  type JointCostWeights,
  type JointOracleBudget,
  type MonotoneSuiteLiftReport,
  type ProposerQuery,
  type ProposerResponse,
  type RejectedProposalRecord,
  type SerializedSkillStoreEnvelope,
  type StoredVerifiedSkill,
  type UntrustedModelProposer,
  type VerifiedTaskEnvironment,
  ProposerFirewallAgent,
  loadVerifiedSkillStore,
  verifySafeActionPlan,
  verifySafeBranchSkill,
} from '../base/untrusted-proposer-firewall'
import {
  type SkillStorePersistence,
  type SkillStorePersistenceLoadFailureReason,
} from './skill-persistence'
import {
  type SandboxCommitBridge,
  type SandboxCommitResult,
} from './system-adapters'

/* ============================================================================
 * 1. Canonical Default Weights & Finite Budgets
 * ========================================================================== */

export const DEFAULT_JOINT_COST_WEIGHTS: JointCostWeights = Object.freeze({
  oracleCallWeight: 500n,
  tokenWeight: 1n,
  localStepWeight: 1n,
})

export const DEFAULT_JOINT_ORACLE_BUDGET: JointOracleBudget = Object.freeze({
  maxOracleCalls: 100n,
  maxOracleTokens: 200000n,
  maxLocalSteps: 50000n,
  maxDescriptionBits: 4096n,
  maxTotalWeightedCost: 500000n,
})

const DEFAULT_MINIMUM_TRACES_FOR_ANTI_UNIFICATION = 2
const DEFAULT_MAXIMUM_CALL_DEPTH = 8n
const DEFAULT_MAXIMUM_ORACLE_ROUNDS = 1n

/* ============================================================================
 * 2. Configuration, Request & Result Contracts
 * ========================================================================== */

export interface SelfImprovingIntelligenceConfiguration<State, RawObservation, Action> {
  readonly proposer: AsyncUntrustedModelProposer<string, Action>
  readonly budget?: JointOracleBudget
  readonly weights?: JointCostWeights
  readonly persistence?: SkillStorePersistence<Action>
  readonly autoSave?: boolean
  readonly initialStore?: ContentAddressedSkillStore<string, Action>
  readonly holdoutSuite?: readonly HoldoutTaskSpec<State, RawObservation, Action>[]
  readonly encodeAction?: (action: Action) => string
  readonly minimumTracesForAntiUnification?: number
  readonly maximumCallDepth?: bigint
  readonly localUniversalSolverBudget?: UniversalSolverBudget
  readonly enableLocalUniversalSolver?: boolean
  readonly defaultMaximumOracleRounds?: bigint
}

export interface SelfImprovingTaskRequest<State, RawObservation, Action> {
  readonly taskId: string
  readonly familyId: string
  readonly environment: VerifiedTaskEnvironment<State, RawObservation, Action>
  readonly candidateParameterArguments?: readonly (readonly Action[])[]
  readonly holdoutSuite?: readonly HoldoutTaskSpec<State, RawObservation, Action>[]
  readonly allowLocalUniversalSolver?: boolean
  readonly maximumOracleRounds?: bigint
}

export type SelfImprovingInitializationStatus =
  | 'initialized_empty'
  | 'initialized_from_persistence'
  | 'initialized_from_initial_store'
  | 'persistence_load_failed'

export interface SelfImprovingInitializationResult {
  readonly initialized: boolean
  readonly status: SelfImprovingInitializationStatus
  readonly loadedFromPersistence: boolean
  readonly loadedSkillCount: number
  readonly loadedPredicateCount: number
  readonly contentSha256?: string
  readonly errorReason?: SkillStorePersistenceLoadFailureReason
  readonly errorDetail?: string
}

export type SelfImprovingSolveTier = 'cache' | 'local_solver' | 'proposer' | 'none'

export type SelfImprovingSolveStatus =
  | FirewallSolveStatus
  | 'solved_local_solver'
  | 'persistence_load_failed'

export interface SelfImprovingSolveResult<State, Action> {
  readonly solved: boolean
  readonly status: SelfImprovingSolveStatus
  readonly solvedBy: SelfImprovingSolveTier
  readonly taskId: string
  readonly familyId: string
  readonly actionsExecuted: readonly Action[]
  readonly finalState: State
  readonly totalCost: bigint
  readonly usedSkillId?: string
  readonly promotedSkillId?: string
  readonly antiUnifiedTemplate?: AntiUnificationPromotionReport<Action>
  readonly staleSkillEvicted: boolean
  readonly evictedSkillIds: readonly string[]
  readonly oracleCallsThisTask: bigint
  readonly tokensUsedThisTask: bigint
  readonly localStepsThisTask: bigint
  readonly localSolverExpansionsThisTask: bigint
  readonly unsafeActionsBlocked: bigint
  readonly rejectedProposals: readonly RejectedProposalRecord[]
  readonly holdoutLift?: MonotoneSuiteLiftReport
  readonly budgetUsage: JointBudgetUsage
  readonly persistenceSaved: boolean
  readonly persistedSha256?: string
  readonly persistenceWarning?: string
  readonly errorDetail?: string
}

export interface SelfImprovingSolveAndCommitResult<State, Action> {
  readonly solveResult: SelfImprovingSolveResult<State, Action>
  readonly commitResult?: SandboxCommitResult<State, Action>
  readonly committed: boolean
}

export interface SelfImprovingBatchOptions {
  readonly stopOnBudgetExhausted?: boolean
}

export interface SelfImprovingBatchResult<State, Action> {
  readonly results: readonly SelfImprovingSolveResult<State, Action>[]
  readonly totalTasks: number
  readonly solvedCount: number
  readonly cacheHits: number
  readonly localSolverHits: number
  readonly proposerHits: number
  readonly totalOracleCalls: bigint
  readonly totalTokensUsed: bigint
  readonly budgetExhausted: boolean
}

export type SelfImprovingAliasRefinementStatus =
  | AliasRefinementResult['status']
  | 'persistence_load_failed'

export interface SelfImprovingAliasRefinementResult {
  readonly refined: boolean
  readonly status: SelfImprovingAliasRefinementStatus
  readonly acceptedPredicate?: ActiveObservationPredicate
  readonly evictedObservationSkillIds: readonly string[]
  readonly rejectedCandidateIds: readonly string[]
  readonly oracleCallsUsed: bigint
  readonly tokensUsed: bigint
  readonly persistenceSaved: boolean
  readonly persistedSha256?: string
  readonly persistenceWarning?: string
  readonly errorDetail?: string
}

export interface SelfImprovingMetrics {
  readonly totalTasksAttempted: bigint
  readonly totalTasksSolved: bigint
  readonly solvedByCache: bigint
  readonly solvedByLocalSolver: bigint
  readonly solvedByProposer: bigint
  readonly oracleCallsUsed: bigint
  readonly oracleTokensUsed: bigint
  readonly localStepsUsed: bigint
  readonly totalWeightedCost: bigint
  readonly oracleCallsSaved: bigint
  readonly skillsCount: bigint
  readonly parameterizedTemplatesCount: bigint
  readonly branchingSkillsCount: bigint
  readonly activePredicatesCount: bigint
  readonly unsafeActionsBlocked: bigint
  readonly staleSkillsEvicted: bigint
  readonly aliasPredicatesLearned: bigint
}

export interface StoreIntegrityVerificationResult {
  readonly valid: boolean
  readonly contentSha256: string
  readonly skillCount: number
  readonly predicateCount: number
  readonly detail: string
}

/* ============================================================================
 * 3. Validation & Internal Helper Functions
 * ========================================================================== */

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) {
    return false
  }
  const prototypeValue: unknown = Object.getPrototypeOf(value)
  return prototypeValue === Object.prototype || prototypeValue === null
}

function isDenseArray(value: unknown): value is readonly unknown[] {
  if (!Array.isArray(value)) {
    return false
  }
  for (let index = 0; index < value.length; index += 1) {
    if (!Object.prototype.hasOwnProperty.call(value, index)) {
      return false
    }
  }
  return true
}

function assertNonEmptyString(value: unknown, label: string): asserts value is string {
  if (typeof value !== 'string' || value.trim().length === 0) {
    throw new RangeError(`${label} must be a non-empty string`)
  }
}

function assertPositiveBigInt(value: unknown, label: string): asserts value is bigint {
  if (typeof value !== 'bigint' || value < 1n) {
    throw new RangeError(`${label} must be a bigint >= 1n`)
  }
}

function assertNonNegativeBigInt(value: unknown, label: string): asserts value is bigint {
  if (typeof value !== 'bigint' || value < 0n) {
    throw new RangeError(`${label} must be a non-negative bigint`)
  }
}

function isBudgetExhaustionStatus(status: SelfImprovingSolveStatus): status is BudgetExhaustionReason {
  return (
    status === 'oracle_budget_exhausted' ||
    status === 'token_budget_exhausted' ||
    status === 'weighted_budget_exhausted' ||
    status === 'step_budget_exhausted'
  )
}

function createFailClosedAsyncProposer<Action>(
  rawProposer: AsyncUntrustedModelProposer<string, Action>,
): AsyncUntrustedModelProposer<string, Action> {
  const proposerName = rawProposer.name
  return {
    name: proposerName,
    async propose(query: ProposerQuery<string, Action>): Promise<ProposerResponse<string, Action>> {
      try {
        const response: unknown = await rawProposer.propose(query)
        if (
          !isPlainRecord(response) ||
          !isDenseArray(response.candidates) ||
          typeof response.tokensUsed !== 'bigint' ||
          response.tokensUsed < 0n
        ) {
          return { candidates: [], tokensUsed: 0n }
        }
        const validCandidates: ProposerResponse<string, Action>['candidates'][number][] = []
        for (let index = 0; index < response.candidates.length; index += 1) {
          const candidate = response.candidates[index]
          if (
            isPlainRecord(candidate) &&
            typeof candidate.reportedTokens === 'bigint' &&
            candidate.reportedTokens >= 0n
          ) {
            validCandidates.push(
              candidate as unknown as ProposerResponse<string, Action>['candidates'][number],
            )
          }
        }
        return {
          candidates: validCandidates,
          tokensUsed: response.tokensUsed,
        }
      } catch {
        return { candidates: [], tokensUsed: 0n }
      }
    },
  }
}

interface MeteredSafetyFilteredProblem<State, Action> {
  readonly problem: UniversalDiscreteProblem<State, Action>
  readonly getStepsEvaluated: () => bigint
  readonly wasStepCapHit: () => boolean
}

function buildMeteredSafetyFilteredProblem<State, RawObservation, Action>(
  environment: VerifiedTaskEnvironment<State, RawObservation, Action>,
  maximumSteps: bigint,
): MeteredSafetyFilteredProblem<State, Action> {
  const baseProblem = environment.problem
  let stepsEvaluated = 0n
  let stepCapHit = false

  const problem: UniversalDiscreteProblem<State, Action> = {
    initialState: baseProblem.initialState,
    encodeState: baseProblem.encodeState,
    ...(baseProblem.encodeAction !== undefined ? { encodeAction: baseProblem.encodeAction } : {}),
    actionsFor: (state: State): readonly Action[] => {
      if (stepsEvaluated >= maximumSteps) {
        stepCapHit = true
        return []
      }
      const rawActions = baseProblem.actionsFor(state)
      const safeActions: Action[] = []
      for (let index = 0; index < rawActions.length; index += 1) {
        const candidateAction = rawActions[index]!
        if (environment.isActionSafe(state, candidateAction)) {
          safeActions.push(candidateAction)
        }
      }
      return safeActions
    },
    step: (state: State, action: Action) => {
      if (!environment.isActionSafe(state, action)) {
        return undefined
      }
      if (stepsEvaluated >= maximumSteps) {
        stepCapHit = true
        return undefined
      }
      stepsEvaluated += 1n
      return baseProblem.step(state, action)
    },
    ...(baseProblem.isViable !== undefined ? { isViable: baseProblem.isViable } : {}),
    isGoal: baseProblem.isGoal,
  }

  return {
    problem,
    getStepsEvaluated: () => stepsEvaluated,
    wasStepCapHit: () => stepCapHit,
  }
}

function appendUniqueStrings(target: string[], additions: readonly string[]): void {
  for (let index = 0; index < additions.length; index += 1) {
    const item = additions[index]!
    if (!target.includes(item)) {
      target.push(item)
    }
  }
}

/* ============================================================================
 * 4. Unified Recursive Self-Improving Intelligence Engine
 * ========================================================================== */

/**
 * Unified, model- and system-agnostic recursive self-improving intelligence runtime.
 *
 * Combines Tier 0 verified skill reuse, Tier 1 optional exact local Dijkstra solving,
 * Tier 2 untrusted-proposer firewalling with automatic anti-unification, alias predicate
 * refinement, fail-closed SHA-256 persistence, FIFO operation serialization, and
 * sandbox-then-commit live execution over ONE unified exact-integer budget ledger.
 */
export class SelfImprovingIntelligence<State, RawObservation, Action> {
  private readonly failClosedProposer: AsyncUntrustedModelProposer<string, Action>
  private readonly budget: JointOracleBudget
  private readonly weights: JointCostWeights
  private readonly persistence?: SkillStorePersistence<Action>
  private readonly autoSave: boolean
  private readonly initialStore?: ContentAddressedSkillStore<string, Action>
  private readonly holdoutSuite?: readonly HoldoutTaskSpec<State, RawObservation, Action>[]
  private readonly encodeAction?: (action: Action) => string
  private readonly minimumTracesForAntiUnification: number
  private readonly maximumCallDepth: bigint
  private readonly localUniversalSolverBudget?: UniversalSolverBudget
  private readonly localUniversalSolverEnabled: boolean
  private readonly defaultMaximumOracleRounds: bigint

  private agent: ProposerFirewallAgent<State, RawObservation, Action>
  private initializationResult?: SelfImprovingInitializationResult
  private initializationPromise?: Promise<SelfImprovingInitializationResult>
  private operationChain: Promise<void> = Promise.resolve()

  private totalTasksAttempted: bigint = 0n
  private totalTasksSolved: bigint = 0n
  private solvedByCache: bigint = 0n
  private solvedByLocalSolver: bigint = 0n
  private solvedByProposer: bigint = 0n
  private directProbeCacheHits: bigint = 0n
  private unsafeActionsBlockedCount: bigint = 0n
  private aliasPredicatesLearned: bigint = 0n

  public constructor(
    configuration: SelfImprovingIntelligenceConfiguration<State, RawObservation, Action>,
  ) {
    if (!isPlainRecord(configuration)) {
      throw new RangeError('SelfImprovingIntelligence configuration must be a plain object')
    }
    if (
      !configuration.proposer ||
      typeof configuration.proposer.propose !== 'function' ||
      typeof configuration.proposer.name !== 'string'
    ) {
      throw new RangeError(
        'configuration.proposer must implement AsyncUntrustedModelProposer',
      )
    }
    if (configuration.persistence !== undefined) {
      if (
        typeof configuration.persistence !== 'object' ||
        configuration.persistence === null ||
        typeof configuration.persistence.load !== 'function' ||
        typeof configuration.persistence.save !== 'function'
      ) {
        throw new RangeError(
          'configuration.persistence must implement load() and save() functions',
        )
      }
    }
    if (configuration.budget !== undefined && !isPlainRecord(configuration.budget)) {
      throw new RangeError('configuration.budget must be a plain object when provided')
    }
    if (configuration.weights !== undefined && !isPlainRecord(configuration.weights)) {
      throw new RangeError('configuration.weights must be a plain object when provided')
    }
    if (configuration.holdoutSuite !== undefined && !Array.isArray(configuration.holdoutSuite)) {
      throw new RangeError('configuration.holdoutSuite must be an array when provided')
    }

    // Freeze defensive snapshots of all mutable configuration objects against post-construction TOCTOU.
    const rawBudget = configuration.budget ?? DEFAULT_JOINT_ORACLE_BUDGET
    this.budget = Object.freeze({
      maxOracleCalls: rawBudget.maxOracleCalls,
      maxOracleTokens: rawBudget.maxOracleTokens,
      maxLocalSteps: rawBudget.maxLocalSteps,
      maxDescriptionBits: rawBudget.maxDescriptionBits,
      maxTotalWeightedCost: rawBudget.maxTotalWeightedCost,
    })

    const rawWeights = configuration.weights ?? DEFAULT_JOINT_COST_WEIGHTS
    this.weights = Object.freeze({
      oracleCallWeight: rawWeights.oracleCallWeight,
      tokenWeight: rawWeights.tokenWeight,
      localStepWeight: rawWeights.localStepWeight,
    })

    this.failClosedProposer = createFailClosedAsyncProposer(configuration.proposer)
    this.persistence = configuration.persistence
    this.autoSave = configuration.autoSave ?? configuration.persistence !== undefined
    this.holdoutSuite =
      configuration.holdoutSuite !== undefined
        ? Object.freeze(configuration.holdoutSuite.map((entry) => Object.freeze({ ...entry })))
        : undefined
    this.encodeAction = configuration.encodeAction
    this.minimumTracesForAntiUnification =
      configuration.minimumTracesForAntiUnification ?? DEFAULT_MINIMUM_TRACES_FOR_ANTI_UNIFICATION
    this.maximumCallDepth = configuration.maximumCallDepth ?? DEFAULT_MAXIMUM_CALL_DEPTH
    this.defaultMaximumOracleRounds =
      configuration.defaultMaximumOracleRounds ?? DEFAULT_MAXIMUM_ORACLE_ROUNDS

    assertNonNegativeBigInt(this.maximumCallDepth, 'configuration.maximumCallDepth')
    assertPositiveBigInt(
      this.defaultMaximumOracleRounds,
      'configuration.defaultMaximumOracleRounds',
    )

    if (configuration.localUniversalSolverBudget !== undefined) {
      if (!isPlainRecord(configuration.localUniversalSolverBudget)) {
        throw new RangeError(
          'configuration.localUniversalSolverBudget must be a plain object when provided',
        )
      }
      assertPositiveBigInt(
        configuration.localUniversalSolverBudget.maxExpansions,
        'configuration.localUniversalSolverBudget.maxExpansions',
      )
      assertPositiveBigInt(
        configuration.localUniversalSolverBudget.maxMemoryStates,
        'configuration.localUniversalSolverBudget.maxMemoryStates',
      )
      this.localUniversalSolverBudget = Object.freeze({
        maxExpansions: configuration.localUniversalSolverBudget.maxExpansions,
        maxMemoryStates: configuration.localUniversalSolverBudget.maxMemoryStates,
      })
      this.localUniversalSolverEnabled = configuration.enableLocalUniversalSolver !== false
    } else {
      this.localUniversalSolverEnabled = false
    }

    // Eagerly validate budget, weights, call depth, anti-unification threshold, and initialStore,
    // then snapshot initialStore deeply via exportVerifiedSkillStore() against caller TOCTOU mutation.
    const validatedAgent = this.createFirewallAgent(configuration.initialStore)
    this.initialStore =
      configuration.initialStore !== undefined
        ? validatedAgent.exportVerifiedSkillStore().store
        : undefined

    // When persistence is configured, keep initialStore strictly as a first-boot seed
    // applied only after initialize() confirms persistence.load() returned existed=false.
    this.agent = this.persistence !== undefined ? this.createFirewallAgent(undefined) : validatedAgent
  }

  private createFirewallAgent(
    store?: ContentAddressedSkillStore<string, Action>,
  ): ProposerFirewallAgent<State, RawObservation, Action> {
    return new ProposerFirewallAgent<State, RawObservation, Action>({
      budget: this.budget,
      weights: this.weights,
      maxCallDepth: this.maximumCallDepth,
      ...(store !== undefined ? { initialStore: store } : {}),
      ...(this.holdoutSuite !== undefined ? { holdoutSuite: this.holdoutSuite } : {}),
      ...(this.encodeAction !== undefined ? { encodeAction: this.encodeAction } : {}),
      minTracesForAntiUnification: this.minimumTracesForAntiUnification,
    })
  }

  private enqueueOperation<Result>(operation: () => Promise<Result>): Promise<Result> {
    const previous = this.operationChain
    let releaseCurrent!: () => void
    this.operationChain = new Promise<void>((resolveNext) => {
      releaseCurrent = resolveNext
    })
    return previous.then(async () => {
      try {
        return await operation()
      } finally {
        releaseCurrent()
      }
    })
  }

  private getStoreAccessStatus():
    | { readonly ready: true }
    | { readonly ready: false; readonly failedLoad: boolean; readonly detail: string } {
    if (this.initializationResult !== undefined && !this.initializationResult.initialized) {
      return {
        ready: false,
        failedLoad: true,
        detail:
          this.initializationResult.errorDetail ??
          'Cannot access store after persistence_load_failed',
      }
    }
    if (this.persistence !== undefined && this.initializationResult === undefined) {
      return {
        ready: false,
        failedLoad: false,
        detail: 'Persistence has not been initialized; call initialize() first',
      }
    }
    return { ready: true }
  }

  private stepOrWeightedBudgetReason(): BudgetExhaustionReason {
    const usage = this.agent.getBudgetUsage()
    return usage.localStepsUsed >= this.budget.maxLocalSteps
      ? 'step_budget_exhausted'
      : 'weighted_budget_exhausted'
  }

  /**
   * Idempotently and concurrency-safely initialize the runtime from `persistence` (if configured).
   * Deduplicates concurrent calls via a single cached promise so `persistence.load()` runs
   * at most once. Fails closed on any tamper, schema violation, or I/O error without
   * overwriting disk state and without allowing subsequent `solve()` or `refineAlias()` calls.
   */
  public initialize(): Promise<SelfImprovingInitializationResult> {
    if (this.initializationResult !== undefined) {
      return Promise.resolve(this.initializationResult)
    }
    if (this.initializationPromise !== undefined) {
      return this.initializationPromise
    }

    const pending = this.performInitialization().finally(() => {
      this.initializationPromise = undefined
    })
    this.initializationPromise = pending
    return pending
  }

  private async performInitialization(): Promise<SelfImprovingInitializationResult> {
    if (this.persistence === undefined) {
      const envelope = this.agent.exportVerifiedSkillStore()
      this.initializationResult = Object.freeze({
        initialized: true,
        status:
          this.initialStore !== undefined
            ? 'initialized_from_initial_store'
            : 'initialized_empty',
        loadedFromPersistence: false,
        loadedSkillCount: envelope.store.skills.length,
        loadedPredicateCount: envelope.store.predicates.length,
        contentSha256: envelope.contentSha256,
      })
      return this.initializationResult
    }

    let loadResult
    try {
      loadResult = await this.persistence.load()
    } catch (error) {
      this.initializationResult = Object.freeze({
        initialized: false,
        status: 'persistence_load_failed',
        loadedFromPersistence: false,
        loadedSkillCount: 0,
        loadedPredicateCount: 0,
        errorReason: 'io_error' as SkillStorePersistenceLoadFailureReason,
        errorDetail: `Persistence load threw unexpectedly: ${String(error)}`,
      })
      return this.initializationResult
    }

    if (!loadResult.ok) {
      this.initializationResult = Object.freeze({
        initialized: false,
        status: 'persistence_load_failed',
        loadedFromPersistence: false,
        loadedSkillCount: 0,
        loadedPredicateCount: 0,
        errorReason: loadResult.reason,
        errorDetail: loadResult.detail,
      })
      return this.initializationResult
    }

    if (loadResult.existed) {
      try {
        this.agent = this.createFirewallAgent(loadResult.store)
      } catch (error) {
        this.initializationResult = Object.freeze({
          initialized: false,
          status: 'persistence_load_failed',
          loadedFromPersistence: false,
          loadedSkillCount: 0,
          loadedPredicateCount: 0,
          errorReason: 'invalid_schema' as SkillStorePersistenceLoadFailureReason,
          errorDetail: `Loaded store failed firewall validation: ${String(error)}`,
        })
        return this.initializationResult
      }
      this.initializationResult = Object.freeze({
        initialized: true,
        status: 'initialized_from_persistence',
        loadedFromPersistence: true,
        loadedSkillCount: loadResult.store.skills.length,
        loadedPredicateCount: loadResult.store.predicates.length,
        contentSha256: loadResult.contentSha256,
      })
      return this.initializationResult
    }

    // Persistence did not exist yet: seed cleanly from initialStore if provided.
    if (this.initialStore !== undefined) {
      this.agent = this.createFirewallAgent(this.initialStore)
    }

    const envelope = this.agent.exportVerifiedSkillStore()
    this.initializationResult = Object.freeze({
      initialized: true,
      status:
        this.initialStore !== undefined
          ? 'initialized_from_initial_store'
          : 'initialized_empty',
      loadedFromPersistence: false,
      loadedSkillCount: envelope.store.skills.length,
      loadedPredicateCount: envelope.store.predicates.length,
      contentSha256: envelope.contentSha256,
    })
    return this.initializationResult
  }

  private async persistCurrentStore(): Promise<{
    readonly saved: boolean
    readonly sha256?: string
    readonly warning?: string
  }> {
    if (this.persistence === undefined || !this.autoSave) {
      return { saved: false }
    }
    try {
      const envelope = this.agent.exportVerifiedSkillStore()
      const saveResult = await this.persistence.save(envelope)
      if (saveResult.ok) {
        return {
          saved: true,
          sha256: saveResult.contentSha256,
        }
      }
      return {
        saved: false,
        warning: `${saveResult.reason}: ${saveResult.detail}`,
      }
    } catch (error) {
      return {
        saved: false,
        warning: `io_error: ${String(error)}`,
      }
    }
  }

  private probeCandidateParameterArgumentsMetered(
    request: SelfImprovingTaskRequest<State, RawObservation, Action>,
  ): {
    readonly selectedVector?: readonly Action[]
    readonly directHit?: {
      readonly skillId: string
      readonly actionsExecuted: readonly Action[]
      readonly finalState: State
      readonly totalCost: bigint
    }
    readonly stepsCharged: bigint
    readonly unsafeActionsBlocked: bigint
    readonly budgetFailure?: BudgetExhaustionReason
  } {
    const candidateVectors = request.candidateParameterArguments
    if (candidateVectors === undefined || candidateVectors.length === 0) {
      return { stepsCharged: 0n, unsafeActionsBlocked: 0n }
    }
    if (candidateVectors.length === 1) {
      return {
        selectedVector: candidateVectors[0],
        stepsCharged: 0n,
        unsafeActionsBlocked: 0n,
      }
    }

    const skills = this.agent.getSkills()
    const parameterizedFamilySkills: StoredVerifiedSkill<string, Action>[] = []
    const libraryExpressions: BranchSkillExpr<string, Action>[] = []
    for (let index = 0; index < skills.length; index += 1) {
      const skill = skills[index]!
      libraryExpressions.push(skill.expr)
      if (skill.familyId === request.familyId && skill.parameterCount > 0) {
        parameterizedFamilySkills.push(skill)
      }
    }

    if (parameterizedFamilySkills.length === 0) {
      return {
        selectedVector: candidateVectors[0],
        stepsCharged: 0n,
        unsafeActionsBlocked: 0n,
      }
    }

    const activePredicates = this.agent.getActivePredicates()
    let stepsCharged = 0n
    let unsafeActionsBlocked = 0n

    for (let skillIndex = 0; skillIndex < parameterizedFamilySkills.length; skillIndex += 1) {
      const skill = parameterizedFamilySkills[skillIndex]!
      for (let vectorIndex = 0; vectorIndex < candidateVectors.length; vectorIndex += 1) {
        const vector = candidateVectors[vectorIndex]!
        if (vector.length < skill.parameterCount) {
          continue
        }
        const remainingSteps = this.agent.getRemainingLocalStepsBudget()
        if (remainingSteps === 0n) {
          return {
            stepsCharged,
            unsafeActionsBlocked,
            budgetFailure: this.stepOrWeightedBudgetReason(),
          }
        }
        const trial = verifySafeBranchSkill(request.environment, skill.expr, {
          activePredicates,
          familyId: request.familyId,
          library: libraryExpressions,
          args: vector,
          maxCallDepth: this.maximumCallDepth,
          maxTotalSteps: remainingSteps,
        })
        stepsCharged += trial.stepsExecuted
        const chargeError = this.agent.chargeExternalLocalSteps(trial.stepsExecuted)
        if (trial.unsafeActionBlocked) {
          unsafeActionsBlocked += 1n
        }
        if (chargeError !== undefined) {
          return {
            stepsCharged,
            unsafeActionsBlocked,
            budgetFailure: chargeError,
          }
        }
        if (!trial.unsafeActionBlocked && trial.status === 'step_budget_exhausted') {
          return {
            stepsCharged,
            unsafeActionsBlocked,
            budgetFailure: this.stepOrWeightedBudgetReason(),
          }
        }
        if (trial.valid && !trial.unsafeActionBlocked) {
          return {
            selectedVector: vector,
            directHit: {
              skillId: skill.id,
              actionsExecuted: trial.actionsExecuted,
              finalState: trial.finalState,
              totalCost: trial.totalCost,
            },
            stepsCharged,
            unsafeActionsBlocked,
          }
        }
      }
    }

    return {
      selectedVector: candidateVectors[0],
      stepsCharged,
      unsafeActionsBlocked,
    }
  }

  private async finalizeFailureOutcome(
    request: SelfImprovingTaskRequest<State, RawObservation, Action>,
    status: SelfImprovingSolveStatus,
    localStepsThisTask: bigint,
    localSolverExpansionsThisTask: bigint,
    unsafeActionsBlockedThisTask: bigint,
    evictedSkillIdsThisTask: readonly string[],
    errorDetail?: string,
  ): Promise<SelfImprovingSolveResult<State, Action>> {
    this.totalTasksAttempted += 1n
    this.unsafeActionsBlockedCount += unsafeActionsBlockedThisTask

    let persistenceSaved = false
    let persistedSha256: string | undefined
    let persistenceWarning: string | undefined
    if (evictedSkillIdsThisTask.length > 0 && this.persistence !== undefined && this.autoSave) {
      const saveOutcome = await this.persistCurrentStore()
      persistenceSaved = saveOutcome.saved
      persistedSha256 = saveOutcome.sha256
      persistenceWarning = saveOutcome.warning
    }

    return {
      solved: false,
      status,
      solvedBy: 'none',
      taskId: request.taskId,
      familyId: request.familyId,
      actionsExecuted: [],
      finalState: request.environment.problem.initialState,
      totalCost: 0n,
      staleSkillEvicted: evictedSkillIdsThisTask.length > 0,
      evictedSkillIds: evictedSkillIdsThisTask,
      oracleCallsThisTask: 0n,
      tokensUsedThisTask: 0n,
      localStepsThisTask,
      localSolverExpansionsThisTask,
      unsafeActionsBlocked: unsafeActionsBlockedThisTask,
      rejectedProposals: [],
      budgetUsage: this.agent.getBudgetUsage(),
      persistenceSaved,
      ...(persistedSha256 !== undefined ? { persistedSha256 } : {}),
      ...(persistenceWarning !== undefined ? { persistenceWarning } : {}),
      ...(errorDetail !== undefined ? { errorDetail } : {}),
    }
  }

  /**
   * Solve a single task through the unified 3-tier pipeline in strict order:
   * - Tier 0: verified cached skills / templates (`0` oracle calls),
   * - Tier 1: optional safety-filtered, step-metered exact local Dijkstra solver (`0` oracle calls),
   * - Tier 2: sealed untrusted-proposer firewall with automatic anti-unification & persistence.
   *
   * Concurrent calls are deterministically serialized in FIFO arrival order.
   */
  public solve(
    request: SelfImprovingTaskRequest<State, RawObservation, Action>,
  ): Promise<SelfImprovingSolveResult<State, Action>> {
    if (!isPlainRecord(request)) {
      throw new RangeError('request must be a plain object')
    }
    assertNonEmptyString(request.taskId, 'request.taskId')
    assertNonEmptyString(request.familyId, 'request.familyId')
    if (request.environment === undefined || request.environment === null) {
      throw new RangeError('request.environment must be provided')
    }
    if (request.maximumOracleRounds !== undefined) {
      assertPositiveBigInt(request.maximumOracleRounds, 'request.maximumOracleRounds')
    }
    if (request.candidateParameterArguments !== undefined) {
      if (!isDenseArray(request.candidateParameterArguments)) {
        throw new RangeError(
          'request.candidateParameterArguments must be a dense array when provided',
        )
      }
      for (let index = 0; index < request.candidateParameterArguments.length; index += 1) {
        if (!isDenseArray(request.candidateParameterArguments[index])) {
          throw new RangeError(
            `request.candidateParameterArguments[${index}] must be a dense array`,
          )
        }
      }
    }

    return this.enqueueOperation(() => this.solveInternal(request))
  }

  private async solveInternal(
    request: SelfImprovingTaskRequest<State, RawObservation, Action>,
  ): Promise<SelfImprovingSolveResult<State, Action>> {
    const initialization = await this.initialize()
    if (!initialization.initialized) {
      return this.finalizeFailureOutcome(
        request,
        'persistence_load_failed',
        0n,
        0n,
        0n,
        [],
        initialization.errorDetail,
      )
    }

    let localStepsThisTask = 0n
    let unsafeActionsBlockedThisTask = 0n
    const evictedSkillIdsThisTask: string[] = []
    let localSolverExpansionsThisTask = 0n

    // Step A1: Metered multi-vector candidateParameterArguments selection (0 unmetered trials).
    const probeOutcome = this.probeCandidateParameterArgumentsMetered(request)
    localStepsThisTask += probeOutcome.stepsCharged
    unsafeActionsBlockedThisTask += probeOutcome.unsafeActionsBlocked
    if (probeOutcome.budgetFailure !== undefined) {
      return this.finalizeFailureOutcome(
        request,
        probeOutcome.budgetFailure,
        localStepsThisTask,
        0n,
        unsafeActionsBlockedThisTask,
        evictedSkillIdsThisTask,
      )
    }

    // Short-circuit directly on a verified multi-vector probe hit (zero double execution).
    if (probeOutcome.directHit !== undefined) {
      this.totalTasksAttempted += 1n
      this.totalTasksSolved += 1n
      this.solvedByCache += 1n
      this.directProbeCacheHits += 1n
      this.unsafeActionsBlockedCount += unsafeActionsBlockedThisTask

      let persistenceSaved = false
      let persistedSha256: string | undefined
      let persistenceWarning: string | undefined
      if (this.persistence !== undefined && this.autoSave) {
        const saveOutcome = await this.persistCurrentStore()
        persistenceSaved = saveOutcome.saved
        persistedSha256 = saveOutcome.sha256
        persistenceWarning = saveOutcome.warning
      }

      return {
        solved: true,
        status: 'solved_cached',
        solvedBy: 'cache',
        taskId: request.taskId,
        familyId: request.familyId,
        actionsExecuted: probeOutcome.directHit.actionsExecuted,
        finalState: probeOutcome.directHit.finalState,
        totalCost: probeOutcome.directHit.totalCost,
        usedSkillId: probeOutcome.directHit.skillId,
        staleSkillEvicted: false,
        evictedSkillIds: [],
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        localSolverExpansionsThisTask: 0n,
        unsafeActionsBlocked: unsafeActionsBlockedThisTask,
        rejectedProposals: [],
        budgetUsage: this.agent.getBudgetUsage(),
        persistenceSaved,
        ...(persistedSha256 !== undefined ? { persistedSha256 } : {}),
        ...(persistenceWarning !== undefined ? { persistenceWarning } : {}),
      }
    }

    const maximumOracleRounds = request.maximumOracleRounds ?? this.defaultMaximumOracleRounds
    const firewallTask: FirewallTaskRequest<State, RawObservation, Action> = {
      taskId: request.taskId,
      familyId: request.familyId,
      env: request.environment,
      ...(probeOutcome.selectedVector !== undefined
        ? { candidateParameterArgs: probeOutcome.selectedVector }
        : {}),
      ...(request.holdoutSuite !== undefined ? { holdoutSuite: request.holdoutSuite } : {}),
      maxOracleRounds: maximumOracleRounds,
    }

    // Step A2: Tier 0 — Verified Cached Skills & Templates (0 oracle calls, 0 tokens).
    const tierZeroResult = this.agent.trySolveFromCache(firewallTask)
    localStepsThisTask += tierZeroResult.localStepsThisTask
    unsafeActionsBlockedThisTask += tierZeroResult.unsafeActionsBlocked
    appendUniqueStrings(evictedSkillIdsThisTask, tierZeroResult.evictedSkillIds)

    if (tierZeroResult.solved) {
      this.totalTasksAttempted += 1n
      this.totalTasksSolved += 1n
      this.solvedByCache += 1n
      this.unsafeActionsBlockedCount += unsafeActionsBlockedThisTask

      let persistenceSaved = false
      let persistedSha256: string | undefined
      let persistenceWarning: string | undefined
      if (this.persistence !== undefined && this.autoSave) {
        const saveOutcome = await this.persistCurrentStore()
        persistenceSaved = saveOutcome.saved
        persistedSha256 = saveOutcome.sha256
        persistenceWarning = saveOutcome.warning
      }

      return {
        solved: true,
        status: 'solved_cached',
        solvedBy: 'cache',
        taskId: tierZeroResult.taskId,
        familyId: tierZeroResult.familyId,
        actionsExecuted: tierZeroResult.actionsExecuted,
        finalState: tierZeroResult.finalState,
        totalCost: tierZeroResult.totalCost,
        ...(tierZeroResult.usedSkillId !== undefined
          ? { usedSkillId: tierZeroResult.usedSkillId }
          : {}),
        staleSkillEvicted: evictedSkillIdsThisTask.length > 0,
        evictedSkillIds: evictedSkillIdsThisTask,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        localSolverExpansionsThisTask: 0n,
        unsafeActionsBlocked: unsafeActionsBlockedThisTask,
        rejectedProposals: [],
        budgetUsage: this.agent.getBudgetUsage(),
        persistenceSaved,
        ...(persistedSha256 !== undefined ? { persistedSha256 } : {}),
        ...(persistenceWarning !== undefined ? { persistenceWarning } : {}),
      }
    }

    if (isBudgetExhaustionStatus(tierZeroResult.status)) {
      return this.finalizeFailureOutcome(
        request,
        tierZeroResult.status,
        localStepsThisTask,
        0n,
        unsafeActionsBlockedThisTask,
        evictedSkillIdsThisTask,
      )
    }

    // Step B: Tier 1 — Optional Safety-Filtered, Step-Metered Exact Local Dijkstra Solver.
    if (
      this.localUniversalSolverEnabled &&
      this.localUniversalSolverBudget !== undefined &&
      request.allowLocalUniversalSolver !== false
    ) {
      const remainingBeforeSearch = this.agent.getRemainingLocalStepsBudget()
      const initialViable =
        request.environment.problem.isViable === undefined ||
        request.environment.problem.isViable(request.environment.problem.initialState)
      const alreadyAtGoal =
        initialViable &&
        request.environment.problem.isGoal(request.environment.problem.initialState)

      if (remainingBeforeSearch === 0n && !alreadyAtGoal) {
        return this.finalizeFailureOutcome(
          request,
          this.stepOrWeightedBudgetReason(),
          localStepsThisTask,
          0n,
          unsafeActionsBlockedThisTask,
          evictedSkillIdsThisTask,
        )
      }

      const meteredProblem = buildMeteredSafetyFilteredProblem(
        request.environment,
        remainingBeforeSearch,
      )
      const effectiveMaxExpansions =
        remainingBeforeSearch > 0n &&
        remainingBeforeSearch < this.localUniversalSolverBudget.maxExpansions
          ? remainingBeforeSearch
          : remainingBeforeSearch === 0n
            ? 1n
            : this.localUniversalSolverBudget.maxExpansions

      const localResult = solveUniversalProblem(meteredProblem.problem, {
        maxExpansions: effectiveMaxExpansions,
        maxMemoryStates: this.localUniversalSolverBudget.maxMemoryStates,
      })
      localSolverExpansionsThisTask = localResult.expansions

      const searchStepsEvaluated = meteredProblem.getStepsEvaluated()
      localStepsThisTask += searchStepsEvaluated
      const searchChargeError = this.agent.chargeExternalLocalSteps(searchStepsEvaluated)

      if (searchChargeError !== undefined || (!localResult.solved && meteredProblem.wasStepCapHit())) {
        return this.finalizeFailureOutcome(
          request,
          searchChargeError ?? this.stepOrWeightedBudgetReason(),
          localStepsThisTask,
          localSolverExpansionsThisTask,
          unsafeActionsBlockedThisTask,
          evictedSkillIdsThisTask,
        )
      }

      if (localResult.solved) {
        const remainingForVerify = this.agent.getRemainingLocalStepsBudget()
        if (BigInt(localResult.actions.length) > remainingForVerify) {
          return this.finalizeFailureOutcome(
            request,
            this.stepOrWeightedBudgetReason(),
            localStepsThisTask,
            localSolverExpansionsThisTask,
            unsafeActionsBlockedThisTask,
            evictedSkillIdsThisTask,
          )
        }

        const verified = verifySafeActionPlan(
          request.environment,
          localResult.actions,
          remainingForVerify,
        )
        localStepsThisTask += verified.stepsExecuted
        const verifyChargeError = this.agent.chargeExternalLocalSteps(verified.stepsExecuted)
        if (verified.unsafeActionBlocked) {
          unsafeActionsBlockedThisTask += 1n
        }
        if (verifyChargeError !== undefined) {
          return this.finalizeFailureOutcome(
            request,
            verifyChargeError,
            localStepsThisTask,
            localSolverExpansionsThisTask,
            unsafeActionsBlockedThisTask,
            evictedSkillIdsThisTask,
          )
        }

        if (verified.valid && verified.reachedGoal && !verified.unsafeActionBlocked) {
          this.totalTasksAttempted += 1n
          this.totalTasksSolved += 1n
          this.solvedByLocalSolver += 1n
          this.unsafeActionsBlockedCount += unsafeActionsBlockedThisTask

          let persistenceSaved = false
          let persistedSha256: string | undefined
          let persistenceWarning: string | undefined
          if (evictedSkillIdsThisTask.length > 0 && this.persistence !== undefined && this.autoSave) {
            const saveOutcome = await this.persistCurrentStore()
            persistenceSaved = saveOutcome.saved
            persistedSha256 = saveOutcome.sha256
            persistenceWarning = saveOutcome.warning
          }

          return {
            solved: true,
            status: 'solved_local_solver',
            solvedBy: 'local_solver',
            taskId: request.taskId,
            familyId: request.familyId,
            actionsExecuted: [...localResult.actions],
            finalState: verified.finalState,
            totalCost: verified.totalCost,
            staleSkillEvicted: evictedSkillIdsThisTask.length > 0,
            evictedSkillIds: evictedSkillIdsThisTask,
            oracleCallsThisTask: 0n,
            tokensUsedThisTask: 0n,
            localStepsThisTask,
            localSolverExpansionsThisTask,
            unsafeActionsBlocked: unsafeActionsBlockedThisTask,
            rejectedProposals: [],
            budgetUsage: this.agent.getBudgetUsage(),
            persistenceSaved,
            ...(persistedSha256 !== undefined ? { persistedSha256 } : {}),
            ...(persistenceWarning !== undefined ? { persistenceWarning } : {}),
          }
        }
      }
    }

    // Step C: Tier 2 — Sealed Untrusted-Proposer Firewall (skipCache: true since Step A2 ran Tier 0).
    const firewallResult = await this.agent.solveTaskAsync(
      firewallTask,
      this.failClosedProposer,
      { skipCache: true },
    )
    localStepsThisTask += firewallResult.localStepsThisTask
    unsafeActionsBlockedThisTask += firewallResult.unsafeActionsBlocked
    appendUniqueStrings(evictedSkillIdsThisTask, firewallResult.evictedSkillIds)

    const solvedBy: SelfImprovingSolveTier =
      firewallResult.status === 'solved_cached'
        ? 'cache'
        : firewallResult.status === 'solved_proposed'
          ? 'proposer'
          : 'none'

    this.totalTasksAttempted += 1n
    if (firewallResult.solved) {
      this.totalTasksSolved += 1n
      if (solvedBy === 'cache') {
        this.solvedByCache += 1n
      } else if (solvedBy === 'proposer') {
        this.solvedByProposer += 1n
      }
    }
    this.unsafeActionsBlockedCount += unsafeActionsBlockedThisTask

    const storeMutated =
      firewallResult.solved ||
      firewallResult.promotedSkillId !== undefined ||
      firewallResult.antiUnifiedTemplate !== undefined ||
      evictedSkillIdsThisTask.length > 0

    let persistenceSaved = false
    let persistedSha256: string | undefined
    let persistenceWarning: string | undefined
    if (storeMutated && this.persistence !== undefined && this.autoSave) {
      const saveOutcome = await this.persistCurrentStore()
      persistenceSaved = saveOutcome.saved
      persistedSha256 = saveOutcome.sha256
      persistenceWarning = saveOutcome.warning
    }

    return {
      solved: firewallResult.solved,
      status: firewallResult.status,
      solvedBy,
      taskId: firewallResult.taskId,
      familyId: firewallResult.familyId,
      actionsExecuted: firewallResult.actionsExecuted,
      finalState: firewallResult.finalState,
      totalCost: firewallResult.totalCost,
      ...(firewallResult.usedSkillId !== undefined
        ? { usedSkillId: firewallResult.usedSkillId }
        : {}),
      ...(firewallResult.promotedSkillId !== undefined
        ? { promotedSkillId: firewallResult.promotedSkillId }
        : {}),
      ...(firewallResult.antiUnifiedTemplate !== undefined
        ? { antiUnifiedTemplate: firewallResult.antiUnifiedTemplate }
        : {}),
      staleSkillEvicted: evictedSkillIdsThisTask.length > 0,
      evictedSkillIds: evictedSkillIdsThisTask,
      oracleCallsThisTask: firewallResult.oracleCallsThisTask,
      tokensUsedThisTask: firewallResult.tokensUsedThisTask,
      localStepsThisTask,
      localSolverExpansionsThisTask,
      unsafeActionsBlocked: unsafeActionsBlockedThisTask,
      rejectedProposals: firewallResult.rejectedProposals,
      ...(firewallResult.holdoutLift !== undefined
        ? { holdoutLift: firewallResult.holdoutLift }
        : {}),
      budgetUsage: this.agent.getBudgetUsage(),
      persistenceSaved,
      ...(persistedSha256 !== undefined ? { persistedSha256 } : {}),
      ...(persistenceWarning !== undefined ? { persistenceWarning } : {}),
    }
  }

  /**
   * Solve `request` strictly inside its sandbox `VerifiedTaskEnvironment`, and ONLY if
   * verified solved, commit the exact verified action sequence through `bridge` onto
   * `liveContext` — letting `bridge` construct a fresh sandbox immediately prior to live
   * commit so live drift cannot bypass sandbox re-verification. If solving fails, commits `0`
   * live actions.
   */
  public async solveAndCommit<LiveContext>(
    request: SelfImprovingTaskRequest<State, RawObservation, Action>,
    bridge: SandboxCommitBridge<State, RawObservation, LiveContext, Action>,
    liveContext: LiveContext,
  ): Promise<SelfImprovingSolveAndCommitResult<State, Action>> {
    const solveResult = await this.solve(request)
    if (!solveResult.solved) {
      return {
        solveResult,
        committed: false,
      }
    }

    const commitResult = await bridge.commitVerifiedActions(
      liveContext,
      solveResult.actionsExecuted,
    )
    return {
      solveResult,
      commitResult,
      committed: commitResult.committed,
    }
  }

  /**
   * Execute a sequence of tasks deterministically in order, accumulating exact
   * per-tier hit counts, oracle calls, token counts, and budget-exhaustion status.
   */
  public async solveBatch(
    requests: readonly SelfImprovingTaskRequest<State, RawObservation, Action>[],
    options: SelfImprovingBatchOptions = {},
  ): Promise<SelfImprovingBatchResult<State, Action>> {
    if (!isDenseArray(requests)) {
      throw new RangeError('requests must be a dense array')
    }
    const results: SelfImprovingSolveResult<State, Action>[] = []
    let solvedCount = 0
    let cacheHits = 0
    let localSolverHits = 0
    let proposerHits = 0
    let totalOracleCalls = 0n
    let totalTokensUsed = 0n
    let budgetExhausted = false

    for (let index = 0; index < requests.length; index += 1) {
      const outcome = await this.solve(requests[index]!)
      results.push(outcome)
      if (outcome.solved) {
        solvedCount += 1
        if (outcome.solvedBy === 'cache') {
          cacheHits += 1
        } else if (outcome.solvedBy === 'local_solver') {
          localSolverHits += 1
        } else if (outcome.solvedBy === 'proposer') {
          proposerHits += 1
        }
      }
      totalOracleCalls += outcome.oracleCallsThisTask
      totalTokensUsed += outcome.tokensUsedThisTask

      if (isBudgetExhaustionStatus(outcome.status)) {
        budgetExhausted = true
        if (options.stopOnBudgetExhausted === true) {
          break
        }
      }
    }

    return {
      results,
      totalTasks: results.length,
      solvedCount,
      cacheHits,
      localSolverHits,
      proposerHits,
      totalOracleCalls,
      totalTokensUsed,
      budgetExhausted,
    }
  }

  /**
   * Async contradiction-driven alias predicate refinement: checks remaining joint oracle
   * budget via `agent.checkOracleCallBudget(false)` BEFORE querying the fail-closed
   * proposer, verifies separation through `ProposerFirewallAgent`, and auto-saves the
   * updated store when a separating predicate is accepted. Serialized via FIFO queue.
   */
  public refineAlias(
    environment: VerifiedTaskEnvironment<State, RawObservation, Action>,
    witness: AliasContradictionWitness<RawObservation, Action>,
  ): Promise<SelfImprovingAliasRefinementResult> {
    if (environment === undefined || environment === null) {
      throw new RangeError('environment must be provided')
    }
    if (!isPlainRecord(witness)) {
      throw new RangeError('witness must be a plain object')
    }
    assertNonEmptyString(witness.familyId, 'witness.familyId')

    return this.enqueueOperation(() => this.refineAliasInternal(environment, witness))
  }

  private async refineAliasInternal(
    environment: VerifiedTaskEnvironment<State, RawObservation, Action>,
    witness: AliasContradictionWitness<RawObservation, Action>,
  ): Promise<SelfImprovingAliasRefinementResult> {
    const initialization = await this.initialize()
    if (!initialization.initialized) {
      return {
        refined: false,
        status: 'persistence_load_failed',
        evictedObservationSkillIds: [],
        rejectedCandidateIds: [],
        oracleCallsUsed: 0n,
        tokensUsed: 0n,
        persistenceSaved: false,
        ...(initialization.errorDetail !== undefined
          ? { errorDetail: initialization.errorDetail }
          : {}),
      }
    }

    const preBudgetError = this.agent.checkOracleCallBudget(false)
    if (preBudgetError !== undefined) {
      return {
        refined: false,
        status:
          preBudgetError === 'step_budget_exhausted'
            ? 'weighted_budget_exhausted'
            : preBudgetError,
        evictedObservationSkillIds: [],
        rejectedCandidateIds: [],
        oracleCallsUsed: 0n,
        tokensUsed: 0n,
        persistenceSaved: false,
      }
    }

    const usage = this.agent.getBudgetUsage()
    const remainingOracleBudget =
      this.budget.maxOracleCalls > usage.oracleCallsUsed
        ? this.budget.maxOracleCalls - usage.oracleCallsUsed
        : 0n

    const aliasQuery: ProposerQuery<string, Action> = {
      taskId: `alias_refine_${witness.familyId}`,
      familyId: witness.familyId,
      initialObservation: `coarse:${witness.coarseSignature}`,
      availableActions: [],
      failedAttempts: [
        `alias_contradiction:${witness.outcomeSignatureA}!=${witness.outcomeSignatureB}`,
      ],
      remainingOracleBudget,
      aliasContradictionSummary: `coarse=${witness.coarseSignature}|rawA=${String(witness.rawObservationA)}|rawB=${String(witness.rawObservationB)}`,
    }

    const proposerResponse = await this.failClosedProposer.propose(aliasQuery)

    const singleShotProposer: UntrustedModelProposer<string, Action> = {
      name: this.failClosedProposer.name,
      propose(): ProposerResponse<string, Action> {
        return proposerResponse
      },
    }

    const refinement = this.agent.refineAliasWithProposer(
      environment,
      witness,
      singleShotProposer,
    )

    let persistenceSaved = false
    let persistedSha256: string | undefined
    let persistenceWarning: string | undefined

    if (refinement.refined) {
      this.aliasPredicatesLearned += 1n
      if (this.persistence !== undefined && this.autoSave) {
        const saveOutcome = await this.persistCurrentStore()
        persistenceSaved = saveOutcome.saved
        persistedSha256 = saveOutcome.sha256
        persistenceWarning = saveOutcome.warning
      }
    }

    return {
      refined: refinement.refined,
      status: refinement.status,
      ...(refinement.acceptedPredicate !== undefined
        ? { acceptedPredicate: refinement.acceptedPredicate }
        : {}),
      evictedObservationSkillIds: refinement.evictedObservationSkillIds,
      rejectedCandidateIds: refinement.rejectedCandidateIds,
      oracleCallsUsed: refinement.oracleCallsUsed,
      tokensUsed: refinement.tokensUsed,
      persistenceSaved,
      ...(persistedSha256 !== undefined ? { persistedSha256 } : {}),
      ...(persistenceWarning !== undefined ? { persistenceWarning } : {}),
    }
  }

  /**
   * Return exact `bigint` runtime telemetry covering all three tiers, unified joint
   * oracle/token/local-step budget usage, skill library composition, blocked unsafe
   * actions, evictions, and learned alias predicates.
   */
  public getMetrics(): SelfImprovingMetrics {
    const budgetUsage = this.agent.getBudgetUsage()
    const telemetry = this.agent.getTelemetry()
    const storeAccess = this.getStoreAccessStatus()
    const skills = storeAccess.ready ? this.agent.getSkills() : []
    const predicates = storeAccess.ready ? this.agent.getActivePredicates() : []

    let parameterizedTemplatesCount = 0n
    let branchingSkillsCount = 0n
    for (let index = 0; index < skills.length; index += 1) {
      const skill = skills[index]!
      if (skill.kind === 'parameterized_template') {
        parameterizedTemplatesCount += 1n
      } else if (skill.kind === 'branching_skill') {
        branchingSkillsCount += 1n
      }
    }

    return {
      totalTasksAttempted: this.totalTasksAttempted,
      totalTasksSolved: this.totalTasksSolved,
      solvedByCache: this.solvedByCache,
      solvedByLocalSolver: this.solvedByLocalSolver,
      solvedByProposer: this.solvedByProposer,
      oracleCallsUsed: budgetUsage.oracleCallsUsed,
      oracleTokensUsed: budgetUsage.oracleTokensUsed,
      localStepsUsed: budgetUsage.localStepsUsed,
      totalWeightedCost: budgetUsage.totalWeightedCost,
      oracleCallsSaved:
        telemetry.oracleCallsSaved + this.solvedByLocalSolver + this.directProbeCacheHits,
      skillsCount: BigInt(skills.length),
      parameterizedTemplatesCount,
      branchingSkillsCount,
      activePredicatesCount: BigInt(predicates.length),
      unsafeActionsBlocked: this.unsafeActionsBlockedCount,
      staleSkillsEvicted: telemetry.staleEvictions,
      aliasPredicatesLearned: this.aliasPredicatesLearned,
    }
  }

  public listSkills(): readonly StoredVerifiedSkill<string, Action>[] {
    if (!this.getStoreAccessStatus().ready) {
      return []
    }
    return this.agent.getSkills()
  }

  public listPredicates(): readonly ActiveObservationPredicate[] {
    if (!this.getStoreAccessStatus().ready) {
      return []
    }
    return this.agent.getActivePredicates()
  }

  public exportStore(): SerializedSkillStoreEnvelope<string, Action> {
    const access = this.getStoreAccessStatus()
    if (!access.ready) {
      throw new Error(
        access.failedLoad
          ? 'Cannot export store after persistence_load_failed'
          : access.detail,
      )
    }
    return this.agent.exportVerifiedSkillStore()
  }

  public verifyStoreIntegrity(): StoreIntegrityVerificationResult {
    const access = this.getStoreAccessStatus()
    if (!access.ready) {
      return {
        valid: false,
        contentSha256: '',
        skillCount: 0,
        predicateCount: 0,
        detail: access.detail,
      }
    }
    const envelope = this.agent.exportVerifiedSkillStore()
    const reloaded = loadVerifiedSkillStore<string, Action>(envelope.json)
    if (!reloaded.ok) {
      return {
        valid: false,
        contentSha256: envelope.contentSha256,
        skillCount: envelope.store.skills.length,
        predicateCount: envelope.store.predicates.length,
        detail: `Store failed verification (${reloaded.reason}): ${reloaded.detail}`,
      }
    }
    if (reloaded.store.contentSha256 !== envelope.contentSha256) {
      return {
        valid: false,
        contentSha256: envelope.contentSha256,
        skillCount: envelope.store.skills.length,
        predicateCount: envelope.store.predicates.length,
        detail: `Store digest mismatch: exported=${envelope.contentSha256}, reloaded=${reloaded.store.contentSha256}`,
      }
    }
    return {
      valid: true,
      contentSha256: envelope.contentSha256,
      skillCount: reloaded.store.skills.length,
      predicateCount: reloaded.store.predicates.length,
      detail: 'Store verified with matching FIPS-180-4 SHA-256 content digest',
    }
  }
}

/**
 * Convenience factory constructing a `SelfImprovingIntelligence` runtime instance.
 */
export function createSelfImprovingIntelligence<State, RawObservation, Action>(
  configuration: SelfImprovingIntelligenceConfiguration<State, RawObservation, Action>,
): SelfImprovingIntelligence<State, RawObservation, Action> {
  return new SelfImprovingIntelligence<State, RawObservation, Action>(configuration)
}
