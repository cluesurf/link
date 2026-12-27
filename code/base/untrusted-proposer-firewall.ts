/**
 * Untrusted-Proposer Firewall, Joint Oracle/Token Budget, Deterministic Environment Adapter,
 * and Content-Addressed Persistent Skill Store (Link Theory)
 *
 * Pure-discrete, 100% deterministic execution and verification layer wrapping any untrusted,
 * drifting, or adversarial proposal source (LLM, heuristic generator, or mock proposer)
 * behind Link's sealed verifier:
 *
 * 1. Vendor-Agnostic Untrusted Model Proposer Contract:
 *    - Synchronous `UntrustedModelProposer<Obs, Action>` and thin async companion
 *      `AsyncUntrustedModelProposer<Obs, Action>` + `solveWithAsyncProposer`.
 * 2. Deterministic Environment & Observation-Grounding Adapter (`VerifiedTaskEnvironment`):
 *    - Pre-admissibility and pre-execution destructive-action sandbox guard (`isActionSafe`
 *      checked BEFORE `actionsFor` and `step`),
 *    - Coarse slot extraction + pure-discrete `ObservationPredicateSpec` evaluator
 *      (`equals`, `contains_token`, `slot_equals`, `not`, `and`, `or`; zero `eval`,
 *      depth- and visited-node-bounded against cycles and shared-DAG explosions),
 *    - Contradiction-driven alias predicate refinement (`detectAliasContradiction`,
 *      `verifyPredicateSeparatesAlias`, `refineAliasWithProposer`) with transitive eviction
 *      of invalidated observation-dependent skills.
 * 3. Exact Joint Oracle/Token + Local Execution Budget (`JointCostWeights`, `JointOracleBudget`):
 *    - Exact `bigint` billing matching Lean Theorem 28 (`UntrustedProposerFirewall.lean`)
 *      bit-for-bit (`computeJointWeightedCost`, `computeRawVsCachedOracleSavings`),
 *    - Fail-closed ceiling checks before and after every oracle call and local execution step,
 *      billing `max(response.tokensUsed, sum(candidate.reportedTokens))` and prefix discovery steps.
 * 4. Pure-Integer FIPS-180-4 SHA-256 Content-Addressed Persistent Skill Store:
 *    - Zero-dependency pure-integer `sha256HexUtf8`,
 *    - Validate-before-clone deep-copied canonical JSON serialization (`serializeVerifiedSkillStore`)
 *      and fail-closed deserialization (`loadVerifiedSkillStore`) enforcing unique IDs,
 *      plain-JSON payloads, AST/kind/arity consistency, in-range `call(skillIndex)` targets,
 *      and exact SHA-256 verification.
 * 5. Sealed Verifier, Monotone Holdout Promotion, Automatic Anti-Unification & Cascade Eviction:
 *    - Fast `0`-oracle-call local skill reuse (concrete, branching, and parameterized templates),
 *    - Deep-cloning of untrusted proposals before verification/storage (eliminating TOCTOU mutation),
 *    - Live world-shift stale-skill eviction with transitive `call(skillIndex)` cascade eviction
 *      and deterministic index remapping across every return path (never evicting valid skills on
 *      step-budget exhaustion),
 *    - Sealed monotone holdout gate (`verifyMonotoneSuiteLift`, `runFirewallHoldoutRounds`)
 *      rejecting any candidate (including 1-slot prefix atoms) that triggers an unsafe action on
 *      ANY holdout task,
 *    - Automatic structural anti-unification (`antiUnifyTracesToParameterizedSkill`) gated
 *      through `holdoutSuite` when configured and verified under exact Kraft-McMillan MDL.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external imports.
 */

import {
  type BranchSkillExecutionStatus,
  type BranchSkillExpr,
  type ParameterizedFamilyMdlReport,
  antiUnifyTracesToParameterizedSkill,
  buildFlatBranchSkillExpr,
  canonicalValueKey,
  computeBranchInvocationBits,
  computeBranchLibraryBits,
  computeBranchSkillBits,
  computeParameterizedFamilyMdlReport,
  executeBranchSkill,
  formatBranchSkillExpr,
} from './branching-parameterized-skills'
import {
  computeFlatSequenceBits,
  eliasGammaBits,
  exactBitWidth,
} from './recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
} from './universal-solver'

/* ============================================================================
 * 1. Observation Predicate Specs & Environment Grounding Contract
 * ========================================================================== */

export type ObservationPredicateSpec =
  | { readonly kind: 'equals'; readonly expected: string }
  | { readonly kind: 'contains_token'; readonly token: string }
  | { readonly kind: 'slot_equals'; readonly slot: string; readonly expected: string }
  | { readonly kind: 'not'; readonly inner: ObservationPredicateSpec }
  | {
      readonly kind: 'and'
      readonly left: ObservationPredicateSpec
      readonly right: ObservationPredicateSpec
    }
  | {
      readonly kind: 'or'
      readonly left: ObservationPredicateSpec
      readonly right: ObservationPredicateSpec
    }

export interface ActiveObservationPredicate {
  readonly id: string
  readonly familyId: string
  readonly spec: ObservationPredicateSpec
}

export interface VerifiedTaskEnvironment<S, RawObs, Action> {
  readonly problem: UniversalDiscreteProblem<S, Action>
  readonly observeRaw: (state: S) => RawObs
  readonly isActionSafe: (state: S, action: Action) => boolean
  readonly extractCoarseSlots: (raw: RawObs) => Readonly<Record<string, string>>
  readonly evaluatePredicateSpec: (raw: RawObs, spec: ObservationPredicateSpec) => boolean
  readonly actionBits?: bigint
  readonly observationBits?: bigint
}

export interface AliasContradictionSample<RawObs, Action> {
  readonly rawObservation: RawObs
  readonly coarseSignature: string
  readonly actionTaken: Action
  readonly outcomeSignature: string
}

export interface AliasContradictionWitness<RawObs, Action> {
  readonly familyId: string
  readonly coarseSignature: string
  readonly rawObservationA: RawObs
  readonly rawObservationB: RawObs
  readonly actionTaken: Action
  readonly outcomeSignatureA: string
  readonly outcomeSignatureB: string
}

export interface AliasRefinementResult {
  readonly refined: boolean
  readonly status:
    | 'refined'
    | 'no_separating_predicate'
    | 'oracle_budget_exhausted'
    | 'token_budget_exhausted'
    | 'weighted_budget_exhausted'
  readonly acceptedPredicate?: ActiveObservationPredicate
  readonly evictedObservationSkillIds: readonly string[]
  readonly rejectedCandidateIds: readonly string[]
  readonly oracleCallsUsed: bigint
  readonly tokensUsed: bigint
}

/* ============================================================================
 * 2. Vendor-Agnostic Untrusted Model Proposer Interfaces (Sync + Async)
 * ========================================================================== */

export interface ProposerQuery<Obs, Action> {
  readonly taskId: string
  readonly familyId: string
  readonly initialObservation: Obs
  readonly availableActions: readonly Action[]
  readonly failedAttempts: readonly string[]
  readonly remainingOracleBudget: bigint
  readonly aliasContradictionSummary?: string
}

export interface ProposerCandidate<Obs, Action> {
  readonly id: string
  readonly kind: 'action_plan' | 'branch_skill' | 'observation_predicate'
  readonly actions?: readonly Action[]
  readonly skill?: BranchSkillExpr<Obs, Action>
  readonly skillArgs?: readonly Action[]
  readonly predicateSpec?: ObservationPredicateSpec
  readonly reportedTokens: bigint
}

export interface ProposerResponse<Obs, Action> {
  readonly candidates: readonly ProposerCandidate<Obs, Action>[]
  readonly tokensUsed: bigint
}

export interface UntrustedModelProposer<Obs, Action> {
  readonly name: string
  propose(query: ProposerQuery<Obs, Action>): ProposerResponse<Obs, Action>
}

export interface AsyncUntrustedModelProposer<Obs, Action> {
  readonly name: string
  propose(query: ProposerQuery<Obs, Action>): Promise<ProposerResponse<Obs, Action>>
}

/* ============================================================================
 * 3. Exact Joint Oracle/Token + Local Execution Budget Types
 * ========================================================================== */

export interface JointCostWeights {
  readonly oracleCallWeight: bigint
  readonly tokenWeight: bigint
  readonly localStepWeight: bigint
}

export interface JointOracleBudget {
  readonly maxOracleCalls: bigint
  readonly maxOracleTokens: bigint
  readonly maxLocalSteps: bigint
  readonly maxDescriptionBits: bigint
  readonly maxTotalWeightedCost: bigint
}

export interface JointBudgetUsage {
  readonly oracleCallsUsed: bigint
  readonly oracleTokensUsed: bigint
  readonly localStepsUsed: bigint
  readonly totalWeightedCost: bigint
}

export type BudgetExhaustionReason =
  | 'oracle_budget_exhausted'
  | 'token_budget_exhausted'
  | 'weighted_budget_exhausted'
  | 'step_budget_exhausted'

export interface RawVsCachedOracleSavingsReport {
  readonly taskCount: bigint
  readonly rawOracleCalls: bigint
  readonly cachedOracleCalls: bigint
  readonly oracleCallsSaved: bigint
  readonly rawTokensUsed: bigint
  readonly cachedTokensUsed: bigint
  readonly rawTotalWeightedCost: bigint
  readonly cachedTotalWeightedCost: bigint
  readonly weightedCostSaved: bigint
  readonly strictlyCheaper: boolean
}

/* ============================================================================
 * 4. Content-Addressed Persistent Skill Store Types
 * ========================================================================== */

export type StoredSkillKind = 'concrete_plan' | 'parameterized_template' | 'branching_skill'
export type StoredSkillOrigin = 'proposer_verified' | 'anti_unified' | 'branch_synthesized'

export interface StoredVerifiedSkill<Obs, Action> {
  readonly id: string
  readonly familyId: string
  readonly kind: StoredSkillKind
  readonly expr: BranchSkillExpr<Obs, Action>
  readonly parameterCount: number
  readonly descriptionBits: bigint
  readonly verifiedOnTasks: readonly string[]
  readonly origin: StoredSkillOrigin
}

export interface SkillStoreTelemetry {
  readonly oracleCallsSaved: bigint
  readonly verifiedSolves: bigint
  readonly staleEvictions: bigint
}

export interface ContentAddressedSkillStore<Obs, Action> {
  readonly schemaVersion: 1
  readonly skills: readonly StoredVerifiedSkill<Obs, Action>[]
  readonly predicates: readonly ActiveObservationPredicate[]
  readonly telemetry: SkillStoreTelemetry
  readonly contentSha256: string
}

export interface SerializedSkillStoreEnvelope<Obs, Action> {
  readonly json: string
  readonly contentSha256: string
  readonly store: ContentAddressedSkillStore<Obs, Action>
}

export type LoadVerifiedSkillStoreResult<Obs, Action> =
  | { readonly ok: true; readonly store: ContentAddressedSkillStore<Obs, Action> }
  | {
      readonly ok: false
      readonly reason: 'invalid_json' | 'invalid_schema' | 'digest_mismatch'
      readonly detail: string
    }

/* ============================================================================
 * 5. Firewall Verification, Holdout Promotion & Agent Result Types
 * ========================================================================== */

export interface SafePlanVerificationResult<S, Action> {
  readonly valid: boolean
  readonly reachedGoal: boolean
  readonly finalState: S
  readonly totalCost: bigint
  readonly stepsExecuted: bigint
  readonly unsafeActionBlocked: boolean
  readonly blockedAction?: Action
  readonly failureReason?:
    | 'non_viable_initial'
    | 'step_budget_exhausted'
    | 'unsafe_action_blocked'
    | 'illegal_action'
    | 'non_viable_state'
    | 'goal_not_reached'
}

export interface SafeBranchSkillVerificationResult<S, Action> {
  readonly valid: boolean
  readonly status: BranchSkillExecutionStatus | 'unsafe_action_blocked'
  readonly reachedGoal: boolean
  readonly finalState: S
  readonly actionsExecuted: readonly Action[]
  readonly totalCost: bigint
  readonly stepsExecuted: bigint
  readonly unsafeActionBlocked: boolean
  readonly blockedAction?: Action
}

export interface HoldoutTaskSpec<S, RawObs, Action> {
  readonly taskId: string
  readonly familyId: string
  readonly env: VerifiedTaskEnvironment<S, RawObs, Action>
  readonly skillArgs?: readonly Action[]
}

export interface MonotoneSuiteLiftReport {
  readonly suiteSize: bigint
  readonly solvedBefore: bigint
  readonly solvedAfter: bigint
  readonly regressions: bigint
  readonly unsafeBlockedCount: bigint
  readonly strictLift: boolean
  readonly admitted: boolean
}

export interface HoldoutRoundRecord {
  readonly roundIndex: bigint
  readonly capabilityBefore: bigint
  readonly capabilityAfter: bigint
  readonly promotedSkillId?: string
  readonly rejectedCount: bigint
  readonly unsafeBlockedCount: bigint
}

export type CandidateRejectionReason =
  | 'invalid_candidate_shape'
  | 'over_description_budget'
  | 'unsafe_action_blocked'
  | 'failed_verification'
  | 'no_monotone_holdout_lift'
  | 'not_applicable'

export interface RejectedProposalRecord {
  readonly candidateId: string
  readonly reason: CandidateRejectionReason
}

export interface AntiUnificationPromotionReport<Action> {
  readonly skillId: string
  readonly familyId: string
  readonly parameterCount: number
  readonly liveLibraryInsertionIndex: number
  readonly templateBits: bigint
  readonly perTaskInvocationBits: bigint
  readonly isolatedSingleTemplateInvocationBits: bigint
  readonly flatTaskBits: bigint
  readonly isolatedSingleTemplateMdl: ParameterizedFamilyMdlReport
  readonly breakEvenTaskCount: bigint
  readonly formattedTemplate: string
  readonly tracesUsed: number
  readonly sampleArgs: readonly (readonly Action[])[]
}

export type FirewallSolveStatus =
  | 'solved_cached'
  | 'solved_proposed'
  | 'unsolved'
  | BudgetExhaustionReason

export interface FirewallTaskRequest<S, RawObs, Action> {
  readonly taskId: string
  readonly familyId: string
  readonly env: VerifiedTaskEnvironment<S, RawObs, Action>
  readonly candidateParameterArgs?: readonly Action[]
  readonly holdoutSuite?: readonly HoldoutTaskSpec<S, RawObs, Action>[]
  readonly maxOracleRounds?: bigint
}

export interface FirewallSolveResult<S, Action> {
  readonly solved: boolean
  readonly status: FirewallSolveStatus
  readonly taskId: string
  readonly familyId: string
  readonly actionsExecuted: readonly Action[]
  readonly finalState: S
  readonly totalCost: bigint
  readonly usedSkillId?: string
  readonly promotedSkillId?: string
  readonly antiUnifiedTemplate?: AntiUnificationPromotionReport<Action>
  readonly staleSkillEvicted: boolean
  readonly evictedSkillIds: readonly string[]
  readonly oracleCallsThisTask: bigint
  readonly tokensUsedThisTask: bigint
  readonly localStepsThisTask: bigint
  readonly unsafeActionsBlocked: bigint
  readonly rejectedProposals: readonly RejectedProposalRecord[]
  readonly holdoutLift?: MonotoneSuiteLiftReport
  readonly budgetUsage: JointBudgetUsage
}

export interface ProposerFirewallAgentOptions<S, RawObs, Action> {
  readonly budget: JointOracleBudget
  readonly weights: JointCostWeights
  readonly maxCallDepth?: bigint
  readonly initialStore?: ContentAddressedSkillStore<string, Action>
  readonly holdoutSuite?: readonly HoldoutTaskSpec<S, RawObs, Action>[]
  readonly encodeAction?: (action: Action) => string
  readonly minTracesForAntiUnification?: number
}

/* ============================================================================
 * 6. Internal Validation, Plain-JSON Guards, AST Integrity & Cloning Helpers
 * ========================================================================== */

const MAX_RECURSION_DEPTH = 64
const MAX_AST_NODES = 256
const MAX_STORE_JSON_NODES = 65536
const MAX_ACCEPTED_PREDICATE_NODES = 32
const NON_NEGATIVE_INT_REGEX = /^(?:0|[1-9][0-9]*)$/
const SHA256_HEX_REGEX = /^[0-9a-f]{64}$/
const TRAILING_DIGITS_REGEX = /_([0-9]+)$/

interface VisitedNodeBudget {
  count: number
  readonly maxNodes: number
}

function isSafeNonNegativeInteger(value: unknown): value is number {
  return (
    typeof value === 'number' &&
    Number.isSafeInteger(value) &&
    !Object.is(value, -0) &&
    value >= 0
  )
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 0n) {
    throw new RangeError(`${label} must be a non-negative bigint (got ${String(value)})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 1n) {
    throw new RangeError(`${label} must be a bigint >= 1 (got ${String(value)})`)
  }
}

function assertSafeNonNegativeInteger(value: number, label: string): void {
  if (!isSafeNonNegativeInteger(value)) {
    throw new RangeError(`${label} must be a non-negative safe integer (got ${String(value)})`)
  }
}

function assertValidWeights(weights: JointCostWeights): void {
  assertNonNegativeBigInt(weights.oracleCallWeight, 'weights.oracleCallWeight')
  assertNonNegativeBigInt(weights.tokenWeight, 'weights.tokenWeight')
  assertNonNegativeBigInt(weights.localStepWeight, 'weights.localStepWeight')
}

function assertValidBudget(budget: JointOracleBudget): void {
  assertNonNegativeBigInt(budget.maxOracleCalls, 'budget.maxOracleCalls')
  assertNonNegativeBigInt(budget.maxOracleTokens, 'budget.maxOracleTokens')
  assertNonNegativeBigInt(budget.maxLocalSteps, 'budget.maxLocalSteps')
  assertPositiveBigInt(budget.maxDescriptionBits, 'budget.maxDescriptionBits')
  assertNonNegativeBigInt(budget.maxTotalWeightedCost, 'budget.maxTotalWeightedCost')
}

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  if (value === null || typeof value !== 'object' || Array.isArray(value)) {
    return false
  }
  const proto = Object.getPrototypeOf(value)
  return proto === Object.prototype || proto === null
}

function hasExactKeys(record: Record<string, unknown>, allowedKeys: readonly string[]): boolean {
  const keys = Object.keys(record)
  if (keys.length !== allowedKeys.length) {
    return false
  }
  for (let index = 0; index < allowedKeys.length; index += 1) {
    if (!Object.prototype.hasOwnProperty.call(record, allowedKeys[index]!)) {
      return false
    }
  }
  return true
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

function isValidPlainJsonDataWithBudget(
  value: unknown,
  maxDepth: number,
  budget: VisitedNodeBudget,
  depth: number,
): boolean {
  if (depth > maxDepth) {
    return false
  }
  budget.count += 1
  if (budget.count > budget.maxNodes) {
    return false
  }
  if (value === null || typeof value === 'boolean' || typeof value === 'string') {
    return true
  }
  if (typeof value === 'number') {
    return Number.isFinite(value) && !Object.is(value, -0)
  }
  if (Array.isArray(value)) {
    for (let index = 0; index < value.length; index += 1) {
      if (!Object.prototype.hasOwnProperty.call(value, index)) {
        return false
      }
      if (!isValidPlainJsonDataWithBudget(value[index], maxDepth, budget, depth + 1)) {
        return false
      }
    }
    return true
  }
  if (isPlainRecord(value)) {
    const keys = Object.keys(value)
    for (let index = 0; index < keys.length; index += 1) {
      const key = keys[index]!
      if (key === '__proto__') {
        return false
      }
      const field = value[key]
      if (field === undefined) {
        return false
      }
      if (!isValidPlainJsonDataWithBudget(field, maxDepth, budget, depth + 1)) {
        return false
      }
    }
    return true
  }
  return false
}

/**
 * Depth- and visited-node-bounded validator accepting ONLY plain JSON-compatible data:
 * `null`, `boolean`, `string`, finite non-`-0` numbers, dense arrays, and plain objects
 * (without own `'__proto__'` key or `undefined` properties, stopping cycles and shared-DAG DoS).
 */
export function isValidPlainJsonData(
  value: unknown,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): boolean {
  if (!isSafeNonNegativeInteger(maxDepth) || !isSafeNonNegativeInteger(maxNodes) || maxNodes < 1) {
    throw new RangeError('maxDepth must be >= 0 and maxNodes must be >= 1')
  }
  return isValidPlainJsonDataWithBudget(value, maxDepth, { count: 0, maxNodes }, 0)
}

function isValidDensePlainJsonArray(
  value: unknown,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): value is readonly unknown[] {
  if (!Array.isArray(value)) {
    return false
  }
  const budget: VisitedNodeBudget = { count: 0, maxNodes }
  for (let index = 0; index < value.length; index += 1) {
    if (!Object.prototype.hasOwnProperty.call(value, index)) {
      return false
    }
    if (!isValidPlainJsonDataWithBudget(value[index], maxDepth, budget, 1)) {
      return false
    }
  }
  return true
}

function actionKeyOf<A>(action: A, encodeAction?: (candidate: A) => string): string {
  return encodeAction !== undefined ? encodeAction(action) : canonicalValueKey(action)
}

function isActionAdmissible<A>(
  action: A,
  admissibleActions: readonly A[],
  encodeAction?: (candidate: A) => string,
): boolean {
  const targetKey = actionKeyOf(action, encodeAction)
  for (let index = 0; index < admissibleActions.length; index += 1) {
    if (actionKeyOf(admissibleActions[index]!, encodeAction) === targetKey) {
      return true
    }
  }
  return false
}

/**
 * Fail-closed validator for any untrusted `BranchSkillExpr` value.
 * Enforces exact structural shape, plain JSON payloads on `atom.action` and observations
 * (including dead branches!), optional `requireStringObservations`, non-negative safe integer
 * `slot`/`skillIndex`, non-negative `bigint` `maxIterations`, optional `skillIndex < maxSkillIndex`
 * bound, depth cap `maxDepth`, AND a shared total-visited-node cap `maxNodes` (stopping both
 * cyclic references and exponential shared-reference DAGs).
 */
export function isValidBranchSkillExpr(
  value: unknown,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
  maxSkillIndex?: number,
  requireStringObservations: boolean = false,
): value is BranchSkillExpr<unknown, unknown> {
  if (!isSafeNonNegativeInteger(maxDepth) || !isSafeNonNegativeInteger(maxNodes) || maxNodes < 1) {
    throw new RangeError('maxDepth must be >= 0 and maxNodes must be >= 1')
  }
  if (maxSkillIndex !== undefined && !isSafeNonNegativeInteger(maxSkillIndex)) {
    throw new RangeError('maxSkillIndex must be a non-negative safe integer')
  }

  const budget: VisitedNodeBudget = { count: 0, maxNodes }

  const visit = (node: unknown, depth: number): boolean => {
    if (depth > maxDepth) {
      return false
    }
    budget.count += 1
    if (budget.count > budget.maxNodes) {
      return false
    }
    if (!isPlainRecord(node)) {
      return false
    }
    switch (node.kind) {
      case 'atom':
        return (
          hasExactKeys(node, ['kind', 'action']) &&
          isValidPlainJsonDataWithBudget(node.action, maxDepth, budget, depth + 1)
        )
      case 'seq':
        return (
          hasExactKeys(node, ['kind', 'left', 'right']) &&
          visit(node.left, depth + 1) &&
          visit(node.right, depth + 1)
        )
      case 'param':
        return hasExactKeys(node, ['kind', 'slot']) && isSafeNonNegativeInteger(node.slot)
      case 'call':
        return (
          hasExactKeys(node, ['kind', 'skillIndex']) &&
          isSafeNonNegativeInteger(node.skillIndex) &&
          (maxSkillIndex === undefined || node.skillIndex < maxSkillIndex)
        )
      case 'if_obs':
        return (
          hasExactKeys(node, ['kind', 'expectedObservation', 'thenBranch', 'elseBranch']) &&
          (requireStringObservations
            ? typeof node.expectedObservation === 'string'
            : isValidPlainJsonDataWithBudget(
                node.expectedObservation,
                maxDepth,
                budget,
                depth + 1,
              )) &&
          visit(node.thenBranch, depth + 1) &&
          visit(node.elseBranch, depth + 1)
        )
      case 'while_fuel':
        return (
          hasExactKeys(node, ['kind', 'guardObservation', 'maxIterations', 'body']) &&
          (requireStringObservations
            ? typeof node.guardObservation === 'string'
            : isValidPlainJsonDataWithBudget(
                node.guardObservation,
                maxDepth,
                budget,
                depth + 1,
              )) &&
          typeof node.maxIterations === 'bigint' &&
          node.maxIterations >= 0n &&
          visit(node.body, depth + 1)
        )
      default:
        return false
    }
  }

  return visit(value, 0)
}

/**
 * Infer exact parameter arity of a validated `BranchSkillExpr`:
 * `0` if no `param(slot)` appears, otherwise `maxSlot + 1`.
 * Bounded by `maxNodes` against cyclic/DAG misuse.
 */
export function inferExprParameterCount<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  maxNodes: number = MAX_AST_NODES,
): number {
  let maxSlot = -1
  let visitedNodes = 0
  const stack: BranchSkillExpr<Obs, Action>[] = [expr]
  while (stack.length > 0) {
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      throw new RangeError(`inferExprParameterCount exceeded maxNodes (${maxNodes})`)
    }
    const node = stack.pop()!
    switch (node.kind) {
      case 'atom':
      case 'call':
        break
      case 'param':
        if (node.slot > maxSlot) {
          maxSlot = node.slot
        }
        break
      case 'seq':
        stack.push(node.right, node.left)
        break
      case 'if_obs':
        stack.push(node.elseBranch, node.thenBranch)
        break
      case 'while_fuel':
        stack.push(node.body)
        break
      default:
        throw new RangeError(`Unsupported BranchSkillExpr kind: ${String((node as { kind?: unknown }).kind)}`)
    }
  }
  return maxSlot + 1
}

function isStraightLineAtomSeq<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  maxNodes: number = MAX_AST_NODES,
): boolean {
  let visitedNodes = 0
  const stack: BranchSkillExpr<Obs, Action>[] = [expr]
  while (stack.length > 0) {
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      return false
    }
    const node = stack.pop()!
    if (node.kind === 'atom') {
      continue
    }
    if (node.kind === 'seq') {
      stack.push(node.right, node.left)
      continue
    }
    return false
  }
  return true
}

function exprUsesObservation<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  maxNodes: number = MAX_AST_NODES,
): boolean {
  let visitedNodes = 0
  const stack: BranchSkillExpr<Obs, Action>[] = [expr]
  while (stack.length > 0) {
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      throw new RangeError(`exprUsesObservation exceeded maxNodes (${maxNodes})`)
    }
    const node = stack.pop()!
    if (node.kind === 'if_obs' || node.kind === 'while_fuel') {
      return true
    }
    if (node.kind === 'seq') {
      stack.push(node.right, node.left)
    }
  }
  return false
}

function collectReferencedCallIndices<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  maxNodes: number = MAX_AST_NODES,
): Set<number> {
  const indices = new Set<number>()
  let visitedNodes = 0
  const stack: BranchSkillExpr<Obs, Action>[] = [expr]
  while (stack.length > 0) {
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      throw new RangeError(`collectReferencedCallIndices exceeded maxNodes (${maxNodes})`)
    }
    const node = stack.pop()!
    switch (node.kind) {
      case 'atom':
      case 'param':
        break
      case 'call':
        indices.add(node.skillIndex)
        break
      case 'seq':
        stack.push(node.right, node.left)
        break
      case 'if_obs':
        stack.push(node.elseBranch, node.thenBranch)
        break
      case 'while_fuel':
        stack.push(node.body)
        break
      default:
        throw new RangeError(`Unsupported BranchSkillExpr kind: ${String((node as { kind?: unknown }).kind)}`)
    }
  }
  return indices
}

function remapCallIndicesAndBitDelta<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  indexMap: ReadonlyMap<number, number>,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): { readonly expr: BranchSkillExpr<Obs, Action>; readonly bitDelta: bigint } {
  let bitDelta = 0n
  let visitedNodes = 0

  const visit = (node: BranchSkillExpr<Obs, Action>, depth: number): BranchSkillExpr<Obs, Action> => {
    if (depth > maxDepth) {
      throw new RangeError(`remapCallIndicesAndBitDelta exceeded maxDepth (${maxDepth})`)
    }
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      throw new RangeError(`remapCallIndicesAndBitDelta exceeded maxNodes (${maxNodes})`)
    }
    switch (node.kind) {
      case 'atom':
        return { kind: 'atom', action: deepClonePlainData(node.action, maxDepth, maxNodes) }
      case 'param':
        return { kind: 'param', slot: node.slot }
      case 'call': {
        const mapped = indexMap.get(node.skillIndex)
        if (mapped === undefined) {
          throw new RangeError(`Unmapped call skillIndex during remap: ${node.skillIndex}`)
        }
        bitDelta += eliasGammaBits(BigInt(mapped)) - eliasGammaBits(BigInt(node.skillIndex))
        return { kind: 'call', skillIndex: mapped }
      }
      case 'seq':
        return {
          kind: 'seq',
          left: visit(node.left, depth + 1),
          right: visit(node.right, depth + 1),
        }
      case 'if_obs':
        return {
          kind: 'if_obs',
          expectedObservation: deepClonePlainData(node.expectedObservation, maxDepth, maxNodes),
          thenBranch: visit(node.thenBranch, depth + 1),
          elseBranch: visit(node.elseBranch, depth + 1),
        }
      case 'while_fuel':
        return {
          kind: 'while_fuel',
          guardObservation: deepClonePlainData(node.guardObservation, maxDepth, maxNodes),
          maxIterations: node.maxIterations,
          body: visit(node.body, depth + 1),
        }
      default:
        throw new RangeError(`Unsupported BranchSkillExpr kind: ${String((node as { kind?: unknown }).kind)}`)
    }
  }

  return { expr: visit(expr, 0), bitDelta }
}

function deepClonePlainDataWithBudget<T>(
  value: T,
  maxDepth: number,
  budget: VisitedNodeBudget,
  depth: number,
): T {
  if (depth > maxDepth) {
    throw new RangeError(`deepClonePlainData exceeded maxDepth (${maxDepth})`)
  }
  budget.count += 1
  if (budget.count > budget.maxNodes) {
    throw new RangeError(`deepClonePlainData exceeded maxNodes (${budget.maxNodes})`)
  }
  if (value === null || typeof value === 'boolean' || typeof value === 'string') {
    return value
  }
  if (typeof value === 'number') {
    if (!Number.isFinite(value) || Object.is(value, -0)) {
      throw new RangeError(`Non-finite or -0 number forbidden in plain JSON data`)
    }
    return value
  }
  if (Array.isArray(value)) {
    const out: unknown[] = []
    for (let index = 0; index < value.length; index += 1) {
      if (!Object.prototype.hasOwnProperty.call(value, index)) {
        throw new RangeError(`Sparse array slot at index ${index} forbidden in plain JSON data`)
      }
      out.push(deepClonePlainDataWithBudget(value[index], maxDepth, budget, depth + 1))
    }
    return out as unknown as T
  }
  if (isPlainRecord(value)) {
    const out: Record<string, unknown> = {}
    const keys = Object.keys(value)
    for (let index = 0; index < keys.length; index += 1) {
      const key = keys[index]!
      if (key === '__proto__') {
        throw new RangeError(`Forbidden own key '__proto__' in plain JSON data`)
      }
      const field = value[key]
      if (field === undefined) {
        throw new RangeError(`Undefined property '${key}' forbidden in plain JSON data`)
      }
      Object.defineProperty(out, key, {
        value: deepClonePlainDataWithBudget(field, maxDepth, budget, depth + 1),
        enumerable: true,
        writable: true,
        configurable: true,
      })
    }
    return out as T
  }
  throw new RangeError(`Non-plain value of type '${typeof value}' forbidden in plain JSON data`)
}

function deepClonePlainData<T>(
  value: T,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): T {
  return deepClonePlainDataWithBudget(value, maxDepth, { count: 0, maxNodes }, 0)
}

function cloneBranchSkillExpr<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): BranchSkillExpr<Obs, Action> {
  const budget: VisitedNodeBudget = { count: 0, maxNodes }

  const cloneNode = (
    node: BranchSkillExpr<Obs, Action>,
    depth: number,
  ): BranchSkillExpr<Obs, Action> => {
    if (depth > maxDepth) {
      throw new RangeError(`cloneBranchSkillExpr exceeded maxDepth (${maxDepth})`)
    }
    budget.count += 1
    if (budget.count > budget.maxNodes) {
      throw new RangeError(`cloneBranchSkillExpr exceeded maxNodes (${budget.maxNodes})`)
    }
    switch (node.kind) {
      case 'atom':
        return {
          kind: 'atom',
          action: deepClonePlainDataWithBudget(node.action, maxDepth, budget, depth + 1),
        }
      case 'param':
        assertSafeNonNegativeInteger(node.slot, 'param.slot')
        return { kind: 'param', slot: node.slot }
      case 'call':
        assertSafeNonNegativeInteger(node.skillIndex, 'call.skillIndex')
        return { kind: 'call', skillIndex: node.skillIndex }
      case 'seq':
        return {
          kind: 'seq',
          left: cloneNode(node.left, depth + 1),
          right: cloneNode(node.right, depth + 1),
        }
      case 'if_obs':
        return {
          kind: 'if_obs',
          expectedObservation: deepClonePlainDataWithBudget(
            node.expectedObservation,
            maxDepth,
            budget,
            depth + 1,
          ),
          thenBranch: cloneNode(node.thenBranch, depth + 1),
          elseBranch: cloneNode(node.elseBranch, depth + 1),
        }
      case 'while_fuel':
        assertNonNegativeBigInt(node.maxIterations, 'while_fuel.maxIterations')
        return {
          kind: 'while_fuel',
          guardObservation: deepClonePlainDataWithBudget(
            node.guardObservation,
            maxDepth,
            budget,
            depth + 1,
          ),
          maxIterations: node.maxIterations,
          body: cloneNode(node.body, depth + 1),
        }
      default:
        throw new RangeError(
          `Unsupported BranchSkillExpr kind in cloneBranchSkillExpr: ${String((node as { kind?: unknown }).kind)}`,
        )
    }
  }

  return cloneNode(expr, 0)
}

function clonePredicateSpec(
  spec: ObservationPredicateSpec,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): ObservationPredicateSpec {
  let visitedNodes = 0

  const cloneNode = (node: ObservationPredicateSpec, depth: number): ObservationPredicateSpec => {
    if (depth > maxDepth) {
      throw new RangeError(`clonePredicateSpec exceeded maxDepth (${maxDepth})`)
    }
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      throw new RangeError(`clonePredicateSpec exceeded maxNodes (${maxNodes})`)
    }
    switch (node.kind) {
      case 'equals':
        return { kind: 'equals', expected: node.expected }
      case 'contains_token':
        return { kind: 'contains_token', token: node.token }
      case 'slot_equals':
        return { kind: 'slot_equals', slot: node.slot, expected: node.expected }
      case 'not':
        return { kind: 'not', inner: cloneNode(node.inner, depth + 1) }
      case 'and':
        return {
          kind: 'and',
          left: cloneNode(node.left, depth + 1),
          right: cloneNode(node.right, depth + 1),
        }
      case 'or':
        return {
          kind: 'or',
          left: cloneNode(node.left, depth + 1),
          right: cloneNode(node.right, depth + 1),
        }
      default:
        throw new RangeError(
          `Unsupported ObservationPredicateSpec kind in clonePredicateSpec: ${String((node as { kind?: unknown }).kind)}`,
        )
    }
  }

  return cloneNode(spec, 0)
}

function cloneStoredSkill<Obs, Action>(
  skill: StoredVerifiedSkill<Obs, Action>,
): StoredVerifiedSkill<Obs, Action> {
  return {
    id: skill.id,
    familyId: skill.familyId,
    kind: skill.kind,
    expr: cloneBranchSkillExpr(skill.expr),
    parameterCount: skill.parameterCount,
    descriptionBits: skill.descriptionBits,
    verifiedOnTasks: [...skill.verifiedOnTasks],
    origin: skill.origin,
  }
}

function cloneActivePredicate(predicate: ActiveObservationPredicate): ActiveObservationPredicate {
  return {
    id: predicate.id,
    familyId: predicate.familyId,
    spec: clonePredicateSpec(predicate.spec),
  }
}

function cloneTelemetry(telemetry: SkillStoreTelemetry): SkillStoreTelemetry {
  return {
    oracleCallsSaved: telemetry.oracleCallsSaved,
    verifiedSolves: telemetry.verifiedSolves,
    staleEvictions: telemetry.staleEvictions,
  }
}

function extractTrailingSequenceNumber(id: string): bigint {
  const match = TRAILING_DIGITS_REGEX.exec(id)
  if (match === null || match[1] === undefined) {
    return 0n
  }
  return BigInt(match[1])
}

function validateAndMeasureProposerResponse<Obs, Action>(
  response: ProposerResponse<Obs, Action>,
): bigint {
  if (!isPlainRecord(response)) {
    throw new RangeError('Proposer response must be a plain object')
  }
  assertNonNegativeBigInt(response.tokensUsed, 'response.tokensUsed')
  if (!isDenseArray(response.candidates)) {
    throw new RangeError('response.candidates must be a dense array')
  }
  let sumReportedTokens = 0n
  for (let index = 0; index < response.candidates.length; index += 1) {
    const candidate = response.candidates[index]
    if (!isPlainRecord(candidate)) {
      throw new RangeError(`response.candidates[${index}] must be a plain object`)
    }
    assertNonNegativeBigInt(
      candidate.reportedTokens as bigint,
      `response.candidates[${index}].reportedTokens`,
    )
    sumReportedTokens += candidate.reportedTokens as bigint
  }
  return response.tokensUsed >= sumReportedTokens ? response.tokensUsed : sumReportedTokens
}

/* ============================================================================
 * 7. Pure-Integer FIPS-180-4 SHA-256 (Zero External Dependencies, Zero Floats)
 * ========================================================================== */

const SHA256_INITIAL_HASH: readonly number[] = [
  0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
  0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
]

const SHA256_ROUND_CONSTANTS: readonly number[] = [
  0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
  0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
  0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
  0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
  0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
  0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
  0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
  0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
]

function rotr32(value: number, bits: number): number {
  return ((value >>> bits) | (value << (32 - bits))) >>> 0
}

function encodeUtf8Bytes(text: string): number[] {
  const bytes: number[] = []
  for (let index = 0; index < text.length; index += 1) {
    const codeUnit = text.charCodeAt(index)
    if (codeUnit < 0x80) {
      bytes.push(codeUnit)
    } else if (codeUnit < 0x800) {
      bytes.push(0xc0 | (codeUnit >>> 6), 0x80 | (codeUnit & 0x3f))
    } else if (codeUnit >= 0xd800 && codeUnit <= 0xdbff && index + 1 < text.length) {
      const low = text.charCodeAt(index + 1)
      if (low >= 0xdc00 && low <= 0xdfff) {
        const codePoint = 0x10000 + (((codeUnit - 0xd800) << 10) | (low - 0xdc00))
        bytes.push(
          0xf0 | (codePoint >>> 18),
          0x80 | ((codePoint >>> 12) & 0x3f),
          0x80 | ((codePoint >>> 6) & 0x3f),
          0x80 | (codePoint & 0x3f),
        )
        index += 1
      } else {
        bytes.push(0xef, 0xbf, 0xbd)
      }
    } else if (codeUnit >= 0xd800 && codeUnit <= 0xdfff) {
      bytes.push(0xef, 0xbf, 0xbd)
    } else {
      bytes.push(
        0xe0 | (codeUnit >>> 12),
        0x80 | ((codeUnit >>> 6) & 0x3f),
        0x80 | (codeUnit & 0x3f),
      )
    }
  }
  return bytes
}

function uint32ToHex8(word: number): string {
  const raw = (word >>> 0).toString(16)
  return raw.length >= 8 ? raw : '0'.repeat(8 - raw.length) + raw
}

/**
 * Pure-integer FIPS-180-4 SHA-256 over UTF-8 encoded `text`.
 * Zero external imports, zero floating-point operations, zero `Math.*`.
 */
export function sha256HexUtf8(text: string): string {
  const bytes = encodeUtf8Bytes(text)
  const bitLength = BigInt(bytes.length) * 8n

  bytes.push(0x80)
  while (bytes.length % 64 !== 56) {
    bytes.push(0)
  }
  for (let shift = 56n; shift >= 0n; shift -= 8n) {
    bytes.push(Number((bitLength >> shift) & 0xffn))
  }

  let h0 = SHA256_INITIAL_HASH[0]!
  let h1 = SHA256_INITIAL_HASH[1]!
  let h2 = SHA256_INITIAL_HASH[2]!
  let h3 = SHA256_INITIAL_HASH[3]!
  let h4 = SHA256_INITIAL_HASH[4]!
  let h5 = SHA256_INITIAL_HASH[5]!
  let h6 = SHA256_INITIAL_HASH[6]!
  let h7 = SHA256_INITIAL_HASH[7]!

  const schedule = new Uint32Array(64)

  for (let offset = 0; offset < bytes.length; offset += 64) {
    for (let wordIndex = 0; wordIndex < 16; wordIndex += 1) {
      const base = offset + wordIndex * 4
      schedule[wordIndex] =
        ((bytes[base]! << 24) |
          (bytes[base + 1]! << 16) |
          (bytes[base + 2]! << 8) |
          bytes[base + 3]!) >>>
        0
    }

    for (let wordIndex = 16; wordIndex < 64; wordIndex += 1) {
      const w15 = schedule[wordIndex - 15]!
      const w2 = schedule[wordIndex - 2]!
      const s0 = (rotr32(w15, 7) ^ rotr32(w15, 18) ^ (w15 >>> 3)) >>> 0
      const s1 = (rotr32(w2, 17) ^ rotr32(w2, 19) ^ (w2 >>> 10)) >>> 0
      schedule[wordIndex] =
        (schedule[wordIndex - 16]! + s0 + schedule[wordIndex - 7]! + s1) >>> 0
    }

    let a = h0
    let b = h1
    let c = h2
    let d = h3
    let e = h4
    let f = h5
    let g = h6
    let h = h7

    for (let round = 0; round < 64; round += 1) {
      const upperSigma1 = (rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25)) >>> 0
      const ch = ((e & f) ^ (~e & g)) >>> 0
      const temp1 =
        (h + upperSigma1 + ch + SHA256_ROUND_CONSTANTS[round]! + schedule[round]!) >>> 0
      const upperSigma0 = (rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22)) >>> 0
      const maj = ((a & b) ^ (a & c) ^ (b & c)) >>> 0
      const temp2 = (upperSigma0 + maj) >>> 0

      h = g
      g = f
      f = e
      e = (d + temp1) >>> 0
      d = c
      c = b
      b = a
      a = (temp1 + temp2) >>> 0
    }

    h0 = (h0 + a) >>> 0
    h1 = (h1 + b) >>> 0
    h2 = (h2 + c) >>> 0
    h3 = (h3 + d) >>> 0
    h4 = (h4 + e) >>> 0
    h5 = (h5 + f) >>> 0
    h6 = (h6 + g) >>> 0
    h7 = (h7 + h) >>> 0
  }

  return (
    uint32ToHex8(h0) +
    uint32ToHex8(h1) +
    uint32ToHex8(h2) +
    uint32ToHex8(h3) +
    uint32ToHex8(h4) +
    uint32ToHex8(h5) +
    uint32ToHex8(h6) +
    uint32ToHex8(h7)
  )
}

/* ============================================================================
 * 8. Observation Predicate Evaluation & Alias Contradiction Refinement
 * ========================================================================== */

/**
 * Validate structural integrity of an untrusted `ObservationPredicateSpec` (fail-closed,
 * depth-capped and total-visited-node-capped against cycles and shared-reference DAGs).
 */
export function isValidObservationPredicateSpec(
  value: unknown,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): value is ObservationPredicateSpec {
  if (!isSafeNonNegativeInteger(maxDepth) || !isSafeNonNegativeInteger(maxNodes) || maxNodes < 1) {
    throw new RangeError('maxDepth must be >= 0 and maxNodes must be >= 1')
  }

  let visitedNodes = 0

  const visit = (node: unknown, depth: number): boolean => {
    if (depth > maxDepth) {
      return false
    }
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      return false
    }
    if (!isPlainRecord(node)) {
      return false
    }
    switch (node.kind) {
      case 'equals':
        return hasExactKeys(node, ['kind', 'expected']) && typeof node.expected === 'string'
      case 'contains_token':
        return hasExactKeys(node, ['kind', 'token']) && typeof node.token === 'string'
      case 'slot_equals':
        return (
          hasExactKeys(node, ['kind', 'slot', 'expected']) &&
          typeof node.slot === 'string' &&
          typeof node.expected === 'string'
        )
      case 'not':
        return hasExactKeys(node, ['kind', 'inner']) && visit(node.inner, depth + 1)
      case 'and':
      case 'or':
        return (
          hasExactKeys(node, ['kind', 'left', 'right']) &&
          visit(node.left, depth + 1) &&
          visit(node.right, depth + 1)
        )
      default:
        return false
    }
  }

  return visit(value, 0)
}

/**
 * Pure-discrete deterministic evaluator for `ObservationPredicateSpec` over raw text and
 * extracted coarse slots (zero `eval`, zero arbitrary JS execution, bounded by `maxDepth`
 * and shared visited-node cap `maxNodes`).
 */
export function evaluateObservationPredicateSpec(
  rawText: string,
  slots: Readonly<Record<string, string>>,
  spec: ObservationPredicateSpec,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): boolean {
  if (!isSafeNonNegativeInteger(maxDepth) || !isSafeNonNegativeInteger(maxNodes) || maxNodes < 1) {
    throw new RangeError('maxDepth must be >= 0 and maxNodes must be >= 1')
  }

  let visitedNodes = 0

  const evaluate = (node: ObservationPredicateSpec, depth: number): boolean => {
    if (depth > maxDepth) {
      throw new RangeError(`ObservationPredicateSpec exceeded maxDepth (${maxDepth})`)
    }
    visitedNodes += 1
    if (visitedNodes > maxNodes) {
      throw new RangeError(`ObservationPredicateSpec exceeded maxNodes (${maxNodes})`)
    }
    switch (node.kind) {
      case 'equals':
        return rawText === node.expected
      case 'contains_token':
        return node.token.length > 0 && rawText.includes(node.token)
      case 'slot_equals':
        return (
          Object.prototype.hasOwnProperty.call(slots, node.slot) &&
          slots[node.slot] === node.expected
        )
      case 'not':
        return !evaluate(node.inner, depth + 1)
      case 'and':
        return evaluate(node.left, depth + 1) && evaluate(node.right, depth + 1)
      case 'or':
        return evaluate(node.left, depth + 1) || evaluate(node.right, depth + 1)
      default:
        throw new RangeError(`Unsupported ObservationPredicateSpec kind: ${String((node as { kind?: unknown }).kind)}`)
    }
  }

  return evaluate(spec, 0)
}

/**
 * Deterministically serialize coarse slot key-value records into a canonical signature string.
 */
export function serializeCoarseSlots(slots: Readonly<Record<string, string>>): string {
  const keys = Object.keys(slots).sort()
  const pairs: Array<readonly [string, string]> = []
  for (let index = 0; index < keys.length; index += 1) {
    const key = keys[index]!
    pairs.push([key, slots[key]!])
  }
  return JSON.stringify(pairs)
}

/**
 * Compute the refined discrete observation string for `state` by combining coarse slots
 * with all active verified predicates for `familyId`.
 */
export function extractRefinedObservation<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  state: S,
  activePredicates: readonly ActiveObservationPredicate[],
  familyId?: string,
): string {
  const raw = env.observeRaw(state)
  const coarse = serializeCoarseSlots(env.extractCoarseSlots(raw))
  const relevant: ActiveObservationPredicate[] = []
  for (let index = 0; index < activePredicates.length; index += 1) {
    const pred = activePredicates[index]!
    if (familyId === undefined || pred.familyId === familyId) {
      relevant.push(pred)
    }
  }
  if (relevant.length === 0) {
    return `coarse:${coarse}`
  }
  const bits: string[] = []
  for (let index = 0; index < relevant.length; index += 1) {
    const pred = relevant[index]!
    const value = env.evaluatePredicateSpec(raw, pred.spec) ? '1' : '0'
    bits.push(`${pred.id}=${value}`)
  }
  return `coarse:${coarse}|pred:${bits.join(',')}`
}

/**
 * Detect the first aliasing contradiction among observed `(rawObservation, coarseSignature,
 * actionTaken, outcomeSignature)` transition samples: identical coarse signature and identical
 * action producing strictly different outcomes.
 */
export function detectAliasContradiction<RawObs, Action>(
  familyId: string,
  samples: readonly AliasContradictionSample<RawObs, Action>[],
  encodeAction?: (action: Action) => string,
): AliasContradictionWitness<RawObs, Action> | undefined {
  for (let leftIndex = 0; leftIndex < samples.length; leftIndex += 1) {
    const left = samples[leftIndex]!
    const leftActionKey = actionKeyOf(left.actionTaken, encodeAction)
    for (let rightIndex = leftIndex + 1; rightIndex < samples.length; rightIndex += 1) {
      const right = samples[rightIndex]!
      if (
        left.coarseSignature === right.coarseSignature &&
        actionKeyOf(right.actionTaken, encodeAction) === leftActionKey &&
        left.outcomeSignature !== right.outcomeSignature
      ) {
        return {
          familyId,
          coarseSignature: left.coarseSignature,
          rawObservationA: left.rawObservation,
          rawObservationB: right.rawObservation,
          actionTaken: left.actionTaken,
          outcomeSignatureA: left.outcomeSignature,
          outcomeSignatureB: right.outcomeSignature,
        }
      }
    }
  }
  return undefined
}

/**
 * Deterministically verify that a proposed `ObservationPredicateSpec` is structurally valid
 * (within `maxNodes`) and strictly separates two aliased raw observations
 * (`pred(rawA) !== pred(rawB)`).
 */
export function verifyPredicateSeparatesAlias<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  witness: AliasContradictionWitness<RawObs, Action>,
  spec: ObservationPredicateSpec,
  maxNodes: number = MAX_ACCEPTED_PREDICATE_NODES,
): boolean {
  if (!isValidObservationPredicateSpec(spec, MAX_RECURSION_DEPTH, maxNodes)) {
    return false
  }
  const valueA = env.evaluatePredicateSpec(witness.rawObservationA, spec)
  const valueB = env.evaluatePredicateSpec(witness.rawObservationB, spec)
  return valueA !== valueB
}

/* ============================================================================
 * 9. Exact Joint Oracle/Token + Local Execution Budget Billing (Theorem 28)
 * ========================================================================== */

/**
 * Exact `bigint` joint weighted cost:
 * `oracleCallWeight * oracleCalls + tokenWeight * tokensUsed + localStepWeight * localSteps`.
 */
export function computeJointWeightedCost(
  weights: JointCostWeights,
  oracleCalls: bigint,
  tokensUsed: bigint,
  localSteps: bigint,
): bigint {
  assertValidWeights(weights)
  assertNonNegativeBigInt(oracleCalls, 'oracleCalls')
  assertNonNegativeBigInt(tokensUsed, 'tokensUsed')
  assertNonNegativeBigInt(localSteps, 'localSteps')

  return (
    weights.oracleCallWeight * oracleCalls +
    weights.tokenWeight * tokensUsed +
    weights.localStepWeight * localSteps
  )
}

/**
 * Exact idealized closed-form comparison of raw per-task prompting vs. cached firewall
 * execution (known arguments, zero screening/trial overhead) matching Lean Theorem 28
 * Part 3 (`rawProposerTotalCost` vs. `cachedFirewallTotalCost`) bit-for-bit.
 *
 * When `initialOracleCalls = 1n`, `taskCount >= 2n`, and
 * `weights.oracleCallWeight + weights.tokenWeight * tokensPerCall >= 1n`,
 * `cachedTotalWeightedCost < rawTotalWeightedCost` holds unconditionally.
 */
export function computeRawVsCachedOracleSavings(
  weights: JointCostWeights,
  taskCount: bigint,
  tokensPerCall: bigint,
  planSteps: bigint,
  initialOracleCalls: bigint = 1n,
): RawVsCachedOracleSavingsReport {
  assertValidWeights(weights)
  assertPositiveBigInt(taskCount, 'taskCount')
  assertNonNegativeBigInt(tokensPerCall, 'tokensPerCall')
  assertNonNegativeBigInt(planSteps, 'planSteps')
  assertNonNegativeBigInt(initialOracleCalls, 'initialOracleCalls')

  const rawOracleCalls = taskCount
  const cachedOracleCalls = initialOracleCalls
  const oracleCallsSaved = rawOracleCalls - cachedOracleCalls
  const rawTokensUsed = taskCount * tokensPerCall
  const cachedTokensUsed = initialOracleCalls * tokensPerCall

  const perOracleCost = weights.oracleCallWeight + weights.tokenWeight * tokensPerCall
  const perTaskLocalCost = weights.localStepWeight * planSteps
  const rawTotalWeightedCost = taskCount * (perOracleCost + perTaskLocalCost)
  const cachedTotalWeightedCost = initialOracleCalls * perOracleCost + taskCount * perTaskLocalCost
  const weightedCostSaved = rawTotalWeightedCost - cachedTotalWeightedCost

  return {
    taskCount,
    rawOracleCalls,
    cachedOracleCalls,
    oracleCallsSaved,
    rawTokensUsed,
    cachedTokensUsed,
    rawTotalWeightedCost,
    cachedTotalWeightedCost,
    weightedCostSaved,
    strictlyCheaper: cachedTotalWeightedCost < rawTotalWeightedCost,
  }
}

/* ============================================================================
 * 10. Canonical JSON Codec & Content-Addressed Persistent Skill Store
 * ========================================================================== */

function canonicalizeJsonValue(
  value: unknown,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_STORE_JSON_NODES,
): string {
  const budget: VisitedNodeBudget = { count: 0, maxNodes }

  const visit = (node: unknown, depth: number): string => {
    if (depth > maxDepth) {
      throw new RangeError(`canonicalizeJsonValue exceeded maxDepth (${maxDepth})`)
    }
    budget.count += 1
    if (budget.count > budget.maxNodes) {
      throw new RangeError(`canonicalizeJsonValue exceeded maxNodes (${budget.maxNodes})`)
    }
    if (node === null || typeof node === 'boolean' || typeof node === 'string') {
      return JSON.stringify(node)
    }
    if (typeof node === 'number') {
      if (!Number.isFinite(node) || Object.is(node, -0)) {
        throw new RangeError('Non-finite or -0 number forbidden in canonical JSON payload')
      }
      return JSON.stringify(node)
    }
    if (Array.isArray(node)) {
      const items: string[] = []
      for (let index = 0; index < node.length; index += 1) {
        if (!Object.prototype.hasOwnProperty.call(node, index)) {
          throw new RangeError(`Sparse array slot at index ${index} forbidden in canonical JSON`)
        }
        items.push(visit(node[index], depth + 1))
      }
      return `[${items.join(',')}]`
    }
    if (isPlainRecord(node)) {
      const keys = Object.keys(node).sort()
      const entries: string[] = []
      for (let index = 0; index < keys.length; index += 1) {
        const key = keys[index]!
        if (key === '__proto__') {
          throw new RangeError("Forbidden own key '__proto__' in canonical JSON payload")
        }
        const fieldValue = node[key]
        if (fieldValue === undefined) {
          throw new RangeError(`Undefined property '${key}' is forbidden in canonical JSON payload`)
        }
        entries.push(`${JSON.stringify(key)}:${visit(fieldValue, depth + 1)}`)
      }
      return `{${entries.join(',')}}`
    }
    throw new RangeError(`Non-JSON value encountered in canonicalizeJsonValue: ${typeof node}`)
  }

  return visit(value, 0)
}

function encodeBranchSkillExprJson<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): Record<string, unknown> {
  const budget: VisitedNodeBudget = { count: 0, maxNodes }

  const encode = (
    node: BranchSkillExpr<Obs, Action>,
    depth: number,
  ): Record<string, unknown> => {
    if (depth > maxDepth) {
      throw new RangeError(`encodeBranchSkillExprJson exceeded maxDepth (${maxDepth})`)
    }
    budget.count += 1
    if (budget.count > budget.maxNodes) {
      throw new RangeError(`encodeBranchSkillExprJson exceeded maxNodes (${budget.maxNodes})`)
    }
    switch (node.kind) {
      case 'atom':
        return {
          kind: 'atom',
          action: deepClonePlainDataWithBudget(node.action, maxDepth, budget, depth + 1),
        }
      case 'seq':
        return {
          kind: 'seq',
          left: encode(node.left, depth + 1),
          right: encode(node.right, depth + 1),
        }
      case 'param':
        assertSafeNonNegativeInteger(node.slot, 'param.slot')
        return { kind: 'param', slot: node.slot }
      case 'call':
        assertSafeNonNegativeInteger(node.skillIndex, 'call.skillIndex')
        return { kind: 'call', skillIndex: node.skillIndex }
      case 'if_obs':
        return {
          kind: 'if_obs',
          expectedObservation: deepClonePlainDataWithBudget(
            node.expectedObservation,
            maxDepth,
            budget,
            depth + 1,
          ),
          thenBranch: encode(node.thenBranch, depth + 1),
          elseBranch: encode(node.elseBranch, depth + 1),
        }
      case 'while_fuel':
        assertNonNegativeBigInt(node.maxIterations, 'while_fuel.maxIterations')
        return {
          kind: 'while_fuel',
          guardObservation: deepClonePlainDataWithBudget(
            node.guardObservation,
            maxDepth,
            budget,
            depth + 1,
          ),
          maxIterations: node.maxIterations.toString(),
          body: encode(node.body, depth + 1),
        }
      default:
        throw new RangeError(
          `Unsupported BranchSkillExpr kind in encodeBranchSkillExprJson: ${String((node as { kind?: unknown }).kind)}`,
        )
    }
  }

  return encode(expr, 0)
}

function parseNonNegativeBigIntString(value: unknown): bigint | undefined {
  if (typeof value !== 'string' || !NON_NEGATIVE_INT_REGEX.test(value)) {
    return undefined
  }
  return BigInt(value)
}

function decodeBranchSkillExprJson<Obs, Action>(
  value: unknown,
  maxSkillIndex: number,
  maxDepth: number = MAX_RECURSION_DEPTH,
  maxNodes: number = MAX_AST_NODES,
): BranchSkillExpr<Obs, Action> | undefined {
  const budget: VisitedNodeBudget = { count: 0, maxNodes }

  const decode = (node: unknown, depth: number): BranchSkillExpr<Obs, Action> | undefined => {
    if (depth > maxDepth) {
      return undefined
    }
    budget.count += 1
    if (budget.count > budget.maxNodes) {
      return undefined
    }
    if (!isPlainRecord(node)) {
      return undefined
    }
    switch (node.kind) {
      case 'atom':
        if (
          !hasExactKeys(node, ['kind', 'action']) ||
          !isValidPlainJsonDataWithBudget(node.action, maxDepth, budget, depth + 1)
        ) {
          return undefined
        }
        return { kind: 'atom', action: node.action as Action }
      case 'seq': {
        if (!hasExactKeys(node, ['kind', 'left', 'right'])) {
          return undefined
        }
        const left = decode(node.left, depth + 1)
        const right = decode(node.right, depth + 1)
        if (left === undefined || right === undefined) {
          return undefined
        }
        return { kind: 'seq', left, right }
      }
      case 'param':
        if (!hasExactKeys(node, ['kind', 'slot']) || !isSafeNonNegativeInteger(node.slot)) {
          return undefined
        }
        return { kind: 'param', slot: node.slot }
      case 'call':
        if (
          !hasExactKeys(node, ['kind', 'skillIndex']) ||
          !isSafeNonNegativeInteger(node.skillIndex) ||
          node.skillIndex >= maxSkillIndex
        ) {
          return undefined
        }
        return { kind: 'call', skillIndex: node.skillIndex }
      case 'if_obs': {
        if (
          !hasExactKeys(node, ['kind', 'expectedObservation', 'thenBranch', 'elseBranch']) ||
          !isValidPlainJsonDataWithBudget(node.expectedObservation, maxDepth, budget, depth + 1)
        ) {
          return undefined
        }
        const thenBranch = decode(node.thenBranch, depth + 1)
        const elseBranch = decode(node.elseBranch, depth + 1)
        if (thenBranch === undefined || elseBranch === undefined) {
          return undefined
        }
        return {
          kind: 'if_obs',
          expectedObservation: node.expectedObservation as Obs,
          thenBranch,
          elseBranch,
        }
      }
      case 'while_fuel': {
        if (
          !hasExactKeys(node, ['kind', 'guardObservation', 'maxIterations', 'body']) ||
          !isValidPlainJsonDataWithBudget(node.guardObservation, maxDepth, budget, depth + 1)
        ) {
          return undefined
        }
        const maxIterations = parseNonNegativeBigIntString(node.maxIterations)
        const body = decode(node.body, depth + 1)
        if (maxIterations === undefined || body === undefined) {
          return undefined
        }
        return {
          kind: 'while_fuel',
          guardObservation: node.guardObservation as Obs,
          maxIterations,
          body,
        }
      }
      default:
        return undefined
    }
  }

  return decode(value, 0)
}

function validateStoredSkillInvariants<Obs, Action>(
  skill: unknown,
  libraryLength: number,
  indexLabel: string,
): string | undefined {
  if (!isPlainRecord(skill)) {
    return `${indexLabel} must be a plain object`
  }
  if (typeof skill.id !== 'string' || skill.id.length === 0) {
    return `${indexLabel}.id must be a non-empty string`
  }
  if (typeof skill.familyId !== 'string' || skill.familyId.length === 0) {
    return `${indexLabel}.familyId must be a non-empty string`
  }
  if (
    skill.kind !== 'concrete_plan' &&
    skill.kind !== 'parameterized_template' &&
    skill.kind !== 'branching_skill'
  ) {
    return `${indexLabel}.kind is invalid`
  }
  if (
    skill.origin !== 'proposer_verified' &&
    skill.origin !== 'anti_unified' &&
    skill.origin !== 'branch_synthesized'
  ) {
    return `${indexLabel}.origin is invalid`
  }
  if (!isSafeNonNegativeInteger(skill.parameterCount)) {
    return `${indexLabel}.parameterCount must be a non-negative safe integer`
  }
  if (typeof skill.descriptionBits !== 'bigint' || skill.descriptionBits < 1n) {
    return `${indexLabel}.descriptionBits must be a bigint >= 1`
  }
  if (!isDenseArray(skill.verifiedOnTasks)) {
    return `${indexLabel}.verifiedOnTasks must be a dense array`
  }
  for (let taskIndex = 0; taskIndex < skill.verifiedOnTasks.length; taskIndex += 1) {
    if (typeof skill.verifiedOnTasks[taskIndex] !== 'string') {
      return `${indexLabel}.verifiedOnTasks[${taskIndex}] must be a string`
    }
  }
  if (!isValidBranchSkillExpr(skill.expr, MAX_RECURSION_DEPTH, MAX_AST_NODES, libraryLength)) {
    return `${indexLabel}.expr failed AST validation or call index range check`
  }
  const typedExpr = skill.expr as BranchSkillExpr<Obs, Action>
  const inferredArity = inferExprParameterCount(typedExpr)
  if (skill.parameterCount !== inferredArity) {
    return `${indexLabel}.parameterCount (${skill.parameterCount}) !== inferred AST arity (${inferredArity})`
  }
  if (skill.kind === 'concrete_plan') {
    if (skill.parameterCount !== 0 || !isStraightLineAtomSeq(typedExpr)) {
      return `${indexLabel} with kind='concrete_plan' must contain only atom/seq nodes and parameterCount === 0`
    }
  }
  if (skill.kind === 'parameterized_template' && skill.parameterCount < 1) {
    return `${indexLabel} with kind='parameterized_template' must have parameterCount >= 1`
  }
  return undefined
}

function buildSerializableStorePayload<Obs, Action>(
  skills: readonly StoredVerifiedSkill<Obs, Action>[],
  predicates: readonly ActiveObservationPredicate[],
  telemetry: SkillStoreTelemetry,
): Record<string, unknown> {
  if (!isDenseArray(skills)) {
    throw new RangeError('store.skills must be a dense array')
  }
  if (!isDenseArray(predicates)) {
    throw new RangeError('store.predicates must be a dense array')
  }
  if (!isPlainRecord(telemetry)) {
    throw new RangeError('store.telemetry must be a plain object')
  }
  assertNonNegativeBigInt(telemetry.oracleCallsSaved, 'telemetry.oracleCallsSaved')
  assertNonNegativeBigInt(telemetry.verifiedSolves, 'telemetry.verifiedSolves')
  assertNonNegativeBigInt(telemetry.staleEvictions, 'telemetry.staleEvictions')

  const seenSkillIds = new Set<string>()
  const encodedSkills: Record<string, unknown>[] = []
  for (let index = 0; index < skills.length; index += 1) {
    const skill = skills[index]!
    const err = validateStoredSkillInvariants<Obs, Action>(skill, skills.length, `skills[${index}]`)
    if (err !== undefined) {
      throw new RangeError(err)
    }
    if (seenSkillIds.has(skill.id)) {
      throw new RangeError(`Duplicate skill.id in store: ${skill.id}`)
    }
    seenSkillIds.add(skill.id)
    encodedSkills.push({
      id: skill.id,
      familyId: skill.familyId,
      kind: skill.kind,
      expr: encodeBranchSkillExprJson(skill.expr),
      parameterCount: skill.parameterCount,
      descriptionBits: skill.descriptionBits.toString(),
      verifiedOnTasks: [...skill.verifiedOnTasks],
      origin: skill.origin,
    })
  }

  const seenPredicateIds = new Set<string>()
  const encodedPredicates: Record<string, unknown>[] = []
  for (let index = 0; index < predicates.length; index += 1) {
    const pred = predicates[index]
    if (!isPlainRecord(pred)) {
      throw new RangeError(`predicates[${index}] must be a plain object`)
    }
    if (typeof pred.id !== 'string' || pred.id.length === 0) {
      throw new RangeError(`predicates[${index}].id must be a non-empty string`)
    }
    if (typeof pred.familyId !== 'string' || pred.familyId.length === 0) {
      throw new RangeError(`predicates[${index}].familyId must be a non-empty string`)
    }
    if (seenPredicateIds.has(pred.id)) {
      throw new RangeError(`Duplicate predicate.id in store: ${pred.id}`)
    }
    if (!isValidObservationPredicateSpec(pred.spec, MAX_RECURSION_DEPTH, MAX_AST_NODES)) {
      throw new RangeError(`predicates[${index}].spec failed validation`)
    }
    seenPredicateIds.add(pred.id)
    encodedPredicates.push({
      id: pred.id,
      familyId: pred.familyId,
      spec: clonePredicateSpec(pred.spec),
    })
  }

  return {
    schemaVersion: 1,
    skills: encodedSkills,
    predicates: encodedPredicates,
    telemetry: {
      oracleCallsSaved: telemetry.oracleCallsSaved.toString(),
      verifiedSolves: telemetry.verifiedSolves.toString(),
      staleEvictions: telemetry.staleEvictions.toString(),
    },
  }
}

/**
 * Deterministically serialize a verified skill store to canonical JSON with an exact
 * pure-integer FIPS-180-4 SHA-256 content digest (`contentSha256`).
 * Validates all inputs (depth/node bounds, AST/kind/arity, plain JSON data, uniqueness)
 * BEFORE cloning so pathological inputs fail closed immediately with `RangeError`.
 */
export function serializeVerifiedSkillStore<Obs, Action>(input: {
  readonly skills: readonly StoredVerifiedSkill<Obs, Action>[]
  readonly predicates: readonly ActiveObservationPredicate[]
  readonly telemetry: SkillStoreTelemetry
}): SerializedSkillStoreEnvelope<Obs, Action> {
  if (!isPlainRecord(input)) {
    throw new RangeError('serializeVerifiedSkillStore input must be a plain object')
  }
  const payload = buildSerializableStorePayload(input.skills, input.predicates, input.telemetry)
  const canonicalPayload = canonicalizeJsonValue(payload)
  const contentSha256 = sha256HexUtf8(canonicalPayload)
  const fullEnvelope = {
    ...payload,
    contentSha256,
  }
  const json = canonicalizeJsonValue(fullEnvelope)

  // Deep-clone only after full validation so exported snapshot is deeply immutable
  const clonedSkills = input.skills.map((skill) => cloneStoredSkill(skill))
  const clonedPredicates = input.predicates.map((predicate) => cloneActivePredicate(predicate))
  const clonedTelemetry = cloneTelemetry(input.telemetry)

  const store: ContentAddressedSkillStore<Obs, Action> = {
    schemaVersion: 1,
    skills: clonedSkills,
    predicates: clonedPredicates,
    telemetry: clonedTelemetry,
    contentSha256,
  }
  return { json, contentSha256, store }
}

/**
 * Fail-closed deserializer for a SHA-256 content-addressed persistent skill store.
 * Rejects invalid JSON, invalid/wrong schema version, missing/extra fields, duplicate IDs,
 * inconsistent kind/AST/arity, out-of-range `call(skillIndex)`, invalid predicate specs,
 * or ANY single-bit payload/digest tamper (`digest_mismatch`).
 */
export function loadVerifiedSkillStore<Obs, Action>(
  json: string,
): LoadVerifiedSkillStoreResult<Obs, Action> {
  let parsed: unknown
  try {
    parsed = JSON.parse(json)
  } catch (error) {
    return {
      ok: false,
      reason: 'invalid_json',
      detail: `JSON parse failed: ${String(error)}`,
    }
  }

  if (
    !isPlainRecord(parsed) ||
    !hasExactKeys(parsed, ['schemaVersion', 'skills', 'predicates', 'telemetry', 'contentSha256'])
  ) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: 'Store envelope must be an object with exact required top-level keys',
    }
  }

  if (parsed.schemaVersion !== 1) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: `Unsupported schemaVersion: ${String(parsed.schemaVersion)}`,
    }
  }

  if (typeof parsed.contentSha256 !== 'string' || !SHA256_HEX_REGEX.test(parsed.contentSha256)) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: 'contentSha256 must be a 64-character lowercase hexadecimal string',
    }
  }

  if (!Array.isArray(parsed.skills) || !Array.isArray(parsed.predicates)) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: 'skills and predicates must be arrays',
    }
  }

  if (
    !isPlainRecord(parsed.telemetry) ||
    !hasExactKeys(parsed.telemetry, ['oracleCallsSaved', 'verifiedSolves', 'staleEvictions'])
  ) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: 'telemetry must have exact keys oracleCallsSaved, verifiedSolves, staleEvictions',
    }
  }

  const oracleCallsSaved = parseNonNegativeBigIntString(parsed.telemetry.oracleCallsSaved)
  const verifiedSolves = parseNonNegativeBigIntString(parsed.telemetry.verifiedSolves)
  const staleEvictions = parseNonNegativeBigIntString(parsed.telemetry.staleEvictions)
  if (
    oracleCallsSaved === undefined ||
    verifiedSolves === undefined ||
    staleEvictions === undefined
  ) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: 'telemetry counters must be non-negative decimal integer strings',
    }
  }

  const libraryLength = parsed.skills.length
  const seenSkillIds = new Set<string>()
  const decodedSkills: StoredVerifiedSkill<Obs, Action>[] = []
  for (let index = 0; index < libraryLength; index += 1) {
    const rawSkill = parsed.skills[index]
    if (
      !isPlainRecord(rawSkill) ||
      !hasExactKeys(rawSkill, [
        'id',
        'familyId',
        'kind',
        'expr',
        'parameterCount',
        'descriptionBits',
        'verifiedOnTasks',
        'origin',
      ])
    ) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `skills[${index}] failed exact key validation`,
      }
    }
    const descriptionBits = parseNonNegativeBigIntString(rawSkill.descriptionBits)
    if (descriptionBits === undefined || descriptionBits < 1n) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `skills[${index}].descriptionBits must be a positive decimal integer string`,
      }
    }
    if (!isSafeNonNegativeInteger(rawSkill.parameterCount)) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `skills[${index}].parameterCount must be a non-negative safe integer`,
      }
    }
    if (!Array.isArray(rawSkill.verifiedOnTasks)) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `skills[${index}].verifiedOnTasks must be an array`,
      }
    }
    const verifiedOnTasks: string[] = []
    for (let taskIndex = 0; taskIndex < rawSkill.verifiedOnTasks.length; taskIndex += 1) {
      const taskId = rawSkill.verifiedOnTasks[taskIndex]
      if (typeof taskId !== 'string') {
        return {
          ok: false,
          reason: 'invalid_schema',
          detail: `skills[${index}].verifiedOnTasks[${taskIndex}] must be a string`,
        }
      }
      verifiedOnTasks.push(taskId)
    }
    const expr = decodeBranchSkillExprJson<Obs, Action>(rawSkill.expr, libraryLength)
    if (expr === undefined) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `skills[${index}].expr is invalid or contains out-of-range call index`,
      }
    }
    const decodedSkill: StoredVerifiedSkill<Obs, Action> = {
      id: rawSkill.id as string,
      familyId: rawSkill.familyId as string,
      kind: rawSkill.kind as StoredSkillKind,
      expr,
      parameterCount: rawSkill.parameterCount,
      descriptionBits,
      verifiedOnTasks,
      origin: rawSkill.origin as StoredSkillOrigin,
    }
    const invariantErr = validateStoredSkillInvariants<Obs, Action>(
      decodedSkill,
      libraryLength,
      `skills[${index}]`,
    )
    if (invariantErr !== undefined) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: invariantErr,
      }
    }
    if (seenSkillIds.has(decodedSkill.id)) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `Duplicate skill.id in store: ${decodedSkill.id}`,
      }
    }
    seenSkillIds.add(decodedSkill.id)
    decodedSkills.push(decodedSkill)
  }

  const seenPredicateIds = new Set<string>()
  const decodedPredicates: ActiveObservationPredicate[] = []
  for (let index = 0; index < parsed.predicates.length; index += 1) {
    const rawPred = parsed.predicates[index]
    if (
      !isPlainRecord(rawPred) ||
      !hasExactKeys(rawPred, ['id', 'familyId', 'spec']) ||
      typeof rawPred.id !== 'string' ||
      rawPred.id.length === 0 ||
      typeof rawPred.familyId !== 'string' ||
      rawPred.familyId.length === 0 ||
      !isValidObservationPredicateSpec(rawPred.spec, MAX_RECURSION_DEPTH, MAX_AST_NODES)
    ) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `predicates[${index}] failed schema validation`,
      }
    }
    if (seenPredicateIds.has(rawPred.id)) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `Duplicate predicate.id in store: ${rawPred.id}`,
      }
    }
    seenPredicateIds.add(rawPred.id)
    decodedPredicates.push({
      id: rawPred.id,
      familyId: rawPred.familyId,
      spec: clonePredicateSpec(rawPred.spec),
    })
  }

  const telemetry: SkillStoreTelemetry = {
    oracleCallsSaved,
    verifiedSolves,
    staleEvictions,
  }

  let canonicalPayload: string
  try {
    canonicalPayload = canonicalizeJsonValue(
      buildSerializableStorePayload(decodedSkills, decodedPredicates, telemetry),
    )
  } catch (error) {
    return {
      ok: false,
      reason: 'invalid_schema',
      detail: `Failed canonicalization: ${String(error)}`,
    }
  }

  const recomputedSha256 = sha256HexUtf8(canonicalPayload)
  if (recomputedSha256 !== parsed.contentSha256) {
    return {
      ok: false,
      reason: 'digest_mismatch',
      detail: `SHA-256 mismatch: expected ${parsed.contentSha256}, computed ${recomputedSha256}`,
    }
  }

  return {
    ok: true,
    store: {
      schemaVersion: 1,
      skills: decodedSkills,
      predicates: decodedPredicates,
      telemetry,
      contentSha256: recomputedSha256,
    },
  }
}

/* ============================================================================
 * 11. Sealed Safe Plan & Branch-Skill Verification + Monotone Holdout Gate
 * ========================================================================== */

/**
 * Verify a proposed flat action sequence against `env` while enforcing pre-execution
 * `isActionSafe(state, action)` BEFORE calling `actionsFor` and `problem.step`, action
 * admissibility, viability at every state, step budget cap, and exact goal reachability.
 */
export function verifySafeActionPlan<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  actions: readonly Action[],
  maxSteps: bigint,
): SafePlanVerificationResult<S, Action> {
  assertNonNegativeBigInt(maxSteps, 'maxSteps')

  const { problem, isActionSafe } = env
  const isViable = problem.isViable ?? (() => true)

  let currentState = problem.initialState
  let totalCost = 0n
  let stepsExecuted = 0n

  if (!isViable(currentState)) {
    return {
      valid: false,
      reachedGoal: false,
      finalState: currentState,
      totalCost,
      stepsExecuted,
      unsafeActionBlocked: false,
      failureReason: 'non_viable_initial',
    }
  }

  for (let index = 0; index < actions.length; index += 1) {
    const action = actions[index]!
    if (!isActionSafe(currentState, action)) {
      return {
        valid: false,
        reachedGoal: false,
        finalState: currentState,
        totalCost,
        stepsExecuted,
        unsafeActionBlocked: true,
        blockedAction: action,
        failureReason: 'unsafe_action_blocked',
      }
    }
    if (stepsExecuted >= maxSteps) {
      return {
        valid: false,
        reachedGoal: false,
        finalState: currentState,
        totalCost,
        stepsExecuted,
        unsafeActionBlocked: false,
        failureReason: 'step_budget_exhausted',
      }
    }
    const admissible = problem.actionsFor(currentState)
    if (!isActionAdmissible(action, admissible, problem.encodeAction)) {
      return {
        valid: false,
        reachedGoal: false,
        finalState: currentState,
        totalCost,
        stepsExecuted,
        unsafeActionBlocked: false,
        failureReason: 'illegal_action',
      }
    }
    const transition = problem.step(currentState, action)
    if (transition === undefined) {
      return {
        valid: false,
        reachedGoal: false,
        finalState: currentState,
        totalCost,
        stepsExecuted,
        unsafeActionBlocked: false,
        failureReason: 'illegal_action',
      }
    }
    assertNonNegativeBigInt(transition.cost, 'transition.cost')
    stepsExecuted += 1n
    totalCost += transition.cost
    currentState = transition.nextState
    if (!isViable(currentState)) {
      return {
        valid: false,
        reachedGoal: false,
        finalState: currentState,
        totalCost,
        stepsExecuted,
        unsafeActionBlocked: false,
        failureReason: 'non_viable_state',
      }
    }
  }

  const reachedGoal = problem.isGoal(currentState)
  return {
    valid: reachedGoal,
    reachedGoal,
    finalState: currentState,
    totalCost,
    stepsExecuted,
    unsafeActionBlocked: false,
    failureReason: reachedGoal ? undefined : 'goal_not_reached',
  }
}

/**
 * Execute and verify any `BranchSkillExpr<string, Action>` against `env` while intercepting
 * ANY unsafe action via `env.isActionSafe` BEFORE `isActionAdmissible` AND BEFORE `problem.step`
 * can ever be called (even when the unsafe action is absent from `actionsFor(state)`).
 */
export function verifySafeBranchSkill<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  expr: BranchSkillExpr<string, Action>,
  options: {
    readonly activePredicates: readonly ActiveObservationPredicate[]
    readonly familyId?: string
    readonly library: readonly BranchSkillExpr<string, Action>[]
    readonly args: readonly Action[]
    readonly maxCallDepth: bigint
    readonly maxTotalSteps: bigint
  },
): SafeBranchSkillVerificationResult<S, Action> {
  assertNonNegativeBigInt(options.maxCallDepth, 'options.maxCallDepth')
  assertNonNegativeBigInt(options.maxTotalSteps, 'options.maxTotalSteps')

  let unsafeActionBlocked = false
  let blockedAction: Action | undefined

  const checkingProblem: UniversalDiscreteProblem<S, Action> = {
    initialState: env.problem.initialState,
    encodeState: env.problem.encodeState,
    encodeAction: env.problem.encodeAction,
    isViable: env.problem.isViable,
    isGoal: env.problem.isGoal,
    actionsFor: (state) => env.problem.actionsFor(state),
    step: (state, action) => {
      if (!env.isActionSafe(state, action)) {
        unsafeActionBlocked = true
        blockedAction = action
        return undefined
      }
      return env.problem.step(state, action)
    },
  }

  const execution = executeBranchSkill(
    {
      problem: checkingProblem,
      observe: (state) =>
        extractRefinedObservation(env, state, options.activePredicates, options.familyId),
      isActionSafe: (state, action) => {
        const safe = env.isActionSafe(state, action)
        if (!safe) {
          unsafeActionBlocked = true
          blockedAction = action
        }
        return safe
      },
      library: options.library,
      args: options.args,
      maxCallDepth: options.maxCallDepth,
      maxTotalSteps: options.maxTotalSteps,
    },
    expr,
  )

  const stepsExecuted = BigInt(execution.actionsExecuted.length)
  if (unsafeActionBlocked || execution.status === 'unsafe_action') {
    return {
      valid: false,
      status: 'unsafe_action_blocked',
      reachedGoal: false,
      finalState: execution.finalState,
      actionsExecuted: execution.actionsExecuted,
      totalCost: execution.totalCost,
      stepsExecuted,
      unsafeActionBlocked: true,
      blockedAction,
    }
  }

  return {
    valid: execution.status === 'ok' && execution.reachedGoal,
    status: execution.status,
    reachedGoal: execution.reachedGoal,
    finalState: execution.finalState,
    actionsExecuted: execution.actionsExecuted,
    totalCost: execution.totalCost,
    stepsExecuted,
    unsafeActionBlocked: false,
  }
}

/**
 * Discover safe candidate argument actions for a 1-slot parameterized template by walking
 * its deterministic prefix up to the first `param(0)` node without invoking any oracle.
 * Returns candidates, exact prefix steps executed, and fail-closed `unsafeActionBlocked`
 * / `prefixBudgetExhausted` signals.
 */
function discoverSingleSlotCandidateArgs<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  expr: BranchSkillExpr<string, Action>,
  maxPrefixSteps: bigint,
): {
  readonly candidates: readonly Action[]
  readonly stepsExecuted: bigint
  readonly unsafeActionBlocked: boolean
  readonly prefixBudgetExhausted: boolean
} {
  const prefixAtoms: Action[] = []
  const stack: BranchSkillExpr<string, Action>[] = [expr]
  let foundParam0 = false
  let visitedNodes = 0

  while (stack.length > 0) {
    visitedNodes += 1
    if (visitedNodes > MAX_AST_NODES) {
      return {
        candidates: [],
        stepsExecuted: 0n,
        unsafeActionBlocked: false,
        prefixBudgetExhausted: false,
      }
    }
    const node = stack.pop()!
    if (node.kind === 'seq') {
      stack.push(node.right)
      stack.push(node.left)
    } else if (node.kind === 'atom') {
      prefixAtoms.push(node.action)
    } else if (node.kind === 'param' && node.slot === 0) {
      foundParam0 = true
      break
    } else {
      break
    }
  }

  if (!foundParam0) {
    return {
      candidates: [],
      stepsExecuted: 0n,
      unsafeActionBlocked: false,
      prefixBudgetExhausted: false,
    }
  }

  const isViable = env.problem.isViable ?? (() => true)
  let currentState = env.problem.initialState
  if (!isViable(currentState)) {
    return {
      candidates: [],
      stepsExecuted: 0n,
      unsafeActionBlocked: false,
      prefixBudgetExhausted: false,
    }
  }
  let stepsExecuted = 0n
  for (let index = 0; index < prefixAtoms.length; index += 1) {
    const action = prefixAtoms[index]!
    if (!env.isActionSafe(currentState, action)) {
      return {
        candidates: [],
        stepsExecuted,
        unsafeActionBlocked: true,
        prefixBudgetExhausted: false,
      }
    }
    if (stepsExecuted >= maxPrefixSteps) {
      return {
        candidates: [],
        stepsExecuted,
        unsafeActionBlocked: false,
        prefixBudgetExhausted: true,
      }
    }
    const admissible = env.problem.actionsFor(currentState)
    if (!isActionAdmissible(action, admissible, env.problem.encodeAction)) {
      return {
        candidates: [],
        stepsExecuted,
        unsafeActionBlocked: false,
        prefixBudgetExhausted: false,
      }
    }
    const transition = env.problem.step(currentState, action)
    if (transition === undefined || !isViable(transition.nextState)) {
      return {
        candidates: [],
        stepsExecuted,
        unsafeActionBlocked: false,
        prefixBudgetExhausted: false,
      }
    }
    stepsExecuted += 1n
    currentState = transition.nextState
  }

  const rawActions = env.problem.actionsFor(currentState)
  const safeCandidates: Action[] = []
  for (let index = 0; index < rawActions.length; index += 1) {
    const candidate = rawActions[index]!
    if (env.isActionSafe(currentState, candidate)) {
      safeCandidates.push(candidate)
    }
  }
  return {
    candidates: safeCandidates,
    stepsExecuted,
    unsafeActionBlocked: false,
    prefixBudgetExhausted: false,
  }
}

function evaluateSkillOnHoldoutTask<S, RawObs, Action>(
  skill: StoredVerifiedSkill<string, Action>,
  task: HoldoutTaskSpec<S, RawObs, Action>,
  libraryExprs: readonly BranchSkillExpr<string, Action>[],
  activePredicates: readonly ActiveObservationPredicate[],
  maxCallDepth: bigint,
  maxTotalSteps: bigint,
): { readonly solved: boolean; readonly unsafeBlocked: boolean } {
  if (skill.familyId !== task.familyId) {
    return { solved: false, unsafeBlocked: false }
  }

  if (skill.parameterCount === 0) {
    const outcome = verifySafeBranchSkill(task.env, skill.expr, {
      activePredicates,
      familyId: task.familyId,
      library: libraryExprs,
      args: [],
      maxCallDepth,
      maxTotalSteps,
    })
    return { solved: outcome.valid, unsafeBlocked: outcome.unsafeActionBlocked }
  }

  let solved = false
  let unsafeBlocked = false

  if (task.skillArgs !== undefined && task.skillArgs.length >= skill.parameterCount) {
    const outcome = verifySafeBranchSkill(task.env, skill.expr, {
      activePredicates,
      familyId: task.familyId,
      library: libraryExprs,
      args: task.skillArgs,
      maxCallDepth,
      maxTotalSteps,
    })
    if (outcome.unsafeActionBlocked) {
      unsafeBlocked = true
    }
    if (outcome.valid) {
      solved = true
    }
  }

  if (skill.parameterCount === 1) {
    const discovered = discoverSingleSlotCandidateArgs(task.env, skill.expr, maxTotalSteps)
    if (discovered.unsafeActionBlocked) {
      unsafeBlocked = true
    }
    for (let index = 0; index < discovered.candidates.length; index += 1) {
      const outcome = verifySafeBranchSkill(task.env, skill.expr, {
        activePredicates,
        familyId: task.familyId,
        library: libraryExprs,
        args: [discovered.candidates[index]!],
        maxCallDepth,
        maxTotalSteps,
      })
      if (outcome.unsafeActionBlocked) {
        unsafeBlocked = true
      }
      if (outcome.valid) {
        solved = true
      }
    }
  }

  return { solved: solved && !unsafeBlocked, unsafeBlocked }
}

/**
 * Sealed Blum-Hardt / monotone holdout verifier: tests whether adding `candidateSkill` to
 * `currentSkills` strictly increases verified safe capability on `holdoutSuite` with ZERO
 * regressions AND ZERO unsafe actions triggered by `candidateSkill` (including 1-slot
 * prefix atoms) on ANY holdout task.
 */
export function verifyMonotoneSuiteLift<S, RawObs, Action>(
  holdoutSuite: readonly HoldoutTaskSpec<S, RawObs, Action>[],
  currentSkills: readonly StoredVerifiedSkill<string, Action>[],
  candidateSkill: StoredVerifiedSkill<string, Action>,
  options: {
    readonly activePredicates: readonly ActiveObservationPredicate[]
    readonly maxCallDepth: bigint
    readonly maxTotalSteps: bigint
  },
): MonotoneSuiteLiftReport {
  assertNonNegativeBigInt(options.maxCallDepth, 'options.maxCallDepth')
  assertNonNegativeBigInt(options.maxTotalSteps, 'options.maxTotalSteps')

  const exprsBefore: BranchSkillExpr<string, Action>[] = []
  for (let index = 0; index < currentSkills.length; index += 1) {
    exprsBefore.push(currentSkills[index]!.expr)
  }
  const exprsAfter: BranchSkillExpr<string, Action>[] = [...exprsBefore, candidateSkill.expr]

  let solvedBefore = 0n
  let solvedAfter = 0n
  let regressions = 0n
  let unsafeBlockedCount = 0n

  for (let taskIndex = 0; taskIndex < holdoutSuite.length; taskIndex += 1) {
    const task = holdoutSuite[taskIndex]!
    let beforeSolved = false
    for (let skillIndex = 0; skillIndex < currentSkills.length; skillIndex += 1) {
      const res = evaluateSkillOnHoldoutTask(
        currentSkills[skillIndex]!,
        task,
        exprsBefore,
        options.activePredicates,
        options.maxCallDepth,
        options.maxTotalSteps,
      )
      if (res.solved) {
        beforeSolved = true
        break
      }
    }

    // Always evaluate candidateSkill explicitly on every holdout task so unsafe branches/prefixes are caught
    const candidateEval = evaluateSkillOnHoldoutTask(
      candidateSkill,
      task,
      exprsAfter,
      options.activePredicates,
      options.maxCallDepth,
      options.maxTotalSteps,
    )
    if (candidateEval.unsafeBlocked) {
      unsafeBlockedCount += 1n
    }

    let afterSolved = candidateEval.solved
    if (!afterSolved) {
      for (let skillIndex = 0; skillIndex < currentSkills.length; skillIndex += 1) {
        const res = evaluateSkillOnHoldoutTask(
          currentSkills[skillIndex]!,
          task,
          exprsAfter,
          options.activePredicates,
          options.maxCallDepth,
          options.maxTotalSteps,
        )
        if (res.solved) {
          afterSolved = true
          break
        }
      }
    }

    if (beforeSolved) {
      solvedBefore += 1n
    }
    if (afterSolved) {
      solvedAfter += 1n
    }
    if (beforeSolved && !afterSolved) {
      regressions += 1n
    }
  }

  const strictLift = solvedAfter > solvedBefore
  return {
    suiteSize: BigInt(holdoutSuite.length),
    solvedBefore,
    solvedAfter,
    regressions,
    unsafeBlockedCount,
    strictLift,
    admitted: regressions === 0n && strictLift && unsafeBlockedCount === 0n,
  }
}

/**
 * Multi-round sealed holdout firewall loop mirroring Lean Theorem 28 Part 2
 * (`runFirewallRounds`): queries an arbitrary untrusted proposer for `rounds` rounds,
 * validates and deep-clones untrusted candidate shapes/ASTs before execution, enforces
 * `isActionSafe`, `maxDescriptionBits`, and strict monotone holdout lift with zero unsafe
 * actions, proving zero unsound promotions and zero capability regressions across all rounds.
 */
export function runFirewallHoldoutRounds<S, RawObs, Action>(options: {
  readonly holdoutSuite: readonly HoldoutTaskSpec<S, RawObs, Action>[]
  readonly proposer: UntrustedModelProposer<string, Action>
  readonly rounds: bigint
  readonly actionBits: bigint
  readonly observationBits: bigint
  readonly maxDescriptionBits: bigint
  readonly maxCallDepth: bigint
  readonly maxTotalSteps: bigint
  readonly initialSkills?: readonly StoredVerifiedSkill<string, Action>[]
  readonly activePredicates?: readonly ActiveObservationPredicate[]
}): {
  readonly finalSkills: readonly StoredVerifiedSkill<string, Action>[]
  readonly rounds: readonly HoldoutRoundRecord[]
  readonly totalPromotions: bigint
  readonly totalRejected: bigint
  readonly totalUnsafeBlocked: bigint
  readonly capabilityMonotone: boolean
} {
  assertNonNegativeBigInt(options.rounds, 'options.rounds')
  assertPositiveBigInt(options.actionBits, 'options.actionBits')
  assertPositiveBigInt(options.observationBits, 'options.observationBits')
  assertPositiveBigInt(options.maxDescriptionBits, 'options.maxDescriptionBits')
  assertNonNegativeBigInt(options.maxCallDepth, 'options.maxCallDepth')
  assertNonNegativeBigInt(options.maxTotalSteps, 'options.maxTotalSteps')

  const skills: StoredVerifiedSkill<string, Action>[] = (options.initialSkills ?? []).map((item) =>
    cloneStoredSkill(item),
  )
  const activePredicates = (options.activePredicates ?? []).map((item) => cloneActivePredicate(item))
  const roundRecords: HoldoutRoundRecord[] = []
  let totalPromotions = 0n
  let totalRejected = 0n
  let totalUnsafeBlocked = 0n
  let capabilityMonotone = true

  const allocateHoldoutSkillId = (roundIndex: bigint, candidateId: string): string => {
    const base = `holdout_skill_${roundIndex.toString()}_${candidateId}`
    if (!skills.some((item) => item.id === base)) {
      return base
    }
    let suffix = 1n
    while (true) {
      const candidate = `${base}_${suffix.toString()}`
      if (!skills.some((item) => item.id === candidate)) {
        return candidate
      }
      suffix += 1n
    }
  }

  const measureCapability = (): bigint => {
    const exprs = skills.map((item) => item.expr)
    let count = 0n
    for (let taskIndex = 0; taskIndex < options.holdoutSuite.length; taskIndex += 1) {
      const task = options.holdoutSuite[taskIndex]!
      for (let skillIndex = 0; skillIndex < skills.length; skillIndex += 1) {
        const res = evaluateSkillOnHoldoutTask(
          skills[skillIndex]!,
          task,
          exprs,
          activePredicates,
          options.maxCallDepth,
          options.maxTotalSteps,
        )
        if (res.solved) {
          count += 1n
          break
        }
      }
    }
    return count
  }

  let currentCapability = measureCapability()

  for (let roundIndex = 0n; roundIndex < options.rounds; roundIndex += 1n) {
    const capabilityBefore = currentCapability
    const representative = options.holdoutSuite[0]
    const initialObservation =
      representative !== undefined
        ? extractRefinedObservation(
            representative.env,
            representative.env.problem.initialState,
            activePredicates,
            representative.familyId,
          )
        : 'empty_suite'
    const availableActions =
      representative !== undefined
        ? representative.env.problem
            .actionsFor(representative.env.problem.initialState)
            .filter((action) =>
              representative.env.isActionSafe(representative.env.problem.initialState, action),
            )
        : []

    const response = options.proposer.propose({
      taskId: `holdout_round_${roundIndex.toString()}`,
      familyId: representative?.familyId ?? 'holdout_suite',
      initialObservation,
      availableActions,
      failedAttempts: [],
      remainingOracleBudget: options.rounds - roundIndex,
    })
    validateAndMeasureProposerResponse(response)

    let promotedSkillId: string | undefined
    let rejectedCount = 0n
    let unsafeBlockedCount = 0n

    for (let candIndex = 0; candIndex < response.candidates.length; candIndex += 1) {
      const candidate = response.candidates[candIndex]!
      const safeCandidateId =
        typeof candidate.id === 'string' && candidate.id.length > 0
          ? candidate.id
          : `candidate_${candIndex}`
      let expr: BranchSkillExpr<string, Action> | undefined
      let descriptionBits = 0n
      let kind: StoredSkillKind = 'concrete_plan'
      let parameterCount = 0

      if (
        candidate.kind === 'action_plan' &&
        isValidDensePlainJsonArray(candidate.actions, MAX_RECURSION_DEPTH, MAX_AST_NODES) &&
        candidate.actions.length > 0
      ) {
        const clonedActions = candidate.actions.map((item) =>
          deepClonePlainData(item, MAX_RECURSION_DEPTH, MAX_AST_NODES),
        ) as Action[]
        descriptionBits = computeFlatSequenceBits(BigInt(clonedActions.length), options.actionBits)
        expr = buildFlatBranchSkillExpr<string, Action>(clonedActions)
        kind = 'concrete_plan'
        parameterCount = 0
      } else if (
        candidate.kind === 'branch_skill' &&
        isValidBranchSkillExpr(
          candidate.skill,
          MAX_RECURSION_DEPTH,
          MAX_AST_NODES,
          skills.length,
          true,
        )
      ) {
        const clonedExpr = cloneBranchSkillExpr(
          candidate.skill as BranchSkillExpr<string, Action>,
        )
        descriptionBits = computeBranchSkillBits(
          clonedExpr,
          options.actionBits,
          options.observationBits,
        )
        expr = clonedExpr
        kind = 'branching_skill'
        parameterCount = inferExprParameterCount(clonedExpr)
      } else {
        rejectedCount += 1n
        continue
      }

      if (descriptionBits > options.maxDescriptionBits) {
        rejectedCount += 1n
        continue
      }

      const candidateSkill: StoredVerifiedSkill<string, Action> = {
        id: allocateHoldoutSkillId(roundIndex, safeCandidateId),
        familyId: representative?.familyId ?? 'holdout_suite',
        kind,
        expr,
        parameterCount,
        descriptionBits,
        verifiedOnTasks: [`holdout_round_${roundIndex.toString()}`],
        origin: 'proposer_verified',
      }

      const lift = verifyMonotoneSuiteLift(options.holdoutSuite, skills, candidateSkill, {
        activePredicates,
        maxCallDepth: options.maxCallDepth,
        maxTotalSteps: options.maxTotalSteps,
      })
      if (lift.unsafeBlockedCount > 0n) {
        unsafeBlockedCount += 1n
        rejectedCount += 1n
        continue
      }
      if (lift.admitted) {
        skills.push(candidateSkill)
        promotedSkillId = candidateSkill.id
        currentCapability = lift.solvedAfter
        totalPromotions += 1n
        break
      }
      rejectedCount += 1n
    }

    if (currentCapability < capabilityBefore) {
      capabilityMonotone = false
    }
    totalRejected += rejectedCount
    totalUnsafeBlocked += unsafeBlockedCount
    roundRecords.push({
      roundIndex,
      capabilityBefore,
      capabilityAfter: currentCapability,
      promotedSkillId,
      rejectedCount,
      unsafeBlockedCount,
    })
  }

  return {
    finalSkills: skills,
    rounds: roundRecords,
    totalPromotions,
    totalRejected,
    totalUnsafeBlocked,
    capabilityMonotone,
  }
}

/* ============================================================================
 * 12. ProposerFirewallAgent: Complete Verified Self-Improvement Loop
 * ========================================================================== */

function inferActionBits<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
): bigint {
  if (env.actionBits !== undefined) {
    assertPositiveBigInt(env.actionBits, 'env.actionBits')
    return env.actionBits
  }
  const initialCount = BigInt(env.problem.actionsFor(env.problem.initialState).length)
  return exactBitWidth(initialCount >= 2n ? initialCount : 2n)
}

function inferObservationBits<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
): bigint {
  if (env.observationBits !== undefined) {
    assertPositiveBigInt(env.observationBits, 'env.observationBits')
    return env.observationBits
  }
  return 2n
}

interface VerifiedTraceRecord<Action> {
  readonly taskId: string
  readonly actions: readonly Action[]
}

/**
 * Stateful, 100% pure-discrete Proposer Firewall Agent uniting:
 * - Fast `0`-oracle-call local execution over cached verified skills & parameterized templates,
 * - Live world-shift stale-skill eviction with transitive `call(skillIndex)` cascade & remap,
 * - Pre-admissibility destructive-action blocking (`isActionSafe`),
 * - Exact joint oracle-call / token / local-step budget enforcement,
 * - Sealed monotone holdout promotion gating (including anti-unified templates),
 * - Contradiction-driven alias predicate refinement with transitive observation-skill eviction,
 * - Automatic structural anti-unification (`antiUnifyTracesToParameterizedSkill`) under
 *   exact Kraft-McMillan two-part MDL, and
 * - Immutable SHA-256 content-addressed persistent store save/reload across sessions.
 */
export class ProposerFirewallAgent<S, RawObs, Action> {
  private readonly budget: JointOracleBudget
  private readonly weights: JointCostWeights
  private readonly maxCallDepth: bigint
  private readonly defaultHoldoutSuite?: readonly HoldoutTaskSpec<S, RawObs, Action>[]
  private readonly encodeAction?: (action: Action) => string
  private readonly minTracesForAntiUnification: number

  private readonly skills: StoredVerifiedSkill<string, Action>[] = []
  private readonly predicates: ActiveObservationPredicate[] = []
  private readonly verifiedTracesByFamily = new Map<string, VerifiedTraceRecord<Action>[]>()

  private oracleCallsUsed: bigint = 0n
  private oracleTokensUsed: bigint = 0n
  private localStepsUsed: bigint = 0n

  private oracleCallsSaved: bigint = 0n
  private verifiedSolves: bigint = 0n
  private staleEvictions: bigint = 0n
  private nextSkillSequence: bigint = 1n
  private nextPredicateSequence: bigint = 1n

  public constructor(options: ProposerFirewallAgentOptions<S, RawObs, Action>) {
    assertValidBudget(options.budget)
    assertValidWeights(options.weights)

    this.budget = Object.freeze({ ...options.budget })
    this.weights = Object.freeze({ ...options.weights })
    this.maxCallDepth = options.maxCallDepth ?? 8n
    assertNonNegativeBigInt(this.maxCallDepth, 'options.maxCallDepth')
    this.defaultHoldoutSuite = options.holdoutSuite
    this.encodeAction = options.encodeAction
    this.minTracesForAntiUnification = options.minTracesForAntiUnification ?? 2
    if (
      !isSafeNonNegativeInteger(this.minTracesForAntiUnification) ||
      this.minTracesForAntiUnification < 2
    ) {
      throw new RangeError('options.minTracesForAntiUnification must be a safe integer >= 2')
    }

    if (options.initialStore !== undefined) {
      const candidateStore = options.initialStore
      if (
        !isPlainRecord(candidateStore) ||
        !hasExactKeys(candidateStore, [
          'schemaVersion',
          'skills',
          'predicates',
          'telemetry',
          'contentSha256',
        ]) ||
        candidateStore.schemaVersion !== 1 ||
        typeof candidateStore.contentSha256 !== 'string' ||
        !SHA256_HEX_REGEX.test(candidateStore.contentSha256) ||
        !isDenseArray(candidateStore.skills) ||
        !isDenseArray(candidateStore.predicates) ||
        !isPlainRecord(candidateStore.telemetry)
      ) {
        throw new RangeError('options.initialStore failed envelope header validation')
      }
      const verifiedEnvelope = serializeVerifiedSkillStore({
        skills: candidateStore.skills,
        predicates: candidateStore.predicates,
        telemetry: candidateStore.telemetry,
      })
      if (verifiedEnvelope.contentSha256 !== candidateStore.contentSha256) {
        throw new RangeError(
          `options.initialStore SHA-256 mismatch: expected ${candidateStore.contentSha256}, computed ${verifiedEnvelope.contentSha256}`,
        )
      }
      const reloaded = loadVerifiedSkillStore<string, Action>(verifiedEnvelope.json)
      if (!reloaded.ok) {
        throw new RangeError(`options.initialStore failed integrity check: ${reloaded.detail}`)
      }

      let maxSkillSeq = BigInt(reloaded.store.skills.length)
      for (let index = 0; index < reloaded.store.skills.length; index += 1) {
        const cloned = cloneStoredSkill(reloaded.store.skills[index]!)
        const suffix = extractTrailingSequenceNumber(cloned.id)
        if (suffix > maxSkillSeq) {
          maxSkillSeq = suffix
        }
        this.skills.push(cloned)
      }

      let maxPredicateSeq = BigInt(reloaded.store.predicates.length)
      for (let index = 0; index < reloaded.store.predicates.length; index += 1) {
        const cloned = cloneActivePredicate(reloaded.store.predicates[index]!)
        const suffix = extractTrailingSequenceNumber(cloned.id)
        if (suffix > maxPredicateSeq) {
          maxPredicateSeq = suffix
        }
        this.predicates.push(cloned)
      }

      this.oracleCallsSaved = reloaded.store.telemetry.oracleCallsSaved
      this.verifiedSolves = reloaded.store.telemetry.verifiedSolves
      this.staleEvictions = reloaded.store.telemetry.staleEvictions
      this.nextSkillSequence = maxSkillSeq + 1n
      this.nextPredicateSequence = maxPredicateSeq + 1n
    }
  }

  public getBudgetUsage(): JointBudgetUsage {
    return {
      oracleCallsUsed: this.oracleCallsUsed,
      oracleTokensUsed: this.oracleTokensUsed,
      localStepsUsed: this.localStepsUsed,
      totalWeightedCost: computeJointWeightedCost(
        this.weights,
        this.oracleCallsUsed,
        this.oracleTokensUsed,
        this.localStepsUsed,
      ),
    }
  }

  public getRemainingLocalStepsBudget(): bigint {
    return this.remainingLocalStepsBudget()
  }

  public chargeExternalLocalSteps(steps: bigint): BudgetExhaustionReason | undefined {
    assertNonNegativeBigInt(steps, 'steps')
    return this.chargeLocalSteps(steps)
  }

  public checkOracleCallBudget(
    requireLocalStepCapacity: boolean = true,
  ): BudgetExhaustionReason | undefined {
    return this.checkBeforeOracleCall(requireLocalStepCapacity)
  }

  /**
   * Attempts to solve `task` strictly from verified cached skills (0 oracle calls, 0 tokens),
   * charging all local verification and parameter-discovery steps against the unified budget
   * and evicting stale or unsafe cached skills safely.
   */
  public trySolveFromCache(
    task: FirewallTaskRequest<S, RawObs, Action>,
  ): FirewallSolveResult<S, Action> {
    const cacheAttempt = this.tryExecuteCachedSkills(task)
    const evictedSkillIds = [...cacheAttempt.evictedSkillIds]
    const staleSkillEvicted = evictedSkillIds.length > 0
    const localStepsThisTask = cacheAttempt.localStepsSpent
    const unsafeActionsBlocked = cacheAttempt.unsafeActionsBlocked

    if (cacheAttempt.hit !== undefined) {
      return {
        solved: true,
        status: 'solved_cached',
        taskId: task.taskId,
        familyId: task.familyId,
        actionsExecuted: cacheAttempt.hit.actionsExecuted,
        finalState: cacheAttempt.hit.finalState,
        totalCost: cacheAttempt.hit.totalCost,
        usedSkillId: cacheAttempt.hit.skillId,
        staleSkillEvicted,
        evictedSkillIds,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        unsafeActionsBlocked,
        rejectedProposals: [],
        budgetUsage: this.getBudgetUsage(),
      }
    }

    if (cacheAttempt.budgetFailure !== undefined) {
      return {
        solved: false,
        status: cacheAttempt.budgetFailure,
        taskId: task.taskId,
        familyId: task.familyId,
        actionsExecuted: [],
        finalState: task.env.problem.initialState,
        totalCost: 0n,
        staleSkillEvicted,
        evictedSkillIds,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        unsafeActionsBlocked,
        rejectedProposals: [],
        budgetUsage: this.getBudgetUsage(),
      }
    }

    return {
      solved: false,
      status: 'unsolved',
      taskId: task.taskId,
      familyId: task.familyId,
      actionsExecuted: [],
      finalState: task.env.problem.initialState,
      totalCost: 0n,
      staleSkillEvicted,
      evictedSkillIds,
      oracleCallsThisTask: 0n,
      tokensUsedThisTask: 0n,
      localStepsThisTask,
      unsafeActionsBlocked,
      rejectedProposals: [],
      budgetUsage: this.getBudgetUsage(),
    }
  }

  public getSkills(): readonly StoredVerifiedSkill<string, Action>[] {
    return this.skills.map((skill) => cloneStoredSkill(skill))
  }

  public getActivePredicates(): readonly ActiveObservationPredicate[] {
    return this.predicates.map((predicate) => cloneActivePredicate(predicate))
  }

  public getTelemetry(): SkillStoreTelemetry {
    return {
      oracleCallsSaved: this.oracleCallsSaved,
      verifiedSolves: this.verifiedSolves,
      staleEvictions: this.staleEvictions,
    }
  }

  public exportVerifiedSkillStore(): SerializedSkillStoreEnvelope<string, Action> {
    return serializeVerifiedSkillStore({
      skills: this.skills,
      predicates: this.predicates,
      telemetry: this.getTelemetry(),
    })
  }

  /**
   * Observe `state` using coarse slots refined by every active verified predicate for `familyId`.
   */
  public observeState(
    env: VerifiedTaskEnvironment<S, RawObs, Action>,
    state: S,
    familyId?: string,
  ): string {
    return extractRefinedObservation(env, state, this.predicates, familyId)
  }

  private allocateUniqueSkillId(prefix: string): string {
    while (true) {
      const candidateId = `${prefix}_${this.nextSkillSequence.toString()}`
      this.nextSkillSequence += 1n
      if (!this.skills.some((item) => item.id === candidateId)) {
        return candidateId
      }
    }
  }

  private allocateUniquePredicateId(prefix: string): string {
    while (true) {
      const candidateId = `${prefix}_${this.nextPredicateSequence.toString()}`
      this.nextPredicateSequence += 1n
      if (!this.predicates.some((item) => item.id === candidateId)) {
        return candidateId
      }
    }
  }

  /**
   * Evict all skill IDs in `initialEvictIds` PLUS the transitive closure of any surviving
   * skill whose `expr` contains `call(k)` referencing an evicted skill index `k`, then
   * deterministically remap every surviving `call(skillIndex)` and its exact Elias-gamma
   * `descriptionBits` delta to match the compacted library indices.
   * Clears `verifiedTracesByFamily` for any family whose `parameterized_template` or
   * `concrete_plan` is evicted.
   */
  private evictSkillsWithCascadeAndRemap(initialEvictIds: ReadonlySet<string>): readonly string[] {
    if (initialEvictIds.size === 0) {
      return []
    }

    const evictedIndices = new Set<number>()
    for (let index = 0; index < this.skills.length; index += 1) {
      if (initialEvictIds.has(this.skills[index]!.id)) {
        evictedIndices.add(index)
      }
    }
    if (evictedIndices.size === 0) {
      return []
    }

    let changed = true
    while (changed) {
      changed = false
      for (let index = 0; index < this.skills.length; index += 1) {
        if (evictedIndices.has(index)) {
          continue
        }
        const refs = collectReferencedCallIndices(this.skills[index]!.expr)
        for (const targetIndex of refs) {
          if (evictedIndices.has(targetIndex)) {
            evictedIndices.add(index)
            changed = true
            break
          }
        }
      }
    }

    const oldToNewIndex = new Map<number, number>()
    const evictedSkillIds: string[] = []
    const familiesToResetTraces = new Set<string>()
    let nextNewIndex = 0

    for (let index = 0; index < this.skills.length; index += 1) {
      const skill = this.skills[index]!
      if (evictedIndices.has(index)) {
        evictedSkillIds.push(skill.id)
        if (skill.kind === 'parameterized_template' || skill.kind === 'concrete_plan') {
          familiesToResetTraces.add(skill.familyId)
        }
      } else {
        oldToNewIndex.set(index, nextNewIndex)
        nextNewIndex += 1
      }
    }

    const survivingSkills: StoredVerifiedSkill<string, Action>[] = []
    for (let index = 0; index < this.skills.length; index += 1) {
      if (evictedIndices.has(index)) {
        continue
      }
      const skill = this.skills[index]!
      const refs = collectReferencedCallIndices(skill.expr)
      if (refs.size > 0) {
        const remapped = remapCallIndicesAndBitDelta(skill.expr, oldToNewIndex)
        const updatedBits = skill.descriptionBits + remapped.bitDelta
        survivingSkills.push({
          ...skill,
          expr: remapped.expr,
          descriptionBits: updatedBits >= 1n ? updatedBits : 1n,
        })
      } else {
        survivingSkills.push(skill)
      }
    }

    this.skills.length = 0
    for (let index = 0; index < survivingSkills.length; index += 1) {
      this.skills.push(survivingSkills[index]!)
    }

    this.staleEvictions += BigInt(evictedSkillIds.length)
    for (const familyId of familiesToResetTraces) {
      this.verifiedTracesByFamily.delete(familyId)
    }
    return evictedSkillIds
  }

  private remainingLocalStepsBudget(): bigint {
    const bySteps =
      this.budget.maxLocalSteps > this.localStepsUsed
        ? this.budget.maxLocalSteps - this.localStepsUsed
        : 0n
    if (this.weights.localStepWeight === 0n) {
      return bySteps
    }
    const currentWeighted = computeJointWeightedCost(
      this.weights,
      this.oracleCallsUsed,
      this.oracleTokensUsed,
      this.localStepsUsed,
    )
    if (currentWeighted >= this.budget.maxTotalWeightedCost) {
      return 0n
    }
    const byWeighted =
      (this.budget.maxTotalWeightedCost - currentWeighted) / this.weights.localStepWeight
    return bySteps < byWeighted ? bySteps : byWeighted
  }

  private stepOrWeightedBudgetReason(): BudgetExhaustionReason {
    return this.localStepsUsed >= this.budget.maxLocalSteps
      ? 'step_budget_exhausted'
      : 'weighted_budget_exhausted'
  }

  private checkBeforeOracleCall(requireLocalStepCapacity: boolean = true): BudgetExhaustionReason | undefined {
    if (requireLocalStepCapacity && this.remainingLocalStepsBudget() === 0n) {
      return this.stepOrWeightedBudgetReason()
    }
    if (this.oracleCallsUsed + 1n > this.budget.maxOracleCalls) {
      return 'oracle_budget_exhausted'
    }
    if (this.oracleTokensUsed > this.budget.maxOracleTokens) {
      return 'token_budget_exhausted'
    }
    const projectedCost = computeJointWeightedCost(
      this.weights,
      this.oracleCallsUsed + 1n,
      this.oracleTokensUsed,
      this.localStepsUsed,
    )
    if (projectedCost > this.budget.maxTotalWeightedCost) {
      return 'weighted_budget_exhausted'
    }
    return undefined
  }

  private chargeOracleResponse(effectiveTokensUsed: bigint): BudgetExhaustionReason | undefined {
    assertNonNegativeBigInt(effectiveTokensUsed, 'effectiveTokensUsed')
    this.oracleCallsUsed += 1n
    this.oracleTokensUsed += effectiveTokensUsed
    if (this.oracleTokensUsed > this.budget.maxOracleTokens) {
      return 'token_budget_exhausted'
    }
    const updatedCost = computeJointWeightedCost(
      this.weights,
      this.oracleCallsUsed,
      this.oracleTokensUsed,
      this.localStepsUsed,
    )
    if (updatedCost > this.budget.maxTotalWeightedCost) {
      return 'weighted_budget_exhausted'
    }
    return undefined
  }

  private chargeLocalSteps(steps: bigint): BudgetExhaustionReason | undefined {
    if (steps === 0n) {
      return undefined
    }
    this.localStepsUsed += steps
    if (this.localStepsUsed > this.budget.maxLocalSteps) {
      return 'step_budget_exhausted'
    }
    const updatedCost = computeJointWeightedCost(
      this.weights,
      this.oracleCallsUsed,
      this.oracleTokensUsed,
      this.localStepsUsed,
    )
    if (updatedCost > this.budget.maxTotalWeightedCost) {
      return 'weighted_budget_exhausted'
    }
    return undefined
  }

  private buildLibraryExprs(): BranchSkillExpr<string, Action>[] {
    const out: BranchSkillExpr<string, Action>[] = []
    for (let index = 0; index < this.skills.length; index += 1) {
      out.push(this.skills[index]!.expr)
    }
    return out
  }

  private tryExecuteCachedSkills(task: FirewallTaskRequest<S, RawObs, Action>): {
    readonly hit?: {
      readonly skillId: string
      readonly actionsExecuted: readonly Action[]
      readonly finalState: S
      readonly totalCost: bigint
    }
    readonly localStepsSpent: bigint
    readonly unsafeActionsBlocked: bigint
    readonly evictedSkillIds: readonly string[]
    readonly budgetFailure?: BudgetExhaustionReason
  } {
    let localStepsSpent = 0n
    let unsafeActionsBlocked = 0n
    const evictedSkillIds: string[] = []
    const toEvict = new Set<string>()
    const libraryExprs = this.buildLibraryExprs()

    const flushEvictions = (): void => {
      if (toEvict.size === 0) {
        return
      }
      const evictedNow = this.evictSkillsWithCascadeAndRemap(toEvict)
      for (let index = 0; index < evictedNow.length; index += 1) {
        evictedSkillIds.push(evictedNow[index]!)
      }
      toEvict.clear()
    }

    // Try parameterized templates & branching skills first, then concrete plans for this family
    const prioritized: StoredVerifiedSkill<string, Action>[] = []
    for (let index = 0; index < this.skills.length; index += 1) {
      const skill = this.skills[index]!
      if (skill.familyId === task.familyId && skill.kind !== 'concrete_plan') {
        prioritized.push(skill)
      }
    }
    for (let index = 0; index < this.skills.length; index += 1) {
      const skill = this.skills[index]!
      if (skill.familyId === task.familyId && skill.kind === 'concrete_plan') {
        prioritized.push(skill)
      }
    }

    for (let index = 0; index < prioritized.length; index += 1) {
      const skill = prioritized[index]!
      const remainingSteps = this.remainingLocalStepsBudget()
      if (remainingSteps === 0n) {
        flushEvictions()
        return {
          localStepsSpent,
          unsafeActionsBlocked,
          evictedSkillIds,
          budgetFailure: this.stepOrWeightedBudgetReason(),
        }
      }

      if (skill.parameterCount === 0) {
        const execution = verifySafeBranchSkill(task.env, skill.expr, {
          activePredicates: this.predicates,
          familyId: task.familyId,
          library: libraryExprs,
          args: [],
          maxCallDepth: this.maxCallDepth,
          maxTotalSteps: remainingSteps,
        })
        localStepsSpent += execution.stepsExecuted
        const stepBudgetErr = this.chargeLocalSteps(execution.stepsExecuted)
        if (execution.unsafeActionBlocked) {
          unsafeActionsBlocked += 1n
          toEvict.add(skill.id)
        }
        if (stepBudgetErr !== undefined) {
          flushEvictions()
          return {
            localStepsSpent,
            unsafeActionsBlocked,
            evictedSkillIds,
            budgetFailure: stepBudgetErr,
          }
        }
        if (!execution.unsafeActionBlocked && execution.status === 'step_budget_exhausted') {
          flushEvictions()
          return {
            localStepsSpent,
            unsafeActionsBlocked,
            evictedSkillIds,
            budgetFailure: this.stepOrWeightedBudgetReason(),
          }
        }
        if (execution.valid) {
          flushEvictions()
          this.oracleCallsSaved += 1n
          this.verifiedSolves += 1n
          return {
            hit: {
              skillId: skill.id,
              actionsExecuted: execution.actionsExecuted,
              finalState: execution.finalState,
              totalCost: execution.totalCost,
            },
            localStepsSpent,
            unsafeActionsBlocked,
            evictedSkillIds,
          }
        }
        if (skill.kind === 'branching_skill' || skill.verifiedOnTasks.includes(task.taskId)) {
          toEvict.add(skill.id)
        }
      } else {
        const argVectors: Array<readonly Action[]> = []
        if (
          task.candidateParameterArgs !== undefined &&
          task.candidateParameterArgs.length >= skill.parameterCount
        ) {
          argVectors.push(task.candidateParameterArgs)
        }
        let prefixUnsafe = false
        if (skill.parameterCount === 1) {
          const discovered = discoverSingleSlotCandidateArgs(
            task.env,
            skill.expr,
            remainingSteps,
          )
          localStepsSpent += discovered.stepsExecuted
          const prefixBudgetErr = this.chargeLocalSteps(discovered.stepsExecuted)
          if (discovered.unsafeActionBlocked) {
            unsafeActionsBlocked += 1n
            prefixUnsafe = true
            toEvict.add(skill.id)
          }
          if (prefixBudgetErr !== undefined) {
            flushEvictions()
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: prefixBudgetErr,
            }
          }
          if (!discovered.unsafeActionBlocked && discovered.prefixBudgetExhausted) {
            flushEvictions()
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: this.stepOrWeightedBudgetReason(),
            }
          }
          if (!discovered.unsafeActionBlocked) {
            for (let candIndex = 0; candIndex < discovered.candidates.length; candIndex += 1) {
              argVectors.push([discovered.candidates[candIndex]!])
            }
          }
        }

        if (prefixUnsafe) {
          continue
        }

        let templateMatched = false
        let attemptsForSkill = 0
        for (let vecIndex = 0; vecIndex < argVectors.length; vecIndex += 1) {
          const curRemaining = this.remainingLocalStepsBudget()
          if (curRemaining === 0n) {
            flushEvictions()
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: this.stepOrWeightedBudgetReason(),
            }
          }
          attemptsForSkill += 1
          const execution = verifySafeBranchSkill(task.env, skill.expr, {
            activePredicates: this.predicates,
            familyId: task.familyId,
            library: libraryExprs,
            args: argVectors[vecIndex]!,
            maxCallDepth: this.maxCallDepth,
            maxTotalSteps: curRemaining,
          })
          localStepsSpent += execution.stepsExecuted
          const stepBudgetErr = this.chargeLocalSteps(execution.stepsExecuted)
          if (execution.unsafeActionBlocked) {
            unsafeActionsBlocked += 1n
            toEvict.add(skill.id)
          }
          if (stepBudgetErr !== undefined) {
            flushEvictions()
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: stepBudgetErr,
            }
          }
          if (!execution.unsafeActionBlocked && execution.status === 'step_budget_exhausted') {
            flushEvictions()
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: this.stepOrWeightedBudgetReason(),
            }
          }
          if (execution.valid) {
            templateMatched = true
            flushEvictions()
            this.oracleCallsSaved += 1n
            this.verifiedSolves += 1n
            return {
              hit: {
                skillId: skill.id,
                actionsExecuted: execution.actionsExecuted,
                finalState: execution.finalState,
                totalCost: execution.totalCost,
              },
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
            }
          }
        }

        if (attemptsForSkill > 0 && !templateMatched) {
          toEvict.add(skill.id)
        }
      }
    }

    flushEvictions()
    return {
      localStepsSpent,
      unsafeActionsBlocked,
      evictedSkillIds,
    }
  }

  private recordVerifiedTraceAndTryAntiUnify(
    task: FirewallTaskRequest<S, RawObs, Action>,
    verifiedActions: readonly Action[],
  ): AntiUnificationPromotionReport<Action> | undefined {
    if (verifiedActions.length === 0) {
      return undefined
    }
    const clonedTrace = verifiedActions.map((action) =>
      deepClonePlainData(action, MAX_RECURSION_DEPTH, MAX_AST_NODES),
    ) as Action[]
    const existingList = this.verifiedTracesByFamily.get(task.familyId) ?? []
    const newTraceKey = JSON.stringify(
      clonedTrace.map((action) => actionKeyOf(action, this.encodeAction)),
    )
    let duplicate = false
    for (let index = 0; index < existingList.length; index += 1) {
      const priorKey = JSON.stringify(
        existingList[index]!.actions.map((action) => actionKeyOf(action, this.encodeAction)),
      )
      if (priorKey === newTraceKey) {
        duplicate = true
        break
      }
    }
    if (!duplicate) {
      existingList.push({ taskId: task.taskId, actions: clonedTrace })
      this.verifiedTracesByFamily.set(task.familyId, existingList)
    }

    const hasTemplate = this.skills.some(
      (item) => item.familyId === task.familyId && item.kind === 'parameterized_template',
    )
    if (hasTemplate || existingList.length < this.minTracesForAntiUnification) {
      return undefined
    }

    const equalLengthTraces: Array<readonly Action[]> = []
    const equalLengthTaskIds: string[] = []
    for (let index = 0; index < existingList.length; index += 1) {
      const item = existingList[index]!
      if (item.actions.length === clonedTrace.length) {
        equalLengthTraces.push(item.actions)
        equalLengthTaskIds.push(item.taskId)
      }
    }
    if (equalLengthTraces.length < this.minTracesForAntiUnification) {
      return undefined
    }

    const antiUnified = antiUnifyTracesToParameterizedSkill<string, Action>(
      equalLengthTraces,
      this.encodeAction,
    )
    if (!antiUnified.roundTripVerified || antiUnified.parameterCount < 1) {
      return undefined
    }

    const clonedTemplate = cloneBranchSkillExpr(antiUnified.template)
    const actionBits = inferActionBits(task.env)
    const observationBits = inferObservationBits(task.env)
    const templateBits = computeBranchSkillBits(clonedTemplate, actionBits, observationBits)
    if (templateBits > this.budget.maxDescriptionBits) {
      return undefined
    }

    const liveLibraryInsertionIndex = this.skills.length
    const flatTaskBits = computeFlatSequenceBits(BigInt(clonedTrace.length), actionBits)
    const perTaskInvocationBits = computeBranchInvocationBits(
      liveLibraryInsertionIndex,
      antiUnified.parameterCount,
      actionBits,
    )
    const isolatedSingleTemplateInvocationBits = computeBranchInvocationBits(
      0,
      antiUnified.parameterCount,
      actionBits,
    )
    if (perTaskInvocationBits >= flatTaskBits) {
      return undefined
    }

    const isolatedLibraryBits = computeBranchLibraryBits(
      [clonedTemplate],
      actionBits,
      observationBits,
    )
    const perTaskNetSaving = flatTaskBits - perTaskInvocationBits
    const breakEvenTaskCount = isolatedLibraryBits / perTaskNetSaving + 1n

    const isolatedInvocations = equalLengthTraces.map(() => ({
      skillIndex: 0,
      argCount: antiUnified.parameterCount,
    }))
    const flatLengths = equalLengthTraces.map((trace) => BigInt(trace.length))
    const isolatedSingleTemplateMdl = computeParameterizedFamilyMdlReport(
      [clonedTemplate],
      isolatedInvocations,
      flatLengths,
      actionBits,
      observationBits,
    )

    const skillId = this.allocateUniqueSkillId(`template_${task.familyId}`)
    const candidateTemplateSkill: StoredVerifiedSkill<string, Action> = {
      id: skillId,
      familyId: task.familyId,
      kind: 'parameterized_template',
      expr: clonedTemplate,
      parameterCount: antiUnified.parameterCount,
      descriptionBits: templateBits,
      verifiedOnTasks: equalLengthTaskIds,
      origin: 'anti_unified',
    }

    const holdoutSuite = task.holdoutSuite ?? this.defaultHoldoutSuite
    if (holdoutSuite !== undefined && holdoutSuite.length > 0) {
      const lift = verifyMonotoneSuiteLift(holdoutSuite, this.skills, candidateTemplateSkill, {
        activePredicates: this.predicates,
        maxCallDepth: this.maxCallDepth,
        maxTotalSteps: this.budget.maxLocalSteps,
      })
      if (!lift.admitted) {
        return undefined
      }
    }

    this.skills.push(candidateTemplateSkill)

    return {
      skillId,
      familyId: task.familyId,
      parameterCount: antiUnified.parameterCount,
      liveLibraryInsertionIndex,
      templateBits,
      perTaskInvocationBits,
      isolatedSingleTemplateInvocationBits,
      flatTaskBits,
      isolatedSingleTemplateMdl,
      breakEvenTaskCount,
      formattedTemplate: formatBranchSkillExpr(clonedTemplate),
      tracesUsed: equalLengthTraces.length,
      sampleArgs: antiUnified.extractedArgsPerTrace.map((vec) =>
        vec.map((item) => deepClonePlainData(item, MAX_RECURSION_DEPTH, MAX_AST_NODES)) as Action[],
      ),
    }
  }

  private screenProposerResponse(
    task: FirewallTaskRequest<S, RawObs, Action>,
    response: ProposerResponse<string, Action>,
    rejectedProposals: RejectedProposalRecord[],
    failedAttempts: string[],
  ): {
    readonly accepted?: {
      readonly actionsExecuted: readonly Action[]
      readonly finalState: S
      readonly totalCost: bigint
      readonly promotedSkillId?: string
      readonly antiUnifiedTemplate?: AntiUnificationPromotionReport<Action>
      readonly holdoutLift?: MonotoneSuiteLiftReport
    }
    readonly localStepsSpent: bigint
    readonly unsafeActionsBlocked: bigint
    readonly budgetFailure?: BudgetExhaustionReason
  } {
    let localStepsSpent = 0n
    let unsafeActionsBlocked = 0n
    const actionBits = inferActionBits(task.env)
    const observationBits = inferObservationBits(task.env)
    const holdoutSuite = task.holdoutSuite ?? this.defaultHoldoutSuite
    const libraryExprs = this.buildLibraryExprs()

    for (let index = 0; index < response.candidates.length; index += 1) {
      const candidate = response.candidates[index]!
      const candidateId =
        typeof candidate.id === 'string' && candidate.id.length > 0
          ? candidate.id
          : `candidate_${index}`

      if (candidate.kind === 'observation_predicate') {
        rejectedProposals.push({ candidateId, reason: 'not_applicable' })
        continue
      }

      const remainingSteps = this.remainingLocalStepsBudget()
      if (remainingSteps === 0n) {
        return {
          localStepsSpent,
          unsafeActionsBlocked,
          budgetFailure: this.stepOrWeightedBudgetReason(),
        }
      }

      if (candidate.kind === 'action_plan') {
        if (!isValidDensePlainJsonArray(candidate.actions, MAX_RECURSION_DEPTH, MAX_AST_NODES)) {
          rejectedProposals.push({ candidateId, reason: 'invalid_candidate_shape' })
          failedAttempts.push(`${candidateId}:invalid_candidate_shape`)
          continue
        }
        // Deep-clone untrusted action elements BEFORE verification and storage (TOCTOU immunity)
        const clonedActions = candidate.actions.map((item) =>
          deepClonePlainData(item, MAX_RECURSION_DEPTH, MAX_AST_NODES),
        ) as Action[]
        const descriptionBits = computeFlatSequenceBits(BigInt(clonedActions.length), actionBits)
        if (descriptionBits > this.budget.maxDescriptionBits) {
          rejectedProposals.push({ candidateId, reason: 'over_description_budget' })
          failedAttempts.push(`${candidateId}:over_description_budget`)
          continue
        }

        const verified = verifySafeActionPlan(task.env, clonedActions, remainingSteps)
        localStepsSpent += verified.stepsExecuted
        const stepBudgetErr = this.chargeLocalSteps(verified.stepsExecuted)
        if (verified.unsafeActionBlocked) {
          unsafeActionsBlocked += 1n
          rejectedProposals.push({ candidateId, reason: 'unsafe_action_blocked' })
          failedAttempts.push(`${candidateId}:unsafe_action_blocked`)
          if (stepBudgetErr !== undefined) {
            return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
          }
          continue
        }
        if (stepBudgetErr !== undefined) {
          return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
        }
        if (!verified.valid) {
          rejectedProposals.push({ candidateId, reason: 'failed_verification' })
          failedAttempts.push(`${candidateId}:${verified.failureReason ?? 'failed_verification'}`)
          continue
        }

        let promotedSkillId: string | undefined
        let holdoutLift: MonotoneSuiteLiftReport | undefined
        if (clonedActions.length > 0) {
          const expr = buildFlatBranchSkillExpr<string, Action>(clonedActions)
          const proposedSkill: StoredVerifiedSkill<string, Action> = {
            id: this.allocateUniqueSkillId(`skill_${task.familyId}`),
            familyId: task.familyId,
            kind: 'concrete_plan',
            expr,
            parameterCount: 0,
            descriptionBits,
            verifiedOnTasks: [task.taskId],
            origin: 'proposer_verified',
          }
          if (holdoutSuite !== undefined && holdoutSuite.length > 0) {
            holdoutLift = verifyMonotoneSuiteLift(holdoutSuite, this.skills, proposedSkill, {
              activePredicates: this.predicates,
              maxCallDepth: this.maxCallDepth,
              maxTotalSteps: this.budget.maxLocalSteps,
            })
            if (holdoutLift.admitted) {
              this.skills.push(proposedSkill)
              promotedSkillId = proposedSkill.id
            }
          } else {
            this.skills.push(proposedSkill)
            promotedSkillId = proposedSkill.id
          }
        }

        const antiUnifiedTemplate = this.recordVerifiedTraceAndTryAntiUnify(task, clonedActions)
        this.verifiedSolves += 1n

        return {
          accepted: {
            actionsExecuted: clonedActions,
            finalState: verified.finalState,
            totalCost: verified.totalCost,
            promotedSkillId,
            antiUnifiedTemplate,
            holdoutLift,
          },
          localStepsSpent,
          unsafeActionsBlocked,
        }
      }

      if (candidate.kind === 'branch_skill') {
        if (
          !isValidBranchSkillExpr(
            candidate.skill,
            MAX_RECURSION_DEPTH,
            MAX_AST_NODES,
            this.skills.length,
            true,
          )
        ) {
          rejectedProposals.push({ candidateId, reason: 'invalid_candidate_shape' })
          failedAttempts.push(`${candidateId}:invalid_candidate_shape`)
          continue
        }
        if (
          candidate.skillArgs !== undefined &&
          !isValidDensePlainJsonArray(candidate.skillArgs, MAX_RECURSION_DEPTH, MAX_AST_NODES)
        ) {
          rejectedProposals.push({ candidateId, reason: 'invalid_candidate_shape' })
          failedAttempts.push(`${candidateId}:invalid_candidate_shape`)
          continue
        }
        // Deep-clone untrusted AST and arguments BEFORE verification and storage (TOCTOU immunity)
        const clonedExpr = cloneBranchSkillExpr(
          candidate.skill as BranchSkillExpr<string, Action>,
        )
        const requiredParams = inferExprParameterCount(clonedExpr)
        const rawArgs = candidate.skillArgs ?? task.candidateParameterArgs ?? []
        if (rawArgs.length < requiredParams) {
          rejectedProposals.push({ candidateId, reason: 'invalid_candidate_shape' })
          failedAttempts.push(`${candidateId}:insufficient_skill_args`)
          continue
        }
        const clonedArgs = rawArgs.map((item) =>
          deepClonePlainData(item, MAX_RECURSION_DEPTH, MAX_AST_NODES),
        ) as Action[]

        const descriptionBits = computeBranchSkillBits(
          clonedExpr,
          actionBits,
          observationBits,
        )
        if (descriptionBits > this.budget.maxDescriptionBits) {
          rejectedProposals.push({ candidateId, reason: 'over_description_budget' })
          failedAttempts.push(`${candidateId}:over_description_budget`)
          continue
        }

        const execution = verifySafeBranchSkill(task.env, clonedExpr, {
          activePredicates: this.predicates,
          familyId: task.familyId,
          library: libraryExprs,
          args: clonedArgs,
          maxCallDepth: this.maxCallDepth,
          maxTotalSteps: remainingSteps,
        })
        localStepsSpent += execution.stepsExecuted
        const stepBudgetErr = this.chargeLocalSteps(execution.stepsExecuted)
        if (execution.unsafeActionBlocked) {
          unsafeActionsBlocked += 1n
          rejectedProposals.push({ candidateId, reason: 'unsafe_action_blocked' })
          failedAttempts.push(`${candidateId}:unsafe_action_blocked`)
          if (stepBudgetErr !== undefined) {
            return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
          }
          continue
        }
        if (stepBudgetErr !== undefined) {
          return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
        }
        if (!execution.valid) {
          rejectedProposals.push({ candidateId, reason: 'failed_verification' })
          failedAttempts.push(`${candidateId}:${execution.status}`)
          continue
        }

        const proposedSkill: StoredVerifiedSkill<string, Action> = {
          id: this.allocateUniqueSkillId(`branch_${task.familyId}`),
          familyId: task.familyId,
          kind: 'branching_skill',
          expr: clonedExpr,
          parameterCount: requiredParams,
          descriptionBits,
          verifiedOnTasks: [task.taskId],
          origin: 'proposer_verified',
        }

        let promotedSkillId: string | undefined
        let holdoutLift: MonotoneSuiteLiftReport | undefined
        if (holdoutSuite !== undefined && holdoutSuite.length > 0) {
          holdoutLift = verifyMonotoneSuiteLift(holdoutSuite, this.skills, proposedSkill, {
            activePredicates: this.predicates,
            maxCallDepth: this.maxCallDepth,
            maxTotalSteps: this.budget.maxLocalSteps,
          })
          if (holdoutLift.admitted) {
            this.skills.push(proposedSkill)
            promotedSkillId = proposedSkill.id
          }
        } else {
          this.skills.push(proposedSkill)
          promotedSkillId = proposedSkill.id
        }

        this.verifiedSolves += 1n
        return {
          accepted: {
            actionsExecuted: execution.actionsExecuted,
            finalState: execution.finalState,
            totalCost: execution.totalCost,
            promotedSkillId,
            holdoutLift,
          },
          localStepsSpent,
          unsafeActionsBlocked,
        }
      }

      rejectedProposals.push({ candidateId, reason: 'invalid_candidate_shape' })
      failedAttempts.push(`${candidateId}:invalid_candidate_shape`)
    }

    return { localStepsSpent, unsafeActionsBlocked }
  }

  private buildProposerQuery(
    task: FirewallTaskRequest<S, RawObs, Action>,
    failedAttempts: readonly string[],
  ): ProposerQuery<string, Action> {
    const initialState = task.env.problem.initialState
    const initialObservation = this.observeState(task.env, initialState, task.familyId)
    const rawActions = task.env.problem.actionsFor(initialState)
    const safeActions: Action[] = []
    for (let index = 0; index < rawActions.length; index += 1) {
      const action = rawActions[index]!
      if (task.env.isActionSafe(initialState, action)) {
        safeActions.push(action)
      }
    }
    const remainingOracleBudget =
      this.budget.maxOracleCalls > this.oracleCallsUsed
        ? this.budget.maxOracleCalls - this.oracleCallsUsed
        : 0n

    return {
      taskId: task.taskId,
      familyId: task.familyId,
      initialObservation,
      availableActions: safeActions,
      failedAttempts: [...failedAttempts],
      remainingOracleBudget,
    }
  }

  /**
   * Solve a task synchronously through the complete firewall pipeline:
   * 1. Try local verified skills / templates (`0` oracle calls, `0` tokens),
   * 2. Evict any stale skill (with transitive `call` cascade & index remap; never on step exhaustion),
   * 3. Query `proposer` within `JointOracleBudget`, validate & deep-clone all candidates through
   *    plain-JSON/AST checks, `isActionSafe`, sealed verification, Kraft-McMillan description cap,
   *    and monotone holdout gating,
   * 4. Automatically anti-unify parameterized templates once `2+` traces accumulate.
   */
  public solveTask(
    task: FirewallTaskRequest<S, RawObs, Action>,
    proposer: UntrustedModelProposer<string, Action>,
  ): FirewallSolveResult<S, Action> {
    const maxOracleRounds = task.maxOracleRounds ?? 1n
    assertPositiveBigInt(maxOracleRounds, 'task.maxOracleRounds')

    const cacheAttempt = this.tryExecuteCachedSkills(task)
    let localStepsThisTask = cacheAttempt.localStepsSpent
    let unsafeActionsBlocked = cacheAttempt.unsafeActionsBlocked
    const evictedSkillIds = [...cacheAttempt.evictedSkillIds]
    const staleSkillEvicted = evictedSkillIds.length > 0

    if (cacheAttempt.hit !== undefined) {
      return {
        solved: true,
        status: 'solved_cached',
        taskId: task.taskId,
        familyId: task.familyId,
        actionsExecuted: cacheAttempt.hit.actionsExecuted,
        finalState: cacheAttempt.hit.finalState,
        totalCost: cacheAttempt.hit.totalCost,
        usedSkillId: cacheAttempt.hit.skillId,
        staleSkillEvicted,
        evictedSkillIds,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        unsafeActionsBlocked,
        rejectedProposals: [],
        budgetUsage: this.getBudgetUsage(),
      }
    }

    if (cacheAttempt.budgetFailure !== undefined) {
      return {
        solved: false,
        status: cacheAttempt.budgetFailure,
        taskId: task.taskId,
        familyId: task.familyId,
        actionsExecuted: [],
        finalState: task.env.problem.initialState,
        totalCost: 0n,
        staleSkillEvicted,
        evictedSkillIds,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        unsafeActionsBlocked,
        rejectedProposals: [],
        budgetUsage: this.getBudgetUsage(),
      }
    }

    let oracleCallsThisTask = 0n
    let tokensUsedThisTask = 0n
    const rejectedProposals: RejectedProposalRecord[] = []
    const failedAttempts: string[] = []

    for (let round = 0n; round < maxOracleRounds; round += 1n) {
      const preBudgetErr = this.checkBeforeOracleCall(true)
      if (preBudgetErr !== undefined) {
        return {
          solved: false,
          status: preBudgetErr,
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: [],
          finalState: task.env.problem.initialState,
          totalCost: 0n,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          budgetUsage: this.getBudgetUsage(),
        }
      }

      const query = this.buildProposerQuery(task, failedAttempts)
      const response = proposer.propose(query)
      const effectiveTokens = validateAndMeasureProposerResponse(response)
      oracleCallsThisTask += 1n
      tokensUsedThisTask += effectiveTokens
      const postBudgetErr = this.chargeOracleResponse(effectiveTokens)
      if (postBudgetErr !== undefined) {
        return {
          solved: false,
          status: postBudgetErr,
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: [],
          finalState: task.env.problem.initialState,
          totalCost: 0n,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          budgetUsage: this.getBudgetUsage(),
        }
      }

      const screened = this.screenProposerResponse(task, response, rejectedProposals, failedAttempts)
      localStepsThisTask += screened.localStepsSpent
      unsafeActionsBlocked += screened.unsafeActionsBlocked

      if (screened.budgetFailure !== undefined) {
        return {
          solved: false,
          status: screened.budgetFailure,
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: [],
          finalState: task.env.problem.initialState,
          totalCost: 0n,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          budgetUsage: this.getBudgetUsage(),
        }
      }

      if (screened.accepted !== undefined) {
        return {
          solved: true,
          status: 'solved_proposed',
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: screened.accepted.actionsExecuted,
          finalState: screened.accepted.finalState,
          totalCost: screened.accepted.totalCost,
          promotedSkillId: screened.accepted.promotedSkillId,
          antiUnifiedTemplate: screened.accepted.antiUnifiedTemplate,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          holdoutLift: screened.accepted.holdoutLift,
          budgetUsage: this.getBudgetUsage(),
        }
      }
    }

    return {
      solved: false,
      status: 'unsolved',
      taskId: task.taskId,
      familyId: task.familyId,
      actionsExecuted: [],
      finalState: task.env.problem.initialState,
      totalCost: 0n,
      staleSkillEvicted,
      evictedSkillIds,
      oracleCallsThisTask,
      tokensUsedThisTask,
      localStepsThisTask,
      unsafeActionsBlocked,
      rejectedProposals,
      budgetUsage: this.getBudgetUsage(),
    }
  }

  /**
   * Async companion to `solveTask` for plugging real async LLM SDK proposers directly
   * into the exact same pure-discrete sealed firewall.
   */
  public async solveTaskAsync(
    task: FirewallTaskRequest<S, RawObs, Action>,
    asyncProposer: AsyncUntrustedModelProposer<string, Action>,
    options?: { readonly skipCache?: boolean },
  ): Promise<FirewallSolveResult<S, Action>> {
    const maxOracleRounds = task.maxOracleRounds ?? 1n
    assertPositiveBigInt(maxOracleRounds, 'task.maxOracleRounds')

    const cacheAttempt =
      options?.skipCache === true
        ? {
            localStepsSpent: 0n,
            unsafeActionsBlocked: 0n,
            evictedSkillIds: [] as readonly string[],
          }
        : this.tryExecuteCachedSkills(task)
    let localStepsThisTask = cacheAttempt.localStepsSpent
    let unsafeActionsBlocked = cacheAttempt.unsafeActionsBlocked
    const evictedSkillIds = [...cacheAttempt.evictedSkillIds]
    const staleSkillEvicted = evictedSkillIds.length > 0

    if (cacheAttempt.hit !== undefined) {
      return {
        solved: true,
        status: 'solved_cached',
        taskId: task.taskId,
        familyId: task.familyId,
        actionsExecuted: cacheAttempt.hit.actionsExecuted,
        finalState: cacheAttempt.hit.finalState,
        totalCost: cacheAttempt.hit.totalCost,
        usedSkillId: cacheAttempt.hit.skillId,
        staleSkillEvicted,
        evictedSkillIds,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        unsafeActionsBlocked,
        rejectedProposals: [],
        budgetUsage: this.getBudgetUsage(),
      }
    }

    if (cacheAttempt.budgetFailure !== undefined) {
      return {
        solved: false,
        status: cacheAttempt.budgetFailure,
        taskId: task.taskId,
        familyId: task.familyId,
        actionsExecuted: [],
        finalState: task.env.problem.initialState,
        totalCost: 0n,
        staleSkillEvicted,
        evictedSkillIds,
        oracleCallsThisTask: 0n,
        tokensUsedThisTask: 0n,
        localStepsThisTask,
        unsafeActionsBlocked,
        rejectedProposals: [],
        budgetUsage: this.getBudgetUsage(),
      }
    }

    let oracleCallsThisTask = 0n
    let tokensUsedThisTask = 0n
    const rejectedProposals: RejectedProposalRecord[] = []
    const failedAttempts: string[] = []

    for (let round = 0n; round < maxOracleRounds; round += 1n) {
      const preBudgetErr = this.checkBeforeOracleCall(true)
      if (preBudgetErr !== undefined) {
        return {
          solved: false,
          status: preBudgetErr,
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: [],
          finalState: task.env.problem.initialState,
          totalCost: 0n,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          budgetUsage: this.getBudgetUsage(),
        }
      }

      const query = this.buildProposerQuery(task, failedAttempts)
      const response = await asyncProposer.propose(query)
      const effectiveTokens = validateAndMeasureProposerResponse(response)
      oracleCallsThisTask += 1n
      tokensUsedThisTask += effectiveTokens
      const postBudgetErr = this.chargeOracleResponse(effectiveTokens)
      if (postBudgetErr !== undefined) {
        return {
          solved: false,
          status: postBudgetErr,
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: [],
          finalState: task.env.problem.initialState,
          totalCost: 0n,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          budgetUsage: this.getBudgetUsage(),
        }
      }

      const screened = this.screenProposerResponse(task, response, rejectedProposals, failedAttempts)
      localStepsThisTask += screened.localStepsSpent
      unsafeActionsBlocked += screened.unsafeActionsBlocked

      if (screened.budgetFailure !== undefined) {
        return {
          solved: false,
          status: screened.budgetFailure,
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: [],
          finalState: task.env.problem.initialState,
          totalCost: 0n,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          budgetUsage: this.getBudgetUsage(),
        }
      }

      if (screened.accepted !== undefined) {
        return {
          solved: true,
          status: 'solved_proposed',
          taskId: task.taskId,
          familyId: task.familyId,
          actionsExecuted: screened.accepted.actionsExecuted,
          finalState: screened.accepted.finalState,
          totalCost: screened.accepted.totalCost,
          promotedSkillId: screened.accepted.promotedSkillId,
          antiUnifiedTemplate: screened.accepted.antiUnifiedTemplate,
          staleSkillEvicted,
          evictedSkillIds,
          oracleCallsThisTask,
          tokensUsedThisTask,
          localStepsThisTask,
          unsafeActionsBlocked,
          rejectedProposals,
          holdoutLift: screened.accepted.holdoutLift,
          budgetUsage: this.getBudgetUsage(),
        }
      }
    }

    return {
      solved: false,
      status: 'unsolved',
      taskId: task.taskId,
      familyId: task.familyId,
      actionsExecuted: [],
      finalState: task.env.problem.initialState,
      totalCost: 0n,
      staleSkillEvicted,
      evictedSkillIds,
      oracleCallsThisTask,
      tokensUsedThisTask,
      localStepsThisTask,
      unsafeActionsBlocked,
      rejectedProposals,
      budgetUsage: this.getBudgetUsage(),
    }
  }

  /**
   * Contradiction-driven alias predicate refinement: queries the untrusted proposer for
   * candidate `observation_predicate` specs (capped at `<= 32` AST nodes), deterministically
   * verifies separation on `(witness.rawObservationA, witness.rawObservationB)`, rejects
   * bogus/constant/oversized predicates, activates the first verified separating predicate,
   * and transitively evicts any existing observation-dependent (`if_obs`/`while_fuel`,
   * including transitive `call(k)` dependents) skills for `witness.familyId`.
   */
  public refineAliasWithProposer(
    env: VerifiedTaskEnvironment<S, RawObs, Action>,
    witness: AliasContradictionWitness<RawObs, Action>,
    proposer: UntrustedModelProposer<string, Action>,
  ): AliasRefinementResult {
    const preBudgetErr = this.checkBeforeOracleCall(false)
    if (preBudgetErr !== undefined) {
      return {
        refined: false,
        status: preBudgetErr === 'step_budget_exhausted' ? 'weighted_budget_exhausted' : preBudgetErr,
        evictedObservationSkillIds: [],
        rejectedCandidateIds: [],
        oracleCallsUsed: 0n,
        tokensUsed: 0n,
      }
    }

    const remainingOracleBudget =
      this.budget.maxOracleCalls > this.oracleCallsUsed
        ? this.budget.maxOracleCalls - this.oracleCallsUsed
        : 0n

    const response = proposer.propose({
      taskId: `alias_refine_${witness.familyId}`,
      familyId: witness.familyId,
      initialObservation: `coarse:${witness.coarseSignature}`,
      availableActions: [],
      failedAttempts: [
        `alias_contradiction:${witness.outcomeSignatureA}!=${witness.outcomeSignatureB}`,
      ],
      remainingOracleBudget,
      aliasContradictionSummary: `coarse=${witness.coarseSignature}|rawA=${String(witness.rawObservationA)}|rawB=${String(witness.rawObservationB)}`,
    })

    const effectiveTokens = validateAndMeasureProposerResponse(response)
    const postBudgetErr = this.chargeOracleResponse(effectiveTokens)
    if (postBudgetErr !== undefined) {
      return {
        refined: false,
        status: postBudgetErr === 'step_budget_exhausted' ? 'weighted_budget_exhausted' : postBudgetErr,
        evictedObservationSkillIds: [],
        rejectedCandidateIds: [],
        oracleCallsUsed: 1n,
        tokensUsed: effectiveTokens,
      }
    }

    const rejectedCandidateIds: string[] = []
    for (let index = 0; index < response.candidates.length; index += 1) {
      const candidate = response.candidates[index]!
      const candidateId =
        typeof candidate.id === 'string' && candidate.id.length > 0
          ? candidate.id
          : `candidate_${index}`
      if (candidate.kind !== 'observation_predicate' || candidate.predicateSpec === undefined) {
        rejectedCandidateIds.push(candidateId)
        continue
      }
      if (
        !verifyPredicateSeparatesAlias(
          env,
          witness,
          candidate.predicateSpec,
          MAX_ACCEPTED_PREDICATE_NODES,
        )
      ) {
        rejectedCandidateIds.push(candidateId)
        continue
      }
      const acceptedPredicate: ActiveObservationPredicate = {
        id: this.allocateUniquePredicateId(`pred_${witness.familyId}`),
        familyId: witness.familyId,
        spec: clonePredicateSpec(candidate.predicateSpec),
      }
      this.predicates.push(acceptedPredicate)

      // Compute transitive observation-dependent skills across call(k) references
      const obsDependentIndices = new Set<number>()
      for (let skillIndex = 0; skillIndex < this.skills.length; skillIndex += 1) {
        if (exprUsesObservation(this.skills[skillIndex]!.expr)) {
          obsDependentIndices.add(skillIndex)
        }
      }
      let changed = true
      while (changed) {
        changed = false
        for (let skillIndex = 0; skillIndex < this.skills.length; skillIndex += 1) {
          if (obsDependentIndices.has(skillIndex)) {
            continue
          }
          const refs = collectReferencedCallIndices(this.skills[skillIndex]!.expr)
          for (const targetIndex of refs) {
            if (obsDependentIndices.has(targetIndex)) {
              obsDependentIndices.add(skillIndex)
              changed = true
              break
            }
          }
        }
      }

      const obsDependentIds = new Set<string>()
      for (const skillIndex of obsDependentIndices) {
        const skill = this.skills[skillIndex]!
        if (skill.familyId === witness.familyId) {
          obsDependentIds.add(skill.id)
        }
      }
      const evictedObservationSkillIds = this.evictSkillsWithCascadeAndRemap(obsDependentIds)

      return {
        refined: true,
        status: 'refined',
        acceptedPredicate: cloneActivePredicate(acceptedPredicate),
        evictedObservationSkillIds,
        rejectedCandidateIds,
        oracleCallsUsed: 1n,
        tokensUsed: effectiveTokens,
      }
    }

    return {
      refined: false,
      status: 'no_separating_predicate',
      evictedObservationSkillIds: [],
      rejectedCandidateIds,
      oracleCallsUsed: 1n,
      tokensUsed: effectiveTokens,
    }
  }
}

/**
 * Thin standalone async helper delegating directly to `agent.solveTaskAsync(...)` so any
 * async LLM SDK proposer (`AsyncUntrustedModelProposer`) plugs cleanly into Link's pure-discrete
 * firewall with zero impedance mismatch.
 */
export async function solveWithAsyncProposer<S, RawObs, Action>(
  agent: ProposerFirewallAgent<S, RawObs, Action>,
  task: FirewallTaskRequest<S, RawObs, Action>,
  asyncProposer: AsyncUntrustedModelProposer<string, Action>,
): Promise<FirewallSolveResult<S, Action>> {
  return agent.solveTaskAsync(task, asyncProposer)
}
