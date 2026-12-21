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
 *    - Pre-execution destructive-action sandbox guard (`isActionSafe` checked BEFORE `step`),
 *    - Coarse slot extraction + pure-discrete `ObservationPredicateSpec` evaluator
 *      (`equals`, `contains_token`, `slot_equals`, `not`, `and`, `or`; zero `eval`),
 *    - Contradiction-driven alias predicate refinement (`detectAliasContradiction`,
 *      `verifyPredicateSeparatesAlias`, `refineAliasWithProposer`).
 * 3. Exact Joint Oracle/Token + Local Execution Budget (`JointCostWeights`, `JointOracleBudget`):
 *    - Exact `bigint` billing matching Lean Theorem 28 (`UntrustedProposerFirewall.lean`)
 *      bit-for-bit (`computeJointWeightedCost`, `computeRawVsCachedOracleSavings`),
 *    - Fail-closed ceiling checks before and after every oracle call and local execution step.
 * 4. Pure-Integer FIPS-180-4 SHA-256 Content-Addressed Persistent Skill Store:
 *    - Zero-dependency pure-integer `sha256HexUtf8`,
 *    - Canonical JSON serialization (`serializeVerifiedSkillStore`) and fail-closed
 *      deserialization (`loadVerifiedSkillStore`) rejecting any single-bit tamper or schema flaw.
 * 5. Sealed Verifier, Monotone Holdout Promotion, Automatic Anti-Unification & Eviction:
 *    - Fast `0`-oracle-call local skill reuse (concrete, branching, and parameterized templates),
 *    - Immediate live world-shift stale-skill eviction (`staleSkillEvicted`),
 *    - Sealed monotone holdout gate (`verifyMonotoneSuiteLift`, `runFirewallHoldoutRounds`),
 *    - Automatic structural anti-unification (`antiUnifyTracesToParameterizedSkill`) once
 *      `2+` verified traces accumulate for a family, verified under exact Kraft-McMillan MDL.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external imports.
 */

import {
  type BranchSkillExecutionStatus,
  type BranchSkillExpr,
  type ParameterizedFamilyMdlReport,
  antiUnifyTracesToParameterizedSkill,
  buildFlatBranchSkillExpr,
  computeBranchInvocationBits,
  computeBranchLibraryBits,
  computeBranchSkillBits,
  computeParameterizedFamilyMdlReport,
  executeBranchSkill,
  formatBranchSkillExpr,
} from './branching-parameterized-skills'
import {
  computeFlatSequenceBits,
  exactBitWidth,
} from './recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
  verifyPlanOnProblem,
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
  readonly templateBits: bigint
  readonly perTaskInvocationBits: bigint
  readonly flatTaskBits: bigint
  readonly observedFamilyMdl: ParameterizedFamilyMdlReport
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
 * 6. Internal Validation Helpers
 * ========================================================================== */

const MAX_RECURSION_DEPTH = 64
const NON_NEGATIVE_INT_REGEX = /^(?:0|[1-9][0-9]*)$/
const SHA256_HEX_REGEX = /^[0-9a-f]{64}$/

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertNonNegativeInteger(value: number, label: string): void {
  if (!Number.isInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative integer (got ${String(value)})`)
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
  return value !== null && typeof value === 'object' && !Array.isArray(value)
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

function canonicalValueKey(value: unknown): string {
  if (typeof value === 'bigint') {
    return `bigint:${value.toString()}`
  }
  if (value === null || typeof value !== 'object') {
    return `${typeof value}:${String(value)}`
  }
  if (Array.isArray(value)) {
    const items: string[] = []
    for (let index = 0; index < value.length; index += 1) {
      items.push(canonicalValueKey(value[index]))
    }
    return `arr:[${items.join(',')}]`
  }
  const record = value as Record<string, unknown>
  const keys = Object.keys(record).sort()
  const pairs: Array<readonly [string, string]> = []
  for (let index = 0; index < keys.length; index += 1) {
    const key = keys[index]!
    pairs.push([key, canonicalValueKey(record[key])])
  }
  return `obj:${JSON.stringify(pairs)}`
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
 * depth-capped against pathological nesting).
 */
export function isValidObservationPredicateSpec(
  value: unknown,
  depth: number = 0,
): value is ObservationPredicateSpec {
  if (depth > MAX_RECURSION_DEPTH || !isPlainRecord(value)) {
    return false
  }
  const kind = value.kind
  if (kind === 'equals') {
    return hasExactKeys(value, ['kind', 'expected']) && typeof value.expected === 'string'
  }
  if (kind === 'contains_token') {
    return hasExactKeys(value, ['kind', 'token']) && typeof value.token === 'string'
  }
  if (kind === 'slot_equals') {
    return (
      hasExactKeys(value, ['kind', 'slot', 'expected']) &&
      typeof value.slot === 'string' &&
      typeof value.expected === 'string'
    )
  }
  if (kind === 'not') {
    return (
      hasExactKeys(value, ['kind', 'inner']) &&
      isValidObservationPredicateSpec(value.inner, depth + 1)
    )
  }
  if (kind === 'and' || kind === 'or') {
    return (
      hasExactKeys(value, ['kind', 'left', 'right']) &&
      isValidObservationPredicateSpec(value.left, depth + 1) &&
      isValidObservationPredicateSpec(value.right, depth + 1)
    )
  }
  return false
}

/**
 * Pure-discrete deterministic evaluator for `ObservationPredicateSpec` over raw text and
 * extracted coarse slots (zero `eval`, zero arbitrary JS execution).
 */
export function evaluateObservationPredicateSpec(
  rawText: string,
  slots: Readonly<Record<string, string>>,
  spec: ObservationPredicateSpec,
): boolean {
  switch (spec.kind) {
    case 'equals':
      return rawText === spec.expected
    case 'contains_token':
      return spec.token.length > 0 && rawText.includes(spec.token)
    case 'slot_equals':
      return (
        Object.prototype.hasOwnProperty.call(slots, spec.slot) &&
        slots[spec.slot] === spec.expected
      )
    case 'not':
      return !evaluateObservationPredicateSpec(rawText, slots, spec.inner)
    case 'and':
      return (
        evaluateObservationPredicateSpec(rawText, slots, spec.left) &&
        evaluateObservationPredicateSpec(rawText, slots, spec.right)
      )
    case 'or':
      return (
        evaluateObservationPredicateSpec(rawText, slots, spec.left) ||
        evaluateObservationPredicateSpec(rawText, slots, spec.right)
      )
  }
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
 * Deterministically verify that a proposed `ObservationPredicateSpec` strictly separates
 * two aliased raw observations (`pred(rawA) !== pred(rawB)`).
 */
export function verifyPredicateSeparatesAlias<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  witness: AliasContradictionWitness<RawObs, Action>,
  spec: ObservationPredicateSpec,
): boolean {
  if (!isValidObservationPredicateSpec(spec)) {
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
 * Exact comparison of raw per-task prompting vs. cached firewall execution matching
 * Lean Theorem 28 Part 3 (`rawProposerTotalCost` vs. `cachedFirewallTotalCost`) bit-for-bit.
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

function canonicalizeJsonValue(value: unknown): string {
  if (value === null || typeof value !== 'object') {
    return JSON.stringify(value)
  }
  if (Array.isArray(value)) {
    const items: string[] = []
    for (let index = 0; index < value.length; index += 1) {
      items.push(canonicalizeJsonValue(value[index]))
    }
    return `[${items.join(',')}]`
  }
  const record = value as Record<string, unknown>
  const keys = Object.keys(record).sort()
  const entries: string[] = []
  for (let index = 0; index < keys.length; index += 1) {
    const key = keys[index]!
    const fieldValue = record[key]
    if (fieldValue !== undefined) {
      entries.push(`${JSON.stringify(key)}:${canonicalizeJsonValue(fieldValue)}`)
    }
  }
  return `{${entries.join(',')}}`
}

function encodeBranchSkillExprJson<Obs, Action>(
  expr: BranchSkillExpr<Obs, Action>,
): Record<string, unknown> {
  switch (expr.kind) {
    case 'atom':
      return { kind: 'atom', action: expr.action }
    case 'seq':
      return {
        kind: 'seq',
        left: encodeBranchSkillExprJson(expr.left),
        right: encodeBranchSkillExprJson(expr.right),
      }
    case 'param':
      assertNonNegativeInteger(expr.slot, 'param.slot')
      return { kind: 'param', slot: expr.slot }
    case 'call':
      assertNonNegativeInteger(expr.skillIndex, 'call.skillIndex')
      return { kind: 'call', skillIndex: expr.skillIndex }
    case 'if_obs':
      return {
        kind: 'if_obs',
        expectedObservation: expr.expectedObservation,
        thenBranch: encodeBranchSkillExprJson(expr.thenBranch),
        elseBranch: encodeBranchSkillExprJson(expr.elseBranch),
      }
    case 'while_fuel':
      assertNonNegativeBigInt(expr.maxIterations, 'while_fuel.maxIterations')
      return {
        kind: 'while_fuel',
        guardObservation: expr.guardObservation,
        maxIterations: expr.maxIterations.toString(),
        body: encodeBranchSkillExprJson(expr.body),
      }
  }
}

function parseNonNegativeBigIntString(value: unknown): bigint | undefined {
  if (typeof value !== 'string' || !NON_NEGATIVE_INT_REGEX.test(value)) {
    return undefined
  }
  return BigInt(value)
}

function decodeBranchSkillExprJson<Obs, Action>(
  value: unknown,
  depth: number = 0,
): BranchSkillExpr<Obs, Action> | undefined {
  if (depth > MAX_RECURSION_DEPTH || !isPlainRecord(value)) {
    return undefined
  }
  const kind = value.kind
  if (kind === 'atom') {
    if (!hasExactKeys(value, ['kind', 'action']) || value.action === undefined) {
      return undefined
    }
    return { kind: 'atom', action: value.action as Action }
  }
  if (kind === 'seq') {
    if (!hasExactKeys(value, ['kind', 'left', 'right'])) {
      return undefined
    }
    const left = decodeBranchSkillExprJson<Obs, Action>(value.left, depth + 1)
    const right = decodeBranchSkillExprJson<Obs, Action>(value.right, depth + 1)
    if (left === undefined || right === undefined) {
      return undefined
    }
    return { kind: 'seq', left, right }
  }
  if (kind === 'param') {
    if (
      !hasExactKeys(value, ['kind', 'slot']) ||
      typeof value.slot !== 'number' ||
      !Number.isInteger(value.slot) ||
      value.slot < 0
    ) {
      return undefined
    }
    return { kind: 'param', slot: value.slot }
  }
  if (kind === 'call') {
    if (
      !hasExactKeys(value, ['kind', 'skillIndex']) ||
      typeof value.skillIndex !== 'number' ||
      !Number.isInteger(value.skillIndex) ||
      value.skillIndex < 0
    ) {
      return undefined
    }
    return { kind: 'call', skillIndex: value.skillIndex }
  }
  if (kind === 'if_obs') {
    if (
      !hasExactKeys(value, ['kind', 'expectedObservation', 'thenBranch', 'elseBranch']) ||
      value.expectedObservation === undefined
    ) {
      return undefined
    }
    const thenBranch = decodeBranchSkillExprJson<Obs, Action>(value.thenBranch, depth + 1)
    const elseBranch = decodeBranchSkillExprJson<Obs, Action>(value.elseBranch, depth + 1)
    if (thenBranch === undefined || elseBranch === undefined) {
      return undefined
    }
    return {
      kind: 'if_obs',
      expectedObservation: value.expectedObservation as Obs,
      thenBranch,
      elseBranch,
    }
  }
  if (kind === 'while_fuel') {
    if (
      !hasExactKeys(value, ['kind', 'guardObservation', 'maxIterations', 'body']) ||
      value.guardObservation === undefined
    ) {
      return undefined
    }
    const maxIterations = parseNonNegativeBigIntString(value.maxIterations)
    const body = decodeBranchSkillExprJson<Obs, Action>(value.body, depth + 1)
    if (maxIterations === undefined || body === undefined) {
      return undefined
    }
    return {
      kind: 'while_fuel',
      guardObservation: value.guardObservation as Obs,
      maxIterations,
      body,
    }
  }
  return undefined
}

function buildSerializableStorePayload<Obs, Action>(
  skills: readonly StoredVerifiedSkill<Obs, Action>[],
  predicates: readonly ActiveObservationPredicate[],
  telemetry: SkillStoreTelemetry,
): Record<string, unknown> {
  assertNonNegativeBigInt(telemetry.oracleCallsSaved, 'telemetry.oracleCallsSaved')
  assertNonNegativeBigInt(telemetry.verifiedSolves, 'telemetry.verifiedSolves')
  assertNonNegativeBigInt(telemetry.staleEvictions, 'telemetry.staleEvictions')

  const encodedSkills: Record<string, unknown>[] = []
  for (let index = 0; index < skills.length; index += 1) {
    const skill = skills[index]!
    assertNonNegativeInteger(skill.parameterCount, `skills[${index}].parameterCount`)
    assertNonNegativeBigInt(skill.descriptionBits, `skills[${index}].descriptionBits`)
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

  const encodedPredicates: Record<string, unknown>[] = []
  for (let index = 0; index < predicates.length; index += 1) {
    const pred = predicates[index]!
    encodedPredicates.push({
      id: pred.id,
      familyId: pred.familyId,
      spec: pred.spec,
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
 */
export function serializeVerifiedSkillStore<Obs, Action>(input: {
  readonly skills: readonly StoredVerifiedSkill<Obs, Action>[]
  readonly predicates: readonly ActiveObservationPredicate[]
  readonly telemetry: SkillStoreTelemetry
}): SerializedSkillStoreEnvelope<Obs, Action> {
  const payload = buildSerializableStorePayload(input.skills, input.predicates, input.telemetry)
  const canonicalPayload = canonicalizeJsonValue(payload)
  const contentSha256 = sha256HexUtf8(canonicalPayload)
  const fullEnvelope = {
    ...payload,
    contentSha256,
  }
  const json = canonicalizeJsonValue(fullEnvelope)
  const store: ContentAddressedSkillStore<Obs, Action> = {
    schemaVersion: 1,
    skills: input.skills,
    predicates: input.predicates,
    telemetry: input.telemetry,
    contentSha256,
  }
  return { json, contentSha256, store }
}

/**
 * Fail-closed deserializer for a SHA-256 content-addressed persistent skill store.
 * Rejects invalid JSON, invalid/wrong schema version, missing/extra fields, invalid AST
 * or predicate specs, or ANY single-bit payload/digest tamper (`digest_mismatch`).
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

  const decodedSkills: StoredVerifiedSkill<Obs, Action>[] = []
  for (let index = 0; index < parsed.skills.length; index += 1) {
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
    if (typeof rawSkill.id !== 'string' || rawSkill.id.length === 0) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].id must be non-empty string` }
    }
    if (typeof rawSkill.familyId !== 'string' || rawSkill.familyId.length === 0) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].familyId must be non-empty string` }
    }
    if (
      rawSkill.kind !== 'concrete_plan' &&
      rawSkill.kind !== 'parameterized_template' &&
      rawSkill.kind !== 'branching_skill'
    ) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].kind is invalid` }
    }
    if (
      rawSkill.origin !== 'proposer_verified' &&
      rawSkill.origin !== 'anti_unified' &&
      rawSkill.origin !== 'branch_synthesized'
    ) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].origin is invalid` }
    }
    if (
      typeof rawSkill.parameterCount !== 'number' ||
      !Number.isInteger(rawSkill.parameterCount) ||
      rawSkill.parameterCount < 0
    ) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].parameterCount is invalid` }
    }
    const descriptionBits = parseNonNegativeBigIntString(rawSkill.descriptionBits)
    if (descriptionBits === undefined) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].descriptionBits is invalid` }
    }
    if (!Array.isArray(rawSkill.verifiedOnTasks)) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].verifiedOnTasks must be array` }
    }
    const verifiedOnTasks: string[] = []
    for (let taskIndex = 0; taskIndex < rawSkill.verifiedOnTasks.length; taskIndex += 1) {
      const taskId = rawSkill.verifiedOnTasks[taskIndex]
      if (typeof taskId !== 'string') {
        return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].verifiedOnTasks[${taskIndex}] must be string` }
      }
      verifiedOnTasks.push(taskId)
    }
    const expr = decodeBranchSkillExprJson<Obs, Action>(rawSkill.expr)
    if (expr === undefined) {
      return { ok: false, reason: 'invalid_schema', detail: `skills[${index}].expr is invalid` }
    }
    decodedSkills.push({
      id: rawSkill.id,
      familyId: rawSkill.familyId,
      kind: rawSkill.kind,
      expr,
      parameterCount: rawSkill.parameterCount,
      descriptionBits,
      verifiedOnTasks,
      origin: rawSkill.origin,
    })
  }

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
      !isValidObservationPredicateSpec(rawPred.spec)
    ) {
      return {
        ok: false,
        reason: 'invalid_schema',
        detail: `predicates[${index}] failed schema validation`,
      }
    }
    decodedPredicates.push({
      id: rawPred.id,
      familyId: rawPred.familyId,
      spec: rawPred.spec,
    })
  }

  const telemetry: SkillStoreTelemetry = {
    oracleCallsSaved,
    verifiedSolves,
    staleEvictions,
  }

  const canonicalPayload = canonicalizeJsonValue(
    buildSerializableStorePayload(decodedSkills, decodedPredicates, telemetry),
  )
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
 * `isActionSafe(state, action)` BEFORE calling `problem.step`, action admissibility,
 * viability at every state, step budget cap, and exact goal reachability.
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
  // Double-check against universal-solver's sealed verifier when valid
  if (reachedGoal) {
    const sealed = verifyPlanOnProblem(problem, actions)
    if (!sealed.valid) {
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
  }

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
 * any unsafe action via `env.isActionSafe` BEFORE `problem.step` can ever be called.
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

  const guardedProblem: UniversalDiscreteProblem<S, Action> = {
    initialState: env.problem.initialState,
    encodeState: env.problem.encodeState,
    encodeAction: env.problem.encodeAction,
    isViable: env.problem.isViable,
    isGoal: env.problem.isGoal,
    actionsFor: (state) => {
      const rawActions = env.problem.actionsFor(state)
      const safeActions: Action[] = []
      for (let index = 0; index < rawActions.length; index += 1) {
        const candidate = rawActions[index]!
        if (env.isActionSafe(state, candidate)) {
          safeActions.push(candidate)
        }
      }
      return safeActions
    },
    step: (state, action) => {
      if (!env.isActionSafe(state, action)) {
        unsafeActionBlocked = true
        blockedAction = action
        return undefined
      }
      return env.problem.step(state, action)
    },
  }

  // Also pre-check unsafe actions that might have been filtered out of actionsFor
  const checkingProblem: UniversalDiscreteProblem<S, Action> = {
    ...guardedProblem,
    actionsFor: (state) => env.problem.actionsFor(state),
  }

  const execution = executeBranchSkill(
    {
      problem: checkingProblem,
      observe: (state) =>
        extractRefinedObservation(env, state, options.activePredicates, options.familyId),
      library: options.library,
      args: options.args,
      maxCallDepth: options.maxCallDepth,
      maxTotalSteps: options.maxTotalSteps,
    },
    expr,
  )

  const stepsExecuted = BigInt(execution.actionsExecuted.length)
  if (unsafeActionBlocked) {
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
 */
function discoverSingleSlotCandidateArgs<S, RawObs, Action>(
  env: VerifiedTaskEnvironment<S, RawObs, Action>,
  expr: BranchSkillExpr<string, Action>,
  maxPrefixSteps: bigint,
): readonly Action[] {
  const prefixAtoms: Action[] = []
  const stack: BranchSkillExpr<string, Action>[] = [expr]
  let foundParam0 = false

  while (stack.length > 0) {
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
    return []
  }

  const isViable = env.problem.isViable ?? (() => true)
  let currentState = env.problem.initialState
  if (!isViable(currentState)) {
    return []
  }
  let steps = 0n
  for (let index = 0; index < prefixAtoms.length; index += 1) {
    if (steps >= maxPrefixSteps) {
      return []
    }
    const action = prefixAtoms[index]!
    if (!env.isActionSafe(currentState, action)) {
      return []
    }
    const admissible = env.problem.actionsFor(currentState)
    if (!isActionAdmissible(action, admissible, env.problem.encodeAction)) {
      return []
    }
    const transition = env.problem.step(currentState, action)
    if (transition === undefined || !isViable(transition.nextState)) {
      return []
    }
    steps += 1n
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
  return safeCandidates
}

function canSkillSolveHoldoutTask<S, RawObs, Action>(
  skill: StoredVerifiedSkill<string, Action>,
  task: HoldoutTaskSpec<S, RawObs, Action>,
  libraryExprs: readonly BranchSkillExpr<string, Action>[],
  activePredicates: readonly ActiveObservationPredicate[],
  maxCallDepth: bigint,
  maxTotalSteps: bigint,
): boolean {
  if (skill.parameterCount === 0) {
    const outcome = verifySafeBranchSkill(task.env, skill.expr, {
      activePredicates,
      familyId: task.familyId,
      library: libraryExprs,
      args: [],
      maxCallDepth,
      maxTotalSteps,
    })
    return outcome.valid
  }

  if (task.skillArgs !== undefined && task.skillArgs.length >= skill.parameterCount) {
    const outcome = verifySafeBranchSkill(task.env, skill.expr, {
      activePredicates,
      familyId: task.familyId,
      library: libraryExprs,
      args: task.skillArgs,
      maxCallDepth,
      maxTotalSteps,
    })
    if (outcome.valid) {
      return true
    }
  }

  if (skill.parameterCount === 1) {
    const discovered = discoverSingleSlotCandidateArgs(task.env, skill.expr, maxTotalSteps)
    for (let index = 0; index < discovered.length; index += 1) {
      const outcome = verifySafeBranchSkill(task.env, skill.expr, {
        activePredicates,
        familyId: task.familyId,
        library: libraryExprs,
        args: [discovered[index]!],
        maxCallDepth,
        maxTotalSteps,
      })
      if (outcome.valid) {
        return true
      }
    }
  }

  return false
}

/**
 * Sealed Blum-Hardt / monotone holdout verifier: tests whether adding `candidateSkill` to
 * `currentSkills` strictly increases verified safe capability on `holdoutSuite` with ZERO
 * regressions on any previously solved holdout task.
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
  const skillsAfter: StoredVerifiedSkill<string, Action>[] = [...currentSkills, candidateSkill]
  const exprsAfter: BranchSkillExpr<string, Action>[] = [...exprsBefore, candidateSkill.expr]

  let solvedBefore = 0n
  let solvedAfter = 0n
  let regressions = 0n

  for (let taskIndex = 0; taskIndex < holdoutSuite.length; taskIndex += 1) {
    const task = holdoutSuite[taskIndex]!
    let beforeSolved = false
    for (let skillIndex = 0; skillIndex < currentSkills.length; skillIndex += 1) {
      if (
        canSkillSolveHoldoutTask(
          currentSkills[skillIndex]!,
          task,
          exprsBefore,
          options.activePredicates,
          options.maxCallDepth,
          options.maxTotalSteps,
        )
      ) {
        beforeSolved = true
        break
      }
    }

    let afterSolved = false
    for (let skillIndex = 0; skillIndex < skillsAfter.length; skillIndex += 1) {
      if (
        canSkillSolveHoldoutTask(
          skillsAfter[skillIndex]!,
          task,
          exprsAfter,
          options.activePredicates,
          options.maxCallDepth,
          options.maxTotalSteps,
        )
      ) {
        afterSolved = true
        break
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
    strictLift,
    admitted: regressions === 0n && strictLift,
  }
}

/**
 * Multi-round sealed holdout firewall loop mirroring Lean Theorem 28 Part 2
 * (`runFirewallRounds`): queries an arbitrary untrusted proposer for `rounds` rounds,
 * enforces `isActionSafe`, `maxDescriptionBits`, and strict monotone holdout lift,
 * and proves zero unsound promotions and zero capability regressions across all rounds.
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

  const skills: StoredVerifiedSkill<string, Action>[] = [...(options.initialSkills ?? [])]
  const activePredicates = options.activePredicates ?? []
  const roundRecords: HoldoutRoundRecord[] = []
  let totalPromotions = 0n
  let totalRejected = 0n
  let totalUnsafeBlocked = 0n
  let capabilityMonotone = true

  const measureCapability = (): bigint => {
    const exprs = skills.map((item) => item.expr)
    let count = 0n
    for (let taskIndex = 0; taskIndex < options.holdoutSuite.length; taskIndex += 1) {
      const task = options.holdoutSuite[taskIndex]!
      for (let skillIndex = 0; skillIndex < skills.length; skillIndex += 1) {
        if (
          canSkillSolveHoldoutTask(
            skills[skillIndex]!,
            task,
            exprs,
            activePredicates,
            options.maxCallDepth,
            options.maxTotalSteps,
          )
        ) {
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
    assertNonNegativeBigInt(response.tokensUsed, 'response.tokensUsed')

    let promotedSkillId: string | undefined
    let rejectedCount = 0n
    let unsafeBlockedCount = 0n

    for (let candIndex = 0; candIndex < response.candidates.length; candIndex += 1) {
      const candidate = response.candidates[candIndex]!
      let expr: BranchSkillExpr<string, Action> | undefined
      let descriptionBits = 0n
      let kind: StoredSkillKind = 'concrete_plan'

      if (candidate.kind === 'action_plan' && candidate.actions !== undefined && candidate.actions.length > 0) {
        descriptionBits = computeFlatSequenceBits(BigInt(candidate.actions.length), options.actionBits)
        expr = buildFlatBranchSkillExpr<string, Action>(candidate.actions)
        kind = 'concrete_plan'
      } else if (candidate.kind === 'branch_skill' && candidate.skill !== undefined) {
        descriptionBits = computeBranchSkillBits(
          candidate.skill,
          options.actionBits,
          options.observationBits,
        )
        expr = candidate.skill
        kind = 'branching_skill'
      } else {
        rejectedCount += 1n
        continue
      }

      if (descriptionBits > options.maxDescriptionBits) {
        rejectedCount += 1n
        continue
      }

      // Pre-check for unsafe actions on any suite task
      let blockedUnsafe = false
      const exprs = skills.map((item) => item.expr)
      for (let taskIndex = 0; taskIndex < options.holdoutSuite.length; taskIndex += 1) {
        const task = options.holdoutSuite[taskIndex]!
        const probe = verifySafeBranchSkill(task.env, expr, {
          activePredicates,
          familyId: task.familyId,
          library: exprs,
          args: candidate.skillArgs ?? task.skillArgs ?? [],
          maxCallDepth: options.maxCallDepth,
          maxTotalSteps: options.maxTotalSteps,
        })
        if (probe.unsafeActionBlocked) {
          blockedUnsafe = true
        }
      }
      if (blockedUnsafe) {
        unsafeBlockedCount += 1n
        rejectedCount += 1n
        continue
      }

      const candidateSkill: StoredVerifiedSkill<string, Action> = {
        id: `holdout_skill_${roundIndex.toString()}_${candidate.id}`,
        familyId: representative?.familyId ?? 'holdout_suite',
        kind,
        expr,
        parameterCount: 0,
        descriptionBits,
        verifiedOnTasks: [`holdout_round_${roundIndex.toString()}`],
        origin: 'proposer_verified',
      }

      const lift = verifyMonotoneSuiteLift(options.holdoutSuite, skills, candidateSkill, {
        activePredicates,
        maxCallDepth: options.maxCallDepth,
        maxTotalSteps: options.maxTotalSteps,
      })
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
 * - Live world-shift stale-skill eviction,
 * - Pre-execution destructive-action blocking (`isActionSafe`),
 * - Exact joint oracle-call / token / local-step budget enforcement,
 * - Sealed monotone holdout promotion gating,
 * - Contradiction-driven alias predicate refinement,
 * - Automatic structural anti-unification (`antiUnifyTracesToParameterizedSkill`) under
 *   exact Kraft-McMillan two-part MDL, and
 * - SHA-256 content-addressed persistent store save/reload across sessions.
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

    this.budget = options.budget
    this.weights = options.weights
    this.maxCallDepth = options.maxCallDepth ?? 8n
    assertNonNegativeBigInt(this.maxCallDepth, 'options.maxCallDepth')
    this.defaultHoldoutSuite = options.holdoutSuite
    this.encodeAction = options.encodeAction
    this.minTracesForAntiUnification = options.minTracesForAntiUnification ?? 2
    if (!Number.isInteger(this.minTracesForAntiUnification) || this.minTracesForAntiUnification < 2) {
      throw new RangeError('options.minTracesForAntiUnification must be an integer >= 2')
    }

    if (options.initialStore !== undefined) {
      for (let index = 0; index < options.initialStore.skills.length; index += 1) {
        this.skills.push(options.initialStore.skills[index]!)
      }
      for (let index = 0; index < options.initialStore.predicates.length; index += 1) {
        this.predicates.push(options.initialStore.predicates[index]!)
      }
      this.oracleCallsSaved = options.initialStore.telemetry.oracleCallsSaved
      this.verifiedSolves = options.initialStore.telemetry.verifiedSolves
      this.staleEvictions = options.initialStore.telemetry.staleEvictions
      this.nextSkillSequence = BigInt(this.skills.length + 1)
      this.nextPredicateSequence = BigInt(this.predicates.length + 1)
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

  public getSkills(): readonly StoredVerifiedSkill<string, Action>[] {
    return [...this.skills]
  }

  public getActivePredicates(): readonly ActiveObservationPredicate[] {
    return [...this.predicates]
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

  private checkBeforeOracleCall(): BudgetExhaustionReason | undefined {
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

  private chargeOracleResponse(tokensUsed: bigint): BudgetExhaustionReason | undefined {
    assertNonNegativeBigInt(tokensUsed, 'response.tokensUsed')
    this.oracleCallsUsed += 1n
    this.oracleTokensUsed += tokensUsed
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
        const reason: BudgetExhaustionReason =
          this.localStepsUsed >= this.budget.maxLocalSteps
            ? 'step_budget_exhausted'
            : 'weighted_budget_exhausted'
        return {
          localStepsSpent,
          unsafeActionsBlocked,
          evictedSkillIds,
          budgetFailure: reason,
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
        }
        if (stepBudgetErr !== undefined) {
          return {
            localStepsSpent,
            unsafeActionsBlocked,
            evictedSkillIds,
            budgetFailure: stepBudgetErr,
          }
        }
        if (execution.valid) {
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
        // Evict stale skill if it was meant to generalize over the family or previously verified on this exact task
        if (
          skill.kind === 'branching_skill' ||
          skill.verifiedOnTasks.includes(task.taskId) ||
          execution.unsafeActionBlocked
        ) {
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
        if (skill.parameterCount === 1) {
          const discovered = discoverSingleSlotCandidateArgs(
            task.env,
            skill.expr,
            remainingSteps,
          )
          for (let candIndex = 0; candIndex < discovered.length; candIndex += 1) {
            argVectors.push([discovered[candIndex]!])
          }
        }

        let templateMatched = false
        for (let vecIndex = 0; vecIndex < argVectors.length; vecIndex += 1) {
          const curRemaining = this.remainingLocalStepsBudget()
          if (curRemaining === 0n) {
            const reason: BudgetExhaustionReason =
              this.localStepsUsed >= this.budget.maxLocalSteps
                ? 'step_budget_exhausted'
                : 'weighted_budget_exhausted'
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: reason,
            }
          }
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
          }
          if (stepBudgetErr !== undefined) {
            return {
              localStepsSpent,
              unsafeActionsBlocked,
              evictedSkillIds,
              budgetFailure: stepBudgetErr,
            }
          }
          if (execution.valid) {
            templateMatched = true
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

        if (!templateMatched) {
          toEvict.add(skill.id)
        }
      }
    }

    if (toEvict.size > 0) {
      for (let index = this.skills.length - 1; index >= 0; index -= 1) {
        const skill = this.skills[index]!
        if (toEvict.has(skill.id)) {
          this.skills.splice(index, 1)
          evictedSkillIds.push(skill.id)
          this.staleEvictions += 1n
        }
      }
      // Also clear stale family trace cache when a template for that family is evicted
      this.verifiedTracesByFamily.delete(task.familyId)
    }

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
    const existingList = this.verifiedTracesByFamily.get(task.familyId) ?? []
    const newTraceKey = JSON.stringify(
      verifiedActions.map((action) => actionKeyOf(action, this.encodeAction)),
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
      existingList.push({ taskId: task.taskId, actions: verifiedActions })
      this.verifiedTracesByFamily.set(task.familyId, existingList)
    }

    // Already have a live parameterized template for this family?
    const hasTemplate = this.skills.some(
      (item) => item.familyId === task.familyId && item.kind === 'parameterized_template',
    )
    if (hasTemplate || existingList.length < this.minTracesForAntiUnification) {
      return undefined
    }

    // Select equal-length traces matching verifiedActions.length
    const equalLengthTraces: Array<readonly Action[]> = []
    const equalLengthTaskIds: string[] = []
    for (let index = 0; index < existingList.length; index += 1) {
      const item = existingList[index]!
      if (item.actions.length === verifiedActions.length) {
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

    const actionBits = inferActionBits(task.env)
    const observationBits = inferObservationBits(task.env)
    const templateBits = computeBranchSkillBits(antiUnified.template, actionBits, observationBits)
    if (templateBits > this.budget.maxDescriptionBits) {
      return undefined
    }

    const flatTaskBits = computeFlatSequenceBits(BigInt(verifiedActions.length), actionBits)
    const perTaskInvocationBits = computeBranchInvocationBits(
      0,
      antiUnified.parameterCount,
      actionBits,
    )
    if (perTaskInvocationBits >= flatTaskBits) {
      return undefined
    }

    const libraryBits = computeBranchLibraryBits([antiUnified.template], actionBits, observationBits)
    const perTaskNetSaving = flatTaskBits - perTaskInvocationBits
    const breakEvenTaskCount = libraryBits / perTaskNetSaving + 1n

    const invocations = equalLengthTraces.map(() => ({
      skillIndex: 0,
      argCount: antiUnified.parameterCount,
    }))
    const flatLengths = equalLengthTraces.map((trace) => BigInt(trace.length))
    const observedFamilyMdl = computeParameterizedFamilyMdlReport(
      [antiUnified.template],
      invocations,
      flatLengths,
      actionBits,
      observationBits,
    )

    const skillId = `template_${task.familyId}_${this.nextSkillSequence.toString()}`
    this.nextSkillSequence += 1n
    this.skills.push({
      id: skillId,
      familyId: task.familyId,
      kind: 'parameterized_template',
      expr: antiUnified.template,
      parameterCount: antiUnified.parameterCount,
      descriptionBits: templateBits,
      verifiedOnTasks: equalLengthTaskIds,
      origin: 'anti_unified',
    })

    return {
      skillId,
      familyId: task.familyId,
      parameterCount: antiUnified.parameterCount,
      templateBits,
      perTaskInvocationBits,
      flatTaskBits,
      observedFamilyMdl,
      breakEvenTaskCount,
      formattedTemplate: formatBranchSkillExpr(antiUnified.template),
      tracesUsed: equalLengthTraces.length,
      sampleArgs: antiUnified.extractedArgsPerTrace,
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
      assertNonNegativeBigInt(candidate.reportedTokens, `candidates[${index}].reportedTokens`)

      if (candidate.kind === 'observation_predicate') {
        rejectedProposals.push({ candidateId: candidate.id, reason: 'not_applicable' })
        continue
      }

      const remainingSteps = this.remainingLocalStepsBudget()
      if (remainingSteps === 0n) {
        const reason: BudgetExhaustionReason =
          this.localStepsUsed >= this.budget.maxLocalSteps
            ? 'step_budget_exhausted'
            : 'weighted_budget_exhausted'
        return { localStepsSpent, unsafeActionsBlocked, budgetFailure: reason }
      }

      if (candidate.kind === 'action_plan') {
        if (candidate.actions === undefined) {
          rejectedProposals.push({ candidateId: candidate.id, reason: 'invalid_candidate_shape' })
          failedAttempts.push(`${candidate.id}:invalid_candidate_shape`)
          continue
        }
        const descriptionBits = computeFlatSequenceBits(BigInt(candidate.actions.length), actionBits)
        if (descriptionBits > this.budget.maxDescriptionBits) {
          rejectedProposals.push({ candidateId: candidate.id, reason: 'over_description_budget' })
          failedAttempts.push(`${candidate.id}:over_description_budget`)
          continue
        }

        const verified = verifySafeActionPlan(task.env, candidate.actions, remainingSteps)
        localStepsSpent += verified.stepsExecuted
        const stepBudgetErr = this.chargeLocalSteps(verified.stepsExecuted)
        if (verified.unsafeActionBlocked) {
          unsafeActionsBlocked += 1n
          rejectedProposals.push({ candidateId: candidate.id, reason: 'unsafe_action_blocked' })
          failedAttempts.push(`${candidate.id}:unsafe_action_blocked`)
          if (stepBudgetErr !== undefined) {
            return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
          }
          continue
        }
        if (stepBudgetErr !== undefined) {
          return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
        }
        if (!verified.valid) {
          rejectedProposals.push({ candidateId: candidate.id, reason: 'failed_verification' })
          failedAttempts.push(`${candidate.id}:${verified.failureReason ?? 'failed_verification'}`)
          continue
        }

        let promotedSkillId: string | undefined
        let holdoutLift: MonotoneSuiteLiftReport | undefined
        if (candidate.actions.length > 0) {
          const expr = buildFlatBranchSkillExpr<string, Action>(candidate.actions)
          const proposedSkill: StoredVerifiedSkill<string, Action> = {
            id: `skill_${task.familyId}_${this.nextSkillSequence.toString()}`,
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
              this.nextSkillSequence += 1n
              this.skills.push(proposedSkill)
              promotedSkillId = proposedSkill.id
            }
          } else {
            this.nextSkillSequence += 1n
            this.skills.push(proposedSkill)
            promotedSkillId = proposedSkill.id
          }
        }

        const antiUnifiedTemplate = this.recordVerifiedTraceAndTryAntiUnify(
          task,
          candidate.actions,
        )
        this.verifiedSolves += 1n

        return {
          accepted: {
            actionsExecuted: candidate.actions,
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
        if (candidate.skill === undefined) {
          rejectedProposals.push({ candidateId: candidate.id, reason: 'invalid_candidate_shape' })
          failedAttempts.push(`${candidate.id}:invalid_candidate_shape`)
          continue
        }
        const descriptionBits = computeBranchSkillBits(
          candidate.skill,
          actionBits,
          observationBits,
        )
        if (descriptionBits > this.budget.maxDescriptionBits) {
          rejectedProposals.push({ candidateId: candidate.id, reason: 'over_description_budget' })
          failedAttempts.push(`${candidate.id}:over_description_budget`)
          continue
        }

        const args = candidate.skillArgs ?? task.candidateParameterArgs ?? []
        const execution = verifySafeBranchSkill(task.env, candidate.skill, {
          activePredicates: this.predicates,
          familyId: task.familyId,
          library: libraryExprs,
          args,
          maxCallDepth: this.maxCallDepth,
          maxTotalSteps: remainingSteps,
        })
        localStepsSpent += execution.stepsExecuted
        const stepBudgetErr = this.chargeLocalSteps(execution.stepsExecuted)
        if (execution.unsafeActionBlocked) {
          unsafeActionsBlocked += 1n
          rejectedProposals.push({ candidateId: candidate.id, reason: 'unsafe_action_blocked' })
          failedAttempts.push(`${candidate.id}:unsafe_action_blocked`)
          if (stepBudgetErr !== undefined) {
            return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
          }
          continue
        }
        if (stepBudgetErr !== undefined) {
          return { localStepsSpent, unsafeActionsBlocked, budgetFailure: stepBudgetErr }
        }
        if (!execution.valid) {
          rejectedProposals.push({ candidateId: candidate.id, reason: 'failed_verification' })
          failedAttempts.push(`${candidate.id}:${execution.status}`)
          continue
        }

        const proposedSkill: StoredVerifiedSkill<string, Action> = {
          id: `branch_${task.familyId}_${this.nextSkillSequence.toString()}`,
          familyId: task.familyId,
          kind: 'branching_skill',
          expr: candidate.skill,
          parameterCount: args.length,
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
            this.nextSkillSequence += 1n
            this.skills.push(proposedSkill)
            promotedSkillId = proposedSkill.id
          }
        } else {
          this.nextSkillSequence += 1n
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
   * 2. Evict any stale skill on live verification failure / world shift,
   * 3. Query `proposer` within `JointOracleBudget`, screen all candidates through
   *    `isActionSafe`, sealed verification, Kraft-McMillan description cap, and
   *    monotone holdout gating,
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
      const preBudgetErr = this.checkBeforeOracleCall()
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
      oracleCallsThisTask += 1n
      tokensUsedThisTask += response.tokensUsed
      const postBudgetErr = this.chargeOracleResponse(response.tokensUsed)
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
  ): Promise<FirewallSolveResult<S, Action>> {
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
      const preBudgetErr = this.checkBeforeOracleCall()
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
      oracleCallsThisTask += 1n
      tokensUsedThisTask += response.tokensUsed
      const postBudgetErr = this.chargeOracleResponse(response.tokensUsed)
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
   * candidate `observation_predicate` specs, deterministically verifies separation on
   * `(witness.rawObservationA, witness.rawObservationB)`, rejects bogus/constant predicates,
   * and activates the first verified separating predicate inside the persistent store.
   */
  public refineAliasWithProposer(
    env: VerifiedTaskEnvironment<S, RawObs, Action>,
    witness: AliasContradictionWitness<RawObs, Action>,
    proposer: UntrustedModelProposer<string, Action>,
  ): AliasRefinementResult {
    const preBudgetErr = this.checkBeforeOracleCall()
    if (preBudgetErr !== undefined) {
      return {
        refined: false,
        status: preBudgetErr === 'step_budget_exhausted' ? 'weighted_budget_exhausted' : preBudgetErr,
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

    const postBudgetErr = this.chargeOracleResponse(response.tokensUsed)
    if (postBudgetErr !== undefined) {
      return {
        refined: false,
        status: postBudgetErr === 'step_budget_exhausted' ? 'weighted_budget_exhausted' : postBudgetErr,
        rejectedCandidateIds: [],
        oracleCallsUsed: 1n,
        tokensUsed: response.tokensUsed,
      }
    }

    const rejectedCandidateIds: string[] = []
    for (let index = 0; index < response.candidates.length; index += 1) {
      const candidate = response.candidates[index]!
      assertNonNegativeBigInt(candidate.reportedTokens, `candidates[${index}].reportedTokens`)
      if (candidate.kind !== 'observation_predicate' || candidate.predicateSpec === undefined) {
        rejectedCandidateIds.push(candidate.id)
        continue
      }
      if (!verifyPredicateSeparatesAlias(env, witness, candidate.predicateSpec)) {
        rejectedCandidateIds.push(candidate.id)
        continue
      }
      const acceptedPredicate: ActiveObservationPredicate = {
        id: `pred_${witness.familyId}_${this.nextPredicateSequence.toString()}`,
        familyId: witness.familyId,
        spec: candidate.predicateSpec,
      }
      this.nextPredicateSequence += 1n
      this.predicates.push(acceptedPredicate)
      return {
        refined: true,
        status: 'refined',
        acceptedPredicate,
        rejectedCandidateIds,
        oracleCallsUsed: 1n,
        tokensUsed: response.tokensUsed,
      }
    }

    return {
      refined: false,
      status: 'no_separating_predicate',
      rejectedCandidateIds,
      oracleCallsUsed: 1n,
      tokensUsed: response.tokensUsed,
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
