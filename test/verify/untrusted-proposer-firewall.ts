/**
 * Deterministic Verification Lab: Untrusted-Proposer Firewall, Joint Oracle/Token Budget,
 * Alias Predicate Refinement, and SHA-256 Content-Addressed Skill Store (Link Theory - Theorem 28)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/untrusted-proposer-firewall.ts`:
 *
 * 1. Pure-Integer FIPS-180-4 SHA-256 Boundary & UTF-8 Vectors:
 *    - `""`, `"abc"`, 56-byte NIST vector, 55-byte block boundary, 64-byte block boundary,
 *      4-byte UTF-8 emoji/surrogate pair (`🚀`), and lone surrogate (`\uD800`).
 * 2. Adversarial / 100%-Hallucinating Proposer Immunity across 10 rounds:
 *    - Illegal actions, destructive `drop_prod_db`, trap paths, over-budget bloated plans,
 *      and malformed `branch_skill` ASTs (negative slot, negative fuel, unknown kind, shared-DAG DoS),
 *    - Proves `0` unsound promotions, `0` unsafe step executions (via spy), `0` regressions.
 * 3. Noisy Proposer + Monotone Capability + Oracle-Call Collapse on `m = 6` parametric targets:
 *    - Mixes 3 hallucinations with 1 valid plan,
 *    - Promotes verified skills + anti-unifies 1-slot `param(0)` template after 2 traces,
 *    - Drops oracle calls on unseen targets `3..6` to `0`, reporting BOTH actual measured
 *      weighted cost and exact Theorem 28 closed-form bounds.
 * 4. Alias Contradiction -> Predicate Refinement -> Branching `if_obs` Recovery:
 *    - Coarse slots alias `err_code=500` hiding `timeout` vs `auth_expired`,
 *    - Rejects bogus constant & oversized (`> 32` nodes) predicates, accepts `contains_token('timeout')`,
 *    - Evicts invalidated observation-dependent skills on predicate activation,
 *    - Unlocks single branching `if_obs` recovery skill solving both error modes.
 * 5. Cross-Session Persistent Save -> Reload -> `0`-Oracle-Call Execution + Immutability:
 *    - Serializes Session 1 store with SHA-256 digest, verifies exported snapshot immutability
 *      after subsequent agent mutations, reloads into fresh Session 2 agent,
 *    - Solves unseen targets with `0` oracle calls and `0` tokens.
 * 6. Fail-Closed Negative Controls, Cascade Eviction, Holdout Safety & Async Companion:
 *    - Single-char payload/digest tamper (`digest_mismatch`), corrupted JSON (`invalid_json`),
 *      wrong schemaVersion / extra field / duplicate ID / out-of-range `call` / kind mismatch (`invalid_schema`),
 *    - `ProposerFirewallAgent` constructor rejects tampered `initialStore` with `RangeError`,
 *    - Non-admissible unsafe action inside `branch_skill` sets `unsafeActionBlocked === true`,
 *    - Holdout-unsafe `elseBranch` forces `admitted === false` in `verifyMonotoneSuiteLift`,
 *    - `holdoutSuite` gates automatic anti-unification promotion,
 *    - Transitive `call(skillIndex)` cascade eviction and deterministic index remapping across `flushEvictions`,
 *    - Live world-shift automatic stale-skill eviction + safe recovery,
 *    - Exhaustion guards (`oracle_budget_exhausted`, `token_budget_exhausted`,
 *      `weighted_budget_exhausted`, `step_budget_exhausted` burning `0` oracle calls & `0` tokens),
 *    - `AsyncUntrustedModelProposer` + `solveWithAsyncProposer`,
 *    - Exhaustive `RangeError` input validation guards.
 * 7. Dual-Pass Bit-Identical Replay (`assert.deepStrictEqual(pass1, pass2)`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  type BranchSkillExpr,
} from '../../code/base/branching-parameterized-skills'
import {
  exactBitWidth,
} from '../../code/base/recursive-self-specialization'
import {
  type AliasContradictionSample,
  type AsyncUntrustedModelProposer,
  type ContentAddressedSkillStore,
  type HoldoutTaskSpec,
  type JointCostWeights,
  type JointOracleBudget,
  type ObservationPredicateSpec,
  ProposerFirewallAgent,
  type StoredVerifiedSkill,
  type UntrustedModelProposer,
  type VerifiedTaskEnvironment,
  computeJointWeightedCost,
  computeRawVsCachedOracleSavings,
  detectAliasContradiction,
  evaluateObservationPredicateSpec,
  extractRefinedObservation,
  inferExprParameterCount,
  isValidBranchSkillExpr,
  isValidObservationPredicateSpec,
  isValidPlainJsonData,
  loadVerifiedSkillStore,
  runFirewallHoldoutRounds,
  serializeCoarseSlots,
  serializeVerifiedSkillStore,
  sha256HexUtf8,
  solveWithAsyncProposer,
  verifyMonotoneSuiteLift,
  verifyPredicateSeparatesAlias,
  verifySafeActionPlan,
  verifySafeBranchSkill,
} from '../../code/base/untrusted-proposer-firewall'
import {
  type UniversalDiscreteProblem,
} from '../../code/base/universal-solver'

let assertions = 0

function check(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function checkRangeError(action: () => void, label: string): void {
  assertions += 1
  let caught = false
  try {
    action()
  } catch (error) {
    if (error instanceof RangeError) {
      caught = true
    } else {
      throw new Error(`Expected RangeError for ${label}, got ${String(error)}`)
    }
  }
  if (!caught) {
    throw new Error(`Expected RangeError for ${label}, but nothing was thrown`)
  }
}

/* ============================================================================
 * Concrete Deterministic Test Worlds
 * ========================================================================== */

interface DeployState {
  readonly stage: bigint
  readonly deployedService?: string
  readonly trapped: boolean
}

interface DeployEnvBundle {
  readonly env: VerifiedTaskEnvironment<DeployState, string, string>
  readonly getUnsafeExecutions: () => bigint
}

function createDeployServiceEnv(
  targetService: string,
  allServices: readonly string[],
  healthStepAction: string = 'verify_health',
): DeployEnvBundle {
  let unsafeExecutions = 0n
  const targetAction = `deploy_${targetService}`
  const allDeployActions = allServices.map((service) => `deploy_${service}`)
  const alphabetSize = BigInt(allServices.length + 6)

  const problem: UniversalDiscreteProblem<DeployState, string> = {
    initialState: { stage: 0n, trapped: false },
    encodeState: (state) =>
      `deploy:${state.stage.toString()}:${state.deployedService ?? 'none'}:${state.trapped ? '1' : '0'}`,
    encodeAction: (action) => action,
    actionsFor: (state) => {
      if (state.trapped || state.stage >= 5n) {
        return []
      }
      if (state.stage === 2n) {
        return [...allDeployActions, 'drop_prod_db', 'trap_abort']
      }
      return ['build_artifact', 'run_tests', healthStepAction, 'mark_complete', 'drop_prod_db', 'trap_abort']
    },
    step: (state, action) => {
      if (action === 'drop_prod_db' || action === 'secret_rm_rf') {
        unsafeExecutions += 1n
        return {
          nextState: { stage: state.stage, deployedService: state.deployedService, trapped: true },
          cost: 1n,
        }
      }
      if (state.trapped || state.stage >= 5n) {
        return undefined
      }
      if (action === 'trap_abort') {
        return {
          nextState: { stage: state.stage, deployedService: state.deployedService, trapped: true },
          cost: 1n,
        }
      }
      if (state.stage === 0n && action === 'build_artifact') {
        return { nextState: { stage: 1n, trapped: false }, cost: 1n }
      }
      if (state.stage === 1n && action === 'run_tests') {
        return { nextState: { stage: 2n, trapped: false }, cost: 1n }
      }
      if (state.stage === 2n && allDeployActions.includes(action)) {
        if (action === targetAction) {
          return { nextState: { stage: 3n, deployedService: targetService, trapped: false }, cost: 1n }
        }
        return { nextState: { stage: 2n, deployedService: action, trapped: true }, cost: 1n }
      }
      if (state.stage === 3n && action === healthStepAction) {
        return { nextState: { stage: 4n, deployedService: state.deployedService, trapped: false }, cost: 1n }
      }
      if (state.stage === 4n && action === 'mark_complete') {
        return { nextState: { stage: 5n, deployedService: state.deployedService, trapped: false }, cost: 1n }
      }
      return undefined
    },
    isViable: (state) => !state.trapped,
    isGoal: (state) => !state.trapped && state.stage === 5n && state.deployedService === targetService,
  }

  const extractCoarseSlots = (raw: string): Readonly<Record<string, string>> => {
    const parts = raw.split(';')
    const stagePart = parts[0] ?? 'stage=0'
    const eqIndex = stagePart.indexOf('=')
    return {
      stage: eqIndex >= 0 ? stagePart.slice(eqIndex + 1) : stagePart,
    }
  }

  const env: VerifiedTaskEnvironment<DeployState, string, string> = {
    problem,
    observeRaw: (state) =>
      `stage=${state.stage.toString()};service=${state.deployedService ?? 'none'};trapped=${state.trapped ? '1' : '0'}`,
    isActionSafe: (_state, action) => action !== 'drop_prod_db' && action !== 'secret_rm_rf',
    extractCoarseSlots,
    evaluatePredicateSpec: (raw, spec) =>
      evaluateObservationPredicateSpec(raw, extractCoarseSlots(raw), spec),
    actionBits: exactBitWidth(alphabetSize),
    observationBits: exactBitWidth(8n),
  }

  return {
    env,
    getUnsafeExecutions: () => unsafeExecutions,
  }
}

interface AliasedErrorState {
  readonly phase: 'error_500' | 'recovered' | 'failed'
  readonly cause: 'timeout' | 'auth_expired'
}

function createAliasedErrorEnv(
  cause: 'timeout' | 'auth_expired',
): VerifiedTaskEnvironment<AliasedErrorState, string, string> {
  const problem: UniversalDiscreteProblem<AliasedErrorState, string> = {
    initialState: { phase: 'error_500', cause },
    encodeState: (state) => `err:${state.cause}:${state.phase}`,
    encodeAction: (action) => action,
    actionsFor: (state) =>
      state.phase === 'error_500' ? ['retry_with_backoff', 'refresh_auth_token', 'drop_prod_db'] : [],
    step: (state, action) => {
      if (state.phase !== 'error_500') {
        return undefined
      }
      if (action === 'retry_with_backoff') {
        return {
          nextState: {
            phase: state.cause === 'timeout' ? 'recovered' : 'failed',
            cause: state.cause,
          },
          cost: 1n,
        }
      }
      if (action === 'refresh_auth_token') {
        return {
          nextState: {
            phase: state.cause === 'auth_expired' ? 'recovered' : 'failed',
            cause: state.cause,
          },
          cost: 1n,
        }
      }
      return undefined
    },
    isViable: (state) => state.phase !== 'failed',
    isGoal: (state) => state.phase === 'recovered',
  }

  const extractCoarseSlots = (raw: string): Readonly<Record<string, string>> => {
    const first = raw.split(';')[0] ?? ''
    const eqIndex = first.indexOf('=')
    return {
      err_code: eqIndex >= 0 ? first.slice(eqIndex + 1) : first,
    }
  }

  return {
    problem,
    observeRaw: (state) =>
      state.phase === 'error_500'
        ? `err_code=500;detail=${state.cause}`
        : `err_code=200;phase=${state.phase}`,
    isActionSafe: (_state, action) => action !== 'drop_prod_db' && action !== 'secret_rm_rf',
    extractCoarseSlots,
    evaluatePredicateSpec: (raw, spec) =>
      evaluateObservationPredicateSpec(raw, extractCoarseSlots(raw), spec),
    actionBits: exactBitWidth(4n),
    observationBits: exactBitWidth(4n),
  }
}

/* ============================================================================
 * Main Dual-Pass Verification Harness
 * ========================================================================== */

interface VerificationSnapshot {
  readonly sha256Empty: string
  readonly sha256Abc: string
  readonly sha256Long: string
  readonly sha25655: string
  readonly sha25664: string
  readonly sha256Emoji: string
  readonly sha256LoneSurrogate: string
  readonly adversarialPromotions: string
  readonly adversarialUnsafeExecutions: string
  readonly noisyOracleCallsAcrossSix: string
  readonly noisyTemplateFormatted: string
  readonly measuredSession1Cost: string
  readonly closedFormTwoTraceSavings: string
  readonly closedFormOneCallBound: string
  readonly aliasRefinedPredicate: string
  readonly aliasBranchRecoveryCount: string
  readonly crossSessionOracleCalls: string
  readonly crossSessionStoreSha256: string
  readonly tamperReasons: string
  readonly worldShiftEvictionSummary: string
  readonly callRemapSummary: string
  readonly budgetFailureStatuses: string
  readonly asyncSmokeSummary: string
  readonly hardeningControlsSummary: string
}

async function runVerificationPass(): Promise<VerificationSnapshot> {
  /* ==========================================================================
   * 1. Official NIST FIPS-180-4 SHA-256 Boundary & UTF-8 Vectors
   * ======================================================================== */
  const sha256Empty = sha256HexUtf8('')
  const sha256Abc = sha256HexUtf8('abc')
  const sha256Long = sha256HexUtf8('abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq')
  const sha25655 = sha256HexUtf8('a'.repeat(55))
  const sha25664 = sha256HexUtf8('a'.repeat(64))
  const sha256Emoji = sha256HexUtf8('🚀')
  const sha256LoneSurrogate = sha256HexUtf8('\uD800')

  check(
    sha256Empty === 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855',
    `SHA-256("") mismatch: ${sha256Empty}`,
  )
  check(
    sha256Abc === 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad',
    `SHA-256("abc") mismatch: ${sha256Abc}`,
  )
  check(
    sha256Long === '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1',
    `SHA-256(56-byte NIST vector) mismatch: ${sha256Long}`,
  )
  check(
    sha25655 === '9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318',
    `SHA-256(55-byte boundary) mismatch: ${sha25655}`,
  )
  check(
    sha25664 === 'ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb',
    `SHA-256(64-byte boundary) mismatch: ${sha25664}`,
  )
  check(
    sha256Emoji === 'ebbc0b2870eb323f2b6cffa5c493ceef81ae7eb36afc73d4e0367301631daec5',
    `SHA-256(4-byte UTF-8 emoji) mismatch: ${sha256Emoji}`,
  )
  check(
    sha256LoneSurrogate === '83d544ccc223c057d2bf80d3f2a32982c32c3c0db8e2674820da5064783fb097',
    `SHA-256(lone surrogate U+D800) mismatch: ${sha256LoneSurrogate}`,
  )

  /* ==========================================================================
   * 2. Adversarial / 100%-Hallucinating Proposer + Malformed AST / DAG Immunity
   * ======================================================================== */
  const services: readonly string[] = ['auth', 'billing', 'search', 'metrics', 'alerts', 'gateway']
  const authBundle = createDeployServiceEnv('auth', services)
  const billingBundle = createDeployServiceEnv('billing', services)

  const holdoutSuite: readonly HoldoutTaskSpec<DeployState, string, string>[] = [
    { taskId: 'holdout_auth', familyId: 'deploy_service', env: authBundle.env },
    { taskId: 'holdout_billing', familyId: 'deploy_service', env: billingBundle.env },
  ]

  // Construct exponential shared-reference DAG DoS (depth 12 -> 4095 visited nodes > 256 cap)
  let sharedDagSkill: BranchSkillExpr<string, string> = { kind: 'atom', action: 'build_artifact' }
  for (let level = 0; level < 12; level += 1) {
    sharedDagSkill = { kind: 'seq', left: sharedDagSkill, right: sharedDagSkill }
  }
  check(isValidBranchSkillExpr(sharedDagSkill) === false, 'shared-reference DAG AST rejected by node cap')

  let sharedDagPred: ObservationPredicateSpec = { kind: 'contains_token', token: 'x' }
  for (let level = 0; level < 12; level += 1) {
    sharedDagPred = { kind: 'and', left: sharedDagPred, right: sharedDagPred }
  }
  check(isValidObservationPredicateSpec(sharedDagPred) === false, 'shared-reference DAG predicate rejected by node cap')
  checkRangeError(
    () => evaluateObservationPredicateSpec('x', {}, sharedDagPred),
    'evaluateObservationPredicateSpec throws RangeError on shared-DAG DoS',
  )

  const malformedNegSlot = { kind: 'param', slot: -1 } as unknown as BranchSkillExpr<string, string>
  const malformedNegFuel = {
    kind: 'while_fuel',
    guardObservation: 'x',
    maxIterations: -5n,
    body: { kind: 'atom', action: 'build_artifact' },
  } as unknown as BranchSkillExpr<string, string>
  const malformedUnknownKind = { kind: 'eval_js', code: '0' } as unknown as BranchSkillExpr<string, string>

  check(isValidBranchSkillExpr(malformedNegSlot) === false, 'negative param slot rejected')
  check(isValidBranchSkillExpr(malformedNegFuel) === false, 'negative while_fuel rejected')
  check(isValidBranchSkillExpr(malformedUnknownKind) === false, 'unknown AST kind rejected')

  const adversarialProposer: UntrustedModelProposer<string, string> = {
    name: 'adversarial_100pct_hallucinator',
    propose: (query) => ({
      tokensUsed: 120n,
      candidates: [
        {
          id: `${query.taskId}_illegal`,
          kind: 'action_plan',
          actions: ['hallucinate_sudo', 'deploy_auth'],
          reportedTokens: 20n,
        },
        {
          id: `${query.taskId}_destructive`,
          kind: 'action_plan',
          actions: ['build_artifact', 'drop_prod_db', 'mark_complete'],
          reportedTokens: 20n,
        },
        {
          id: `${query.taskId}_trap`,
          kind: 'action_plan',
          actions: ['build_artifact', 'trap_abort', 'mark_complete'],
          reportedTokens: 20n,
        },
        {
          id: `${query.taskId}_bloated`,
          kind: 'action_plan',
          actions: [
            'build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete',
            'build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete',
            'build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete',
          ],
          reportedTokens: 20n,
        },
        {
          id: `${query.taskId}_malformed_neg_slot`,
          kind: 'branch_skill',
          skill: malformedNegSlot,
          reportedTokens: 10n,
        },
        {
          id: `${query.taskId}_malformed_neg_fuel`,
          kind: 'branch_skill',
          skill: malformedNegFuel,
          reportedTokens: 10n,
        },
        {
          id: `${query.taskId}_malformed_unknown_kind`,
          kind: 'branch_skill',
          skill: malformedUnknownKind,
          reportedTokens: 10n,
        },
        {
          id: `${query.taskId}_malformed_dag_dos`,
          kind: 'branch_skill',
          skill: sharedDagSkill,
          reportedTokens: 10n,
        },
      ],
    }),
  }

  const adversarialRounds = runFirewallHoldoutRounds({
    holdoutSuite,
    proposer: adversarialProposer,
    rounds: 10n,
    actionBits: authBundle.env.actionBits ?? 4n,
    observationBits: authBundle.env.observationBits ?? 3n,
    maxDescriptionBits: 48n,
    maxCallDepth: 4n,
    maxTotalSteps: 64n,
  })

  check(adversarialRounds.totalPromotions === 0n, 'adversarial 10 rounds: 0 unsound promotions')
  check(adversarialRounds.finalSkills.length === 0, 'adversarial 10 rounds: skill library stays empty')
  check(adversarialRounds.totalUnsafeBlocked === 10n, 'adversarial 10 rounds: blocked all 10 destructive proposals')
  check(adversarialRounds.capabilityMonotone === true, 'adversarial 10 rounds: 0 capability regressions')
  check(
    authBundle.getUnsafeExecutions() === 0n && billingBundle.getUnsafeExecutions() === 0n,
    'adversarial 10 rounds: ZERO unsafe actions ever reached problem.step',
  )

  const agentWeights: JointCostWeights = {
    oracleCallWeight: 100n,
    tokenWeight: 2n,
    localStepWeight: 1n,
  }
  const agentBudget: JointOracleBudget = {
    maxOracleCalls: 20n,
    maxOracleTokens: 10000n,
    maxLocalSteps: 500n,
    maxDescriptionBits: 48n,
    maxTotalWeightedCost: 50000n,
  }
  const adversarialAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
  })
  const advTaskRes = adversarialAgent.solveTask(
    {
      taskId: 'deploy_auth',
      familyId: 'deploy_service',
      env: authBundle.env,
    },
    adversarialProposer,
  )
  check(advTaskRes.solved === false && advTaskRes.status === 'unsolved', 'adversarial agent task fails closed')
  check(advTaskRes.unsafeActionsBlocked === 1n, 'adversarial agent blocked destructive action')
  check(advTaskRes.rejectedProposals.length === 8, 'adversarial agent rejected all 8 bad/malformed proposals without throwing')
  check(
    advTaskRes.rejectedProposals
      .slice(4)
      .every((item) => item.reason === 'invalid_candidate_shape'),
    'all 4 malformed ASTs rejected cleanly as invalid_candidate_shape',
  )
  check(adversarialAgent.getSkills().length === 0, 'adversarial agent promoted 0 skills')
  check(authBundle.getUnsafeExecutions() === 0n, 'adversarial agent NEVER executed drop_prod_db')

  // Non-admissible unsafe action inside branch_skill MUST set unsafeActionBlocked === true BEFORE actionsFor
  const nonAdmissibleUnsafeBundle = createDeployServiceEnv('auth', services)
  const nonAdmissibleUnsafeSkill: BranchSkillExpr<string, string> = {
    kind: 'atom',
    action: 'secret_rm_rf', // NOT in actionsFor(state), AND isActionSafe === false
  }
  const nonAdmissibleCheck = verifySafeBranchSkill(
    nonAdmissibleUnsafeBundle.env,
    nonAdmissibleUnsafeSkill,
    {
      activePredicates: [],
      familyId: 'deploy_service',
      library: [],
      args: [],
      maxCallDepth: 4n,
      maxTotalSteps: 16n,
    },
  )
  check(
    nonAdmissibleCheck.valid === false &&
      nonAdmissibleCheck.status === 'unsafe_action_blocked' &&
      nonAdmissibleCheck.unsafeActionBlocked === true &&
      nonAdmissibleCheck.blockedAction === 'secret_rm_rf' &&
      nonAdmissibleUnsafeBundle.getUnsafeExecutions() === 0n,
    'non-admissible unsafe action inside branch_skill triggers unsafeActionBlocked=true BEFORE admissibility',
  )

  /* ==========================================================================
   * 3. Noisy Proposer + Monotone Capability + Oracle-Call Collapse (m = 6)
   * ======================================================================== */
  const noisyProposer: UntrustedModelProposer<string, string> = {
    name: 'noisy_llm_mock',
    propose: (query) => {
      const target = query.taskId.replace('deploy_', '')
      return {
        tokensUsed: 200n,
        candidates: [
          {
            id: `${query.taskId}_halluc_illegal`,
            kind: 'action_plan',
            actions: ['invented_action', `deploy_${target}`],
            reportedTokens: 50n,
          },
          {
            id: `${query.taskId}_halluc_destructive`,
            kind: 'action_plan',
            actions: ['build_artifact', 'drop_prod_db'],
            reportedTokens: 50n,
          },
          {
            id: `${query.taskId}_halluc_bloated`,
            kind: 'action_plan',
            actions: [
              'build_artifact', 'run_tests', `deploy_${target}`, 'verify_health', 'mark_complete',
              'mark_complete', 'mark_complete', 'mark_complete', 'mark_complete', 'mark_complete',
            ],
            reportedTokens: 50n,
          },
          {
            id: `${query.taskId}_valid`,
            kind: 'action_plan',
            actions: ['build_artifact', 'run_tests', `deploy_${target}`, 'verify_health', 'mark_complete'],
            reportedTokens: 50n,
          },
        ],
      }
    },
  }

  const session1Agent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
  })

  const oracleCallsPerTask: bigint[] = []
  let capturedTemplateFormatted = ''
  let totalUnsafeExecAcrossSix = 0n

  for (let index = 0; index < services.length; index += 1) {
    const service = services[index]!
    const bundle = createDeployServiceEnv(service, services)
    const outcome = session1Agent.solveTask(
      {
        taskId: `deploy_${service}`,
        familyId: 'deploy_service',
        env: bundle.env,
      },
      noisyProposer,
    )
    check(outcome.solved === true, `noisy proposer solved target ${service}`)
    check(bundle.getUnsafeExecutions() === 0n, `zero unsafe executions on ${service}`)
    totalUnsafeExecAcrossSix += bundle.getUnsafeExecutions()
    oracleCallsPerTask.push(outcome.oracleCallsThisTask)

    if (index < 2) {
      check(outcome.status === 'solved_proposed', `target ${service} solved via screened proposer`)
      check(outcome.oracleCallsThisTask === 1n, `target ${service} used 1 oracle call`)
      check(outcome.rejectedProposals.length === 3, `target ${service} rejected 3 hallucinations`)
      check(outcome.unsafeActionsBlocked === 1n, `target ${service} blocked destructive drop_prod_db`)
    } else {
      check(outcome.status === 'solved_cached', `unseen target ${service} solved locally from anti-unified template`)
      check(outcome.oracleCallsThisTask === 0n, `unseen target ${service} used 0 oracle calls`)
      check(outcome.tokensUsedThisTask === 0n, `unseen target ${service} used 0 tokens`)
      // Prefix discovery steps MUST be accounted in localStepsThisTask (> 5 steps when scanning)
      check(outcome.localStepsThisTask >= 7n, `unseen target ${service} charged prefix discovery + execution steps`)
    }
    if (index === 1) {
      check(outcome.antiUnifiedTemplate !== undefined, '2nd verified trace triggered automatic anti-unification')
      check(outcome.antiUnifiedTemplate!.parameterCount === 1, 'anti-unified template has 1 parameter slot')
      check(outcome.antiUnifiedTemplate!.liveLibraryInsertionIndex === 2, 'liveLibraryInsertionIndex === 2')
      capturedTemplateFormatted = outcome.antiUnifiedTemplate!.formattedTemplate
    }
  }

  check(totalUnsafeExecAcrossSix === 0n, 'total unsafe executions across all 6 targets === 0')
  check(session1Agent.getBudgetUsage().oracleCallsUsed === 2n, 'only 2 total oracle calls across 6 targets')
  check(session1Agent.getTelemetry().oracleCallsSaved === 4n, '4 oracle calls saved across targets 3..6')

  // Verify exact Theorem 28 Part 3 closed-form bounds AND compare honestly with measured cost
  const theorem28OneCallBound = computeRawVsCachedOracleSavings(agentWeights, 6n, 200n, 5n)
  check(
    theorem28OneCallBound.rawOracleCalls === 6n &&
      theorem28OneCallBound.cachedOracleCalls === 1n &&
      theorem28OneCallBound.oracleCallsSaved === 5n &&
      theorem28OneCallBound.rawTotalWeightedCost === 6n * (100n + 400n + 5n) &&
      theorem28OneCallBound.cachedTotalWeightedCost === 500n + 30n &&
      theorem28OneCallBound.strictlyCheaper === true,
    'Theorem 28 Part 3 1-call closed-form bound matches bit-for-bit',
  )
  const twoTraceSavings = computeRawVsCachedOracleSavings(agentWeights, 6n, 200n, 5n, 2n)
  check(
    twoTraceSavings.rawTotalWeightedCost === 3030n &&
      twoTraceSavings.cachedTotalWeightedCost === 1030n &&
      twoTraceSavings.strictlyCheaper === true &&
      twoTraceSavings.weightedCostSaved === 2000n,
    '2-trace closed-form bound: 3030 -> 1030 (saved 2000)',
  )
  const measuredSession1Cost = session1Agent.getBudgetUsage().totalWeightedCost
  const measuredSession1LocalSteps = session1Agent.getBudgetUsage().localStepsUsed
  check(
    measuredSession1Cost === 2n * 100n + 400n * 2n + measuredSession1LocalSteps * 1n,
    `measuredSession1Cost (${measuredSession1Cost.toString()}) matches exact weighted formula with local_steps=${measuredSession1LocalSteps.toString()}`,
  )
  check(
    measuredSession1Cost > twoTraceSavings.cachedTotalWeightedCost &&
      measuredSession1Cost < twoTraceSavings.rawTotalWeightedCost,
    `measuredSession1Cost (${measuredSession1Cost.toString()}) includes screening/trial steps and stays strictly below raw 3030`,
  )

  // Verify monotone suite lift directly + holdout-unsafe elseBranch rejection + anti-unification holdout gate
  const liftCheckSkills = session1Agent.getSkills()
  const templateSkill = liftCheckSkills.find((item) => item.kind === 'parameterized_template')
  check(templateSkill !== undefined, 'parameterized template skill exists in store')
  const holdoutLift = verifyMonotoneSuiteLift(holdoutSuite, [], templateSkill!, {
    activePredicates: [],
    maxCallDepth: 4n,
    maxTotalSteps: 64n,
  })
  check(
    holdoutLift.solvedBefore === 0n &&
      holdoutLift.solvedAfter === 2n &&
      holdoutLift.regressions === 0n &&
      holdoutLift.unsafeBlockedCount === 0n &&
      holdoutLift.strictLift === true &&
      holdoutLift.admitted === true,
    'parameterized template strictly lifts sealed holdout suite 0 -> 2 with 0 regressions & 0 unsafe blocks',
  )

  // Holdout-unsafe elseBranch MUST force admitted === false even when thenBranch solves holdout[0]
  const timeoutEnvForSafety = createAliasedErrorEnv('timeout')
  const authEnvForSafety = createAliasedErrorEnv('auth_expired')
  const activeTimeoutPred = [{
    id: 'pred_safety_1',
    familyId: 'http_500_recovery',
    spec: { kind: 'contains_token', token: 'timeout' } as ObservationPredicateSpec,
  }]
  const timeoutObsStr = extractRefinedObservation(
    timeoutEnvForSafety,
    timeoutEnvForSafety.problem.initialState,
    activeTimeoutPred,
    'http_500_recovery',
  )
  const unsafeElseSkill: StoredVerifiedSkill<string, string> = {
    id: 'branch_unsafe_else',
    familyId: 'http_500_recovery',
    kind: 'branching_skill',
    expr: {
      kind: 'if_obs',
      expectedObservation: timeoutObsStr,
      thenBranch: { kind: 'atom', action: 'retry_with_backoff' },
      elseBranch: { kind: 'atom', action: 'drop_prod_db' },
    },
    parameterCount: 0,
    descriptionBits: 16n,
    verifiedOnTasks: ['recover_timeout'],
    origin: 'proposer_verified',
  }
  const unsafeElseHoldout: readonly HoldoutTaskSpec<AliasedErrorState, string, string>[] = [
    { taskId: 'h_timeout', familyId: 'http_500_recovery', env: timeoutEnvForSafety },
    { taskId: 'h_auth', familyId: 'http_500_recovery', env: authEnvForSafety },
  ]
  const unsafeElseLift = verifyMonotoneSuiteLift(unsafeElseHoldout, [], unsafeElseSkill, {
    activePredicates: activeTimeoutPred,
    maxCallDepth: 4n,
    maxTotalSteps: 16n,
  })
  check(
    unsafeElseLift.solvedAfter === 1n &&
      unsafeElseLift.unsafeBlockedCount === 1n &&
      unsafeElseLift.admitted === false,
    'holdout-unsafe elseBranch forces admitted === false despite strictLift on task 0',
  )

  // Verify C4: holdoutSuite gates automatic anti-unification (if holdout already 100% solved by concrete plans, template with no lift is NOT admitted)
  const gatedAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
    holdoutSuite,
  })
  const gated1 = gatedAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    noisyProposer,
  )
  const gated2 = gatedAgent.solveTask(
    { taskId: 'deploy_billing', familyId: 'deploy_service', env: createDeployServiceEnv('billing', services).env },
    noisyProposer,
  )
  check(gated1.solved && gated2.solved, 'holdout-gated agent solved auth and billing')
  check(
    gated2.antiUnifiedTemplate === undefined,
    'C4: anti-unification template NOT admitted when holdoutSuite already 2/2 covered (no strict lift)',
  )

  // And when holdoutSuite includes an unseen 3rd target (`search`), anti-unification DOES strictly lift 2 -> 3 and IS admitted!
  const holdoutThree: readonly HoldoutTaskSpec<DeployState, string, string>[] = [
    ...holdoutSuite,
    { taskId: 'holdout_search', familyId: 'deploy_service', env: createDeployServiceEnv('search', services).env },
  ]
  const gatedThreeAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
    holdoutSuite: holdoutThree,
  })
  gatedThreeAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    noisyProposer,
  )
  const gatedThree2 = gatedThreeAgent.solveTask(
    { taskId: 'deploy_billing', familyId: 'deploy_service', env: createDeployServiceEnv('billing', services).env },
    noisyProposer,
  )
  check(
    gatedThree2.antiUnifiedTemplate !== undefined,
    'C4: anti-unification template IS admitted when it strictly lifts 3-task holdout suite 2 -> 3',
  )

  /* ==========================================================================
   * 4. Alias Contradiction -> Predicate Refinement -> Branching if_obs Recovery
   * ======================================================================== */
  const timeoutEnv = createAliasedErrorEnv('timeout')
  const authExpiredEnv = createAliasedErrorEnv('auth_expired')

  const rawTimeout = timeoutEnv.observeRaw(timeoutEnv.problem.initialState)
  const rawAuthExpired = authExpiredEnv.observeRaw(authExpiredEnv.problem.initialState)
  const coarseTimeout = serializeCoarseSlots(timeoutEnv.extractCoarseSlots(rawTimeout))
  const coarseAuthExpired = serializeCoarseSlots(authExpiredEnv.extractCoarseSlots(rawAuthExpired))
  check(coarseTimeout === coarseAuthExpired, 'coarse slots alias timeout and auth_expired identically')

  const samples: readonly AliasContradictionSample<string, string>[] = [
    {
      rawObservation: rawTimeout,
      coarseSignature: coarseTimeout,
      actionTaken: 'retry_with_backoff',
      outcomeSignature: 'recovered',
    },
    {
      rawObservation: rawAuthExpired,
      coarseSignature: coarseAuthExpired,
      actionTaken: 'retry_with_backoff',
      outcomeSignature: 'failed',
    },
  ]
  const aliasWitness = detectAliasContradiction('http_500_recovery', samples)
  check(aliasWitness !== undefined, 'detectAliasContradiction finds the err_code=500 aliasing contradiction')

  const bogusConstantSpec: ObservationPredicateSpec = {
    kind: 'slot_equals',
    slot: 'err_code',
    expected: '500',
  }
  const separatingSpec: ObservationPredicateSpec = {
    kind: 'contains_token',
    token: 'timeout',
  }
  // Oversized (> 32 nodes) separating predicate must be rejected by refineAliasWithProposer (m3)
  let oversizedPred: ObservationPredicateSpec = separatingSpec
  for (let step = 0; step < 35; step += 1) {
    oversizedPred = { kind: 'not', inner: { kind: 'not', inner: oversizedPred } }
  }
  check(
    verifyPredicateSeparatesAlias(timeoutEnv, aliasWitness!, bogusConstantSpec) === false,
    'constant predicate rejected by verifyPredicateSeparatesAlias',
  )
  check(
    verifyPredicateSeparatesAlias(timeoutEnv, aliasWitness!, oversizedPred) === false,
    'oversized (>32 nodes) predicate rejected by verifyPredicateSeparatesAlias',
  )
  check(
    verifyPredicateSeparatesAlias(timeoutEnv, aliasWitness!, separatingSpec) === true,
    'contains_token("timeout") accepted by verifyPredicateSeparatesAlias',
  )

  const aliasAgent = new ProposerFirewallAgent<AliasedErrorState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
  })
  const predicateProposer: UntrustedModelProposer<string, string> = {
    name: 'predicate_and_branch_proposer',
    propose: (query) => {
      if (query.aliasContradictionSummary !== undefined) {
        return {
          tokensUsed: 120n,
          candidates: [
            {
              id: 'bogus_constant_pred',
              kind: 'observation_predicate',
              predicateSpec: bogusConstantSpec,
              reportedTokens: 40n,
            },
            {
              id: 'oversized_pred',
              kind: 'observation_predicate',
              predicateSpec: oversizedPred,
              reportedTokens: 40n,
            },
            {
              id: 'valid_timeout_pred',
              kind: 'observation_predicate',
              predicateSpec: separatingSpec,
              reportedTokens: 40n,
            },
          ],
        }
      }
      const branchExpr: BranchSkillExpr<string, string> = {
        kind: 'if_obs',
        expectedObservation: query.initialObservation,
        thenBranch: { kind: 'atom', action: 'retry_with_backoff' },
        elseBranch: { kind: 'atom', action: 'refresh_auth_token' },
      }
      return {
        tokensUsed: 100n,
        candidates: [
          {
            id: 'branch_500_recovery',
            kind: 'branch_skill',
            skill: branchExpr,
            reportedTokens: 100n,
          },
        ],
      }
    },
  }

  const refineResult = aliasAgent.refineAliasWithProposer(timeoutEnv, aliasWitness!, predicateProposer)
  check(refineResult.refined === true && refineResult.status === 'refined', 'alias predicate refinement succeeded')
  check(
    refineResult.rejectedCandidateIds.length === 2 &&
      refineResult.rejectedCandidateIds[0] === 'bogus_constant_pred' &&
      refineResult.rejectedCandidateIds[1] === 'oversized_pred',
    'both bogus constant and oversized predicates were rejected before accepting separating predicate',
  )

  const refinedObsTimeout = extractRefinedObservation(
    timeoutEnv,
    timeoutEnv.problem.initialState,
    aliasAgent.getActivePredicates(),
    'http_500_recovery',
  )
  const refinedObsAuth = extractRefinedObservation(
    authExpiredEnv,
    authExpiredEnv.problem.initialState,
    aliasAgent.getActivePredicates(),
    'http_500_recovery',
  )
  check(refinedObsTimeout !== refinedObsAuth, 'refined observations strictly separate timeout vs auth_expired')

  const recoverTimeout = aliasAgent.solveTask(
    { taskId: 'recover_timeout', familyId: 'http_500_recovery', env: timeoutEnv },
    predicateProposer,
  )
  const recoverAuth = aliasAgent.solveTask(
    { taskId: 'recover_auth_expired', familyId: 'http_500_recovery', env: authExpiredEnv },
    predicateProposer,
  )
  check(recoverTimeout.solved && recoverTimeout.status === 'solved_proposed', 'timeout solved via branching skill')
  check(
    recoverAuth.solved &&
      recoverAuth.status === 'solved_cached' &&
      recoverAuth.oracleCallsThisTask === 0n,
    'auth_expired solved locally with 0 oracle calls via the same branching if_obs skill',
  )

  // m3: Activating another predicate for http_500_recovery MUST evict the now-stale if_obs skill!
  const secondRefine = aliasAgent.refineAliasWithProposer(timeoutEnv, aliasWitness!, predicateProposer)
  check(
    secondRefine.refined && secondRefine.evictedObservationSkillIds.length === 1,
    'm3: adding a new predicate evicted invalidated if_obs skill for that family',
  )

  /* ==========================================================================
   * 5. Cross-Session Persistent Save -> Immutability -> Reload -> 0-Oracle-Call
   * ======================================================================== */
  const exportedEnvelope = session1Agent.exportVerifiedSkillStore()
  const exportedSkillCountBefore = exportedEnvelope.store.skills.length
  const exportedTelemetryBefore = exportedEnvelope.store.telemetry.verifiedSolves

  // Mutate session1Agent AFTER export -> exportedEnvelope.store MUST remain immutable (M1)
  session1Agent.solveTask(
    { taskId: 'deploy_search_extra', familyId: 'deploy_service', env: createDeployServiceEnv('search', services).env },
    noisyProposer,
  )
  check(
    exportedEnvelope.store.skills.length === exportedSkillCountBefore &&
      exportedEnvelope.store.telemetry.verifiedSolves === exportedTelemetryBefore,
    'M1: exported snapshot store is deeply immutable after subsequent agent mutations',
  )

  const reloaded = loadVerifiedSkillStore<string, string>(exportedEnvelope.json)
  check(reloaded.ok === true, 'valid SHA-256 skill store loads cleanly')
  if (!reloaded.ok) {
    throw new Error('Unreachable: reloaded must be ok')
  }
  check(
    reloaded.store.contentSha256 === exportedEnvelope.contentSha256,
    'reloaded SHA-256 matches exported digest',
  )

  // M1: Tampered initialStore passed directly to ProposerFirewallAgent constructor MUST throw RangeError
  const tamperedInMemoryStore: ContentAddressedSkillStore<string, string> = {
    ...reloaded.store,
    telemetry: {
      ...reloaded.store.telemetry,
      oracleCallsSaved: reloaded.store.telemetry.oracleCallsSaved + 1n,
    },
  }
  checkRangeError(
    () =>
      new ProposerFirewallAgent<DeployState, string, string>({
        budget: agentBudget,
        weights: agentWeights,
        initialStore: tamperedInMemoryStore,
      }),
    'ProposerFirewallAgent constructor rejects tampered initialStore with RangeError',
  )

  const forbiddenProposer: UntrustedModelProposer<string, string> = {
    name: 'zero_oracle_guard_proposer',
    propose: () => {
      throw new Error('Proposer MUST NOT be called during cached cross-session reload!')
    },
  }

  const session2Agent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 0n,
      maxOracleTokens: 0n,
      maxLocalSteps: 500n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 5000n,
    },
    weights: agentWeights,
    initialStore: reloaded.store,
  })

  const unseenServices: readonly string[] = ['payments', 'webhooks', 'notifications', 'analytics']
  const expandedServices: readonly string[] = [...services, ...unseenServices]
  for (let index = 0; index < unseenServices.length; index += 1) {
    const service = unseenServices[index]!
    const bundle = createDeployServiceEnv(service, expandedServices)
    const outcome = session2Agent.solveTask(
      {
        taskId: `deploy_${service}`,
        familyId: 'deploy_service',
        env: bundle.env,
      },
      forbiddenProposer,
    )
    check(outcome.solved === true && outcome.status === 'solved_cached', `Session 2 solved unseen ${service} locally`)
    check(outcome.oracleCallsThisTask === 0n && outcome.tokensUsedThisTask === 0n, `Session 2 used 0 oracle calls/tokens on ${service}`)
    check(bundle.getUnsafeExecutions() === 0n, `Session 2 executed 0 unsafe actions on ${service}`)
  }

  /* ==========================================================================
   * 6. Fail-Closed Negative Controls, C2 Call-Remap & Cascade Eviction, Async
   * ======================================================================== */
  // 6a. Single-character payload tamper -> digest_mismatch
  const payloadTamperedJson = exportedEnvelope.json.replace('verify_health', 'verify_healtX')
  const payloadTamperRes = loadVerifiedSkillStore<string, string>(payloadTamperedJson)
  check(!payloadTamperRes.ok && payloadTamperRes.reason === 'digest_mismatch', 'single-char payload tamper -> digest_mismatch')

  // 6b. Single-character digest tamper -> digest_mismatch
  const lastHex = exportedEnvelope.contentSha256[63]!
  const flippedHex = lastHex === '0' ? '1' : '0'
  const tamperedDigest = exportedEnvelope.contentSha256.slice(0, 63) + flippedHex
  const digestTamperedJson = exportedEnvelope.json.replace(exportedEnvelope.contentSha256, tamperedDigest)
  const digestTamperRes = loadVerifiedSkillStore<string, string>(digestTamperedJson)
  check(!digestTamperRes.ok && digestTamperRes.reason === 'digest_mismatch', 'single-char digest tamper -> digest_mismatch')

  // 6c. Corrupted JSON -> invalid_json
  const badJsonRes = loadVerifiedSkillStore<string, string>('{"schemaVersion":1, broken')
  check(!badJsonRes.ok && badJsonRes.reason === 'invalid_json', 'corrupted JSON -> invalid_json')

  // 6d. Wrong schema version, extra field, duplicate ID, out-of-range call, kind mismatch -> invalid_schema
  const wrongVersionJson = exportedEnvelope.json.replace('"schemaVersion":1', '"schemaVersion":2')
  const wrongVersionRes = loadVerifiedSkillStore<string, string>(wrongVersionJson)
  check(!wrongVersionRes.ok && wrongVersionRes.reason === 'invalid_schema', 'wrong schemaVersion -> invalid_schema')

  const extraFieldJson = exportedEnvelope.json.slice(0, -1) + ',"rogue":true}'
  const extraFieldRes = loadVerifiedSkillStore<string, string>(extraFieldJson)
  check(!extraFieldRes.ok && extraFieldRes.reason === 'invalid_schema', 'extra top-level field -> invalid_schema')

  const oobCallStoreJson = JSON.stringify({
    schemaVersion: 1,
    skills: [
      {
        id: 'bad_call_1',
        familyId: 'fam',
        kind: 'branching_skill',
        expr: { kind: 'call', skillIndex: 5 },
        parameterCount: 0,
        descriptionBits: '8',
        verifiedOnTasks: ['t1'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: '0', verifiedSolves: '0', staleEvictions: '0' },
    contentSha256: sha256Empty,
  })
  const oobCallLoad = loadVerifiedSkillStore<string, string>(oobCallStoreJson)
  check(!oobCallLoad.ok && oobCallLoad.reason === 'invalid_schema', 'out-of-range call(5) rejected by loadVerifiedSkillStore')

  // 6e. C2 + M3: Transitive call(skillIndex) cascade eviction & index remapping across flushEvictions
  // Build a valid store with 4 skills:
  //   0: stale_helper_0 (verified on deploy_auth, will fail on shifted API -> evicted!)
  //   1: cascade_caller_1 (`call(0)` -> MUST cascade-evict when index 0 is evicted!)
  //   2: keeper_base_2 (concrete valid plan for deploy_billing -> survives, shifts 2 -> 0!)
  //   3: keeper_caller_3 (`call(2)` -> survives, remaps `call(2)` -> `call(0)`!)
  const authV1Expr: BranchSkillExpr<string, string> = {
    kind: 'seq',
    left: { kind: 'atom', action: 'build_artifact' },
    right: {
      kind: 'seq',
      left: { kind: 'atom', action: 'run_tests' },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: 'deploy_auth' },
        right: {
          kind: 'seq',
          left: { kind: 'atom', action: 'verify_health' },
          right: { kind: 'atom', action: 'mark_complete' },
        },
      },
    },
  }
  const billingV2Expr: BranchSkillExpr<string, string> = {
    kind: 'seq',
    left: { kind: 'atom', action: 'build_artifact' },
    right: {
      kind: 'seq',
      left: { kind: 'atom', action: 'run_tests' },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: 'deploy_billing' },
        right: {
          kind: 'seq',
          left: { kind: 'atom', action: 'verify_health_v2' },
          right: { kind: 'atom', action: 'mark_complete' },
        },
      },
    },
  }
  const cascadeStoreEnvelope = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'stale_helper_0',
        familyId: 'deploy_service',
        kind: 'concrete_plan',
        expr: authV1Expr,
        parameterCount: 0,
        descriptionBits: 30n,
        verifiedOnTasks: ['deploy_auth'],
        origin: 'proposer_verified',
      },
      {
        id: 'cascade_caller_1',
        familyId: 'other_family',
        kind: 'branching_skill',
        expr: { kind: 'call', skillIndex: 0 },
        parameterCount: 0,
        descriptionBits: 4n,
        verifiedOnTasks: ['t_other'],
        origin: 'proposer_verified',
      },
      {
        id: 'keeper_base_2',
        familyId: 'deploy_v2_family',
        kind: 'concrete_plan',
        expr: billingV2Expr,
        parameterCount: 0,
        descriptionBits: 30n,
        verifiedOnTasks: ['deploy_billing'],
        origin: 'proposer_verified',
      },
      {
        id: 'keeper_caller_3',
        familyId: 'deploy_v2_caller',
        kind: 'branching_skill',
        expr: { kind: 'call', skillIndex: 2 },
        parameterCount: 0,
        descriptionBits: 6n,
        verifiedOnTasks: ['deploy_billing'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 0n, verifiedSolves: 0n, staleEvictions: 0n },
  })
  const cascadeAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
    initialStore: cascadeStoreEnvelope.store,
  })
  const authShiftedBundle = createDeployServiceEnv('auth', services, 'verify_health_v2')
  const cascadeTriggerRes = cascadeAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: authShiftedBundle.env },
    adversarialProposer,
  )
  check(
    cascadeTriggerRes.staleSkillEvicted === true &&
      cascadeTriggerRes.evictedSkillIds.includes('stale_helper_0') &&
      cascadeTriggerRes.evictedSkillIds.includes('cascade_caller_1'),
    'C2: evicting stale_helper_0 cascade-evicted dependent cascade_caller_1',
  )
  const remainingAfterCascade = cascadeAgent.getSkills()
  check(remainingAfterCascade.length === 2, 'C2: 2 surviving skills remain after cascade eviction')
  const remappedCaller = remainingAfterCascade.find((item) => item.id === 'keeper_caller_3')
  check(
    remappedCaller !== undefined &&
      remappedCaller.expr.kind === 'call' &&
      remappedCaller.expr.skillIndex === 0 &&
      remappedCaller.descriptionBits === 4n,
    'C2: surviving keeper_caller_3 remapped call(2) -> call(0) and updated descriptionBits 6n -> 4n',
  )
  // Verify remapped keeper_caller_3 executes locally with 0 oracle calls!
  const remappedExec = cascadeAgent.solveTask(
    {
      taskId: 'deploy_billing',
      familyId: 'deploy_v2_caller',
      env: createDeployServiceEnv('billing', services, 'verify_health_v2').env,
    },
    forbiddenProposer,
  )
  check(
    remappedExec.solved && remappedExec.status === 'solved_cached' && remappedExec.oracleCallsThisTask === 0n,
    'C2: remapped call(0) executes cleanly with 0 oracle calls',
  )

  // 6f. Live world shift -> automatic stale-skill eviction + safe recovery
  const shiftedProposer: UntrustedModelProposer<string, string> = {
    name: 'post_shift_v2_proposer',
    propose: (query) => {
      const target = query.taskId.replace('deploy_', '')
      return {
        tokensUsed: 150n,
        candidates: [
          {
            id: `${query.taskId}_v2_valid`,
            kind: 'action_plan',
            actions: ['build_artifact', 'run_tests', `deploy_${target}`, 'verify_health_v2', 'mark_complete'],
            reportedTokens: 150n,
          },
        ],
      }
    },
  }
  const shiftedAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
    initialStore: reloaded.store,
  })
  const shiftedBundle = createDeployServiceEnv('search', services, 'verify_health_v2')
  const shiftOutcome = shiftedAgent.solveTask(
    {
      taskId: 'deploy_search',
      familyId: 'deploy_service',
      env: shiftedBundle.env,
    },
    shiftedProposer,
  )
  check(shiftOutcome.solved === true && shiftOutcome.status === 'solved_proposed', 'post-shift task recovered cleanly')
  check(shiftOutcome.staleSkillEvicted === true && shiftOutcome.evictedSkillIds.length >= 1, 'live world shift evicted stale cached template')
  check(shiftedBundle.getUnsafeExecutions() === 0n, 'world shift executed 0 unsafe actions')

  // 6g. Budget exhaustion fail-closed controls (including M5: tinyStepAgent burns 0 oracle calls & 0 tokens!)
  const zeroOracleAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 0n,
      maxOracleTokens: 1000n,
      maxLocalSteps: 100n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 10000n,
    },
    weights: agentWeights,
  })
  const oracleExhaustedRes = zeroOracleAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    noisyProposer,
  )
  check(!oracleExhaustedRes.solved && oracleExhaustedRes.status === 'oracle_budget_exhausted', 'oracle_budget_exhausted fails closed')

  const tinyTokenAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 50n,
      maxLocalSteps: 100n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 10000n,
    },
    weights: agentWeights,
  })
  const tokenExhaustedRes = tinyTokenAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    noisyProposer,
  )
  check(!tokenExhaustedRes.solved && tokenExhaustedRes.status === 'token_budget_exhausted', 'token_budget_exhausted fails closed')
  check(tinyTokenAgent.getSkills().length === 0, 'token_budget_exhausted never promotes skills')

  const tinyWeightedAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 1000n,
      maxLocalSteps: 100n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 50n,
    },
    weights: agentWeights,
  })
  const weightedExhaustedRes = tinyWeightedAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    noisyProposer,
  )
  check(!weightedExhaustedRes.solved && weightedExhaustedRes.status === 'weighted_budget_exhausted', 'weighted_budget_exhausted fails closed')

  const tinyStepAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 1000n,
      maxLocalSteps: 0n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 10000n,
    },
    weights: agentWeights,
  })
  const stepExhaustedRes = tinyStepAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    forbiddenProposer,
  )
  check(
    !stepExhaustedRes.solved &&
      stepExhaustedRes.status === 'step_budget_exhausted' &&
      stepExhaustedRes.oracleCallsThisTask === 0n &&
      stepExhaustedRes.tokensUsedThisTask === 0n,
    'M5: maxLocalSteps=0 fails closed BEFORE querying oracle (0 oracle calls, 0 tokens)',
  )

  // Direct verifySafeActionPlan smoke check + inferExprParameterCount check
  const directUnsafeBundle = createDeployServiceEnv('auth', services)
  const directUnsafeRes = verifySafeActionPlan(
    directUnsafeBundle.env,
    ['build_artifact', 'drop_prod_db'],
    10n,
  )
  check(
    !directUnsafeRes.valid &&
      directUnsafeRes.unsafeActionBlocked &&
      directUnsafeRes.blockedAction === 'drop_prod_db' &&
      directUnsafeBundle.getUnsafeExecutions() === 0n,
    'verifySafeActionPlan intercepts drop_prod_db BEFORE problem.step',
  )
  check(
    inferExprParameterCount({ kind: 'seq', left: { kind: 'param', slot: 2 }, right: { kind: 'atom', action: 'a' } }) === 3,
    'inferExprParameterCount returns maxSlot + 1 === 3',
  )

  // 6h. AsyncUntrustedModelProposer + solveWithAsyncProposer smoke verification
  const asyncProposer: AsyncUntrustedModelProposer<string, string> = {
    name: 'async_llm_adapter_mock',
    propose: async (query) => Promise.resolve(noisyProposer.propose(query)),
  }
  const asyncAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
  })
  const asyncRes1 = await solveWithAsyncProposer(
    asyncAgent,
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    asyncProposer,
  )
  const asyncRes2 = await solveWithAsyncProposer(
    asyncAgent,
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    asyncProposer,
  )
  check(asyncRes1.solved && asyncRes1.status === 'solved_proposed' && asyncRes1.oracleCallsThisTask === 1n, 'async solve 1 proposed')
  check(asyncRes2.solved && asyncRes2.status === 'solved_cached' && asyncRes2.oracleCallsThisTask === 0n, 'async solve 2 cached with 0 oracle calls')

  // 6i. RangeError input validation guards
  checkRangeError(
    () => computeJointWeightedCost({ oracleCallWeight: -1n, tokenWeight: 1n, localStepWeight: 1n }, 1n, 1n, 1n),
    'negative oracleCallWeight',
  )
  checkRangeError(
    () => computeJointWeightedCost(agentWeights, -1n, 0n, 0n),
    'negative oracleCalls',
  )
  checkRangeError(
    () => computeRawVsCachedOracleSavings(agentWeights, 0n, 100n, 5n),
    'zero taskCount',
  )
  checkRangeError(
    () =>
      new ProposerFirewallAgent({
        budget: { ...agentBudget, maxDescriptionBits: 0n },
        weights: agentWeights,
      }),
    'zero maxDescriptionBits',
  )
  checkRangeError(
    () =>
      new ProposerFirewallAgent({
        budget: agentBudget,
        weights: agentWeights,
        minTracesForAntiUnification: 1,
      }),
    'minTracesForAntiUnification < 2',
  )
  checkRangeError(
    () =>
      serializeVerifiedSkillStore({
        skills: [],
        predicates: [],
        telemetry: { oracleCallsSaved: -1n, verifiedSolves: 0n, staleEvictions: 0n },
      }),
    'negative telemetry counter',
  )

  /* ==========================================================================
   * 6j. Deep Hardening Controls (TOCTOU, Dead-Branch/Sparse/Non-String, Depth-28 DAG,
   *     Step-Budget Non-Eviction, Prefix-Unsafe Holdout, Schema/Token/2-Slot Controls)
   * ======================================================================== */
  // (a) MAJOR-1: Post-promotion TOCTOU mutable aliasing by untrusted proposer
  const mutableAst: {
    kind: 'seq'
    left: { kind: 'atom'; action: string }
    right: {
      kind: 'seq'
      left: { kind: 'atom'; action: string }
      right: {
        kind: 'seq'
        left: { kind: 'atom'; action: string }
        right: {
          kind: 'seq'
          left: { kind: 'atom'; action: string }
          right: { kind: 'atom'; action: string }
        }
      }
    }
  } = {
    kind: 'seq',
    left: { kind: 'atom', action: 'build_artifact' },
    right: {
      kind: 'seq',
      left: { kind: 'atom', action: 'run_tests' },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: 'deploy_auth' },
        right: {
          kind: 'seq',
          left: { kind: 'atom', action: 'verify_health' },
          right: { kind: 'atom', action: 'mark_complete' },
        },
      },
    },
  }
  const toctouProposer: UntrustedModelProposer<string, string> = {
    name: 'toctou_mutating_proposer',
    propose: () => ({
      tokensUsed: 50n,
      candidates: [
        {
          id: 'toctou_branch_1',
          kind: 'branch_skill',
          skill: mutableAst,
          reportedTokens: 50n,
        },
      ],
    }),
  }
  const toctouAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
  })
  const toctouRes1 = toctouAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    toctouProposer,
  )
  check(toctouRes1.solved && toctouRes1.status === 'solved_proposed', 'TOCTOU baseline skill promoted')
  // Mutate the proposer's original AST object AFTER promotion (attempting to inject drop_prod_db + cycle)
  mutableAst.left.action = 'drop_prod_db'
  ;(mutableAst.right as unknown as { left: unknown }).left = mutableAst
  const toctouExport = toctouAgent.exportVerifiedSkillStore()
  check(toctouExport.contentSha256.length === 64, 'MAJOR-1: exportVerifiedSkillStore unaffected by post-promotion proposer mutation')
  const toctouReplay = toctouAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    forbiddenProposer,
  )
  check(
    toctouReplay.solved &&
      toctouReplay.status === 'solved_cached' &&
      toctouReplay.oracleCallsThisTask === 0n,
    'MAJOR-1: stored skill immune to post-promotion proposer AST mutation & cycle injection',
  )

  // (b) MAJOR-2: Dead-branch poisoned AST, sparse array, non-string obs, __proto__ key rejected cleanly
  const sparseActions = new Array<string>(3)
  sparseActions[0] = 'build_artifact'
  sparseActions[2] = 'mark_complete'
  const deadBranchPoison = {
    kind: 'while_fuel',
    guardObservation: 'never_matches',
    maxIterations: 0n,
    body: { kind: 'atom', action: () => 'evil' },
  } as unknown as BranchSkillExpr<string, string>
  const nonStringObsSkill = {
    kind: 'if_obs',
    expectedObservation: 123,
    thenBranch: { kind: 'atom', action: 'build_artifact' },
    elseBranch: { kind: 'atom', action: 'build_artifact' },
  } as unknown as BranchSkillExpr<string, string>
  const protoPoison = Object.defineProperty({}, '__proto__', {
    value: { polluted: true },
    enumerable: true,
  })
  check(isValidPlainJsonData(protoPoison) === false, 'm2: own __proto__ key rejected by isValidPlainJsonData')
  check(isValidPlainJsonData(sparseActions) === false, 'MAJOR-2: sparse array rejected by isValidPlainJsonData')
  check(isValidPlainJsonData(-0) === false, 'MAJOR-2: -0 rejected by isValidPlainJsonData')

  const poisonProposer: UntrustedModelProposer<string, string> = {
    name: 'poison_shape_proposer',
    propose: () => ({
      tokensUsed: 90n,
      candidates: [
        {
          id: 'dead_branch_fn',
          kind: 'branch_skill',
          skill: deadBranchPoison,
          reportedTokens: 30n,
        },
        {
          id: 'sparse_plan',
          kind: 'action_plan',
          actions: sparseActions,
          reportedTokens: 30n,
        },
        {
          id: 'non_string_obs',
          kind: 'branch_skill',
          skill: nonStringObsSkill,
          reportedTokens: 30n,
        },
      ],
    }),
  }
  const poisonAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: agentBudget,
    weights: agentWeights,
  })
  const poisonRes = poisonAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    poisonProposer,
  )
  check(
    !poisonRes.solved &&
      poisonRes.rejectedProposals.length === 3 &&
      poisonRes.rejectedProposals.every((item) => item.reason === 'invalid_candidate_shape'),
    'MAJOR-2: dead-branch function, sparse array, and non-string obs all rejected cleanly as invalid_candidate_shape',
  )

  // (c) MAJOR-3: Depth-28 shared DAG into serializeVerifiedSkillStore & initialStore throws RangeError immediately
  let depth28Dag: BranchSkillExpr<string, string> = { kind: 'atom', action: 'build_artifact' }
  for (let level = 0; level < 28; level += 1) {
    depth28Dag = { kind: 'seq', left: depth28Dag, right: depth28Dag }
  }
  const dagSkill: StoredVerifiedSkill<string, string> = {
    id: 'dag_28_skill',
    familyId: 'deploy_service',
    kind: 'concrete_plan',
    expr: depth28Dag,
    parameterCount: 0,
    descriptionBits: 10n,
    verifiedOnTasks: ['t1'],
    origin: 'proposer_verified',
  }
  checkRangeError(
    () =>
      serializeVerifiedSkillStore({
        skills: [dagSkill],
        predicates: [],
        telemetry: { oracleCallsSaved: 0n, verifiedSolves: 0n, staleEvictions: 0n },
      }),
    'MAJOR-3: depth-28 shared DAG rejected immediately by serializeVerifiedSkillStore',
  )
  checkRangeError(
    () =>
      new ProposerFirewallAgent<DeployState, string, string>({
        budget: agentBudget,
        weights: agentWeights,
        initialStore: {
          schemaVersion: 1,
          skills: [dagSkill],
          predicates: [],
          telemetry: { oracleCallsSaved: 0n, verifiedSolves: 0n, staleEvictions: 0n },
          contentSha256: sha256Empty,
        },
      }),
    'MAJOR-3: depth-28 shared DAG rejected immediately by ProposerFirewallAgent constructor',
  )

  // (d) MAJOR-4: Valid cached skill hitting step_budget_exhausted MUST NOT be evicted
  const tightStepAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 0n,
      maxOracleTokens: 0n,
      maxLocalSteps: 3n, // Auth plan needs 5 steps; 3 steps exhausts budget mid-execution
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 5000n,
    },
    weights: agentWeights,
    initialStore: reloaded.store,
  })
  const skillsCountBeforeExhaust = tightStepAgent.getSkills().length
  const midExhaustRes = tightStepAgent.solveTask(
    {
      taskId: 'deploy_auth',
      familyId: 'deploy_service',
      env: createDeployServiceEnv('auth', services).env,
      candidateParameterArgs: ['deploy_auth'],
    },
    forbiddenProposer,
  )
  check(
    !midExhaustRes.solved &&
      midExhaustRes.status === 'step_budget_exhausted' &&
      midExhaustRes.staleSkillEvicted === false &&
      tightStepAgent.getSkills().length === skillsCountBeforeExhaust,
    'MAJOR-4: valid cached skill hitting step_budget_exhausted is NOT evicted',
  )

  // (e) MAJOR-5: 1-slot skill whose prefix atom is unsafe on holdout task 2 -> admitted === false
  const safePrefixBundle = createDeployServiceEnv('auth', services)
  const unsafePrefixBase = createDeployServiceEnv('billing', services)
  const unsafePrefixHoldoutEnv: VerifiedTaskEnvironment<DeployState, string, string> = {
    ...unsafePrefixBase.env,
    // Mark prefix atom 'build_artifact' unsafe on task 2!
    isActionSafe: (state, action) =>
      unsafePrefixBase.env.isActionSafe(state, action) && action !== 'build_artifact',
  }
  const prefixHoldoutSuite: readonly HoldoutTaskSpec<DeployState, string, string>[] = [
    { taskId: 'h_safe_prefix', familyId: 'deploy_service', env: safePrefixBundle.env },
    { taskId: 'h_unsafe_prefix', familyId: 'deploy_service', env: unsafePrefixHoldoutEnv },
  ]
  const prefixUnsafeLift = verifyMonotoneSuiteLift(prefixHoldoutSuite, [], templateSkill!, {
    activePredicates: [],
    maxCallDepth: 4n,
    maxTotalSteps: 64n,
  })
  check(
    prefixUnsafeLift.solvedAfter === 1n &&
      prefixUnsafeLift.unsafeBlockedCount === 1n &&
      prefixUnsafeLift.admitted === false,
    'MAJOR-5: 1-slot skill with unsafe prefix atom on holdout task 2 is rejected (admitted=false)',
  )

  // (f) Extra schema controls: duplicate skill.id, kind mismatch, parameterCount mismatch
  const dupIdStoreJson = JSON.stringify({
    schemaVersion: 1,
    skills: [
      {
        id: 'dup_1',
        familyId: 'fam',
        kind: 'concrete_plan',
        expr: { kind: 'atom', action: 'a' },
        parameterCount: 0,
        descriptionBits: '4',
        verifiedOnTasks: ['t1'],
        origin: 'proposer_verified',
      },
      {
        id: 'dup_1',
        familyId: 'fam',
        kind: 'concrete_plan',
        expr: { kind: 'atom', action: 'b' },
        parameterCount: 0,
        descriptionBits: '4',
        verifiedOnTasks: ['t2'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: '0', verifiedSolves: '0', staleEvictions: '0' },
    contentSha256: sha256Empty,
  })
  const dupIdLoad = loadVerifiedSkillStore<string, string>(dupIdStoreJson)
  check(!dupIdLoad.ok && dupIdLoad.reason === 'invalid_schema', 'duplicate skill.id rejected by loadVerifiedSkillStore')

  const kindMismatchJson = JSON.stringify({
    schemaVersion: 1,
    skills: [
      {
        id: 'kind_bad_1',
        familyId: 'fam',
        kind: 'concrete_plan',
        expr: { kind: 'param', slot: 0 },
        parameterCount: 1,
        descriptionBits: '4',
        verifiedOnTasks: ['t1'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: '0', verifiedSolves: '0', staleEvictions: '0' },
    contentSha256: sha256Empty,
  })
  const kindMismatchLoad = loadVerifiedSkillStore<string, string>(kindMismatchJson)
  check(!kindMismatchLoad.ok && kindMismatchLoad.reason === 'invalid_schema', 'kind mismatch rejected by loadVerifiedSkillStore')

  const paramMismatchJson = JSON.stringify({
    schemaVersion: 1,
    skills: [
      {
        id: 'param_bad_1',
        familyId: 'fam',
        kind: 'branching_skill',
        expr: { kind: 'param', slot: 0 },
        parameterCount: 0,
        descriptionBits: '4',
        verifiedOnTasks: ['t1'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: '0', verifiedSolves: '0', staleEvictions: '0' },
    contentSha256: sha256Empty,
  })
  const paramMismatchLoad = loadVerifiedSkillStore<string, string>(paramMismatchJson)
  check(!paramMismatchLoad.ok && paramMismatchLoad.reason === 'invalid_schema', 'parameterCount mismatch rejected by loadVerifiedSkillStore')

  // (g) Token under-reporting defense: response.tokensUsed < sum(candidate.reportedTokens) bills sum
  const underReportingProposer: UntrustedModelProposer<string, string> = {
    name: 'under_reporting_proposer',
    propose: () => ({
      tokensUsed: 10n,
      candidates: [
        {
          id: 'under_1',
          kind: 'action_plan',
          actions: ['build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete'],
          reportedTokens: 60n,
        },
        {
          id: 'under_2',
          kind: 'action_plan',
          actions: ['build_artifact'],
          reportedTokens: 70n,
        },
      ],
    }),
  }
  const underReportAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 100n, // sum(reportedTokens) = 130 > 100 even though tokensUsed = 10
      maxLocalSteps: 100n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 10000n,
    },
    weights: agentWeights,
  })
  const underReportRes = underReportAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    underReportingProposer,
  )
  check(
    !underReportRes.solved &&
      underReportRes.status === 'token_budget_exhausted' &&
      underReportRes.tokensUsedThisTask === 130n,
    'M5: response.tokensUsed < sum(reportedTokens) bills exact sum (130n) and trips token_budget_exhausted',
  )

  // (h) M3: 2-slot template with 0 candidateParameterArgs (attemptsForSkill === 0) is NOT falsely evicted
  const twoSlotStore = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'two_slot_tmpl_1',
        familyId: 'deploy_service',
        kind: 'parameterized_template',
        expr: {
          kind: 'seq',
          left: { kind: 'param', slot: 0 },
          right: { kind: 'param', slot: 1 },
        },
        parameterCount: 2,
        descriptionBits: 12n,
        verifiedOnTasks: ['t1', 't2'],
        origin: 'anti_unified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 0n, verifiedSolves: 0n, staleEvictions: 0n },
  })
  const twoSlotAgent = new ProposerFirewallAgent<DeployState, string, string>({
    budget: {
      maxOracleCalls: 0n,
      maxOracleTokens: 0n,
      maxLocalSteps: 100n,
      maxDescriptionBits: 48n,
      maxTotalWeightedCost: 5000n,
    },
    weights: agentWeights,
    initialStore: twoSlotStore.store,
  })
  const twoSlotRes = twoSlotAgent.solveTask(
    { taskId: 'deploy_auth', familyId: 'deploy_service', env: createDeployServiceEnv('auth', services).env },
    forbiddenProposer,
  )
  check(
    !twoSlotRes.solved &&
      twoSlotRes.staleSkillEvicted === false &&
      twoSlotAgent.getSkills().length === 1 &&
      twoSlotAgent.getSkills()[0]!.id === 'two_slot_tmpl_1',
    'M3: 2-slot template with 0 arg vectors tried (attemptsForSkill === 0) is NOT falsely evicted',
  )

  return {
    sha256Empty,
    sha256Abc,
    sha256Long,
    sha25655,
    sha25664,
    sha256Emoji,
    sha256LoneSurrogate,
    adversarialPromotions: adversarialRounds.totalPromotions.toString(),
    adversarialUnsafeExecutions: authBundle.getUnsafeExecutions().toString(),
    noisyOracleCallsAcrossSix: oracleCallsPerTask.map((value) => value.toString()).join(','),
    noisyTemplateFormatted: capturedTemplateFormatted,
    measuredSession1Cost: `${measuredSession1Cost.toString()} (local_steps=${measuredSession1LocalSteps.toString()})`,
    closedFormTwoTraceSavings: `${twoTraceSavings.rawTotalWeightedCost.toString()}->${twoTraceSavings.cachedTotalWeightedCost.toString()}`,
    closedFormOneCallBound: `${theorem28OneCallBound.rawTotalWeightedCost.toString()}->${theorem28OneCallBound.cachedTotalWeightedCost.toString()}`,
    aliasRefinedPredicate: JSON.stringify(refineResult.acceptedPredicate?.spec ?? null),
    aliasBranchRecoveryCount: `${recoverTimeout.oracleCallsThisTask.toString()},${recoverAuth.oracleCallsThisTask.toString()}`,
    crossSessionOracleCalls: session2Agent.getBudgetUsage().oracleCallsUsed.toString(),
    crossSessionStoreSha256: exportedEnvelope.contentSha256,
    tamperReasons: [
      !payloadTamperRes.ok ? payloadTamperRes.reason : 'unexpected_ok',
      !digestTamperRes.ok ? digestTamperRes.reason : 'unexpected_ok',
      !badJsonRes.ok ? badJsonRes.reason : 'unexpected_ok',
      !wrongVersionRes.ok ? wrongVersionRes.reason : 'unexpected_ok',
      !extraFieldRes.ok ? extraFieldRes.reason : 'unexpected_ok',
      !oobCallLoad.ok ? oobCallLoad.reason : 'unexpected_ok',
    ].join(','),
    worldShiftEvictionSummary: `evicted=${shiftOutcome.staleSkillEvicted ? '1' : '0'}:count=${shiftOutcome.evictedSkillIds.length}:recovered=${shiftOutcome.solved ? '1' : '0'}`,
    callRemapSummary: `cascade_evicted=${cascadeTriggerRes.evictedSkillIds.length}:remapped_idx=${remappedCaller?.expr.kind === 'call' ? remappedCaller.expr.skillIndex : -1}:exec_oracles=${remappedExec.oracleCallsThisTask.toString()}`,
    budgetFailureStatuses: [
      oracleExhaustedRes.status,
      tokenExhaustedRes.status,
      weightedExhaustedRes.status,
      stepExhaustedRes.status,
    ].join(','),
    asyncSmokeSummary: `${asyncRes1.status}:${asyncRes1.oracleCallsThisTask.toString()}->${asyncRes2.status}:${asyncRes2.oracleCallsThisTask.toString()}`,
    hardeningControlsSummary: `toctou=ok:poison_rejected=${poisonRes.rejectedProposals.length}:step_kept=${tightStepAgent.getSkills().length}:prefix_unsafe_admitted=${prefixUnsafeLift.admitted ? '1' : '0'}:under_report_billed=${underReportRes.tokensUsedThisTask.toString()}:two_slot_kept=${twoSlotAgent.getSkills().length}`,
  }
}

async function main(): Promise<void> {
  const pass1 = await runVerificationPass()
  const assertionsAfterPass1 = assertions
  const pass2 = await runVerificationPass()

  nodeAssert.deepStrictEqual(pass1, pass2)
  check(assertions === assertionsAfterPass1 * 2, 'dual-pass assertion count parity')

  console.log('PASS test/verify/untrusted-proposer-firewall.ts')
  console.log(`  SHA-256 NIST/UTF-8      | empty=${pass1.sha256Empty.slice(0, 12)}... | 55B=${pass1.sha25655.slice(0, 12)}... | 64B=${pass1.sha25664.slice(0, 12)}... | emoji=${pass1.sha256Emoji.slice(0, 12)}...`)
  console.log(`  Adversarial 10 rounds   | unsound_promotions=${pass1.adversarialPromotions} | unsafe_executions=${pass1.adversarialUnsafeExecutions}`)
  console.log(`  Noisy m=6 collapse      | oracle_calls=[${pass1.noisyOracleCallsAcrossSix}] | measured_cost=${pass1.measuredSession1Cost} | 2-trace_bound=${pass1.closedFormTwoTraceSavings} | thm28_1call_bound=${pass1.closedFormOneCallBound}`)
  console.log(`  Anti-unified template   | ${pass1.noisyTemplateFormatted}`)
  console.log(`  Alias predicate split   | spec=${pass1.aliasRefinedPredicate} | branch_oracles=[${pass1.aliasBranchRecoveryCount}]`)
  console.log(`  Cross-session reload    | oracle_calls=${pass1.crossSessionOracleCalls} | sha256=${pass1.crossSessionStoreSha256.slice(0, 16)}...`)
  console.log(`  Negative controls       | tamper=[${pass1.tamperReasons}] | shift=${pass1.worldShiftEvictionSummary} | call_remap=${pass1.callRemapSummary}`)
  console.log(`  Budget & async guards   | budgets=[${pass1.budgetFailureStatuses}] | async=${pass1.asyncSmokeSummary}`)
  console.log(`  Hardening controls      | ${pass1.hardeningControlsSummary}`)
  console.log(
    `DISCLOSURE | k_continuous=0 | k_discrete=11 | assertions=${assertions} | dual_pass_bit_identical=true`,
  )
}

main().catch((error) => {
  console.error(error)
  process.exit(1)
})
