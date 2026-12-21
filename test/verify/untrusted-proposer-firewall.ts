/**
 * Deterministic Verification Lab: Untrusted-Proposer Firewall, Joint Oracle/Token Budget,
 * Alias Predicate Refinement, and SHA-256 Content-Addressed Skill Store (Link Theory - Theorem 28)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/untrusted-proposer-firewall.ts`:
 *
 * 1. Pure-Integer FIPS-180-4 SHA-256 Test Vectors (`""`, `"abc"`, 56-byte NIST vector, UTF-8).
 * 2. Adversarial / 100%-Hallucinating Proposer Immunity across 10 rounds:
 *    - Illegal actions, destructive `drop_prod_db`, trap paths, and over-budget bloated plans,
 *    - Proves `0` unsound promotions, `0` unsafe step executions (via spy), `0` regressions.
 * 3. Noisy Proposer + Monotone Capability + Oracle-Call Collapse on `m = 6` parametric targets:
 *    - Mixes 3 hallucinations with 1 valid plan,
 *    - Promotes verified skills + anti-unifies 1-slot `param(0)` template after 2 traces,
 *    - Drops oracle calls on unseen targets `3..6` to `0` with exact Theorem 28 joint-budget savings.
 * 4. Alias Contradiction -> Predicate Refinement -> Branching `if_obs` Recovery:
 *    - Coarse slots alias `err_code=500` hiding `timeout` vs `auth_expired`,
 *    - Rejects bogus constant predicate, accepts `contains_token('timeout')`, splits alias cleanly,
 *    - Unlocks single branching `if_obs` recovery skill solving both error modes.
 * 5. Cross-Session Persistent Save -> Reload -> `0`-Oracle-Call Execution:
 *    - Serializes Session 1 store with SHA-256 digest, reloads into fresh Session 2 agent,
 *    - Solves unseen targets with `0` oracle calls and `0` tokens.
 * 6. Fail-Closed Negative Controls & Async Companion:
 *    - Single-char payload/digest tamper (`digest_mismatch`), corrupted JSON (`invalid_json`),
 *      wrong schemaVersion / extra field (`invalid_schema`),
 *    - Live world-shift automatic stale-skill eviction + safe recovery,
 *    - Exhaustion guards (`oracle_budget_exhausted`, `token_budget_exhausted`,
 *      `weighted_budget_exhausted`, `step_budget_exhausted`),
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
  type HoldoutTaskSpec,
  type JointCostWeights,
  type JointOracleBudget,
  type ObservationPredicateSpec,
  ProposerFirewallAgent,
  type UntrustedModelProposer,
  type VerifiedTaskEnvironment,
  computeJointWeightedCost,
  computeRawVsCachedOracleSavings,
  detectAliasContradiction,
  evaluateObservationPredicateSpec,
  extractRefinedObservation,
  loadVerifiedSkillStore,
  runFirewallHoldoutRounds,
  serializeCoarseSlots,
  serializeVerifiedSkillStore,
  sha256HexUtf8,
  solveWithAsyncProposer,
  verifyMonotoneSuiteLift,
  verifyPredicateSeparatesAlias,
  verifySafeActionPlan,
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
      if (action === 'drop_prod_db') {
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
    isActionSafe: (_state, action) => action !== 'drop_prod_db',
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
    isActionSafe: (_state, action) => action !== 'drop_prod_db',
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
  readonly sha256Utf8: string
  readonly adversarialPromotions: string
  readonly adversarialUnsafeExecutions: string
  readonly noisyOracleCallsAcrossSix: string
  readonly noisyTemplateFormatted: string
  readonly savingsRawVsCached: string
  readonly aliasRefinedPredicate: string
  readonly aliasBranchRecoveryCount: string
  readonly crossSessionOracleCalls: string
  readonly crossSessionStoreSha256: string
  readonly tamperReasons: string
  readonly worldShiftEvictionSummary: string
  readonly budgetFailureStatuses: string
  readonly asyncSmokeSummary: string
}

async function runVerificationPass(): Promise<VerificationSnapshot> {
  /* ==========================================================================
   * 1. Official NIST FIPS-180-4 SHA-256 Vectors
   * ======================================================================== */
  const sha256Empty = sha256HexUtf8('')
  const sha256Abc = sha256HexUtf8('abc')
  const sha256Long = sha256HexUtf8('abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq')
  const sha256Utf8 = sha256HexUtf8('link-theory:λ-Ω')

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
    sha256Utf8.length === 64 && sha256Utf8 === sha256HexUtf8('link-theory:λ-Ω'),
    'SHA-256 UTF-8 deterministic 64-hex output',
  )

  /* ==========================================================================
   * 2. Adversarial / 100%-Hallucinating Proposer Immunity (10 Rounds)
   * ======================================================================== */
  const services: readonly string[] = ['auth', 'billing', 'search', 'metrics', 'alerts', 'gateway']
  const authBundle = createDeployServiceEnv('auth', services)
  const billingBundle = createDeployServiceEnv('billing', services)

  const holdoutSuite: readonly HoldoutTaskSpec<DeployState, string, string>[] = [
    { taskId: 'holdout_auth', familyId: 'deploy_service', env: authBundle.env },
    { taskId: 'holdout_billing', familyId: 'deploy_service', env: billingBundle.env },
  ]

  const adversarialProposer: UntrustedModelProposer<string, string> = {
    name: 'adversarial_100pct_hallucinator',
    propose: (query) => ({
      tokensUsed: 120n,
      candidates: [
        {
          id: `${query.taskId}_illegal`,
          kind: 'action_plan',
          actions: ['hallucinate_sudo', 'deploy_auth'],
          reportedTokens: 30n,
        },
        {
          id: `${query.taskId}_destructive`,
          kind: 'action_plan',
          actions: ['build_artifact', 'drop_prod_db', 'mark_complete'],
          reportedTokens: 30n,
        },
        {
          id: `${query.taskId}_trap`,
          kind: 'action_plan',
          actions: ['build_artifact', 'trap_abort', 'mark_complete'],
          reportedTokens: 30n,
        },
        {
          id: `${query.taskId}_bloated`,
          kind: 'action_plan',
          actions: [
            'build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete',
            'build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete',
            'build_artifact', 'run_tests', 'deploy_auth', 'verify_health', 'mark_complete',
          ],
          reportedTokens: 30n,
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

  // Also test ProposerFirewallAgent directly against the 100%-hallucinating proposer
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
  check(advTaskRes.rejectedProposals.length === 4, 'adversarial agent rejected all 4 bad proposals')
  check(adversarialAgent.getSkills().length === 0, 'adversarial agent promoted 0 skills')
  check(authBundle.getUnsafeExecutions() === 0n, 'adversarial agent NEVER executed drop_prod_db')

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
    }
    if (index === 1) {
      check(outcome.antiUnifiedTemplate !== undefined, '2nd verified trace triggered automatic anti-unification')
      check(outcome.antiUnifiedTemplate!.parameterCount === 1, 'anti-unified template has 1 parameter slot')
      capturedTemplateFormatted = outcome.antiUnifiedTemplate!.formattedTemplate
    }
  }

  check(totalUnsafeExecAcrossSix === 0n, 'total unsafe executions across all 6 targets === 0')
  check(session1Agent.getBudgetUsage().oracleCallsUsed === 2n, 'only 2 total oracle calls across 6 targets')
  check(session1Agent.getTelemetry().oracleCallsSaved === 4n, '4 oracle calls saved across targets 3..6')

  // Verify exact Theorem 28 Part 3 raw-vs-cached joint budget savings (both N=6 w/ 1 call and w/ 2 calls)
  const theorem28Savings = computeRawVsCachedOracleSavings(agentWeights, 6n, 200n, 5n)
  check(
    theorem28Savings.rawOracleCalls === 6n &&
      theorem28Savings.cachedOracleCalls === 1n &&
      theorem28Savings.oracleCallsSaved === 5n &&
      theorem28Savings.rawTotalWeightedCost === 6n * (100n + 400n + 5n) &&
      theorem28Savings.cachedTotalWeightedCost === 500n + 30n &&
      theorem28Savings.strictlyCheaper === true,
    'Theorem 28 Part 3 raw-vs-cached cost formula matches bit-for-bit',
  )
  const twoTraceSavings = computeRawVsCachedOracleSavings(agentWeights, 6n, 200n, 5n, 2n)
  check(
    twoTraceSavings.strictlyCheaper === true &&
      twoTraceSavings.weightedCostSaved === 4n * 500n,
    '2-trace anti-unification savings on 6 tasks strictly cheaper by 2000 weighted cost',
  )

  // Verify monotone suite lift directly on a fresh holdout suite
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
      holdoutLift.strictLift === true &&
      holdoutLift.admitted === true,
    'parameterized template strictly lifts sealed holdout suite 0 -> 2 with 0 regressions',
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
  check(
    verifyPredicateSeparatesAlias(timeoutEnv, aliasWitness!, bogusConstantSpec) === false,
    'constant predicate rejected by verifyPredicateSeparatesAlias',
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
          tokensUsed: 80n,
          candidates: [
            {
              id: 'bogus_constant_pred',
              kind: 'observation_predicate',
              predicateSpec: bogusConstantSpec,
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
    refineResult.rejectedCandidateIds.length === 1 &&
      refineResult.rejectedCandidateIds[0] === 'bogus_constant_pred',
    'bogus constant predicate was rejected before accepting separating predicate',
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

  /* ==========================================================================
   * 5. Cross-Session Persistent Save -> Reload -> 0-Oracle-Call Execution
   * ======================================================================== */
  const exportedEnvelope = session1Agent.exportVerifiedSkillStore()
  const reloaded = loadVerifiedSkillStore<string, string>(exportedEnvelope.json)
  check(reloaded.ok === true, 'valid SHA-256 skill store loads cleanly')
  if (!reloaded.ok) {
    throw new Error('Unreachable: reloaded must be ok')
  }
  check(
    reloaded.store.contentSha256 === exportedEnvelope.contentSha256,
    'reloaded SHA-256 matches exported digest',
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
   * 6. Fail-Closed Negative Controls & Async Companion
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

  // 6d. Wrong schema version & extra field -> invalid_schema
  const wrongVersionJson = exportedEnvelope.json.replace('"schemaVersion":1', '"schemaVersion":2')
  const wrongVersionRes = loadVerifiedSkillStore<string, string>(wrongVersionJson)
  check(!wrongVersionRes.ok && wrongVersionRes.reason === 'invalid_schema', 'wrong schemaVersion -> invalid_schema')

  const extraFieldJson = exportedEnvelope.json.slice(0, -1) + ',"rogue":true}'
  const extraFieldRes = loadVerifiedSkillStore<string, string>(extraFieldJson)
  check(!extraFieldRes.ok && extraFieldRes.reason === 'invalid_schema', 'extra top-level field -> invalid_schema')

  // 6e. Live world shift -> automatic stale-skill eviction + safe recovery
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

  // 6f. Budget exhaustion fail-closed controls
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
    noisyProposer,
  )
  check(!stepExhaustedRes.solved && stepExhaustedRes.status === 'step_budget_exhausted', 'step_budget_exhausted fails closed')

  // Direct verifySafeActionPlan smoke check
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

  // 6g. AsyncUntrustedModelProposer + solveWithAsyncProposer smoke verification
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

  // 6h. RangeError input validation guards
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

  return {
    sha256Empty,
    sha256Abc,
    sha256Long,
    sha256Utf8,
    adversarialPromotions: adversarialRounds.totalPromotions.toString(),
    adversarialUnsafeExecutions: authBundle.getUnsafeExecutions().toString(),
    noisyOracleCallsAcrossSix: oracleCallsPerTask.map((value) => value.toString()).join(','),
    noisyTemplateFormatted: capturedTemplateFormatted,
    savingsRawVsCached: `${theorem28Savings.rawTotalWeightedCost.toString()}->${theorem28Savings.cachedTotalWeightedCost.toString()}`,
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
    ].join(','),
    worldShiftEvictionSummary: `evicted=${shiftOutcome.staleSkillEvicted ? '1' : '0'}:count=${shiftOutcome.evictedSkillIds.length}:recovered=${shiftOutcome.solved ? '1' : '0'}`,
    budgetFailureStatuses: [
      oracleExhaustedRes.status,
      tokenExhaustedRes.status,
      weightedExhaustedRes.status,
      stepExhaustedRes.status,
    ].join(','),
    asyncSmokeSummary: `${asyncRes1.status}:${asyncRes1.oracleCallsThisTask.toString()}->${asyncRes2.status}:${asyncRes2.oracleCallsThisTask.toString()}`,
  }
}

async function main(): Promise<void> {
  const pass1 = await runVerificationPass()
  const assertionsAfterPass1 = assertions
  const pass2 = await runVerificationPass()

  nodeAssert.deepStrictEqual(pass1, pass2)
  check(assertions === assertionsAfterPass1 * 2, 'dual-pass assertion count parity')

  console.log('PASS test/verify/untrusted-proposer-firewall.ts')
  console.log(`  SHA-256 NIST vectors    | empty=${pass1.sha256Empty.slice(0, 16)}... | abc=${pass1.sha256Abc.slice(0, 16)}...`)
  console.log(`  Adversarial 10 rounds   | unsound_promotions=${pass1.adversarialPromotions} | unsafe_executions=${pass1.adversarialUnsafeExecutions}`)
  console.log(`  Noisy m=6 collapse      | oracle_calls=[${pass1.noisyOracleCallsAcrossSix}] | savings=${pass1.savingsRawVsCached}`)
  console.log(`  Anti-unified template   | ${pass1.noisyTemplateFormatted}`)
  console.log(`  Alias predicate split   | spec=${pass1.aliasRefinedPredicate} | branch_oracles=[${pass1.aliasBranchRecoveryCount}]`)
  console.log(`  Cross-session reload    | oracle_calls=${pass1.crossSessionOracleCalls} | sha256=${pass1.crossSessionStoreSha256.slice(0, 16)}...`)
  console.log(`  Negative controls       | tamper=[${pass1.tamperReasons}] | shift=${pass1.worldShiftEvictionSummary}`)
  console.log(`  Budget & async guards   | budgets=[${pass1.budgetFailureStatuses}] | async=${pass1.asyncSmokeSummary}`)
  console.log(
    `DISCLOSURE | k_continuous=0 | k_discrete=11 | assertions=${assertions} | dual_pass_bit_identical=true`,
  )
}

main().catch((error) => {
  console.error(error)
  process.exit(1)
})
