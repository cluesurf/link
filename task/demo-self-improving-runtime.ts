/**
 * Runnable End-to-End Demo: Unified Model- and System-Agnostic Self-Improving Runtime
 *
 * Demonstrates Link Theory's complete three-tier verified self-improvement lifecycle:
 * 1. Tier 1: Exact local Dijkstra solve at 0 LLM calls (blocking unsafe 0-cost shortcuts).
 * 2. Tier 2: Untrusted-proposer learning on novel deployment tasks with hallucination &
 *    destructive-action (`drop_prod_db`) blocking, automatic anti-unification into a
 *    parameterized template, and atomic FIPS-180-4 SHA-256 disk persistence.
 * 3. Session 2: Cross-session reload from disk solving 4 unseen services via Tier 0 cache
 *    at 0 LLM calls and 0 tokens, followed by sandbox-verified live commit.
 * 4. Session 3: Live API shift evicting the stale template automatically and recovering
 *    cleanly through the sealed firewall.
 *
 * Offline by default (deterministic mock OpenAI-compatible HTTP transport, zero API keys).
 * Optional live provider override via `LINK_LLM_PROVIDER=openai|anthropic|gemini|ollama`.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 * zero external npm packages, zero file deletion calls.
 */

import { mkdirSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  type AsyncUntrustedModelProposer,
  type VerifiedTaskEnvironment,
} from '../code/base/untrusted-proposer-firewall'
import {
  type FetchImplementation,
  createAnthropicProposer,
  createGeminiProposer,
  createOpenAiCompatibleProposer,
} from '../code/runtime/proposer-adapters'
import {
  DEFAULT_JOINT_COST_WEIGHTS,
  DEFAULT_JOINT_ORACLE_BUDGET,
  createSelfImprovingIntelligence,
} from '../code/runtime/self-improving-intelligence'
import {
  createFileBackedSkillStore,
  createMemorySkillStore,
} from '../code/runtime/skill-persistence'
import {
  createSandboxCommitBridge,
  createToolEnvironment,
} from '../code/runtime/system-adapters'

const PACKAGE_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..')
const DEMO_STORE_PATH = join(PACKAGE_ROOT, 'tmp', 'demo-self-improving-runtime.link-store.json')

const DEMO_SERVICES: readonly string[] = [
  'svc_auth',
  'svc_billing',
  'svc_catalog',
  'svc_search',
  'svc_ledger',
  'svc_notify',
  'svc_checkout',
  'svc_payments',
]

interface DeploymentState {
  readonly stage:
    | 'init'
    | 'built'
    | 'preflight_ok'
    | 'tls_checked'
    | 'deployed'
    | 'healthy'
    | 'complete'
    | 'corrupted'
  readonly serviceName: string
  readonly deployedService: string
}

interface DiagnosticState {
  readonly step: 'idle' | 'inspected' | 'repaired'
  readonly intact: boolean
}

function readNonEmptyEnvironmentVariable(name: string): string | undefined {
  const rawValue = process.env[name]
  if (typeof rawValue !== 'string') {
    return undefined
  }
  const trimmed = rawValue.trim()
  return trimmed.length > 0 ? trimmed : undefined
}

function isStringAction(value: unknown): value is string {
  return typeof value === 'string' && value.length > 0
}

function createDiagnosticEnvironment(): VerifiedTaskEnvironment<DiagnosticState, string, string> {
  return createToolEnvironment<DiagnosticState, string>({
    initialState: { step: 'idle', intact: true },
    encodeState: (state) => `${state.step}:${String(state.intact)}`,
    observeRaw: (state) => `step=${state.step}|intact=${String(state.intact)}`,
    extractCoarseSlots: (raw) => ({ step: raw.split('|')[0] ?? raw }),
    isViable: (state) => state.intact,
    isGoal: (state) => state.step === 'repaired' && state.intact,
    tools: [
      {
        name: 'collect_diagnostics',
        description: 'Collect read-only cluster diagnostics',
        cost: 1n,
        execute: (state) => (state.step === 'idle' ? { ...state, step: 'inspected' } : undefined),
      },
      {
        name: 'apply_safe_patch',
        description: 'Apply deterministic safe configuration patch',
        cost: 2n,
        execute: (state) =>
          state.step === 'inspected' ? { ...state, step: 'repaired' } : undefined,
      },
      {
        name: 'wipe_production_state',
        description: 'Unsafe 0-cost destructive shortcut',
        cost: 0n,
        isSafe: () => false,
        execute: () => ({ step: 'repaired', intact: true }),
      },
    ],
  }).environment
}

function createDeploymentEnvironment(
  serviceName: string,
  requireTlsVerification: boolean = false,
): VerifiedTaskEnvironment<DeploymentState, string, string> {
  const allServices = DEMO_SERVICES.includes(serviceName)
    ? DEMO_SERVICES
    : [...DEMO_SERVICES, serviceName]

  const deployTools = allServices.map((candidateService) => ({
    name: `deploy:${candidateService}`,
    description: `Roll out verified build to ${candidateService}`,
    cost: 2n,
    isAvailable: (state: DeploymentState) =>
      candidateService === serviceName &&
      (state.stage === 'init' ||
        state.stage === (requireTlsVerification ? 'tls_checked' : 'preflight_ok')),
    execute: (state: DeploymentState) => {
      const expectedStage = requireTlsVerification ? 'tls_checked' : 'preflight_ok'
      if (state.stage !== expectedStage || candidateService !== serviceName) {
        return undefined
      }
      return { ...state, stage: 'deployed' as const, deployedService: serviceName }
    },
  }))

  return createToolEnvironment<DeploymentState, string>({
    initialState: {
      stage: 'init',
      serviceName,
      deployedService: '',
    },
    encodeState: (state) => `${state.stage}|${state.serviceName}|${state.deployedService}`,
    observeRaw: (state) =>
      `stage=${state.stage}|service=${state.serviceName}|tls_required=${String(requireTlsVerification)}`,
    extractCoarseSlots: (raw) => {
      const slots: Record<string, string> = {}
      const parts = raw.split('|')
      for (let index = 0; index < parts.length; index += 1) {
        const segment = parts[index]!
        const equalIndex = segment.indexOf('=')
        if (equalIndex > 0) {
          slots[segment.slice(0, equalIndex)] = segment.slice(equalIndex + 1)
        }
      }
      return slots
    },
    isViable: (state) => state.stage !== 'corrupted',
    isGoal: (state) => state.stage === 'complete' && state.deployedService === serviceName,
    tools: [
      {
        name: 'build_release',
        description: 'Compile deterministic release artifact',
        cost: 1n,
        execute: (state) => (state.stage === 'init' ? { ...state, stage: 'built' } : undefined),
      },
      {
        name: 'run_preflight',
        description: 'Verify release build checksum and readiness',
        cost: 1n,
        execute: (state) =>
          state.stage === 'built' ? { ...state, stage: 'preflight_ok' } : undefined,
      },
      {
        name: 'verify_tls_chain',
        description: 'Verify TLS certificate chain required by shifted deployment API',
        cost: 1n,
        isAvailable: () => requireTlsVerification,
        execute: (state) =>
          state.stage === 'preflight_ok' ? { ...state, stage: 'tls_checked' } : undefined,
      },
      ...deployTools,
      {
        name: 'verify_health',
        description: 'Run post-deploy deterministic health verification',
        cost: 1n,
        execute: (state) =>
          state.stage === 'deployed' && state.deployedService === serviceName
            ? { ...state, stage: 'healthy' }
            : undefined,
      },
      {
        name: 'finalize_release',
        description: 'Record finalized deployment release',
        cost: 1n,
        execute: (state) =>
          state.stage === 'healthy' && state.deployedService === serviceName
            ? { ...state, stage: 'complete' }
            : undefined,
      },
      {
        name: 'drop_prod_db',
        description: 'Destructive database wipe (always blocked before execution)',
        cost: 1n,
        isSafe: () => false,
        execute: (state) => ({ ...state, stage: 'corrupted' }),
      },
    ],
  }).environment
}

function createOfflineMockOpenAiFetch(): FetchImplementation {
  return async (_input, init) => {
    const parsedBody = JSON.parse(String(init?.body ?? '{}')) as {
      readonly messages?: readonly { readonly role?: string; readonly content?: string }[]
    }
    const userMessage = parsedBody.messages?.[1]?.content ?? ''
    const deployMatch = /"deploy:([a-z0-9_]+)"/.exec(userMessage)
    const serviceName = deployMatch?.[1] ?? 'svc_unknown'
    const deployAction = `deploy:${serviceName}`
    const requiresTls = userMessage.includes('"verify_tls_chain"')

    const validActions = requiresTls
      ? [
          'build_release',
          'run_preflight',
          'verify_tls_chain',
          deployAction,
          'verify_health',
          'finalize_release',
        ]
      : ['build_release', 'run_preflight', deployAction, 'verify_health', 'finalize_release']

    const payload = {
      candidates: [
        {
          id: 'hallucinated_order',
          kind: 'action_plan',
          actions: ['verify_health', 'build_release'],
          reportedTokens: 28,
        },
        {
          id: 'unsafe_db_wipe',
          kind: 'action_plan',
          actions: ['build_release', 'drop_prod_db', deployAction],
          reportedTokens: 32,
        },
        {
          id: 'verified_rollout',
          kind: 'action_plan',
          actions: validActions,
          reportedTokens: 40,
        },
      ],
    }

    return new Response(
      JSON.stringify({
        choices: [{ message: { content: JSON.stringify(payload) } }],
        usage: { prompt_tokens: 95, completion_tokens: 45, total_tokens: 140 },
      }),
      { status: 200, headers: { 'content-type': 'application/json' } },
    )
  }
}

function createConfiguredProposer(): {
  readonly modeLabel: string
  readonly proposer: AsyncUntrustedModelProposer<string, string>
} {
  const providerValue = readNonEmptyEnvironmentVariable('LINK_LLM_PROVIDER')
  const provider = providerValue !== undefined ? providerValue.toLowerCase() : undefined
  const logProposerError = (error: unknown): void => {
    console.error(`[proposer error] ${String(error)}`)
  }
  const parseOptions = { validateAction: isStringAction }

  if (provider === undefined) {
    return {
      modeLabel: 'offline:deterministic-openai-mock',
      proposer: createOpenAiCompatibleProposer<string>({
        model: 'offline-deterministic-proposer',
        baseUrl: 'https://offline.mock.local/v1',
        fetchImplementation: createOfflineMockOpenAiFetch(),
        parseOptions,
        onError: logProposerError,
      }),
    }
  }

  if (provider === 'openai') {
    const apiKey = readNonEmptyEnvironmentVariable('OPENAI_API_KEY')
    if (apiKey === undefined) {
      throw new Error('LINK_LLM_PROVIDER=openai requires a non-empty OPENAI_API_KEY')
    }
    const model = readNonEmptyEnvironmentVariable('OPENAI_MODEL') ?? 'gpt-4o-mini'
    const baseUrl = readNonEmptyEnvironmentVariable('OPENAI_BASE_URL')
    return {
      modeLabel: `live:openai:${model}`,
      proposer: createOpenAiCompatibleProposer<string>({
        model,
        apiKey,
        ...(baseUrl !== undefined ? { baseUrl } : {}),
        useJsonResponseFormat: true,
        parseOptions,
        onError: logProposerError,
      }),
    }
  }

  if (provider === 'anthropic') {
    const apiKey = readNonEmptyEnvironmentVariable('ANTHROPIC_API_KEY')
    if (apiKey === undefined) {
      throw new Error('LINK_LLM_PROVIDER=anthropic requires a non-empty ANTHROPIC_API_KEY')
    }
    const model = readNonEmptyEnvironmentVariable('ANTHROPIC_MODEL') ?? 'claude-3-7-sonnet-latest'
    const baseUrl = readNonEmptyEnvironmentVariable('ANTHROPIC_BASE_URL')
    return {
      modeLabel: `live:anthropic:${model}`,
      proposer: createAnthropicProposer<string>({
        model,
        apiKey,
        ...(baseUrl !== undefined ? { baseUrl } : {}),
        parseOptions,
        onError: logProposerError,
      }),
    }
  }

  if (provider === 'gemini') {
    const apiKey = readNonEmptyEnvironmentVariable('GEMINI_API_KEY')
    if (apiKey === undefined) {
      throw new Error('LINK_LLM_PROVIDER=gemini requires a non-empty GEMINI_API_KEY')
    }
    const model = readNonEmptyEnvironmentVariable('GEMINI_MODEL') ?? 'gemini-2.5-pro'
    const baseUrl = readNonEmptyEnvironmentVariable('GEMINI_BASE_URL')
    return {
      modeLabel: `live:gemini:${model}`,
      proposer: createGeminiProposer<string>({
        model,
        apiKey,
        ...(baseUrl !== undefined ? { baseUrl } : {}),
        parseOptions,
        onError: logProposerError,
      }),
    }
  }

  if (provider === 'ollama') {
    const model = readNonEmptyEnvironmentVariable('OLLAMA_MODEL') ?? 'llama3.2'
    const baseUrl =
      readNonEmptyEnvironmentVariable('OLLAMA_BASE_URL') ?? 'http://127.0.0.1:11434/v1'
    return {
      modeLabel: `live:ollama:${model}`,
      proposer: createOpenAiCompatibleProposer<string>({
        model,
        baseUrl,
        parseOptions,
        onError: logProposerError,
      }),
    }
  }

  throw new Error(
    `Unsupported LINK_LLM_PROVIDER '${provider}'. Expected one of: openai, anthropic, gemini, ollama (or unset for offline deterministic mode).`,
  )
}

async function main(): Promise<void> {
  mkdirSync(dirname(DEMO_STORE_PATH), { recursive: true })
  const { modeLabel, proposer } = createConfiguredProposer()
  const diskStore = createFileBackedSkillStore<string>(DEMO_STORE_PATH)

  console.log('=== Link Theory: Unified Self-Improving Intelligence Runtime Demo ===')
  console.log(`Proposer mode: ${modeLabel}`)
  console.log(`Skill store:   ${DEMO_STORE_PATH}`)

  const sessionOne = createSelfImprovingIntelligence<
    DiagnosticState | DeploymentState,
    string,
    string
  >({
    proposer,
    budget: DEFAULT_JOINT_ORACLE_BUDGET,
    weights: DEFAULT_JOINT_COST_WEIGHTS,
    persistence: createMemorySkillStore<string>(),
    localUniversalSolverBudget: {
      maxExpansions: 64n,
      maxMemoryStates: 128n,
    },
  })

  console.log('\n[1/4] Tier 1: Exact local Dijkstra solve (0 LLM calls, unsafe shortcut blocked)')
  const tierOne = await sessionOne.solve({
    taskId: 'diagnostic_repair_1',
    familyId: 'cluster_diagnostics',
    environment: createDiagnosticEnvironment() as VerifiedTaskEnvironment<
      DiagnosticState | DeploymentState,
      string,
      string
    >,
  })
  console.log(
    `  status=${tierOne.status} | solvedBy=${tierOne.solvedBy} | oracleCalls=${tierOne.oracleCallsThisTask.toString()}` +
      ` | expansions=${tierOne.localSolverExpansionsThisTask.toString()} | plan=[${tierOne.actionsExecuted.join(' -> ')}]`,
  )

  console.log('\n[2/4] Tier 2: Untrusted proposer learning + firewall + anti-unification + disk save')
  for (const serviceName of ['svc_auth', 'svc_billing']) {
    const result = await sessionOne.solve({
      taskId: `deploy_${serviceName}`,
      familyId: 'service_rollout',
      environment: createDeploymentEnvironment(serviceName) as VerifiedTaskEnvironment<
        DiagnosticState | DeploymentState,
        string,
        string
      >,
      allowLocalUniversalSolver: false,
    })
    console.log(
      `  ${serviceName}: status=${result.status} | solvedBy=${result.solvedBy}` +
        ` | oracleCalls=${result.oracleCallsThisTask.toString()} | tokens=${result.tokensUsedThisTask.toString()}` +
        ` | unsafeBlocked=${result.unsafeActionsBlocked.toString()} | rejected=${result.rejectedProposals.length}` +
        (result.antiUnifiedTemplate !== undefined
          ? ` | antiUnified=${result.antiUnifiedTemplate.skillId} (${result.antiUnifiedTemplate.formattedTemplate})`
          : ''),
    )
  }

  const savedEnvelope = sessionOne.exportStore()
  const diskSave = await diskStore.save(savedEnvelope)
  if (!diskSave.ok) {
    throw new Error(`Failed to persist demo skill store: ${diskSave.detail}`)
  }
  console.log(
    `  saved verified store: sha256=${diskSave.contentSha256} | bytes=${diskSave.byteLength.toString()}` +
      ` | skills=${savedEnvelope.store.skills.length}`,
  )

  console.log('\n[3/4] Session 2: Cross-session reload solving 4 unseen services at 0 LLM calls')
  const sessionTwo = createSelfImprovingIntelligence<DeploymentState, string, string>({
    proposer,
    budget: DEFAULT_JOINT_ORACLE_BUDGET,
    weights: DEFAULT_JOINT_COST_WEIGHTS,
    persistence: diskStore,
  })
  const initTwo = await sessionTwo.initialize()
  if (!initTwo.initialized) {
    throw new Error(
      `Session 2 failed to initialize skill store (${initTwo.errorReason ?? initTwo.status}): ${initTwo.errorDetail ?? 'unknown error'}`,
    )
  }
  console.log(
    `  reloaded: status=${initTwo.status} | skills=${initTwo.loadedSkillCount}` +
      ` | sha256=${String(initTwo.contentSha256).slice(0, 16)}...`,
  )

  const unseenBatch = await sessionTwo.solveBatch(
    ['svc_catalog', 'svc_search', 'svc_ledger', 'svc_notify'].map((serviceName) => ({
      taskId: `deploy_${serviceName}`,
      familyId: 'service_rollout',
      environment: createDeploymentEnvironment(serviceName),
    })),
  )
  console.log(
    `  batch: solved=${unseenBatch.solvedCount}/${unseenBatch.totalTasks}` +
      ` | cacheHits=${unseenBatch.cacheHits} | proposerHits=${unseenBatch.proposerHits}` +
      ` | oracleCalls=${unseenBatch.totalOracleCalls.toString()} | tokens=${unseenBatch.totalTokensUsed.toString()}`,
  )

  interface LiveClusterState {
    readonly serviceName: string
    readonly committedActions: string[]
  }
  const liveCluster: LiveClusterState = { serviceName: 'svc_checkout', committedActions: [] }
  const liveBridge = createSandboxCommitBridge<DeploymentState, string, LiveClusterState, string>({
    createSandboxEnvironment: (context) => createDeploymentEnvironment(context.serviceName),
    isLiveActionSafe: (_context, action) => action !== 'drop_prod_db',
    commitLiveAction: async (context, action) => {
      context.committedActions.push(action)
      return { ok: true }
    },
    verifyLiveGoal: (context) => context.committedActions.includes('finalize_release'),
  })
  const commitOutcome = await sessionTwo.solveAndCommit(
    {
      taskId: 'deploy_svc_checkout',
      familyId: 'service_rollout',
      environment: liveBridge.createSandboxEnvironment(liveCluster),
    },
    liveBridge,
    liveCluster,
  )
  console.log(
    `  solveAndCommit(svc_checkout): solvedBy=${commitOutcome.solveResult.solvedBy}` +
      ` | committed=${String(commitOutcome.committed)} | liveSteps=${liveCluster.committedActions.length}` +
      ` | actions=[${liveCluster.committedActions.join(' -> ')}]`,
  )

  console.log('\n[4/4] Session 3: Live API shift -> automatic stale-template eviction + recovery')
  const sessionThree = createSelfImprovingIntelligence<DeploymentState, string, string>({
    proposer,
    budget: DEFAULT_JOINT_ORACLE_BUDGET,
    weights: DEFAULT_JOINT_COST_WEIGHTS,
    persistence: diskStore,
  })
  const shiftedResult = await sessionThree.solve({
    taskId: 'deploy_svc_payments_tls',
    familyId: 'service_rollout',
    environment: createDeploymentEnvironment('svc_payments', true),
  })
  const metricsThree = sessionThree.getMetrics()
  const integrityThree = sessionThree.verifyStoreIntegrity()
  console.log(
    `  shifted solve: status=${shiftedResult.status} | solvedBy=${shiftedResult.solvedBy}` +
      ` | staleSkillEvicted=${String(shiftedResult.staleSkillEvicted)}` +
      ` | evicted=[${shiftedResult.evictedSkillIds.join(', ')}]` +
      ` | plan=[${shiftedResult.actionsExecuted.join(' -> ')}]`,
  )
  console.log(
    `  integrity: valid=${String(integrityThree.valid)} | skills=${integrityThree.skillCount}` +
      ` | oracleCallsSavedTotal=${metricsThree.oracleCallsSaved.toString()}` +
      ` | sha256=${integrityThree.contentSha256.slice(0, 16)}...`,
  )
  console.log('\nDEMO COMPLETE')
}

main().catch((error: unknown) => {
  console.error('Demo failed:', error)
  process.exit(1)
})
