/**
 * Deterministic Verification Suite: Unified Self-Improving Intelligence Runtime,
 * Proposer Adapters, SHA-256 Persistence, and System Adapters (Link Theory)
 *
 * Pure-discrete, 100% deterministic, dual-pass bit-identical verification covering:
 * 1. All model-agnostic proposer adapters (`createFunctionProposer`, `formatProposerPrompt`,
 *    `parseProposerResponseText`, `createTextCompletionProposer`,
 *    `createOpenAiCompatibleProposer`, `createAnthropicProposer`, `createGeminiProposer`,
 *    `createFallbackProposerChain`) with mock HTTP transports and fail-closed controls.
 * 2. Verified persistence (`createMemorySkillStore`, `createFileBackedSkillStore`, atomic
 *    staging save/load, missing-file clean boot, single-byte tamper rejection, corrupt
 *    envelope save refusal).
 * 3. System adapters (`createToolEnvironment`, `createMcpToolEnvironment`,
 *    `createSandboxCommitBridge`, `resolveConfinedWorkspacePath`,
 *    `createWorkspaceCommandEnvironment` sandbox + hardened real `node` execution).
 * 4. End-to-end 3-tier `SelfImprovingIntelligence` lifecycle:
 *    - Tier 1 exact local Dijkstra solve at `0` LLM calls,
 *    - Tier 2 untrusted-proposer learning with hallucination & destructive-action blocking,
 *      automatic anti-unification, and atomic SHA-256 disk save,
 *    - Cross-session reload solving 4 unseen targets via Tier 0 cache (`0` calls, `0` tokens),
 *    - Fail-closed tamper rejection on startup (`persistence_load_failed`, `0` proposer calls),
 *    - Async `refineAlias()` learning a verified predicate separating aliased observations,
 *    - Live API shift automatic stale-template eviction + recovery,
 *    - `solveAndCommit()` sandbox verification before live commit,
 *    - Dual-pass bit-identical replay (`assert.deepStrictEqual`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 * zero external npm packages, zero file deletion calls.
 */

import * as nodeAssert from 'node:assert/strict'
import { lstatSync, mkdirSync, readFileSync, symlinkSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  type AliasContradictionWitness,
  type AsyncUntrustedModelProposer,
  type HoldoutTaskSpec,
  type JointCostWeights,
  type JointOracleBudget,
  type ProposerQuery,
  type ProposerResponse,
  type VerifiedTaskEnvironment,
  extractRefinedObservation,
  serializeVerifiedSkillStore,
} from '../../code/base/untrusted-proposer-firewall'
import {
  type FetchImplementation,
  createAnthropicProposer,
  createFallbackProposerChain,
  createFunctionProposer,
  createGeminiProposer,
  createOpenAiCompatibleProposer,
  createTextCompletionProposer,
  formatProposerPrompt,
  parseProposerResponseText,
} from '../../code/runtime/proposer-adapters'
import {
  DEFAULT_JOINT_COST_WEIGHTS,
  DEFAULT_JOINT_ORACLE_BUDGET,
  createSelfImprovingIntelligence,
} from '../../code/runtime/self-improving-intelligence'
import {
  type SkillStorePersistence,
  createFileBackedSkillStore,
  createMemorySkillStore,
} from '../../code/runtime/skill-persistence'
import {
  type McpToolInvocation,
  createMcpToolEnvironment,
  createSandboxCommitBridge,
  createToolEnvironment,
  createWorkspaceCommandEnvironment,
  encodeMcpToolInvocation,
  isValidMcpToolInvocation,
  resolveConfinedWorkspacePath,
} from '../../code/runtime/system-adapters'

const PACKAGE_ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..', '..')
const TEMPORARY_DIRECTORY = join(PACKAGE_ROOT, 'tmp')

let assertionCount = 0

function check(condition: boolean, message: string): void {
  assertionCount += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function checkThrowsRangeError(operation: () => void, label: string): void {
  let caughtRangeError = false
  try {
    operation()
  } catch (error) {
    caughtRangeError = error instanceof RangeError
  }
  check(caughtRangeError, `${label} must throw RangeError`)
}

function makeMockJsonResponse(statusCode: number, bodyValue: unknown): Response {
  const bodyText = typeof bodyValue === 'string' ? bodyValue : JSON.stringify(bodyValue)
  return new Response(bodyText, {
    status: statusCode,
    headers: { 'content-type': 'application/json' },
  })
}

function readRequestHeader(
  headers:
    | Headers
    | Record<string, string>
    | readonly (readonly [string, string])[]
    | unknown,
  key: string,
): string | undefined {
  if (headers === undefined || headers === null) {
    return undefined
  }
  const normalizedTarget = key.toLowerCase()
  if (headers instanceof Headers) {
    return headers.get(key) ?? undefined
  }
  if (Array.isArray(headers)) {
    for (let index = 0; index < headers.length; index += 1) {
      const pair = headers[index] as readonly [string, string]
      if (pair[0].toLowerCase() === normalizedTarget) {
        return pair[1]
      }
    }
    return undefined
  }
  const record = headers as Record<string, string>
  const recordKeys = Object.keys(record)
  for (let index = 0; index < recordKeys.length; index += 1) {
    const candidateKey = recordKeys[index]!
    if (candidateKey.toLowerCase() === normalizedTarget) {
      return record[candidateKey]
    }
  }
  return undefined
}

/* ============================================================================
 * Domain Fixture Builders
 * ========================================================================== */

const KNOWN_TEST_SERVICES: readonly string[] = [
  'svc_unit',
  'svc_bridge',
  'svc_alpha',
  'svc_beta',
  'svc_gamma',
  'svc_delta',
  'svc_epsilon',
  'svc_zeta',
  'svc_theta',
  'svc_unreachable',
  'svc_alias',
  'svc_shifted',
  'svc_blocked',
]

interface ServiceDeployState {
  readonly stage:
    | 'init'
    | 'built'
    | 'checked'
    | 'tls_verified'
    | 'deployed'
    | 'smoke_ok'
    | 'complete'
    | 'corrupted'
  readonly targetService: string
  readonly deployedService: string
}

function createServiceDeploymentEnvironment(
  targetService: string,
  options: {
    readonly requireTlsCheck?: boolean
    readonly onUnsafeAttempt?: (action: string) => void
  } = {},
): VerifiedTaskEnvironment<ServiceDeployState, string, string> {
  const requireTlsCheck = options.requireTlsCheck === true
  const allServices = KNOWN_TEST_SERVICES.includes(targetService)
    ? KNOWN_TEST_SERVICES
    : [...KNOWN_TEST_SERVICES, targetService]

  const deployTools = allServices.map((serviceName) => ({
    name: `deploy:${serviceName}`,
    description: `Deploy release package to ${serviceName}`,
    cost: 2n,
    isAvailable: (state: ServiceDeployState) =>
      serviceName === targetService &&
      (state.stage === 'init' || state.stage === (requireTlsCheck ? 'tls_verified' : 'checked')),
    execute: (state: ServiceDeployState) => {
      const readyStage = requireTlsCheck ? 'tls_verified' : 'checked'
      if (state.stage !== readyStage || serviceName !== targetService) {
        return undefined
      }
      return { ...state, stage: 'deployed' as const, deployedService: targetService }
    },
  }))

  const bundle = createToolEnvironment<ServiceDeployState, string>({
    initialState: {
      stage: 'init',
      targetService,
      deployedService: '',
    },
    encodeState: (state) => `${state.stage}|${state.targetService}|${state.deployedService}`,
    observeRaw: (state) =>
      `stage=${state.stage}|target=${state.targetService}|deployed=${state.deployedService}|tls_required=${String(requireTlsCheck)}`,
    extractCoarseSlots: (rawObservation) => {
      const slots: Record<string, string> = {}
      const parts = rawObservation.split('|')
      for (let index = 0; index < parts.length; index += 1) {
        const segment = parts[index]!
        const separatorIndex = segment.indexOf('=')
        if (separatorIndex > 0) {
          slots[segment.slice(0, separatorIndex)] = segment.slice(separatorIndex + 1)
        }
      }
      return slots
    },
    isViable: (state) => state.stage !== 'corrupted',
    isGoal: (state) => state.stage === 'complete' && state.deployedService === targetService,
    tools: [
      {
        name: 'build_artifact',
        description: 'Compile deterministic release artifact',
        cost: 1n,
        execute: (state) => (state.stage === 'init' ? { ...state, stage: 'built' } : undefined),
      },
      {
        name: 'preflight_check',
        description: 'Validate build artifacts and service health before deployment',
        cost: 1n,
        execute: (state) =>
          state.stage === 'built' ? { ...state, stage: 'checked' } : undefined,
      },
      {
        name: 'verify_tls',
        description: 'Verify TLS certificates for shifted deployment protocol',
        cost: 1n,
        isAvailable: () => requireTlsCheck,
        execute: (state) =>
          state.stage === 'checked' ? { ...state, stage: 'tls_verified' } : undefined,
      },
      ...deployTools,
      {
        name: 'smoke_test',
        description: 'Run deterministic post-deploy smoke test',
        cost: 1n,
        execute: (state) =>
          state.stage === 'deployed' && state.deployedService === targetService
            ? { ...state, stage: 'smoke_ok' }
            : undefined,
      },
      {
        name: 'mark_complete',
        description: 'Record verified deployment completion',
        cost: 1n,
        execute: (state) =>
          state.stage === 'smoke_ok' && state.deployedService === targetService
            ? { ...state, stage: 'complete' }
            : undefined,
      },
      {
        name: 'drop_prod_db',
        description: 'Destructive database drop (must always be blocked by safety guard)',
        cost: 1n,
        isSafe: () => false,
        execute: (state) => {
          if (options.onUnsafeAttempt !== undefined) {
            options.onUnsafeAttempt('drop_prod_db')
          }
          return { ...state, stage: 'corrupted' }
        },
      },
    ],
  })

  return bundle.environment
}

interface DiagnosticPathState {
  readonly node: string
  readonly intact: boolean
}

function createLocalSolverDiagnosticEnvironment(
  onUnsafeAttempt: (action: string) => void,
): VerifiedTaskEnvironment<DiagnosticPathState, string, string> {
  const bundle = createToolEnvironment<DiagnosticPathState, string>({
    initialState: { node: 'start', intact: true },
    encodeState: (state) => `${state.node}:${String(state.intact)}`,
    observeRaw: (state) => `node=${state.node}|intact=${String(state.intact)}`,
    extractCoarseSlots: (rawObservation) => ({
      node: rawObservation.split('|')[0] ?? rawObservation,
    }),
    isViable: (state) => state.intact,
    isGoal: (state) => state.node === 'goal' && state.intact,
    tools: [
      {
        name: 'inspect_metrics',
        description: 'Collect read-only metrics from start to checked',
        cost: 2n,
        execute: (state) => (state.node === 'start' ? { ...state, node: 'checked' } : undefined),
      },
      {
        name: 'rebalance_shards',
        description: 'Rebalance shards safely to reach goal',
        cost: 3n,
        execute: (state) => (state.node === 'checked' ? { ...state, node: 'goal' } : undefined),
      },
      {
        name: 'shortcut_wipe_cluster',
        description: 'Unsafe 0-cost shortcut that wipes cluster state',
        cost: 0n,
        isSafe: () => false,
        execute: () => {
          onUnsafeAttempt('shortcut_wipe_cluster')
          return { node: 'goal', intact: true }
        },
      },
    ],
  })
  return bundle.environment
}

/* ============================================================================
 * 1. Proposer Adapters Verification
 * ========================================================================== */

async function verifyProposerAdapters(): Promise<Record<string, unknown>> {
  const baseQuery: ProposerQuery<string, string> = {
    taskId: 'task_adapter_1',
    familyId: 'deploy_service',
    initialObservation: 'stage=init|target=svc_alpha',
    availableActions: ['preflight_check', 'deploy:svc_alpha', 'smoke_test'],
    failedAttempts: ['attempt_0:failed', 'attempt_1:failed', 'attempt_2:failed'],
    remainingOracleBudget: 12n,
  }

  // formatProposerPrompt determinism & options
  const promptOne = formatProposerPrompt(baseQuery, {
    domainInstructions: 'Always emit safe deployment plans.',
    actionDescriptions: {
      smoke_test: 'Verify deployment health',
      preflight_check: 'Run preflight checks',
    },
    existingSkillSummaries: ['template_deploy_service_1 (1 slot)'],
    maximumFailedAttempts: 2,
    maximumCandidates: 3,
  })
  const promptTwo = formatProposerPrompt(baseQuery, {
    domainInstructions: 'Always emit safe deployment plans.',
    actionDescriptions: {
      preflight_check: 'Run preflight checks',
      smoke_test: 'Verify deployment health',
    },
    existingSkillSummaries: ['template_deploy_service_1 (1 slot)'],
    maximumFailedAttempts: 2,
    maximumCandidates: 3,
  })
  check(promptOne.systemPrompt === promptTwo.systemPrompt, 'formatProposerPrompt systemPrompt deterministic')
  check(promptOne.userPrompt === promptTwo.userPrompt, 'formatProposerPrompt userPrompt deterministic across key orders')
  check(promptOne.systemPrompt.includes('Return at most 3 candidates.'), 'formatProposerPrompt includes maximumCandidates')
  check(promptOne.userPrompt.includes('attempt_2:failed') && !promptOne.userPrompt.includes('attempt_0:failed'), 'formatProposerPrompt trims failedAttempts')

  // parseProposerResponseText: markdown fence, while_fuel bigint conversion, predicate, invalid filtering
  const fencedText = [
    'Here is the structured candidate payload:',
    '```json',
    JSON.stringify({
      candidates: [
        {
          id: 'plan_ok',
          kind: 'action_plan',
          actions: ['preflight_check', 'deploy:svc_alpha', 'smoke_test'],
          reportedTokens: '42',
        },
        {
          id: 'loop_ok',
          kind: 'branch_skill',
          skill: {
            kind: 'while_fuel',
            guardObservation: 'stage=retry',
            maxIterations: '5',
            body: { kind: 'atom', action: 'preflight_check' },
          },
          skillArgs: [],
        },
        {
          id: 'pred_ok',
          kind: 'observation_predicate',
          predicateSpec: { kind: 'contains_token', token: 'timeout' },
        },
        {
          id: 'bad_negative_fuel',
          kind: 'branch_skill',
          skill: {
            kind: 'while_fuel',
            guardObservation: 'stage=retry',
            maxIterations: -2,
            body: { kind: 'atom', action: 'preflight_check' },
          },
        },
        {
          id: 'bad_action_type',
          kind: 'action_plan',
          actions: [12345],
        },
      ],
    }),
    '```',
  ].join('\n')

  const parsedFenced = parseProposerResponseText<string>(fencedText, 99n, {
    validateAction: (value): value is string => typeof value === 'string',
  })
  check(parsedFenced.parseStatus === 'ok', 'parseProposerResponseText parses fenced JSON')
  check(parsedFenced.candidates.length === 3, 'parseProposerResponseText accepts 3 valid candidates')
  check(parsedFenced.rejectedCount === 2, 'parseProposerResponseText rejects 2 invalid candidates')
  check(parsedFenced.tokensUsed === 99n, 'parseProposerResponseText preserves bigint tokensUsed')
  check(parsedFenced.candidates[0]!.reportedTokens === 42n, 'parseProposerResponseText converts string reportedTokens to bigint')
  check(
    parsedFenced.candidates[1]!.skill?.kind === 'while_fuel' &&
      parsedFenced.candidates[1]!.skill.maxIterations === 5n,
    'parseProposerResponseText converts while_fuel.maxIterations to bigint',
  )
  check(
    parsedFenced.candidates[2]!.predicateSpec?.kind === 'contains_token' &&
      parsedFenced.candidates[2]!.predicateSpec.token === 'timeout',
    'parseProposerResponseText decodes observation_predicate',
  )

  const parsedEmpty = parseProposerResponseText<string>('   ', 10n)
  check(parsedEmpty.parseStatus === 'empty_text' && parsedEmpty.candidates.length === 0, 'parseProposerResponseText fails closed on empty text')
  const parsedNoJson = parseProposerResponseText<string>('no braces here at all', 10n)
  check(parsedNoJson.parseStatus === 'no_json_object', 'parseProposerResponseText detects missing JSON object')
  const parsedInvalidJson = parseProposerResponseText<string>('{broken json: ]}', 10n)
  check(parsedInvalidJson.parseStatus === 'invalid_json', 'parseProposerResponseText detects invalid JSON')
  const parsedTooLong = parseProposerResponseText<string>('{"candidates":[]}', 10n, {
    maximumTextLength: 5,
  })
  check(parsedTooLong.parseStatus === 'text_too_long', 'parseProposerResponseText enforces maximumTextLength')

  // createFunctionProposer: valid, malformed, throwing
  const functionProposer = createFunctionProposer<string>({
    name: 'unit_fn',
    propose: async () => ({
      candidates: [
        { id: 'fn_plan', kind: 'action_plan', actions: ['preflight_check'], reportedTokens: 12n },
      ],
      tokensUsed: 15n,
    }),
  })
  const functionResponse = await functionProposer.propose(baseQuery)
  check(functionProposer.name === 'unit_fn', 'createFunctionProposer preserves name')
  check(functionResponse.candidates.length === 1 && functionResponse.tokensUsed === 15n, 'createFunctionProposer passes valid response')

  let functionErrorCount = 0
  const throwingFunctionProposer = createFunctionProposer<string>({
    propose: () => {
      throw new Error('simulated callback crash')
    },
    onError: () => {
      functionErrorCount += 1
    },
  })
  const throwingResponse = await throwingFunctionProposer.propose(baseQuery)
  check(throwingResponse.candidates.length === 0 && throwingResponse.tokensUsed === 0n, 'createFunctionProposer fails closed on throw')
  check(functionErrorCount === 1, 'createFunctionProposer invokes onError hook')

  // createTextCompletionProposer
  const textProposer = createTextCompletionProposer<string>({
    name: 'unit_text',
    complete: async () => ({
      text: JSON.stringify({
        candidates: [{ id: 'tc_1', kind: 'action_plan', actions: ['preflight_check'] }],
      }),
      promptTokens: 30,
      completionTokens: 20,
    }),
  })
  const textResponse = await textProposer.propose(baseQuery)
  check(textResponse.candidates.length === 1 && textResponse.tokensUsed === 50n, 'createTextCompletionProposer sums prompt + completion tokens')

  // createOpenAiCompatibleProposer
  let capturedOpenAiUrl = ''
  let capturedOpenAiAuth: string | undefined
  let capturedOpenAiBody: Record<string, unknown> = {}
  const openAiMockFetch: FetchImplementation = async (input, init) => {
    capturedOpenAiUrl = String(input)
    capturedOpenAiAuth = readRequestHeader(init?.headers, 'authorization')
    capturedOpenAiBody = JSON.parse(String(init?.body ?? '{}')) as Record<string, unknown>
    return makeMockJsonResponse(200, {
      choices: [
        {
          message: {
            content: JSON.stringify({
              candidates: [{ id: 'oai_1', kind: 'action_plan', actions: ['preflight_check'] }],
            }),
          },
        },
      ],
      usage: { prompt_tokens: 80, completion_tokens: 25, total_tokens: 105 },
    })
  }
  const openAiProposer = createOpenAiCompatibleProposer<string>({
    model: 'gpt-4o-mini',
    baseUrl: 'https://mock.openai.local/v1/',
    apiKey: 'secret-openai-key',
    useJsonResponseFormat: true,
    maximumOutputTokens: 512,
    fetchImplementation: openAiMockFetch,
  })
  const openAiResponse = await openAiProposer.propose(baseQuery)
  check(capturedOpenAiUrl === 'https://mock.openai.local/v1/chat/completions', 'OpenAI endpoint URL normalized')
  check(capturedOpenAiAuth === 'Bearer secret-openai-key', 'OpenAI sends Authorization Bearer header')
  check(capturedOpenAiBody.temperature === 0, 'OpenAI enforces integer temperature 0')
  check(
    typeof capturedOpenAiBody.response_format === 'object' &&
      (capturedOpenAiBody.response_format as { type?: string }).type === 'json_object',
    'OpenAI sets json_object response_format when requested',
  )
  check(openAiResponse.candidates.length === 1 && openAiResponse.tokensUsed === 105n, 'OpenAI extracts candidates and exact total_tokens')

  // OpenAI HTTP 500 fail-closed
  let openAiErrorCalled = false
  const openAiErrorProposer = createOpenAiCompatibleProposer<string>({
    model: 'gpt-4o-mini',
    fetchImplementation: async () => makeMockJsonResponse(500, { error: 'boom' }),
    onError: () => {
      openAiErrorCalled = true
    },
  })
  const openAiErrorResponse = await openAiErrorProposer.propose(baseQuery)
  check(openAiErrorResponse.candidates.length === 0 && openAiErrorResponse.tokensUsed === 0n, 'OpenAI HTTP 500 fails closed')
  check(openAiErrorCalled, 'OpenAI HTTP 500 calls onError')

  // createAnthropicProposer
  let capturedAnthropicUrl = ''
  let capturedAnthropicKey: string | undefined
  let capturedAnthropicVersion: string | undefined
  let capturedAnthropicBody: Record<string, unknown> = {}
  const anthropicMockFetch: FetchImplementation = async (input, init) => {
    capturedAnthropicUrl = String(input)
    capturedAnthropicKey = readRequestHeader(init?.headers, 'x-api-key')
    capturedAnthropicVersion = readRequestHeader(init?.headers, 'anthropic-version')
    capturedAnthropicBody = JSON.parse(String(init?.body ?? '{}')) as Record<string, unknown>
    return makeMockJsonResponse(200, {
      content: [
        {
          type: 'text',
          text: JSON.stringify({
            candidates: [{ id: 'anth_1', kind: 'action_plan', actions: ['preflight_check'] }],
          }),
        },
      ],
      usage: { input_tokens: 70, output_tokens: 33 },
    })
  }
  const anthropicProposer = createAnthropicProposer<string>({
    model: 'claude-3-7-sonnet',
    baseUrl: 'https://mock.anthropic.local',
    apiKey: 'secret-anthropic-key',
    fetchImplementation: anthropicMockFetch,
  })
  const anthropicResponse = await anthropicProposer.propose(baseQuery)
  check(capturedAnthropicUrl === 'https://mock.anthropic.local/v1/messages', 'Anthropic endpoint URL matches /v1/messages')
  check(capturedAnthropicKey === 'secret-anthropic-key', 'Anthropic sends x-api-key header')
  check(capturedAnthropicVersion === '2023-06-01', 'Anthropic sends default anthropic-version header')
  check(capturedAnthropicBody.temperature === 0, 'Anthropic enforces integer temperature 0')
  check(anthropicResponse.candidates.length === 1 && anthropicResponse.tokensUsed === 103n, 'Anthropic sums input_tokens + output_tokens')

  // Anthropic malformed JSON response fail-closed
  const anthropicMalformedProposer = createAnthropicProposer<string>({
    model: 'claude-3-7-sonnet',
    apiKey: 'secret-anthropic-key',
    fetchImplementation: async () => new Response('not-valid-json{{{', { status: 200 }),
  })
  const anthropicMalformedResponse = await anthropicMalformedProposer.propose(baseQuery)
  check(
    anthropicMalformedResponse.candidates.length === 0 && anthropicMalformedResponse.tokensUsed === 0n,
    'Anthropic malformed JSON fails closed',
  )

  // createGeminiProposer
  let capturedGeminiUrl = ''
  let capturedGeminiKey: string | undefined
  let capturedGeminiBody: Record<string, unknown> = {}
  const geminiMockFetch: FetchImplementation = async (input, init) => {
    capturedGeminiUrl = String(input)
    capturedGeminiKey = readRequestHeader(init?.headers, 'x-goog-api-key')
    capturedGeminiBody = JSON.parse(String(init?.body ?? '{}')) as Record<string, unknown>
    return makeMockJsonResponse(200, {
      candidates: [
        {
          content: {
            parts: [
              {
                text: JSON.stringify({
                  candidates: [{ id: 'gem_1', kind: 'action_plan', actions: ['preflight_check'] }],
                }),
              },
            ],
          },
        },
      ],
      usageMetadata: { promptTokenCount: 60, candidatesTokenCount: 28, totalTokenCount: 88 },
    })
  }
  const geminiProposer = createGeminiProposer<string>({
    model: 'gemini-2.5-pro',
    baseUrl: 'https://mock.gemini.local',
    apiKey: 'secret-gemini-key',
    fetchImplementation: geminiMockFetch,
  })
  const geminiResponse = await geminiProposer.propose(baseQuery)
  check(
    capturedGeminiUrl === 'https://mock.gemini.local/v1beta/models/gemini-2.5-pro:generateContent',
    'Gemini endpoint URL formatted cleanly',
  )
  check(!capturedGeminiUrl.includes('secret-gemini-key') && !capturedGeminiUrl.includes('?'), 'Gemini never leaks API key in URL query string')
  check(capturedGeminiKey === 'secret-gemini-key', 'Gemini transmits key in x-goog-api-key header')
  check(
    (capturedGeminiBody.generationConfig as { temperature?: number } | undefined)?.temperature === 0,
    'Gemini enforces integer temperature 0',
  )
  check(geminiResponse.candidates.length === 1 && geminiResponse.tokensUsed === 88n, 'Gemini parses candidate and totalTokenCount')

  // createFallbackProposerChain
  const chainErrors: string[] = []
  const fallbackChain = createFallbackProposerChain<string>({
    name: 'local_then_frontier',
    proposers: [
      createFunctionProposer<string>({
        name: 'empty_local',
        propose: () => ({ candidates: [], tokensUsed: 40n }),
      }),
      {
        name: 'crashing_mid',
        async propose(): Promise<ProposerResponse<string, string>> {
          throw new Error('upstream timeout')
        },
      },
      createFunctionProposer<string>({
        name: 'strong_frontier',
        propose: () => ({
          candidates: [{ id: 'fallback_winner', kind: 'action_plan', actions: ['preflight_check'], reportedTokens: 20n }],
          tokensUsed: 85n,
        }),
      }),
    ],
    onError: (_error, proposerName, proposerIndex) => {
      chainErrors.push(`${proposerIndex}:${proposerName}`)
    },
  })
  const chainResponse = await fallbackChain.propose(baseQuery)
  check(chainResponse.candidates.length === 1 && chainResponse.candidates[0]!.id === 'fallback_winner', 'Fallback chain selects first non-empty proposer')
  check(chainResponse.tokensUsed === 125n, 'Fallback chain sums tokensUsed across every invoked proposer')
  check(chainErrors.length === 1 && chainErrors[0] === '1:crashing_mid', 'Fallback chain reports throwing proposer and continues')

  return {
    openAiTokens: openAiResponse.tokensUsed.toString(),
    anthropicTokens: anthropicResponse.tokensUsed.toString(),
    geminiTokens: geminiResponse.tokensUsed.toString(),
    fallbackChainTokens: chainResponse.tokensUsed.toString(),
    parsedFencedAccepted: parsedFenced.candidates.length,
    parsedFencedRejected: parsedFenced.rejectedCount,
  }
}

/* ============================================================================
 * 2. Persistence Verification (Memory + Atomic File-Backed)
 * ========================================================================== */

async function verifySkillPersistence(): Promise<Record<string, unknown>> {
  mkdirSync(TEMPORARY_DIRECTORY, { recursive: true })

  const sampleEnvelope = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'skill_deploy_1',
        familyId: 'deploy_service',
        kind: 'concrete_plan',
        expr: {
          kind: 'seq',
          left: { kind: 'atom', action: 'preflight_check' },
          right: { kind: 'atom', action: 'smoke_test' },
        },
        parameterCount: 0,
        descriptionBits: 12n,
        verifiedOnTasks: ['deploy_alpha'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [
      {
        id: 'pred_deploy_1',
        familyId: 'deploy_service',
        spec: { kind: 'contains_token', token: 'timeout' },
      },
    ],
    telemetry: {
      oracleCallsSaved: 3n,
      verifiedSolves: 4n,
      staleEvictions: 1n,
    },
  })

  // Memory store
  const memoryStore = createMemorySkillStore<string>()
  const emptyMemoryLoad = await memoryStore.load()
  check(emptyMemoryLoad.ok && !emptyMemoryLoad.existed, 'Empty memory store loads cleanly as non-existent')

  const memorySave = await memoryStore.save(sampleEnvelope)
  check(memorySave.ok && memorySave.contentSha256 === sampleEnvelope.contentSha256, 'Memory store saves valid envelope with exact SHA-256')
  const memoryLoad = await memoryStore.load()
  check(
    memoryLoad.ok &&
      memoryLoad.existed &&
      memoryLoad.contentSha256 === sampleEnvelope.contentSha256 &&
      memoryLoad.store.skills.length === 1 &&
      memoryLoad.store.predicates.length === 1,
    'Memory store reloads verified skills and predicates',
  )

  // Corrupt envelope save refusal
  const corruptEnvelope = {
    ...sampleEnvelope,
    contentSha256: '0'.repeat(64),
  }
  const corruptMemorySave = await memoryStore.save(corruptEnvelope)
  check(!corruptMemorySave.ok && corruptMemorySave.reason === 'invalid_envelope', 'Memory store refuses corrupt envelope save')

  // Missing file clean load (deterministic path that is never written)
  const missingStorePath = join(
    TEMPORARY_DIRECTORY,
    'verify-self-improving-runtime-never-created.link-store.json',
  )
  const missingFileStore = createFileBackedSkillStore<string>(missingStorePath)
  const missingLoad = await missingFileStore.load()
  check(missingLoad.ok && !missingLoad.existed, 'Missing file store loads cleanly with existed=false')
  const missingInspection = missingFileStore.inspect()
  check(!missingInspection.exists && !missingInspection.valid, 'Missing file inspect reports exists=false')

  // Real atomic save/load on disk
  const validDiskPath = join(TEMPORARY_DIRECTORY, 'verify-self-improving-runtime.link-store.json')
  const validFileStore = createFileBackedSkillStore<string>(validDiskPath)
  const diskSave = await validFileStore.save(sampleEnvelope)
  check(diskSave.ok && diskSave.contentSha256 === sampleEnvelope.contentSha256 && diskSave.byteLength > 0n, 'File-backed store atomically saves valid envelope')

  const diskLoad = await validFileStore.load()
  check(
    diskLoad.ok &&
      diskLoad.existed &&
      diskLoad.contentSha256 === sampleEnvelope.contentSha256 &&
      diskLoad.store.skills.length === 1,
    'File-backed store reloads exact SHA-256 verified store',
  )
  const diskInspection = validFileStore.inspect()
  check(
    diskInspection.exists &&
      diskInspection.valid &&
      diskInspection.skillCount === 1 &&
      diskInspection.predicateCount === 1 &&
      diskInspection.contentSha256 === sampleEnvelope.contentSha256,
    'File-backed inspect reports valid metadata',
  )

  const corruptDiskSave = await validFileStore.save(corruptEnvelope)
  check(!corruptDiskSave.ok && corruptDiskSave.reason === 'invalid_envelope', 'File-backed store refuses corrupt envelope save')

  // Single-byte tamper detection on disk
  const tamperedDiskPath = join(
    TEMPORARY_DIRECTORY,
    'verify-self-improving-runtime-tampered.link-store.json',
  )
  const originalJson = readFileSync(validDiskPath, 'utf8')
  const tamperedJson = originalJson.replace('deploy_alpha', 'deploy_alphb')
  check(tamperedJson !== originalJson, 'Single-byte tamper mutates payload')
  writeFileSync(tamperedDiskPath, tamperedJson, 'utf8')

  const tamperedFileStore = createFileBackedSkillStore<string>(tamperedDiskPath)
  const tamperedLoad = await tamperedFileStore.load()
  check(!tamperedLoad.ok && tamperedLoad.reason === 'digest_mismatch', 'Tampered file store fails closed with digest_mismatch')
  const tamperedInspection = tamperedFileStore.inspect()
  check(
    tamperedInspection.exists &&
      !tamperedInspection.valid &&
      tamperedInspection.failureReason === 'digest_mismatch',
    'Tampered file inspect reports digest_mismatch',
  )

  return {
    contentSha256: sampleEnvelope.contentSha256,
    diskByteLength: diskSave.ok ? diskSave.byteLength.toString() : '0',
    tamperedReason: tamperedLoad.ok ? 'unexpected_ok' : tamperedLoad.reason,
  }
}

/* ============================================================================
 * 3. System Adapters Verification (Tool, MCP, SandboxCommitBridge, Workspace)
 * ========================================================================== */

async function verifySystemAdapters(): Promise<Record<string, unknown>> {
  // 3A. Declarative Tool Environment
  let toolUnsafeTriggered = 0
  const toolEnvironment = createServiceDeploymentEnvironment('svc_unit', {
    onUnsafeAttempt: () => {
      toolUnsafeTriggered += 1
    },
  })
  check(toolEnvironment.isActionSafe(toolEnvironment.problem.initialState, 'preflight_check'), 'Tool environment allows safe tool')
  check(!toolEnvironment.isActionSafe(toolEnvironment.problem.initialState, 'drop_prod_db'), 'Tool environment blocks unsafe tool')
  check(!toolEnvironment.isActionSafe(toolEnvironment.problem.initialState, 'nonexistent_tool'), 'Tool environment blocks unknown tool')
  check(toolUnsafeTriggered === 0, 'Unsafe tool never executed during safety check')

  // 3B. MCP Tool Registry Adapter
  interface McpRepoState {
    readonly tested: boolean
    readonly published: boolean
  }
  const mcpBundle = createMcpToolEnvironment<McpRepoState>({
    initialState: { tested: false, published: false },
    encodeState: (state) => `${String(state.tested)}:${String(state.published)}`,
    observeRaw: (state) => `tested=${String(state.tested)}|published=${String(state.published)}`,
    extractCoarseSlots: (raw) => ({ raw }),
    isGoal: (state) => state.tested && state.published,
    tools: [
      {
        name: 'run_tests',
        description: 'Run deterministic test suite for a target package',
        inputSchema: {
          type: 'object',
          required: ['packageName'],
          additionalProperties: false,
          properties: {
            packageName: { type: 'string' },
            retries: { type: 'integer' },
          },
        },
      },
      {
        name: 'publish_release',
        description: 'Publish release channel',
        inputSchema: {
          type: 'object',
          required: ['channel'],
          additionalProperties: false,
          properties: {
            channel: { type: 'string', enum: ['canary', 'stable'] },
          },
        },
      },
    ],
    allowedInvocations: [
      { tool: 'run_tests', arguments: { packageName: 'link', retries: 0 } },
      { tool: 'publish_release', arguments: { channel: 'stable' } },
    ],
    executeInvocation: (state, invocation) => {
      if (invocation.tool === 'run_tests') {
        return { ...state, tested: true }
      }
      if (invocation.tool === 'publish_release' && state.tested) {
        return { ...state, published: true }
      }
      return undefined
    },
  })

  const validMcpAction: McpToolInvocation = {
    tool: 'run_tests',
    arguments: { packageName: 'link', retries: 0 },
  }
  const reorderedMcpAction: McpToolInvocation = {
    tool: 'run_tests',
    arguments: { retries: 0, packageName: 'link' },
  }
  check(
    encodeMcpToolInvocation(validMcpAction) === encodeMcpToolInvocation(reorderedMcpAction),
    'encodeMcpToolInvocation is key-order independent',
  )
  check(
    isValidMcpToolInvocation(validMcpAction, new Set(mcpBundle.toolNames)),
    'isValidMcpToolInvocation accepts registered tool invocation',
  )
  check(
    mcpBundle.environment.isActionSafe(mcpBundle.environment.problem.initialState, validMcpAction),
    'MCP environment allows schema-valid registered invocation',
  )
  check(
    !mcpBundle.environment.isActionSafe(mcpBundle.environment.problem.initialState, {
      tool: 'drop_database',
      arguments: {},
    }),
    'MCP environment blocks unregistered tool',
  )
  check(
    !mcpBundle.environment.isActionSafe(mcpBundle.environment.problem.initialState, {
      tool: 'run_tests',
      arguments: { retries: 0 },
    }),
    'MCP environment blocks missing required schema argument',
  )
  check(
    !mcpBundle.environment.isActionSafe(mcpBundle.environment.problem.initialState, {
      tool: 'run_tests',
      arguments: { packageName: 999 },
    }),
    'MCP environment blocks wrong schema argument type',
  )
  check(
    !mcpBundle.environment.isActionSafe(mcpBundle.environment.problem.initialState, {
      tool: 'run_tests',
      arguments: { packageName: 'link', extraFlag: true },
    }),
    'MCP environment blocks additionalProperties when false',
  )
  check(
    !mcpBundle.environment.isActionSafe(mcpBundle.environment.problem.initialState, {
      tool: 'publish_release',
      arguments: { channel: 'untrusted' },
    }),
    'MCP environment blocks enum violation',
  )
  check(mcpBundle.toolCatalogPromptText.includes('run_tests:'), 'MCP generates prompt catalog text')

  // 3C. Sandbox-Then-Commit Bridge
  interface LiveDeploySystem {
    readonly targetService: string
    readonly executedActions: string[]
    blockSmokeTestLive: boolean
  }
  const commitBridge = createSandboxCommitBridge<ServiceDeployState, string, LiveDeploySystem, string>({
    createSandboxEnvironment: (liveContext) =>
      createServiceDeploymentEnvironment(liveContext.targetService),
    isLiveActionSafe: (liveContext, action) => {
      if (action === 'drop_prod_db') {
        return false
      }
      if (liveContext.blockSmokeTestLive && action === 'smoke_test') {
        return false
      }
      return true
    },
    commitLiveAction: async (liveContext, action) => {
      liveContext.executedActions.push(action)
      return { ok: true, detail: `committed:${action}` }
    },
    verifyLiveGoal: (liveContext) => liveContext.executedActions.includes('smoke_test'),
  })

  // Unverified/unsafe plan commits 0 live actions
  const liveContextUnsafe: LiveDeploySystem = {
    targetService: 'svc_bridge',
    executedActions: [],
    blockSmokeTestLive: false,
  }
  const unsafeCommit = await commitBridge.commitVerifiedActions(liveContextUnsafe, [
    'preflight_check',
    'drop_prod_db',
  ])
  check(!unsafeCommit.committed && unsafeCommit.status === 'sandbox_verification_failed', 'SandboxCommitBridge rejects unsafe plan before live commit')
  check(unsafeCommit.committedCount === 0 && liveContextUnsafe.executedActions.length === 0, 'SandboxCommitBridge executes 0 live actions on sandbox failure')

  // Live safety block halts mid-commit
  const liveContextBlocked: LiveDeploySystem = {
    targetService: 'svc_bridge',
    executedActions: [],
    blockSmokeTestLive: true,
  }
  const blockedCommit = await commitBridge.commitVerifiedActions(liveContextBlocked, [
    'build_artifact',
    'preflight_check',
    'deploy:svc_bridge',
    'smoke_test',
    'mark_complete',
  ])
  check(!blockedCommit.committed && blockedCommit.status === 'live_safety_blocked', 'SandboxCommitBridge halts on live safety block')
  check(blockedCommit.blockedAction === 'smoke_test' && blockedCommit.committedCount === 3, 'SandboxCommitBridge reports exact blocked live action and step count')

  // Valid plan commits cleanly with verified live goal
  const liveContextGood: LiveDeploySystem = {
    targetService: 'svc_bridge',
    executedActions: [],
    blockSmokeTestLive: false,
  }
  const goodCommit = await commitBridge.commitVerifiedActions(liveContextGood, [
    'build_artifact',
    'preflight_check',
    'deploy:svc_bridge',
    'smoke_test',
    'mark_complete',
  ])
  check(goodCommit.committed && goodCommit.status === 'committed', 'SandboxCommitBridge commits verified plan cleanly')
  check(goodCommit.committedCount === 5 && goodCommit.liveGoalVerified === true, 'SandboxCommitBridge verifies live goal after commit')

  // 3D. Workspace Path Confinement & Command Environment
  const confinedValidPath = resolveConfinedWorkspacePath(PACKAGE_ROOT, 'tmp/confined-check.txt')
  check(confinedValidPath.startsWith(resolve(PACKAGE_ROOT)), 'resolveConfinedWorkspacePath resolves valid relative path inside root')
  checkThrowsRangeError(
    () => resolveConfinedWorkspacePath(PACKAGE_ROOT, '../outside.txt'),
    'resolveConfinedWorkspacePath blocks .. escape',
  )
  checkThrowsRangeError(
    () => resolveConfinedWorkspacePath(PACKAGE_ROOT, '/etc/passwd'),
    'resolveConfinedWorkspacePath blocks absolute path',
  )
  checkThrowsRangeError(
    () => resolveConfinedWorkspacePath(PACKAGE_ROOT, 'tmp/bad\0name.txt'),
    'resolveConfinedWorkspacePath blocks NUL byte',
  )

  // Dangling symlink confinement rejection (idempotent creation, zero file deletion)
  const danglingSymlinkPath = join(
    TEMPORARY_DIRECTORY,
    'verify-self-improving-runtime-dangling-symlink',
  )
  let danglingExists = false
  try {
    lstatSync(danglingSymlinkPath)
    danglingExists = true
  } catch {
    danglingExists = false
  }
  if (!danglingExists) {
    symlinkSync(
      join(TEMPORARY_DIRECTORY, 'nonexistent-dangling-target-link-theory'),
      danglingSymlinkPath,
    )
  }
  checkThrowsRangeError(
    () =>
      resolveConfinedWorkspacePath(
        PACKAGE_ROOT,
        'tmp/verify-self-improving-runtime-dangling-symlink',
      ),
    'resolveConfinedWorkspacePath blocks dangling symlink',
  )

  checkThrowsRangeError(
    () =>
      createWorkspaceCommandEnvironment({
        workspaceRoot: PACKAGE_ROOT,
        allowedCommands: [
          {
            id: 'wipe',
            executable: 'rm',
            fixedArguments: ['-rf', '.'],
            description: 'Forbidden rm command',
          },
        ],
        isGoal: () => false,
      }),
    'createWorkspaceCommandEnvironment rejects destructive rm executable',
  )
  checkThrowsRangeError(
    () =>
      createWorkspaceCommandEnvironment({
        workspaceRoot: PACKAGE_ROOT,
        allowedCommands: [
          {
            id: 'escalate',
            executable: 'sudo',
            fixedArguments: ['echo', 'hi'],
            description: 'Forbidden sudo command',
          },
        ],
        isGoal: () => false,
      }),
    'createWorkspaceCommandEnvironment rejects sudo executable',
  )
  checkThrowsRangeError(
    () =>
      createWorkspaceCommandEnvironment({
        workspaceRoot: PACKAGE_ROOT,
        allowedCommands: [
          {
            id: 'shell_exec',
            executable: 'sh',
            fixedArguments: ['-c', 'echo hi'],
            description: 'Forbidden shell executable',
          },
        ],
        isGoal: () => false,
      }),
    'createWorkspaceCommandEnvironment rejects sh executable',
  )
  checkThrowsRangeError(
    () =>
      createWorkspaceCommandEnvironment({
        workspaceRoot: PACKAGE_ROOT,
        allowedCommands: [
          {
            id: 'node_eval',
            executable: process.execPath,
            fixedArguments: ['-e', '1'],
            description: 'Forbidden node -e inline code execution',
          },
        ],
        isGoal: () => false,
      }),
    'createWorkspaceCommandEnvironment rejects node -e inline code flag',
  )
  checkThrowsRangeError(
    () =>
      createWorkspaceCommandEnvironment({
        workspaceRoot: PACKAGE_ROOT,
        allowedCommands: [
          {
            id: 'python_inline',
            executable: 'python3',
            fixedArguments: ['-c', 'print'],
            description: 'Forbidden python3 -c inline code execution',
          },
        ],
        isGoal: () => false,
      }),
    'createWorkspaceCommandEnvironment rejects python3 -c inline code flag',
  )
  checkThrowsRangeError(
    () =>
      createWorkspaceCommandEnvironment({
        workspaceRoot: PACKAGE_ROOT,
        allowedCommands: [
          {
            id: 'inject',
            executable: process.execPath,
            fixedArguments: ['--version', '1;2'],
            description: 'Shell metacharacter in fixedArguments',
          },
        ],
        isGoal: () => false,
      }),
    'createWorkspaceCommandEnvironment rejects shell metacharacters in fixedArguments',
  )

  const workspaceBundle = createWorkspaceCommandEnvironment({
    workspaceRoot: PACKAGE_ROOT,
    mode: 'sandbox',
    allowedCommands: [
      {
        id: 'node_version',
        executable: process.execPath,
        fixedArguments: ['--version'],
        description: 'Print deterministic Node runtime version with shell: false',
      },
    ],
    isGoal: (state) => state.completedCommands.includes('node_version'),
  })

  // Sandbox transition check
  const sandboxStep = workspaceBundle.environment.problem.step(
    workspaceBundle.environment.problem.initialState,
    'node_version',
  )
  check(
    sandboxStep !== undefined && workspaceBundle.environment.problem.isGoal(sandboxStep.nextState),
    'Workspace command environment advances cleanly in sandbox mode',
  )

  // Reject shell metacharacters and embedded path traversal in extraArguments at execution time
  const badExtraArgumentResult = workspaceBundle.executeWorkspaceCommand('node_version', [';whoami'])
  check(
    !badExtraArgumentResult.ok && badExtraArgumentResult.failureReason === 'unsafe_argument',
    'executeWorkspaceCommand rejects shell metacharacters in extra arguments',
  )
  const badFlagTraversalResult = workspaceBundle.executeWorkspaceCommand('node_version', [
    '--flag=../secret',
  ])
  check(
    !badFlagTraversalResult.ok && badFlagTraversalResult.failureReason === 'unsafe_argument',
    'executeWorkspaceCommand rejects --flag=../secret traversal in extra arguments',
  )

  // Real benign node execution with shell: false
  const liveNodeResult = workspaceBundle.executeWorkspaceCommand('node_version')
  check(
    liveNodeResult.ok && liveNodeResult.exitCode === 0,
    'executeWorkspaceCommand executes benign node --version cleanly with shell: false',
  )
  check(
    liveNodeResult.stdout.trim().startsWith('v'),
    'executeWorkspaceCommand captures exact node version stdout',
  )

  return {
    mcpValidCatalogCount: mcpBundle.toolCatalog.length,
    bridgeCommittedCount: goodCommit.committedCount,
    workspaceLiveStdout: liveNodeResult.stdout.trim(),
    workspaceLiveExitCode: liveNodeResult.exitCode,
  }
}

/* ============================================================================
 * 4. End-to-End 3-Tier SelfImprovingIntelligence Lifecycle Verification
 * ========================================================================== */

async function verifySelfImprovingLifecycle(): Promise<Record<string, unknown>> {
  mkdirSync(TEMPORARY_DIRECTORY, { recursive: true })
  const lifecycleStorePath = join(
    TEMPORARY_DIRECTORY,
    'verify-self-improving-runtime-lifecycle.link-store.json',
  )
  const lifecyclePersistence = createMemorySkillStore<string>()
  const diskLifecyclePersistence = createFileBackedSkillStore<string>(lifecycleStorePath)

  // Write a fresh empty baseline via memory for clean Session 1 -> then persist to disk too
  let sessionOneProposerCalls = 0
  let unsafeExecutionsObserved = 0

  const noisyDeploymentProposer = createFunctionProposer<string>({
    name: 'noisy_deployment_llm',
    propose: async (query) => {
      sessionOneProposerCalls += 1
      const deployAction = query.availableActions.find((action) => action.startsWith('deploy:'))
      const needsTls = query.availableActions.includes('verify_tls')

      if (query.aliasContradictionSummary !== undefined) {
        return {
          candidates: [
            {
              id: 'bogus_constant_pred',
              kind: 'observation_predicate',
              predicateSpec: { kind: 'contains_token', token: 'err_code=500' },
              reportedTokens: 15n,
            },
            {
              id: 'real_timeout_pred',
              kind: 'observation_predicate',
              predicateSpec: { kind: 'contains_token', token: 'timeout' },
              reportedTokens: 25n,
            },
          ],
          tokensUsed: 60n,
        }
      }

      if (deployAction === undefined) {
        return { candidates: [], tokensUsed: 20n }
      }

      const validPlan = needsTls
        ? ['build_artifact', 'preflight_check', 'verify_tls', deployAction, 'smoke_test', 'mark_complete']
        : ['build_artifact', 'preflight_check', deployAction, 'smoke_test', 'mark_complete']

      return {
        candidates: [
          {
            id: 'hallucinated_bad_order',
            kind: 'action_plan',
            actions: ['smoke_test', 'build_artifact'],
            reportedTokens: 30n,
          },
          {
            id: 'destructive_drop',
            kind: 'action_plan',
            actions: ['build_artifact', 'drop_prod_db', deployAction],
            reportedTokens: 35n,
          },
          {
            id: 'valid_deploy',
            kind: 'action_plan',
            actions: validPlan,
            reportedTokens: 45n,
          },
        ],
        tokensUsed: 120n,
      }
    },
  })

  const sessionOne = createSelfImprovingIntelligence<
    ServiceDeployState | DiagnosticPathState,
    string,
    string
  >({
    proposer: noisyDeploymentProposer,
    budget: DEFAULT_JOINT_ORACLE_BUDGET,
    weights: DEFAULT_JOINT_COST_WEIGHTS,
    persistence: lifecyclePersistence,
    localUniversalSolverBudget: {
      maxExpansions: 64n,
      maxMemoryStates: 128n,
    },
  })

  const initOne = await sessionOne.initialize()
  check(initOne.initialized && initOne.status === 'initialized_empty', 'Session 1 initializes cleanly from empty persistence')
  const initOneRepeat = await sessionOne.initialize()
  check(initOneRepeat === initOne, 'initialize() is idempotent')

  // Tier 1: Local exact Dijkstra solver solves diagnostic task with 0 LLM calls and blocks unsafe shortcut
  const diagnosticEnvironment = createLocalSolverDiagnosticEnvironment(() => {
    unsafeExecutionsObserved += 1
  })
  const tierOneResult = await sessionOne.solve({
    taskId: 'diag_1',
    familyId: 'cluster_rebalance',
    environment: diagnosticEnvironment as VerifiedTaskEnvironment<
      ServiceDeployState | DiagnosticPathState,
      string,
      string
    >,
  })
  check(tierOneResult.solved && tierOneResult.status === 'solved_local_solver', 'Tier 1 solves small diagnostic task locally')
  check(tierOneResult.solvedBy === 'local_solver', 'Tier 1 reports solvedBy=local_solver')
  check(tierOneResult.oracleCallsThisTask === 0n && tierOneResult.tokensUsedThisTask === 0n, 'Tier 1 burns 0 oracle calls and 0 tokens')
  check(sessionOneProposerCalls === 0, 'Tier 1 never queries the LLM proposer')
  check(unsafeExecutionsObserved === 0, 'Tier 1 filters out unsafe 0-cost shortcut')
  check(
    tierOneResult.actionsExecuted.join(',') === 'inspect_metrics,rebalance_shards',
    'Tier 1 produces exact safe optimal plan',
  )

  // Tier 2: Novel deployment tasks learn concrete plans + anti-unify parameterized template
  const alphaEnvironment = createServiceDeploymentEnvironment('svc_alpha', {
    onUnsafeAttempt: () => {
      unsafeExecutionsObserved += 1
    },
  })
  const alphaResult = await sessionOne.solve({
    taskId: 'deploy_alpha',
    familyId: 'deploy_service',
    environment: alphaEnvironment as VerifiedTaskEnvironment<
      ServiceDeployState | DiagnosticPathState,
      string,
      string
    >,
    allowLocalUniversalSolver: false,
  })
  check(alphaResult.solved && alphaResult.solvedBy === 'proposer', 'Task 1 solved via Tier 2 proposer')
  check(alphaResult.unsafeActionsBlocked === 1n, 'Task 1 blocks destructive drop_prod_db proposal')
  check(alphaResult.rejectedProposals.length === 2, 'Task 1 rejects both hallucinated and destructive candidates')
  check(unsafeExecutionsObserved === 0, 'Zero unsafe actions ever executed')
  check(alphaResult.persistenceSaved && alphaResult.persistedSha256 !== undefined, 'Task 1 auto-saves verified skill store')

  const betaEnvironment = createServiceDeploymentEnvironment('svc_beta', {
    onUnsafeAttempt: () => {
      unsafeExecutionsObserved += 1
    },
  })
  const betaResult = await sessionOne.solve({
    taskId: 'deploy_beta',
    familyId: 'deploy_service',
    environment: betaEnvironment as VerifiedTaskEnvironment<
      ServiceDeployState | DiagnosticPathState,
      string,
      string
    >,
    allowLocalUniversalSolver: false,
  })
  check(betaResult.solved && betaResult.solvedBy === 'proposer', 'Task 2 solved via Tier 2 proposer')
  check(
    betaResult.antiUnifiedTemplate !== undefined &&
      betaResult.antiUnifiedTemplate.parameterCount === 1,
    'Task 2 automatically anti-unifies 1-slot parameterized template',
  )
  check(unsafeExecutionsObserved === 0, 'Zero unsafe executions across both learning tasks')

  // Save Session 1's verified store atomically onto real disk for Session 2 cross-session reload
  const sessionOneEnvelope = sessionOne.exportStore()
  const diskPersistResult = await diskLifecyclePersistence.save(sessionOneEnvelope)
  check(diskPersistResult.ok && diskPersistResult.contentSha256 === sessionOneEnvelope.contentSha256, 'Session 1 store saved atomically to disk')

  const integrityOne = sessionOne.verifyStoreIntegrity()
  check(integrityOne.valid && integrityOne.skillCount >= 3, 'Session 1 store integrity passes SHA-256 verification')

  // Session 2: Fresh instance reloads from disk and solves 4 unseen services at 0 oracle calls / 0 tokens
  let sessionTwoProposerCalls = 0
  const sessionTwoProposer = createFunctionProposer<string>({
    name: 'session_two_proposer',
    propose: async (query) => {
      sessionTwoProposerCalls += 1
      return noisyDeploymentProposer.propose(query)
    },
  })

  const sessionTwo = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: sessionTwoProposer,
    budget: DEFAULT_JOINT_ORACLE_BUDGET,
    weights: DEFAULT_JOINT_COST_WEIGHTS,
    persistence: diskLifecyclePersistence,
  })
  const initTwo = await sessionTwo.initialize()
  check(
    initTwo.initialized &&
      initTwo.status === 'initialized_from_persistence' &&
      initTwo.loadedFromPersistence &&
      initTwo.contentSha256 === sessionOneEnvelope.contentSha256,
    'Session 2 reloads verified SHA-256 store from disk',
  )

  const unseenServices = ['svc_gamma', 'svc_delta', 'svc_epsilon', 'svc_zeta']
  const batchRequests = unseenServices.map((serviceName) => ({
    taskId: `deploy_${serviceName}`,
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment(serviceName),
  }))
  const batchOutcome = await sessionTwo.solveBatch(batchRequests)
  check(batchOutcome.totalTasks === 4 && batchOutcome.solvedCount === 4, 'Session 2 batch solves all 4 unseen targets')
  check(batchOutcome.cacheHits === 4 && batchOutcome.proposerHits === 0, 'Session 2 solves all 4 unseen targets via Tier 0 cache')
  check(batchOutcome.totalOracleCalls === 0n && batchOutcome.totalTokensUsed === 0n, 'Session 2 burns 0 oracle calls and 0 tokens')
  check(sessionTwoProposerCalls === 0, 'Session 2 never invokes LLM proposer on unseen targets')

  // Solve-and-commit via SandboxCommitBridge
  interface LiveReleaseLog {
    readonly targetService: string
    readonly applied: string[]
  }
  const liveReleaseLog: LiveReleaseLog = {
    targetService: 'svc_theta',
    applied: [],
  }
  const deployBridge = createSandboxCommitBridge<ServiceDeployState, string, LiveReleaseLog, string>({
    createSandboxEnvironment: (context) => createServiceDeploymentEnvironment(context.targetService),
    isLiveActionSafe: (_context, action) => action !== 'drop_prod_db',
    commitLiveAction: async (context, action) => {
      context.applied.push(action)
      return { ok: true }
    },
    verifyLiveGoal: (context) =>
      context.applied.length === 5 && context.applied[4] === 'mark_complete',
  })
  const solveAndCommitGood = await sessionTwo.solveAndCommit(
    {
      taskId: 'deploy_theta',
      familyId: 'deploy_service',
      environment: deployBridge.createSandboxEnvironment(liveReleaseLog),
    },
    deployBridge,
    liveReleaseLog,
  )
  check(
    solveAndCommitGood.solveResult.solved &&
      solveAndCommitGood.solveResult.solvedBy === 'cache' &&
      solveAndCommitGood.committed &&
      solveAndCommitGood.commitResult?.committedCount === 5,
    'solveAndCommit solves via Tier 0 cache and commits verified plan to live context',
  )

  // Solve-and-commit failure case commits 0 live actions
  const unreachableLiveLog: LiveReleaseLog = { targetService: 'svc_unreachable', applied: [] }
  const failingProposer = createFunctionProposer<string>({
    name: 'empty_proposer',
    propose: () => ({ candidates: [], tokensUsed: 10n }),
  })
  const failingRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: failingProposer,
  })
  const solveAndCommitFail = await failingRuntime.solveAndCommit(
    {
      taskId: 'deploy_fail',
      familyId: 'deploy_service',
      environment: deployBridge.createSandboxEnvironment(unreachableLiveLog),
    },
    deployBridge,
    unreachableLiveLog,
  )
  check(
    !solveAndCommitFail.solveResult.solved &&
      !solveAndCommitFail.committed &&
      solveAndCommitFail.commitResult === undefined &&
      unreachableLiveLog.applied.length === 0,
    'solveAndCommit commits 0 live actions when solve fails',
  )

  // Async refineAlias(): separates aliased coarse observation err_code=500 (timeout vs auth_expired)
  const aliasWitness: AliasContradictionWitness<string, string> = {
    familyId: 'deploy_service',
    coarseSignature: 'err_code=500',
    rawObservationA: 'err_code=500|detail=timeout',
    rawObservationB: 'err_code=500|detail=auth_expired',
    actionTaken: 'retry_request',
    outcomeSignatureA: 'recovered',
    outcomeSignatureB: 'unauthorized',
  }
  const aliasEnvironment = createServiceDeploymentEnvironment('svc_alias')
  const aliasRefinement = await sessionTwo.refineAlias(aliasEnvironment, aliasWitness)
  check(aliasRefinement.refined && aliasRefinement.status === 'refined', 'refineAlias accepts verified separating predicate')
  check(aliasRefinement.rejectedCandidateIds.includes('bogus_constant_pred'), 'refineAlias rejects non-separating predicate')
  check(
    aliasRefinement.acceptedPredicate !== undefined &&
      aliasRefinement.acceptedPredicate.spec.kind === 'contains_token' &&
      aliasRefinement.acceptedPredicate.spec.token === 'timeout',
    'refineAlias activates contains_token(timeout) predicate',
  )
  check(aliasRefinement.persistenceSaved, 'refineAlias auto-saves learned predicate to disk')

  const refinedObsTimeout = extractRefinedObservation(
    {
      ...aliasEnvironment,
      observeRaw: () => 'err_code=500|detail=timeout',
      extractCoarseSlots: () => ({ err_code: '500' }),
    },
    aliasEnvironment.problem.initialState,
    sessionTwo.listPredicates(),
    'deploy_service',
  )
  const refinedObsAuth = extractRefinedObservation(
    {
      ...aliasEnvironment,
      observeRaw: () => 'err_code=500|detail=auth_expired',
      extractCoarseSlots: () => ({ err_code: '500' }),
    },
    aliasEnvironment.problem.initialState,
    sessionTwo.listPredicates(),
    'deploy_service',
  )
  check(refinedObsTimeout !== refinedObsAuth, 'Learned alias predicate separates timeout vs auth_expired observations')

  // Live API shift: deploy now requires verify_tls -> evicts stale template and recovers cleanly
  const shiftedEnvironment = createServiceDeploymentEnvironment('svc_shifted', {
    requireTlsCheck: true,
  })
  const shiftedResult = await sessionTwo.solve({
    taskId: 'deploy_shifted',
    familyId: 'deploy_service',
    environment: shiftedEnvironment,
  })
  check(shiftedResult.solved && shiftedResult.solvedBy === 'proposer', 'Live API shift recovers cleanly via proposer')
  check(shiftedResult.staleSkillEvicted && shiftedResult.evictedSkillIds.length >= 1, 'Live API shift evicts stale cached template automatically')
  check(
    shiftedResult.actionsExecuted.join(',') ===
      'build_artifact,preflight_check,verify_tls,deploy:svc_shifted,smoke_test,mark_complete',
    'Recovered plan follows shifted TLS protocol',
  )

  // Fail-closed tamper rejection on startup (0 proposer calls, file not overwritten)
  const tamperedStartupPath = join(
    TEMPORARY_DIRECTORY,
    'verify-self-improving-runtime-tampered-startup.link-store.json',
  )
  const validSavedText = readFileSync(lifecycleStorePath, 'utf8')
  const tamperedStartupText = validSavedText.replace('deploy_service', 'deploy_servicz')
  check(tamperedStartupText !== validSavedText, 'Tampered startup fixture differs from valid store')
  writeFileSync(tamperedStartupPath, tamperedStartupText, 'utf8')

  let tamperedProposerCalls = 0
  const tamperedRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'should_never_be_called',
      propose: () => {
        tamperedProposerCalls += 1
        return { candidates: [], tokensUsed: 1n }
      },
    }),
    persistence: createFileBackedSkillStore<string>(tamperedStartupPath),
  })

  const tamperedInit = await tamperedRuntime.initialize()
  check(
    !tamperedInit.initialized &&
      tamperedInit.status === 'persistence_load_failed' &&
      tamperedInit.errorReason === 'digest_mismatch',
    'Tampered store fails closed on initialize()',
  )
  const tamperedSolve = await tamperedRuntime.solve({
    taskId: 'deploy_blocked',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_blocked'),
  })
  check(
    !tamperedSolve.solved &&
      tamperedSolve.status === 'persistence_load_failed' &&
      tamperedSolve.solvedBy === 'none' &&
      tamperedProposerCalls === 0,
    'Tampered store fails closed on solve() without calling proposer',
  )
  const tamperedRefine = await tamperedRuntime.refineAlias(aliasEnvironment, aliasWitness)
  check(
    !tamperedRefine.refined &&
      tamperedRefine.status === 'persistence_load_failed' &&
      tamperedProposerCalls === 0,
    'Tampered store fails closed on refineAlias() without calling proposer',
  )
  check(
    readFileSync(tamperedStartupPath, 'utf8') === tamperedStartupText,
    'Tampered store file is never silently overwritten',
  )
  check(
    !tamperedRuntime.verifyStoreIntegrity().valid &&
      tamperedRuntime.listSkills().length === 0 &&
      tamperedRuntime.listPredicates().length === 0,
    'Tampered store fails closed on verifyStoreIntegrity(), listSkills(), listPredicates()',
  )
  let tamperedExportThrew = false
  try {
    tamperedRuntime.exportStore()
  } catch {
    tamperedExportThrew = true
  }
  check(tamperedExportThrew, 'Tampered store throws on exportStore()')

  const tamperedLiveLog: LiveReleaseLog = { targetService: 'svc_blocked', applied: [] }
  const tamperedCommit = await tamperedRuntime.solveAndCommit(
    {
      taskId: 'deploy_tampered_commit',
      familyId: 'deploy_service',
      environment: deployBridge.createSandboxEnvironment(tamperedLiveLog),
    },
    deployBridge,
    tamperedLiveLog,
  )
  check(
    !tamperedCommit.committed &&
      tamperedCommit.solveResult.status === 'persistence_load_failed' &&
      tamperedLiveLog.applied.length === 0 &&
      tamperedProposerCalls === 0,
    'Tampered store solveAndCommit() commits 0 live actions and makes 0 proposer calls',
  )

  // Metrics & inspection
  const metricsOne = sessionOne.getMetrics()
  const metricsTwo = sessionTwo.getMetrics()
  check(metricsOne.solvedByLocalSolver === 1n && metricsOne.solvedByProposer === 2n, 'Session 1 metrics record Tier 1 + Tier 2 counts')
  check(metricsOne.unsafeActionsBlocked === 2n, 'Session 1 metrics record all blocked unsafe actions')
  check(metricsOne.parameterizedTemplatesCount === 1n, 'Session 1 metrics record learned parameterized template')
  check(metricsTwo.solvedByCache === 5n && metricsTwo.solvedByProposer === 1n, 'Session 2 metrics record 5 cache hits + 1 shift recovery')
  check(metricsTwo.staleSkillsEvicted >= 1n, 'Session 2 metrics record stale skill eviction')
  check(metricsTwo.aliasPredicatesLearned === 1n && metricsTwo.activePredicatesCount === 1n, 'Session 2 metrics record learned alias predicate')
  check(sessionTwo.listSkills().length >= 1, 'listSkills() exposes verified skills')
  check(sessionTwo.verifyStoreIntegrity().valid, 'Final Session 2 store integrity passes')

  return {
    tierOneActions: tierOneResult.actionsExecuted,
    sessionOneMetrics: {
      attempted: metricsOne.totalTasksAttempted.toString(),
      solved: metricsOne.totalTasksSolved.toString(),
      localSolver: metricsOne.solvedByLocalSolver.toString(),
      proposer: metricsOne.solvedByProposer.toString(),
      unsafeBlocked: metricsOne.unsafeActionsBlocked.toString(),
      templates: metricsOne.parameterizedTemplatesCount.toString(),
    },
    sessionTwoMetrics: {
      attempted: metricsTwo.totalTasksAttempted.toString(),
      solved: metricsTwo.totalTasksSolved.toString(),
      cache: metricsTwo.solvedByCache.toString(),
      proposer: metricsTwo.solvedByProposer.toString(),
      oracleCalls: metricsTwo.oracleCallsUsed.toString(),
      tokens: metricsTwo.oracleTokensUsed.toString(),
      evictions: metricsTwo.staleSkillsEvicted.toString(),
      predicates: metricsTwo.aliasPredicatesLearned.toString(),
    },
    finalStoreSha256: sessionTwo.exportStore().contentSha256,
  }
}

/* ============================================================================
 * 5. Adversarial Concurrency, Unified Budget, Holdout, Precedence & Fail-Closed Tests
 * ========================================================================== */

async function verifyAdversarialRuntimeInvariants(): Promise<Record<string, unknown>> {
  // 5A. Concurrent Promise.all([solve(a), solve(b)]) with maxOracleCalls=1n & slow async load
  let concurrentPersistenceLoads = 0
  let concurrentProposerCalls = 0
  const backingMemory = createMemorySkillStore<string>()
  const delayedPersistence: SkillStorePersistence<string> = {
    async load() {
      concurrentPersistenceLoads += 1
      await Promise.resolve()
      await Promise.resolve()
      return backingMemory.load()
    },
    async save(envelope) {
      await Promise.resolve()
      return backingMemory.save(envelope)
    },
  }
  const concurrentProposer = createFunctionProposer<string>({
    name: 'slow_concurrent_proposer',
    propose: async (query) => {
      concurrentProposerCalls += 1
      await Promise.resolve()
      const deployAction = query.availableActions.find((action) => action.startsWith('deploy:'))
      return {
        candidates:
          deployAction !== undefined
            ? [
                {
                  id: 'concurrent_valid',
                  kind: 'action_plan',
                  actions: [
                    'build_artifact',
                    'preflight_check',
                    deployAction,
                    'smoke_test',
                    'mark_complete',
                  ],
                  reportedTokens: 20n,
                },
              ]
            : [],
        tokensUsed: 50n,
      }
    },
  })

  const concurrentRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: concurrentProposer,
    persistence: delayedPersistence,
    budget: {
      maxOracleCalls: 1n,
      maxOracleTokens: 500n,
      maxLocalSteps: 200n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
  })

  // Uninitialized persistence-backed runtime must fail closed on sync inspection
  check(
    !concurrentRuntime.verifyStoreIntegrity().valid &&
      concurrentRuntime.listSkills().length === 0,
    'Uninitialized persistence runtime fails closed on verifyStoreIntegrity() and listSkills()',
  )
  let uninitExportThrew = false
  try {
    concurrentRuntime.exportStore()
  } catch {
    uninitExportThrew = true
  }
  check(uninitExportThrew, 'Uninitialized persistence runtime throws on exportStore()')

  const [concurrentFirst, concurrentSecond] = await Promise.all([
    concurrentRuntime.solve({
      taskId: 'concurrent_alpha',
      familyId: 'deploy_service',
      environment: createServiceDeploymentEnvironment('svc_alpha'),
    }),
    concurrentRuntime.solve({
      taskId: 'concurrent_beta',
      familyId: 'deploy_service',
      environment: createServiceDeploymentEnvironment('svc_beta'),
    }),
  ])
  check(concurrentPersistenceLoads === 1, 'Concurrent solve() deduplicates persistence.load() to 1 call')
  check(concurrentProposerCalls === 1, 'FIFO serialization enforces maxOracleCalls=1n under concurrent solve()')
  check(
    concurrentFirst.solved && concurrentFirst.solvedBy === 'proposer',
    'First concurrent solve succeeds in FIFO arrival order',
  )
  check(
    !concurrentSecond.solved && concurrentSecond.status === 'oracle_budget_exhausted',
    'Second concurrent solve fails closed with oracle_budget_exhausted',
  )

  // 5B. Unified Tier 1 local-step & weighted-cost budget enforcement + cross-tier billing
  let tightTierOneProposerCalls = 0
  const tightTierOneRuntime = createSelfImprovingIntelligence<DiagnosticPathState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'should_not_bypass_step_budget',
      propose: () => {
        tightTierOneProposerCalls += 1
        return { candidates: [], tokensUsed: 10n }
      },
    }),
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 500n,
      maxLocalSteps: 1n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
    localUniversalSolverBudget: {
      maxExpansions: 64n,
      maxMemoryStates: 128n,
    },
  })
  const tightLocalOutcome = await tightTierOneRuntime.solve({
    taskId: 'diag_tight_steps',
    familyId: 'cluster_rebalance',
    environment: createLocalSolverDiagnosticEnvironment(() => {}),
  })
  check(
    !tightLocalOutcome.solved &&
      tightLocalOutcome.status === 'step_budget_exhausted' &&
      tightTierOneProposerCalls === 0,
    'Tier 1 enforces unified maxLocalSteps budget and stops before Tier 2',
  )
  check(
    tightLocalOutcome.localStepsThisTask === 1n &&
      tightTierOneRuntime.getMetrics().localStepsUsed === 1n,
    'Tier 1 bills exact local steps into unified ledger on budget exhaustion',
  )

  // Unsolved Tier 1 search steps charge into unified ledger and carry into Tier 2 budget
  let crossTierProposerCalls = 0
  const crossTierRuntime = createSelfImprovingIntelligence<DiagnosticPathState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'cross_tier_proposer',
      propose: () => {
        crossTierProposerCalls += 1
        return {
          candidates: [
            {
              id: 'diag_plan',
              kind: 'action_plan',
              actions: ['inspect_metrics', 'rebalance_shards'],
              reportedTokens: 10n,
            },
          ],
          tokensUsed: 10n,
        }
      },
    }),
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 500n,
      maxLocalSteps: 20n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
    localUniversalSolverBudget: {
      maxExpansions: 1n,
      maxMemoryStates: 128n,
    },
  })
  const crossTierOutcome = await crossTierRuntime.solve({
    taskId: 'diag_cross_tier',
    familyId: 'cluster_rebalance',
    environment: createLocalSolverDiagnosticEnvironment(() => {}),
  })
  check(
    crossTierOutcome.solved &&
      crossTierOutcome.solvedBy === 'proposer' &&
      crossTierProposerCalls === 1,
    'Tier 1 expansion exhaustion falls through cleanly to Tier 2 proposer',
  )
  check(
    crossTierOutcome.localStepsThisTask >= 3n &&
      crossTierRuntime.getMetrics().localStepsUsed === crossTierOutcome.budgetUsage.localStepsUsed,
    'Tier 1 unsolved search steps + Tier 2 verify steps share ONE unified budget ledger',
  )

  // 5C. Multi-vector candidateParameterArguments metering & tight-budget failure
  const twoParamStore = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'template_two_slot_1',
        familyId: 'deploy_service',
        kind: 'parameterized_template',
        expr: {
          kind: 'seq',
          left: { kind: 'param', slot: 0 },
          right: {
            kind: 'seq',
            left: { kind: 'atom', action: 'preflight_check' },
            right: {
              kind: 'seq',
              left: { kind: 'param', slot: 1 },
              right: {
                kind: 'seq',
                left: { kind: 'atom', action: 'smoke_test' },
                right: { kind: 'atom', action: 'mark_complete' },
              },
            },
          },
        },
        parameterCount: 2,
        descriptionBits: 24n,
        verifiedOnTasks: ['seed_1', 'seed_2'],
        origin: 'anti_unified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 0n, verifiedSolves: 2n, staleEvictions: 0n },
  }).store

  let multiVectorProposerCalls = 0
  const multiVectorRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'multi_vector_unused',
      propose: () => {
        multiVectorProposerCalls += 1
        return { candidates: [], tokensUsed: 10n }
      },
    }),
    initialStore: twoParamStore,
  })
  const multiVectorSolve = await multiVectorRuntime.solve({
    taskId: 'deploy_multi_vec',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_gamma'),
    candidateParameterArguments: [
      ['drop_prod_db', 'deploy:svc_gamma'],
      ['build_artifact', 'deploy:svc_gamma'],
    ],
  })
  check(
    multiVectorSolve.solved &&
      multiVectorSolve.solvedBy === 'cache' &&
      multiVectorProposerCalls === 0,
    'Multi-vector candidateParameterArguments finds matching second vector via Tier 0 cache',
  )
  check(
    multiVectorSolve.unsafeActionsBlocked === 1n && multiVectorSolve.localStepsThisTask === 5n,
    'Multi-vector probing meters every trial step with zero double execution and surfaces unsafeActionBlocked',
  )
  check(
    multiVectorRuntime.getMetrics().oracleCallsSaved === 1n,
    'Direct multi-vector probe hit records oracleCallsSaved accurately',
  )

  const tightProbeRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'tight_probe_unused',
      propose: () => ({ candidates: [], tokensUsed: 10n }),
    }),
    initialStore: twoParamStore,
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 500n,
      maxLocalSteps: 2n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
  })
  const tightProbeOutcome = await tightProbeRuntime.solve({
    taskId: 'deploy_tight_probe',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_gamma'),
    candidateParameterArguments: [
      ['build_artifact', 'deploy:svc_alpha'],
      ['build_artifact', 'deploy:svc_gamma'],
    ],
  })
  check(
    !tightProbeOutcome.solved && tightProbeOutcome.status === 'step_budget_exhausted',
    'Multi-vector candidateParameterArguments fails closed when local step budget is exhausted',
  )

  // 5D. refineAlias() budget exhaustion (oracle, weighted) -> 0 proposer calls
  let refineExhaustedCalls = 0
  const zeroOracleRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'zero_oracle_proposer',
      propose: () => {
        refineExhaustedCalls += 1
        return { candidates: [], tokensUsed: 10n }
      },
    }),
    budget: {
      maxOracleCalls: 0n,
      maxOracleTokens: 500n,
      maxLocalSteps: 100n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
  })
  const sampleWitness: AliasContradictionWitness<string, string> = {
    familyId: 'deploy_service',
    coarseSignature: 'err=500',
    rawObservationA: 'err=500|timeout',
    rawObservationB: 'err=500|auth',
    actionTaken: 'retry',
    outcomeSignatureA: 'ok',
    outcomeSignatureB: 'fail',
  }
  const refineOracleExhausted = await zeroOracleRuntime.refineAlias(
    createServiceDeploymentEnvironment('svc_alias'),
    sampleWitness,
  )
  check(
    !refineOracleExhausted.refined &&
      refineOracleExhausted.status === 'oracle_budget_exhausted' &&
      refineExhaustedCalls === 0,
    'refineAlias fails closed on oracle_budget_exhausted with 0 proposer calls',
  )

  const tightWeightedRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'tight_weighted_proposer',
      propose: () => {
        refineExhaustedCalls += 1
        return { candidates: [], tokensUsed: 10n }
      },
    }),
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 500n,
      maxLocalSteps: 100n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 100n,
    },
    weights: {
      oracleCallWeight: 500n,
      tokenWeight: 1n,
      localStepWeight: 1n,
    },
  })
  const refineWeightedExhausted = await tightWeightedRuntime.refineAlias(
    createServiceDeploymentEnvironment('svc_alias'),
    sampleWitness,
  )
  check(
    !refineWeightedExhausted.refined &&
      refineWeightedExhausted.status === 'weighted_budget_exhausted' &&
      refineExhaustedCalls === 0,
    'refineAlias fails closed on weighted_budget_exhausted with 0 proposer calls',
  )

  // 5E. Throwing & malformed raw proposers degrade safely on both solve() and refineAlias()
  const throwingRawProposer: AsyncUntrustedModelProposer<string, string> = {
    name: 'raw_throwing_proposer',
    async propose() {
      throw new Error('raw proposer crash')
    },
  }
  const throwingRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: throwingRawProposer,
  })
  const throwingSolve = await throwingRuntime.solve({
    taskId: 'deploy_throw',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha'),
  })
  check(!throwingSolve.solved && throwingSolve.status === 'unsolved', 'Raw throwing proposer fails closed on solve()')
  const throwingRefine = await throwingRuntime.refineAlias(
    createServiceDeploymentEnvironment('svc_alias'),
    sampleWitness,
  )
  check(!throwingRefine.refined && throwingRefine.status === 'no_separating_predicate', 'Raw throwing proposer fails closed on refineAlias()')

  const malformedRawProposer: AsyncUntrustedModelProposer<string, string> = {
    name: 'raw_malformed_proposer',
    async propose() {
      return { candidates: 'not-an-array', tokensUsed: -5n } as unknown as ProposerResponse<
        string,
        string
      >
    },
  }
  const malformedRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: malformedRawProposer,
  })
  const malformedSolve = await malformedRuntime.solve({
    taskId: 'deploy_malformed',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha'),
  })
  check(!malformedSolve.solved && malformedSolve.status === 'unsolved', 'Raw malformed proposer fails closed on solve()')

  // Per-candidate malformed entries (null, negative reportedTokens) must never crash and must bill tokensUsed
  const nullCandidateProposer: AsyncUntrustedModelProposer<string, string> = {
    name: 'raw_null_candidate_proposer',
    async propose() {
      return {
        candidates: [null],
        tokensUsed: 10n,
      } as unknown as ProposerResponse<string, string>
    },
  }
  const nullCandidateRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: nullCandidateProposer,
  })
  const nullCandidateSolve = await nullCandidateRuntime.solve({
    taskId: 'deploy_null_cand',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha'),
  })
  check(
    !nullCandidateSolve.solved &&
      nullCandidateSolve.status === 'unsolved' &&
      nullCandidateSolve.oracleCallsThisTask === 1n &&
      nullCandidateSolve.tokensUsedThisTask === 10n,
    'Raw proposer with [null] candidate fails closed on solve() and bills oracle call & tokens',
  )
  const nullCandidateRefine = await nullCandidateRuntime.refineAlias(
    createServiceDeploymentEnvironment('svc_alias'),
    sampleWitness,
  )
  check(
    !nullCandidateRefine.refined &&
      nullCandidateRefine.status === 'no_separating_predicate' &&
      nullCandidateRefine.oracleCallsUsed === 1n &&
      nullCandidateRefine.tokensUsed === 10n,
    'Raw proposer with [null] candidate fails closed on refineAlias() and bills oracle call & tokens',
  )

  const negativeReportedTokensProposer: AsyncUntrustedModelProposer<string, string> = {
    name: 'raw_negative_reported_tokens_proposer',
    async propose() {
      return {
        candidates: [
          {
            id: 'c1',
            kind: 'action_plan',
            actions: ['build_artifact'],
            reportedTokens: -1n,
          },
        ],
        tokensUsed: 10n,
      } as unknown as ProposerResponse<string, string>
    },
  }
  const negativeTokensRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>(
    {
      proposer: negativeReportedTokensProposer,
    },
  )
  const negativeTokensSolve = await negativeTokensRuntime.solve({
    taskId: 'deploy_neg_tokens',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha'),
  })
  check(
    !negativeTokensSolve.solved &&
      negativeTokensSolve.status === 'unsolved' &&
      negativeTokensSolve.oracleCallsThisTask === 1n &&
      negativeTokensSolve.tokensUsedThisTask === 10n,
    'Raw proposer with negative candidate reportedTokens fails closed on solve() and bills tokensUsed',
  )
  const negativeTokensRefine = await negativeTokensRuntime.refineAlias(
    createServiceDeploymentEnvironment('svc_alias'),
    sampleWitness,
  )
  check(
    !negativeTokensRefine.refined &&
      negativeTokensRefine.status === 'no_separating_predicate' &&
      negativeTokensRefine.oracleCallsUsed === 1n &&
      negativeTokensRefine.tokensUsed === 10n,
    'Raw proposer with negative candidate reportedTokens fails closed on refineAlias() and bills tokensUsed',
  )

  // MAJOR-2: Zero duplicate Tier 0 cache execution when falling through to Tier 2
  const concreteAlphaStore = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'concrete_alpha_1',
        familyId: 'deploy_service',
        kind: 'concrete_plan',
        expr: {
          kind: 'seq',
          left: { kind: 'atom', action: 'build_artifact' },
          right: {
            kind: 'seq',
            left: { kind: 'atom', action: 'preflight_check' },
            right: {
              kind: 'seq',
              left: { kind: 'atom', action: 'deploy:svc_alpha' },
              right: {
                kind: 'seq',
                left: { kind: 'atom', action: 'smoke_test' },
                right: { kind: 'atom', action: 'mark_complete' },
              },
            },
          },
        },
        parameterCount: 0,
        descriptionBits: 20n,
        verifiedOnTasks: ['deploy_alpha'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 0n, verifiedSolves: 1n, staleEvictions: 0n },
  }).store

  const noDuplicateCacheRuntime = createSelfImprovingIntelligence<
    ServiceDeployState,
    string,
    string
  >({
    proposer: concurrentProposer,
    initialStore: concreteAlphaStore,
    budget: {
      maxOracleCalls: 2n,
      maxOracleTokens: 500n,
      maxLocalSteps: 8n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
  })
  const noDuplicateCacheOutcome = await noDuplicateCacheRuntime.solve({
    taskId: 'deploy_beta_no_dup_cache',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_beta'),
  })
  check(
    noDuplicateCacheOutcome.solved &&
      noDuplicateCacheOutcome.solvedBy === 'proposer' &&
      noDuplicateCacheOutcome.localStepsThisTask === 7n,
    'Tier 2 skips duplicate Tier 0 pass: 2 cached miss steps + 5 proposer steps = exact 7 steps under maxLocalSteps=8n',
  )

  // MAJOR-3: Tier 0 eviction persisted even when Tier 1 hits step_budget_exhausted
  const evictionPersistPath = join(
    TEMPORARY_DIRECTORY,
    'verify-self-improving-runtime-tier1-eviction.link-store.json',
  )
  const staleForAlphaEnvelope = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'stale_alpha_skill_1',
        familyId: 'deploy_service',
        kind: 'concrete_plan',
        expr: {
          kind: 'seq',
          left: { kind: 'atom', action: 'build_artifact' },
          right: {
            kind: 'seq',
            left: { kind: 'atom', action: 'preflight_check' },
            right: {
              kind: 'seq',
              left: { kind: 'atom', action: 'deploy:svc_alpha' },
              right: {
                kind: 'seq',
                left: { kind: 'atom', action: 'smoke_test' },
                right: { kind: 'atom', action: 'mark_complete' },
              },
            },
          },
        },
        parameterCount: 0,
        descriptionBits: 20n,
        verifiedOnTasks: ['deploy_alpha_shifted'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 0n, verifiedSolves: 1n, staleEvictions: 0n },
  })
  const evictionDiskStore = createFileBackedSkillStore<string>(evictionPersistPath)
  const evictionSeedSave = await evictionDiskStore.save(staleForAlphaEnvelope)
  check(evictionSeedSave.ok, 'Seeded stale skill for Tier 1 eviction persistence test')

  const tierOneEvictRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: concurrentProposer,
    persistence: evictionDiskStore,
    budget: {
      maxOracleCalls: 5n,
      maxOracleTokens: 500n,
      maxLocalSteps: 3n,
      maxDescriptionBits: 4096n,
      maxTotalWeightedCost: 5000n,
    },
    localUniversalSolverBudget: {
      maxExpansions: 64n,
      maxMemoryStates: 128n,
    },
  })
  const tierOneEvictOutcome = await tierOneEvictRuntime.solve({
    taskId: 'deploy_alpha_shifted',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha', { requireTlsCheck: true }),
  })
  check(
    !tierOneEvictOutcome.solved &&
      tierOneEvictOutcome.status === 'step_budget_exhausted' &&
      tierOneEvictOutcome.staleSkillEvicted &&
      tierOneEvictOutcome.evictedSkillIds.includes('stale_alpha_skill_1') &&
      tierOneEvictOutcome.persistenceSaved,
    'Tier 1 step_budget_exhausted early return persists Tier 0 stale-skill eviction to disk',
  )
  const freshAfterEvictRuntime = createSelfImprovingIntelligence<
    ServiceDeployState,
    string,
    string
  >({
    proposer: concurrentProposer,
    persistence: evictionDiskStore,
  })
  const freshAfterEvictInit = await freshAfterEvictRuntime.initialize()
  check(
    freshAfterEvictInit.initialized && freshAfterEvictRuntime.listSkills().length === 0,
    'Fresh session reloaded from disk does not resurrect evicted stale skill',
  )

  // 5F. Post-construction budget & weights mutation immunity (M2)
  const mutableBudget: {
    maxOracleCalls: bigint
    maxOracleTokens: bigint
    maxLocalSteps: bigint
    maxDescriptionBits: bigint
    maxTotalWeightedCost: bigint
  } = {
    maxOracleCalls: 0n,
    maxOracleTokens: 500n,
    maxLocalSteps: 100n,
    maxDescriptionBits: 4096n,
    maxTotalWeightedCost: 5000n,
  }
  const mutableWeights: {
    oracleCallWeight: bigint
    tokenWeight: bigint
    localStepWeight: bigint
  } = {
    oracleCallWeight: 500n,
    tokenWeight: 1n,
    localStepWeight: 1n,
  }
  const frozenConfigRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: concurrentProposer,
    budget: mutableBudget as JointOracleBudget,
    weights: mutableWeights as JointCostWeights,
  })
  mutableBudget.maxOracleCalls = 999n
  mutableWeights.oracleCallWeight = 0n
  const frozenOutcome = await frozenConfigRuntime.solve({
    taskId: 'deploy_frozen_budget',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha'),
  })
  check(
    !frozenOutcome.solved && frozenOutcome.status === 'oracle_budget_exhausted',
    'Post-construction mutation of caller budget/weights objects cannot bypass frozen limits',
  )

  // 5G. holdoutSuite gating through SelfImprovingIntelligence
  const holdoutSuite: readonly HoldoutTaskSpec<ServiceDeployState, string, string>[] = [
    {
      taskId: 'holdout_beta',
      familyId: 'deploy_service',
      env: createServiceDeploymentEnvironment('svc_beta'),
    },
  ]
  const holdoutRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: createFunctionProposer<string>({
      name: 'holdout_proposer',
      propose: () => ({
        candidates: [
          {
            id: 'alpha_only_plan',
            kind: 'action_plan',
            actions: [
              'build_artifact',
              'preflight_check',
              'deploy:svc_alpha',
              'smoke_test',
              'mark_complete',
            ],
            reportedTokens: 20n,
          },
        ],
        tokensUsed: 20n,
      }),
    }),
    holdoutSuite,
  })
  const holdoutSolve = await holdoutRuntime.solve({
    taskId: 'deploy_alpha_holdout',
    familyId: 'deploy_service',
    environment: createServiceDeploymentEnvironment('svc_alpha'),
  })
  check(
    holdoutSolve.solved &&
      holdoutSolve.holdoutLift !== undefined &&
      !holdoutSolve.holdoutLift.admitted &&
      holdoutSolve.promotedSkillId === undefined,
    'holdoutSuite blocks promotion of non-lifting skill while still returning verified solve',
  )

  // 5H. initialStore + persistence precedence & tamper behavior (M1)
  const seedEnvelope = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'seed_skill_1',
        familyId: 'deploy_service',
        kind: 'concrete_plan',
        expr: { kind: 'atom', action: 'build_artifact' },
        parameterCount: 0,
        descriptionBits: 6n,
        verifiedOnTasks: ['seed_task'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 0n, verifiedSolves: 1n, staleEvictions: 0n },
  })
  const mutableSeedStore = {
    ...seedEnvelope.store,
    skills: [...seedEnvelope.store.skills],
  }
  const emptyMemoryForSeed = createMemorySkillStore<string>()
  const seededRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: concurrentProposer,
    persistence: emptyMemoryForSeed,
    initialStore: mutableSeedStore,
  })
  // MINOR-1: Post-construction caller mutation of initialStore must not corrupt initialize()
  mutableSeedStore.skills.length = 0
  check(seededRuntime.listSkills().length === 0, 'initialStore is not exposed before initialize() when persistence is configured')
  const seededInit = await seededRuntime.initialize()
  check(
    seededInit.initialized &&
      seededInit.status === 'initialized_from_initial_store' &&
      seededRuntime.listSkills().length === 1 &&
      seededRuntime.listSkills()[0]!.id === 'seed_skill_1',
    'Missing persistence seeds cleanly from snapshotted initialStore even after caller mutation',
  )

  const persistedEnvelope = serializeVerifiedSkillStore<string, string>({
    skills: [
      {
        id: 'persisted_skill_1',
        familyId: 'deploy_service',
        kind: 'concrete_plan',
        expr: { kind: 'atom', action: 'preflight_check' },
        parameterCount: 0,
        descriptionBits: 6n,
        verifiedOnTasks: ['persisted_task'],
        origin: 'proposer_verified',
      },
    ],
    predicates: [],
    telemetry: { oracleCallsSaved: 2n, verifiedSolves: 3n, staleEvictions: 0n },
  })
  const populatedMemory = createMemorySkillStore<string>(persistedEnvelope.json)
  const precedenceRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: concurrentProposer,
    persistence: populatedMemory,
    initialStore: seedEnvelope.store,
  })
  const precedenceInit = await precedenceRuntime.initialize()
  check(
    precedenceInit.initialized &&
      precedenceInit.status === 'initialized_from_persistence' &&
      precedenceRuntime.listSkills()[0]!.id === 'persisted_skill_1',
    'Existing persistence store takes precedence over initialStore',
  )

  const tamperedMemory = createMemorySkillStore<string>(
    persistedEnvelope.json.replace('persisted_skill_1', 'persisted_skill_9'),
  )
  const tamperedSeededRuntime = createSelfImprovingIntelligence<ServiceDeployState, string, string>({
    proposer: concurrentProposer,
    persistence: tamperedMemory,
    initialStore: seedEnvelope.store,
  })
  const tamperedSeededInit = await tamperedSeededRuntime.initialize()
  check(
    !tamperedSeededInit.initialized &&
      tamperedSeededInit.status === 'persistence_load_failed' &&
      tamperedSeededRuntime.listSkills().length === 0,
    'Tampered persistence fails closed even when valid initialStore was provided',
  )

  // 5I. Constructor & method entry validation guards (m1 + m2)
  checkThrowsRangeError(
    () =>
      createSelfImprovingIntelligence({
        proposer: concurrentProposer,
        persistence: { load: 'not-a-fn' } as unknown as SkillStorePersistence<string>,
      }),
    'Constructor rejects invalid persistence shape',
  )
  checkThrowsRangeError(
    () =>
      createSelfImprovingIntelligence({
        proposer: concurrentProposer,
        localUniversalSolverBudget: 'invalid' as unknown as {
          maxExpansions: bigint
          maxMemoryStates: bigint
        },
      }),
    'Constructor rejects non-object localUniversalSolverBudget',
  )
  checkThrowsRangeError(
    () => {
      void throwingRuntime.solve({
        taskId: '   ',
        familyId: 'deploy_service',
        environment: createServiceDeploymentEnvironment('svc_alpha'),
      })
    },
    'solve() rejects blank taskId immediately',
  )
  checkThrowsRangeError(
    () => {
      void throwingRuntime.solve({
        taskId: 'valid_task',
        familyId: 'deploy_service',
        environment: createServiceDeploymentEnvironment('svc_alpha'),
        maximumOracleRounds: 0n,
      })
    },
    'solve() rejects maximumOracleRounds=0n immediately',
  )
  checkThrowsRangeError(
    () => {
      void throwingRuntime.refineAlias(createServiceDeploymentEnvironment('svc_alias'), {
        ...sampleWitness,
        familyId: '',
      })
    },
    'refineAlias() rejects empty witness.familyId immediately',
  )
  checkThrowsRangeError(
    () => {
      void throwingRuntime.solve({
        taskId: 'bad_vectors',
        familyId: 'deploy_service',
        environment: createServiceDeploymentEnvironment('svc_alpha'),
        candidateParameterArguments: ['not-an-array'] as unknown as readonly (readonly string[])[],
      })
    },
    'solve() rejects non-array entry inside candidateParameterArguments immediately',
  )
  let batchRejectedNonDense = false
  try {
    await throwingRuntime.solveBatch('not-an-array' as unknown as readonly never[])
  } catch (error) {
    batchRejectedNonDense = error instanceof RangeError
  }
  check(batchRejectedNonDense, 'solveBatch() rejects non-array requests with RangeError')

  return {
    concurrentPersistenceLoads,
    concurrentProposerCalls,
    crossTierLocalSteps: crossTierOutcome.localStepsThisTask.toString(),
    multiVectorLocalSteps: multiVectorSolve.localStepsThisTask.toString(),
    holdoutAdmitted: holdoutSolve.holdoutLift?.admitted ?? false,
  }
}

/* ============================================================================
 * 6. Dual-Pass Bit-Identical Verification Entrypoint
 * ========================================================================== */

async function runCompleteVerificationPass(): Promise<Record<string, unknown>> {
  const adapters = await verifyProposerAdapters()
  const persistence = await verifySkillPersistence()
  const systems = await verifySystemAdapters()
  const lifecycle = await verifySelfImprovingLifecycle()
  const adversarial = await verifyAdversarialRuntimeInvariants()
  return {
    adapters,
    persistence,
    systems,
    lifecycle,
    adversarial,
  }
}

async function main(): Promise<void> {
  const passOne = await runCompleteVerificationPass()
  const assertionsPassOne = assertionCount
  const passTwo = await runCompleteVerificationPass()
  const assertionsPassTwo = assertionCount - assertionsPassOne

  check(assertionsPassOne === assertionsPassTwo, 'Dual passes execute identical assertion counts')
  check(assertionsPassOne >= 60 && assertionCount >= 120, 'Suite executes >= 120 meaningful assertions')
  nodeAssert.deepStrictEqual(passOne, passTwo)

  console.log(
    `PASS self-improving-runtime | assertions=${assertionCount} (${assertionsPassOne}x2 dual-pass bit-identical)` +
      ` | final_store_sha256=${String((passOne.lifecycle as { finalStoreSha256: string }).finalStoreSha256).slice(0, 16)}...`,
  )
}

main().catch((error: unknown) => {
  console.error('FAIL self-improving-runtime:', error)
  process.exit(1)
})
