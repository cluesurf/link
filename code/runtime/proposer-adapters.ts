/**
 * Model- and System-Agnostic Proposer Adapters for Link Theory
 *
 * Plugs any untrusted proposal source (custom callbacks, agent SDKs, symbolic planners,
 * reinforcement-learning policies, local llama.cpp/Ollama/vLLM servers, or hosted HTTP
 * LLM endpoints including OpenAI-compatible, Anthropic Messages, and Google Gemini) into
 * Link's sealed `AsyncUntrustedModelProposer<string, Action>` contract.
 *
 * Security & Purity Invariants:
 * - Fail-closed on every transport, HTTP, callback, or JSON-parsing failure while
 *   preserving accurately billed token usage on partial, safety-blocked, or malformed outputs.
 * - Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 * - Zero external npm dependencies (uses only `../base/*` and global `fetch`).
 * - Bounded iterative JSON extraction, bounded BigInt digit lengths, bounded HTTP body sizes,
 *   and deep-cloned plain-data candidate payloads.
 * - API keys are transmitted strictly in HTTP headers, never in URL query strings.
 */

import {
  type BranchSkillExpr,
} from '../base/branching-parameterized-skills'
import {
  type AsyncUntrustedModelProposer,
  type ObservationPredicateSpec,
  type ProposerCandidate,
  type ProposerQuery,
  type ProposerResponse,
} from '../base/untrusted-proposer-firewall'

/* ============================================================================
 * 1. Shared Types & Defaults
 * ========================================================================== */

export type FetchImplementation = typeof fetch

export interface FunctionProposerOptions<Action> {
  readonly name?: string
  readonly propose: (
    query: ProposerQuery<string, Action>,
  ) => ProposerResponse<string, Action> | Promise<ProposerResponse<string, Action>>
  readonly maximumCandidates?: number
  readonly onError?: (error: unknown) => void
}

export interface FormatProposerPromptOptions {
  readonly domainInstructions?: string
  readonly actionDescriptions?: Readonly<Record<string, string>>
  readonly existingSkillSummaries?: readonly string[]
  readonly maximumFailedAttempts?: number
  readonly maximumCandidates?: number
}

export interface FormattedProposerPrompt {
  readonly systemPrompt: string
  readonly userPrompt: string
}

export interface ParseProposerResponseOptions<Action> {
  readonly maximumTextLength?: number
  readonly maximumCandidates?: number
  readonly maximumRecursionDepth?: number
  readonly maximumAstNodes?: number
  readonly validateAction?: (value: unknown) => value is Action
}

export type ParseProposerResponseStatus =
  | 'ok'
  | 'empty_text'
  | 'text_too_long'
  | 'no_json_object'
  | 'invalid_json'
  | 'invalid_envelope'

export interface ParsedProposerResponse<Action> extends ProposerResponse<string, Action> {
  readonly rejectedCount: number
  readonly parseStatus: ParseProposerResponseStatus
}

export interface TextCompletionRequest<Action = unknown> {
  readonly systemPrompt: string
  readonly userPrompt: string
  readonly query: ProposerQuery<string, Action>
}

export interface TextCompletionResult {
  readonly text: string
  readonly promptTokens?: number | bigint
  readonly completionTokens?: number | bigint
  readonly totalTokens?: number | bigint
}

export interface TextCompletionProposerOptions<Action> {
  readonly name?: string
  readonly complete: (request: TextCompletionRequest<Action>) => Promise<TextCompletionResult>
  readonly promptOptions?: FormatProposerPromptOptions
  readonly parseOptions?: ParseProposerResponseOptions<Action>
  readonly onError?: (error: unknown) => void
}

export interface HttpProposerCommonOptions<Action> {
  readonly model: string
  readonly baseUrl?: string
  readonly name?: string
  readonly temperature?: number
  readonly maximumOutputTokens?: number
  readonly maximumResponseBytes?: number
  readonly extraHeaders?: Readonly<Record<string, string>>
  readonly fetchImplementation?: FetchImplementation
  readonly promptOptions?: FormatProposerPromptOptions
  readonly parseOptions?: ParseProposerResponseOptions<Action>
  readonly onError?: (error: unknown) => void
}

export interface OpenAiCompatibleProposerOptions<Action>
  extends HttpProposerCommonOptions<Action> {
  readonly apiKey?: string
  readonly useJsonResponseFormat?: boolean
}

export interface AnthropicProposerOptions<Action> extends HttpProposerCommonOptions<Action> {
  readonly apiKey: string
  readonly anthropicVersion?: string
}

export interface GeminiProposerOptions<Action> extends HttpProposerCommonOptions<Action> {
  readonly apiKey: string
}

export interface FallbackProposerChainOptions<Action> {
  readonly name?: string
  readonly proposers: readonly AsyncUntrustedModelProposer<string, Action>[]
  readonly maximumCandidates?: number
  readonly onError?: (error: unknown, proposerName: string, proposerIndex: number) => void
}

const DEFAULT_MAXIMUM_TEXT_LENGTH = 262144
const DEFAULT_MAXIMUM_CANDIDATES = 64
const DEFAULT_MAXIMUM_RECURSION_DEPTH = 64
const DEFAULT_MAXIMUM_AST_NODES = 1024
const DEFAULT_MAXIMUM_PROMPT_SERIALIZATION_NODES = 4096
const DEFAULT_MAXIMUM_JSON_EXTRACTION_ATTEMPTS = 16
const DEFAULT_ANTHROPIC_MAXIMUM_OUTPUT_TOKENS = 2048
const MAXIMUM_DECIMAL_BIGINT_DIGITS = 24
const DEFAULT_OPENAI_BASE_URL = 'https://api.openai.com/v1'
const DEFAULT_ANTHROPIC_BASE_URL = 'https://api.anthropic.com'
const DEFAULT_ANTHROPIC_VERSION = '2023-06-01'
const DEFAULT_GEMINI_BASE_URL = 'https://generativelanguage.googleapis.com'
const NON_NEGATIVE_INTEGER_STRING_PATTERN = /^(?:0|[1-9][0-9]*)$/

interface NodeVisitBudget {
  count: number
  readonly maximumNodes: number
}

/* ============================================================================
 * 2. Pure-Discrete Validation, Cloning & Serialization Helpers
 * ========================================================================== */

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) {
    return false
  }
  const prototype = Object.getPrototypeOf(value)
  if (prototype !== Object.prototype && prototype !== null) {
    return false
  }
  if (
    Object.prototype.hasOwnProperty.call(value, '__proto__') ||
    Object.prototype.hasOwnProperty.call(value, 'constructor') ||
    Object.prototype.hasOwnProperty.call(value, 'prototype')
  ) {
    return false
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

function hasExactKeys(record: Record<string, unknown>, expectedKeys: readonly string[]): boolean {
  const actualKeys = Object.keys(record)
  if (actualKeys.length !== expectedKeys.length) {
    return false
  }
  for (let index = 0; index < expectedKeys.length; index += 1) {
    const key = expectedKeys[index]!
    if (!Object.prototype.hasOwnProperty.call(record, key)) {
      return false
    }
  }
  return true
}

function isSafeNonNegativeInteger(value: unknown): value is number {
  return (
    typeof value === 'number' &&
    Number.isSafeInteger(value) &&
    value >= 0 &&
    !Object.is(value, -0)
  )
}

function isSafePositiveInteger(value: unknown): value is number {
  return typeof value === 'number' && Number.isSafeInteger(value) && value >= 1
}

function parseNonNegativeBigInt(value: unknown): bigint | undefined {
  if (typeof value === 'bigint') {
    return value >= 0n ? value : undefined
  }
  if (isSafeNonNegativeInteger(value)) {
    return BigInt(value)
  }
  if (
    typeof value === 'string' &&
    value.length <= MAXIMUM_DECIMAL_BIGINT_DIGITS &&
    NON_NEGATIVE_INTEGER_STRING_PATTERN.test(value)
  ) {
    return BigInt(value)
  }
  return undefined
}

function parseNonNegativeIntegerOrBigInt(value: unknown): bigint | undefined {
  if (typeof value === 'bigint') {
    return value >= 0n ? value : undefined
  }
  if (isSafeNonNegativeInteger(value)) {
    return BigInt(value)
  }
  return undefined
}

function clonePlainJsonValue(
  value: unknown,
  maximumDepth: number,
  budget: NodeVisitBudget,
  depth: number,
): { readonly ok: true; readonly cloned: unknown } | { readonly ok: false } {
  if (depth > maximumDepth) {
    return { ok: false }
  }
  budget.count += 1
  if (budget.count > budget.maximumNodes) {
    return { ok: false }
  }
  if (value === null || typeof value === 'boolean' || typeof value === 'string') {
    return { ok: true, cloned: value }
  }
  if (typeof value === 'number') {
    if (Number.isSafeInteger(value) && !Object.is(value, -0)) {
      return { ok: true, cloned: value }
    }
    return { ok: false }
  }
  if (Array.isArray(value)) {
    const clonedArray: unknown[] = []
    for (let index = 0; index < value.length; index += 1) {
      if (!Object.prototype.hasOwnProperty.call(value, index)) {
        return { ok: false }
      }
      const elementResult = clonePlainJsonValue(value[index], maximumDepth, budget, depth + 1)
      if (!elementResult.ok) {
        return { ok: false }
      }
      clonedArray.push(elementResult.cloned)
    }
    return { ok: true, cloned: clonedArray }
  }
  if (isPlainRecord(value)) {
    const clonedRecord: Record<string, unknown> = {}
    const keys = Object.keys(value)
    for (let index = 0; index < keys.length; index += 1) {
      const key = keys[index]!
      const fieldResult = clonePlainJsonValue(value[key], maximumDepth, budget, depth + 1)
      if (!fieldResult.ok) {
        return { ok: false }
      }
      clonedRecord[key] = fieldResult.cloned
    }
    return { ok: true, cloned: clonedRecord }
  }
  return { ok: false }
}

function serializePromptValue(
  value: unknown,
  depth: number = 0,
  budget: NodeVisitBudget = { count: 0, maximumNodes: DEFAULT_MAXIMUM_PROMPT_SERIALIZATION_NODES },
): string {
  if (depth > DEFAULT_MAXIMUM_RECURSION_DEPTH) {
    return '"[depth_limit]"'
  }
  budget.count += 1
  if (budget.count > budget.maximumNodes) {
    return '"[node_limit]"'
  }
  if (value === null || typeof value === 'boolean' || typeof value === 'string') {
    return JSON.stringify(value)
  }
  if (typeof value === 'bigint') {
    return JSON.stringify(value.toString())
  }
  if (typeof value === 'number') {
    return Number.isSafeInteger(value) ? JSON.stringify(value) : '"[non_integer_number]"'
  }
  if (Array.isArray(value)) {
    const items: string[] = []
    for (let index = 0; index < value.length; index += 1) {
      if (budget.count > budget.maximumNodes) {
        items.push('"[node_limit]"')
        break
      }
      items.push(serializePromptValue(value[index], depth + 1, budget))
    }
    return `[${items.join(', ')}]`
  }
  if (isPlainRecord(value)) {
    const keys = Object.keys(value).sort()
    const entries: string[] = []
    for (let index = 0; index < keys.length; index += 1) {
      if (budget.count > budget.maximumNodes) {
        entries.push('"[truncated]": "[node_limit]"')
        break
      }
      const key = keys[index]!
      const fieldValue = value[key]
      if (fieldValue !== undefined) {
        entries.push(`${JSON.stringify(key)}: ${serializePromptValue(fieldValue, depth + 1, budget)}`)
      }
    }
    return `{${entries.join(', ')}}`
  }
  return JSON.stringify(String(value))
}

function notifyErrorSafely(onError: ((error: unknown) => void) | undefined, error: unknown): void {
  if (onError === undefined) {
    return
  }
  try {
    onError(error)
  } catch {
    // Error hooks must never break fail-closed proposer behavior.
  }
}

function notifyChainErrorSafely(
  onError: ((error: unknown, proposerName: string, proposerIndex: number) => void) | undefined,
  error: unknown,
  proposerName: string,
  proposerIndex: number,
): void {
  if (onError === undefined) {
    return
  }
  try {
    onError(error, proposerName, proposerIndex)
  } catch {
    // Error hooks must never break fail-closed fallback chains.
  }
}

function normalizeBaseUrl(rawBaseUrl: string): string {
  if (typeof rawBaseUrl !== 'string') {
    throw new RangeError('baseUrl must be a string')
  }
  const trimmed = rawBaseUrl.trim()
  if (trimmed.length === 0) {
    throw new RangeError('baseUrl must be a non-empty URL string')
  }
  if (trimmed.includes('?') || trimmed.includes('#')) {
    throw new RangeError('baseUrl must not contain query strings or URL fragments')
  }

  let parsedUrl: URL
  try {
    parsedUrl = new URL(trimmed)
  } catch {
    throw new RangeError(`baseUrl is not a valid URL: '${trimmed}'`)
  }
  if (parsedUrl.protocol !== 'http:' && parsedUrl.protocol !== 'https:') {
    throw new RangeError(`baseUrl protocol must be http: or https: (got '${parsedUrl.protocol}')`)
  }
  if (parsedUrl.search.length > 0 || parsedUrl.hash.length > 0) {
    throw new RangeError('baseUrl must not contain query strings or URL fragments')
  }

  let endIndex = trimmed.length
  while (endIndex > 0 && trimmed[endIndex - 1] === '/') {
    endIndex -= 1
  }
  const normalized = trimmed.slice(0, endIndex)
  if (normalized.length === 0) {
    throw new RangeError('baseUrl must be a non-empty URL string')
  }
  return normalized
}

function validateIntegerTemperature(temperature: number | undefined): number {
  if (temperature === undefined) {
    return 0
  }
  if (!isSafeNonNegativeInteger(temperature)) {
    throw new RangeError('temperature must be a non-negative safe integer')
  }
  return temperature
}

function validateMaximumOutputTokens(maximumOutputTokens: number | undefined): number | undefined {
  if (maximumOutputTokens === undefined) {
    return undefined
  }
  if (!isSafePositiveInteger(maximumOutputTokens)) {
    throw new RangeError('maximumOutputTokens must be a positive safe integer')
  }
  return maximumOutputTokens
}

function resolveMaximumResponseBytes<Action>(options: HttpProposerCommonOptions<Action>): number {
  if (options.maximumResponseBytes !== undefined) {
    if (!isSafePositiveInteger(options.maximumResponseBytes)) {
      throw new RangeError('maximumResponseBytes must be a positive safe integer')
    }
    return options.maximumResponseBytes
  }
  const effectiveMaximumTextLength =
    options.parseOptions?.maximumTextLength !== undefined &&
    isSafePositiveInteger(options.parseOptions.maximumTextLength)
      ? options.parseOptions.maximumTextLength
      : DEFAULT_MAXIMUM_TEXT_LENGTH
  return effectiveMaximumTextLength * 4
}

function mergeRequestHeaders(
  baseHeaders: Readonly<Record<string, string>>,
  extraHeaders: Readonly<Record<string, string>> | undefined,
): Record<string, string> {
  const canonicalEntries = new Map<string, { readonly key: string; readonly value: string }>()
  const baseKeys = Object.keys(baseHeaders)
  for (let index = 0; index < baseKeys.length; index += 1) {
    const key = baseKeys[index]!
    canonicalEntries.set(key.toLowerCase(), { key, value: baseHeaders[key]! })
  }
  if (extraHeaders !== undefined && isPlainRecord(extraHeaders)) {
    const extraKeys = Object.keys(extraHeaders)
    for (let index = 0; index < extraKeys.length; index += 1) {
      const key = extraKeys[index]!
      const headerValue = extraHeaders[key]
      if (typeof headerValue === 'string') {
        canonicalEntries.set(key.toLowerCase(), { key, value: headerValue })
      }
    }
  }
  const merged: Record<string, string> = {}
  for (const entry of canonicalEntries.values()) {
    merged[entry.key] = entry.value
  }
  return merged
}

function resolveFetchImplementation(
  fetchImplementation: FetchImplementation | undefined,
): FetchImplementation {
  if (fetchImplementation !== undefined) {
    return fetchImplementation
  }
  if (typeof globalThis.fetch !== 'function') {
    throw new Error('Global fetch is unavailable; provide fetchImplementation explicitly')
  }
  return globalThis.fetch
}

async function readBoundedJsonResponse(
  response: Response,
  maximumBytes: number,
  providerLabel: string,
): Promise<unknown> {
  const maximumBytesBigInt = BigInt(maximumBytes)
  const contentLengthHeader =
    response.headers !== undefined && typeof response.headers.get === 'function'
      ? response.headers.get('content-length')
      : null
  if (contentLengthHeader !== null) {
    const trimmedLength = contentLengthHeader.trim()
    if (
      NON_NEGATIVE_INTEGER_STRING_PATTERN.test(trimmedLength) &&
      trimmedLength.length > MAXIMUM_DECIMAL_BIGINT_DIGITS
    ) {
      throw new Error(
        `${providerLabel} response Content-Length exceeds maximumResponseBytes (${maximumBytes})`,
      )
    }
    const declaredLength = parseNonNegativeBigInt(trimmedLength)
    if (declaredLength !== undefined && declaredLength > maximumBytesBigInt) {
      throw new Error(
        `${providerLabel} response Content-Length (${declaredLength.toString()}) exceeds maximumResponseBytes (${maximumBytes})`,
      )
    }
  }

  if (
    response.body !== null &&
    response.body !== undefined &&
    typeof response.body.getReader === 'function'
  ) {
    const reader = response.body.getReader()
    const chunks: Buffer[] = []
    let accumulatedBytes = 0
    try {
      while (true) {
        const readResult = await reader.read()
        if (readResult.done) {
          break
        }
        const chunk = readResult.value
        if (chunk !== undefined) {
          const chunkBuffer = Buffer.from(chunk.buffer, chunk.byteOffset, chunk.byteLength)
          accumulatedBytes += chunkBuffer.length
          if (accumulatedBytes > maximumBytes) {
            try {
              await reader.cancel()
            } catch {
              // Best-effort cancellation on oversized response stream.
            }
            throw new Error(
              `${providerLabel} response body exceeded maximumResponseBytes (${maximumBytes})`,
            )
          }
          chunks.push(chunkBuffer)
        }
      }
    } finally {
      try {
        reader.releaseLock()
      } catch {
        // Ignore release errors after cancel/completion.
      }
    }
    const bodyText = Buffer.concat(chunks, accumulatedBytes).toString('utf8')
    return JSON.parse(bodyText) as unknown
  }

  if (typeof response.text === 'function') {
    const rawBodyText = await response.text()
    const bodyByteLength = Buffer.byteLength(rawBodyText, 'utf8')
    if (bodyByteLength > maximumBytes) {
      throw new Error(
        `${providerLabel} response body (${bodyByteLength} bytes) exceeded maximumResponseBytes (${maximumBytes})`,
      )
    }
    return JSON.parse(rawBodyText) as unknown
  }

  const parsedPayload: unknown = await response.json()
  return parsedPayload
}

function runActionValidatorSafely<Action>(
  validateAction: ((candidateAction: unknown) => candidateAction is Action) | undefined,
  value: unknown,
): boolean {
  if (validateAction === undefined) {
    return true
  }
  try {
    return validateAction(value) === true
  } catch {
    return false
  }
}

/* ============================================================================
 * 3. Bounded Iterative JSON Object Extraction & AST Decoders
 * ========================================================================== */

function findBalancedJsonObjectFrom(
  text: string,
  searchStartIndex: number,
): { readonly jsonSlice: string; readonly nextIndex: number } | undefined {
  const length = text.length
  let startIndex = -1
  for (let index = searchStartIndex; index < length; index += 1) {
    if (text[index] === '{') {
      startIndex = index
      break
    }
  }
  if (startIndex === -1) {
    return undefined
  }

  let braceDepth = 0
  let insideString = false
  let escaped = false

  for (let index = startIndex; index < length; index += 1) {
    const character = text[index]!
    if (insideString) {
      if (escaped) {
        escaped = false
        continue
      }
      if (character === '\\') {
        escaped = true
        continue
      }
      if (character === '"') {
        insideString = false
      }
      continue
    }

    if (character === '"') {
      insideString = true
      continue
    }
    if (character === '{') {
      braceDepth += 1
      continue
    }
    if (character === '}') {
      braceDepth -= 1
      if (braceDepth === 0) {
        return {
          jsonSlice: text.slice(startIndex, index + 1),
          nextIndex: index + 1,
        }
      }
    }
  }

  return undefined
}

function extractMarkdownFenceBlocks(text: string): readonly string[] {
  const blocks: string[] = []
  let cursor = 0
  const fenceToken = '```'
  while (cursor < text.length && blocks.length < DEFAULT_MAXIMUM_JSON_EXTRACTION_ATTEMPTS) {
    const openIndex = text.indexOf(fenceToken, cursor)
    if (openIndex === -1) {
      break
    }
    const lineEndIndex = text.indexOf('\n', openIndex + fenceToken.length)
    if (lineEndIndex === -1) {
      break
    }
    const closeIndex = text.indexOf(fenceToken, lineEndIndex + 1)
    if (closeIndex === -1) {
      break
    }
    const body = text.slice(lineEndIndex + 1, closeIndex).trim()
    if (body.length > 0) {
      blocks.push(body)
    }
    cursor = closeIndex + fenceToken.length
  }
  return blocks
}

function parseFirstValidJsonObject(
  text: string,
): { readonly found: boolean; readonly parsed?: unknown; readonly parseFailed: boolean } {
  const candidates: string[] = []
  const fencedBlocks = extractMarkdownFenceBlocks(text)
  for (let index = 0; index < fencedBlocks.length; index += 1) {
    candidates.push(fencedBlocks[index]!)
  }
  candidates.push(text)

  let foundAnyObject = false
  let encounteredParseFailure = false
  let firstValidPlainObject: Record<string, unknown> | undefined

  for (let sourceIndex = 0; sourceIndex < candidates.length; sourceIndex += 1) {
    const sourceText = candidates[sourceIndex]!
    let searchCursor = 0
    for (
      let attempt = 0;
      attempt < DEFAULT_MAXIMUM_JSON_EXTRACTION_ATTEMPTS && searchCursor < sourceText.length;
      attempt += 1
    ) {
      const located = findBalancedJsonObjectFrom(sourceText, searchCursor)
      if (located === undefined) {
        break
      }
      foundAnyObject = true
      try {
        const parsed: unknown = JSON.parse(located.jsonSlice)
        if (isPlainRecord(parsed)) {
          if (isDenseArray(parsed.candidates)) {
            return { found: true, parsed, parseFailed: false }
          }
          if (firstValidPlainObject === undefined) {
            firstValidPlainObject = parsed
          }
        }
      } catch {
        encounteredParseFailure = true
      }
      searchCursor = located.nextIndex
    }
  }

  if (firstValidPlainObject !== undefined) {
    return { found: true, parsed: firstValidPlainObject, parseFailed: false }
  }

  return { found: foundAnyObject, parseFailed: encounteredParseFailure }
}

function decodeObservationPredicateSpec(
  value: unknown,
  maximumDepth: number,
  budget: NodeVisitBudget,
  depth: number,
): ObservationPredicateSpec | undefined {
  if (depth > maximumDepth) {
    return undefined
  }
  budget.count += 1
  if (budget.count > budget.maximumNodes) {
    return undefined
  }
  if (!isPlainRecord(value)) {
    return undefined
  }
  switch (value.kind) {
    case 'equals':
      if (!hasExactKeys(value, ['kind', 'expected']) || typeof value.expected !== 'string') {
        return undefined
      }
      return { kind: 'equals', expected: value.expected }
    case 'contains_token':
      if (!hasExactKeys(value, ['kind', 'token']) || typeof value.token !== 'string') {
        return undefined
      }
      return { kind: 'contains_token', token: value.token }
    case 'slot_equals':
      if (
        !hasExactKeys(value, ['kind', 'slot', 'expected']) ||
        typeof value.slot !== 'string' ||
        value.slot.length === 0 ||
        typeof value.expected !== 'string'
      ) {
        return undefined
      }
      return { kind: 'slot_equals', slot: value.slot, expected: value.expected }
    case 'not': {
      if (!hasExactKeys(value, ['kind', 'inner'])) {
        return undefined
      }
      const inner = decodeObservationPredicateSpec(value.inner, maximumDepth, budget, depth + 1)
      if (inner === undefined) {
        return undefined
      }
      return { kind: 'not', inner }
    }
    case 'and': {
      if (!hasExactKeys(value, ['kind', 'left', 'right'])) {
        return undefined
      }
      const left = decodeObservationPredicateSpec(value.left, maximumDepth, budget, depth + 1)
      const right = decodeObservationPredicateSpec(value.right, maximumDepth, budget, depth + 1)
      if (left === undefined || right === undefined) {
        return undefined
      }
      return { kind: 'and', left, right }
    }
    case 'or': {
      if (!hasExactKeys(value, ['kind', 'left', 'right'])) {
        return undefined
      }
      const left = decodeObservationPredicateSpec(value.left, maximumDepth, budget, depth + 1)
      const right = decodeObservationPredicateSpec(value.right, maximumDepth, budget, depth + 1)
      if (left === undefined || right === undefined) {
        return undefined
      }
      return { kind: 'or', left, right }
    }
    default:
      return undefined
  }
}

function decodeBranchSkillExpression<Action>(
  value: unknown,
  maximumDepth: number,
  budget: NodeVisitBudget,
  depth: number,
  validateAction: ((candidateAction: unknown) => candidateAction is Action) | undefined,
): BranchSkillExpr<string, Action> | undefined {
  if (depth > maximumDepth) {
    return undefined
  }
  budget.count += 1
  if (budget.count > budget.maximumNodes) {
    return undefined
  }
  if (!isPlainRecord(value)) {
    return undefined
  }
  switch (value.kind) {
    case 'atom': {
      if (!hasExactKeys(value, ['kind', 'action'])) {
        return undefined
      }
      const clonedAction = clonePlainJsonValue(value.action, maximumDepth, budget, depth + 1)
      if (!clonedAction.ok) {
        return undefined
      }
      if (!runActionValidatorSafely(validateAction, clonedAction.cloned)) {
        return undefined
      }
      return { kind: 'atom', action: clonedAction.cloned as Action }
    }
    case 'seq': {
      if (!hasExactKeys(value, ['kind', 'left', 'right'])) {
        return undefined
      }
      const left = decodeBranchSkillExpression<Action>(
        value.left,
        maximumDepth,
        budget,
        depth + 1,
        validateAction,
      )
      const right = decodeBranchSkillExpression<Action>(
        value.right,
        maximumDepth,
        budget,
        depth + 1,
        validateAction,
      )
      if (left === undefined || right === undefined) {
        return undefined
      }
      return { kind: 'seq', left, right }
    }
    case 'param':
      if (!hasExactKeys(value, ['kind', 'slot']) || !isSafeNonNegativeInteger(value.slot)) {
        return undefined
      }
      return { kind: 'param', slot: value.slot }
    case 'call':
      if (
        !hasExactKeys(value, ['kind', 'skillIndex']) ||
        !isSafeNonNegativeInteger(value.skillIndex)
      ) {
        return undefined
      }
      return { kind: 'call', skillIndex: value.skillIndex }
    case 'if_obs': {
      if (
        !hasExactKeys(value, ['kind', 'expectedObservation', 'thenBranch', 'elseBranch']) ||
        typeof value.expectedObservation !== 'string'
      ) {
        return undefined
      }
      const thenBranch = decodeBranchSkillExpression<Action>(
        value.thenBranch,
        maximumDepth,
        budget,
        depth + 1,
        validateAction,
      )
      const elseBranch = decodeBranchSkillExpression<Action>(
        value.elseBranch,
        maximumDepth,
        budget,
        depth + 1,
        validateAction,
      )
      if (thenBranch === undefined || elseBranch === undefined) {
        return undefined
      }
      return {
        kind: 'if_obs',
        expectedObservation: value.expectedObservation,
        thenBranch,
        elseBranch,
      }
    }
    case 'while_fuel': {
      if (
        !hasExactKeys(value, ['kind', 'guardObservation', 'maxIterations', 'body']) ||
        typeof value.guardObservation !== 'string'
      ) {
        return undefined
      }
      const maxIterations = parseNonNegativeBigInt(value.maxIterations)
      if (maxIterations === undefined) {
        return undefined
      }
      const body = decodeBranchSkillExpression<Action>(
        value.body,
        maximumDepth,
        budget,
        depth + 1,
        validateAction,
      )
      if (body === undefined) {
        return undefined
      }
      return {
        kind: 'while_fuel',
        guardObservation: value.guardObservation,
        maxIterations,
        body,
      }
    }
    default:
      return undefined
  }
}

function decodeActionList<Action>(
  value: unknown,
  maximumDepth: number,
  budget: NodeVisitBudget,
  validateAction: ((candidateAction: unknown) => candidateAction is Action) | undefined,
): readonly Action[] | undefined {
  if (!isDenseArray(value)) {
    return undefined
  }
  const actions: Action[] = []
  for (let index = 0; index < value.length; index += 1) {
    const clonedItem = clonePlainJsonValue(value[index], maximumDepth, budget, 1)
    if (!clonedItem.ok) {
      return undefined
    }
    if (!runActionValidatorSafely(validateAction, clonedItem.cloned)) {
      return undefined
    }
    actions.push(clonedItem.cloned as Action)
  }
  return actions
}

function decodeCandidate<Action>(
  rawCandidate: unknown,
  maximumDepth: number,
  maximumAstNodes: number,
  validateAction: ((candidateAction: unknown) => candidateAction is Action) | undefined,
): ProposerCandidate<string, Action> | undefined {
  if (!isPlainRecord(rawCandidate)) {
    return undefined
  }
  if (typeof rawCandidate.id !== 'string' || rawCandidate.id.trim().length === 0) {
    return undefined
  }

  let reportedTokens = 0n
  if (rawCandidate.reportedTokens !== undefined) {
    const parsedTokens = parseNonNegativeBigInt(rawCandidate.reportedTokens)
    if (parsedTokens === undefined) {
      return undefined
    }
    reportedTokens = parsedTokens
  }

  const budget: NodeVisitBudget = { count: 0, maximumNodes: maximumAstNodes }

  switch (rawCandidate.kind) {
    case 'action_plan': {
      const actions = decodeActionList<Action>(
        rawCandidate.actions,
        maximumDepth,
        budget,
        validateAction,
      )
      if (actions === undefined) {
        return undefined
      }
      return {
        id: rawCandidate.id,
        kind: 'action_plan',
        actions,
        reportedTokens,
      }
    }
    case 'branch_skill': {
      const skill = decodeBranchSkillExpression<Action>(
        rawCandidate.skill,
        maximumDepth,
        budget,
        0,
        validateAction,
      )
      if (skill === undefined) {
        return undefined
      }
      if (rawCandidate.skillArgs !== undefined) {
        const skillArgs = decodeActionList<Action>(
          rawCandidate.skillArgs,
          maximumDepth,
          budget,
          validateAction,
        )
        if (skillArgs === undefined) {
          return undefined
        }
        return {
          id: rawCandidate.id,
          kind: 'branch_skill',
          skill,
          skillArgs,
          reportedTokens,
        }
      }
      return {
        id: rawCandidate.id,
        kind: 'branch_skill',
        skill,
        reportedTokens,
      }
    }
    case 'observation_predicate': {
      const predicateSpec = decodeObservationPredicateSpec(
        rawCandidate.predicateSpec,
        maximumDepth,
        budget,
        0,
      )
      if (predicateSpec === undefined) {
        return undefined
      }
      return {
        id: rawCandidate.id,
        kind: 'observation_predicate',
        predicateSpec,
        reportedTokens,
      }
    }
    default:
      return undefined
  }
}

/* ============================================================================
 * 4. Function Proposer Wrapper
 * ========================================================================== */

/**
 * Wrap any synchronous or asynchronous callback (custom heuristic, planner, SDK,
 * RL policy, or test stub) into a fail-closed `AsyncUntrustedModelProposer<string, Action>`.
 */
export function createFunctionProposer<Action>(
  options: FunctionProposerOptions<Action>,
): AsyncUntrustedModelProposer<string, Action> {
  if (!isPlainRecord(options) || typeof options.propose !== 'function') {
    throw new RangeError('createFunctionProposer requires options.propose to be a function')
  }
  if (
    options.maximumCandidates !== undefined &&
    !isSafePositiveInteger(options.maximumCandidates)
  ) {
    throw new RangeError('maximumCandidates must be a positive safe integer')
  }
  const maximumCandidates = options.maximumCandidates ?? DEFAULT_MAXIMUM_CANDIDATES
  const proposerName =
    typeof options.name === 'string' && options.name.trim().length > 0
      ? options.name.trim()
      : 'function_proposer'

  return {
    name: proposerName,
    async propose(query: ProposerQuery<string, Action>): Promise<ProposerResponse<string, Action>> {
      try {
        const rawResponse = await options.propose(query)
        if (!isPlainRecord(rawResponse)) {
          notifyErrorSafely(
            options.onError,
            new RangeError(`Proposer '${proposerName}' returned a non-object ProposerResponse`),
          )
          return { candidates: [], tokensUsed: 0n }
        }

        const hasValidTokensUsed =
          typeof rawResponse.tokensUsed === 'bigint' && rawResponse.tokensUsed >= 0n
        const preservedTokensUsed = hasValidTokensUsed ? rawResponse.tokensUsed : 0n
        if (!hasValidTokensUsed) {
          notifyErrorSafely(
            options.onError,
            new RangeError(`Proposer '${proposerName}' returned invalid tokensUsed`),
          )
        }

        if (!isDenseArray(rawResponse.candidates)) {
          notifyErrorSafely(
            options.onError,
            new RangeError(`Proposer '${proposerName}' returned a non-array candidates field`),
          )
          return { candidates: [], tokensUsed: preservedTokensUsed }
        }

        const acceptedCandidates: ProposerCandidate<string, Action>[] = []
        for (
          let index = 0;
          index < rawResponse.candidates.length && acceptedCandidates.length < maximumCandidates;
          index += 1
        ) {
          const decoded = decodeCandidate<Action>(
            rawResponse.candidates[index],
            DEFAULT_MAXIMUM_RECURSION_DEPTH,
            DEFAULT_MAXIMUM_AST_NODES,
            undefined,
          )
          if (decoded !== undefined) {
            acceptedCandidates.push(decoded)
          }
        }
        return {
          candidates: acceptedCandidates,
          tokensUsed: preservedTokensUsed,
        }
      } catch (error) {
        notifyErrorSafely(options.onError, error)
        return { candidates: [], tokensUsed: 0n }
      }
    },
  }
}

/* ============================================================================
 * 5. Deterministic Prompt Formatter & Fail-Closed Response Parser
 * ========================================================================== */

/**
 * Deterministically format a `ProposerQuery<string, Action>` into a structured
 * `{ systemPrompt, userPrompt }` pair instructing any text-generating model to emit
 * strict Link candidate JSON.
 */
export function formatProposerPrompt<Action>(
  query: ProposerQuery<string, Action>,
  options: FormatProposerPromptOptions = {},
): FormattedProposerPrompt {
  const systemSections: string[] = [
    'You are an untrusted candidate proposer for a deterministic discrete verification firewall.',
    'Every candidate you propose will be independently checked before acceptance.',
    'Respond ONLY with a single valid JSON object matching this exact top-level schema:',
    '{"candidates": [ ... ]}',
    'Each entry in "candidates" must be one of three shapes:',
    '1. Flat action plan:',
    '   {"id": "plan_1", "kind": "action_plan", "actions": [<action>, ...]}',
    '2. Branching or parameterized skill:',
    '   {"id": "skill_1", "kind": "branch_skill", "skill": <BranchSkillExpr>, "skillArgs": [<action>, ...]}',
    '   where <BranchSkillExpr> is one of:',
    '   - {"kind": "atom", "action": <action>}',
    '   - {"kind": "seq", "left": <expr>, "right": <expr>}',
    '   - {"kind": "param", "slot": <non-negative integer>}',
    '   - {"kind": "call", "skillIndex": <non-negative integer>}',
    '   - {"kind": "if_obs", "expectedObservation": "<string>", "thenBranch": <expr>, "elseBranch": <expr>}',
    '   - {"kind": "while_fuel", "guardObservation": "<string>", "maxIterations": <non-negative integer or integer string>, "body": <expr>}',
    '3. Observation predicate (for resolving aliased observations):',
    '   {"id": "pred_1", "kind": "observation_predicate", "predicateSpec": <ObservationPredicateSpec>}',
    '   where <ObservationPredicateSpec> is one of:',
    '   - {"kind": "equals", "expected": "<string>"}',
    '   - {"kind": "contains_token", "token": "<string>"}',
    '   - {"kind": "slot_equals", "slot": "<string>", "expected": "<string>"}',
    '   - {"kind": "not", "inner": <spec>}',
    '   - {"kind": "and", "left": <spec>, "right": <spec>}',
    '   - {"kind": "or", "left": <spec>, "right": <spec>}',
  ]

  if (options.maximumCandidates !== undefined && isSafePositiveInteger(options.maximumCandidates)) {
    systemSections.push(`Return at most ${options.maximumCandidates} candidates.`)
  }
  if (
    typeof options.domainInstructions === 'string' &&
    options.domainInstructions.trim().length > 0
  ) {
    systemSections.push(`Domain instructions:\n${options.domainInstructions.trim()}`)
  }

  const userLines: string[] = [
    `taskId: ${JSON.stringify(query.taskId)}`,
    `familyId: ${JSON.stringify(query.familyId)}`,
    `initialObservation: ${JSON.stringify(query.initialObservation)}`,
    `remainingOracleBudget: ${query.remainingOracleBudget.toString()}`,
    `availableActions: ${serializePromptValue(query.availableActions)}`,
  ]

  if (options.actionDescriptions !== undefined && isPlainRecord(options.actionDescriptions)) {
    const descriptionKeys = Object.keys(options.actionDescriptions).sort()
    if (descriptionKeys.length > 0) {
      userLines.push('actionDescriptions:')
      for (let index = 0; index < descriptionKeys.length; index += 1) {
        const actionKey = descriptionKeys[index]!
        const description = options.actionDescriptions[actionKey]
        if (typeof description === 'string') {
          userLines.push(`  - ${actionKey}: ${description}`)
        }
      }
    }
  }

  let selectedFailedAttempts = query.failedAttempts
  if (
    options.maximumFailedAttempts !== undefined &&
    isSafeNonNegativeInteger(options.maximumFailedAttempts) &&
    query.failedAttempts.length > options.maximumFailedAttempts
  ) {
    selectedFailedAttempts = query.failedAttempts.slice(
      query.failedAttempts.length - options.maximumFailedAttempts,
    )
  }
  userLines.push(`failedAttempts: ${serializePromptValue(selectedFailedAttempts)}`)

  if (
    typeof query.aliasContradictionSummary === 'string' &&
    query.aliasContradictionSummary.trim().length > 0
  ) {
    userLines.push(`aliasContradictionSummary: ${JSON.stringify(query.aliasContradictionSummary)}`)
    userLines.push(
      'An observation alias contradiction was detected. Include an observation_predicate candidate that strictly separates the aliased raw observations.',
    )
  }

  if (
    options.existingSkillSummaries !== undefined &&
    options.existingSkillSummaries.length > 0
  ) {
    userLines.push('existingSkillSummaries:')
    for (let index = 0; index < options.existingSkillSummaries.length; index += 1) {
      userLines.push(`  - ${options.existingSkillSummaries[index]!}`)
    }
  }

  userLines.push('Return only the JSON object with "candidates".')

  return {
    systemPrompt: systemSections.join('\n'),
    userPrompt: userLines.join('\n'),
  }
}

/**
 * Pure-discrete, fail-closed JSON parser turning arbitrary text output from any model
 * into verified structural `ProposerCandidate<string, Action>[]` entries ready for
 * `ProposerFirewallAgent`.
 */
export function parseProposerResponseText<Action>(
  rawText: string,
  tokensUsed: bigint,
  options: ParseProposerResponseOptions<Action> = {},
): ParsedProposerResponse<Action> {
  const safeTokensUsed = typeof tokensUsed === 'bigint' && tokensUsed >= 0n ? tokensUsed : 0n
  const maximumTextLength =
    options.maximumTextLength !== undefined && isSafePositiveInteger(options.maximumTextLength)
      ? options.maximumTextLength
      : DEFAULT_MAXIMUM_TEXT_LENGTH
  const maximumCandidates =
    options.maximumCandidates !== undefined && isSafePositiveInteger(options.maximumCandidates)
      ? options.maximumCandidates
      : DEFAULT_MAXIMUM_CANDIDATES
  const maximumRecursionDepth =
    options.maximumRecursionDepth !== undefined &&
    isSafePositiveInteger(options.maximumRecursionDepth)
      ? options.maximumRecursionDepth
      : DEFAULT_MAXIMUM_RECURSION_DEPTH
  const maximumAstNodes =
    options.maximumAstNodes !== undefined && isSafePositiveInteger(options.maximumAstNodes)
      ? options.maximumAstNodes
      : DEFAULT_MAXIMUM_AST_NODES

  if (typeof rawText !== 'string' || rawText.trim().length === 0) {
    return {
      candidates: [],
      tokensUsed: safeTokensUsed,
      rejectedCount: 0,
      parseStatus: 'empty_text',
    }
  }
  if (rawText.length > maximumTextLength) {
    return {
      candidates: [],
      tokensUsed: safeTokensUsed,
      rejectedCount: 0,
      parseStatus: 'text_too_long',
    }
  }

  const extracted = parseFirstValidJsonObject(rawText)
  if (!extracted.found) {
    return {
      candidates: [],
      tokensUsed: safeTokensUsed,
      rejectedCount: 0,
      parseStatus: 'no_json_object',
    }
  }
  if (extracted.parsed === undefined) {
    return {
      candidates: [],
      tokensUsed: safeTokensUsed,
      rejectedCount: 0,
      parseStatus: extracted.parseFailed ? 'invalid_json' : 'invalid_envelope',
    }
  }

  const envelope = extracted.parsed
  if (!isPlainRecord(envelope) || !isDenseArray(envelope.candidates)) {
    return {
      candidates: [],
      tokensUsed: safeTokensUsed,
      rejectedCount: 0,
      parseStatus: 'invalid_envelope',
    }
  }

  const acceptedCandidates: ProposerCandidate<string, Action>[] = []
  let rejectedCount = 0

  for (let index = 0; index < envelope.candidates.length; index += 1) {
    if (acceptedCandidates.length >= maximumCandidates) {
      rejectedCount += 1
      continue
    }
    const decoded = decodeCandidate<Action>(
      envelope.candidates[index],
      maximumRecursionDepth,
      maximumAstNodes,
      options.validateAction,
    )
    if (decoded === undefined) {
      rejectedCount += 1
      continue
    }
    acceptedCandidates.push(decoded)
  }

  return {
    candidates: acceptedCandidates,
    tokensUsed: safeTokensUsed,
    rejectedCount,
    parseStatus: 'ok',
  }
}

/* ============================================================================
 * 6. Generic Text-Completion Proposer Wrapper
 * ========================================================================== */

function resolveCompletionTokenCount(result: Readonly<Record<string, unknown>>): bigint {
  const total = parseNonNegativeIntegerOrBigInt(result.totalTokens) ?? 0n
  const prompt = parseNonNegativeIntegerOrBigInt(result.promptTokens) ?? 0n
  const completion = parseNonNegativeIntegerOrBigInt(result.completionTokens) ?? 0n
  const sum = prompt + completion
  return total >= sum ? total : sum
}

/**
 * Wrap any text-generating AI system (OpenAI SDK, Anthropic SDK, Vercel AI SDK,
 * LangChain, local llama.cpp, or custom server) behind a single `complete` callback.
 */
export function createTextCompletionProposer<Action>(
  options: TextCompletionProposerOptions<Action>,
): AsyncUntrustedModelProposer<string, Action> {
  if (!isPlainRecord(options) || typeof options.complete !== 'function') {
    throw new RangeError(
      'createTextCompletionProposer requires options.complete to be a function',
    )
  }
  const proposerName =
    typeof options.name === 'string' && options.name.trim().length > 0
      ? options.name.trim()
      : 'text_completion_proposer'

  return {
    name: proposerName,
    async propose(query: ProposerQuery<string, Action>): Promise<ProposerResponse<string, Action>> {
      let billedTokens = 0n
      try {
        const prompt = formatProposerPrompt<Action>(query, options.promptOptions)
        const result = await options.complete({
          systemPrompt: prompt.systemPrompt,
          userPrompt: prompt.userPrompt,
          query,
        })
        if (!isPlainRecord(result)) {
          notifyErrorSafely(
            options.onError,
            new RangeError(`Proposer '${proposerName}' returned a non-object TextCompletionResult`),
          )
          return { candidates: [], tokensUsed: 0n }
        }
        billedTokens = resolveCompletionTokenCount(result)
        if (typeof result.text !== 'string') {
          notifyErrorSafely(
            options.onError,
            new RangeError(`Proposer '${proposerName}' returned a non-string text field`),
          )
          return { candidates: [], tokensUsed: billedTokens }
        }
        const parsed = parseProposerResponseText<Action>(
          result.text,
          billedTokens,
          options.parseOptions,
        )
        return {
          candidates: parsed.candidates,
          tokensUsed: parsed.tokensUsed,
        }
      } catch (error) {
        notifyErrorSafely(options.onError, error)
        return { candidates: [], tokensUsed: billedTokens }
      }
    },
  }
}

/* ============================================================================
 * 7. Zero-Dependency HTTP Adapters (OpenAI-Compatible, Anthropic, Gemini)
 * ========================================================================== */

function extractOpenAiMessageText(messageContent: unknown): string {
  if (typeof messageContent === 'string') {
    return messageContent
  }
  if (Array.isArray(messageContent)) {
    const parts: string[] = []
    for (let index = 0; index < messageContent.length; index += 1) {
      const block = messageContent[index]
      if (isPlainRecord(block) && block.type === 'text' && typeof block.text === 'string') {
        parts.push(block.text)
      }
    }
    return parts.join('\n')
  }
  return ''
}

/**
 * Zero-dependency HTTP proposer for any OpenAI-compatible `/chat/completions` endpoint
 * (OpenAI, Ollama, vLLM, LM Studio, OpenRouter, Groq, Together, DeepSeek).
 */
export function createOpenAiCompatibleProposer<Action>(
  options: OpenAiCompatibleProposerOptions<Action>,
): AsyncUntrustedModelProposer<string, Action> {
  if (!isPlainRecord(options) || typeof options.model !== 'string' || options.model.trim().length === 0) {
    throw new RangeError('createOpenAiCompatibleProposer requires a non-empty model name')
  }
  const modelName = options.model.trim()
  const baseUrl = normalizeBaseUrl(options.baseUrl ?? DEFAULT_OPENAI_BASE_URL)
  const temperature = validateIntegerTemperature(options.temperature)
  const maximumOutputTokens = validateMaximumOutputTokens(options.maximumOutputTokens)
  const maximumResponseBytes = resolveMaximumResponseBytes(options)
  const proposerName =
    typeof options.name === 'string' && options.name.trim().length > 0
      ? options.name.trim()
      : `openai_compatible:${modelName}`

  return createTextCompletionProposer<Action>({
    name: proposerName,
    promptOptions: options.promptOptions,
    parseOptions: options.parseOptions,
    onError: options.onError,
    async complete(request: TextCompletionRequest<Action>): Promise<TextCompletionResult> {
      const fetchFunction = resolveFetchImplementation(options.fetchImplementation)
      const baseHeaders: Record<string, string> = {
        'content-type': 'application/json',
      }
      if (typeof options.apiKey === 'string' && options.apiKey.length > 0) {
        baseHeaders['authorization'] = `Bearer ${options.apiKey}`
      }
      const headers = mergeRequestHeaders(baseHeaders, options.extraHeaders)

      const requestBody: Record<string, unknown> = {
        model: modelName,
        temperature,
        messages: [
          { role: 'system', content: request.systemPrompt },
          { role: 'user', content: request.userPrompt },
        ],
      }
      if (maximumOutputTokens !== undefined) {
        requestBody['max_tokens'] = maximumOutputTokens
      }
      if (options.useJsonResponseFormat === true) {
        requestBody['response_format'] = { type: 'json_object' }
      }

      const response = await fetchFunction(`${baseUrl}/chat/completions`, {
        method: 'POST',
        headers,
        body: JSON.stringify(requestBody),
      })
      if (!response.ok) {
        throw new Error(`OpenAI-compatible endpoint returned HTTP ${response.status}`)
      }

      const payload = await readBoundedJsonResponse(
        response,
        maximumResponseBytes,
        'OpenAI-compatible',
      )
      if (!isPlainRecord(payload)) {
        throw new Error('OpenAI-compatible response payload is not a JSON object')
      }

      let promptTokens: number | undefined
      let completionTokens: number | undefined
      let totalTokens: number | undefined
      if (isPlainRecord(payload.usage)) {
        if (isSafeNonNegativeInteger(payload.usage.prompt_tokens)) {
          promptTokens = payload.usage.prompt_tokens
        }
        if (isSafeNonNegativeInteger(payload.usage.completion_tokens)) {
          completionTokens = payload.usage.completion_tokens
        }
        if (isSafeNonNegativeInteger(payload.usage.total_tokens)) {
          totalTokens = payload.usage.total_tokens
        }
      }

      if (!Array.isArray(payload.choices) || payload.choices.length === 0) {
        notifyErrorSafely(
          options.onError,
          new Error('OpenAI-compatible response missing choices array'),
        )
        return { text: '', promptTokens, completionTokens, totalTokens }
      }
      const firstChoice = payload.choices[0]
      if (!isPlainRecord(firstChoice) || !isPlainRecord(firstChoice.message)) {
        notifyErrorSafely(
          options.onError,
          new Error('OpenAI-compatible response missing choices[0].message'),
        )
        return { text: '', promptTokens, completionTokens, totalTokens }
      }
      const text = extractOpenAiMessageText(firstChoice.message.content)

      return { text, promptTokens, completionTokens, totalTokens }
    },
  })
}

/**
 * Zero-dependency HTTP proposer for Anthropic's `/v1/messages` API.
 */
export function createAnthropicProposer<Action>(
  options: AnthropicProposerOptions<Action>,
): AsyncUntrustedModelProposer<string, Action> {
  if (!isPlainRecord(options) || typeof options.model !== 'string' || options.model.trim().length === 0) {
    throw new RangeError('createAnthropicProposer requires a non-empty model name')
  }
  if (typeof options.apiKey !== 'string') {
    throw new RangeError('createAnthropicProposer requires options.apiKey to be a string')
  }
  if (
    options.anthropicVersion !== undefined &&
    (typeof options.anthropicVersion !== 'string' || options.anthropicVersion.trim().length === 0)
  ) {
    throw new RangeError('anthropicVersion must be a non-empty string when provided')
  }
  const modelName = options.model.trim()
  const baseUrl = normalizeBaseUrl(options.baseUrl ?? DEFAULT_ANTHROPIC_BASE_URL)
  const anthropicVersion =
    options.anthropicVersion !== undefined
      ? options.anthropicVersion.trim()
      : DEFAULT_ANTHROPIC_VERSION
  const temperature = validateIntegerTemperature(options.temperature)
  const maximumOutputTokens =
    validateMaximumOutputTokens(options.maximumOutputTokens) ??
    DEFAULT_ANTHROPIC_MAXIMUM_OUTPUT_TOKENS
  const maximumResponseBytes = resolveMaximumResponseBytes(options)
  const proposerName =
    typeof options.name === 'string' && options.name.trim().length > 0
      ? options.name.trim()
      : `anthropic:${modelName}`

  return createTextCompletionProposer<Action>({
    name: proposerName,
    promptOptions: options.promptOptions,
    parseOptions: options.parseOptions,
    onError: options.onError,
    async complete(request: TextCompletionRequest<Action>): Promise<TextCompletionResult> {
      const fetchFunction = resolveFetchImplementation(options.fetchImplementation)
      const baseHeaders: Record<string, string> = {
        'content-type': 'application/json',
        'anthropic-version': anthropicVersion,
      }
      if (options.apiKey.length > 0) {
        baseHeaders['x-api-key'] = options.apiKey
      }
      const headers = mergeRequestHeaders(baseHeaders, options.extraHeaders)

      const requestBody = {
        model: modelName,
        max_tokens: maximumOutputTokens,
        temperature,
        system: request.systemPrompt,
        messages: [{ role: 'user', content: request.userPrompt }],
      }

      const response = await fetchFunction(`${baseUrl}/v1/messages`, {
        method: 'POST',
        headers,
        body: JSON.stringify(requestBody),
      })
      if (!response.ok) {
        throw new Error(`Anthropic endpoint returned HTTP ${response.status}`)
      }

      const payload = await readBoundedJsonResponse(response, maximumResponseBytes, 'Anthropic')
      if (!isPlainRecord(payload)) {
        throw new Error('Anthropic response payload is not a JSON object')
      }

      let promptTokens: number | undefined
      let completionTokens: number | undefined
      if (isPlainRecord(payload.usage)) {
        if (isSafeNonNegativeInteger(payload.usage.input_tokens)) {
          promptTokens = payload.usage.input_tokens
        }
        if (isSafeNonNegativeInteger(payload.usage.output_tokens)) {
          completionTokens = payload.usage.output_tokens
        }
      }

      if (!Array.isArray(payload.content)) {
        notifyErrorSafely(options.onError, new Error('Anthropic response missing content array'))
        return { text: '', promptTokens, completionTokens }
      }

      const textParts: string[] = []
      for (let index = 0; index < payload.content.length; index += 1) {
        const block = payload.content[index]
        if (isPlainRecord(block) && block.type === 'text' && typeof block.text === 'string') {
          textParts.push(block.text)
        }
      }

      return {
        text: textParts.join('\n'),
        promptTokens,
        completionTokens,
      }
    },
  })
}

/**
 * Zero-dependency HTTP proposer for Google Gemini's `/v1beta/models/<model>:generateContent` API.
 * Transmits `apiKey` strictly in the `x-goog-api-key` header (never in URL query strings).
 */
export function createGeminiProposer<Action>(
  options: GeminiProposerOptions<Action>,
): AsyncUntrustedModelProposer<string, Action> {
  if (!isPlainRecord(options) || typeof options.model !== 'string' || options.model.trim().length === 0) {
    throw new RangeError('createGeminiProposer requires a non-empty model name')
  }
  if (typeof options.apiKey !== 'string') {
    throw new RangeError('createGeminiProposer requires options.apiKey to be a string')
  }
  const modelName = options.model.trim()
  const baseUrl = normalizeBaseUrl(options.baseUrl ?? DEFAULT_GEMINI_BASE_URL)
  const temperature = validateIntegerTemperature(options.temperature)
  const maximumOutputTokens = validateMaximumOutputTokens(options.maximumOutputTokens)
  const maximumResponseBytes = resolveMaximumResponseBytes(options)
  const proposerName =
    typeof options.name === 'string' && options.name.trim().length > 0
      ? options.name.trim()
      : `gemini:${modelName}`

  return createTextCompletionProposer<Action>({
    name: proposerName,
    promptOptions: options.promptOptions,
    parseOptions: options.parseOptions,
    onError: options.onError,
    async complete(request: TextCompletionRequest<Action>): Promise<TextCompletionResult> {
      const fetchFunction = resolveFetchImplementation(options.fetchImplementation)
      const baseHeaders: Record<string, string> = {
        'content-type': 'application/json',
      }
      if (options.apiKey.length > 0) {
        baseHeaders['x-goog-api-key'] = options.apiKey
      }
      const headers = mergeRequestHeaders(baseHeaders, options.extraHeaders)

      const generationConfiguration: Record<string, unknown> = {
        temperature,
      }
      if (maximumOutputTokens !== undefined) {
        generationConfiguration['maxOutputTokens'] = maximumOutputTokens
      }

      const requestBody = {
        systemInstruction: {
          parts: [{ text: request.systemPrompt }],
        },
        contents: [
          {
            role: 'user',
            parts: [{ text: request.userPrompt }],
          },
        ],
        generationConfig: generationConfiguration,
      }

      const endpointUrl = `${baseUrl}/v1beta/models/${encodeURIComponent(modelName)}:generateContent`
      const response = await fetchFunction(endpointUrl, {
        method: 'POST',
        headers,
        body: JSON.stringify(requestBody),
      })
      if (!response.ok) {
        throw new Error(`Gemini endpoint returned HTTP ${response.status}`)
      }

      const payload = await readBoundedJsonResponse(response, maximumResponseBytes, 'Gemini')
      if (!isPlainRecord(payload)) {
        throw new Error('Gemini response payload is not a JSON object')
      }

      let promptTokens: number | undefined
      let completionTokens: number | undefined
      let totalTokens: number | undefined
      if (isPlainRecord(payload.usageMetadata)) {
        if (isSafeNonNegativeInteger(payload.usageMetadata.promptTokenCount)) {
          promptTokens = payload.usageMetadata.promptTokenCount
        }
        if (isSafeNonNegativeInteger(payload.usageMetadata.candidatesTokenCount)) {
          completionTokens = payload.usageMetadata.candidatesTokenCount
        }
        if (isSafeNonNegativeInteger(payload.usageMetadata.totalTokenCount)) {
          totalTokens = payload.usageMetadata.totalTokenCount
        }
      }

      if (!Array.isArray(payload.candidates) || payload.candidates.length === 0) {
        notifyErrorSafely(options.onError, new Error('Gemini response missing candidates array'))
        return { text: '', promptTokens, completionTokens, totalTokens }
      }
      const firstCandidate = payload.candidates[0]
      if (
        !isPlainRecord(firstCandidate) ||
        !isPlainRecord(firstCandidate.content) ||
        !Array.isArray(firstCandidate.content.parts)
      ) {
        notifyErrorSafely(
          options.onError,
          new Error('Gemini response missing candidates[0].content.parts'),
        )
        return { text: '', promptTokens, completionTokens, totalTokens }
      }

      const textParts: string[] = []
      for (let index = 0; index < firstCandidate.content.parts.length; index += 1) {
        const part = firstCandidate.content.parts[index]
        if (isPlainRecord(part) && typeof part.text === 'string') {
          textParts.push(part.text)
        }
      }

      return {
        text: textParts.join('\n'),
        promptTokens,
        completionTokens,
        totalTokens,
      }
    },
  })
}

/* ============================================================================
 * 8. Deterministic Fallback Proposer Chain
 * ========================================================================== */

/**
 * Deterministically compose multiple proposers in priority order (for example:
 * fast local model -> stronger frontier model -> symbolic planner).
 *
 * Sums exact `bigint` `tokensUsed` across every invoked proposer, validates candidate
 * structures before short-circuiting so malformed candidates fall through to the next
 * proposer, and fails closed across throwing proposers.
 */
export function createFallbackProposerChain<Action>(
  options: FallbackProposerChainOptions<Action>,
): AsyncUntrustedModelProposer<string, Action> {
  if (!isPlainRecord(options) || !isDenseArray(options.proposers) || options.proposers.length === 0) {
    throw new RangeError('createFallbackProposerChain requires a non-empty proposers array')
  }
  if (
    options.maximumCandidates !== undefined &&
    !isSafePositiveInteger(options.maximumCandidates)
  ) {
    throw new RangeError('maximumCandidates must be a positive safe integer')
  }
  const maximumCandidates = options.maximumCandidates ?? DEFAULT_MAXIMUM_CANDIDATES
  const chainProposers: readonly AsyncUntrustedModelProposer<string, Action>[] = [...options.proposers]
  for (let index = 0; index < chainProposers.length; index += 1) {
    const entry = chainProposers[index]
    if (!entry || typeof entry.propose !== 'function' || typeof entry.name !== 'string') {
      throw new RangeError(`proposers[${index}] must implement AsyncUntrustedModelProposer`)
    }
  }

  const chainName =
    typeof options.name === 'string' && options.name.trim().length > 0
      ? options.name.trim()
      : `fallback_chain(${chainProposers.map((entry) => entry.name).join('->')})`

  return {
    name: chainName,
    async propose(query: ProposerQuery<string, Action>): Promise<ProposerResponse<string, Action>> {
      let totalTokensUsed = 0n

      for (let index = 0; index < chainProposers.length; index += 1) {
        const proposer = chainProposers[index]!
        try {
          const response = await proposer.propose(query)
          if (!isPlainRecord(response)) {
            notifyChainErrorSafely(
              options.onError,
              new RangeError(`Proposer '${proposer.name}' returned a non-object response`),
              proposer.name,
              index,
            )
            continue
          }
          if (typeof response.tokensUsed === 'bigint' && response.tokensUsed >= 0n) {
            totalTokensUsed += response.tokensUsed
          } else {
            notifyChainErrorSafely(
              options.onError,
              new RangeError(`Proposer '${proposer.name}' returned invalid tokensUsed`),
              proposer.name,
              index,
            )
          }
          if (!isDenseArray(response.candidates)) {
            notifyChainErrorSafely(
              options.onError,
              new RangeError(`Proposer '${proposer.name}' returned a non-array candidates field`),
              proposer.name,
              index,
            )
            continue
          }
          const validatedCandidates: ProposerCandidate<string, Action>[] = []
          for (
            let candidateIndex = 0;
            candidateIndex < response.candidates.length &&
            validatedCandidates.length < maximumCandidates;
            candidateIndex += 1
          ) {
            const decoded = decodeCandidate<Action>(
              response.candidates[candidateIndex],
              DEFAULT_MAXIMUM_RECURSION_DEPTH,
              DEFAULT_MAXIMUM_AST_NODES,
              undefined,
            )
            if (decoded !== undefined) {
              validatedCandidates.push(decoded)
            }
          }
          if (validatedCandidates.length > 0) {
            return {
              candidates: validatedCandidates,
              tokensUsed: totalTokensUsed,
            }
          }
          if (response.candidates.length > 0) {
            notifyChainErrorSafely(
              options.onError,
              new RangeError(
                `Proposer '${proposer.name}' returned only malformed candidates; falling back`,
              ),
              proposer.name,
              index,
            )
          }
        } catch (error) {
          notifyChainErrorSafely(options.onError, error, proposer.name, index)
        }
      }

      return {
        candidates: [],
        tokensUsed: totalTokensUsed,
      }
    },
  }
}
