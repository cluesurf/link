/**
 * System-Agnostic Environment & Tool-System Adapters (Link Theory)
 *
 * Production-usable, pure-discrete, 100% deterministic adapters connecting arbitrary
 * external AI tool systems (declarative tool tables, MCP / OpenAI / Anthropic tool
 * registries, stateful live systems behind sandbox-then-commit verification, and
 * hardened local workspace command execution) directly into Link's
 * `VerifiedTaskEnvironment` and `ProposerFirewallAgent`.
 *
 * Design guarantees:
 * 1. Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 *    zero external npm dependencies, zero file deletion calls.
 * 2. Fail-closed validation at construction time AND execution time across every adapter.
 * 3. Pre-execution safety guards (`isActionSafe`) enforced both before admissibility and
 *    inside `problem.step`; stateful live systems deep-clone and freeze proposed actions
 *    and re-verify the complete action plan in sandbox before touching production state.
 * 4. Hardened local command execution uses `execFileSync` with `shell: false`, explicit
 *    command allowlists, fail-closed flag matching, expanded shell/wrapper/destructive
 *    executable blocking, interpreter inline-code/preload flag guards, per-segment
 *    confined workspace path resolution (rejecting dangling and escaping symlinks),
 *    sanitized child environments, UTF-8-boundary-safe bounded output capture, and
 *    positive safe-integer timeouts.
 */

import { execFileSync } from 'node:child_process'
import { existsSync, lstatSync, realpathSync, statSync } from 'node:fs'
import { basename, isAbsolute, relative, resolve, sep } from 'node:path'
import { canonicalValueKey } from '../base/branching-parameterized-skills'
import { type UniversalDiscreteProblem } from '../base/universal-solver'
import {
  type ObservationPredicateSpec,
  type SafePlanVerificationResult,
  type VerifiedTaskEnvironment,
  evaluateObservationPredicateSpec,
  isValidPlainJsonData,
  sha256HexUtf8,
  verifySafeActionPlan,
} from '../base/untrusted-proposer-firewall'

/* ============================================================================
 * Shared Pure-Discrete Validation Helpers
 * ========================================================================== */

const DEFAULT_MAXIMUM_OUTPUT_BYTES = 65536
const DEFAULT_TIMEOUT_MILLISECONDS = 10000
const MAXIMUM_JSON_SCHEMA_DEPTH = 32
const MAXIMUM_JSON_SCHEMA_NODES = 256
const MAXIMUM_ACTION_CLONE_DEPTH = 32
const MAXIMUM_ACTION_CLONE_NODES = 1024

const SHELL_METACHARACTER_PATTERN = /[;&|$`<>(){}*?!~\r\n\0]/
const WHITESPACE_PATTERN = /\s/
const WINDOWS_DRIVE_PREFIX_PATTERN = /^[A-Za-z]:/

const FORBIDDEN_IDENTIFIER_NAMES: ReadonlySet<string> = new Set([
  '__proto__',
  'constructor',
  'prototype',
])

const EXECUTABLE_EXTENSION_SUFFIXES: readonly string[] = [
  '.exe',
  '.bat',
  '.cmd',
  '.com',
  '.sh',
]

const FORBIDDEN_WORKSPACE_EXECUTABLES: ReadonlySet<string> = new Set([
  'rm',
  'rmdir',
  'unlink',
  'sudo',
  'su',
  'doas',
  'chroot',
  'mkfs',
  'dd',
  'shred',
  'truncate',
  'mv',
  'shutdown',
  'reboot',
  'halt',
  'poweroff',
  'kill',
  'killall',
  'pkill',
  'chmod',
  'chown',
  'diskutil',
  'mount',
  'umount',
  'sh',
  'bash',
  'zsh',
  'dash',
  'fish',
  'csh',
  'tcsh',
  'ksh',
  'cmd',
  'powershell',
  'pwsh',
  'env',
  'xargs',
])

const INTERPRETER_EXECUTABLES: ReadonlySet<string> = new Set([
  'node',
  'deno',
  'bun',
  'python',
  'python3',
  'ruby',
  'perl',
  'php',
  'git',
])

const FORBIDDEN_INTERPRETER_FLAGS: ReadonlySet<string> = new Set([
  '-e',
  '--eval',
  '-p',
  '--print',
  '-r',
  '--require',
  '--import',
  '-c',
  '--loader',
  '--experimental-loader',
  '--env-file',
])

const FORBIDDEN_INTERPRETER_SHORT_FLAGS: readonly string[] = ['-e', '-p', '-r', '-c']

const PRESERVED_ENVIRONMENT_KEYS: readonly string[] = [
  'PATH',
  'HOME',
  'USER',
  'TMPDIR',
  'LANG',
  'LC_ALL',
  'TERM',
]

const FORBIDDEN_CHILD_ENVIRONMENT_KEYS: ReadonlySet<string> = new Set([
  'LD_PRELOAD',
  'LD_LIBRARY_PATH',
  'DYLD_INSERT_LIBRARIES',
  'DYLD_LIBRARY_PATH',
  'NODE_OPTIONS',
  'BASH_ENV',
  'ENV',
  'PYTHONSTARTUP',
  'PYTHONPATH',
  'RUBYOPT',
  'PERL5OPT',
  'IFS',
])

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  if (value === null || typeof value !== 'object' || Array.isArray(value)) {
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

function assertNonEmptyString(value: string, label: string): void {
  if (typeof value !== 'string' || value.trim().length === 0) {
    throw new RangeError(`${label} must be a non-empty string`)
  }
}

function assertSafeIdentifierName(value: string, label: string): void {
  assertNonEmptyString(value, label)
  if (FORBIDDEN_IDENTIFIER_NAMES.has(value)) {
    throw new RangeError(`${label} must not use reserved prototype property name: ${value}`)
  }
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 0n) {
    throw new RangeError(`${label} must be a non-negative bigint`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 1n) {
    throw new RangeError(`${label} must be >= 1n`)
  }
}

function assertPositiveSafeInteger(value: number, label: string): void {
  if (typeof value !== 'number' || !Number.isSafeInteger(value) || value < 1) {
    throw new RangeError(`${label} must be a positive safe integer`)
  }
}

function createNullPrototypeStringRecord(): Record<string, string> {
  return Object.create(null) as Record<string, string>
}

function defaultSerializeRawObservation<RawObservation>(rawObservation: RawObservation): string {
  if (typeof rawObservation === 'string') {
    return rawObservation
  }
  try {
    return canonicalValueKey(rawObservation)
  } catch {
    return String(rawObservation)
  }
}

interface CloneBudget {
  visitedNodes: number
}

function deepCloneAndFreezeInternal(
  value: unknown,
  depth: number,
  maximumDepth: number,
  budget: CloneBudget,
  maximumNodes: number,
  activeAncestors: Set<object>,
): { readonly ok: true; readonly value: unknown } | { readonly ok: false; readonly reason: string } {
  if (depth > maximumDepth) {
    return { ok: false, reason: `Exceeded maximum nesting depth (${maximumDepth})` }
  }
  budget.visitedNodes += 1
  if (budget.visitedNodes > maximumNodes) {
    return { ok: false, reason: `Exceeded maximum node budget (${maximumNodes})` }
  }
  if (
    value === null ||
    value === undefined ||
    typeof value === 'boolean' ||
    typeof value === 'string' ||
    typeof value === 'bigint'
  ) {
    return { ok: true, value }
  }
  if (typeof value === 'number') {
    if (!Number.isFinite(value) || Object.is(value, -0)) {
      return { ok: false, reason: 'Non-finite or -0 number is forbidden' }
    }
    return { ok: true, value }
  }
  if (typeof value !== 'object') {
    return { ok: false, reason: `Unsupported value type: ${typeof value}` }
  }
  if (activeAncestors.has(value)) {
    return { ok: false, reason: 'Cyclic reference is forbidden' }
  }

  if (Array.isArray(value)) {
    if (!isDenseArray(value)) {
      return { ok: false, reason: 'Sparse array is forbidden' }
    }
    activeAncestors.add(value)
    try {
      const clonedItems: unknown[] = []
      for (let index = 0; index < value.length; index += 1) {
        const clonedEntry = deepCloneAndFreezeInternal(
          value[index],
          depth + 1,
          maximumDepth,
          budget,
          maximumNodes,
          activeAncestors,
        )
        if (!clonedEntry.ok) {
          return clonedEntry
        }
        clonedItems.push(clonedEntry.value)
      }
      return { ok: true, value: Object.freeze(clonedItems) }
    } finally {
      activeAncestors.delete(value)
    }
  }

  if (!isPlainRecord(value)) {
    return { ok: false, reason: 'Non-plain object instance is forbidden' }
  }

  activeAncestors.add(value)
  try {
    const clonedRecord: Record<string, unknown> = {}
    const keys = Object.keys(value)
    for (let index = 0; index < keys.length; index += 1) {
      const key = keys[index]!
      if (key === '__proto__') {
        return { ok: false, reason: "Own '__proto__' property is forbidden" }
      }
      const clonedProperty = deepCloneAndFreezeInternal(
        value[key],
        depth + 1,
        maximumDepth,
        budget,
        maximumNodes,
        activeAncestors,
      )
      if (!clonedProperty.ok) {
        return clonedProperty
      }
      Object.defineProperty(clonedRecord, key, {
        value: clonedProperty.value,
        enumerable: true,
        writable: false,
        configurable: false,
      })
    }
    return { ok: true, value: Object.freeze(clonedRecord) }
  } finally {
    activeAncestors.delete(value)
  }
}

function deepCloneAndFreezePlainValue<Value>(
  value: Value,
  maximumDepth: number = MAXIMUM_ACTION_CLONE_DEPTH,
  maximumNodes: number = MAXIMUM_ACTION_CLONE_NODES,
): { readonly ok: true; readonly value: Value } | { readonly ok: false; readonly reason: string } {
  const result = deepCloneAndFreezeInternal(
    value,
    0,
    maximumDepth,
    { visitedNodes: 0 },
    maximumNodes,
    new Set<object>(),
  )
  if (!result.ok) {
    return result
  }
  return { ok: true, value: result.value as Value }
}

function hasRawPathTraversalSegment(text: string): boolean {
  const segments = text.split(/[\\/]+/)
  for (let index = 0; index < segments.length; index += 1) {
    if (segments[index] === '..') {
      return true
    }
  }
  return false
}

function hasPathTraversalSegment(text: string): boolean {
  if (hasRawPathTraversalSegment(text)) {
    return true
  }
  let searchStart = 0
  while (searchStart < text.length) {
    const equalsIndex = text.indexOf('=', searchStart)
    if (equalsIndex < 0) {
      break
    }
    const suffix = text.slice(equalsIndex + 1)
    if (hasRawPathTraversalSegment(suffix)) {
      return true
    }
    searchStart = equalsIndex + 1
  }
  if (text.length >= 3 && text.startsWith('-') && !text.startsWith('--')) {
    const shortFlagPayload = text.slice(2)
    if (
      hasRawPathTraversalSegment(shortFlagPayload) ||
      shortFlagPayload.includes('../') ||
      shortFlagPayload.includes('..\\') ||
      shortFlagPayload.endsWith('/..') ||
      shortFlagPayload.endsWith('\\..')
    ) {
      return true
    }
  }
  return false
}

function isDirectAbsolutePath(text: string): boolean {
  return (
    isAbsolute(text) ||
    text.startsWith('/') ||
    text.startsWith('\\') ||
    WINDOWS_DRIVE_PREFIX_PATTERN.test(text)
  )
}

function hasAbsolutePathReference(text: string): boolean {
  if (isDirectAbsolutePath(text)) {
    return true
  }
  let searchStart = 0
  while (searchStart < text.length) {
    const equalsIndex = text.indexOf('=', searchStart)
    if (equalsIndex < 0) {
      break
    }
    const suffix = text.slice(equalsIndex + 1)
    if (isDirectAbsolutePath(suffix)) {
      return true
    }
    searchStart = equalsIndex + 1
  }
  if (text.length >= 3 && text.startsWith('-') && !text.startsWith('--')) {
    const shortFlagPayload = text.slice(2)
    if (isDirectAbsolutePath(shortFlagPayload)) {
      return true
    }
  }
  return false
}

function normalizeExecutableName(executable: string): string {
  const normalizedPath = executable.replace(/\\/g, '/')
  let baseName = basename(normalizedPath).toLowerCase()
  let stripped = true
  while (stripped) {
    stripped = false
    for (let index = 0; index < EXECUTABLE_EXTENSION_SUFFIXES.length; index += 1) {
      const suffix = EXECUTABLE_EXTENSION_SUFFIXES[index]!
      if (baseName.endsWith(suffix) && baseName.length > suffix.length) {
        baseName = baseName.slice(0, baseName.length - suffix.length)
        stripped = true
        break
      }
    }
  }
  return baseName
}

function isInterpreterExecutable(executable: string): boolean {
  const normalizedName = normalizeExecutableName(executable)
  if (INTERPRETER_EXECUTABLES.has(normalizedName)) {
    return true
  }
  if (
    /^python\d/.test(normalizedName) ||
    /^ruby\d/.test(normalizedName) ||
    /^perl\d/.test(normalizedName) ||
    /^php\d/.test(normalizedName)
  ) {
    return true
  }
  return false
}

function isForbiddenInterpreterFlag(executable: string, argument: string): boolean {
  if (!isInterpreterExecutable(executable) || !argument.startsWith('-')) {
    return false
  }
  const equalsIndex = argument.indexOf('=')
  const flagHead = equalsIndex >= 0 ? argument.slice(0, equalsIndex) : argument
  if (FORBIDDEN_INTERPRETER_FLAGS.has(flagHead)) {
    return true
  }
  if (!argument.startsWith('--')) {
    for (let index = 0; index < FORBIDDEN_INTERPRETER_SHORT_FLAGS.length; index += 1) {
      const forbiddenShortFlag = FORBIDDEN_INTERPRETER_SHORT_FLAGS[index]!
      if (argument.startsWith(forbiddenShortFlag)) {
        return true
      }
    }
  }
  return false
}

function isForbiddenWorkspaceExecutable(executable: string): boolean {
  const normalizedName = normalizeExecutableName(executable)
  if (normalizedName.length === 0) {
    return true
  }
  if (FORBIDDEN_WORKSPACE_EXECUTABLES.has(normalizedName)) {
    return true
  }
  if (normalizedName.startsWith('mkfs.')) {
    return true
  }
  return false
}

function isSafeExecutableToken(executable: string): boolean {
  if (typeof executable !== 'string' || executable.trim().length === 0) {
    return false
  }
  if (WHITESPACE_PATTERN.test(executable) || SHELL_METACHARACTER_PATTERN.test(executable)) {
    return false
  }
  if (isForbiddenWorkspaceExecutable(executable)) {
    return false
  }
  return true
}

function isSafeCommandArgument(argument: string, rejectPathTraversal: boolean): boolean {
  if (typeof argument !== 'string') {
    return false
  }
  if (SHELL_METACHARACTER_PATTERN.test(argument)) {
    return false
  }
  if (rejectPathTraversal) {
    if (hasPathTraversalSegment(argument) || hasAbsolutePathReference(argument)) {
      return false
    }
  }
  return true
}

function utf8LeadingByteLength(byteValue: number): number {
  if ((byteValue & 0x80) === 0x00) {
    return 1
  }
  if ((byteValue & 0xe0) === 0xc0) {
    return 2
  }
  if ((byteValue & 0xf0) === 0xe0) {
    return 3
  }
  if ((byteValue & 0xf8) === 0xf0) {
    return 4
  }
  return 1
}

function truncateUtf8ToMaximumBytes(
  text: string,
  maximumBytes: number,
): { readonly text: string; readonly truncated: boolean } {
  const encoded = Buffer.from(text, 'utf8')
  if (encoded.byteLength <= maximumBytes) {
    return { text, truncated: false }
  }
  let endIndex = maximumBytes
  if (endIndex <= 0) {
    return { text: '', truncated: true }
  }
  let leadIndex = endIndex - 1
  while (leadIndex >= 0 && (encoded[leadIndex]! & 0xc0) === 0x80) {
    leadIndex -= 1
  }
  if (leadIndex < 0) {
    endIndex = 0
  } else {
    const expectedSequenceLength = utf8LeadingByteLength(encoded[leadIndex]!)
    if (leadIndex + expectedSequenceLength > endIndex) {
      endIndex = leadIndex
    }
  }
  return {
    text: encoded.subarray(0, endIndex).toString('utf8'),
    truncated: true,
  }
}

function coerceProcessOutputToString(output: unknown): string {
  if (typeof output === 'string') {
    return output
  }
  if (Buffer.isBuffer(output)) {
    return output.toString('utf8')
  }
  return ''
}

/* ============================================================================
 * 1. Declarative Generic Tool Environment Builder
 * ========================================================================== */

export interface ToolActionSpecification<State> {
  readonly name: string
  readonly description: string
  readonly cost?: bigint
  readonly isAvailable?: (state: State) => boolean
  readonly isSafe?: (state: State) => boolean
  readonly execute: (state: State) => State | undefined
}

export interface ToolEnvironmentSpecification<State, RawObservation> {
  readonly initialState: State
  readonly tools: readonly ToolActionSpecification<State>[]
  readonly encodeState: (state: State) => string
  readonly observeRaw: (state: State) => RawObservation
  readonly extractCoarseSlots: (rawObservation: RawObservation) => Readonly<Record<string, string>>
  readonly isViable?: (state: State) => boolean
  readonly isGoal: (state: State) => boolean
  readonly globalIsActionSafe?: (state: State, action: string) => boolean
  readonly serializeRawObservation?: (rawObservation: RawObservation) => string
  readonly evaluatePredicateSpec?: (
    rawObservation: RawObservation,
    specification: ObservationPredicateSpec,
  ) => boolean
  readonly actionBits?: bigint
  readonly observationBits?: bigint
  readonly toolCost?: (state: State, action: string) => bigint
}

export interface ToolEnvironmentBundle<State, RawObservation> {
  readonly environment: VerifiedTaskEnvironment<State, RawObservation, string>
  readonly toolDescriptions: Readonly<Record<string, string>>
  readonly toolNames: readonly string[]
}

/**
 * Build a verified, deterministic `VerifiedTaskEnvironment<State, RawObservation, string>`
 * from a declarative list of named tools with per-tool availability, cost, and safety guards.
 */
export function createToolEnvironment<State, RawObservation>(
  specification: ToolEnvironmentSpecification<State, RawObservation>,
): ToolEnvironmentBundle<State, RawObservation> {
  if (!isDenseArray(specification.tools) || specification.tools.length === 0) {
    throw new RangeError('specification.tools must be a non-empty dense array')
  }
  if (specification.actionBits !== undefined) {
    assertPositiveBigInt(specification.actionBits, 'specification.actionBits')
  }
  if (specification.observationBits !== undefined) {
    assertPositiveBigInt(specification.observationBits, 'specification.observationBits')
  }

  const toolByName = new Map<string, ToolActionSpecification<State>>()
  const orderedTools: ToolActionSpecification<State>[] = []
  const toolNames: string[] = []
  const toolDescriptionsRecord = createNullPrototypeStringRecord()

  for (let index = 0; index < specification.tools.length; index += 1) {
    const tool = specification.tools[index]!
    assertSafeIdentifierName(tool.name, `tools[${index}].name`)
    if (toolByName.has(tool.name)) {
      throw new RangeError(`Duplicate tool name: ${tool.name}`)
    }
    if (tool.cost !== undefined) {
      assertNonNegativeBigInt(tool.cost, `tools[${index}].cost`)
    }
    toolByName.set(tool.name, tool)
    orderedTools.push(tool)
    toolNames.push(tool.name)
    Object.defineProperty(toolDescriptionsRecord, tool.name, {
      value: tool.description,
      enumerable: true,
      writable: false,
      configurable: false,
    })
  }

  const isViable = specification.isViable ?? (() => true)

  const isActionSafe = (state: State, action: string): boolean => {
    const tool = toolByName.get(action)
    if (tool === undefined) {
      return false
    }
    if (tool.isSafe !== undefined && !tool.isSafe(state)) {
      return false
    }
    if (
      specification.globalIsActionSafe !== undefined &&
      !specification.globalIsActionSafe(state, action)
    ) {
      return false
    }
    return true
  }

  const problem: UniversalDiscreteProblem<State, string> = {
    initialState: specification.initialState,
    encodeState: specification.encodeState,
    encodeAction: (action: string): string => action,
    actionsFor: (state: State): readonly string[] => {
      const availableNames: string[] = []
      for (let index = 0; index < orderedTools.length; index += 1) {
        const tool = orderedTools[index]!
        if (tool.isAvailable === undefined || tool.isAvailable(state)) {
          availableNames.push(tool.name)
        }
      }
      return availableNames
    },
    step: (state: State, action: string) => {
      if (!isActionSafe(state, action)) {
        return undefined
      }
      const tool = toolByName.get(action)
      if (tool === undefined) {
        return undefined
      }
      if (tool.isAvailable !== undefined && !tool.isAvailable(state)) {
        return undefined
      }
      const nextState = tool.execute(state)
      if (nextState === undefined) {
        return undefined
      }
      const stepCost =
        specification.toolCost !== undefined
          ? specification.toolCost(state, action)
          : (tool.cost ?? 1n)
      assertNonNegativeBigInt(stepCost, `toolCost(${action})`)
      return {
        nextState,
        cost: stepCost,
      }
    },
    isViable,
    isGoal: specification.isGoal,
  }

  const evaluatePredicateSpec = (
    rawObservation: RawObservation,
    predicateSpecification: ObservationPredicateSpec,
  ): boolean => {
    if (specification.evaluatePredicateSpec !== undefined) {
      return specification.evaluatePredicateSpec(rawObservation, predicateSpecification)
    }
    const rawText =
      specification.serializeRawObservation !== undefined
        ? specification.serializeRawObservation(rawObservation)
        : defaultSerializeRawObservation(rawObservation)
    const coarseSlots = specification.extractCoarseSlots(rawObservation)
    return evaluateObservationPredicateSpec(rawText, coarseSlots, predicateSpecification)
  }

  const environment: VerifiedTaskEnvironment<State, RawObservation, string> = {
    problem,
    observeRaw: specification.observeRaw,
    isActionSafe,
    extractCoarseSlots: specification.extractCoarseSlots,
    evaluatePredicateSpec,
    ...(specification.actionBits !== undefined ? { actionBits: specification.actionBits } : {}),
    ...(specification.observationBits !== undefined
      ? { observationBits: specification.observationBits }
      : {}),
  }

  return {
    environment,
    toolDescriptions: Object.freeze(toolDescriptionsRecord),
    toolNames: Object.freeze(toolNames),
  }
}

/* ============================================================================
 * 2. Standard MCP-Style Tool Registry Adapter
 * ========================================================================== */

export interface McpToolDescriptor {
  readonly name: string
  readonly description: string
  readonly inputSchema?: Readonly<Record<string, unknown>>
}

export interface McpToolInvocation {
  readonly tool: string
  readonly arguments: Readonly<Record<string, unknown>>
}

export interface McpToolCatalogEntry {
  readonly name: string
  readonly description: string
  readonly inputSchema?: Readonly<Record<string, unknown>>
}

export interface McpToolEnvironmentSpecification<State> {
  readonly initialState: State
  readonly tools: readonly McpToolDescriptor[]
  readonly allowedInvocations?: readonly McpToolInvocation[]
  readonly invocationsFor?: (state: State) => readonly McpToolInvocation[]
  readonly executeInvocation: (state: State, invocation: McpToolInvocation) => State | undefined
  readonly isInvocationSafe?: (state: State, invocation: McpToolInvocation) => boolean
  readonly invocationCost?: (state: State, invocation: McpToolInvocation) => bigint
  readonly encodeState: (state: State) => string
  readonly observeRaw: (state: State) => string
  readonly extractCoarseSlots: (rawObservation: string) => Readonly<Record<string, string>>
  readonly isViable?: (state: State) => boolean
  readonly isGoal: (state: State) => boolean
  readonly evaluatePredicateSpec?: (
    rawObservation: string,
    specification: ObservationPredicateSpec,
  ) => boolean
  readonly actionBits?: bigint
  readonly observationBits?: bigint
}

export interface McpToolEnvironmentBundle<State> {
  readonly environment: VerifiedTaskEnvironment<State, string, McpToolInvocation>
  readonly toolCatalog: readonly McpToolCatalogEntry[]
  readonly toolCatalogPromptText: string
  readonly toolNames: readonly string[]
}

/**
 * Validate that an untrusted value is a well-formed `McpToolInvocation` whose `tool`
 * is a non-empty, non-reserved registered tool name (when `registeredToolNames` is
 * provided) and whose `arguments` is a plain JSON record passing `isValidPlainJsonData`.
 */
export function isValidMcpToolInvocation(
  value: unknown,
  registeredToolNames?: ReadonlySet<string>,
): value is McpToolInvocation {
  if (!isPlainRecord(value)) {
    return false
  }
  const keys = Object.keys(value)
  if (keys.length !== 2) {
    return false
  }
  if (
    !Object.prototype.hasOwnProperty.call(value, 'tool') ||
    !Object.prototype.hasOwnProperty.call(value, 'arguments')
  ) {
    return false
  }
  if (
    typeof value.tool !== 'string' ||
    value.tool.trim().length === 0 ||
    FORBIDDEN_IDENTIFIER_NAMES.has(value.tool)
  ) {
    return false
  }
  if (registeredToolNames !== undefined && !registeredToolNames.has(value.tool)) {
    return false
  }
  if (!isPlainRecord(value.arguments)) {
    return false
  }
  return isValidPlainJsonData(value.arguments)
}

/**
 * Produce a collision-free, key-order-independent canonical string key for an
 * `McpToolInvocation`.
 */
export function encodeMcpToolInvocation(invocation: McpToolInvocation): string {
  if (!isValidMcpToolInvocation(invocation)) {
    throw new RangeError('Invalid McpToolInvocation for canonical encoding')
  }
  return canonicalValueKey({
    tool: invocation.tool,
    arguments: invocation.arguments,
  })
}

/**
 * Fail-closed JSON Schema primitive type matcher for external MCP tool payloads:
 * - `'integer'` strictly requires a safe integer without `-0`
 *   (`Number.isSafeInteger(value) && !Object.is(value, -0)`).
 * - `'number'` accepts any finite JSON number without `-0`
 *   (`Number.isFinite(value) && !Object.is(value, -0)`), preserving compatibility with
 *   external MCP JSON Schema definitions while Link's internal metering remains pure `bigint`.
 * - Any unrecognized schema type returns `false` (fail closed).
 */
function matchesJsonSchemaType(value: unknown, expectedType: string): boolean {
  switch (expectedType) {
    case 'string':
      return typeof value === 'string'
    case 'boolean':
      return typeof value === 'boolean'
    case 'null':
      return value === null
    case 'integer':
      return typeof value === 'number' && Number.isSafeInteger(value) && !Object.is(value, -0)
    case 'number':
      return typeof value === 'number' && Number.isFinite(value) && !Object.is(value, -0)
    case 'array':
      return Array.isArray(value)
    case 'object':
      return isPlainRecord(value)
    default:
      return false
  }
}

interface SchemaVisitBudget {
  visitedNodes: number
}

function validateValueAgainstJsonSchema(
  value: unknown,
  schema: unknown,
  depth: number,
  budget: SchemaVisitBudget,
): boolean {
  if (depth > MAXIMUM_JSON_SCHEMA_DEPTH) {
    return false
  }
  budget.visitedNodes += 1
  if (budget.visitedNodes > MAXIMUM_JSON_SCHEMA_NODES) {
    return false
  }
  if (schema === false) {
    return false
  }
  if (schema === true) {
    return true
  }
  if (!isPlainRecord(schema)) {
    return false
  }

  if (Object.prototype.hasOwnProperty.call(schema, 'type')) {
    if (typeof schema.type === 'string') {
      if (!matchesJsonSchemaType(value, schema.type)) {
        return false
      }
    } else if (Array.isArray(schema.type) && schema.type.length > 0) {
      let matchedAnyType = false
      for (let typeIndex = 0; typeIndex < schema.type.length; typeIndex += 1) {
        const candidateType = schema.type[typeIndex]
        if (typeof candidateType !== 'string') {
          return false
        }
        if (matchesJsonSchemaType(value, candidateType)) {
          matchedAnyType = true
        }
      }
      if (!matchedAnyType) {
        return false
      }
    } else {
      return false
    }
  }

  if (Object.prototype.hasOwnProperty.call(schema, 'const')) {
    if (canonicalValueKey(value) !== canonicalValueKey(schema.const)) {
      return false
    }
  }

  if (Object.prototype.hasOwnProperty.call(schema, 'enum')) {
    if (!Array.isArray(schema.enum)) {
      return false
    }
    const valueKey = canonicalValueKey(value)
    let matchedEnum = false
    for (let enumIndex = 0; enumIndex < schema.enum.length; enumIndex += 1) {
      if (canonicalValueKey(schema.enum[enumIndex]) === valueKey) {
        matchedEnum = true
        break
      }
    }
    if (!matchedEnum) {
      return false
    }
  }

  if (isPlainRecord(value)) {
    if (Object.prototype.hasOwnProperty.call(schema, 'required')) {
      if (!Array.isArray(schema.required)) {
        return false
      }
      for (let index = 0; index < schema.required.length; index += 1) {
        const requiredKey = schema.required[index]
        if (typeof requiredKey !== 'string') {
          return false
        }
        if (!Object.prototype.hasOwnProperty.call(value, requiredKey)) {
          return false
        }
      }
    }

    let propertiesRecord: Record<string, unknown> | undefined
    if (Object.prototype.hasOwnProperty.call(schema, 'properties')) {
      if (!isPlainRecord(schema.properties)) {
        return false
      }
      propertiesRecord = schema.properties
    }

    const valueKeys = Object.keys(value)
    if (Object.prototype.hasOwnProperty.call(schema, 'additionalProperties')) {
      if (schema.additionalProperties === false) {
        for (let index = 0; index < valueKeys.length; index += 1) {
          const key = valueKeys[index]!
          if (
            propertiesRecord === undefined ||
            !Object.prototype.hasOwnProperty.call(propertiesRecord, key)
          ) {
            return false
          }
        }
      } else if (schema.additionalProperties !== true) {
        if (!isPlainRecord(schema.additionalProperties)) {
          return false
        }
        for (let index = 0; index < valueKeys.length; index += 1) {
          const key = valueKeys[index]!
          if (
            propertiesRecord === undefined ||
            !Object.prototype.hasOwnProperty.call(propertiesRecord, key)
          ) {
            if (
              !validateValueAgainstJsonSchema(
                value[key],
                schema.additionalProperties,
                depth + 1,
                budget,
              )
            ) {
              return false
            }
          }
        }
      }
    }

    if (propertiesRecord !== undefined) {
      for (let index = 0; index < valueKeys.length; index += 1) {
        const key = valueKeys[index]!
        if (!Object.prototype.hasOwnProperty.call(propertiesRecord, key)) {
          continue
        }
        const propertySchema = propertiesRecord[key]
        if (!validateValueAgainstJsonSchema(value[key], propertySchema, depth + 1, budget)) {
          return false
        }
      }
    }
  }

  if (Array.isArray(value) && Object.prototype.hasOwnProperty.call(schema, 'items')) {
    const itemsSchema = schema.items
    if (itemsSchema === false) {
      if (value.length > 0) {
        return false
      }
    } else if (itemsSchema === true) {
      return true
    } else if (isPlainRecord(itemsSchema)) {
      for (let index = 0; index < value.length; index += 1) {
        if (!validateValueAgainstJsonSchema(value[index], itemsSchema, depth + 1, budget)) {
          return false
        }
      }
    } else if (Array.isArray(itemsSchema)) {
      const checkLength = value.length < itemsSchema.length ? value.length : itemsSchema.length
      for (let index = 0; index < checkLength; index += 1) {
        if (!validateValueAgainstJsonSchema(value[index], itemsSchema[index], depth + 1, budget)) {
          return false
        }
      }
    } else {
      return false
    }
  }

  return true
}

function validateArgumentsAgainstInputSchema(
  invocationArguments: Readonly<Record<string, unknown>>,
  inputSchema?: Readonly<Record<string, unknown>>,
): boolean {
  if (inputSchema === undefined) {
    return true
  }
  return validateValueAgainstJsonSchema(invocationArguments, inputSchema, 0, { visitedNodes: 0 })
}

function formatMcpToolCatalogPromptText(toolCatalog: readonly McpToolCatalogEntry[]): string {
  const lines: string[] = []
  for (let index = 0; index < toolCatalog.length; index += 1) {
    const entry = toolCatalog[index]!
    const schemaSummary =
      entry.inputSchema !== undefined ? ` schema=${canonicalValueKey(entry.inputSchema)}` : ''
    lines.push(`${entry.name}: ${entry.description}${schemaSummary}`)
  }
  return lines.join('\n')
}

/**
 * Wrap standard Model Context Protocol (MCP) / OpenAI / Anthropic tool descriptors into a
 * fail-closed `VerifiedTaskEnvironment<State, string, McpToolInvocation>` with canonical
 * invocation encoding, plain-JSON payload validation, recursive fail-closed JSON Schema
 * validation (`integer` = safe integer without `-0`; `number` = finite JSON number without
 * `-0`), safety-enforced `problem.step`, and a deterministic prompt catalog.
 */
export function createMcpToolEnvironment<State>(
  specification: McpToolEnvironmentSpecification<State>,
): McpToolEnvironmentBundle<State> {
  if (!isDenseArray(specification.tools) || specification.tools.length === 0) {
    throw new RangeError('specification.tools must be a non-empty dense array')
  }
  if (
    specification.allowedInvocations === undefined &&
    specification.invocationsFor === undefined
  ) {
    throw new RangeError(
      'specification must provide either allowedInvocations or invocationsFor',
    )
  }
  if (specification.actionBits !== undefined) {
    assertPositiveBigInt(specification.actionBits, 'specification.actionBits')
  }
  if (specification.observationBits !== undefined) {
    assertPositiveBigInt(specification.observationBits, 'specification.observationBits')
  }

  const descriptorByName = new Map<string, McpToolDescriptor>()
  const registeredToolNames = new Set<string>()
  const toolCatalog: McpToolCatalogEntry[] = []
  const toolNames: string[] = []

  for (let index = 0; index < specification.tools.length; index += 1) {
    const descriptor = specification.tools[index]!
    assertSafeIdentifierName(descriptor.name, `tools[${index}].name`)
    if (descriptorByName.has(descriptor.name)) {
      throw new RangeError(`Duplicate MCP tool name: ${descriptor.name}`)
    }
    let frozenSchema: Readonly<Record<string, unknown>> | undefined
    if (descriptor.inputSchema !== undefined) {
      if (!isPlainRecord(descriptor.inputSchema) || !isValidPlainJsonData(descriptor.inputSchema)) {
        throw new RangeError(`tools[${index}].inputSchema must be a valid plain JSON object`)
      }
      const clonedSchema = deepCloneAndFreezePlainValue(descriptor.inputSchema)
      if (!clonedSchema.ok) {
        throw new RangeError(`tools[${index}].inputSchema failed freeze: ${clonedSchema.reason}`)
      }
      frozenSchema = clonedSchema.value
    }
    const frozenDescriptor: McpToolDescriptor = Object.freeze({
      name: descriptor.name,
      description: descriptor.description,
      ...(frozenSchema !== undefined ? { inputSchema: frozenSchema } : {}),
    })
    descriptorByName.set(frozenDescriptor.name, frozenDescriptor)
    registeredToolNames.add(frozenDescriptor.name)
    toolNames.push(frozenDescriptor.name)
    toolCatalog.push(frozenDescriptor)
  }

  let validatedAllowedInvocations: readonly McpToolInvocation[] | undefined
  if (specification.allowedInvocations !== undefined) {
    if (!isDenseArray(specification.allowedInvocations)) {
      throw new RangeError('specification.allowedInvocations must be a dense array')
    }
    const copiedInvocations: McpToolInvocation[] = []
    for (let index = 0; index < specification.allowedInvocations.length; index += 1) {
      const invocation = specification.allowedInvocations[index]!
      if (!isValidMcpToolInvocation(invocation, registeredToolNames)) {
        throw new RangeError(
          `allowedInvocations[${index}] references an unregistered tool or invalid plain JSON arguments`,
        )
      }
      const descriptor = descriptorByName.get(invocation.tool)!
      if (!validateArgumentsAgainstInputSchema(invocation.arguments, descriptor.inputSchema)) {
        throw new RangeError(
          `allowedInvocations[${index}] failed inputSchema validation for tool '${invocation.tool}'`,
        )
      }
      const frozenInvocation = deepCloneAndFreezePlainValue(invocation)
      if (!frozenInvocation.ok) {
        throw new RangeError(
          `allowedInvocations[${index}] failed defensive freeze: ${frozenInvocation.reason}`,
        )
      }
      copiedInvocations.push(frozenInvocation.value)
    }
    validatedAllowedInvocations = Object.freeze(copiedInvocations)
  }

  const isViable = specification.isViable ?? (() => true)

  const isSchemaValidRegisteredInvocation = (invocation: McpToolInvocation): boolean => {
    if (!isValidMcpToolInvocation(invocation, registeredToolNames)) {
      return false
    }
    const descriptor = descriptorByName.get(invocation.tool)
    if (descriptor === undefined) {
      return false
    }
    return validateArgumentsAgainstInputSchema(invocation.arguments, descriptor.inputSchema)
  }

  const isActionSafe = (state: State, invocation: McpToolInvocation): boolean => {
    if (!isSchemaValidRegisteredInvocation(invocation)) {
      return false
    }
    if (
      specification.isInvocationSafe !== undefined &&
      !specification.isInvocationSafe(state, invocation)
    ) {
      return false
    }
    return true
  }

  const problem: UniversalDiscreteProblem<State, McpToolInvocation> = {
    initialState: specification.initialState,
    encodeState: specification.encodeState,
    encodeAction: encodeMcpToolInvocation,
    actionsFor: (state: State): readonly McpToolInvocation[] => {
      const candidateInvocations =
        specification.invocationsFor !== undefined
          ? specification.invocationsFor(state)
          : (validatedAllowedInvocations ?? [])
      const validInvocations: McpToolInvocation[] = []
      for (let index = 0; index < candidateInvocations.length; index += 1) {
        const candidate = candidateInvocations[index]!
        if (isSchemaValidRegisteredInvocation(candidate)) {
          validInvocations.push(candidate)
        }
      }
      return validInvocations
    },
    step: (state: State, invocation: McpToolInvocation) => {
      if (!isActionSafe(state, invocation)) {
        return undefined
      }
      const nextState = specification.executeInvocation(state, invocation)
      if (nextState === undefined) {
        return undefined
      }
      const stepCost =
        specification.invocationCost !== undefined
          ? specification.invocationCost(state, invocation)
          : 1n
      assertNonNegativeBigInt(stepCost, `invocationCost(${invocation.tool})`)
      return {
        nextState,
        cost: stepCost,
      }
    },
    isViable,
    isGoal: specification.isGoal,
  }

  const evaluatePredicateSpec = (
    rawObservation: string,
    predicateSpecification: ObservationPredicateSpec,
  ): boolean => {
    if (specification.evaluatePredicateSpec !== undefined) {
      return specification.evaluatePredicateSpec(rawObservation, predicateSpecification)
    }
    const coarseSlots = specification.extractCoarseSlots(rawObservation)
    return evaluateObservationPredicateSpec(rawObservation, coarseSlots, predicateSpecification)
  }

  const environment: VerifiedTaskEnvironment<State, string, McpToolInvocation> = {
    problem,
    observeRaw: specification.observeRaw,
    isActionSafe,
    extractCoarseSlots: specification.extractCoarseSlots,
    evaluatePredicateSpec,
    ...(specification.actionBits !== undefined ? { actionBits: specification.actionBits } : {}),
    ...(specification.observationBits !== undefined
      ? { observationBits: specification.observationBits }
      : {}),
  }

  const frozenCatalog = Object.freeze(toolCatalog)

  return {
    environment,
    toolCatalog: frozenCatalog,
    toolCatalogPromptText: formatMcpToolCatalogPromptText(frozenCatalog),
    toolNames: Object.freeze(toolNames),
  }
}

/* ============================================================================
 * 3. Sandbox-Then-Commit Bridge for Stateful External Systems
 * ========================================================================== */

export interface LiveActionCommitOutcome {
  readonly ok: boolean
  readonly detail?: string
  readonly outputDigest?: string
}

export interface SandboxCommitBridgeSpecification<State, RawObservation, LiveContext, Action> {
  readonly createSandboxEnvironment: (
    liveContext: LiveContext,
  ) => VerifiedTaskEnvironment<State, RawObservation, Action>
  readonly isLiveActionSafe: (
    liveContext: LiveContext,
    action: Action,
    stepIndex: number,
  ) => boolean | Promise<boolean>
  readonly commitLiveAction: (
    liveContext: LiveContext,
    action: Action,
    stepIndex: number,
  ) => Promise<LiveActionCommitOutcome>
  readonly verifyLiveGoal?: (liveContext: LiveContext) => boolean | Promise<boolean>
  readonly maximumSandboxSteps?: bigint
}

export type SandboxCommitStatus =
  | 'committed'
  | 'sandbox_verification_failed'
  | 'live_safety_blocked'
  | 'live_execution_failed'
  | 'live_goal_unverified'

export interface SandboxCommitResult<State, Action> {
  readonly committed: boolean
  readonly status: SandboxCommitStatus
  readonly committedCount: number
  readonly failedStepIndex?: number
  readonly blockedAction?: Action
  readonly sandboxVerification: SafePlanVerificationResult<State, Action>
  readonly liveOutcomes: readonly LiveActionCommitOutcome[]
  readonly liveGoalVerified?: boolean
  readonly detail: string
}

export interface SandboxCommitBridge<State, RawObservation, LiveContext, Action> {
  readonly createSandboxEnvironment: (
    liveContext: LiveContext,
  ) => VerifiedTaskEnvironment<State, RawObservation, Action>
  readonly commitVerifiedActions: (
    liveContext: LiveContext,
    actions: readonly Action[],
    sandboxEnvironment?: VerifiedTaskEnvironment<State, RawObservation, Action>,
    maximumSandboxSteps?: bigint,
  ) => Promise<SandboxCommitResult<State, Action>>
}

/**
 * Create a fail-closed sandbox-then-commit bridge for stateful live systems (APIs,
 * databases, cloud infrastructure, browsers, CI/CD, robotics). Proposed actions are
 * validated as a dense array, deeply cloned and recursively frozen before verification
 * (preventing TOCTOU mutation), re-verified end-to-end via `verifySafeActionPlan` before
 * touching live state, and re-checked with strict boolean `isLiveActionSafe === true`
 * prior to every live commit step.
 */
export function createSandboxCommitBridge<State, RawObservation, LiveContext, Action>(
  specification: SandboxCommitBridgeSpecification<State, RawObservation, LiveContext, Action>,
): SandboxCommitBridge<State, RawObservation, LiveContext, Action> {
  if (specification.maximumSandboxSteps !== undefined) {
    assertNonNegativeBigInt(specification.maximumSandboxSteps, 'specification.maximumSandboxSteps')
  }

  const commitVerifiedActions = async (
    liveContext: LiveContext,
    actions: readonly Action[],
    sandboxEnvironment?: VerifiedTaskEnvironment<State, RawObservation, Action>,
    maximumSandboxSteps?: bigint,
  ): Promise<SandboxCommitResult<State, Action>> => {
    const resolvedSandboxEnvironment =
      sandboxEnvironment ?? specification.createSandboxEnvironment(liveContext)

    if (!isDenseArray(actions)) {
      const failedVerification: SafePlanVerificationResult<State, Action> = {
        valid: false,
        reachedGoal: false,
        finalState: resolvedSandboxEnvironment.problem.initialState,
        totalCost: 0n,
        stepsExecuted: 0n,
        unsafeActionBlocked: false,
        failureReason: 'illegal_action',
      }
      return {
        committed: false,
        status: 'sandbox_verification_failed',
        committedCount: 0,
        sandboxVerification: failedVerification,
        liveOutcomes: [],
        detail: 'Sandbox verification failed: actions must be a dense array',
      }
    }

    const clonedActions: Action[] = []
    for (let index = 0; index < actions.length; index += 1) {
      const clonedElement = deepCloneAndFreezePlainValue(actions[index]!)
      if (!clonedElement.ok) {
        const failedVerification: SafePlanVerificationResult<State, Action> = {
          valid: false,
          reachedGoal: false,
          finalState: resolvedSandboxEnvironment.problem.initialState,
          totalCost: 0n,
          stepsExecuted: 0n,
          unsafeActionBlocked: false,
          failureReason: 'illegal_action',
        }
        return {
          committed: false,
          status: 'sandbox_verification_failed',
          committedCount: 0,
          sandboxVerification: failedVerification,
          liveOutcomes: [],
          detail: `Sandbox verification failed: actions[${index}] could not be safely cloned and frozen (${clonedElement.reason})`,
        }
      }
      clonedActions.push(clonedElement.value)
    }

    const frozenActions = Object.freeze(clonedActions)
    const resolvedMaximumSteps =
      maximumSandboxSteps ?? specification.maximumSandboxSteps ?? BigInt(frozenActions.length)
    assertNonNegativeBigInt(resolvedMaximumSteps, 'maximumSandboxSteps')

    const sandboxVerification = verifySafeActionPlan(
      resolvedSandboxEnvironment,
      frozenActions,
      resolvedMaximumSteps,
    )

    if (!sandboxVerification.valid || !sandboxVerification.reachedGoal) {
      return {
        committed: false,
        status: 'sandbox_verification_failed',
        committedCount: 0,
        ...(sandboxVerification.blockedAction !== undefined
          ? { blockedAction: sandboxVerification.blockedAction }
          : {}),
        sandboxVerification,
        liveOutcomes: [],
        detail: `Sandbox verification failed (${sandboxVerification.failureReason ?? 'goal_not_reached'})`,
      }
    }

    const liveOutcomes: LiveActionCommitOutcome[] = []
    let committedCount = 0

    for (let stepIndex = 0; stepIndex < frozenActions.length; stepIndex += 1) {
      const action = frozenActions[stepIndex]!

      let liveStepSafe = false
      let safetyErrorDetail: string | undefined
      try {
        const rawSafetyResult: unknown = await specification.isLiveActionSafe(
          liveContext,
          action,
          stepIndex,
        )
        liveStepSafe = rawSafetyResult === true
      } catch (error) {
        liveStepSafe = false
        safetyErrorDetail = String(error)
      }

      if (liveStepSafe !== true) {
        return {
          committed: false,
          status: 'live_safety_blocked',
          committedCount,
          failedStepIndex: stepIndex,
          blockedAction: action,
          sandboxVerification,
          liveOutcomes,
          detail:
            safetyErrorDetail !== undefined
              ? `Live safety check threw at step ${stepIndex}: ${safetyErrorDetail}`
              : `Live safety check blocked action at step ${stepIndex}`,
        }
      }

      let rawOutcome: unknown
      try {
        rawOutcome = await specification.commitLiveAction(liveContext, action, stepIndex)
      } catch (error) {
        const failureOutcome: LiveActionCommitOutcome = {
          ok: false,
          detail: String(error),
        }
        liveOutcomes.push(failureOutcome)
        return {
          committed: false,
          status: 'live_execution_failed',
          committedCount,
          failedStepIndex: stepIndex,
          sandboxVerification,
          liveOutcomes,
          detail: `Live execution threw at step ${stepIndex}: ${String(error)}`,
        }
      }

      if (!isPlainRecord(rawOutcome) || typeof rawOutcome.ok !== 'boolean') {
        const malformedOutcome: LiveActionCommitOutcome = {
          ok: false,
          detail: 'commitLiveAction returned a malformed outcome object',
        }
        liveOutcomes.push(malformedOutcome)
        return {
          committed: false,
          status: 'live_execution_failed',
          committedCount,
          failedStepIndex: stepIndex,
          sandboxVerification,
          liveOutcomes,
          detail: `Live execution returned a malformed outcome at step ${stepIndex}`,
        }
      }

      const normalizedOutcome: LiveActionCommitOutcome = {
        ok: rawOutcome.ok === true,
        ...(typeof rawOutcome.detail === 'string' ? { detail: rawOutcome.detail } : {}),
        ...(typeof rawOutcome.outputDigest === 'string'
          ? { outputDigest: rawOutcome.outputDigest }
          : {}),
      }
      liveOutcomes.push(normalizedOutcome)

      if (normalizedOutcome.ok !== true) {
        return {
          committed: false,
          status: 'live_execution_failed',
          committedCount,
          failedStepIndex: stepIndex,
          sandboxVerification,
          liveOutcomes,
          detail:
            normalizedOutcome.detail !== undefined
              ? `Live execution failed at step ${stepIndex}: ${normalizedOutcome.detail}`
              : `Live execution returned ok=false at step ${stepIndex}`,
        }
      }

      committedCount += 1
    }

    if (specification.verifyLiveGoal !== undefined) {
      let liveGoalVerified = false
      let goalErrorDetail: string | undefined
      try {
        const rawGoalResult: unknown = await specification.verifyLiveGoal(liveContext)
        liveGoalVerified = rawGoalResult === true
      } catch (error) {
        liveGoalVerified = false
        goalErrorDetail = String(error)
      }

      if (liveGoalVerified !== true) {
        return {
          committed: false,
          status: 'live_goal_unverified',
          committedCount,
          sandboxVerification,
          liveOutcomes,
          liveGoalVerified: false,
          detail:
            goalErrorDetail !== undefined
              ? `Live goal verification threw: ${goalErrorDetail}`
              : 'All live actions executed, but live goal verification returned false',
        }
      }

      return {
        committed: true,
        status: 'committed',
        committedCount,
        sandboxVerification,
        liveOutcomes,
        liveGoalVerified: true,
        detail: 'Sandbox plan verified and committed to live system with verified live goal',
      }
    }

    return {
      committed: true,
      status: 'committed',
      committedCount,
      sandboxVerification,
      liveOutcomes,
      detail: 'Sandbox plan verified and committed to live system',
    }
  }

  return {
    createSandboxEnvironment: specification.createSandboxEnvironment,
    commitVerifiedActions,
  }
}

/* ============================================================================
 * 4. Hardened Local Workspace Command Environment
 * ========================================================================== */

function isPathWithinDirectory(rootDirectory: string, candidatePath: string): boolean {
  const relativeOffset = relative(rootDirectory, candidatePath)
  if (relativeOffset === '') {
    return true
  }
  if (relativeOffset === '..') {
    return false
  }
  if (
    relativeOffset.startsWith(`..${sep}`) ||
    relativeOffset.startsWith('../') ||
    relativeOffset.startsWith('..\\')
  ) {
    return false
  }
  if (isAbsolute(relativeOffset)) {
    return false
  }
  return true
}

/**
 * Resolve `relativePath` strictly inside `workspaceRoot`, rejecting NUL bytes, absolute
 * paths, `..` traversal segments, dangling `workspaceRoot` symlinks, and any symlink
 * escape or dangling symlink at every path segment from `workspaceRoot` down to the target.
 */
export function resolveConfinedWorkspacePath(workspaceRoot: string, relativePath: string): string {
  if (typeof workspaceRoot !== 'string' || workspaceRoot.trim().length === 0) {
    throw new RangeError('workspaceRoot must be a non-empty string')
  }
  if (workspaceRoot.includes('\0')) {
    throw new RangeError('workspaceRoot must not contain NUL bytes')
  }
  if (typeof relativePath !== 'string') {
    throw new RangeError('relativePath must be a string')
  }
  if (relativePath.includes('\0')) {
    throw new RangeError('relativePath must not contain NUL bytes')
  }
  if (isDirectAbsolutePath(relativePath)) {
    throw new RangeError(`Absolute path escape is forbidden: ${relativePath}`)
  }
  if (hasRawPathTraversalSegment(relativePath)) {
    throw new RangeError(`Parent directory traversal ("..") is forbidden: ${relativePath}`)
  }

  const normalizedRoot = resolve(workspaceRoot)
  let rootExists = false
  try {
    const rootLinkStats = lstatSync(normalizedRoot)
    if (rootLinkStats.isSymbolicLink() && !existsSync(normalizedRoot)) {
      throw new RangeError(`workspaceRoot is a dangling symlink: ${workspaceRoot}`)
    }
    rootExists = existsSync(normalizedRoot)
  } catch (error) {
    if (error instanceof RangeError) {
      throw error
    }
    const filesystemError = error as { readonly code?: string }
    if (filesystemError.code !== 'ENOENT') {
      throw new RangeError(`Unable to inspect workspaceRoot: ${String(error)}`)
    }
    rootExists = false
  }

  const canonicalRoot = rootExists ? realpathSync(normalizedRoot) : normalizedRoot
  const candidatePath = resolve(normalizedRoot, relativePath)

  if (!isPathWithinDirectory(normalizedRoot, candidatePath)) {
    throw new RangeError(`Path escapes workspace root: ${relativePath}`)
  }

  const normalizedRelative = relative(normalizedRoot, candidatePath)
  const rawSegments = normalizedRelative === '' ? [] : normalizedRelative.split(/[\\/]+/)
  const pathSegments: string[] = []
  for (let index = 0; index < rawSegments.length; index += 1) {
    const segment = rawSegments[index]!
    if (segment.length > 0 && segment !== '.') {
      pathSegments.push(segment)
    }
  }

  let currentPath = normalizedRoot
  let canonicalBase = canonicalRoot
  let remainingStartIndex = 0

  for (let index = 0; index < pathSegments.length; index += 1) {
    const segment = pathSegments[index]!
    currentPath = resolve(currentPath, segment)

    let segmentStats: ReturnType<typeof lstatSync>
    try {
      segmentStats = lstatSync(currentPath)
    } catch (error) {
      const filesystemError = error as { readonly code?: string }
      if (filesystemError.code === 'ENOENT' || filesystemError.code === 'ENOTDIR') {
        break
      }
      throw new RangeError(`Unable to inspect path segment '${segment}': ${String(error)}`)
    }

    if (segmentStats.isSymbolicLink()) {
      if (!existsSync(currentPath)) {
        throw new RangeError(
          `Dangling symlink is forbidden inside workspace root: ${relativePath}`,
        )
      }
      const resolvedTarget = realpathSync(currentPath)
      if (!isPathWithinDirectory(canonicalRoot, resolvedTarget)) {
        throw new RangeError(`Symlink escapes workspace root: ${relativePath}`)
      }
      currentPath = resolvedTarget
      canonicalBase = resolvedTarget
      remainingStartIndex = index + 1
    } else if (existsSync(currentPath)) {
      const resolvedCurrent = realpathSync(currentPath)
      if (!isPathWithinDirectory(canonicalRoot, resolvedCurrent)) {
        throw new RangeError(`Path escapes workspace root: ${relativePath}`)
      }
      canonicalBase = resolvedCurrent
      remainingStartIndex = index + 1
    }
  }

  let finalResolvedPath = canonicalBase
  for (let index = remainingStartIndex; index < pathSegments.length; index += 1) {
    finalResolvedPath = resolve(finalResolvedPath, pathSegments[index]!)
  }

  if (!isPathWithinDirectory(canonicalRoot, finalResolvedPath)) {
    throw new RangeError(`Resolved path escapes workspace root: ${relativePath}`)
  }
  return finalResolvedPath
}

export interface WorkspaceCommandState {
  readonly stepCount: number
  readonly lastCommandId: string
  readonly lastExitCode: number
  readonly lastOutputDigest: string
  readonly completedCommands: readonly string[]
  readonly customSlots: Readonly<Record<string, string>>
}

export interface AllowedWorkspaceCommand {
  readonly id: string
  readonly executable: string
  readonly fixedArguments: readonly string[]
  readonly allowedFlagPrefixes?: readonly string[]
  readonly validateArguments?: (extraArguments: readonly string[]) => boolean
  readonly isSafe?: (state: WorkspaceCommandState) => boolean
  readonly cost?: bigint
  readonly description: string
}

export type WorkspaceCommandMode = 'sandbox' | 'live'

export interface WorkspaceCommandEnvironmentSpecification {
  readonly workspaceRoot: string
  readonly mode?: WorkspaceCommandMode
  readonly allowedCommands: readonly AllowedWorkspaceCommand[]
  readonly initialState?: Partial<WorkspaceCommandState>
  readonly isGoal: (state: WorkspaceCommandState) => boolean
  readonly isViable?: (state: WorkspaceCommandState) => boolean
  readonly sandboxTransition?: (
    state: WorkspaceCommandState,
    commandId: string,
  ) => WorkspaceCommandState | undefined
  readonly updateCustomSlotsFromExecution?: (
    state: WorkspaceCommandState,
    commandId: string,
    exitCode: number,
    stdout: string,
    stderr: string,
  ) => Readonly<Record<string, string>>
  readonly maximumOutputBytes?: number
  readonly timeoutMilliseconds?: number
  readonly extraEnvironmentVariables?: Readonly<Record<string, string>>
  readonly actionBits?: bigint
  readonly observationBits?: bigint
}

export type WorkspaceCommandFailureReason =
  | 'unknown_command'
  | 'forbidden_executable'
  | 'unsafe_argument'
  | 'unsafe_state'
  | 'invalid_workspace_root'
  | 'execution_error'
  | 'timeout'

export interface WorkspaceCommandExecutionResult {
  readonly ok: boolean
  readonly commandId: string
  readonly executable: string
  readonly argumentsExecuted: readonly string[]
  readonly exitCode: number
  readonly stdout: string
  readonly stderr: string
  readonly truncated: boolean
  readonly outputDigest: string
  readonly nextState: WorkspaceCommandState
  readonly failureReason?: WorkspaceCommandFailureReason
}

export interface WorkspaceCommandEnvironmentBundle {
  readonly environment: VerifiedTaskEnvironment<WorkspaceCommandState, string, string>
  readonly workspaceRoot: string
  readonly mode: WorkspaceCommandMode
  readonly commandIds: readonly string[]
  readonly commandDescriptions: Readonly<Record<string, string>>
  readonly getLiveState: () => WorkspaceCommandState
  readonly resetLiveState: (state?: WorkspaceCommandState) => WorkspaceCommandState
  readonly resolvePath: (relativePath: string) => string
  readonly executeWorkspaceCommand: (
    commandId: string,
    extraArguments?: readonly string[],
    baseState?: WorkspaceCommandState,
  ) => WorkspaceCommandExecutionResult
}

function buildCanonicalWorkspaceStateJson(state: WorkspaceCommandState): string {
  const sortedSlotKeys = Object.keys(state.customSlots).sort()
  const sortedCustomSlots: Record<string, string> = {}
  for (let index = 0; index < sortedSlotKeys.length; index += 1) {
    const slotKey = sortedSlotKeys[index]!
    sortedCustomSlots[slotKey] = state.customSlots[slotKey]!
  }
  return JSON.stringify({
    completedCommands: state.completedCommands,
    customSlots: sortedCustomSlots,
    lastCommandId: state.lastCommandId,
    lastExitCode: state.lastExitCode,
    lastOutputDigest: state.lastOutputDigest,
    stepCount: state.stepCount,
  })
}

function extractWorkspaceCommandCoarseSlots(
  rawObservation: string,
): Readonly<Record<string, string>> {
  try {
    const parsed: unknown = JSON.parse(rawObservation)
    if (!isPlainRecord(parsed)) {
      return { rawObservation }
    }
    const slots: Record<string, string> = {}
    if (isPlainRecord(parsed.customSlots)) {
      const slotKeys = Object.keys(parsed.customSlots).sort()
      for (let index = 0; index < slotKeys.length; index += 1) {
        const slotKey = slotKeys[index]!
        const slotValue = parsed.customSlots[slotKey]
        if (typeof slotValue === 'string' && !FORBIDDEN_IDENTIFIER_NAMES.has(slotKey)) {
          slots[slotKey] = slotValue
        }
      }
    }
    if (typeof parsed.stepCount === 'number') {
      slots.stepCount = String(parsed.stepCount)
    }
    if (typeof parsed.lastCommandId === 'string') {
      slots.lastCommandId = parsed.lastCommandId
    }
    if (typeof parsed.lastExitCode === 'number') {
      slots.lastExitCode = String(parsed.lastExitCode)
    }
    if (typeof parsed.lastOutputDigest === 'string') {
      slots.lastOutputDigest = parsed.lastOutputDigest
    }
    if (Array.isArray(parsed.completedCommands)) {
      const completedNames: string[] = []
      for (let index = 0; index < parsed.completedCommands.length; index += 1) {
        const entry = parsed.completedCommands[index]
        if (typeof entry === 'string') {
          completedNames.push(entry)
        }
      }
      slots.completedCount = String(completedNames.length)
      slots.completedCommands = completedNames.join(',')
    }
    return slots
  } catch {
    return { rawObservation }
  }
}

function cloneWorkspaceCommandState(state: WorkspaceCommandState): WorkspaceCommandState {
  const customSlotsCopy: Record<string, string> = {}
  const keys = Object.keys(state.customSlots).sort()
  for (let index = 0; index < keys.length; index += 1) {
    const key = keys[index]!
    customSlotsCopy[key] = state.customSlots[key]!
  }
  return {
    stepCount: state.stepCount,
    lastCommandId: state.lastCommandId,
    lastExitCode: state.lastExitCode,
    lastOutputDigest: state.lastOutputDigest,
    completedCommands: [...state.completedCommands],
    customSlots: customSlotsCopy,
  }
}

function buildSanitizedChildEnvironment(
  extraEnvironmentVariables?: Readonly<Record<string, string>>,
): NodeJS.ProcessEnv {
  const sanitized: NodeJS.ProcessEnv = {}
  for (let index = 0; index < PRESERVED_ENVIRONMENT_KEYS.length; index += 1) {
    const key = PRESERVED_ENVIRONMENT_KEYS[index]!
    if (FORBIDDEN_CHILD_ENVIRONMENT_KEYS.has(key.toUpperCase())) {
      continue
    }
    const value = process.env[key]
    if (typeof value === 'string' && !value.includes('\0')) {
      sanitized[key] = value
    }
  }
  if (extraEnvironmentVariables !== undefined) {
    if (!isPlainRecord(extraEnvironmentVariables)) {
      throw new RangeError('specification.extraEnvironmentVariables must be a plain record')
    }
    const extraKeys = Object.keys(extraEnvironmentVariables).sort()
    for (let index = 0; index < extraKeys.length; index += 1) {
      const key = extraKeys[index]!
      if (key.length === 0 || key.includes('\0') || key.includes('=')) {
        throw new RangeError(`Invalid environment variable key: ${key}`)
      }
      if (FORBIDDEN_CHILD_ENVIRONMENT_KEYS.has(key.toUpperCase())) {
        throw new RangeError(`Forbidden loader or interpreter environment variable: ${key}`)
      }
      const value = extraEnvironmentVariables[key]
      if (typeof value !== 'string' || value.includes('\0')) {
        throw new RangeError(`Invalid environment variable value for key '${key}'`)
      }
      sanitized[key] = value
    }
  }
  return sanitized
}

function matchesAllowedFlagPrefix(
  argument: string,
  allowedFlagPrefixes: readonly string[],
): boolean {
  for (let prefixIndex = 0; prefixIndex < allowedFlagPrefixes.length; prefixIndex += 1) {
    const prefix = allowedFlagPrefixes[prefixIndex]!
    if (argument === prefix) {
      return true
    }
    if (prefix.endsWith('=') && argument.startsWith(prefix) && argument.length > prefix.length) {
      const valuePart = argument.slice(prefix.length)
      if (isSafeCommandArgument(valuePart, true)) {
        return true
      }
    }
  }
  return false
}

function validateExtraCommandArguments(
  command: AllowedWorkspaceCommand,
  extraArguments: readonly string[],
): boolean {
  for (let index = 0; index < extraArguments.length; index += 1) {
    const argument = extraArguments[index]!
    if (!isSafeCommandArgument(argument, true)) {
      return false
    }
    if (isForbiddenInterpreterFlag(command.executable, argument)) {
      return false
    }
    if (argument.startsWith('-')) {
      if (command.allowedFlagPrefixes === undefined) {
        return false
      }
      if (!matchesAllowedFlagPrefix(argument, command.allowedFlagPrefixes)) {
        return false
      }
    }
  }
  if (command.validateArguments !== undefined && !command.validateArguments(extraArguments)) {
    return false
  }
  return true
}

/**
 * Create a hardened local workspace command environment supporting both zero-side-effect
 * deterministic sandbox screening (`mode: 'sandbox'`, default) and real local execution
 * (`executeWorkspaceCommand` or `mode: 'live'`) via `execFileSync(..., { shell: false })`.
 */
export function createWorkspaceCommandEnvironment(
  specification: WorkspaceCommandEnvironmentSpecification,
): WorkspaceCommandEnvironmentBundle {
  assertNonEmptyString(specification.workspaceRoot, 'specification.workspaceRoot')
  if (specification.workspaceRoot.includes('\0')) {
    throw new RangeError('specification.workspaceRoot must not contain NUL bytes')
  }
  if (!isDenseArray(specification.allowedCommands) || specification.allowedCommands.length === 0) {
    throw new RangeError('specification.allowedCommands must be a non-empty dense array')
  }

  const mode: WorkspaceCommandMode = specification.mode ?? 'sandbox'
  if (mode !== 'sandbox' && mode !== 'live') {
    throw new RangeError(`Unsupported workspace command mode: ${String(mode)}`)
  }

  const maximumOutputBytes = specification.maximumOutputBytes ?? DEFAULT_MAXIMUM_OUTPUT_BYTES
  const timeoutMilliseconds = specification.timeoutMilliseconds ?? DEFAULT_TIMEOUT_MILLISECONDS
  assertPositiveSafeInteger(maximumOutputBytes, 'specification.maximumOutputBytes')
  assertPositiveSafeInteger(timeoutMilliseconds, 'specification.timeoutMilliseconds')

  if (specification.actionBits !== undefined) {
    assertPositiveBigInt(specification.actionBits, 'specification.actionBits')
  }
  if (specification.observationBits !== undefined) {
    assertPositiveBigInt(specification.observationBits, 'specification.observationBits')
  }

  const resolvedWorkspaceRoot = resolve(specification.workspaceRoot)
  try {
    const rootLinkStats = lstatSync(resolvedWorkspaceRoot)
    if (rootLinkStats.isSymbolicLink() && !existsSync(resolvedWorkspaceRoot)) {
      throw new RangeError(`workspaceRoot is a dangling symlink: ${resolvedWorkspaceRoot}`)
    }
    if (!statSync(resolvedWorkspaceRoot).isDirectory()) {
      throw new RangeError(`workspaceRoot is not a directory: ${resolvedWorkspaceRoot}`)
    }
  } catch (error) {
    if (error instanceof RangeError) {
      throw error
    }
    const filesystemError = error as { readonly code?: string }
    if (filesystemError.code !== 'ENOENT') {
      throw new RangeError(`Unable to inspect workspaceRoot: ${String(error)}`)
    }
  }

  const commandById = new Map<string, AllowedWorkspaceCommand>()
  const commandIds: string[] = []
  const commandDescriptionsRecord = createNullPrototypeStringRecord()

  for (let index = 0; index < specification.allowedCommands.length; index += 1) {
    const command = specification.allowedCommands[index]!
    assertSafeIdentifierName(command.id, `allowedCommands[${index}].id`)
    if (commandById.has(command.id)) {
      throw new RangeError(`Duplicate workspace command id: ${command.id}`)
    }
    if (!isSafeExecutableToken(command.executable)) {
      throw new RangeError(
        `Rejected forbidden or unsafe executable for command '${command.id}': ${command.executable}`,
      )
    }
    if (!isDenseArray(command.fixedArguments)) {
      throw new RangeError(`allowedCommands[${index}].fixedArguments must be a dense array`)
    }
    const copiedFixedArguments: string[] = []
    for (
      let argumentIndex = 0;
      argumentIndex < command.fixedArguments.length;
      argumentIndex += 1
    ) {
      const fixedArgument = command.fixedArguments[argumentIndex]!
      if (!isSafeCommandArgument(fixedArgument, false)) {
        throw new RangeError(
          `Rejected shell metacharacter in fixedArguments[${argumentIndex}] for command '${command.id}'`,
        )
      }
      if (isForbiddenInterpreterFlag(command.executable, fixedArgument)) {
        throw new RangeError(
          `Rejected forbidden interpreter flag in fixedArguments[${argumentIndex}] for command '${command.id}': ${fixedArgument}`,
        )
      }
      copiedFixedArguments.push(fixedArgument)
    }
    let copiedAllowedFlagPrefixes: readonly string[] | undefined
    if (command.allowedFlagPrefixes !== undefined) {
      if (!isDenseArray(command.allowedFlagPrefixes)) {
        throw new RangeError(
          `allowedCommands[${index}].allowedFlagPrefixes must be a dense array`,
        )
      }
      const prefixList: string[] = []
      for (
        let prefixIndex = 0;
        prefixIndex < command.allowedFlagPrefixes.length;
        prefixIndex += 1
      ) {
        const prefix = command.allowedFlagPrefixes[prefixIndex]!
        if (!isSafeCommandArgument(prefix, true) || !prefix.startsWith('-')) {
          throw new RangeError(
            `allowedFlagPrefixes[${prefixIndex}] for command '${command.id}' must be a safe flag prefix starting with '-'`,
          )
        }
        if (isForbiddenInterpreterFlag(command.executable, prefix)) {
          throw new RangeError(
            `Rejected forbidden interpreter flag prefix in allowedFlagPrefixes[${prefixIndex}] for command '${command.id}': ${prefix}`,
          )
        }
        prefixList.push(prefix)
      }
      copiedAllowedFlagPrefixes = Object.freeze(prefixList)
    }
    if (command.cost !== undefined) {
      assertNonNegativeBigInt(command.cost, `allowedCommands[${index}].cost`)
    }

    const frozenCommand: AllowedWorkspaceCommand = Object.freeze({
      id: command.id,
      executable: command.executable,
      fixedArguments: Object.freeze(copiedFixedArguments),
      ...(copiedAllowedFlagPrefixes !== undefined
        ? { allowedFlagPrefixes: copiedAllowedFlagPrefixes }
        : {}),
      ...(command.validateArguments !== undefined
        ? { validateArguments: command.validateArguments }
        : {}),
      ...(command.isSafe !== undefined ? { isSafe: command.isSafe } : {}),
      ...(command.cost !== undefined ? { cost: command.cost } : {}),
      description: command.description,
    })

    commandById.set(frozenCommand.id, frozenCommand)
    commandIds.push(frozenCommand.id)
    Object.defineProperty(commandDescriptionsRecord, frozenCommand.id, {
      value: frozenCommand.description,
      enumerable: true,
      writable: false,
      configurable: false,
    })
  }

  const initialState: WorkspaceCommandState = cloneWorkspaceCommandState({
    stepCount: specification.initialState?.stepCount ?? 0,
    lastCommandId: specification.initialState?.lastCommandId ?? '',
    lastExitCode: specification.initialState?.lastExitCode ?? 0,
    lastOutputDigest: specification.initialState?.lastOutputDigest ?? sha256HexUtf8('initial'),
    completedCommands: specification.initialState?.completedCommands ?? [],
    customSlots: specification.initialState?.customSlots ?? {},
  })

  let currentLiveState = cloneWorkspaceCommandState(initialState)
  const sanitizedChildEnvironment = buildSanitizedChildEnvironment(
    specification.extraEnvironmentVariables,
  )

  const executeWorkspaceCommand = (
    commandId: string,
    extraArguments: readonly string[] = [],
    baseState?: WorkspaceCommandState,
  ): WorkspaceCommandExecutionResult => {
    const activeState = cloneWorkspaceCommandState(baseState ?? currentLiveState)
    const command = commandById.get(commandId)
    if (command === undefined) {
      return {
        ok: false,
        commandId,
        executable: '',
        argumentsExecuted: [],
        exitCode: 127,
        stdout: '',
        stderr: `Unknown workspace command: ${commandId}`,
        truncated: false,
        outputDigest: sha256HexUtf8(`unknown:${commandId}`),
        nextState: activeState,
        failureReason: 'unknown_command',
      }
    }

    if (!isSafeExecutableToken(command.executable)) {
      return {
        ok: false,
        commandId,
        executable: command.executable,
        argumentsExecuted: [],
        exitCode: 126,
        stdout: '',
        stderr: `Forbidden executable rejected at execution time: ${command.executable}`,
        truncated: false,
        outputDigest: sha256HexUtf8(`forbidden:${command.executable}`),
        nextState: activeState,
        failureReason: 'forbidden_executable',
      }
    }

    if (command.isSafe !== undefined && !command.isSafe(activeState)) {
      return {
        ok: false,
        commandId,
        executable: command.executable,
        argumentsExecuted: [],
        exitCode: 126,
        stdout: '',
        stderr: `Command '${commandId}' blocked by state safety guard`,
        truncated: false,
        outputDigest: sha256HexUtf8(`unsafe_state:${commandId}`),
        nextState: activeState,
        failureReason: 'unsafe_state',
      }
    }

    for (let index = 0; index < command.fixedArguments.length; index += 1) {
      const fixedArgument = command.fixedArguments[index]!
      if (
        !isSafeCommandArgument(fixedArgument, false) ||
        isForbiddenInterpreterFlag(command.executable, fixedArgument)
      ) {
        return {
          ok: false,
          commandId,
          executable: command.executable,
          argumentsExecuted: [],
          exitCode: 126,
          stdout: '',
          stderr: `Command '${commandId}' fixed argument rejected at execution time`,
          truncated: false,
          outputDigest: sha256HexUtf8(`unsafe_fixed_argument:${commandId}`),
          nextState: activeState,
          failureReason: 'unsafe_argument',
        }
      }
    }

    if (!isDenseArray(extraArguments)) {
      return {
        ok: false,
        commandId,
        executable: command.executable,
        argumentsExecuted: [],
        exitCode: 126,
        stdout: '',
        stderr: `Command '${commandId}' extraArguments must be a dense string array`,
        truncated: false,
        outputDigest: sha256HexUtf8(`unsafe_argument:${commandId}`),
        nextState: activeState,
        failureReason: 'unsafe_argument',
      }
    }

    const copiedExtraArguments: string[] = []
    for (let index = 0; index < extraArguments.length; index += 1) {
      const rawExtraArgument: unknown = extraArguments[index]
      if (typeof rawExtraArgument !== 'string') {
        return {
          ok: false,
          commandId,
          executable: command.executable,
          argumentsExecuted: [],
          exitCode: 126,
          stdout: '',
          stderr: `Command '${commandId}' extraArguments[${index}] must be a string`,
          truncated: false,
          outputDigest: sha256HexUtf8(`unsafe_argument:${commandId}`),
          nextState: activeState,
          failureReason: 'unsafe_argument',
        }
      }
      copiedExtraArguments.push(rawExtraArgument)
    }

    if (!validateExtraCommandArguments(command, copiedExtraArguments)) {
      return {
        ok: false,
        commandId,
        executable: command.executable,
        argumentsExecuted: [],
        exitCode: 126,
        stdout: '',
        stderr: `Command '${commandId}' extra arguments rejected by safety validation`,
        truncated: false,
        outputDigest: sha256HexUtf8(`unsafe_argument:${commandId}`),
        nextState: activeState,
        failureReason: 'unsafe_argument',
      }
    }

    let canonicalRootDirectory: string
    try {
      const rootLinkStats = lstatSync(resolvedWorkspaceRoot)
      if (rootLinkStats.isSymbolicLink() && !existsSync(resolvedWorkspaceRoot)) {
        return {
          ok: false,
          commandId,
          executable: command.executable,
          argumentsExecuted: [],
          exitCode: 1,
          stdout: '',
          stderr: `Workspace root is a dangling symlink: ${resolvedWorkspaceRoot}`,
          truncated: false,
          outputDigest: sha256HexUtf8(`invalid_workspace_root:${resolvedWorkspaceRoot}`),
          nextState: activeState,
          failureReason: 'invalid_workspace_root',
        }
      }
      if (!existsSync(resolvedWorkspaceRoot) || !statSync(resolvedWorkspaceRoot).isDirectory()) {
        return {
          ok: false,
          commandId,
          executable: command.executable,
          argumentsExecuted: [],
          exitCode: 1,
          stdout: '',
          stderr: `Workspace root directory does not exist: ${resolvedWorkspaceRoot}`,
          truncated: false,
          outputDigest: sha256HexUtf8(`invalid_workspace_root:${resolvedWorkspaceRoot}`),
          nextState: activeState,
          failureReason: 'invalid_workspace_root',
        }
      }
      canonicalRootDirectory = realpathSync(resolvedWorkspaceRoot)
    } catch (error) {
      return {
        ok: false,
        commandId,
        executable: command.executable,
        argumentsExecuted: [],
        exitCode: 1,
        stdout: '',
        stderr: `Workspace root inspection failed: ${String(error)}`,
        truncated: false,
        outputDigest: sha256HexUtf8(`invalid_workspace_root:${resolvedWorkspaceRoot}`),
        nextState: activeState,
        failureReason: 'invalid_workspace_root',
      }
    }

    const fullArguments = [...command.fixedArguments, ...copiedExtraArguments]

    let exitCode = 0
    let rawStdout = ''
    let rawStderr = ''
    let failureReason: WorkspaceCommandFailureReason | undefined

    try {
      const output = execFileSync(command.executable, fullArguments, {
        cwd: canonicalRootDirectory,
        shell: false,
        encoding: 'utf8',
        timeout: timeoutMilliseconds,
        maxBuffer: maximumOutputBytes,
        stdio: ['ignore', 'pipe', 'pipe'],
        env: sanitizedChildEnvironment,
      })
      rawStdout = coerceProcessOutputToString(output)
      exitCode = 0
    } catch (error) {
      const executionError = error as {
        readonly status?: number | null
        readonly stdout?: unknown
        readonly stderr?: unknown
        readonly code?: string
        readonly killed?: boolean
        readonly message?: string
      }
      rawStdout = coerceProcessOutputToString(executionError.stdout)
      rawStderr =
        coerceProcessOutputToString(executionError.stderr) ||
        (typeof executionError.message === 'string' ? executionError.message : String(error))
      if (executionError.code === 'ETIMEDOUT' || executionError.killed === true) {
        exitCode = typeof executionError.status === 'number' ? executionError.status : 124
        failureReason = 'timeout'
      } else {
        exitCode = typeof executionError.status === 'number' ? executionError.status : 1
        failureReason = 'execution_error'
      }
    }

    const boundedStdout = truncateUtf8ToMaximumBytes(rawStdout, maximumOutputBytes)
    const boundedStderr = truncateUtf8ToMaximumBytes(rawStderr, maximumOutputBytes)
    const truncated = boundedStdout.truncated || boundedStderr.truncated
    const outputDigest = sha256HexUtf8(
      `exit:${exitCode}\nstdout:${boundedStdout.text}\nstderr:${boundedStderr.text}`,
    )

    const updatedCustomSlots =
      specification.updateCustomSlotsFromExecution !== undefined
        ? specification.updateCustomSlotsFromExecution(
            activeState,
            commandId,
            exitCode,
            boundedStdout.text,
            boundedStderr.text,
          )
        : activeState.customSlots

    const nextState = cloneWorkspaceCommandState({
      stepCount: activeState.stepCount + 1,
      lastCommandId: commandId,
      lastExitCode: exitCode,
      lastOutputDigest: outputDigest,
      completedCommands:
        exitCode === 0
          ? [...activeState.completedCommands, commandId]
          : [...activeState.completedCommands],
      customSlots: updatedCustomSlots,
    })

    if (baseState === undefined) {
      currentLiveState = cloneWorkspaceCommandState(nextState)
    }

    return {
      ok: exitCode === 0 && failureReason === undefined,
      commandId,
      executable: command.executable,
      argumentsExecuted: Object.freeze(fullArguments),
      exitCode,
      stdout: boundedStdout.text,
      stderr: boundedStderr.text,
      truncated,
      outputDigest,
      nextState,
      ...(failureReason !== undefined ? { failureReason } : {}),
    }
  }

  const isViable = specification.isViable ?? (() => true)

  const isActionSafe = (state: WorkspaceCommandState, commandId: string): boolean => {
    const command = commandById.get(commandId)
    if (command === undefined) {
      return false
    }
    if (!isSafeExecutableToken(command.executable)) {
      return false
    }
    if (command.isSafe !== undefined && !command.isSafe(state)) {
      return false
    }
    return true
  }

  const problem: UniversalDiscreteProblem<WorkspaceCommandState, string> = {
    initialState,
    encodeState: buildCanonicalWorkspaceStateJson,
    encodeAction: (action: string): string => action,
    actionsFor: (): readonly string[] => commandIds,
    step: (state: WorkspaceCommandState, commandId: string) => {
      if (!isActionSafe(state, commandId)) {
        return undefined
      }
      const command = commandById.get(commandId)
      if (command === undefined) {
        return undefined
      }
      const stepCost = command.cost ?? 1n
      if (mode === 'sandbox') {
        const nextState =
          specification.sandboxTransition !== undefined
            ? specification.sandboxTransition(state, commandId)
            : cloneWorkspaceCommandState({
                stepCount: state.stepCount + 1,
                lastCommandId: commandId,
                lastExitCode: 0,
                lastOutputDigest: sha256HexUtf8(`sandbox:${state.stepCount}:${commandId}`),
                completedCommands: [...state.completedCommands, commandId],
                customSlots: state.customSlots,
              })
        if (nextState === undefined) {
          return undefined
        }
        return {
          nextState: cloneWorkspaceCommandState(nextState),
          cost: stepCost,
        }
      }

      const executionResult = executeWorkspaceCommand(commandId, [], state)
      if (
        executionResult.failureReason === 'unknown_command' ||
        executionResult.failureReason === 'forbidden_executable' ||
        executionResult.failureReason === 'unsafe_argument' ||
        executionResult.failureReason === 'unsafe_state' ||
        executionResult.failureReason === 'invalid_workspace_root'
      ) {
        return undefined
      }
      return {
        nextState: executionResult.nextState,
        cost: stepCost,
      }
    },
    isViable,
    isGoal: specification.isGoal,
  }

  const evaluatePredicateSpec = (
    rawObservation: string,
    predicateSpecification: ObservationPredicateSpec,
  ): boolean => {
    const coarseSlots = extractWorkspaceCommandCoarseSlots(rawObservation)
    return evaluateObservationPredicateSpec(rawObservation, coarseSlots, predicateSpecification)
  }

  const environment: VerifiedTaskEnvironment<WorkspaceCommandState, string, string> = {
    problem,
    observeRaw: buildCanonicalWorkspaceStateJson,
    isActionSafe,
    extractCoarseSlots: extractWorkspaceCommandCoarseSlots,
    evaluatePredicateSpec,
    ...(specification.actionBits !== undefined ? { actionBits: specification.actionBits } : {}),
    ...(specification.observationBits !== undefined
      ? { observationBits: specification.observationBits }
      : {}),
  }

  return {
    environment,
    workspaceRoot: resolvedWorkspaceRoot,
    mode,
    commandIds: Object.freeze(commandIds),
    commandDescriptions: Object.freeze(commandDescriptionsRecord),
    getLiveState: (): WorkspaceCommandState => cloneWorkspaceCommandState(currentLiveState),
    resetLiveState: (state?: WorkspaceCommandState): WorkspaceCommandState => {
      currentLiveState = cloneWorkspaceCommandState(state ?? initialState)
      return cloneWorkspaceCommandState(currentLiveState)
    },
    resolvePath: (relativePath: string): string =>
      resolveConfinedWorkspacePath(resolvedWorkspaceRoot, relativePath),
    executeWorkspaceCommand,
  }
}
