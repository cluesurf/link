/**
 * Native Rust Engine Bridge for `@cluesurf/link` Runtime
 *
 * Bridges the pure-TypeScript runtime (`SelfImprovingIntelligence`, `solveUniversalProblem`)
 * to the zero-dependency native Rust `link-bridge` binary over a strict fail-closed
 * NDJSON stdio protocol (`spawnSync`, `shell: false`, stripped child environment,
 * explicit timeout and buffer caps), with an explicit pure-TS fallback mode
 * (`backendUsed: 'rust_native' | 'pure_ts_fallback'`) and bit-exact parity auditing.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 * zero external npm packages, zero file deletion calls.
 */

import { spawnSync } from 'node:child_process'
import { existsSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'
import {
  computeFlatSequenceBits,
  eliasGammaBits,
  exactBitWidth,
} from '../base/recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
  type UniversalSolveResult,
  type UniversalSolveStatus,
  type UniversalSolverBudget,
  solveUniversalProblem,
  verifyPlanOnProblem,
} from '../base/universal-solver'
import {
  type AsyncUntrustedModelProposer,
  type ProposerQuery,
  type ProposerResponse,
  type VerifiedTaskEnvironment,
  verifySafeActionPlan,
} from '../base/untrusted-proposer-firewall'

/* ============================================================================
 * 1. Public Contracts & Constants
 * ========================================================================== */

export type RustBridgeBackendUsed = 'rust_native' | 'pure_ts_fallback'

export const DEFAULT_RUST_BRIDGE_TIMEOUT_MILLISECONDS = 5000
export const DEFAULT_RUST_BRIDGE_MAXIMUM_BUFFER_BYTES = 4194304
export const DEFAULT_MAXIMUM_GRAPH_NODES = 16384
export const DEFAULT_MAXIMUM_GRAPH_EDGES = 131072
export const INF_U32_SENTINEL = 4294967295
export const STATE_VIABLE_FLAG_BIT = 1
export const STATE_GOAL_FLAG_BIT = 2

const PRESERVED_BRIDGE_ENVIRONMENT_KEYS: readonly string[] = [
  'PATH',
  'HOME',
  'LANG',
  'LC_ALL',
]

export interface RustEngineBridgeConfiguration {
  readonly binaryPath?: string
  readonly timeoutMilliseconds?: number
  readonly maximumBufferBytes?: number
  readonly allowPureTsFallback?: boolean
  readonly forcePureTsFallback?: boolean
}

export interface RustBridgeLimits {
  readonly maxNodes: number
  readonly maxEdges: number
  readonly maxSteps: number
  readonly maxExpansions: number
  readonly maxCandidates: number
}

export interface RustBridgePingResult {
  readonly ok: boolean
  readonly backendUsed: RustBridgeBackendUsed
  readonly protocolVersion: number
  readonly capabilities: readonly string[]
  readonly limits: RustBridgeLimits
  readonly errorDetail?: string
}

export interface RustDijkstraEdge {
  readonly from: number
  readonly actionId: number
  readonly to: number
  readonly cost: bigint
}

export interface RustDijkstraGraphRequest {
  readonly nodeCount: number
  readonly start: number
  readonly goals: readonly number[]
  readonly edges: readonly RustDijkstraEdge[]
  readonly viableMask?: readonly boolean[]
  readonly maxExpansions: bigint
  readonly maxMemoryStates?: bigint
  readonly engineMode?: 'universal' | 'problem_graph'
}

export interface RustDijkstraSolveResult {
  readonly ok: boolean
  readonly backendUsed: RustBridgeBackendUsed
  readonly status: UniversalSolveStatus
  readonly solved: boolean
  readonly actions: readonly number[]
  readonly finalState: number
  readonly totalCost: bigint
  readonly expansions: bigint
  readonly peakMemoryStates: bigint
  readonly errorDetail?: string
}

export interface RustDijkstraParityReport {
  readonly parityExact: boolean
  readonly nativeResult: RustDijkstraSolveResult
  readonly pureTsResult: RustDijkstraSolveResult
  readonly differences: readonly string[]
}

export interface RustSpecialistCandidateInput {
  readonly actions: readonly number[]
  readonly callSiteBits: bigint
  readonly disabled?: boolean
}

export interface RustSpecialistMdlRequest {
  readonly numStates: number
  readonly numActions: number
  readonly initialState: number
  readonly maxDlBits: number
  readonly mdlWeight: number
  readonly maxExecSteps: number
  readonly nextStateTable: readonly number[]
  readonly stepCostTable: readonly number[]
  readonly stateFlags: readonly number[]
  readonly library: readonly (readonly number[])[]
  readonly candidates: readonly RustSpecialistCandidateInput[]
}

export interface RustSpecialistCandidateOutcome {
  readonly candidateIndex: number
  readonly valid: boolean
  readonly totalExecCost: bigint
  readonly levinMdlScore: bigint
  readonly stepsExecuted: bigint
  readonly callSiteBits: bigint
  readonly flatBits: bigint
  readonly twoPartMdlBits: bigint
  readonly twoPartBitsSaved: bigint
}

export interface RustSpecialistMdlResult {
  readonly ok: boolean
  readonly backendUsed: RustBridgeBackendUsed
  readonly actionBits: bigint
  readonly libraryDefinitionBits: bigint
  readonly winnerIndex: number | null
  readonly results: readonly RustSpecialistCandidateOutcome[]
  readonly errorDetail?: string
}

export type RustEGraphTermExpr =
  | { readonly kind: 'var'; readonly index: number }
  | { readonly kind: 'const'; readonly value: number }
  | { readonly kind: 'neg'; readonly inner: RustEGraphTermExpr }
  | { readonly kind: 'shl1'; readonly inner: RustEGraphTermExpr }
  | { readonly kind: 'add'; readonly left: RustEGraphTermExpr; readonly right: RustEGraphTermExpr }
  | { readonly kind: 'mul'; readonly left: RustEGraphTermExpr; readonly right: RustEGraphTermExpr }

export interface RustEGraphSimplifyResult {
  readonly ok: boolean
  readonly backendUsed: RustBridgeBackendUsed
  readonly originalCost: bigint
  readonly simplifiedCost: bigint
  readonly merges: bigint
  readonly verifiedEquivalent: boolean
  readonly simplified?: RustEGraphTermExpr
  readonly errorDetail?: string
}

export interface RustAcceleratedProblemSolveResult<State, Action>
  extends UniversalSolveResult<State, Action> {
  readonly backendUsed: RustBridgeBackendUsed
  readonly materializedNodeCount: number
  readonly materializedEdgeCount: number
}

export interface RustEngineBridge {
  readonly binaryPath: string
  readonly allowPureTsFallback: boolean
  readonly forcePureTsFallback: boolean
  isNativeBinaryAvailable(): boolean
  ping(): RustBridgePingResult
  solveDijkstraGraph(request: RustDijkstraGraphRequest): RustDijkstraSolveResult
  verifyDijkstraParity(request: RustDijkstraGraphRequest): RustDijkstraParityReport
  evaluateSpecialistMdl(request: RustSpecialistMdlRequest): RustSpecialistMdlResult
  simplifyEGraph(
    expression: RustEGraphTermExpr,
    maxIterations?: number,
  ): RustEGraphSimplifyResult
  solveUniversalProblemAccelerated<State, Action>(
    problem: UniversalDiscreteProblem<State, Action>,
    budget: UniversalSolverBudget,
    options?: {
      readonly maxGraphNodes?: number
      readonly maxGraphEdges?: number
    },
  ): RustAcceleratedProblemSolveResult<State, Action>
}

export interface RustAcceleratedUniversalAdapter<State, RawObservation, Action> {
  readonly bridge: RustEngineBridge
  solveEnvironment(
    environment: VerifiedTaskEnvironment<State, RawObservation, Action>,
    budget: UniversalSolverBudget,
  ): {
    readonly solved: boolean
    readonly backendUsed: RustBridgeBackendUsed
    readonly actions: readonly Action[]
    readonly finalState: State
    readonly totalCost: bigint
    readonly expansions: bigint
  }
  createAcceleratedProposer(
    resolveEnvironment: (
      query: ProposerQuery<string, Action>,
    ) => VerifiedTaskEnvironment<State, RawObservation, Action> | undefined,
    solverBudget: UniversalSolverBudget,
    options?: { readonly name?: string },
  ): AsyncUntrustedModelProposer<string, Action> & {
    readonly getLastBackendUsed: () => RustBridgeBackendUsed | undefined
    readonly getTotalRustNativeSolves: () => bigint
    readonly getTotalPureTsFallbackSolves: () => bigint
  }
}

/* ============================================================================
 * 2. Pure-Discrete Helpers & Sanitized Native Process Execution
 * ========================================================================== */

function isPlainRecord(value: unknown): value is Record<string, unknown> {
  if (typeof value !== 'object' || value === null || Array.isArray(value)) {
    return false
  }
  const proto: unknown = Object.getPrototypeOf(value)
  return proto === Object.prototype || proto === null
}

function assertPositiveSafeInteger(value: number, label: string): void {
  if (typeof value !== 'number' || !Number.isSafeInteger(value) || value < 1) {
    throw new RangeError(`${label} must be a positive safe integer`)
  }
}

function assertNonNegativeSafeInteger(value: number, label: string): void {
  if (typeof value !== 'number' || !Number.isSafeInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative safe integer`)
  }
}

function parseExactBigIntString(value: unknown, label: string): bigint {
  if (typeof value === 'string' && /^-?\d+$/.test(value)) {
    return BigInt(value)
  }
  if (typeof value === 'number' && Number.isSafeInteger(value)) {
    return BigInt(value)
  }
  throw new RangeError(`${label} must be an exact integer or decimal string`)
}

function buildSanitizedBridgeEnvironment(): NodeJS.ProcessEnv {
  const sanitized: NodeJS.ProcessEnv = {}
  for (let index = 0; index < PRESERVED_BRIDGE_ENVIRONMENT_KEYS.length; index += 1) {
    const key = PRESERVED_BRIDGE_ENVIRONMENT_KEYS[index]!
    const value = process.env[key]
    if (typeof value === 'string' && value.length > 0) {
      sanitized[key] = value
    }
  }
  return sanitized
}

function toUniversalSolveStatus(raw: unknown): UniversalSolveStatus | undefined {
  if (
    raw === 'solved' ||
    raw === 'unsolvable' ||
    raw === 'expansion_budget_exhausted' ||
    raw === 'memory_budget_exhausted'
  ) {
    return raw
  }
  return undefined
}

/**
 * Resolve the canonical compiled Rust `link-bridge` binary path relative to this package.
 */
export function resolveDefaultLinkBridgeBinaryPath(): string {
  const packageRoot = resolve(dirname(fileURLToPath(import.meta.url)), '..', '..')
  const executableSuffix = process.platform === 'win32' ? '.exe' : ''
  const releasePath = join(
    packageRoot,
    'code',
    'rust',
    'target',
    'release',
    `link-bridge${executableSuffix}`,
  )
  if (existsSync(releasePath)) {
    return releasePath
  }
  const debugPath = join(
    packageRoot,
    'code',
    'rust',
    'target',
    'debug',
    `link-bridge${executableSuffix}`,
  )
  if (existsSync(debugPath)) {
    return debugPath
  }
  return releasePath
}

function invokeNativeBridgeRaw(
  binaryPath: string,
  payloadJson: string,
  timeoutMilliseconds: number,
  maximumBufferBytes: number,
): { readonly ok: true; readonly response: Record<string, unknown> } | { readonly ok: false; readonly detail: string } {
  if (!existsSync(binaryPath)) {
    return {
      ok: false,
      detail: `Native link-bridge binary not found at ${binaryPath}`,
    }
  }

  const execution = spawnSync(binaryPath, [], {
    input: `${payloadJson}\n`,
    encoding: 'utf8',
    shell: false,
    timeout: timeoutMilliseconds,
    maxBuffer: maximumBufferBytes,
    env: buildSanitizedBridgeEnvironment(),
  })

  if (execution.error !== undefined) {
    return {
      ok: false,
      detail: `Native link-bridge spawn error: ${execution.error.message}`,
    }
  }
  if (execution.signal !== null) {
    return {
      ok: false,
      detail: `Native link-bridge terminated by signal ${execution.signal}`,
    }
  }
  if (execution.status !== 0) {
    const stderrText = typeof execution.stderr === 'string' ? execution.stderr.trim() : ''
    return {
      ok: false,
      detail: `Native link-bridge exited with code ${String(execution.status)}${stderrText.length > 0 ? `: ${stderrText}` : ''}`,
    }
  }

  const rawStdout = typeof execution.stdout === 'string' ? execution.stdout.trim() : ''
  if (rawStdout.length === 0) {
    return {
      ok: false,
      detail: 'Native link-bridge returned empty stdout',
    }
  }
  const firstLine = rawStdout.split(/\r?\n/)[0] ?? ''
  let parsed: unknown
  try {
    parsed = JSON.parse(firstLine)
  } catch (error) {
    return {
      ok: false,
      detail: `Native link-bridge returned malformed JSON: ${String(error)}`,
    }
  }
  if (!isPlainRecord(parsed)) {
    return {
      ok: false,
      detail: 'Native link-bridge response root is not a JSON object',
    }
  }
  return { ok: true, response: parsed }
}

/* ============================================================================
 * 3. Exact Pure-TS Fallback Implementations (100% Bit-Exact Parity)
 * ========================================================================== */

function solveDijkstraGraphPureTs(request: RustDijkstraGraphRequest): RustDijkstraSolveResult {
  const { nodeCount, start, goals, edges, viableMask, maxExpansions } = request
  const maxMemoryStates = request.maxMemoryStates ?? BigInt(nodeCount)

  const goalSet = new Set<number>()
  for (let index = 0; index < goals.length; index += 1) {
    goalSet.add(goals[index]!)
  }

  const adjacency: Array<Array<{ readonly actionIndex: number; readonly actionId: number; readonly to: number; readonly cost: bigint }>> =
    new Array(nodeCount)
  for (let node = 0; node < nodeCount; node += 1) {
    adjacency[node] = []
  }
  for (let edgeIndex = 0; edgeIndex < edges.length; edgeIndex += 1) {
    const edge = edges[edgeIndex]!
    const bucket = adjacency[edge.from]!
    bucket.push({
      actionIndex: bucket.length,
      actionId: edge.actionId,
      to: edge.to,
      cost: edge.cost,
    })
  }

  const problem: UniversalDiscreteProblem<number, number> = {
    initialState: start,
    encodeState: (state: number): string => String(state),
    encodeAction: (actionIndex: number): string => String(actionIndex),
    actionsFor: (state: number): readonly number[] => {
      const bucket = adjacency[state]!
      const indices: number[] = new Array<number>(bucket.length)
      for (let i = 0; i < bucket.length; i += 1) {
        indices[i] = i
      }
      return indices
    },
    step: (state: number, actionIndex: number) => {
      const entry = adjacency[state]?.[actionIndex]
      if (entry === undefined) {
        return undefined
      }
      return { nextState: entry.to, cost: entry.cost }
    },
    isViable: (state: number): boolean => (viableMask === undefined ? true : viableMask[state] === true),
    isGoal: (state: number): boolean => goalSet.has(state),
  }

  const solved = solveUniversalProblem(problem, {
    maxExpansions,
    maxMemoryStates,
  })

  // Translate local adjacency slot indices back to integer actionIds along the solved trajectory.
  const resolvedActionIds: number[] = []
  if (solved.solved) {
    let cursor = start
    for (let i = 0; i < solved.actions.length; i += 1) {
      const slotIndex = solved.actions[i]!
      const entry = adjacency[cursor]![slotIndex]!
      resolvedActionIds.push(entry.actionId)
      cursor = entry.to
    }
  }

  return Object.freeze({
    ok: true,
    backendUsed: 'pure_ts_fallback',
    status: solved.status,
    solved: solved.solved,
    actions: Object.freeze(resolvedActionIds),
    finalState: solved.finalState,
    totalCost: solved.totalCost,
    expansions: solved.expansions,
    peakMemoryStates: solved.peakMemoryStates,
  })
}

function wgslSatAddU32(a: number, b: number): number {
  if (a === INF_U32_SENTINEL || b === INF_U32_SENTINEL) {
    return INF_U32_SENTINEL
  }
  if (b >= INF_U32_SENTINEL - a) {
    return INF_U32_SENTINEL
  }
  return a + b
}

function wgslSatMulU32(a: number, b: number): number {
  if (a === 0 || b === 0) {
    return 0
  }
  if (a === INF_U32_SENTINEL || b === INF_U32_SENTINEL) {
    return INF_U32_SENTINEL
  }
  const quotient = (INF_U32_SENTINEL - 1 - ((INF_U32_SENTINEL - 1) % b)) / b
  if (a > quotient) {
    return INF_U32_SENTINEL
  }
  return a * b
}

function evaluateSpecialistMdlPureTs(request: RustSpecialistMdlRequest): RustSpecialistMdlResult {
  const actionBits = exactBitWidth(BigInt(request.numActions))
  let libraryDefinitionBits = BigInt(request.library.length) + 1n
  for (let i = 0; i < request.library.length; i += 1) {
    const bodyLen = BigInt(request.library[i]!.length)
    libraryDefinitionBits +=
      eliasGammaBits(bodyLen) + computeFlatSequenceBits(bodyLen, actionBits)
  }

  const results: RustSpecialistCandidateOutcome[] = []
  let winnerIndex: number | null = null
  let bestScore: bigint | undefined
  let bestExecCost: bigint | undefined
  let bestCallBits: bigint | undefined

  const initialFlags = request.stateFlags[request.initialState] ?? 0
  const initialViable = (initialFlags & STATE_VIABLE_FLAG_BIT) !== 0

  for (let idx = 0; idx < request.candidates.length; idx += 1) {
    const cand = request.candidates[idx]!
    const flatBits = computeFlatSequenceBits(BigInt(cand.actions.length), actionBits)
    const twoPartMdlBits = libraryDefinitionBits + cand.callSiteBits
    const twoPartBitsSaved = flatBits - twoPartMdlBits

    const overDlBudget = cand.callSiteBits === 0n || cand.callSiteBits > BigInt(request.maxDlBits)
    const callBitsNum =
      cand.callSiteBits > BigInt(INF_U32_SENTINEL)
        ? INF_U32_SENTINEL
        : Number(cand.callSiteBits)

    if (
      cand.disabled === true ||
      overDlBudget ||
      cand.actions.length > request.maxExecSteps ||
      !initialViable
    ) {
      results.push(
        Object.freeze({
          candidateIndex: idx,
          valid: false,
          totalExecCost: BigInt(INF_U32_SENTINEL),
          levinMdlScore: BigInt(INF_U32_SENTINEL),
          stepsExecuted: 0n,
          callSiteBits: cand.callSiteBits,
          flatBits,
          twoPartMdlBits,
          twoPartBitsSaved,
        }),
      )
      continue
    }

    let curState = request.initialState
    let totalCost = 0
    let stepsExecuted = 0
    let valid = true

    for (let step = 0; step < cand.actions.length; step += 1) {
      const act = cand.actions[step]!
      if (act < 0 || act >= request.numActions) {
        valid = false
        break
      }
      const tblIdx = curState * request.numActions + act
      const nxt = request.nextStateTable[tblIdx]
      const cost = request.stepCostTable[tblIdx]
      if (
        nxt === undefined ||
        cost === undefined ||
        nxt < 0 ||
        nxt >= request.numStates ||
        cost < 0 ||
        cost === INF_U32_SENTINEL
      ) {
        valid = false
        break
      }
      if (((request.stateFlags[nxt] ?? 0) & STATE_VIABLE_FLAG_BIT) === 0) {
        valid = false
        break
      }
      const nextTotal = wgslSatAddU32(totalCost, cost)
      if (nextTotal === INF_U32_SENTINEL) {
        valid = false
        break
      }
      totalCost = nextTotal
      curState = nxt
      stepsExecuted += 1
    }

    if (!valid || ((request.stateFlags[curState] ?? 0) & STATE_GOAL_FLAG_BIT) === 0) {
      results.push(
        Object.freeze({
          candidateIndex: idx,
          valid: false,
          totalExecCost: BigInt(INF_U32_SENTINEL),
          levinMdlScore: BigInt(INF_U32_SENTINEL),
          stepsExecuted: BigInt(stepsExecuted),
          callSiteBits: cand.callSiteBits,
          flatBits,
          twoPartMdlBits,
          twoPartBitsSaved,
        }),
      )
      continue
    }

    const weightedDl = wgslSatMulU32(callBitsNum, request.mdlWeight)
    const levinScore = wgslSatAddU32(weightedDl, totalCost)
    if (levinScore === INF_U32_SENTINEL) {
      results.push(
        Object.freeze({
          candidateIndex: idx,
          valid: false,
          totalExecCost: BigInt(INF_U32_SENTINEL),
          levinMdlScore: BigInt(INF_U32_SENTINEL),
          stepsExecuted: BigInt(stepsExecuted),
          callSiteBits: cand.callSiteBits,
          flatBits,
          twoPartMdlBits,
          twoPartBitsSaved,
        }),
      )
      continue
    }

    const scoreBig = BigInt(levinScore)
    const execBig = BigInt(totalCost)
    const isBetter =
      bestScore === undefined ||
      scoreBig < bestScore ||
      (scoreBig === bestScore &&
        (execBig < bestExecCost! ||
          (execBig === bestExecCost! && cand.callSiteBits < bestCallBits!)))
    if (isBetter) {
      bestScore = scoreBig
      bestExecCost = execBig
      bestCallBits = cand.callSiteBits
      winnerIndex = idx
    }

    results.push(
      Object.freeze({
        candidateIndex: idx,
        valid: true,
        totalExecCost: execBig,
        levinMdlScore: scoreBig,
        stepsExecuted: BigInt(stepsExecuted),
        callSiteBits: cand.callSiteBits,
        flatBits,
        twoPartMdlBits,
        twoPartBitsSaved,
      }),
    )
  }

  return Object.freeze({
    ok: true,
    backendUsed: 'pure_ts_fallback',
    actionBits,
    libraryDefinitionBits,
    winnerIndex,
    results: Object.freeze(results),
  })
}

/* ============================================================================
 * 4. Request Validation & Serialization
 * ========================================================================== */

function validateDijkstraRequest(request: RustDijkstraGraphRequest): void {
  assertPositiveSafeInteger(request.nodeCount, 'request.nodeCount')
  assertNonNegativeSafeInteger(request.start, 'request.start')
  if (request.start >= request.nodeCount) {
    throw new RangeError('request.start must be < request.nodeCount')
  }
  if (request.goals.length === 0) {
    throw new RangeError('request.goals must be non-empty')
  }
  for (let i = 0; i < request.goals.length; i += 1) {
    const goal = request.goals[i]!
    assertNonNegativeSafeInteger(goal, `request.goals[${i}]`)
    if (goal >= request.nodeCount) {
      throw new RangeError(`request.goals[${i}] out of bounds`)
    }
  }
  if (request.maxExpansions < 1n) {
    throw new RangeError('request.maxExpansions must be >= 1n')
  }
  if (request.maxMemoryStates !== undefined && request.maxMemoryStates < 1n) {
    throw new RangeError('request.maxMemoryStates must be >= 1n')
  }
  if (request.viableMask !== undefined && request.viableMask.length !== request.nodeCount) {
    throw new RangeError('request.viableMask length must equal request.nodeCount')
  }
  for (let i = 0; i < request.edges.length; i += 1) {
    const edge = request.edges[i]!
    assertNonNegativeSafeInteger(edge.from, `edges[${i}].from`)
    assertNonNegativeSafeInteger(edge.to, `edges[${i}].to`)
    assertNonNegativeSafeInteger(edge.actionId, `edges[${i}].actionId`)
    if (edge.from >= request.nodeCount || edge.to >= request.nodeCount) {
      throw new RangeError(`edges[${i}] endpoint out of bounds`)
    }
    if (edge.cost < 0n) {
      throw new RangeError(`edges[${i}].cost must be non-negative`)
    }
  }
}

function serializeDijkstraRequest(request: RustDijkstraGraphRequest): string {
  const edgeTuples: string[] = new Array<string>(request.edges.length)
  for (let i = 0; i < request.edges.length; i += 1) {
    const e = request.edges[i]!
    edgeTuples[i] = `[${e.from},${e.actionId},${e.to},${e.cost.toString()}]`
  }
  const viablePart =
    request.viableMask !== undefined
      ? `,"viable_mask":[${request.viableMask.map((v) => (v ? '1' : '0')).join(',')}]`
      : ''
  const memPart =
    request.maxMemoryStates !== undefined
      ? `,"max_memory_states":${request.maxMemoryStates.toString()}`
      : ''
  const modePart =
    request.engineMode !== undefined ? `,"engine_mode":${JSON.stringify(request.engineMode)}` : ''
  return `{"op":"solve_dijkstra","node_count":${request.nodeCount},"start":${request.start},"goals":[${request.goals.join(',')}]${viablePart},"edges":[${edgeTuples.join(',')}],"max_expansions":${request.maxExpansions.toString()}${memPart}${modePart}}`
}

function serializeSpecialistMdlRequest(request: RustSpecialistMdlRequest): string {
  const normalizeEntry = (v: number): number => (v < 0 ? -1 : v)
  const candParts: string[] = new Array<string>(request.candidates.length)
  for (let i = 0; i < request.candidates.length; i += 1) {
    const c = request.candidates[i]!
    const disabledPart = c.disabled === true ? ',"disabled":true' : ''
    candParts[i] = `{"actions":[${c.actions.join(',')}],"call_site_bits":${c.callSiteBits.toString()}${disabledPart}}`
  }
  const libParts = request.library.map((skill) => `[${skill.join(',')}]`)
  return (
    `{"op":"evaluate_specialist_mdl"` +
    `,"num_states":${request.numStates}` +
    `,"num_actions":${request.numActions}` +
    `,"initial_state":${request.initialState}` +
    `,"max_dl_bits":${request.maxDlBits}` +
    `,"mdl_weight":${request.mdlWeight}` +
    `,"max_exec_steps":${request.maxExecSteps}` +
    `,"next_state_table":[${request.nextStateTable.map(normalizeEntry).join(',')}]` +
    `,"step_cost_table":[${request.stepCostTable.map(normalizeEntry).join(',')}]` +
    `,"state_flags":[${request.stateFlags.join(',')}]` +
    `,"library":[${libParts.join(',')}]` +
    `,"candidates":[${candParts.join(',')}]}`
  )
}

function parseRustEGraphTermExpr(raw: unknown): RustEGraphTermExpr | undefined {
  if (!isPlainRecord(raw) || typeof raw.kind !== 'string') {
    return undefined
  }
  if (raw.kind === 'var' && typeof raw.index === 'number' && Number.isSafeInteger(raw.index)) {
    return { kind: 'var', index: raw.index }
  }
  if (raw.kind === 'const' && typeof raw.value === 'number' && Number.isSafeInteger(raw.value)) {
    return { kind: 'const', value: raw.value }
  }
  if (raw.kind === 'neg' || raw.kind === 'shl1') {
    const inner = parseRustEGraphTermExpr(raw.inner)
    return inner !== undefined ? { kind: raw.kind, inner } : undefined
  }
  if (raw.kind === 'add' || raw.kind === 'mul') {
    const left = parseRustEGraphTermExpr(raw.left)
    const right = parseRustEGraphTermExpr(raw.right)
    return left !== undefined && right !== undefined ? { kind: raw.kind, left, right } : undefined
  }
  return undefined
}

/* ============================================================================
 * 5. Bridge Factory & Universal Solver / Runtime Adapter
 * ========================================================================== */

/**
 * Create a fail-closed, pure-discrete `RustEngineBridge` connecting TypeScript runtime
 * orchestration to the native compiled `link-bridge` binary with verified pure-TS fallback.
 */
export function createRustEngineBridge(
  configuration?: RustEngineBridgeConfiguration,
): RustEngineBridge {
  const binaryPath = configuration?.binaryPath ?? resolveDefaultLinkBridgeBinaryPath()
  const timeoutMilliseconds =
    configuration?.timeoutMilliseconds ?? DEFAULT_RUST_BRIDGE_TIMEOUT_MILLISECONDS
  const maximumBufferBytes =
    configuration?.maximumBufferBytes ?? DEFAULT_RUST_BRIDGE_MAXIMUM_BUFFER_BYTES
  const allowPureTsFallback = configuration?.allowPureTsFallback ?? true
  const forcePureTsFallback = configuration?.forcePureTsFallback ?? false

  assertPositiveSafeInteger(timeoutMilliseconds, 'configuration.timeoutMilliseconds')
  assertPositiveSafeInteger(maximumBufferBytes, 'configuration.maximumBufferBytes')

  const isNativeBinaryAvailable = (): boolean => existsSync(binaryPath)

  const ping = (): RustBridgePingResult => {
    if (forcePureTsFallback || !isNativeBinaryAvailable()) {
      if (allowPureTsFallback) {
        return Object.freeze({
          ok: true,
          backendUsed: 'pure_ts_fallback',
          protocolVersion: 1,
          capabilities: Object.freeze(['dijkstra', 'mdl_eval']),
          limits: Object.freeze({
            maxNodes: DEFAULT_MAXIMUM_GRAPH_NODES,
            maxEdges: DEFAULT_MAXIMUM_GRAPH_EDGES,
            maxSteps: 65536,
            maxExpansions: 262144,
            maxCandidates: 4096,
          }),
        })
      }
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        protocolVersion: 0,
        capabilities: Object.freeze([]),
        limits: Object.freeze({
          maxNodes: 0,
          maxEdges: 0,
          maxSteps: 0,
          maxExpansions: 0,
          maxCandidates: 0,
        }),
        errorDetail: `Native link-bridge binary unavailable at ${binaryPath}`,
      })
    }

    const raw = invokeNativeBridgeRaw(
      binaryPath,
      '{"op":"ping"}',
      timeoutMilliseconds,
      maximumBufferBytes,
    )
    if (!raw.ok || raw.response.ok !== true) {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        protocolVersion: 0,
        capabilities: Object.freeze([]),
        limits: Object.freeze({
          maxNodes: 0,
          maxEdges: 0,
          maxSteps: 0,
          maxExpansions: 0,
          maxCandidates: 0,
        }),
        errorDetail: raw.ok ? String(raw.response.error ?? 'ping failed') : raw.detail,
      })
    }

    const caps = Array.isArray(raw.response.capabilities)
      ? raw.response.capabilities.filter((item): item is string => typeof item === 'string')
      : []
    const rawLimits = isPlainRecord(raw.response.limits) ? raw.response.limits : {}
    return Object.freeze({
      ok: true,
      backendUsed: 'rust_native',
      protocolVersion:
        typeof raw.response.protocol_version === 'number' ? raw.response.protocol_version : 0,
      capabilities: Object.freeze(caps),
      limits: Object.freeze({
        maxNodes: typeof rawLimits.max_nodes === 'number' ? rawLimits.max_nodes : 0,
        maxEdges: typeof rawLimits.max_edges === 'number' ? rawLimits.max_edges : 0,
        maxSteps: typeof rawLimits.max_steps === 'number' ? rawLimits.max_steps : 0,
        maxExpansions: typeof rawLimits.max_expansions === 'number' ? rawLimits.max_expansions : 0,
        maxCandidates: typeof rawLimits.max_candidates === 'number' ? rawLimits.max_candidates : 0,
      }),
    })
  }

  const solveDijkstraGraph = (request: RustDijkstraGraphRequest): RustDijkstraSolveResult => {
    validateDijkstraRequest(request)
    if (forcePureTsFallback) {
      return solveDijkstraGraphPureTs(request)
    }
    if (!isNativeBinaryAvailable()) {
      if (allowPureTsFallback) {
        return solveDijkstraGraphPureTs(request)
      }
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        status: 'unsolvable',
        solved: false,
        actions: Object.freeze([]),
        finalState: request.start,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        errorDetail: `Native link-bridge binary unavailable at ${binaryPath}`,
      })
    }

    const payload = serializeDijkstraRequest(request)
    const raw = invokeNativeBridgeRaw(
      binaryPath,
      payload,
      timeoutMilliseconds,
      maximumBufferBytes,
    )
    if (!raw.ok || raw.response.ok !== true) {
      const detail = raw.ok ? String(raw.response.error ?? 'solve_dijkstra failed') : raw.detail
      if (allowPureTsFallback && !raw.ok) {
        return solveDijkstraGraphPureTs(request)
      }
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        status: 'unsolvable',
        solved: false,
        actions: Object.freeze([]),
        finalState: request.start,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        errorDetail: detail,
      })
    }

    const status = toUniversalSolveStatus(raw.response.status)
    const actionsRaw = raw.response.actions
    if (status === undefined || !Array.isArray(actionsRaw) || typeof raw.response.solved !== 'boolean') {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        status: 'unsolvable',
        solved: false,
        actions: Object.freeze([]),
        finalState: request.start,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        errorDetail: 'Native solve_dijkstra returned invalid schema',
      })
    }
    const actions: number[] = []
    for (let i = 0; i < actionsRaw.length; i += 1) {
      const entry = actionsRaw[i]
      if (typeof entry !== 'number' || !Number.isSafeInteger(entry) || entry < 0) {
        return Object.freeze({
          ok: false,
          backendUsed: 'rust_native',
          status: 'unsolvable',
          solved: false,
          actions: Object.freeze([]),
          finalState: request.start,
          totalCost: 0n,
          expansions: 0n,
          peakMemoryStates: 1n,
          errorDetail: 'Native solve_dijkstra returned non-integer action id',
        })
      }
      actions.push(entry)
    }

    try {
      return Object.freeze({
        ok: true,
        backendUsed: 'rust_native',
        status,
        solved: raw.response.solved,
        actions: Object.freeze(actions),
        finalState:
          typeof raw.response.final_state === 'number' &&
          Number.isSafeInteger(raw.response.final_state) &&
          raw.response.final_state >= 0 &&
          raw.response.final_state < request.nodeCount
            ? raw.response.final_state
            : request.start,
        totalCost: parseExactBigIntString(raw.response.total_cost, 'total_cost'),
        expansions: parseExactBigIntString(raw.response.expansions, 'expansions'),
        peakMemoryStates: parseExactBigIntString(
          raw.response.peak_memory_states,
          'peak_memory_states',
        ),
      })
    } catch (error) {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        status: 'unsolvable',
        solved: false,
        actions: Object.freeze([]),
        finalState: request.start,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        errorDetail: `Native solve_dijkstra malformed integer field: ${String(error)}`,
      })
    }
  }

  const verifyDijkstraParity = (request: RustDijkstraGraphRequest): RustDijkstraParityReport => {
    validateDijkstraRequest(request)
    const nativeBridge = createRustEngineBridge({
      binaryPath,
      timeoutMilliseconds,
      maximumBufferBytes,
      allowPureTsFallback: false,
      forcePureTsFallback: false,
    })
    const nativeResult = nativeBridge.solveDijkstraGraph(request)
    const pureTsResult = solveDijkstraGraphPureTs(request)
    const differences: string[] = []

    if (!nativeResult.ok) {
      differences.push(`native_not_ok: ${nativeResult.errorDetail ?? 'unknown'}`)
    }
    if (nativeResult.status !== pureTsResult.status) {
      differences.push(`status mismatch: native=${nativeResult.status} ts=${pureTsResult.status}`)
    }
    if (nativeResult.solved !== pureTsResult.solved) {
      differences.push(`solved mismatch: native=${String(nativeResult.solved)} ts=${String(pureTsResult.solved)}`)
    }
    if (nativeResult.finalState !== pureTsResult.finalState) {
      differences.push(`finalState mismatch: native=${nativeResult.finalState} ts=${pureTsResult.finalState}`)
    }
    if (nativeResult.totalCost !== pureTsResult.totalCost) {
      differences.push(
        `totalCost mismatch: native=${nativeResult.totalCost.toString()} ts=${pureTsResult.totalCost.toString()}`,
      )
    }
    if (nativeResult.expansions !== pureTsResult.expansions) {
      differences.push(
        `expansions mismatch: native=${nativeResult.expansions.toString()} ts=${pureTsResult.expansions.toString()}`,
      )
    }
    if (nativeResult.peakMemoryStates !== pureTsResult.peakMemoryStates) {
      differences.push(
        `peakMemoryStates mismatch: native=${nativeResult.peakMemoryStates.toString()} ts=${pureTsResult.peakMemoryStates.toString()}`,
      )
    }
    if (nativeResult.actions.length !== pureTsResult.actions.length) {
      differences.push(
        `actions.length mismatch: native=${nativeResult.actions.length} ts=${pureTsResult.actions.length}`,
      )
    } else {
      for (let i = 0; i < nativeResult.actions.length; i += 1) {
        if (nativeResult.actions[i] !== pureTsResult.actions[i]) {
          differences.push(
            `actions[${i}] mismatch: native=${String(nativeResult.actions[i])} ts=${String(pureTsResult.actions[i])}`,
          )
          break
        }
      }
    }

    return Object.freeze({
      parityExact: differences.length === 0,
      nativeResult,
      pureTsResult,
      differences: Object.freeze(differences),
    })
  }

  const evaluateSpecialistMdl = (request: RustSpecialistMdlRequest): RustSpecialistMdlResult => {
    assertPositiveSafeInteger(request.numStates, 'request.numStates')
    assertPositiveSafeInteger(request.numActions, 'request.numActions')
    assertNonNegativeSafeInteger(request.initialState, 'request.initialState')
    if (request.initialState >= request.numStates) {
      throw new RangeError('request.initialState must be < request.numStates')
    }
    assertPositiveSafeInteger(request.maxDlBits, 'request.maxDlBits')
    assertNonNegativeSafeInteger(request.mdlWeight, 'request.mdlWeight')
    assertPositiveSafeInteger(request.maxExecSteps, 'request.maxExecSteps')

    const expectedTableLen = request.numStates * request.numActions
    if (
      request.nextStateTable.length !== expectedTableLen ||
      request.stepCostTable.length !== expectedTableLen
    ) {
      throw new RangeError(
        'request.nextStateTable and stepCostTable lengths must equal numStates * numActions',
      )
    }
    if (request.stateFlags.length !== request.numStates) {
      throw new RangeError('request.stateFlags length must equal numStates')
    }
    for (let i = 0; i < expectedTableLen; i += 1) {
      const nxt = request.nextStateTable[i]!
      const cost = request.stepCostTable[i]!
      if (!Number.isSafeInteger(nxt) || !Number.isSafeInteger(cost)) {
        throw new RangeError(`Transition table entry at ${i} must be a safe integer`)
      }
    }
    for (let i = 0; i < request.numStates; i += 1) {
      assertNonNegativeSafeInteger(request.stateFlags[i]!, `request.stateFlags[${i}]`)
    }
    for (let i = 0; i < request.library.length; i += 1) {
      const skill = request.library[i]!
      for (let j = 0; j < skill.length; j += 1) {
        assertNonNegativeSafeInteger(skill[j]!, `request.library[${i}][${j}]`)
      }
    }
    if (request.candidates.length === 0) {
      throw new RangeError('request.candidates must be non-empty')
    }
    for (let i = 0; i < request.candidates.length; i += 1) {
      const cand = request.candidates[i]!
      if (typeof cand.callSiteBits !== 'bigint' || cand.callSiteBits < 0n) {
        throw new RangeError(`request.candidates[${i}].callSiteBits must be a non-negative bigint`)
      }
      if (cand.disabled !== undefined && typeof cand.disabled !== 'boolean') {
        throw new RangeError(`request.candidates[${i}].disabled must be a boolean when provided`)
      }
      for (let j = 0; j < cand.actions.length; j += 1) {
        assertNonNegativeSafeInteger(cand.actions[j]!, `request.candidates[${i}].actions[${j}]`)
      }
    }

    if (forcePureTsFallback) {
      return evaluateSpecialistMdlPureTs(request)
    }
    if (!isNativeBinaryAvailable()) {
      if (allowPureTsFallback) {
        return evaluateSpecialistMdlPureTs(request)
      }
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        actionBits: 0n,
        libraryDefinitionBits: 0n,
        winnerIndex: null,
        results: Object.freeze([]),
        errorDetail: `Native link-bridge binary unavailable at ${binaryPath}`,
      })
    }

    const payload = serializeSpecialistMdlRequest(request)
    const raw = invokeNativeBridgeRaw(
      binaryPath,
      payload,
      timeoutMilliseconds,
      maximumBufferBytes,
    )
    if (!raw.ok || raw.response.ok !== true) {
      if (allowPureTsFallback && !raw.ok) {
        return evaluateSpecialistMdlPureTs(request)
      }
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        actionBits: 0n,
        libraryDefinitionBits: 0n,
        winnerIndex: null,
        results: Object.freeze([]),
        errorDetail: raw.ok ? String(raw.response.error ?? 'evaluate_specialist_mdl failed') : raw.detail,
      })
    }

    if (
      !Array.isArray(raw.response.results) ||
      raw.response.results.length !== request.candidates.length
    ) {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        actionBits: 0n,
        libraryDefinitionBits: 0n,
        winnerIndex: null,
        results: Object.freeze([]),
        errorDetail: 'Native evaluate_specialist_mdl results array length mismatch',
      })
    }

    try {
      const parsedResults: RustSpecialistCandidateOutcome[] = []
      for (let i = 0; i < raw.response.results.length; i += 1) {
        const item = raw.response.results[i]
        if (!isPlainRecord(item) || typeof item.valid !== 'boolean') {
          return Object.freeze({
            ok: false,
            backendUsed: 'rust_native',
            actionBits: 0n,
            libraryDefinitionBits: 0n,
            winnerIndex: null,
            results: Object.freeze([]),
            errorDetail: `Native evaluate_specialist_mdl malformed result at index ${i}`,
          })
        }
        parsedResults.push(
          Object.freeze({
            candidateIndex:
              typeof item.candidate_index === 'number' && Number.isSafeInteger(item.candidate_index)
                ? item.candidate_index
                : i,
            valid: item.valid,
            totalExecCost: parseExactBigIntString(item.total_exec_cost, 'total_exec_cost'),
            levinMdlScore: parseExactBigIntString(item.levin_mdl_score, 'levin_mdl_score'),
            stepsExecuted: parseExactBigIntString(item.steps_executed, 'steps_executed'),
            callSiteBits: parseExactBigIntString(item.call_site_bits, 'call_site_bits'),
            flatBits: parseExactBigIntString(item.flat_bits, 'flat_bits'),
            twoPartMdlBits: parseExactBigIntString(item.two_part_mdl_bits, 'two_part_mdl_bits'),
            twoPartBitsSaved: parseExactBigIntString(
              item.two_part_bits_saved,
              'two_part_bits_saved',
            ),
          }),
        )
      }

      const winnerRaw = raw.response.winner_index
      if (
        winnerRaw !== null &&
        (typeof winnerRaw !== 'number' ||
          !Number.isSafeInteger(winnerRaw) ||
          winnerRaw < 0 ||
          winnerRaw >= request.candidates.length)
      ) {
        return Object.freeze({
          ok: false,
          backendUsed: 'rust_native',
          actionBits: 0n,
          libraryDefinitionBits: 0n,
          winnerIndex: null,
          results: Object.freeze([]),
          errorDetail: 'Native evaluate_specialist_mdl invalid winner_index',
        })
      }

      return Object.freeze({
        ok: true,
        backendUsed: 'rust_native',
        actionBits: parseExactBigIntString(raw.response.action_bits, 'action_bits'),
        libraryDefinitionBits: parseExactBigIntString(
          raw.response.library_definition_bits,
          'library_definition_bits',
        ),
        winnerIndex: winnerRaw,
        results: Object.freeze(parsedResults),
      })
    } catch (error) {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        actionBits: 0n,
        libraryDefinitionBits: 0n,
        winnerIndex: null,
        results: Object.freeze([]),
        errorDetail: `Native evaluate_specialist_mdl malformed integer field: ${String(error)}`,
      })
    }
  }

  const simplifyEGraph = (
    expression: RustEGraphTermExpr,
    maxIterations: number = 8,
  ): RustEGraphSimplifyResult => {
    assertPositiveSafeInteger(maxIterations, 'maxIterations')
    if (forcePureTsFallback || !isNativeBinaryAvailable()) {
      return Object.freeze({
        ok: false,
        backendUsed: forcePureTsFallback ? 'pure_ts_fallback' : 'rust_native',
        originalCost: 0n,
        simplifiedCost: 0n,
        merges: 0n,
        verifiedEquivalent: false,
        errorDetail: 'Native link-bridge binary required for Rust IntEGraph saturation',
      })
    }

    const payload = JSON.stringify({
      op: 'egraph_simplify',
      expr: expression,
      max_iterations: maxIterations,
    })
    const raw = invokeNativeBridgeRaw(
      binaryPath,
      payload,
      timeoutMilliseconds,
      maximumBufferBytes,
    )
    if (!raw.ok || raw.response.ok !== true) {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        originalCost: 0n,
        simplifiedCost: 0n,
        merges: 0n,
        verifiedEquivalent: false,
        errorDetail: raw.ok ? String(raw.response.error ?? 'egraph_simplify failed') : raw.detail,
      })
    }

    try {
      return Object.freeze({
        ok: true,
        backendUsed: 'rust_native',
        originalCost: parseExactBigIntString(raw.response.original_cost, 'original_cost'),
        simplifiedCost: parseExactBigIntString(raw.response.simplified_cost, 'simplified_cost'),
        merges: parseExactBigIntString(raw.response.merges, 'merges'),
        verifiedEquivalent: raw.response.verified_equivalent === true,
        simplified: parseRustEGraphTermExpr(raw.response.simplified),
      })
    } catch (error) {
      return Object.freeze({
        ok: false,
        backendUsed: 'rust_native',
        originalCost: 0n,
        simplifiedCost: 0n,
        merges: 0n,
        verifiedEquivalent: false,
        errorDetail: `Native egraph_simplify malformed integer field: ${String(error)}`,
      })
    }
  }

  const solveUniversalProblemAccelerated = <State, Action>(
    problem: UniversalDiscreteProblem<State, Action>,
    budget: UniversalSolverBudget,
    options?: {
      readonly maxGraphNodes?: number
      readonly maxGraphEdges?: number
    },
  ): RustAcceleratedProblemSolveResult<State, Action> => {
    const maxGraphNodes = options?.maxGraphNodes ?? DEFAULT_MAXIMUM_GRAPH_NODES
    const maxGraphEdges = options?.maxGraphEdges ?? DEFAULT_MAXIMUM_GRAPH_EDGES
    assertPositiveSafeInteger(maxGraphNodes, 'options.maxGraphNodes')
    assertPositiveSafeInteger(maxGraphEdges, 'options.maxGraphEdges')

    const isViable = problem.isViable ?? (() => true)
    if (!isViable(problem.initialState)) {
      return Object.freeze({
        status: 'unsolvable',
        solved: false,
        actions: Object.freeze([]),
        finalState: problem.initialState,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        backendUsed: forcePureTsFallback || !isNativeBinaryAvailable() ? 'pure_ts_fallback' : 'rust_native',
        materializedNodeCount: 1,
        materializedEdgeCount: 0,
      })
    }
    if (problem.isGoal(problem.initialState)) {
      return Object.freeze({
        status: 'solved',
        solved: true,
        actions: Object.freeze([]),
        finalState: problem.initialState,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        backendUsed: forcePureTsFallback || !isNativeBinaryAvailable() ? 'pure_ts_fallback' : 'rust_native',
        materializedNodeCount: 1,
        materializedEdgeCount: 0,
      })
    }

    if (forcePureTsFallback || !isNativeBinaryAvailable()) {
      const pureSolved = solveUniversalProblem(problem, budget)
      return Object.freeze({
        ...pureSolved,
        backendUsed: 'pure_ts_fallback',
        materializedNodeCount: 0,
        materializedEdgeCount: 0,
      })
    }

    // Deterministically materialize finite reachable graph bounded strictly by BOTH
    // (maxGraphNodes, maxGraphEdges) AND the caller's UniversalSolverBudget so eager BFS
    // never explores beyond (budget.maxExpansions, budget.maxMemoryStates).
    const maxNodesCap =
      budget.maxMemoryStates < BigInt(maxGraphNodes)
        ? Number(budget.maxMemoryStates)
        : maxGraphNodes

    const stateKeyToId = new Map<string, number>()
    const idToState: State[] = []
    const goals: number[] = []
    const viableMask: boolean[] = []
    const edges: RustDijkstraEdge[] = []
    const edgeIndexToAction: Action[] = []

    const initialKey = problem.encodeState(problem.initialState)
    stateKeyToId.set(initialKey, 0)
    idToState.push(problem.initialState)
    viableMask.push(true)

    let exceededMaterialization = false
    let materializedExpansions = 0n
    let cursor = 0
    while (cursor < idToState.length) {
      const currentState = idToState[cursor]!
      if (!problem.isGoal(currentState)) {
        if (materializedExpansions >= budget.maxExpansions) {
          exceededMaterialization = true
          break
        }
        materializedExpansions += 1n
        const actions = problem.actionsFor(currentState)
        for (let i = 0; i < actions.length; i += 1) {
          const action = actions[i]!
          const transition = problem.step(currentState, action)
          if (transition === undefined) {
            continue
          }
          if (!isViable(transition.nextState)) {
            continue
          }
          const nextKey = problem.encodeState(transition.nextState)
          let nextId = stateKeyToId.get(nextKey)
          if (nextId === undefined) {
            if (idToState.length >= maxNodesCap) {
              exceededMaterialization = true
              break
            }
            nextId = idToState.length
            stateKeyToId.set(nextKey, nextId)
            idToState.push(transition.nextState)
            viableMask.push(true)
            if (problem.isGoal(transition.nextState)) {
              goals.push(nextId)
            }
          }
          if (edges.length >= maxGraphEdges) {
            exceededMaterialization = true
            break
          }
          const actionId = edgeIndexToAction.length
          edgeIndexToAction.push(action)
          edges.push({
            from: cursor,
            actionId,
            to: nextId,
            cost: transition.cost,
          })
        }
      }
      if (exceededMaterialization) {
        break
      }
      cursor += 1
    }

    if (exceededMaterialization || goals.length === 0) {
      if (!exceededMaterialization && goals.length === 0) {
        return Object.freeze({
          status: 'unsolvable',
          solved: false,
          actions: Object.freeze([]),
          finalState: problem.initialState,
          totalCost: 0n,
          expansions: BigInt(idToState.length),
          peakMemoryStates: BigInt(idToState.length),
          backendUsed: 'rust_native',
          materializedNodeCount: idToState.length,
          materializedEdgeCount: edges.length,
        })
      }
      const fallbackResult = solveUniversalProblem(problem, budget)
      return Object.freeze({
        ...fallbackResult,
        backendUsed: 'pure_ts_fallback',
        materializedNodeCount: idToState.length,
        materializedEdgeCount: edges.length,
      })
    }

    const rustResult = solveDijkstraGraph({
      nodeCount: idToState.length,
      start: 0,
      goals,
      edges,
      viableMask,
      maxExpansions: budget.maxExpansions,
      maxMemoryStates: budget.maxMemoryStates,
      engineMode: 'universal',
    })

    if (!rustResult.ok) {
      if (allowPureTsFallback) {
        const fallbackResult = solveUniversalProblem(problem, budget)
        return Object.freeze({
          ...fallbackResult,
          backendUsed: 'pure_ts_fallback',
          materializedNodeCount: idToState.length,
          materializedEdgeCount: edges.length,
        })
      }
      return Object.freeze({
        status: 'unsolvable',
        solved: false,
        actions: Object.freeze([]),
        finalState: problem.initialState,
        totalCost: 0n,
        expansions: 0n,
        peakMemoryStates: 1n,
        backendUsed: 'rust_native',
        materializedNodeCount: idToState.length,
        materializedEdgeCount: edges.length,
      })
    }

    if (!rustResult.solved) {
      return Object.freeze({
        status: rustResult.status,
        solved: false,
        actions: Object.freeze([]),
        finalState: problem.initialState,
        totalCost: 0n,
        expansions: rustResult.expansions,
        peakMemoryStates: rustResult.peakMemoryStates,
        backendUsed: rustResult.backendUsed,
        materializedNodeCount: idToState.length,
        materializedEdgeCount: edges.length,
      })
    }

    const concreteActions: Action[] = []
    for (let i = 0; i < rustResult.actions.length; i += 1) {
      const actionId = rustResult.actions[i]!
      const action = edgeIndexToAction[actionId]
      if (action === undefined) {
        throw new Error(`Rust bridge returned out-of-range actionId ${actionId}`)
      }
      concreteActions.push(action)
    }

    const verified = verifyPlanOnProblem(problem, concreteActions)
    if (!verified.valid || verified.totalCost !== rustResult.totalCost) {
      throw new Error('Rust bridge plan failed independent TypeScript verification')
    }

    return Object.freeze({
      status: 'solved',
      solved: true,
      actions: Object.freeze(concreteActions),
      finalState: verified.finalState,
      totalCost: verified.totalCost,
      expansions: rustResult.expansions,
      peakMemoryStates: rustResult.peakMemoryStates,
      backendUsed: rustResult.backendUsed,
      materializedNodeCount: idToState.length,
      materializedEdgeCount: edges.length,
    })
  }

  return Object.freeze({
    binaryPath,
    allowPureTsFallback,
    forcePureTsFallback,
    isNativeBinaryAvailable,
    ping,
    solveDijkstraGraph,
    verifyDijkstraParity,
    evaluateSpecialistMdl,
    simplifyEGraph,
    solveUniversalProblemAccelerated,
  })
}

/**
 * Create a Rust-accelerated universal solver adapter plugging `RustEngineBridge` cleanly into
 * any `VerifiedTaskEnvironment` and `SelfImprovingIntelligence` runtime instance.
 */
export function createRustAcceleratedUniversalAdapter<State, RawObservation, Action>(
  bridge: RustEngineBridge,
  options?: {
    readonly maxGraphNodes?: number
    readonly maxGraphEdges?: number
  },
): RustAcceleratedUniversalAdapter<State, RawObservation, Action> {
  const solveEnvironment = (
    environment: VerifiedTaskEnvironment<State, RawObservation, Action>,
    budget: UniversalSolverBudget,
  ) => {
    const safeProblem: UniversalDiscreteProblem<State, Action> = {
      initialState: environment.problem.initialState,
      encodeState: environment.problem.encodeState,
      ...(environment.problem.encodeAction !== undefined
        ? { encodeAction: environment.problem.encodeAction }
        : {}),
      actionsFor: (state: State): readonly Action[] => {
        const raw = environment.problem.actionsFor(state)
        const safe: Action[] = []
        for (let i = 0; i < raw.length; i += 1) {
          const act = raw[i]!
          if (environment.isActionSafe(state, act)) {
            safe.push(act)
          }
        }
        return safe
      },
      step: (state: State, action: Action) => {
        if (!environment.isActionSafe(state, action)) {
          return undefined
        }
        return environment.problem.step(state, action)
      },
      ...(environment.problem.isViable !== undefined
        ? { isViable: environment.problem.isViable }
        : {}),
      isGoal: environment.problem.isGoal,
    }

    const result = bridge.solveUniversalProblemAccelerated(safeProblem, budget, options)
    if (!result.solved) {
      return Object.freeze({
        solved: false,
        backendUsed: result.backendUsed,
        actions: Object.freeze([]),
        finalState: environment.problem.initialState,
        totalCost: 0n,
        expansions: result.expansions,
      })
    }

    const verified = verifySafeActionPlan(
      environment,
      result.actions,
      BigInt(result.actions.length) + 1n,
    )
    if (!verified.valid || !verified.reachedGoal || verified.unsafeActionBlocked) {
      return Object.freeze({
        solved: false,
        backendUsed: result.backendUsed,
        actions: Object.freeze([]),
        finalState: environment.problem.initialState,
        totalCost: 0n,
        expansions: result.expansions,
      })
    }

    return Object.freeze({
      solved: true,
      backendUsed: result.backendUsed,
      actions: result.actions,
      finalState: verified.finalState,
      totalCost: verified.totalCost,
      expansions: result.expansions,
    })
  }

  const createAcceleratedProposer = (
    resolveEnvironment: (
      query: ProposerQuery<string, Action>,
    ) => VerifiedTaskEnvironment<State, RawObservation, Action> | undefined,
    solverBudget: UniversalSolverBudget,
    proposerOptions?: { readonly name?: string },
  ) => {
    let lastBackendUsed: RustBridgeBackendUsed | undefined
    let rustNativeSolves = 0n
    let pureTsFallbackSolves = 0n

    return {
      name: proposerOptions?.name ?? 'rust_accelerated_universal_proposer',
      getLastBackendUsed: (): RustBridgeBackendUsed | undefined => lastBackendUsed,
      getTotalRustNativeSolves: (): bigint => rustNativeSolves,
      getTotalPureTsFallbackSolves: (): bigint => pureTsFallbackSolves,
      async propose(
        query: ProposerQuery<string, Action>,
      ): Promise<ProposerResponse<string, Action>> {
        const environment = resolveEnvironment(query)
        if (environment === undefined) {
          return { candidates: [], tokensUsed: 0n }
        }
        const outcome = solveEnvironment(environment, solverBudget)
        lastBackendUsed = outcome.backendUsed
        if (!outcome.solved) {
          return { candidates: [], tokensUsed: 0n }
        }
        if (outcome.backendUsed === 'rust_native') {
          rustNativeSolves += 1n
        } else {
          pureTsFallbackSolves += 1n
        }
        return {
          candidates: [
            {
              id: `rust_bridge_${query.taskId}`,
              kind: 'action_plan',
              actions: outcome.actions,
              reportedTokens: 1n,
            },
          ],
          tokensUsed: 1n,
        }
      },
    }
  }

  return Object.freeze({
    bridge,
    solveEnvironment,
    createAcceleratedProposer,
  })
}
