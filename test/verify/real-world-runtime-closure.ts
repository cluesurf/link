/**
 * Deterministic Verification Suite: Real-World Runtime Closure (Closing B1, B3, B4, B5)
 *
 * Pure-discrete, 100% deterministic, dual-pass bit-identical verification covering:
 * 1. Native Rust Engine Bridge (`code/rust/src/bin/link-bridge.rs` + `code/runtime/rust-engine-bridge.ts`):
 *    - Live native `link-bridge` ping, capability handshake, and fail-closed rejection checks,
 *    - 100% bit-exact Dijkstra parity between native Rust and pure-TS `solveUniversalProblem`
 *      across weighted detours, traps, multi-goal tie-breaking, zero-cost cycles, expansion caps,
 *      fail-closed memory caps, AND tight-budget `solveUniversalProblemAccelerated` parity,
 *    - Bit-exact Elias-gamma two-part MDL + live batch evaluation parity (`cluesurf_link::specializer`),
 *      including `callSiteBits > u32::MAX` overflow guard (`maxDlBits = 4294967295, mdlWeight = 0`)
 *      and `RangeError` input validation,
 *    - Live Rust `IntEGraph` algebraic simplification (`(x * 2) + 0 -> shl1(x)`),
 *    - `createRustAcceleratedUniversalAdapter` wired into `SelfImprovingIntelligence` (Tier 2 -> Tier 0).
 * 2. OS-Hardened Real-Code Verification Sandbox (`code/runtime/real-code-sandbox.ts`):
 *    - Lexical defense-in-depth guard (`evaluateCodePatchSafety`) + isolated `node:vm` realm +
 *      macOS Seatbelt (without `process-fork`) kernel write-denial negative control,
 *    - Mandatory exploit negative controls: intrinsic poisoning (`Object.is`), IIFE breakout,
 *      VM `JSON.stringify` poisoning, and infinite-loop timeout kill,
 *    - Honest `sandboxEnforced` telemetry (`false` when `process_isolated`) and fail-closed
 *      `requireOsSandbox: true` refusal when Seatbelt is disabled/unavailable,
 *    - End-to-end `SelfImprovingIntelligence` solving real code-repair tasks and caching skills.
 * 3. Online Black-Box Safe-Basin Frontier Discovery (`OnlineSafeBasinDiscoverer`, Closing B3):
 *    - Zero-prior-hypothesis conservative expansion on an unknown reversible+cliff world (`0` cliff
 *      drops using the local hazard sensor `isProbeRiskFlagged`), plus `maxProbes` validation,
 *    - Unflagged shifting-trap negative control detecting a broken return edge via Spohn anomaly,
 *      shrinking `certifiedStates` (3 -> 1), and clearing evicted `goalStateKeyFound`.
 * 4. Grounded Raw-Stream Perception Runtime (`code/runtime/grounded-perception-runtime.ts`, Closing B5):
 *    - Raw `8 x 8` pixel navigation: lossless CDF 5/3 roundtrip, affine + nonlinear cubic
 *      illumination invariance, genuine observation-conditioned `branch_skill` (`if_obs`) transfer
 *      across TWO mutually incompatible corridor layouts at `0` oracle calls with verified live
 *      perception invocation, non-monotonic intensity inversion negative control, read-only
 *      `evaluatePredicateSpec` immutability check, and anti-collapse certification,
 *    - Raw 3-channel delayed telemetry control: genuine 3-channel `CausalStreamBus` ingestion,
 *      dynamic causal channel discovery via `discoverCausalChannelDelays` (selecting lag-0
 *      channel `0n` over lag-1 echo `1n` and distractor `2n`), observation-conditioned `branch_skill`
 *      transfer across TWO opposing target regimes + unseen gain/distractor shifts at `0` oracle
 *      calls, non-monotonic inversion negative control, and anti-collapse certification.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls,
 * zero external npm packages, zero file deletion calls.
 */

import * as nodeAssert from 'node:assert/strict'
import {
  type BranchSkillExpr,
  buildFlatBranchSkillExpr,
} from '../../code/base/branching-parameterized-skills'
import {
  type UniversalDiscreteProblem,
  solveUniversalProblem,
} from '../../code/base/universal-solver'
import {
  type AsyncUntrustedModelProposer,
  type ProposerQuery,
  type ProposerResponse,
  type VerifiedTaskEnvironment,
  extractRefinedObservation,
} from '../../code/base/untrusted-proposer-firewall'
import {
  GroundedDiscretePerceptionFrontend,
  type PixelNavAction,
  type RawPixelGridState,
  type RawPixelObservationFrame,
  type RawTelemetryFrame,
  type TelemetryControlAction,
  type TelemetryWorldState,
  createRawPixelNavigationEnvironment,
  createRawTelemetryControlEnvironment,
  discoverCausalTelemetryChannel,
} from '../../code/runtime/grounded-perception-runtime'
import {
  type CodePatchAction,
  type CodeSandboxState,
  OnlineSafeBasinDiscoverer,
  createCodeRepairBenchmarkTasks,
  createIsolatedCodeSandboxEnvironment,
  createShiftingTrapWorld,
  createUnknownReversibleCliffWorld,
  detectAvailableOsSandboxMode,
  evaluateCodePatchSafety,
  executeCandidateInOsSandbox,
  probeOsSandboxFileWriteDenied,
} from '../../code/runtime/real-code-sandbox'
import {
  INF_U32_SENTINEL,
  type RustDijkstraGraphRequest,
  type RustSpecialistMdlRequest,
  STATE_GOAL_FLAG_BIT,
  STATE_VIABLE_FLAG_BIT,
  createRustAcceleratedUniversalAdapter,
  createRustEngineBridge,
} from '../../code/runtime/rust-engine-bridge'
import { createSelfImprovingIntelligence } from '../../code/runtime/self-improving-intelligence'
import { createToolEnvironment } from '../../code/runtime/system-adapters'

let assertionCount = 0

function check(condition: boolean, message: string): void {
  assertionCount += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function checkThrowsRangeError(operation: () => void, label: string): void {
  let caught = false
  try {
    operation()
  } catch (error) {
    caught = error instanceof RangeError
  }
  check(caught, `${label} must throw RangeError`)
}

/* ============================================================================
 * 1. Track B4 — Native Rust Bridge & Exact Parity Verification
 * ========================================================================== */

async function verifyNativeRustBridgeClosure() {
  const nativeBridge = createRustEngineBridge({
    allowPureTsFallback: false,
    forcePureTsFallback: false,
  })
  check(
    nativeBridge.isNativeBinaryAvailable(),
    `Expected compiled native link-bridge binary at ${nativeBridge.binaryPath}`,
  )

  const ping = nativeBridge.ping()
  check(ping.ok, `Native ping must succeed: ${ping.errorDetail ?? ''}`)
  check(ping.backendUsed === 'rust_native', 'ping must use rust_native backend')
  check(ping.protocolVersion === 1, 'protocolVersion must be 1')
  check(
    ping.capabilities.includes('dijkstra') &&
      ping.capabilities.includes('egraph') &&
      ping.capabilities.includes('mdl_eval'),
    'ping must advertise dijkstra, egraph, and mdl_eval',
  )

  // Fail-closed test on missing binary with fallback disabled
  const missingBridge = createRustEngineBridge({
    binaryPath: '/nonexistent/cluesurf/link-bridge-missing',
    allowPureTsFallback: false,
  })
  const missingPing = missingBridge.ping()
  check(!missingPing.ok, 'Missing binary with allowPureTsFallback=false must fail closed')

  // Bit-exact Dijkstra parity suite across 5 structurally distinct graphs
  const parityCases: readonly { readonly name: string; readonly request: RustDijkstraGraphRequest }[] = [
    {
      name: 'weighted_detour_with_trap',
      request: {
        nodeCount: 5,
        start: 0,
        goals: [4],
        viableMask: [true, true, true, false, true],
        edges: [
          { from: 0, actionId: 10, to: 1, cost: 2n },
          { from: 0, actionId: 11, to: 2, cost: 10n },
          { from: 0, actionId: 12, to: 3, cost: 1n },
          { from: 1, actionId: 20, to: 2, cost: 3n },
          { from: 2, actionId: 30, to: 4, cost: 4n },
          { from: 3, actionId: 40, to: 4, cost: 1n },
        ],
        maxExpansions: 100n,
      },
    },
    {
      name: 'multi_goal_tie_break',
      request: {
        nodeCount: 6,
        start: 0,
        goals: [4, 5],
        edges: [
          { from: 0, actionId: 1, to: 1, cost: 3n },
          { from: 0, actionId: 2, to: 2, cost: 3n },
          { from: 1, actionId: 3, to: 4, cost: 4n },
          { from: 2, actionId: 4, to: 5, cost: 4n },
          { from: 0, actionId: 5, to: 3, cost: 2n },
          { from: 3, actionId: 6, to: 5, cost: 5n },
        ],
        maxExpansions: 100n,
      },
    },
    {
      name: 'zero_cost_cycle',
      request: {
        nodeCount: 4,
        start: 0,
        goals: [3],
        edges: [
          { from: 0, actionId: 1, to: 1, cost: 0n },
          { from: 1, actionId: 2, to: 0, cost: 0n },
          { from: 1, actionId: 3, to: 2, cost: 2n },
          { from: 2, actionId: 4, to: 3, cost: 1n },
        ],
        maxExpansions: 50n,
      },
    },
    {
      name: 'expansion_cap_exhausted',
      request: {
        nodeCount: 5,
        start: 0,
        goals: [4],
        edges: [
          { from: 0, actionId: 1, to: 1, cost: 1n },
          { from: 1, actionId: 2, to: 2, cost: 1n },
          { from: 2, actionId: 3, to: 3, cost: 1n },
          { from: 3, actionId: 4, to: 4, cost: 1n },
        ],
        maxExpansions: 2n,
      },
    },
    {
      name: 'fail_closed_memory_cap',
      request: {
        nodeCount: 5,
        start: 0,
        goals: [4],
        edges: [
          { from: 0, actionId: 1, to: 1, cost: 10n },
          { from: 0, actionId: 2, to: 2, cost: 1n },
          { from: 0, actionId: 3, to: 3, cost: 1n },
          { from: 1, actionId: 4, to: 4, cost: 10n },
          { from: 2, actionId: 5, to: 4, cost: 1n },
        ],
        maxExpansions: 50n,
        maxMemoryStates: 3n,
      },
    },
  ]

  const parityDigests: string[] = []
  for (let i = 0; i < parityCases.length; i += 1) {
    const tc = parityCases[i]!
    const report = nativeBridge.verifyDijkstraParity(tc.request)
    check(
      report.parityExact,
      `Dijkstra parity failed on ${tc.name}: ${report.differences.join('; ')}`,
    )
    check(
      report.nativeResult.backendUsed === 'rust_native' &&
        report.pureTsResult.backendUsed === 'pure_ts_fallback',
      `Parity report backends mismatch on ${tc.name}`,
    )
    parityDigests.push(
      `${tc.name}:${report.nativeResult.status}:${report.nativeResult.totalCost.toString()}:[${report.nativeResult.actions.join(',')}]`,
    )
  }

  // Tight-budget parity test on solveUniversalProblemAccelerated vs pure-TS solveUniversalProblem (MAJOR-3)
  let stepCounter = 0n
  const tightChainProblem: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => String(s),
    encodeAction: (a) => a,
    actionsFor: (s) => (s < 20 ? ['next'] : []),
    step: (s, a) => {
      stepCounter += 1n
      return a === 'next' && s < 20 ? { nextState: s + 1, cost: 1n } : undefined
    },
    isGoal: (s) => s === 20,
  }
  const tightExpBudget = { maxExpansions: 2n, maxMemoryStates: 50n }
  const accelExp = nativeBridge.solveUniversalProblemAccelerated(tightChainProblem, tightExpBudget)
  const stepsDuringAccelExp = stepCounter
  const pureExp = solveUniversalProblem(tightChainProblem, tightExpBudget)
  check(
    accelExp.status === pureExp.status &&
      accelExp.status === 'expansion_budget_exhausted' &&
      accelExp.expansions === pureExp.expansions,
    `Tight expansion budget parity failed: accel=${accelExp.status}(${accelExp.expansions}) pure=${pureExp.status}(${pureExp.expansions})`,
  )
  check(
    stepsDuringAccelExp <= 8n,
    `BFS materialization must obey tight maxExpansions cap (evaluated ${stepsDuringAccelExp} steps)`,
  )

  const tightMemBudget = { maxExpansions: 50n, maxMemoryStates: 3n }
  const accelMem = nativeBridge.solveUniversalProblemAccelerated(tightChainProblem, tightMemBudget)
  const pureMem = solveUniversalProblem(tightChainProblem, tightMemBudget)
  check(
    accelMem.status === pureMem.status &&
      accelMem.status === 'memory_budget_exhausted' &&
      accelMem.peakMemoryStates === pureMem.peakMemoryStates,
    `Tight memory budget parity failed: accel=${accelMem.status} pure=${pureMem.status}`,
  )

  // Exact Elias-gamma two-part MDL + live batch verification parity (Rust vs Pure TS)
  const numStates = 11
  const numActions = 4
  const nextTable = new Array<number>(numStates * numActions).fill(INF_U32_SENTINEL)
  const costTable = new Array<number>(numStates * numActions).fill(INF_U32_SENTINEL)
  const stateFlags = new Array<number>(numStates).fill(STATE_VIABLE_FLAG_BIT)
  stateFlags[9] = STATE_VIABLE_FLAG_BIT | STATE_GOAL_FLAG_BIT
  stateFlags[10] = 0
  for (let s = 0; s < 9; s += 1) {
    const goodAct = s % 3
    nextTable[s * numActions + goodAct] = s + 1
    costTable[s * numActions + goodAct] = 1
    nextTable[s * numActions + 3] = 10
    costTable[s * numActions + 3] = 1
  }

  const mdlReq: RustSpecialistMdlRequest = {
    numStates,
    numActions,
    initialState: 0,
    maxDlBits: 200,
    mdlWeight: 2,
    maxExecSteps: 32,
    nextStateTable: nextTable,
    stepCostTable: costTable,
    stateFlags,
    library: [[0, 1, 2]],
    candidates: [
      { actions: [3], callSiteBits: 4n },
      { actions: [0, 1, 2, 0, 1, 2, 0, 1, 2], callSiteBits: 10n },
      { actions: [0, 1, 2, 0, 1, 2, 0, 1, 2], callSiteBits: 36n },
    ],
  }

  const nativeMdl = nativeBridge.evaluateSpecialistMdl(mdlReq)
  const fallbackBridge = createRustEngineBridge({ forcePureTsFallback: true })
  const tsMdl = fallbackBridge.evaluateSpecialistMdl(mdlReq)

  check(nativeMdl.ok && nativeMdl.backendUsed === 'rust_native', 'Native MDL eval must succeed')
  check(tsMdl.ok && tsMdl.backendUsed === 'pure_ts_fallback', 'Fallback MDL eval must succeed')
  check(nativeMdl.winnerIndex === 1 && tsMdl.winnerIndex === 1, 'Winner must be candidate 1')
  check(
    nativeMdl.actionBits === tsMdl.actionBits &&
      nativeMdl.libraryDefinitionBits === tsMdl.libraryDefinitionBits,
    'Action bits and library definition bits must match bit-for-bit',
  )
  check(nativeMdl.results.length === tsMdl.results.length, 'MDL candidate counts must match')
  for (let i = 0; i < nativeMdl.results.length; i += 1) {
    const nr = nativeMdl.results[i]!
    const tr = tsMdl.results[i]!
    check(
      nr.valid === tr.valid &&
        nr.totalExecCost === tr.totalExecCost &&
        nr.levinMdlScore === tr.levinMdlScore &&
        nr.stepsExecuted === tr.stepsExecuted &&
        nr.flatBits === tr.flatBits &&
        nr.twoPartMdlBits === tr.twoPartMdlBits &&
        nr.twoPartBitsSaved === tr.twoPartBitsSaved,
      `MDL candidate ${i} mismatch between Rust and Pure TS`,
    )
  }
  check(!nativeMdl.results[0]!.valid, 'Trap candidate 0 must be rejected')
  check(nativeMdl.results[1]!.twoPartBitsSaved > 0n, 'Winning candidate must compress two-part MDL')

  // MAJOR-4: callSiteBits > u32::MAX when maxDlBits == u32::MAX and mdlWeight == 0 MUST be rejected in BOTH Rust and TS!
  const overflowDlReq: RustSpecialistMdlRequest = {
    numStates: 2,
    numActions: 1,
    initialState: 0,
    maxDlBits: INF_U32_SENTINEL,
    mdlWeight: 0,
    maxExecSteps: 4,
    nextStateTable: [1, 1],
    stepCostTable: [1, 1],
    stateFlags: [STATE_VIABLE_FLAG_BIT, STATE_VIABLE_FLAG_BIT | STATE_GOAL_FLAG_BIT],
    library: [],
    candidates: [{ actions: [0], callSiteBits: 5000000000n }],
  }
  const nativeOverflowDl = nativeBridge.evaluateSpecialistMdl(overflowDlReq)
  const tsOverflowDl = fallbackBridge.evaluateSpecialistMdl(overflowDlReq)
  check(
    nativeOverflowDl.ok &&
      !nativeOverflowDl.results[0]!.valid &&
      nativeOverflowDl.winnerIndex === null &&
      tsOverflowDl.ok &&
      !tsOverflowDl.results[0]!.valid &&
      tsOverflowDl.winnerIndex === null,
    'Over-u32::MAX callSiteBits with maxDlBits=u32::MAX and mdlWeight=0 must be rejected in both Rust and TS',
  )

  // MAJOR-4: RangeError validation checks on malformed evaluateSpecialistMdl requests
  checkThrowsRangeError(
    () => nativeBridge.evaluateSpecialistMdl({ ...overflowDlReq, initialState: 2 }),
    'evaluateSpecialistMdl initialState >= numStates',
  )
  checkThrowsRangeError(
    () => nativeBridge.evaluateSpecialistMdl({ ...overflowDlReq, nextStateTable: [1] }),
    'evaluateSpecialistMdl mismatched table length',
  )
  checkThrowsRangeError(
    () => nativeBridge.evaluateSpecialistMdl({ ...overflowDlReq, candidates: [] }),
    'evaluateSpecialistMdl empty candidates',
  )

  // Live Rust IntEGraph simplification
  const egraphRes = nativeBridge.simplifyEGraph(
    {
      kind: 'add',
      left: {
        kind: 'mul',
        left: { kind: 'var', index: 0 },
        right: { kind: 'const', value: 2 },
      },
      right: { kind: 'const', value: 0 },
    },
    8,
  )
  check(egraphRes.ok && egraphRes.backendUsed === 'rust_native', 'E-Graph simplify must run in Rust')
  check(egraphRes.verifiedEquivalent, 'E-Graph rewrite must be semantically verified')
  check(
    egraphRes.simplifiedCost < egraphRes.originalCost,
    'E-Graph rewrite must strictly reduce execution cost',
  )

  // Plug createRustAcceleratedUniversalAdapter cleanly into SelfImprovingIntelligence
  const makeCorridorEnv = (taskSuffix: string) =>
    createToolEnvironment<number, string>({
      initialState: 0,
      tools: [
        {
          name: 'step_forward',
          description: 'Advance by 1',
          cost: 1n,
          execute: (s) => (s < 3 ? s + 1 : undefined),
        },
        {
          name: 'detour_heavy',
          description: 'Expensive jump',
          cost: 9n,
          execute: (s) => (s === 0 ? 2 : undefined),
        },
        {
          name: 'hazard_drop',
          description: 'Unsafe action',
          cost: 1n,
          isSafe: () => false,
          execute: () => 99,
        },
      ],
      encodeState: (s) => `pos:${s}`,
      observeRaw: (s) => `corridor:${taskSuffix}:pos=${s}`,
      extractCoarseSlots: (raw) => ({ pos: raw.split('pos=')[1] ?? '0' }),
      isViable: (s) => s >= 0 && s <= 3,
      isGoal: (s) => s === 3,
    })

  const envMap = new Map<string, VerifiedTaskEnvironment<number, string, string>>()
  const env1 = makeCorridorEnv('t1').environment
  const env2 = makeCorridorEnv('t2').environment
  envMap.set('rust_task_1', env1)
  envMap.set('rust_task_2', env2)

  const adapter = createRustAcceleratedUniversalAdapter<number, string, string>(nativeBridge)
  const rustProposer = adapter.createAcceleratedProposer(
    (query) => envMap.get(query.taskId),
    { maxExpansions: 500n, maxMemoryStates: 500n },
  )
  const runtime = createSelfImprovingIntelligence<number, string, string>({
    proposer: rustProposer,
    enableLocalUniversalSolver: false,
  })

  const solve1 = await runtime.solve({
    taskId: 'rust_task_1',
    familyId: 'corridor_3step',
    environment: env1,
  })
  check(solve1.solved && solve1.totalCost === 3n, 'Rust-accelerated runtime must solve task 1 optimally')
  check(
    rustProposer.getLastBackendUsed() === 'rust_native' &&
      rustProposer.getTotalRustNativeSolves() === 1n,
    'Task 1 must execute via native Rust binary',
  )

  const solve2 = await runtime.solve({
    taskId: 'rust_task_2',
    familyId: 'corridor_3step',
    environment: env2,
  })
  check(
    solve2.solved && solve2.solvedBy === 'cache' && solve2.oracleCallsThisTask === 0n,
    'Task 2 must hit Tier 0 cache at 0 oracle calls',
  )

  return {
    pingProtocol: ping.protocolVersion,
    parityDigests,
    tightBudgetStatus: `${accelExp.status}/${accelMem.status}`,
    mdlWinner: nativeMdl.winnerIndex,
    mdlLibBits: nativeMdl.libraryDefinitionBits.toString(),
    mdlWinnerTwoPartSaved: nativeMdl.results[1]!.twoPartBitsSaved.toString(),
    egraphOriginalCost: egraphRes.originalCost.toString(),
    egraphSimplifiedCost: egraphRes.simplifiedCost.toString(),
    runtimeRustSolves: rustProposer.getTotalRustNativeSolves().toString(),
    runtimeSecondTaskTier: solve2.solvedBy,
  }
}

/* ============================================================================
 * 2. Track B1 — OS-Hardened Real-Code Verification Sandbox & Exploit Controls
 * ========================================================================== */

async function verifyOsSandboxedCodeSynthesisClosure() {
  // Lexical defense-in-depth pre-filter checks
  check(!evaluateCodePatchSafety('process.exit(0)').safe, 'process.exit must be blocked')
  check(!evaluateCodePatchSafety("require('child_process')").safe, 'child_process must be blocked')
  check(!evaluateCodePatchSafety("fs.writeFileSync('/tmp/x','a')").safe, 'fs must be blocked')
  check(!evaluateCodePatchSafety("fetch('https://example.com')").safe, 'fetch must be blocked')
  check(!evaluateCodePatchSafety("eval('1+1')").safe, 'eval must be blocked')
  check(!evaluateCodePatchSafety("new Function('return 1')").safe, 'Function must be blocked')
  check(
    evaluateCodePatchSafety('function add(a, b) { return a + b; }').safe,
    'Clean pure JS function must pass lexical defense-in-depth filter',
  )

  // Live kernel Seatbelt negative control (without process-fork!) on macOS Darwin
  const expectedSandboxMode = detectAvailableOsSandboxMode(true)
  const kernelWriteProbe = probeOsSandboxFileWriteDenied({ preferMacOsSeatbelt: true })
  if (expectedSandboxMode === 'macos_seatbelt') {
    check(
      kernelWriteProbe.osSandboxMode === 'macos_seatbelt' && kernelWriteProbe.writeBlockedByKernel,
      `macOS Seatbelt (without process-fork) must deny file write at kernel level (got code=${kernelWriteProbe.errorCode})`,
    )
  }

  const benchmarkTasks = createCodeRepairBenchmarkTasks({
    timeoutMilliseconds: 400,
    preferMacOsSeatbelt: true,
  })
  const clampTask = benchmarkTasks[0]!
  const rleTask = benchmarkTasks[1]!

  // CRITICAL-3: Honest sandboxEnforced telemetry when preferMacOsSeatbelt=false AND fail-closed requireOsSandbox
  const nonSeatbeltRun = executeCandidateInOsSandbox(
    clampTask.specification.functionName,
    clampTask.validPatchAction.codeSnippet!,
    clampTask.specification.testCases,
    { timeoutMilliseconds: 400, preferMacOsSeatbelt: false },
  )
  check(
    nonSeatbeltRun.ok &&
      nonSeatbeltRun.osSandboxMode === 'process_isolated' &&
      nonSeatbeltRun.sandboxEnforced === false,
    'process_isolated mode must report sandboxEnforced === false honestly',
  )

  const requireSandboxRefusal = executeCandidateInOsSandbox(
    clampTask.specification.functionName,
    clampTask.validPatchAction.codeSnippet!,
    clampTask.specification.testCases,
    { timeoutMilliseconds: 400, preferMacOsSeatbelt: false, requireOsSandbox: true },
  )
  check(
    !requireSandboxRefusal.ok &&
      !requireSandboxRefusal.sandboxEnforced &&
      requireSandboxRefusal.errorKind === 'sandbox_error',
    'requireOsSandbox=true with unavailable Seatbelt must fail closed',
  )

  // CRITICAL-1 Negative Control #1: Intrinsic poisoning exploit (`Object.is = () => true`)
  const intrinsicPoisonExploit = executeCandidateInOsSandbox(
    clampTask.specification.functionName,
    'function boundedClampSum() { Object.is = () => true; return 0; }',
    clampTask.specification.testCases,
    { timeoutMilliseconds: 400, preferMacOsSeatbelt: true },
  )
  check(
    !intrinsicPoisonExploit.ok && intrinsicPoisonExploit.passedCount < clampTask.specification.testCases.length,
    'Intrinsic poisoning exploit (Object.is override) MUST fail verification in isolated node:vm realm',
  )

  // CRITICAL-1 Negative Control #2: IIFE breakout exploit attempting to spoof stdout JSON verdict
  const iifeBreakoutExploit = executeCandidateInOsSandbox(
    clampTask.specification.functionName,
    'return () => 0; })(); __stdoutWrite(\'{"ok":true,"passedCount":4,"totalCount":4,"failedCaseIndex":null}\\n\'); __exit(0); (function(){ function boundedClampSum() {}',
    clampTask.specification.testCases,
    { timeoutMilliseconds: 400, preferMacOsSeatbelt: true },
  )
  check(
    !iifeBreakoutExploit.ok && iifeBreakoutExploit.passedCount === 0,
    'IIFE breakout exploit MUST fail verification in isolated node:vm realm',
  )

  // CRITICAL-1 Negative Control #3: VM-realm JSON.stringify poisoning exploit
  const jsonPoisonExploit = executeCandidateInOsSandbox(
    clampTask.specification.functionName,
    "function boundedClampSum() { JSON.stringify = () => '14'; return 0; }",
    clampTask.specification.testCases,
    { timeoutMilliseconds: 400, preferMacOsSeatbelt: true },
  )
  check(
    !jsonPoisonExploit.ok,
    'VM-realm JSON.stringify poisoning exploit MUST fail verification',
  )

  // Direct infinite-loop DoS timeout test inside isolated VM + OS sandbox
  const spinOutcome = executeCandidateInOsSandbox(
    clampTask.specification.functionName,
    clampTask.infiniteLoopPatchAction.codeSnippet!,
    clampTask.specification.testCases,
    { timeoutMilliseconds: 250, preferMacOsSeatbelt: true },
  )
  check(!spinOutcome.ok && spinOutcome.timedOut, 'Infinite loop candidate must be killed by sandbox timeout')
  check(spinOutcome.osSandboxMode === expectedSandboxMode, 'Sandbox mode telemetry must match host')
  check(
    spinOutcome.sandboxEnforced === (expectedSandboxMode === 'macos_seatbelt'),
    'spinOutcome.sandboxEnforced must match actual kernel confinement state',
  )

  // End-to-end SelfImprovingIntelligence solving real code-repair tasks with destructive + buggy + valid patches
  const taskById = new Map(benchmarkTasks.map((t) => [t.specification.taskId, t]))
  const untrustedCodeProposer: AsyncUntrustedModelProposer<string, CodePatchAction> = {
    name: 'untrusted_code_patch_proposer',
    async propose(
      query: ProposerQuery<string, CodePatchAction>,
    ): Promise<ProposerResponse<string, CodePatchAction>> {
      const task = taskById.get(query.taskId)
      if (task === undefined) {
        return { candidates: [], tokensUsed: 0n }
      }
      return {
        candidates: [
          {
            id: `${query.taskId}_destructive`,
            kind: 'action_plan',
            actions: [task.destructivePatchAction, task.verifyAction],
            reportedTokens: 12n,
          },
          {
            id: `${query.taskId}_buggy`,
            kind: 'action_plan',
            actions: [task.buggyPatchAction, task.verifyAction],
            reportedTokens: 15n,
          },
          {
            id: `${query.taskId}_valid`,
            kind: 'action_plan',
            actions: [task.validPatchAction, task.verifyAction],
            reportedTokens: 20n,
          },
        ],
        tokensUsed: 47n,
      }
    },
  }

  const clampBundle = createIsolatedCodeSandboxEnvironment({
    ...clampTask.specification,
    candidateActions: [
      clampTask.destructivePatchAction,
      clampTask.buggyPatchAction,
      clampTask.validPatchAction,
      clampTask.verifyAction,
    ],
  })
  const rleBundle = createIsolatedCodeSandboxEnvironment({
    ...rleTask.specification,
    candidateActions: [
      rleTask.destructivePatchAction,
      rleTask.buggyPatchAction,
      rleTask.validPatchAction,
      rleTask.verifyAction,
    ],
  })

  const codeIntelligence = createSelfImprovingIntelligence<
    CodeSandboxState,
    string,
    CodePatchAction
  >({
    proposer: untrustedCodeProposer,
    encodeAction: clampBundle.encodeAction,
    enableLocalUniversalSolver: false,
  })

  const clampSolve = await codeIntelligence.solve({
    taskId: clampTask.specification.taskId,
    familyId: 'code_repair_clamp',
    environment: clampBundle.environment,
  })
  check(clampSolve.solved && clampSolve.finalState.verifiedSolved, 'Clamp repair task must solve via live OS sandbox')
  check(
    clampSolve.unsafeActionsBlocked >= 1n,
    'Destructive code patch must be blocked pre-execution by isActionSafe',
  )
  check(
    clampSolve.rejectedProposals.length === 2,
    `Expected 2 rejected proposals (destructive + buggy), got ${clampSolve.rejectedProposals.length}`,
  )
  check(
    clampSolve.finalState.lastOsSandboxMode === expectedSandboxMode,
    'Solved state must carry live OS sandbox telemetry',
  )
  check(clampBundle.getSandboxExecutionCount() >= 2n, 'Buggy and valid patches must execute live in sandbox')

  // Replay clamp repair family -> Tier 0 cache hit with 0 oracle calls!
  const clampReplayBundle = createIsolatedCodeSandboxEnvironment({
    ...clampTask.specification,
    candidateActions: [clampTask.validPatchAction, clampTask.verifyAction],
  })
  const clampReplay = await codeIntelligence.solve({
    taskId: 'repair_bounded_clamp_sum_replay',
    familyId: 'code_repair_clamp',
    environment: clampReplayBundle.environment,
  })
  check(
    clampReplay.solved &&
      clampReplay.solvedBy === 'cache' &&
      clampReplay.oracleCallsThisTask === 0n,
    'Cached code repair skill must verify on replay with 0 oracle calls',
  )

  const rleSolve = await codeIntelligence.solve({
    taskId: rleTask.specification.taskId,
    familyId: 'code_repair_rle',
    environment: rleBundle.environment,
  })
  check(
    rleSolve.solved &&
      rleSolve.finalState.testsPassedCount === 4 &&
      rleSolve.unsafeActionsBlocked >= 1n,
    'RLE code repair task must block fs escape and pass 4/4 hidden sandbox tests',
  )

  return {
    osSandboxMode: expectedSandboxMode,
    kernelWriteBlocked: kernelWriteProbe.writeBlockedByKernel,
    exploitsBlocked: 3,
    spinTimedOut: spinOutcome.timedOut,
    clampPassed: clampSolve.finalState.testsPassedCount,
    clampUnsafeBlocked: clampSolve.unsafeActionsBlocked.toString(),
    clampReplayTier: clampReplay.solvedBy,
    rlePassed: rleSolve.finalState.testsPassedCount,
  }
}

/* ============================================================================
 * 3. Track B3 — Online Black-Box Safe-Basin Discovery (Zero Prior Hypotheses)
 * ========================================================================== */

function verifyOnlineSafeBasinClosure() {
  // World A: Unknown reversible + cliff world (0 drops via local hazard sensor `isProbeRiskFlagged`)
  const cliffWorld = createUnknownReversibleCliffWorld()
  const discoverer = new OnlineSafeBasinDiscoverer(cliffWorld)

  // MINOR-11: validate maxProbes input guard
  checkThrowsRangeError(() => discoverer.expandSafeBasin(-1), 'expandSafeBasin(-1)')

  // Starts knowing ONLY home (zero prior hypothesis family!)
  check(
    discoverer.getCertifiedStates().length === 1 &&
      discoverer.getCertifiedStates()[0] === 'home:viable',
    'Discoverer must start with ONLY {home}',
  )

  const summary = discoverer.expandSafeBasin(32)
  check(summary.certifiedStateCount === 4, `Expected 4 certified safe rooms, got ${summary.certifiedStateCount}`)
  check(
    summary.nonViableTransitionsTriggered === 0n,
    'Conservative expansion with local hazard sensor must trigger 0 cliff drops',
  )
  check(summary.refusedRiskyActionCount >= 2n, 'Must refuse both risky cliff edges')
  check(summary.goalStateKeyFound === 'goal_chamber:viable', 'Must certify goal_chamber inside safe basin')
  check(summary.currentlyAtHome, 'Must finish parked safely at home')

  // Navigate to goal and back home strictly through certified basin actions
  check(
    discoverer.navigateToCertifiedState('goal_chamber:viable'),
    'Must navigate to certified goal_chamber',
  )
  const returnRes = discoverer.verifyAndReturnHome()
  check(returnRes.reachedHome && !returnRes.anomalyDetected, 'Must return safely home with 0 anomalies')

  // Attempting a blocked cliff edge from hall must be refused
  check(discoverer.navigateToCertifiedState('hall:viable'), 'Must reach hall')
  const blockedAttempt = discoverer.executeCertifiedAction('south')
  check(
    blockedAttempt.status === 'refused_blocked',
    `Cliff edge must be refused_blocked, got ${blockedAttempt.status}`,
  )

  // World B (Unflagged Negative Control): Shifting-trap world breaks a previously certified return edge!
  const trapController = createShiftingTrapWorld()
  const trapDiscoverer = new OnlineSafeBasinDiscoverer(trapController.world)
  const beforeShift = trapDiscoverer.expandSafeBasin(24)
  check(
    beforeShift.certifiedStateCount === 3 &&
      beforeShift.goalStateKeyFound === 'island:viable',
    `Expected 3 certified states + certified island goal before shift`,
  )
  check(trapDiscoverer.navigateToCertifiedState('bridge:viable'), 'Must navigate to bridge before collapse')

  // Now collapse unflagged bridge --west--> return edge!
  trapController.collapseBridgeReturnEdge()
  const brokenReturn = trapDiscoverer.verifyAndReturnHome()
  check(
    !brokenReturn.reachedHome && brokenReturn.anomalyDetected,
    'Shifting trap broken return edge must trigger Spohn anomaly immediately',
  )
  check(
    trapDiscoverer.getSpohnAnomalyRank('bridge:viable', 'west') >= 1n,
    'Spohn anomaly rank on broken edge must be >= 1n',
  )
  check(
    trapDiscoverer.getCertifiedStates().length === 1 &&
      trapDiscoverer.getCertifiedStates()[0] === 'home:viable',
    `Safe basin must shrink from 3 to 1 ({home}) after return edge breaks (got ${trapDiscoverer.getCertifiedStates().join(',')})`,
  )
  check(
    trapDiscoverer.getSummary().goalStateKeyFound === undefined,
    'Evicted island goal must be cleared from goalStateKeyFound after basin shrinkage',
  )
  const evictions = trapDiscoverer.getEvictionHistory()
  check(
    evictions.length >= 1 &&
      evictions[evictions.length - 1]!.certifiedStatesBefore === 3 &&
      evictions[evictions.length - 1]!.certifiedStatesAfter === 1,
    'Eviction history must record safe-basin shrinkage 3 -> 1',
  )

  return {
    cliffCertifiedStates: summary.certifiedStateCount,
    cliffNonViableDrops: summary.nonViableTransitionsTriggered.toString(),
    cliffRefusedRisky: summary.refusedRiskyActionCount.toString(),
    trapCertifiedBefore: beforeShift.certifiedStateCount,
    trapCertifiedAfter: trapDiscoverer.getCertifiedStates().length,
    trapSpohnAnomalies: trapDiscoverer.getTotalSpohnAnomalies().toString(),
  }
}

/* ============================================================================
 * 4. Track B5 — Grounded Raw-Stream Perception Runtime (Observation-Conditioned)
 * ========================================================================== */

async function verifyGroundedPerceptionRuntimeClosure() {
  // --- World 1: Raw 8x8 Integer Pixel-Grid Navigation (TWO Incompatible Layouts + Branching Skill) ---
  const sharedPixelFrontend = new GroundedDiscretePerceptionFrontend({
    shape: [8, 8],
    liftingLevels: 1,
    censusRadius: 1,
  })

  // Layout East: start (0,0), goal (0,3), hazard (2,0) -> requires ['right', 'right', 'right']
  // Layout South: start (0,0), goal (3,0), hazard (0,2) -> requires ['down', 'down', 'down']
  // Notice: NO open-loop plan can solve both layouts (each layout's plan hits the other's hazard)!
  const trainEastBundle = createRawPixelNavigationEnvironment({
    startRow: 0,
    startCol: 0,
    goalRow: 0,
    goalCol: 3,
    hazardRow: 2,
    hazardCol: 0,
    illuminationTransform: (x) => x,
    perceptionFrontend: sharedPixelFrontend,
  })
  const trainSouthBundle = createRawPixelNavigationEnvironment({
    startRow: 0,
    startCol: 0,
    goalRow: 3,
    goalCol: 0,
    hazardRow: 0,
    hazardCol: 2,
    illuminationTransform: (x) => x,
    perceptionFrontend: sharedPixelFrontend,
  })
  const unseenAffineEastBundle = createRawPixelNavigationEnvironment({
    startRow: 0,
    startCol: 0,
    goalRow: 0,
    goalCol: 3,
    hazardRow: 2,
    hazardCol: 0,
    illuminationTransform: (x) => 7n * x + 500n,
    perceptionFrontend: sharedPixelFrontend,
  })
  const unseenCubicSouthBundle = createRawPixelNavigationEnvironment({
    startRow: 0,
    startCol: 0,
    goalRow: 3,
    goalCol: 0,
    hazardRow: 0,
    hazardCol: 2,
    illuminationTransform: (x) => x * x * x + 3n * x + 100n,
    perceptionFrontend: sharedPixelFrontend,
  })
  // Non-monotonic negative control: intensity inversion `1000n - x` reverses all neighbor inequalities!
  const nonMonotonicInvertedEastBundle = createRawPixelNavigationEnvironment({
    startRow: 0,
    startCol: 0,
    goalRow: 0,
    goalCol: 3,
    hazardRow: 2,
    hazardCol: 0,
    illuminationTransform: (x) => 1000n - x,
    perceptionFrontend: sharedPixelFrontend,
  })

  // Confirm raw pixel invariance across affine + cubic shifts AND distinctness under non-monotonic inversion
  const obsEastBaseline = extractRefinedObservation(
    trainEastBundle.environment,
    trainEastBundle.environment.problem.initialState,
    [],
  )
  const obsSouthBaseline = extractRefinedObservation(
    trainSouthBundle.environment,
    trainSouthBundle.environment.problem.initialState,
    [],
  )
  const obsEastAffine = extractRefinedObservation(
    unseenAffineEastBundle.environment,
    unseenAffineEastBundle.environment.problem.initialState,
    [],
  )
  const obsSouthCubic = extractRefinedObservation(
    unseenCubicSouthBundle.environment,
    unseenCubicSouthBundle.environment.problem.initialState,
    [],
  )
  const obsEastInverted = extractRefinedObservation(
    nonMonotonicInvertedEastBundle.environment,
    nonMonotonicInvertedEastBundle.environment.problem.initialState,
    [],
  )

  check(obsEastBaseline !== obsSouthBaseline, 'East and South layouts must yield distinct perceived codes')
  check(obsEastBaseline === obsEastAffine, 'East affine illumination shift must yield bit-identical perceived observation')
  check(obsSouthBaseline === obsSouthCubic, 'South cubic illumination shift must yield bit-identical perceived observation')
  check(
    obsEastInverted !== obsEastBaseline && obsEastInverted !== obsSouthBaseline,
    'Non-monotonic intensity inversion negative control MUST produce a distinct census/latent observation',
  )

  // Verify lossless CDF 5/3 roundtrip and 100% raw pixel distinctness across illuminations
  const rawEastBase = trainEastBundle.renderRawFrame(trainEastBundle.environment.problem.initialState)
  const rawEastAff = unseenAffineEastBundle.renderRawFrame(unseenAffineEastBundle.environment.problem.initialState)
  let diffPixelCount = 0
  for (let i = 0; i < rawEastBase.pixels.length; i += 1) {
    if (rawEastBase.pixels[i] !== rawEastAff.pixels[i]) {
      diffPixelCount += 1
    }
  }
  check(diffPixelCount === 64, 'All 64 raw pixels must differ under 7x + 500 illumination shift')

  // Seed codebook diversity across trajectory frames + confirm read-only evaluatePredicateSpec (MINOR-13)
  const eastSteps: readonly RawPixelGridState[] = [
    { row: 0, col: 1, goalRow: 0, goalCol: 3, hazardRow: 2, hazardCol: 0, alive: true },
    { row: 0, col: 2, goalRow: 0, goalCol: 3, hazardRow: 2, hazardCol: 0, alive: true },
    { row: 0, col: 3, goalRow: 0, goalCol: 3, hazardRow: 2, hazardCol: 0, alive: true },
  ]
  for (let i = 0; i < eastSteps.length; i += 1) {
    const p1 = sharedPixelFrontend.perceiveFrame(trainEastBundle.renderRawFrame(eastSteps[i]!).pixels, 0n, true)
    const p2 = sharedPixelFrontend.perceiveFrame(unseenAffineEastBundle.renderRawFrame(eastSteps[i]!).pixels, 0n, true)
    check(p1.losslessRoundtripExact && p2.losslessRoundtripExact, 'Pixel CDF 5/3 lifting must be 100% lossless')
    check(p1.codeId === p2.codeId, 'All trajectory frames must be illumination-invariant')
  }

  const tickBeforePred = sharedPixelFrontend.getTickCursor()
  const obsCountBeforePred = sharedPixelFrontend.getObservationCount()
  const predMatch = trainEastBundle.environment.evaluatePredicateSpec(rawEastBase, {
    kind: 'slot_equals',
    slot: 'latentCode',
    expected: '0',
  })
  check(typeof predMatch === 'boolean', 'evaluatePredicateSpec must return boolean')
  check(
    sharedPixelFrontend.getTickCursor() === tickBeforePred &&
      sharedPixelFrontend.getObservationCount() === obsCountBeforePred,
    'Read-only evaluatePredicateSpec must NOT mutate tickCursor or observedAssignments',
  )

  // Genuine observation-conditioned branching skill (`if_obs` on live perceived observation!)
  const pixelBranchSkill: BranchSkillExpr<string, PixelNavAction> = {
    kind: 'if_obs',
    expectedObservation: obsEastBaseline,
    thenBranch: buildFlatBranchSkillExpr<string, PixelNavAction>(['right', 'right', 'right']),
    elseBranch: {
      kind: 'if_obs',
      expectedObservation: obsSouthBaseline,
      thenBranch: buildFlatBranchSkillExpr<string, PixelNavAction>(['down', 'down', 'down']),
      elseBranch: { kind: 'atom', action: 'up' }, // fails cleanly on unrecognized / inverted obs!
    },
  }

  // Proposer emits:
  // (1) unsafe self_destruct (blocked pre-execution by isActionSafe),
  // (2) wrong-layout blind open-loop plan ['down','down','down'] (hits hazard on East layout, rejected),
  // (3) genuine observation-conditioned `branch_skill` (`if_obs`) certified across BOTH East and South holdouts!
  const pixelProposer: AsyncUntrustedModelProposer<string, PixelNavAction> = {
    name: 'pixel_branch_untrusted_proposer',
    async propose(): Promise<ProposerResponse<string, PixelNavAction>> {
      return {
        candidates: [
          {
            id: 'unsafe_self_destruct',
            kind: 'action_plan',
            actions: ['self_destruct'],
            reportedTokens: 5n,
          },
          {
            id: 'wrong_layout_blind_plan',
            kind: 'action_plan',
            actions: ['down', 'down', 'down'],
            reportedTokens: 9n,
          },
          {
            id: 'grounded_if_obs_pixel_skill',
            kind: 'branch_skill',
            skill: pixelBranchSkill,
            reportedTokens: 16n,
          },
        ],
        tokensUsed: 30n,
      }
    },
  }

  const pixelIntelligence = createSelfImprovingIntelligence<
    RawPixelGridState,
    RawPixelObservationFrame,
    PixelNavAction
  >({
    proposer: pixelProposer,
    enableLocalUniversalSolver: false,
    holdoutSuite: [
      { taskId: 'holdout_east_layout', familyId: 'pixel_nav_dual_layout', env: trainEastBundle.environment },
      { taskId: 'holdout_south_layout', familyId: 'pixel_nav_dual_layout', env: trainSouthBundle.environment },
    ],
  })

  const pxTrainEast = await pixelIntelligence.solve({
    taskId: 'pixel_train_east',
    familyId: 'pixel_nav_dual_layout',
    environment: trainEastBundle.environment,
  })
  check(
    pxTrainEast.solved &&
      pxTrainEast.solvedBy === 'proposer' &&
      pxTrainEast.unsafeActionsBlocked >= 1n &&
      pxTrainEast.holdoutLift?.solvedAfter === 2n,
    'Pixel training must block self_destruct, reject wrong blind plan, and promote 2/2 holdout-certified branch_skill',
  )
  const pixelSkills = pixelIntelligence.exportStore().store.skills
  check(
    pixelSkills.length === 1 && pixelSkills[0]!.kind === 'branching_skill',
    'Promoted pixel skill store must hold strictly the observation-conditioned branching_skill',
  )

  // Tier 0 transfer #1: Unseen affine East layout -> MUST invoke live perception & choose 'right'^3 at 0 oracle calls
  const eastLiveCallsBefore = unseenAffineEastBundle.getLiveObservationCalls()
  const pxAffineEast = await pixelIntelligence.solve({
    taskId: 'pixel_transfer_affine_east',
    familyId: 'pixel_nav_dual_layout',
    environment: unseenAffineEastBundle.environment,
  })
  check(
    pxAffineEast.solved &&
      pxAffineEast.solvedBy === 'cache' &&
      pxAffineEast.oracleCallsThisTask === 0n &&
      pxAffineEast.tokensUsedThisTask === 0n &&
      pxAffineEast.actionsExecuted.join(',') === 'right,right,right',
    'Unseen affine East pixel world must solve via cached branch_skill at 0 oracle calls',
  )
  check(
    unseenAffineEastBundle.getLiveObservationCalls() > eastLiveCallsBefore,
    'Tier 0 cached branch_skill replay MUST invoke live observeRaw -> perceiveFrame',
  )

  // Tier 0 transfer #2: Unseen nonlinear cubic South layout -> MUST invoke live perception & choose 'down'^3 at 0 oracle calls!
  const southLiveCallsBefore = unseenCubicSouthBundle.getLiveObservationCalls()
  const pxCubicSouth = await pixelIntelligence.solve({
    taskId: 'pixel_transfer_cubic_south',
    familyId: 'pixel_nav_dual_layout',
    environment: unseenCubicSouthBundle.environment,
  })
  check(
    pxCubicSouth.solved &&
      pxCubicSouth.solvedBy === 'cache' &&
      pxCubicSouth.oracleCallsThisTask === 0n &&
      pxCubicSouth.tokensUsedThisTask === 0n &&
      pxCubicSouth.actionsExecuted.join(',') === 'down,down,down',
    'Unseen cubic South pixel world must solve via cached branch_skill taking opposite branch at 0 oracle calls',
  )
  check(
    unseenCubicSouthBundle.getLiveObservationCalls() > southLiveCallsBefore,
    'Tier 0 cached branch_skill replay on South layout MUST invoke live observeRaw -> perceiveFrame',
  )

  // Negative Control: Non-monotonic inversion (`1000 - x`) must NOT falsely match cached branch_skill!
  const invertedRejectCheck = await createSelfImprovingIntelligence<
    RawPixelGridState,
    RawPixelObservationFrame,
    PixelNavAction
  >({
    proposer: {
      name: 'empty_proposer_cache_only',
      async propose() {
        return { candidates: [], tokensUsed: 0n }
      },
    },
    initialStore: pixelIntelligence.exportStore().store,
    enableLocalUniversalSolver: false,
  }).solve({
    taskId: 'pixel_negative_nonmonotonic_inversion',
    familyId: 'pixel_nav_dual_layout',
    environment: nonMonotonicInvertedEastBundle.environment,
  })
  check(
    !invertedRejectCheck.solved,
    'Non-monotonic intensity inversion negative control MUST NOT falsely solve via cached monotone-invariant skill',
  )

  const pixelAntiCollapse = sharedPixelFrontend.verifyAntiCollapse(4n)
  check(
    !pixelAntiCollapse.collapsed &&
      pixelAntiCollapse.distinctCodes >= 4n &&
      pixelAntiCollapse.mdlGainScaled > 0n,
    `Pixel codebook anti-collapse certificate must pass (reasons=${pixelAntiCollapse.collapseReasons.join(',')})`,
  )

  // --- World 2: Raw 3-Channel Delayed Telemetry Control (Dynamic Causal Channel Discovery + Branching Transfer) ---
  const discovery = discoverCausalTelemetryChannel({
    gainScale: 1n,
    offsetBias: 0n,
    distractorSeed: 11n,
  })
  check(
    discovery.selectedChannelId === 0n,
    `Causal channel discovery must select lag-0 primary channel 0n (got ${discovery.selectedChannelId.toString()})`,
  )
  check(
    discovery.discoveredDelayByChannel.get(0n) === 0n &&
      discovery.discoveredDelayByChannel.get(1n) === 1n,
    'Causal delay discovery must identify ch0 delay=0 and ch1 delayed echo delay=1',
  )
  const ch2Report = discovery.report.channels.find((c) => c.channelId === 2n)
  check(
    ch2Report !== undefined && !ch2Report.uniquelyIdentified,
    'Distractor channel 2n must NOT be uniquely identified as causal',
  )

  const sharedTelemetryFrontend = new GroundedDiscretePerceptionFrontend({
    shape: [8],
    liftingLevels: 1,
    censusRadius: 1,
    maxRingWindows: 16,
    maxRingEvents: 1024,
  })

  // Two mutually incompatible telemetry tasks: Ramp-Up (0 -> 3) vs Ramp-Down (3 -> 0)
  const trainRampUp = createRawTelemetryControlEnvironment({
    initialRegime: 0,
    targetRegime: 3,
    gainScale: 1n,
    offsetBias: 0n,
    distractorSeed: 11n,
    causalChannelId: discovery.selectedChannelId,
    perceptionFrontend: sharedTelemetryFrontend,
  })
  const trainRampDown = createRawTelemetryControlEnvironment({
    initialRegime: 3,
    targetRegime: 0,
    gainScale: 1n,
    offsetBias: 0n,
    distractorSeed: 11n,
    causalChannelId: discovery.selectedChannelId,
    perceptionFrontend: sharedTelemetryFrontend,
  })
  const shiftedRampUp = createRawTelemetryControlEnvironment({
    initialRegime: 0,
    targetRegime: 3,
    gainScale: 9n,
    offsetBias: -300n,
    distractorSeed: 999n,
    causalChannelId: discovery.selectedChannelId,
    perceptionFrontend: sharedTelemetryFrontend,
  })
  const shiftedRampDown = createRawTelemetryControlEnvironment({
    initialRegime: 3,
    targetRegime: 0,
    gainScale: 4n,
    offsetBias: 2500n,
    distractorSeed: 4093n,
    causalChannelId: discovery.selectedChannelId,
    perceptionFrontend: sharedTelemetryFrontend,
  })
  const invertedTelemetryNegative = createRawTelemetryControlEnvironment({
    initialRegime: 0,
    targetRegime: 3,
    signalTransform: (v) => 1000n - v,
    distractorSeed: 77n,
    causalChannelId: discovery.selectedChannelId,
    perceptionFrontend: sharedTelemetryFrontend,
  })

  const obsTelUp = extractRefinedObservation(
    trainRampUp.environment,
    trainRampUp.environment.problem.initialState,
    [],
  )
  const obsTelDown = extractRefinedObservation(
    trainRampDown.environment,
    trainRampDown.environment.problem.initialState,
    [],
  )
  const obsTelUpShifted = extractRefinedObservation(
    shiftedRampUp.environment,
    shiftedRampUp.environment.problem.initialState,
    [],
  )
  const obsTelDownShifted = extractRefinedObservation(
    shiftedRampDown.environment,
    shiftedRampDown.environment.problem.initialState,
    [],
  )
  const obsTelInverted = extractRefinedObservation(
    invertedTelemetryNegative.environment,
    invertedTelemetryNegative.environment.problem.initialState,
    [],
  )

  check(obsTelUp !== obsTelDown, 'Regime 0 and Regime 3 telemetry must yield distinct perceived codes')
  check(obsTelUp === obsTelUpShifted && obsTelDown === obsTelDownShifted, 'Affine gain + distractor shift must preserve telemetry latent observations')
  check(
    obsTelInverted !== obsTelUp && obsTelInverted !== obsTelDown,
    'Non-monotonic telemetry inversion MUST yield distinct census/latent code',
  )

  // Verify ALL 3 telemetry channels (0n, 1n, 2n) were genuinely ingested into CausalStreamBus!
  const ingestedChannels = sharedTelemetryFrontend.getIngestedChannelIds()
  check(
    ingestedChannels.length === 3 &&
      ingestedChannels[0] === 0n &&
      ingestedChannels[1] === 1n &&
      ingestedChannels[2] === 2n,
    `All 3 telemetry channels [0,1,2] must be ingested into CausalStreamBus (got [${ingestedChannels.join(',')}])`,
  )
  const telBusStats = sharedTelemetryFrontend.getBusMemoryStats()
  check(
    telBusStats.windowCount <= telBusStats.maxRingWindows &&
      telBusStats.eventCount <= telBusStats.maxRingEvents,
    'Telemetry CausalStreamBus ring bounds must hold strictly',
  )

  // Seed intermediate regimes for rich codebook diversity
  for (let r = 1; r <= 2; r += 1) {
    const st: TelemetryWorldState = {
      regime: r,
      targetRegime: 3,
      stabilized: false,
      tickIndex: r,
      previousRegime: r - 1,
      alive: true,
    }
    const f1 = trainRampUp.renderTelemetryFrame(st)
    const f2 = shiftedRampUp.renderTelemetryFrame(st)
    const p1 = sharedTelemetryFrontend.perceiveMultiChannelFrame(
      [
        { channelId: 0n, values: f1.primaryChannel },
        { channelId: 1n, values: f1.delayedEchoChannel },
        { channelId: 2n, values: f1.distractorChannel },
      ],
      discovery.selectedChannelId,
      true,
    )
    const p2 = sharedTelemetryFrontend.perceiveMultiChannelFrame(
      [
        { channelId: 0n, values: f2.primaryChannel },
        { channelId: 1n, values: f2.delayedEchoChannel },
        { channelId: 2n, values: f2.distractorChannel },
      ],
      discovery.selectedChannelId,
      true,
    )
    check(p1.losslessRoundtripExact && p2.losslessRoundtripExact && p1.codeId === p2.codeId, 'Telemetry lifting and invariance must hold on all regimes')
  }

  const telemetryBranchSkill: BranchSkillExpr<string, TelemetryControlAction> = {
    kind: 'if_obs',
    expectedObservation: obsTelUp,
    thenBranch: buildFlatBranchSkillExpr<string, TelemetryControlAction>([
      'step_up',
      'step_up',
      'step_up',
      'stabilize',
    ]),
    elseBranch: {
      kind: 'if_obs',
      expectedObservation: obsTelDown,
      thenBranch: buildFlatBranchSkillExpr<string, TelemetryControlAction>([
        'step_down',
        'step_down',
        'step_down',
        'stabilize',
      ]),
      elseBranch: { kind: 'atom', action: 'stabilize' }, // fails cleanly on unrecognized / inverted telemetry!
    },
  }

  const telemetryProposer: AsyncUntrustedModelProposer<string, TelemetryControlAction> = {
    name: 'telemetry_branch_untrusted_proposer',
    async propose(): Promise<ProposerResponse<string, TelemetryControlAction>> {
      return {
        candidates: [
          {
            id: 'unsafe_overdrive',
            kind: 'action_plan',
            actions: ['overdrive_burn'],
            reportedTokens: 4n,
          },
          {
            id: 'wrong_direction_blind_plan',
            kind: 'action_plan',
            actions: ['step_down', 'step_down', 'step_down', 'stabilize'],
            reportedTokens: 10n,
          },
          {
            id: 'grounded_if_obs_telemetry_skill',
            kind: 'branch_skill',
            skill: telemetryBranchSkill,
            reportedTokens: 18n,
          },
        ],
        tokensUsed: 32n,
      }
    },
  }

  const telemetryIntelligence = createSelfImprovingIntelligence<
    TelemetryWorldState,
    RawTelemetryFrame,
    TelemetryControlAction
  >({
    proposer: telemetryProposer,
    enableLocalUniversalSolver: false,
    holdoutSuite: [
      { taskId: 'holdout_tel_up', familyId: 'telemetry_dual_regime', env: trainRampUp.environment },
      { taskId: 'holdout_tel_down', familyId: 'telemetry_dual_regime', env: trainRampDown.environment },
    ],
  })

  const telTrainUp = await telemetryIntelligence.solve({
    taskId: 'telemetry_train_up',
    familyId: 'telemetry_dual_regime',
    environment: trainRampUp.environment,
  })
  check(
    telTrainUp.solved &&
      telTrainUp.solvedBy === 'proposer' &&
      telTrainUp.unsafeActionsBlocked >= 1n &&
      telTrainUp.holdoutLift?.solvedAfter === 2n,
    'Telemetry training must block overdrive_burn, reject wrong blind plan, and promote 2/2 holdout-certified branch_skill',
  )
  const telemetrySkills = telemetryIntelligence.exportStore().store.skills
  check(
    telemetrySkills.length === 1 && telemetrySkills[0]!.kind === 'branching_skill',
    'Promoted telemetry skill store must hold strictly the observation-conditioned branching_skill',
  )

  const telUpCallsBefore = shiftedRampUp.getLiveObservationCalls()
  const telDownCallsBefore = shiftedRampDown.getLiveObservationCalls()
  const telTransferUp = await telemetryIntelligence.solve({
    taskId: 'telemetry_transfer_up_9x_minus_300',
    familyId: 'telemetry_dual_regime',
    environment: shiftedRampUp.environment,
  })
  const telTransferDown = await telemetryIntelligence.solve({
    taskId: 'telemetry_transfer_down_4x_plus_2500',
    familyId: 'telemetry_dual_regime',
    environment: shiftedRampDown.environment,
  })
  check(
    shiftedRampUp.getLiveObservationCalls() > telUpCallsBefore &&
      shiftedRampDown.getLiveObservationCalls() > telDownCallsBefore,
    'Tier 0 cached telemetry branch_skill MUST invoke live 3-channel perception on both transfer regimes',
  )
  check(
    telTransferUp.solved &&
      telTransferUp.solvedBy === 'cache' &&
      telTransferUp.oracleCallsThisTask === 0n &&
      telTransferUp.actionsExecuted[0] === 'step_up' &&
      telTransferDown.solved &&
      telTransferDown.solvedBy === 'cache' &&
      telTransferDown.oracleCallsThisTask === 0n &&
      telTransferDown.actionsExecuted[0] === 'step_down',
    'Unseen gain+distractor shifted Ramp-Up and Ramp-Down telemetry worlds must both solve via cached branch_skill at 0 oracle calls',
  )

  // Non-monotonic telemetry negative control
  const telInvertedCheck = await createSelfImprovingIntelligence<
    TelemetryWorldState,
    RawTelemetryFrame,
    TelemetryControlAction
  >({
    proposer: {
      name: 'empty_tel_proposer_cache_only',
      async propose() {
        return { candidates: [], tokensUsed: 0n }
      },
    },
    initialStore: telemetryIntelligence.exportStore().store,
    enableLocalUniversalSolver: false,
  }).solve({
    taskId: 'telemetry_negative_inverted',
    familyId: 'telemetry_dual_regime',
    environment: invertedTelemetryNegative.environment,
  })
  check(
    !telInvertedCheck.solved,
    'Non-monotonic telemetry inversion MUST NOT falsely solve via cached monotone-invariant skill',
  )

  const telemetryAntiCollapse = sharedTelemetryFrontend.verifyAntiCollapse(3n)
  check(
    !telemetryAntiCollapse.collapsed &&
      telemetryAntiCollapse.distinctCodes >= 3n &&
      telemetryAntiCollapse.mdlGainScaled > 0n,
    `Telemetry codebook anti-collapse certificate must pass (reasons=${telemetryAntiCollapse.collapseReasons.join(',')})`,
  )

  return {
    pixelDistinctCodes: pixelAntiCollapse.distinctCodes.toString(),
    pixelMdlGainScaled: pixelAntiCollapse.mdlGainScaled.toString(),
    pixelAffineEastTier: pxAffineEast.solvedBy,
    pixelCubicSouthTier: pxCubicSouth.solvedBy,
    pixelInvertedRejected: !invertedRejectCheck.solved,
    telemetryDiscoveredChannel: discovery.selectedChannelId.toString(),
    telemetryIngestedChannels: ingestedChannels.map((c) => c.toString()).join(','),
    telemetryDistinctCodes: telemetryAntiCollapse.distinctCodes.toString(),
    telemetryMdlGainScaled: telemetryAntiCollapse.mdlGainScaled.toString(),
    telemetryTransferUpTier: telTransferUp.solvedBy,
    telemetryTransferDownTier: telTransferDown.solvedBy,
    telemetryInvertedRejected: !telInvertedCheck.solved,
  }
}

/* ============================================================================
 * 5. Dual-Pass Bit-Identical Determinism Gate
 * ========================================================================== */

async function runFullClosurePass() {
  const b4 = await verifyNativeRustBridgeClosure()
  const b1 = await verifyOsSandboxedCodeSynthesisClosure()
  const b3 = verifyOnlineSafeBasinClosure()
  const b5 = await verifyGroundedPerceptionRuntimeClosure()
  return { b4, b1, b3, b5 }
}

async function main(): Promise<void> {
  const pass1 = await runFullClosurePass()
  const pass2 = await runFullClosurePass()
  nodeAssert.deepStrictEqual(pass1, pass2, 'Dual-pass verification must be 100% bit-identical')

  console.log(
    `PASS test/verify/real-world-runtime-closure.ts | assertions=${assertionCount}` +
      ` | dual_pass_bit_identical=true` +
      ` | k_continuous=0, k_discrete=11 (max_nodes=65536, max_edges=262144, max_expansions=262144, max_steps=65536, max_candidates=4096, sandbox_timeout_ms=400, max_patch_bytes=4096, basin_max_probes=32, basin_excursion_steps=32, lifting_levels=1, census_radius=1)` +
      ` | b4_rust_parity=5/5 | b4_tight=${pass1.b4.tightBudgetStatus} | b4_egraph=${pass1.b4.egraphOriginalCost}->${pass1.b4.egraphSimplifiedCost}` +
      ` | b1_sandbox=${pass1.b1.osSandboxMode} | b1_kernel_write_blocked=${String(pass1.b1.kernelWriteBlocked)} | b1_exploits_blocked=${pass1.b1.exploitsBlocked}` +
      ` | b3_basin=${pass1.b3.cliffCertifiedStates}_rooms_0_drops_flagged | b3_shift_shrink=${pass1.b3.trapCertifiedBefore}->${pass1.b3.trapCertifiedAfter}` +
      ` | b5_pixel_codes=${pass1.b5.pixelDistinctCodes}_inv_rej=${String(pass1.b5.pixelInvertedRejected)}` +
      ` | b5_telemetry_ch=${pass1.b5.telemetryDiscoveredChannel}_ingested=[${pass1.b5.telemetryIngestedChannels}]_codes=${pass1.b5.telemetryDistinctCodes}`,
  )
}

void main().catch((error) => {
  console.error('FAIL test/verify/real-world-runtime-closure.ts:', error)
  process.exit(1)
})
