/**
 * Deterministic Verification Lab: Branching, Fuel-Bounded Loop, and Parameterized Skill Engine
 * (Link Theory — Theorem 27)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/branching-parameterized-skills.ts`:
 *
 * 1. Exact Kraft-McMillan Prefix-Free Bit Accounting (Lean Theorem 27 Parity):
 *    - Exact Kraft tag budget `2^(-2) + 2^(-2) + 4 * 2^(-3) = 1` verified in exact integer
 *      scaled arithmetic (`2 + 2 + 1 + 1 + 1 + 1 = 8 = 2^3`),
 *    - Every constructor (`atom`, `seq`, `param`, `call`, `if_obs`, `while_fuel`),
 *    - Tight Lean corner `m = 3, actionBits = 2`: `30 + 3 * 9 = 57 < 60` (`twoPartBitsSaved = 3`),
 *    - Honest upfront cost boundary controls (`m = 2, actionBits = 2`: `48 >= 40`; `m = 3, actionBits = 1`: `50 >= 45`).
 * 2. Branching vs. Straight-Line Separation (`createBranchingGateWorld`):
 *    - Exhaustive enumeration of all 31 straight-line plans up to length 4 proves ZERO
 *      straight-line plans solve both `'left_gate'` and `'right_gate'`,
 *    - `synthesizeBranchingGateSkill` automatically synthesizes `if_obs` from solved branch
 *      observations (plus 3-branch decision chain and identical-subplan collapse),
 *    - Single synthesized `if_obs` solves both gate sides via `executeBranchSkill`.
 * 3. Fuel-Bounded Total Loops (`createCountdownLoopWorld`):
 *    - Exact countdown for `n = 0, 1, 5, 12` (`whileIterationsExecuted === n`, `totalCost === n`),
 *    - Clean halting negative controls (`maxIterations = 0`, insufficient fuel, permanent-true-guard trap).
 * 4. Structural Anti-Unification & Parameterized Family Compression (`createParameterizedTargetTaskWorld`):
 *    - Solves ONLY targets `0` and `1`, anti-unifies into 1-slot `param(0)` template,
 *    - Generalizes zero-shot to ALL `m = 3, 4, 8, 16` unseen targets with strict Kraft-McMillan
 *      two-part family MDL compression at both tight `actionBits = 2` and live alphabet widths,
 *    - Multi-slot co-varying anti-unification verifies shared slot reuse (`param(0)` reused across
 *      co-varying positions, independent slot `param(1)` allocated separately).
 * 5. Paired Fail-Closed Negative Controls & `RangeError` Guards:
 *    - OOB `param(5)`, OOB `call(9)`, `maxCallDepth = 0` & cyclic recursion trap,
 *      illegal action outside `actionsFor`, non-viable state trap (transition + initial),
 *      `maxTotalSteps` cap, and exhaustive `RangeError` input validation checks.
 * 6. Bit-Identical Dual-Pass Replay (`assert.deepStrictEqual(pass1, pass2)`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  type BranchSkillExpr,
  type BranchingGateAction,
  type ParameterizedTargetAction,
  antiUnifyTracesToParameterizedSkill,
  buildFlatBranchSkillExpr,
  canonicalValueKey,
  computeBranchInvocationBits,
  computeBranchLibraryBits,
  computeBranchSkillBits,
  computeParameterizedFamilyMdlReport,
  createBranchingGateWorld,
  createCountdownLoopWorld,
  createParameterizedTargetTaskWorld,
  defaultValuesEqual,
  executeBranchSkill,
  formatBranchSkillExpr,
  instantiateStraightLineSkill,
  synthesizeBranchingGateSkill,
} from '../../code/base/branching-parameterized-skills'
import {
  computeFlatSequenceBits,
  eliasGammaBits,
} from '../../code/base/recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
  solveUniversalProblem,
  verifyPlanOnProblem,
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

interface PassSnapshot {
  readonly digestLines: readonly string[]
  readonly tightCornerSummary: string
  readonly gateSkillFormatted: string
  readonly countdownIterations: readonly string[]
  readonly familyMdlSummaries: readonly string[]
  readonly coVaryingTemplate: string
  readonly negativeControlSummary: string
}

function runVerificationPass(): PassSnapshot {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Exact Kraft-McMillan Bit Accounting (Lean Theorem 27 Parity)
   * ======================================================================== */

  // Exact integer Kraft-McMillan sum for tag lengths [2, 2, 3, 3, 3, 3] scaled by 2^3 = 8:
  const tagLengths: readonly bigint[] = [2n, 2n, 3n, 3n, 3n, 3n]
  let kraftNumerator = 0n
  for (let index = 0; index < tagLengths.length; index += 1) {
    kraftNumerator += 1n << (3n - tagLengths[index]!)
  }
  check(kraftNumerator === 8n, `Kraft tag sum numerator === 8 (got ${kraftNumerator.toString()})`)

  const atomExpr: BranchSkillExpr<boolean, string> = { kind: 'atom', action: 'a' }
  const param0Expr: BranchSkillExpr<boolean, string> = { kind: 'param', slot: 0 }
  const param2Expr: BranchSkillExpr<boolean, string> = { kind: 'param', slot: 2 }
  const call0Expr: BranchSkillExpr<boolean, string> = { kind: 'call', skillIndex: 0 }
  const call3Expr: BranchSkillExpr<boolean, string> = { kind: 'call', skillIndex: 3 }
  const seqExpr: BranchSkillExpr<boolean, string> = {
    kind: 'seq',
    left: atomExpr,
    right: param0Expr,
  }
  const ifObsExpr: BranchSkillExpr<boolean, string> = {
    kind: 'if_obs',
    expectedObservation: true,
    thenBranch: atomExpr,
    elseBranch: { kind: 'atom', action: 'b' },
  }
  const whileExpr: BranchSkillExpr<boolean, string> = {
    kind: 'while_fuel',
    guardObservation: true,
    maxIterations: 7n,
    body: atomExpr,
  }

  check(computeBranchSkillBits(atomExpr, 2n, 1n) === 4n, 'atom(actionBits=2) === 4n')
  check(
    computeBranchSkillBits(param0Expr, 2n, 1n) === 3n + eliasGammaBits(0n) &&
      computeBranchSkillBits(param0Expr, 2n, 1n) === 4n,
    'param(0) === 3 + 1 === 4n',
  )
  check(
    computeBranchSkillBits(param2Expr, 2n, 1n) === 6n,
    'param(2) === 3 + eliasGamma(2) === 6n',
  )
  check(
    computeBranchSkillBits(call0Expr, 2n, 1n) === 4n,
    'call(0) === 3 + eliasGamma(0) === 4n',
  )
  check(
    computeBranchSkillBits(call3Expr, 2n, 1n) === 8n,
    'call(3) === 3 + eliasGamma(3) === 8n',
  )
  check(
    computeBranchSkillBits(seqExpr, 2n, 1n) === 10n,
    'seq(atom, param(0)) === 2 + 4 + 4 === 10n',
  )
  check(
    computeBranchSkillBits(ifObsExpr, 2n, 1n) === 12n,
    'if_obs(obsBits=1, atom, atom) === 3 + 1 + 4 + 4 === 12n',
  )
  check(
    computeBranchSkillBits(whileExpr, 2n, 1n) === 15n,
    'while_fuel(obsBits=1, fuel=7, atom) === 3 + 1 + 7 + 4 === 15n',
  )
  check(
    computeBranchLibraryBits([], 2n, 1n) === 1n,
    'empty library costs 1-bit terminator (1n)',
  )
  check(
    computeBranchInvocationBits(0, 1, 2n) === 9n,
    'invocation(skill=0, args=1, actionBits=2) === 3 + 1 + 3 + 2 === 9n',
  )

  // Tight Lean Theorem 27 corner: 5-step 1-param template at m = 3, actionBits = 2 => 30 + 3*9 = 57 < 60
  const fiveStepTemplate: BranchSkillExpr<bigint, ParameterizedTargetAction> = {
    kind: 'seq',
    left: { kind: 'atom', action: 'setup' },
    right: {
      kind: 'seq',
      left: { kind: 'atom', action: 'setup' },
      right: {
        kind: 'seq',
        left: { kind: 'param', slot: 0 },
        right: {
          kind: 'seq',
          left: { kind: 'atom', action: 'teardown' },
          right: { kind: 'atom', action: 'teardown' },
        },
      },
    },
  }
  check(
    computeBranchSkillBits(fiveStepTemplate, 2n, 1n) === 28n,
    '5-step 1-param template bits at actionBits=2 === 4*2 + 4*4 + 4 === 28n',
  )
  check(
    computeBranchLibraryBits([fiveStepTemplate], 2n, 1n) === 30n,
    '1-entry library bits for 5-step template at actionBits=2 === 30n',
  )

  const tightCornerReport = computeParameterizedFamilyMdlReport(
    [fiveStepTemplate],
    [
      { skillIndex: 0, argCount: 1 },
      { skillIndex: 0, argCount: 1 },
      { skillIndex: 0, argCount: 1 },
    ],
    [5n, 5n, 5n],
    2n,
    1n,
  )
  check(tightCornerReport.libraryBits === 30n, 'tight corner libraryBits === 30n')
  check(tightCornerReport.invocationsBits === 27n, 'tight corner invocationsBits === 27n')
  check(tightCornerReport.totalTwoPartMdlBits === 57n, 'tight corner totalTwoPartMdlBits === 57n')
  check(tightCornerReport.flatFamilyBits === 60n, 'tight corner flatFamilyBits === 60n')
  check(tightCornerReport.twoPartBitsSaved === 3n, 'tight corner twoPartBitsSaved === 3n')
  check(tightCornerReport.twoPartCompressedStrictly === true, 'tight corner strictly compresses')

  // Boundary negative controls: honest upfront library cost when m = 2 or actionBits = 1
  const m2Boundary = computeParameterizedFamilyMdlReport(
    [fiveStepTemplate],
    [
      { skillIndex: 0, argCount: 1 },
      { skillIndex: 0, argCount: 1 },
    ],
    [5n, 5n],
    2n,
    1n,
  )
  check(
    m2Boundary.totalTwoPartMdlBits === 48n &&
      m2Boundary.flatFamilyBits === 40n &&
      m2Boundary.twoPartBitsSaved === -8n &&
      m2Boundary.twoPartCompressedStrictly === false,
    'honest m=2 boundary: 48 >= 40 (no false compression claim)',
  )

  const b1Boundary = computeParameterizedFamilyMdlReport(
    [fiveStepTemplate],
    [
      { skillIndex: 0, argCount: 1 },
      { skillIndex: 0, argCount: 1 },
      { skillIndex: 0, argCount: 1 },
    ],
    [5n, 5n, 5n],
    1n,
    1n,
  )
  check(
    b1Boundary.libraryBits === 26n &&
      b1Boundary.invocationsBits === 24n &&
      b1Boundary.totalTwoPartMdlBits === 50n &&
      b1Boundary.flatFamilyBits === 45n &&
      b1Boundary.twoPartCompressedStrictly === false,
    'honest actionBits=1 boundary: 50 >= 45 (no false compression claim)',
  )

  const tightCornerSummary = `m=3,b=2:lib=${tightCornerReport.libraryBits}+inv=${tightCornerReport.invocationsBits}=${tightCornerReport.totalTwoPartMdlBits}<flat=${tightCornerReport.flatFamilyBits}(saved=${tightCornerReport.twoPartBitsSaved})`
  digestLines.push(`KRAFT_MCMILLAN_PARITY | ${tightCornerSummary} | kraft_tag_num=${kraftNumerator}/8`)

  /* ==========================================================================
   * 2. Branching vs. Straight-Line Separation & Automatic Branch Synthesis
   * ======================================================================== */

  const leftGateWorld = createBranchingGateWorld('left_gate')
  const rightGateWorld = createBranchingGateWorld('right_gate')

  // Exhaustively enumerate all straight-line plans up to length 4 (1 + 2 + 4 + 8 + 16 = 31 plans)
  const gateAlphabet: readonly BranchingGateAction[] = ['go_left', 'go_right']
  let straightLinePlansChecked = 0
  let straightLinePlansSolvingBoth = 0

  const enumerateStraightLine = (
    targetLength: number,
    prefix: BranchingGateAction[],
  ): void => {
    if (prefix.length === targetLength) {
      straightLinePlansChecked += 1
      const solvesLeft = verifyPlanOnProblem(leftGateWorld.problem, prefix).valid
      const solvesRight = verifyPlanOnProblem(rightGateWorld.problem, prefix).valid
      if (solvesLeft && solvesRight) {
        straightLinePlansSolvingBoth += 1
      }
      return
    }
    for (let index = 0; index < gateAlphabet.length; index += 1) {
      prefix.push(gateAlphabet[index]!)
      enumerateStraightLine(targetLength, prefix)
      prefix.pop()
    }
  }
  for (let length = 0; length <= 4; length += 1) {
    enumerateStraightLine(length, [])
  }
  check(
    straightLinePlansChecked === 31,
    `checked all 31 straight-line plans up to length 4 (got ${straightLinePlansChecked})`,
  )
  check(
    straightLinePlansSolvingBoth === 0,
    'zero straight-line plans up to length 4 solve both branching gate sides',
  )

  // Solve each gate side independently with the single universal solver, then synthesize if_obs
  const leftSolve = solveUniversalProblem(leftGateWorld.problem, {
    maxExpansions: 16n,
    maxMemoryStates: 16n,
  })
  const rightSolve = solveUniversalProblem(rightGateWorld.problem, {
    maxExpansions: 16n,
    maxMemoryStates: 16n,
  })
  check(leftSolve.solved && rightSolve.solved, 'universal solver solves both gate instances')

  const synthesizedGate = synthesizeBranchingGateSkill<boolean, BranchingGateAction>([
    {
      observation: leftGateWorld.observeIsLeft(leftGateWorld.problem.initialState),
      subplan: leftSolve.actions,
    },
    {
      observation: rightGateWorld.observeIsLeft(rightGateWorld.problem.initialState),
      subplan: rightSolve.actions,
    },
    // Duplicate consistent observation must deduplicate cleanly
    {
      observation: leftGateWorld.observeIsLeft(leftGateWorld.problem.initialState),
      subplan: leftSolve.actions,
    },
  ])
  check(
    synthesizedGate.skill.kind === 'if_obs' &&
      synthesizedGate.distinctObservationCount === 2 &&
      synthesizedGate.branchDepth === 1,
    'synthesizeBranchingGateSkill synthesizes 1-level if_obs from observed gate branches',
  )

  const leftBranchExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: [],
      maxCallDepth: 4n,
      maxTotalSteps: 16n,
    },
    synthesizedGate.skill,
  )
  const rightBranchExec = executeBranchSkill(
    {
      problem: rightGateWorld.problem,
      observe: rightGateWorld.observeIsLeft,
      library: [],
      args: [],
      maxCallDepth: 4n,
      maxTotalSteps: 16n,
    },
    synthesizedGate.skill,
  )
  check(
    leftBranchExec.status === 'ok' &&
      leftBranchExec.reachedGoal &&
      leftBranchExec.totalCost === 1n &&
      leftBranchExec.actionsExecuted.length === 1 &&
      leftBranchExec.actionsExecuted[0] === 'go_left',
    'synthesized if_obs solves left_gate cleanly',
  )
  check(
    rightBranchExec.status === 'ok' &&
      rightBranchExec.reachedGoal &&
      rightBranchExec.totalCost === 1n &&
      rightBranchExec.actionsExecuted.length === 1 &&
      rightBranchExec.actionsExecuted[0] === 'go_right',
    'synthesized if_obs solves right_gate cleanly',
  )

  // Verify 3-way branch synthesis, live execution on all 3 observations, and identical-subplan collapse
  const threeWaySynth = synthesizeBranchingGateSkill<string, string>([
    { observation: 'red', subplan: ['stop'] },
    { observation: 'yellow', subplan: ['slow', 'stop'] },
    { observation: 'green', subplan: ['go'] },
  ])
  check(
    threeWaySynth.skill.kind === 'if_obs' &&
      threeWaySynth.distinctObservationCount === 3 &&
      threeWaySynth.branchDepth === 2,
    '3-way synthesizeBranchingGateSkill produces nested 2-deep if_obs chain',
  )

  type SignalColor = 'red' | 'yellow' | 'green'
  interface SignalState {
    readonly signal: SignalColor
    readonly phase: 'ready' | 'slowed' | 'cleared'
  }
  const makeSignalProblem = (
    signal: SignalColor,
  ): UniversalDiscreteProblem<SignalState, string> => ({
    initialState: { signal, phase: 'ready' },
    encodeState: (state) => `${state.signal}:${state.phase}`,
    encodeAction: (action) => action,
    actionsFor: (state) => (state.phase === 'cleared' ? [] : ['stop', 'slow', 'go']),
    step: (state, action) => {
      if (state.signal === 'red' && state.phase === 'ready' && action === 'stop') {
        return { nextState: { signal, phase: 'cleared' }, cost: 1n }
      }
      if (state.signal === 'yellow' && state.phase === 'ready' && action === 'slow') {
        return { nextState: { signal, phase: 'slowed' }, cost: 1n }
      }
      if (state.signal === 'yellow' && state.phase === 'slowed' && action === 'stop') {
        return { nextState: { signal, phase: 'cleared' }, cost: 1n }
      }
      if (state.signal === 'green' && state.phase === 'ready' && action === 'go') {
        return { nextState: { signal, phase: 'cleared' }, cost: 1n }
      }
      return undefined
    },
    isGoal: (state) => state.phase === 'cleared',
  })

  const signalExpectations: ReadonlyArray<readonly [SignalColor, readonly string[]]> = [
    ['red', ['stop']],
    ['yellow', ['slow', 'stop']],
    ['green', ['go']],
  ]
  for (let index = 0; index < signalExpectations.length; index += 1) {
    const [signal, expectedActions] = signalExpectations[index]!
    const signalExec = executeBranchSkill(
      {
        problem: makeSignalProblem(signal),
        observe: (state): string => state.signal,
        library: [],
        args: [],
        maxCallDepth: 2n,
        maxTotalSteps: 8n,
      },
      threeWaySynth.skill,
    )
    check(
      signalExec.status === 'ok' &&
        signalExec.reachedGoal &&
        signalExec.finalState.signal === signal &&
        signalExec.finalState.phase === 'cleared' &&
        signalExec.actionsExecuted.length === expectedActions.length &&
        signalExec.actionsExecuted.every((act, pos) => act === expectedActions[pos]),
      `threeWaySynth executes cleanly to goal on signal=${signal}`,
    )
  }

  const collapsedSynth = synthesizeBranchingGateSkill<string, string>([
    { observation: 'a', subplan: ['step'] },
    { observation: 'b', subplan: ['step'] },
  ])
  check(
    collapsedSynth.skill.kind === 'atom' && collapsedSynth.branchDepth === 0,
    'identical subplans across distinct observations collapse to flat skill without wasted if_obs',
  )

  const gateSkillFormatted = formatBranchSkillExpr(synthesizedGate.skill)
  digestLines.push(
    `BRANCHING_SEPARATION | straight_line_checked=${straightLinePlansChecked} | straight_line_both=${straightLinePlansSolvingBoth} | synthesized=${gateSkillFormatted} | left_ok=${leftBranchExec.reachedGoal} | right_ok=${rightBranchExec.reachedGoal}`,
  )

  /* ==========================================================================
   * 3. Fuel-Bounded Loops (`while_fuel` on `createCountdownLoopWorld`)
   * ======================================================================== */

  const countdownTargets: readonly bigint[] = [0n, 1n, 5n, 12n]
  const countdownIterations: string[] = []
  const countdownLoopSkill: BranchSkillExpr<boolean, 'decrement'> = {
    kind: 'while_fuel',
    guardObservation: true,
    maxIterations: 20n,
    body: { kind: 'atom', action: 'decrement' },
  }

  for (let index = 0; index < countdownTargets.length; index += 1) {
    const startCount = countdownTargets[index]!
    const world = createCountdownLoopWorld(startCount)
    const exec = executeBranchSkill(
      {
        problem: world.problem,
        observe: world.observeNonZero,
        library: [],
        args: [],
        maxCallDepth: 2n,
        maxTotalSteps: 64n,
      },
      countdownLoopSkill,
    )
    check(
      exec.status === 'ok' &&
        exec.reachedGoal &&
        exec.finalState.remaining === 0n &&
        exec.whileIterationsExecuted === startCount &&
        BigInt(exec.actionsExecuted.length) === startCount &&
        exec.totalCost === startCount,
      `countdown n=${startCount.toString()} executes in exact ${startCount.toString()} while_fuel iterations`,
    )
    countdownIterations.push(`${startCount.toString()}:${exec.whileIterationsExecuted.toString()}`)
  }

  // Negative control: maxIterations = 0 halts cleanly at 0 iterations without looping
  const countdown5World = createCountdownLoopWorld(5n)
  const zeroFuelExec = executeBranchSkill(
    {
      problem: countdown5World.problem,
      observe: countdown5World.observeNonZero,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 64n,
    },
    {
      kind: 'while_fuel',
      guardObservation: true,
      maxIterations: 0n,
      body: { kind: 'atom', action: 'decrement' },
    },
  )
  check(
    zeroFuelExec.status === 'ok' &&
      zeroFuelExec.reachedGoal === false &&
      zeroFuelExec.finalState.remaining === 5n &&
      zeroFuelExec.whileIterationsExecuted === 0n &&
      zeroFuelExec.actionsExecuted.length === 0,
    'while_fuel maxIterations=0 halts cleanly at 0 iterations',
  )

  // Negative control: insufficient fuel (3 < 5) halts cleanly at remaining = 2
  const partialFuelExec = executeBranchSkill(
    {
      problem: countdown5World.problem,
      observe: countdown5World.observeNonZero,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 64n,
    },
    {
      kind: 'while_fuel',
      guardObservation: true,
      maxIterations: 3n,
      body: { kind: 'atom', action: 'decrement' },
    },
  )
  check(
    partialFuelExec.status === 'ok' &&
      partialFuelExec.reachedGoal === false &&
      partialFuelExec.finalState.remaining === 2n &&
      partialFuelExec.whileIterationsExecuted === 3n,
    'while_fuel maxIterations=3 on n=5 halts cleanly at remaining=2',
  )

  // Negative control: permanent-true guard self-loop halts deterministically at maxIterations
  const foreverGuardProblem: UniversalDiscreteProblem<bigint, 'noop'> = {
    initialState: 0n,
    encodeState: (state) => state.toString(),
    actionsFor: () => ['noop'],
    step: (state, action) => (action === 'noop' ? { nextState: state + 1n, cost: 1n } : undefined),
    isGoal: () => false,
  }
  const boundedSpinExec = executeBranchSkill(
    {
      problem: foreverGuardProblem,
      observe: () => true,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 100n,
    },
    {
      kind: 'while_fuel',
      guardObservation: true,
      maxIterations: 4n,
      body: { kind: 'atom', action: 'noop' },
    },
  )
  check(
    boundedSpinExec.status === 'ok' &&
      boundedSpinExec.reachedGoal === false &&
      boundedSpinExec.whileIterationsExecuted === 4n &&
      boundedSpinExec.finalState === 4n,
    'permanent-true guard halts cleanly after exact maxIterations=4',
  )

  digestLines.push(
    `WHILE_FUEL_LOOPS | exact_counts=[${countdownIterations.join(',')}] | zero_fuel_remaining=${zeroFuelExec.finalState.remaining} | partial_fuel_remaining=${partialFuelExec.finalState.remaining} | spin_guard_iters=${boundedSpinExec.whileIterationsExecuted}`,
  )

  /* ==========================================================================
   * 4. Anti-Unification & Parameterized Target Family Generalization
   * ======================================================================== */

  const familySizes: readonly bigint[] = [3n, 4n, 8n, 16n]
  const familyMdlSummaries: string[] = []

  for (let sizeIndex = 0; sizeIndex < familySizes.length; sizeIndex += 1) {
    const targetCount = familySizes[sizeIndex]!

    // Solve ONLY 2 training targets (0 and 1) via the single universal solver
    const train0World = createParameterizedTargetTaskWorld(targetCount, 0n)
    const train1World = createParameterizedTargetTaskWorld(targetCount, 1n)
    const solve0 = solveUniversalProblem(train0World.problem, {
      maxExpansions: 64n,
      maxMemoryStates: 64n,
    })
    const solve1 = solveUniversalProblem(train1World.problem, {
      maxExpansions: 64n,
      maxMemoryStates: 64n,
    })
    check(
      solve0.solved && solve1.solved && solve0.actions.length === 5 && solve1.actions.length === 5,
      `universal solver solves 2 training targets for m=${targetCount.toString()}`,
    )

    // Anti-unify the 2 solved traces automatically into a 1-slot parameterized template
    const antiUnified = antiUnifyTracesToParameterizedSkill<bigint, ParameterizedTargetAction>([
      solve0.actions,
      solve1.actions,
    ])
    check(
      antiUnified.parameterCount === 1 &&
        antiUnified.roundTripVerified &&
        antiUnified.extractedArgsPerTrace.length === 2 &&
        antiUnified.extractedArgsPerTrace[0]![0] === 'target_0' &&
        antiUnified.extractedArgsPerTrace[1]![0] === 'target_1',
      `anti-unification extracts 1-slot template from 2 traces for m=${targetCount.toString()}`,
    )

    // Verify zero-shot generalization on ALL m targets (including all m - 2 unseen targets)
    const library = [antiUnified.template]
    const invocations: Array<{ readonly skillIndex: number; readonly argCount: number }> = []
    const flatCounts: bigint[] = []

    for (let targetIndex = 0n; targetIndex < targetCount; targetIndex += 1n) {
      const evalWorld = createParameterizedTargetTaskWorld(targetCount, targetIndex)
      const exec = executeBranchSkill(
        {
          problem: evalWorld.problem,
          observe: evalWorld.observeStage,
          library,
          args: [evalWorld.targetAction],
          maxCallDepth: 2n,
          maxTotalSteps: 16n,
        },
        { kind: 'call', skillIndex: 0 },
      )
      check(
        exec.status === 'ok' &&
          exec.reachedGoal &&
          exec.totalCost === 5n &&
          exec.actionsExecuted.length === 5 &&
          verifyPlanOnProblem(evalWorld.problem, exec.actionsExecuted).valid,
        `parameterized skill generalizes zero-shot to target ${targetIndex.toString()}/${targetCount.toString()}`,
      )
      invocations.push({ skillIndex: 0, argCount: antiUnified.parameterCount })
      flatCounts.push(BigInt(exec.actionsExecuted.length))
    }

    // Verify strict Kraft-McMillan two-part family compression at both live alphabet width & tight b=2
    const liveMdl = computeParameterizedFamilyMdlReport(
      library,
      invocations,
      flatCounts,
      train0World.actionBits,
      train0World.observationBits,
    )
    const tightMdl = computeParameterizedFamilyMdlReport(
      library,
      invocations,
      flatCounts,
      2n,
      1n,
    )
    check(
      liveMdl.twoPartCompressedStrictly &&
        liveMdl.twoPartBitsSaved > 0n &&
        liveMdl.flatFamilyBits === targetCount * computeFlatSequenceBits(5n, train0World.actionBits),
      `strict two-part MDL compression for m=${targetCount.toString()} at live actionBits=${train0World.actionBits.toString()}`,
    )
    check(
      tightMdl.twoPartCompressedStrictly && tightMdl.twoPartBitsSaved > 0n,
      `strict two-part MDL compression for m=${targetCount.toString()} at tight actionBits=2`,
    )

    familyMdlSummaries.push(
      `m=${targetCount.toString()}(b=${train0World.actionBits.toString()}):${liveMdl.totalTwoPartMdlBits.toString()}/${liveMdl.flatFamilyBits.toString()}[saved=${liveMdl.twoPartBitsSaved.toString()}]`,
    )
  }

  // Multi-slot co-varying anti-unification test (positions 1 and 3 co-vary identically -> shared param(0))
  const coVaryingTraces: readonly (readonly string[])[] = [
    ['init', 'pick_a', 'carry', 'pick_a', 'drop_x', 'done'],
    ['init', 'pick_b', 'carry', 'pick_b', 'drop_y', 'done'],
    ['init', 'pick_c', 'carry', 'pick_c', 'drop_x', 'done'],
  ]
  const coVaryingResult = antiUnifyTracesToParameterizedSkill<boolean, string>(coVaryingTraces)
  check(
    coVaryingResult.parameterCount === 2 &&
      coVaryingResult.roundTripVerified &&
      coVaryingResult.extractedArgsPerTrace[0]![0] === 'pick_a' &&
      coVaryingResult.extractedArgsPerTrace[0]![1] === 'drop_x' &&
      coVaryingResult.extractedArgsPerTrace[1]![0] === 'pick_b' &&
      coVaryingResult.extractedArgsPerTrace[1]![1] === 'drop_y' &&
      coVaryingResult.extractedArgsPerTrace[2]![0] === 'pick_c' &&
      coVaryingResult.extractedArgsPerTrace[2]![1] === 'drop_x',
    'multi-slot co-varying anti-unification shares param(0) across co-varying positions and allocates param(1) independently',
  )
  const coVaryingTemplate = formatBranchSkillExpr(coVaryingResult.template)
  check(
    coVaryingTemplate ===
      'seq(atom(init), seq(param(0), seq(atom(carry), seq(param(0), seq(param(1), atom(done))))))',
    `expected exact co-varying AST shape (got ${coVaryingTemplate})`,
  )

  // Constant-only traces produce 0 parameters and round-trip cleanly
  const constantAntiUnify = antiUnifyTracesToParameterizedSkill<boolean, string>([
    ['x', 'y'],
    ['x', 'y'],
  ])
  check(
    constantAntiUnify.parameterCount === 0 &&
      constantAntiUnify.roundTripVerified &&
      constantAntiUnify.extractedArgsPerTrace[0]!.length === 0,
    'identical traces anti-unify to 0-parameter constant template',
  )

  // Straight-line instantiation fails closed on non-straight-line or OOB param
  check(
    instantiateStraightLineSkill<boolean, string>({ kind: 'param', slot: 1 }, ['only_zero']) ===
      undefined,
    'instantiateStraightLineSkill rejects OOB param slot',
  )
  check(
    instantiateStraightLineSkill<boolean, string>({ kind: 'call', skillIndex: 0 }, []) ===
      undefined,
    'instantiateStraightLineSkill rejects non-straight-line call node',
  )

  digestLines.push(
    `ANTI_UNIFICATION_GENERALIZATION | families=[${familyMdlSummaries.join(', ')}] | co_varying_slots=${coVaryingResult.parameterCount}`,
  )

  /* ==========================================================================
   * 5. Paired Fail-Closed Negative Controls & RangeError Validation Guards
   * ======================================================================== */

  const sampleTargetWorld = createParameterizedTargetTaskWorld(3n, 0n)

  // 5a. OOB param(5)
  const oobParamExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: ['go_left'],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'param', slot: 5 },
  )
  check(
    oobParamExec.status === 'oob_param' && oobParamExec.reachedGoal === false,
    'OOB param(5) fails closed with oob_param',
  )

  // 5b. OOB call(9)
  const oobCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'atom', action: 'go_left' }],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: 9 },
  )
  check(
    oobCallExec.status === 'oob_call' && oobCallExec.reachedGoal === false,
    'OOB call(9) fails closed with oob_call',
  )

  // 5c. maxCallDepth = 0 recursion trap AND cyclic self-recursion with maxCallDepth = 3
  const zeroDepthCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'atom', action: 'go_left' }],
      args: [],
      maxCallDepth: 0n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: 0 },
  )
  check(
    zeroDepthCallExec.status === 'call_depth_exhausted' &&
      zeroDepthCallExec.reachedGoal === false,
    'maxCallDepth=0 rejects call(0) with call_depth_exhausted',
  )

  const cyclicCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'call', skillIndex: 0 }],
      args: [],
      maxCallDepth: 3n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: 0 },
  )
  check(
    cyclicCallExec.status === 'call_depth_exhausted' && cyclicCallExec.reachedGoal === false,
    'self-recursive call(0) fails closed cleanly with call_depth_exhausted',
  )

  // 5d. Illegal action outside actionsFor
  const illegalActionExec = executeBranchSkill(
    {
      problem: sampleTargetWorld.problem,
      observe: sampleTargetWorld.observeStage,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'atom', action: 'target_99' },
  )
  check(
    illegalActionExec.status === 'illegal_action' && illegalActionExec.reachedGoal === false,
    'action outside actionsFor fails closed with illegal_action',
  )

  // 5e. Non-viable state trap (transition to trapped + initially non-viable problem)
  const wrongGateExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'atom', action: 'go_right' },
  )
  check(
    wrongGateExec.status === 'non_viable_state' &&
      wrongGateExec.reachedGoal === false &&
      wrongGateExec.finalState.phase === 'trapped',
    'wrong gate action fails closed with non_viable_state',
  )

  const initiallyDeadProblem: UniversalDiscreteProblem<string, string> = {
    initialState: 'dead',
    encodeState: (state) => state,
    actionsFor: () => ['a'],
    step: () => ({ nextState: 'goal', cost: 1n }),
    isViable: (state) => state !== 'dead',
    isGoal: (state) => state === 'goal',
  }
  const initialDeadExec = executeBranchSkill(
    {
      problem: initiallyDeadProblem,
      observe: (state) => state,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 4n,
    },
    { kind: 'atom', action: 'a' },
  )
  check(
    initialDeadExec.status === 'non_viable_state' &&
      initialDeadExec.reachedGoal === false &&
      initialDeadExec.actionsExecuted.length === 0,
    'initially non-viable problem fails closed immediately with non_viable_state',
  )

  // 5f. maxTotalSteps cap
  const stepBudgetExec = executeBranchSkill(
    {
      problem: sampleTargetWorld.problem,
      observe: sampleTargetWorld.observeStage,
      library: [fiveStepTemplate],
      args: ['target_0'],
      maxCallDepth: 2n,
      maxTotalSteps: 2n,
    },
    { kind: 'call', skillIndex: 0 },
  )
  check(
    stepBudgetExec.status === 'step_budget_exhausted' &&
      stepBudgetExec.reachedGoal === false &&
      stepBudgetExec.actionsExecuted.length === 2,
    'maxTotalSteps=2 halts 5-step skill cleanly with step_budget_exhausted',
  )

  // 5g. CRITICAL-1 paired negative controls: zero-step while_fuel spin, nested non-progressing
  //     while_fuel body, and exponential zero-step seq(call, call) call-DAG (depth 24)
  const zeroStepSpinExec = executeBranchSkill(
    {
      problem: foreverGuardProblem,
      observe: () => true,
      library: [],
      args: [],
      maxCallDepth: 4n,
      maxTotalSteps: 16n,
    },
    {
      kind: 'while_fuel',
      guardObservation: true,
      maxIterations: 1000000000000n,
      body: {
        kind: 'while_fuel',
        guardObservation: true,
        maxIterations: 0n,
        body: { kind: 'atom', action: 'noop' },
      },
    },
  )
  check(
    zeroStepSpinExec.status === 'non_progressing_loop' &&
      zeroStepSpinExec.reachedGoal === false &&
      zeroStepSpinExec.whileIterationsExecuted === 1n &&
      zeroStepSpinExec.actionsExecuted.length === 0 &&
      zeroStepSpinExec.controlStepsExecuted <= 8n,
    `zero-step while_fuel rejected immediately with non_progressing_loop (controlSteps=${zeroStepSpinExec.controlStepsExecuted.toString()})`,
  )

  const nestedZeroStepExec = executeBranchSkill(
    {
      problem: foreverGuardProblem,
      observe: () => true,
      library: [],
      args: [],
      maxCallDepth: 4n,
      maxTotalSteps: 16n,
    },
    {
      kind: 'while_fuel',
      guardObservation: true,
      maxIterations: 1000000000000n,
      body: {
        kind: 'while_fuel',
        guardObservation: true,
        maxIterations: 1000000000000n,
        body: {
          kind: 'while_fuel',
          guardObservation: true,
          maxIterations: 0n,
          body: { kind: 'atom', action: 'noop' },
        },
      },
    },
  )
  check(
    nestedZeroStepExec.status === 'non_progressing_loop' &&
      nestedZeroStepExec.reachedGoal === false &&
      nestedZeroStepExec.actionsExecuted.length === 0 &&
      nestedZeroStepExec.controlStepsExecuted <= 16n,
    `nested zero-step while_fuel rejected immediately with non_progressing_loop (controlSteps=${nestedZeroStepExec.controlStepsExecuted.toString()})`,
  )

  const exponentialDagLibrary: BranchSkillExpr<boolean, 'noop'>[] = []
  for (let level = 0; level < 24; level += 1) {
    exponentialDagLibrary.push({
      kind: 'seq',
      left: { kind: 'call', skillIndex: level + 1 },
      right: { kind: 'call', skillIndex: level + 1 },
    })
  }
  exponentialDagLibrary.push({
    kind: 'while_fuel',
    guardObservation: true,
    maxIterations: 0n,
    body: { kind: 'atom', action: 'noop' },
  })
  const exponentialDagExec = executeBranchSkill(
    {
      problem: foreverGuardProblem,
      observe: () => true,
      library: exponentialDagLibrary,
      args: [],
      maxCallDepth: 32n,
      maxTotalSteps: 16n,
    },
    { kind: 'call', skillIndex: 0 },
  )
  check(
    exponentialDagExec.status === 'control_budget_exhausted' &&
      exponentialDagExec.reachedGoal === false &&
      exponentialDagExec.controlStepsExecuted === 512n &&
      exponentialDagExec.actionsExecuted.length === 0,
    `depth-24 exponential zero-step call-DAG fails closed at controlSteps=${exponentialDagExec.controlStepsExecuted.toString()} (well before 2^24)`,
  )

  // 5h. MAJOR-1 collision regression test for canonicalValueKey / defaultValuesEqual
  const arraySingleComma: readonly string[] = ['a,string:b']
  const arrayTwoStrings: readonly string[] = ['a', 'b']
  check(
    canonicalValueKey(arraySingleComma) !== canonicalValueKey(arrayTwoStrings),
    'canonicalValueKey distinguishes ["a,string:b"] from ["a", "b"] without delimiter collision',
  )
  check(
    defaultValuesEqual(arraySingleComma, arrayTwoStrings) === false &&
      defaultValuesEqual(arrayTwoStrings, ['a', 'b']) === true,
    'defaultValuesEqual rejects array delimiter collision and accepts structurally equal arrays',
  )
  const collisionAntiUnify = antiUnifyTracesToParameterizedSkill<
    readonly string[],
    readonly string[]
  >([
    [arraySingleComma, ['same']],
    [arrayTwoStrings, ['same']],
  ])
  check(
    collisionAntiUnify.parameterCount === 1 &&
      collisionAntiUnify.roundTripVerified &&
      collisionAntiUnify.template.kind === 'seq' &&
      collisionAntiUnify.template.left.kind === 'param' &&
      collisionAntiUnify.template.right.kind === 'atom',
    'antiUnifyTracesToParameterizedSkill treats ["a,string:b"] and ["a", "b"] as distinct actions',
  )
  const collisionBranchSynth = synthesizeBranchingGateSkill<readonly string[], string>([
    { observation: arraySingleComma, subplan: ['branch_single'] },
    { observation: arrayTwoStrings, subplan: ['branch_pair'] },
  ])
  check(
    collisionBranchSynth.skill.kind === 'if_obs' &&
      collisionBranchSynth.distinctObservationCount === 2 &&
      collisionBranchSynth.branchDepth === 1,
    'synthesizeBranchingGateSkill distinguishes ["a,string:b"] from ["a", "b"] observations cleanly',
  )
  const makeArrayObsProblem = (
    obs: readonly string[],
    requiredAction: string,
  ): UniversalDiscreteProblem<{ readonly obs: readonly string[]; readonly done: boolean }, string> => ({
    initialState: { obs, done: false },
    encodeState: (state) => `${canonicalValueKey(state.obs)}:${state.done ? '1' : '0'}`,
    actionsFor: (state) => (state.done ? [] : ['branch_single', 'branch_pair']),
    step: (state, action) =>
      !state.done && action === requiredAction
        ? { nextState: { obs: state.obs, done: true }, cost: 1n }
        : undefined,
    isGoal: (state) => state.done,
  })
  const singleObsExec = executeBranchSkill(
    {
      problem: makeArrayObsProblem(arraySingleComma, 'branch_single'),
      observe: (state) => state.obs,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 4n,
    },
    collisionBranchSynth.skill,
  )
  const pairObsExec = executeBranchSkill(
    {
      problem: makeArrayObsProblem(arrayTwoStrings, 'branch_pair'),
      observe: (state) => state.obs,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 4n,
    },
    collisionBranchSynth.skill,
  )
  check(
    singleObsExec.status === 'ok' &&
      singleObsExec.reachedGoal &&
      pairObsExec.status === 'ok' &&
      pairObsExec.reachedGoal,
    'collision-free synthesized branch skill executes cleanly on both ["a,string:b"] and ["a", "b"]',
  )

  // 5h-2. R2 MAJOR-1 canonicalValueKey hardening: non-plain objects, circular refs, symbols/functions
  const circularObject: Record<string, unknown> = { label: 'loop' }
  circularObject['self'] = circularObject
  const circularArray: unknown[] = []
  circularArray.push(circularArray)
  class CustomOpaqueBox {
    readonly value = 1
  }
  checkRangeError(
    () => canonicalValueKey(new Set([1, 2])),
    'canonicalValueKey rejects Set',
  )
  checkRangeError(
    () => canonicalValueKey(new Map([['k', 1]])),
    'canonicalValueKey rejects Map',
  )
  checkRangeError(
    () => canonicalValueKey(new Uint8Array([1, 2])),
    'canonicalValueKey rejects Uint8Array',
  )
  checkRangeError(
    () => canonicalValueKey(Object.create(Date.prototype)),
    'canonicalValueKey rejects Date-prototype object',
  )
  checkRangeError(
    () => canonicalValueKey(new RegExp('abc')),
    'canonicalValueKey rejects RegExp',
  )
  checkRangeError(
    () => canonicalValueKey(new CustomOpaqueBox()),
    'canonicalValueKey rejects custom class instance',
  )
  checkRangeError(
    () => canonicalValueKey(circularObject),
    'canonicalValueKey rejects circular plain object',
  )
  checkRangeError(
    () => canonicalValueKey(circularArray),
    'canonicalValueKey rejects circular array',
  )
  checkRangeError(
    () => canonicalValueKey(Symbol('tag')),
    'canonicalValueKey rejects top-level Symbol',
  )
  checkRangeError(
    () => canonicalValueKey({ nested: Symbol('tag') }),
    'canonicalValueKey rejects nested Symbol',
  )
  checkRangeError(
    () => canonicalValueKey(() => 1n),
    'canonicalValueKey rejects function',
  )
  // defaultValuesEqual preserves Symbol non-equality while failing closed on nested invalid objects
  check(
    defaultValuesEqual(Symbol('x'), Symbol('x')) === false,
    'defaultValuesEqual(Symbol, Symbol) returns false without coercing',
  )
  checkRangeError(
    () => defaultValuesEqual({ nested: Symbol('x') }, { nested: Symbol('x') }),
    'defaultValuesEqual fails closed on nested Symbol',
  )
  // Shared non-circular DAG plain objects and null-prototype dicts remain valid
  const sharedLeaf = { token: 42n }
  const nullProtoDict = Object.assign(Object.create(null) as Record<string, unknown>, {
    token: 42n,
  })
  check(
    canonicalValueKey([sharedLeaf, sharedLeaf]) === canonicalValueKey([nullProtoDict, nullProtoDict]),
    'canonicalValueKey accepts shared non-circular references and null-prototype plain objects',
  )

  // 5i. MINOR-1 deep-nesting regression test (depth 2000 iterative computeBranchSkillBits & formatBranchSkillExpr)
  const deepActions: string[] = []
  for (let index = 0; index < 2000; index += 1) {
    deepActions.push('s')
  }
  const deepRightNestedExpr = buildFlatBranchSkillExpr<boolean, string>(deepActions)
  const deepBits = computeBranchSkillBits(deepRightNestedExpr, 2n, 1n)
  check(
    deepBits === 1999n * 2n + 2000n * 4n && deepBits === 11998n,
    `iterative computeBranchSkillBits handles depth-2000 seq tree (bits=${deepBits.toString()})`,
  )
  const deepFormatted = formatBranchSkillExpr(deepRightNestedExpr)
  check(
    deepFormatted.startsWith('seq(atom(s), seq(atom(s), ') &&
      deepFormatted.endsWith(`atom(s)${')'.repeat(1999)}`) &&
      deepFormatted.length === 1999 * 7 + 2000 * 7,
    'iterative formatBranchSkillExpr formats depth-2000 seq tree without stack overflow',
  )

  // 5i-2. Cross-track Hardening A: fail-closed unknown AST kind & 64-level shared binary DAG node budget
  const unknownKindExpr = { kind: 'bogus_opcode' } as unknown as BranchSkillExpr<
    boolean,
    BranchingGateAction
  >
  checkRangeError(
    () => computeBranchSkillBits(unknownKindExpr, 2n, 1n),
    'computeBranchSkillBits rejects unknown AST kind',
  )
  checkRangeError(
    () => formatBranchSkillExpr(unknownKindExpr),
    'formatBranchSkillExpr rejects unknown AST kind',
  )
  const unknownKindExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    unknownKindExpr,
  )
  check(
    unknownKindExec.status === 'invalid_expr' && unknownKindExec.reachedGoal === false,
    'executeBranchSkill fails closed with invalid_expr on unknown AST kind',
  )

  let sharedBinaryDag: BranchSkillExpr<boolean, string> = { kind: 'atom', action: 'x' }
  for (let depth = 0; depth < 64; depth += 1) {
    sharedBinaryDag = { kind: 'seq', left: sharedBinaryDag, right: sharedBinaryDag }
  }
  checkRangeError(
    () => computeBranchSkillBits(sharedBinaryDag, 2n, 1n),
    'computeBranchSkillBits rejects 64-level shared binary DAG via node visit budget',
  )
  checkRangeError(
    () => formatBranchSkillExpr(sharedBinaryDag),
    'formatBranchSkillExpr rejects 64-level shared binary DAG via node visit budget',
  )
  check(
    instantiateStraightLineSkill(sharedBinaryDag, []) === undefined,
    'instantiateStraightLineSkill fails closed on 64-level shared binary DAG',
  )

  // 5i-3. Cross-track Hardening B: pre-admissibility isActionSafe hook fires BEFORE actionsFor & step
  let stepCallCount = 0
  const guardedProblem: UniversalDiscreteProblem<string, string> = {
    initialState: 'start',
    encodeState: (state) => state,
    encodeAction: (action) => action,
    actionsFor: () => ['safe_action'],
    step: (_state, action) => {
      stepCallCount += 1
      return { nextState: `after:${action}`, cost: 1n }
    },
    isGoal: (state) => state === 'after:safe_action',
  }
  const unsafeUnlistedExec = executeBranchSkill(
    {
      problem: guardedProblem,
      observe: (state) => state,
      isActionSafe: (_state, action) => action !== 'forbidden_unlisted_action',
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'atom', action: 'forbidden_unlisted_action' },
  )
  check(
    unsafeUnlistedExec.status === 'unsafe_action' &&
      unsafeUnlistedExec.reachedGoal === false &&
      stepCallCount === 0,
    'isActionSafe rejects unsafe action NOT in actionsFor with unsafe_action before invoking problem.step',
  )

  // 5j. MINOR-1 & MINOR-2: runtime negative, -0, non-integer, and unsafe-integer (> MAX_SAFE_INTEGER) guards.
  // Note: `fractionalIndex` and `unsafeLargeInteger` are strictly adversarial malformed-input
  // negative controls testing runtime rejection of invalid JS `number` slot/call indices; all
  // engine bit/cost/step/loop arithmetic is 100% exact `bigint`/integer.
  const fractionalIndex = 1 / 2
  const unsafeLargeInteger = Number(1n << 70n)
  const negativeZero = -0
  check(
    !Number.isSafeInteger(unsafeLargeInteger) && Object.is(negativeZero, -0),
    'adversarial malformed-index test witnesses constructed cleanly',
  )
  const negParamExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: ['go_left'],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'param', slot: -1 },
  )
  const nonIntParamExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: ['go_left'],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'param', slot: fractionalIndex },
  )
  const unsafeIntParamExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: ['go_left'],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'param', slot: unsafeLargeInteger },
  )
  const negZeroParamExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [],
      args: ['go_left'],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'param', slot: negativeZero },
  )
  const negCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'atom', action: 'go_left' }],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: -1 },
  )
  const nonIntCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'atom', action: 'go_left' }],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: fractionalIndex },
  )
  const unsafeIntCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'atom', action: 'go_left' }],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: unsafeLargeInteger },
  )
  const negZeroCallExec = executeBranchSkill(
    {
      problem: leftGateWorld.problem,
      observe: leftGateWorld.observeIsLeft,
      library: [{ kind: 'atom', action: 'go_left' }],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    { kind: 'call', skillIndex: negativeZero },
  )
  check(
    negParamExec.status === 'oob_param' &&
      nonIntParamExec.status === 'oob_param' &&
      unsafeIntParamExec.status === 'oob_param' &&
      negZeroParamExec.status === 'oob_param' &&
      negCallExec.status === 'oob_call' &&
      nonIntCallExec.status === 'oob_call' &&
      unsafeIntCallExec.status === 'oob_call' &&
      negZeroCallExec.status === 'oob_call',
    'negative, -0, non-integer, and unsafe-integer param.slot / call.skillIndex fail closed cleanly at runtime',
  )

  // 5k. MINOR-3 leading-zero malformed target action rejection (target_00, target_01)
  check(
    sampleTargetWorld.problem.step({ stage: 2n, failed: false }, 'target_00') === undefined &&
      sampleTargetWorld.problem.step({ stage: 2n, failed: false }, 'target_01') === undefined,
    'parseTargetActionIndex rejects leading-zero malformed target actions target_00 and target_01',
  )
  const leadingZeroTargetExec = executeBranchSkill(
    {
      problem: sampleTargetWorld.problem,
      observe: sampleTargetWorld.observeStage,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 8n,
    },
    buildFlatBranchSkillExpr<bigint, ParameterizedTargetAction>(['setup', 'setup', 'target_00']),
  )
  check(
    leadingZeroTargetExec.status === 'illegal_action' &&
      leadingZeroTargetExec.reachedGoal === false,
    'target_00 fails closed with illegal_action during live execution',
  )

  // 5l. Exhaustive RangeError input validation guards
  checkRangeError(
    () => computeBranchSkillBits(atomExpr, 0n, 1n),
    'computeBranchSkillBits actionBits=0n',
  )
  checkRangeError(
    () => computeBranchSkillBits(atomExpr, 2n, 0n),
    'computeBranchSkillBits observationBits=0n',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'param', slot: -1 }, 2n, 1n),
    'computeBranchSkillBits negative param.slot',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'param', slot: fractionalIndex }, 2n, 1n),
    'computeBranchSkillBits non-integer param.slot',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'param', slot: unsafeLargeInteger }, 2n, 1n),
    'computeBranchSkillBits unsafe integer param.slot (> MAX_SAFE_INTEGER)',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'param', slot: negativeZero }, 2n, 1n),
    'computeBranchSkillBits -0 param.slot',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'call', skillIndex: -2 }, 2n, 1n),
    'computeBranchSkillBits negative call.skillIndex',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'call', skillIndex: fractionalIndex }, 2n, 1n),
    'computeBranchSkillBits non-integer call.skillIndex',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'call', skillIndex: unsafeLargeInteger }, 2n, 1n),
    'computeBranchSkillBits unsafe integer call.skillIndex (> MAX_SAFE_INTEGER)',
  )
  checkRangeError(
    () => computeBranchSkillBits({ kind: 'call', skillIndex: negativeZero }, 2n, 1n),
    'computeBranchSkillBits -0 call.skillIndex',
  )
  checkRangeError(
    () =>
      computeBranchSkillBits(
        { kind: 'while_fuel', guardObservation: true, maxIterations: -1n, body: atomExpr },
        2n,
        1n,
      ),
    'computeBranchSkillBits negative while_fuel.maxIterations',
  )
  checkRangeError(
    () => computeBranchLibraryBits([atomExpr], 0n, 1n),
    'computeBranchLibraryBits actionBits=0n',
  )
  checkRangeError(
    () => computeBranchInvocationBits(-1, 1, 2n),
    'computeBranchInvocationBits negative skillIndex',
  )
  checkRangeError(
    () => computeBranchInvocationBits(0, -1, 2n),
    'computeBranchInvocationBits negative argCount',
  )
  checkRangeError(
    () => computeBranchInvocationBits(0, 1, 0n),
    'computeBranchInvocationBits actionBits=0n',
  )
  checkRangeError(
    () =>
      computeParameterizedFamilyMdlReport(
        [fiveStepTemplate],
        [{ skillIndex: 0, argCount: 1 }],
        [5n, 5n],
        2n,
        1n,
      ),
    'computeParameterizedFamilyMdlReport length mismatch',
  )
  checkRangeError(
    () =>
      computeParameterizedFamilyMdlReport(
        [fiveStepTemplate],
        [{ skillIndex: 2, argCount: 1 }],
        [5n],
        2n,
        1n,
      ),
    'computeParameterizedFamilyMdlReport OOB invocation skillIndex',
  )
  checkRangeError(
    () => buildFlatBranchSkillExpr([]),
    'buildFlatBranchSkillExpr empty actions',
  )
  checkRangeError(
    () =>
      executeBranchSkill(
        {
          problem: leftGateWorld.problem,
          observe: leftGateWorld.observeIsLeft,
          library: [],
          args: [],
          maxCallDepth: -1n,
          maxTotalSteps: 4n,
        },
        { kind: 'atom', action: 'go_left' },
      ),
    'executeBranchSkill negative maxCallDepth',
  )
  checkRangeError(
    () =>
      executeBranchSkill(
        {
          problem: leftGateWorld.problem,
          observe: leftGateWorld.observeIsLeft,
          library: [],
          args: [],
          maxCallDepth: 1n,
          maxTotalSteps: -1n,
        },
        { kind: 'atom', action: 'go_left' },
      ),
    'executeBranchSkill negative maxTotalSteps',
  )
  checkRangeError(
    () =>
      executeBranchSkill(
        {
          problem: countdown5World.problem,
          observe: countdown5World.observeNonZero,
          library: [],
          args: [],
          maxCallDepth: 1n,
          maxTotalSteps: 4n,
        },
        {
          kind: 'while_fuel',
          guardObservation: true,
          maxIterations: -1n,
          body: { kind: 'atom', action: 'decrement' },
        },
      ),
    'executeBranchSkill negative while_fuel maxIterations',
  )
  checkRangeError(
    () => antiUnifyTracesToParameterizedSkill([['a']]),
    'antiUnifyTracesToParameterizedSkill fewer than 2 traces',
  )
  checkRangeError(
    () => antiUnifyTracesToParameterizedSkill([[], []]),
    'antiUnifyTracesToParameterizedSkill empty traces',
  )
  checkRangeError(
    () => antiUnifyTracesToParameterizedSkill([['a', 'b'], ['a']]),
    'antiUnifyTracesToParameterizedSkill unequal trace lengths',
  )
  checkRangeError(
    () => synthesizeBranchingGateSkill([]),
    'synthesizeBranchingGateSkill empty branches',
  )
  checkRangeError(
    () => synthesizeBranchingGateSkill([{ observation: true, subplan: [] }]),
    'synthesizeBranchingGateSkill empty subplan',
  )
  checkRangeError(
    () =>
      synthesizeBranchingGateSkill([
        { observation: true, subplan: ['go_left'] },
        { observation: true, subplan: ['go_right'] },
      ]),
    'synthesizeBranchingGateSkill contradictory observation subplans',
  )
  checkRangeError(
    () =>
      executeBranchSkill(
        {
          problem: leftGateWorld.problem,
          observe: leftGateWorld.observeIsLeft,
          library: [],
          args: [],
          maxCallDepth: 1n,
          maxTotalSteps: 4n,
          maxControlSteps: -1n,
        },
        { kind: 'atom', action: 'go_left' },
      ),
    'executeBranchSkill negative maxControlSteps',
  )
  checkRangeError(
    () => createCountdownLoopWorld(-1n),
    'createCountdownLoopWorld negative startCount',
  )
  checkRangeError(
    () => createParameterizedTargetTaskWorld(0n, 0n),
    'createParameterizedTargetTaskWorld targetCount=0n',
  )
  checkRangeError(
    () => createParameterizedTargetTaskWorld(3n, 3n),
    'createParameterizedTargetTaskWorld targetIndex=targetCount',
  )
  checkRangeError(
    () => createParameterizedTargetTaskWorld(3n, -1n),
    'createParameterizedTargetTaskWorld negative targetIndex',
  )

  const negativeControlSummary = `oob_param=${oobParamExec.status} | oob_call=${oobCallExec.status} | depth0=${zeroDepthCallExec.status} | cyclic=${cyclicCallExec.status} | illegal=${illegalActionExec.status} | non_viable=${wrongGateExec.status} | step_cap=${stepBudgetExec.status} | spin=${zeroStepSpinExec.status} | exp_dag=${exponentialDagExec.status} | invalid_expr=${unknownKindExec.status} | unsafe=${unsafeUnlistedExec.status} | leading_zero=${leadingZeroTargetExec.status}`
  digestLines.push(`NEGATIVE_CONTROLS | ${negativeControlSummary}`)

  return {
    digestLines,
    tightCornerSummary,
    gateSkillFormatted,
    countdownIterations,
    familyMdlSummaries,
    coVaryingTemplate,
    negativeControlSummary,
  }
}

const pass1 = runVerificationPass()
const pass1Assertions = assertions
const pass2 = runVerificationPass()
nodeAssert.deepStrictEqual(pass1, pass2, 'Dual-pass verification must be bit-identical')
assertions += 1

for (let index = 0; index < pass1.digestLines.length; index += 1) {
  console.log(pass1.digestLines[index]!)
}
console.log(
  'DISCLOSURE | k_continuous=0 | k_discrete=13 (coding=kraft_mcmillan_prefix_free_tags_2_2_3_3_3_3, integers=elias_gamma, tight_corner=m3_b2_57lt60, gate_straight_line_exhaustive_max_len=4, countdown_targets=[0,1,5,12], countdown_fuel=20, target_families=[3,4,8,16], train_traces_per_family=2, co_varying_slots=2, deep_ast_depth=2000, exp_dag_depth=24, shared_dag_depth=64, max_ast_visit_nodes=100000, adversarial_malformed_index_controls=true) | regulators=none (exact bigint Kraft-McMillan two-part MDL, zero floats, zero PRNGs, zero Math.*)',
)
console.log(
  `PASS branching-parameterized-skills | assertions_per_pass=${pass1Assertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
