/**
 * Deterministic Verification Lab: Recursive Self-Specialization Scaling Lab (Link Theory — Theorem 26)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/recursive-self-specialization.ts`:
 *
 * 1. Exact Prefix-Free Bit-Width & AST Description Length (matching Lean Theorem 26):
 *    - `exactBitWidth` parity across `0..33` (`n <= 2 ^ exactBitWidth(n)`),
 *    - `atom = 2 + actionBits`, `seq = 2 + left + right`,
 *      `repeat = 2 + exactBitWidth(count + 1) + body`, `call = 2 + exactBitWidth(skillIndex + 1)`,
 *    - `computeFlatSequenceBits` exact equality with `computeSpecialistBits(buildFlatSequenceAst(...))`,
 *    - `computeLevinMdlReport` exact `bigint` Levin penalty (`searchSteps * (1n << min(bits, 60n))`).
 * 2. Unbounded Procedural Curriculum Ladder (`d = 3`, `k = 1, 2, 4, 8, 16`):
 *    - Stage 1 (`k = 1`) solves via general fallback search and promotes `skill_0`,
 *    - Stages 2..5 (`k = 2, 4, 8, 16`) synthesize `repeat(k, call(0))` autonomously with
 *      EXACT `0n` object-level graph search expansions, strict Levin-MDL compression
 *      (`compressedBits < flatBits`), and verified exact optimal cost `3n * k`,
 *    - Re-dispatch on cached family executes via live-verified specialist (`dispatchedViaSpecialist = true`,
 *      `0n` object expansions, `0n` meta checks).
 * 3. Two-Skill Autonomous Composition Without Hand-Supplied Candidates:
 *    - Autonomously synthesizes `skill_0` (`blockA = 3`), `skill_1` (`blockB = 2`),
 *    - Synthesizes `seq(repeat(3, call(0)), repeat(2, call(1)))` at `0n` object-level expansions
 *      and `seq(repeat(5, call(0)), repeat(4, call(1)))` at `0n` object-level expansions.
 * 4. Paired Fail-Closed Negative Controls & `RangeError` Guards:
 *    - Out-of-bounds `call(99)` rejected (`undefined` & `evaluation_failed`),
 *    - Bloated 1-step wrapper rejected by MDL promotion gate & strict compression verifier,
 *    - Cheating/illegal action outside `actionsFor` rejected,
 *    - Suboptimal detour rejected by optimal-cost gate,
 *    - Dead-end unsolvable world returns `none` cleanly,
 *    - Live world shift triggers automatic stale-specialist eviction & re-synthesis recovery,
 *    - Bounded LRU eviction preserves exact capacity cap,
 *    - Exhaustive `RangeError` input validation guards.
 * 5. Bit-Identical Dual-Pass Replay (`assert.deepStrictEqual(pass1, pass2)`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock gating.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  AutonomousCurriculumSpecializer,
  type SpecialistAst,
  buildFlatSequenceAst,
  computeFlatSequenceBits,
  computeLevinMdlReport,
  computeSpecialistBits,
  createProceduralBlockCurriculumWorld,
  createTwoSkillCompositeCurriculumWorld,
  discoverPeriodicBlockDecomposition,
  evaluateSpecialistAst,
  exactBitWidth,
  formatSpecialistAst,
  passesSkillPromotionMdlGate,
  synthesizeComposedSpecialist,
  verifySpecialistCandidateOnProblem,
} from '../../code/base/recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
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
  readonly ladderHorizons: readonly string[]
  readonly ladderObjectExpansions: readonly string[]
  readonly ladderCompressedBits: readonly string[]
  readonly ladderFlatBits: readonly string[]
  readonly twoSkillAst: string
  readonly shiftEvictions: string
  readonly recoveredAst: string
}

function runVerificationPass(): PassSnapshot {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Exact Prefix-Free Bit-Width & AST Description Length (Lean Theorem 26)
   * ======================================================================== */

  const expectedWidths: ReadonlyArray<readonly [bigint, bigint]> = [
    [0n, 1n],
    [1n, 1n],
    [2n, 1n],
    [3n, 2n],
    [4n, 2n],
    [5n, 3n],
    [8n, 3n],
    [9n, 4n],
    [16n, 4n],
    [17n, 5n],
    [32n, 5n],
    [33n, 6n],
  ]
  for (let index = 0; index < expectedWidths.length; index += 1) {
    const [input, expected] = expectedWidths[index]!
    const got = exactBitWidth(input)
    check(
      got === expected,
      `exactBitWidth(${input.toString()}) === ${expected.toString()} (got ${got.toString()})`,
    )
    check(input <= 1n << got, `capacity invariant ${input.toString()} <= 2^${got.toString()}`)
  }

  const actionBits2 = 2n
  const atomAst: SpecialistAst<string> = { kind: 'atom', action: 'step_0' }
  const call0Ast: SpecialistAst<string> = { kind: 'call', skillIndex: 0 }
  const call1Ast: SpecialistAst<string> = { kind: 'call', skillIndex: 1 }
  const rep16Call0: SpecialistAst<string> = { kind: 'repeat', count: 16n, body: call0Ast }
  const seqCall01: SpecialistAst<string> = { kind: 'seq', left: call0Ast, right: call1Ast }

  check(computeSpecialistBits(atomAst, actionBits2) === 4n, 'atom = 2 + actionBits = 4n')
  check(computeSpecialistBits(call0Ast, actionBits2) === 3n, 'call(0) = 2 + bitWidth(1) = 3n')
  check(computeSpecialistBits(call1Ast, actionBits2) === 3n, 'call(1) = 2 + bitWidth(2) = 3n')
  check(
    computeSpecialistBits({ kind: 'call', skillIndex: 2 }, actionBits2) === 4n,
    'call(2) = 2 + bitWidth(3) = 4n',
  )
  check(
    computeSpecialistBits(rep16Call0, actionBits2) === 10n,
    'repeat(16, call(0)) = 2 + bitWidth(17) + 3 = 10n',
  )
  check(
    computeSpecialistBits(seqCall01, actionBits2) === 8n,
    'seq(call(0), call(1)) = 2 + 3 + 3 = 8n',
  )

  const flat6Actions = ['a', 'b', 'c', 'a', 'b', 'c']
  const flat6Ast = buildFlatSequenceAst(flat6Actions)
  check(flat6Ast !== undefined, 'buildFlatSequenceAst produces AST for 6 actions')
  check(
    computeFlatSequenceBits(6n, actionBits2) === 24n,
    'computeFlatSequenceBits(6, 2) === 6 * (2 + 2) === 24n (exact Lean Theorem 26 flatBits parity)',
  )
  check(
    computeSpecialistBits(flat6Ast!, actionBits2) === 34n,
    'explicit binary seq-of-atom AST bits === 34n >= flatBits(6, 2)',
  )

  const mdlSample = computeLevinMdlReport(10n, 48n, 2n, 5n)
  check(mdlSample.flatBits === 192n, 'flat 48-action bits === 48 * 4 === 192n')
  check(mdlSample.rawActionBits === 96n, 'rawActionBits === 96n')
  check(mdlSample.compressedBits === 10n, 'compressedBits === 10n')
  check(mdlSample.bitsSaved === 182n, 'bitsSaved === 182n')
  check(mdlSample.compressedStrictly === true, 'compressedStrictly === true')
  check(mdlSample.levinWorkPenalty === 5n * (1n << 10n), 'levinWorkPenalty === 5 * 2^10')

  const hugeShiftReport = computeLevinMdlReport(120n, 100n, 2n, 3n)
  check(
    hugeShiftReport.levinWorkPenalty === 3n * (1n << 60n),
    'levinWorkPenalty caps shift exponent cleanly at 60n',
  )

  const periodicCheck = discoverPeriodicBlockDecomposition(flat6Actions)
  check(
    periodicCheck !== undefined &&
      periodicCheck.repeatCount === 2n &&
      periodicCheck.block.join(',') === 'a,b,c',
    'discoverPeriodicBlockDecomposition factors [a,b,c,a,b,c] into [a,b,c]^2',
  )

  digestLines.push(
    `BIT_ACCOUNTING | rep16_bits=${computeSpecialistBits(rep16Call0, 2n)} | flat48_bits=${mdlSample.flatBits} | saved=${mdlSample.bitsSaved} | levin_penalty=${mdlSample.levinWorkPenalty}`,
  )

  /* ==========================================================================
   * 2. Unbounded Procedural Curriculum Ladder (d = 3, k = 1, 2, 4, 8, 16)
   * ======================================================================== */

  const ladderSpecializer = new AutonomousCurriculumSpecializer<string>(8n)
  const repeatSchedule: readonly bigint[] = [1n, 2n, 4n, 8n, 16n]
  const ladderHorizons: string[] = []
  const ladderObjectExpansions: string[] = []
  const ladderCompressedBits: string[] = []
  const ladderFlatBits: string[] = []

  for (let index = 0; index < repeatSchedule.length; index += 1) {
    const repeatCount = repeatSchedule[index]!
    const world = createProceduralBlockCurriculumWorld(3n, repeatCount, true)
    const outcome = ladderSpecializer.solveStage({
      familySignature: `block_d3_k${repeatCount.toString()}`,
      problem: world.problem,
      actionBits: world.actionBits,
      maxDescriptionBits: 32n,
      maxRepeat: 32n,
      candidateBudget: 1024n,
      maxPlanLength: 256n,
      objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
      certifiedOptimalCost: world.expectedOptimalCost,
    })

    check(outcome.solved && outcome.plan !== undefined, `Ladder k=${repeatCount} solved`)
    check(
      outcome.telemetry.totalCost === 3n * repeatCount,
      `Ladder k=${repeatCount} exact optimal cost === ${(3n * repeatCount).toString()} (got ${outcome.telemetry.totalCost})`,
    )
    check(
      verifyPlanOnProblem(world.problem, outcome.plan!).valid,
      `Ladder k=${repeatCount} independently verified`,
    )
    check(
      !outcome.plan!.includes('trap_shortcut'),
      `Ladder k=${repeatCount} avoids irreversible trap_shortcut`,
    )

    if (repeatCount === 1n) {
      check(
        outcome.telemetry.objectSearchExpansions > 0n,
        'Stage 1 (k=1) uses universal fallback search to discover base skill',
      )
      check(
        outcome.telemetry.newlyPromotedSkillName === 'skill_0' &&
          outcome.telemetry.promotedSkillCount === 1n,
        'Stage 1 promotes skill_0 into append-only skill library',
      )
    } else {
      check(
        outcome.telemetry.objectSearchExpansions === 0n,
        `Stage k=${repeatCount} achieves EXACT 0 object-level search expansions (got ${outcome.telemetry.objectSearchExpansions})`,
      )
      check(
        outcome.telemetry.compressedStrictly &&
          outcome.telemetry.compressedBits < outcome.telemetry.flatBits,
        `Stage k=${repeatCount} achieves strict Levin-MDL compression (${outcome.telemetry.compressedBits} < ${outcome.telemetry.flatBits})`,
      )
      check(
        outcome.telemetry.astSummary === `repeat(${repeatCount.toString()}, call(0))`,
        `Stage k=${repeatCount} synthesizes repeat(${repeatCount.toString()}, call(0)) (got ${outcome.telemetry.astSummary})`,
      )
    }

    ladderHorizons.push(outcome.telemetry.horizon.toString())
    ladderObjectExpansions.push(outcome.telemetry.objectSearchExpansions.toString())
    ladderCompressedBits.push(outcome.telemetry.compressedBits.toString())
    ladderFlatBits.push(outcome.telemetry.flatBits.toString())
    digestLines.push(
      `LADDER_STAGE_${outcome.telemetry.stage} | k=${repeatCount} | horizon=${outcome.telemetry.horizon} | obj_exp=${outcome.telemetry.objectSearchExpansions} | meta_checks=${outcome.telemetry.metaCandidatesChecked} | dl=${outcome.telemetry.compressedBits}/${outcome.telemetry.flatBits} | saved=${outcome.telemetry.bitsSaved} | ast=${outcome.telemetry.astSummary}`,
    )
  }

  // Re-solve cached family `block_d3_k16` -> immediate specialist dispatch (0 obj exp, 0 meta checks)
  const worldK16Again = createProceduralBlockCurriculumWorld(3n, 16n, true)
  const cachedDispatch = ladderSpecializer.solveStage({
    familySignature: 'block_d3_k16',
    problem: worldK16Again.problem,
    actionBits: worldK16Again.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 32n,
    candidateBudget: 1024n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: worldK16Again.expectedOptimalCost,
  })
  check(
    cachedDispatch.solved &&
      cachedDispatch.telemetry.dispatchedViaSpecialist === true &&
      cachedDispatch.telemetry.objectSearchExpansions === 0n &&
      cachedDispatch.telemetry.metaCandidatesChecked === 0n &&
      cachedDispatch.telemetry.totalCost === 48n,
    'Cached family re-dispatch runs in 0 object expansions & 0 meta checks',
  )

  /* ==========================================================================
   * 3. Two-Skill Autonomous Composition Without Hand-Supplied Candidates
   * ======================================================================== */

  const twoSkillEngine = new AutonomousCurriculumSpecializer<string>(8n)
  const worldSkillA = createTwoSkillCompositeCurriculumWorld(3n, 2n, 1n, 0n)
  const stageA = twoSkillEngine.solveStage({
    familySignature: 'composite_skill_a',
    problem: worldSkillA.problem,
    actionBits: worldSkillA.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 12n,
    candidateBudget: 4096n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: worldSkillA.expectedOptimalCost,
  })
  check(
    stageA.solved && stageA.telemetry.newlyPromotedSkillName === 'skill_0',
    'Two-skill stage A discovers and promotes skill_0 (alpha_0..2)',
  )

  const worldSkillB = createTwoSkillCompositeCurriculumWorld(3n, 2n, 0n, 1n)
  const stageB = twoSkillEngine.solveStage({
    familySignature: 'composite_skill_b',
    problem: worldSkillB.problem,
    actionBits: worldSkillB.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 12n,
    candidateBudget: 4096n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: worldSkillB.expectedOptimalCost,
  })
  check(
    stageB.solved && stageB.telemetry.newlyPromotedSkillName === 'skill_1',
    'Two-skill stage B discovers and promotes skill_1 (beta_0..1)',
  )

  const composite3x2 = createTwoSkillCompositeCurriculumWorld(3n, 2n, 3n, 2n)
  const stageComposite3x2 = twoSkillEngine.solveStage({
    familySignature: 'composite_a3_b2',
    problem: composite3x2.problem,
    actionBits: composite3x2.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 8n,
    candidateBudget: 4096n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: composite3x2.expectedOptimalCost,
  })
  check(
    stageComposite3x2.solved &&
      stageComposite3x2.telemetry.objectSearchExpansions === 0n &&
      stageComposite3x2.telemetry.totalCost === 13n &&
      stageComposite3x2.telemetry.compressedStrictly &&
      stageComposite3x2.telemetry.astSummary === 'seq(repeat(3, call(0)), repeat(2, call(1)))',
    `Two-skill 3x2 composed autonomously at 0 object expansions (got ${stageComposite3x2.telemetry.astSummary})`,
  )
  check(
    verifyPlanOnProblem(composite3x2.problem, stageComposite3x2.plan!).valid,
    'Two-skill 3x2 plan independently verified',
  )

  const composite5x4 = createTwoSkillCompositeCurriculumWorld(3n, 2n, 5n, 4n)
  const stageComposite5x4 = twoSkillEngine.solveStage({
    familySignature: 'composite_a5_b4',
    problem: composite5x4.problem,
    actionBits: composite5x4.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 8n,
    candidateBudget: 4096n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: composite5x4.expectedOptimalCost,
  })
  check(
    stageComposite5x4.solved &&
      stageComposite5x4.telemetry.objectSearchExpansions === 0n &&
      stageComposite5x4.telemetry.totalCost === 23n &&
      stageComposite5x4.telemetry.compressedStrictly &&
      stageComposite5x4.telemetry.astSummary === 'seq(repeat(5, call(0)), repeat(4, call(1)))',
    `Two-skill 5x4 composed autonomously at 0 object expansions (got ${stageComposite5x4.telemetry.astSummary})`,
  )

  digestLines.push(
    `TWO_SKILL_COMPOSE | ast=${stageComposite3x2.telemetry.astSummary} | horizon=${stageComposite3x2.telemetry.horizon} | obj_exp=${stageComposite3x2.telemetry.objectSearchExpansions} | dl=${stageComposite3x2.telemetry.compressedBits}/${stageComposite3x2.telemetry.flatBits}`,
  )

  /* ==========================================================================
   * 4. Paired Fail-Closed Negative Controls & Live Shift Eviction Recovery
   * ======================================================================== */

  const sampleLibrary: readonly (readonly string[])[] = [['step_0', 'step_1', 'step_2']]
  const worldD3K2 = createProceduralBlockCurriculumWorld(3n, 2n, true)

  // Neg 1: Out-of-bounds `call(99)` fails closed
  const oobAst: SpecialistAst<string> = { kind: 'call', skillIndex: 99 }
  check(
    evaluateSpecialistAst(sampleLibrary, oobAst, 64n) === undefined,
    'Neg 1a: evaluateSpecialistAst rejects out-of-bounds call(99)',
  )
  const oobVerify = verifySpecialistCandidateOnProblem(worldD3K2.problem, sampleLibrary, oobAst, {
    actionBits: 2n,
    maxDescriptionBits: 32n,
    maxPlanLength: 64n,
  })
  check(
    !oobVerify.valid && oobVerify.rejectedReason === 'evaluation_failed',
    'Neg 1b: verifySpecialistCandidateOnProblem rejects out-of-bounds call(99)',
  )

  // Neg 2: Overflowing repeat count fails closed without OOM
  const hugeRepeatAst: SpecialistAst<string> = {
    kind: 'repeat',
    count: 1000000000n,
    body: { kind: 'call', skillIndex: 0 },
  }
  check(
    evaluateSpecialistAst(sampleLibrary, hugeRepeatAst, 128n) === undefined,
    'Neg 2: evaluateSpecialistAst rejects overflowing repeat count in O(1)',
  )

  // Neg 3: Bloated 1-step wrapper rejected by MDL promotion gate AND strict MDL verifier
  check(
    !passesSkillPromotionMdlGate(['step_0'], 2n, 0, 1n),
    'Neg 3a: passesSkillPromotionMdlGate rejects 1-step wrapper at k=1',
  )
  check(
    !passesSkillPromotionMdlGate(['step_0'], 2n, 0, 2n),
    'Neg 3b: passesSkillPromotionMdlGate rejects 1-step wrapper at k=2',
  )
  const oneStepWorld: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (state) => state.toString(),
    actionsFor: () => ['go'],
    step: (state, action) => (state === 0 && action === 'go' ? { nextState: 1, cost: 1n } : undefined),
    isGoal: (state) => state === 1,
  }
  const bloatedWrapperAst: SpecialistAst<string> = {
    kind: 'repeat',
    count: 1n,
    body: { kind: 'atom', action: 'go' },
  }
  const bloatedVerify = verifySpecialistCandidateOnProblem(oneStepWorld, [], bloatedWrapperAst, {
    actionBits: 2n,
    maxDescriptionBits: 32n,
    maxPlanLength: 16n,
    requireStrictMdlCompression: true,
  })
  check(
    !bloatedVerify.valid && bloatedVerify.rejectedReason === 'failed_mdl_compression',
    `Neg 3c: bloated repeat(1, atom(go)) rejected by strict MDL compression gate (got ${bloatedVerify.rejectedReason})`,
  )
  const oneStepPromoter = new AutonomousCurriculumSpecializer<string>(4n)
  check(
    oneStepPromoter.tryPromoteSkillBlock(['go'], 2n, 1n) === undefined,
    'Neg 3d: tryPromoteSkillBlock refuses to promote 1-step wrapper',
  )

  // Neg 4: Cheating/illegal action outside `actionsFor` rejected strictly
  const cheatWorld: UniversalDiscreteProblem<number, 'legal' | 'cheat'> = {
    initialState: 0,
    encodeState: (state) => state.toString(),
    actionsFor: () => ['legal'],
    step: (state, action) => {
      if (state !== 0) return undefined
      return action === 'cheat' ? { nextState: 1, cost: 0n } : { nextState: 1, cost: 5n }
    },
    isGoal: (state) => state === 1,
  }
  const cheatVerify = verifySpecialistCandidateOnProblem<number, 'legal' | 'cheat'>(
    cheatWorld,
    [],
    { kind: 'atom', action: 'cheat' },
    {
      actionBits: 2n,
      maxDescriptionBits: 16n,
      maxPlanLength: 16n,
    },
  )
  check(
    !cheatVerify.valid && cheatVerify.rejectedReason === 'invalid_plan',
    'Neg 4: cheating action outside actionsFor rejected by verifier',
  )

  // Neg 5: Suboptimal detour rejected by certifiedOptimalCost gate
  const detourWorld: UniversalDiscreteProblem<number, 'fast' | 'slow'> = {
    initialState: 0,
    encodeState: (state) => state.toString(),
    actionsFor: (state) => (state === 0 ? ['fast', 'slow'] : []),
    step: (state, action) => {
      if (state !== 0) return undefined
      return action === 'fast' ? { nextState: 1, cost: 2n } : { nextState: 1, cost: 10n }
    },
    isGoal: (state) => state === 1,
  }
  const detourVerify = verifySpecialistCandidateOnProblem<number, 'fast' | 'slow'>(
    detourWorld,
    [],
    { kind: 'atom', action: 'slow' },
    {
      actionBits: 2n,
      maxDescriptionBits: 16n,
      maxPlanLength: 16n,
      certifiedOptimalCost: 2n,
    },
  )
  check(
    !detourVerify.valid && detourVerify.rejectedReason === 'suboptimal_cost',
    'Neg 5: suboptimal detour (cost 10 > optimal 2) rejected by optimal-cost gate',
  )

  // Neg 6: Dead-end unsolvable world returns `none` cleanly
  const deadEndWorld: UniversalDiscreteProblem<number, 'spin'> = {
    initialState: 0,
    encodeState: (state) => state.toString(),
    actionsFor: () => ['spin'],
    step: (state) => ({ nextState: state === 0 ? 1 : 0, cost: 1n }),
    isGoal: () => false,
  }
  const deadEndSynth = synthesizeComposedSpecialist(deadEndWorld, {
    library: [],
    actionBits: 1n,
    maxDescriptionBits: 16n,
    maxRepeat: 8n,
    candidateBudget: 128n,
    maxPlanLength: 32n,
    objectSearchBudget: { maxExpansions: 32n, maxMemoryStates: 32n },
    allowObjectFallback: true,
  })
  check(
    deadEndSynth.status === 'none' && deadEndSynth.ast === undefined,
    'Neg 6: dead-end unsolvable world returns status=none cleanly',
  )

  // Neg 7: Live world shift triggers automatic stale-specialist eviction & recovery
  const shiftedK4World = createProceduralBlockCurriculumWorld(3n, 4n, true, 'alt_step')
  const postShiftOutcome = ladderSpecializer.solveStage({
    familySignature: 'block_d3_k4',
    problem: shiftedK4World.problem,
    actionBits: shiftedK4World.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 32n,
    candidateBudget: 1024n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: shiftedK4World.expectedOptimalCost,
  })
  check(
    postShiftOutcome.solved &&
      postShiftOutcome.telemetry.staleEvictedThisStage === true &&
      postShiftOutcome.telemetry.staleEvictions === 1n &&
      postShiftOutcome.telemetry.totalCost === 12n &&
      postShiftOutcome.telemetry.newlyPromotedSkillName === 'skill_1' &&
      postShiftOutcome.telemetry.astSummary === 'repeat(4, call(1))',
    `Neg 7a: live world shift evicted stale specialist and re-synthesized repeat(4, call(1)) (got ${postShiftOutcome.telemetry.astSummary})`,
  )
  // Subsequent higher horizon in the shifted regime solves at 0 object expansions via skill_1!
  const shiftedK8World = createProceduralBlockCurriculumWorld(3n, 8n, true, 'alt_step')
  const postShiftK8 = ladderSpecializer.solveStage({
    familySignature: 'block_d3_k8_shifted',
    problem: shiftedK8World.problem,
    actionBits: shiftedK8World.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 32n,
    candidateBudget: 1024n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: shiftedK8World.expectedOptimalCost,
  })
  check(
    postShiftK8.solved &&
      postShiftK8.telemetry.objectSearchExpansions === 0n &&
      postShiftK8.telemetry.astSummary === 'repeat(8, call(1))' &&
      postShiftK8.telemetry.compressedStrictly,
    'Neg 7b: unseen higher horizon in shifted regime composes repeat(8, call(1)) at 0 object expansions',
  )

  // Neg 8: Bounded LRU cache eviction preserves exact capacity <= 2n
  const lruEngine = new AutonomousCurriculumSpecializer<string>(2n)
  for (let repeatIdx = 1n; repeatIdx <= 3n; repeatIdx += 1n) {
    const w = createProceduralBlockCurriculumWorld(2n, repeatIdx, false)
    const r = lruEngine.solveStage({
      familySignature: `lru_${repeatIdx.toString()}`,
      problem: w.problem,
      actionBits: w.actionBits,
      maxDescriptionBits: 32n,
      maxRepeat: 8n,
      candidateBudget: 256n,
      maxPlanLength: 64n,
      objectSearchBudget: { maxExpansions: 128n, maxMemoryStates: 128n },
    })
    check(r.solved, `Neg 8 LRU stage ${repeatIdx} solved`)
  }
  check(
    lruEngine.getCachedFamilies().length === 2 &&
      lruEngine.getCachedFamilies().join(',') === 'lru_2,lru_3',
    `Neg 8 bounded LRU keeps exactly [lru_2, lru_3] (got [${lruEngine.getCachedFamilies().join(',')}])`,
  )

  // Neg 9: Strict RangeError input validation guards
  checkRangeError(() => exactBitWidth(-1n), 'exactBitWidth(-1n)')
  checkRangeError(() => computeSpecialistBits(atomAst, 0n), 'computeSpecialistBits actionBits=0n')
  checkRangeError(
    () => computeSpecialistBits({ kind: 'repeat', count: 0n, body: atomAst }, 2n),
    'computeSpecialistBits repeat count=0n',
  )
  checkRangeError(
    () => computeSpecialistBits({ kind: 'call', skillIndex: -1 }, 2n),
    'computeSpecialistBits negative skillIndex',
  )
  checkRangeError(
    () => evaluateSpecialistAst(sampleLibrary, call0Ast, 0n),
    'evaluateSpecialistAst maxPlanLength=0n',
  )
  checkRangeError(
    () => computeLevinMdlReport(0n, 4n, 2n, 1n),
    'computeLevinMdlReport specialistBits=0n',
  )
  checkRangeError(
    () => computeLevinMdlReport(4n, 4n, 2n, -1n),
    'computeLevinMdlReport negative searchSteps',
  )
  checkRangeError(
    () => createProceduralBlockCurriculumWorld(1n, 2n),
    'createProceduralBlockCurriculumWorld blockDepth=1n',
  )
  checkRangeError(
    () => createProceduralBlockCurriculumWorld(3n, 0n),
    'createProceduralBlockCurriculumWorld repeatCount=0n',
  )
  checkRangeError(
    () => createTwoSkillCompositeCurriculumWorld(2n, 2n, 0n, 0n),
    'createTwoSkillCompositeCurriculumWorld repeatA+repeatB=0n',
  )
  checkRangeError(
    () => new AutonomousCurriculumSpecializer<string>(0n),
    'AutonomousCurriculumSpecializer maxCachedFamilies=0n',
  )

  digestLines.push(
    `NEGATIVE_CONTROLS | oob=${oobVerify.rejectedReason} | bloated=${bloatedVerify.rejectedReason} | cheat=${cheatVerify.rejectedReason} | detour=${detourVerify.rejectedReason} | dead_end=${deadEndSynth.status} | shift_evictions=${postShiftOutcome.telemetry.staleEvictions} | shift_recovered=${postShiftOutcome.telemetry.astSummary}`,
  )

  return {
    digestLines,
    ladderHorizons,
    ladderObjectExpansions,
    ladderCompressedBits,
    ladderFlatBits,
    twoSkillAst: formatSpecialistAst(stageComposite3x2.ast!),
    shiftEvictions: postShiftOutcome.telemetry.staleEvictions.toString(),
    recoveredAst: postShiftOutcome.telemetry.astSummary,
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
  'DISCLOSURE | k_continuous=0 | k_discrete=10 (ladder_block_depth=3, ladder_repeats=[1,2,4,8,16], two_skill_blocks=[3,2], two_skill_repeats=[3x2,5x4], max_dl_bits=32, max_repeat=32, candidate_budget=4096, max_plan_length=256, lru_capacity=2, negative_controls=9) | regulators=none (exact bigint Levin-MDL bit accounting, zero floats, zero PRNGs, zero Math.*)',
)
console.log(
  `PASS recursive-self-specialization | assertions_per_pass=${pass1Assertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
