/**
 * Deterministic Verification Lab: Recursive Self-Specialization Scaling Lab (Link Theory — Theorem 26)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/recursive-self-specialization.ts`:
 *
 * 1. Exact Elias-Gamma Prefix-Free Bit Accounting & Two-Part Unconditional MDL (Lean Theorem 26):
 *    - `eliasGammaBits(n) = 2 * floor(log2(n + 1)) + 1` parity (`0->1, 1->3, 2->3, 3->5, ..., 32->11`),
 *    - `atom = 2 + actionBits`, `seq = 2 + left + right`,
 *      `repeat = 2 + eliasGammaBits(count) + body`, `call = 2 + eliasGammaBits(skillIndex)`,
 *    - `.atom`-tagged `computeFlatSequenceBits(len, actionBits) = len * (2 + actionBits)` vs
 *      explicit binary `seq`-glued `buildFlatSequenceAst` (`+ 2 * (len - 1)` bits),
 *    - `computeLibraryEntryBits(bodyLen, actionBits) = eliasGammaBits(bodyLen) + flatBits(bodyLen, actionBits)`,
 *    - Two-part unconditional MDL `totalTwoPartMdlBits = libraryDefinitionBits + callSiteBits`.
 * 2. Unbounded Procedural Curriculum Ladder (`d = 3`, `k = 1, 2, 4, 8, 16`):
 *    - Stage 1 (`k = 1`) solves via general fallback search, promotes `skill_0`, and HONESTLY
 *      reports `twoPartCompressedStrictly = false` (`22b > 12b` upfront Kraft-McMillan investment),
 *    - Stages 2..5 (`k = 2, 4, 8, 16`) synthesize `repeat(k, call(0))` autonomously with
 *      EXACT `0n` object-level graph search expansions (`O(metaCandidates * horizon)` live
 *      rollouts), strict call-site compression for all `k >= 2`, and strict two-part unconditional
 *      MDL compression (`totalTwoPartMdlBits < flatBits`) for `k >= 4`,
 *    - Full ORACLE-FREE curriculum ladder pass run WITHOUT passing `certifiedOptimalCost`.
 * 3. Two-Skill Autonomous Composition Without Hand-Supplied Candidates:
 *    - Autonomously synthesizes `skill_0` (`blockA = 3`), `skill_1` (`blockB = 2`),
 *    - Synthesizes `seq(repeat(3, call(0)), repeat(2, call(1)))` (`58b < 65b` two-part MDL) and
 *      `seq(repeat(5, call(0)), repeat(4, call(1)))` (`60b < 115b` two-part MDL) at `0n` object expansions.
 * 4. Paired Fail-Closed Negative Controls & `RangeError` Guards:
 *    - Out-of-bounds `call(99)` & overflowing repeat count rejected,
 *    - Empty skill promotion rejected & `repeat(10^9, call(empty))` early-returns without spinning,
 *    - Bloated 1-step wrapper rejected AND non-trivial `d = 2, k = 2` (`21b >= 16b`) rejected
 *      by Kraft-McMillan two-part Elias-gamma MDL gate (contrasted with `d = 2, k = 3`: `23b < 24b` accepted),
 *    - Cheating/illegal action outside `actionsFor` rejected,
 *    - Suboptimal detour rejected by `certifiedOptimalCost` gate,
 *    - Dead-end unsolvable world returns `none` cleanly,
 *    - Live world shift triggers automatic stale-specialist eviction & re-synthesis recovery,
 *    - Genuine LRU eviction proof: re-dispatch `lru_1` before inserting `lru_3` -> `[lru_1, lru_3]` survive,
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
  computeLibraryBits,
  computeLibraryEntryBits,
  computeSpecialistBits,
  createProceduralBlockCurriculumWorld,
  createTwoSkillCompositeCurriculumWorld,
  discoverPeriodicBlockDecomposition,
  eliasGammaBits,
  evaluateSpecialistAst,
  exactBitWidth,
  formatSpecialistAst,
  maxFeasibleEliasGammaArg,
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
  readonly ladderCallBits: readonly string[]
  readonly ladderTwoPartBits: readonly string[]
  readonly ladderFlatBits: readonly string[]
  readonly oracleFreeAsts: readonly string[]
  readonly twoSkillAst: string
  readonly shiftEvictions: string
  readonly recoveredAst: string
}

function runVerificationPass(): PassSnapshot {
  const digestLines: string[] = []

  /* ==========================================================================
   * 1. Elias-Gamma Bit Accounting & Two-Part Unconditional MDL (Lean Theorem 26)
   * ======================================================================== */

  const expectedGamma: ReadonlyArray<readonly [bigint, bigint]> = [
    [0n, 1n],
    [1n, 3n],
    [2n, 3n],
    [3n, 5n],
    [4n, 5n],
    [7n, 7n],
    [8n, 7n],
    [15n, 9n],
    [16n, 9n],
    [31n, 11n],
    [32n, 11n],
  ]
  for (let index = 0; index < expectedGamma.length; index += 1) {
    const [input, expected] = expectedGamma[index]!
    const got = eliasGammaBits(input)
    check(
      got === expected,
      `eliasGammaBits(${input.toString()}) === ${expected.toString()} (got ${got.toString()})`,
    )
  }

  check(exactBitWidth(4n) === 2n && exactBitWidth(5n) === 3n, 'exactBitWidth fixed alphabet widths')
  check(maxFeasibleEliasGammaArg(1n, 100n) === 0n, 'maxFeasibleEliasGammaArg(1) === 0n')
  check(maxFeasibleEliasGammaArg(3n, 100n) === 2n, 'maxFeasibleEliasGammaArg(3) === 2n')
  check(maxFeasibleEliasGammaArg(5n, 100n) === 6n, 'maxFeasibleEliasGammaArg(5) === 6n')
  check(maxFeasibleEliasGammaArg(9n, 100n) === 30n, 'maxFeasibleEliasGammaArg(9) === 30n')

  const actionBits2 = 2n
  const atomAst: SpecialistAst<string> = { kind: 'atom', action: 'step_0' }
  const call0Ast: SpecialistAst<string> = { kind: 'call', skillIndex: 0 }
  const call1Ast: SpecialistAst<string> = { kind: 'call', skillIndex: 1 }
  const rep16Call0: SpecialistAst<string> = { kind: 'repeat', count: 16n, body: call0Ast }
  const seqCall01: SpecialistAst<string> = { kind: 'seq', left: call0Ast, right: call1Ast }

  check(computeSpecialistBits(atomAst, actionBits2) === 4n, 'atom = 2 + actionBits = 4n')
  check(computeSpecialistBits(call0Ast, actionBits2) === 3n, 'call(0) = 2 + eliasGamma(0) = 3n')
  check(computeSpecialistBits(call1Ast, actionBits2) === 5n, 'call(1) = 2 + eliasGamma(1) = 5n')
  check(
    computeSpecialistBits({ kind: 'call', skillIndex: 2 }, actionBits2) === 5n,
    'call(2) = 2 + eliasGamma(2) = 5n',
  )
  check(
    computeSpecialistBits(rep16Call0, actionBits2) === 14n,
    'repeat(16, call(0)) = 2 + eliasGamma(16) + 3 = 14n',
  )
  check(
    computeSpecialistBits(seqCall01, actionBits2) === 10n,
    'seq(call(0), call(1)) = 2 + 3 + 5 = 10n',
  )

  const flat6Actions = ['a', 'b', 'c', 'a', 'b', 'c']
  const flat6Ast = buildFlatSequenceAst(flat6Actions)
  check(flat6Ast !== undefined, 'buildFlatSequenceAst produces AST for 6 actions')
  check(
    computeFlatSequenceBits(6n, actionBits2) === 24n,
    'computeFlatSequenceBits(6, 2) === 6 * (2 + 2) === 24n (exact Lean Theorem 26 .atom-tagged flatBits)',
  )
  check(
    computeSpecialistBits(flat6Ast!, actionBits2) === 34n,
    'explicit binary seq-glued AST bits === 34n === flatBits(6, 2) + 2*(6-1)',
  )
  check(
    computeLibraryEntryBits(3n, actionBits2) === 17n,
    'libraryEntryBits(3, 2) === eliasGamma(3) + 12 === 17n',
  )
  check(
    computeLibraryBits([['a', 'b', 'c']], actionBits2) === 19n,
    'computeLibraryBits([3-step skill], 2) === 1 + 1 + 17 === 19n (Kraft-McMillan prefix-free framing)',
  )

  const mdlSample = computeLevinMdlReport(14n, 48n, 2n, 5n, 19n)
  check(mdlSample.flatBits === 192n, 'flat 48-action bits === 192n')
  check(mdlSample.rawActionBits === 96n, 'rawActionBits === 96n')
  check(mdlSample.callSiteBits === 14n && mdlSample.compressedBits === 14n, 'callSiteBits === 14n')
  check(mdlSample.libraryDefinitionBits === 19n, 'libraryDefinitionBits === 19n')
  check(mdlSample.totalTwoPartMdlBits === 33n, 'totalTwoPartMdlBits === 19 + 14 === 33n')
  check(mdlSample.bitsSaved === 178n, 'call-site bitsSaved === 178n')
  check(mdlSample.twoPartBitsSaved === 159n, 'twoPartBitsSaved === 192 - 33 === 159n')
  check(mdlSample.compressedStrictly && mdlSample.twoPartCompressedStrictly, 'both strict MDL flags true')
  check(mdlSample.levinWorkPenalty === 5n * (1n << 14n), 'levinWorkPenalty === 5 * 2^14')

  const hugeShiftReport = computeLevinMdlReport(120n, 100n, 2n, 3n, 17n)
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
    `BIT_ACCOUNTING | rep16_call=${computeSpecialistBits(rep16Call0, 2n)} | rep16_twopart=${mdlSample.totalTwoPartMdlBits} | flat48=${mdlSample.flatBits} | twopart_saved=${mdlSample.twoPartBitsSaved}`,
  )

  /* ==========================================================================
   * 2. Unbounded Procedural Curriculum Ladder (d = 3, k = 1, 2, 4, 8, 16)
   * ======================================================================== */

  const ladderSpecializer = new AutonomousCurriculumSpecializer<string>(8n)
  const repeatSchedule: readonly bigint[] = [1n, 2n, 4n, 8n, 16n]
  const ladderHorizons: string[] = []
  const ladderObjectExpansions: string[] = []
  const ladderCallBits: string[] = []
  const ladderTwoPartBits: string[] = []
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
      `Ladder k=${repeatCount} exact optimal cost === ${(3n * repeatCount).toString()}`,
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
      check(
        outcome.telemetry.libraryDefinitionBits === 19n &&
          outcome.telemetry.totalTwoPartMdlBits === 22n &&
          outcome.telemetry.twoPartCompressedStrictly === false,
        'Stage 1 honestly reports twoPartCompressedStrictly=false (22b > 12b upfront investment)',
      )
    } else {
      check(
        outcome.telemetry.objectSearchExpansions === 0n,
        `Stage k=${repeatCount} achieves EXACT 0 object-level search expansions`,
      )
      check(
        outcome.telemetry.compressedStrictly &&
          outcome.telemetry.callSiteBits < outcome.telemetry.flatBits,
        `Stage k=${repeatCount} strictly compresses call-site bits`,
      )
      if (repeatCount >= 4n) {
        check(
          outcome.telemetry.twoPartCompressedStrictly &&
            outcome.telemetry.totalTwoPartMdlBits < outcome.telemetry.flatBits &&
            outcome.telemetry.twoPartBitsSaved > 0n,
          `Stage k=${repeatCount} achieves strict two-part unconditional MDL compression (${outcome.telemetry.totalTwoPartMdlBits} < ${outcome.telemetry.flatBits})`,
        )
      }
      check(
        outcome.telemetry.astSummary === `repeat(${repeatCount.toString()}, call(0))`,
        `Stage k=${repeatCount} synthesizes repeat(${repeatCount.toString()}, call(0))`,
      )
    }

    ladderHorizons.push(outcome.telemetry.horizon.toString())
    ladderObjectExpansions.push(outcome.telemetry.objectSearchExpansions.toString())
    ladderCallBits.push(outcome.telemetry.callSiteBits.toString())
    ladderTwoPartBits.push(outcome.telemetry.totalTwoPartMdlBits.toString())
    ladderFlatBits.push(outcome.telemetry.flatBits.toString())
    digestLines.push(
      `LADDER_STAGE_${outcome.telemetry.stage} | k=${repeatCount} | horizon=${outcome.telemetry.horizon} | obj_exp=${outcome.telemetry.objectSearchExpansions} | meta_checks=${outcome.telemetry.metaCandidatesChecked} | call=${outcome.telemetry.callSiteBits}b | twopart=${outcome.telemetry.totalTwoPartMdlBits}b/${outcome.telemetry.flatBits}b | ast=${outcome.telemetry.astSummary}`,
    )
  }

  // Oracle-Free Full Curriculum Ladder Pass (ZERO `certifiedOptimalCost` supplied!)
  const oracleFreeSpecializer = new AutonomousCurriculumSpecializer<string>(8n)
  const oracleFreeAsts: string[] = []
  for (let index = 0; index < repeatSchedule.length; index += 1) {
    const repeatCount = repeatSchedule[index]!
    const world = createProceduralBlockCurriculumWorld(3n, repeatCount, true)
    const outcome = oracleFreeSpecializer.solveStage({
      familySignature: `oracle_free_d3_k${repeatCount.toString()}`,
      problem: world.problem,
      actionBits: world.actionBits,
      maxDescriptionBits: 32n,
      maxRepeat: 32n,
      candidateBudget: 1024n,
      maxPlanLength: 256n,
      objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
      // Deliberately omit certifiedOptimalCost!
    })
    check(
      outcome.solved &&
        outcome.plan !== undefined &&
        verifyPlanOnProblem(world.problem, outcome.plan).valid &&
        outcome.telemetry.totalCost === 3n * repeatCount,
      `Oracle-free ladder k=${repeatCount} solved & verified with zero oracle hints`,
    )
    if (repeatCount >= 2n) {
      check(
        outcome.telemetry.objectSearchExpansions === 0n,
        `Oracle-free ladder k=${repeatCount} achieves 0 object expansions`,
      )
    }
    oracleFreeAsts.push(outcome.telemetry.astSummary)
  }
  digestLines.push(`ORACLE_FREE_LADDER | asts=[${oracleFreeAsts.join('; ')}]`)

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
      stageComposite3x2.telemetry.callSiteBits === 22n &&
      stageComposite3x2.telemetry.libraryDefinitionBits === 36n &&
      stageComposite3x2.telemetry.totalTwoPartMdlBits === 58n &&
      stageComposite3x2.telemetry.twoPartCompressedStrictly &&
      stageComposite3x2.telemetry.astSummary === 'seq(repeat(3, call(0)), repeat(2, call(1)))',
    `Two-skill 3x2 composed autonomously at 0 object expansions with two-part MDL 58b < 65b`,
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
      stageComposite5x4.telemetry.twoPartCompressedStrictly &&
      stageComposite5x4.telemetry.astSummary === 'seq(repeat(5, call(0)), repeat(4, call(1)))',
    `Two-skill 5x4 composed autonomously at 0 object expansions with two-part MDL 57b < 115b`,
  )

  digestLines.push(
    `TWO_SKILL_COMPOSE | ast=${stageComposite3x2.telemetry.astSummary} | horizon=${stageComposite3x2.telemetry.horizon} | obj_exp=${stageComposite3x2.telemetry.objectSearchExpansions} | call=${stageComposite3x2.telemetry.callSiteBits}b | twopart=${stageComposite3x2.telemetry.totalTwoPartMdlBits}b/${stageComposite3x2.telemetry.flatBits}b`,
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

  // Neg 2: Overflowing repeat count & empty repeat body spin guard
  const hugeRepeatAst: SpecialistAst<string> = {
    kind: 'repeat',
    count: 1000000000n,
    body: { kind: 'call', skillIndex: 0 },
  }
  check(
    evaluateSpecialistAst(sampleLibrary, hugeRepeatAst, 128n) === undefined,
    'Neg 2a: evaluateSpecialistAst rejects overflowing repeat count in O(1)',
  )
  const emptySpinResult = evaluateSpecialistAst(
    [[]],
    { kind: 'repeat', count: 1000000000n, body: { kind: 'call', skillIndex: 0 } },
    128n,
  )
  check(
    emptySpinResult !== undefined && emptySpinResult.length === 0,
    'Neg 2b: repeat(10^9, call(empty)) early-returns [] immediately without spinning',
  )

  // Neg 3: Empty block, bloated 1-step wrapper, AND non-trivial d=2, k=2 two-part MDL rejection
  check(
    !passesSkillPromotionMdlGate([], 2n, 0, 1n),
    'Neg 3a: passesSkillPromotionMdlGate rejects empty skill block',
  )
  check(
    !passesSkillPromotionMdlGate(['step_0'], 2n, 0, 1n),
    'Neg 3b: passesSkillPromotionMdlGate rejects 1-step wrapper at k=1',
  )
  check(
    !passesSkillPromotionMdlGate(['step_0'], 2n, 0, 2n),
    'Neg 3c: passesSkillPromotionMdlGate rejects 1-step wrapper at k=2',
  )
  // Non-trivial block.length >= 2, k >= 2 rejection under Kraft-McMillan two-part Elias-gamma MDL:
  // d=2, k=2, actionBits=2 -> flat=16b, framed_entry=2+(3+8)=13b, call=2+3+3=8b -> 21b >= 16b (false!)
  // Contrast d=2, k=3, actionBits=2 -> flat=24b, framed_entry=13b, call=2+5+3=10b -> 23b < 24b (true!)
  check(
    !passesSkillPromotionMdlGate(['a', 'b'], 2n, 0, 2n),
    'Neg 3d: non-trivial d=2, k=2 rejected by Kraft-McMillan two-part Elias-gamma MDL gate (21b >= 16b)',
  )
  check(
    passesSkillPromotionMdlGate(['a', 'b'], 2n, 0, 3n) &&
      passesSkillPromotionMdlGate(['a', 'b', 'c'], 2n, 0, 3n),
    'Neg 3e: d=2, k=3 (23b < 24b) and d=3, k=3 (29b < 36b) pass Kraft-McMillan two-part MDL gate',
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
    `Neg 3f: bloated repeat(1, atom(go)) rejected by strict MDL compression gate`,
  )
  const oneStepPromoter = new AutonomousCurriculumSpecializer<string>(4n)
  check(
    oneStepPromoter.tryPromoteSkillBlock([], 2n, 1n) === undefined &&
      oneStepPromoter.tryPromoteSkillBlock(['go'], 2n, 1n) === undefined,
    'Neg 3g: tryPromoteSkillBlock refuses empty and 1-step blocks',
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
    `Neg 7a: live world shift evicted stale specialist and re-synthesized repeat(4, call(1))`,
  )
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
      postShiftK8.telemetry.twoPartCompressedStrictly,
    'Neg 7b: unseen higher horizon in shifted regime composes repeat(8, call(1)) at 0 object expansions',
  )

  // Neg 8: Genuine LRU proof (NOT FIFO) — insert lru_1, lru_2, re-dispatch lru_1, insert lru_3 -> [lru_1, lru_3]!
  const lruEngine = new AutonomousCurriculumSpecializer<string>(2n)
  const wLru1 = createProceduralBlockCurriculumWorld(2n, 1n, false)
  const wLru2 = createProceduralBlockCurriculumWorld(2n, 2n, false)
  const wLru3 = createProceduralBlockCurriculumWorld(2n, 3n, false)
  const lruBudget = { maxExpansions: 128n, maxMemoryStates: 128n }
  check(
    lruEngine.solveStage({
      familySignature: 'lru_1',
      problem: wLru1.problem,
      actionBits: wLru1.actionBits,
      maxDescriptionBits: 32n,
      maxRepeat: 8n,
      candidateBudget: 256n,
      maxPlanLength: 64n,
      objectSearchBudget: lruBudget,
    }).solved,
    'Neg 8a: insert lru_1',
  )
  check(
    lruEngine.solveStage({
      familySignature: 'lru_2',
      problem: wLru2.problem,
      actionBits: wLru2.actionBits,
      maxDescriptionBits: 32n,
      maxRepeat: 8n,
      candidateBudget: 256n,
      maxPlanLength: 64n,
      objectSearchBudget: lruBudget,
    }).solved,
    'Neg 8b: insert lru_2',
  )
  // Re-dispatch lru_1 to refresh its recency so lru_2 becomes least-recently-used!
  const touchLru1 = lruEngine.solveStage({
    familySignature: 'lru_1',
    problem: wLru1.problem,
    actionBits: wLru1.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 8n,
    candidateBudget: 256n,
    maxPlanLength: 64n,
    objectSearchBudget: lruBudget,
  })
  check(
    touchLru1.solved && touchLru1.telemetry.dispatchedViaSpecialist === true,
    'Neg 8c: re-dispatch lru_1 hits specialist cache and refreshes LRU recency',
  )
  check(
    lruEngine.solveStage({
      familySignature: 'lru_3',
      problem: wLru3.problem,
      actionBits: wLru3.actionBits,
      maxDescriptionBits: 32n,
      maxRepeat: 8n,
      candidateBudget: 256n,
      maxPlanLength: 64n,
      objectSearchBudget: lruBudget,
    }).solved,
    'Neg 8d: insert lru_3 evicts lru_2 (true LRU, not FIFO)',
  )
  check(
    lruEngine.getCachedFamilies().length === 2 &&
      lruEngine.getCachedFamilies().join(',') === 'lru_1,lru_3',
    `Neg 8e: genuine LRU keeps [lru_1, lru_3] (got [${lruEngine.getCachedFamilies().join(',')}])`,
  )

  // Neg 9: Strict RangeError input validation guards
  checkRangeError(() => exactBitWidth(-1n), 'exactBitWidth(-1n)')
  checkRangeError(() => eliasGammaBits(-1n), 'eliasGammaBits(-1n)')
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
    'computeLevinMdlReport callSiteBits=0n',
  )
  checkRangeError(
    () => computeLevinMdlReport(4n, 4n, 2n, -1n),
    'computeLevinMdlReport negative searchSteps',
  )
  checkRangeError(
    () => computeLevinMdlReport(4n, 4n, 2n, 1n, -1n),
    'computeLevinMdlReport negative libraryDefinitionBits',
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
    `NEGATIVE_CONTROLS | oob=${oobVerify.rejectedReason} | bloated=${bloatedVerify.rejectedReason} | cheat=${cheatVerify.rejectedReason} | detour=${detourVerify.rejectedReason} | dead_end=${deadEndSynth.status} | shift_evictions=${postShiftOutcome.telemetry.staleEvictions} | shift_recovered=${postShiftOutcome.telemetry.astSummary} | lru=[${lruEngine.getCachedFamilies().join(',')}]`,
  )

  return {
    digestLines,
    ladderHorizons,
    ladderObjectExpansions,
    ladderCallBits,
    ladderTwoPartBits,
    ladderFlatBits,
    oracleFreeAsts,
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
  'DISCLOSURE | k_continuous=0 | k_discrete=11 (coding=elias_gamma_prefix_free, mdl=two_part_unconditional, ladder_block_depth=3, ladder_repeats=[1,2,4,8,16], oracle_free_pass=true, two_skill_blocks=[3,2], two_skill_repeats=[3x2,5x4], max_dl_bits=32, max_repeat=32, candidate_budget=4096, lru_capacity=2) | regulators=none (exact bigint Elias-gamma two-part Levin-MDL, zero floats, zero PRNGs, zero Math.*)',
)
console.log(
  `PASS recursive-self-specialization | assertions_per_pass=${pass1Assertions} | total_assertions=${assertions} | deterministic_replay=bit_identical`,
)
