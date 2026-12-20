/**
 * Live Scaling Benchmark Demo: Recursive Self-Specialization Scaling Lab (Link Theory)
 *
 * Pure-discrete demonstration of genuine bottom-up compositional specialist synthesis:
 * 1. Unbounded procedural block curriculum ladder (`d = 3`, `k = 1, 2, 4, 8, 16, 32`) showing
 *    constant `0` object-level graph search expansions after Stage 1 promotion and unbounded
 *    Levin-MDL bit savings (`flatBits = O(d*k)` vs `compressedBits = O(log k)`).
 * 2. Two-skill autonomous composition (`seq(repeat(3, call(0)), repeat(2, call(1)))` and
 *    `seq(repeat(5, call(0)), repeat(4, call(1)))`) without hand-supplied candidate lists.
 * 3. Live world-shift resilience: cached specialist fails live verification -> automatic
 *    stale eviction -> periodic block re-synthesis -> zero-expansion generalization in the
 *    shifted regime.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import {
  AutonomousCurriculumSpecializer,
  createProceduralBlockCurriculumWorld,
  createTwoSkillCompositeCurriculumWorld,
} from '../code/base/recursive-self-specialization'

function padRight(text: string, width: number): string {
  return text.length >= width ? text : text + ' '.repeat(width - text.length)
}

function padLeft(text: string, width: number): string {
  return text.length >= width ? text : ' '.repeat(width - text.length) + text
}

console.log('============================================================================================================')
console.log('LINK THEORY: RECURSIVE SELF-SPECIALIZATION SCALING LAB (PURE DISCRETE LEVIN-MDL)')
console.log('============================================================================================================')

console.log('\n[1] Unbounded Procedural Block Curriculum Ladder (blockDepth = 3, with irreversible traps)')
const header = [
  padLeft('Stage', 5),
  padLeft('Horizon', 7),
  padLeft('Obj Exp', 7),
  padLeft('Meta Chk', 8),
  padLeft('Flat DL', 7),
  padLeft('Comp DL', 7),
  padLeft('Saved', 6),
  padLeft('Cost', 5),
  padRight('Synthesized AST', 28),
].join(' | ')
console.log(header)
console.log('-'.repeat(header.length))

const ladder = new AutonomousCurriculumSpecializer<string>(8n)
const repeatCounts: readonly bigint[] = [1n, 2n, 4n, 8n, 16n, 32n]

for (let index = 0; index < repeatCounts.length; index += 1) {
  const repeatCount = repeatCounts[index]!
  const world = createProceduralBlockCurriculumWorld(3n, repeatCount, true)
  const outcome = ladder.solveStage({
    familySignature: `block_d3_k${repeatCount.toString()}`,
    problem: world.problem,
    actionBits: world.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 32n,
    candidateBudget: 2048n,
    maxPlanLength: 512n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: world.expectedOptimalCost,
  })
  const t = outcome.telemetry
  if (!outcome.solved) {
    throw new Error(`Ladder stage k=${repeatCount.toString()} failed to solve`)
  }
  console.log(
    [
      padLeft(t.stage.toString(), 5),
      padLeft(t.horizon.toString(), 7),
      padLeft(t.objectSearchExpansions.toString(), 7),
      padLeft(t.metaCandidatesChecked.toString(), 8),
      padLeft(`${t.flatBits.toString()}b`, 7),
      padLeft(`${t.compressedBits.toString()}b`, 7),
      padLeft(`+${t.bitsSaved.toString()}b`, 6),
      padLeft(t.totalCost.toString(), 5),
      padRight(t.astSummary, 28),
    ].join(' | '),
  )
}

console.log('\n[2] Two-Skill Autonomous Composition (blockA = 3, blockB = 2, zero hand-supplied candidates)')
const composer = new AutonomousCurriculumSpecializer<string>(8n)
const twoSkillStages: ReadonlyArray<{
  readonly label: string
  readonly repeatA: bigint
  readonly repeatB: bigint
}> = [
  { label: 'skill_a_base', repeatA: 1n, repeatB: 0n },
  { label: 'skill_b_base', repeatA: 0n, repeatB: 1n },
  { label: 'compose_3x2', repeatA: 3n, repeatB: 2n },
  { label: 'compose_5x4', repeatA: 5n, repeatB: 4n },
]

for (let index = 0; index < twoSkillStages.length; index += 1) {
  const item = twoSkillStages[index]!
  const world = createTwoSkillCompositeCurriculumWorld(3n, 2n, item.repeatA, item.repeatB)
  const outcome = composer.solveStage({
    familySignature: item.label,
    problem: world.problem,
    actionBits: world.actionBits,
    maxDescriptionBits: 32n,
    maxRepeat: 8n,
    candidateBudget: 4096n,
    maxPlanLength: 256n,
    objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
    certifiedOptimalCost: world.expectedOptimalCost,
  })
  const t = outcome.telemetry
  if (!outcome.solved) {
    throw new Error(`Two-skill stage ${item.label} failed to solve`)
  }
  console.log(
    `  ${padRight(item.label, 14)} | horizon=${padLeft(t.horizon.toString(), 2)} | obj_exp=${padLeft(t.objectSearchExpansions.toString(), 2)} | meta_chk=${padLeft(t.metaCandidatesChecked.toString(), 4)} | dl=${padLeft(t.compressedBits.toString(), 2)}b/${padLeft(t.flatBits.toString(), 3)}b | saved=+${padLeft(t.bitsSaved.toString(), 3)}b | ast=${t.astSummary}`,
  )
}

console.log('\n[3] Live Regime Shift -> Automatic Stale-Specialist Eviction & Re-Synthesis')
const preShiftCached = ladder.solveStage({
  familySignature: 'block_d3_k4',
  problem: createProceduralBlockCurriculumWorld(3n, 4n, true, 'step').problem,
  actionBits: 2n,
  maxDescriptionBits: 32n,
  maxRepeat: 32n,
  candidateBudget: 2048n,
  maxPlanLength: 256n,
  objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
  certifiedOptimalCost: 12n,
})
const shiftedK4 = createProceduralBlockCurriculumWorld(3n, 4n, true, 'alt_step')
const postShift = ladder.solveStage({
  familySignature: 'block_d3_k4',
  problem: shiftedK4.problem,
  actionBits: shiftedK4.actionBits,
  maxDescriptionBits: 32n,
  maxRepeat: 32n,
  candidateBudget: 2048n,
  maxPlanLength: 256n,
  objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
  certifiedOptimalCost: shiftedK4.expectedOptimalCost,
})
const shiftedK16 = createProceduralBlockCurriculumWorld(3n, 16n, true, 'alt_step')
const postShiftScale = ladder.solveStage({
  familySignature: 'block_d3_k16_shifted',
  problem: shiftedK16.problem,
  actionBits: shiftedK16.actionBits,
  maxDescriptionBits: 32n,
  maxRepeat: 32n,
  candidateBudget: 2048n,
  maxPlanLength: 256n,
  objectSearchBudget: { maxExpansions: 512n, maxMemoryStates: 512n },
  certifiedOptimalCost: shiftedK16.expectedOptimalCost,
})

console.log(
  `  Pre-shift cache hit      | dispatched=${preShiftCached.telemetry.dispatchedViaSpecialist} | obj_exp=${preShiftCached.telemetry.objectSearchExpansions} | meta_chk=${preShiftCached.telemetry.metaCandidatesChecked} | ast=${preShiftCached.telemetry.astSummary}`,
)
console.log(
  `  Live regime shift (k=4)  | stale_evicted=${postShift.telemetry.staleEvictedThisStage} | total_evictions=${postShift.telemetry.staleEvictions} | promoted=${postShift.telemetry.newlyPromotedSkillName} | ast=${postShift.telemetry.astSummary} | cost=${postShift.telemetry.totalCost}`,
)
console.log(
  `  Post-shift scale (k=16)  | obj_exp=${postShiftScale.telemetry.objectSearchExpansions} | dl=${postShiftScale.telemetry.compressedBits}b/${postShiftScale.telemetry.flatBits}b | saved=+${postShiftScale.telemetry.bitsSaved}b | ast=${postShiftScale.telemetry.astSummary}`,
)
console.log('============================================================================================================')
