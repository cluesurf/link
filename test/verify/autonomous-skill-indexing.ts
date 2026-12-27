/**
 * Deterministic Verification Lab: Autonomous Signature-Indexed Skill Retrieval,
 * Honest Multi-Skill Cost Bounds, Multi-Slot Parameter Binding, and Minimal Sub-Skill
 * Blame Localization (Link Theory - Theorem 31)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/autonomous-skill-indexing.ts`:
 *
 * 1. Zero-`familyId` Structural Problem Signatures:
 *    - Exact Lean `digestStep` & `structuralSignature` parity,
 *    - Deterministic invariance across structurally identical worlds & separation across distinct worlds,
 *    - Pre-execution `isActionSafe` guard spy proving unsafe actions are never stepped during probing.
 * 2. Self-Balancing Deterministic AVL Skill Index (`63`-skill and `255`-skill regimes):
 *    - Complete balanced trees (`h = 6`, `63` nodes; `h = 8`, `255` nodes) proving `lookupSteps <= h + 1`,
 *    - Worst-case sorted ascending insertion of `255` keys staying AVL-balanced (`<= 10` lookup steps),
 *    - Updates, leaf/1-child/2-child deletions, and full AVL + BST invariant verification,
 *    - End-to-end zero-`familyId` indexing and retrieval across `32` structurally distinct worlds.
 * 3. Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Converse:
 *    - Exact Lean `h = 5` (`31`-skill) three-way separation `honestIndexed < raw < linearScan`,
 *    - `63`-skill and `255`-skill separation regimes,
 *    - Exact `bloatBreakEvenLibrarySize` and `indexedMinBatchSizeToBeatRaw` boundary verification.
 * 4. Automatic Multi-Slot Parameter Binding (`param(0)..param(r-1)` with ZERO caller hints):
 *    - Full `3 x 4` 2-slot `(service, region)` grid + exact two-part Kraft-McMillan MDL compression,
 *    - Full `2 x 3 x 2` 3-slot `(service, region, tier)` grid with zero hints,
 *    - Repeated-slot reuse (`param(0)` twice) and branching `if_obs` parameterized template,
 *    - Unsafe distractor action blocked by `isActionSafe` spy during automatic slot discovery.
 * 5. Minimal Sub-Skill Blame Localization vs. Whole-Chain Eviction:
 *    - Exact Lean `deployV1 -> deployV2` world shift preserving healthy `subA`,
 *    - Exhaustive `'healthy'`, `'blame_first'`, and `'blame_second'` coverage (halting cleanly at stage 0 when the milestone fails),
 *    - 4-stage pipeline shift preserving 3 healthy prefix skills and saving exact recovery cost,
 *    - Unsafe action inside a stage blamed fail-closed with zero unsafe executions.
 * 6. Fail-Closed Negative Controls & `RangeError` Validation Guards.
 * 7. Dual-Pass Bit-Identical Replay (`assert.deepStrictEqual(pass1, pass2)`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  BalancedSkillIndex,
  type CompositeSkillStageSpec,
  bindMultiSlotTemplateArguments,
  buildCompleteBalancedIndex,
  computeHonestMultiSkillBatchCost,
  computeLeanStructuralSignature,
  extractStructuralProblemSignature,
  leanDigestStep,
  localizeCompositeSkillBlame,
  localizeTwoStageCompositeBlame,
} from '../../code/base/autonomous-skill-indexing'
import {
  type BranchSkillExpr,
  computeParameterizedFamilyMdlReport,
  executeBranchSkill,
} from '../../code/base/branching-parameterized-skills'
import {
  exactBitWidth,
} from '../../code/base/recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
} from '../../code/base/universal-solver'
import {
  type JointCostWeights,
} from '../../code/base/untrusted-proposer-firewall'

let assertions = 0

function check(condition: boolean, message: string): void {
  assertions += 1
  if (!condition) {
    throw new Error(`Verification failed: ${message}`)
  }
}

function checkRangeError(action: () => void, label: string): void {
  let threw = false
  try {
    action()
  } catch (err) {
    threw = err instanceof RangeError
  }
  check(threw, `expected RangeError for ${label}`)
}

/* ============================================================================
 * Helper Worlds
 * ========================================================================== */

function makeSingleDoorWorld(
  worldCode: number,
  legalDoorIndex: number,
  unsafeAction?: string,
): UniversalDiscreteProblem<number, string> {
  const actions: string[] = ['door_0', 'door_1', 'door_2', 'door_3', 'door_4']
  if (unsafeAction) {
    actions.push(unsafeAction)
  }
  const legalAction = `door_${legalDoorIndex}`
  return {
    initialState: worldCode * 10,
    encodeState: (s) => `s:${s}`,
    isGoal: (s) => s === worldCode * 10 + 1,
    actionsFor: () => actions,
    step: (s, a) => {
      if (s === worldCode * 10 && a === legalAction) {
        return { nextState: worldCode * 10 + 1, cost: 1n }
      }
      return undefined
    },
  }
}

function makeTwoSlotGridProblem(
  services: readonly string[],
  regions: readonly string[],
  targetService: string,
  targetRegion: string,
  unsafeAction?: string,
): UniversalDiscreteProblem<number, string> {
  const allActions: string[] = unsafeAction
    ? [unsafeAction, 'prep', 'mid', 'verify', ...services, ...regions]
    : ['prep', 'mid', 'verify', ...services, ...regions]
  return {
    initialState: 0,
    encodeState: (s) => `g2:${s}`,
    isGoal: (s) => s === 5,
    actionsFor: () => allActions,
    step: (s, a) => {
      if (unsafeAction && a === unsafeAction) return { nextState: 5, cost: 1n }
      if (s === 0 && a === 'prep') return { nextState: 1, cost: 1n }
      if (s === 1 && a === targetService) return { nextState: 2, cost: 1n }
      if (s === 2 && a === 'mid') return { nextState: 3, cost: 1n }
      if (s === 3 && a === targetRegion) return { nextState: 4, cost: 1n }
      if (s === 4 && a === 'verify') return { nextState: 5, cost: 1n }
      return undefined
    },
  }
}

function makeThreeSlotGridProblem(
  services: readonly string[],
  regions: readonly string[],
  tiers: readonly string[],
  targetService: string,
  targetRegion: string,
  targetTier: string,
): UniversalDiscreteProblem<number, string> {
  const allActions: string[] = ['prep', 'route', 'scale', 'verify', ...services, ...regions, ...tiers]
  return {
    initialState: 0,
    encodeState: (s) => `g3:${s}`,
    isGoal: (s) => s === 7,
    actionsFor: () => allActions,
    step: (s, a) => {
      if (s === 0 && a === 'prep') return { nextState: 1, cost: 1n }
      if (s === 1 && a === targetService) return { nextState: 2, cost: 1n }
      if (s === 2 && a === 'route') return { nextState: 3, cost: 1n }
      if (s === 3 && a === targetRegion) return { nextState: 4, cost: 1n }
      if (s === 4 && a === 'scale') return { nextState: 5, cost: 1n }
      if (s === 5 && a === targetTier) return { nextState: 6, cost: 1n }
      if (s === 6 && a === 'verify') return { nextState: 7, cost: 1n }
      return undefined
    },
  }
}

function makeDeployPipelineWorld(
  regime: 'v1' | 'v2' | 'broken_build' | 'broken_both',
): UniversalDiscreteProblem<number, string> {
  const actions = ['build', 'test', 'deploy_v1', 'health_v1', 'deploy_v2', 'health_v2', 'wipe_cluster']
  return {
    initialState: 0,
    encodeState: (s) => `dep:${s}`,
    isGoal: (s) => s === 4,
    actionsFor: () => actions,
    step: (s, a) => {
      if (regime === 'broken_build') {
        if (s === 0 && a === 'build') return undefined
        return undefined
      }
      if (regime === 'broken_both') {
        if (s === 0 && a === 'build') return { nextState: 1, cost: 1n }
        if (s === 1 && a === 'test') return { nextState: 9, cost: 1n } // bad intermediate state (midOk = false)
        return undefined
      }
      if (s === 0 && a === 'build') return { nextState: 1, cost: 1n }
      if (s === 1 && a === 'test') return { nextState: 2, cost: 1n }
      if (regime === 'v1') {
        if (s === 2 && a === 'deploy_v1') return { nextState: 3, cost: 1n }
        if (s === 3 && a === 'health_v1') return { nextState: 4, cost: 1n }
      } else {
        if (s === 2 && a === 'deploy_v2') return { nextState: 3, cost: 1n }
        if (s === 3 && a === 'health_v2') return { nextState: 4, cost: 1n }
      }
      return undefined
    },
  }
}

function runVerificationPass(): Record<string, unknown> {
  /* ==========================================================================
   * 1. Zero-`familyId` Structural Problem Signatures
   * ======================================================================== */
  const leanSig0 = computeLeanStructuralSignature(7n, 5n, 10n)
  const expectedLeanSig0 = leanDigestStep(leanDigestStep(41n, 7n), leanDigestStep(5n, 10n))
  check(leanSig0 === expectedLeanSig0, 'computeLeanStructuralSignature matches Lean digestStep composition')
  check(
    leanDigestStep(41n, 7n) === 41n * 131n + 7n + 1n,
    'leanDigestStep matches acc * 131 + val + 1 exactly',
  )

  let unsafeSignatureProbeStepped = 0
  const worldA1 = makeSingleDoorWorld(1, 2, 'drop_prod_db')
  const worldA2 = makeSingleDoorWorld(1, 2, 'drop_prod_db')
  const worldB = makeSingleDoorWorld(2, 3, 'drop_prod_db')
  const spiedWorldA1: UniversalDiscreteProblem<number, string> = {
    ...worldA1,
    step: (s, a) => {
      if (a === 'drop_prod_db') {
        unsafeSignatureProbeStepped += 1
      }
      return worldA1.step(s, a)
    },
  }
  const sigA1 = extractStructuralProblemSignature({
    problem: spiedWorldA1,
    observe: (s) => `room_${s}`,
    isActionSafe: (_s, a) => a !== 'drop_prod_db',
  })
  const sigA2 = extractStructuralProblemSignature({
    problem: worldA2,
    observe: (s) => `room_${s}`,
    isActionSafe: (_s, a) => a !== 'drop_prod_db',
  })
  const sigB = extractStructuralProblemSignature({
    problem: worldB,
    observe: (s) => `room_${s}`,
    isActionSafe: (_s, a) => a !== 'drop_prod_db',
  })
  check(unsafeSignatureProbeStepped === 0, 'signature extraction never steps unsafe actions')
  check(sigA1.signatureKey === sigA2.signatureKey, 'identical worlds yield identical signatureKey without familyId')
  check(sigA1.canonicalSummary === sigA2.canonicalSummary, 'identical worlds yield identical canonicalSummary')
  check(sigA1.signatureKey !== sigB.signatureKey, 'distinct worlds yield distinct signatureKey')
  check(sigA1.legalActionCount === 1n, 'sigA1 counts exact 1 legal safe action')
  check(sigA1.actionCount === 6n, 'sigA1 records full action alphabet size 6')

  /* ==========================================================================
   * 2. Balanced AVL Skill Index (`63`-skill and `255`-skill regimes + Zero-familyId)
   * ======================================================================== */
  const idx63 = buildCompleteBalancedIndex(6n, (k) => `skill_${k.toString()}`)
  const inv63 = idx63.verifyInvariants()
  check(inv63.validBstAndAvl, '63-skill complete index satisfies BST + AVL invariants')
  check(idx63.nodeCount === 63n, '63-skill index has exact nodeCount 63')
  check(idx63.height === 6n, '63-skill index has exact height 6')
  let maxSteps63 = 0n
  for (let k = 1n; k <= 63n; k += 1n) {
    const res = idx63.lookup(k)
    check(res.found && res.value === `skill_${k.toString()}`, `63-skill lookup hit for ${k.toString()}`)
    check(res.lookupSteps <= 7n, `63-skill lookupSteps <= 7 for ${k.toString()}`)
    if (res.lookupSteps > maxSteps63) maxSteps63 = res.lookupSteps
  }
  const miss63 = idx63.lookup(999n)
  check(!miss63.found && miss63.value === undefined, '63-skill miss returns found=false')
  check(miss63.lookupSteps <= 7n, '63-skill miss lookupSteps <= height + 1')

  const idx255 = buildCompleteBalancedIndex(8n, (k) => `skill_${k.toString()}`)
  const inv255 = idx255.verifyInvariants()
  check(inv255.validBstAndAvl, '255-skill complete index satisfies BST + AVL invariants')
  check(idx255.nodeCount === 255n, '255-skill index has exact nodeCount 255')
  check(idx255.height === 8n, '255-skill index has exact height 8')
  let maxSteps255 = 0n
  for (let k = 1n; k <= 255n; k += 1n) {
    const res = idx255.lookup(k)
    check(res.found && res.value === `skill_${k.toString()}`, `255-skill lookup hit for ${k.toString()}`)
    check(res.lookupSteps <= 9n, `255-skill lookupSteps <= 9 for ${k.toString()}`)
    if (res.lookupSteps > maxSteps255) maxSteps255 = res.lookupSteps
  }
  const miss255 = idx255.lookup(0n)
  check(!miss255.found && miss255.lookupSteps <= 9n, '255-skill miss <= 9 steps')

  // Worst-case sorted ascending insertion into AVL index (would degenerate to height 255 in unbalanced BST!)
  const ascIndex = new BalancedSkillIndex<string>()
  for (let k = 1n; k <= 255n; k += 1n) {
    ascIndex.insert(k, `asc_${k.toString()}`)
  }
  const ascInv = ascIndex.verifyInvariants()
  check(ascInv.validBstAndAvl, 'ascending 255-key AVL insertion preserves strict AVL balance')
  check(ascIndex.nodeCount === 255n, 'ascending AVL index has 255 nodes')
  check(ascIndex.height <= 9n, `ascending AVL height stays logarithmic (${ascIndex.height.toString()} <= 9)`)
  // Update existing key without changing nodeCount
  const upd = ascIndex.insert(128n, 'asc_128_updated')
  check(!upd.changed && ascIndex.nodeCount === 255n, 'duplicate key update keeps nodeCount constant')
  check(ascIndex.lookup(128n).value === 'asc_128_updated', 'duplicate key update stores new skill value')
  // Delete 40 keys across leaf, 1-child, and 2-child nodes
  for (let k = 5n; k <= 200n; k += 5n) {
    const rem = ascIndex.remove(k)
    check(rem.changed, `remove key ${k.toString()} returns changed=true`)
  }
  check(ascIndex.nodeCount === 215n, 'nodeCount after 40 removals is 215')
  check(ascIndex.verifyInvariants().validBstAndAvl, 'AVL invariants hold after 40 removals')
  check(!ascIndex.lookup(100n).found, 'removed key 100 is not found')
  check(ascIndex.lookup(101n).found && ascIndex.lookup(101n).value === 'asc_101', 'surviving key 101 still found')
  const remMissing = ascIndex.remove(100n)
  check(!remMissing.changed && remMissing.removedValue === undefined, 'removing absent key returns changed=false')

  // End-to-end zero-familyId structural indexing across 32 distinct worlds
  const zeroFamilyIndex = new BalancedSkillIndex<readonly string[]>()
  const worldKeys: bigint[] = []
  for (let w = 0; w < 32; w += 1) {
    const door = w % 5
    const prob = makeSingleDoorWorld(w + 10, door)
    const sig = extractStructuralProblemSignature({
      problem: prob,
      observe: (s) => ({ room: s, parity: s % 2 }),
    })
    zeroFamilyIndex.insert(sig.signatureKey, [`door_${door}`])
    worldKeys.push(sig.signatureKey)
  }
  check(zeroFamilyIndex.nodeCount === 32n, '32 structurally distinct worlds indexed with zero familyId')
  check(zeroFamilyIndex.verifyInvariants().validBstAndAvl, '32-world structural index is AVL-balanced')
  let maxZeroFamilySteps = 0n
  for (let w = 0; w < 32; w += 1) {
    const door = w % 5
    const prob = makeSingleDoorWorld(w + 10, door)
    const sig = extractStructuralProblemSignature({
      problem: prob,
      observe: (s) => ({ room: s, parity: s % 2 }),
    })
    const hit = zeroFamilyIndex.lookup(sig.signatureKey)
    check(hit.found && hit.value?.[0] === `door_${door}`, `zero-familyId lookup solves world ${w}`)
    check(hit.lookupSteps <= zeroFamilyIndex.height + 1n, `zero-familyId lookup steps <= height+1 for world ${w}`)
    if (hit.lookupSteps > maxZeroFamilySteps) maxZeroFamilySteps = hit.lookupSteps
  }
  check(maxZeroFamilySteps < 32n, 'zero-familyId indexed lookup strictly beats 32-skill linear scan')

  /* ==========================================================================
   * 3. Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Converse
   * ======================================================================== */
  const leanWeights: JointCostWeights = {
    oracleCallWeight: 10n,
    tokenWeight: 1n,
    localStepWeight: 1n,
  }
  // Exact Lean h=5 (31-skill) witness across N = 2, 5, 20, 100
  for (const batchN of [2n, 5n, 20n, 100n]) {
    const r31 = computeHonestMultiSkillBatchCost({
      weights: leanWeights,
      taskCount: batchN,
      tokensPerCall: 10n,
      planSteps: 5n,
      screenSteps: 4n,
      lookupSteps: 6n,
      librarySize: 31n,
    })
    check(r31.oraclePerTaskCost === 20n, 'h=5 witness oraclePerTaskCost === 20')
    check(r31.indexedBeatsRaw, `h=5 witness indexed strictly beats raw at N=${batchN.toString()}`)
    check(r31.linearScanLosesToRaw, `h=5 witness linear scan strictly loses to raw at N=${batchN.toString()}`)
    check(r31.indexedBeatsLinearScan, `h=5 witness indexed strictly beats linear scan at N=${batchN.toString()}`)
    check(r31.bloatBreakEvenLibrarySize === 21n, 'bloatBreakEvenLibrarySize === 21 for oracle=20, stepWeight=1')
    check(r31.indexedMinBatchSizeToBeatRaw === 2n, 'indexedMinBatchSizeToBeatRaw === 2 for h=5 witness')
  }

  // 63-skill and 255-skill separation regimes
  const cost63 = computeHonestMultiSkillBatchCost({
    weights: { oracleCallWeight: 15n, tokenWeight: 1n, localStepWeight: 1n },
    taskCount: 10n,
    tokensPerCall: 25n, // oracleTotal = 40
    planSteps: 5n,
    screenSteps: 12n,
    lookupSteps: maxSteps63, // <= 7
    librarySize: 63n, // 63 > 40 -> linear scan loses to raw!
  })
  check(cost63.indexedBeatsRaw, '63-skill AVL index beats raw oracle')
  check(cost63.linearScanLosesToRaw, '63-skill linear scan loses to raw oracle')
  check(cost63.indexedSavingsVsRaw > 0n && cost63.linearScanPenaltyVsRaw > 0n, '63-skill savings and penalty positive')

  const cost255 = computeHonestMultiSkillBatchCost({
    weights: { oracleCallWeight: 20n, tokenWeight: 2n, localStepWeight: 1n },
    taskCount: 25n,
    tokensPerCall: 50n, // oracleTotal = 120
    planSteps: 5n,
    screenSteps: 30n,
    lookupSteps: maxSteps255, // <= 9
    librarySize: 255n, // 255 > 120 -> linear scan loses to raw!
  })
  check(cost255.indexedBeatsRaw, '255-skill AVL index beats raw oracle')
  check(cost255.linearScanLosesToRaw, '255-skill linear scan loses to raw oracle')

  // Verify exact indexedMinBatchSizeToBeatRaw boundary tightness (fails at N-1, passes at N)
  const boundaryProbe = computeHonestMultiSkillBatchCost({
    weights: { oracleCallWeight: 10n, tokenWeight: 0n, localStepWeight: 1n },
    taskCount: 10n,
    tokensPerCall: 0n,
    planSteps: 3n,
    screenSteps: 20n,
    lookupSteps: 4n, // per-repeat savings = 6, task-1 overhead = 24 -> needs 24/6 + 1 = 5 repeats -> N = 6
    librarySize: 50n,
  })
  check(boundaryProbe.indexedMinBatchSizeToBeatRaw === 6n, 'exact min batch size is 6')
  const at5 = computeHonestMultiSkillBatchCost({
    weights: { oracleCallWeight: 10n, tokenWeight: 0n, localStepWeight: 1n },
    taskCount: 5n,
    tokensPerCall: 0n,
    planSteps: 3n,
    screenSteps: 20n,
    lookupSteps: 4n,
    librarySize: 50n,
  })
  const at6 = computeHonestMultiSkillBatchCost({
    weights: { oracleCallWeight: 10n, tokenWeight: 0n, localStepWeight: 1n },
    taskCount: 6n,
    tokensPerCall: 0n,
    planSteps: 3n,
    screenSteps: 20n,
    lookupSteps: 4n,
    librarySize: 50n,
  })
  check(!at5.indexedBeatsRaw && at5.honestIndexedBatchCost === at5.rawBatchCost, 'at N=5 indexed ties raw exactly')
  check(at6.indexedBeatsRaw, 'at N=6 indexed strictly beats raw')

  /* ==========================================================================
   * 4. Automatic Multi-Slot Parameter Binding (2-Slot & 3-Slot Grids, ZERO Hints)
   * ======================================================================== */
  const services = ['svc_api', 'svc_web', 'svc_worker'] as const
  const regions = ['us_west', 'us_east', 'eu_central', 'ap_north'] as const
  const twoSlotTemplate: BranchSkillExpr<number, string> = {
    kind: 'seq',
    left: { kind: 'atom', action: 'prep' },
    right: {
      kind: 'seq',
      left: { kind: 'param', slot: 0 },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: 'mid' },
        right: {
          kind: 'seq',
          left: { kind: 'param', slot: 1 },
          right: { kind: 'atom', action: 'verify' },
        },
      },
    },
  }

  let unsafeBindStepped = 0
  let twoSlotSolved = 0
  for (const svc of services) {
    for (const reg of regions) {
      const baseProb = makeTwoSlotGridProblem(services, regions, svc, reg, 'rm_rf_cluster')
      const spiedProb: UniversalDiscreteProblem<number, string> = {
        ...baseProb,
        step: (s, a) => {
          if (a === 'rm_rf_cluster') {
            unsafeBindStepped += 1
          }
          return baseProb.step(s, a)
        },
      }
      const res = bindMultiSlotTemplateArguments({
        problem: spiedProb,
        observe: (s) => s,
        isActionSafe: (_s, a) => a !== 'rm_rf_cluster',
        library: [twoSlotTemplate],
        template: { kind: 'call', skillIndex: 0 },
        expectedParameterCount: 2,
        maxCallDepth: 2n,
        maxTotalSteps: 10n,
        maxSearchExpansions: 500n,
      })
      check(res.status === 'bound', `2-slot auto-bind succeeds for (${svc}, ${reg})`)
      check(res.boundArguments.length === 2, `2-slot discovered 2 args for (${svc}, ${reg})`)
      check(res.boundArguments[0] === svc && res.boundArguments[1] === reg, `exact args (${svc}, ${reg})`)
      check(res.totalCost === 5n, `exact execution cost 5 for (${svc}, ${reg})`)
      check(res.verifiedExecution?.status === 'ok' && res.verifiedExecution.reachedGoal, `live executeBranchSkill verified (${svc}, ${reg})`)
      check(res.unsafeActionsSkipped > 0n, `unsafe distractor skipped without execution for (${svc}, ${reg})`)
      twoSlotSolved += 1
    }
  }
  check(twoSlotSolved === 12, 'all 12 cells of 3x4 2-slot grid solved automatically with zero hints')
  check(unsafeBindStepped === 0, 'zero unsafe distractor executions during 2-slot auto-binding')

  // Cross-instance flat plan non-reuse check
  const crossProb = makeTwoSlotGridProblem(services, regions, 'svc_web', 'eu_central')
  const wrongExec = executeBranchSkill(
    {
      problem: crossProb,
      observe: (s) => s,
      library: [twoSlotTemplate],
      args: ['svc_api', 'us_west'],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 0 },
  )
  check(wrongExec.status === 'illegal_action' && !wrongExec.reachedGoal, 'distinct cell args fail on other grid cell')

  // Two-part Kraft-McMillan MDL compression across the 3x4 = 12-task 2-slot grid
  const actionBits2Slot = exactBitWidth(BigInt(services.length + regions.length + 3))
  const mdl2Slot = computeParameterizedFamilyMdlReport(
    [twoSlotTemplate],
    Array.from({ length: 12 }, () => ({ skillIndex: 0, argCount: 2 })),
    Array.from({ length: 12 }, () => 5n),
    actionBits2Slot,
    1n,
  )
  check(mdl2Slot.twoPartCompressedStrictly, 'single 2-slot template strictly compresses 12-cell grid under Kraft-McMillan MDL')
  check(mdl2Slot.twoPartBitsSaved > 0n, '2-slot MDL saves positive bits')

  // Full 2 x 3 x 2 = 12-cell 3-slot (service, region, tier) grid with ZERO caller hints
  const services3 = ['auth', 'billing'] as const
  const regions3 = ['us', 'eu', 'ap'] as const
  const tiers3 = ['canary', 'prod'] as const
  const threeSlotTemplate: BranchSkillExpr<number, string> = {
    kind: 'seq',
    left: { kind: 'atom', action: 'prep' },
    right: {
      kind: 'seq',
      left: { kind: 'param', slot: 0 },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: 'route' },
        right: {
          kind: 'seq',
          left: { kind: 'param', slot: 1 },
          right: {
            kind: 'seq',
            left: { kind: 'atom', action: 'scale' },
            right: {
              kind: 'seq',
              left: { kind: 'param', slot: 2 },
              right: { kind: 'atom', action: 'verify' },
            },
          },
        },
      },
    },
  }
  let threeSlotSolved = 0
  for (const svc of services3) {
    for (const reg of regions3) {
      for (const tier of tiers3) {
        const prob3 = makeThreeSlotGridProblem(services3, regions3, tiers3, svc, reg, tier)
        const res3 = bindMultiSlotTemplateArguments({
          problem: prob3,
          observe: (s) => s,
          library: [threeSlotTemplate],
          template: { kind: 'call', skillIndex: 0 },
          expectedParameterCount: 3,
          maxCallDepth: 2n,
          maxTotalSteps: 12n,
          maxSearchExpansions: 1000n,
        })
        check(res3.status === 'bound', `3-slot auto-bind succeeds for (${svc}, ${reg}, ${tier})`)
        check(
          res3.boundArguments[0] === svc && res3.boundArguments[1] === reg && res3.boundArguments[2] === tier,
          `exact 3-slot args (${svc}, ${reg}, ${tier})`,
        )
        check(res3.totalCost === 7n, `exact 7-step cost for (${svc}, ${reg}, ${tier})`)
        threeSlotSolved += 1
      }
    }
  }
  check(threeSlotSolved === 12, 'all 12 cells of 2x3x2 3-slot grid solved automatically with zero hints')

  // Repeated-slot reuse (`param(0)` twice) + observation-branching `if_obs`
  const repeatedSlotProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `rep:${s}`,
    isGoal: (s) => s === 3,
    actionsFor: () => ['alpha', 'beta', 'finish_left', 'finish_right'],
    step: (s, a) => {
      if (s === 0 && a === 'beta') return { nextState: 1, cost: 1n }
      if (s === 1 && a === 'beta') return { nextState: 2, cost: 1n }
      if (s === 2 && a === 'finish_left') return { nextState: 3, cost: 1n }
      return undefined
    },
  }
  const repeatedAndBranchTemplate: BranchSkillExpr<string, string> = {
    kind: 'seq',
    left: { kind: 'param', slot: 0 },
    right: {
      kind: 'seq',
      left: { kind: 'param', slot: 0 },
      right: {
        kind: 'if_obs',
        expectedObservation: 'ready_left',
        thenBranch: { kind: 'atom', action: 'finish_left' },
        elseBranch: { kind: 'atom', action: 'finish_right' },
      },
    },
  }
  const repeatedBind = bindMultiSlotTemplateArguments<number, string, string>({
    problem: repeatedSlotProb,
    observe: (s) => (s === 2 ? 'ready_left' : 'other'),
    library: [],
    template: repeatedAndBranchTemplate,
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 5n,
    maxSearchExpansions: 100n,
  })
  check(repeatedBind.status === 'bound' && repeatedBind.boundArguments[0] === 'beta', 'repeated param(0) + if_obs auto-binds beta')
  check(repeatedBind.actionsExecuted.length === 3, 'repeated param(0) + if_obs executes 3 actions')

  /* ==========================================================================
   * 5. Minimal Sub-Skill Blame Localization vs. Whole-Chain Eviction
   * ======================================================================== */
  const subA = ['build', 'test'] as const
  const subBv1 = ['deploy_v1', 'health_v1'] as const
  const subBv2 = ['deploy_v2', 'health_v2'] as const
  const midOkDeploy = (s: number): boolean => s === 2

  const v1Report = localizeTwoStageCompositeBlame({
    problem: makeDeployPipelineWorld('v1'),
    midOk: midOkDeploy,
    subSkillA: subA,
    subSkillB: subBv1,
    rediscoverCostA: 12n,
    rediscoverCostB: 8n,
  })
  check(v1Report.verdict === 'healthy', 'v1 composite skill verdict is healthy')
  check(v1Report.survivingSkills.length === 2, 'v1 healthy keeps both sub-skills')
  check(v1Report.minimalRepairCost === 0n && v1Report.wholeChainRecoveryCost === 0n, 'v1 healthy has 0 repair cost')

  const v2ShiftReport = localizeTwoStageCompositeBlame({
    problem: makeDeployPipelineWorld('v2'),
    midOk: midOkDeploy,
    subSkillA: subA,
    subSkillB: subBv1,
    rediscoverCostA: 12n,
    rediscoverCostB: 8n,
  })
  check(v2ShiftReport.verdict === 'blame_second', 'v2 world shift blames ONLY second stage')
  check(v2ShiftReport.midState === 2, 'v2 shift reaches valid midState = 2 via subA')
  check(v2ShiftReport.survivingSkills.length === 1 && v2ShiftReport.survivingSkills[0] === subA, 'minimal repair preserves healthy subA')
  check(v2ShiftReport.wholeChainSurvivingSkills.length === 0, 'whole-chain eviction wipes both skills')
  check(v2ShiftReport.minimalRepairCost === 8n, 'minimal repair pays only subB rediscovery cost (8)')
  check(v2ShiftReport.wholeChainRecoveryCost === 20n, 'whole-chain eviction pays full 12 + 8 = 20')
  check(v2ShiftReport.recoveryCostSaved === 12n, 'blame localization saves exact 12 steps')

  // Replace only subB with subBv2 while reusing preserved subA
  const v2Recovered = localizeTwoStageCompositeBlame({
    problem: makeDeployPipelineWorld('v2'),
    midOk: midOkDeploy,
    subSkillA: v2ShiftReport.survivingSkills[0]!,
    subSkillB: subBv2,
    rediscoverCostA: 12n,
    rediscoverCostB: 8n,
  })
  check(v2Recovered.verdict === 'healthy' && v2Recovered.finalState === 4, 'replacing only subB restores healthy v2 composite')

  // Blame first: both transition failure (broken_build) and milestone violation (broken_both)
  // stop at stage 0 without executing subB from a corrupted state, provisionally retaining subB.
  const blameFirstReport = localizeTwoStageCompositeBlame({
    problem: makeDeployPipelineWorld('broken_build'),
    midOk: midOkDeploy,
    subSkillA: subA,
    subSkillB: subBv1,
    rediscoverCostA: 12n,
    rediscoverCostB: 8n,
  })
  check(blameFirstReport.verdict === 'blame_first' && blameFirstReport.minimalRepairCost === 12n, 'broken build yields blame_first')

  let subBSteppedFromCorruptedMid = 0
  const brokenMidBase = makeDeployPipelineWorld('broken_both')
  const brokenMidSpied: UniversalDiscreteProblem<number, string> = {
    ...brokenMidBase,
    step: (s, a) => {
      if (s === 9) subBSteppedFromCorruptedMid += 1
      return brokenMidBase.step(s, a)
    },
  }
  const blameCorruptedMidReport = localizeTwoStageCompositeBlame({
    problem: brokenMidSpied,
    midOk: midOkDeploy,
    subSkillA: subA,
    subSkillB: subBv1,
    rediscoverCostA: 12n,
    rediscoverCostB: 8n,
  })
  check(subBSteppedFromCorruptedMid === 0, 'stage-0 midOk violation never executes subB from corrupted state')
  check(
    blameCorruptedMidReport.verdict === 'blame_first' &&
      blameCorruptedMidReport.midState === 9 &&
      blameCorruptedMidReport.finalState === null,
    'broken midOk yields blame_first halting at stage 0',
  )
  check(
    blameCorruptedMidReport.survivingSkills.length === 1 &&
      blameCorruptedMidReport.survivingSkills[0] === subBv1 &&
      blameCorruptedMidReport.minimalRepairCost === 12n,
    'blame_first provisionally retains unreached subB and bills rediscoverCostA',
  )

  // General 4-stage pipeline blame localization under stage-4 shift
  const fourStageProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `four:${s}`,
    isGoal: (s) => s === 4,
    actionsFor: () => ['build', 'test', 'package', 'deploy_v1', 'deploy_v2', 'wipe_cluster'],
    step: (s, a) => {
      if (s === 0 && a === 'build') return { nextState: 1, cost: 1n }
      if (s === 1 && a === 'test') return { nextState: 2, cost: 1n }
      if (s === 2 && a === 'package') return { nextState: 3, cost: 1n }
      if (s === 3 && a === 'deploy_v2') return { nextState: 4, cost: 1n }
      return undefined
    },
  }
  const fourStages: readonly CompositeSkillStageSpec<number, string>[] = [
    { skillId: 'stage_build', actions: ['build'], postcondition: (s) => s === 1, rediscoverCost: 10n },
    { skillId: 'stage_test', actions: ['test'], postcondition: (s) => s === 2, rediscoverCost: 15n },
    { skillId: 'stage_package', actions: ['package'], postcondition: (s) => s === 3, rediscoverCost: 20n },
    { skillId: 'stage_deploy_v1', actions: ['deploy_v1'], postcondition: (s) => s === 4, rediscoverCost: 12n },
  ]
  const fourStageReport = localizeCompositeSkillBlame({
    problem: fourStageProb,
    stages: fourStages,
  })
  check(!fourStageReport.compositeHealthy, '4-stage pipeline detects stage-4 world shift')
  check(fourStageReport.firstBlamedStageIndex === 3, '4-stage localizer pinpoints exact stage index 3')
  check(
    fourStageReport.blamedSkillIds.length === 1 && fourStageReport.blamedSkillIds[0] === 'stage_deploy_v1',
    '4-stage localizer blames ONLY stage_deploy_v1',
  )
  check(
    fourStageReport.survivingSkillIds.length === 3 &&
      fourStageReport.survivingSkillIds[0] === 'stage_build' &&
      fourStageReport.survivingSkillIds[1] === 'stage_test' &&
      fourStageReport.survivingSkillIds[2] === 'stage_package',
    '4-stage localizer preserves all 3 healthy prefix stages',
  )
  check(fourStageReport.minimalRepairCost === 12n, '4-stage minimal repair cost is 12')
  check(fourStageReport.wholeChainRecoveryCost === 57n, '4-stage whole-chain eviction cost is 57')
  check(fourStageReport.recoveryCostSaved === 45n, '4-stage localization saves exact 45 recovery units')

  // Unsafe action inside stage 2 blamed fail-closed with 0 unsafe executions
  let unsafeStageStepped = 0
  const spiedFourStage: UniversalDiscreteProblem<number, string> = {
    ...fourStageProb,
    step: (s, a) => {
      if (a === 'wipe_cluster') unsafeStageStepped += 1
      return fourStageProb.step(s, a)
    },
  }
  const unsafeStageReport = localizeCompositeSkillBlame({
    problem: spiedFourStage,
    isActionSafe: (_s, a) => a !== 'wipe_cluster',
    stages: [
      { skillId: 'stage_build', actions: ['build'], postcondition: (s) => s === 1, rediscoverCost: 10n },
      { skillId: 'stage_unsafe', actions: ['wipe_cluster'], postcondition: (s) => s === 2, rediscoverCost: 9n },
      { skillId: 'stage_package', actions: ['package'], postcondition: (s) => s === 3, rediscoverCost: 20n },
    ],
  })
  check(unsafeStageStepped === 0, 'unsafe action inside blamed stage is never stepped')
  check(unsafeStageReport.firstBlamedStageIndex === 1, 'unsafe stage blamed at exact index 1')
  check(unsafeStageReport.stageDiagnoses[1]?.status === 'blamed_transition_or_safety', 'stage 1 diagnosis is blamed_transition_or_safety')
  check(unsafeStageReport.stageDiagnoses[2]?.status === 'unreached_after_failure', 'stage 2 marked unreached_after_failure')

  /* ==========================================================================
   * 6. Fail-Closed Negative Controls & Input Validation Guards
   * ======================================================================== */
  // Out-of-bounds param slot fails closed as invalid_template
  const invalidTemplateRes = bindMultiSlotTemplateArguments({
    problem: makeTwoSlotGridProblem(services, regions, 'svc_api', 'us_west'),
    observe: (s) => s,
    library: [],
    template: { kind: 'param', slot: 5 },
    expectedParameterCount: 2,
    maxCallDepth: 2n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 100n,
  })
  check(invalidTemplateRes.status === 'invalid_template', 'OOB param slot returns invalid_template')

  // Unsolvable target fails closed as no_binding_found
  const unsolvableGrid: UniversalDiscreteProblem<number, string> = {
    ...makeTwoSlotGridProblem(services, regions, 'svc_api', 'us_west'),
    isGoal: () => false,
  }
  const unsolvableRes = bindMultiSlotTemplateArguments({
    problem: unsolvableGrid,
    observe: (s) => s,
    library: [twoSlotTemplate],
    template: { kind: 'call', skillIndex: 0 },
    expectedParameterCount: 2,
    maxCallDepth: 2n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 500n,
  })
  check(unsolvableRes.status === 'no_binding_found', 'unsolvable world fails closed as no_binding_found')

  // Tight expansion cap fails closed as expansion_budget_exhausted
  const tightCapRes = bindMultiSlotTemplateArguments({
    problem: makeTwoSlotGridProblem(services, regions, 'svc_worker', 'ap_north'),
    observe: (s) => s,
    library: [twoSlotTemplate],
    template: { kind: 'call', skillIndex: 0 },
    expectedParameterCount: 2,
    maxCallDepth: 2n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 3n,
  })
  check(tightCapRes.status === 'expansion_budget_exhausted', 'tight expansion budget fails closed')

  /* ==========================================================================
   * 7. Referee Hardening Regressions (Admissibility, Viability, Budgets, Loops, Deep AST, AVL Stress)
   * ======================================================================== */
  // 7a. Non-viable start state gates signature probing (0 step calls, legalActionCount === 0n)
  let nonViableSigStepCalls = 0
  const nonViableStartProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `nv:${s}`,
    isViable: (s) => s !== 0,
    isGoal: (s) => s === 1,
    actionsFor: () => ['go'],
    step: (_s, _a) => {
      nonViableSigStepCalls += 1
      return { nextState: 1, cost: 1n }
    },
  }
  const nonViableSig = extractStructuralProblemSignature({
    problem: nonViableStartProb,
    observe: (s) => `s_${s}`,
  })
  check(nonViableSigStepCalls === 0, 'non-viable start state never steps during signature extraction')
  check(nonViableSig.legalActionCount === 0n && nonViableSig.legalMask === 0n, 'non-viable start yields 0 legal actions')

  // 7b. Intermediate non-viable state inside a stage of BOTH blame localizers
  const intermediateHazardProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `hz:${s}`,
    isViable: (s) => s !== 3, // state 3 (intermediate inside stage B) is non-viable!
    isGoal: (s) => s === 4,
    actionsFor: () => ['build', 'test', 'deploy_v1', 'health_v1'],
    step: (s, a) => {
      if (s === 0 && a === 'build') return { nextState: 1, cost: 1n }
      if (s === 1 && a === 'test') return { nextState: 2, cost: 1n }
      if (s === 2 && a === 'deploy_v1') return { nextState: 3, cost: 1n }
      if (s === 3 && a === 'health_v1') return { nextState: 4, cost: 1n }
      return undefined
    },
  }
  const hzTwoStage = localizeTwoStageCompositeBlame({
    problem: intermediateHazardProb,
    midOk: (s) => s === 2,
    subSkillA: ['build', 'test'],
    subSkillB: ['deploy_v1', 'health_v1'],
    rediscoverCostA: 10n,
    rediscoverCostB: 7n,
  })
  check(hzTwoStage.verdict === 'blame_second' && hzTwoStage.finalState === null, 'two-stage localizer rejects intermediate non-viable state')
  const hzMultiStage = localizeCompositeSkillBlame({
    problem: intermediateHazardProb,
    stages: [
      { skillId: 'build_test', actions: ['build', 'test'], postcondition: (s) => s === 2, rediscoverCost: 10n },
      { skillId: 'deploy_health', actions: ['deploy_v1', 'health_v1'], postcondition: (s) => s === 4, rediscoverCost: 7n },
    ],
  })
  check(!hzMultiStage.compositeHealthy && hzMultiStage.firstBlamedStageIndex === 1, 'k-stage localizer blames stage with intermediate non-viable state')

  // 7c. Inadmissible action (absent from actionsFor even though step accepts it) rejected in both localizers AND binder
  const secretActionProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `sec:${s}`,
    isGoal: (s) => s === 2,
    actionsFor: (s) => (s === 0 ? ['legal_a'] : ['legal_b']),
    step: (s, a) => {
      if (s === 0 && a === 'legal_a') return { nextState: 1, cost: 1n }
      if (s === 1 && (a === 'legal_b' || a === 'secret_bypass')) return { nextState: 2, cost: 1n }
      return undefined
    },
  }
  const inadTwoStage = localizeTwoStageCompositeBlame({
    problem: secretActionProb,
    midOk: (s) => s === 1,
    subSkillA: ['legal_a'],
    subSkillB: ['secret_bypass'],
    rediscoverCostA: 5n,
    rediscoverCostB: 6n,
  })
  check(inadTwoStage.verdict === 'blame_second', 'two-stage localizer rejects inadmissible action absent from actionsFor')
  const inadMultiStage = localizeCompositeSkillBlame({
    problem: secretActionProb,
    stages: [
      { skillId: 's0', actions: ['legal_a'], postcondition: (s) => s === 1, rediscoverCost: 5n },
      { skillId: 's1', actions: ['secret_bypass'], postcondition: (s) => s === 2, rediscoverCost: 6n },
    ],
  })
  check(!inadMultiStage.compositeHealthy && inadMultiStage.firstBlamedStageIndex === 1, 'k-stage localizer rejects inadmissible action')
  const inadAtomBind = bindMultiSlotTemplateArguments({
    problem: secretActionProb,
    observe: (s) => s,
    library: [],
    template: {
      kind: 'seq',
      left: { kind: 'param', slot: 0 },
      right: { kind: 'atom', action: 'secret_bypass' },
    },
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 4n,
    maxSearchExpansions: 50n,
  })
  check(inadAtomBind.status === 'no_binding_found', 'binder rejects inadmissible atom action absent from actionsFor')

  // 7d. Negative transition cost rejected fail-closed in both localizer and binder
  const negCostProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `neg:${s}`,
    isGoal: (s) => s === 1,
    actionsFor: () => ['cheat'],
    step: (s, a) => (s === 0 && a === 'cheat' ? { nextState: 1, cost: -1n } : undefined),
  }
  const negCostBlame = localizeTwoStageCompositeBlame({
    problem: negCostProb,
    midOk: (s) => s === 1,
    subSkillA: ['cheat'],
    subSkillB: [],
    rediscoverCostA: 4n,
    rediscoverCostB: 4n,
  })
  check(negCostBlame.verdict === 'blame_first', 'blame localizer rejects negative transition cost')
  const negCostBind = bindMultiSlotTemplateArguments({
    problem: negCostProb,
    observe: (s) => s,
    library: [],
    template: { kind: 'param', slot: 0 },
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 3n,
    maxSearchExpansions: 20n,
  })
  check(negCostBind.status === 'no_binding_found', 'binder rejects negative transition cost')

  // 7e. maxSearchExpansions strictly caps a 500-action failing sweep at cap = 2n
  const fiveHundredFailingActions = Array.from({ length: 500 }, (_v, idx) => `bad_${idx}`)
  let largeSweepStepCalls = 0
  const largeSweepProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `ls:${s}`,
    isGoal: (s) => s === 1,
    actionsFor: () => fiveHundredFailingActions,
    step: () => {
      largeSweepStepCalls += 1
      return undefined
    },
  }
  const largeSweepRes = bindMultiSlotTemplateArguments({
    problem: largeSweepProb,
    observe: (s) => s,
    library: [],
    template: { kind: 'param', slot: 0 },
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 5n,
    maxSearchExpansions: 2n,
  })
  check(largeSweepRes.status === 'expansion_budget_exhausted', '500-action failing sweep hits expansion_budget_exhausted under cap=2n')
  check(largeSweepRes.expansionsUsed === 2n, '500-action failing sweep bills exact 2n expansions')
  check(largeSweepStepCalls <= 2, `500-action failing sweep steps at most 2 times (got ${largeSweepStepCalls})`)

  // 7f. while_fuel non-progressing-loop rejection/backtracking during auto-binding
  // Action 'stall_branch' transitions 0 -> 1 where obs(1) === 'loop' and inner while_fuel(0) executes
  // zero primitive steps inside outer while_fuel(3), triggering non-progressing-loop backtrack;
  // Action 'good_branch' transitions 0 -> 2 where obs(2) === 'done' so outer while_fuel exits cleanly!
  const nonProgressLoopProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `npl:${s}`,
    isGoal: (s) => s === 2,
    actionsFor: (s) => (s === 0 ? ['stall_branch', 'good_branch'] : []),
    step: (s, a) => {
      if (s === 0 && a === 'stall_branch') return { nextState: 1, cost: 1n }
      if (s === 0 && a === 'good_branch') return { nextState: 2, cost: 1n }
      return undefined
    },
  }
  const nonProgressTemplate: BranchSkillExpr<string, string> = {
    kind: 'seq',
    left: { kind: 'param', slot: 0 },
    right: {
      kind: 'while_fuel',
      guardObservation: 'loop',
      maxIterations: 3n,
      body: {
        kind: 'while_fuel',
        guardObservation: 'never_matches',
        maxIterations: 0n,
        body: { kind: 'atom', action: 'good_branch' },
      },
    },
  }
  const nonProgressRes = bindMultiSlotTemplateArguments<number, string, string>({
    problem: nonProgressLoopProb,
    observe: (s) => (s === 1 ? 'loop' : 'done'),
    library: [],
    template: nonProgressTemplate,
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 100n,
  })
  check(
    nonProgressRes.status === 'bound' && nonProgressRes.boundArguments[0] === 'good_branch',
    'binder rejects non-progressing while_fuel branch and backtracks to valid binding',
  )

  // 7g. Malformed / null template ASTs rejected + deep >64-step (80-step) right-nested seq succeeds
  const nullTemplateRes = bindMultiSlotTemplateArguments({
    problem: makeTwoSlotGridProblem(services, regions, 'svc_api', 'us_west'),
    observe: (s) => s,
    library: [],
    template: null as unknown as BranchSkillExpr<number, string>,
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 50n,
  })
  check(nullTemplateRes.status === 'invalid_template', 'null template returns invalid_template')

  const badKindTemplateRes = bindMultiSlotTemplateArguments({
    problem: makeTwoSlotGridProblem(services, regions, 'svc_api', 'us_west'),
    observe: (s) => s,
    library: [],
    template: { kind: 'bogus_op' } as unknown as BranchSkillExpr<number, string>,
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 50n,
  })
  check(badKindTemplateRes.status === 'invalid_template', 'unknown AST kind returns invalid_template')

  const negZeroSlotRes = bindMultiSlotTemplateArguments({
    problem: makeTwoSlotGridProblem(services, regions, 'svc_api', 'us_west'),
    observe: (s) => s,
    library: [],
    template: { kind: 'param', slot: -0 },
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 10n,
    maxSearchExpansions: 50n,
  })
  check(negZeroSlotRes.status === 'invalid_template', '-0 param slot returns invalid_template')

  // Build an 80-step right-nested `seq` template (depth 80 > old 64 limit!) with 1 param at step 0
  const deepLen = 80
  let deepTemplate: BranchSkillExpr<number, string> = { kind: 'atom', action: 'step' }
  for (let d = 1; d < deepLen - 1; d += 1) {
    deepTemplate = { kind: 'seq', left: { kind: 'atom', action: 'step' }, right: deepTemplate }
  }
  deepTemplate = { kind: 'seq', left: { kind: 'param', slot: 0 }, right: deepTemplate }
  const deepProb: UniversalDiscreteProblem<number, string> = {
    initialState: 0,
    encodeState: (s) => `deep:${s}`,
    isGoal: (s) => s === deepLen,
    actionsFor: (s) => (s === 0 ? ['kickoff'] : ['step']),
    step: (s, a) => {
      if (s === 0 && a === 'kickoff') return { nextState: 1, cost: 1n }
      if (s > 0 && s < deepLen && a === 'step') return { nextState: s + 1, cost: 1n }
      return undefined
    },
  }
  const deepRes = bindMultiSlotTemplateArguments({
    problem: deepProb,
    observe: (s) => s,
    library: [],
    template: deepTemplate,
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: BigInt(deepLen + 5),
    maxSearchExpansions: 1000n,
  })
  check(deepRes.status === 'bound' && deepRes.boundArguments[0] === 'kickoff', 'deep 80-step right-nested seq validates and binds cleanly')
  check(deepRes.totalCost === BigInt(deepLen), 'deep 80-step seq executes exact 80 steps')

  // 7h. Non-plain observation object (Map) in bindMultiSlotTemplateArguments does not throw
  const obsMap0 = new Map<string, number>([['phase', 0]])
  const obsMap1 = new Map<string, number>([['phase', 1]])
  const nonPlainObsRes = bindMultiSlotTemplateArguments<number, Map<string, number>, string>({
    problem: {
      initialState: 0,
      encodeState: (s) => `np:${s}`,
      isGoal: (s) => s === 1,
      actionsFor: () => ['go'],
      step: (s, a) => (s === 0 && a === 'go' ? { nextState: 1, cost: 1n } : undefined),
    },
    observe: (s) => (s === 0 ? obsMap0 : obsMap1),
    library: [],
    template: {
      kind: 'if_obs',
      expectedObservation: obsMap0,
      thenBranch: { kind: 'param', slot: 0 },
      elseBranch: { kind: 'atom', action: 'nope' },
    },
    expectedParameterCount: 1,
    maxCallDepth: 1n,
    maxTotalSteps: 5n,
    maxSearchExpansions: 50n,
  })
  check(nonPlainObsRes.status === 'bound' && nonPlainObsRes.boundArguments[0] === 'go', 'non-plain Map observation uses defaultValuesEqual without throwing')

  // 7i. Deterministic interleaved AVL insert/update/remove stress test vs reference Map (180 ops)
  const stressAvl = new BalancedSkillIndex<string>()
  const refMap = new Map<bigint, string>()
  let stressOpsVerified = 0
  for (let step = 0; step < 180; step += 1) {
    // Pure deterministic modular key schedule (zero PRNGs)
    const key = BigInt(((step * 37 + 13) % 41) + 1)
    const mode = step % 5
    if (mode === 0 || mode === 1 || mode === 2) {
      const val = `v_${step}`
      const hadKey = refMap.has(key)
      const mut = stressAvl.insert(key, val)
      refMap.set(key, val)
      check(mut.changed === !hadKey, `AVL stress op ${step} insert changed flag matches Map`)
    } else if (mode === 3) {
      const hadKey = refMap.has(key)
      const prevVal = refMap.get(key)
      const rem = stressAvl.remove(key)
      refMap.delete(key)
      check(rem.changed === hadKey && rem.removedValue === prevVal, `AVL stress op ${step} remove matches Map`)
    } else {
      const hit = stressAvl.lookup(key)
      const expected = refMap.get(key)
      check(hit.found === (expected !== undefined) && hit.value === expected, `AVL stress op ${step} lookup matches Map`)
      check(hit.lookupSteps <= stressAvl.height + 1n, `AVL stress op ${step} lookupSteps <= height + 1`)
    }
    const inv = stressAvl.verifyInvariants()
    check(inv.validBstAndAvl && inv.nodeCount === BigInt(refMap.size), `AVL stress invariants valid at op ${step}`)
    stressOpsVerified += 1
  }
  const finalOrdered = stressAvl.entriesInOrder()
  const sortedRefKeys = Array.from(refMap.keys()).sort((a, b) => (a < b ? -1 : a > b ? 1 : 0))
  check(finalOrdered.length === sortedRefKeys.length, 'AVL stress final entriesInOrder matches Map size')
  for (let i = 0; i < sortedRefKeys.length; i += 1) {
    const k = sortedRefKeys[i]!
    check(finalOrdered[i]![0] === k && finalOrdered[i]![1] === refMap.get(k), `AVL stress final ordered entry ${i} matches Map`)
  }

  // RangeError validation checks
  checkRangeError(() => leanDigestStep(-1n, 0n), 'negative leanDigestStep acc')
  checkRangeError(() => computeLeanStructuralSignature(-1n, 1n, 1n), 'negative structural signature')
  checkRangeError(() => buildCompleteBalancedIndex(-1n, (k) => k), 'negative balanced index height')
  checkRangeError(() => buildCompleteBalancedIndex(25n, (k) => k), 'excessive balanced index height')
  checkRangeError(
    () =>
      computeHonestMultiSkillBatchCost({
        weights: leanWeights,
        taskCount: 0n,
        tokensPerCall: 10n,
        planSteps: 5n,
        screenSteps: 4n,
        lookupSteps: 6n,
        librarySize: 31n,
      }),
    'zero taskCount',
  )
  checkRangeError(
    () =>
      computeHonestMultiSkillBatchCost({
        weights: { oracleCallWeight: -1n, tokenWeight: 1n, localStepWeight: 1n },
        taskCount: 2n,
        tokensPerCall: 10n,
        planSteps: 5n,
        screenSteps: 4n,
        lookupSteps: 6n,
        librarySize: 31n,
      }),
    'negative oracleCallWeight',
  )
  checkRangeError(
    () =>
      localizeCompositeSkillBlame({
        problem: fourStageProb,
        stages: [],
      }),
    'empty stages in localizeCompositeSkillBlame',
  )
  checkRangeError(
    () =>
      localizeTwoStageCompositeBlame({
        problem: makeDeployPipelineWorld('v1'),
        midOk: midOkDeploy,
        subSkillA: subA,
        subSkillB: subBv1,
        rediscoverCostA: -1n,
        rediscoverCostB: 8n,
      }),
    'negative rediscoverCostA',
  )

  return {
    leanSig0: leanSig0.toString(),
    maxSteps63: maxSteps63.toString(),
    maxSteps255: maxSteps255.toString(),
    ascHeight: ascIndex.height.toString(),
    maxZeroFamilySteps: maxZeroFamilySteps.toString(),
    cost63Indexed: cost63.honestIndexedBatchCost.toString(),
    cost63Raw: cost63.rawBatchCost.toString(),
    cost63Linear: cost63.linearScanBatchCost.toString(),
    cost255Indexed: cost255.honestIndexedBatchCost.toString(),
    cost255Raw: cost255.rawBatchCost.toString(),
    cost255Linear: cost255.linearScanBatchCost.toString(),
    mdl2SlotSaved: mdl2Slot.twoPartBitsSaved.toString(),
    twoSlotSolved,
    threeSlotSolved,
    v2RecoverySaved: v2ShiftReport.recoveryCostSaved.toString(),
    fourStageRecoverySaved: fourStageReport.recoveryCostSaved.toString(),
    deepSeqSteps: deepRes.totalCost.toString(),
    stressOpsVerified,
    stressFinalNodes: stressAvl.nodeCount.toString(),
  }
}

function main(): void {
  const pass1 = runVerificationPass()
  const assertionsPass1 = assertions
  const pass2 = runVerificationPass()
  nodeAssert.deepStrictEqual(pass1, pass2)
  check(assertionsPass1 >= 120, `expected >= 120 assertions per pass (got ${assertionsPass1})`)

  console.log(
    JSON.stringify(
      {
        suite: 'autonomous-skill-indexing',
        status: 'PASS',
        assertionsPerPass: assertionsPass1,
        totalAssertions: assertions,
        bitIdenticalDualPass: true,
        summary: pass1,
      },
      null,
      2,
    ),
  )
}

main()
