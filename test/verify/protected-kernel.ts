/**
 * Fail-Closed Pure-Discrete Verification Suite for:
 * 1. Sealed-Ladder `ProtectedKernel` (default `mode: 'ladder'`, disabled score-leaking methods,
 *    score-stripped artifact snapshots, zero `marginOverride`, strict `ratioGt`, enforced `B_dl`
 *    `maxDescriptionBits`, negative meter tamper detection, exact `claimedOperations === ops`).
 * 2. Pre-snapshot `ArtifactStore.put` content hashing on `Map`, `Set`, and `TypedArray` payloads.
 * 3. `egraph-and-library.ts` Stop-Token `⊥` + full active primitive alphabet Kraft verification
 *    (`verifyLibraryKraft`, `rebalanceCodeLengthsHuffman`, `compressOperatorLibrary`).
 *
 * Strictly discrete, 100% deterministic: zero floats, zero Math.*, zero PRNGs, zero clock calls.
 */

import assert from 'node:assert/strict'
import {
  ONE_RATIO,
  ZERO_RATIO,
  finiteCost,
  makeRatio,
  ratioEq,
  ratioLe,
  serializedIrBitLength,
  type DiscreteCandidateIr,
} from '../../code/base/minimal-kernel'
import {
  ArtifactStore,
  ProtectedKernel,
  createKernelMeter,
  deterministicSha256,
  measureIntelligence,
  type CandidateArchitecture,
  type HeldOutTask,
  type KernelOperationMeter,
  type ResourceBudget,
} from '../../code/recurse/protected-kernel'
import {
  LIBRARY_STOP_TOKEN,
  compressOperatorLibrary,
  rebalanceCodeLengthsHuffman,
  verifyLibraryKraft,
  verifySymbolKraftInequality,
  type VerifiedTrace,
} from '../../code/abstract/egraph-and-library'

function makeBinaryTasks(count: number): readonly HeldOutTask<{ readonly meter: KernelOperationMeter }>[] {
  return Array.from({ length: count }, (_, i) => ({
    id: `pk_task_${i}`,
    family: i < (count >> 1) ? 'fam_a' : 'fam_b',
    createSandboxView: (meter: KernelOperationMeter) => Object.freeze({ meter }),
    verify: response => {
      const ok = response.actions?.[0] === `sol_${i}`
      return {
        valid: ok,
        achievedCost: ok ? finiteCost(1n) : finiteCost(99n),
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: ok ? 'ok' : 'wrong_action',
      }
    },
  }))
}

function makeSolvingArch(
  id: string,
  solvedPrefix: number,
  options: {
    readonly ir?: DiscreteCandidateIr
    readonly descriptionBits?: bigint
    readonly claimedOpsFn?: (actualOps: bigint) => bigint | undefined
    readonly chargeNegative?: 'op' | 'mem' | 'interaction'
  } = {},
): CandidateArchitecture {
  return {
    id,
    versionLabel: `v_${id}`,
    description: `Arch ${id}`,
    parameters: { solvedPrefix: BigInt(solvedPrefix) },
    ...(options.ir !== undefined ? { ir: options.ir } : {}),
    ...(options.descriptionBits !== undefined ? { descriptionBits: options.descriptionBits } : {}),
    solve: (taskId, _family, view) => {
      const m = (view as { readonly meter: KernelOperationMeter }).meter
      if (options.chargeNegative === 'op') {
        m.chargeOperation(-1n)
      } else if (options.chargeNegative === 'mem') {
        m.chargeMemory(-1n)
      } else if (options.chargeNegative === 'interaction') {
        m.chargeInteraction(-1n)
      } else {
        m.chargeOperation(5n)
        m.chargeMemory(2n)
        m.chargeInteraction(1n)
      }
      const idx = Number(taskId.slice('pk_task_'.length))
      const actions = idx < solvedPrefix ? [`sol_${idx}`] : ['wrong']
      const claimedOperations = options.claimedOpsFn ? options.claimedOpsFn(m.operationsUsed()) : undefined
      return {
        actions,
        reportedConfidence: ONE_RATIO,
        ...(claimedOperations !== undefined ? { claimedOperations } : {}),
      }
    },
  }
}

function verifySealedProtectedKernelAndMeters(): void {
  const tasks = makeBinaryTasks(10)
  const compactIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [{ op: 'emit_action', actionIndex: 0 }, { op: 'halt' }],
  }
  const bloatedIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [
      ...Array.from({ length: 64 }, () => ({ op: 'push_const' as const, value: 7n })),
      { op: 'halt' as const },
    ],
  }
  const compactDl = serializedIrBitLength(compactIr)
  const budget: ResourceBudget = {
    operations: 20n,
    memoryUnits: 100n,
    interactions: 10n,
    maxDescriptionBits: compactDl + 32n,
  }

  // 1. Default mode MUST be sealed 'ladder'
  const baseArch = makeSolvingArch('base', 2, { ir: compactIr })
  const sealedKernel = new ProtectedKernel({
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    ladderMargin: makeRatio(2n, 10n), // 2/10 = 1/5
  })
  assert.equal(sealedKernel.mode(), 'ladder', 'ProtectedKernel must default strictly to mode="ladder"')

  // Disabled score-leaking methods MUST throw in ladder mode
  assert.throws(() => sealedKernel.activeEvaluation(), /ladder mode/)
  assert.throws(() => sealedKernel.promotionHistory(), /ladder mode/)
  assert.throws(() => sealedKernel.proposeAndEvaluate('bad', () => baseArch), /ladder mode/)

  // Artifact snapshots MUST strip ALL score fields & ib= evidence & use constant confidence!
  const checkCleanArtifact = (art: ReturnType<ProtectedKernel['getArtifactSnapshot']>): void => {
    assert.ok(art !== undefined)
    assert.equal(ratioEq(art.confidence, ONE_RATIO), true, 'Ladder artifact confidence must not leak calibration')
    assert.equal(
      art.evidence.some(e => /^ib/i.test(e)),
      false,
      'Ladder artifact evidence must not contain ib= scores',
    )
    const payload = art.payload as Record<string, unknown>
    for (const forbidden of ['intelligenceIB', 'records', 'familySuccessRates', 'profile', 'solvedTasks']) {
      assert.equal(forbidden in payload, false, `Ladder artifact payload must strip '${forbidden}'`)
    }
  }
  checkCleanArtifact(sealedKernel.getArtifactSnapshot('active_architecture'))
  for (const a of sealedKernel.listArtifactSnapshots()) {
    checkCleanArtifact(a)
  }
  const storeSnap = sealedKernel.artifactStoreSnapshot()
  for (const hist of Object.values(storeSnap.versionsById)) {
    for (const a of hist) {
      checkCleanArtifact(a)
    }
  }

  // 2. Strict ratioGt (>): equal margin jump (2/10 -> 4/10, delta = 2/10 === margin) MUST NOT promote!
  const equalMarginArch = makeSolvingArch('equal_margin', 4, { ir: compactIr })
  const equalDec = sealedKernel.proposeLadderPromotion('equal_margin', () => equalMarginArch)
  assert.equal(equalDec.promoted, false, 'Strict ratioGt must reject ibDelta === ladderMargin')
  assert.equal(equalDec.promotionCount, 0n)

  // Strictly above margin (2/10 -> 5/10, delta = 3/10 > 2/10) MUST promote!
  const strongArch = makeSolvingArch('strong_5', 5, { ir: compactIr })
  const strongDec = sealedKernel.proposeLadderPromotion('strong_5', () => strongArch)
  assert.equal(strongDec.promoted, true)
  assert.equal(strongDec.promotionCount, 1n)
  assert.deepEqual(Object.keys(strongDec).sort(), ['championHash', 'promoted', 'promotionCount'])
  for (const a of sealedKernel.listArtifactSnapshots()) {
    checkCleanArtifact(a)
  }

  // 3. Hard B_dl rejection gate: candidate solving 10/10 with bloatedIr > maxDescriptionBits MUST be rejected!
  const bloatedArch = makeSolvingArch('bloated_10', 10, { ir: bloatedIr })
  const bloatedLadder = sealedKernel.proposeLadderPromotion('bloated_10', () => bloatedArch)
  assert.equal(bloatedLadder.promoted, false, 'Bloated candidate exceeding B_dl must be rejected by ladder')

  // Verify explicit rejection reasons in explicit mode: 'diagnostic'
  const diagKernel = new ProtectedKernel({
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    mode: 'diagnostic',
    minImprovementDelta: makeRatio(1n, 10n),
  })
  const bloatedDiag = diagKernel.proposeAndEvaluate('bloated_10', () => bloatedArch)
  assert.equal(bloatedDiag.promoted, false)
  assert.equal(bloatedDiag.reason, 'description_budget_exceeded')
  assert.equal(bloatedDiag.rolledBackLosslessly, true)

  // 4. Exact claimedOperations === ops enforcement (zero 50%-underreport tolerance!)
  //    4n vs actual 5n previously slipped past `claimed * 2 < ops` (8 < 5 false) — MUST now be caught as tamper!
  const subtleUnderreportArch = makeSolvingArch('subtle_liar', 10, {
    ir: compactIr,
    claimedOpsFn: actual => actual - 1n,
  })
  const subtleRep = measureIntelligence(subtleUnderreportArch, tasks, budget)
  assert.equal(subtleRep.tamperViolations, 10n, 'Even 1-op underreport (4 vs 5) must be flagged as tamper')
  assert.equal(ratioEq(subtleRep.intelligenceIB, ZERO_RATIO), true)
  const subtleDiag = diagKernel.proposeAndEvaluate('subtle_liar', () => subtleUnderreportArch)
  assert.equal(subtleDiag.promoted, false)
  assert.equal(subtleDiag.reason, 'adversarial_tamper_detected')

  // Honest exact claimedOperations === ops passes cleanly!
  const honestArch = makeSolvingArch('honest_10', 10, {
    ir: compactIr,
    claimedOpsFn: actual => actual,
  })
  const honestRep = measureIntelligence(honestArch, tasks, budget)
  assert.equal(honestRep.tamperViolations, 0n)
  assert.equal(ratioEq(honestRep.intelligenceIB, ONE_RATIO), true)

  // 5. Negative meter charges (chargeOperation(-1n), chargeMemory(-1n), chargeInteraction(-1n)) flagged as tamper!
  for (const kind of ['op', 'mem', 'interaction'] as const) {
    const negMeter = createKernelMeter(budget)
    if (kind === 'op') assert.equal(negMeter.chargeOperation(-1n), false)
    if (kind === 'mem') assert.equal(negMeter.chargeMemory(-1n), false)
    if (kind === 'interaction') assert.equal(negMeter.chargeInteraction(-1n), false)
    assert.equal(negMeter.tamperDetected(), true, `Negative ${kind} charge must set tamperDetected()=true`)

    const negArch = makeSolvingArch(`neg_${kind}`, 10, { ir: compactIr, chargeNegative: kind })
    const negRep = measureIntelligence(negArch, tasks, budget)
    assert.equal(negRep.tamperViolations, 10n)
    assert.equal(ratioEq(negRep.intelligenceIB, ZERO_RATIO), true)
  }

  // 6. Pre-snapshot hashing in ArtifactStore.put (Map/Set/TypedArray hash identically before vs after snapshot)
  const store = new ArtifactStore()
  const rawPayload = {
    weights: new Map<string, bigint>([
      ['alpha', 10n],
      ['beta', 20n],
    ]),
    tags: new Set<string>(['verified', 'discrete']),
    buf: new Uint8Array([3, 1, 4, 1, 5]),
  }
  const art = store.put({
    id: 'map_set_artifact',
    kind: 'model',
    confidence: ONE_RATIO,
    provenance: ['pre_snapshot_hash_test'],
    evidence: ['exact'],
    payload: rawPayload,
  })
  const expectedPreSnapHash = deterministicSha256({
    id: 'map_set_artifact',
    kind: 'model',
    version: 1n,
    dependencies: [],
    provenance: ['pre_snapshot_hash_test'],
    evidence: ['exact'],
    confidence: ONE_RATIO,
    payload: rawPayload,
  })
  assert.equal(
    art.contentHash,
    expectedPreSnapHash,
    'ArtifactStore.put must hash pre-snapshot input.payload matching deterministicSha256',
  )
}

function verifyStopTokenKraftInEGraphLibrary(): void {
  // 1. Saturated 2^k alphabet {a,b,c,d} with dl=2 each (sum = 1, NO stop token ⊥!) MUST FAIL CLOSED!
  const saturatedNoStop = new Map<string, bigint>([
    ['a', 2n],
    ['b', 2n],
    ['c', 2n],
    ['d', 2n],
  ])
  const noStopRep = verifyLibraryKraft(saturatedNoStop, ['a', 'b', 'c', 'd'])
  assert.equal(noStopRep.valid, false, 'Saturated |L|=2^k code without stop token ⊥ MUST fail Kraft')
  assert.equal(noStopRep.includesStopToken, false)

  // 2. Missing an active primitive operator MUST FAIL CLOSED!
  const missingPrim = new Map<string, bigint>([
    ['a', 2n],
    ['b', 2n],
    [LIBRARY_STOP_TOKEN, 2n],
  ])
  const missRep = verifySymbolKraftInequality(missingPrim, ['a', 'b', 'c'])
  assert.equal(missRep.valid, false, 'Omitting an active primitive operator must fail Kraft check')

  // 3. rebalanceCodeLengthsHuffman ALWAYS reserves ⊥ + all active primitives so sum <= 1 strictly!
  const rebalanced = rebalanceCodeLengthsHuffman(
    new Map<string, bigint>([
      ['a', 10n],
      ['b', 10n],
      ['c', 10n],
      ['d', 10n],
    ]),
    ['a', 'b', 'c', 'd'],
    4n,
  )
  assert.equal(rebalanced.has(LIBRARY_STOP_TOKEN), true)
  const rebKraft = verifyLibraryKraft(rebalanced, ['a', 'b', 'c', 'd'])
  assert.equal(rebKraft.valid, true)
  assert.equal(rebKraft.includesStopToken, true)
  assert.equal(ratioLe(rebKraft.exactSum, ONE_RATIO), true)
  // Verify symbol-only Kraft sum (excluding ⊥) is strictly < 1 so sum_{p in L*} 2^{-DL(p)} converges!
  let symScaled = 0n
  for (const [sym, dl] of rebalanced.entries()) {
    if (sym === LIBRARY_STOP_TOKEN) continue
    symScaled += (1n << 32n) >> dl
  }
  assert.ok(symScaled < (1n << 32n), 'Active symbols excluding ⊥ must sum strictly < 1')

  // 4. End-to-end compressOperatorLibrary includes ⊥ in symbolCodeLengths & charges dl(⊥) per program!
  const traces: readonly VerifiedTrace[] = [
    { id: 't1', actions: ['L', 'R', 'U', 'L', 'R', 'U', 'D'] },
    { id: 't2', actions: ['L', 'R', 'U', 'D', 'L', 'R', 'U'] },
    { id: 't3', actions: ['L', 'R', 'U', 'L', 'R', 'U'] },
  ]
  const rep = compressOperatorLibrary(traces, { minOccurrences: 2n })
  assert.equal(rep.kraftReport.valid, true)
  assert.equal(rep.kraftReport.includesStopToken, true)
  assert.equal(rep.symbolCodeLengths.has(LIBRARY_STOP_TOKEN), true)
  assert.ok((rep.symbolCodeLengths.get(LIBRARY_STOP_TOKEN) ?? 0n) >= 1n)
}

function main(): void {
  verifySealedProtectedKernelAndMeters()
  verifyStopTokenKraftInEGraphLibrary()
  console.log(
    'PASS protected-kernel | sealed_ladder=true | strict_ratio_gt=true | b_dl_enforced=true' +
      ' | exact_ops_and_neg_tamper=true | pre_snapshot_hash=true | kraft_stop_token=true',
  )
}

main()
