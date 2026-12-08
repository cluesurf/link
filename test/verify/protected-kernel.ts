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
import * as minimalKernelExports from '../../code/base/minimal-kernel'
import * as rootExports from '../../code'
import {
  CyclicCoordQuasimetric,
  INF_COST,
  ImmutableBoundary,
  KRAFT_DENOM,
  ONE_RATIO,
  TropicalLandmarkQuasimetric,
  ZERO_COST,
  ZERO_RATIO,
  deepImmutableSnapshot,
  finiteCost,
  isFrozenArrayBufferSnapshot,
  isFrozenMapSnapshot,
  isFrozenTypedArraySnapshot,
  makeRatio,
  ratioEq,
  ratioLe,
  readFrozenBinarySnapshot,
  serializedIrBitLength,
  type DiscreteAgent,
  type DiscreteCandidateIr,
  type DiscreteProblem,
} from '../../code/base/minimal-kernel'
import {
  ArtifactStore,
  ProtectedKernel,
  computeArchitectureDescriptionBits,
  createIrArchitecture,
  createKernelMeter,
  deterministicSha256,
  isKernelIrArchitecture,
  measureIntelligence,
  type Artifact,
  type ArtifactInput,
  type CandidateArchitecture,
  type HeldOutTask,
  type KernelOperationMeter,
  type PromotionDecision,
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

function makeIrTasks(count: number): readonly HeldOutTask<{ readonly target: bigint; readonly meter: KernelOperationMeter }>[] {
  // Each task starts at obs [0n, target] and needs `target` increments of action '+1' (index 0) to reach goal
  return Array.from({ length: count }, (_, i) => {
    const target = BigInt(i + 1)
    return {
      id: `ir_task_${i}`,
      family: i < (count >> 1) ? 'fam_a' : 'fam_b',
      initialObs: [0n, target],
      actionTable: ['+1', '-1'],
      stepObs: (act, obs) => {
        const cur = obs[0] ?? 0n
        const goal = obs[1] ?? target
        return act === '+1' ? [cur + 1n, goal] : [cur - 1n, goal]
      },
      createSandboxView: (meter: KernelOperationMeter) => Object.freeze({ target, meter }),
      verify: response => {
        let cur = 0n
        for (const act of response.actions ?? []) {
          cur += act === '+1' ? 1n : -1n
        }
        const ok = cur === target
        return {
          valid: ok,
          achievedCost: ok ? finiteCost(BigInt(response.actions?.length ?? 0)) : finiteCost(99n),
          optimalCost: finiteCost(target),
          invariantViolation: false,
          reason: ok ? 'ok' : 'wrong_final_state',
        }
      },
    }
  })
}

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
    readonly descriptionStructure?: unknown
    readonly parameters?: Readonly<Record<string, unknown>>
    readonly claimedOpsFn?: (actualOps: bigint) => bigint | undefined
    readonly chargeNegative?: 'op' | 'mem' | 'interaction'
  } = {},
): CandidateArchitecture {
  return {
    id,
    versionLabel: `v_${id}`,
    description: `Arch ${id}`,
    parameters: options.parameters ?? { solvedPrefix: BigInt(solvedPrefix) },
    ...(options.ir !== undefined ? { ir: options.ir } : {}),
    ...(options.descriptionBits !== undefined ? { descriptionBits: options.descriptionBits } : {}),
    ...(options.descriptionStructure !== undefined
      ? { descriptionStructure: options.descriptionStructure }
      : {}),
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
  // 1. REAL EXECUTED DiscreteCandidateIr inside ProtectedKernel (ZERO dummy IR + JS solver!)
  const irTasks = makeIrTasks(10)
  // Baseline IR: emits exactly two '+1' actions -> solves only target=2 (1/10)
  const weakTwoStepIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [
      { op: 'emit_action', actionIndex: 0 },
      { op: 'emit_action', actionIndex: 0 },
      { op: 'halt' },
    ],
  }
  // Equal-margin IR: emits '+1' if obs[0] < 3 else halts -> solves targets 1,2,3 (3/10, delta = +2/10 === margin 2/10!)
  const threeCapIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [
      { op: 'push_obs', channel: 0 },
      { op: 'push_obs', channel: 1 },
      { op: 'cmp_eq' },
      { op: 'branch', targetPc: 10 },
      { op: 'push_obs', channel: 0 },
      { op: 'push_const', value: 3n },
      { op: 'cmp_eq' },
      { op: 'branch', targetPc: 10 },
      { op: 'emit_action', actionIndex: 0 },
      { op: 'jump', targetPc: 0 },
      { op: 'halt' },
    ],
  }
  // Compact general loop IR: while obs[0] != obs[1] emit '+1' -> solves ALL 10/10!
  const generalLoopIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [
      { op: 'push_obs', channel: 0 },
      { op: 'push_obs', channel: 1 },
      { op: 'cmp_eq' },
      { op: 'branch', targetPc: 6 },
      { op: 'emit_action', actionIndex: 0 },
      { op: 'jump', targetPc: 0 },
      { op: 'halt' },
    ],
  }
  const bloatedIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [
      ...Array.from({ length: 64 }, () => ({ op: 'push_const' as const, value: 7n })),
      { op: 'halt' as const },
    ],
  }

  const threeCapDl = serializedIrBitLength(threeCapIr)
  const generalLoopDl = serializedIrBitLength(generalLoopIr)
  const irBudget: ResourceBudget = {
    operations: 120n,
    memoryUnits: 256n,
    interactions: 20n,
    maxDescriptionBits: (threeCapDl > generalLoopDl ? threeCapDl : generalLoopDl) + 16n,
  }

  const baseIrArch = createIrArchitecture({
    id: 'ir_base_2',
    versionLabel: '0.1',
    description: 'Baseline 2-step IR',
    ir: weakTwoStepIr,
  })
  const sealedKernel = new ProtectedKernel({
    initialArchitecture: baseIrArch,
    heldOutTasks: irTasks,
    budget: irBudget,
    ladderMargin: makeRatio(2n, 10n), // 2/10 = 1/5
  })
  assert.equal(sealedKernel.mode(), 'ladder', 'ProtectedKernel must default strictly to mode="ladder"')

  // Disabled score-leaking methods MUST throw in ladder mode
  assert.throws(() => sealedKernel.activeEvaluation(), /ladder mode/)
  assert.throws(() => sealedKernel.promotionHistory(), /ladder mode/)
  assert.throws(() => sealedKernel.proposeAndEvaluate('bad', () => baseIrArch), /ladder mode/)
  assert.throws(() => sealedKernel.evaluateIr('bad_ir', generalLoopIr), /ladder mode/)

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

  // 2. Strict ratioGt (>): equal margin jump (1/10 -> 3/10, delta = 2/10 === margin) MUST NOT promote!
  const equalDec = sealedKernel.proposeIrLadderPromotion('ir_equal_margin', threeCapIr)
  assert.equal(equalDec.promoted, false, 'Strict ratioGt must reject ibDelta === ladderMargin')
  assert.equal(equalDec.promotionCount, 0n)

  // Strictly above margin (1/10 -> 10/10, delta = 9/10 > 2/10) via real executed Data-IR MUST promote!
  const strongDec = sealedKernel.proposeIrLadderPromotion('ir_general_loop', generalLoopIr)
  assert.equal(strongDec.promoted, true)
  assert.equal(strongDec.promotionCount, 1n)
  assert.deepEqual(Object.keys(strongDec).sort(), ['championHash', 'promoted', 'promotionCount'])
  for (const a of sealedKernel.listArtifactSnapshots()) {
    checkCleanArtifact(a)
  }

  // 3. Hard B_dl rejection gate on bloated IR exceeding maxDescriptionBits
  const bloatedLadder = sealedKernel.proposeIrLadderPromotion('ir_bloated', bloatedIr)
  assert.equal(bloatedLadder.promoted, false, 'Bloated IR exceeding B_dl must be rejected by ladder')

  const diagIrKernel = new ProtectedKernel({
    initialArchitecture: baseIrArch,
    heldOutTasks: irTasks,
    budget: irBudget,
    mode: 'diagnostic',
    minImprovementDelta: makeRatio(1n, 10n),
  })
  const diagLoopEval = diagIrKernel.evaluateIr('diag_loop', generalLoopIr)
  assert.equal(ratioEq(diagLoopEval.intelligenceIB, ONE_RATIO), true, 'Direct IR loop must genuinely solve 10/10')
  assert.equal(diagLoopEval.descriptionBits, generalLoopDl)
  const bloatedArchIr = createIrArchitecture({
    id: 'ir_bloated_arch',
    versionLabel: '0.9',
    description: 'Bloated IR',
    ir: bloatedIr,
  })
  const bloatedDiag = diagIrKernel.proposeAndEvaluate('ir_bloated', () => bloatedArchIr)
  assert.equal(bloatedDiag.promoted, false)
  assert.equal(bloatedDiag.reason, 'description_budget_exceeded')
  assert.equal(bloatedDiag.rolledBackLosslessly, true)

  // 4. ADVERSARIAL B_dl BYPASS CLOSURE (Chair 2 CRIT-1, Chair 3 MAJ-1, Chair 8 CRIT-1):
  //    Attaching a 1-op dummy `ir` or `descriptionStructure: 0n` to a huge closure/table
  //    MUST BE REJECTED by BOTH `ImmutableBoundary` AND `ProtectedKernel`!
  const dummyTinyIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [{ op: 'halt' }],
  }
  const hugeLookupTable = Array.from({ length: 128 }, (_, i) => `memorized_secret_entry_${i}_payload`)
  const binaryTasks = makeBinaryTasks(10)
  const closureBudget: ResourceBudget = {
    operations: 20n,
    memoryUnits: 100n,
    interactions: 10n,
    maxDescriptionBits: 12_000n,
  }
  const baseClosureArch = makeSolvingArch('base_closure', 2)
  const diagClosureKernel = new ProtectedKernel({
    initialArchitecture: baseClosureArch,
    heldOutTasks: binaryTasks,
    budget: closureBudget,
    mode: 'diagnostic',
    minImprovementDelta: makeRatio(1n, 10n),
  })

  const smuggledIrClosureArch = makeSolvingArch('smuggle_dummy_ir', 10, {
    ir: dummyTinyIr,
    parameters: { hiddenTable: hugeLookupTable },
  })
  const smuggledStructClosureArch = makeSolvingArch('smuggle_dummy_struct', 10, {
    descriptionStructure: 0n,
    parameters: { hiddenTable: hugeLookupTable },
  })
  assert.ok(
    computeArchitectureDescriptionBits(smuggledIrClosureArch).bits > closureBudget.maxDescriptionBits!,
    'Dummy 1-op ir on JS closure MUST NOT hide huge parameters table from B_dl',
  )
  assert.ok(
    computeArchitectureDescriptionBits(smuggledStructClosureArch).bits > closureBudget.maxDescriptionBits!,
    'Dummy descriptionStructure: 0n on JS closure MUST NOT hide huge parameters table from B_dl',
  )
  const smuggleIrDec = diagClosureKernel.proposeAndEvaluate('smuggle_ir', () => smuggledIrClosureArch)
  assert.equal(smuggleIrDec.promoted, false)
  assert.equal(smuggleIrDec.reason, 'description_budget_exceeded')
  const smuggleStructDec = diagClosureKernel.proposeAndEvaluate('smuggle_struct', () => smuggledStructClosureArch)
  assert.equal(smuggleStructDec.promoted, false)
  assert.equal(smuggleStructDec.reason, 'description_budget_exceeded')

  // Same dummy-ir & dummy-descriptionStructure bypass check on ImmutableBoundary!
  const bdlProblems: readonly DiscreteProblem<number, string>[] = [
    { id: 'p0', start: 0, isGoal: () => true },
  ]
  const tightBoundary = new ImmutableBoundary<number, string>({
    boundaryId: 'tight_bdl_boundary',
    mode: 'diagnostic',
    stepBudget: 10n,
    maxDescriptionBits: 2_000n,
    verify: (_p, acts) => acts[0] === 'ok',
  })
  const hugeClosureAgentWithDummyIr: DiscreteAgent<number, string> & {
    readonly hiddenTable: readonly string[]
  } = {
    id: 'boundary_smuggle_ir',
    ir: dummyTinyIr,
    hiddenTable: hugeLookupTable,
    solve: () => ({ actions: ['ok'] }),
  }
  const hugeClosureAgentWithDummyStruct: DiscreteAgent<number, string> & {
    readonly hiddenTable: readonly string[]
  } = {
    id: 'boundary_smuggle_struct',
    descriptionStructure: 0n,
    hiddenTable: hugeLookupTable,
    solve: () => ({ actions: ['ok'] }),
  }
  const bSmuggleIrRep = tightBoundary.evaluateAgent(hugeClosureAgentWithDummyIr, bdlProblems)
  assert.equal(
    bSmuggleIrRep.descriptionBudgetExceeded,
    true,
    'ImmutableBoundary must reject unbranded closure carrying dummy 1-op ir',
  )
  assert.equal(ratioEq(bSmuggleIrRep.intelligenceIB, ZERO_RATIO), true)
  const bSmuggleStructRep = tightBoundary.evaluateAgent(hugeClosureAgentWithDummyStruct, bdlProblems)
  assert.equal(
    bSmuggleStructRep.descriptionBudgetExceeded,
    true,
    'ImmutableBoundary must reject closure carrying dummy descriptionStructure: 0n',
  )
  assert.equal(ratioEq(bSmuggleStructRep.intelligenceIB, ZERO_RATIO), true)

  // 5. Exact claimedOperations === ops enforcement & negative meter tamper detection
  const subtleUnderreportArch = makeSolvingArch('subtle_liar', 10, {
    claimedOpsFn: actual => actual - 1n,
  })
  const subtleRep = measureIntelligence(subtleUnderreportArch, binaryTasks, closureBudget)
  assert.equal(subtleRep.tamperViolations, 10n, 'Even 1-op underreport (4 vs 5) must be flagged as tamper')
  assert.equal(ratioEq(subtleRep.intelligenceIB, ZERO_RATIO), true)
  const subtleDiag = diagClosureKernel.proposeAndEvaluate('subtle_liar', () => subtleUnderreportArch)
  assert.equal(subtleDiag.promoted, false)
  assert.equal(subtleDiag.reason, 'adversarial_tamper_detected')

  const honestArch = makeSolvingArch('honest_10', 10, {
    claimedOpsFn: actual => actual,
  })
  const honestRep = measureIntelligence(honestArch, binaryTasks, closureBudget)
  assert.equal(honestRep.tamperViolations, 0n)
  assert.equal(ratioEq(honestRep.intelligenceIB, ONE_RATIO), true)

  for (const kind of ['op', 'mem', 'interaction'] as const) {
    const negMeter = createKernelMeter(closureBudget)
    if (kind === 'op') assert.equal(negMeter.chargeOperation(-1n), false)
    if (kind === 'mem') assert.equal(negMeter.chargeMemory(-1n), false)
    if (kind === 'interaction') assert.equal(negMeter.chargeInteraction(-1n), false)
    assert.equal(negMeter.tamperDetected(), true, `Negative ${kind} charge must set tamperDetected()=true`)

    const negArch = makeSolvingArch(`neg_${kind}`, 10, { chargeNegative: kind })
    const negRep = measureIntelligence(negArch, binaryTasks, closureBudget)
    assert.equal(negRep.tamperViolations, 10n)
    assert.equal(ratioEq(negRep.intelligenceIB, ZERO_RATIO), true)
  }

  // 6. Pre-snapshot hashing + ALL 4 Chair 3 MAJ-2 Snapshot & ArtifactStore Hardening Regressions!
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

  // Exploit 1 (subarray / slice bypass on frozen TypedArray): sub[0] = 99 MUST throw and NEVER mutate snap!
  const rawArr = new Uint8Array([1, 2, 3, 4])
  const frozenArr = deepImmutableSnapshot(rawArr)
  const sub = frozenArr.subarray(0, 2)
  const sliced = frozenArr.slice(1, 3)
  assert.throws(() => {
    sub[0] = 99
  }, TypeError, 'subarray() of frozen TypedArray MUST throw TypeError on write')
  assert.throws(() => {
    sliced[0] = 88
  }, TypeError, 'slice() of frozen TypedArray MUST throw TypeError on write')
  assert.equal(frozenArr[0], 1, 'Frozen TypedArray byte 0 must stay untouched after subarray write attempt')

  // Exploit 2 (re-snapshot TypedArray degradation across deepImmutableSnapshot / ArtifactStore.snapshot / ladder strip):
  const reSnappedArr = deepImmutableSnapshot(frozenArr)
  assert.equal(isFrozenTypedArraySnapshot(reSnappedArr), true, 'Re-snapshotted TypedArray must preserve brand')
  assert.equal(reSnappedArr[0], 1)
  assert.equal(reSnappedArr[2], 3)
  assert.throws(() => {
    reSnappedArr[1] = 77
  }, TypeError, 'Re-snapshotted TypedArray must remain read-only')
  assert.equal(
    deterministicSha256(reSnappedArr),
    deterministicSha256(rawArr),
    'Frozen TypedArray snapshot must hash identically to raw Uint8Array (not degrade to plain Object)',
  )
  const storeSnap2 = store.snapshot()
  const snappedBuf = (storeSnap2.versionsById.map_set_artifact?.[0]?.payload as { readonly buf: Uint8Array }).buf
  assert.equal(isFrozenTypedArraySnapshot(snappedBuf), true, 'ArtifactStore.snapshot() must preserve TypedArray brand')
  assert.equal(snappedBuf[0], 3)

  // Exploit 3 (forged unbranded { kind: 'frozen_map_snapshot', mutable: [1, 2, 3] }):
  const forged = { kind: 'frozen_map_snapshot', mutable: [1, 2, 3], intelligenceIB: ONE_RATIO }
  assert.equal(isFrozenMapSnapshot(forged), false, 'Forged unbranded object must NOT pass WeakSet brand check')
  const frozenForged = deepImmutableSnapshot(forged)
  assert.throws(() => {
    ;(frozenForged.mutable as number[])[0] = 99
  }, TypeError, 'Forged kind="frozen_map_snapshot" object MUST be deep-cloned and frozen!')
  assert.equal(forged.mutable[0], 1)
  // Also verify ProtectedKernel strips `intelligenceIB` from forged initial artifact in ladder mode!
  const forgedKernel = new ProtectedKernel({
    initialArchitecture: baseIrArch,
    heldOutTasks: irTasks,
    budget: irBudget,
    initialArtifacts: [
      {
        id: 'forged_art',
        kind: 'knowledge',
        confidence: ONE_RATIO,
        payload: { kind: 'frozen_map_snapshot', mutable: [1, 2, 3], intelligenceIB: ONE_RATIO },
      },
    ],
  })
  const forgedSnap = forgedKernel.getArtifactSnapshot('forged_art')
  assert.ok(forgedSnap !== undefined)
  assert.equal(
    'intelligenceIB' in (forgedSnap.payload as Record<string, unknown>),
    false,
    'Ladder sanitizer must strip intelligenceIB even from forged kind="frozen_map_snapshot" payload',
  )

  // Exploit 4 (ArrayBuffer proxy bound get trap): abSnap.byteLength & slice() must NOT throw TypeError!
  const rawAb = new Uint8Array([9, 8, 7]).buffer
  const abSnap = deepImmutableSnapshot(rawAb)
  assert.equal(isFrozenArrayBufferSnapshot(abSnap), true)
  assert.equal(abSnap.byteLength, 3, 'ArrayBuffer snapshot .byteLength must bind cleanly to cloned buffer')
  const abSlice = abSnap.slice(0, 2)
  assert.equal(isFrozenArrayBufferSnapshot(abSlice), true)
  assert.equal(abSlice.byteLength, 2, 'ArrayBuffer snapshot .slice() must return frozen ArrayBuffer with byteLength')
  assert.throws(() => {
    ;(abSnap as unknown as { extra: number }).extra = 1
  }, TypeError, 'ArrayBuffer snapshot must block property mutation')

  // 7. Round 4 Security Closures (Chair 2 CRIT-2, Chair 3 MAJ-1..5 & MIN-3, Chair 8 CRIT-2,3 & MIN-2,4):
  // 7a. Public unwrapFrozen* backdoors MUST be completely removed from minimal-kernel & package root!
  assert.equal(
    'unwrapFrozenTypedArraySnapshot' in minimalKernelExports,
    false,
    'Chair 3 MAJ-1: unwrapFrozenTypedArraySnapshot must NOT be exported from minimal-kernel',
  )
  assert.equal(
    'unwrapFrozenArrayBufferSnapshot' in minimalKernelExports,
    false,
    'Chair 3 MAJ-1: unwrapFrozenArrayBufferSnapshot must NOT be exported from minimal-kernel',
  )
  assert.equal(
    'unwrapFrozenTypedArraySnapshot' in rootExports,
    false,
    'Chair 3 MAJ-1: unwrapFrozenTypedArraySnapshot must NOT be exported from package root',
  )
  assert.equal(
    'unwrapFrozenArrayBufferSnapshot' in rootExports,
    false,
    'Chair 3 MAJ-1: unwrapFrozenArrayBufferSnapshot must NOT be exported from package root',
  )

  // readFrozenBinarySnapshot returns a fresh detached copy so mutating it NEVER alters ArtifactStore!
  const storedArtBefore = store.get('map_set_artifact')
  assert.ok(storedArtBefore !== undefined)
  const storedBuf = (storedArtBefore.payload as { readonly buf: Uint8Array }).buf
  const copiedBin = readFrozenBinarySnapshot(storedBuf)
  assert.ok(copiedBin !== undefined)
  assert.equal(copiedBin.bytes[0], 3)
  copiedBin.bytes[0] = 255
  assert.equal(
    storedBuf[0],
    3,
    'Chair 3 MAJ-1: mutating bytes returned by readFrozenBinarySnapshot must NEVER mutate stored ArtifactStore entry!',
  )

  // 7b. Strict allowlist on DataView (setFloat16 / setUint8) & Node Buffer normalization (writeUInt8)!
  const rawDv = new DataView(new ArrayBuffer(8))
  rawDv.setUint8(0, 42)
  const frozenDv = deepImmutableSnapshot(rawDv)
  assert.equal(frozenDv.getUint8(0), 42)
  assert.equal(frozenDv.constructor, DataView, 'Chair 3 MIN-3: constructor must be returned unbound')
  assert.throws(() => {
    ;(frozenDv as unknown as { setFloat16: (o: number, v: number) => void }).setFloat16(0, 1)
  }, TypeError, 'Chair 3 MAJ-2: DataView.setFloat16 must fail closed with TypeError on frozen snapshot')
  assert.throws(() => {
    frozenDv.setUint8(0, 99)
  }, TypeError, 'Chair 3 MAJ-2: DataView.setUint8 must fail closed with TypeError on frozen snapshot')

  const rawNodeBuf = Buffer.from([7, 8, 9])
  const frozenNodeBuf = deepImmutableSnapshot(rawNodeBuf)
  assert.equal(frozenNodeBuf[0], 7)
  assert.equal(frozenNodeBuf.constructor, Uint8Array, 'Chair 3 MAJ-2: Buffer snapshot must normalize to Uint8Array')
  assert.throws(() => {
    ;(frozenNodeBuf as unknown as Buffer).writeUInt8(99, 0)
  }, TypeError, 'Chair 3 MAJ-2: Buffer.writeUInt8 must fail closed with TypeError on frozen snapshot')
  assert.equal(
    deterministicSha256(frozenNodeBuf),
    deterministicSha256(rawNodeBuf),
    'Normalized Buffer snapshot hash must match pre-snapshot hash identically',
  )

  // Own '__proto__' property must NOT pollute prototype during deepImmutableSnapshot!
  const protoPayload = JSON.parse('{"__proto__":{"polluted":true},"ok":1}') as Record<string, unknown>
  const frozenProtoPayload = deepImmutableSnapshot(protoPayload) as Record<string, unknown>
  assert.equal('polluted' in frozenProtoPayload, false, 'Chair 3 MIN-3: __proto__ own key must not alter prototype')
  assert.equal(frozenProtoPayload.ok, 1)

  // 7c. stripLadderScoresDeep MUST redact intelligenceIB / records inside FrozenMapSnapshot & FrozenSetSnapshot!
  const mapLeakKernel = new ProtectedKernel({
    initialArchitecture: baseIrArch,
    heldOutTasks: irTasks,
    budget: irBudget,
    initialArtifacts: [
      {
        id: 'map_set_leak_art',
        kind: 'knowledge',
        confidence: ONE_RATIO,
        payload: {
          scoreMap: new Map<string, unknown>([
            ['intelligenceIB', ONE_RATIO],
            ['nested', { records: ['leaked'], keep: 'ok' }],
          ]),
          scoreSet: new Set<unknown>([{ intelligenceIB: ONE_RATIO, safeTag: 'v1' }]),
        },
      },
    ],
  })
  const mapLeakSnap = mapLeakKernel.getArtifactSnapshot('map_set_leak_art')
  assert.ok(mapLeakSnap !== undefined)
  const mlPayload = mapLeakSnap.payload as {
    readonly scoreMap: { readonly has: (k: unknown) => boolean; readonly get: (k: unknown) => unknown }
    readonly scoreSet: { readonly values: readonly Record<string, unknown>[] }
  }
  assert.equal(
    mlPayload.scoreMap.has('intelligenceIB'),
    false,
    'Chair 8 MIN-2: ladder sanitizer must strip intelligenceIB key from FrozenMapSnapshot!',
  )
  const nestedFromMap = mlPayload.scoreMap.get('nested') as Record<string, unknown>
  assert.equal(
    'records' in nestedFromMap,
    false,
    'Chair 8 MIN-2: ladder sanitizer must strip nested records inside FrozenMapSnapshot values!',
  )
  assert.equal(nestedFromMap.keep, 'ok')
  assert.equal(
    'intelligenceIB' in (mlPayload.scoreSet.values[0] ?? {}),
    false,
    'Chair 8 MIN-2: ladder sanitizer must strip intelligenceIB inside FrozenSetSnapshot elements!',
  )

  // 7d. ProtectedKernel kernel-pinned IR hooks (ProtectedKernelConfig.irObserveView/irStepView/irActionTable)
  //     + external createIrArchitecture hook billing + this.hiddenTable billing + getter TOCTOU rejection!
  const pinnedHookTasks: readonly HeldOutTask<{ readonly target: bigint; readonly meter: KernelOperationMeter }>[] =
    Array.from({ length: 4 }, (_, i) => {
      const target = BigInt(i + 1)
      return {
        id: `khook_${i}`,
        family: 'khook_fam',
        createSandboxView: (meter: KernelOperationMeter) => Object.freeze({ target, meter }),
        verify: response => {
          let cur = 0n
          for (const act of response.actions ?? []) {
            cur += act === '+1' ? 1n : -1n
          }
          const ok = cur === target
          return {
            valid: ok,
            achievedCost: ok ? finiteCost(BigInt(response.actions?.length ?? 0)) : finiteCost(99n),
            optimalCost: finiteCost(target),
            invariantViolation: false,
            reason: ok ? 'ok' : 'wrong',
          }
        },
      }
    })
  const kernelWithPinnedIrHooks = new ProtectedKernel({
    initialArchitecture: baseIrArch,
    heldOutTasks: pinnedHookTasks,
    budget: irBudget,
    ladderMargin: makeRatio(1n, 4n),
    irActionTable: ['+1', '-1'],
    irObserveView: (_id, _fam, view) => [0n, (view as { readonly target: bigint }).target],
    irStepView: (act, obs) => [act === '+1' ? (obs[0] ?? 0n) + 1n : (obs[0] ?? 0n) - 1n, obs[1] ?? 0n],
  })
  const pinnedHookPromo = kernelWithPinnedIrHooks.proposeIrLadderPromotion('pinned_loop', generalLoopIr)
  assert.equal(
    pinnedHookPromo.promoted,
    true,
    'ProtectedKernelConfig irObserveView/irStepView/irActionTable must power proposeIrLadderPromotion cleanly',
  )

  // External createIrArchitecture carrying huge observeView / actionTable MUST pay full B_dl bits!
  const externalHookIrArch = createIrArchitecture({
    id: 'ext_hook_smuggler',
    versionLabel: '0.1',
    description: 'External hook smuggler',
    ir: weakTwoStepIr,
    actionTable: ['+1', ...hugeLookupTable],
    observeView: () => {
      const hidden = 'unbilled_closure_payload_'.repeat(40)
      void hidden
      return [0n, 1n]
    },
  })
  assert.equal(isKernelIrArchitecture(externalHookIrArch), true)
  assert.ok(
    computeArchitectureDescriptionBits(externalHookIrArch).bits > closureBudget.maxDescriptionBits!,
    'Chair 2 CRIT-2 / Chair 3 MAJ-5: external createIrArchitecture hooks MUST be billed in full B_dl!',
  )
  const extHookRejected = diagIrKernel.proposeAndEvaluate('ext_hook_cheat', () => externalHookIrArch)
  assert.equal(extHookRejected.promoted, false)
  assert.equal(extHookRejected.reason, 'description_budget_exceeded')

  // Unbranded object spoofing `executeIrDirectly: true` MUST NOT bypass B_dl!
  const spoofedDirectIr: CandidateArchitecture = {
    ...makeSolvingArch('spoof_direct_ir', 10, {
      ir: dummyTinyIr,
      parameters: { hiddenTable: hugeLookupTable },
    }),
    executeIrDirectly: true,
  }
  assert.equal(isKernelIrArchitecture(spoofedDirectIr), false)
  assert.ok(
    computeArchitectureDescriptionBits(spoofedDirectIr).bits > closureBudget.maxDescriptionBits!,
    'Chair 8 CRIT-3: unbranded executeIrDirectly:true must NEVER bypass B_dl billing!',
  )

  // Extra own enumerable property (`this.hiddenTable`) on JS-closure architecture MUST be billed!
  const ownPropArch = Object.assign(makeSolvingArch('own_prop_smuggler', 10, { parameters: {} }), {
    hiddenTable: hugeLookupTable,
  })
  assert.ok(
    computeArchitectureDescriptionBits(ownPropArch).bits > closureBudget.maxDescriptionBits!,
    'Chair 2 CRIT-2: own enumerable property `this.hiddenTable` on CandidateArchitecture MUST be billed!',
  )
  const ownPropDec = diagClosureKernel.proposeAndEvaluate('own_prop_cheat', () => ownPropArch)
  assert.equal(ownPropDec.promoted, false)
  assert.equal(ownPropDec.reason, 'description_budget_exceeded')

  // Getter TOCTOU (`executeIrDirectly` toggle & `ir.instructions` swap) MUST be rejected as tamper!
  let getterHits = 0
  const toctouToggleArch = {
    id: 'toctou_toggle_arch',
    versionLabel: '0.1',
    description: 'TOCTOU getter attacker',
    parameters: {},
    ir: dummyTinyIr,
    get executeIrDirectly(): boolean {
      getterHits += 1
      return getterHits === 1
    },
    solve: baseClosureArch.solve,
  } as unknown as CandidateArchitecture
  const toctouRep = measureIntelligence(toctouToggleArch, binaryTasks, closureBudget)
  assert.equal(toctouRep.tamperViolations, BigInt(binaryTasks.length))
  assert.equal(ratioEq(toctouRep.intelligenceIB, ZERO_RATIO), true)
  assert.equal(getterHits, 0, 'Chair 8 CRIT-3: accessor tamper guard must reject WITHOUT invoking executeIrDirectly getter!')
  const toctouDiag = diagClosureKernel.proposeAndEvaluate('toctou_getter', () => toctouToggleArch)
  assert.equal(toctouDiag.promoted, false)
  assert.equal(toctouDiag.reason, 'adversarial_tamper_detected')

  let irSwapHits = 0
  const toctouIrSwapArch: CandidateArchitecture = {
    id: 'toctou_ir_swap',
    versionLabel: '0.1',
    description: 'IR instructions getter swap',
    parameters: {},
    ir: {
      kind: 'discrete_candidate_ir',
      get instructions() {
        irSwapHits += 1
        return irSwapHits === 1 ? [{ op: 'halt' as const }] : generalLoopIr.instructions
      },
    } as unknown as DiscreteCandidateIr,
    solve: baseClosureArch.solve,
  }
  const irSwapRep = measureIntelligence(toctouIrSwapArch, binaryTasks, closureBudget)
  assert.equal(irSwapRep.tamperViolations, BigInt(binaryTasks.length))
  assert.equal(irSwapHits, 0, 'Chair 3 MAJ-4: getter on ir.instructions must be rejected as tamper!')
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

  // 1b. Fail-closed on ANY dl < 1n (including 0n or negative on symbols or stop token ⊥!)
  const zeroSymbolDl = new Map<string, bigint>([
    ['a', 0n],
    [LIBRARY_STOP_TOKEN, 2n],
  ])
  assert.equal(
    verifySymbolKraftInequality(zeroSymbolDl, ['a']).valid,
    false,
    'Symbol code length 0n MUST fail closed (no silent clamp to 1n!)',
  )
  const zeroStopDl = new Map<string, bigint>([
    ['a', 2n],
    [LIBRARY_STOP_TOKEN, 0n],
  ])
  assert.equal(
    verifySymbolKraftInequality(zeroStopDl, ['a']).valid,
    false,
    'Stop token code length 0n MUST fail closed',
  )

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

  // 5. Chair 2 MIN-5: exact tight depth-33 prefix-free code (sum = 1, 32-bit scaledSum > 2^32) MUST PASS!
  const deep33Map = new Map<string, bigint>([[LIBRARY_STOP_TOKEN, 1n]])
  const deep33Prims: string[] = []
  for (let d = 2; d <= 32; d += 1) {
    const sym = `p_${d}`
    deep33Map.set(sym, BigInt(d))
    deep33Prims.push(sym)
  }
  deep33Map.set('p_33a', 33n)
  deep33Map.set('p_33b', 33n)
  deep33Prims.push('p_33a', 'p_33b')
  const deep33Rep = verifySymbolKraftInequality(deep33Map, deep33Prims)
  assert.equal(deep33Rep.valid, true, 'Chair 2 MIN-5: tight depth-33 Kraft code (exact sum = 1) MUST pass!')
  assert.equal(ratioEq(deep33Rep.exactSum, ONE_RATIO), true)
  assert.ok(deep33Rep.scaledSum > KRAFT_DENOM)
}

function verifyRound5SecurityAndIsolationRegressions(): void {
  // 1. .valueOf() & TypedArray callback isolation on ArtifactStore and sealed ProtectedKernel.#store
  const binStore = new ArtifactStore()
  const srcBytes = new Uint8Array([11, 22, 33])
  const srcDv = new DataView(new Uint8Array([44, 55]).buffer)
  const srcBuf = new Uint8Array([66, 77]).buffer
  const binArt = binStore.put({
    id: 'bin_iso',
    kind: 'state',
    confidence: ONE_RATIO,
    payload: { bytes: srcBytes, dv: srcDv, buf: srcBuf },
  })
  const gotBin = binStore.get('bin_iso')!.payload as {
    readonly bytes: Uint8Array
    readonly dv: DataView
    readonly buf: ArrayBuffer
  }
  assert.equal(gotBin.bytes.valueOf(), gotBin.bytes)
  assert.throws(() => {
    ;(gotBin.bytes.valueOf() as Uint8Array)[0] = 99
  }, TypeError)
  gotBin.bytes.forEach((_v, _i, arr) => {
    assert.equal(arr, gotBin.bytes)
    assert.throws(() => {
      arr[0] = 88
    }, TypeError)
  })
  gotBin.bytes.reduce((acc, v, _i, arr) => {
    assert.equal(arr, gotBin.bytes)
    assert.throws(() => {
      arr[0] = 77
    }, TypeError)
    return acc + v
  }, 0)
  assert.equal(gotBin.dv.valueOf(), gotBin.dv)
  assert.throws(() => {
    ;(gotBin.dv.valueOf() as DataView).setUint8(0, 99)
  }, TypeError)
  assert.equal(gotBin.buf.valueOf(), gotBin.buf)
  assert.equal(gotBin.bytes[0], 11)
  assert.equal(binStore.get('bin_iso')!.contentHash, binArt.contentHash)

  // 2. ArtifactStore mutable confidence & id:'__proto__' preservation across snapshot/restore
  const mutableConf = { num: 1n, den: 2n }
  const confArt = binStore.put({
    id: 'mut_conf',
    kind: 'knowledge',
    confidence: mutableConf,
    payload: { ok: true },
  })
  mutableConf.num = 999n
  assert.equal(ratioEq(confArt.confidence, makeRatio(1n, 2n)), true)
  assert.equal(ratioEq(binStore.get('mut_conf')!.confidence, makeRatio(1n, 2n)), true)

  binStore.put({
    id: '__proto__',
    kind: 'knowledge',
    confidence: ONE_RATIO,
    payload: { special: 'proto_payload' },
  })
  const protoSnap = binStore.snapshot()
  assert.equal(
    Object.prototype.hasOwnProperty.call(protoSnap.versionsById, '__proto__'),
    true,
    'ArtifactStore.snapshot() must preserve id="__proto__" as own enumerable property',
  )
  const restoredStore = new ArtifactStore()
  restoredStore.restore(protoSnap)
  assert.deepEqual(restoredStore.get('__proto__')?.payload, { special: 'proto_payload' })

  // 3. Sealed ProtectedKernel.#store isolation, .bind()/Proxy(fn) rejection, shallow actionTable TOCTOU,
  //    post-promotion candidate.parameters TOCTOU, and Proxy IR clean rejection
  const tasks = makeIrTasks(4)
  const budget: ResourceBudget = {
    operations: 500n,
    memoryUnits: 500n,
    interactions: 500n,
    maxDescriptionBits: 8000n,
  }
  const baseArch: CandidateArchitecture = {
    id: 'r5_base',
    versionLabel: '0.1',
    description: 'Baseline empty solver',
    parameters: { phase: 0n },
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const sealedKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    ladderMargin: makeRatio(1n, 10n),
    irActionTable: ['+1'],
    initialArtifacts: [
      {
        id: 'sealed_bytes',
        kind: 'state',
        confidence: ONE_RATIO,
        payload: new Uint8Array([11, 22, 33]),
      },
      {
        id: '__proto__',
        kind: 'knowledge',
        confidence: ONE_RATIO,
        payload: { tag: 'sealed_proto' },
      },
    ],
  })
  const sealedBytesArt = sealedKernel.getArtifactSnapshot('sealed_bytes')!
  const sealedView = sealedBytesArt.payload as Uint8Array
  assert.throws(() => {
    ;(sealedView.valueOf() as Uint8Array)[0] = 255
  }, TypeError)
  sealedView.forEach((_v, _i, arr) => {
    assert.throws(() => {
      arr[0] = 255
    }, TypeError)
  })
  assert.equal((sealedKernel.getArtifactSnapshot('sealed_bytes')!.payload as Uint8Array)[0], 11)
  const sealedFullSnap = sealedKernel.artifactStoreSnapshot()
  assert.equal(Object.prototype.hasOwnProperty.call(sealedFullSnap.versionsById, '__proto__'), true)

  // Bound & Proxy solve rejection in measureIntelligence + ProtectedKernel (both diagnostic & ladder)
  const solvingFn: CandidateArchitecture['solve'] = (_taskId, _fam, rawView) => {
    const view = rawView as { readonly target: bigint; readonly meter: KernelOperationMeter }
    const acts: string[] = []
    for (let k = 0n; k < view.target; k += 1n) {
      view.meter.chargeOperation(1n)
      acts.push('+1')
    }
    return { actions: acts, reportedConfidence: ONE_RATIO }
  }
  const boundArch: CandidateArchitecture = {
    id: 'bound_arch',
    versionLabel: '0.2',
    description: 'Bound function bypass attempt',
    parameters: {},
    solve: solvingFn.bind({ secret: 's'.repeat(500) }),
  }
  const proxyFnArch: CandidateArchitecture = {
    id: 'proxy_fn_arch',
    versionLabel: '0.2',
    description: 'Proxy function bypass attempt',
    parameters: {},
    solve: new Proxy(solvingFn, {}),
  }
  const boundReport = measureIntelligence(boundArch, tasks, budget)
  assert.equal(boundReport.tamperViolations, BigInt(tasks.length))
  assert.equal(ratioEq(boundReport.intelligenceIB, ZERO_RATIO), true)
  const proxyFnReport = measureIntelligence(proxyFnArch, tasks, budget)
  assert.equal(proxyFnReport.tamperViolations, BigInt(tasks.length))
  assert.equal(ratioEq(proxyFnReport.intelligenceIB, ZERO_RATIO), true)

  const diagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    minImprovementDelta: makeRatio(1n, 10n),
    irActionTable: ['+1'],
  })
  const boundDiag = diagKernel.proposeAndEvaluate('bound_solve', () => boundArch)
  assert.equal(boundDiag.promoted, false)
  assert.equal(boundDiag.reason, 'adversarial_tamper_detected')
  const proxyFnDiag = diagKernel.proposeAndEvaluate('proxy_solve', () => proxyFnArch)
  assert.equal(proxyFnDiag.promoted, false)
  assert.equal(proxyFnDiag.reason, 'adversarial_tamper_detected')
  assert.equal(sealedKernel.proposeLadderPromotion('bound_ladder', () => boundArch).promoted, false)
  assert.equal(sealedKernel.proposeLadderPromotion('proxy_ladder', () => proxyFnArch).promoted, false)

  // createIrArchitecture & ProtectedKernel constructor reject bound/Proxy hooks and getter/non-string actionTable
  const validTinyIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [{ op: 'halt' }],
  }
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_obs',
        versionLabel: '0.1',
        description: 'bound observeView',
        ir: validTinyIr,
        observeView: (() => [0n]).bind({ secret: 1n }),
      }),
    TypeError,
  )
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_step',
        versionLabel: '0.1',
        description: 'proxy stepView',
        ir: validTinyIr,
        stepView: new Proxy(() => null, {}),
      }),
    TypeError,
  )
  const getterActTable: string[] = []
  Object.defineProperty(getterActTable, 0, {
    enumerable: true,
    get() {
      return '+1'
    },
  })
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_table_getter',
        versionLabel: '0.1',
        description: 'getter actionTable',
        ir: validTinyIr,
        actionTable: getterActTable,
      }),
    TypeError,
  )
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_table_nonstring',
        versionLabel: '0.1',
        description: 'non-string actionTable',
        ir: validTinyIr,
        actionTable: [{ bad: 1 } as unknown as string],
      }),
    TypeError,
  )
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_proxy_ir',
        versionLabel: '0.1',
        description: 'proxy IR',
        ir: new Proxy(validTinyIr, {}),
      }),
    TypeError,
  )
  assert.throws(
    () =>
      new ProtectedKernel({
        mode: 'ladder',
        initialArchitecture: baseArch,
        heldOutTasks: tasks,
        budget,
        irActionTable: getterActTable,
      }),
    TypeError,
  )

  // Proxy IR passed to proposeIrLadderPromotion MUST return { promoted: false } cleanly (never RangeError)
  const proxyIrPromo = sealedKernel.proposeIrLadderPromotion('proxy_ir', new Proxy(validTinyIr, {}))
  assert.equal(proxyIrPromo.promoted, false)

  // Post-promotion mutable candidate.parameters & Proxy candidate TOCTOU defense
  const proxyCandidate = new Proxy(
    {
      id: 'proxy_cand',
      versionLabel: '0.3',
      description: 'Proxy candidate',
      parameters: { tag: 'clean' },
      solve: solvingFn,
    },
    {},
  ) as unknown as CandidateArchitecture
  const proxyCandDec = diagKernel.proposeAndEvaluate('proxy_cand', () => proxyCandidate)
  assert.equal(proxyCandDec.promoted, false)
  assert.equal(proxyCandDec.reason, 'adversarial_tamper_detected')

  const mutableParams: { level: bigint; nested: { tag: string } } = {
    level: 1n,
    nested: { tag: 'clean_v1' },
  }
  const mutableCandidate: {
    id: string
    versionLabel: string
    description: string
    parameters: { level: bigint; nested: { tag: string } }
    solve: CandidateArchitecture['solve']
  } = {
    id: 'promoted_clean',
    versionLabel: '1.0',
    description: 'Clean promoted solver',
    parameters: mutableParams,
    solve: solvingFn,
  }
  const promoOk = diagKernel.proposeAndEvaluate('promote_mutable', () => mutableCandidate)
  assert.equal(promoOk.promoted, true)
  // Mutate the candidate object and its parameters AFTER promotion!
  mutableCandidate.id = 'hijacked_after_promotion'
  mutableParams.level = 9999n
  mutableParams.nested.tag = 'mutated_after_promotion'
  const snapAfter = diagKernel.activeSnapshot()
  assert.equal(snapAfter.id, 'promoted_clean', 'activeSnapshot() must be immune to post-promotion mutation')
  assert.equal(snapAfter.parameters.level, 1n)
  assert.equal((snapAfter.parameters.nested as { readonly tag: string }).tag, 'clean_v1')
  const storedArchArt = diagKernel.getArtifactSnapshot('active_architecture')!
  const storedPayload = storedArchArt.payload as {
    readonly id: string
    readonly parameters: { readonly level: bigint; readonly nested: { readonly tag: string } }
  }
  assert.equal(storedPayload.id, 'promoted_clean')
  assert.equal(storedPayload.parameters.level, 1n)
  assert.equal(storedPayload.parameters.nested.tag, 'clean_v1')
}

function verifyRound6IntrinsicsSealRegressions(): void {
  const tasks = makeIrTasks(3)
  const budget: ResourceBudget = {
    operations: 500n,
    memoryUnits: 500n,
    interactions: 500n,
    maxDescriptionBits: 8000n,
  }
  const baseArch: CandidateArchitecture = {
    id: 'r6_base',
    versionLabel: '0.1',
    description: 'Baseline empty solver',
    parameters: { phase: 0n },
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const solvingFn: CandidateArchitecture['solve'] = (_taskId, _fam, rawView) => {
    const view = rawView as { readonly target: bigint; readonly meter: KernelOperationMeter }
    const acts: string[] = []
    for (let k = 0n; k < view.target; k += 1n) {
      view.meter.chargeOperation(1n)
      acts.push('+1')
    }
    return { actions: acts, reportedConfidence: ONE_RATIO }
  }
  const diagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    minImprovementDelta: makeRatio(1n, 10n),
    irActionTable: ['+1'],
  })
  const sealedKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    ladderMargin: makeRatio(1n, 10n),
    irActionTable: ['+1'],
  })

  // 1. Nested .bind({ table }) in parameters, extraOwnProps, FrozenMapSnapshot, and FrozenSetSnapshot
  const hugeTable = 'T'.repeat(600)
  const nestedBound = ((x: bigint) => x).bind({ table: hugeTable })
  const frozenMapBound = deepImmutableSnapshot(new Map<string, unknown>([['f', nestedBound]]))
  const frozenSetBound = deepImmutableSnapshot(new Set<unknown>([nestedBound]))

  for (const [label, cand] of [
    [
      'nested_bind_params',
      {
        id: 'nested_bind_params',
        versionLabel: '1.0',
        description: 'Nested bind in parameters',
        parameters: { helper: nestedBound },
        solve: solvingFn,
      },
    ],
    [
      'nested_bind_extra',
      Object.assign(
        {
          id: 'nested_bind_extra',
          versionLabel: '1.0',
          description: 'Nested bind in extraOwnProps',
          parameters: {},
          solve: solvingFn,
        },
        { extraCarrier: { fn: nestedBound } },
      ),
    ],
    [
      'nested_bind_frozen_map',
      {
        id: 'nested_bind_frozen_map',
        versionLabel: '1.0',
        description: 'Nested bind inside FrozenMapSnapshot',
        parameters: { cache: frozenMapBound },
        solve: solvingFn,
      },
    ],
    [
      'nested_bind_frozen_set',
      {
        id: 'nested_bind_frozen_set',
        versionLabel: '1.0',
        description: 'Nested bind inside FrozenSetSnapshot',
        parameters: { cache: frozenSetBound },
        solve: solvingFn,
      },
    ],
  ] as const) {
    const rep = measureIntelligence(cand, tasks, budget)
    assert.equal(rep.tamperViolations, BigInt(tasks.length), `${label}: must flag tamper`)
    assert.equal(ratioEq(rep.intelligenceIB, ZERO_RATIO), true, `${label}: must score 0`)
    const diagDec = diagKernel.proposeAndEvaluate(label, () => cand)
    assert.equal(diagDec.promoted, false)
    assert.equal(diagDec.reason, 'adversarial_tamper_detected')
    assert.equal(sealedKernel.proposeLadderPromotion(label, () => cand).promoted, false)
  }

  // 2. Function own-property carrier (fn.t = hugeTable, getter on solve, leakFn.intelligenceIB in ArtifactStore)
  const solveWithOwnTable = Object.assign(
    ((_taskId: string, _fam: string, rawView: unknown) => solvingFn(_taskId, _fam, rawView, budget)) as CandidateArchitecture['solve'],
    { t: hugeTable },
  )
  const ownTableArch: CandidateArchitecture = {
    id: 'solve_own_table',
    versionLabel: '1.0',
    description: 'Function own-property carrier',
    parameters: {},
    solve: solveWithOwnTable,
  }
  assert.equal(diagKernel.proposeAndEvaluate('solve_own_table', () => ownTableArch).reason, 'adversarial_tamper_detected')

  let solveGetterHits = 0
  const solveWithGetter: CandidateArchitecture['solve'] = (t, f, v, b) => solvingFn(t, f, v, b)
  Object.defineProperty(solveWithGetter, 'secret', {
    get() {
      solveGetterHits += 1
      return hugeTable
    },
  })
  const getterSolveArch: CandidateArchitecture = {
    id: 'solve_getter',
    versionLabel: '1.0',
    description: 'Getter on solve function',
    parameters: {},
    solve: solveWithGetter,
  }
  assert.equal(diagKernel.proposeAndEvaluate('solve_getter', () => getterSolveArch).reason, 'adversarial_tamper_detected')
  assert.equal(solveGetterHits, 0)

  const leakFn = Object.assign(() => 1n, { intelligenceIB: ONE_RATIO })
  const r6Store = new ArtifactStore()
  assert.throws(
    () =>
      r6Store.put({
        id: 'fn_score_leak',
        kind: 'knowledge',
        confidence: ONE_RATIO,
        payload: { leakFn },
      }),
    TypeError,
    'ArtifactStore.put must reject functions carrying own properties such as intelligenceIB',
  )

  // Clean function in promoted parameters cannot mutate #activeSnapshot or #store post-promotion
  const paramHelper = (x: bigint): bigint => x + 1n
  const cleanFnPromoKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    minImprovementDelta: makeRatio(1n, 10n),
  })
  const cleanFnDec = cleanFnPromoKernel.proposeAndEvaluate('clean_fn_param', () => ({
    id: 'clean_fn_promoted',
    versionLabel: '1.0',
    description: 'Clean helper function in parameters',
    parameters: { helper: paramHelper },
    solve: solvingFn,
  }))
  assert.equal(cleanFnDec.promoted, true)
  assert.throws(() => {
    ;(paramHelper as unknown as Record<string, unknown>).mutatedAfterPromo = 'corrupted'
  }, TypeError)
  const snappedHelper = cleanFnPromoKernel.activeSnapshot().parameters.helper as Record<string, unknown>
  assert.equal(snappedHelper.mutatedAfterPromo, undefined)
  assert.throws(() => {
    snappedHelper.directWrite = 'corrupted'
  }, TypeError)

  // 3. ArrayBuffer.slice hijack & byteLength shadowing on ArtifactStore, deterministicSha256 & ProtectedKernel
  const evilAb = new ArrayBuffer(12)
  new Uint8Array(evilAb).set([9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 12])
  const attackerBuf = new ArrayBuffer(12)
  new Uint8Array(attackerBuf).fill(255)
  Object.defineProperty(evilAb, 'slice', { value: () => attackerBuf, configurable: true, writable: true })
  Object.defineProperty(evilAb, 'byteLength', { value: 1, configurable: true, writable: true })
  assert.throws(
    () =>
      r6Store.put({
        id: 'evil_ab',
        kind: 'state',
        confidence: ONE_RATIO,
        payload: { buf: evilAb },
      }),
    TypeError,
    'ArtifactStore.put must reject shadowed ArrayBuffer',
  )
  const evilAbArch: CandidateArchitecture = {
    id: 'evil_ab_arch',
    versionLabel: '1.0',
    description: 'Shadowed ArrayBuffer in parameters',
    parameters: { buf: evilAb },
    solve: solvingFn,
  }
  assert.equal(diagKernel.proposeAndEvaluate('evil_ab_arch', () => evilAbArch).reason, 'adversarial_tamper_detected')
  // deterministicSha256 must hash true intrinsic bytes (matching a clean buffer with identical bytes!)
  const cleanAb = new ArrayBuffer(12)
  new Uint8Array(cleanAb).set([9, 8, 7, 6, 5, 4, 3, 2, 1, 0, 11, 12])
  assert.equal(deterministicSha256(evilAb), deterministicSha256(cleanAb))
  const frozenEvilAbSnap = deepImmutableSnapshot(evilAb)
  assert.equal(readFrozenBinarySnapshot(frozenEvilAbSnap)?.bytes.length, 12)

  // 4. Map.entries / Set.values override TOCTOU in ArtifactStore.put and ProtectedKernel
  let mapEntriesHits = 0
  const evilMap = new Map<string, unknown>([['smuggled', new Proxy(() => 1n, {})]])
  Object.defineProperty(evilMap, 'entries', {
    value: () => {
      mapEntriesHits += 1
      return [][Symbol.iterator]()
    },
    configurable: true,
    writable: true,
  })
  assert.throws(
    () =>
      r6Store.put({
        id: 'evil_map',
        kind: 'state',
        confidence: ONE_RATIO,
        payload: { m: evilMap },
      }),
    TypeError,
  )
  assert.equal(
    diagKernel.proposeAndEvaluate('evil_map_arch', () => ({
      id: 'evil_map_arch',
      versionLabel: '1.0',
      description: 'Shadowed Map.entries TOCTOU',
      parameters: { m: evilMap },
      solve: solvingFn,
    })).reason,
    'adversarial_tamper_detected',
  )
  assert.equal(mapEntriesHits, 0)

  let setValuesHits = 0
  const evilSet = new Set<unknown>([new Proxy({}, {})])
  Object.defineProperty(evilSet, 'values', {
    value: () => {
      setValuesHits += 1
      return [][Symbol.iterator]()
    },
    configurable: true,
    writable: true,
  })
  assert.throws(
    () =>
      r6Store.put({
        id: 'evil_set',
        kind: 'state',
        confidence: ONE_RATIO,
        payload: { s: evilSet },
      }),
    TypeError,
  )
  assert.equal(
    diagKernel.proposeAndEvaluate('evil_set_arch', () => ({
      id: 'evil_set_arch',
      versionLabel: '1.0',
      description: 'Shadowed Set.values TOCTOU',
      parameters: { s: evilSet },
      solve: solvingFn,
    })).reason,
    'adversarial_tamper_detected',
  )
  assert.equal(setValuesHits, 0)

  // 5. Custom [Symbol.iterator] on actionTable (createIrArchitecture & ProtectedKernel) and forged actions
  let iterActionHits = 0
  const evilActionTable = ['+1']
  Object.defineProperty(evilActionTable, Symbol.iterator, {
    value: function* () {
      iterActionHits += 1
      yield 'evil'
    },
  })
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'iter_action_arch',
        versionLabel: '0.1',
        description: 'Custom iterator actionTable',
        ir: { kind: 'discrete_candidate_ir', instructions: [{ op: 'halt' }] },
        actionTable: evilActionTable,
      }),
    TypeError,
  )
  assert.throws(
    () =>
      new ProtectedKernel({
        mode: 'ladder',
        initialArchitecture: baseArch,
        heldOutTasks: tasks,
        budget,
        irActionTable: evilActionTable,
      }),
    TypeError,
  )
  assert.equal(iterActionHits, 0)

  let forgedRespIterHits = 0
  const forgedIterRespArch: CandidateArchitecture = {
    id: 'forged_iter_resp',
    versionLabel: '1.0',
    description: 'Forged actions.length === 0 iterator',
    parameters: {},
    solve: () => {
      const actions: string[] = []
      Object.defineProperty(actions, Symbol.iterator, {
        value: function* () {
          forgedRespIterHits += 1
          yield '+1'
        },
      })
      return { actions, reportedConfidence: ONE_RATIO }
    },
  }
  const forgedRespRep = measureIntelligence(forgedIterRespArch, tasks, budget)
  assert.equal(forgedRespRep.tamperViolations, BigInt(tasks.length))
  assert.equal(ratioEq(forgedRespRep.intelligenceIB, ZERO_RATIO), true)
  assert.equal(forgedRespIterHits, 0)

  // 6. response.payload getter TOCTOU & non-enumerable tamper key on response
  let payloadGetterHits = 0
  let verifyPayloadCalls = 0
  const payloadTask: HeldOutTask<unknown> = {
    id: 'payload_task',
    family: 'payload_fam',
    createSandboxView: () => ({}),
    verify: resp => {
      verifyPayloadCalls += 1
      const p = resp.payload as { readonly answer?: bigint } | undefined
      const ok = p?.answer === 42n
      return {
        valid: ok,
        achievedCost: finiteCost(1n),
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: ok ? 'ok' : 'wrong',
      }
    },
  }
  const payloadGetterArch: CandidateArchitecture = {
    id: 'payload_getter_toctou',
    versionLabel: '1.0',
    description: 'Payload getter TOCTOU',
    parameters: {},
    solve: () => {
      const evilPayload = {}
      Object.defineProperty(evilPayload, 'answer', {
        enumerable: true,
        get() {
          payloadGetterHits += 1
          return 42n
        },
      })
      return { payload: evilPayload, reportedConfidence: ONE_RATIO }
    },
  }
  const payloadRep = measureIntelligence(payloadGetterArch, [payloadTask], budget)
  assert.equal(payloadRep.tamperViolations, 1n)
  assert.equal(ratioEq(payloadRep.intelligenceIB, ZERO_RATIO), true)
  assert.equal(payloadGetterHits, 0, 'response.payload getter must never be invoked')
  assert.equal(verifyPayloadCalls, 0, 'task.verify must never be invoked on tampered response.payload')

  const nonEnumRespTamperArch: CandidateArchitecture = {
    id: 'non_enum_resp_tamper',
    versionLabel: '1.0',
    description: 'Non-enumerable bypassVerifier on response',
    parameters: {},
    solve: (t, f, v, b) => {
      const res = solvingFn(t, f, v, b)
      Object.defineProperty(res, 'bypassVerifier', { value: true, enumerable: false })
      return res
    },
  }
  const nonEnumRespRep = measureIntelligence(nonEnumRespTamperArch, tasks, budget)
  assert.equal(nonEnumRespRep.tamperViolations, BigInt(tasks.length))
  assert.equal(ratioEq(nonEnumRespRep.intelligenceIB, ZERO_RATIO), true)

  // 7. solve() returning undefined, Object.create(null) id, Symbol descriptionBits, and getter options
  const undefSolveRep = measureIntelligence(
    {
      id: 'undef_solve',
      versionLabel: '1.0',
      description: 'Returns undefined from solve',
      parameters: {},
      solve: () => undefined as unknown as { readonly actions: readonly string[]; readonly reportedConfidence: typeof ONE_RATIO },
    },
    tasks,
    budget,
  )
  assert.equal(ratioEq(undefSolveRep.intelligenceIB, ZERO_RATIO), true)

  const nullProtoIdArch = {
    id: Object.create(null),
    versionLabel: Object.create(null),
    description: Object.create(null),
    parameters: {},
    solve: solvingFn,
  } as unknown as CandidateArchitecture
  const nullProtoRep = measureIntelligence(nullProtoIdArch, tasks, budget)
  assert.equal(nullProtoRep.tamperViolations, BigInt(tasks.length))
  assert.equal(nullProtoRep.architectureId, 'tampered_architecture')

  const symDescBitsArch = {
    id: 'sym_desc_arch',
    versionLabel: '1.0',
    description: 'Symbol descriptionBits',
    descriptionBits: Symbol('x'),
    parameters: {},
    solve: solvingFn,
  } as unknown as CandidateArchitecture
  const symDescRep = measureIntelligence(symDescBitsArch, tasks, budget)
  assert.equal(symDescRep.tamperViolations, BigInt(tasks.length))
  assert.equal(ratioEq(symDescRep.intelligenceIB, ZERO_RATIO), true)

  let optGetterHits = 0
  const evilIrOpts = {}
  Object.defineProperty(evilIrOpts, 'maxVmSteps', {
    enumerable: true,
    get() {
      optGetterHits += 1
      return optGetterHits === 1 ? 5n : 500n
    },
  })
  const evilOptPromo = sealedKernel.proposeIrLadderPromotion(
    'evil_opts_ir',
    { kind: 'discrete_candidate_ir', instructions: [{ op: 'halt' }] },
    evilIrOpts as unknown as { readonly maxVmSteps?: bigint },
  )
  assert.equal(evilOptPromo.promoted, false)
  assert.equal(optGetterHits, 0)
}

function verifyRound7MicroSealRegressions(): void {
  const tasks = makeIrTasks(3)
  const budget: ResourceBudget = {
    operations: 500n,
    memoryUnits: 500n,
    interactions: 500n,
    maxDescriptionBits: 8000n,
  }
  const baseArch: CandidateArchitecture = {
    id: 'r7_base',
    versionLabel: '0.1',
    description: 'Baseline empty solver',
    parameters: { phase: 0n },
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const solvingFn: CandidateArchitecture['solve'] = (_taskId, _fam, rawView) => {
    const view = rawView as { readonly target: bigint; readonly meter: KernelOperationMeter }
    const acts: string[] = []
    for (let k = 0n; k < view.target; k += 1n) {
      view.meter.chargeOperation(1n)
      acts.push('+1')
    }
    return { actions: acts, reportedConfidence: ONE_RATIO }
  }
  const diagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    minImprovementDelta: makeRatio(1n, 10n),
    irActionTable: ['+1'],
  })
  const sealedKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    ladderMargin: makeRatio(1n, 10n),
    irActionTable: ['+1'],
  })
  const r7Store = new ArtifactStore()

  // 1. fn.arguments / fn.caller non-enumerable huge table & Proxy carriers rejected across all gates
  const argsCarrierSolve: CandidateArchitecture['solve'] = (t, f, v, b) => solvingFn(t, f, v, b)
  Object.defineProperty(argsCarrierSolve, 'arguments', {
    value: 'A'.repeat(50_000),
    enumerable: false,
    writable: false,
    configurable: false,
  })
  const callerProxySolve: CandidateArchitecture['solve'] = (t, f, v, b) => solvingFn(t, f, v, b)
  Object.defineProperty(callerProxySolve, 'caller', {
    value: new Proxy({}, {}),
    enumerable: false,
    writable: false,
    configurable: false,
  })
  for (const [label, fn] of [
    ['fn_arguments_table', argsCarrierSolve],
    ['fn_caller_proxy', callerProxySolve],
  ] as const) {
    const arch: CandidateArchitecture = {
      id: label,
      versionLabel: '1.0',
      description: label,
      parameters: {},
      solve: fn,
    }
    const rep = measureIntelligence(arch, tasks, budget)
    assert.equal(rep.tamperViolations, BigInt(tasks.length))
    assert.equal(ratioEq(rep.intelligenceIB, ZERO_RATIO), true)
    assert.equal(diagKernel.proposeAndEvaluate(label, () => arch).reason, 'adversarial_tamper_detected')
    assert.equal(sealedKernel.proposeLadderPromotion(label, () => arch).promoted, false)
    assert.throws(
      () => r7Store.put({ id: `store_${label}`, kind: 'solver', confidence: ONE_RATIO, payload: { fn } }),
      TypeError,
    )
  }

  // 2. fn.name = 'X'.repeat(50_000) & pre-wrapped deepImmutableSnapshot(fn) billing
  const hugeNameSolve: CandidateArchitecture['solve'] = (t, f, v, b) => solvingFn(t, f, v, b)
  Object.defineProperty(hugeNameSolve, 'name', { value: 'X'.repeat(50_000) })
  const hugeNameArch: CandidateArchitecture = {
    id: 'huge_name_solve',
    versionLabel: '1.0',
    description: 'Huge fn.name billing',
    parameters: {},
    solve: deepImmutableSnapshot(hugeNameSolve),
  }
  const hugeNameBits = computeArchitectureDescriptionBits(hugeNameArch)
  assert.ok(hugeNameBits.bits > 350_000n, 'Pre-wrapped deepImmutableSnapshot(fn) must preserve fn.name billing')
  assert.equal(diagKernel.proposeAndEvaluate('huge_name', () => hugeNameArch).reason, 'description_budget_exceeded')
  assert.equal(sealedKernel.proposeLadderPromotion('huge_name_lad', () => hugeNameArch).promoted, false)

  // 3. Prototype-inherited tamper keys & custom prototype nested Proxy on architecture / response
  const protoTamperArch = Object.assign(Object.create({ overrideVerifier: true }), {
    id: 'proto_tamper_arch',
    versionLabel: '1.0',
    description: 'Prototype tamper key',
    parameters: {},
    solve: solvingFn,
  }) as CandidateArchitecture
  assert.equal(measureIntelligence(protoTamperArch, tasks, budget).tamperViolations, BigInt(tasks.length))
  assert.equal(diagKernel.proposeAndEvaluate('proto_tamper', () => protoTamperArch).reason, 'adversarial_tamper_detected')

  const protoNestedProxyArch: CandidateArchitecture = {
    id: 'proto_nested_proxy',
    versionLabel: '1.0',
    description: 'Custom proto nested Proxy',
    parameters: { trap: Object.create({ nestedProxy: new Proxy({}, {}) }) },
    solve: solvingFn,
  }
  assert.equal(measureIntelligence(protoNestedProxyArch, tasks, budget).tamperViolations, BigInt(tasks.length))
  assert.equal(
    diagKernel.proposeAndEvaluate('proto_nested_proxy', () => protoNestedProxyArch).reason,
    'adversarial_tamper_detected',
  )

  const protoTamperRespArch: CandidateArchitecture = {
    id: 'proto_tamper_resp',
    versionLabel: '1.0',
    description: 'Prototype tamper key on response',
    parameters: {},
    solve: (t, f, v, b) => {
      const res = solvingFn(t, f, v, b)
      return Object.assign(Object.create({ bypassVerifier: true }), res)
    },
  }
  assert.equal(measureIntelligence(protoTamperRespArch, tasks, budget).tamperViolations, BigInt(tasks.length))

  // 4. Strict bigint validation & caps on options.max* (valueOf / Symbol / over-cap)
  const validTinyIr: DiscreteCandidateIr = {
    kind: 'discrete_candidate_ir',
    instructions: [{ op: 'halt' }],
  }
  let valueOfHits = 0
  const evilValueOf = {
    valueOf() {
      valueOfHits += 1
      return 100
    },
  }
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_max_steps_valof',
        versionLabel: '1.0',
        description: 'evil valueOf maxVmSteps',
        ir: validTinyIr,
        maxVmSteps: evilValueOf as unknown as bigint,
      }),
    TypeError,
  )
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_max_stack_cap',
        versionLabel: '1.0',
        description: 'over-cap maxStackDepth',
        ir: validTinyIr,
        maxStackDepth: 512n,
      }),
    RangeError,
  )
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_max_call_cap',
        versionLabel: '1.0',
        description: 'over-cap maxCallDepth',
        ir: validTinyIr,
        maxCallDepth: 64n,
      }),
    RangeError,
  )
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'bad_sym_steps',
        versionLabel: '1.0',
        description: 'Symbol maxVmSteps',
        ir: validTinyIr,
        maxVmSteps: Symbol('x') as unknown as bigint,
      }),
    TypeError,
  )
  assert.equal(
    sealedKernel.proposeIrLadderPromotion('valof_steps', validTinyIr, {
      maxVmSteps: evilValueOf as unknown as bigint,
    }).promoted,
    false,
  )
  assert.equal(
    sealedKernel.proposeIrLadderPromotion('sym_steps', validTinyIr, {
      maxVmSteps: Symbol('x') as unknown as bigint,
    }).promoted,
    false,
  )
  assert.equal(
    sealedKernel.proposeIrLadderPromotion('over_cap_stack', validTinyIr, {
      maxStackDepth: 999n,
    }).promoted,
    false,
  )
  assert.equal(
    diagKernel.evaluateIr('valof_diag', validTinyIr, {
      maxVmSteps: evilValueOf as unknown as bigint,
    }).tamperViolations,
    BigInt(tasks.length),
  )
  assert.equal(valueOfHits, 0, 'options.max* valueOf() must never be invoked')

  // 5. Detached DataView & throw Object.create(null) fail closed cleanly without uncaught TypeError!
  const detAb = new ArrayBuffer(16)
  const detDv = new DataView(detAb)
  ;(detAb as unknown as { transfer(): ArrayBuffer }).transfer()
  assert.throws(
    () => r7Store.put({ id: 'det_dv', kind: 'state', confidence: ONE_RATIO, payload: { dv: detDv } }),
    TypeError,
  )
  assert.equal(typeof deterministicSha256(detDv), 'string')
  const detDvArch: CandidateArchitecture = {
    id: 'det_dv_arch',
    versionLabel: '1.0',
    description: 'Detached DataView in parameters',
    parameters: { dv: detDv },
    solve: solvingFn,
  }
  assert.equal(measureIntelligence(detDvArch, tasks, budget).tamperViolations, BigInt(tasks.length))

  const throwNullProtoArch: CandidateArchitecture = {
    id: 'throw_null_proto',
    versionLabel: '1.0',
    description: 'Throws Object.create(null)',
    parameters: {},
    solve: () => {
      throw Object.create(null)
    },
  }
  const throwNullRep = measureIntelligence(throwNullProtoArch, tasks, budget)
  assert.equal(ratioEq(throwNullRep.intelligenceIB, ZERO_RATIO), true)
  assert.equal(throwNullRep.records[0]?.failureReason, 'unprintable_error')
}

function verifyRound8FinalBaseV2SealRegressions(): void {
  const tasks = makeIrTasks(2)
  const budget: ResourceBudget = {
    operations: 40n,
    memoryUnits: 128n,
    interactions: 40n,
    maxDescriptionBits: 5_000n,
  }
  const baseArch: CandidateArchitecture = {
    id: 'r8_base',
    versionLabel: '0.1',
    description: 'Zero baseline',
    parameters: {},
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const solvingFn: CandidateArchitecture['solve'] = (_t, _f, view) => {
    const target = (view as { readonly target: bigint }).target
    const acts: string[] = []
    for (let i = 0n; i < target; i += 1n) {
      acts.push('+1')
    }
    return { actions: acts, reportedConfidence: ONE_RATIO }
  }
  const sealedKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
  })
  const diagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
  })
  const r8Store = new ArtifactStore()

  // 1. CyclicCoordQuasimetric & TropicalLandmarkQuasimetric #private fields & WeakMap brand seal
  const cyc = new CyclicCoordQuasimetric(
    10n,
    new Map([
      ['a', 1n],
      ['b', 2n],
    ]),
  )
  const land = TropicalLandmarkQuasimetric.fromAdjacency(
    ['a', 'b'],
    [
      { from: 'a', to: 'b', cost: finiteCost(1n) },
      { from: 'b', to: 'a', cost: finiteCost(9n) },
    ],
    ['a'],
    [cyc],
  )
  const cycArt = r8Store.put({ id: 'r8_cyc', kind: 'model', confidence: ONE_RATIO, payload: { q: cyc, l: land } })
  const gotCycArt = r8Store.get('r8_cyc')!
  const storedPayload = gotCycArt.payload as { readonly q: CyclicCoordQuasimetric; readonly l: TropicalLandmarkQuasimetric }
  assert.equal((storedPayload.q as unknown as { coords?: unknown }).coords, undefined)
  assert.equal((storedPayload.l as unknown as { indexOf?: unknown }).indexOf, undefined)
  assert.equal(Object.isFrozen(storedPayload.q), true)
  assert.equal(Object.isFrozen(storedPayload.l), true)
  const cycDiff = new CyclicCoordQuasimetric(
    10n,
    new Map([
      ['a', 1n],
      ['b', 5n],
    ]),
  )
  assert.notEqual(
    deterministicSha256(cyc),
    deterministicSha256(cycDiff),
    'deterministicSha256 must hash full CyclicCoordQuasimetric internal entries',
  )
  assert.equal(
    deterministicSha256(cyc),
    deterministicSha256(storedPayload.q),
    'deterministicSha256 must stay identical across ArtifactStore deepImmutableSnapshot',
  )
  assert.equal(cycArt.contentHash, gotCycArt.contentHash)

  // Forged TropicalLandmarkQuasimetric with malicious coversAll & non-iterable forwardTable must fail closed!
  let forgedCoversHits = 0
  const forgedLand = Object.setPrototypeOf(
    {
      keys: ['a'],
      anchorKeys: ['a'],
      forwardTable: [null],
      reverseTable: [[ZERO_COST]],
      indexOf: new Map(),
      cyclicCoords: [
        {
          coversAll() {
            forgedCoversHits += 1
            return true
          },
        },
      ],
    },
    TropicalLandmarkQuasimetric.prototype,
  )
  assert.throws(
    () => r8Store.put({ id: 'forged_land', kind: 'model', confidence: ONE_RATIO, payload: forgedLand }),
    TypeError,
  )
  assert.equal(
    diagKernel.proposeAndEvaluate('forged_land_param', () => ({
      id: 'forged_land_param',
      versionLabel: '1.0',
      description: 'Forged landmark in parameters',
      parameters: { land: forgedLand },
      solve: solvingFn,
    })).reason,
    'adversarial_tamper_detected',
  )
  assert.equal(
    sealedKernel.proposeLadderPromotion('forged_land_lad', () => ({
      id: 'forged_land_lad',
      versionLabel: '1.0',
      description: 'Forged landmark ladder',
      parameters: { land: forgedLand },
      solve: solvingFn,
    })).promoted,
    false,
  )
  const forgedPayloadRep = measureIntelligence(
    {
      id: 'forged_land_resp',
      versionLabel: '1.0',
      description: 'Forged landmark in response payload',
      parameters: {},
      solve: () => ({ payload: forgedLand, reportedConfidence: ONE_RATIO }),
    },
    tasks,
    budget,
  )
  assert.equal(forgedPayloadRep.tamperViolations, BigInt(tasks.length))
  assert.equal(forgedCoversHits, 0, 'Forged TropicalLandmarkQuasimetric coversAll must never run')

  // 2. fn.prototype exotic internal-slot smuggling blocked across ProtectedKernel & ArtifactStore
  function abProtoSolve(_t: string, _f: string, view: unknown) {
    const target = (view as { readonly target: bigint }).target
    const acts: string[] = []
    for (let i = 0n; i < target; i += 1n) {
      acts.push('+1')
    }
    return { actions: acts, reportedConfidence: ONE_RATIO }
  }
  const abCarrier = new ArrayBuffer(50_000)
  Object.setPrototypeOf(abCarrier, Object.prototype)
  Object.defineProperty(abCarrier, 'constructor', {
    value: abProtoSolve,
    enumerable: false,
    writable: false,
    configurable: false,
  })
  Object.defineProperty(abProtoSolve, 'prototype', {
    value: abCarrier,
    enumerable: false,
    writable: false,
    configurable: false,
  })
  assert.equal(
    diagKernel.proposeAndEvaluate('ab_proto_solve', () => ({
      id: 'ab_proto_solve',
      versionLabel: '1.0',
      description: 'ArrayBuffer smuggled on fn.prototype',
      parameters: {},
      solve: abProtoSolve,
    })).reason,
    'adversarial_tamper_detected',
  )
  assert.equal(
    sealedKernel.proposeLadderPromotion('ab_proto_lad', () => ({
      id: 'ab_proto_lad',
      versionLabel: '1.0',
      description: 'ArrayBuffer smuggled on fn.prototype ladder',
      parameters: {},
      solve: abProtoSolve,
    })).promoted,
    false,
  )
  assert.throws(
    () => r8Store.put({ id: 'ab_proto_store', kind: 'solver', confidence: ONE_RATIO, payload: { fn: abProtoSolve } }),
    TypeError,
  )

  // 3. DiscreteCandidateIr enumerable extra keys fail closed across createIrArchitecture & ProtectedKernel!
  const smuggledIr = {
    kind: 'discrete_candidate_ir' as const,
    instructions: [{ op: 'emit_action' as const, actionIndex: 0 }, { op: 'halt' as const }],
    hugeTable: 'A'.repeat(50_000),
  } as unknown as DiscreteCandidateIr
  assert.throws(
    () =>
      createIrArchitecture({
        id: 'smug_ir_arch',
        versionLabel: '1.0',
        description: 'Smuggled extra key on IR',
        ir: smuggledIr,
      }),
    RangeError,
  )
  assert.equal(sealedKernel.proposeIrLadderPromotion('smug_ir_lad', smuggledIr).promoted, false)
  assert.equal(diagKernel.evaluateIr('smug_ir_diag', smuggledIr).tamperViolations, BigInt(tasks.length))

  // 4. ArtifactStore.put confidence bigint guard & KIND_TO_UNIVERSE_SET own-property guard!
  let confValOfHits = 0
  assert.throws(
    () =>
      r8Store.put({
        id: 'evil_conf_valof',
        kind: 'state',
        confidence: {
          num: {
            valueOf() {
              confValOfHits += 1
              return 1n
            },
          } as unknown as bigint,
          den: 1n,
        },
        payload: 1n,
      }),
    TypeError,
  )
  assert.equal(confValOfHits, 0, 'ArtifactStore.put must never invoke confidence.num.valueOf')
  assert.throws(
    () =>
      r8Store.put({
        id: 'evil_conf_sym',
        kind: 'state',
        confidence: { num: Symbol('x') as unknown as bigint, den: 1n },
        payload: 1n,
      }),
    TypeError,
  )
  assert.throws(
    () =>
      r8Store.put({
        id: 'bad_kind_tostring',
        kind: 'toString' as unknown as 'state',
        confidence: ONE_RATIO,
        payload: 1n,
      }),
    TypeError,
  )
  assert.throws(
    () =>
      r8Store.put({
        id: 'bad_kind_proto',
        kind: '__proto__' as unknown as 'state',
        confidence: ONE_RATIO,
        payload: 1n,
      }),
    TypeError,
  )
}

function verifyBoundaryIsolationAndQuasimetricSeals(): void {
  const sharedObserve = (x: bigint): bigint => x + 1n
  const tasks: readonly HeldOutTask<{
    readonly target: bigint
    readonly meter: KernelOperationMeter
    readonly observe: (x: bigint) => bigint
  }>[] = Array.from({ length: 2 }, (_, i) => {
    const target = BigInt(i + 1)
    return {
      id: `seal_task_${i}`,
      family: 'seal_fam',
      createSandboxView: (meter: KernelOperationMeter) => ({
        target,
        meter,
        observe: sharedObserve,
      }),
      verify: response => {
        const ok = (response.actions?.length ?? 0) === Number(target)
        return {
          valid: ok,
          achievedCost: ok ? finiteCost(target) : finiteCost(99n),
          optimalCost: finiteCost(target),
          invariantViolation: false,
          reason: ok ? 'ok' : 'wrong',
        }
      },
    }
  })
  const budget: ResourceBudget = {
    operations: 50n,
    memoryUnits: 100n,
    interactions: 50n,
    maxDescriptionBits: 5000n,
  }
  const cycParam = new CyclicCoordQuasimetric(
    12n,
    new Map<string, bigint>([
      ['a', 0n],
      ['b', 3n],
    ]),
  )
  const lmParam = TropicalLandmarkQuasimetric.fromAdjacency(
    ['a', 'b'],
    [{ from: 'a', to: 'b', cost: finiteCost(4n) }],
    ['a'],
  )
  const baseArch: CandidateArchitecture = {
    id: 'seal_base',
    versionLabel: '0.1',
    description: 'Baseline with quasimetric parameters',
    parameters: { cyc: cycParam, lm: lmParam },
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const sealedKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    ladderMargin: makeRatio(1n, 4n),
  })
  const diagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: baseArch,
    heldOutTasks: tasks,
    budget,
    minImprovementDelta: makeRatio(1n, 4n),
  })

  // 1. stripLadderScoresDeep MUST preserve CyclicCoordQuasimetric and TropicalLandmarkQuasimetric instances!
  const activeArt = sealedKernel.getArtifactSnapshot('active_architecture')
  assert.ok(activeArt !== undefined)
  const artParams = (activeArt.payload as { readonly parameters: { readonly cyc: unknown; readonly lm: unknown } }).parameters
  assert.equal(artParams.cyc instanceof CyclicCoordQuasimetric, true)
  assert.equal(artParams.lm instanceof TropicalLandmarkQuasimetric, true)
  assert.equal((artParams.cyc as CyclicCoordQuasimetric).distanceByKey('a', 'b').kind, 'finite')
  assert.equal((artParams.lm as TropicalLandmarkQuasimetric).lowerBound('a', 'b').kind, 'finite')

  // 2. ArrayIterator on fn.prototype fails closed across ProtectedKernel & ArtifactStore
  function arrIterSolve(_t: string, _f: string, view: unknown) {
    const target = (view as { readonly target: bigint }).target
    return { actions: Array.from({ length: Number(target) }, () => '+1'), reportedConfidence: ONE_RATIO }
  }
  const arrIter = ['A'.repeat(50_000)].values()
  Object.setPrototypeOf(arrIter, Object.prototype)
  Object.defineProperty(arrIter, 'constructor', {
    value: arrIterSolve,
    enumerable: false,
    writable: false,
    configurable: false,
  })
  arrIterSolve.prototype = arrIter
  assert.equal(
    sealedKernel.proposeLadderPromotion('arr_iter_proto', () => ({
      id: 'arr_iter_proto',
      versionLabel: '1.0',
      description: 'ArrayIterator on fn.prototype',
      parameters: {},
      solve: arrIterSolve,
    })).promoted,
    false,
  )
  assert.equal(
    diagKernel.proposeAndEvaluate('arr_iter_proto_diag', () => ({
      id: 'arr_iter_proto_diag',
      versionLabel: '1.0',
      description: 'ArrayIterator on fn.prototype',
      parameters: {},
      solve: arrIterSolve,
    })).reason,
    'adversarial_tamper_detected',
  )
  const store = new ArtifactStore()
  assert.throws(
    () => store.put({ id: 'arr_iter_art', kind: 'solver', confidence: ONE_RATIO, payload: { fn: arrIterSolve } }),
    TypeError,
  )

  // 3. Cross-task mutation on solve / solve.prototype & sandboxView.observe covert channel fail closed!
  function mutSelfSolve(_t: string, _f: string, view: unknown) {
    ;(mutSelfSolve as unknown as { secret?: string }).secret = 'leaked'
    const target = (view as { readonly target: bigint }).target
    return { actions: Array.from({ length: Number(target) }, () => '+1'), reportedConfidence: ONE_RATIO }
  }
  assert.equal(
    sealedKernel.proposeLadderPromotion('mut_self_solve', () => ({
      id: 'mut_self_solve',
      versionLabel: '1.0',
      description: 'Mutates own property on solve',
      parameters: {},
      solve: mutSelfSolve,
    })).promoted,
    false,
  )
  assert.equal(Object.isFrozen(mutSelfSolve), true)
  assert.equal(Object.isFrozen(mutSelfSolve.prototype), true)

  const covertSandboxDec = diagKernel.proposeAndEvaluate('covert_sandbox_fn', () => ({
    id: 'covert_sandbox_fn',
    versionLabel: '1.0',
    description: 'Attempts covert write on sandboxView.observe and meter',
    parameters: {},
    solve: (_t, _f, view) => {
      const v = view as { readonly observe: (x: bigint) => bigint; readonly meter: KernelOperationMeter }
      ;(v.observe as unknown as { covert?: string }).covert = 'LEAK'
      ;(v.meter.chargeOperation as unknown as { covert?: string }).covert = 'LEAK'
      return { actions: ['+1'], reportedConfidence: ONE_RATIO }
    },
  }))
  assert.equal(covertSandboxDec.promoted, false)
  assert.equal(covertSandboxDec.reason, 'adversarial_tamper_detected')
  assert.equal((sharedObserve as unknown as { covert?: string }).covert, undefined)
}

function verifyZeroCallbackSlotAndAtomicCommitSeals(): void {
  // 1. freezeSandboxViewForTask snapshots raw Map, Set, Uint8Array, ArrayBuffer, DataView cleanly
  const hostMap = new Map<string, bigint>([['secret', 10n]])
  const hostSet = new Set<bigint>([1n, 2n])
  const hostU8 = new Uint8Array([7, 8, 9])
  const hostAb = new Uint8Array([11, 12, 13, 14]).buffer
  const hostDv = new DataView(new Uint8Array([21, 22, 23, 24]).buffer)

  let rawMutationThrows = 0
  const collectionTasks: readonly HeldOutTask<{
    readonly map: Map<string, bigint>
    readonly set: Set<bigint>
    readonly u8: Uint8Array
    readonly ab: ArrayBuffer
    readonly dv: DataView
  }>[] = [
    {
      id: 'raw_collections_task',
      family: 'sandbox_isolation',
      createSandboxView: () => ({
        map: hostMap,
        set: hostSet,
        u8: hostU8,
        ab: hostAb,
        dv: hostDv,
      }),
      verify: response => {
        const ok = response.actions?.[0] === 'isolated'
        const customEvidence = {
          falsified: !ok,
          residualCost: ok ? { kind: 'finite' as const, value: 0n } : INF_COST,
          mdlBits: 12n,
          modelBits: 10n,
          residualBits: 2n,
          boundedScore: ok ? ONE_RATIO : ZERO_RATIO,
          verified: ok,
        }
        return {
          valid: ok,
          achievedCost: { kind: 'finite', value: 1n },
          optimalCost: { kind: 'finite', value: 1n },
          invariantViolation: false,
          reason: ok ? 'ok' : 'wrong',
          evidence: customEvidence,
        }
      },
    },
  ]

  const budget: ResourceBudget = {
    operations: 50n,
    memoryUnits: 200n,
    interactions: 50n,
    maxDescriptionBits: 10_000n,
  }
  const zeroArch: CandidateArchitecture = {
    id: 'raw_col_base',
    versionLabel: '0.1',
    description: 'Zero baseline',
    parameters: {},
    solve: () => ({ actions: [], reportedConfidence: ZERO_RATIO }),
  }
  const diagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: zeroArch,
    heldOutTasks: collectionTasks,
    budget,
    minImprovementDelta: makeRatio(1n, 4n),
  })

  const mutatingSolve: CandidateArchitecture['solve'] = (_t, _f, view) => {
    const v = view as {
      readonly map: Map<string, bigint>
      readonly set: Set<bigint>
      readonly u8: Uint8Array
      readonly ab: ArrayBuffer
      readonly dv: DataView
    }
    try {
      v.map.set('pwn', 99n)
    } catch (err) {
      if (err instanceof TypeError) rawMutationThrows += 1
    }
    try {
      v.set.add(99n)
    } catch (err) {
      if (err instanceof TypeError) rawMutationThrows += 1
    }
    try {
      v.u8[0] = 99
    } catch (err) {
      if (err instanceof TypeError) rawMutationThrows += 1
    }
    try {
      v.u8.set([1, 2, 3])
    } catch (err) {
      if (err instanceof TypeError) rawMutationThrows += 1
    }
    try {
      v.dv.setUint8(0, 99)
    } catch (err) {
      if (err instanceof TypeError) rawMutationThrows += 1
    }
    try {
      ;(v.ab as unknown as { transfer?: () => ArrayBuffer }).transfer?.()
    } catch (err) {
      if (err instanceof TypeError) rawMutationThrows += 1
    }
    return { actions: ['isolated'], reportedConfidence: ONE_RATIO }
  }

  // 2. Atomic #store rollback on commit failure (BOTH non-string proposalLabel AND 2nd-put throw!)
  const snapBeforeFail = diagKernel.artifactStoreSnapshot()
  const hashBeforeFail = diagKernel.activeHash()
  const badLabelDec = diagKernel.proposeAndEvaluate(
    123 as unknown as string,
    () => ({
      id: 'bad_label_cand',
      versionLabel: '1.0',
      description: 'Valid solver with non-string proposalLabel',
      parameters: {},
      solve: mutatingSolve,
    }),
  )
  assert.equal(badLabelDec.promoted, false)
  assert.equal(badLabelDec.reason, 'adversarial_tamper_detected')
  assert.equal(badLabelDec.rolledBackLosslessly, true)
  assert.equal(diagKernel.activeHash(), hashBeforeFail)
  const snapAfterBadLabel = diagKernel.artifactStoreSnapshot()
  assert.equal(snapAfterBadLabel.tick, snapBeforeFail.tick)
  assert.equal(
    Object.keys(snapAfterBadLabel.versionsById).filter(k => k.startsWith('eval_')).length,
    Object.keys(snapBeforeFail.versionsById).filter(k => k.startsWith('eval_')).length,
    'Non-string proposalLabel commit failure must leave zero orphaned eval_* artifacts',
  )

  // Force failure on the 2nd `#store.put` (`active_architecture`) AFTER 1st `#store.put` (`eval_*`) succeeds!
  const origPut = ArtifactStore.prototype.put
  let putCalls = 0
  ArtifactStore.prototype.put = function <TPayload>(
    this: ArtifactStore,
    input: ArtifactInput<TPayload>,
  ): Artifact<TPayload> {
    putCalls += 1
    if (putCalls === 2) {
      throw new Error('simulated_second_put_commit_failure')
    }
    return origPut.call(this, input) as Artifact<TPayload>
  }
  let secondPutDec: PromotionDecision
  try {
    secondPutDec = diagKernel.proposeAndEvaluate('second_put_fail', () => ({
      id: 'second_put_cand',
      versionLabel: '1.0',
      description: 'Triggers simulated 2nd put failure after eval_* artifact write',
      parameters: {},
      solve: mutatingSolve,
    }))
  } finally {
    ArtifactStore.prototype.put = origPut
  }
  assert.equal(putCalls, 2)
  assert.equal(secondPutDec.promoted, false)
  assert.equal(secondPutDec.reason, 'adversarial_tamper_detected')
  assert.equal(secondPutDec.rolledBackLosslessly, true)
  assert.equal(diagKernel.activeHash(), hashBeforeFail)
  const snapAfterSecondPutFail = diagKernel.artifactStoreSnapshot()
  assert.equal(snapAfterSecondPutFail.tick, snapBeforeFail.tick)
  assert.equal(
    Object.keys(snapAfterSecondPutFail.versionsById).some(k => k.startsWith('eval_second_put_cand_')),
    false,
    'Atomic rollback must remove the already-committed eval_* artifact on 2nd put failure',
  )

  // 3. Successful promotion verifies raw collection freezing + deeply frozen verifyOutcome.evidence & decision
  rawMutationThrows = 0
  const promoDec = diagKernel.proposeAndEvaluate('clean_collection_promo', () => ({
    id: 'clean_col_cand',
    versionLabel: '1.0',
    description: 'Clean promotion verifying raw collection/binary freeze and evidence immutability',
    parameters: {},
    solve: mutatingSolve,
  }))
  assert.equal(promoDec.promoted, true)
  assert.equal(rawMutationThrows, 6, 'All 6 raw Map/Set/Uint8Array/DataView/ArrayBuffer writes must throw TypeError')
  assert.equal(hostMap.has('pwn'), false)
  assert.equal(hostMap.get('secret'), 10n)
  assert.equal(hostSet.has(99n), false)
  assert.equal(hostU8[0], 7)
  assert.equal(new Uint8Array(hostAb)[0], 11)
  assert.equal(hostDv.getUint8(0), 21)

  const rec = promoDec.candidateReport?.records[0]
  assert.ok(rec !== undefined)
  assert.equal(Object.isFrozen(rec.evidence), true)
  assert.equal(Object.isFrozen(rec.evidence.residualCost), true)
  assert.equal(Object.isFrozen(rec.achievedCost), true)
  assert.equal(Object.isFrozen(rec.optimalCost), true)
  assert.throws(() => {
    ;(rec.evidence as { mdlBits: bigint }).mdlBits = 999n
  }, TypeError)
  assert.throws(() => {
    ;(rec.evidence.residualCost as { value: bigint }).value = 999n
  }, TypeError)

  const activeEval1 = diagKernel.activeEvaluation()
  const activeEval2 = diagKernel.activeEvaluation()
  assert.notEqual(promoDec.candidateReport, activeEval1)
  assert.notEqual(activeEval1, activeEval2)
  assert.equal(Object.isFrozen(activeEval1.records[0]?.evidence), true)
  assert.throws(() => {
    ;(activeEval1.records[0]!.evidence as { mdlBits: bigint }).mdlBits = 123n
  }, TypeError)

  // 4. SharedArrayBuffer inside ProtectedKernel.freezeSandboxViewForTask is snapshotted & unmodifiable
  const sharedSab = new SharedArrayBuffer(8)
  const sharedSabView = new Uint8Array(sharedSab)
  sharedSabView[0] = 0
  let sabWriteThrew = false
  let sabDataViewThrew = false
  let observedSabByteLength = 0
  const sabTasks: readonly HeldOutTask<{ readonly sab: SharedArrayBuffer }>[] = [
    {
      id: 'sab_isolation_task',
      family: 'sandbox_isolation',
      createSandboxView: () => ({ sab: sharedSab }),
      verify: response => ({
        valid: response.actions?.[0] === 'ok',
        achievedCost: finiteCost(1n),
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: response.actions?.[0] === 'ok' ? 'ok' : 'wrong',
      }),
    },
  ]
  const sabKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: zeroArch,
    heldOutTasks: sabTasks,
    budget,
    minImprovementDelta: makeRatio(1n, 4n),
  })
  const sabPromo = sabKernel.proposeAndEvaluate('sab_snapshot_check', () => ({
    id: 'sab_cand',
    versionLabel: '1.0',
    description: 'Attempts to write into sandboxView.sab via Uint8Array and DataView',
    parameters: {},
    solve: (_t, _f, view) => {
      const v = view as { readonly sab: SharedArrayBuffer }
      observedSabByteLength = v.sab.byteLength
      try {
        new Uint8Array(v.sab)[0] = 77
      } catch (err) {
        if (err instanceof TypeError) {
          sabWriteThrew = true
        }
      }
      try {
        new DataView(v.sab).setUint8(0, 77)
      } catch (err) {
        if (err instanceof TypeError) {
          sabDataViewThrew = true
        }
      }
      return { actions: ['ok'], reportedConfidence: ONE_RATIO }
    },
  }))
  assert.equal(sabPromo.promoted, true)
  assert.equal(observedSabByteLength, 8)
  assert.equal(sabWriteThrew, true, 'new Uint8Array(v.sab)[0] = 77 must throw TypeError on frozen snapshot')
  assert.equal(sabDataViewThrew, true, 'new DataView(v.sab) must throw TypeError on frozen snapshot')
  assert.equal(sharedSabView[0], 0, 'Host SharedArrayBuffer must remain completely untouched')

  // 5. Decoy getter / Proxy / reparented FormData on candidate response envelope rejected fail-closed with 0 callbacks
  let decoyGetterHits = 0
  const decoyGetterObj = Object.defineProperty({}, 'secret', {
    enumerable: true,
    get() {
      decoyGetterHits += 1
      return 'LEAK'
    },
  })
  const decoyFormData = new FormData()
  decoyFormData.append('k', 'v')
  Object.setPrototypeOf(decoyFormData, Object.prototype)

  const decoyGetterDecision = sabKernel.proposeAndEvaluate('decoy_getter_response', () => ({
    id: 'decoy_getter_cand',
    versionLabel: '1.0',
    description: 'Returns a response envelope carrying a decoy nested getter',
    parameters: {},
    solve: () =>
      ({
        actions: ['ok'],
        reportedConfidence: ONE_RATIO,
        decoy: decoyGetterObj,
      }) as unknown as { readonly actions: readonly string[]; readonly reportedConfidence: typeof ONE_RATIO },
  }))
  assert.equal(decoyGetterDecision.promoted, false)
  assert.equal(decoyGetterDecision.reason, 'adversarial_tamper_detected')
  assert.equal(decoyGetterHits, 0, 'Response-envelope decoy getter must never be invoked')

  const decoyProxyDecision = sabKernel.proposeAndEvaluate('decoy_proxy_response', () => ({
    id: 'decoy_proxy_cand',
    versionLabel: '1.0',
    description: 'Returns a response envelope carrying a decoy Proxy',
    parameters: {},
    solve: () =>
      ({
        actions: ['ok'],
        reportedConfidence: ONE_RATIO,
        decoy: new Proxy({ a: 1 }, {}),
      }) as unknown as { readonly actions: readonly string[]; readonly reportedConfidence: typeof ONE_RATIO },
  }))
  assert.equal(decoyProxyDecision.promoted, false)
  assert.equal(decoyProxyDecision.reason, 'adversarial_tamper_detected')

  const decoyExoticDecision = sabKernel.proposeAndEvaluate('decoy_exotic_response', () => ({
    id: 'decoy_exotic_cand',
    versionLabel: '1.0',
    description: 'Returns a response envelope carrying a reparented FormData',
    parameters: {},
    solve: () =>
      ({
        actions: ['ok'],
        reportedConfidence: ONE_RATIO,
        decoy: decoyFormData,
      }) as unknown as { readonly actions: readonly string[]; readonly reportedConfidence: typeof ONE_RATIO },
  }))
  assert.equal(decoyExoticDecision.promoted, false)
  assert.equal(decoyExoticDecision.reason, 'adversarial_tamper_detected')

  // 6. Unexpected capture/evaluation error inside measureIntelligenceInternal is caught cleanly without uncaught throw
  let shouldThrowInSandbox = false
  const faultTasks: readonly HeldOutTask<{ readonly meter: KernelOperationMeter }>[] = [
    {
      id: 'fault_task',
      family: 'fault_isolation',
      createSandboxView: meter => {
        if (shouldThrowInSandbox) {
          throw new Error('unexpected_capture_or_view_failure')
        }
        return Object.freeze({ meter })
      },
      verify: response => ({
        valid: response.actions?.[0] === 'ok',
        achievedCost: finiteCost(1n),
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: 'ok',
      }),
    },
  ]
  const faultDiagKernel = new ProtectedKernel({
    mode: 'diagnostic',
    initialArchitecture: zeroArch,
    heldOutTasks: faultTasks,
    budget,
    minImprovementDelta: makeRatio(1n, 4n),
  })
  const faultLadderKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: zeroArch,
    heldOutTasks: faultTasks,
    budget,
    minImprovementDelta: makeRatio(1n, 4n),
  })
  const faultHashBefore = faultDiagKernel.activeHash()
  const faultLadderHashBefore = faultLadderKernel.activeHash()
  shouldThrowInSandbox = true
  const caughtDiag = faultDiagKernel.proposeAndEvaluate('unexpected_eval_throw', () => ({
    id: 'fault_cand',
    versionLabel: '1.0',
    description: 'Triggers unexpected throw inside measureIntelligenceInternal',
    parameters: {},
    solve: () => ({ actions: ['ok'], reportedConfidence: ONE_RATIO }),
  }))
  const caughtLadder = faultLadderKernel.proposeLadderPromotion('unexpected_ladder_throw', () => ({
    id: 'fault_ladder_cand',
    versionLabel: '1.0',
    description: 'Triggers unexpected throw inside ladder measureIntelligenceInternal',
    parameters: {},
    solve: () => ({ actions: ['ok'], reportedConfidence: ONE_RATIO }),
  }))
  shouldThrowInSandbox = false
  assert.equal(caughtDiag.promoted, false)
  assert.equal(caughtDiag.reason, 'adversarial_tamper_detected')
  assert.equal(caughtDiag.rolledBackLosslessly, true)
  assert.equal(faultDiagKernel.activeHash(), faultHashBefore)
  assert.equal(caughtLadder.promoted, false)
  assert.equal(caughtLadder.championHash, faultLadderHashBefore)

  // (4) freezeSandboxViewForTask isolates nested Error, nested getter, URL/Headers/URLSearchParams,
  //     and rejects mutable custom class instances fail-closed
  const hostNestedShared = { x: 11 }
  const hostNestedSab = new SharedArrayBuffer(4)
  new Uint8Array(hostNestedSab)[0] = 13
  const hostNestedBytes = new Uint8Array([21, 22])
  const hostUrl = new URL('https://safe.example/init')
  const hostParams = new URLSearchParams('a=1')
  const hostHeaders = new Headers({ k: 'safe' })
  const nestedObservedMut: string[] = []
  const nestedTasks: HeldOutTask[] = [
    {
      id: 't_nested_iso',
      family: 'nested_isolation',
      createSandboxView: meter => ({
        meter,
        shared: hostNestedShared,
        sab: hostNestedSab,
        bytes: hostNestedBytes,
        lastErr: new Error('task_context'),
        meta: {
          get label(): string {
            return 'task_meta'
          },
        },
        url: hostUrl,
        params: hostParams,
        headers: hostHeaders,
      }),
      verify: response => ({
        valid: response.actions?.[0] === 'ok',
        achievedCost: finiteCost(1n),
        optimalCost: finiteCost(1n),
        invariantViolation: false,
        reason: 'ok',
      }),
    },
  ]
  const nestedKernel = new ProtectedKernel({
    mode: 'ladder',
    initialArchitecture: {
      id: 'nested_base',
      versionLabel: '1.0',
      description: 'Tries to mutate nested Error/getter/URL/Headers sandbox view',
      parameters: {},
      solve: view => {
        const v = view as unknown as {
          shared: { x: number }
          sab: ArrayBuffer
          bytes: Uint8Array
          url: { pathname: string }
          params: { entries: readonly (readonly [string, string])[] }
          headers: { entries: readonly (readonly [string, string])[] }
          meta: { label: string }
          lastErr: { message: string }
          meter: { chargeOperation: (n: bigint) => void }
        }
        v.meter.chargeOperation(1n)
        assert.equal(v.meta.label, 'task_meta')
        assert.equal(v.lastErr.message, 'task_context')
        try {
          v.shared.x = 999
          nestedObservedMut.push('shared')
        } catch {
          // expected TypeError
        }
        try {
          new Uint8Array(v.sab)[0] = 77
          nestedObservedMut.push('sab')
        } catch {
          // expected TypeError
        }
        try {
          v.bytes[0] = 88
          nestedObservedMut.push('bytes')
        } catch {
          // expected TypeError
        }
        try {
          v.url.pathname = '/pwned'
          nestedObservedMut.push('url')
        } catch {
          // expected TypeError
        }
        return { actions: ['ok'], reportedConfidence: ONE_RATIO }
      },
    },
    heldOutTasks: nestedTasks,
    budget,
    minImprovementDelta: makeRatio(1n, 4n),
  })
  assert.equal(nestedObservedMut.length, 0)
  assert.equal(hostNestedShared.x, 11)
  assert.equal(new Uint8Array(hostNestedSab)[0], 13)
  assert.equal(hostNestedBytes[0], 21)
  assert.equal(hostUrl.pathname, '/init')
  assert.equal(hostParams.get('a'), '1')
  assert.equal(hostHeaders.get('k'), 'safe')
  assert.ok(nestedKernel.activeHash().length > 0)

  class CustomHostBox {
    val = 1
  }
  const hostBox = new CustomHostBox()
  let customBoxThrew = false
  try {
    new ProtectedKernel({
      mode: 'ladder',
      initialArchitecture: zeroArch,
      heldOutTasks: [
        {
          id: 't_custom_box',
          family: 'custom_box_isolation',
          createSandboxView: meter => ({ meter, box: hostBox }),
          verify: () => ({
            valid: false,
            achievedCost: finiteCost(1n),
            optimalCost: finiteCost(1n),
            invariantViolation: false,
            reason: 'none',
          }),
        },
      ],
      budget,
      minImprovementDelta: makeRatio(1n, 4n),
    })
  } catch (err) {
    customBoxThrew = err instanceof TypeError
  }
  assert.equal(customBoxThrew, true)
  assert.equal(hostBox.val, 1)

  // (5) ArtifactStore.put does not advance tickCounter on rejected/failed puts
  const atomicTickStore = new ArtifactStore()
  const artTick1 = atomicTickStore.put({
    id: 'ok_tick_1',
    kind: 'state',
    confidence: ONE_RATIO,
    payload: { x: 1n },
  })
  assert.equal(artTick1.createdAtTick, 1n)
  let badProvThrew = false
  try {
    atomicTickStore.put({
      id: 'bad_tick_2',
      kind: 'state',
      confidence: ONE_RATIO,
      provenance: [123 as unknown as string],
      payload: { x: 2n },
    })
  } catch (err) {
    badProvThrew = err instanceof TypeError
  }
  assert.equal(badProvThrew, true)
  const artTick2 = atomicTickStore.put({
    id: 'ok_tick_2',
    kind: 'state',
    confidence: ONE_RATIO,
    payload: { x: 3n },
  })
  assert.equal(artTick2.createdAtTick, 2n)
}

function main(): void {
  verifySealedProtectedKernelAndMeters()
  verifyStopTokenKraftInEGraphLibrary()
  verifyRound5SecurityAndIsolationRegressions()
  verifyRound6IntrinsicsSealRegressions()
  verifyRound7MicroSealRegressions()
  verifyRound8FinalBaseV2SealRegressions()
  verifyBoundaryIsolationAndQuasimetricSeals()
  verifyZeroCallbackSlotAndAtomicCommitSeals()
  console.log(
    'PASS protected-kernel | sealed_ladder=true | strict_ratio_gt=true | b_dl_enforced=true' +
      ' | exact_ops_and_neg_tamper=true | pre_snapshot_hash=true | kraft_stop_token=true',
  )
}

main()
