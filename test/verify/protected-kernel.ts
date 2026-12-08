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
  ImmutableBoundary,
  KRAFT_DENOM,
  ONE_RATIO,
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
    maxDescriptionBits: 2000n,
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

function main(): void {
  verifySealedProtectedKernelAndMeters()
  verifyStopTokenKraftInEGraphLibrary()
  verifyRound5SecurityAndIsolationRegressions()
  console.log(
    'PASS protected-kernel | sealed_ladder=true | strict_ratio_gt=true | b_dl_enforced=true' +
      ' | exact_ops_and_neg_tamper=true | pre_snapshot_hash=true | kraft_stop_token=true',
  )
}

main()
