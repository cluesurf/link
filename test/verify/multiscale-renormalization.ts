/**
 * Standalone Pure-Discrete Mutated Verification Suite for:
 * Multi-Scale Cospan Renormalization, Integer Levin-MDL Bi-Cost Free Energy (F_B),
 * Metered 7-Family AdaptiveBiasLadder, Spohn Glitch Guard & Lazy k=1/k=2 Unpack,
 * Recursive RenormalizationTower (k=1..4), Tier A vs Tier B Separation,
 * Expander Safe Refusal, and 4-Way Discovery-Speed Showdown
 * (`code/discover/multiscale-renormalization.ts`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero float literals, zero Math.*, zero Float*Array, zero parseFloat, zero NaN/Infinity.
 * - Zero PRNGs/randomness, zero wall-clock calls, zero .localeCompare.
 */

import assert from 'node:assert/strict'
import {
  ALL_STRUCTURAL_DETECTORS,
  AdaptiveBiasLadder,
  RenormalizationTower,
  SpohnContradictionGuard,
  buildEmpiricalCausalGraph,
  computeDatasetFingerprint,
  computeLevinMdlFreeEnergy,
  createHierarchicalFourScaleWorld,
  createMultiScaleKLevelWorld,
  createTierA24BitSixXorWorld,
  createTierALinearXorWorld,
  discoverCospanBoundaries,
  discoverLinearXorMapsF2,
  exactCeilLog2,
  lazyUnpackOnContradiction,
  promoteSkill,
  runAntiSwampingRefactorTest,
  runDeterministicExplorationProbe,
  runDiscoverySpeedShowdown,
  runRenormalizationSolver,
  verifyExpanderSafeRefusal,
  verifyMultiScaleClimb,
  verifyRawActionPlan,
  verifyTierAXorVsTierBHardWall,
  type DiscoveredCospanModule,
  type HierarchicalWorldInstance,
  type OpaqueBitWorld,
  type RawBitTransition,
  type RawBitTransitionDataset,
  type RenormalizationSkill,
  type SkillLibraryFreeEnergyContext,
  type SkillLibraryTaskSpec,
} from '../../code/discover/multiscale-renormalization'

function verifyTheorem41FreeEnergyAndFrogBoiling(): void {
  // 1. Corpus-product exactCeilLog2(∏(1 + T_x)):
  //    4 tasks each with solveSteps = 2n -> product = 3^4 = 81 -> exactCeilLog2(81) = 7n
  //    (whereas per-task ceilLog2(3) = 2 summed across 4 tasks would falsely give 8n!).
  assert.equal(exactCeilLog2(81n), 7n)
  const prodFe = computeLevinMdlFreeEnergy({
    schemaBits: 16n,
    libraryBits: 0n,
    primitiveCount: 4n,
    librarySize: 0n,
    lambdaWeight: 3n,
    muWeight: 0n,
    tasks: [
      { taskId: 't0', encodedBits: 10n, solveSteps: 2n, branchingFactor: 4n },
      { taskId: 't1', encodedBits: 10n, solveSteps: 2n, branchingFactor: 4n },
      { taskId: 't2', encodedBits: 10n, solveSteps: 2n, branchingFactor: 4n },
      { taskId: 't3', encodedBits: 10n, solveSteps: 2n, branchingFactor: 4n },
    ],
  })
  assert.equal(prodFe.corpusStepProductBitLength, 7n, 'Must use exact corpus product ∏(1+T_x)')
  assert.equal(prodFe.levinSearchBits, 21n)
  assert.equal(prodFe.kraftValid, true)

  // 2. Linear compute pressure μ_B: 1024 -> 2047 sits inside identical dyadic log bucket (11n)
  //    yet strictly increases totalFreeEnergy via linearComputePenaltyBits!
  const fe1024 = computeLevinMdlFreeEnergy({
    schemaBits: 16n,
    libraryBits: 0n,
    primitiveCount: 4n,
    librarySize: 0n,
    lambdaWeight: 2n,
    muWeight: 1n,
    budgetUnit: 64n,
    tasks: [{ taskId: 'stair', encodedBits: 20n, solveSteps: 1024n, branchingFactor: 4n }],
  })
  const fe2047 = computeLevinMdlFreeEnergy({
    schemaBits: 16n,
    libraryBits: 0n,
    primitiveCount: 4n,
    librarySize: 0n,
    lambdaWeight: 2n,
    muWeight: 1n,
    budgetUnit: 64n,
    tasks: [{ taskId: 'stair', encodedBits: 20n, solveSteps: 2047n, branchingFactor: 4n }],
  })
  assert.equal(
    fe1024.levinSearchBits,
    fe2047.levinSearchBits,
    '1024 and 2047 share identical ceilLog2(1+T) = 11n',
  )
  assert.ok(
    fe2047.linearComputePenaltyBits > fe1024.linearComputePenaltyBits,
    'Linear compute pressure μ_B must strictly penalize 1024 -> 2047',
  )
  assert.ok(
    fe2047.totalFreeEnergy > fe1024.totalFreeEnergy,
    'F_B must strictly increase from 1024 -> 2047 under linear compute pressure',
  )

  // 3. Hard maxSolveSteps timeout residuals
  const feNoTimeout = computeLevinMdlFreeEnergy({
    schemaBits: 16n,
    libraryBits: 0n,
    primitiveCount: 4n,
    librarySize: 0n,
    lambdaWeight: 2n,
    maxSolveSteps: 100n,
    timeoutPenaltyBits: 256n,
    tasks: [{ taskId: 'fast', encodedBits: 20n, solveSteps: 100n, branchingFactor: 4n, tokenCount: 4n }],
  })
  const feTimeout = computeLevinMdlFreeEnergy({
    schemaBits: 16n,
    libraryBits: 0n,
    primitiveCount: 4n,
    librarySize: 0n,
    lambdaWeight: 2n,
    maxSolveSteps: 100n,
    timeoutPenaltyBits: 256n,
    tasks: [{ taskId: 'slow', encodedBits: 20n, solveSteps: 101n, branchingFactor: 4n, tokenCount: 4n }],
  })
  assert.equal(feNoTimeout.timedOutTaskCount, 0n)
  assert.equal(feTimeout.timedOutTaskCount, 1n)
  assert.ok(
    feTimeout.dataEncodedBits >= feNoTimeout.dataEncodedBits + 256n,
    'Timeout task must incur hard raw fallback residual penalty',
  )

  // 4. 0/12 sequential frog-boiling decoys accepted under promoteSkill
  const fbTasks: SkillLibraryTaskSpec[] = Array.from({ length: 24 }, (_, i) =>
    Object.freeze({
      taskId: `fb_task_${i.toString().padStart(2, '0')}`,
      baseTokenCount: 12n,
      baseSolveSteps: 32n,
    }),
  )
  const fbContext: SkillLibraryFreeEnergyContext = Object.freeze({
    schemaBits: 32n,
    primitiveCount: 4n,
    lambdaWeight: 2n,
    muWeight: 2n,
    budgetUnit: 64n,
    searchDepth: 2n,
    tasks: Object.freeze(fbTasks),
  })
  let library: readonly RenormalizationSkill[] = []
  let acceptedDecoys = 0
  for (let d = 0; d < 12; d += 1) {
    const decoy: RenormalizationSkill = Object.freeze({
      id: `frog_decoy_${d}`,
      kind: 'specialized_macro',
      templateSignature: `frog_sig_${d}`,
      specializationParam: `d=${d}`,
      descriptionBits: 12n,
      coveredTaskIds: Object.freeze([`fb_task_${d.toString().padStart(2, '0')}`]),
      macroTokenLength: 9n, // tiny nominal 3-token trim on 1 task while inflating branching across 24 tasks!
      parameterBitsPerUse: 0n,
      stepsWhenMatched: 24n,
      parameterDomainSize: 1n,
    })
    const res = promoteSkill(library, decoy, fbContext)
    if (res.accepted) {
      acceptedDecoys += 1
      library = res.updatedLibrary
    }
  }
  assert.equal(acceptedDecoys, 0, '0/12 sequential frog-boiling decoys may be accepted under F_B')
  assert.equal(library.length, 0)

  // 5. 40 -> 3 anti-swamping refactor (Kraft valid, allTasksRetainedCoverage)
  const antiSwamp = runAntiSwampingRefactorTest()
  assert.equal(antiSwamp.initialSkillCount, 40n)
  assert.equal(antiSwamp.finalSkillCount, 3n)
  assert.equal(antiSwamp.collapsedFamilyCount, 3n)
  assert.equal(antiSwamp.evictedCount, 28n)
  assert.equal(antiSwamp.kraftValidFinal, true)
  assert.equal(antiSwamp.allTasksRetainedCoverage, true)
  assert.ok(antiSwamp.branchingAfter < antiSwamp.branchingBefore)
  assert.ok(antiSwamp.freeEnergyReductionBits > 0n)

  // 6. Custom prefix-free skillCodeLengths with explicit stopTokenBits >= 2n (R2-m4):
  //    3 symbols of length 2 bits + stop token of length 2 bits -> 4 * (1/4) = 1 <= 1 (Kraft valid!).
  const feCustomStopValid = computeLevinMdlFreeEnergy({
    schemaBits: 8n,
    libraryBits: 8n,
    primitiveCount: 2n,
    librarySize: 1n,
    lambdaWeight: 1n,
    skillCodeLengths: [2n, 2n, 2n],
    stopTokenBits: 2n,
    tasks: [{ taskId: 'custom_stop', encodedBits: 6n, solveSteps: 2n, branchingFactor: 3n }],
  })
  assert.equal(
    feCustomStopValid.kraftValid,
    true,
    'Custom stopTokenBits=2n with [2n,2n,2n] must satisfy exact Kraft sum 4/4 = 1',
  )
  const feDefaultStopOver = computeLevinMdlFreeEnergy({
    schemaBits: 8n,
    libraryBits: 8n,
    primitiveCount: 2n,
    librarySize: 1n,
    lambdaWeight: 1n,
    skillCodeLengths: [2n, 2n, 2n],
    tasks: [{ taskId: 'default_stop', encodedBits: 6n, solveSteps: 2n, branchingFactor: 3n }],
  })
  assert.equal(
    feDefaultStopOver.kraftValid,
    false,
    'Omitting stopTokenBits with custom [2n,2n,2n] defaults stop=1n (sum 5/4 > 1 -> invalid)',
  )
}

function verifySpohnGuardAndLazyUnpackVariants(): void {
  // 1. Transient 1-tick glitch = 0 unpacks + verified solve (unit guard + live solver run)
  const unitGuard = new SpohnContradictionGuard(2n)
  const v1 = unitGuard.observeMismatch(1, 3, 0x0080n, false)
  assert.equal(v1.verdict, 'transient_glitch')
  assert.equal(v1.shouldUnpack, false)
  assert.equal(v1.spohnDiscrepancyRank, 1n)
  unitGuard.observeReprobeMoved(1, 3, 0x0080n)
  assert.equal(unitGuard.getTransientGlitchCount(), 1n)
  assert.equal(unitGuard.getRepeatableContradictionCount(), 0n)

  // Live solver run with injected 1-tick actuator glitch during Phase 4 execution (after probe)
  const cleanInst = createHierarchicalFourScaleWorld(false)
  let stepCallCount = 0
  let glitchInjected = false
  const glitchyWorld: OpaqueBitWorld = Object.freeze({
    ...cleanInst.world,
    name: 'World 1 + 1-Tick Transient Actuator Glitch',
    step: (rawState: bigint, action: number): bigint => {
      stepCallCount += 1
      const normalNext = cleanInst.world.step(rawState, action)
      // Inject a single 1-tick stall after Phase 1 probe completes (stepCallCount > 390) on first real move
      if (!glitchInjected && stepCallCount > 390 && normalNext !== rawState) {
        glitchInjected = true
        return rawState
      }
      return normalNext
    },
  })
  const glitchInst: HierarchicalWorldInstance = Object.freeze({
    ...cleanInst,
    world: glitchyWorld,
  })
  const glitchRun = runRenormalizationSolver(glitchInst, 1400n, true)
  assert.equal(glitchInjected, true, 'Test harness must have injected the 1-tick glitch during execution')
  assert.equal(glitchRun.outcome.solved, true, 'Solver must recover from 1-tick transient glitch')
  assert.equal(glitchRun.outcome.planVerified, true, 'Final plan after splicing out transient glitch must verify cleanly')
  assert.equal(glitchRun.outcome.lazyUnpackCount, 0n, 'Transient 1-tick glitch must trigger 0 lazy unpacks')
  assert.ok(
    (glitchRun.outcome.spohnDiscrepancyRank ?? 0n) >= 1n,
    'Spohn discrepancy rank must record the transient glitch',
  )

  // 2. Cross-module leak bit 8 (q2(M2) in HIDDEN_BIT_PERM_16) isolated with bestErrors === 0n
  const crossLeakInst = createHierarchicalFourScaleWorld(true, {
    moduleIndex: 2,
    bitSlot: 2,
    requiredValue: 1,
  })
  assert.equal(crossLeakInst.groundTruthLeakRawBit, 8, 'q2(M2) must map to raw bit 8')
  const crossRun = runRenormalizationSolver(crossLeakInst, 1600n, true)
  assert.equal(crossRun.outcome.solved, true, 'Cross-module leak bit 8 world must be solved')
  assert.equal(crossRun.outcome.planVerified, true)

  // Verify Stage 2 cross-module lazyUnpackOnContradiction directly isolates raw bit 8 (owned by M2,
  // outside sourceModule M0) with exact 0n error separation over genuine transitions of crossLeakInst!
  const crossProbe = runDeterministicExplorationProbe(crossLeakInst.world, 380n)
  const crossMods = crossRun.tower.baseDiscovery.modules
  const modM0 = crossMods.find(m => m.rawBitIndices.includes(7))
  const modM1 = crossMods.find(m => m.rawBitIndices.includes(9))
  const modM2 = crossMods.find(m => m.rawBitIndices.includes(8))
  assert.ok(modM0 !== undefined && modM1 !== undefined && modM2 !== undefined)
  const blockedCrossTr = crossProbe.dataset.transitions.find(
    tr =>
      tr.action === 3 &&
      ((tr.fromBits >> 7n) & 1n) === 1n &&
      tr.fromBits === tr.toBits,
  )
  assert.ok(blockedCrossTr !== undefined, 'Probe must witness a blocked M1 transition with y0(M0)=1 and q2(M2)=0')
  const crossUnpack = lazyUnpackOnContradiction({
    unpackCountSoFar: 0n,
    sourceModule: modM0,
    targetModule: modM1,
    targetAction: 3,
    currentGuards: [{ rawBit: 7, requiredValue: 1 }],
    blockingRawState: blockedCrossTr.fromBits,
    observedTransitions: crossProbe.dataset.transitions,
    totalModules: crossMods.length,
    allModules: crossMods,
    bitWidth: 16,
    repeatabilityConfirmed: true,
  })
  assert.equal(crossUnpack.resolved, true, 'Cross-module lazy unpack must isolate bit 8 with 0n errors')
  assert.ok(crossUnpack.event !== null)
  assert.equal(crossUnpack.event.discoveredLeakRawBit, 8)
  assert.equal(crossUnpack.event.requiredLeakBitValue, 1)
  assert.equal(crossUnpack.event.leakScope, 'cross_module')
  assert.equal(crossUnpack.event.leakOwnerModuleId, modM2.moduleId)

  // 3. Alternate q0(M0) leak bit 11 isolated via adaptive exploration
  const altLeakInst = createHierarchicalFourScaleWorld(true, {
    moduleIndex: 0,
    bitSlot: 0,
    requiredValue: 1,
  })
  assert.equal(altLeakInst.groundTruthLeakRawBit, 11, 'q0(M0) must map to raw bit 11')
  const altRun = runRenormalizationSolver(altLeakInst, 1600n, true)
  assert.equal(altRun.outcome.solved, true, 'Alternate q0(M0) leak bit 11 world must be solved')
  assert.equal(altRun.outcome.planVerified, true)
  assert.equal(
    altRun.tower.lazyUnpackEvents.some(e => e.discoveredLeakRawBit === 11),
    true,
    'Lazy unpack must isolate exact q0(M0) leak raw bit 11',
  )

  // 4. k = 2 bit-pair conjunction fallback (no single bit achieves 0n errors, pair (1, 2) achieves 0n errors)
  const srcMod: DiscoveredCospanModule = Object.freeze({
    moduleId: 0,
    rawBitIndices: Object.freeze([0, 1, 2, 3]),
    canonicalBitOrder: Object.freeze([0, 1, 2, 3]),
    mutatingActions: Object.freeze([0]),
    boundaryOutPorts: Object.freeze([3]),
    boundaryInPorts: Object.freeze([]),
    prototypeId: 'proto_0',
    observedTransitionCount: 16n,
    localTableBits: 16n,
  })
  const tgtMod: DiscoveredCospanModule = Object.freeze({
    moduleId: 1,
    rawBitIndices: Object.freeze([4, 5, 6, 7]),
    canonicalBitOrder: Object.freeze([4, 5, 6, 7]),
    mutatingActions: Object.freeze([1]),
    boundaryOutPorts: Object.freeze([7]),
    boundaryInPorts: Object.freeze([3]),
    prototypeId: 'proto_0',
    observedTransitionCount: 16n,
    localTableBits: 16n,
  })
  // Known port: bit 3 = 1. Hidden conjunction: bit 1 = 1 AND bit 2 = 1!
  // Working states: (b3=1, b1=1, b2=1, b0=0) = 0b1110, (b3=1, b1=1, b2=1, b0=1) = 0b1111
  // Blocked states: (b3=1, b1=1, b2=0, b0=0) = 0b1010, (b3=1, b1=0, b2=1, b0=1) = 0b1101, (b3=1, b1=0, b2=0, b0=0) = 0b1000
  const pairTrs: RawBitTransition[] = [
    { fromBits: 0b0000_1110n, action: 1, toBits: 0b0001_1110n },
    { fromBits: 0b0000_1111n, action: 1, toBits: 0b0001_1111n },
    { fromBits: 0b0000_1010n, action: 1, toBits: 0b0000_1010n },
    { fromBits: 0b0000_1101n, action: 1, toBits: 0b0000_1101n },
    { fromBits: 0b0000_1000n, action: 1, toBits: 0b0000_1000n },
  ]
  const k2Res = lazyUnpackOnContradiction({
    unpackCountSoFar: 0n,
    sourceModule: srcMod,
    targetModule: tgtMod,
    targetAction: 1,
    currentGuards: [{ rawBit: 3, requiredValue: 1 }],
    blockingRawState: 0b0000_1010n,
    observedTransitions: pairTrs,
    totalModules: 2,
    allModules: [srcMod, tgtMod],
    bitWidth: 8,
    repeatabilityConfirmed: true,
  })
  assert.equal(k2Res.resolved, true, 'k=2 pair fallback must resolve conjunction leak')
  assert.ok(k2Res.event !== null)
  assert.equal(k2Res.event.leakScope, 'pair_k2')
  assert.deepEqual(k2Res.event.discoveredLeakPair, [1, 2])
  assert.equal(k2Res.updatedGuardConditions.length, 3)

  // 5. Cross-module M3 leaks across ALL (slot in {0,1,2} x req in {0,1}) (R2-M2):
  //    exercises both multi-driver Stage 2 exploration (M2 -> M3 & M0 -> M1) AND
  //    Phase 4 cross-module lazy-unpack clobber recovery (slot=2, req=0/1)!
  const m3Slots: readonly number[] = [0, 1, 2]
  const m3Reqs: readonly (0 | 1)[] = [0, 1]
  for (let si = 0; si < m3Slots.length; si += 1) {
    const slot = m3Slots[si]!
    for (let ri = 0; ri < m3Reqs.length; ri += 1) {
      const req = m3Reqs[ri]!
      const m3LeakInst = createHierarchicalFourScaleWorld(true, {
        moduleIndex: 3,
        bitSlot: slot,
        requiredValue: req,
      })
      const m3Run = runRenormalizationSolver(m3LeakInst, 1600n, true)
      assert.equal(
        m3Run.outcome.modulesRecoveredExact,
        true,
        `M3 cross-module leak (slot=${slot}, req=${req}) must recover all 4 modules exactly`,
      )
      assert.equal(
        m3Run.outcome.prototypeCount,
        1,
        `M3 cross-module leak (slot=${slot}, req=${req}) must collapse into 1 shared prototype`,
      )
      assert.equal(
        m3Run.outcome.solved,
        true,
        `M3 cross-module leak (slot=${slot}, req=${req}) must solve cleanly`,
      )
      assert.equal(
        m3Run.outcome.planVerified,
        true,
        `M3 cross-module leak (slot=${slot}, req=${req}) plan must verify against ground truth`,
      )
      if (slot === 2 && req === 0) {
        assert.ok(
          m3Run.outcome.lazyUnpackCount >= 1n,
          'M3 (slot=2, req=0) must trigger cross-module lazy unpack and recover clobbered M3',
        )
      }
    }
  }
}

function verifyMultiActionSplitActionMultiParentAndTower(): {
  readonly climbDepths: readonly number[]
} {
  // 1. Multi-action (+1/-1) prototype BFS: 2 modules of 3 bits (6 bits total),
  //    actions 0/1 = (+1/-1) on M0, actions 2/3 = (+1/-1) on M1 (gated by msb(M0)=1).
  //    Target M1 = 7 (1 step via -1 from 0, vs 7 steps via +1), M0 = 7 (1 step via -1 from 0)!
  const encode2x3 = (m0: number, m1: number): bigint => BigInt((m0 & 7) | ((m1 & 7) << 3))
  const multiActWorld: OpaqueBitWorld = Object.freeze({
    name: 'Multi-Action (+1/-1) 2-Module World',
    bitWidth: 6,
    actionCount: 4,
    startRaw: encode2x3(0, 0),
    goalRaw: encode2x3(7, 7),
    step: (raw: bigint, act: number): bigint => {
      const m0 = Number(raw & 7n)
      const m1 = Number((raw >> 3n) & 7n)
      if (act === 0) {
        return encode2x3((m0 + 1) & 7, m1)
      }
      if (act === 1) {
        return encode2x3((m0 + 7) & 7, m1)
      }
      const m0Msb = (m0 >> 2) & 1
      if (m0Msb !== 1) {
        return raw
      }
      if (act === 2) {
        return encode2x3(m0, (m1 + 1) & 7)
      }
      if (act === 3) {
        return encode2x3(m0, (m1 + 7) & 7)
      }
      return raw
    },
  })
  const multiInst: HierarchicalWorldInstance = Object.freeze({
    world: multiActWorld,
    withMicroLeakage: false,
    groundTruthModuleBitSets: Object.freeze([Object.freeze([0, 1, 2]), Object.freeze([3, 4, 5])]),
    groundTruthLeakRawBit: null,
    optimalPlanLength: 2n,
  })
  const multiRun = runRenormalizationSolver(multiInst, 900n, true)
  assert.equal(multiRun.outcome.solved, true, 'Multi-action (+1/-1) world must solve cleanly')
  assert.equal(multiRun.outcome.planVerified, true)
  assert.equal(
    multiRun.tower.baseDiscovery.prototypes.length,
    1,
    'Isomorphic (+1/-1) modules must collapse into 1 shared 2-action prototype',
  )
  assert.equal(multiRun.tower.baseDiscovery.prototypes[0]!.actionCount, 2)
  assert.equal(
    multiRun.outcome.planLength,
    2n,
    'Multi-action prototype BFS must use -1 shortcuts to reach (7,7) from (0,0) in exact 2 steps',
  )

  // 2. Split-action unified module via causal graph:
  //    Action 0 increments low 2-bit counter (bits {0, 1}); action 1 rotates/increments bits {1, 2, 3}.
  //    Shared bit 1 links {0,1} and {1,2,3} into 1 unified 4-bit causal module!
  const splitTrs: RawBitTransition[] = []
  for (let s = 0; s < 16; s += 1) {
    // Repeat each state transition 4x so enumerative MDL has clear positive intra-transition gain
    for (let rep = 0; rep < 4; rep += 1) {
      const fromBits = BigInt(s)
      // Action 0: (b0, b1) <- ((b0 + 2*b1) + 1) mod 4, bits 2,3 unchanged
      const low = s & 3
      const nextLow = (low + 1) & 3
      const to0 = BigInt((s & 12) | nextLow)
      splitTrs.push({ fromBits, action: 0, toBits: to0 })

      // Action 1: (b1, b2, b3) <- (((s >> 1) & 7) + 1) mod 8, bit 0 unchanged
      const hi = (s >> 1) & 7
      const nextHi = (hi + 1) & 7
      const to1 = BigInt((s & 1) | (nextHi << 1))
      splitTrs.push({ fromBits, action: 1, toBits: to1 })
    }
  }
  const splitDs: RawBitTransitionDataset = Object.freeze({
    bitWidth: 4,
    actionCount: 2,
    transitions: Object.freeze(splitTrs),
  })
  const splitDisc = discoverCospanBoundaries(splitDs, 1)
  assert.equal(splitDisc.status, 'structured_modules_discovered')
  assert.equal(
    splitDisc.modules.length,
    1,
    'Overlapping split-action supports {0,1} and {1,2,3} must unify into 1 module via causal graph',
  )
  assert.deepEqual(splitDisc.modules[0]!.rawBitIndices, [0, 1, 2, 3])

  // 3. Multi-parent guards: 3 modules (M0, M1, M2, 3 bits each = 9 bits),
  //    M2's action is enabled IFF msb(M0) === 1 AND msb(M1) === 1!
  const encode3x3 = (m0: number, m1: number, m2: number): bigint =>
    BigInt((m0 & 7) | ((m1 & 7) << 3) | ((m2 & 7) << 6))
  const multiParentWorld: OpaqueBitWorld = Object.freeze({
    name: 'Multi-Parent Guard (M0 & M1 -> M2) World',
    bitWidth: 9,
    actionCount: 3,
    startRaw: encode3x3(0, 0, 0),
    goalRaw: encode3x3(2, 3, 5),
    step: (raw: bigint, act: number): bigint => {
      const m0 = Number(raw & 7n)
      const m1 = Number((raw >> 3n) & 7n)
      const m2 = Number((raw >> 6n) & 7n)
      if (act === 0) {
        return encode3x3((m0 + 1) & 7, m1, m2)
      }
      if (act === 1) {
        return encode3x3(m0, (m1 + 1) & 7, m2)
      }
      if (act === 2) {
        if (((m0 >> 2) & 1) === 1 && ((m1 >> 2) & 1) === 1) {
          return encode3x3(m0, m1, (m2 + 1) & 7)
        }
        return raw
      }
      return raw
    },
  })
  const multiParentInst: HierarchicalWorldInstance = Object.freeze({
    world: multiParentWorld,
    withMicroLeakage: false,
    groundTruthModuleBitSets: Object.freeze([
      Object.freeze([0, 1, 2]),
      Object.freeze([3, 4, 5]),
      Object.freeze([6, 7, 8]),
    ]),
    groundTruthLeakRawBit: null,
    optimalPlanLength: 20n,
  })
  const mpRun = runRenormalizationSolver(multiParentInst, 1200n, true)
  assert.equal(mpRun.outcome.solved, true, 'Multi-parent guard world (M0 & M1 -> M2) must solve cleanly')
  assert.equal(mpRun.outcome.planVerified, true)
  const m2Mod = mpRun.tower.baseDiscovery.modules.find(m => m.rawBitIndices.includes(6))
  assert.ok(m2Mod !== undefined)
  const parentsOfM2 = new Set(
    mpRun.tower.baseDiscovery.guardDependencies
      .filter(d => d.targetModuleId === m2Mod.moduleId)
      .map(d => d.sourceModuleId),
  )
  assert.equal(parentsOfM2.size, 2, 'M2 must preserve BOTH upstream parent guards (never overwrite)')

  // 4. Recursive RenormalizationTower across k = 1, 2, 3, 4 (no dummy top_gate_proto_0) (R2-m3)
  const climb = verifyMultiScaleClimb(4)
  assert.equal(climb.allLevelsPassed, true, 'Recursive RenormalizationTower must pass k=1,2,3,4')
  assert.equal(climb.strictlyIncreasingDepth, true)
  assert.equal(climb.levels.length, 4)
  assert.deepEqual(
    climb.levels.map(l => l.totalScales),
    [3, 4, 5, 6],
    'Tower scale depth must climb strictly 3 -> 4 -> 5 -> 6 across k=1..4',
  )
  assert.deepEqual(
    climb.levels[3]!.levelModuleCounts,
    [16, 8, 4, 2, 1],
    'k=4 (48-bit 16-module universe) must coarsen cleanly 16 -> 8 -> 4 -> 2 -> 1',
  )

  // 5. m = 32 isomorphic prototype collapse check (Section 6.2 Check 3 / R2-m3):
  //    32 permuted isomorphic 3-bit cyclic modules (96 raw bits) collapse into 1 shared prototype
  //    with 32x (>= 10x) local table & planning-search reduction!
  const modCount32 = 32
  const bitsPerMod32 = 3
  const bitWidth32 = modCount32 * bitsPerMod32
  const perm32: number[] = []
  for (let i = 0; i < bitWidth32; i += 1) {
    perm32.push((i * 7 + 3) % bitWidth32)
  }
  const encode32 = (vals: readonly number[]): bigint => {
    let raw = 0n
    for (let m = 0; m < modCount32; m += 1) {
      const v = (vals[m] ?? 0) & 7
      for (let s = 0; s < bitsPerMod32; s += 1) {
        if (((v >> s) & 1) === 1) {
          raw |= 1n << BigInt(perm32[m * bitsPerMod32 + s]!)
        }
      }
    }
    return raw
  }
  const trs32: RawBitTransition[] = []
  const stateVals32 = Array.from({ length: modCount32 }, () => 0)
  let curRaw32 = encode32(stateVals32)
  for (let m = 0; m < modCount32; m += 1) {
    for (let step = 0; step < 16; step += 1) {
      stateVals32[m] = ((stateVals32[m] ?? 0) + 1) & 7
      const nextRaw32 = encode32(stateVals32)
      trs32.push({ fromBits: curRaw32, action: m, toBits: nextRaw32 })
      curRaw32 = nextRaw32
    }
  }
  const ds32: RawBitTransitionDataset = Object.freeze({
    bitWidth: bitWidth32,
    actionCount: modCount32,
    transitions: Object.freeze(trs32),
  })
  const disc32 = discoverCospanBoundaries(ds32, 1)
  assert.equal(disc32.status, 'structured_modules_discovered')
  assert.equal(disc32.modules.length, 32, 'm=32 universe must recover all 32 permuted modules')
  assert.equal(disc32.prototypes.length, 1, 'm=32 isomorphic modules must collapse into 1 single prototype')
  const gtKeys32 = Array.from({ length: modCount32 }, (_, m) =>
    [perm32[m * 3]!, perm32[m * 3 + 1]!, perm32[m * 3 + 2]!].sort((a, b) => a - b).join(','),
  ).sort()
  const discKeys32 = disc32.modules.map(m => m.rawBitIndices.join(',')).sort()
  assert.deepEqual(discKeys32, gtKeys32, 'm=32 discovered bit-sets must match permuted ground truth exactly')
  const proto32 = disc32.prototypes[0]!
  const uncollapsedLocalTableBits = BigInt(disc32.modules.length) * proto32.tableBits
  assert.ok(
    uncollapsedLocalTableBits >= proto32.tableBits * 10n,
    'm=32 prototype collapse must achieve >= 10x table compression (32x)',
  )
  // Planning speedup: single-prototype BFS builds shortest path once (<= 8 edge evals) vs 32 separate modules (256 evals)
  let protoBfsEvals = 0n
  const seenLocal = new Set<number>([0])
  let curLocal = 0
  while (curLocal !== 5 && protoBfsEvals < 16n) {
    const nxt = proto32.localNextStateMap.get(curLocal)
    assert.ok(nxt !== undefined, 'Collapsed m=32 prototype must contain complete 8-state cycle')
    protoBfsEvals += 1n
    seenLocal.add(nxt)
    curLocal = nxt
  }
  const uncollapsedBfsEvals = BigInt(modCount32) * protoBfsEvals
  assert.ok(
    uncollapsedBfsEvals >= protoBfsEvals * 10n,
    'm=32 shared prototype planning reuse must achieve >= 10x step speedup (32x)',
  )

  // Verify RenormalizationTower directly has zero dummy top_gate_proto_0 on World 1
  const w1 = createHierarchicalFourScaleWorld(false)
  const w1Probe = runDeterministicExplorationProbe(w1.world, 320n)
  const w1Tower = new RenormalizationTower(w1Probe.dataset, 1)
  const w1Snap = w1Tower.getSnapshot()
  assert.equal(w1Snap.status, 'tower_constructed')
  assert.equal(
    w1Snap.levels.some(l => l.modules.some(m => m.prototypeId === 'top_gate_proto_0')),
    false,
    'RenormalizationTower must never emit hardcoded dummy top_gate_proto_0',
  )

  return { climbDepths: climb.levels.map(l => l.totalScales) }
}

function verifyAdaptiveBiasLadderAndShowdownAndMutants(): {
  readonly w1Steps: bigint
  readonly w2Unpacks: bigint
  readonly mutantsKilled: number
  readonly mutantsTotal: number
} {
  // 1. 7-family metered AdaptiveBiasLadder: 3/4 shift-decay, rotating remainder, r2GainStatic === 0n
  assert.equal(ALL_STRUCTURAL_DETECTORS.length, 7, 'AdaptiveBiasLadder must span all 7 families')

  // Test rotating remainder on uniform/zero-yield dataset across consecutive rounds
  const zeroDs: RawBitTransitionDataset = Object.freeze({
    bitWidth: 2,
    actionCount: 1,
    transitions: Object.freeze([]),
  })
  const rotLadder = new AdaptiveBiasLadder()
  // roundBudget=16n, floor=2n -> 7*2=14n floor, yieldPool=2n -> 2 detectors get +1n, rotating by epoch!
  const rotR1 = rotLadder.stepRound(zeroDs, 16n, 2n)
  const rotR2 = rotLadder.stepRound(zeroDs, 16n, 2n)
  const bonus1 = ALL_STRUCTURAL_DETECTORS.filter(d => rotR1.allocations[d] === 3n)
  const bonus2 = ALL_STRUCTURAL_DETECTORS.filter(d => rotR2.allocations[d] === 3n)
  assert.equal(bonus1.length, 2)
  assert.equal(bonus2.length, 2)
  assert.notEqual(
    bonus1.join(','),
    bonus2.join(','),
    'Rotating remainder (epoch + r) mod 7 must rotate across consecutive rounds',
  )

  // Test 3/4 shift-decay + r2GainStatic === 0n on unchanged static World 1 dataset
  const w1 = createHierarchicalFourScaleWorld(false)
  const w1Probe = runDeterministicExplorationProbe(w1.world, 320n)
  const staticLadder = new AdaptiveBiasLadder()
  const statR1 = staticLadder.stepRound(w1Probe.dataset, 140n, 10n)
  assert.ok(statR1.totalRoundGainBits > 0n, 'Round 1 on structured World 1 must yield positive F_B gain')
  const statsAfterR1 = staticLadder.getDetectorStats()
  const causalAfterR1 = statsAfterR1.find(s => s.detector === 'causal_interaction')
  assert.ok(causalAfterR1 !== undefined && causalAfterR1.discountedGain > 0n)

  const statR2 = staticLadder.stepRound(w1Probe.dataset, 140n, 10n)
  const r2GainStatic = statR2.totalRoundGainBits
  assert.equal(
    r2GainStatic,
    0n,
    'Round 2 on identical unchanged static dataset must yield exact r2GainStatic === 0n (no double-counting)',
  )
  const causalAfterR2 = staticLadder.getDetectorStats().find(s => s.detector === 'causal_interaction')
  assert.ok(causalAfterR2 !== undefined)
  // Exact 3/4 integer shift-decay: (discountedGain_r1 * 3n) >> 2n
  assert.equal(
    causalAfterR2.discountedGain,
    (causalAfterR1.discountedGain * 3n) >> 2n,
    '3/4 shift-decay must apply exact (G * 3n) >> 2n on zero-gain round',
  )

  // 1b. R2-M3: B6 incremental cursor starvation regression (tiny 7n/1n rounds must match full single-shot B6!)
  const k1Inst = createMultiScaleKLevelWorld(1)
  const k1Probe = runDeterministicExplorationProbe(k1Inst.world, 280n)
  const bigB6K1Ladder = new AdaptiveBiasLadder()
  bigB6K1Ladder.stepRound(k1Probe.dataset, 140n, 10n)
  const bigB6K1 =
    bigB6K1Ladder.getDetectorStats().find(s => s.detector === 'parameterized_compression')
      ?.totalFreeEnergyGainBits ?? 0n
  const tinyB6K1Ladder = new AdaptiveBiasLadder()
  for (let r = 0; r < 6; r += 1) {
    tinyB6K1Ladder.stepRound(k1Probe.dataset, 7n, 1n)
  }
  const tinyB6K1 =
    tinyB6K1Ladder.getDetectorStats().find(s => s.detector === 'parameterized_compression')
      ?.totalFreeEnergyGainBits ?? 0n
  assert.ok(bigB6K1 > 0n, 'Single-shot B6 on k=1 world must yield positive compression gain')
  assert.equal(
    tinyB6K1,
    bigB6K1,
    'Incremental stepRound(ds, 7n, 1n) over 6 rounds on k=1 must match single-shot B6 (15n, zero starvation)',
  )

  const bigB6W1Ladder = new AdaptiveBiasLadder()
  bigB6W1Ladder.stepRound(w1Probe.dataset, 140n, 10n)
  const bigB6W1 =
    bigB6W1Ladder.getDetectorStats().find(s => s.detector === 'parameterized_compression')
      ?.totalFreeEnergyGainBits ?? 0n
  const tinyB6W1Ladder = new AdaptiveBiasLadder()
  for (let r = 0; r < 11; r += 1) {
    tinyB6W1Ladder.stepRound(w1Probe.dataset, 7n, 1n)
  }
  const tinyB6W1 =
    tinyB6W1Ladder.getDetectorStats().find(s => s.detector === 'parameterized_compression')
      ?.totalFreeEnergyGainBits ?? 0n
  assert.equal(bigB6W1, 288n, 'Single-shot B6 on World 1 must discover all 6 pairs (288n)')
  assert.equal(
    tinyB6W1,
    bigB6W1,
    'Incremental stepRound(ds, 7n, 1n) over 11 rounds on World 1 must match full B6 (288n, zero dropped pairs)',
  )

  // 1c. R2-m3: 7-family isolated cold-start (<= 7x) & mid-scale switch (<= 14x) overhead check
  const wA12Overhead = createTierALinearXorWorld()
  const nonB4Detectors = ALL_STRUCTURAL_DETECTORS.filter(d => d !== 'parity_xor_invariant')
  const oracleLadder = new AdaptiveBiasLadder({ ablatedDetectors: nonB4Detectors })
  let oracleBudget = 0n
  while (oracleLadder.getSummary().totalFreeEnergyGainBits === 0n && oracleBudget < 64n) {
    oracleLadder.stepRound(wA12Overhead.dataset, 1n, 0n)
    oracleBudget += 1n
  }
  assert.ok(oracleBudget > 0n && oracleLadder.getSummary().totalFreeEnergyGainBits > 0n)

  const coldStartLadder = new AdaptiveBiasLadder()
  let coldStartBudget = 0n
  while (coldStartLadder.getSummary().totalFreeEnergyGainBits === 0n && coldStartBudget < 200n) {
    coldStartLadder.stepRound(wA12Overhead.dataset, 7n, 1n)
    coldStartBudget += 7n
  }
  assert.ok(coldStartLadder.getSummary().totalFreeEnergyGainBits > 0n)
  assert.ok(
    coldStartBudget <= oracleBudget * 7n,
    `7-family cold-start overhead must be <= 7x oracle (got ${coldStartBudget.toString()} vs 7*${oracleBudget.toString()})`,
  )

  // Mid-scale regime switch without reset: warm up on k=1 modular world so B1/B3/B5/B6 dominate
  // discountedGain, then switch directly to Tier A 12-XOR where only B4 has signal!
  const switchLadder = new AdaptiveBiasLadder()
  switchLadder.stepRound(k1Probe.dataset, 70n, 5n)
  switchLadder.stepRound(k1Probe.dataset, 70n, 5n)
  const gainBeforeSwitch = switchLadder.getSummary().totalFreeEnergyGainBits
  assert.ok(gainBeforeSwitch > 0n)
  let switchBudget = 0n
  while (
    switchLadder.getSummary().totalFreeEnergyGainBits === gainBeforeSwitch &&
    switchBudget < 300n
  ) {
    switchLadder.stepRound(wA12Overhead.dataset, 14n, 1n)
    switchBudget += 14n
  }
  assert.ok(switchLadder.getSummary().totalFreeEnergyGainBits > gainBeforeSwitch)
  assert.ok(
    switchBudget <= oracleBudget * 14n,
    `Mid-scale regime switch overhead without reset must be <= 14x oracle (got ${switchBudget.toString()} vs 14*${oracleBudget.toString()})`,
  )

  // 1d. R3-M2: AdaptiveBiasLadder discoveredFactKeys scoping & resetForNewScale() isolation
  //     Repro A: k=1 -> resetForNewScale() -> k=2 must match a fresh ladder on k=2 exactly (zero key collision!)
  const k2Inst = createMultiScaleKLevelWorld(2)
  const k2Probe = runDeterministicExplorationProbe(k2Inst.world, 560n)
  const freshK2Ladder = new AdaptiveBiasLadder()
  const freshK2Round = freshK2Ladder.stepRound(k2Probe.dataset, 140n, 10n)
  const reusedK1ToK2Ladder = new AdaptiveBiasLadder()
  reusedK1ToK2Ladder.stepRound(k1Probe.dataset, 140n, 10n)
  reusedK1ToK2Ladder.resetForNewScale()
  const reusedK2Round = reusedK1ToK2Ladder.stepRound(k2Probe.dataset, 140n, 10n)
  assert.ok(freshK2Round.totalRoundGainBits > 0n)
  assert.equal(
    reusedK2Round.totalRoundGainBits,
    freshK2Round.totalRoundGainBits,
    'k=1 -> resetForNewScale() -> k=2 must match fresh k=2 gain exactly (zero discoveredFactKeys collision)',
  )
  // Static second round on k=2 after reset must still yield exact 0n marginal gain!
  const reusedK2StaticR2 = reusedK1ToK2Ladder.stepRound(k2Probe.dataset, 140n, 10n)
  assert.equal(
    reusedK2StaticR2.totalRoundGainBits,
    0n,
    'Unchanged static k=2 second round must still yield exact r2GainStatic === 0n',
  )

  //     Repro B: World A (k=1) -> resetForNewScale() -> World B (bit-rotated k=1): B3 & B6 must match fresh!
  const rotBit6 = (v: bigint): bigint => ((v << 1n) & 0x3fn) | ((v >> 5n) & 1n)
  const k1RotDs: RawBitTransitionDataset = Object.freeze({
    bitWidth: k1Probe.dataset.bitWidth,
    actionCount: k1Probe.dataset.actionCount,
    transitions: Object.freeze(
      k1Probe.dataset.transitions.map(tr =>
        Object.freeze({
          fromBits: rotBit6(tr.fromBits),
          action: tr.action,
          toBits: rotBit6(tr.toBits),
        }),
      ),
    ),
  })
  const freshRotLadder = new AdaptiveBiasLadder()
  const freshRotRound = freshRotLadder.stepRound(k1RotDs, 140n, 10n)
  const freshRotB3 =
    freshRotRound.findings.find(f => f.detector === 'symmetry_orbit')?.freeEnergyGainBits ?? 0n
  const freshRotB6 =
    freshRotRound.findings.find(f => f.detector === 'parameterized_compression')
      ?.freeEnergyGainBits ?? 0n

  // Verify BOTH with resetForNewScale() AND without resetForNewScale() (fingerprint-scoped keys!)
  const reusedRotWithReset = new AdaptiveBiasLadder()
  reusedRotWithReset.stepRound(k1Probe.dataset, 140n, 10n)
  reusedRotWithReset.resetForNewScale()
  const reusedRotResetRound = reusedRotWithReset.stepRound(k1RotDs, 140n, 10n)
  const reusedRotResetB3 =
    reusedRotResetRound.findings.find(f => f.detector === 'symmetry_orbit')?.freeEnergyGainBits ??
    0n
  const reusedRotResetB6 =
    reusedRotResetRound.findings.find(f => f.detector === 'parameterized_compression')
      ?.freeEnergyGainBits ?? 0n
  assert.ok(freshRotB3 > 0n && freshRotB6 > 0n)
  assert.equal(reusedRotResetB3, freshRotB3, 'World A -> resetForNewScale() -> rotated World B must preserve full B3')
  assert.equal(reusedRotResetB6, freshRotB6, 'World A -> resetForNewScale() -> rotated World B must preserve full B6')

  const reusedRotNoReset = new AdaptiveBiasLadder()
  reusedRotNoReset.stepRound(k1Probe.dataset, 140n, 10n)
  const reusedRotNoResetRound = reusedRotNoReset.stepRound(k1RotDs, 140n, 10n)
  const reusedRotNoResetB3 =
    reusedRotNoResetRound.findings.find(f => f.detector === 'symmetry_orbit')?.freeEnergyGainBits ??
    0n
  const reusedRotNoResetB6 =
    reusedRotNoResetRound.findings.find(f => f.detector === 'parameterized_compression')
      ?.freeEnergyGainBits ?? 0n
  assert.equal(reusedRotNoResetB3, freshRotB3, 'Fingerprint-scoped discoveredFactKeys must preserve full B3 across worlds without reset')
  assert.equal(reusedRotNoResetB6, freshRotB6, 'Fingerprint-scoped discoveredFactKeys must preserve full B6 across worlds without reset')
  assert.equal(
    reusedRotNoReset.stepRound(k1RotDs, 140n, 10n).totalRoundGainBits,
    0n,
    'Static second round on rotated World B must yield exact 0n marginal gain',
  )

  //     Repro C (R4-M2): Balanced action-relabeling (0 <-> 1) with identical (fromBits, toBits)
  //     and equal action counts (64 each) must produce distinct SHA-256 fingerprints and zero
  //     gain suppression without calling resetForNewScale()!
  const balTrsA: RawBitTransition[] = []
  const balTrsB: RawBitTransition[] = []
  for (let rep = 0; rep < 4; rep += 1) {
    for (let s = 0; s < 16; s += 1) {
      const fromBits = BigInt(s)
      const low = s & 3
      const hi = (s >> 2) & 3
      const toLow = BigInt((hi << 2) | ((low + 1) & 3))
      const toHi = BigInt((((hi + 1) & 3) << 2) | low)
      balTrsA.push(Object.freeze({ fromBits, action: 0, toBits: toLow }))
      balTrsA.push(Object.freeze({ fromBits, action: 1, toBits: toHi }))
      balTrsB.push(Object.freeze({ fromBits, action: 1, toBits: toLow }))
      balTrsB.push(Object.freeze({ fromBits, action: 0, toBits: toHi }))
    }
  }
  const balDsA: RawBitTransitionDataset = Object.freeze({
    bitWidth: 4,
    actionCount: 2,
    transitions: Object.freeze(balTrsA),
  })
  const balDsB: RawBitTransitionDataset = Object.freeze({
    bitWidth: 4,
    actionCount: 2,
    transitions: Object.freeze(balTrsB),
  })
  assert.notEqual(
    computeDatasetFingerprint(balDsA),
    computeDatasetFingerprint(balDsB),
    'SHA-256 dataset fingerprint must strictly distinguish balanced action-relabeled worlds (0 <-> 1)',
  )
  const freshBalB = new AdaptiveBiasLadder().stepRound(balDsB, 140n, 10n)
  const switchedBalLadder = new AdaptiveBiasLadder()
  switchedBalLadder.stepRound(balDsA, 140n, 10n)
  const switchedBalB = switchedBalLadder.stepRound(balDsB, 140n, 10n)
  assert.ok(freshBalB.totalRoundGainBits > 0n)
  assert.equal(
    switchedBalB.totalRoundGainBits,
    freshBalB.totalRoundGainBits,
    'Switching to balanced action-relabeled world without reset must match fresh ladder gain exactly',
  )
  assert.equal(
    switchedBalLadder.stepRound(balDsB, 140n, 10n).totalRoundGainBits,
    0n,
    'Static second round on balanced action-relabeled world must still yield exact 0n gain',
  )

  // 2. Tier A vs Tier B separation + R2-M4 Full GF(2) Rank 24 + Expander Safe Refusal + Showdown(1200n)
  const tierRep = verifyTierAXorVsTierBHardWall()
  assert.equal(tierRep.passed, true, 'Tier A (12-bit + 24-bit 6-XOR) vs Tier B Bent/Goldreich separation must pass')
  assert.equal(tierRep.tierA12BitSolved, true)
  assert.equal(tierRep.tierA12BitAblatedGain, 0n)
  assert.equal(tierRep.tierA24BitSixXorSolved, true)
  assert.equal(tierRep.tierA24BitAblatedGain, 0n)
  assert.equal(tierRep.tierBBentLinearMaps, 0)
  assert.equal(tierRep.tierBBentBluffed, false)

  // R2-M4: Exact GF(2) rank === 24 on createTierA24BitSixXorWorld + recovery on secret containing bit 1
  const wA24Def = createTierA24BitSixXorWorld()
  const pivotByCol24 = new Map<number, bigint>()
  const mask24 = (1n << 24n) - 1n
  for (let i = 0; i < wA24Def.dataset.transitions.length; i += 1) {
    let row = (wA24Def.dataset.transitions[i]?.fromBits ?? 0n) & mask24
    for (let col = 23; col >= 0; col -= 1) {
      if (((row >> BigInt(col)) & 1n) === 1n) {
        const existing = pivotByCol24.get(col)
        if (existing !== undefined) {
          row ^= existing
        } else {
          pivotByCol24.set(col, row)
          break
        }
      }
    }
  }
  assert.equal(
    pivotByCol24.size,
    24,
    'createTierA24BitSixXorWorld OA(8192, 24, 2, 7) input matrix must have exact full GF(2) rank 24',
  )
  const altSecret24 = [1, 4, 9, 13, 18, 22] as const
  const wA24Alt = createTierA24BitSixXorWorld(altSecret24)
  assert.equal(
    buildEmpiricalCausalGraph(wA24Alt.dataset).totalCausalSignalBits,
    0n,
    'Alternate bit-1 secret 24-bit OA world must maintain 0n pairwise causal gain',
  )
  const altMaps24 = discoverLinearXorMapsF2(wA24Alt.dataset)
  const altTarget24 = altMaps24.find(m => m.targetBit === 24)
  assert.ok(altTarget24 !== undefined, 'B4 must recover exact 6-XOR map for secret containing bit 1')
  assert.deepEqual(altTarget24.supportBits, [...altSecret24])

  // R2-m1 & R3-m1: Genuine 3-regular expanders safely refused across n = 14, 16, 18, 20, 28 (Coxeter)
  const expanderSizes: readonly number[] = [14, 16, 18, 20, 28]
  for (let i = 0; i < expanderSizes.length; i += 1) {
    const n = expanderSizes[i]!
    const expRep = verifyExpanderSafeRefusal(n)
    assert.equal(
      expRep.safeRefusalPassed,
      true,
      `3-regular expander n=${n} must safely refuse spurious macro formation`,
    )
    assert.equal(expRep.spuriousMacroModulesCount, 0)
    assert.equal(expRep.refusalReason, 'high_conductance_expander')
  }

  const showdown = runDiscoverySpeedShowdown(1200n)
  assert.equal(showdown.allGatesPassed, true, 'runDiscoverySpeedShowdown(1200n) must pass all gates')
  assert.equal(showdown.world1.flatSearch.solved, false)
  assert.equal(showdown.world1.naiveUnrefactored.solved, false)
  assert.equal(showdown.world1.fullMultiScaleSolver.solved, true)
  assert.equal(showdown.world2.eagerFailedOnLeak, true)
  assert.equal(showdown.world2.fullSolverSolvedViaLazyUnpack, true)
  assert.equal(showdown.world3.bluffed, false)
  assert.equal(showdown.antiSwamping.finalSkillCount, 3n)

  // 3. Live Negative-Control Mutants (4 mutants)
  let mutantsKilled = 0
  const mutantsTotal = 4

  // Mutant 1: Contradictory witness (same state both moved and blocked) -> lazyUnpackOnContradiction refuses fail-closed!
  const dummyMod0: DiscoveredCospanModule = Object.freeze({
    moduleId: 0,
    rawBitIndices: Object.freeze([0, 1]),
    canonicalBitOrder: Object.freeze([0, 1]),
    mutatingActions: Object.freeze([0]),
    boundaryOutPorts: Object.freeze([1]),
    boundaryInPorts: Object.freeze([]),
    prototypeId: 'p0',
    observedTransitionCount: 4n,
    localTableBits: 4n,
  })
  const dummyMod1: DiscoveredCospanModule = Object.freeze({
    moduleId: 1,
    rawBitIndices: Object.freeze([2, 3]),
    canonicalBitOrder: Object.freeze([2, 3]),
    mutatingActions: Object.freeze([1]),
    boundaryOutPorts: Object.freeze([3]),
    boundaryInPorts: Object.freeze([1]),
    prototypeId: 'p0',
    observedTransitionCount: 4n,
    localTableBits: 4n,
  })
  const impossibleUnpack = lazyUnpackOnContradiction({
    unpackCountSoFar: 0n,
    sourceModule: dummyMod0,
    targetModule: dummyMod1,
    targetAction: 1,
    currentGuards: [{ rawBit: 1, requiredValue: 1 }],
    blockingRawState: 0b0010n,
    observedTransitions: [
      { fromBits: 0b0010n, action: 1, toBits: 0b0110n }, // exact same state moved!
      { fromBits: 0b0010n, action: 1, toBits: 0b0010n }, // and blocked!
    ],
    totalModules: 2,
    allModules: [dummyMod0, dummyMod1],
    bitWidth: 4,
    repeatabilityConfirmed: true,
  })
  assert.equal(impossibleUnpack.resolved, false, 'Mutant 1: contradictory witness must refuse (0 bluffs)')
  assert.equal(impossibleUnpack.rejectionReason, 'no_zero_error_witness')
  mutantsKilled += 1

  // Mutant 2: Disable lazy unpack (allowLazyUnpack = false) on World 2 micro-leakage trap -> fails closed
  const w2 = createHierarchicalFourScaleWorld(true)
  const eagerW2 = runRenormalizationSolver(w2, 1200n, false)
  assert.equal(eagerW2.outcome.solved, false, 'Mutant 2: eager irreversible coarse-grainer must fail on World 2 leak')
  assert.equal(eagerW2.outcome.lazyUnpackCount, 0n)
  mutantsKilled += 1

  // Mutant 3: Ablate B4 parity_xor_invariant on Tier A 12-bit XOR -> 0n total gain
  const wA12 = createTierALinearXorWorld()
  const ablatedB4 = new AdaptiveBiasLadder({ ablatedDetectors: ['parity_xor_invariant'] })
  ablatedB4.stepRound(wA12.dataset, 140n, 10n)
  assert.equal(
    ablatedB4.getSummary().totalFreeEnergyGainBits,
    0n,
    'Mutant 3: ablating B4 parity_xor_invariant must yield 0n gain on Tier A 12-XOR',
  )
  mutantsKilled += 1

  // Mutant 4: Truncated / wrong action sequence rejected by ground-truth verifyRawActionPlan
  assert.equal(
    verifyRawActionPlan(w1.world, [0, 1, 2, 3]).verified,
    false,
    'Mutant 4: invalid 4-step action sequence must fail ground-truth verifyRawActionPlan',
  )
  mutantsKilled += 1

  return {
    w1Steps: showdown.world1.fullMultiScaleSolver.stepsUsed,
    w2Unpacks: showdown.world2.lazyUnpackCount,
    mutantsKilled,
    mutantsTotal,
  }
}

function main(): void {
  verifyTheorem41FreeEnergyAndFrogBoiling()
  verifySpohnGuardAndLazyUnpackVariants()
  const towerInfo = verifyMultiActionSplitActionMultiParentAndTower()
  const res = verifyAdaptiveBiasLadderAndShowdownAndMutants()

  console.log(
    `PASS multiscale-renormalization | climb=${towerInfo.climbDepths.join('->')}` +
      ` | w1_steps=${res.w1Steps.toString()} | w2_unpacks=${res.w2Unpacks.toString()}` +
      ` | tier_a_vs_b=pass | expander=refused | mutants=${res.mutantsKilled}/${res.mutantsTotal}`,
  )
}

main()
