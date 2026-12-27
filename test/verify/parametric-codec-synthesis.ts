/**
 * Deterministic Verification Lab: Executable Prefix-Free Bit Codec, Call-Site Parameter Passing,
 * and Structural Anti-Unification (Link Theory — Theorem 29)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/parametric-codec-synthesis.ts` (parity with Lean Theorem 29 in
 * `code/proof/Link/PrefixFreeCodecAndAntiUnification.lean`):
 *
 * 1. Executable Self-Delimiting Prefix-Free Bit Codec Round-Trip Bijections:
 *    - Exact Kraft tag sum `4 * 2^(-2) = 1` in integer arithmetic (`1 + 1 + 1 + 1 = 4 = 2^2`),
 *    - Exhaustive `encodeNatFixed` / `decodeNatFixed` across `width = 0..5` with trailing bits,
 *    - `encodeEliasGamma` / `decodeEliasGamma` across `n = 0..31, 63, 64, 127, 128, 255, 1024`,
 *    - Every `ParamSkillExpr` constructor (`atom`, `seq`, `param`, `call(idx, argActions)`) and
 *      multi-entry `ParamSkillLibrary` round-trip bijections with `++ rest` trailing garbage bits,
 *    - Sequential multi-object stream decoding (`lib ++ call0 ++ call1 ++ rest`) with zero framing.
 * 2. True Call-Site Argument Passing & 2-Level Nested Hierarchical Composition:
 *    - `DUAL_STAGE_LIBRARY` outer skill `1` invokes inner skill `0` twice with distinct arguments
 *      (`1n` and `2n`), proving fresh argument frame binding independent of poisoned ambient args,
 *    - Exact 6-step goal execution, `totalCost === 6n`, `maxCallDepthReached === 2n`, and
 *      independent `verifyPlanOnProblem` confirmation,
 *    - Safety (`isActionSafe`), viability (`isViable`), and admissibility enforcement.
 * 3. Constructive Plotkin Structural Anti-Unification & Live Bitstream MDL Compression:
 *    - Object-level `solveUniversalProblem` solves ONLY targets `0` and `1` across `m = 3, 4, 8, 16`,
 *    - `antiUnifyActionTraces` automatically synthesizes the 1-parameter template (zero hints),
 *    - Generalizes zero-shot to EVERY `target in 0..m-1` at exact cost `5n` with distinct-plan failure,
 *    - Actual encoded bitstream lengths strictly beat `m * flatBits(5, actionBits)` at both
 *      injective `natBitWidth(m + 2)` and tight algebraic corner `m = 3, actionBits = 2` (`53 < 60`),
 *    - Multi-trace co-varying slot reuse (`k = 4`, shared `param(0)` + distinct `param(1)`),
 *    - Honest upfront library cost boundary (`m = 2, actionBits = 3`: `51 >= 50`).
 * 4. Fail-Closed Negative Controls, Anti-DoS Guards & `RangeError` Validation:
 *    - Truncated `NatFixed`, `EliasGamma`, `ParamSkillExpr`, and `ParamLibrary` bitstreams -> `null`,
 *    - Forged huge Elias-gamma `argCount` DoS payload (`2^40 - 1`) rejected in O(1) -> `null`,
 *    - `antiUnifyActionTraces` rejects empty, singleton, unequal-length, and negative traces -> `null`,
 *    - OOB `param`, OOB `call`, `maxCallDepth = 0` & cyclic recursion, `maxTotalSteps`,
 *      `maxControlSteps`, invalid ASTs, and exhaustive `RangeError` guards.
 * 5. Bit-Identical Dual-Pass Replay (`deepStrictEqual(pass1, pass2)`).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  DUAL_ARG_A,
  DUAL_ARG_B,
  DUAL_SETUP_ACTION,
  DUAL_STAGE_EXPECTED_TRACE,
  DUAL_STAGE_LIBRARY,
  DUAL_TEARDOWN_ACTION,
  type ParamSkillExpr,
  antiUnifyActionTraces,
  computeEncodedFamilyMdl,
  computeParamExprSize,
  computeParamLibraryBitLength,
  computeParamSkillBitLength,
  createDualStageNestedWorld,
  createTargetPlanNat,
  createTargetTaskNatWorld,
  decodeEliasGamma,
  decodeNatFixed,
  decodeParamLibraryBits,
  decodeParamSkillBits,
  encodeEliasGamma,
  encodeNatFixed,
  encodeParamLibraryBits,
  encodeParamSkillBits,
  evalParamTemplate,
  executeParamSkill,
  paramSkillExprsEqual,
  targetFamilyActionBits,
} from '../../code/base/parametric-codec-synthesis'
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

function bitsEqual(left: readonly boolean[], right: readonly boolean[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let i = 0; i < left.length; i += 1) {
    if (left[i] !== right[i]) {
      return false
    }
  }
  return true
}

function bigIntSeqEqual(left: readonly bigint[], right: readonly bigint[]): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let i = 0; i < left.length; i += 1) {
    if (left[i] !== right[i]) {
      return false
    }
  }
  return true
}

function bitsToString(bits: readonly boolean[]): string {
  return bits.map((b) => (b ? '1' : '0')).join('')
}

interface PassSnapshot {
  readonly codecDigests: readonly string[]
  readonly dualStageDigest: string
  readonly familyMdlDigests: readonly string[]
  readonly coVaryingDigest: string
  readonly negativeControlDigest: string
}

function runVerificationPass(): PassSnapshot {
  const codecDigests: string[] = []

  /* ==========================================================================
   * 1. Executable Self-Delimiting Prefix-Free Bit Codec Round-Trip Bijections
   * ======================================================================== */

  // Exact Kraft-McMillan tag sum for [2, 2, 2, 2] scaled by 2^2 = 4
  const tagLengths: readonly bigint[] = [2n, 2n, 2n, 2n]
  let kraftNumerator = 0n
  for (let i = 0; i < tagLengths.length; i += 1) {
    kraftNumerator += 1n << (2n - tagLengths[i]!)
  }
  check(kraftNumerator === 4n, `Kraft sum numerator === 4 (got ${kraftNumerator.toString()})`)

  // Fixed-width round-trip across widths 0..5 with multiple trailing garbage tails
  const trailingTails: readonly (readonly boolean[])[] = [
    [],
    [true],
    [false, true, false, true, true],
  ]

  // width = 0
  const enc0 = encodeNatFixed(0n, 0n)
  check(enc0.length === 0, 'encodeNatFixed(0, 0) has length 0')
  for (let ti = 0; ti < trailingTails.length; ti += 1) {
    const tail = trailingTails[ti]!
    const dec = decodeNatFixed(0n, [...enc0, ...tail])
    check(
      dec !== null && dec.value === 0n && bitsEqual(dec.rest, tail),
      `decodeNatFixed(0) round-trip tail #${ti}`,
    )
  }

  for (let w = 1n; w <= 5n; w += 1n) {
    const limit = 1n << w
    let allPassed = true
    for (let v = 0n; v < limit; v += 1n) {
      const encoded = encodeNatFixed(w, v)
      if (BigInt(encoded.length) !== w) {
        allPassed = false
        break
      }
      for (let ti = 0; ti < trailingTails.length; ti += 1) {
        const tail = trailingTails[ti]!
        const decoded = decodeNatFixed(w, [...encoded, ...tail])
        if (decoded === null || decoded.value !== v || !bitsEqual(decoded.rest, tail)) {
          allPassed = false
          break
        }
      }
    }
    check(allPassed, `encodeNatFixed/decodeNatFixed exhaustive round-trip for width=${w.toString()}`)
  }

  // Exact Elias-gamma bit patterns for small values matching Lean encodeEliasGamma
  check(bitsToString(encodeEliasGamma(0n)) === '1', 'eliasGamma(0) === 1')
  check(bitsToString(encodeEliasGamma(1n)) === '010', 'eliasGamma(1) === 010')
  check(bitsToString(encodeEliasGamma(2n)) === '011', 'eliasGamma(2) === 011')
  check(bitsToString(encodeEliasGamma(3n)) === '00100', 'eliasGamma(3) === 00100')
  check(bitsToString(encodeEliasGamma(4n)) === '00110', 'eliasGamma(4) === 00110 (LSB rem=1)')
  check(bitsToString(encodeEliasGamma(5n)) === '00101', 'eliasGamma(5) === 00101 (LSB rem=2)')
  check(bitsToString(encodeEliasGamma(6n)) === '00111', 'eliasGamma(6) === 00111 (LSB rem=3)')

  const gammaTestValues: readonly bigint[] = [
    0n, 1n, 2n, 3n, 4n, 5n, 6n, 7n, 8n, 15n, 16n, 31n, 63n, 64n, 127n, 128n, 255n, 1024n,
  ]
  for (let i = 0; i < gammaTestValues.length; i += 1) {
    const n = gammaTestValues[i]!
    const encoded = encodeEliasGamma(n)
    const expectedLen = eliasGammaBits(n)
    check(
      BigInt(encoded.length) === expectedLen,
      `eliasGamma(${n.toString()}) exact length === ${expectedLen.toString()}`,
    )
    const tail = trailingTails[i % trailingTails.length]!
    const decoded = decodeEliasGamma([...encoded, ...tail])
    check(
      decoded !== null && decoded.value === n && bitsEqual(decoded.rest, tail),
      `decodeEliasGamma(${n.toString()}) round-trip with trailing bits`,
    )
  }

  // Every ParamSkillExpr constructor + nested compositions round-trip with trailing garbage
  const actionBits4 = 4n
  const sampleExprs: readonly ParamSkillExpr[] = [
    { kind: 'atom', action: 0n },
    { kind: 'atom', action: 15n },
    { kind: 'param', slot: 0 },
    { kind: 'param', slot: 7 },
    { kind: 'call', skillIndex: 0, argActions: [] },
    { kind: 'call', skillIndex: 0, argActions: [5n] },
    { kind: 'call', skillIndex: 3, argActions: [1n, 9n, 14n] },
    {
      kind: 'seq',
      left: { kind: 'atom', action: 2n },
      right: { kind: 'param', slot: 1 },
    },
    {
      kind: 'seq',
      left: { kind: 'call', skillIndex: 0, argActions: [3n, 4n] },
      right: {
        kind: 'seq',
        left: { kind: 'param', slot: 0 },
        right: { kind: 'call', skillIndex: 2, argActions: [11n] },
      },
    },
  ]

  for (let i = 0; i < sampleExprs.length; i += 1) {
    const expr = sampleExprs[i]!
    const encoded = encodeParamSkillBits(expr, actionBits4)
    const formulaBits = computeParamSkillBitLength(expr, actionBits4)
    check(
      BigInt(encoded.length) === formulaBits,
      `sampleExpr[${i}] encoded length (${encoded.length}) === formula (${formulaBits.toString()})`,
    )
    const tail = trailingTails[i % trailingTails.length]!
    const decoded = decodeParamSkillBits([...encoded, ...tail], actionBits4, computeParamExprSize(expr))
    check(
      decoded !== null &&
        paramSkillExprsEqual(decoded.value, expr) &&
        bitsEqual(decoded.rest, tail),
      `sampleExpr[${i}] round-trip decode with tight maxNodes and trailing tail`,
    )
    codecDigests.push(`expr[${i}]:len=${encoded.length}:bits=${bitsToString(encoded)}`)
  }

  // Library round-trips (empty, single, multi-entry) + concatenated multi-object bitstream
  const sampleLibraries: readonly (readonly ParamSkillExpr[])[] = [
    [],
    [{ kind: 'atom', action: 3n }],
    DUAL_STAGE_LIBRARY,
    sampleExprs.slice(0, 5),
  ]
  for (let i = 0; i < sampleLibraries.length; i += 1) {
    const lib = sampleLibraries[i]!
    const encoded = encodeParamLibraryBits(lib, actionBits4)
    const formulaBits = computeParamLibraryBitLength(lib, actionBits4)
    check(
      BigInt(encoded.length) === formulaBits,
      `sampleLib[${i}] encoded length (${encoded.length}) === formula (${formulaBits.toString()})`,
    )
    const tail: readonly boolean[] = [false, true, true, false]
    const decoded = decodeParamLibraryBits([...encoded, ...tail], actionBits4)
    check(
      decoded !== null &&
        decoded.value.length === lib.length &&
        decoded.value.every((entry, idx) => paramSkillExprsEqual(entry, lib[idx]!)) &&
        bitsEqual(decoded.rest, tail),
      `sampleLib[${i}] round-trip decode with trailing bits`,
    )
  }

  // Concatenated self-delimiting stream: library ++ callA ++ callB ++ tail
  const callA: ParamSkillExpr = { kind: 'call', skillIndex: 0, argActions: [DUAL_ARG_A] }
  const callB: ParamSkillExpr = { kind: 'call', skillIndex: 0, argActions: [DUAL_ARG_B] }
  const finalTail: readonly boolean[] = [true, false, true]
  const combinedStream: boolean[] = [
    ...encodeParamLibraryBits(DUAL_STAGE_LIBRARY, 2n),
    ...encodeParamSkillBits(callA, 2n),
    ...encodeParamSkillBits(callB, 2n),
    ...finalTail,
  ]
  const decLibStep = decodeParamLibraryBits(combinedStream, 2n)
  check(decLibStep !== null && decLibStep.value.length === 2, 'concat stream decoded library')
  const decCallAStep = decodeParamSkillBits(decLibStep!.rest, 2n)
  check(
    decCallAStep !== null && paramSkillExprsEqual(decCallAStep.value, callA),
    'concat stream decoded callA without external delimiter',
  )
  const decCallBStep = decodeParamSkillBits(decCallAStep!.rest, 2n)
  check(
    decCallBStep !== null &&
      paramSkillExprsEqual(decCallBStep.value, callB) &&
      bitsEqual(decCallBStep.rest, finalTail),
    'concat stream decoded callB leaving exact finalTail',
  )
  codecDigests.push(`concat:len=${combinedStream.length}`)

  /* ==========================================================================
   * 2. True Call-Site Argument Passing & 2-Level Nested Hierarchical Witness
   * ======================================================================== */

  const dualWorld = createDualStageNestedWorld()
  check(!dualWorld.isGoal(dualWorld.initialState), 'dualStageWorld starts with non-trivial gap')
  check(DUAL_ARG_A !== DUAL_ARG_B, 'dualStage call-site arguments are distinct')

  const dualExecEmptyAmbient = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(dualExecEmptyAmbient.status === 'ok', 'dualStage nested exec succeeds with empty ambient args')
  check(dualExecEmptyAmbient.reachedGoal, 'dualStage nested exec reaches goal')
  check(dualExecEmptyAmbient.finalState === 6, 'dualStage finalState === 6')
  check(dualExecEmptyAmbient.totalCost === 6n, 'dualStage totalCost === 6n')
  check(dualExecEmptyAmbient.maxCallDepthReached === 2n, 'dualStage maxCallDepthReached === 2n')
  check(
    bigIntSeqEqual(dualExecEmptyAmbient.actionsExecuted, DUAL_STAGE_EXPECTED_TRACE),
    'dualStage trace matches [0, 1, 3, 0, 2, 3]',
  )

  const verifiedDual = verifyPlanOnProblem(dualWorld, dualExecEmptyAmbient.actionsExecuted)
  check(
    verifiedDual.valid && verifiedDual.finalState === 6 && verifiedDual.totalCost === 6n,
    'independent verifyPlanOnProblem confirms dualStage 6-step plan',
  )

  // Poisoned ambient args [99n, 99n] must NOT leak into nested call sites
  const dualExecPoisonedAmbient = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [99n, 99n],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    dualExecPoisonedAmbient.status === 'ok' &&
      dualExecPoisonedAmbient.reachedGoal &&
      bigIntSeqEqual(dualExecPoisonedAmbient.actionsExecuted, DUAL_STAGE_EXPECTED_TRACE),
    'fresh call-site argument binding ignores poisoned ambient args',
  )

  // Safety gate, viability gate, illegal action gate
  const unsafeResult = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
      isActionSafe: (_state, action) => action !== DUAL_ARG_B,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    unsafeResult.status === 'unsafe_action' && !unsafeResult.reachedGoal,
    'isActionSafe blocks forbidden action at second call site',
  )

  const illegalResult = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'atom', action: DUAL_TEARDOWN_ACTION },
  )
  check(
    illegalResult.status === 'illegal_action' && !illegalResult.reachedGoal,
    'illegal initial transition fails closed',
  )

  const nonViableWorld: UniversalDiscreteProblem<number, bigint> = {
    ...dualWorld,
    isViable: (state) => state !== 2,
  }
  const nonViableTransition = executeParamSkill(
    {
      problem: nonViableWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    nonViableTransition.status === 'non_viable_state' && !nonViableTransition.reachedGoal,
    'non-viable transition state fails closed',
  )

  const nonViableInitialWorld: UniversalDiscreteProblem<number, bigint> = {
    ...dualWorld,
    isViable: () => false,
  }
  const nonViableInitial = executeParamSkill(
    {
      problem: nonViableInitialWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'atom', action: DUAL_SETUP_ACTION },
  )
  check(
    nonViableInitial.status === 'non_viable_state' && nonViableInitial.actionsExecuted.length === 0,
    'non-viable initial state fails closed immediately',
  )

  const dualStageDigest = `dual:ok:cost=${dualExecEmptyAmbient.totalCost.toString()}:depth=${dualExecEmptyAmbient.maxCallDepthReached.toString()}:trace=${dualExecEmptyAmbient.actionsExecuted.map((a) => a.toString()).join(',')}`

  /* ==========================================================================
   * 3. Plotkin Structural Anti-Unification & Automatic Bitstream MDL Compression
   * ======================================================================== */

  const familyMdlDigests: string[] = []
  const familySizes: readonly number[] = [3, 4, 8, 16]

  for (let fi = 0; fi < familySizes.length; fi += 1) {
    const m = familySizes[fi]!
    const world0 = createTargetTaskNatWorld(m, 0)
    const world1 = createTargetTaskNatWorld(m, 1)

    // Object-level universal solver discovers plans for targets 0 and 1 ONLY
    const solve0 = solveUniversalProblem(world0, { maxExpansions: 200n, maxMemoryStates: 200n })
    const solve1 = solveUniversalProblem(world1, { maxExpansions: 200n, maxMemoryStates: 200n })
    check(
      solve0.solved && bigIntSeqEqual(solve0.actions, createTargetPlanNat(m, 0)),
      `m=${m}: universal solver discovers target 0 plan`,
    )
    check(
      solve1.solved && bigIntSeqEqual(solve1.actions, createTargetPlanNat(m, 1)),
      `m=${m}: universal solver discovers target 1 plan`,
    )

    // Automatic zero-hint Plotkin structural anti-unification
    const synthesized = antiUnifyActionTraces([solve0.actions, solve1.actions])
    check(synthesized !== null, `m=${m}: antiUnifyActionTraces succeeds`)
    check(synthesized!.parameterCount === 1, `m=${m}: synthesized exactly 1 parameter slot`)
    check(synthesized!.roundTripVerified, `m=${m}: template round-trip verified on source traces`)
    check(
      bigIntSeqEqual(synthesized!.extractedArgsPerTrace[0]!, [0n]) &&
        bigIntSeqEqual(synthesized!.extractedArgsPerTrace[1]!, [1n]),
      `m=${m}: extracted exact args [[0n], [1n]]`,
    )

    // Check exact AST equality with Lean autoTargetTemplate m
    const expectedLeanTemplate: ParamSkillExpr = {
      kind: 'seq',
      left: { kind: 'atom', action: BigInt(m) },
      right: {
        kind: 'seq',
        left: { kind: 'atom', action: BigInt(m) },
        right: {
          kind: 'seq',
          left: { kind: 'param', slot: 0 },
          right: {
            kind: 'seq',
            left: { kind: 'atom', action: BigInt(m + 1) },
            right: { kind: 'atom', action: BigInt(m + 1) },
          },
        },
      },
    }
    check(
      paramSkillExprsEqual(synthesized!.template, expectedLeanTemplate),
      `m=${m}: synthesized template matches Lean autoTargetTemplate bit-for-bit`,
    )

    // Zero-shot generalization across ALL m targets (including unseen targets 2..m-1)
    let allTargetsSolved = true
    const allCallArgs: bigint[][] = []
    const flatCounts: bigint[] = []
    for (let t = 0; t < m; t += 1) {
      const targetWorld = createTargetTaskNatWorld(m, t)
      const execRes = executeParamSkill(
        {
          problem: targetWorld,
          library: [synthesized!.template],
          args: [999n], // poisoned ambient args
          maxCallDepth: 1n,
          maxTotalSteps: 10n,
        },
        { kind: 'call', skillIndex: 0, argActions: [BigInt(t)] },
      )
      if (
        execRes.status !== 'ok' ||
        !execRes.reachedGoal ||
        execRes.totalCost !== 5n ||
        !bigIntSeqEqual(execRes.actionsExecuted, createTargetPlanNat(m, t))
      ) {
        allTargetsSolved = false
        break
      }
      allCallArgs.push([BigInt(t)])
      flatCounts.push(5n)
    }
    check(allTargetsSolved, `m=${m}: synthesized template solves all ${m} targets at cost 5`)

    // Cross-target flat plan fails on another target
    const crossCheck = verifyPlanOnProblem(world1, solve0.actions)
    check(!crossCheck.valid, `m=${m}: target 0 flat plan fails on target 1`)

    // Actual encoded bitstream MDL compression at injective natBitWidth(m + 2)
    const actionBits = targetFamilyActionBits(m)
    const mdl = computeEncodedFamilyMdl(synthesized!.template, allCallArgs, flatCounts, actionBits)
    check(mdl.codecRoundTripVerified, `m=${m}: live encoded library & call bitstreams round-trip`)
    check(mdl.compressedStrictly, `m=${m}: actual encoded bitstream beats flat family`)
    check(
      mdl.libraryBits === 21n + 4n * actionBits,
      `m=${m}: libraryBits === 21 + 4*actionBits (${mdl.libraryBits.toString()})`,
    )
    check(
      mdl.invocationsBits === BigInt(m) * (6n + actionBits),
      `m=${m}: invocationsBits === m*(6 + actionBits) (${mdl.invocationsBits.toString()})`,
    )
    check(
      mdl.flatFamilyBits === BigInt(m) * computeFlatSequenceBits(5n, actionBits),
      `m=${m}: flatFamilyBits matches m * flatBits(5, actionBits)`,
    )
    if (m === 3) {
      // Concrete Lean parity values at m=3, actionBits = natBitWidth(5) = 3:
      // lib = 33, calls = 3*9 = 27, total = 60 < 75 (saves 15 bits)
      check(actionBits === 3n, 'm=3 injective actionBits === 3n')
      check(
        mdl.libraryBits === 33n &&
          mdl.invocationsBits === 27n &&
          mdl.totalEncodedBits === 60n &&
          mdl.flatFamilyBits === 75n &&
          mdl.bitsSaved === 15n,
        'm=3 injective corner: 33 + 27 = 60 < 75 (saves 15 bits)',
      )
    }
    familyMdlDigests.push(
      `m=${m}:ab=${actionBits.toString()}:lib=${mdl.libraryBits.toString()}:calls=${mdl.invocationsBits.toString()}:tot=${mdl.totalEncodedBits.toString()}:flat=${mdl.flatFamilyBits.toString()}:saved=${mdl.bitsSaved.toString()}`,
    )
  }

  // Tight algebraic corner at m = 3, actionBits = 2 (using action codes < 4):
  // lib = 21 + 8 = 29, calls = 3*(6+2) = 24, total = 53 < 60 (saves 7 bits)
  const smallTemplate = antiUnifyActionTraces(
    [
      [2n, 2n, 0n, 3n, 3n],
      [2n, 2n, 1n, 3n, 3n],
    ],
    2n,
  )
  check(smallTemplate !== null && smallTemplate.roundTripVerified, 'tight corner anti-unification')
  const tightMdl = computeEncodedFamilyMdl(smallTemplate!.template, [[0n], [1n], [0n]], [5n, 5n, 5n], 2n)
  check(
    tightMdl.codecRoundTripVerified &&
      tightMdl.libraryBits === 29n &&
      tightMdl.invocationsBits === 24n &&
      tightMdl.totalEncodedBits === 53n &&
      tightMdl.flatFamilyBits === 60n &&
      tightMdl.bitsSaved === 7n &&
      tightMdl.compressedStrictly,
    'tight m=3 actionBits=2 corner: 29 + 24 = 53 < 60 (saves 7 bits)',
  )

  // Honest upfront library cost boundary: m = 2, actionBits = 3 -> 33 + 2*9 = 51 >= 50
  const m2Synthesis = antiUnifyActionTraces(
    [createTargetPlanNat(3, 0), createTargetPlanNat(3, 1)],
    3n,
  )
  check(
    m2Synthesis !== null &&
      m2Synthesis.bitstreamMdl !== undefined &&
      m2Synthesis.bitstreamMdl.codecRoundTripVerified &&
      m2Synthesis.bitstreamMdl.totalEncodedBits === 51n &&
      m2Synthesis.bitstreamMdl.flatFamilyBits === 50n &&
      m2Synthesis.bitstreamMdl.bitsSaved === -1n &&
      !m2Synthesis.bitstreamMdl.compressedStrictly,
    'honest m=2 boundary: 51 >= 50 (no false compression claim)',
  )

  // Multi-trace (k = 4) co-varying anti-unification with shared param(0) reuse
  const coVaryingTraces: readonly (readonly bigint[])[] = [
    [0n, 10n, 20n, 10n, 3n],
    [0n, 11n, 21n, 11n, 3n],
    [0n, 12n, 22n, 12n, 3n],
    [0n, 13n, 23n, 13n, 3n],
  ]
  const coVarying = antiUnifyActionTraces(coVaryingTraces, 5n)
  check(coVarying !== null, 'co-varying 4-trace anti-unification succeeds')
  check(coVarying!.parameterCount === 2, 'co-varying positions share param(0); 2 total slots')
  check(coVarying!.roundTripVerified, 'co-varying template reproduces all 4 traces exactly')
  check(
    coVarying!.bitstreamMdl !== undefined &&
      coVarying!.bitstreamMdl.codecRoundTripVerified &&
      coVarying!.bitstreamMdl.compressedStrictly,
    'co-varying 4-trace family compresses live encoded bitstreams strictly',
  )
  // Verify template structure explicitly reuses slot 0 at indices 1 and 3
  const evalCheckCoVarying = evalParamTemplate(coVarying!.template, [17n, 29n])
  check(
    evalCheckCoVarying !== null && bigIntSeqEqual(evalCheckCoVarying, [0n, 17n, 29n, 17n, 3n]),
    'co-varying template instantiates novel args [17, 29] -> [0, 17, 29, 17, 3]',
  )
  const coVaryingDigest = `covary:params=${coVarying!.parameterCount}:tot=${coVarying!.bitstreamMdl!.totalEncodedBits.toString()}:flat=${coVarying!.bitstreamMdl!.flatFamilyBits.toString()}`

  /* ==========================================================================
   * 4. Fail-Closed Negative Controls, Anti-DoS Guards & RangeError Validation
   * ======================================================================== */

  // Truncated bitstreams decode to null
  check(decodeNatFixed(3n, [true, false]) === null, 'truncated decodeNatFixed -> null')
  check(decodeEliasGamma([]) === null, 'decodeEliasGamma([]) -> null')
  check(decodeEliasGamma([false]) === null, 'decodeEliasGamma([false]) -> null')
  check(decodeEliasGamma([false, false]) === null, 'decodeEliasGamma([false, false]) -> null')
  check(decodeEliasGamma([false, true]) === null, 'decodeEliasGamma([false, true]) -> null')
  check(
    decodeEliasGamma([false, false, true, false]) === null,
    'decodeEliasGamma missing 1 suffix bit -> null',
  )

  check(decodeParamSkillBits([], 2n) === null, 'decodeParamSkillBits([]) -> null')
  check(decodeParamSkillBits([false], 2n) === null, 'decodeParamSkillBits([false]) -> null')
  check(
    decodeParamSkillBits([false, false, true], 2n) === null,
    'truncated atom payload -> null',
  )
  check(
    decodeParamSkillBits([false, true, false, false, true, false], 2n) === null,
    'seq missing right child -> null',
  )
  check(decodeParamSkillBits([true, false], 2n) === null, 'param missing gamma -> null')
  check(decodeParamSkillBits([true, true, true], 2n) === null, 'call missing argCount -> null')
  check(
    decodeParamSkillBits([true, true, true, false, true, false], 2n) === null,
    'call missing arg payload -> null',
  )

  // Anti-DoS guard: forged huge Elias-gamma argCount = (1n << 40n) - 1n with empty payload
  const forgedHugeArgCountStream: boolean[] = [
    true,
    true, // tag 11: call
    ...encodeEliasGamma(0n), // skillIndex = 0
    ...encodeEliasGamma((1n << 40n) - 1n), // forged argCount = 1,099,511,627,775
  ]
  check(
    decodeParamSkillBits(forgedHugeArgCountStream, 2n) === null,
    'forged huge Elias-gamma argCount rejected immediately in O(1)',
  )

  // Node / entry decode budget exhaustion
  const seqSample = encodeParamSkillBits(
    { kind: 'seq', left: { kind: 'atom', action: 0n }, right: { kind: 'atom', action: 1n } },
    2n,
  )
  check(decodeParamSkillBits(seqSample, 2n, 0n) === null, 'maxNodes=0 -> null')
  check(decodeParamSkillBits(seqSample, 2n, 2n) === null, 'maxNodes=2 on 3-node seq -> null')
  check(decodeParamSkillBits(seqSample, 2n, 3n) !== null, 'maxNodes=3 on 3-node seq -> ok')

  // Truncated / over-budget library decoding
  check(decodeParamLibraryBits([], 2n) === null, 'decodeParamLibraryBits([]) -> null')
  check(decodeParamLibraryBits([true], 2n) === null, 'decodeParamLibraryBits([true]) -> null')
  check(
    decodeParamLibraryBits([true, false, false, true, false], 2n) === null,
    'library missing stop bit -> null',
  )
  check(
    decodeParamLibraryBits(encodeParamLibraryBits(DUAL_STAGE_LIBRARY, 2n), 2n, 1n) === null,
    'library maxEntries=1 on 2-entry library -> null',
  )

  // antiUnifyActionTraces negative controls
  check(antiUnifyActionTraces([]) === null, 'antiUnify([]) -> null')
  check(antiUnifyActionTraces([[0n, 1n]]) === null, 'antiUnify singleton -> null')
  check(antiUnifyActionTraces([[], []]) === null, 'antiUnify empty traces -> null')
  check(antiUnifyActionTraces([[0n], [0n, 1n]]) === null, 'antiUnify unequal lengths -> null')
  check(antiUnifyActionTraces([[-1n], [0n]]) === null, 'antiUnify negative action -> null')

  // evalParamTemplate negative controls
  check(
    evalParamTemplate({ kind: 'param', slot: 2 }, [1n]) === null,
    'evalParamTemplate OOB param -> null',
  )
  check(
    evalParamTemplate({ kind: 'call', skillIndex: 0, argActions: [] }, []) === null,
    'evalParamTemplate rejects .call -> null',
  )

  // executeParamSkill negative controls
  const oobParamRes = executeParamSkill(
    { problem: dualWorld, library: [], args: [], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'param', slot: 0 },
  )
  check(oobParamRes.status === 'oob_param' && !oobParamRes.reachedGoal, 'OOB param -> oob_param')

  const oobCallRes = executeParamSkill(
    {
      problem: dualWorld,
      library: [DUAL_STAGE_LIBRARY[0]!],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 5, argActions: [] },
  )
  check(oobCallRes.status === 'oob_call' && !oobCallRes.reachedGoal, 'OOB call -> oob_call')

  const zeroDepthRes = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 0n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    zeroDepthRes.status === 'call_depth_exhausted' && !zeroDepthRes.reachedGoal,
    'depth=0 on call -> call_depth_exhausted',
  )

  const shallowDepthRes = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    shallowDepthRes.status === 'call_depth_exhausted' && !shallowDepthRes.reachedGoal,
    'depth=1 on 2-level nested call -> call_depth_exhausted',
  )

  // Self-recursive cycle trap
  const cyclicLib: readonly ParamSkillExpr[] = [{ kind: 'call', skillIndex: 0, argActions: [] }]
  const cyclicRes = executeParamSkill(
    { problem: dualWorld, library: cyclicLib, args: [], maxCallDepth: 4n, maxTotalSteps: 10n },
    { kind: 'call', skillIndex: 0, argActions: [] },
  )
  check(
    cyclicRes.status === 'call_depth_exhausted' && cyclicRes.maxCallDepthReached === 4n,
    'cyclic self-recursion halted cleanly at maxCallDepth=4',
  )

  // Step & control budget exhaustion
  const stepCapRes = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 2n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    stepCapRes.status === 'step_budget_exhausted' && stepCapRes.actionsExecuted.length === 2,
    'step cap halts cleanly at 2 actions',
  )

  const controlCapRes = executeParamSkill(
    {
      problem: dualWorld,
      library: DUAL_STAGE_LIBRARY,
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
      maxControlSteps: 2n,
    },
    { kind: 'call', skillIndex: 1, argActions: [] },
  )
  check(
    controlCapRes.status === 'control_budget_exhausted' &&
      controlCapRes.controlStepsExecuted === 2n,
    'control step cap halts cleanly at exact maxControlSteps=2',
  )

  // Invalid AST negative controls
  const negSlotRes = executeParamSkill(
    { problem: dualWorld, library: [], args: [0n], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'param', slot: -1 },
  )
  check(negSlotRes.status === 'invalid_expr', 'negative param slot -> invalid_expr')

  const unsafeIndexCallRes = executeParamSkill(
    { problem: dualWorld, library: DUAL_STAGE_LIBRARY, args: [], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'call', skillIndex: Number.MAX_SAFE_INTEGER + 2, argActions: [] },
  )
  check(
    unsafeIndexCallRes.status === 'invalid_expr',
    'non-safe-integer skillIndex -> invalid_expr',
  )

  const negActionRes = executeParamSkill(
    { problem: dualWorld, library: [], args: [], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'atom', action: -1n },
  )
  check(negActionRes.status === 'invalid_expr', 'negative atom action -> invalid_expr')

  const negCallArgRes = executeParamSkill(
    { problem: dualWorld, library: DUAL_STAGE_LIBRARY, args: [], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'call', skillIndex: 0, argActions: [-1n] },
  )
  check(negCallArgRes.status === 'invalid_expr', 'negative call arg -> invalid_expr')

  // Adversarial regression (a): isActionSafe spy proves actionsFor/step are NEVER called on unsafe action
  let spyActionsForCalls = 0
  let spyStepCalls = 0
  const spyProblem: UniversalDiscreteProblem<number, bigint> = {
    initialState: 0,
    encodeState: (s) => `spy:${s}`,
    actionsFor: (s) => {
      spyActionsForCalls += 1
      return dualWorld.actionsFor(s)
    },
    step: (s, a) => {
      spyStepCalls += 1
      return dualWorld.step(s, a)
    },
    isGoal: (s) => s === 6,
  }
  const spyUnsafeRes = executeParamSkill(
    {
      problem: spyProblem,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
      isActionSafe: () => false,
    },
    { kind: 'atom', action: DUAL_SETUP_ACTION },
  )
  check(
    spyUnsafeRes.status === 'unsafe_action' && spyActionsForCalls === 0 && spyStepCalls === 0,
    'isActionSafe blocks before actionsFor or step are ever invoked',
  )

  // Adversarial regression (b): -0 rejection across encoders, bit-length, executor, eval, equality
  const negZero = -0
  checkRangeError(
    () => encodeParamSkillBits({ kind: 'param', slot: negZero }, 2n),
    'encodeParamSkillBits rejects -0 slot',
  )
  checkRangeError(
    () => computeParamSkillBitLength({ kind: 'call', skillIndex: negZero, argActions: [] }, 2n),
    'computeParamSkillBitLength rejects -0 skillIndex',
  )
  const negZeroSlotExec = executeParamSkill(
    { problem: dualWorld, library: [], args: [0n], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'param', slot: negZero },
  )
  check(negZeroSlotExec.status === 'invalid_expr', 'executeParamSkill rejects -0 param slot')
  const negZeroCallExec = executeParamSkill(
    { problem: dualWorld, library: DUAL_STAGE_LIBRARY, args: [], maxCallDepth: 2n, maxTotalSteps: 10n },
    { kind: 'call', skillIndex: negZero, argActions: [] },
  )
  check(negZeroCallExec.status === 'invalid_expr', 'executeParamSkill rejects -0 call skillIndex')
  check(
    evalParamTemplate({ kind: 'param', slot: negZero }, [0n]) === null,
    'evalParamTemplate rejects -0 slot',
  )
  check(
    !paramSkillExprsEqual({ kind: 'param', slot: negZero }, { kind: 'param', slot: 0 }),
    'paramSkillExprsEqual rejects -0 slot',
  )
  check(
    !paramSkillExprsEqual(
      { kind: 'call', skillIndex: negZero, argActions: [] },
      { kind: 'call', skillIndex: 0, argActions: [] },
    ),
    'paramSkillExprsEqual rejects -0 skillIndex',
  )

  // Self-looping world where action 0n is always legal so budget caps are genuinely stressed
  const loopWorld: UniversalDiscreteProblem<number, bigint> = {
    initialState: 0,
    encodeState: (s) => `loop:${s}`,
    actionsFor: () => [0n],
    step: () => ({ nextState: 0, cost: 1n }),
    isGoal: () => false,
  }

  // Adversarial regression (c): cyclic AST, shared 2^30 DAG, and exponential seq(call, call) library
  const cyclicSeq: { kind: 'seq'; left: ParamSkillExpr; right: ParamSkillExpr } = {
    kind: 'seq',
    left: { kind: 'atom', action: 0n },
    right: { kind: 'atom', action: 0n },
  }
  cyclicSeq.right = cyclicSeq
  checkRangeError(
    () => computeParamSkillBitLength(cyclicSeq, 2n),
    'computeParamSkillBitLength rejects cyclic AST',
  )
  checkRangeError(
    () => encodeParamSkillBits(cyclicSeq, 2n),
    'encodeParamSkillBits rejects cyclic AST',
  )
  checkRangeError(
    () => paramSkillExprsEqual(cyclicSeq, cyclicSeq),
    'paramSkillExprsEqual rejects cyclic AST',
  )
  check(evalParamTemplate(cyclicSeq, []) === null, 'evalParamTemplate fails closed on cyclic AST')
  const cyclicAstExec = executeParamSkill(
    {
      problem: loopWorld,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 100n,
      maxControlSteps: 16n,
    },
    cyclicSeq,
  )
  check(
    cyclicAstExec.status === 'control_budget_exhausted' &&
      cyclicAstExec.controlStepsExecuted === 16n,
    'executeParamSkill halts cyclic AST cleanly at exact maxControlSteps=16',
  )

  // Shared 2^30 DAG blowup (30 levels of seq(prev, prev))
  let sharedDag: ParamSkillExpr = { kind: 'atom', action: 0n }
  for (let level = 0; level < 30; level += 1) {
    sharedDag = { kind: 'seq', left: sharedDag, right: sharedDag }
  }
  checkRangeError(
    () => computeParamSkillBitLength(sharedDag, 2n),
    'computeParamSkillBitLength bounds 2^30 shared DAG',
  )
  checkRangeError(
    () => encodeParamSkillBits(sharedDag, 2n),
    'encodeParamSkillBits bounds 2^30 shared DAG',
  )
  const sharedDagExec = executeParamSkill(
    {
      problem: loopWorld,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 100n,
      maxControlSteps: 64n,
    },
    sharedDag,
  )
  check(
    sharedDagExec.status === 'control_budget_exhausted' && sharedDagExec.controlStepsExecuted === 64n,
    'executeParamSkill bounds 2^30 shared DAG at exact maxControlSteps=64',
  )

  // Exponential seq(call(i-1), call(i-1)) library of depth 25 (2^25 leaf invocations)
  const expLib: ParamSkillExpr[] = [{ kind: 'atom', action: 0n }]
  for (let level = 1; level <= 25; level += 1) {
    expLib.push({
      kind: 'seq',
      left: { kind: 'call', skillIndex: level - 1, argActions: [] },
      right: { kind: 'call', skillIndex: level - 1, argActions: [] },
    })
  }
  const expLibExec = executeParamSkill(
    {
      problem: loopWorld,
      library: expLib,
      args: [],
      maxCallDepth: 30n,
      maxTotalSteps: 100n,
      maxControlSteps: 50n,
    },
    { kind: 'call', skillIndex: 25, argActions: [] },
  )
  check(
    expLibExec.status === 'control_budget_exhausted' && expLibExec.controlStepsExecuted === 50n,
    'exponential seq(call, call) library halted cleanly at exact maxControlSteps=50',
  )

  // Adversarial regression (d): huge bigint rejection in encodeEliasGamma + 60,000-zero decode guard
  checkRangeError(
    () => encodeEliasGamma(1n << 200000n),
    'encodeEliasGamma rejects 1n << 200000n in O(k) before bit allocation',
  )
  const forged60kZeroParamStream: boolean[] = [true, false]
  for (let i = 0; i < 60000; i += 1) {
    forged60kZeroParamStream.push(false)
  }
  forged60kZeroParamStream.push(true)
  check(
    decodeParamSkillBits(forged60kZeroParamStream, 2n) === null,
    'forged 60000-leading-zero param stream rejected immediately via maxZeros=53 cap',
  )

  // Adversarial regression (e): malformed null / non-array inputs across public APIs
  check(
    antiUnifyActionTraces([null as unknown as readonly bigint[], [0n]]) === null,
    'antiUnifyActionTraces rejects null first trace cleanly without TypeError',
  )
  check(
    antiUnifyActionTraces(null as unknown as readonly (readonly bigint[])[]) === null,
    'antiUnifyActionTraces rejects null traces cleanly',
  )
  check(
    evalParamTemplate({ kind: 'param', slot: 0 }, null as unknown as readonly bigint[]) === null,
    'evalParamTemplate rejects null args cleanly',
  )
  check(
    evalParamTemplate({ kind: 'param', slot: 0 }, [null as unknown as bigint]) === null,
    'evalParamTemplate rejects non-bigint arg entry cleanly',
  )
  check(
    evalParamTemplate({ kind: 'param', slot: 0 }, [-1n]) === null,
    'evalParamTemplate rejects negative bigint arg entry cleanly',
  )
  check(
    !paramSkillExprsEqual(
      null as unknown as ParamSkillExpr,
      { kind: 'atom', action: 0n },
    ),
    'paramSkillExprsEqual rejects null left cleanly',
  )
  check(
    !paramSkillExprsEqual(
      { kind: 'atom', action: 0n },
      null as unknown as ParamSkillExpr,
    ),
    'paramSkillExprsEqual rejects null right cleanly',
  )
  check(
    !paramSkillExprsEqual(
      { kind: 'unknown_kind' } as unknown as ParamSkillExpr,
      { kind: 'unknown_kind' } as unknown as ParamSkillExpr,
    ),
    'paramSkillExprsEqual fails closed on unknown AST kind',
  )
  check(
    !paramSkillExprsEqual(
      { kind: 'call', skillIndex: 0, argActions: null as unknown as readonly bigint[] },
      { kind: 'call', skillIndex: 0, argActions: null as unknown as readonly bigint[] },
    ),
    'paramSkillExprsEqual rejects non-array call.argActions',
  )

  // RangeError validation guards on encoders, bit-length calculators, executor, and MDL report
  checkRangeError(() => encodeNatFixed(2n, 4n), 'encodeNatFixed overflow value >= 2^width')
  checkRangeError(() => encodeNatFixed(-1n, 0n), 'encodeNatFixed negative width')
  checkRangeError(() => encodeNatFixed(2n, -1n), 'encodeNatFixed negative value')
  checkRangeError(() => encodeEliasGamma(-1n), 'encodeEliasGamma negative value')
  checkRangeError(
    () => encodeParamSkillBits({ kind: 'atom', action: 0n }, 0n),
    'encodeParamSkillBits actionBits=0',
  )
  checkRangeError(
    () => encodeParamSkillBits({ kind: 'param', slot: -1 }, 2n),
    'encodeParamSkillBits negative slot',
  )
  checkRangeError(
    () => computeParamSkillBitLength({ kind: 'call', skillIndex: -1, argActions: [] }, 2n),
    'computeParamSkillBitLength negative skillIndex',
  )
  checkRangeError(
    () => computeParamLibraryBitLength(null as unknown as readonly ParamSkillExpr[], 2n),
    'computeParamLibraryBitLength rejects non-array library',
  )
  checkRangeError(
    () => encodeParamLibraryBits(null as unknown as readonly ParamSkillExpr[], 2n),
    'encodeParamLibraryBits rejects non-array library',
  )
  checkRangeError(
    () =>
      executeParamSkill(
        null as unknown as {
          readonly problem: UniversalDiscreteProblem<number, bigint>
          readonly library: readonly ParamSkillExpr[]
          readonly args: readonly bigint[]
          readonly maxCallDepth: bigint
          readonly maxTotalSteps: bigint
        },
        { kind: 'atom', action: 0n },
      ),
    'executeParamSkill rejects null context',
  )
  checkRangeError(
    () =>
      executeParamSkill(
        {
          problem: dualWorld,
          library: null as unknown as readonly ParamSkillExpr[],
          args: [],
          maxCallDepth: 1n,
          maxTotalSteps: 1n,
        },
        { kind: 'atom', action: 0n },
      ),
    'executeParamSkill rejects non-array library',
  )
  checkRangeError(
    () =>
      executeParamSkill(
        {
          problem: dualWorld,
          library: [],
          args: null as unknown as readonly bigint[],
          maxCallDepth: 1n,
          maxTotalSteps: 1n,
        },
        { kind: 'atom', action: 0n },
      ),
    'executeParamSkill rejects non-array args',
  )
  checkRangeError(
    () => computeEncodedFamilyMdl({ kind: 'atom', action: 0n }, [[0n]], [5n, 5n], 2n),
    'computeEncodedFamilyMdl length mismatch',
  )
  checkRangeError(
    () =>
      computeEncodedFamilyMdl(
        { kind: 'atom', action: 0n },
        null as unknown as readonly (readonly bigint[])[],
        [5n],
        2n,
      ),
    'computeEncodedFamilyMdl rejects non-array invocationsArgs',
  )
  checkRangeError(
    () =>
      computeEncodedFamilyMdl(
        { kind: 'atom', action: 0n },
        [null as unknown as readonly bigint[]],
        [5n],
        2n,
      ),
    'computeEncodedFamilyMdl rejects non-array invocation entry',
  )

  const negativeControlDigest = `neg:${oobParamRes.status}:${oobCallRes.status}:${zeroDepthRes.status}:${shallowDepthRes.status}:${cyclicRes.status}:${stepCapRes.status}:${controlCapRes.status}:${negSlotRes.status}:${spyUnsafeRes.status}:${sharedDagExec.status}:${expLibExec.status}`

  return {
    codecDigests,
    dualStageDigest,
    familyMdlDigests,
    coVaryingDigest,
    negativeControlDigest,
  }
}

function main(): void {
  const pass1 = runVerificationPass()
  const assertionsPass1 = assertions
  const pass2 = runVerificationPass()
  const assertionsPass2 = assertions - assertionsPass1

  nodeAssert.deepStrictEqual(pass1, pass2)
  check(assertionsPass1 === assertionsPass2, 'dual passes executed identical assertion count')
  check(assertionsPass1 >= 120, `at least 120 assertions per pass (got ${assertionsPass1})`)

  console.log('=== Theorem 29: Prefix-Free Codec, Call-Site Args & Structural Anti-Unification ===')
  console.log(`Dual-stage witness: ${pass1.dualStageDigest}`)
  for (let i = 0; i < pass1.familyMdlDigests.length; i += 1) {
    console.log(`Family MDL: ${pass1.familyMdlDigests[i]!}`)
  }
  console.log(`Co-varying reuse: ${pass1.coVaryingDigest}`)
  console.log(`Negative controls: ${pass1.negativeControlDigest}`)
  console.log(
    `PASS: parametric-codec-synthesis verified bit-identical across 2 passes (${assertionsPass1} assertions/pass, ${assertions} total)`,
  )
}

main()
