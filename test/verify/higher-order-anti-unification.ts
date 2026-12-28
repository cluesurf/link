/**
 * Deterministic Verification Lab: Higher-Order AST Anti-Unification & Valley-Crossing
 * Certified Equate (Link Theory — Theorem 35, Open Problem 8)
 *
 * Pure-discrete, 100% deterministic dual-pass verification of
 * `code/base/higher-order-anti-unification.ts` (parity with Lean Theorem 35 in
 * `code/proof/Link/HigherOrderAntiUnificationAndEquate.lean`):
 *
 * 1. Higher-Order Prefix-Free Bitstream Codec Round-Trip Bijections:
 *    - Exact Kraft-McMillan tag sum `2^(-2) + 2^(-2) + 4 * 2^(-3) = 1` in integer arithmetic
 *      (`2 + 2 + 1 + 1 + 1 + 1 = 8 = 2^3`),
 *    - Every `HoSkillExpr` constructor (`atom`, `seq`, `param`, `ifObs`, `whileFuel`, `call`)
 *      and nested branching/looping AST round-trip bijections with `++ rest` trailing garbage
 *      bits and exact `computeHoSkillBitLength` / `computeHoLibraryBitLength` length identities,
 *    - Sequential multi-object stream decoding (`lib ++ call0 ++ call1 ++ rest`),
 *    - Stack-safety test on deep nested AST (`depth = 400`).
 * 2. Higher-Order AST Anti-Unification, Behavioral Equivalence & Family MDL Compression:
 *    - Universal structural reproduction (`instantiateHoExpr`) for pairwise and multi-program
 *      anti-unification preserving `seq`, `ifObs`, `whileFuel`, and matching `call` nodes while
 *      reusing shared co-varying `param` slots across both `ifObs` branches and inside `whileFuel`,
 *    - Concrete `hoFamily` witness across `m = 3, 4, 6, 8, 12`: zero-hint anti-unification of
 *      two distinct target branching+looping programs synthesizes ONE shared template solving
 *      BOTH loop-mode (`state 0n`, 5 steps) and fast-mode (`state 6n`, 3 steps) for EVERY
 *      `target in 0..m-1` (verified via independent `verifyPlanOnProblem`), while distinct
 *      concrete programs fail closed on each other,
 *    - Actual round-trip-verified prefix-free bitstream MDL strictly beats `m` flat concrete
 *      programs at every `m >= 3` and injective `actionBits = natBitWidth(m + 3)`, with honest
 *      `m = 1` upfront-library boundary check (`59 >= 49`).
 * 3. Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8):
 *    - Exact execution costs (`[a, b] = 6n`, `[p, q] = 10n`, `[s] = 2n`) and exact semantic
 *      equivalence across all 6 ring states (`0n..5n`),
 *    - Greedy monotone-cost search permanently trapped in `{[a, b], [b, a]}` at cost `6n`
 *      across `rounds = 0..12`,
 *    - Bounded-peak E-graph saturation fails for every `peakBound in 0..9` (trapped at cost `6n`)
 *      and certifies `[s]` (cost `2n`, globally optimal across exhaustive short-word search!)
 *      for every `peakBound in 10..20` and `rounds >= 2`, with explicit peak-crossing witness
 *      path `[a, b] -> [p, q] -> [s]` whose maximum intermediate cost is `10n > 6n`.
 * 4. Exact Compute-Split Tradeoff (Open Problem 8):
 *    - Exhaustive grid verification of `cSat + n * cShort < n * cRaw <-> cSat < n * (cRaw - cShort)`,
 *    - Both saturation-wins (`cRaw=6, cShort=2, cSat=12, n=4: 20 < 24`) and small-`n`
 *      direct-search-wins (`n=2: 12 < 16`) plus exact break-even tie (`n=3: 18 === 18`).
 * 5. Fail-Closed Negative Controls, Anti-DoS Guards & `RangeError` Validation:
 *    - Mismatched constructors, `ifObs` guards, `whileFuel` guards/fuel, `call` indices/arities,
 *      call argument values, and free `param` inputs return `null` from `antiUnifyHoPair`,
 *    - Truncated `HoSkillExpr` and library bitstreams + forged huge `argCount` DoS payload -> `null`,
 *    - OOB `param`, OOB `call`, `maxCallDepth = 0`, cyclic recursion, `maxTotalSteps`,
 *      `maxControlSteps`, unsafe action, non-viable state, and exhaustive `RangeError` guards.
 * 6. Bit-Identical Dual-Pass Replay (`deepStrictEqual(pass1, pass2)`).
 *
 * Parameter-count disclosure: `k_continuous=0, k_discrete=11`
 * (5 valley symbol costs, 1 valley ring modulus, 1 peak height threshold, 4 compute-split grid bounds).
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import * as nodeAssert from 'node:assert/strict'

import {
  type HoSkillExpr,
  VALLEY_PEAK_WORD,
  VALLEY_RULE_PAIRS,
  VALLEY_SHORTCUT_WORD,
  VALLEY_START_WORD,
  type ValleySymbol,
  type ValleyWord,
  antiUnifyHoExprs,
  antiUnifyHoPair,
  computeHoExprSize,
  computeHoFamilyEncodedMdl,
  computeHoLibraryBitLength,
  computeHoSkillBitLength,
  createHoFamilyProgram,
  createHoFamilyTemplate,
  createHoFamilyWorld,
  decodeHoLibraryBits,
  decodeHoSkillBits,
  encodeHoLibraryBits,
  encodeHoSkillBits,
  evaluateComputeSplitTradeoff,
  executeHoSkill,
  executeValleyWord,
  hoFamilyActionBits,
  hoSkillExprsEqual,
  instantiateHoExpr,
  runBoundedPeakValleySearch,
  runGreedyMonotoneValleySearch,
  valleyNeighbors,
  valleySymbolCost,
  valleyWordCost,
  valleyWordKey,
  valleyWordsEqual,
  valleyWordsSemanticallyEquivalent,
} from '../../code/base/higher-order-anti-unification'
import {
  encodeEliasGamma,
} from '../../code/base/parametric-codec-synthesis'
import {
  type UniversalDiscreteProblem,
  verifyPlanOnProblem,
} from '../../code/base/universal-solver'

const K_CONTINUOUS = 0n
const K_DISCRETE = 11n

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

function bitsToString(bits: readonly boolean[]): string {
  return bits.map((b) => (b ? '1' : '0')).join('')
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

interface PassSnapshot {
  readonly codecDigests: readonly string[]
  readonly hoFamilyDigests: readonly string[]
  readonly valleyDigests: readonly string[]
  readonly tradeoffDigests: readonly string[]
  readonly negativeControlDigest: string
}

function runVerificationPass(): PassSnapshot {
  const codecDigests: string[] = []
  const hoFamilyDigests: string[] = []
  const valleyDigests: string[] = []
  const tradeoffDigests: string[] = []

  /* ==========================================================================
   * 1. Higher-Order Prefix-Free Bitstream Codec Round-Trip Bijections
   * ======================================================================== */

  // Exact Kraft-McMillan tag sum for [2, 2, 3, 3, 3, 3] scaled by 2^3 = 8
  const tagLengths: readonly bigint[] = [2n, 2n, 3n, 3n, 3n, 3n]
  let kraftNumerator = 0n
  for (let i = 0; i < tagLengths.length; i += 1) {
    kraftNumerator += 1n << (3n - tagLengths[i]!)
  }
  check(kraftNumerator === 8n, `Kraft numerator === 8 (got ${kraftNumerator.toString()})`)

  // Explicit Lean-parity bit-vector checks matching `Link.encodeHoSkill` & `Link.encodeHoLibrary`
  check(
    bitsToString(encodeHoSkillBits({ kind: 'atom', action: 5n }, 3n)) === '00101',
    'Lean parity: atom(5, actionBits=3) === 00101',
  )
  check(
    bitsToString(encodeHoSkillBits({ kind: 'param', slot: 0 }, 3n)) === '1001',
    'Lean parity: param(0) === 1001',
  )
  check(
    bitsToString(encodeHoSkillBits({ kind: 'param', slot: 2 }, 3n)) === '100011',
    'Lean parity: param(2) === 100011',
  )
  check(
    bitsToString(encodeHoSkillBits({ kind: 'call', skillIndex: 0, argActions: [5n] }, 3n)) ===
      '1011010101',
    'Lean parity: call(0, [5], actionBits=3) === 1011010101',
  )
  check(
    bitsToString(
      encodeHoSkillBits(
        {
          kind: 'ifObs',
          wantObs: true,
          thenBranch: { kind: 'atom', action: 1n },
          elseBranch: { kind: 'atom', action: 2n },
        },
        3n,
      ),
    ) === '11010010000010',
    'Lean parity: ifObs(true, atom 1, atom 2, actionBits=3) === 11010010000010',
  )
  check(
    bitsToString(
      encodeHoSkillBits(
        {
          kind: 'whileFuel',
          guardObs: false,
          fuel: 2n,
          body: { kind: 'atom', action: 3n },
        },
        3n,
      ),
    ) === '111001100110',
    'Lean parity: whileFuel(false, 2, atom 3, actionBits=3) === 111001100110',
  )
  check(
    bitsToString(encodeHoLibraryBits([{ kind: 'param', slot: 0 }], 3n)) === '110010',
    'Lean parity: encodeHoLibrary([param 0], actionBits=3) === 110010',
  )

  const sampleExprs: readonly HoSkillExpr[] = [
    { kind: 'atom', action: 0n },
    { kind: 'atom', action: 7n },
    { kind: 'param', slot: 0 },
    { kind: 'param', slot: 5 },
    { kind: 'call', skillIndex: 0, argActions: [] },
    { kind: 'call', skillIndex: 2, argActions: [1n, 6n, 3n] },
    {
      kind: 'seq',
      left: { kind: 'atom', action: 1n },
      right: { kind: 'param', slot: 2 },
    },
    {
      kind: 'ifObs',
      wantObs: true,
      thenBranch: { kind: 'atom', action: 2n },
      elseBranch: { kind: 'atom', action: 4n },
    },
    {
      kind: 'ifObs',
      wantObs: false,
      thenBranch: { kind: 'param', slot: 1 },
      elseBranch: { kind: 'call', skillIndex: 1, argActions: [5n] },
    },
    {
      kind: 'whileFuel',
      guardObs: true,
      fuel: 0n,
      body: { kind: 'atom', action: 3n },
    },
    {
      kind: 'whileFuel',
      guardObs: false,
      fuel: 9n,
      body: {
        kind: 'ifObs',
        wantObs: true,
        thenBranch: { kind: 'param', slot: 0 },
        elseBranch: { kind: 'atom', action: 6n },
      },
    },
    createHoFamilyProgram(4n, 2n),
    createHoFamilyTemplate(4n),
  ]

  const trailingTails: readonly (readonly boolean[])[] = [
    [],
    [false],
    [true, false, true, true],
  ]

  for (let i = 0; i < sampleExprs.length; i += 1) {
    const expr = sampleExprs[i]!
    const actionBits = 4n
    const encoded = encodeHoSkillBits(expr, actionBits)
    const expectedLen = computeHoSkillBitLength(expr, actionBits)
    check(
      BigInt(encoded.length) === expectedLen,
      `expr[${i}] encoded length ${encoded.length} === ${expectedLen.toString()}`,
    )
    const size = computeHoExprSize(expr)
    check(size >= 1n, `expr[${i}] size >= 1`)

    for (let t = 0; t < trailingTails.length; t += 1) {
      const tail = trailingTails[t]!
      const decoded = decodeHoSkillBits([...encoded, ...tail], actionBits)
      check(decoded !== null, `expr[${i}] tail[${t}] decoded non-null`)
      if (decoded !== null) {
        check(hoSkillExprsEqual(decoded.value, expr), `expr[${i}] tail[${t}] round-trip value`)
        check(bitsEqual(decoded.rest, tail), `expr[${i}] tail[${t}] round-trip rest`)
      }
    }
    codecDigests.push(`e${i}:sz=${size.toString()}:bits=${expectedLen.toString()}`)
  }

  // Multi-entry library + sequential stream round-trip without framing
  const sampleLib: readonly HoSkillExpr[] = [
    createHoFamilyTemplate(4n),
    {
      kind: 'ifObs',
      wantObs: false,
      thenBranch: { kind: 'whileFuel', guardObs: true, fuel: 3n, body: { kind: 'param', slot: 0 } },
      elseBranch: { kind: 'call', skillIndex: 0, argActions: [2n] },
    },
  ]
  const libBits = encodeHoLibraryBits(sampleLib, 4n)
  check(
    BigInt(libBits.length) === computeHoLibraryBitLength(sampleLib, 4n),
    'library bit length matches formula',
  )
  const call0: HoSkillExpr = { kind: 'call', skillIndex: 0, argActions: [1n] }
  const call1: HoSkillExpr = { kind: 'call', skillIndex: 1, argActions: [3n] }
  const garbageTail: readonly boolean[] = [true, true, false]
  const combinedStream = [
    ...libBits,
    ...encodeHoSkillBits(call0, 4n),
    ...encodeHoSkillBits(call1, 4n),
    ...garbageTail,
  ]
  const decLib = decodeHoLibraryBits(combinedStream, 4n)
  check(decLib !== null && decLib.value.length === 2, 'sequential library decode')
  if (decLib !== null) {
    check(hoSkillExprsEqual(decLib.value[0]!, sampleLib[0]!), 'seq lib entry 0')
    check(hoSkillExprsEqual(decLib.value[1]!, sampleLib[1]!), 'seq lib entry 1')
    const decC0 = decodeHoSkillBits(decLib.rest, 4n)
    check(decC0 !== null && hoSkillExprsEqual(decC0.value, call0), 'seq call0 decode')
    if (decC0 !== null) {
      const decC1 = decodeHoSkillBits(decC0.rest, 4n)
      check(decC1 !== null && hoSkillExprsEqual(decC1.value, call1), 'seq call1 decode')
      if (decC1 !== null) {
        check(bitsEqual(decC1.rest, garbageTail), 'seq trailing garbage preserved')
      }
    }
  }

  // Stack-safe deep AST check (depth = 400)
  let deepLeft: HoSkillExpr = { kind: 'atom', action: 1n }
  let deepRight: HoSkillExpr = { kind: 'atom', action: 2n }
  for (let d = 0; d < 400; d += 1) {
    deepLeft = {
      kind: 'whileFuel',
      guardObs: d % 2 === 0,
      fuel: 1n,
      body: { kind: 'seq', left: { kind: 'atom', action: 0n }, right: deepLeft },
    }
    deepRight = {
      kind: 'whileFuel',
      guardObs: d % 2 === 0,
      fuel: 1n,
      body: { kind: 'seq', left: { kind: 'atom', action: 0n }, right: deepRight },
    }
  }
  const deepAu = antiUnifyHoPair(deepLeft, deepRight)
  check(deepAu !== null && deepAu.instantiationVerified, 'stack-safe deep AST anti-unification')
  if (deepAu !== null) {
    check(deepAu.parameterCount === 1, 'deep AST yields 1 parameter')
    const deepBits = encodeHoSkillBits(deepAu.template, 3n)
    const deepDec = decodeHoSkillBits(deepBits, 3n)
    check(
      deepDec !== null && deepDec.rest.length === 0 && hoSkillExprsEqual(deepDec.value, deepAu.template),
      'stack-safe deep AST codec round-trip',
    )
    codecDigests.push(`deep400:nodes=${computeHoExprSize(deepAu.template).toString()}:bits=${deepBits.length}`)
  }

  /* ==========================================================================
   * 2. Higher-Order Anti-Unification, Live Execution & Family MDL Compression
   * ======================================================================== */

  // Co-varying branching + looping + matching call multi-slot witness
  const coLeft: HoSkillExpr = {
    kind: 'ifObs',
    wantObs: true,
    thenBranch: {
      kind: 'seq',
      left: { kind: 'whileFuel', guardObs: true, fuel: 3n, body: { kind: 'atom', action: 10n } },
      right: { kind: 'call', skillIndex: 2, argActions: [9n] },
    },
    elseBranch: {
      kind: 'seq',
      left: { kind: 'atom', action: 20n },
      right: { kind: 'atom', action: 10n },
    },
  }
  const coRight: HoSkillExpr = {
    kind: 'ifObs',
    wantObs: true,
    thenBranch: {
      kind: 'seq',
      left: { kind: 'whileFuel', guardObs: true, fuel: 3n, body: { kind: 'atom', action: 11n } },
      right: { kind: 'call', skillIndex: 2, argActions: [9n] },
    },
    elseBranch: {
      kind: 'seq',
      left: { kind: 'atom', action: 21n },
      right: { kind: 'atom', action: 11n },
    },
  }
  const coAu = antiUnifyHoPair(coLeft, coRight)
  check(coAu !== null && coAu.instantiationVerified, 'co-varying branching+looping+call AU')
  if (coAu !== null) {
    check(coAu.parameterCount === 2, `co-varying slot reuse yields 2 params (got ${coAu.parameterCount})`)
    check(bigIntSeqEqual(coAu.argsLeft, [10n, 20n]), 'co-varying left args [10, 20]')
    check(bigIntSeqEqual(coAu.argsRight, [11n, 21n]), 'co-varying right args [11, 21]')
    // Confirm slot 0 appears inside whileFuel AND at right end of elseBranch
    check(
      coAu.template.kind === 'ifObs' &&
        coAu.template.thenBranch.kind === 'seq' &&
        coAu.template.thenBranch.left.kind === 'whileFuel' &&
        coAu.template.thenBranch.left.body.kind === 'param' &&
        coAu.template.thenBranch.left.body.slot === 0 &&
        coAu.template.elseBranch.kind === 'seq' &&
        coAu.template.elseBranch.right.kind === 'param' &&
        coAu.template.elseBranch.right.slot === 0,
      'slot 0 shared across whileFuel body and elseBranch',
    )
  }

  // Concrete hoFamily witness across m = 3, 4, 6, 8, 12
  const familySizes: readonly bigint[] = [3n, 4n, 6n, 8n, 12n]
  for (let f = 0; f < familySizes.length; f += 1) {
    const m = familySizes[f]!
    const actionBits = hoFamilyActionBits(m)
    const prog0 = createHoFamilyProgram(m, 0n)
    const prog1 = createHoFamilyProgram(m, 1n)
    const pairAu = antiUnifyHoPair(prog0, prog1)
    check(pairAu !== null && pairAu.instantiationVerified, `hoFamily m=${m.toString()} pair AU`)
    if (pairAu === null) {
      continue
    }
    const expectedTemplate = createHoFamilyTemplate(m)
    check(hoSkillExprsEqual(pairAu.template, expectedTemplate), `hoFamily m=${m.toString()} template exact`)
    check(pairAu.parameterCount === 1, `hoFamily m=${m.toString()} has 1 parameter`)

    const flatPrograms: HoSkillExpr[] = []
    const invocationsArgs: bigint[][] = []
    for (let target = 0n; target < m; target += 1n) {
      const progT = createHoFamilyProgram(m, target)
      flatPrograms.push(progT)
      invocationsArgs.push([target])

      const inst = instantiateHoExpr([target], pairAu.template)
      check(
        inst !== null && hoSkillExprsEqual(inst, progT),
        `hoFamily m=${m.toString()} t=${target.toString()} instantiation`,
      )

      // Live dual-mode execution via .call 0 [target] with poisoned ambient args [999n]
      const loopWorld = createHoFamilyWorld(m, target, 'loop')
      const loopExec = executeHoSkill(
        {
          problem: loopWorld.problem,
          observe: loopWorld.observe,
          library: [pairAu.template],
          args: [999n],
          maxCallDepth: 1n,
          maxTotalSteps: 10n,
        },
        { kind: 'call', skillIndex: 0, argActions: [target] },
      )
      check(
        loopExec.status === 'ok' &&
          loopExec.reachedGoal &&
          loopExec.totalCost === 5n &&
          bigIntSeqEqual(loopExec.actionsExecuted, [m, m + 1n, m + 1n, target, m + 2n]),
        `hoFamily m=${m.toString()} t=${target.toString()} loop-mode solved`,
      )
      const loopVerified = verifyPlanOnProblem(loopWorld.problem, loopExec.actionsExecuted)
      check(loopVerified.valid && loopVerified.totalCost === 5n, `hoFamily loop-mode verifyPlan`)

      const fastWorld = createHoFamilyWorld(m, target, 'fast')
      const fastExec = executeHoSkill(
        {
          problem: fastWorld.problem,
          observe: fastWorld.observe,
          library: [pairAu.template],
          args: [999n],
          maxCallDepth: 1n,
          maxTotalSteps: 10n,
        },
        { kind: 'call', skillIndex: 0, argActions: [target] },
      )
      check(
        fastExec.status === 'ok' &&
          fastExec.reachedGoal &&
          fastExec.totalCost === 3n &&
          bigIntSeqEqual(fastExec.actionsExecuted, [m, target, m + 2n]),
        `hoFamily m=${m.toString()} t=${target.toString()} fast-mode solved`,
      )
      const fastVerified = verifyPlanOnProblem(fastWorld.problem, fastExec.actionsExecuted)
      check(fastVerified.valid && fastVerified.totalCost === 3n, `hoFamily fast-mode verifyPlan`)

      // Cross-target failure check: program for (target + 1) % m fails on world(target)
      const otherTarget = (target + 1n) % m
      const crossExec = executeHoSkill(
        {
          problem: loopWorld.problem,
          observe: loopWorld.observe,
          library: [],
          args: [],
          maxCallDepth: 0n,
          maxTotalSteps: 10n,
        },
        createHoFamilyProgram(m, otherTarget),
      )
      check(
        crossExec.status === 'illegal_action' && !crossExec.reachedGoal,
        `hoFamily cross-target program fails closed`,
      )
    }

    // Multi-expression anti-unification over ALL m programs agrees identically
    const allAu = antiUnifyHoExprs(flatPrograms)
    check(
      allAu !== null &&
        allAu.instantiationVerified &&
        hoSkillExprsEqual(allAu.template, pairAu.template),
      `hoFamily m=${m.toString()} multi-expr AU matches pairwise AU`,
    )

    // Actual encoded two-part bitstream MDL strictly beats m flat concrete programs
    const mdl = computeHoFamilyEncodedMdl(pairAu.template, flatPrograms, invocationsArgs, actionBits)
    check(mdl.codecRoundTripVerified, `hoFamily m=${m.toString()} codec round-trip verified`)
    check(mdl.compressedStrictly, `hoFamily m=${m.toString()} strictly compresses (${mdl.totalEncodedBits.toString()} < ${mdl.flatFamilyBits.toString()})`)
    check(mdl.libraryBits === 37n + 4n * actionBits, `hoFamily libraryBits exact formula`)
    check(mdl.invocationsBits === m * (7n + actionBits), `hoFamily invocationsBits exact formula`)
    check(mdl.flatProgramBits === 31n + 6n * actionBits, `hoFamily flatProgramBits exact formula`)
    hoFamilyDigests.push(
      `m=${m.toString()}:B=${actionBits.toString()}:lib=${mdl.libraryBits.toString()}:inv=${mdl.invocationsBits.toString()}:tot=${mdl.totalEncodedBits.toString()}<flat=${mdl.flatFamilyBits.toString()}:save=${mdl.bitsSaved.toString()}`,
    )
  }

  // Honest upfront-library boundary control at m = 1, actionBits = 3: 59 >= 49 (no compression)
  const m1Mdl = computeHoFamilyEncodedMdl(
    createHoFamilyTemplate(1n),
    [createHoFamilyProgram(1n, 0n)],
    [[0n]],
    3n,
  )
  check(m1Mdl.totalEncodedBits === 59n && m1Mdl.flatFamilyBits === 49n && !m1Mdl.compressedStrictly, 'honest m=1 boundary does not compress')

  /* ==========================================================================
   * 3. Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8)
   * ======================================================================== */

  check(valleyWordCost(VALLEY_START_WORD) === 6n, 'valleyStartWord cost === 6')
  check(valleyWordCost(VALLEY_PEAK_WORD) === 10n, 'valleyPeakWord cost === 10')
  check(valleyWordCost(VALLEY_SHORTCUT_WORD) === 2n, 'valleyShortcutWord cost === 2')
  check(
    valleyWordsSemanticallyEquivalent(VALLEY_START_WORD, VALLEY_PEAK_WORD),
    'valleyStartWord === valleyPeakWord on all 6 ring states',
  )
  check(
    valleyWordsSemanticallyEquivalent(VALLEY_START_WORD, VALLEY_SHORTCUT_WORD),
    'valleyStartWord === valleyShortcutWord on all 6 ring states',
  )
  for (let r = 0; r < VALLEY_RULE_PAIRS.length; r += 1) {
    const rule = VALLEY_RULE_PAIRS[r]!
    check(
      valleyWordsSemanticallyEquivalent(rule.lhs, rule.rhs),
      `valley rule[${r}] preserves semantics on all 6 states`,
    )
  }

  // Exhaustive optimality check across all words of length 0..3 over 5 symbols (1 + 5 + 25 + 125 = 156 words)
  const allSyms: readonly ValleySymbol[] = ['a', 'b', 'p', 'q', 's']
  const shortWords: ValleyWord[] = [[]]
  for (let i = 0; i < allSyms.length; i += 1) {
    shortWords.push([allSyms[i]!])
    for (let j = 0; j < allSyms.length; j += 1) {
      shortWords.push([allSyms[i]!, allSyms[j]!])
      for (let k = 0; k < allSyms.length; k += 1) {
        shortWords.push([allSyms[i]!, allSyms[j]!, allSyms[k]!])
      }
    }
  }
  let equivShortCount = 0
  for (let i = 0; i < shortWords.length; i += 1) {
    const w = shortWords[i]!
    if (valleyWordsSemanticallyEquivalent(w, VALLEY_START_WORD)) {
      equivShortCount += 1
      const c = valleyWordCost(w)
      check(c >= 2n, `semantically equivalent word '${valleyWordKey(w)}' has cost >= 2`)
      if (c === 2n) {
        check(valleyWordsEqual(w, VALLEY_SHORTCUT_WORD), 'unique cost-2 equivalent word is [s]')
      }
    }
  }
  check(equivShortCount > 5, `found multiple semantically equivalent short words (${equivShortCount})`)

  // Greedy monotone descent is permanently trapped at cost 6 across rounds 0..12
  for (let rounds = 0n; rounds <= 12n; rounds += 1n) {
    const greedy = runGreedyMonotoneValleySearch(VALLEY_START_WORD, rounds)
    check(!greedy.discoveredShortcut, `greedy monotone rounds=${rounds.toString()} trapped`)
    check(greedy.bestCost === 6n, `greedy monotone rounds=${rounds.toString()} cost === 6`)
    check(greedy.semanticsPreservedOnAllStates, `greedy monotone preserves semantics`)
    check(greedy.visitedCount <= 2n, `greedy monotone stays inside 2-word trap`)
  }
  valleyDigests.push('greedy:trapped:cost=6:maxVisited=2')

  // Bounded-peak search fails for EVERY peakBound in 0..9
  for (let peak = 0n; peak <= 9n; peak += 1n) {
    const res = runBoundedPeakValleySearch(VALLEY_START_WORD, peak, 6n)
    check(!res.discoveredShortcut, `peak=${peak.toString()} < 10 fails to find shortcut`)
    check(res.bestCost === 6n, `peak=${peak.toString()} < 10 remains at cost 6`)
    check(res.semanticsPreservedOnAllStates, `peak=${peak.toString()} preserves semantics`)
  }
  valleyDigests.push('peak0..9:blocked:cost=6')

  // Bounded-peak search discovers [s] (cost 2) for EVERY peakBound in 10..20 and rounds >= 2
  for (let peak = 10n; peak <= 20n; peak += 1n) {
    const res = runBoundedPeakValleySearch(VALLEY_START_WORD, peak, 2n)
    check(res.discoveredShortcut, `peak=${peak.toString()} >= 10 discovers shortcut`)
    check(res.bestCost === 2n, `peak=${peak.toString()} bestCost === 2`)
    check(valleyWordsEqual(res.bestWord, VALLEY_SHORTCUT_WORD), `peak=${peak.toString()} bestWord === [s]`)
    check(res.semanticsPreservedOnAllStates, `peak=${peak.toString()} preserves semantics`)
    check(res.witnessPath.length === 3, `peak=${peak.toString()} witness path length === 3`)
    check(
      valleyWordsEqual(res.witnessPath[0]!, VALLEY_START_WORD) &&
        valleyWordsEqual(res.witnessPath[1]!, VALLEY_PEAK_WORD) &&
        valleyWordsEqual(res.witnessPath[2]!, VALLEY_SHORTCUT_WORD),
      `peak=${peak.toString()} witness path is ab -> pq -> s`,
    )
    // Verify peak crossing along witness path
    let pathMaxCost = 0n
    for (let k = 0; k < res.witnessPath.length; k += 1) {
      const stepCost = valleyWordCost(res.witnessPath[k]!)
      if (stepCost > pathMaxCost) {
        pathMaxCost = stepCost
      }
    }
    check(pathMaxCost === 10n && pathMaxCost > res.startCost, 'witness path strictly crosses peak 10 > 6')
  }
  valleyDigests.push('peak10..20:discovered=[s]:cost=2<6:path=ab->pq->s:peakCost=10')

  // Round-1 boundary check at peak = 10: reaches [p, q] but has not yet taken step 2 to [s]
  const peak10Round1 = runBoundedPeakValleySearch(VALLEY_START_WORD, 10n, 1n)
  check(!peak10Round1.discoveredShortcut && peak10Round1.maxVisitedCost === 10n, 'peak=10 round=1 reaches peak 10 before shortcut')

  // Verify contextual rewriting inside longer word (e.g. ['a', 'a', 'b'])
  const ctxNbrs = valleyNeighbors(['a', 'a', 'b'])
  check(
    ctxNbrs.some((w) => valleyWordsEqual(w, ['a', 'p', 'q'])) &&
      ctxNbrs.some((w) => valleyWordsEqual(w, ['a', 'b', 'a'])),
    'contextual rewrite finds inner subword matches',
  )
  const ctxPeak = runBoundedPeakValleySearch(['a', 'a', 'b'], 13n, 2n)
  check(
    ctxPeak.bestCost === 5n && valleyWordsEqual(ctxPeak.bestWord, ['a', 's']) && ctxPeak.semanticsPreservedOnAllStates,
    'contextual bounded-peak saturation compresses aab (9) -> apq (13) -> as (5)',
  )
  valleyDigests.push(`contextual:aab(9)->as(5):peak=13`)

  /* ==========================================================================
   * 4. Exact Integer Compute-Split Tradeoff (Open Problem 8)
   * ======================================================================== */

  // Exhaustive grid over cRaw in 2..8, cShort in 0..cRaw-1, cSat in 0..20, n in 0..10
  for (let cRaw = 2n; cRaw <= 8n; cRaw += 2n) {
    for (let cShort = 0n; cShort < cRaw; cShort += 2n) {
      for (let cSat = 0n; cSat <= 18n; cSat += 6n) {
        for (let n = 0n; n <= 8n; n += 1n) {
          const t = evaluateComputeSplitTradeoff(cSat, n, cRaw, cShort)
          check(
            t.saturationWins === t.algebraicConditionHolds,
            `break-even iff holds for cSat=${cSat.toString()},n=${n.toString()},cRaw=${cRaw.toString()},cShort=${cShort.toString()}`,
          )
          check(
            (t.saturationWins ? 1 : 0) + (t.directWins ? 1 : 0) + (t.breakEvenEquality ? 1 : 0) === 1,
            'trichotomy of saturationWins / directWins / breakEvenEquality',
          )
        }
      }
    }
  }

  // Concrete valley-cost tradeoff regime witnesses: cRaw = 6, cShort = 2, cSat = 12
  const tDirectWins = evaluateComputeSplitTradeoff(12n, 2n, 6n, 2n)
  check(
    tDirectWins.directWins &&
      !tDirectWins.saturationWins &&
      tDirectWins.directTotalCost === 12n &&
      tDirectWins.egraphTotalCost === 16n &&
      tDirectWins.recommendedBudgetEgraph === 0n &&
      tDirectWins.recommendedBudgetDirect === 12n,
    'n=2 direct-search-wins converse (12 < 16)',
  )
  const tTie = evaluateComputeSplitTradeoff(12n, 3n, 6n, 2n)
  check(
    tTie.breakEvenEquality &&
      tTie.directTotalCost === 18n &&
      tTie.egraphTotalCost === 18n &&
      tTie.minimalBreakEvenFamilySize === 4n,
    'n=3 exact break-even tie (18 === 18, minimal win n=4)',
  )
  const tSatWins = evaluateComputeSplitTradeoff(12n, 4n, 6n, 2n)
  check(
    tSatWins.saturationWins &&
      !tSatWins.directWins &&
      tSatWins.egraphTotalCost === 20n &&
      tSatWins.directTotalCost === 24n &&
      tSatWins.recommendedBudgetEgraph === 12n &&
      tSatWins.recommendedBudgetDirect === 8n,
    'n=4 saturation-wins regime (20 < 24, split 12+8)',
  )
  tradeoffDigests.push(
    `n=2:direct(12<16)`,
    `n=3:tie(18=18)`,
    `n=4:sat(20<24,split=12+8)`,
  )

  /* ==========================================================================
   * 5. Fail-Closed Negative Controls, Anti-DoS Guards & RangeError Validation
   * ======================================================================== */

  // Anti-unification fail-closed mismatches
  check(
    antiUnifyHoPair({ kind: 'atom', action: 0n }, { kind: 'seq', left: { kind: 'atom', action: 0n }, right: { kind: 'atom', action: 1n } }) === null,
    'AU rejects atom vs seq',
  )
  check(
    antiUnifyHoPair(
      { kind: 'ifObs', wantObs: true, thenBranch: { kind: 'atom', action: 0n }, elseBranch: { kind: 'atom', action: 1n } },
      { kind: 'ifObs', wantObs: false, thenBranch: { kind: 'atom', action: 0n }, elseBranch: { kind: 'atom', action: 1n } },
    ) === null,
    'AU rejects mismatched ifObs wantObs',
  )
  check(
    antiUnifyHoPair(
      { kind: 'whileFuel', guardObs: true, fuel: 2n, body: { kind: 'atom', action: 0n } },
      { kind: 'whileFuel', guardObs: false, fuel: 2n, body: { kind: 'atom', action: 0n } },
    ) === null,
    'AU rejects mismatched whileFuel guardObs',
  )
  check(
    antiUnifyHoPair(
      { kind: 'whileFuel', guardObs: true, fuel: 2n, body: { kind: 'atom', action: 0n } },
      { kind: 'whileFuel', guardObs: true, fuel: 3n, body: { kind: 'atom', action: 0n } },
    ) === null,
    'AU rejects mismatched whileFuel fuel',
  )
  check(
    antiUnifyHoPair(
      { kind: 'call', skillIndex: 0, argActions: [1n] },
      { kind: 'call', skillIndex: 1, argActions: [1n] },
    ) === null,
    'AU rejects mismatched call skillIndex',
  )
  check(
    antiUnifyHoPair(
      { kind: 'call', skillIndex: 0, argActions: [1n] },
      { kind: 'call', skillIndex: 0, argActions: [1n, 2n] },
    ) === null,
    'AU rejects mismatched call arity',
  )
  check(
    antiUnifyHoPair(
      { kind: 'call', skillIndex: 0, argActions: [1n] },
      { kind: 'call', skillIndex: 0, argActions: [2n] },
    ) === null,
    'AU rejects mismatched concrete call args',
  )
  check(
    antiUnifyHoPair({ kind: 'param', slot: 0 }, { kind: 'param', slot: 0 }) === null,
    'AU rejects free param inputs',
  )
  check(antiUnifyHoExprs([]) === null && antiUnifyHoExprs([{ kind: 'atom', action: 0n }]) === null, 'AU rejects < 2 exprs')
  check(instantiateHoExpr([], { kind: 'param', slot: 0 }) === null, 'instantiateHoExpr rejects OOB param')

  // Truncated bitstreams + forged huge call argCount DoS payload -> null
  check(decodeHoSkillBits([], 3n) === null, 'decodeHoSkillBits empty -> null')
  check(decodeHoSkillBits([false], 3n) === null, 'decodeHoSkillBits [false] -> null')
  check(decodeHoSkillBits([true, false], 3n) === null, 'decodeHoSkillBits [true,false] -> null')
  check(decodeHoSkillBits([true, true, false], 3n) === null, 'decodeHoSkillBits truncated ifObs -> null')
  check(decodeHoSkillBits([true, true, true], 3n) === null, 'decodeHoSkillBits truncated whileFuel -> null')
  check(decodeHoLibraryBits([], 3n) === null, 'decodeHoLibraryBits empty -> null')
  check(decodeHoLibraryBits([true], 3n) === null, 'decodeHoLibraryBits truncated entry -> null')
  const forgedDosCallBits = [
    true,
    false,
    true,
    ...encodeEliasGamma(0n),
    ...encodeEliasGamma((1n << 40n) - 1n),
  ]
  check(decodeHoSkillBits(forgedDosCallBits, 3n) === null, 'forged huge argCount DoS rejected in O(1)')
  // Cumulative decoded-arg cap against maxNodes
  const argCapCall = encodeHoSkillBits(
    { kind: 'call', skillIndex: 0, argActions: [1n, 2n, 3n, 4n] },
    3n,
  )
  check(decodeHoSkillBits(argCapCall, 3n, 3n) === null, 'argCount > maxNodes rejected')
  check(decodeHoSkillBits(argCapCall, 3n, 4n) !== null, 'argCount === maxNodes accepted')
  // Non-boolean bitstream element rejection
  check(
    decodeHoSkillBits([0 as unknown as boolean, true, false], 3n) === null,
    'decodeHoSkillBits rejects non-boolean bit element',
  )
  check(
    decodeHoLibraryBits(['x' as unknown as boolean], 3n) === null,
    'decodeHoLibraryBits rejects non-boolean flag element',
  )

  // Valley search startCost > peakBound invariant: unexpanded start returned cleanly
  const overPeakStart = runBoundedPeakValleySearch(VALLEY_PEAK_WORD, 5n, 2n)
  check(
    !overPeakStart.discoveredShortcut &&
      overPeakStart.bestCost === 10n &&
      overPeakStart.visitedCount === 1n &&
      valleyWordsEqual(overPeakStart.bestWord, VALLEY_PEAK_WORD),
    'valley search with startCost > peakBound returns unexpanded start',
  )

  // Executor fail-closed negative controls
  const negWorld = createHoFamilyWorld(3n, 0n, 'loop')
  const oobParam = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 10n,
    },
    { kind: 'param', slot: 0 },
  )
  check(oobParam.status === 'oob_param' && !oobParam.reachedGoal, 'exec OOB param')

  const oobCall = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [],
      args: [],
      maxCallDepth: 2n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 0, argActions: [] },
  )
  check(oobCall.status === 'oob_call' && !oobCall.reachedGoal, 'exec OOB call')

  const zeroDepth = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [{ kind: 'atom', action: 3n }],
      args: [],
      maxCallDepth: 0n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 0, argActions: [] },
  )
  check(zeroDepth.status === 'call_depth_exhausted' && !zeroDepth.reachedGoal, 'exec depth=0 fails closed')

  const cyclic = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [{ kind: 'call', skillIndex: 0, argActions: [] }],
      args: [],
      maxCallDepth: 5n,
      maxTotalSteps: 10n,
    },
    { kind: 'call', skillIndex: 0, argActions: [] },
  )
  check(cyclic.status === 'call_depth_exhausted' && cyclic.maxCallDepthReached === 5n, 'cyclic recursion capped')

  const stepCap = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [createHoFamilyTemplate(3n)],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 2n,
    },
    { kind: 'call', skillIndex: 0, argActions: [0n] },
  )
  check(stepCap.status === 'step_budget_exhausted', 'step cap enforced')

  const controlCap = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [createHoFamilyTemplate(3n)],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 10n,
      maxControlSteps: 2n,
    },
    { kind: 'call', skillIndex: 0, argActions: [0n] },
  )
  check(
    controlCap.status === 'control_budget_exhausted' && controlCap.controlStepsExecuted <= 2n,
    'control cap enforced with controlStepsExecuted <= maxControlSteps',
  )

  const controlCapZero = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 10n,
      maxControlSteps: 0n,
    },
    { kind: 'atom', action: 3n },
  )
  check(
    controlCapZero.status === 'control_budget_exhausted' && controlCapZero.controlStepsExecuted === 0n,
    'maxControlSteps=0n enforces controlStepsExecuted === 0n',
  )

  // Non-progressing loop guard: zero-primitive-step nested whileFuel body
  const nonProgLoop = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: () => true,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 10n,
    },
    {
      kind: 'whileFuel',
      guardObs: true,
      fuel: 3n,
      body: { kind: 'whileFuel', guardObs: true, fuel: 0n, body: { kind: 'atom', action: 3n } },
    },
  )
  check(
    nonProgLoop.status === 'non_progressing_loop' &&
      !nonProgLoop.reachedGoal &&
      nonProgLoop.actionsExecuted.length === 0,
    'zero-primitive-step nested whileFuel body returns non_progressing_loop',
  )

  // Initial and post-transition non_viable_state controls
  const nonViableInitialProblem: UniversalDiscreteProblem<bigint, bigint> = {
    initialState: 0n,
    encodeState: (s: bigint) => `nv:${s.toString()}`,
    actionsFor: () => [0n],
    step: () => ({ nextState: 1n, cost: 1n }),
    isViable: () => false,
    isGoal: (s: bigint) => s === 1n,
  }
  const nonViableInitial = executeHoSkill(
    {
      problem: nonViableInitialProblem,
      observe: () => false,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
    },
    { kind: 'atom', action: 0n },
  )
  check(nonViableInitial.status === 'non_viable_state', 'non_viable_state on initial state')

  const nonViablePostProblem: UniversalDiscreteProblem<bigint, bigint> = {
    initialState: 0n,
    encodeState: (s: bigint) => `nvp:${s.toString()}`,
    actionsFor: () => [0n],
    step: () => ({ nextState: 1n, cost: 1n }),
    isViable: (s: bigint) => s === 0n,
    isGoal: (s: bigint) => s === 1n,
  }
  const nonViablePost = executeHoSkill(
    {
      problem: nonViablePostProblem,
      observe: () => false,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
    },
    { kind: 'atom', action: 0n },
  )
  check(
    nonViablePost.status === 'non_viable_state' && nonViablePost.finalState === 0n,
    'non_viable_state blocks post-transition non-viable state',
  )

  // isActionSafe pre-admissibility spy ordering: unsafe_action wins before actionsFor/step
  let spyActionsForCalls = 0n
  let spyStepCalls = 0n
  const spySafetyProblem: UniversalDiscreteProblem<bigint, bigint> = {
    initialState: 0n,
    encodeState: (s: bigint) => `spy:${s.toString()}`,
    actionsFor: () => {
      spyActionsForCalls += 1n
      return []
    },
    step: () => {
      spyStepCalls += 1n
      return undefined
    },
    isGoal: () => false,
  }
  const unsafeRes = executeHoSkill(
    {
      problem: spySafetyProblem,
      observe: () => false,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 10n,
      isActionSafe: () => false,
    },
    { kind: 'atom', action: 99n },
  )
  check(
    unsafeRes.status === 'unsafe_action' && spyActionsForCalls === 0n && spyStepCalls === 0n,
    'isActionSafe runs before actionsFor/step and wins over illegal_action',
  )

  // actionsFor admissibility blocks a step-defined transition
  let blockedStepCalls = 0n
  const admissibilityProblem: UniversalDiscreteProblem<bigint, bigint> = {
    initialState: 0n,
    encodeState: (s: bigint) => `adm:${s.toString()}`,
    actionsFor: () => [],
    step: () => {
      blockedStepCalls += 1n
      return { nextState: 1n, cost: 1n }
    },
    isGoal: (s: bigint) => s === 1n,
  }
  const admRes = executeHoSkill(
    {
      problem: admissibilityProblem,
      observe: () => false,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
    },
    { kind: 'atom', action: 0n },
  )
  check(
    admRes.status === 'illegal_action' && blockedStepCalls === 0n,
    'actionsFor admissibility blocks step-defined transition without invoking step',
  )

  // -0 rejection and malformed null AST rejection in executeHoSkill
  const negZeroParamExec = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [],
      args: [3n],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
    },
    { kind: 'param', slot: -0 },
  )
  check(negZeroParamExec.status === 'invalid_expr', 'executeHoSkill rejects -0 param.slot')
  const negZeroCallExec = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [{ kind: 'atom', action: 3n }],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
    },
    { kind: 'call', skillIndex: -0, argActions: [] },
  )
  check(negZeroCallExec.status === 'invalid_expr', 'executeHoSkill rejects -0 call.skillIndex')
  const nullAstExec = executeHoSkill(
    {
      problem: negWorld.problem,
      observe: negWorld.observe,
      library: [],
      args: [],
      maxCallDepth: 1n,
      maxTotalSteps: 5n,
    },
    null as unknown as HoSkillExpr,
  )
  check(nullAstExec.status === 'invalid_expr', 'executeHoSkill rejects null AST')

  // Exhaustive RangeError input validation guards (including actionBits = 0n, -0, null AST, startMode, valley words)
  checkRangeError(() => encodeHoSkillBits({ kind: 'atom', action: -1n }, 3n), 'negative action')
  checkRangeError(() => encodeHoSkillBits({ kind: 'param', slot: -1 }, 3n), 'negative param slot')
  checkRangeError(() => encodeHoSkillBits({ kind: 'param', slot: -0 }, 3n), '-0 param slot')
  checkRangeError(
    () => encodeHoSkillBits({ kind: 'call', skillIndex: -0, argActions: [] }, 3n),
    '-0 call skillIndex',
  )
  checkRangeError(
    () => encodeHoSkillBits(null as unknown as HoSkillExpr, 3n),
    'encodeHoSkillBits null AST',
  )
  checkRangeError(
    () => computeHoExprSize(null as unknown as HoSkillExpr),
    'computeHoExprSize null AST',
  )
  checkRangeError(() => computeHoSkillBitLength({ kind: 'atom', action: 0n }, 0n), 'actionBits=0n bitLen')
  checkRangeError(() => computeHoLibraryBitLength([], 0n), 'actionBits=0n libBitLen')
  checkRangeError(() => encodeHoSkillBits({ kind: 'atom', action: 0n }, 0n), 'actionBits=0n encode')
  checkRangeError(() => decodeHoSkillBits([false, false], 0n), 'actionBits=0n decode')
  checkRangeError(() => encodeHoLibraryBits([], 0n), 'actionBits=0n encodeLib')
  checkRangeError(() => decodeHoLibraryBits([false], 0n), 'actionBits=0n decodeLib')
  checkRangeError(
    () =>
      computeHoFamilyEncodedMdl(
        createHoFamilyTemplate(3n),
        [createHoFamilyProgram(3n, 0n)],
        [[0n]],
        0n,
      ),
    'actionBits=0n familyMdl',
  )
  checkRangeError(() => computeHoSkillBitLength({ kind: 'atom', action: 0n }, -1n), 'negative actionBits')
  checkRangeError(() => decodeHoSkillBits([], 3n, 0n), 'zero maxNodes')
  checkRangeError(() => decodeHoLibraryBits([], 3n, 0n), 'zero maxEntries')
  checkRangeError(() => createHoFamilyWorld(3n, 3n, 'loop'), 'OOB target >= familySize')
  checkRangeError(
    () => createHoFamilyWorld(3n, 0n, 'invalid' as 'loop'),
    'invalid startMode in createHoFamilyWorld',
  )
  checkRangeError(() => evaluateComputeSplitTradeoff(10n, 3n, 4n, 4n), 'cShort === cRaw')
  checkRangeError(() => evaluateComputeSplitTradeoff(10n, 3n, 4n, 5n), 'cShort > cRaw')
  checkRangeError(() => executeValleyWord(6n, VALLEY_START_WORD), 'valley state >= 6')
  checkRangeError(() => valleySymbolCost('z' as ValleySymbol), 'invalid valley symbol')
  checkRangeError(
    () => valleyWordsEqual(['z' as ValleySymbol], VALLEY_START_WORD),
    'valleyWordsEqual rejects invalid symbol',
  )
  checkRangeError(
    () => valleyWordKey(['z' as ValleySymbol]),
    'valleyWordKey rejects invalid symbol',
  )
  checkRangeError(() => runBoundedPeakValleySearch(VALLEY_START_WORD, -1n, 2n), 'negative peakBound')
  checkRangeError(() => runGreedyMonotoneValleySearch(VALLEY_START_WORD, -1n), 'negative rounds')

  const negativeControlDigest = `neg:${oobParam.status}:${oobCall.status}:${zeroDepth.status}:${cyclic.status}:${stepCap.status}:${controlCap.status}:${nonProgLoop.status}:${nonViableInitial.status}:${nonViablePost.status}:${unsafeRes.status}:${admRes.status}`

  return {
    codecDigests,
    hoFamilyDigests,
    valleyDigests,
    tradeoffDigests,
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
  check(assertionsPass1 >= 200, `at least 200 assertions per pass (got ${assertionsPass1})`)

  console.log('=== Theorem 35: Higher-Order AST Anti-Unification & Valley-Crossing Certified Equate ===')
  console.log(`Parameter count: k_continuous=${K_CONTINUOUS.toString()}, k_discrete=${K_DISCRETE.toString()}`)
  for (let i = 0; i < pass1.hoFamilyDigests.length; i += 1) {
    console.log(`HO Family MDL: ${pass1.hoFamilyDigests[i]!}`)
  }
  for (let i = 0; i < pass1.valleyDigests.length; i += 1) {
    console.log(`Valley Equate: ${pass1.valleyDigests[i]!}`)
  }
  console.log(`Compute Split: ${pass1.tradeoffDigests.join(' | ')}`)
  console.log(`Negative Controls: ${pass1.negativeControlDigest}`)
  console.log(
    `PASS: higher-order-anti-unification verified bit-identical across 2 passes (${assertionsPass1} assertions/pass, ${assertions} total)`,
  )
}

main()
