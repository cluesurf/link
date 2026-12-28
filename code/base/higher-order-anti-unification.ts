/**
 * Higher-Order AST Anti-Unification & Valley-Crossing Certified Equate
 * (Link Theory — Theorem 35, Open Problem 8)
 *
 * Pure-discrete, 100% deterministic TypeScript companion to Lean Theorem 35
 * (`code/proof/Link/HigherOrderAntiUnificationAndEquate.lean`), implementing bit-for-bit:
 *
 * 1. Higher-Order Branching/Looping Skill AST (`HoSkillExpr`) & Prefix-Free Bitstream Codec:
 *    - Six constructors with exact Kraft tag sum `2^(-2) + 2^(-2) + 4 * 2^(-3) = 1`:
 *      - `atom(action)`: tag `00` + `actionBits` LSB-first fixed-width code
 *      - `seq(left, right)`: tag `01` + child bitstreams
 *      - `param(slot)`: tag `100` + Elias-gamma `slot`
 *      - `call(skillIndex, argActions)`: tag `101` + Elias-gamma `skillIndex` +
 *        Elias-gamma `argActions.length` + `argActions.length * actionBits`
 *      - `ifObs(wantObs, thenBranch, elseBranch)`: tag `110` + 1-bit `wantObs` + child bitstreams
 *      - `whileFuel(guardObs, fuel, body)`: tag `111` + 1-bit `guardObs` + Elias-gamma `fuel` +
 *        body bitstream
 *    - Linear O(k) cursor-based iterative `encodeHoSkillBits` / `decodeHoSkillBits` and
 *      `encodeHoLibraryBits` / `decodeHoLibraryBits` with fail-closed anti-DoS guards.
 * 2. Stack-Safe Live Executor (`executeHoSkill`) & Higher-Order Anti-Unification:
 *    - Total depth-, fuel-, step-, and control-bounded execution with fresh call-site argument
 *      binding (`call` never leaks ambient `args`).
 *    - Iterative stack-safe `instantiateHoExpr`, `antiUnifyHoPair`, and multi-program
 *      `antiUnifyHoExprs` preserving matching `seq`, `ifObs`, `whileFuel`, and `call` structure
 *      while abstracting differing `atom` leaves into co-varying `param` slots.
 *    - Concrete branching + looping family (`createHoFamilyWorld`, `createHoFamilyProgram`,
 *      `createHoFamilyTemplate`) achieving strict encoded two-part family MDL compression.
 * 3. Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8):
 *    - Weighted 5-symbol action monoid (`a=3, b=3, p=5, q=5, s=2`) on the 6-state cyclic graph
 *      with bidirectional semantic-preserving contextual rewrite rules
 *      `[a, b] <-> [p, q]`, `[p, q] <-> [s]`, `[a, b] <-> [b, a]`.
 *    - Greedy monotone-cost search (`runGreedyMonotoneValleySearch`) permanently trapped in
 *      `{[a, b], [b, a]}` at cost `6n` vs bounded-peak E-graph saturation
 *      (`runBoundedPeakValleySearch`) certifying `[s]` (cost `2n`) for every `peakBound >= 10n`,
 *      `rounds >= 2n` and failing closed for every `peakBound < 10n`.
 * 4. Exact Integer Compute-Split Tradeoff (`evaluateComputeSplitTradeoff`):
 *    - Exact break-even condition `cSat + n * cShort < n * cRaw <-> cSat < n * (cRaw - cShort)`
 *      with both saturation-wins and direct-search-wins budget-feasibility witnesses.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external imports.
 */

import {
  type BitDecodeResult,
  encodeEliasGamma,
  encodeNatFixed,
} from './parametric-codec-synthesis'
import {
  eliasGammaBits,
  exactBitWidth,
} from './recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
} from './universal-solver'

/* ============================================================================
 * 1. Types & Fail-Closed Validation Helpers
 * ========================================================================== */

export type HoSkillExpr =
  | { readonly kind: 'atom'; readonly action: bigint }
  | {
      readonly kind: 'seq'
      readonly left: HoSkillExpr
      readonly right: HoSkillExpr
    }
  | { readonly kind: 'param'; readonly slot: number }
  | {
      readonly kind: 'ifObs'
      readonly wantObs: boolean
      readonly thenBranch: HoSkillExpr
      readonly elseBranch: HoSkillExpr
    }
  | {
      readonly kind: 'whileFuel'
      readonly guardObs: boolean
      readonly fuel: bigint
      readonly body: HoSkillExpr
    }
  | {
      readonly kind: 'call'
      readonly skillIndex: number
      readonly argActions: readonly bigint[]
    }

export interface HoSkillExecutionContext<S> {
  readonly problem: UniversalDiscreteProblem<S, bigint>
  readonly observe: (state: S) => boolean
  readonly library: readonly HoSkillExpr[]
  readonly args: readonly bigint[]
  readonly maxCallDepth: bigint
  readonly maxTotalSteps: bigint
  readonly maxControlSteps?: bigint
  readonly isActionSafe?: (state: S, action: bigint) => boolean
}

export type HoSkillExecutionStatus =
  | 'ok'
  | 'oob_param'
  | 'oob_call'
  | 'call_depth_exhausted'
  | 'step_budget_exhausted'
  | 'control_budget_exhausted'
  | 'non_progressing_loop'
  | 'invalid_expr'
  | 'unsafe_action'
  | 'illegal_action'
  | 'non_viable_state'

export interface HoSkillExecutionResult<S> {
  readonly status: HoSkillExecutionStatus
  readonly reachedGoal: boolean
  readonly finalState: S
  readonly actionsExecuted: readonly bigint[]
  readonly totalCost: bigint
  readonly controlStepsExecuted: bigint
  readonly maxCallDepthReached: bigint
}

export interface HoAntiUnificationPairResult {
  readonly template: HoSkillExpr
  readonly parameterCount: number
  readonly argsLeft: readonly bigint[]
  readonly argsRight: readonly bigint[]
  readonly instantiationVerified: boolean
}

export interface HoAntiUnificationFamilyResult {
  readonly template: HoSkillExpr
  readonly parameterCount: number
  readonly extractedArgsPerExpr: readonly (readonly bigint[])[]
  readonly instantiationVerified: boolean
}

export interface HoFamilyEncodedMdl {
  readonly familySize: bigint
  readonly actionBits: bigint
  readonly libraryBitstream: readonly boolean[]
  readonly callBitstreams: readonly (readonly boolean[])[]
  readonly libraryBits: bigint
  readonly invocationsBits: bigint
  readonly totalEncodedBits: bigint
  readonly flatProgramBits: bigint
  readonly flatFamilyBits: bigint
  readonly bitsSaved: bigint
  readonly compressedStrictly: boolean
  readonly codecRoundTripVerified: boolean
}

export type ValleySymbol = 'a' | 'b' | 'p' | 'q' | 's'

export type ValleyWord = readonly ValleySymbol[]

export interface ValleyRewriteRule {
  readonly lhs: ValleyWord
  readonly rhs: ValleyWord
}

export interface ValleySearchResult {
  readonly bestWord: ValleyWord
  readonly bestCost: bigint
  readonly startCost: bigint
  readonly discoveredShortcut: boolean
  readonly semanticsPreservedOnAllStates: boolean
  readonly visitedCount: bigint
  readonly maxVisitedCost: bigint
  readonly witnessPath: readonly ValleyWord[]
}

export interface ComputeSplitTradeoffResult {
  readonly cSat: bigint
  readonly familySize: bigint
  readonly cRaw: bigint
  readonly cShort: bigint
  readonly perTaskSaving: bigint
  readonly egraphTotalCost: bigint
  readonly directTotalCost: bigint
  readonly saturationWins: boolean
  readonly directWins: boolean
  readonly breakEvenEquality: boolean
  readonly algebraicConditionHolds: boolean
  readonly minimalBreakEvenFamilySize: bigint
  readonly recommendedBudgetEgraph: bigint
  readonly recommendedBudgetDirect: bigint
}

const MAX_AST_VISIT_NODES = 100000
const DEFAULT_MAX_DECODE_NODES = 100000n
const DEFAULT_MAX_LIBRARY_ENTRIES = 10000n
const MAX_SAFE_BIGINT = BigInt(Number.MAX_SAFE_INTEGER)
const MAX_SAFE_ELIAS_ZEROS = 53n
const VALLEY_RING_MODULUS = 6n

function isNonNegativeSafeInteger(value: number): boolean {
  return Number.isSafeInteger(value) && value >= 0 && !Object.is(value, -0)
}

function assertNonNegativeInteger(value: number, label: string): void {
  if (!isNonNegativeSafeInteger(value)) {
    throw new RangeError(`${label} must be a non-negative safe integer (got ${String(value)})`)
  }
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 0n) {
    throw new RangeError(`${label} must be a non-negative bigint (got ${String(value)})`)
  }
}

function assertPositiveBigInt(value: bigint, label: string): void {
  if (typeof value !== 'bigint' || value < 1n) {
    throw new RangeError(`${label} must be a positive bigint >= 1 (got ${String(value)})`)
  }
}

function assertBoolean(value: boolean, label: string): void {
  if (typeof value !== 'boolean') {
    throw new RangeError(`${label} must be a boolean (got ${String(value)})`)
  }
}

function validateBitstreamInput(bits: readonly boolean[], label: string): void {
  if (!Array.isArray(bits)) {
    throw new RangeError(`${label} must be an array of booleans`)
  }
}

function validateHoExprNode(node: HoSkillExpr, label: string): void {
  if (node === null || typeof node !== 'object') {
    throw new RangeError(`${label} encountered malformed non-object AST node`)
  }
  switch (node.kind) {
    case 'atom':
      assertNonNegativeBigInt(node.action, `${label}.action`)
      return
    case 'seq':
      return
    case 'param':
      assertNonNegativeInteger(node.slot, `${label}.slot`)
      return
    case 'ifObs':
      assertBoolean(node.wantObs, `${label}.wantObs`)
      return
    case 'whileFuel':
      assertBoolean(node.guardObs, `${label}.guardObs`)
      assertNonNegativeBigInt(node.fuel, `${label}.fuel`)
      return
    case 'call':
      assertNonNegativeInteger(node.skillIndex, `${label}.skillIndex`)
      if (!Array.isArray(node.argActions)) {
        throw new RangeError(`${label}.argActions must be an array of bigints`)
      }
      for (let i = 0; i < node.argActions.length; i += 1) {
        assertNonNegativeBigInt(node.argActions[i]!, `${label}.argActions[${i}]`)
      }
      return
    default:
      throw new RangeError(`${label} encountered unknown HoSkillExpr kind`)
  }
}

/* ============================================================================
 * 2. Cursor-Based Linear O(k) Bit Helpers
 * ========================================================================== */

interface CursorDecodeResult<T> {
  readonly value: T
  readonly nextOffset: number
}

function decodeNatFixedAt(
  width: bigint,
  bits: readonly boolean[],
  offset: number,
): CursorDecodeResult<bigint> | null {
  assertNonNegativeBigInt(width, 'width')
  if (width > BigInt(MAX_AST_VISIT_NODES)) {
    return null
  }
  const widthNum = Number(width)
  if (offset < 0 || offset + widthNum > bits.length) {
    return null
  }
  if (widthNum === 0) {
    return { value: 0n, nextOffset: offset }
  }
  const msbChars: string[] = []
  for (let i = widthNum - 1; i >= 0; i -= 1) {
    const bit = bits[offset + i]
    if (typeof bit !== 'boolean') {
      return null
    }
    msbChars.push(bit ? '1' : '0')
  }
  return {
    value: BigInt(`0b${msbChars.join('')}`),
    nextOffset: offset + widthNum,
  }
}

function decodeEliasGammaAt(
  bits: readonly boolean[],
  offset: number,
  maxZeros: bigint = BigInt(MAX_AST_VISIT_NODES),
): CursorDecodeResult<bigint> | null {
  let cursor = offset
  let zeros = 0n
  while (cursor < bits.length) {
    const bit = bits[cursor]
    if (typeof bit !== 'boolean') {
      return null
    }
    if (bit) {
      cursor += 1
      const remDecoded = decodeNatFixedAt(zeros, bits, cursor)
      if (remDecoded === null) {
        return null
      }
      return {
        value: (1n << zeros) + remDecoded.value - 1n,
        nextOffset: remDecoded.nextOffset,
      }
    }
    zeros += 1n
    if (zeros > maxZeros) {
      return null
    }
    cursor += 1
  }
  return null
}

function appendBits(target: boolean[], src: readonly boolean[]): void {
  for (let i = 0; i < src.length; i += 1) {
    target.push(src[i]!)
  }
}

/* ============================================================================
 * 3. Higher-Order AST Size, Equality, Bit Length & Prefix-Free Bitstream Codec
 * ========================================================================== */

/**
 * Iterative stack-safe structural node count of `HoSkillExpr` (matching Lean `hoExprSize`).
 */
export function computeHoExprSize(expr: HoSkillExpr): bigint {
  let nodes = 0n
  const stack: HoSkillExpr[] = [expr]
  while (stack.length > 0) {
    const current = stack.pop()!
    nodes += 1n
    if (nodes > BigInt(MAX_AST_VISIT_NODES)) {
      throw new RangeError(
        `computeHoExprSize exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    validateHoExprNode(current, 'computeHoExprSize')
    if (current.kind === 'seq') {
      stack.push(current.right)
      stack.push(current.left)
    } else if (current.kind === 'ifObs') {
      stack.push(current.elseBranch)
      stack.push(current.thenBranch)
    } else if (current.kind === 'whileFuel') {
      stack.push(current.body)
    }
  }
  return nodes
}

/**
 * Iterative stack-safe structural equality for `HoSkillExpr`.
 */
export function hoSkillExprsEqual(left: HoSkillExpr, right: HoSkillExpr): boolean {
  let visited = 0
  const stack: Array<readonly [HoSkillExpr, HoSkillExpr]> = [[left, right]]
  while (stack.length > 0) {
    const pair = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `hoSkillExprsEqual exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    const a = pair[0]
    const b = pair[1]
    validateHoExprNode(a, 'hoSkillExprsEqual.left')
    validateHoExprNode(b, 'hoSkillExprsEqual.right')
    if (a.kind !== b.kind) {
      return false
    }
    switch (a.kind) {
      case 'atom':
        if (b.kind !== 'atom' || a.action !== b.action) {
          return false
        }
        break
      case 'param':
        if (b.kind !== 'param' || a.slot !== b.slot) {
          return false
        }
        break
      case 'seq':
        if (b.kind !== 'seq') {
          return false
        }
        stack.push([a.right, b.right])
        stack.push([a.left, b.left])
        break
      case 'ifObs':
        if (b.kind !== 'ifObs' || a.wantObs !== b.wantObs) {
          return false
        }
        stack.push([a.elseBranch, b.elseBranch])
        stack.push([a.thenBranch, b.thenBranch])
        break
      case 'whileFuel':
        if (b.kind !== 'whileFuel' || a.guardObs !== b.guardObs || a.fuel !== b.fuel) {
          return false
        }
        stack.push([a.body, b.body])
        break
      case 'call':
        if (
          b.kind !== 'call' ||
          a.skillIndex !== b.skillIndex ||
          a.argActions.length !== b.argActions.length
        ) {
          return false
        }
        for (let i = 0; i < a.argActions.length; i += 1) {
          if (a.argActions[i] !== b.argActions[i]) {
            return false
          }
        }
        break
    }
  }
  return true
}

/**
 * Exact Kraft-McMillan prefix-free bit length of `HoSkillExpr` (matching Lean `hoSkillBits`).
 * Constructor tag Kraft sum equals `2^(-2) + 2^(-2) + 4 * 2^(-3) = 1` exactly.
 */
export function computeHoSkillBitLength(expr: HoSkillExpr, actionBits: bigint): bigint {
  assertPositiveBigInt(actionBits, 'actionBits')
  let bits = 0n
  let visited = 0
  const stack: HoSkillExpr[] = [expr]
  while (stack.length > 0) {
    const current = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `computeHoSkillBitLength exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    validateHoExprNode(current, 'computeHoSkillBitLength')
    switch (current.kind) {
      case 'atom':
        bits += 2n + actionBits
        break
      case 'seq':
        bits += 2n
        stack.push(current.right)
        stack.push(current.left)
        break
      case 'param':
        bits += 3n + eliasGammaBits(BigInt(current.slot))
        break
      case 'ifObs':
        bits += 4n
        stack.push(current.elseBranch)
        stack.push(current.thenBranch)
        break
      case 'whileFuel':
        bits += 4n + eliasGammaBits(current.fuel)
        stack.push(current.body)
        break
      case 'call': {
        const argCount = BigInt(current.argActions.length)
        bits +=
          3n +
          eliasGammaBits(BigInt(current.skillIndex)) +
          eliasGammaBits(argCount) +
          argCount * actionBits
        break
      }
    }
  }
  return bits
}

/**
 * Exact self-delimiting bit length of a `HoSkillExpr` library (matching Lean `hoLibBits`).
 */
export function computeHoLibraryBitLength(
  library: readonly HoSkillExpr[],
  actionBits: bigint,
): bigint {
  if (!Array.isArray(library)) {
    throw new RangeError('library must be an array of HoSkillExpr')
  }
  assertPositiveBigInt(actionBits, 'actionBits')
  let total = BigInt(library.length) + 1n
  for (let i = 0; i < library.length; i += 1) {
    total += computeHoSkillBitLength(library[i]!, actionBits)
  }
  return total
}

/**
 * Iterative O(k) self-delimiting prefix-free bitstream encoder for `HoSkillExpr`
 * (matching Lean `Link.encodeHoSkill` bit-for-bit).
 */
export function encodeHoSkillBits(expr: HoSkillExpr, actionBits: bigint): boolean[] {
  assertPositiveBigInt(actionBits, 'actionBits')
  const out: boolean[] = []
  let visited = 0
  const stack: HoSkillExpr[] = [expr]
  while (stack.length > 0) {
    const current = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `encodeHoSkillBits exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    validateHoExprNode(current, 'encodeHoSkillBits')
    switch (current.kind) {
      case 'atom':
        out.push(false, false)
        appendBits(out, encodeNatFixed(actionBits, current.action))
        break
      case 'seq':
        out.push(false, true)
        stack.push(current.right)
        stack.push(current.left)
        break
      case 'param':
        out.push(true, false, false)
        appendBits(out, encodeEliasGamma(BigInt(current.slot)))
        break
      case 'call':
        out.push(true, false, true)
        appendBits(out, encodeEliasGamma(BigInt(current.skillIndex)))
        appendBits(out, encodeEliasGamma(BigInt(current.argActions.length)))
        for (let i = 0; i < current.argActions.length; i += 1) {
          appendBits(out, encodeNatFixed(actionBits, current.argActions[i]!))
        }
        break
      case 'ifObs':
        out.push(true, true, false, current.wantObs)
        stack.push(current.elseBranch)
        stack.push(current.thenBranch)
        break
      case 'whileFuel':
        out.push(true, true, true, current.guardObs)
        appendBits(out, encodeEliasGamma(current.fuel))
        stack.push(current.body)
        break
    }
  }
  return out
}

type HoDecodeFrame =
  | { readonly kind: 'seq_need_right'; readonly left: HoSkillExpr }
  | {
      readonly kind: 'ifObs_need_else'
      readonly wantObs: boolean
      readonly thenBranch: HoSkillExpr
    }
  | { readonly kind: 'whileFuel_wrap'; readonly guardObs: boolean; readonly fuel: bigint }
  | { readonly kind: 'seq_pending' }
  | { readonly kind: 'ifObs_pending'; readonly wantObs: boolean }

function decodeHoSkillAt(
  bits: readonly boolean[],
  offset: number,
  actionBits: bigint,
  maxNodes: bigint,
): CursorDecodeResult<HoSkillExpr> | null {
  let cursor = offset
  let nodesDecoded = 0n
  let decodedArgsTotal = 0n
  const frames: HoDecodeFrame[] = []

  const reduceCompleted = (completed: HoSkillExpr): HoSkillExpr | null => {
    let current = completed
    while (frames.length > 0) {
      const top = frames.pop()!
      if (top.kind === 'seq_pending') {
        frames.push({ kind: 'seq_need_right', left: current })
        return null
      }
      if (top.kind === 'seq_need_right') {
        current = { kind: 'seq', left: top.left, right: current }
        continue
      }
      if (top.kind === 'ifObs_pending') {
        frames.push({ kind: 'ifObs_need_else', wantObs: top.wantObs, thenBranch: current })
        return null
      }
      if (top.kind === 'ifObs_need_else') {
        current = {
          kind: 'ifObs',
          wantObs: top.wantObs,
          thenBranch: top.thenBranch,
          elseBranch: current,
        }
        continue
      }
      current = {
        kind: 'whileFuel',
        guardObs: top.guardObs,
        fuel: top.fuel,
        body: current,
      }
    }
    return current
  }

  while (true) {
    nodesDecoded += 1n
    if (nodesDecoded > maxNodes) {
      return null
    }
    if (cursor + 2 > bits.length) {
      return null
    }
    const b0 = bits[cursor]
    const b1 = bits[cursor + 1]
    if (typeof b0 !== 'boolean' || typeof b1 !== 'boolean') {
      return null
    }

    if (!b0 && !b1) {
      // 00: atom
      cursor += 2
      const act = decodeNatFixedAt(actionBits, bits, cursor)
      if (act === null) {
        return null
      }
      cursor = act.nextOffset
      const finished = reduceCompleted({ kind: 'atom', action: act.value })
      if (finished !== null) {
        return { value: finished, nextOffset: cursor }
      }
      continue
    }

    if (!b0 && b1) {
      // 01: seq
      cursor += 2
      frames.push({ kind: 'seq_pending' })
      continue
    }

    // Tag starts with 1: need 3rd bit
    if (cursor + 3 > bits.length) {
      return null
    }
    const b2 = bits[cursor + 2]
    if (typeof b2 !== 'boolean') {
      return null
    }

    if (!b1 && !b2) {
      // 100: param
      cursor += 3
      const slotDec = decodeEliasGammaAt(bits, cursor, MAX_SAFE_ELIAS_ZEROS)
      if (slotDec === null || slotDec.value > MAX_SAFE_BIGINT) {
        return null
      }
      cursor = slotDec.nextOffset
      const finished = reduceCompleted({ kind: 'param', slot: Number(slotDec.value) })
      if (finished !== null) {
        return { value: finished, nextOffset: cursor }
      }
      continue
    }

    if (!b1 && b2) {
      // 101: call
      cursor += 3
      const idxDec = decodeEliasGammaAt(bits, cursor, MAX_SAFE_ELIAS_ZEROS)
      if (idxDec === null || idxDec.value > MAX_SAFE_BIGINT) {
        return null
      }
      cursor = idxDec.nextOffset
      const countDec = decodeEliasGammaAt(bits, cursor, MAX_SAFE_ELIAS_ZEROS)
      if (
        countDec === null ||
        countDec.value > BigInt(MAX_AST_VISIT_NODES) ||
        countDec.value > maxNodes ||
        decodedArgsTotal + countDec.value > maxNodes
      ) {
        return null
      }
      cursor = countDec.nextOffset
      const argCountNum = Number(countDec.value)
      const remainingBits = BigInt(bits.length - cursor)
      if (countDec.value * actionBits > remainingBits) {
        return null
      }
      decodedArgsTotal += countDec.value
      const argActions: bigint[] = []
      for (let i = 0; i < argCountNum; i += 1) {
        const argDec = decodeNatFixedAt(actionBits, bits, cursor)
        if (argDec === null) {
          return null
        }
        argActions.push(argDec.value)
        cursor = argDec.nextOffset
      }
      const finished = reduceCompleted({
        kind: 'call',
        skillIndex: Number(idxDec.value),
        argActions,
      })
      if (finished !== null) {
        return { value: finished, nextOffset: cursor }
      }
      continue
    }

    // 110 (ifObs) or 111 (whileFuel): need 4th boolean bit
    if (cursor + 4 > bits.length) {
      return null
    }
    const obsBit = bits[cursor + 3]
    if (typeof obsBit !== 'boolean') {
      return null
    }
    cursor += 4

    if (!b2) {
      // 110: ifObs
      frames.push({ kind: 'ifObs_pending', wantObs: obsBit })
      continue
    }

    // 111: whileFuel
    const fuelDec = decodeEliasGammaAt(bits, cursor)
    if (fuelDec === null) {
      return null
    }
    cursor = fuelDec.nextOffset
    frames.push({ kind: 'whileFuel_wrap', guardObs: obsBit, fuel: fuelDec.value })
  }
}

/**
 * Iterative O(k) fail-closed prefix-free decoder for `HoSkillExpr`
 * (matching Lean `Link.decodeHoSkill` bit-for-bit).
 */
export function decodeHoSkillBits(
  bits: readonly boolean[],
  actionBits: bigint,
  maxNodes: bigint = DEFAULT_MAX_DECODE_NODES,
): BitDecodeResult<HoSkillExpr> | null {
  validateBitstreamInput(bits, 'bits')
  assertPositiveBigInt(actionBits, 'actionBits')
  assertPositiveBigInt(maxNodes, 'maxNodes')
  const decoded = decodeHoSkillAt(bits, 0, actionBits, maxNodes)
  if (decoded === null) {
    return null
  }
  return {
    value: decoded.value,
    rest: bits.slice(decoded.nextOffset),
  }
}

/**
 * Executable self-delimiting bitstream encoder for a `HoSkillExpr` library
 * (matching Lean `Link.encodeHoLibrary` bit-for-bit).
 */
export function encodeHoLibraryBits(
  library: readonly HoSkillExpr[],
  actionBits: bigint,
): boolean[] {
  if (!Array.isArray(library)) {
    throw new RangeError('library must be an array of HoSkillExpr')
  }
  assertPositiveBigInt(actionBits, 'actionBits')
  const out: boolean[] = []
  for (let i = 0; i < library.length; i += 1) {
    out.push(true)
    appendBits(out, encodeHoSkillBits(library[i]!, actionBits))
  }
  out.push(false)
  return out
}

/**
 * Iterative O(k) fail-closed self-delimiting bitstream decoder for a `HoSkillExpr` library
 * (matching Lean `Link.decodeHoLibrary` bit-for-bit).
 */
export function decodeHoLibraryBits(
  bits: readonly boolean[],
  actionBits: bigint,
  maxEntries: bigint = DEFAULT_MAX_LIBRARY_ENTRIES,
  maxNodesPerEntry: bigint = DEFAULT_MAX_DECODE_NODES,
): BitDecodeResult<readonly HoSkillExpr[]> | null {
  validateBitstreamInput(bits, 'bits')
  assertPositiveBigInt(actionBits, 'actionBits')
  assertPositiveBigInt(maxEntries, 'maxEntries')
  assertPositiveBigInt(maxNodesPerEntry, 'maxNodesPerEntry')

  const entries: HoSkillExpr[] = []
  let cursor = 0
  while (true) {
    if (cursor >= bits.length) {
      return null
    }
    const flag = bits[cursor]
    if (typeof flag !== 'boolean') {
      return null
    }
    cursor += 1
    if (!flag) {
      return { value: entries, rest: bits.slice(cursor) }
    }
    if (BigInt(entries.length) >= maxEntries) {
      return null
    }
    const entryDec = decodeHoSkillAt(bits, cursor, actionBits, maxNodesPerEntry)
    if (entryDec === null) {
      return null
    }
    entries.push(entryDec.value)
    cursor = entryDec.nextOffset
  }
}

/* ============================================================================
 * 4. Stack-Safe Live Executor (`executeHoSkill`)
 * ========================================================================== */

type ExecHoWorkItem =
  | {
      readonly kind: 'eval'
      readonly expr: HoSkillExpr
      readonly args: readonly bigint[]
      readonly callDepth: bigint
    }
  | {
      readonly kind: 'loop'
      readonly guardObs: boolean
      readonly remainingFuel: bigint
      readonly body: HoSkillExpr
      readonly args: readonly bigint[]
      readonly callDepth: bigint
    }
  | {
      readonly kind: 'loop_progress_check'
      readonly stepsBeforeBody: bigint
    }

/**
 * Total, iterative, stack-safe live executor for `HoSkillExpr` over any
 * `UniversalDiscreteProblem<S, bigint>`. Every `call(skillIndex, argActions)` binds FRESH
 * `argActions` (never leaking stale ambient `args`). Enforces `isActionSafe`, `isViable`,
 * `actionsFor`, `maxCallDepth`, `maxTotalSteps`, and `maxControlSteps`.
 */
export function executeHoSkill<S>(
  ctx: HoSkillExecutionContext<S>,
  expr: HoSkillExpr,
): HoSkillExecutionResult<S> {
  if (ctx === null || typeof ctx !== 'object') {
    throw new RangeError('ctx must be an object')
  }
  if (!Array.isArray(ctx.library)) {
    throw new RangeError('ctx.library must be an array')
  }
  if (!Array.isArray(ctx.args)) {
    throw new RangeError('ctx.args must be an array')
  }
  if (typeof ctx.observe !== 'function') {
    throw new RangeError('ctx.observe must be a function')
  }
  assertNonNegativeBigInt(ctx.maxCallDepth, 'ctx.maxCallDepth')
  assertNonNegativeBigInt(ctx.maxTotalSteps, 'ctx.maxTotalSteps')
  const maxControlSteps =
    ctx.maxControlSteps !== undefined
      ? ctx.maxControlSteps
      : (ctx.maxTotalSteps + 1n) * 64n
  assertNonNegativeBigInt(maxControlSteps, 'ctx.maxControlSteps')

  let state = ctx.problem.initialState
  const actionsExecuted: bigint[] = []
  let totalCost = 0n
  let controlStepsExecuted = 0n
  let maxCallDepthReached = 0n

  const makeResult = (status: HoSkillExecutionStatus): HoSkillExecutionResult<S> => ({
    status,
    reachedGoal: status === 'ok' && ctx.problem.isGoal(state),
    finalState: state,
    actionsExecuted,
    totalCost,
    controlStepsExecuted,
    maxCallDepthReached,
  })

  if (ctx.problem.isViable !== undefined && !ctx.problem.isViable(state)) {
    return makeResult('non_viable_state')
  }

  const stack: ExecHoWorkItem[] = [
    { kind: 'eval', expr, args: ctx.args, callDepth: 0n },
  ]

  const executeAtomicAction = (action: bigint): HoSkillExecutionStatus | null => {
    if (BigInt(actionsExecuted.length) >= ctx.maxTotalSteps) {
      return 'step_budget_exhausted'
    }
    if (ctx.isActionSafe !== undefined && !ctx.isActionSafe(state, action)) {
      return 'unsafe_action'
    }
    const legal = ctx.problem.actionsFor(state)
    let isAllowed = false
    for (let i = 0; i < legal.length; i += 1) {
      if (legal[i] === action) {
        isAllowed = true
        break
      }
    }
    if (!isAllowed) {
      return 'illegal_action'
    }
    const transition = ctx.problem.step(state, action)
    if (transition === undefined) {
      return 'illegal_action'
    }
    if (transition.cost < 0n) {
      return 'illegal_action'
    }
    if (ctx.problem.isViable !== undefined && !ctx.problem.isViable(transition.nextState)) {
      return 'non_viable_state'
    }
    state = transition.nextState
    actionsExecuted.push(action)
    totalCost += transition.cost
    return null
  }

  while (stack.length > 0) {
    if (controlStepsExecuted >= maxControlSteps) {
      return makeResult('control_budget_exhausted')
    }
    controlStepsExecuted += 1n
    const item = stack.pop()!

    if (item.kind === 'loop_progress_check') {
      if (BigInt(actionsExecuted.length) === item.stepsBeforeBody) {
        return makeResult('non_progressing_loop')
      }
      continue
    }

    if (item.kind === 'loop') {
      if (item.remainingFuel === 0n) {
        continue
      }
      const obsNow = ctx.observe(state)
      if (obsNow !== item.guardObs) {
        continue
      }
      stack.push({
        kind: 'loop',
        guardObs: item.guardObs,
        remainingFuel: item.remainingFuel - 1n,
        body: item.body,
        args: item.args,
        callDepth: item.callDepth,
      })
      stack.push({
        kind: 'loop_progress_check',
        stepsBeforeBody: BigInt(actionsExecuted.length),
      })
      stack.push({
        kind: 'eval',
        expr: item.body,
        args: item.args,
        callDepth: item.callDepth,
      })
      continue
    }

    const current = item.expr
    if (current === null || typeof current !== 'object') {
      return makeResult('invalid_expr')
    }

    switch (current.kind) {
      case 'atom': {
        if (typeof current.action !== 'bigint' || current.action < 0n) {
          return makeResult('invalid_expr')
        }
        const fail = executeAtomicAction(current.action)
        if (fail !== null) {
          return makeResult(fail)
        }
        break
      }
      case 'seq': {
        stack.push({
          kind: 'eval',
          expr: current.right,
          args: item.args,
          callDepth: item.callDepth,
        })
        stack.push({
          kind: 'eval',
          expr: current.left,
          args: item.args,
          callDepth: item.callDepth,
        })
        break
      }
      case 'param': {
        if (!isNonNegativeSafeInteger(current.slot)) {
          return makeResult('invalid_expr')
        }
        if (current.slot >= item.args.length) {
          return makeResult('oob_param')
        }
        const boundAction = item.args[current.slot]!
        if (typeof boundAction !== 'bigint' || boundAction < 0n) {
          return makeResult('invalid_expr')
        }
        const fail = executeAtomicAction(boundAction)
        if (fail !== null) {
          return makeResult(fail)
        }
        break
      }
      case 'ifObs': {
        if (typeof current.wantObs !== 'boolean') {
          return makeResult('invalid_expr')
        }
        const obsNow = ctx.observe(state)
        stack.push({
          kind: 'eval',
          expr: obsNow === current.wantObs ? current.thenBranch : current.elseBranch,
          args: item.args,
          callDepth: item.callDepth,
        })
        break
      }
      case 'whileFuel': {
        if (
          typeof current.guardObs !== 'boolean' ||
          typeof current.fuel !== 'bigint' ||
          current.fuel < 0n
        ) {
          return makeResult('invalid_expr')
        }
        stack.push({
          kind: 'loop',
          guardObs: current.guardObs,
          remainingFuel: current.fuel,
          body: current.body,
          args: item.args,
          callDepth: item.callDepth,
        })
        break
      }
      case 'call': {
        if (
          !isNonNegativeSafeInteger(current.skillIndex) ||
          !Array.isArray(current.argActions)
        ) {
          return makeResult('invalid_expr')
        }
        if (item.callDepth >= ctx.maxCallDepth) {
          return makeResult('call_depth_exhausted')
        }
        if (current.skillIndex >= ctx.library.length) {
          return makeResult('oob_call')
        }
        const nextDepth = item.callDepth + 1n
        if (nextDepth > maxCallDepthReached) {
          maxCallDepthReached = nextDepth
        }
        stack.push({
          kind: 'eval',
          expr: ctx.library[current.skillIndex]!,
          args: current.argActions,
          callDepth: nextDepth,
        })
        break
      }
      default:
        return makeResult('invalid_expr')
    }
  }

  return makeResult('ok')
}

/* ============================================================================
 * 5. Iterative Higher-Order Template Instantiation & Structural Anti-Unification
 * ========================================================================== */

type InstantiateFrame =
  | { readonly kind: 'visit'; readonly expr: HoSkillExpr }
  | { readonly kind: 'build_seq' }
  | { readonly kind: 'build_ifObs'; readonly wantObs: boolean }
  | { readonly kind: 'build_whileFuel'; readonly guardObs: boolean; readonly fuel: bigint }

/**
 * Iterative stack-safe structural template instantiation (matching Lean `Link.instantiateHoExpr`):
 * replaces every `param(slot)` with `atom(args[slot])` while preserving all control flow.
 * Returns `null` on out-of-bounds `param`.
 */
export function instantiateHoExpr(
  args: readonly bigint[],
  template: HoSkillExpr,
): HoSkillExpr | null {
  if (!Array.isArray(args)) {
    throw new RangeError('args must be an array of bigints')
  }
  for (let i = 0; i < args.length; i += 1) {
    assertNonNegativeBigInt(args[i]!, `args[${i}]`)
  }
  const work: InstantiateFrame[] = [{ kind: 'visit', expr: template }]
  const values: HoSkillExpr[] = []
  let visited = 0

  while (work.length > 0) {
    const frame = work.pop()!
    if (frame.kind === 'build_seq') {
      const right = values.pop()!
      const left = values.pop()!
      values.push({ kind: 'seq', left, right })
      continue
    }
    if (frame.kind === 'build_ifObs') {
      const elseBranch = values.pop()!
      const thenBranch = values.pop()!
      values.push({
        kind: 'ifObs',
        wantObs: frame.wantObs,
        thenBranch,
        elseBranch,
      })
      continue
    }
    if (frame.kind === 'build_whileFuel') {
      const body = values.pop()!
      values.push({
        kind: 'whileFuel',
        guardObs: frame.guardObs,
        fuel: frame.fuel,
        body,
      })
      continue
    }

    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `instantiateHoExpr exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    const cur = frame.expr
    validateHoExprNode(cur, 'instantiateHoExpr')
    switch (cur.kind) {
      case 'atom':
        values.push({ kind: 'atom', action: cur.action })
        break
      case 'param':
        if (cur.slot >= args.length) {
          return null
        }
        values.push({ kind: 'atom', action: args[cur.slot]! })
        break
      case 'seq':
        work.push({ kind: 'build_seq' })
        work.push({ kind: 'visit', expr: cur.right })
        work.push({ kind: 'visit', expr: cur.left })
        break
      case 'ifObs':
        work.push({ kind: 'build_ifObs', wantObs: cur.wantObs })
        work.push({ kind: 'visit', expr: cur.elseBranch })
        work.push({ kind: 'visit', expr: cur.thenBranch })
        break
      case 'whileFuel':
        work.push({ kind: 'build_whileFuel', guardObs: cur.guardObs, fuel: cur.fuel })
        work.push({ kind: 'visit', expr: cur.body })
        break
      case 'call':
        values.push({
          kind: 'call',
          skillIndex: cur.skillIndex,
          argActions: [...cur.argActions],
        })
        break
    }
  }

  return values.length === 1 ? values[0]! : null
}

type AntiUnifyFrame =
  | { readonly kind: 'visit'; readonly nodes: readonly HoSkillExpr[] }
  | { readonly kind: 'build_seq' }
  | { readonly kind: 'build_ifObs'; readonly wantObs: boolean }
  | { readonly kind: 'build_whileFuel'; readonly guardObs: boolean; readonly fuel: bigint }

/**
 * Iterative stack-safe multi-program higher-order structural anti-unification over `>= 2`
 * `HoSkillExpr` trees. Preserves matching `seq`, `ifObs`, `whileFuel`, and `call` structure
 * while abstracting differing `atom` columns into shared co-varying `param` slots.
 * Fails closed to `null` on fewer than 2 expressions, mismatched constructors, mismatched
 * `wantObs`/`guardObs`/`fuel`, mismatched `call` indices/arguments, or free `param` inputs.
 */
export function antiUnifyHoExprs(
  expressions: readonly HoSkillExpr[],
): HoAntiUnificationFamilyResult | null {
  if (!Array.isArray(expressions)) {
    throw new RangeError('expressions must be an array of HoSkillExpr')
  }
  const count = expressions.length
  if (count < 2) {
    return null
  }

  const slotKeyToIndex = new Map<string, number>()
  const slotColumns: bigint[][] = []
  const work: AntiUnifyFrame[] = [{ kind: 'visit', nodes: expressions }]
  const values: HoSkillExpr[] = []
  let visited = 0

  while (work.length > 0) {
    const frame = work.pop()!
    if (frame.kind === 'build_seq') {
      const right = values.pop()!
      const left = values.pop()!
      values.push({ kind: 'seq', left, right })
      continue
    }
    if (frame.kind === 'build_ifObs') {
      const elseBranch = values.pop()!
      const thenBranch = values.pop()!
      values.push({
        kind: 'ifObs',
        wantObs: frame.wantObs,
        thenBranch,
        elseBranch,
      })
      continue
    }
    if (frame.kind === 'build_whileFuel') {
      const body = values.pop()!
      values.push({
        kind: 'whileFuel',
        guardObs: frame.guardObs,
        fuel: frame.fuel,
        body,
      })
      continue
    }

    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `antiUnifyHoExprs exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    const nodes = frame.nodes
    for (let i = 0; i < count; i += 1) {
      validateHoExprNode(nodes[i]!, `antiUnifyHoExprs[${i}]`)
    }
    const first = nodes[0]!
    if (first.kind === 'param') {
      return null
    }
    for (let i = 1; i < count; i += 1) {
      if (nodes[i]!.kind !== first.kind) {
        return null
      }
    }

    switch (first.kind) {
      case 'atom': {
        let allSame = true
        const col: bigint[] = [first.action]
        for (let i = 1; i < count; i += 1) {
          const other = nodes[i]!
          if (other.kind !== 'atom') {
            return null
          }
          col.push(other.action)
          if (other.action !== first.action) {
            allSame = false
          }
        }
        if (allSame) {
          values.push({ kind: 'atom', action: first.action })
        } else {
          const key = col.map((v) => v.toString()).join(',')
          let slot = slotKeyToIndex.get(key)
          if (slot === undefined) {
            slot = slotColumns.length
            slotKeyToIndex.set(key, slot)
            slotColumns.push(col)
          }
          values.push({ kind: 'param', slot })
        }
        break
      }
      case 'seq': {
        const lefts: HoSkillExpr[] = []
        const rights: HoSkillExpr[] = []
        for (let i = 0; i < count; i += 1) {
          const n = nodes[i]!
          if (n.kind !== 'seq') {
            return null
          }
          lefts.push(n.left)
          rights.push(n.right)
        }
        work.push({ kind: 'build_seq' })
        work.push({ kind: 'visit', nodes: rights })
        work.push({ kind: 'visit', nodes: lefts })
        break
      }
      case 'ifObs': {
        const thens: HoSkillExpr[] = []
        const elses: HoSkillExpr[] = []
        for (let i = 0; i < count; i += 1) {
          const n = nodes[i]!
          if (n.kind !== 'ifObs' || n.wantObs !== first.wantObs) {
            return null
          }
          thens.push(n.thenBranch)
          elses.push(n.elseBranch)
        }
        work.push({ kind: 'build_ifObs', wantObs: first.wantObs })
        work.push({ kind: 'visit', nodes: elses })
        work.push({ kind: 'visit', nodes: thens })
        break
      }
      case 'whileFuel': {
        const bodies: HoSkillExpr[] = []
        for (let i = 0; i < count; i += 1) {
          const n = nodes[i]!
          if (n.kind !== 'whileFuel' || n.guardObs !== first.guardObs || n.fuel !== first.fuel) {
            return null
          }
          bodies.push(n.body)
        }
        work.push({ kind: 'build_whileFuel', guardObs: first.guardObs, fuel: first.fuel })
        work.push({ kind: 'visit', nodes: bodies })
        break
      }
      case 'call': {
        for (let i = 1; i < count; i += 1) {
          const n = nodes[i]!
          if (
            n.kind !== 'call' ||
            n.skillIndex !== first.skillIndex ||
            n.argActions.length !== first.argActions.length
          ) {
            return null
          }
          for (let j = 0; j < first.argActions.length; j += 1) {
            if (n.argActions[j] !== first.argActions[j]) {
              return null
            }
          }
        }
        values.push({
          kind: 'call',
          skillIndex: first.skillIndex,
          argActions: [...first.argActions],
        })
        break
      }
    }
  }

  if (values.length !== 1) {
    return null
  }
  const template = values[0]!
  const extractedArgsPerExpr: bigint[][] = []
  for (let i = 0; i < count; i += 1) {
    const row: bigint[] = []
    for (let s = 0; s < slotColumns.length; s += 1) {
      row.push(slotColumns[s]![i]!)
    }
    extractedArgsPerExpr.push(row)
  }

  let instantiationVerified = true
  for (let i = 0; i < count; i += 1) {
    const reconstructed = instantiateHoExpr(extractedArgsPerExpr[i]!, template)
    if (reconstructed === null || !hoSkillExprsEqual(reconstructed, expressions[i]!)) {
      instantiationVerified = false
      break
    }
  }

  return {
    template,
    parameterCount: slotColumns.length,
    extractedArgsPerExpr,
    instantiationVerified,
  }
}

/**
 * Pairwise higher-order AST anti-unifier matching Lean `Link.antiUnifyHoExpr` bit-for-bit.
 */
export function antiUnifyHoPair(
  left: HoSkillExpr,
  right: HoSkillExpr,
): HoAntiUnificationPairResult | null {
  const family = antiUnifyHoExprs([left, right])
  if (family === null) {
    return null
  }
  return {
    template: family.template,
    parameterCount: family.parameterCount,
    argsLeft: family.extractedArgsPerExpr[0]!,
    argsRight: family.extractedArgsPerExpr[1]!,
    instantiationVerified: family.instantiationVerified,
  }
}

/* ============================================================================
 * 6. Concrete Branching + Looping Family Witness & Encoded MDL Compression
 * ========================================================================== */

/**
 * Minimum injective fixed-width bit count for the `hoFamily` alphabet `0 .. m + 2`
 * (size `m + 3`, matching Lean `natBitWidth (m + 3)`).
 */
export function hoFamilyActionBits(familySize: bigint): bigint {
  assertPositiveBigInt(familySize, 'familySize')
  return exactBitWidth(familySize + 3n)
}

/**
 * Concrete branching + looping family world matching Lean `Link.hoFamilyWorld`:
 * - Start `0n` (loop mode): `0 -m-> 1 -(m+1)-> 2 -(m+1)-> 3 -target-> 4 -(m+2)-> 5`
 * - Start `6n` (fast mode): `6 -m-> 3 -target-> 4 -(m+2)-> 5`
 */
export function createHoFamilyWorld(
  familySize: bigint,
  target: bigint,
  startMode: 'loop' | 'fast',
): {
  readonly problem: UniversalDiscreteProblem<bigint, bigint>
  readonly observe: (state: bigint) => boolean
} {
  assertPositiveBigInt(familySize, 'familySize')
  assertNonNegativeBigInt(target, 'target')
  if (target >= familySize) {
    throw new RangeError(`target (${target.toString()}) must be < familySize (${familySize.toString()})`)
  }
  if (startMode !== 'loop' && startMode !== 'fast') {
    throw new RangeError(`startMode must be 'loop' or 'fast' (got ${String(startMode)})`)
  }
  const prepare = familySize
  const loopStep = familySize + 1n
  const finish = familySize + 2n
  const allActions: bigint[] = []
  for (let i = 0n; i < familySize + 3n; i += 1n) {
    allActions.push(i)
  }

  const problem: UniversalDiscreteProblem<bigint, bigint> = {
    initialState: startMode === 'loop' ? 0n : 6n,
    isGoal: (s: bigint) => s === 5n,
    encodeState: (s: bigint) => `ho:${s.toString()}`,
    actionsFor: (_s: bigint) => allActions,
    step: (s: bigint, a: bigint) => {
      if (s === 0n) {
        return a === prepare ? { nextState: 1n, cost: 1n } : undefined
      }
      if (s === 1n) {
        return a === loopStep ? { nextState: 2n, cost: 1n } : undefined
      }
      if (s === 2n) {
        return a === loopStep ? { nextState: 3n, cost: 1n } : undefined
      }
      if (s === 3n) {
        return a === target ? { nextState: 4n, cost: 1n } : undefined
      }
      if (s === 4n) {
        return a === finish ? { nextState: 5n, cost: 1n } : undefined
      }
      if (s === 6n) {
        return a === prepare ? { nextState: 3n, cost: 1n } : undefined
      }
      return undefined
    },
  }

  const observe = (s: bigint): boolean => s === 1n || s === 2n
  return { problem, observe }
}

/**
 * Concrete target-specific branching + looping program matching Lean `Link.hoFamilyProgram`.
 */
export function createHoFamilyProgram(familySize: bigint, target: bigint): HoSkillExpr {
  assertPositiveBigInt(familySize, 'familySize')
  assertNonNegativeBigInt(target, 'target')
  if (target >= familySize) {
    throw new RangeError(`target (${target.toString()}) must be < familySize (${familySize.toString()})`)
  }
  const prepare = familySize
  const loopStep = familySize + 1n
  const finish = familySize + 2n
  return {
    kind: 'seq',
    left: { kind: 'atom', action: prepare },
    right: {
      kind: 'ifObs',
      wantObs: true,
      thenBranch: {
        kind: 'seq',
        left: {
          kind: 'whileFuel',
          guardObs: true,
          fuel: 2n,
          body: { kind: 'atom', action: loopStep },
        },
        right: {
          kind: 'seq',
          left: { kind: 'atom', action: target },
          right: { kind: 'atom', action: finish },
        },
      },
      elseBranch: {
        kind: 'seq',
        left: { kind: 'atom', action: target },
        right: { kind: 'atom', action: finish },
      },
    },
  }
}

/**
 * Expected parameterized branching + looping template matching Lean `Link.hoFamilyTemplate`.
 */
export function createHoFamilyTemplate(familySize: bigint): HoSkillExpr {
  assertPositiveBigInt(familySize, 'familySize')
  const prepare = familySize
  const loopStep = familySize + 1n
  const finish = familySize + 2n
  return {
    kind: 'seq',
    left: { kind: 'atom', action: prepare },
    right: {
      kind: 'ifObs',
      wantObs: true,
      thenBranch: {
        kind: 'seq',
        left: {
          kind: 'whileFuel',
          guardObs: true,
          fuel: 2n,
          body: { kind: 'atom', action: loopStep },
        },
        right: {
          kind: 'seq',
          left: { kind: 'param', slot: 0 },
          right: { kind: 'atom', action: finish },
        },
      },
      elseBranch: {
        kind: 'seq',
        left: { kind: 'param', slot: 0 },
        right: { kind: 'atom', action: finish },
      },
    },
  }
}

/**
 * Compute live actual encoded bitstream MDL comparison for a `HoSkillExpr` template library
 * against storing `m` flat concrete `HoSkillExpr` programs, verifying live round-trip decoding.
 *
 * Conditioning note: summing the self-delimiting library bitstream plus `m` self-delimiting
 * invocation bitstreams against `m` self-delimiting flat concrete programs is prefix-free
 * conditioned on a fixed, known family size `m` supplied out-of-band (where any shared
 * `eliasGammaBits(m)` list-length header cancels identically on both sides).
 */
export function computeHoFamilyEncodedMdl(
  template: HoSkillExpr,
  flatPrograms: readonly HoSkillExpr[],
  invocationsArgs: readonly (readonly bigint[])[],
  actionBits: bigint,
): HoFamilyEncodedMdl {
  if (!Array.isArray(flatPrograms) || !Array.isArray(invocationsArgs)) {
    throw new RangeError('flatPrograms and invocationsArgs must be arrays')
  }
  if (flatPrograms.length !== invocationsArgs.length) {
    throw new RangeError('flatPrograms and invocationsArgs must have identical length')
  }
  assertPositiveBigInt(actionBits, 'actionBits')

  const libraryBitstream = encodeHoLibraryBits([template], actionBits)
  const libraryBits = BigInt(libraryBitstream.length)
  const callBitstreams: boolean[][] = []
  let invocationsBits = 0n
  let flatFamilyBits = 0n
  let flatProgramBits = 0n
  let codecRoundTripVerified = true

  const libDecoded = decodeHoLibraryBits(libraryBitstream, actionBits)
  if (
    libDecoded === null ||
    libDecoded.rest.length !== 0 ||
    libDecoded.value.length !== 1 ||
    !hoSkillExprsEqual(libDecoded.value[0]!, template)
  ) {
    codecRoundTripVerified = false
  }

  for (let i = 0; i < invocationsArgs.length; i += 1) {
    const callExpr: HoSkillExpr = {
      kind: 'call',
      skillIndex: 0,
      argActions: invocationsArgs[i]!,
    }
    const callBits = encodeHoSkillBits(callExpr, actionBits)
    callBitstreams.push(callBits)
    invocationsBits += BigInt(callBits.length)

    const callDecoded = decodeHoSkillBits(callBits, actionBits)
    if (
      callDecoded === null ||
      callDecoded.rest.length !== 0 ||
      !hoSkillExprsEqual(callDecoded.value, callExpr)
    ) {
      codecRoundTripVerified = false
    }

    const flatBitsArr = encodeHoSkillBits(flatPrograms[i]!, actionBits)
    const flatLen = BigInt(flatBitsArr.length)
    if (i === 0) {
      flatProgramBits = flatLen
    }
    flatFamilyBits += flatLen
  }

  const totalEncodedBits = libraryBits + invocationsBits
  return {
    familySize: BigInt(invocationsArgs.length),
    actionBits,
    libraryBitstream,
    callBitstreams,
    libraryBits,
    invocationsBits,
    totalEncodedBits,
    flatProgramBits,
    flatFamilyBits,
    bitsSaved: flatFamilyBits - totalEncodedBits,
    compressedStrictly: totalEncodedBits < flatFamilyBits,
    codecRoundTripVerified,
  }
}

/* ============================================================================
 * 7. Valley-Crossing Certified Equivalence (`Equate`, Open Problem 8)
 * ========================================================================== */

export const VALLEY_START_WORD: ValleyWord = ['a', 'b']
export const VALLEY_PEAK_WORD: ValleyWord = ['p', 'q']
export const VALLEY_SHORTCUT_WORD: ValleyWord = ['s']

export const VALLEY_RULE_PAIRS: readonly ValleyRewriteRule[] = [
  { lhs: ['a', 'b'], rhs: ['p', 'q'] },
  { lhs: ['p', 'q'], rhs: ['a', 'b'] },
  { lhs: ['p', 'q'], rhs: ['s'] },
  { lhs: ['s'], rhs: ['p', 'q'] },
  { lhs: ['a', 'b'], rhs: ['b', 'a'] },
  { lhs: ['b', 'a'], rhs: ['a', 'b'] },
]

function assertValidValleySymbol(sym: ValleySymbol, label: string): void {
  if (sym !== 'a' && sym !== 'b' && sym !== 'p' && sym !== 'q' && sym !== 's') {
    throw new RangeError(`${label} must be a valid ValleySymbol (got ${String(sym)})`)
  }
}

function assertValidValleyWord(word: ValleyWord, label: string): void {
  if (!Array.isArray(word)) {
    throw new RangeError(`${label} must be an array of ValleySymbol`)
  }
  for (let i = 0; i < word.length; i += 1) {
    assertValidValleySymbol(word[i]!, `${label}[${i}]`)
  }
}

/**
 * Primitive symbol execution cost matching Lean `Link.valleySymCost`:
 * `a=3, b=3, p=5, q=5, s=2`.
 */
export function valleySymbolCost(sym: ValleySymbol): bigint {
  assertValidValleySymbol(sym, 'sym')
  switch (sym) {
    case 'a':
      return 3n
    case 'b':
      return 3n
    case 'p':
      return 5n
    case 'q':
      return 5n
    case 's':
      return 2n
  }
}

/**
 * Additive execution cost of a `ValleyWord` (matching Lean `Link.valleyWordCost`).
 */
export function valleyWordCost(word: ValleyWord): bigint {
  assertValidValleyWord(word, 'word')
  let total = 0n
  for (let i = 0; i < word.length; i += 1) {
    total += valleySymbolCost(word[i]!)
  }
  return total
}

function valleySymbolDelta(sym: ValleySymbol): bigint {
  switch (sym) {
    case 'a':
      return 1n
    case 'b':
      return 1n
    case 'p':
      return 3n
    case 'q':
      return 5n
    case 's':
      return 2n
  }
}

/**
 * Execute `word` on the 6-state cyclic transition graph `valleyGraph` from state `startState`
 * (`0n <= startState < 6n`), matching Lean `execActions valleyGraph`.
 */
export function executeValleyWord(startState: bigint, word: ValleyWord): bigint {
  assertNonNegativeBigInt(startState, 'startState')
  if (startState >= VALLEY_RING_MODULUS) {
    throw new RangeError(`startState (${startState.toString()}) must be < 6`)
  }
  assertValidValleyWord(word, 'word')
  let state = startState
  for (let i = 0; i < word.length; i += 1) {
    state = (state + valleySymbolDelta(word[i]!)) % VALLEY_RING_MODULUS
  }
  return state
}

/**
 * Exact behavioral equivalence check across every state `0n .. 5n` of `valleyGraph`.
 */
export function valleyWordsSemanticallyEquivalent(left: ValleyWord, right: ValleyWord): boolean {
  assertValidValleyWord(left, 'left')
  assertValidValleyWord(right, 'right')
  for (let st = 0n; st < VALLEY_RING_MODULUS; st += 1n) {
    if (executeValleyWord(st, left) !== executeValleyWord(st, right)) {
      return false
    }
  }
  return true
}

export function valleyWordsEqual(left: ValleyWord, right: ValleyWord): boolean {
  assertValidValleyWord(left, 'left')
  assertValidValleyWord(right, 'right')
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

export function valleyWordKey(word: ValleyWord): string {
  assertValidValleyWord(word, 'word')
  return word.join('')
}

/**
 * Contextual 1-step rewrite neighbors of `word` under `VALLEY_RULE_PAIRS`
 * (matching Lean `Link.valleyNeighbors`).
 */
export function valleyNeighbors(word: ValleyWord): ValleyWord[] {
  assertValidValleyWord(word, 'word')
  const out: ValleyWord[] = []
  for (let r = 0; r < VALLEY_RULE_PAIRS.length; r += 1) {
    const rule = VALLEY_RULE_PAIRS[r]!
    const lhsLen = rule.lhs.length
    for (let pos = 0; pos + lhsLen <= word.length; pos += 1) {
      let matched = true
      for (let j = 0; j < lhsLen; j += 1) {
        if (word[pos + j] !== rule.lhs[j]) {
          matched = false
          break
        }
      }
      if (matched) {
        const nextWord: ValleySymbol[] = []
        for (let k = 0; k < pos; k += 1) {
          nextWord.push(word[k]!)
        }
        for (let k = 0; k < rule.rhs.length; k += 1) {
          nextWord.push(rule.rhs[k]!)
        }
        for (let k = pos + lhsLen; k < word.length; k += 1) {
          nextWord.push(word[k]!)
        }
        out.push(nextWord)
      }
    }
  }
  return out
}

function reconstructValleyPath(
  targetKey: string,
  parentMap: ReadonlyMap<string, string | null>,
  wordMap: ReadonlyMap<string, ValleyWord>,
): ValleyWord[] {
  const reversed: ValleyWord[] = []
  let cursor: string | null = targetKey
  let guard = 0
  while (cursor !== null) {
    guard += 1
    if (guard > MAX_AST_VISIT_NODES) {
      throw new RangeError('reconstructValleyPath exceeded safety cap')
    }
    const word = wordMap.get(cursor)
    if (word !== undefined) {
      reversed.push(word)
    }
    cursor = parentMap.get(cursor) ?? null
  }
  reversed.reverse()
  return reversed
}

/**
 * Greedy monotone-cost rewrite exploration (`valleyWordCost(next) <= valleyWordCost(cur)`):
 * proves constructively that starting at `VALLEY_START_WORD = ['a', 'b']` (cost `6n`),
 * any number of monotone rewrite rounds remains permanently trapped in `{['a', 'b'], ['b', 'a']}`
 * at cost `6n` and can never reach `VALLEY_SHORTCUT_WORD = ['s']` (cost `2n`).
 */
export function runGreedyMonotoneValleySearch(
  start: ValleyWord,
  rounds: bigint,
): ValleySearchResult {
  assertValidValleyWord(start, 'start')
  assertNonNegativeBigInt(rounds, 'rounds')
  if (rounds > BigInt(MAX_AST_VISIT_NODES)) {
    throw new RangeError(`rounds exceeds safety cap ${MAX_AST_VISIT_NODES}`)
  }

  const startKey = valleyWordKey(start)
  const startCost = valleyWordCost(start)
  const wordMap = new Map<string, ValleyWord>([[startKey, [...start]]])
  const parentMap = new Map<string, string | null>([[startKey, null]])
  let frontier: ValleyWord[] = [[...start]]
  let maxVisitedCost = startCost

  const roundsNum = Number(rounds)
  for (let r = 0; r < roundsNum; r += 1) {
    const nextFrontier: ValleyWord[] = []
    for (let i = 0; i < frontier.length; i += 1) {
      const cur = frontier[i]!
      const curKey = valleyWordKey(cur)
      const curCost = valleyWordCost(cur)
      const nbrs = valleyNeighbors(cur)
      for (let j = 0; j < nbrs.length; j += 1) {
        const nxt = nbrs[j]!
        const nxtCost = valleyWordCost(nxt)
        if (nxtCost <= curCost) {
          const nxtKey = valleyWordKey(nxt)
          if (!wordMap.has(nxtKey)) {
            if (wordMap.size >= MAX_AST_VISIT_NODES) {
              throw new RangeError(
                `runGreedyMonotoneValleySearch exceeded maximum visited word budget (${MAX_AST_VISIT_NODES})`,
              )
            }
            wordMap.set(nxtKey, nxt)
            parentMap.set(nxtKey, curKey)
            nextFrontier.push(nxt)
            if (nxtCost > maxVisitedCost) {
              maxVisitedCost = nxtCost
            }
          }
        }
      }
    }
    frontier = nextFrontier
    if (frontier.length === 0) {
      break
    }
  }

  let bestWord: ValleyWord = [...start]
  let bestCost = startCost
  let semanticsPreservedOnAllStates = true
  for (const candidate of wordMap.values()) {
    if (!valleyWordsSemanticallyEquivalent(start, candidate)) {
      semanticsPreservedOnAllStates = false
    }
    const cost = valleyWordCost(candidate)
    if (cost < bestCost) {
      bestCost = cost
      bestWord = candidate
    }
  }

  return {
    bestWord,
    bestCost,
    startCost,
    discoveredShortcut: valleyWordsEqual(bestWord, VALLEY_SHORTCUT_WORD),
    semanticsPreservedOnAllStates,
    visitedCount: BigInt(wordMap.size),
    maxVisitedCost,
    witnessPath: reconstructValleyPath(valleyWordKey(bestWord), parentMap, wordMap),
  }
}

/**
 * Bounded-peak certified E-graph saturation (`valleyWordCost(next) <= peakBound`) matching Lean
 * `Link.valleyPeakSearch`: expands reachable equivalence classes up to `peakBound` for `rounds`
 * rounds, certifies semantic equivalence on every state, and extracts the minimum-cost word.
 */
export function runBoundedPeakValleySearch(
  start: ValleyWord,
  peakBound: bigint,
  rounds: bigint,
): ValleySearchResult {
  assertValidValleyWord(start, 'start')
  assertNonNegativeBigInt(peakBound, 'peakBound')
  assertNonNegativeBigInt(rounds, 'rounds')
  if (rounds > BigInt(MAX_AST_VISIT_NODES)) {
    throw new RangeError(`rounds exceeds safety cap ${MAX_AST_VISIT_NODES}`)
  }

  const startKey = valleyWordKey(start)
  const startCost = valleyWordCost(start)
  const wordMap = new Map<string, ValleyWord>([[startKey, [...start]]])
  const parentMap = new Map<string, string | null>([[startKey, null]])
  let frontier: ValleyWord[] = startCost <= peakBound ? [[...start]] : []
  let maxVisitedCost = startCost

  const roundsNum = Number(rounds)
  for (let r = 0; r < roundsNum; r += 1) {
    if (frontier.length === 0) {
      break
    }
    const nextFrontier: ValleyWord[] = []
    for (let i = 0; i < frontier.length; i += 1) {
      const cur = frontier[i]!
      const curKey = valleyWordKey(cur)
      const nbrs = valleyNeighbors(cur)
      for (let j = 0; j < nbrs.length; j += 1) {
        const nxt = nbrs[j]!
        const nxtCost = valleyWordCost(nxt)
        if (nxtCost <= peakBound) {
          const nxtKey = valleyWordKey(nxt)
          if (!wordMap.has(nxtKey)) {
            if (wordMap.size >= MAX_AST_VISIT_NODES) {
              throw new RangeError(
                `runBoundedPeakValleySearch exceeded maximum visited word budget (${MAX_AST_VISIT_NODES})`,
              )
            }
            wordMap.set(nxtKey, nxt)
            parentMap.set(nxtKey, curKey)
            nextFrontier.push(nxt)
            if (nxtCost > maxVisitedCost) {
              maxVisitedCost = nxtCost
            }
          }
        }
      }
    }
    frontier = nextFrontier
    if (frontier.length === 0) {
      break
    }
  }

  let bestWord: ValleyWord = [...start]
  let bestCost = startCost
  let semanticsPreservedOnAllStates = true
  for (const candidate of wordMap.values()) {
    if (!valleyWordsSemanticallyEquivalent(start, candidate)) {
      semanticsPreservedOnAllStates = false
    }
    const cost = valleyWordCost(candidate)
    if (cost < bestCost) {
      bestCost = cost
      bestWord = candidate
    }
  }

  return {
    bestWord,
    bestCost,
    startCost,
    discoveredShortcut: valleyWordsEqual(bestWord, VALLEY_SHORTCUT_WORD),
    semanticsPreservedOnAllStates,
    visitedCount: BigInt(wordMap.size),
    maxVisitedCost,
    witnessPath: reconstructValleyPath(valleyWordKey(bestWord), parentMap, wordMap),
  }
}

/* ============================================================================
 * 8. Exact Integer Compute-Split Tradeoff (Open Problem 8)
 * ========================================================================== */

/**
 * Exact integer compute-split tradeoff between E-graph saturation (`cSat + n * cShort`) and
 * direct-only execution (`n * cRaw`), verifying the exact break-even iff
 * `cSat + n * cShort < n * cRaw <-> cSat < n * (cRaw - cShort)` for every `cShort < cRaw`.
 */
export function evaluateComputeSplitTradeoff(
  cSat: bigint,
  familySize: bigint,
  cRaw: bigint,
  cShort: bigint,
): ComputeSplitTradeoffResult {
  assertNonNegativeBigInt(cSat, 'cSat')
  assertNonNegativeBigInt(familySize, 'familySize')
  assertNonNegativeBigInt(cRaw, 'cRaw')
  assertNonNegativeBigInt(cShort, 'cShort')
  if (cShort >= cRaw) {
    throw new RangeError(
      `cShort (${cShort.toString()}) must be strictly less than cRaw (${cRaw.toString()})`,
    )
  }

  const perTaskSaving = cRaw - cShort
  const egraphTotalCost = cSat + familySize * cShort
  const directTotalCost = familySize * cRaw
  const saturationWins = egraphTotalCost < directTotalCost
  const directWins = directTotalCost < egraphTotalCost
  const breakEvenEquality = egraphTotalCost === directTotalCost
  const algebraicConditionHolds = cSat < familySize * perTaskSaving
  const minimalBreakEvenFamilySize = cSat / perTaskSaving + 1n

  return {
    cSat,
    familySize,
    cRaw,
    cShort,
    perTaskSaving,
    egraphTotalCost,
    directTotalCost,
    saturationWins,
    directWins,
    breakEvenEquality,
    algebraicConditionHolds,
    minimalBreakEvenFamilySize,
    recommendedBudgetEgraph: saturationWins ? cSat : 0n,
    recommendedBudgetDirect: saturationWins ? familySize * cShort : directTotalCost,
  }
}
