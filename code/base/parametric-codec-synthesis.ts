/**
 * Executable Prefix-Free Bit Codec, Call-Site Parameter Passing, and Structural Anti-Unification
 * (Link Theory — Theorem 29)
 *
 * Pure-discrete, 100% deterministic TypeScript companion to Lean Theorem 29
 * (`code/proof/Link/PrefixFreeCodecAndAntiUnification.lean`), implementing bit-for-bit:
 *
 * 1. Executable Self-Delimiting Prefix-Free Bit Codecs (`boolean[]`):
 *    - `encodeNatFixed` / `decodeNatFixed` (LSB-first unsigned fixed-width integers),
 *    - `encodeEliasGamma` / `decodeEliasGamma` (`k` leading `false` bits + `true` delimiter +
 *      `k`-bit LSB-first suffix encoding `(n + 1) - 2^k`, length `2 * floor(log2(n + 1)) + 1`),
 *    - `encodeParamSkillBits` / `decodeParamSkillBits` for `ParamSkillExpr` with exact Kraft sum 1:
 *      - `atom`: tag `00` + `actionBits`
 *      - `seq(left, right)`: tag `01` + `bits(left)` + `bits(right)`
 *      - `param(slot)`: tag `10` + `eliasGamma(slot)`
 *      - `call(skillIndex, argActions)`: tag `11` + `eliasGamma(skillIndex)` +
 *        `eliasGamma(argActions.length)` + `argActions.length * actionBits`
 *    - `encodeParamLibraryBits` / `decodeParamLibraryBits` (1-bit `true` continuation per entry +
 *      1-bit `false` stop terminator, length `|lib| + 1 + sum(bits(entry))`).
 * 2. True Call-Site Argument Passing Executor (`executeParamSkill`):
 *    - Explicit stack-safe execution over any `UniversalDiscreteProblem<S, bigint>`,
 *    - Every `.call(skillIndex, argActions)` binds FRESH `argActions` (never leaking stale ambient
 *      arguments), enabling multi-level nested hierarchical skill composition,
 *    - Enforces `isActionSafe`, `isViable`, `actionsFor` admissibility, `maxCallDepth`,
 *      `maxTotalSteps`, and `maxControlSteps`, failing closed on every invalid or OOB input.
 * 3. Constructive Plotkin Structural Anti-Unification (`antiUnifyActionTraces`):
 *    - Generalizes `>= 2` equal-length non-empty action traces with co-varying slot reuse,
 *    - Verifies exact template round-trip reconstruction (`evalParamTemplate`) on every input trace,
 *    - Computes live encoded bitstream MDL compression against flat `.atom`-tagged bitstreams and
 *      verifies live codec round-trip decoding.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external imports.
 */

import {
  computeFlatSequenceBits,
  eliasGammaBits,
  exactBitWidth,
} from './recursive-self-specialization'
import {
  type UniversalDiscreteProblem,
} from './universal-solver'

/* ============================================================================
 * 1. Types & Validation Helpers
 * ========================================================================== */

export type ParamSkillExpr =
  | { readonly kind: 'atom'; readonly action: bigint }
  | {
      readonly kind: 'seq'
      readonly left: ParamSkillExpr
      readonly right: ParamSkillExpr
    }
  | { readonly kind: 'param'; readonly slot: number }
  | {
      readonly kind: 'call'
      readonly skillIndex: number
      readonly argActions: readonly bigint[]
    }

export interface BitDecodeResult<T> {
  readonly value: T
  readonly rest: readonly boolean[]
}

export interface ParamSkillExecutionContext<S> {
  readonly problem: UniversalDiscreteProblem<S, bigint>
  readonly library: readonly ParamSkillExpr[]
  readonly args: readonly bigint[]
  readonly maxCallDepth: bigint
  readonly maxTotalSteps: bigint
  readonly maxControlSteps?: bigint
  readonly isActionSafe?: (state: S, action: bigint) => boolean
}

export type ParamSkillExecutionStatus =
  | 'ok'
  | 'oob_param'
  | 'oob_call'
  | 'call_depth_exhausted'
  | 'step_budget_exhausted'
  | 'control_budget_exhausted'
  | 'invalid_expr'
  | 'unsafe_action'
  | 'illegal_action'
  | 'non_viable_state'

export interface ParamSkillExecutionResult<S> {
  readonly status: ParamSkillExecutionStatus
  readonly reachedGoal: boolean
  readonly finalState: S
  readonly actionsExecuted: readonly bigint[]
  readonly totalCost: bigint
  readonly controlStepsExecuted: bigint
  readonly maxCallDepthReached: bigint
}

export interface AntiUnificationBitstreamMdl {
  readonly actionBits: bigint
  readonly libraryBitstream: readonly boolean[]
  readonly callBitstreams: readonly (readonly boolean[])[]
  readonly libraryBits: bigint
  readonly invocationsBits: bigint
  readonly totalEncodedBits: bigint
  readonly flatFamilyBits: bigint
  readonly bitsSaved: bigint
  readonly compressedStrictly: boolean
  readonly codecRoundTripVerified: boolean
}

export interface AntiUnificationSynthesisResult {
  readonly template: ParamSkillExpr
  readonly parameterCount: number
  readonly extractedArgsPerTrace: readonly (readonly bigint[])[]
  readonly roundTripVerified: boolean
  readonly bitstreamMdl?: AntiUnificationBitstreamMdl
}

const MAX_AST_VISIT_NODES = 100000
const DEFAULT_MAX_DECODE_NODES = 100000n
const DEFAULT_MAX_LIBRARY_ENTRIES = 10000n
const MAX_SAFE_BIGINT = BigInt(Number.MAX_SAFE_INTEGER)
const MAX_SAFE_ELIAS_ZEROS = 53n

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

function validateBitstreamInput(bits: readonly boolean[], label: string): void {
  if (!Array.isArray(bits)) {
    throw new RangeError(`${label} must be an array of booleans`)
  }
}

/* ============================================================================
 * 2. Executable Fixed-Width & Self-Delimiting Elias-Gamma Bitstream Codecs
 * ========================================================================== */

/**
 * Encode non-negative bigint `value < 2^width` in `width` bits (LSB-first) in linear O(width)
 * time using base-2 digit extraction (zero O(k^2) BigInt shift loops), matching Lean
 * `Link.encodeNatFixed` bit-for-bit.
 */
export function encodeNatFixed(width: bigint, value: bigint): boolean[] {
  assertNonNegativeBigInt(width, 'width')
  assertNonNegativeBigInt(value, 'value')
  if (width > BigInt(MAX_AST_VISIT_NODES)) {
    throw new RangeError(`width exceeds safety cap ${MAX_AST_VISIT_NODES} (got ${width.toString()})`)
  }
  const widthNum = Number(width)
  if (widthNum === 0) {
    if (value !== 0n) {
      throw new RangeError(`value (${value.toString()}) must be strictly less than 2^0 (1)`)
    }
    return []
  }

  const binary = value.toString(2)
  if (value > 0n && binary.length > widthNum) {
    throw new RangeError(
      `value (bit-length ${binary.length}) must be strictly less than 2^${widthNum}`,
    )
  }

  const out: boolean[] = []
  for (let i = binary.length - 1; i >= 0; i -= 1) {
    out.push(binary[i] === '1')
  }
  while (out.length < widthNum) {
    out.push(false)
  }
  return out
}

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
    return {
      value: 0n,
      nextOffset: offset,
    }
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

/**
 * Decode a `width`-bit LSB-first unsigned integer from the front of `bits`, returning
 * `{ value, rest }` or `null` if fewer than `width` bits remain.
 * Matches Lean `Link.decodeNatFixed` bit-for-bit.
 */
export function decodeNatFixed(
  width: bigint,
  bits: readonly boolean[],
): BitDecodeResult<bigint> | null {
  assertNonNegativeBigInt(width, 'width')
  validateBitstreamInput(bits, 'bits')
  const decoded = decodeNatFixedAt(width, bits, 0)
  if (decoded === null) {
    return null
  }
  return {
    value: decoded.value,
    rest: bits.slice(decoded.nextOffset),
  }
}

/**
 * Executable self-delimiting Elias-gamma encoder for non-negative bigint `n` in linear O(k)
 * time (rejects values whose bit-length exceeds `MAX_AST_VISIT_NODES` before allocation):
 * `k = floor(log2(n + 1))` leading `false` bits, one `true` delimiter, and
 * `k` fixed-width LSB-first bits for `(n + 1) - 2^k`.
 * Exact length equals `eliasGammaBits(n) = 2 * k + 1`.
 * Matches Lean `Link.encodeEliasGamma` bit-for-bit.
 */
export function encodeEliasGamma(value: bigint): boolean[] {
  assertNonNegativeBigInt(value, 'value')
  const shifted = value + 1n
  const binary = shifted.toString(2)
  const zeros = binary.length - 1
  if (zeros > MAX_AST_VISIT_NODES) {
    throw new RangeError(
      `encodeEliasGamma bit-width (${zeros}) exceeds safety cap ${MAX_AST_VISIT_NODES}`,
    )
  }

  const out: boolean[] = []
  for (let i = 0; i < zeros; i += 1) {
    out.push(false)
  }
  out.push(true)
  // LSB-first suffix bits of (value + 1) - 2^zeros correspond to binary[1..] in reverse
  for (let i = binary.length - 1; i >= 1; i -= 1) {
    out.push(binary[i] === '1')
  }
  return out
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
      const value = (1n << zeros) + remDecoded.value - 1n
      return {
        value,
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

/**
 * Executable self-delimiting Elias-gamma decoder returning `{ value, rest }` or `null`
 * on any truncated bitstream. Matches Lean `Link.decodeEliasGamma` bit-for-bit.
 */
export function decodeEliasGamma(bits: readonly boolean[]): BitDecodeResult<bigint> | null {
  validateBitstreamInput(bits, 'bits')
  const decoded = decodeEliasGammaAt(bits, 0)
  if (decoded === null) {
    return null
  }
  return {
    value: decoded.value,
    rest: bits.slice(decoded.nextOffset),
  }
}

/* ============================================================================
 * 3. Parameterized Skill & Library Exact Bit Lengths and Bitstream Codecs
 * ========================================================================== */

/**
 * Compute exact structural node count of `ParamSkillExpr` (matching Lean `paramExprSize`).
 */
export function computeParamExprSize(expr: ParamSkillExpr): bigint {
  let nodes = 0n
  const stack: ParamSkillExpr[] = [expr]
  while (stack.length > 0) {
    const current = stack.pop()!
    nodes += 1n
    if (nodes > BigInt(MAX_AST_VISIT_NODES)) {
      throw new RangeError(
        `computeParamExprSize exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    if (current === null || typeof current !== 'object') {
      throw new RangeError('computeParamExprSize encountered malformed non-object AST node')
    }
    if (current.kind === 'seq') {
      stack.push(current.right)
      stack.push(current.left)
    } else if (
      current.kind !== 'atom' &&
      current.kind !== 'param' &&
      current.kind !== 'call'
    ) {
      throw new RangeError(
        `computeParamExprSize encountered unsupported AST kind: ${String((current as { readonly kind?: unknown }).kind)}`,
      )
    }
  }
  return nodes
}

/**
 * Structural prefix-free bit-length formula for `ParamSkillExpr` matching Lean `Link.paramSkillBits`:
 * - `atom`: `2 + actionBits`
 * - `seq(l, r)`: `2 + bits(l) + bits(r)`
 * - `param(slot)`: `2 + eliasGammaBits(slot)`
 * - `call(idx, argActions)`: `2 + eliasGammaBits(idx) + eliasGammaBits(argActions.length) + argActions.length * actionBits`
 *
 * Note: This computes the exact structural length formula for any non-negative action codes
 * (matching Lean `paramSkillBits`), whereas `encodeParamSkillBits` additionally enforces
 * `action < 2^actionBits` for lossless fixed-width bitstream encoding.
 */
export function computeParamSkillBitLength(
  expr: ParamSkillExpr,
  actionBits: bigint,
): bigint {
  assertPositiveBigInt(actionBits, 'actionBits')

  let total = 0n
  let visited = 0
  const stack: ParamSkillExpr[] = [expr]
  while (stack.length > 0) {
    const current = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `computeParamSkillBitLength exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    if (current === null || typeof current !== 'object') {
      throw new RangeError('computeParamSkillBitLength encountered malformed non-object AST node')
    }
    switch (current.kind) {
      case 'atom':
        assertNonNegativeBigInt(current.action, 'atom.action')
        total += 2n + actionBits
        break
      case 'seq':
        total += 2n
        stack.push(current.right)
        stack.push(current.left)
        break
      case 'param':
        assertNonNegativeInteger(current.slot, 'param.slot')
        total += 2n + eliasGammaBits(BigInt(current.slot))
        break
      case 'call':
        assertNonNegativeInteger(current.skillIndex, 'call.skillIndex')
        if (!Array.isArray(current.argActions)) {
          throw new RangeError('call.argActions must be an array of bigints')
        }
        for (let i = 0; i < current.argActions.length; i += 1) {
          assertNonNegativeBigInt(current.argActions[i]!, `call.argActions[${i}]`)
        }
        total +=
          2n +
          eliasGammaBits(BigInt(current.skillIndex)) +
          eliasGammaBits(BigInt(current.argActions.length)) +
          BigInt(current.argActions.length) * actionBits
        break
      default:
        throw new RangeError(
          `computeParamSkillBitLength encountered unsupported AST kind: ${String((current as { readonly kind?: unknown }).kind)}`,
        )
    }
  }
  return total
}

/**
 * Exact prefix-free bit length of a parameterized skill library matching Lean `Link.paramLibBits`:
 * `BigInt(library.length) + 1n + sum(computeParamSkillBitLength(e, actionBits))`.
 */
export function computeParamLibraryBitLength(
  library: readonly ParamSkillExpr[],
  actionBits: bigint,
): bigint {
  if (!Array.isArray(library)) {
    throw new RangeError('library must be an array of ParamSkillExpr')
  }
  assertPositiveBigInt(actionBits, 'actionBits')
  let total = BigInt(library.length) + 1n
  for (let i = 0; i < library.length; i += 1) {
    total += computeParamSkillBitLength(library[i]!, actionBits)
  }
  return total
}

function appendBits(target: boolean[], chunk: readonly boolean[]): void {
  for (let i = 0; i < chunk.length; i += 1) {
    target.push(chunk[i]!)
  }
}

/**
 * Executable prefix-free bitstream encoder for `ParamSkillExpr` (stack-safe, O(N) output).
 * Matches Lean `Link.encodeParamSkill` bit-for-bit.
 */
export function encodeParamSkillBits(expr: ParamSkillExpr, actionBits: bigint): boolean[] {
  assertPositiveBigInt(actionBits, 'actionBits')

  const out: boolean[] = []
  let visited = 0
  const stack: ParamSkillExpr[] = [expr]
  while (stack.length > 0) {
    const current = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `encodeParamSkillBits exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    if (current === null || typeof current !== 'object') {
      throw new RangeError('encodeParamSkillBits encountered malformed non-object AST node')
    }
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
        assertNonNegativeInteger(current.slot, 'param.slot')
        out.push(true, false)
        appendBits(out, encodeEliasGamma(BigInt(current.slot)))
        break
      case 'call':
        assertNonNegativeInteger(current.skillIndex, 'call.skillIndex')
        if (!Array.isArray(current.argActions)) {
          throw new RangeError('call.argActions must be an array of bigints')
        }
        out.push(true, true)
        appendBits(out, encodeEliasGamma(BigInt(current.skillIndex)))
        appendBits(out, encodeEliasGamma(BigInt(current.argActions.length)))
        for (let i = 0; i < current.argActions.length; i += 1) {
          appendBits(out, encodeNatFixed(actionBits, current.argActions[i]!))
        }
        break
      default:
        throw new RangeError(
          `encodeParamSkillBits encountered unsupported AST kind: ${String((current as { readonly kind?: unknown }).kind)}`,
        )
    }
  }
  return out
}

function decodeParamSkillAt(
  bits: readonly boolean[],
  offset: number,
  actionBits: bigint,
  maxNodes: bigint,
): CursorDecodeResult<ParamSkillExpr> | null {
  type DecodeOp = 'read_expr' | 'combine_seq'
  const ops: DecodeOp[] = ['read_expr']
  const values: ParamSkillExpr[] = []
  let cursor = offset
  let nodesDecoded = 0n

  while (ops.length > 0) {
    const op = ops.pop()!
    if (op === 'combine_seq') {
      if (values.length < 2) {
        return null
      }
      const right = values.pop()!
      const left = values.pop()!
      values.push({ kind: 'seq', left, right })
      continue
    }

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
    cursor += 2

    if (!b0 && !b1) {
      // tag 00: atom
      const decodedAction = decodeNatFixedAt(actionBits, bits, cursor)
      if (decodedAction === null) {
        return null
      }
      cursor = decodedAction.nextOffset
      values.push({ kind: 'atom', action: decodedAction.value })
    } else if (!b0 && b1) {
      // tag 01: seq(left, right)
      ops.push('combine_seq', 'read_expr', 'read_expr')
    } else if (b0 && !b1) {
      // tag 10: param(slot)
      const decodedSlot = decodeEliasGammaAt(bits, cursor, MAX_SAFE_ELIAS_ZEROS)
      if (decodedSlot === null || decodedSlot.value > MAX_SAFE_BIGINT) {
        return null
      }
      cursor = decodedSlot.nextOffset
      values.push({ kind: 'param', slot: Number(decodedSlot.value) })
    } else {
      // tag 11: call(skillIndex, argActions)
      const decodedIndex = decodeEliasGammaAt(bits, cursor, MAX_SAFE_ELIAS_ZEROS)
      if (decodedIndex === null || decodedIndex.value > MAX_SAFE_BIGINT) {
        return null
      }
      cursor = decodedIndex.nextOffset

      const decodedCount = decodeEliasGammaAt(bits, cursor, MAX_SAFE_ELIAS_ZEROS)
      if (decodedCount === null || decodedCount.value > MAX_SAFE_BIGINT) {
        return null
      }
      cursor = decodedCount.nextOffset

      // O(1) anti-DoS guard: refuse forged argCount exceeding remaining bitstream length
      const remainingBits = BigInt(bits.length - cursor)
      if (decodedCount.value * actionBits > remainingBits) {
        return null
      }
      const argCount = Number(decodedCount.value)
      const argActions: bigint[] = []
      for (let i = 0; i < argCount; i += 1) {
        const decodedArg = decodeNatFixedAt(actionBits, bits, cursor)
        if (decodedArg === null) {
          return null
        }
        cursor = decodedArg.nextOffset
        argActions.push(decodedArg.value)
      }
      values.push({
        kind: 'call',
        skillIndex: Number(decodedIndex.value),
        argActions,
      })
    }
  }

  if (values.length !== 1) {
    return null
  }
  return {
    value: values[0]!,
    nextOffset: cursor,
  }
}

/**
 * Executable stack-safe prefix-free bitstream decoder for `ParamSkillExpr`.
 * Fails closed to `null` on truncated bitstreams, exhausted `maxNodes`, forged huge
 * Elias-gamma counts, or non-safe-integer indices.
 * Matches Lean `Link.decodeParamSkill` bit-for-bit.
 */
export function decodeParamSkillBits(
  bits: readonly boolean[],
  actionBits: bigint,
  maxNodes: bigint = DEFAULT_MAX_DECODE_NODES,
): BitDecodeResult<ParamSkillExpr> | null {
  validateBitstreamInput(bits, 'bits')
  assertPositiveBigInt(actionBits, 'actionBits')
  assertNonNegativeBigInt(maxNodes, 'maxNodes')

  const decoded = decodeParamSkillAt(bits, 0, actionBits, maxNodes)
  if (decoded === null) {
    return null
  }
  return {
    value: decoded.value,
    rest: bits.slice(decoded.nextOffset),
  }
}

/**
 * Executable self-delimiting bitstream encoder for a skill library:
 * `true` continuation bit before each entry, `false` terminator after the last entry.
 * Exact length equals `computeParamLibraryBitLength(library, actionBits)`.
 * Matches Lean `Link.encodeParamLibrary` bit-for-bit.
 */
export function encodeParamLibraryBits(
  library: readonly ParamSkillExpr[],
  actionBits: bigint,
): boolean[] {
  if (!Array.isArray(library)) {
    throw new RangeError('library must be an array of ParamSkillExpr')
  }
  assertPositiveBigInt(actionBits, 'actionBits')
  const out: boolean[] = []
  for (let i = 0; i < library.length; i += 1) {
    out.push(true)
    appendBits(out, encodeParamSkillBits(library[i]!, actionBits))
  }
  out.push(false)
  return out
}

/**
 * Executable self-delimiting bitstream decoder for a skill library.
 * Fails closed to `null` on empty/truncated streams or exceeded entry/node budgets.
 * Matches Lean `Link.decodeParamLibrary` bit-for-bit.
 */
export function decodeParamLibraryBits(
  bits: readonly boolean[],
  actionBits: bigint,
  maxEntries: bigint = DEFAULT_MAX_LIBRARY_ENTRIES,
  maxNodesPerEntry: bigint = DEFAULT_MAX_DECODE_NODES,
): BitDecodeResult<readonly ParamSkillExpr[]> | null {
  validateBitstreamInput(bits, 'bits')
  assertPositiveBigInt(actionBits, 'actionBits')
  assertNonNegativeBigInt(maxEntries, 'maxEntries')
  assertNonNegativeBigInt(maxNodesPerEntry, 'maxNodesPerEntry')

  const entries: ParamSkillExpr[] = []
  let cursor = 0
  let entriesRead = 0n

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
      return {
        value: entries,
        rest: bits.slice(cursor),
      }
    }
    entriesRead += 1n
    if (entriesRead > maxEntries) {
      return null
    }
    const decodedEntry = decodeParamSkillAt(bits, cursor, actionBits, maxNodesPerEntry)
    if (decodedEntry === null) {
      return null
    }
    entries.push(decodedEntry.value)
    cursor = decodedEntry.nextOffset
  }
}

/* ============================================================================
 * 4. True Call-Site Argument Passing Executor & Template Evaluation
 * ========================================================================== */

/**
 * Pure straight-line template evaluation matching Lean `Link.evalParamTemplate`:
 * expands `.atom`, `.seq`, and `.param` against `args`. Returns `null` on OOB `.param`
 * or any `.call` node.
 */
export function evalParamTemplate(
  template: ParamSkillExpr,
  args: readonly bigint[],
): readonly bigint[] | null {
  if (!Array.isArray(args)) {
    return null
  }
  const actions: bigint[] = []
  let visited = 0
  const stack: ParamSkillExpr[] = [template]
  while (stack.length > 0) {
    const current = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      return null
    }
    if (current === null || typeof current !== 'object') {
      return null
    }
    switch (current.kind) {
      case 'atom':
        if (typeof current.action !== 'bigint' || current.action < 0n) {
          return null
        }
        actions.push(current.action)
        break
      case 'seq':
        stack.push(current.right)
        stack.push(current.left)
        break
      case 'param': {
        if (!isNonNegativeSafeInteger(current.slot) || current.slot >= args.length) {
          return null
        }
        const boundAction = args[current.slot]
        if (typeof boundAction !== 'bigint' || boundAction < 0n) {
          return null
        }
        actions.push(boundAction)
        break
      }
      case 'call':
        return null
      default:
        return null
    }
  }
  return actions
}

function isActionAdmissibleBigInt(
  action: bigint,
  admissible: readonly bigint[],
): boolean {
  for (let i = 0; i < admissible.length; i += 1) {
    if (admissible[i] === action) {
      return true
    }
  }
  return false
}

/**
 * Stack-safe, fail-closed live executor for `ParamSkillExpr` with TRUE call-site
 * argument binding: every `.call(skillIndex, argActions)` pushes a fresh argument frame
 * `argActions` (replacing ambient `args`) and increments `callDepth`.
 *
 * Matches Lean `Link.execParamSkill` semantics while additionally enforcing
 * `isActionSafe`, `problem.isViable`, `maxCallDepth`, `maxTotalSteps`, and `maxControlSteps`.
 */
export function executeParamSkill<S>(
  context: ParamSkillExecutionContext<S>,
  expr: ParamSkillExpr,
): ParamSkillExecutionResult<S> {
  if (context === null || typeof context !== 'object') {
    throw new RangeError('context must be an object')
  }
  if (context.problem === null || typeof context.problem !== 'object') {
    throw new RangeError('context.problem must be an object')
  }
  if (!Array.isArray(context.library)) {
    throw new RangeError('context.library must be an array')
  }
  if (!Array.isArray(context.args)) {
    throw new RangeError('context.args must be an array')
  }
  assertNonNegativeBigInt(context.maxCallDepth, 'maxCallDepth')
  assertNonNegativeBigInt(context.maxTotalSteps, 'maxTotalSteps')
  const maxControlSteps =
    context.maxControlSteps !== undefined
      ? context.maxControlSteps
      : (context.maxTotalSteps + 1n) * 64n + 256n
  assertNonNegativeBigInt(maxControlSteps, 'maxControlSteps')

  const { problem, library, isActionSafe } = context
  const isViable = problem.isViable ?? (() => true)

  let currentState = problem.initialState
  const actionsExecuted: bigint[] = []
  let totalCost = 0n
  let controlStepsExecuted = 0n
  let maxCallDepthReached = 0n

  if (!isViable(currentState)) {
    return {
      status: 'non_viable_state',
      reachedGoal: false,
      finalState: currentState,
      actionsExecuted,
      totalCost,
      controlStepsExecuted,
      maxCallDepthReached,
    }
  }

  interface EvalFrame {
    readonly expr: ParamSkillExpr
    readonly args: readonly bigint[]
    readonly callDepth: bigint
  }

  const stack: EvalFrame[] = [
    {
      expr,
      args: context.args,
      callDepth: 0n,
    },
  ]

  const executeSingleAction = (action: bigint): ParamSkillExecutionStatus | null => {
    if (typeof action !== 'bigint' || action < 0n) {
      return 'invalid_expr'
    }
    if (BigInt(actionsExecuted.length) >= context.maxTotalSteps) {
      return 'step_budget_exhausted'
    }
    if (isActionSafe !== undefined && !isActionSafe(currentState, action)) {
      return 'unsafe_action'
    }
    const admissible = problem.actionsFor(currentState)
    if (!isActionAdmissibleBigInt(action, admissible)) {
      return 'illegal_action'
    }
    const transition = problem.step(currentState, action)
    if (transition === undefined || transition.cost < 0n) {
      return 'illegal_action'
    }
    if (!isViable(transition.nextState)) {
      return 'non_viable_state'
    }
    currentState = transition.nextState
    actionsExecuted.push(action)
    totalCost += transition.cost
    return null
  }

  while (stack.length > 0) {
    if (controlStepsExecuted >= maxControlSteps) {
      return {
        status: 'control_budget_exhausted',
        reachedGoal: false,
        finalState: currentState,
        actionsExecuted,
        totalCost,
        controlStepsExecuted,
        maxCallDepthReached,
      }
    }
    controlStepsExecuted += 1n

    const frame = stack.pop()!
    const node = frame.expr
    if (node === null || typeof node !== 'object') {
      return {
        status: 'invalid_expr',
        reachedGoal: false,
        finalState: currentState,
        actionsExecuted,
        totalCost,
        controlStepsExecuted,
        maxCallDepthReached,
      }
    }

    switch (node.kind) {
      case 'atom': {
        const failure = executeSingleAction(node.action)
        if (failure !== null) {
          return {
            status: failure,
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        break
      }
      case 'seq': {
        stack.push({
          expr: node.right,
          args: frame.args,
          callDepth: frame.callDepth,
        })
        stack.push({
          expr: node.left,
          args: frame.args,
          callDepth: frame.callDepth,
        })
        break
      }
      case 'param': {
        if (!isNonNegativeSafeInteger(node.slot)) {
          return {
            status: 'invalid_expr',
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        if (node.slot >= frame.args.length) {
          return {
            status: 'oob_param',
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        const failure = executeSingleAction(frame.args[node.slot]!)
        if (failure !== null) {
          return {
            status: failure,
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        break
      }
      case 'call': {
        if (!isNonNegativeSafeInteger(node.skillIndex) || !Array.isArray(node.argActions)) {
          return {
            status: 'invalid_expr',
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        for (let i = 0; i < node.argActions.length; i += 1) {
          if (typeof node.argActions[i] !== 'bigint' || node.argActions[i]! < 0n) {
            return {
              status: 'invalid_expr',
              reachedGoal: false,
              finalState: currentState,
              actionsExecuted,
              totalCost,
              controlStepsExecuted,
              maxCallDepthReached,
            }
          }
        }
        if (frame.callDepth >= context.maxCallDepth) {
          return {
            status: 'call_depth_exhausted',
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        if (node.skillIndex >= library.length) {
          return {
            status: 'oob_call',
            reachedGoal: false,
            finalState: currentState,
            actionsExecuted,
            totalCost,
            controlStepsExecuted,
            maxCallDepthReached,
          }
        }
        const nextDepth = frame.callDepth + 1n
        if (nextDepth > maxCallDepthReached) {
          maxCallDepthReached = nextDepth
        }
        // Fresh call-site argument frame binding: node.argActions replaces frame.args!
        stack.push({
          expr: library[node.skillIndex]!,
          args: node.argActions,
          callDepth: nextDepth,
        })
        break
      }
      default:
        return {
          status: 'invalid_expr',
          reachedGoal: false,
          finalState: currentState,
          actionsExecuted,
          totalCost,
          controlStepsExecuted,
          maxCallDepthReached,
        }
    }
  }

  return {
    status: 'ok',
    reachedGoal: problem.isGoal(currentState),
    finalState: currentState,
    actionsExecuted,
    totalCost,
    controlStepsExecuted,
    maxCallDepthReached,
  }
}

/* ============================================================================
 * 5. Constructive Plotkin Structural Anti-Unification & Live Bitstream MDL
 * ========================================================================== */

function buildRightNestedSeq(nodes: readonly ParamSkillExpr[]): ParamSkillExpr {
  let acc = nodes[nodes.length - 1]!
  for (let i = nodes.length - 2; i >= 0; i -= 1) {
    acc = {
      kind: 'seq',
      left: nodes[i]!,
      right: acc,
    }
  }
  return acc
}

function bigIntArraysEqual(left: readonly bigint[], right: readonly bigint[]): boolean {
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

/**
 * Compute live encoded bitstream MDL metrics and round-trip codec verification for a
 * library containing `[template]` plus per-task `.call(0, args)` invocations against
 * flat `.atom`-tagged sequences of length `flatTaskActionCounts[i]`.
 */
export function computeEncodedFamilyMdl(
  template: ParamSkillExpr,
  invocationsArgs: readonly (readonly bigint[])[],
  flatTaskActionCounts: readonly bigint[],
  actionBits: bigint,
): AntiUnificationBitstreamMdl {
  assertPositiveBigInt(actionBits, 'actionBits')
  if (!Array.isArray(invocationsArgs)) {
    throw new RangeError('invocationsArgs must be an array')
  }
  if (!Array.isArray(flatTaskActionCounts)) {
    throw new RangeError('flatTaskActionCounts must be an array')
  }
  if (invocationsArgs.length !== flatTaskActionCounts.length) {
    throw new RangeError(
      `invocationsArgs.length (${invocationsArgs.length}) must equal flatTaskActionCounts.length (${flatTaskActionCounts.length})`,
    )
  }
  for (let i = 0; i < invocationsArgs.length; i += 1) {
    if (!Array.isArray(invocationsArgs[i])) {
      throw new RangeError(`invocationsArgs[${i}] must be an array`)
    }
  }

  const libraryBitstream = encodeParamLibraryBits([template], actionBits)
  const decodedLib = decodeParamLibraryBits(libraryBitstream, actionBits)
  let codecRoundTripVerified =
    decodedLib !== null &&
    decodedLib.rest.length === 0 &&
    decodedLib.value.length === 1 &&
    paramSkillExprsEqual(decodedLib.value[0]!, template)

  const callBitstreams: boolean[][] = []
  let invocationsBits = 0n
  let flatFamilyBits = 0n

  for (let i = 0; i < invocationsArgs.length; i += 1) {
    const callExpr: ParamSkillExpr = {
      kind: 'call',
      skillIndex: 0,
      argActions: invocationsArgs[i]!,
    }
    const callBits = encodeParamSkillBits(callExpr, actionBits)
    const decodedCall = decodeParamSkillBits(callBits, actionBits)
    if (
      decodedCall === null ||
      decodedCall.rest.length !== 0 ||
      !paramSkillExprsEqual(decodedCall.value, callExpr)
    ) {
      codecRoundTripVerified = false
    }
    callBitstreams.push(callBits)
    invocationsBits += BigInt(callBits.length)
    flatFamilyBits += computeFlatSequenceBits(flatTaskActionCounts[i]!, actionBits)
  }

  const libraryBits = BigInt(libraryBitstream.length)
  const totalEncodedBits = libraryBits + invocationsBits
  const bitsSaved = flatFamilyBits - totalEncodedBits

  return {
    actionBits,
    libraryBitstream,
    callBitstreams,
    libraryBits,
    invocationsBits,
    totalEncodedBits,
    flatFamilyBits,
    bitsSaved,
    compressedStrictly: totalEncodedBits < flatFamilyBits,
    codecRoundTripVerified,
  }
}

/**
 * Exact structural equality over two `ParamSkillExpr` trees (stack-safe).
 */
export function paramSkillExprsEqual(left: ParamSkillExpr, right: ParamSkillExpr): boolean {
  const stack: Array<readonly [ParamSkillExpr, ParamSkillExpr]> = [[left, right]]
  let visited = 0
  while (stack.length > 0) {
    const [a, b] = stack.pop()!
    visited += 1
    if (visited > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `paramSkillExprsEqual exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    if (a === null || typeof a !== 'object' || b === null || typeof b !== 'object') {
      return false
    }
    if (a.kind !== b.kind) {
      return false
    }
    switch (a.kind) {
      case 'atom': {
        const bAtom = b as { readonly action: unknown }
        if (
          typeof a.action !== 'bigint' ||
          a.action < 0n ||
          typeof bAtom.action !== 'bigint' ||
          bAtom.action < 0n ||
          a.action !== bAtom.action
        ) {
          return false
        }
        break
      }
      case 'seq': {
        const bSeq = b as { readonly left: ParamSkillExpr; readonly right: ParamSkillExpr }
        stack.push([a.right, bSeq.right])
        stack.push([a.left, bSeq.left])
        break
      }
      case 'param': {
        const bParam = b as { readonly slot: unknown }
        if (
          typeof a.slot !== 'number' ||
          !isNonNegativeSafeInteger(a.slot) ||
          typeof bParam.slot !== 'number' ||
          !isNonNegativeSafeInteger(bParam.slot) ||
          a.slot !== bParam.slot
        ) {
          return false
        }
        break
      }
      case 'call': {
        const bCall = b as {
          readonly skillIndex: unknown
          readonly argActions: unknown
        }
        if (
          typeof a.skillIndex !== 'number' ||
          !isNonNegativeSafeInteger(a.skillIndex) ||
          typeof bCall.skillIndex !== 'number' ||
          !isNonNegativeSafeInteger(bCall.skillIndex) ||
          !Array.isArray(a.argActions) ||
          !Array.isArray(bCall.argActions) ||
          a.skillIndex !== bCall.skillIndex ||
          a.argActions.length !== bCall.argActions.length
        ) {
          return false
        }
        for (let i = 0; i < a.argActions.length; i += 1) {
          const leftArg = a.argActions[i]
          const rightArg = bCall.argActions[i]
          if (
            typeof leftArg !== 'bigint' ||
            leftArg < 0n ||
            typeof rightArg !== 'bigint' ||
            rightArg < 0n ||
            leftArg !== rightArg
          ) {
            return false
          }
        }
        break
      }
      default:
        return false
    }
  }
  return true
}

/**
 * Constructive Plotkin structural anti-unification over `>= 2` equal-length non-empty
 * action traces with co-varying parameter slot reuse.
 *
 * Fails closed to `null` whenever:
 * - fewer than 2 traces are provided,
 * - any trace is non-array or empty,
 * - `2 * traceLength - 1 > MAX_AST_VISIT_NODES` (protects downstream AST budget),
 * - traces have unequal lengths, or
 * - any action code is negative / non-bigint.
 *
 * Matches Lean `Link.antiUnifyPair` identically on 2-trace inputs, and generalizes cleanly
 * to arbitrary `k >= 2` traces while verifying exact round-trip reconstruction and optional
 * live encoded bitstream MDL compression when `actionBits` is supplied.
 */
export function antiUnifyActionTraces(
  traces: readonly (readonly bigint[])[],
  actionBits?: bigint,
): AntiUnificationSynthesisResult | null {
  if (
    !Array.isArray(traces) ||
    traces.length < 2 ||
    !Array.isArray(traces[0]) ||
    traces[0].length === 0
  ) {
    return null
  }
  const traceLength = traces[0].length
  if (2 * traceLength - 1 > MAX_AST_VISIT_NODES) {
    return null
  }
  for (let t = 0; t < traces.length; t += 1) {
    const tr = traces[t]
    if (!Array.isArray(tr) || tr.length !== traceLength) {
      return null
    }
    for (let pos = 0; pos < traceLength; pos += 1) {
      if (typeof tr[pos] !== 'bigint' || tr[pos]! < 0n) {
        return null
      }
    }
  }

  const slotTable = new Map<string, number>()
  const extractedArgsPerTrace: bigint[][] = traces.map(() => [])
  const nodes: ParamSkillExpr[] = []

  for (let pos = 0; pos < traceLength; pos += 1) {
    const firstAction = traces[0]![pos]!
    let allEqual = true
    for (let t = 1; t < traces.length; t += 1) {
      if (traces[t]![pos]! !== firstAction) {
        allEqual = false
        break
      }
    }

    if (allEqual) {
      nodes.push({ kind: 'atom', action: firstAction })
    } else {
      const tupleParts: string[] = []
      for (let t = 0; t < traces.length; t += 1) {
        tupleParts.push(traces[t]![pos]!.toString())
      }
      const tupleKey = tupleParts.join(',')
      const existingSlot = slotTable.get(tupleKey)
      if (existingSlot !== undefined) {
        nodes.push({ kind: 'param', slot: existingSlot })
      } else {
        const newSlot = slotTable.size
        slotTable.set(tupleKey, newSlot)
        for (let t = 0; t < traces.length; t += 1) {
          extractedArgsPerTrace[t]!.push(traces[t]![pos]!)
        }
        nodes.push({ kind: 'param', slot: newSlot })
      }
    }
  }

  const template = buildRightNestedSeq(nodes)

  // Verify exact round-trip reproduction of every input trace
  let roundTripVerified = true
  for (let t = 0; t < traces.length; t += 1) {
    const reconstructed = evalParamTemplate(template, extractedArgsPerTrace[t]!)
    if (reconstructed === null || !bigIntArraysEqual(reconstructed, traces[t]!)) {
      roundTripVerified = false
      break
    }
  }

  const bitstreamMdl =
    actionBits !== undefined
      ? computeEncodedFamilyMdl(
          template,
          extractedArgsPerTrace,
          traces.map(() => BigInt(traceLength)),
          actionBits,
        )
      : undefined

  return {
    template,
    parameterCount: slotTable.size,
    extractedArgsPerTrace,
    roundTripVerified,
    bitstreamMdl,
  }
}

/* ============================================================================
 * 6. Concrete Lean Theorem 29 Witness Builders
 * ========================================================================== */

export const DUAL_SETUP_ACTION: bigint = 0n
export const DUAL_ARG_A: bigint = 1n
export const DUAL_ARG_B: bigint = 2n
export const DUAL_TEARDOWN_ACTION: bigint = 3n

export const DUAL_STAGE_INNER_SKILL: ParamSkillExpr = {
  kind: 'seq',
  left: { kind: 'atom', action: DUAL_SETUP_ACTION },
  right: {
    kind: 'seq',
    left: { kind: 'param', slot: 0 },
    right: { kind: 'atom', action: DUAL_TEARDOWN_ACTION },
  },
}

export const DUAL_STAGE_OUTER_SKILL: ParamSkillExpr = {
  kind: 'seq',
  left: { kind: 'call', skillIndex: 0, argActions: [DUAL_ARG_A] },
  right: { kind: 'call', skillIndex: 0, argActions: [DUAL_ARG_B] },
}

export const DUAL_STAGE_LIBRARY: readonly ParamSkillExpr[] = [
  DUAL_STAGE_INNER_SKILL,
  DUAL_STAGE_OUTER_SKILL,
]

export const DUAL_STAGE_EXPECTED_TRACE: readonly bigint[] = [
  DUAL_SETUP_ACTION,
  DUAL_ARG_A,
  DUAL_TEARDOWN_ACTION,
  DUAL_SETUP_ACTION,
  DUAL_ARG_B,
  DUAL_TEARDOWN_ACTION,
]

/**
 * Concrete 6-step dual-stage witness matching Lean `Link.dualStageWorld`.
 */
export function createDualStageNestedWorld(): UniversalDiscreteProblem<number, bigint> {
  const allActions: readonly bigint[] = [
    DUAL_SETUP_ACTION,
    DUAL_ARG_A,
    DUAL_ARG_B,
    DUAL_TEARDOWN_ACTION,
  ]
  return {
    initialState: 0,
    encodeState: (state) => `dual:${state}`,
    encodeAction: (action) => action.toString(),
    actionsFor: (state) => (state >= 0 && state < 6 ? allActions : []),
    step: (state, action) => {
      if (state === 0 && action === DUAL_SETUP_ACTION) {
        return { nextState: 1, cost: 1n }
      }
      if (state === 1 && action === DUAL_ARG_A) {
        return { nextState: 2, cost: 1n }
      }
      if (state === 2 && action === DUAL_TEARDOWN_ACTION) {
        return { nextState: 3, cost: 1n }
      }
      if (state === 3 && action === DUAL_SETUP_ACTION) {
        return { nextState: 4, cost: 1n }
      }
      if (state === 4 && action === DUAL_ARG_B) {
        return { nextState: 5, cost: 1n }
      }
      if (state === 5 && action === DUAL_TEARDOWN_ACTION) {
        return { nextState: 6, cost: 1n }
      }
      return undefined
    },
    isViable: (state) => state >= 0 && state <= 6,
    isGoal: (state) => state === 6,
  }
}

/**
 * Concrete 5-step Nat-coded target task problem matching Lean `Link.targetTaskWorldNat m target`.
 */
export function createTargetTaskNatWorld(
  familySize: number,
  targetIndex: number,
): UniversalDiscreteProblem<number, bigint> {
  assertNonNegativeInteger(familySize, 'familySize')
  assertNonNegativeInteger(targetIndex, 'targetIndex')
  if (familySize < 1) {
    throw new RangeError(`familySize must be >= 1 (got ${familySize})`)
  }
  if (targetIndex >= familySize) {
    throw new RangeError(`targetIndex (${targetIndex}) must be < familySize (${familySize})`)
  }

  const setupAct = BigInt(familySize)
  const teardownAct = BigInt(familySize + 1)
  const targetAct = BigInt(targetIndex)
  const alphabet: bigint[] = []
  for (let i = 0; i < familySize + 2; i += 1) {
    alphabet.push(BigInt(i))
  }

  return {
    initialState: 0,
    encodeState: (state) => `target_nat:${familySize}:${targetIndex}:${state}`,
    encodeAction: (action) => action.toString(),
    actionsFor: (state) => (state >= 0 && state < 5 ? alphabet : []),
    step: (state, action) => {
      if (state === 0 && action === setupAct) {
        return { nextState: 1, cost: 1n }
      }
      if (state === 1 && action === setupAct) {
        return { nextState: 2, cost: 1n }
      }
      if (state === 2 && action === targetAct) {
        return { nextState: 3, cost: 1n }
      }
      if (state === 3 && action === teardownAct) {
        return { nextState: 4, cost: 1n }
      }
      if (state === 4 && action === teardownAct) {
        return { nextState: 5, cost: 1n }
      }
      return undefined
    },
    isViable: (state) => state >= 0 && state <= 5,
    isGoal: (state) => state === 5,
  }
}

/**
 * Exact 5-step Nat-coded plan matching Lean `Link.targetPlanNat m target`.
 */
export function createTargetPlanNat(familySize: number, targetIndex: number): readonly bigint[] {
  assertNonNegativeInteger(familySize, 'familySize')
  assertNonNegativeInteger(targetIndex, 'targetIndex')
  if (targetIndex >= familySize) {
    throw new RangeError(`targetIndex (${targetIndex}) must be < familySize (${familySize})`)
  }
  const setupAct = BigInt(familySize)
  const teardownAct = BigInt(familySize + 1)
  const targetAct = BigInt(targetIndex)
  return [setupAct, setupAct, targetAct, teardownAct, teardownAct]
}

/**
 * Minimum injective fixed action bit-width for `familySize + 2` actions (`natBitWidth(m + 2)`).
 */
export function targetFamilyActionBits(familySize: number): bigint {
  assertNonNegativeInteger(familySize, 'familySize')
  return exactBitWidth(BigInt(familySize + 2))
}
