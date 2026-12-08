/**
 * Link Deterministic Pure-Data Bytecode VM & Semantics-Preserving Reflective Self-Rewriting Tower.
 *
 * Implements a zero-closure, pure-data register + linear-memory bytecode virtual machine
 * designed for 1-to-1 Rust/WASM compilation in which the search algorithm itself lives as
 * inspectable immutable bytecode (`VmProgram`) that can be:
 *   1. Validated fail-closed (`validateVmProgram`) and metered exactly under `(B_instr, B_mem, B_call, B_dl)`
 *      via `executeVmProgram` and prefix-free `vmProgramDescriptionBits`.
 *   2. Executed directly as genuine self-hosted graph-search solvers written inside `VmProgram`
 *      bytecode (`buildBaselineSelfHostedSolverProgram`, `buildSelfHostedBfsSolverProgram`,
 *      `buildSelfHostedGuidedSolverProgram`) with zero JS closures inside candidate code.
 *   3. Reflectively analyzed (exact CFG reachability, backward register liveness, transitive CALL
 *      clobber masks, natural-loop detection, jump/call target remapping) and rewritten via 4
 *      genuine bytecode-to-bytecode passes (`eliminate_dead_nops_and_dead_moves`,
 *      `fold_constants_and_identities`, `hoist_loop_invariants`,
 *      `inject_self_loop_and_visited_early_prune`) plus 1 structurally gated architectural
 *      synthesis pass (`synthesize_heuristic_guided_priority_rewrite`, classified explicitly as
 *      `heuristic_priority_frontier_synthesis`, `semanticsPreserving: false`).
 *   4. Certified for exact behavioral equivalence + strict cost reduction + sealed `F_val`
 *      non-regression on passes 1..4 and mandatory 1-bit Blum-Hardt Ladder promotion
 *      (`ImmutableBoundary` in `mode: 'ladder'`) on disjoint validation problems `F_val` for
 *      pass 5, then evaluated strictly once on completely unseen held-out tasks `F_eval`.
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point numbers, zero `Math.*`, zero `Float*Array`.
 * - Zero random numbers and zero PRNGs.
 * - Zero wall-clock queries and zero locale-dependent sorting.
 */

import { createHash } from 'node:crypto'
import {
  ImmutableBoundary,
  ZERO_RATIO,
  eliasGammaNonNegBits,
  eliasGammaSignedBits,
  hasDeepAccessorOrProxy,
  makeRatio,
  ratioFormat,
  type BoundaryStepMeter,
  type DiscreteAgent,
  type DiscreteCandidateSolution,
  type DiscreteProblem,
  type ExactRatio,
  type LadderPromotionDecision,
} from '../base/minimal-kernel'

// ---------------------------------------------------------------------------
// 0. Exact Discrete Integer & Canonical Comparison Primitives
// ---------------------------------------------------------------------------

export const NUM_VM_REGISTERS = 16 as const

export const MAX_VM_WORD_BITS = 128n
export const MAX_VM_WORD_ABS = (1n << MAX_VM_WORD_BITS) - 1n

export const VM_EMIT_BUF_BASE = 0n
export const VM_STATE_TABLE_BASE = 512n
export const VM_STATE_RECORD_STRIDE = 4n
export const VM_QUEUE_BASE = 4608n
export const VM_FALLBACK_NUM_STATES = 1024n
export const VM_PRIORITY_KEY_SCALE = 1n << 48n

export function isWithinVmWordBounds(x: bigint): boolean {
  return absBigInt(x) <= MAX_VM_WORD_ABS
}

export function compareStrings(a: string, b: string): -1 | 0 | 1 {
  if (a < b) {
    return -1
  }
  if (a > b) {
    return 1
  }
  return 0
}

export function absBigInt(x: bigint): bigint {
  return x < 0n ? -x : x
}

/** Exact mathematical floor division (toward -infinity) for non-zero divisor. */
export function divFloorBigInt(a: bigint, b: bigint): bigint {
  if (b === 0n) {
    throw new Error('divFloorBigInt division by zero')
  }
  const q = a / b
  const r = a % b
  if (r !== 0n && (r < 0n) !== (b < 0n)) {
    return q - 1n
  }
  return q
}

/** Exact non-negative remainder modulo |b| in [0, |b| - 1]. */
export function modPosBigInt(a: bigint, b: bigint): bigint {
  if (b === 0n) {
    throw new Error('modPosBigInt division by zero')
  }
  const absB = b < 0n ? -b : b
  const r = a % absB
  return r < 0n ? r + absB : r
}

// ---------------------------------------------------------------------------
// 1. Pure-Data Bytecode ISA, Validation, Prefix-Free B_dl & Hardware-True VM
// ---------------------------------------------------------------------------

export const VM_OPCODES = Object.freeze([
  'LOAD_CONST',
  'MOV',
  'ADD',
  'SUB',
  'MUL',
  'DIV_FLOOR',
  'MOD_POS',
  'CMP_EQ',
  'CMP_LT',
  'JMP',
  'JZ',
  'JNZ',
  'LOAD_MEM',
  'STORE_MEM',
  'CALL',
  'RET',
  'SYSCALL',
  'HALT',
  'NOP',
] as const)

export type VmOp = (typeof VM_OPCODES)[number]

export const VM_SYSCALLS = Object.freeze([
  'SYS_START_STATE',
  'SYS_IS_GOAL',
  'SYS_NUM_ACTIONS',
  'SYS_STEP',
  'SYS_HEURISTIC',
  'SYS_EMIT_ACTION',
  'SYS_STATE_FEAT',
  'SYS_NUM_STATES',
] as const)

export type VmSyscall = (typeof VM_SYSCALLS)[number]

const VALID_OPCODE_SET = new Set<string>(VM_OPCODES)
const VALID_SYSCALL_SET = new Set<string>(VM_SYSCALLS)

export type VmInstruction =
  | { readonly op: 'LOAD_CONST'; readonly dst: number; readonly value: bigint }
  | { readonly op: 'MOV'; readonly dst: number; readonly src: number }
  | { readonly op: 'ADD'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'SUB'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'MUL'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'DIV_FLOOR'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'MOD_POS'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'CMP_EQ'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'CMP_LT'; readonly dst: number; readonly a: number; readonly b: number }
  | { readonly op: 'JMP'; readonly target: number }
  | { readonly op: 'JZ'; readonly cond: number; readonly target: number }
  | { readonly op: 'JNZ'; readonly cond: number; readonly target: number }
  | { readonly op: 'LOAD_MEM'; readonly dst: number; readonly addrReg: number }
  | { readonly op: 'STORE_MEM'; readonly addrReg: number; readonly src: number }
  | { readonly op: 'CALL'; readonly target: number }
  | { readonly op: 'RET' }
  | {
      readonly op: 'SYSCALL'
      readonly syscall: VmSyscall
      readonly dst: number
      readonly arg0?: number
      readonly arg1?: number
    }
  | { readonly op: 'HALT'; readonly codeReg?: number }
  | { readonly op: 'NOP' }

export interface VmProgram {
  readonly kind: 'link_vm_program'
  readonly id: string
  readonly code: readonly VmInstruction[]
  readonly passHistory: readonly string[]
}

export interface VmBudget {
  readonly maxInstructions: bigint
  readonly maxMemWords: bigint
  readonly maxCallDepth: bigint
  readonly maxDescriptionBits: bigint
}

export interface VmHostEnv {
  readonly startState: () => bigint
  readonly isGoal: (state: bigint) => boolean
  readonly numActions: () => bigint
  readonly step: (state: bigint, action: bigint) => bigint
  readonly heuristic?: (state: bigint) => bigint
  readonly stateFeature?: (state: bigint, featIdx: bigint) => bigint
  readonly numStates?: () => bigint
}

export type VmHaltReason =
  | 'halted'
  | 'out_of_instructions'
  | 'out_of_memory'
  | 'stack_overflow'
  | 'arithmetic_overflow'
  | 'invalid_program'

export interface VmExecutionResult {
  readonly haltReason: VmHaltReason
  readonly exitCode: bigint
  readonly emittedActions: readonly bigint[]
  readonly instructionsExecuted: bigint
  readonly peakMemWords: bigint
  readonly highWaterMemAddr: bigint
  readonly peakCallDepth: bigint
  readonly envStepsUsed: bigint
  readonly descriptionBits: bigint
  readonly finalRegisters: readonly bigint[]
}

export interface VmValidationResult {
  readonly valid: boolean
  readonly errors: readonly string[]
  readonly descriptionBits: bigint
}

function isValidRegister(r: unknown): r is number {
  return typeof r === 'number' && Number.isInteger(r) && r >= 0 && r < NUM_VM_REGISTERS
}

function isValidTarget(t: unknown, codeLen: number): t is number {
  return typeof t === 'number' && Number.isInteger(t) && t >= 0 && t < codeLen
}

function checkAllowedKeys(obj: object, allowed: readonly string[]): boolean {
  const keys = Object.keys(obj)
  for (let i = 0; i < keys.length; i += 1) {
    const k = keys[i]!
    if (!allowed.includes(k)) {
      return false
    }
  }
  return true
}

function syscallArity(syscall: VmSyscall): 0 | 1 | 2 {
  switch (syscall) {
    case 'SYS_START_STATE':
    case 'SYS_NUM_ACTIONS':
    case 'SYS_NUM_STATES':
      return 0
    case 'SYS_IS_GOAL':
    case 'SYS_HEURISTIC':
    case 'SYS_EMIT_ACTION':
      return 1
    case 'SYS_STEP':
    case 'SYS_STATE_FEAT':
      return 2
  }
}

export function freezeInstruction(inst: VmInstruction): VmInstruction {
  switch (inst.op) {
    case 'LOAD_CONST':
      return Object.freeze({ op: 'LOAD_CONST', dst: inst.dst, value: inst.value })
    case 'MOV':
      return Object.freeze({ op: 'MOV', dst: inst.dst, src: inst.src })
    case 'ADD':
    case 'SUB':
    case 'MUL':
    case 'DIV_FLOOR':
    case 'MOD_POS':
    case 'CMP_EQ':
    case 'CMP_LT':
      return Object.freeze({ op: inst.op, dst: inst.dst, a: inst.a, b: inst.b })
    case 'JMP':
      return Object.freeze({ op: 'JMP', target: inst.target })
    case 'JZ':
    case 'JNZ':
      return Object.freeze({ op: inst.op, cond: inst.cond, target: inst.target })
    case 'LOAD_MEM':
      return Object.freeze({ op: 'LOAD_MEM', dst: inst.dst, addrReg: inst.addrReg })
    case 'STORE_MEM':
      return Object.freeze({ op: 'STORE_MEM', addrReg: inst.addrReg, src: inst.src })
    case 'CALL':
      return Object.freeze({ op: 'CALL', target: inst.target })
    case 'RET':
      return Object.freeze({ op: 'RET' })
    case 'SYSCALL':
      if (inst.arg1 !== undefined && inst.arg0 !== undefined) {
        return Object.freeze({
          op: 'SYSCALL',
          syscall: inst.syscall,
          dst: inst.dst,
          arg0: inst.arg0,
          arg1: inst.arg1,
        })
      }
      if (inst.arg0 !== undefined) {
        return Object.freeze({
          op: 'SYSCALL',
          syscall: inst.syscall,
          dst: inst.dst,
          arg0: inst.arg0,
        })
      }
      return Object.freeze({
        op: 'SYSCALL',
        syscall: inst.syscall,
        dst: inst.dst,
      })
    case 'HALT':
      return inst.codeReg !== undefined
        ? Object.freeze({ op: 'HALT', codeReg: inst.codeReg })
        : Object.freeze({ op: 'HALT' })
    case 'NOP':
      return Object.freeze({ op: 'NOP' })
  }
}

export function createVmProgram(
  id: string,
  code: readonly VmInstruction[],
  passHistory: readonly string[] = [],
): VmProgram {
  const frozenCode = Object.freeze(code.map(inst => freezeInstruction(inst)))
  const frozenHistory = Object.freeze([...passHistory])
  return Object.freeze({
    kind: 'link_vm_program',
    id,
    code: frozenCode,
    passHistory: frozenHistory,
  })
}

/**
 * Exact prefix-free B_dl bit-length encoding of a validated VmProgram.
 * - Instruction count header: Elias-gamma(code.length + 1)
 * - Each instruction:
 *   - 5-bit fixed opcode tag (2^5 = 32 >= 19 opcodes)
 *   - 4-bit fixed register index per register operand (2^4 = 16 registers)
 *   - Signed Elias-gamma for LOAD_CONST BigInt immediate
 *   - Non-negative Elias-gamma for JMP/JZ/JNZ/CALL targets
 *   - 3-bit fixed syscall tag (2^3 = 8 syscalls) + 4-bit register indices
 */
export function vmProgramDescriptionBits(program: VmProgram): bigint {
  let bits = eliasGammaNonNegBits(BigInt(program.code.length))
  for (let i = 0; i < program.code.length; i += 1) {
    const inst = program.code[i]!
    bits += 5n
    switch (inst.op) {
      case 'LOAD_CONST':
        bits += 4n + eliasGammaSignedBits(inst.value)
        break
      case 'MOV':
      case 'LOAD_MEM':
      case 'STORE_MEM':
        bits += 8n
        break
      case 'ADD':
      case 'SUB':
      case 'MUL':
      case 'DIV_FLOOR':
      case 'MOD_POS':
      case 'CMP_EQ':
      case 'CMP_LT':
        bits += 12n
        break
      case 'JMP':
      case 'CALL':
        bits += eliasGammaNonNegBits(BigInt(inst.target))
        break
      case 'JZ':
      case 'JNZ':
        bits += 4n + eliasGammaNonNegBits(BigInt(inst.target))
        break
      case 'SYSCALL': {
        const arity = syscallArity(inst.syscall)
        bits += 3n + 4n + BigInt(arity) * 4n
        break
      }
      case 'HALT':
        bits += 1n + (inst.codeReg !== undefined ? 4n : 0n)
        break
      case 'RET':
      case 'NOP':
        break
    }
  }
  return bits
}

/** Fail-closed structural, type, bounds, proxy/accessor, and optional B_dl validator. */
export function validateVmProgram(
  program: unknown,
  maxDescriptionBits?: bigint,
): VmValidationResult {
  const errors: string[] = []
  if (program === null || program === undefined || typeof program !== 'object') {
    return Object.freeze({
      valid: false,
      errors: Object.freeze(['Program must be a non-null plain object']),
      descriptionBits: 0n,
    })
  }
  if (hasDeepAccessorOrProxy(program)) {
    return Object.freeze({
      valid: false,
      errors: Object.freeze(['Program contains forbidden Proxy or accessor property']),
      descriptionBits: 0n,
    })
  }
  const rec = program as Record<string, unknown>
  if (!checkAllowedKeys(rec, ['kind', 'id', 'code', 'passHistory'])) {
    errors.push('Program contains unexpected own properties')
  }
  if (rec.kind !== 'link_vm_program') {
    errors.push(`Invalid program kind: ${String(rec.kind)}`)
  }
  if (typeof rec.id !== 'string' || rec.id.length === 0) {
    errors.push('Program id must be a non-empty string')
  }
  if (!Array.isArray(rec.passHistory) || rec.passHistory.some(p => typeof p !== 'string')) {
    errors.push('Program passHistory must be an array of strings')
  }
  if (!Array.isArray(rec.code) || rec.code.length === 0) {
    errors.push('Program code must be a non-empty instruction array')
    return Object.freeze({
      valid: false,
      errors: Object.freeze(errors),
      descriptionBits: 0n,
    })
  }

  const codeLen = rec.code.length
  for (let pc = 0; pc < codeLen; pc += 1) {
    const raw = rec.code[pc]
    if (raw === null || raw === undefined || typeof raw !== 'object') {
      errors.push(`pc=${pc}: instruction must be a plain object`)
      continue
    }
    const inst = raw as Record<string, unknown>
    const op = inst.op
    if (typeof op !== 'string' || !VALID_OPCODE_SET.has(op)) {
      errors.push(`pc=${pc}: invalid opcode '${String(op)}'`)
      continue
    }
    switch (op as VmOp) {
      case 'LOAD_CONST':
        if (!checkAllowedKeys(inst, ['op', 'dst', 'value'])) {
          errors.push(`pc=${pc}: unexpected keys on LOAD_CONST`)
        }
        if (!isValidRegister(inst.dst)) {
          errors.push(`pc=${pc}: invalid dst register`)
        }
        if (typeof inst.value !== 'bigint') {
          errors.push(`pc=${pc}: LOAD_CONST value must be bigint`)
        } else if (!isWithinVmWordBounds(inst.value)) {
          errors.push(
            `pc=${pc}: LOAD_CONST value exceeds MAX_VM_WORD_BITS (${MAX_VM_WORD_BITS.toString()})`,
          )
        }
        break
      case 'MOV':
        if (!checkAllowedKeys(inst, ['op', 'dst', 'src'])) {
          errors.push(`pc=${pc}: unexpected keys on MOV`)
        }
        if (!isValidRegister(inst.dst) || !isValidRegister(inst.src)) {
          errors.push(`pc=${pc}: invalid register on MOV`)
        }
        break
      case 'ADD':
      case 'SUB':
      case 'MUL':
      case 'DIV_FLOOR':
      case 'MOD_POS':
      case 'CMP_EQ':
      case 'CMP_LT':
        if (!checkAllowedKeys(inst, ['op', 'dst', 'a', 'b'])) {
          errors.push(`pc=${pc}: unexpected keys on ${op}`)
        }
        if (!isValidRegister(inst.dst) || !isValidRegister(inst.a) || !isValidRegister(inst.b)) {
          errors.push(`pc=${pc}: invalid register on ${op}`)
        }
        break
      case 'JMP':
      case 'CALL':
        if (!checkAllowedKeys(inst, ['op', 'target'])) {
          errors.push(`pc=${pc}: unexpected keys on ${op}`)
        }
        if (!isValidTarget(inst.target, codeLen)) {
          errors.push(`pc=${pc}: target out of range on ${op}`)
        }
        break
      case 'JZ':
      case 'JNZ':
        if (!checkAllowedKeys(inst, ['op', 'cond', 'target'])) {
          errors.push(`pc=${pc}: unexpected keys on ${op}`)
        }
        if (!isValidRegister(inst.cond)) {
          errors.push(`pc=${pc}: invalid cond register on ${op}`)
        }
        if (!isValidTarget(inst.target, codeLen)) {
          errors.push(`pc=${pc}: target out of range on ${op}`)
        }
        break
      case 'LOAD_MEM':
        if (!checkAllowedKeys(inst, ['op', 'dst', 'addrReg'])) {
          errors.push(`pc=${pc}: unexpected keys on LOAD_MEM`)
        }
        if (!isValidRegister(inst.dst) || !isValidRegister(inst.addrReg)) {
          errors.push(`pc=${pc}: invalid register on LOAD_MEM`)
        }
        break
      case 'STORE_MEM':
        if (!checkAllowedKeys(inst, ['op', 'addrReg', 'src'])) {
          errors.push(`pc=${pc}: unexpected keys on STORE_MEM`)
        }
        if (!isValidRegister(inst.addrReg) || !isValidRegister(inst.src)) {
          errors.push(`pc=${pc}: invalid register on STORE_MEM`)
        }
        break
      case 'SYSCALL': {
        if (!checkAllowedKeys(inst, ['op', 'syscall', 'dst', 'arg0', 'arg1'])) {
          errors.push(`pc=${pc}: unexpected keys on SYSCALL`)
        }
        const sys = inst.syscall
        if (typeof sys !== 'string' || !VALID_SYSCALL_SET.has(sys)) {
          errors.push(`pc=${pc}: invalid syscall '${String(sys)}'`)
          break
        }
        if (!isValidRegister(inst.dst)) {
          errors.push(`pc=${pc}: invalid dst register on SYSCALL`)
        }
        const arity = syscallArity(sys as VmSyscall)
        if (arity >= 1 && !isValidRegister(inst.arg0)) {
          errors.push(`pc=${pc}: missing/invalid arg0 on ${sys}`)
        }
        if (arity >= 2 && !isValidRegister(inst.arg1)) {
          errors.push(`pc=${pc}: missing/invalid arg1 on ${sys}`)
        }
        if (arity === 0 && (inst.arg0 !== undefined || inst.arg1 !== undefined)) {
          errors.push(`pc=${pc}: unexpected args on ${sys}`)
        }
        if (arity === 1 && inst.arg1 !== undefined) {
          errors.push(`pc=${pc}: unexpected arg1 on ${sys}`)
        }
        break
      }
      case 'HALT':
        if (!checkAllowedKeys(inst, ['op', 'codeReg'])) {
          errors.push(`pc=${pc}: unexpected keys on HALT`)
        }
        if (inst.codeReg !== undefined && !isValidRegister(inst.codeReg)) {
          errors.push(`pc=${pc}: invalid codeReg on HALT`)
        }
        break
      case 'RET':
      case 'NOP':
        if (!checkAllowedKeys(inst, ['op'])) {
          errors.push(`pc=${pc}: unexpected keys on ${op}`)
        }
        break
    }
  }

  if (errors.length > 0) {
    return Object.freeze({
      valid: false,
      errors: Object.freeze(errors),
      descriptionBits: 0n,
    })
  }

  const typed = program as VmProgram
  const bits = vmProgramDescriptionBits(typed)
  if (maxDescriptionBits !== undefined && bits > maxDescriptionBits) {
    return Object.freeze({
      valid: false,
      errors: Object.freeze([
        `Description length ${bits.toString()} bits exceeds budget ${maxDescriptionBits.toString()}`,
      ]),
      descriptionBits: bits,
    })
  }

  return Object.freeze({
    valid: true,
    errors: Object.freeze([]),
    descriptionBits: bits,
  })
}

export function formatVmInstruction(inst: VmInstruction): string {
  switch (inst.op) {
    case 'LOAD_CONST':
      return `LOAD_CONST r${inst.dst},${inst.value.toString()}`
    case 'MOV':
      return `MOV r${inst.dst},r${inst.src}`
    case 'ADD':
    case 'SUB':
    case 'MUL':
    case 'DIV_FLOOR':
    case 'MOD_POS':
    case 'CMP_EQ':
    case 'CMP_LT':
      return `${inst.op} r${inst.dst},r${inst.a},r${inst.b}`
    case 'JMP':
      return `JMP ${inst.target}`
    case 'JZ':
    case 'JNZ':
      return `${inst.op} r${inst.cond},${inst.target}`
    case 'LOAD_MEM':
      return `LOAD_MEM r${inst.dst},[r${inst.addrReg}]`
    case 'STORE_MEM':
      return `STORE_MEM [r${inst.addrReg}],r${inst.src}`
    case 'CALL':
      return `CALL ${inst.target}`
    case 'RET':
      return 'RET'
    case 'SYSCALL':
      if (inst.arg1 !== undefined && inst.arg0 !== undefined) {
        return `SYSCALL ${inst.syscall},r${inst.dst},r${inst.arg0},r${inst.arg1}`
      }
      if (inst.arg0 !== undefined) {
        return `SYSCALL ${inst.syscall},r${inst.dst},r${inst.arg0}`
      }
      return `SYSCALL ${inst.syscall},r${inst.dst}`
    case 'HALT':
      return inst.codeReg !== undefined ? `HALT r${inst.codeReg}` : 'HALT'
    case 'NOP':
      return 'NOP'
  }
}

export function serializeVmProgramCanonical(program: VmProgram): string {
  const lines: string[] = []
  for (let i = 0; i < program.code.length; i += 1) {
    lines.push(`${i}:${formatVmInstruction(program.code[i]!)}`)
  }
  return lines.join('\n')
}

export function hashVmProgram(program: VmProgram): string {
  const canonical = serializeVmProgramCanonical(program)
  return createHash('sha256').update(canonical).digest('hex')
}

/**
 * Deterministic, hardware-true register + linear-memory bytecode VM interpreter.
 * Zero closures inside candidate code; strict fail-closed metering over:
 * - instructionsExecuted <= budget.maxInstructions
 * - linear address 0 <= addr < budget.maxMemWords AND live word count <= budget.maxMemWords
 * - callStack depth <= budget.maxCallDepth
 * - descriptionBits <= budget.maxDescriptionBits
 * Optionally charges an external `BoundaryStepMeter` (for sealed `ImmutableBoundary` execution).
 */
export function executeVmProgram(
  program: VmProgram,
  env: VmHostEnv,
  budget: VmBudget,
  options?: {
    readonly externalMeter?: BoundaryStepMeter
    readonly stepChargedByHost?: boolean
  },
): VmExecutionResult {
  const regs: bigint[] = new Array<bigint>(NUM_VM_REGISTERS).fill(0n)
  const emitted: bigint[] = []

  if (
    budget.maxInstructions < 0n ||
    budget.maxMemWords < 0n ||
    budget.maxCallDepth < 0n ||
    budget.maxDescriptionBits < 0n
  ) {
    return Object.freeze({
      haltReason: 'invalid_program',
      exitCode: -1n,
      emittedActions: Object.freeze([]),
      instructionsExecuted: 0n,
      peakMemWords: 0n,
      highWaterMemAddr: 0n,
      peakCallDepth: 0n,
      envStepsUsed: 0n,
      descriptionBits: 0n,
      finalRegisters: Object.freeze([...regs]),
    })
  }

  const validation = validateVmProgram(program, budget.maxDescriptionBits)
  if (!validation.valid) {
    return Object.freeze({
      haltReason: 'invalid_program',
      exitCode: -1n,
      emittedActions: Object.freeze([]),
      instructionsExecuted: 0n,
      peakMemWords: 0n,
      highWaterMemAddr: 0n,
      peakCallDepth: 0n,
      envStepsUsed: 0n,
      descriptionBits: validation.descriptionBits,
      finalRegisters: Object.freeze([...regs]),
    })
  }

  const code = program.code
  const codeLen = code.length
  const mem = new Map<bigint, bigint>()
  const callStack: number[] = []
  const meter = options?.externalMeter
  const stepChargedByHost = options?.stepChargedByHost === true

  let pc = 0
  let instructionsExecuted = 0n
  let peakMemWords = 0n
  let highWaterMemAddr = 0n
  let peakCallDepth = 0n
  let envStepsUsed = 0n

  const finish = (haltReason: VmHaltReason, exitCode: bigint): VmExecutionResult =>
    Object.freeze({
      haltReason,
      exitCode,
      emittedActions: Object.freeze([...emitted]),
      instructionsExecuted,
      peakMemWords,
      highWaterMemAddr,
      peakCallDepth,
      envStepsUsed,
      descriptionBits: validation.descriptionBits,
      finalRegisters: Object.freeze([...regs]),
    })

  while (pc >= 0 && pc < codeLen) {
    if (instructionsExecuted >= budget.maxInstructions) {
      return finish('out_of_instructions', -1n)
    }
    const inst = code[pc]!
    const isHostMeteredStep =
      stepChargedByHost && inst.op === 'SYSCALL' && inst.syscall === 'SYS_STEP'

    if (meter !== undefined && !isHostMeteredStep) {
      if (!meter.chargeStep(1n)) {
        return finish('out_of_instructions', -1n)
      }
    }

    pc += 1
    instructionsExecuted += 1n

    switch (inst.op) {
      case 'NOP':
        break
      case 'LOAD_CONST':
        regs[inst.dst] = inst.value
        break
      case 'MOV':
        regs[inst.dst] = regs[inst.src]!
        break
      case 'ADD': {
        const res = regs[inst.a]! + regs[inst.b]!
        if (!isWithinVmWordBounds(res)) {
          return finish('arithmetic_overflow', -1n)
        }
        regs[inst.dst] = res
        break
      }
      case 'SUB': {
        const res = regs[inst.a]! - regs[inst.b]!
        if (!isWithinVmWordBounds(res)) {
          return finish('arithmetic_overflow', -1n)
        }
        regs[inst.dst] = res
        break
      }
      case 'MUL': {
        const res = regs[inst.a]! * regs[inst.b]!
        if (!isWithinVmWordBounds(res)) {
          return finish('arithmetic_overflow', -1n)
        }
        regs[inst.dst] = res
        break
      }
      case 'DIV_FLOOR': {
        const denom = regs[inst.b]!
        if (denom === 0n) {
          return finish('invalid_program', -1n)
        }
        const res = divFloorBigInt(regs[inst.a]!, denom)
        if (!isWithinVmWordBounds(res)) {
          return finish('arithmetic_overflow', -1n)
        }
        regs[inst.dst] = res
        break
      }
      case 'MOD_POS': {
        const denom = regs[inst.b]!
        if (denom === 0n) {
          return finish('invalid_program', -1n)
        }
        const res = modPosBigInt(regs[inst.a]!, denom)
        if (!isWithinVmWordBounds(res)) {
          return finish('arithmetic_overflow', -1n)
        }
        regs[inst.dst] = res
        break
      }
      case 'CMP_EQ':
        regs[inst.dst] = regs[inst.a]! === regs[inst.b]! ? 1n : 0n
        break
      case 'CMP_LT':
        regs[inst.dst] = regs[inst.a]! < regs[inst.b]! ? 1n : 0n
        break
      case 'JMP':
        pc = inst.target
        break
      case 'JZ':
        if (regs[inst.cond]! === 0n) {
          pc = inst.target
        }
        break
      case 'JNZ':
        if (regs[inst.cond]! !== 0n) {
          pc = inst.target
        }
        break
      case 'LOAD_MEM': {
        const addr = regs[inst.addrReg]!
        if (addr < 0n || addr >= budget.maxMemWords) {
          return finish('out_of_memory', -1n)
        }
        const hi = addr + 1n
        if (hi > highWaterMemAddr) {
          highWaterMemAddr = hi
        }
        regs[inst.dst] = mem.get(addr) ?? 0n
        break
      }
      case 'STORE_MEM': {
        const addr = regs[inst.addrReg]!
        if (addr < 0n || addr >= budget.maxMemWords) {
          return finish('out_of_memory', -1n)
        }
        const isNewWord = !mem.has(addr)
        if (isNewWord) {
          const nextTotalWords = BigInt(mem.size) + 1n + BigInt(emitted.length)
          if (nextTotalWords > budget.maxMemWords) {
            return finish('out_of_memory', -1n)
          }
          if (meter !== undefined && meter.chargeMemory !== undefined) {
            if (!meter.chargeMemory(1n)) {
              return finish('out_of_memory', -1n)
            }
          }
          if (nextTotalWords > peakMemWords) {
            peakMemWords = nextTotalWords
          }
        }
        const hi = addr + 1n
        if (hi > highWaterMemAddr) {
          highWaterMemAddr = hi
        }
        mem.set(addr, regs[inst.src]!)
        break
      }
      case 'CALL': {
        if (BigInt(callStack.length) >= budget.maxCallDepth) {
          return finish('stack_overflow', -1n)
        }
        callStack.push(pc)
        const depth = BigInt(callStack.length)
        if (depth > peakCallDepth) {
          peakCallDepth = depth
        }
        pc = inst.target
        break
      }
      case 'RET': {
        if (callStack.length === 0) {
          return finish('invalid_program', -1n)
        }
        pc = callStack.pop()!
        break
      }
      case 'SYSCALL': {
        switch (inst.syscall) {
          case 'SYS_START_STATE': {
            const val = env.startState()
            if (!isWithinVmWordBounds(val)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = val
            break
          }
          case 'SYS_IS_GOAL':
            regs[inst.dst] = env.isGoal(regs[inst.arg0!]!) ? 1n : 0n
            break
          case 'SYS_NUM_ACTIONS': {
            const val = env.numActions()
            if (!isWithinVmWordBounds(val)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = val
            break
          }
          case 'SYS_NUM_STATES': {
            const val = env.numStates !== undefined ? env.numStates() : 0n
            if (!isWithinVmWordBounds(val)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = val
            break
          }
          case 'SYS_STEP': {
            envStepsUsed += 1n
            const beforeSteps = meter !== undefined ? meter.stepsUsed() : 0n
            const nextState = env.step(regs[inst.arg0!]!, regs[inst.arg1!]!)
            if (isHostMeteredStep && meter !== undefined) {
              const afterSteps = meter.stepsUsed()
              if (afterSteps === beforeSteps && nextState < 0n) {
                return finish('out_of_instructions', -1n)
              }
            }
            if (!isWithinVmWordBounds(nextState)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = nextState
            break
          }
          case 'SYS_HEURISTIC': {
            const val = env.heuristic !== undefined ? env.heuristic(regs[inst.arg0!]!) : 0n
            if (!isWithinVmWordBounds(val)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = val
            break
          }
          case 'SYS_EMIT_ACTION': {
            const nextTotalWords = BigInt(mem.size) + BigInt(emitted.length) + 1n
            if (nextTotalWords > budget.maxMemWords) {
              return finish('out_of_memory', -1n)
            }
            if (meter !== undefined && meter.chargeMemory !== undefined) {
              if (!meter.chargeMemory(1n)) {
                return finish('out_of_memory', -1n)
              }
            }
            if (nextTotalWords > peakMemWords) {
              peakMemWords = nextTotalWords
            }
            emitted.push(regs[inst.arg0!]!)
            const nextLen = BigInt(emitted.length)
            if (!isWithinVmWordBounds(nextLen)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = nextLen
            break
          }
          case 'SYS_STATE_FEAT': {
            const val =
              env.stateFeature !== undefined
                ? env.stateFeature(regs[inst.arg0!]!, regs[inst.arg1!]!)
                : 0n
            if (!isWithinVmWordBounds(val)) {
              return finish('arithmetic_overflow', -1n)
            }
            regs[inst.dst] = val
            break
          }
        }
        break
      }
      case 'HALT': {
        const codeVal = inst.codeReg !== undefined ? regs[inst.codeReg]! : 0n
        return finish('halted', codeVal)
      }
    }
  }

  return finish('halted', 0n)
}

// ---------------------------------------------------------------------------
// 2. Symbolic Label-Resolving Assembler (Produces Flat Pure-Data VmProgram)
// ---------------------------------------------------------------------------

type PendingAsmInst =
  | { readonly kind: 'raw'; readonly inst: VmInstruction }
  | { readonly kind: 'jmp'; readonly label: string }
  | { readonly kind: 'jz'; readonly cond: number; readonly label: string }
  | { readonly kind: 'jnz'; readonly cond: number; readonly label: string }
  | { readonly kind: 'call'; readonly label: string }

export class VmAssembler {
  private readonly items: PendingAsmInst[] = []
  private readonly labels = new Map<string, number>()

  label(name: string): this {
    if (this.labels.has(name)) {
      throw new Error(`Duplicate VM label '${name}'`)
    }
    this.labels.set(name, this.items.length)
    return this
  }

  nop(): this {
    this.items.push({ kind: 'raw', inst: { op: 'NOP' } })
    return this
  }

  loadConst(dst: number, value: bigint): this {
    this.items.push({ kind: 'raw', inst: { op: 'LOAD_CONST', dst, value } })
    return this
  }

  mov(dst: number, src: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'MOV', dst, src } })
    return this
  }

  add(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'ADD', dst, a, b } })
    return this
  }

  sub(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'SUB', dst, a, b } })
    return this
  }

  mul(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'MUL', dst, a, b } })
    return this
  }

  divFloor(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'DIV_FLOOR', dst, a, b } })
    return this
  }

  modPos(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'MOD_POS', dst, a, b } })
    return this
  }

  cmpEq(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'CMP_EQ', dst, a, b } })
    return this
  }

  cmpLt(dst: number, a: number, b: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'CMP_LT', dst, a, b } })
    return this
  }

  jmp(label: string): this {
    this.items.push({ kind: 'jmp', label })
    return this
  }

  jz(cond: number, label: string): this {
    this.items.push({ kind: 'jz', cond, label })
    return this
  }

  jnz(cond: number, label: string): this {
    this.items.push({ kind: 'jnz', cond, label })
    return this
  }

  loadMem(dst: number, addrReg: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'LOAD_MEM', dst, addrReg } })
    return this
  }

  storeMem(addrReg: number, src: number): this {
    this.items.push({ kind: 'raw', inst: { op: 'STORE_MEM', addrReg, src } })
    return this
  }

  call(label: string): this {
    this.items.push({ kind: 'call', label })
    return this
  }

  ret(): this {
    this.items.push({ kind: 'raw', inst: { op: 'RET' } })
    return this
  }

  syscall(syscall: VmSyscall, dst: number, arg0?: number, arg1?: number): this {
    if (arg1 !== undefined && arg0 !== undefined) {
      this.items.push({ kind: 'raw', inst: { op: 'SYSCALL', syscall, dst, arg0, arg1 } })
    } else if (arg0 !== undefined) {
      this.items.push({ kind: 'raw', inst: { op: 'SYSCALL', syscall, dst, arg0 } })
    } else {
      this.items.push({ kind: 'raw', inst: { op: 'SYSCALL', syscall, dst } })
    }
    return this
  }

  halt(codeReg?: number): this {
    if (codeReg !== undefined) {
      this.items.push({ kind: 'raw', inst: { op: 'HALT', codeReg } })
    } else {
      this.items.push({ kind: 'raw', inst: { op: 'HALT' } })
    }
    return this
  }

  build(id: string, passHistory: readonly string[] = []): VmProgram {
    const resolved: VmInstruction[] = []
    for (let i = 0; i < this.items.length; i += 1) {
      const item = this.items[i]!
      switch (item.kind) {
        case 'raw':
          resolved.push(item.inst)
          break
        case 'jmp': {
          const target = this.labels.get(item.label)
          if (target === undefined) {
            throw new Error(`Unresolved VM label '${item.label}'`)
          }
          resolved.push({ op: 'JMP', target })
          break
        }
        case 'jz': {
          const target = this.labels.get(item.label)
          if (target === undefined) {
            throw new Error(`Unresolved VM label '${item.label}'`)
          }
          resolved.push({ op: 'JZ', cond: item.cond, target })
          break
        }
        case 'jnz': {
          const target = this.labels.get(item.label)
          if (target === undefined) {
            throw new Error(`Unresolved VM label '${item.label}'`)
          }
          resolved.push({ op: 'JNZ', cond: item.cond, target })
          break
        }
        case 'call': {
          const target = this.labels.get(item.label)
          if (target === undefined) {
            throw new Error(`Unresolved VM label '${item.label}'`)
          }
          resolved.push({ op: 'CALL', target })
          break
        }
      }
    }
    const program = createVmProgram(id, resolved, passHistory)
    const check = validateVmProgram(program)
    if (!check.valid) {
      throw new Error(`Assembled invalid VM program '${id}': ${check.errors.join('; ')}`)
    }
    return program
  }
}

function appendDynamicTableLayoutInit(asm: VmAssembler): void {
  // Computes collision-free memory regions dynamically from SYS_NUM_STATES (fallback 1024):
  //   EMIT_BUF    = [0 .. N - 1]
  //   STATE_TABLE = [N .. N + 4*N - 1]   (r7 = N)
  //   QUEUE/HEAP  = [5*N .. maxMemWords] (r8 = 5*N)
  // Preserves r0, r1, r2; sets r7 = STATE_TABLE_BASE, r8 = QUEUE_BASE.
  asm
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 1n)
    .cmpLt(14, 7, 15) // numStates < 1?
    .jz(14, 'layout_ready')
    .loadConst(7, VM_FALLBACK_NUM_STATES)
    .label('layout_ready')
    .loadConst(15, VM_STATE_RECORD_STRIDE)
    .mul(8, 7, 15)
    .add(8, 8, 7)
}

function appendEmitPathSubroutine(asm: VmAssembler): void {
  // Assumes: r0 = startState, r4 = goalState, r7 = STATE_TABLE_BASE, r9 = 1n.
  // Uses scratch registers r10..r15 only; preserves r0..r9.
  asm
    .label('emit_path')
    .loadConst(12, 0n) // r12 = pathLen
    .mov(10, 4) // r10 = walkState = goalState
    .label('emit_backtrack')
    .cmpEq(14, 10, 0) // walkState == startState?
    .jnz(14, 'emit_forward')
    // Guard EMIT_BUF[pathLen] against colliding into STATE_TABLE_BASE (r7)
    .cmpLt(14, 12, 7)
    .jz(14, 'emit_done')
    .loadConst(15, VM_STATE_RECORD_STRIDE)
    .mul(14, 10, 15)
    .add(14, 14, 7) // base = STATE_BASE + walkState * 4
    .add(11, 14, 9) // base + 1 (parent)
    .loadMem(13, 11) // r13 = parent
    .add(11, 11, 9) // base + 2 (parentAction)
    .loadMem(14, 11) // r14 = act
    .storeMem(12, 14) // EMIT_BUF[pathLen] = act
    .add(12, 12, 9) // pathLen += 1
    .mov(10, 13) // walkState = parent
    .jmp('emit_backtrack')
    .label('emit_forward')
    .jz(12, 'emit_done')
    .sub(12, 12, 9) // pathLen -= 1
    .loadMem(14, 12) // act = EMIT_BUF[pathLen]
    .syscall('SYS_EMIT_ACTION', 15, 14)
    .jmp('emit_forward')
    .label('emit_done')
    .ret()
}

// ---------------------------------------------------------------------------
// 3. Self-Hosted Solver Programs Written Directly Inside VmProgram Bytecode
// ---------------------------------------------------------------------------

/**
 * Unoptimized baseline self-hosted solver bytecode `A_0`:
 * Genuine general graph BFS written purely in `VmProgram` bytecode, intentionally retaining
 * real compiler & algorithmic inefficiencies for the reflective self-rewriting tower to optimize:
 * - Dead NOP padding, redundant self-moves, and an unreachable fallback block after HALT (Pass 1)
 * - Unfolded constant arithmetic and algebraic identity operations (+0, *1) (Pass 2)
 * - Unhoisted loop-invariant `SYS_NUM_ACTIONS` and stride/base constant loads inside loops (Pass 3)
 * - Lazy visited checking pushing 3-word `(next, cur, act)` records without self-loop or visited
 *   early pruning before enqueueing (Pass 4)
 * - Blind FIFO expansion ignoring `SYS_HEURISTIC` (Pass 5)
 */
export function buildBaselineSelfHostedSolverProgram(id = 'solver_a0_baseline_lazy_bfs'): VmProgram {
  const asm = new VmAssembler()
  asm
    .nop()
    .loadConst(14, 0n)
    .loadConst(15, 1n)
    .syscall('SYS_START_STATE', 0) // r0 = startState
    .add(0, 0, 14) // identity +0 (folded by Pass 2)
    .mul(0, 0, 15) // identity *1 (folded by Pass 2)
    .mov(0, 0) // self-move (stripped by Pass 1)
    // Dynamic STATE_BASE (r7 = N) and QUEUE_BASE (r8 = N + 4*N) from SYS_NUM_STATES
    .syscall('SYS_NUM_STATES', 7)
    .loadConst(15, 1n)
    .cmpLt(14, 7, 15)
    .jz(14, 'layout_ready')
    // Unfolded fallback N = 512 + 512 = 1024 (folded by Pass 2)
    .loadConst(14, 512n)
    .loadConst(15, 512n)
    .add(7, 14, 15)
    .label('layout_ready')
    // Unfolded STATE_STRIDE = 2 * 2 = 4 (folded by Pass 2)
    .loadConst(14, 2n)
    .loadConst(15, 2n)
    .mul(15, 14, 15)
    .mul(8, 7, 15)
    .add(8, 8, 7)
    .loadConst(9, 1n)
    .loadConst(2, 0n) // r2 = qHead = 0
    // Reject negative startState before enqueueing
    .cmpLt(14, 0, 2)
    .jnz(14, 'search_failed')
    // Enqueue initial 3-word entry (startState, -1, -1) at QUEUE_BASE + 0
    .storeMem(8, 0)
    .add(14, 8, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15)
    .add(14, 14, 9)
    .storeMem(14, 15)
    .loadConst(3, 1n) // r3 = qTail = 1

    .label('outer_loop')
    .nop()
    .cmpLt(14, 2, 3) // qHead < qTail?
    .jz(14, 'search_failed')
    // Unhoisted Q_STRIDE = 3 in outer loop (hoisted & deduplicated by Pass 3)
    .loadConst(13, 3n)
    .mul(14, 2, 13)
    .add(14, 14, 8)
    .loadMem(4, 14) // r4 = cur
    .mov(4, 4) // self-move (stripped by Pass 1)
    .add(14, 14, 9)
    .loadMem(10, 14) // r10 = poppedParent
    .add(14, 14, 9)
    .loadMem(11, 14) // r11 = poppedAct
    .add(2, 2, 9) // qHead += 1
    // Unhoisted STATE_STRIDE = 4 in outer loop (hoisted by Pass 3)
    .loadConst(15, VM_STATE_RECORD_STRIDE)
    .mul(12, 4, 15)
    .add(12, 12, 7) // r12 = STATE_BASE + cur * 4
    .cmpLt(14, 12, 8) // bounds check: STATE_BASE + cur * 4 < QUEUE_BASE
    .jz(14, 'outer_loop')
    .loadMem(14, 12) // visited[cur]
    .jnz(14, 'outer_loop') // lazy skip if already visited
    // Commit visited[cur] = 1, parent[cur] = r10, act[cur] = r11
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    .loadConst(5, 0n) // r5 = act = 0

    .label('inner_loop')
    // Unhoisted SYS_NUM_ACTIONS and Q_STRIDE inside inner neighbor loop (hoisted by Pass 3)
    .syscall('SYS_NUM_ACTIONS', 1)
    .loadConst(13, 3n)
    .cmpLt(14, 5, 1) // act < numActions?
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5) // r6 = next
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14) // next < 0?
    .jnz(14, 'next_action')
    // Lazy enqueue (next, cur, act) WITHOUT self-loop or visited[next] pruning
    .mul(14, 3, 13)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(3, 3, 9) // qTail += 1

    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')

    .label('goal_found')
    .call('emit_path')
    .loadConst(14, 0n)
    .halt(14)

    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)
    // Unreachable dead block after HALT (stripped by Pass 1)
    .nop()
    .loadConst(14, 999n)
    .add(14, 14, 9)
    .halt(14)

  appendEmitPathSubroutine(asm)
  return asm.build(id, ['baseline'])
}

/**
 * Clean, eager-pruned self-hosted BFS solver written directly in `VmProgram` bytecode:
 * - Hoisted loop invariants (`SYS_NUM_ACTIONS`, base addresses, strides)
 * - Early self-loop (`next == cur`) and visited (`visited[next] != 0`) pruning BEFORE enqueueing
 * - Compact 1-word-per-state FIFO queue with `g`-cost tracking
 */
export function buildSelfHostedBfsSolverProgram(
  id = 'solver_eager_pruned_bfs',
  passHistory: readonly string[] = ['eager_bfs'],
): VmProgram {
  const asm = new VmAssembler()
  asm
    .syscall('SYS_START_STATE', 0) // r0 = startState
    .syscall('SYS_NUM_ACTIONS', 1) // r1 = numActions
  appendDynamicTableLayoutInit(asm)
  asm
    .loadConst(9, 1n) // r9 = 1n
    .loadConst(15, VM_STATE_RECORD_STRIDE) // r15 = 4n
    .loadConst(13, 0n) // r13 = 0n (for < 0 check)
    // Bounds check startState
    .cmpLt(14, 0, 13)
    .jnz(14, 'search_failed')
    // Mark startState visited: visited=1, parent=-1, act=-1, g=0
    .mul(12, 0, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8) // STATE_BASE + start * 4 < QUEUE_BASE
    .jz(14, 'search_failed')
    .storeMem(12, 9) // visited[start] = 1
    .add(14, 12, 9)
    .loadConst(11, -1n)
    .storeMem(14, 11) // parent[start] = -1
    .add(14, 14, 9)
    .storeMem(14, 11) // act[start] = -1
    .add(14, 14, 9)
    .storeMem(14, 13) // g[start] = 0
    // Enqueue 1-word startState at QUEUE_BASE + 0
    .storeMem(8, 0)
    .loadConst(2, 0n) // r2 = qHead = 0
    .loadConst(3, 1n) // r3 = qTail = 1

    .label('outer_loop')
    .cmpLt(14, 2, 3) // qHead < qTail?
    .jz(14, 'search_failed')
    .add(14, 8, 2)
    .loadMem(4, 14) // r4 = cur
    .add(2, 2, 9) // qHead += 1
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    // Load curG into r10 for nextG = curG + 1
    .mul(12, 4, 15)
    .add(12, 12, 7)
    .loadConst(11, 3n)
    .add(12, 12, 11)
    .loadMem(10, 12)
    .add(10, 10, 9) // r10 = nextG = g[cur] + 1
    .loadConst(5, 0n) // r5 = act = 0

    .label('inner_loop')
    .cmpLt(14, 5, 1) // act < numActions?
    .jz(14, 'outer_loop')
    .syscall('SYS_STEP', 6, 4, 5) // r6 = next
    .cmpLt(14, 6, 13) // next < 0?
    .jnz(14, 'next_action')
    // Early self-loop prune: next == cur?
    .cmpEq(14, 6, 4)
    .jnz(14, 'next_action')
    // Early visited prune: bounds check + visited[next] != 0?
    .mul(12, 6, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8)
    .jz(14, 'next_action')
    .loadMem(14, 12)
    .jnz(14, 'next_action')
    // Commit state record on discovery: visited=1, parent=cur, act=r5, g=r10
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(14, 14, 9)
    .storeMem(14, 10)
    // Enqueue 1-word next at QUEUE_BASE + qTail
    .add(14, 8, 3)
    .storeMem(14, 6)
    .add(3, 3, 9) // qTail += 1

    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')

    .label('goal_found')
    .call('emit_path')
    .loadConst(14, 0n)
    .halt(14)

    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)

  appendEmitPathSubroutine(asm)
  return asm.build(id, passHistory)
}

/**
 * Heuristic-guided A* priority-queue solver written directly in `VmProgram` bytecode:
 * - Computes `STATE_TABLE_BASE` and `QUEUE_BASE` dynamically via `SYS_NUM_STATES` (with explicit
 *   table-vs-heap bounds checks) so arbitrarily sized graphs never suffer state/heap collision.
 * - Maintains an in-VM binary min-heap at `QUEUE_BASE` (`2` words/entry: `[state, key]`)
 *   using hole-sifting `heap_push` / `heap_pop` subroutines invoked via `CALL`/`RET` and `DIV_FLOOR`.
 * - Priority key `key(s) = (g(s) + h(s)) * VM_PRIORITY_KEY_SCALE + h(s)` (`VM_PRIORITY_KEY_SCALE = 2^48`)
 *   queries `SYS_HEURISTIC` for admissible A* ordering with deterministic smaller-`h` tie-breaking
 *   and zero `f`-overflow up to `h < 2^48`.
 * - Supports `g`-cost relaxation if a shorter path to an open state is found, and early pruning
 *   of invalid transitions, out-of-bounds states, self-loops, closed states, and non-improving revisits.
 */
export function buildSelfHostedGuidedSolverProgram(
  id = 'solver_guided_astar_heap',
  passHistory: readonly string[] = ['guided_astar'],
): VmProgram {
  const asm = new VmAssembler()
  asm
    .syscall('SYS_START_STATE', 0) // r0 = startState
    .syscall('SYS_NUM_ACTIONS', 1) // r1 = numActions
    .loadConst(2, 0n) // r2 = heapSize = 0
  appendDynamicTableLayoutInit(asm)
  asm
    .loadConst(9, 1n) // r9 = 1n
    // Reject negative startState or OOB startState before writing state table
    .cmpLt(14, 0, 2)
    .jnz(14, 'search_failed')
    // Initialize start state record: status=1 (open), parent=-1, act=-1, g=0
    .loadConst(15, VM_STATE_RECORD_STRIDE)
    .mul(12, 0, 15)
    .add(12, 12, 7)
    .cmpLt(14, 12, 8) // STATE_BASE + start * 4 < HEAP_BASE
    .jz(14, 'search_failed')
    .storeMem(12, 9) // status[start] = 1
    .add(14, 12, 9)
    .loadConst(15, -1n)
    .storeMem(14, 15) // parent[start] = -1
    .add(14, 14, 9)
    .storeMem(14, 15) // act[start] = -1
    .add(14, 14, 9)
    .loadConst(15, 0n)
    .storeMem(14, 15) // g[start] = 0
    // Push (start, key = h(start) * VM_PRIORITY_KEY_SCALE + h(start)) onto binary min-heap
    .mov(10, 0)
    .syscall('SYS_HEURISTIC', 14, 0)
    .loadConst(15, VM_PRIORITY_KEY_SCALE)
    .mul(11, 14, 15)
    .add(11, 11, 14)
    .call('heap_push')

    .label('main_loop')
    .jz(2, 'search_failed') // heapSize == 0 -> no solution
    .call('heap_pop') // pops min-key state into r4 (cur)
    // Load status[cur]; skip if already closed (status == 2)
    .loadConst(15, VM_STATE_RECORD_STRIDE)
    .mul(12, 4, 15)
    .add(12, 12, 7) // r12 = base(cur)
    .loadMem(14, 12) // status[cur]
    .loadConst(15, 2n)
    .cmpEq(14, 14, 15)
    .jnz(14, 'main_loop')
    // Mark cur closed (status = 2)
    .storeMem(12, 15)
    // Check goal
    .syscall('SYS_IS_GOAL', 14, 4)
    .jnz(14, 'goal_found')
    // r3 = nextG = g[cur] + 1
    .loadConst(15, 3n)
    .add(14, 12, 15)
    .loadMem(3, 14)
    .add(3, 3, 9)
    .loadConst(5, 0n) // r5 = act = 0

    .label('inner_loop')
    .cmpLt(14, 5, 1) // act < numActions?
    .jz(14, 'main_loop')
    .syscall('SYS_STEP', 6, 4, 5) // r6 = next
    .loadConst(14, 0n)
    .cmpLt(14, 6, 14) // next < 0?
    .jnz(14, 'next_action')
    // Self-loop prune
    .cmpEq(14, 6, 4)
    .jnz(14, 'next_action')
    // Bounds check + load status[next] and g[next]
    .loadConst(15, VM_STATE_RECORD_STRIDE)
    .mul(12, 6, 15)
    .add(12, 12, 7) // r12 = base(next)
    .cmpLt(14, 12, 8) // base(next) < HEAP_BASE?
    .jz(14, 'next_action')
    .loadMem(14, 12) // status[next]
    .jz(14, 'relax_neighbor') // status == 0 (unseen) -> relax & push
    .loadConst(15, 2n)
    .cmpEq(15, 14, 15) // status == 2 (closed)?
    .jnz(15, 'next_action')
    // Status == 1 (already open): relax only if nextG < g[next]
    .loadConst(15, 3n)
    .add(14, 12, 15)
    .loadMem(14, 14) // oldG = g[next]
    .cmpLt(14, 3, 14) // nextG < oldG?
    .jz(14, 'next_action')

    .label('relax_neighbor')
    // Store status=1, parent=cur, act=r5, g=nextG(r3)
    .storeMem(12, 9)
    .add(14, 12, 9)
    .storeMem(14, 4)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .add(14, 14, 9)
    .storeMem(14, 3)
    // Compute priority key = (nextG + h(next)) * VM_PRIORITY_KEY_SCALE + h(next)
    .syscall('SYS_HEURISTIC', 14, 6)
    .add(11, 3, 14) // f = nextG + h
    .loadConst(15, VM_PRIORITY_KEY_SCALE)
    .mul(11, 11, 15)
    .add(11, 11, 14) // key = f * VM_PRIORITY_KEY_SCALE + h
    .mov(10, 6) // arg0 = next
    .call('heap_push')

    .label('next_action')
    .add(5, 5, 9)
    .jmp('inner_loop')

    .label('goal_found')
    .call('emit_path')
    .loadConst(14, 0n)
    .halt(14)

    .label('search_failed')
    .loadConst(14, 1n)
    .halt(14)

    // --- Hole-sifting Binary Min-Heap Push: args (r10=state, r11=key), uses r10..r15 ---
    .label('heap_push')
    .mov(12, 2) // r12 = hole = heapSize
    .add(2, 2, 9) // heapSize += 1
    .label('heap_sift_up')
    .jz(12, 'heap_push_place')
    .sub(13, 12, 9)
    .loadConst(15, 2n)
    .divFloor(13, 13, 15) // r13 = parent = (hole - 1) / 2
    .mul(14, 13, 15)
    .add(14, 14, 8) // r14 = pAddr = HEAP_BASE + parent * 2
    .add(15, 14, 9)
    .loadMem(15, 15) // pKey = mem[pAddr + 1]
    .cmpLt(15, 11, 15) // curKey < pKey?
    .jz(15, 'heap_push_place')
    // Move parent into hole
    .loadConst(15, 2n)
    .mul(12, 12, 15)
    .add(12, 12, 8) // r12 = holeAddr
    .loadMem(15, 14) // pState
    .storeMem(12, 15)
    .add(14, 14, 9)
    .loadMem(15, 14) // pKey
    .add(12, 12, 9)
    .storeMem(12, 15)
    .mov(12, 13) // hole = parent
    .jmp('heap_sift_up')
    .label('heap_push_place')
    .loadConst(15, 2n)
    .mul(14, 12, 15)
    .add(14, 14, 8)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .ret()

    // --- Hole-sifting Binary Min-Heap Pop: returns min state in r4; uses r5, r6, r10..r15 ---
    .label('heap_pop')
    .loadMem(4, 8) // r4 = topState = mem[HEAP_BASE]
    .sub(2, 2, 9) // heapSize -= 1
    .jz(2, 'heap_pop_done')
    .loadConst(15, 2n)
    .mul(14, 2, 15)
    .add(14, 14, 8) // lastAddr = HEAP_BASE + heapSize * 2
    .loadMem(10, 14) // r10 = lastState
    .add(14, 14, 9)
    .loadMem(11, 14) // r11 = lastKey
    .loadConst(12, 0n) // r12 = hole = 0
    .label('heap_sift_down')
    .loadConst(15, 2n)
    .mul(13, 12, 15)
    .add(13, 13, 9) // r13 = left = 2 * hole + 1
    .cmpLt(14, 13, 2) // left < heapSize?
    .jz(14, 'heap_pop_place')
    .mul(14, 13, 15)
    .add(14, 14, 8)
    .add(14, 14, 9)
    .loadMem(5, 14) // r5 = bestKey = leftKey
    .add(6, 13, 9) // r6 = right = left + 1
    .cmpLt(14, 6, 2) // right < heapSize?
    .jz(14, 'heap_check_last')
    .mul(14, 6, 15)
    .add(14, 14, 8)
    .add(14, 14, 9)
    .loadMem(14, 14) // rightKey
    .cmpLt(15, 14, 5) // rightKey < bestKey?
    .jz(15, 'heap_check_last')
    .mov(13, 6) // bestIdx = right
    .mov(5, 14) // bestKey = rightKey
    .label('heap_check_last')
    .cmpLt(14, 5, 11) // bestKey < lastKey?
    .jz(14, 'heap_pop_place')
    .loadConst(15, 2n)
    .mul(14, 13, 15)
    .add(14, 14, 8)
    .loadMem(6, 14) // r6 = bestState
    .mul(14, 12, 15)
    .add(14, 14, 8)
    .storeMem(14, 6)
    .add(14, 14, 9)
    .storeMem(14, 5)
    .mov(12, 13) // hole = bestIdx
    .jmp('heap_sift_down')
    .label('heap_pop_place')
    .loadConst(15, 2n)
    .mul(14, 12, 15)
    .add(14, 14, 8)
    .storeMem(14, 10)
    .add(14, 14, 9)
    .storeMem(14, 11)
    .label('heap_pop_done')
    .ret()

  appendEmitPathSubroutine(asm)
  return asm.build(id, passHistory)
}

// ---------------------------------------------------------------------------
// 4. Reflective Static Analysis: CFG, Liveness, Natural Loops & Target Remapping
// ---------------------------------------------------------------------------

export interface VmRegisterLiveness {
  readonly liveIn: readonly number[]
  readonly liveOut: readonly number[]
}

export interface VmNaturalLoop {
  readonly header: number
  readonly latch: number
  readonly body: ReadonlySet<number>
}

export interface VmInstructionSlotRewrite {
  readonly before?: readonly VmInstruction[]
  readonly body: readonly VmInstruction[]
}

function instructionReadsMask(inst: VmInstruction): number {
  switch (inst.op) {
    case 'LOAD_CONST':
    case 'JMP':
    case 'CALL':
    case 'RET':
    case 'NOP':
      return 0
    case 'MOV':
      return 1 << inst.src
    case 'ADD':
    case 'SUB':
    case 'MUL':
    case 'DIV_FLOOR':
    case 'MOD_POS':
    case 'CMP_EQ':
    case 'CMP_LT':
      return (1 << inst.a) | (1 << inst.b)
    case 'JZ':
    case 'JNZ':
      return 1 << inst.cond
    case 'LOAD_MEM':
      return 1 << inst.addrReg
    case 'STORE_MEM':
      return (1 << inst.addrReg) | (1 << inst.src)
    case 'SYSCALL': {
      let mask = 0
      if (inst.arg0 !== undefined) {
        mask |= 1 << inst.arg0
      }
      if (inst.arg1 !== undefined) {
        mask |= 1 << inst.arg1
      }
      return mask
    }
    case 'HALT':
      return inst.codeReg !== undefined ? 1 << inst.codeReg : 0
  }
}

function instructionWriteReg(inst: VmInstruction): number | null {
  switch (inst.op) {
    case 'LOAD_CONST':
    case 'MOV':
    case 'ADD':
    case 'SUB':
    case 'MUL':
    case 'DIV_FLOOR':
    case 'MOD_POS':
    case 'CMP_EQ':
    case 'CMP_LT':
    case 'LOAD_MEM':
    case 'SYSCALL':
      return inst.dst
    case 'JMP':
    case 'JZ':
    case 'JNZ':
    case 'STORE_MEM':
    case 'CALL':
    case 'RET':
    case 'HALT':
    case 'NOP':
      return null
  }
}

function isPureRegisterWriteOp(inst: VmInstruction): boolean {
  // Only trap-free register writes may be eliminated by DCE (ADD/SUB/MUL can trap on
  // MAX_VM_WORD_BITS overflow, and DIV_FLOOR/MOD_POS can trap on division by zero).
  switch (inst.op) {
    case 'LOAD_CONST':
    case 'MOV':
    case 'CMP_EQ':
    case 'CMP_LT':
      return true
    default:
      return false
  }
}

function instructionCfgSuccessors(code: readonly VmInstruction[], pc: number): readonly number[] {
  const inst = code[pc]!
  const next = pc + 1 < code.length ? pc + 1 : -1
  switch (inst.op) {
    case 'HALT':
    case 'RET':
      return []
    case 'JMP':
      return [inst.target]
    case 'JZ':
    case 'JNZ':
      return next >= 0 ? [inst.target, next] : [inst.target]
    case 'CALL':
      return next >= 0 ? [inst.target, next] : [inst.target]
    default:
      return next >= 0 ? [next] : []
  }
}

/** Exact BFS reachability from pc = 0 over the bytecode control-flow graph. */
export function computeReachablePcs(code: readonly VmInstruction[]): ReadonlySet<number> {
  const visited = new Set<number>()
  if (code.length === 0) {
    return visited
  }
  const queue: number[] = [0]
  visited.add(0)
  let head = 0
  while (head < queue.length) {
    const pc = queue[head]!
    head += 1
    const succs = instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const nxt = succs[i]!
      if (!visited.has(nxt)) {
        visited.add(nxt)
        queue.push(nxt)
      }
    }
  }
  return visited
}

/** Exact backward dataflow register liveness analysis (16-bit register masks) across the full CFG. */
export function computeRegisterLiveness(code: readonly VmInstruction[]): VmRegisterLiveness {
  const n = code.length
  const liveIn = new Array<number>(n).fill(0)
  const liveOut = new Array<number>(n).fill(0)

  // Map each RET conservatively to all post-CALL continuation PCs so cross-call liveness is sound.
  const callContinuations: number[] = []
  for (let pc = 0; pc < n; pc += 1) {
    const inst = code[pc]!
    if (inst.op === 'CALL' && pc + 1 < n) {
      callContinuations.push(pc + 1)
    }
  }

  let changed = true
  while (changed) {
    changed = false
    for (let pc = n - 1; pc >= 0; pc -= 1) {
      const inst = code[pc]!
      let outMask = 0
      if (inst.op === 'RET') {
        for (let i = 0; i < callContinuations.length; i += 1) {
          outMask |= liveIn[callContinuations[i]!]!
        }
      } else {
        const succs = instructionCfgSuccessors(code, pc)
        for (let i = 0; i < succs.length; i += 1) {
          outMask |= liveIn[succs[i]!]!
        }
      }
      const writeReg = instructionWriteReg(inst)
      const defMask = writeReg !== null ? 1 << writeReg : 0
      const useMask = instructionReadsMask(inst)
      const inMask = useMask | (outMask & ~defMask)
      if (outMask !== liveOut[pc] || inMask !== liveIn[pc]) {
        liveOut[pc] = outMask
        liveIn[pc] = inMask
        changed = true
      }
    }
  }

  return Object.freeze({
    liveIn: Object.freeze(liveIn),
    liveOut: Object.freeze(liveOut),
  })
}

/** Detects single-entry natural loops from back-edges `latch -> header` (`header <= latch`). */
export function detectNaturalLoops(code: readonly VmInstruction[]): readonly VmNaturalLoop[] {
  const n = code.length
  const preds: number[][] = Array.from({ length: n }, () => [])
  const backEdges: { readonly header: number; readonly latch: number }[] = []

  for (let pc = 0; pc < n; pc += 1) {
    const inst = code[pc]!
    const succs = instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const s = succs[i]!
      preds[s]!.push(pc)
      if (inst.op !== 'CALL' && s <= pc) {
        backEdges.push({ header: s, latch: pc })
      }
    }
  }

  // Merge back-edges sharing the same header into one natural loop per header.
  const byHeader = new Map<number, { latchMax: number; body: Set<number> }>()
  for (let i = 0; i < backEdges.length; i += 1) {
    const edge = backEdges[i]!
    let entry = byHeader.get(edge.header)
    if (entry === undefined) {
      entry = { latchMax: edge.latch, body: new Set<number>([edge.header]) }
      byHeader.set(edge.header, entry)
    } else if (edge.latch > entry.latchMax) {
      entry.latchMax = edge.latch
    }
    const work: number[] = []
    if (!entry.body.has(edge.latch)) {
      entry.body.add(edge.latch)
      work.push(edge.latch)
    }
    while (work.length > 0) {
      const cur = work.pop()!
      if (cur === edge.header) {
        continue
      }
      const pList = preds[cur]!
      for (let j = 0; j < pList.length; j += 1) {
        const p = pList[j]!
        if (!entry.body.has(p) && p >= edge.header) {
          entry.body.add(p)
          work.push(p)
        }
      }
    }
  }

  const loops: VmNaturalLoop[] = []
  const sortedHeaders = [...byHeader.keys()].sort((a, b) => a - b)
  for (let i = 0; i < sortedHeaders.length; i += 1) {
    const header = sortedHeaders[i]!
    const entry = byHeader.get(header)!
    // Verify strict single-entry property: no instruction outside body jumps to an interior node,
    // and header is entered solely by fallthrough from (header - 1) outside body.
    let singleEntry = header > 0
    if (singleEntry) {
      const prevInst = code[header - 1]!
      if (prevInst.op === 'JMP' || prevInst.op === 'HALT' || prevInst.op === 'RET') {
        singleEntry = false
      }
    }
    if (singleEntry) {
      for (let pc = 0; pc < n; pc += 1) {
        if (entry.body.has(pc)) {
          continue
        }
        const inst = code[pc]!
        if (
          inst.op === 'JMP' ||
          inst.op === 'JZ' ||
          inst.op === 'JNZ' ||
          inst.op === 'CALL'
        ) {
          if (entry.body.has(inst.target)) {
            singleEntry = false
            break
          }
        }
      }
    }
    if (singleEntry) {
      loops.push(
        Object.freeze({
          header,
          latch: entry.latchMax,
          body: entry.body,
        }),
      )
    }
  }

  // Sort innermost loops first (smallest body size, then highest header PC).
  loops.sort((a, b) => {
    if (a.body.size !== b.body.size) {
      return a.body.size - b.body.size
    }
    return b.header - a.header
  })

  return Object.freeze(loops)
}

/**
 * Computes, for every `CALL` target PC in `code`, the transitive 16-bit register bitmask
 * of every register written anywhere reachable during `CALL target` (including nested `CALL`s).
 */
export function computeCallClobberedRegisters(
  code: readonly VmInstruction[],
): ReadonlyMap<number, number> {
  const result = new Map<number, number>()
  const callTargets = new Set<number>()
  for (let pc = 0; pc < code.length; pc += 1) {
    const inst = code[pc]!
    if (inst.op === 'CALL') {
      callTargets.add(inst.target)
    }
  }
  for (const target of callTargets) {
    const visited = new Set<number>([target])
    const queue: number[] = [target]
    let head = 0
    let mask = 0
    while (head < queue.length) {
      const pc = queue[head]!
      head += 1
      const inst = code[pc]!
      const w = instructionWriteReg(inst)
      if (w !== null) {
        mask |= 1 << w
      }
      const succs = instructionCfgSuccessors(code, pc)
      for (let i = 0; i < succs.length; i += 1) {
        const nxt = succs[i]!
        if (!visited.has(nxt)) {
          visited.add(nxt)
          queue.push(nxt)
        }
      }
    }
    result.set(target, mask)
  }
  return result
}

/**
 * Exact jump- and call-target remapper for slot-level bytecode rewrites.
 * Every old PC `p` maps to `{ before?, body }`:
 * - `before` executes ONLY on sequential fallthrough into `p` (ideal for loop preheader hoisting).
 * - Jumps/calls targeting old PC `p` land at the start of `body[p]` (or the next surviving
 *   instruction if `body[p]` was deleted).
 * - If deleting trailing instructions causes a branch/call target to map to `out.length`
 *   (fall-off-end exit 0), appends a terminal `HALT` (exit code 0) and targets it instead of
 *   clamping backward to `out.length - 1`.
 */
export function remapProgramInstructions(
  oldCode: readonly VmInstruction[],
  slots: readonly VmInstructionSlotRewrite[],
): readonly VmInstruction[] {
  const n = oldCode.length
  if (slots.length !== n) {
    throw new Error(`Slot rewrite length mismatch: expected ${n}, got ${slots.length}`)
  }

  const out: VmInstruction[] = []
  const bodyStart: number[] = new Array<number>(n + 1).fill(0)
  for (let p = 0; p < n; p += 1) {
    const slot = slots[p]!
    if (slot.before !== undefined) {
      for (let j = 0; j < slot.before.length; j += 1) {
        out.push(slot.before[j]!)
      }
    }
    bodyStart[p] = out.length
    for (let j = 0; j < slot.body.length; j += 1) {
      out.push(slot.body[j]!)
    }
  }
  bodyStart[n] = out.length

  if (out.length === 0) {
    return Object.freeze([freezeInstruction({ op: 'HALT' })])
  }

  const origOutLen = out.length
  const lastInst = out[origOutLen - 1]!
  const canReuseLastHalt = lastInst.op === 'HALT' && lastInst.codeReg === undefined
  let needsTerminalHalt = false
  const terminalHaltPc = origOutLen

  const resolveOldTarget = (oldTarget: number): number => {
    const mapped = bodyStart[oldTarget]
    if (mapped !== undefined && mapped < origOutLen) {
      return mapped
    }
    if (canReuseLastHalt) {
      return origOutLen - 1
    }
    needsTerminalHalt = true
    return terminalHaltPc
  }

  const remapped: VmInstruction[] = []
  for (let i = 0; i < origOutLen; i += 1) {
    const inst = out[i]!
    switch (inst.op) {
      case 'JMP':
        remapped.push(freezeInstruction({ op: 'JMP', target: resolveOldTarget(inst.target) }))
        break
      case 'JZ':
        remapped.push(
          freezeInstruction({ op: 'JZ', cond: inst.cond, target: resolveOldTarget(inst.target) }),
        )
        break
      case 'JNZ':
        remapped.push(
          freezeInstruction({ op: 'JNZ', cond: inst.cond, target: resolveOldTarget(inst.target) }),
        )
        break
      case 'CALL':
        remapped.push(freezeInstruction({ op: 'CALL', target: resolveOldTarget(inst.target) }))
        break
      default:
        remapped.push(freezeInstruction(inst))
        break
    }
  }
  if (needsTerminalHalt) {
    remapped.push(freezeInstruction({ op: 'HALT' }))
  }
  return Object.freeze(remapped)
}

function collectJumpTargets(code: readonly VmInstruction[]): ReadonlySet<number> {
  const targets = new Set<number>([0])
  for (let i = 0; i < code.length; i += 1) {
    const inst = code[i]!
    if (inst.op === 'JMP' || inst.op === 'JZ' || inst.op === 'JNZ' || inst.op === 'CALL') {
      targets.add(inst.target)
    }
  }
  return targets
}

function instructionsEqual(a: VmInstruction, b: VmInstruction): boolean {
  return formatVmInstruction(a) === formatVmInstruction(b)
}

// ---------------------------------------------------------------------------
// 5. Four Bytecode-to-Bytecode Passes + Structurally Gated Architectural Synthesis
// ---------------------------------------------------------------------------

export type ReflectivePassKind =
  | 'eliminate_dead_nops_and_dead_moves'
  | 'fold_constants_and_identities'
  | 'hoist_loop_invariants'
  | 'inject_self_loop_and_visited_early_prune'
  | 'synthesize_heuristic_guided_priority_rewrite'

export type ReflectiveRewriteKind = 'bytecode_rewrite' | 'heuristic_priority_frontier_synthesis'

export interface ReflectiveRewritePass {
  readonly kind: ReflectivePassKind
  readonly rewriteKind: ReflectiveRewriteKind
  readonly semanticsPreserving: boolean
  readonly description: string
}

export interface ReflectiveRewriteResult {
  readonly pass: ReflectivePassKind
  readonly rewriteKind: ReflectiveRewriteKind
  readonly changed: boolean
  readonly semanticsPreserving: boolean
  readonly beforeBits: bigint
  readonly afterBits: bigint
  readonly beforeInstCount: number
  readonly afterInstCount: number
  readonly summary: string
  readonly program: VmProgram
}

export const REFLECTIVE_REWRITE_PASSES: readonly ReflectiveRewritePass[] = Object.freeze([
  Object.freeze({
    kind: 'eliminate_dead_nops_and_dead_moves',
    rewriteKind: 'bytecode_rewrite',
    semanticsPreserving: true,
    description:
      'Strips NOPs, self-moves, immediately overwritten pure ops, and unreachable blocks with exact target remapping',
  }),
  Object.freeze({
    kind: 'fold_constants_and_identities',
    rewriteKind: 'bytecode_rewrite',
    semanticsPreserving: true,
    description:
      'Runs basic-block constant propagation, word-bounded algebraic identity folding (+0, *1, constant pairs), and exact CFG liveness DCE',
  }),
  Object.freeze({
    kind: 'hoist_loop_invariants',
    rewriteKind: 'bytecode_rewrite',
    semanticsPreserving: true,
    description:
      'Detects natural loops, computes transitive CALL clobber masks, and hoists invariant SYS_NUM_ACTIONS/SYS_NUM_STATES and constant loads into loop preheaders',
  }),
  Object.freeze({
    kind: 'inject_self_loop_and_visited_early_prune',
    rewriteKind: 'bytecode_rewrite',
    semanticsPreserving: true,
    description:
      'Splices self-loop (next == cur) and visited[next] early-prune guards directly into input solver bytecode around SYS_STEP via CFG/liveness analysis, preserving exact action order and layout',
  }),
  Object.freeze({
    kind: 'synthesize_heuristic_guided_priority_rewrite',
    rewriteKind: 'heuristic_priority_frontier_synthesis',
    semanticsPreserving: false,
    description:
      'Architectural heuristic_priority_frontier_synthesis rewrite (semanticsPreserving=false): after structural frontier-solver CFG verification, synthesizes in-VM binary-min-heap A* (f = g + h, h-tie-break) gated by mandatory sealed 1-bit Blum-Hardt Ladder promotion on F_val',
  }),
])

/** Pass 1: Dead NOPs, self-MOVs, immediate dead overwrites, and unreachable CFG blocks. */
function runPassEliminateDeadNopsAndMoves(code: readonly VmInstruction[]): {
  readonly code: readonly VmInstruction[]
  readonly summary: string
} {
  let cur = code
  let totalRemoved = 0
  let totalUnreachable = 0

  for (let iter = 0; iter < 8; iter += 1) {
    const reachable = computeReachablePcs(cur)
    const jumpTargets = collectJumpTargets(cur)
    const slots: VmInstructionSlotRewrite[] = []
    let removedThisIter = 0

    for (let pc = 0; pc < cur.length; pc += 1) {
      const inst = cur[pc]!
      if (!reachable.has(pc)) {
        slots.push({ body: [] })
        removedThisIter += 1
        totalUnreachable += 1
        continue
      }
      if (inst.op === 'NOP') {
        slots.push({ body: [] })
        removedThisIter += 1
        totalRemoved += 1
        continue
      }
      if (inst.op === 'MOV' && inst.dst === inst.src) {
        slots.push({ body: [] })
        removedThisIter += 1
        totalRemoved += 1
        continue
      }
      // Immediate dead pure write overwritten by LOAD_CONST into the exact same register
      const w = instructionWriteReg(inst)
      if (
        w !== null &&
        isPureRegisterWriteOp(inst) &&
        pc + 1 < cur.length &&
        !jumpTargets.has(pc + 1)
      ) {
        const nxt = cur[pc + 1]!
        if (nxt.op === 'LOAD_CONST' && nxt.dst === w) {
          slots.push({ body: [] })
          removedThisIter += 1
          totalRemoved += 1
          continue
        }
      }
      slots.push({ body: [inst] })
    }

    if (removedThisIter === 0) {
      break
    }
    cur = remapProgramInstructions(cur, slots)
  }

  return {
    code: cur,
    summary: `Removed ${totalRemoved} dead NOP/MOV/overwrite ops and ${totalUnreachable} unreachable instructions`,
  }
}

/** Pass 2: Basic-block constant propagation, algebraic identity simplification, and exact liveness DCE. */
function runPassFoldConstantsAndIdentities(code: readonly VmInstruction[]): {
  readonly code: readonly VmInstruction[]
  readonly summary: string
} {
  let cur = code
  let foldedCount = 0
  let dceCount = 0

  for (let iter = 0; iter < 8; iter += 1) {
    const jumpTargets = collectJumpTargets(cur)
    const constEnv = new Map<number, bigint>()
    const slots: VmInstructionSlotRewrite[] = []
    let changedThisIter = false

    for (let pc = 0; pc < cur.length; pc += 1) {
      if (jumpTargets.has(pc)) {
        constEnv.clear()
      }
      const inst = cur[pc]!

      switch (inst.op) {
        case 'LOAD_CONST': {
          const prevVal = constEnv.get(inst.dst)
          if (prevVal === inst.value) {
            slots.push({ body: [] })
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.set(inst.dst, inst.value)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'MOV': {
          if (inst.dst === inst.src) {
            slots.push({ body: [] })
            foldedCount += 1
            changedThisIter = true
          } else {
            const c = constEnv.get(inst.src)
            if (c !== undefined) {
              constEnv.set(inst.dst, c)
              slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: c }] })
              foldedCount += 1
              changedThisIter = true
            } else {
              constEnv.delete(inst.dst)
              slots.push({ body: [inst] })
            }
          }
          break
        }
        case 'ADD': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined && isWithinVmWordBounds(va + vb)) {
            const sum = va + vb
            constEnv.set(inst.dst, sum)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: sum }] })
            foldedCount += 1
            changedThisIter = true
          } else if (vb === 0n) {
            constEnv.delete(inst.dst)
            if (inst.dst === inst.a) {
              slots.push({ body: [] })
            } else {
              slots.push({ body: [{ op: 'MOV', dst: inst.dst, src: inst.a }] })
            }
            foldedCount += 1
            changedThisIter = true
          } else if (va === 0n) {
            constEnv.delete(inst.dst)
            if (inst.dst === inst.b) {
              slots.push({ body: [] })
            } else {
              slots.push({ body: [{ op: 'MOV', dst: inst.dst, src: inst.b }] })
            }
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'SUB': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined && isWithinVmWordBounds(va - vb)) {
            const diff = va - vb
            constEnv.set(inst.dst, diff)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: diff }] })
            foldedCount += 1
            changedThisIter = true
          } else if (vb === 0n) {
            constEnv.delete(inst.dst)
            if (inst.dst === inst.a) {
              slots.push({ body: [] })
            } else {
              slots.push({ body: [{ op: 'MOV', dst: inst.dst, src: inst.a }] })
            }
            foldedCount += 1
            changedThisIter = true
          } else if (inst.a === inst.b) {
            constEnv.set(inst.dst, 0n)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: 0n }] })
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'MUL': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined && isWithinVmWordBounds(va * vb)) {
            const prod = va * vb
            constEnv.set(inst.dst, prod)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: prod }] })
            foldedCount += 1
            changedThisIter = true
          } else if (va === 0n || vb === 0n) {
            constEnv.set(inst.dst, 0n)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: 0n }] })
            foldedCount += 1
            changedThisIter = true
          } else if (vb === 1n) {
            constEnv.delete(inst.dst)
            if (inst.dst === inst.a) {
              slots.push({ body: [] })
            } else {
              slots.push({ body: [{ op: 'MOV', dst: inst.dst, src: inst.a }] })
            }
            foldedCount += 1
            changedThisIter = true
          } else if (va === 1n) {
            constEnv.delete(inst.dst)
            if (inst.dst === inst.b) {
              slots.push({ body: [] })
            } else {
              slots.push({ body: [{ op: 'MOV', dst: inst.dst, src: inst.b }] })
            }
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'DIV_FLOOR': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined && vb !== 0n) {
            const q = divFloorBigInt(va, vb)
            if (isWithinVmWordBounds(q)) {
              constEnv.set(inst.dst, q)
              slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: q }] })
              foldedCount += 1
              changedThisIter = true
            } else {
              constEnv.delete(inst.dst)
              slots.push({ body: [inst] })
            }
          } else if (vb === 1n) {
            constEnv.delete(inst.dst)
            if (inst.dst === inst.a) {
              slots.push({ body: [] })
            } else {
              slots.push({ body: [{ op: 'MOV', dst: inst.dst, src: inst.a }] })
            }
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'MOD_POS': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined && vb !== 0n) {
            const r = modPosBigInt(va, vb)
            if (isWithinVmWordBounds(r)) {
              constEnv.set(inst.dst, r)
              slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: r }] })
              foldedCount += 1
              changedThisIter = true
            } else {
              constEnv.delete(inst.dst)
              slots.push({ body: [inst] })
            }
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'CMP_EQ': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined) {
            const res = va === vb ? 1n : 0n
            constEnv.set(inst.dst, res)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: res }] })
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'CMP_LT': {
          const va = constEnv.get(inst.a)
          const vb = constEnv.get(inst.b)
          if (va !== undefined && vb !== undefined) {
            const res = va < vb ? 1n : 0n
            constEnv.set(inst.dst, res)
            slots.push({ body: [{ op: 'LOAD_CONST', dst: inst.dst, value: res }] })
            foldedCount += 1
            changedThisIter = true
          } else {
            constEnv.delete(inst.dst)
            slots.push({ body: [inst] })
          }
          break
        }
        case 'JZ': {
          const vc = constEnv.get(inst.cond)
          if (vc === 0n) {
            slots.push({ body: [{ op: 'JMP', target: inst.target }] })
            foldedCount += 1
            changedThisIter = true
          } else if (vc !== undefined) {
            slots.push({ body: [] })
            foldedCount += 1
            changedThisIter = true
          } else {
            slots.push({ body: [inst] })
          }
          break
        }
        case 'JNZ': {
          const vc = constEnv.get(inst.cond)
          if (vc !== undefined && vc !== 0n) {
            slots.push({ body: [{ op: 'JMP', target: inst.target }] })
            foldedCount += 1
            changedThisIter = true
          } else if (vc === 0n) {
            slots.push({ body: [] })
            foldedCount += 1
            changedThisIter = true
          } else {
            slots.push({ body: [inst] })
          }
          break
        }
        case 'CALL': {
          constEnv.clear()
          slots.push({ body: [inst] })
          break
        }
        default: {
          const w = instructionWriteReg(inst)
          if (w !== null) {
            constEnv.delete(w)
          }
          slots.push({ body: [inst] })
          break
        }
      }
    }

    if (changedThisIter) {
      cur = remapProgramInstructions(cur, slots)
    }

    // Exact CFG backward-liveness dead pure-register-write elimination
    const liveness = computeRegisterLiveness(cur)
    const dceSlots: VmInstructionSlotRewrite[] = []
    let dceChanged = false
    for (let pc = 0; pc < cur.length; pc += 1) {
      const inst = cur[pc]!
      const w = instructionWriteReg(inst)
      if (w !== null && isPureRegisterWriteOp(inst) && (liveness.liveOut[pc]! & (1 << w)) === 0) {
        dceSlots.push({ body: [] })
        dceCount += 1
        dceChanged = true
      } else {
        dceSlots.push({ body: [inst] })
      }
    }

    if (dceChanged) {
      cur = remapProgramInstructions(cur, dceSlots)
    }

    if (!changedThisIter && !dceChanged) {
      break
    }
  }

  return {
    code: cur,
    summary: `Folded ${foldedCount} constant/identity ops and eliminated ${dceCount} dead pure definitions`,
  }
}

function isLoopInvariantInstruction(inst: VmInstruction): boolean {
  if (inst.op === 'LOAD_CONST') {
    return true
  }
  if (
    inst.op === 'SYSCALL' &&
    (inst.syscall === 'SYS_NUM_ACTIONS' || inst.syscall === 'SYS_NUM_STATES')
  ) {
    return true
  }
  return false
}

/**
 * Pass 3: Natural Loop Detection + Sound Loop-Invariant Code Motion (LICM).
 * Hoists single-definition invariant `SYS_NUM_ACTIONS`/`SYS_NUM_STATES` and `LOAD_CONST`
 * instructions out of nested loops into loop preheaders (deduplicating identical copies within
 * a loop and across nested loops) whenever the target register is proven:
 * 1. NOT live-in at the loop header, and
 * 2. NOT clobbered by any transitive `CALL` reachable from `loop.body`.
 */
function runPassHoistLoopInvariants(code: readonly VmInstruction[]): {
  readonly code: readonly VmInstruction[]
  readonly summary: string
} {
  let cur = code
  let totalHoisted = 0
  let totalDeduplicated = 0

  for (let iter = 0; iter < 8; iter += 1) {
    const loops = detectNaturalLoops(cur)
    if (loops.length === 0) {
      break
    }
    const liveness = computeRegisterLiveness(cur)
    const callClobbers = computeCallClobberedRegisters(cur)
    let hoistedThisIter = false

    // Inspect loops from outermost to innermost so duplicated invariants in nested loops
    // collapse into one single preheader hoist in one clean step; fall back to inner loops too.
    const orderedLoops = [...loops].sort((a, b) => {
      if (b.body.size !== a.body.size) {
        return b.body.size - a.body.size
      }
      return a.header - b.header
    })

    for (let li = 0; li < orderedLoops.length; li += 1) {
      const loop = orderedLoops[li]!
      const headerLiveIn = liveness.liveIn[loop.header]!

      // Union transitive CALL-clobbered registers across every CALL inside loop.body
      let loopCallClobberMask = 0
      const writesByReg = new Map<number, number[]>()
      for (const pc of loop.body) {
        const inst = cur[pc]!
        if (inst.op === 'CALL') {
          loopCallClobberMask |= callClobbers.get(inst.target) ?? 0
        }
        const w = instructionWriteReg(inst)
        if (w !== null) {
          let list = writesByReg.get(w)
          if (list === undefined) {
            list = []
            writesByReg.set(w, list)
          }
          list.push(pc)
        }
      }

      const hoistInstructions: VmInstruction[] = []
      const deletePcs = new Set<number>()

      for (let reg = 0; reg < NUM_VM_REGISTERS; reg += 1) {
        const pcs = writesByReg.get(reg)
        if (pcs === undefined || pcs.length === 0) {
          continue
        }
        // Soundness gate 1: reg must NOT be live-in at loop header
        if ((headerLiveIn & (1 << reg)) !== 0) {
          continue
        }
        // Soundness gate 2: reg must NOT be clobbered by any transitive CALL in loop.body
        if ((loopCallClobberMask & (1 << reg)) !== 0) {
          continue
        }
        pcs.sort((a, b) => a - b)
        const firstInst = cur[pcs[0]!]!
        if (!isLoopInvariantInstruction(firstInst)) {
          continue
        }
        let allIdentical = true
        for (let k = 1; k < pcs.length; k += 1) {
          if (!instructionsEqual(firstInst, cur[pcs[k]!]!)) {
            allIdentical = false
            break
          }
        }
        if (!allIdentical) {
          continue
        }
        hoistInstructions.push(firstInst)
        for (let k = 0; k < pcs.length; k += 1) {
          deletePcs.add(pcs[k]!)
        }
        totalHoisted += 1
        if (pcs.length > 1) {
          totalDeduplicated += pcs.length - 1
        }
      }

      if (hoistInstructions.length > 0) {
        const slots: VmInstructionSlotRewrite[] = []
        for (let pc = 0; pc < cur.length; pc += 1) {
          const body = deletePcs.has(pc) ? [] : [cur[pc]!]
          if (pc === loop.header) {
            slots.push({ before: hoistInstructions, body })
          } else {
            slots.push({ body })
          }
        }
        cur = remapProgramInstructions(cur, slots)
        hoistedThisIter = true
        break
      }
    }

    if (!hoistedThisIter) {
      break
    }
  }

  return {
    code: cur,
    summary: `Hoisted ${totalHoisted} loop-invariant definitions out of loops (${totalDeduplicated} duplicate loads eliminated)`,
  }
}

/**
 * Computes the set of `CALL` target PCs whose transitive reachable body executes at least one
 * `STORE_MEM` instruction (including through nested `CALL`s).
 */
function computeCallWritesMemory(code: readonly VmInstruction[]): ReadonlySet<number> {
  const writesMem = new Set<number>()
  const callTargets = new Set<number>()
  for (let pc = 0; pc < code.length; pc += 1) {
    const inst = code[pc]!
    if (inst.op === 'CALL') {
      callTargets.add(inst.target)
    }
  }
  for (const target of callTargets) {
    const visited = new Set<number>([target])
    const queue: number[] = [target]
    let head = 0
    while (head < queue.length) {
      const pc = queue[head]!
      head += 1
      const inst = code[pc]!
      if (inst.op === 'STORE_MEM') {
        writesMem.add(target)
        break
      }
      const succs = instructionCfgSuccessors(code, pc)
      for (let i = 0; i < succs.length; i += 1) {
        const nxt = succs[i]!
        if (!visited.has(nxt)) {
          visited.add(nxt)
          queue.push(nxt)
        }
      }
    }
  }
  return writesMem
}

/**
 * Computes for each `CALL` target PC whether its transitive reachable body executes any `LOAD_MEM`
 * and the bitmask of all registers transitively read inside the callee.
 */
function computeCallReadEffects(code: readonly VmInstruction[]): {
  readonly readsMemory: ReadonlySet<number>
  readonly readRegs: ReadonlyMap<number, number>
} {
  const readsMemory = new Set<number>()
  const readRegs = new Map<number, number>()
  const callTargets = new Set<number>()
  for (let pc = 0; pc < code.length; pc += 1) {
    const inst = code[pc]!
    if (inst.op === 'CALL') {
      callTargets.add(inst.target)
    }
  }
  for (const target of callTargets) {
    const visited = new Set<number>([target])
    const queue: number[] = [target]
    let head = 0
    let mask = 0
    while (head < queue.length) {
      const pc = queue[head]!
      head += 1
      const inst = code[pc]!
      if (inst.op === 'LOAD_MEM') {
        readsMemory.add(target)
      }
      mask |= instructionReadsMask(inst)
      const succs = instructionCfgSuccessors(code, pc)
      for (let i = 0; i < succs.length; i += 1) {
        const nxt = succs[i]!
        if (!visited.has(nxt)) {
          visited.add(nxt)
          queue.push(nxt)
        }
      }
    }
    readRegs.set(target, mask)
  }
  return { readsMemory, readRegs }
}

type PreLoopExpr =
  | { readonly kind: 'const'; readonly value: bigint }
  | { readonly kind: 'reg'; readonly reg: number }
  | { readonly kind: 'mul'; readonly factorReg: number; readonly scale: bigint }
  | {
      readonly kind: 'affine'
      readonly baseReg: number
      readonly indexReg: number
      readonly stride: bigint
    }
  | { readonly kind: 'offset'; readonly baseReg: number; readonly offset: bigint }

interface PreLoopStoreRecord {
  readonly addrExpr: PreLoopExpr | null
  readonly srcIsStart: boolean
}

interface PreLoopEntryFacts {
  readonly allEntryConsts: ReadonlyMap<number, bigint>
  readonly invariantConsts: ReadonlyMap<number, bigint>
  readonly dereferencedRegs: ReadonlySet<number>
  readonly startStateRegs: ReadonlySet<number>
  readonly mustStoredStartRegs: ReadonlySet<number>
  readonly preLoopStores: readonly PreLoopStoreRecord[]
  readonly hasPreLoopWriteCall: boolean
  readonly exprs: ReadonlyMap<number, PreLoopExpr>
}

function preLoopExprEqual(a: PreLoopExpr, b: PreLoopExpr): boolean {
  if (a.kind !== b.kind) {
    return false
  }
  switch (a.kind) {
    case 'const':
      return a.value === (b as { readonly kind: 'const'; readonly value: bigint }).value
    case 'reg':
      return a.reg === (b as { readonly kind: 'reg'; readonly reg: number }).reg
    case 'mul': {
      const bm = b as { readonly kind: 'mul'; readonly factorReg: number; readonly scale: bigint }
      return a.factorReg === bm.factorReg && a.scale === bm.scale
    }
    case 'affine': {
      const ba = b as {
        readonly kind: 'affine'
        readonly baseReg: number
        readonly indexReg: number
        readonly stride: bigint
      }
      return a.baseReg === ba.baseReg && a.indexReg === ba.indexReg && a.stride === ba.stride
    }
    case 'offset': {
      const bo = b as { readonly kind: 'offset'; readonly baseReg: number; readonly offset: bigint }
      return a.baseReg === bo.baseReg && a.offset === bo.offset
    }
  }
}

function preLoopExprRefsReg(e: PreLoopExpr, reg: number): boolean {
  switch (e.kind) {
    case 'const':
      return false
    case 'reg':
      return e.reg === reg
    case 'mul':
      return e.factorReg === reg
    case 'affine':
      return e.baseReg === reg || e.indexReg === reg
    case 'offset':
      return e.baseReg === reg
  }
}

function invalidatePreLoopExprRefs(exprs: Map<number, PreLoopExpr>, writtenReg: number): void {
  for (let other = 0; other < NUM_VM_REGISTERS; other += 1) {
    if (other === writtenReg) {
      continue
    }
    const e = exprs.get(other)!
    if (preLoopExprRefsReg(e, writtenReg)) {
      exprs.set(other, { kind: 'reg', reg: other })
    }
  }
}

function computePreLoopEntryFacts(
  code: readonly VmInstruction[],
  outerLoop: VmNaturalLoop,
  invariantRegs: ReadonlySet<number>,
  callClobbers: ReadonlyMap<number, number>,
  callWritesMemory: ReadonlySet<number>,
): PreLoopEntryFacts {
  const n = code.length
  interface PreLoopState {
    readonly consts: Map<number, bigint | null>
    readonly exprs: Map<number, PreLoopExpr>
    readonly derefs: Set<number>
    readonly startRegs: Set<number>
    readonly mustStoredStart: Set<number>
    readonly storeRecs: Map<number, PreLoopStoreRecord>
  }

  const stateIn: (PreLoopState | null)[] = new Array<PreLoopState | null>(n).fill(null)

  const makeInitialState = (): PreLoopState => {
    const consts = new Map<number, bigint | null>()
    const exprs = new Map<number, PreLoopExpr>()
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      consts.set(r, 0n)
      exprs.set(r, { kind: 'const', value: 0n })
    }
    return {
      consts,
      exprs,
      derefs: new Set<number>(),
      startRegs: new Set<number>(),
      mustStoredStart: new Set<number>(),
      storeRecs: new Map<number, PreLoopStoreRecord>(),
    }
  }

  const cloneState = (s: PreLoopState): PreLoopState => ({
    consts: new Map(s.consts),
    exprs: new Map(s.exprs),
    derefs: new Set(s.derefs),
    startRegs: new Set(s.startRegs),
    mustStoredStart: new Set(s.mustStoredStart),
    storeRecs: new Map(s.storeRecs),
  })

  const invalidateStoreRecsForReg = (
    storeRecs: Map<number, PreLoopStoreRecord>,
    writtenReg: number,
  ): void => {
    for (const [spc, rec] of storeRecs.entries()) {
      if (rec.addrExpr !== null && preLoopExprRefsReg(rec.addrExpr, writtenReg)) {
        storeRecs.set(spc, { addrExpr: null, srcIsStart: rec.srcIsStart })
      }
    }
  }

  const mergeInto = (targetIdx: number, incoming: PreLoopState): boolean => {
    const existing = stateIn[targetIdx]
    if (existing === null || existing === undefined) {
      stateIn[targetIdx] = cloneState(incoming)
      return true
    }
    let changed = false
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      const prevC = existing.consts.get(r) ?? null
      const incC = incoming.consts.get(r) ?? null
      if (prevC !== incC && prevC !== null) {
        existing.consts.set(r, null)
        changed = true
      }
      const prevE = existing.exprs.get(r)!
      const incE = incoming.exprs.get(r)!
      if (
        !preLoopExprEqual(prevE, incE) &&
        !(prevE.kind === 'reg' && prevE.reg === r)
      ) {
        existing.exprs.set(r, { kind: 'reg', reg: r })
        changed = true
      }
    }
    for (const r of [...existing.derefs]) {
      if (!incoming.derefs.has(r)) {
        existing.derefs.delete(r)
        changed = true
      }
    }
    for (const r of [...existing.startRegs]) {
      if (!incoming.startRegs.has(r)) {
        existing.startRegs.delete(r)
        changed = true
      }
    }
    for (const r of [...existing.mustStoredStart]) {
      if (!incoming.mustStoredStart.has(r)) {
        existing.mustStoredStart.delete(r)
        changed = true
      }
    }
    for (const [spc, incRec] of incoming.storeRecs.entries()) {
      const prevRec = existing.storeRecs.get(spc)
      if (prevRec === undefined) {
        existing.storeRecs.set(spc, incRec)
        changed = true
      } else {
        const nextSrcIsStart = prevRec.srcIsStart && incRec.srcIsStart
        const nextAddrExpr =
          prevRec.addrExpr !== null &&
          incRec.addrExpr !== null &&
          preLoopExprEqual(prevRec.addrExpr, incRec.addrExpr)
            ? prevRec.addrExpr
            : null
        if (
          nextSrcIsStart !== prevRec.srcIsStart ||
          (nextAddrExpr === null) !== (prevRec.addrExpr === null)
        ) {
          existing.storeRecs.set(spc, { addrExpr: nextAddrExpr, srcIsStart: nextSrcIsStart })
          changed = true
        }
      }
    }
    return changed
  }

  if (outerLoop.header === 0) {
    const allEntryConsts = new Map<number, bigint>()
    const invariantConsts = new Map<number, bigint>()
    const exprs = new Map<number, PreLoopExpr>()
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      allEntryConsts.set(r, 0n)
      exprs.set(r, { kind: 'const', value: 0n })
      if (invariantRegs.has(r)) {
        invariantConsts.set(r, 0n)
      }
    }
    return {
      allEntryConsts,
      invariantConsts,
      dereferencedRegs: new Set<number>(),
      startStateRegs: new Set<number>(),
      mustStoredStartRegs: new Set<number>(),
      preLoopStores: [],
      hasPreLoopWriteCall: false,
      exprs,
    }
  }

  stateIn[0] = makeInitialState()
  const work: number[] = [0]
  const inWork = new Set<number>([0])
  let hasPreLoopWriteCall = false

  while (work.length > 0) {
    const pc = work.shift()!
    inWork.delete(pc)
    if (pc === outerLoop.header || outerLoop.body.has(pc)) {
      continue
    }
    const curState = stateIn[pc]!
    const out = cloneState(curState)
    const inst = code[pc]!

    const assignExpr = (dst: number, candidate: PreLoopExpr): void => {
      const safeExpr: PreLoopExpr = preLoopExprRefsReg(candidate, dst)
        ? { kind: 'reg', reg: dst }
        : candidate
      invalidatePreLoopExprRefs(out.exprs, dst)
      invalidateStoreRecsForReg(out.storeRecs, dst)
      out.exprs.set(dst, safeExpr)
    }

    switch (inst.op) {
      case 'LOAD_CONST':
        out.consts.set(inst.dst, inst.value)
        assignExpr(inst.dst, { kind: 'const', value: inst.value })
        out.derefs.delete(inst.dst)
        out.startRegs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        break
      case 'MOV': {
        if (inst.dst === inst.src) {
          break
        }
        out.consts.set(inst.dst, curState.consts.get(inst.src) ?? null)
        assignExpr(inst.dst, curState.exprs.get(inst.src)!)
        if (curState.derefs.has(inst.src)) {
          out.derefs.add(inst.dst)
        } else {
          out.derefs.delete(inst.dst)
        }
        if (curState.startRegs.has(inst.src)) {
          out.startRegs.add(inst.dst)
        } else {
          out.startRegs.delete(inst.dst)
        }
        if (curState.mustStoredStart.has(inst.src)) {
          out.mustStoredStart.add(inst.dst)
        } else {
          out.mustStoredStart.delete(inst.dst)
        }
        break
      }
      case 'ADD': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        const ea = curState.exprs.get(inst.a)!
        const eb = curState.exprs.get(inst.b)!
        let nextExpr: PreLoopExpr = { kind: 'reg', reg: inst.dst }
        if (va !== null && vb !== null && isWithinVmWordBounds(va + vb)) {
          out.consts.set(inst.dst, va + vb)
          nextExpr = { kind: 'const', value: va + vb }
        } else {
          out.consts.set(inst.dst, null)
          if (vb === 0n) {
            nextExpr = ea
          } else if (va === 0n) {
            nextExpr = eb
          } else if (ea.kind === 'mul' && eb.kind === 'reg') {
            nextExpr = {
              kind: 'affine',
              baseReg: eb.reg,
              indexReg: ea.factorReg,
              stride: ea.scale,
            }
          } else if (eb.kind === 'mul' && ea.kind === 'reg') {
            nextExpr = {
              kind: 'affine',
              baseReg: ea.reg,
              indexReg: eb.factorReg,
              stride: eb.scale,
            }
          } else if (ea.kind === 'mul' && eb.kind === 'const' && inst.b !== inst.dst) {
            nextExpr = {
              kind: 'affine',
              baseReg: inst.b,
              indexReg: ea.factorReg,
              stride: ea.scale,
            }
          } else if (eb.kind === 'mul' && ea.kind === 'const' && inst.a !== inst.dst) {
            nextExpr = {
              kind: 'affine',
              baseReg: inst.a,
              indexReg: eb.factorReg,
              stride: eb.scale,
            }
          } else if (ea.kind === 'reg' && vb !== null && vb >= 0n) {
            nextExpr = { kind: 'offset', baseReg: ea.reg, offset: vb }
          } else if (eb.kind === 'reg' && va !== null && va >= 0n) {
            nextExpr = { kind: 'offset', baseReg: eb.reg, offset: va }
          } else if (
            ea.kind === 'offset' &&
            vb !== null &&
            vb >= 0n &&
            isWithinVmWordBounds(ea.offset + vb)
          ) {
            nextExpr = { kind: 'offset', baseReg: ea.baseReg, offset: ea.offset + vb }
          } else if (
            eb.kind === 'offset' &&
            va !== null &&
            va >= 0n &&
            isWithinVmWordBounds(eb.offset + va)
          ) {
            nextExpr = { kind: 'offset', baseReg: eb.baseReg, offset: eb.offset + va }
          } else if (ea.kind === 'affine' && vb !== null && vb >= 0n) {
            nextExpr = { kind: 'offset', baseReg: inst.a, offset: vb }
          } else if (eb.kind === 'affine' && va !== null && va >= 0n) {
            nextExpr = { kind: 'offset', baseReg: inst.b, offset: va }
          }
        }
        assignExpr(inst.dst, nextExpr)
        out.derefs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        if ((curState.startRegs.has(inst.a) && vb === 0n) || (curState.startRegs.has(inst.b) && va === 0n)) {
          out.startRegs.add(inst.dst)
        } else {
          out.startRegs.delete(inst.dst)
        }
        break
      }
      case 'SUB': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        if (va !== null && vb !== null && isWithinVmWordBounds(va - vb)) {
          out.consts.set(inst.dst, va - vb)
          assignExpr(inst.dst, { kind: 'const', value: va - vb })
        } else {
          out.consts.set(inst.dst, null)
          assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        }
        out.derefs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        if (curState.startRegs.has(inst.a) && vb === 0n) {
          out.startRegs.add(inst.dst)
        } else {
          out.startRegs.delete(inst.dst)
        }
        break
      }
      case 'MUL': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        const ea = curState.exprs.get(inst.a)!
        const eb = curState.exprs.get(inst.b)!
        let nextExpr: PreLoopExpr = { kind: 'reg', reg: inst.dst }
        if (va !== null && vb !== null && isWithinVmWordBounds(va * vb)) {
          out.consts.set(inst.dst, va * vb)
          nextExpr = { kind: 'const', value: va * vb }
        } else {
          out.consts.set(inst.dst, null)
          if (ea.kind === 'reg' && vb !== null && vb > 0n) {
            nextExpr = { kind: 'mul', factorReg: ea.reg, scale: vb }
          } else if (eb.kind === 'reg' && va !== null && va > 0n) {
            nextExpr = { kind: 'mul', factorReg: eb.reg, scale: va }
          }
        }
        assignExpr(inst.dst, nextExpr)
        out.derefs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        if ((curState.startRegs.has(inst.a) && vb === 1n) || (curState.startRegs.has(inst.b) && va === 1n)) {
          out.startRegs.add(inst.dst)
        } else {
          out.startRegs.delete(inst.dst)
        }
        break
      }
      case 'DIV_FLOOR': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        if (va !== null && vb !== null && vb !== 0n) {
          const q = divFloorBigInt(va, vb)
          if (isWithinVmWordBounds(q)) {
            out.consts.set(inst.dst, q)
            assignExpr(inst.dst, { kind: 'const', value: q })
          } else {
            out.consts.set(inst.dst, null)
            assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
          }
        } else {
          out.consts.set(inst.dst, null)
          assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        }
        out.derefs.delete(inst.dst)
        out.startRegs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        break
      }
      case 'MOD_POS': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        if (va !== null && vb !== null && vb !== 0n) {
          const rem = modPosBigInt(va, vb)
          if (isWithinVmWordBounds(rem)) {
            out.consts.set(inst.dst, rem)
            assignExpr(inst.dst, { kind: 'const', value: rem })
          } else {
            out.consts.set(inst.dst, null)
            assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
          }
        } else {
          out.consts.set(inst.dst, null)
          assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        }
        out.derefs.delete(inst.dst)
        out.startRegs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        break
      }
      case 'CMP_EQ': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        if (va !== null && vb !== null) {
          const v = va === vb ? 1n : 0n
          out.consts.set(inst.dst, v)
          assignExpr(inst.dst, { kind: 'const', value: v })
        } else {
          out.consts.set(inst.dst, null)
          assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        }
        out.derefs.delete(inst.dst)
        out.startRegs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        break
      }
      case 'CMP_LT': {
        const va = curState.consts.get(inst.a) ?? null
        const vb = curState.consts.get(inst.b) ?? null
        if (va !== null && vb !== null) {
          const v = va < vb ? 1n : 0n
          out.consts.set(inst.dst, v)
          assignExpr(inst.dst, { kind: 'const', value: v })
        } else {
          out.consts.set(inst.dst, null)
          assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        }
        out.derefs.delete(inst.dst)
        out.startRegs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        break
      }
      case 'LOAD_MEM': {
        out.derefs.add(inst.addrReg)
        out.consts.set(inst.dst, null)
        assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        out.derefs.delete(inst.dst)
        out.startRegs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        break
      }
      case 'STORE_MEM': {
        out.derefs.add(inst.addrReg)
        const e = curState.exprs.get(inst.addrReg) ?? { kind: 'reg' as const, reg: inst.addrReg }
        const storeAddrExpr: PreLoopExpr =
          e.kind === 'affine' ? { kind: 'reg', reg: inst.addrReg } : e
        out.storeRecs.set(pc, {
          addrExpr: storeAddrExpr,
          srcIsStart: curState.startRegs.has(inst.src),
        })
        if (curState.startRegs.has(inst.src)) {
          out.mustStoredStart.add(inst.addrReg)
        } else {
          const addrExpr = curState.exprs.get(inst.addrReg)
          const addrConst = curState.consts.get(inst.addrReg) ?? null
          for (const r of [...out.mustStoredStart]) {
            const rConst = curState.consts.get(r) ?? null
            const provablyDisjoint =
              (addrExpr !== undefined &&
                addrExpr.kind === 'offset' &&
                addrExpr.baseReg === r &&
                addrExpr.offset !== 0n) ||
              (addrConst !== null && rConst !== null && addrConst !== rConst)
            if (!provablyDisjoint) {
              out.mustStoredStart.delete(r)
            }
          }
        }
        break
      }
      case 'CALL': {
        if (callWritesMemory.has(inst.target)) {
          hasPreLoopWriteCall = true
          out.mustStoredStart.clear()
        }
        const clobber = callClobbers.get(inst.target) ?? 0
        for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
          if ((clobber & (1 << r)) !== 0) {
            out.consts.set(r, null)
            invalidatePreLoopExprRefs(out.exprs, r)
            invalidateStoreRecsForReg(out.storeRecs, r)
            out.exprs.set(r, { kind: 'reg', reg: r })
            out.derefs.delete(r)
            out.startRegs.delete(r)
            out.mustStoredStart.delete(r)
          }
        }
        break
      }
      case 'SYSCALL': {
        out.consts.set(inst.dst, null)
        assignExpr(inst.dst, { kind: 'reg', reg: inst.dst })
        out.derefs.delete(inst.dst)
        out.mustStoredStart.delete(inst.dst)
        if (inst.syscall === 'SYS_START_STATE') {
          out.startRegs.add(inst.dst)
        } else {
          out.startRegs.delete(inst.dst)
        }
        break
      }
      default: {
        const w = instructionWriteReg(inst)
        if (w !== null) {
          out.consts.set(w, null)
          assignExpr(w, { kind: 'reg', reg: w })
          out.derefs.delete(w)
          out.startRegs.delete(w)
          out.mustStoredStart.delete(w)
        }
        break
      }
    }

    const propagatePreLoop = (nxt: number, state: PreLoopState): void => {
      if (nxt === outerLoop.header) {
        mergeInto(outerLoop.header, state)
      } else if (!outerLoop.body.has(nxt)) {
        if (mergeInto(nxt, state) && !inWork.has(nxt)) {
          work.push(nxt)
          inWork.add(nxt)
        }
      }
    }

    if (inst.op === 'CALL') {
      // 8A: Propagate unclobbered curState into CALL target (catching CALL outer_loop or
      // CALL helper -> outer_loop) IN ADDITION to propagating clobbered out into pc + 1.
      propagatePreLoop(inst.target, curState)
      if (pc + 1 < n) {
        propagatePreLoop(pc + 1, out)
      }
    } else {
      const nextPcs = instructionCfgSuccessors(code, pc)
      for (let i = 0; i < nextPcs.length; i += 1) {
        propagatePreLoop(nextPcs[i]!, out)
      }
    }
  }

  const headerState = stateIn[outerLoop.header]
  const allEntryConsts = new Map<number, bigint>()
  const invariantConsts = new Map<number, bigint>()
  const dereferencedRegs = new Set<number>()
  const startStateRegs = new Set<number>()
  const mustStoredStartRegs = new Set<number>()
  const exprs = new Map<number, PreLoopExpr>()
  if (headerState !== null && headerState !== undefined) {
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      const v = headerState.consts.get(r) ?? null
      if (v !== null) {
        allEntryConsts.set(r, v)
        if (invariantRegs.has(r)) {
          invariantConsts.set(r, v)
        }
      }
      const e = headerState.exprs.get(r)
      if (e !== undefined) {
        exprs.set(r, e)
      }
      if (invariantRegs.has(r) && headerState.derefs.has(r)) {
        dereferencedRegs.add(r)
      }
      if (invariantRegs.has(r) && headerState.startRegs.has(r)) {
        startStateRegs.add(r)
      }
      if (invariantRegs.has(r) && headerState.mustStoredStart.has(r)) {
        mustStoredStartRegs.add(r)
      }
    }
  }
  const preLoopStores: PreLoopStoreRecord[] =
    headerState !== null && headerState !== undefined ? [...headerState.storeRecs.values()] : []
  return {
    allEntryConsts,
    invariantConsts,
    dereferencedRegs,
    startStateRegs,
    mustStoredStartRegs,
    preLoopStores,
    hasPreLoopWriteCall,
    exprs,
  }
}

type VisitedIndexBound =
  | { readonly kind: 'reg'; readonly reg: number }
  | { readonly kind: 'const'; readonly value: bigint }

interface VisitedTableLayout {
  readonly addrReg: number
  readonly base:
    | { readonly kind: 'reg'; readonly reg: number }
    | { readonly kind: 'const'; readonly value: bigint }
  readonly stride:
    | { readonly kind: 'one' }
    | { readonly kind: 'reg'; readonly reg: number }
    | { readonly kind: 'const'; readonly value: bigint }
  readonly strideConst: bigint | undefined
  readonly boundReg: number | null
  readonly disjointBoundReg: number | null
  readonly stateIndexBound: VisitedIndexBound | null
  readonly canSpliceVisited: boolean
  readonly mulPc: number
  readonly originPc: number
  readonly checkPc: number
  readonly afterCheckPc: number
  readonly markPc: number
  readonly reachableWithoutMark: ReadonlySet<number>
  readonly outerLoopStateIn: ReadonlyMap<number, readonly LoopAddrFact[]>
}

type LoopAddrFact =
  | { readonly kind: 'const'; readonly value: bigint }
  | { readonly kind: 'cur_offset'; readonly offset: bigint }
  | { readonly kind: 'cur_aux' }
  | { readonly kind: 'ge_bound' }
  | { readonly kind: 'nonneg' }
  | { readonly kind: 'unknown' }

function loopAddrFactEqual(a: LoopAddrFact, b: LoopAddrFact): boolean {
  if (a.kind !== b.kind) {
    return false
  }
  if (a.kind === 'const') {
    return a.value === (b as { readonly kind: 'const'; readonly value: bigint }).value
  }
  if (a.kind === 'cur_offset') {
    return a.offset === (b as { readonly kind: 'cur_offset'; readonly offset: bigint }).offset
  }
  return true
}

/**
 * Sound fixpoint non-aliasing proof over `outerLoop.body`:
 * Verifies that:
 * 1. No `CALL` inside `outerLoop.body` transitively executes `STORE_MEM`.
 * 2. At `markPc`, `addrReg` provably holds offset `0` of the current state's visited record.
 * 3. Every other `STORE_MEM` inside `outerLoop.body` is statically proved NOT to alias slot
 *    offset `0` of the visited table — either writing to an auxiliary field `addrReg + k`
 *    with `1 <= k < stride`, or writing to the disjoint queue/heap region `>= disjointBoundReg`.
 */
function verifyOuterLoopVisitedMonotonicity(options: {
  readonly code: readonly VmInstruction[]
  readonly outerLoop: VmNaturalLoop
  readonly callClobbers: ReadonlyMap<number, number>
  readonly callWritesMemory: ReadonlySet<number>
  readonly preLoop: PreLoopEntryFacts
  readonly originPc: number
  readonly originReg: number
  readonly addrReg: number
  readonly markPc: number
  readonly strideConst: bigint | undefined
  readonly disjointBoundReg: number | null
  readonly disjointBoundNonNeg: boolean
}): { readonly ok: boolean; readonly stateIn: ReadonlyMap<number, readonly LoopAddrFact[]> } {
  const emptyState = new Map<number, readonly LoopAddrFact[]>()
  const {
    code,
    outerLoop,
    callClobbers,
    callWritesMemory,
    preLoop,
    originPc,
    originReg,
    addrReg,
    markPc,
    strideConst,
    disjointBoundReg,
    disjointBoundNonNeg,
  } = options

  for (const pc of outerLoop.body) {
    const inst = code[pc]!
    if (inst.op === 'CALL' && callWritesMemory.has(inst.target)) {
      return { ok: false, stateIn: emptyState }
    }
  }

  const boundConst =
    disjointBoundReg !== null ? preLoop.invariantConsts.get(disjointBoundReg) : undefined

  const isSafeAuxOffset = (offset: bigint): boolean =>
    strideConst !== undefined && offset >= 1n && offset < strideConst

  const isFactGeBound = (f: LoopAddrFact): boolean =>
    f.kind === 'ge_bound' ||
    (f.kind === 'const' && boundConst !== undefined && f.value >= boundConst)

  const isFactNonNeg = (f: LoopAddrFact): boolean =>
    f.kind === 'nonneg' ||
    (f.kind === 'const' && f.value >= 0n) ||
    (f.kind === 'ge_bound' && disjointBoundNonNeg)

  const isFactAux = (f: LoopAddrFact): boolean =>
    f.kind === 'cur_aux' || (f.kind === 'cur_offset' && isSafeAuxOffset(f.offset))

  const isFactSafeStoreAddr = (f: LoopAddrFact): boolean =>
    isFactAux(f) || isFactGeBound(f)

  const joinFact = (a: LoopAddrFact, b: LoopAddrFact): LoopAddrFact => {
    if (loopAddrFactEqual(a, b)) {
      return a
    }
    if (a.kind === 'unknown' || b.kind === 'unknown') {
      return { kind: 'unknown' }
    }
    if (isFactGeBound(a) && isFactGeBound(b)) {
      return { kind: 'ge_bound' }
    }
    if (isFactAux(a) && isFactAux(b)) {
      return { kind: 'cur_aux' }
    }
    if (isFactNonNeg(a) && isFactNonNeg(b)) {
      return { kind: 'nonneg' }
    }
    return { kind: 'unknown' }
  }

  const initialHeaderState: LoopAddrFact[] = new Array<LoopAddrFact>(NUM_VM_REGISTERS)
  for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
    if (disjointBoundReg !== null && r === disjointBoundReg) {
      initialHeaderState[r] = { kind: 'ge_bound' }
      continue
    }
    if (disjointBoundReg !== null) {
      const e = preLoop.exprs.get(r)
      if (
        e !== undefined &&
        ((e.kind === 'reg' && e.reg === disjointBoundReg) ||
          (e.kind === 'offset' && e.baseReg === disjointBoundReg && e.offset >= 0n))
      ) {
        initialHeaderState[r] = { kind: 'ge_bound' }
        continue
      }
    }
    const c = preLoop.allEntryConsts.get(r)
    if (c !== undefined) {
      initialHeaderState[r] = { kind: 'const', value: c }
    } else {
      initialHeaderState[r] = { kind: 'unknown' }
    }
  }

  const stateIn = new Map<number, LoopAddrFact[]>()
  stateIn.set(outerLoop.header, [...initialHeaderState])
  const work: number[] = [outerLoop.header]
  const inWork = new Set<number>([outerLoop.header])

  const mergeInto = (targetPc: number, incoming: readonly LoopAddrFact[]): boolean => {
    const existing = stateIn.get(targetPc)
    if (existing === undefined) {
      stateIn.set(targetPc, [...incoming])
      return true
    }
    let changed = false
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      const joined = joinFact(existing[r]!, incoming[r]!)
      if (!loopAddrFactEqual(existing[r]!, joined)) {
        existing[r] = joined
        changed = true
      }
    }
    return changed
  }

  while (work.length > 0) {
    const pc = work.shift()!
    inWork.delete(pc)
    const curState = stateIn.get(pc)!
    const out = [...curState]
    const inst = code[pc]!

    switch (inst.op) {
      case 'LOAD_CONST':
        out[inst.dst] = { kind: 'const', value: inst.value }
        break
      case 'MOV':
        out[inst.dst] = curState[inst.src]!
        break
      case 'ADD': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const' && isWithinVmWordBounds(fa.value + fb.value)) {
          out[inst.dst] = { kind: 'const', value: fa.value + fb.value }
        } else if (
          fa.kind === 'cur_offset' &&
          fb.kind === 'const' &&
          isWithinVmWordBounds(fa.offset + fb.value)
        ) {
          out[inst.dst] = { kind: 'cur_offset', offset: fa.offset + fb.value }
        } else if (
          fb.kind === 'cur_offset' &&
          fa.kind === 'const' &&
          isWithinVmWordBounds(fb.offset + fa.value)
        ) {
          out[inst.dst] = { kind: 'cur_offset', offset: fb.offset + fa.value }
        } else if (
          (isFactGeBound(fa) && isFactNonNeg(fb)) ||
          (isFactGeBound(fb) && isFactNonNeg(fa))
        ) {
          out[inst.dst] = { kind: 'ge_bound' }
        } else if (isFactNonNeg(fa) && isFactNonNeg(fb)) {
          out[inst.dst] = { kind: 'nonneg' }
        } else {
          out[inst.dst] = { kind: 'unknown' }
        }
        break
      }
      case 'SUB': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const' && isWithinVmWordBounds(fa.value - fb.value)) {
          out[inst.dst] = { kind: 'const', value: fa.value - fb.value }
        } else if (
          fa.kind === 'cur_offset' &&
          fb.kind === 'const' &&
          isWithinVmWordBounds(fa.offset - fb.value)
        ) {
          out[inst.dst] = { kind: 'cur_offset', offset: fa.offset - fb.value }
        } else if (fb.kind === 'const' && fb.value === 0n) {
          out[inst.dst] = fa
        } else {
          out[inst.dst] = { kind: 'unknown' }
        }
        break
      }
      case 'MUL': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const' && isWithinVmWordBounds(fa.value * fb.value)) {
          out[inst.dst] = { kind: 'const', value: fa.value * fb.value }
        } else if (
          (fa.kind === 'const' && fa.value === 0n) ||
          (fb.kind === 'const' && fb.value === 0n)
        ) {
          out[inst.dst] = { kind: 'const', value: 0n }
        } else if (fa.kind === 'const' && fa.value === 1n) {
          out[inst.dst] = fb
        } else if (fb.kind === 'const' && fb.value === 1n) {
          out[inst.dst] = fa
        } else if (isFactNonNeg(fa) && isFactNonNeg(fb)) {
          out[inst.dst] = { kind: 'nonneg' }
        } else {
          out[inst.dst] = { kind: 'unknown' }
        }
        break
      }
      case 'DIV_FLOOR': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const' && fb.value !== 0n) {
          const q = divFloorBigInt(fa.value, fb.value)
          out[inst.dst] = isWithinVmWordBounds(q) ? { kind: 'const', value: q } : { kind: 'unknown' }
        } else if (isFactNonNeg(fa) && fb.kind === 'const' && fb.value > 0n) {
          out[inst.dst] = { kind: 'nonneg' }
        } else {
          out[inst.dst] = { kind: 'unknown' }
        }
        break
      }
      case 'MOD_POS': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const' && fb.value !== 0n) {
          const r = modPosBigInt(fa.value, fb.value)
          out[inst.dst] = isWithinVmWordBounds(r) ? { kind: 'const', value: r } : { kind: 'unknown' }
        } else if (fb.kind === 'const' && fb.value > 0n) {
          out[inst.dst] = { kind: 'nonneg' }
        } else {
          out[inst.dst] = { kind: 'unknown' }
        }
        break
      }
      case 'CMP_EQ': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const') {
          out[inst.dst] = { kind: 'const', value: fa.value === fb.value ? 1n : 0n }
        } else {
          out[inst.dst] = { kind: 'nonneg' }
        }
        break
      }
      case 'CMP_LT': {
        const fa = curState[inst.a]!
        const fb = curState[inst.b]!
        if (fa.kind === 'const' && fb.kind === 'const') {
          out[inst.dst] = { kind: 'const', value: fa.value < fb.value ? 1n : 0n }
        } else {
          out[inst.dst] = { kind: 'nonneg' }
        }
        break
      }
      case 'CALL': {
        const mask = callClobbers.get(inst.target) ?? 0
        for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
          if ((mask & (1 << r)) !== 0) {
            out[r] = { kind: 'unknown' }
          }
        }
        break
      }
      default: {
        const w = instructionWriteReg(inst)
        if (w !== null) {
          out[w] = { kind: 'unknown' }
        }
        break
      }
    }

    if (pc === originPc) {
      out[originReg] = { kind: 'cur_offset', offset: 0n }
    }

    let nextPcs: readonly number[]
    if (inst.op === 'CALL') {
      nextPcs = pc + 1 < code.length ? [pc + 1] : []
    } else {
      nextPcs = instructionCfgSuccessors(code, pc)
    }
    for (let i = 0; i < nextPcs.length; i += 1) {
      const nxt = nextPcs[i]!
      if (outerLoop.body.has(nxt)) {
        if (mergeInto(nxt, out) && !inWork.has(nxt)) {
          work.push(nxt)
          inWork.add(nxt)
        }
      }
    }
  }

  for (const pc of outerLoop.body) {
    const inst = code[pc]!
    if (inst.op !== 'STORE_MEM') {
      continue
    }
    const inState = stateIn.get(pc)
    if (inState === undefined) {
      return { ok: false, stateIn: emptyState }
    }
    const addrFact = inState[inst.addrReg]!
    if (pc === markPc) {
      if (addrFact.kind !== 'cur_offset' || addrFact.offset !== 0n || inst.addrReg !== addrReg) {
        return { ok: false, stateIn: emptyState }
      }
    } else if (!isFactSafeStoreAddr(addrFact)) {
      return { ok: false, stateIn: emptyState }
    }
  }

  return { ok: true, stateIn }
}

/**
 * Statically proves a trap-free, overflow-free state-index upper bound before computing
 * `STATE_BASE + next * stride`, guaranteeing `0 <= next < stateIndexBound` implies
 * `0 <= STATE_BASE + next * stride < boundReg < maxMemWords` with zero `MUL`/`ADD` overflow.
 */
function resolveVisitedStateIndexBound(options: {
  readonly base:
    | { readonly kind: 'reg'; readonly reg: number }
    | { readonly kind: 'const'; readonly value: bigint }
  readonly strideConst: bigint | undefined
  readonly boundReg: number | null
  readonly invariantRegs: ReadonlySet<number>
  readonly preLoop: PreLoopEntryFacts
}): VisitedIndexBound | null {
  const { base, strideConst, boundReg, invariantRegs, preLoop } = options
  if (boundReg === null || strideConst === undefined || strideConst < 1n) {
    return null
  }
  // Require boundReg to have been dereferenced before outerLoop (proves 0 <= boundReg < maxMemWords).
  if (!preLoop.dereferencedRegs.has(boundReg)) {
    return null
  }

  const boundExpr = preLoop.exprs.get(boundReg)
  const baseMatchesReg = (reg: number): boolean =>
    (base.kind === 'reg' && base.reg === reg) ||
    (base.kind === 'const' && preLoop.allEntryConsts.get(reg) === base.value)

  // Case A: boundReg = baseReg + indexReg * strideConst (covers dynamic layout r8 = r7 + r7 * 4).
  if (
    boundExpr !== undefined &&
    boundExpr.kind === 'affine' &&
    boundExpr.stride === strideConst &&
    baseMatchesReg(boundExpr.baseReg) &&
    invariantRegs.has(boundExpr.indexReg)
  ) {
    const baseConst =
      base.kind === 'const' ? base.value : preLoop.allEntryConsts.get(boundExpr.baseReg)
    const baseProvenNonNeg =
      boundExpr.baseReg === boundExpr.indexReg ||
      (baseConst !== undefined && baseConst >= 0n) ||
      preLoop.dereferencedRegs.has(boundExpr.baseReg)
    if (baseProvenNonNeg) {
      return Object.freeze({ kind: 'reg', reg: boundExpr.indexReg })
    }
  }

  // Case B: constant base >= 0 and constant bound >= 0 -> exact compile-time state-index cap.
  const baseVal =
    base.kind === 'const' ? base.value : preLoop.invariantConsts.get(base.reg)
  const boundVal = preLoop.invariantConsts.get(boundReg)
  if (baseVal !== undefined && boundVal !== undefined && baseVal >= 0n && boundVal >= 0n) {
    const span = boundVal - baseVal
    const indexBoundVal = span > 0n ? divFloorBigInt(span - 1n, strideConst) + 1n : 0n
    if (isWithinVmWordBounds(indexBoundVal)) {
      return Object.freeze({ kind: 'const', value: indexBoundVal })
    }
  }

  // Case C: zero base with boundReg = indexReg * strideConst.
  if (
    baseVal === 0n &&
    boundExpr !== undefined &&
    boundExpr.kind === 'mul' &&
    boundExpr.scale === strideConst &&
    invariantRegs.has(boundExpr.factorReg)
  ) {
    return Object.freeze({ kind: 'reg', reg: boundExpr.factorReg })
  }

  return null
}

function detectVisitedTableLayout(
  code: readonly VmInstruction[],
  outerLoop: VmNaturalLoop,
  innerLoop: VmNaturalLoop,
  stepPc: number,
  curReg: number,
  invariantRegs: ReadonlySet<number>,
  preLoop: PreLoopEntryFacts,
  callClobbers: ReadonlyMap<number, number>,
  callWritesMemory: ReadonlySet<number>,
): VisitedTableLayout | null {
  // Any CALL inside outerLoop.body whose transitive body executes STORE_MEM disqualifies monotonicity.
  for (const pc of outerLoop.body) {
    const inst = code[pc]!
    if (inst.op === 'CALL' && callWritesMemory.has(inst.target)) {
      return null
    }
  }

  const jumpTargets = collectJumpTargets(code)
  const localConsts = new Map<number, bigint>(preLoop.invariantConsts)
  let curIndexBoundReg: number | null = null
  const regMulCur = new Map<
    number,
    { readonly mulPc: number; readonly strideReg: number; readonly strideConst: bigint | undefined }
  >()
  const regAddrCur = new Map<
    number,
    {
      readonly mulPc: number
      readonly originPc: number
      readonly originReg: number
      readonly strideReg: number | null
      readonly strideConst: bigint | undefined
      readonly baseReg: number
      readonly baseConst: bigint | undefined
      boundReg: number | null
    }
  >()

  const clearCurDerivedState = (): void => {
    regMulCur.clear()
    regAddrCur.clear()
    curIndexBoundReg = null
  }

  for (let pc = outerLoop.header; pc < innerLoop.header; pc += 1) {
    if (!outerLoop.body.has(pc) || innerLoop.body.has(pc)) {
      continue
    }
    if (pc !== outerLoop.header && jumpTargets.has(pc)) {
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        if (!invariantRegs.has(r)) {
          localConsts.delete(r)
        }
      }
      clearCurDerivedState()
    }

    const inst = code[pc]!
    switch (inst.op) {
      case 'LOAD_CONST':
        localConsts.set(inst.dst, inst.value)
        if (inst.dst === curReg) {
          clearCurDerivedState()
        } else {
          regMulCur.delete(inst.dst)
          regAddrCur.delete(inst.dst)
        }
        break
      case 'MOV': {
        if (inst.dst === inst.src) {
          break
        }
        const c = localConsts.get(inst.src)
        if (c !== undefined) {
          localConsts.set(inst.dst, c)
        } else {
          localConsts.delete(inst.dst)
        }
        if (inst.dst === curReg) {
          clearCurDerivedState()
        } else {
          const m = regMulCur.get(inst.src)
          if (m !== undefined) {
            regMulCur.set(inst.dst, m)
          } else {
            regMulCur.delete(inst.dst)
          }
          const a = regAddrCur.get(inst.src)
          if (a !== undefined) {
            regAddrCur.set(inst.dst, { ...a })
          } else {
            regAddrCur.delete(inst.dst)
          }
        }
        break
      }
      case 'MUL': {
        const isACur = inst.a === curReg
        const isBCur = inst.b === curReg
        const cA = localConsts.get(inst.a)
        const cB = localConsts.get(inst.b)
        if (cA !== undefined && cB !== undefined && isWithinVmWordBounds(cA * cB)) {
          localConsts.set(inst.dst, cA * cB)
        } else {
          localConsts.delete(inst.dst)
        }
        if (inst.dst === curReg) {
          clearCurDerivedState()
        } else {
          if (isACur) {
            regMulCur.set(inst.dst, { mulPc: pc, strideReg: inst.b, strideConst: cB })
          } else if (isBCur) {
            regMulCur.set(inst.dst, { mulPc: pc, strideReg: inst.a, strideConst: cA })
          } else {
            regMulCur.delete(inst.dst)
          }
          regAddrCur.delete(inst.dst)
        }
        break
      }
      case 'ADD': {
        const mulA = regMulCur.get(inst.a)
        const mulB = regMulCur.get(inst.b)
        const cA = localConsts.get(inst.a)
        const cB = localConsts.get(inst.b)
        if (cA !== undefined && cB !== undefined && isWithinVmWordBounds(cA + cB)) {
          localConsts.set(inst.dst, cA + cB)
        } else {
          localConsts.delete(inst.dst)
        }
        if (inst.dst === curReg) {
          clearCurDerivedState()
        } else {
          if (mulA !== undefined) {
            regAddrCur.set(inst.dst, {
              mulPc: mulA.mulPc,
              originPc: pc,
              originReg: inst.dst,
              strideReg: mulA.strideReg,
              strideConst: mulA.strideConst,
              baseReg: inst.b,
              baseConst: cB,
              boundReg: null,
            })
          } else if (mulB !== undefined) {
            regAddrCur.set(inst.dst, {
              mulPc: mulB.mulPc,
              originPc: pc,
              originReg: inst.dst,
              strideReg: mulB.strideReg,
              strideConst: mulB.strideConst,
              baseReg: inst.a,
              baseConst: cA,
              boundReg: null,
            })
          } else if (inst.a === curReg) {
            regAddrCur.set(inst.dst, {
              mulPc: pc,
              originPc: pc,
              originReg: inst.dst,
              strideReg: null,
              strideConst: 1n,
              baseReg: inst.b,
              baseConst: cB,
              boundReg: null,
            })
          } else if (inst.b === curReg) {
            regAddrCur.set(inst.dst, {
              mulPc: pc,
              originPc: pc,
              originReg: inst.dst,
              strideReg: null,
              strideConst: 1n,
              baseReg: inst.a,
              baseConst: cA,
              boundReg: null,
            })
          } else {
            regAddrCur.delete(inst.dst)
          }
          regMulCur.delete(inst.dst)
        }
        break
      }
      case 'CMP_LT': {
        const addrInfo = regAddrCur.get(inst.a)
        if (
          addrInfo !== undefined &&
          invariantRegs.has(inst.b) &&
          pc + 1 < innerLoop.header
        ) {
          const nxt = code[pc + 1]!
          if (nxt.op === 'JZ' && nxt.cond === inst.dst && nxt.target === outerLoop.header) {
            addrInfo.boundReg = inst.b
          }
        } else if (
          inst.a === curReg &&
          invariantRegs.has(inst.b) &&
          pc + 1 < innerLoop.header
        ) {
          const nxt = code[pc + 1]!
          if (nxt.op === 'JZ' && nxt.cond === inst.dst && nxt.target === outerLoop.header) {
            curIndexBoundReg = inst.b
          }
        }
        localConsts.delete(inst.dst)
        if (inst.dst === curReg) {
          clearCurDerivedState()
        } else {
          regMulCur.delete(inst.dst)
          regAddrCur.delete(inst.dst)
        }
        break
      }
      case 'CALL': {
        const mask = callClobbers.get(inst.target) ?? 0
        let clobberedCur = false
        for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
          if ((mask & (1 << r)) !== 0) {
            localConsts.delete(r)
            regMulCur.delete(r)
            regAddrCur.delete(r)
            if (r === curReg) {
              clobberedCur = true
            }
          }
        }
        if (clobberedCur) {
          clearCurDerivedState()
        }
        break
      }
      case 'LOAD_MEM': {
        const addrInfo = regAddrCur.get(inst.addrReg)
        const addrReg = inst.addrReg
        const flagReg = inst.dst
        localConsts.delete(flagReg)
        if (flagReg === curReg) {
          clearCurDerivedState()
          break
        }
        regMulCur.delete(flagReg)
        regAddrCur.delete(flagReg)
        if (addrInfo === undefined) {
          break
        }
        // Verify skip-if-visited branch right after LOAD_MEM with zero jump targets inside
        // [checkPc + 1 .. afterCheckPc] so no edge can jump past LOAD_MEM or its skip branch.
        let afterCheckPc = -1
        if (pc + 1 < innerLoop.header && !jumpTargets.has(pc + 1)) {
          const b1 = code[pc + 1]!
          if (
            b1.op === 'JNZ' &&
            b1.cond === flagReg &&
            b1.target === outerLoop.header &&
            !jumpTargets.has(pc + 2)
          ) {
            afterCheckPc = pc + 2
          } else if (
            b1.op === 'CMP_EQ' &&
            pc + 2 < innerLoop.header &&
            !jumpTargets.has(pc + 2) &&
            !jumpTargets.has(pc + 3) &&
            ((b1.a === flagReg && localConsts.get(b1.b) === 0n) ||
              (b1.b === flagReg && localConsts.get(b1.a) === 0n))
          ) {
            const b2 = code[pc + 2]!
            if (b2.op === 'JZ' && b2.cond === b1.dst && b2.target === outerLoop.header) {
              afterCheckPc = pc + 3
            }
          }
        }
        if (afterCheckPc < 0) {
          break
        }

        // Verify straight-line curReg visited mark (STORE_MEM [addrReg], nonZeroConst) before innerLoop
        const scanConsts = new Map<number, bigint>(localConsts)
        let markPc = -1
        for (let k = afterCheckPc; k < innerLoop.header; k += 1) {
          if (jumpTargets.has(k)) {
            break
          }
          const si = code[k]!
          if (si.op === 'STORE_MEM' && si.addrReg === addrReg) {
            const markVal = scanConsts.get(si.src)
            if (markVal !== undefined && markVal !== 0n) {
              markPc = k
            }
            break
          }
          if (
            si.op === 'JMP' ||
            si.op === 'JZ' ||
            si.op === 'JNZ' ||
            si.op === 'CALL' ||
            si.op === 'RET' ||
            si.op === 'HALT'
          ) {
            break
          }
          const sw = instructionWriteReg(si)
          if (sw === addrReg || sw === curReg) {
            break
          }
          if (si.op === 'LOAD_CONST') {
            scanConsts.set(si.dst, si.value)
          } else if (sw !== null) {
            scanConsts.delete(sw)
          }
        }
        if (markPc < 0) {
          break
        }

        // True CFG dominance check: BFS from outerLoop.header over outerLoop.body \ {markPc}
        // requiring that neither innerLoop.header nor stepPc is reachable without passing markPc.
        const reachableWithoutMark = new Set<number>()
        if (outerLoop.header !== markPc) {
          reachableWithoutMark.add(outerLoop.header)
          const domQueue: number[] = [outerLoop.header]
          let domHead = 0
          while (domHead < domQueue.length) {
            const curPc = domQueue[domHead]!
            domHead += 1
            const di = code[curPc]!
            const succs =
              di.op === 'CALL'
                ? curPc + 1 < code.length
                  ? [curPc + 1]
                  : []
                : instructionCfgSuccessors(code, curPc)
            for (let i = 0; i < succs.length; i += 1) {
              const nxt = succs[i]!
              if (nxt !== markPc && outerLoop.body.has(nxt) && !reachableWithoutMark.has(nxt)) {
                reachableWithoutMark.add(nxt)
                domQueue.push(nxt)
              }
            }
          }
        }
        if (reachableWithoutMark.has(innerLoop.header) || reachableWithoutMark.has(stepPc)) {
          break
        }

        // Verify curReg is NEVER modified (directly or via CALL clobber) from min(mulPc, originPc)
        // along any path inside outerLoop.body before returning to outerLoop.header (including innerLoop).
        const curStartPc = addrInfo.mulPc < addrInfo.originPc ? addrInfo.mulPc : addrInfo.originPc
        const postCurSeen = new Set<number>([curStartPc])
        const postCurQueue: number[] = [curStartPc]
        let postCurHead = 0
        let curPreserved = true
        while (postCurHead < postCurQueue.length) {
          const cp = postCurQueue[postCurHead]!
          postCurHead += 1
          const ci = code[cp]!
          if (instructionWriteReg(ci) === curReg) {
            curPreserved = false
            break
          }
          if (ci.op === 'CALL' && ((callClobbers.get(ci.target) ?? 0) & (1 << curReg)) !== 0) {
            curPreserved = false
            break
          }
          const succs =
            ci.op === 'CALL'
              ? cp + 1 < code.length
                ? [cp + 1]
                : []
              : instructionCfgSuccessors(code, cp)
          for (let i = 0; i < succs.length; i += 1) {
            const nxt = succs[i]!
            if (nxt !== outerLoop.header && outerLoop.body.has(nxt) && !postCurSeen.has(nxt)) {
              postCurSeen.add(nxt)
              postCurQueue.push(nxt)
            }
          }
        }
        if (!curPreserved) {
          break
        }

        let base:
          | { readonly kind: 'reg'; readonly reg: number }
          | { readonly kind: 'const'; readonly value: bigint }
          | null = null
        if (invariantRegs.has(addrInfo.baseReg)) {
          base = { kind: 'reg', reg: addrInfo.baseReg }
        } else if (addrInfo.baseConst !== undefined) {
          base = { kind: 'const', value: addrInfo.baseConst }
        }

        let stride:
          | { readonly kind: 'one' }
          | { readonly kind: 'reg'; readonly reg: number }
          | { readonly kind: 'const'; readonly value: bigint }
          | null = null
        let strideConst: bigint | undefined
        if (addrInfo.strideReg === null) {
          stride = { kind: 'one' }
          strideConst = 1n
        } else if (invariantRegs.has(addrInfo.strideReg)) {
          stride = { kind: 'reg', reg: addrInfo.strideReg }
          strideConst = preLoop.invariantConsts.get(addrInfo.strideReg) ?? addrInfo.strideConst
        } else if (addrInfo.strideConst !== undefined && addrInfo.strideConst > 0n) {
          stride = { kind: 'const', value: addrInfo.strideConst }
          strideConst = addrInfo.strideConst
        }

        if (base === null || stride === null) {
          break
        }

        // Determine a statically proved disjoint queue/heap lower bound for monotonicity verification.
        let disjointBoundReg: number | null = null
        let disjointBoundNonNeg = false
        if (addrInfo.boundReg !== null) {
          disjointBoundReg = addrInfo.boundReg
          disjointBoundNonNeg =
            preLoop.dereferencedRegs.has(addrInfo.boundReg) ||
            (preLoop.invariantConsts.get(addrInfo.boundReg) ?? -1n) >= 0n
        } else if (curIndexBoundReg !== null && strideConst !== undefined && strideConst >= 1n) {
          // If outer_loop guards cur < curIndexBoundReg and an invariant register q holds
          // base + curIndexBoundReg * strideConst, then every visited record for cur lies < q.
          for (const [qReg, qExpr] of preLoop.exprs.entries()) {
            if (!invariantRegs.has(qReg)) {
              continue
            }
            if (
              qExpr.kind === 'affine' &&
              qExpr.indexReg === curIndexBoundReg &&
              qExpr.stride === strideConst &&
              ((base.kind === 'reg' && base.reg === qExpr.baseReg) ||
                (base.kind === 'const' && preLoop.allEntryConsts.get(qExpr.baseReg) === base.value))
            ) {
              disjointBoundReg = qReg
              disjointBoundNonNeg =
                preLoop.dereferencedRegs.has(qReg) ||
                (preLoop.invariantConsts.get(qReg) ?? -1n) >= 0n
              break
            }
          }
        }

        // Sound static non-aliasing monotonicity proof over outerLoop.body.
        const monotonicRes = verifyOuterLoopVisitedMonotonicity({
          code,
          outerLoop,
          callClobbers,
          callWritesMemory,
          preLoop,
          originPc: addrInfo.originPc,
          originReg: addrInfo.originReg,
          addrReg,
          markPc,
          strideConst,
          disjointBoundReg,
          disjointBoundNonNeg,
        })
        if (!monotonicRes.ok) {
          break
        }

        // Splicing visited[next] (LOAD_MEM) strictly requires boundReg !== null AND a proved
        // pre-MUL state-index bound guaranteeing 0 <= STATE_BASE + next * stride < boundReg < maxMemWords.
        const stateIndexBound = resolveVisitedStateIndexBound({
          base,
          strideConst,
          boundReg: addrInfo.boundReg,
          invariantRegs,
          preLoop,
        })
        const canSpliceVisited = addrInfo.boundReg !== null && stateIndexBound !== null

        return Object.freeze({
          addrReg,
          base,
          stride,
          strideConst,
          boundReg: addrInfo.boundReg,
          disjointBoundReg,
          stateIndexBound,
          canSpliceVisited,
          mulPc: addrInfo.mulPc,
          originPc: addrInfo.originPc,
          checkPc: pc,
          afterCheckPc,
          markPc,
          reachableWithoutMark,
          outerLoopStateIn: monotonicRes.stateIn,
        })
      }
      default: {
        const w = instructionWriteReg(inst)
        if (w !== null) {
          localConsts.delete(w)
          if (w === curReg) {
            clearCurDerivedState()
          } else {
            regMulCur.delete(w)
            regAddrCur.delete(w)
          }
        }
        break
      }
    }
  }

  return null
}

interface RegionExitEdge {
  readonly branchPc: number
  readonly target: number | null
  readonly isTaken: boolean
  readonly kind: 'edge' | 'fall_off_end' | 'halt' | 'ret'
}

/** Collects EVERY control-flow exit of `regionPcs` leaving `enclosingBody` (taken, fallthrough, fall-off-end, HALT, RET). */
function collectRegionExits(
  code: readonly VmInstruction[],
  enclosingBody: ReadonlySet<number>,
  regionPcs: ReadonlySet<number>,
): readonly RegionExitEdge[] {
  const exits: RegionExitEdge[] = []
  for (const pc of regionPcs) {
    const inst = code[pc]!
    if (inst.op === 'HALT') {
      exits.push({ branchPc: pc, target: null, isTaken: false, kind: 'halt' })
      continue
    }
    if (inst.op === 'RET') {
      exits.push({ branchPc: pc, target: null, isTaken: false, kind: 'ret' })
      continue
    }
    if (inst.op === 'JMP') {
      if (!enclosingBody.has(inst.target)) {
        exits.push({ branchPc: pc, target: inst.target, isTaken: true, kind: 'edge' })
      }
      continue
    }
    if (inst.op === 'JZ' || inst.op === 'JNZ') {
      if (!enclosingBody.has(inst.target)) {
        exits.push({ branchPc: pc, target: inst.target, isTaken: true, kind: 'edge' })
      }
      if (pc + 1 >= code.length) {
        exits.push({ branchPc: pc, target: null, isTaken: false, kind: 'fall_off_end' })
      } else if (!enclosingBody.has(pc + 1)) {
        exits.push({ branchPc: pc, target: pc + 1, isTaken: false, kind: 'edge' })
      }
      continue
    }
    // CALL or sequential instruction: fallthrough to pc + 1 (or fall-off-end).
    if (pc + 1 >= code.length) {
      exits.push({ branchPc: pc, target: null, isTaken: false, kind: 'fall_off_end' })
    } else if (!enclosingBody.has(pc + 1)) {
      exits.push({ branchPc: pc, target: pc + 1, isTaken: false, kind: 'edge' })
    }
  }
  return exits
}

type QueueAddrExpr =
  | { readonly kind: 'const'; readonly value: bigint }
  | { readonly kind: 'idx'; readonly delta: bigint }
  | { readonly kind: 'idx_mul'; readonly scale: bigint }
  | {
      readonly kind: 'slot'
      readonly baseReg: number
      readonly stride: bigint
      readonly offset: bigint
    }
  | { readonly kind: 'inv_reg'; readonly reg: number }
  | { readonly kind: 'unknown' }

function queueAddrExprEqual(a: QueueAddrExpr, b: QueueAddrExpr): boolean {
  if (a.kind !== b.kind) {
    return false
  }
  switch (a.kind) {
    case 'const':
      return a.value === (b as { readonly kind: 'const'; readonly value: bigint }).value
    case 'idx':
      return a.delta === (b as { readonly kind: 'idx'; readonly delta: bigint }).delta
    case 'idx_mul':
      return a.scale === (b as { readonly kind: 'idx_mul'; readonly scale: bigint }).scale
    case 'slot': {
      const bs = b as {
        readonly kind: 'slot'
        readonly baseReg: number
        readonly stride: bigint
        readonly offset: bigint
      }
      return a.baseReg === bs.baseReg && a.stride === bs.stride && a.offset === bs.offset
    }
    case 'inv_reg':
      return a.reg === (b as { readonly kind: 'inv_reg'; readonly reg: number }).reg
    case 'unknown':
      return true
  }
}

function stepQueueAddrExpr(
  inst: VmInstruction,
  expr: readonly QueueAddrExpr[],
  invariantRegs: ReadonlySet<number>,
  idxReg: number,
  disjointBoundReg: number | null,
): QueueAddrExpr | null {
  switch (inst.op) {
    case 'LOAD_CONST':
      return { kind: 'const', value: inst.value }
    case 'MOV':
      return expr[inst.src]!
    case 'ADD': {
      const ea = expr[inst.a]!
      const eb = expr[inst.b]!
      if (ea.kind === 'const' && eb.kind === 'const' && isWithinVmWordBounds(ea.value + eb.value)) {
        return { kind: 'const', value: ea.value + eb.value }
      }
      if (ea.kind === 'idx' && eb.kind === 'const') {
        if (
          inst.dst !== idxReg &&
          ea.delta === 0n &&
          invariantRegs.has(inst.b) &&
          inst.b === disjointBoundReg
        ) {
          return { kind: 'slot', baseReg: inst.b, stride: 1n, offset: 0n }
        }
        return isWithinVmWordBounds(ea.delta + eb.value)
          ? { kind: 'idx', delta: ea.delta + eb.value }
          : { kind: 'unknown' }
      }
      if (eb.kind === 'idx' && ea.kind === 'const') {
        if (
          inst.dst !== idxReg &&
          eb.delta === 0n &&
          invariantRegs.has(inst.a) &&
          inst.a === disjointBoundReg
        ) {
          return { kind: 'slot', baseReg: inst.a, stride: 1n, offset: 0n }
        }
        return isWithinVmWordBounds(eb.delta + ea.value)
          ? { kind: 'idx', delta: eb.delta + ea.value }
          : { kind: 'unknown' }
      }
      if (ea.kind === 'idx' && ea.delta === 0n && eb.kind === 'inv_reg') {
        return { kind: 'slot', baseReg: eb.reg, stride: 1n, offset: 0n }
      }
      if (eb.kind === 'idx' && eb.delta === 0n && ea.kind === 'inv_reg') {
        return { kind: 'slot', baseReg: ea.reg, stride: 1n, offset: 0n }
      }
      if (ea.kind === 'idx_mul' && (eb.kind === 'inv_reg' || (eb.kind === 'const' && invariantRegs.has(inst.b)))) {
        const baseReg = eb.kind === 'inv_reg' ? eb.reg : inst.b
        return { kind: 'slot', baseReg, stride: ea.scale, offset: 0n }
      }
      if (eb.kind === 'idx_mul' && (ea.kind === 'inv_reg' || (ea.kind === 'const' && invariantRegs.has(inst.a)))) {
        const baseReg = ea.kind === 'inv_reg' ? ea.reg : inst.a
        return { kind: 'slot', baseReg, stride: eb.scale, offset: 0n }
      }
      if (ea.kind === 'slot' && eb.kind === 'const' && isWithinVmWordBounds(ea.offset + eb.value)) {
        return { kind: 'slot', baseReg: ea.baseReg, stride: ea.stride, offset: ea.offset + eb.value }
      }
      if (eb.kind === 'slot' && ea.kind === 'const' && isWithinVmWordBounds(eb.offset + ea.value)) {
        return { kind: 'slot', baseReg: eb.baseReg, stride: eb.stride, offset: eb.offset + ea.value }
      }
      return { kind: 'unknown' }
    }
    case 'SUB': {
      const ea = expr[inst.a]!
      const eb = expr[inst.b]!
      if (ea.kind === 'const' && eb.kind === 'const' && isWithinVmWordBounds(ea.value - eb.value)) {
        return { kind: 'const', value: ea.value - eb.value }
      }
      if (ea.kind === 'slot' && eb.kind === 'const' && isWithinVmWordBounds(ea.offset - eb.value)) {
        return { kind: 'slot', baseReg: ea.baseReg, stride: ea.stride, offset: ea.offset - eb.value }
      }
      return { kind: 'unknown' }
    }
    case 'MUL': {
      const ea = expr[inst.a]!
      const eb = expr[inst.b]!
      if (ea.kind === 'const' && eb.kind === 'const' && isWithinVmWordBounds(ea.value * eb.value)) {
        return { kind: 'const', value: ea.value * eb.value }
      }
      if (ea.kind === 'idx' && ea.delta === 0n && eb.kind === 'const' && eb.value >= 1n) {
        return { kind: 'idx_mul', scale: eb.value }
      }
      if (eb.kind === 'idx' && eb.delta === 0n && ea.kind === 'const' && ea.value >= 1n) {
        return { kind: 'idx_mul', scale: ea.value }
      }
      return { kind: 'unknown' }
    }
    case 'CMP_EQ': {
      const ea = expr[inst.a]!
      const eb = expr[inst.b]!
      if (ea.kind === 'const' && eb.kind === 'const') {
        return { kind: 'const', value: ea.value === eb.value ? 1n : 0n }
      }
      return { kind: 'unknown' }
    }
    case 'CMP_LT': {
      const ea = expr[inst.a]!
      const eb = expr[inst.b]!
      if (ea.kind === 'const' && eb.kind === 'const') {
        return { kind: 'const', value: ea.value < eb.value ? 1n : 0n }
      }
      return { kind: 'unknown' }
    }
    default: {
      const w = instructionWriteReg(inst)
      return w !== null ? { kind: 'unknown' } : null
    }
  }
}

type ExitAddrFact =
  | { readonly kind: 'const'; readonly value: bigint }
  | { readonly kind: 'inv_reg'; readonly reg: number }
  | { readonly kind: 'non_start_visited_state' }
  | { readonly kind: 'visited_state' }
  | { readonly kind: 'state_mul'; readonly stride: bigint; readonly nonStart: boolean }
  | { readonly kind: 'state_slot'; readonly offset: bigint; readonly nonStart: boolean }
  | { readonly kind: 'pos_le_statebase_cursor' }
  | { readonly kind: 'lt_statebase' }
  | { readonly kind: 'le_statebase_cursor' }
  | { readonly kind: 'pos_le_qbase_cursor' }
  | { readonly kind: 'lt_qbase' }
  | { readonly kind: 'le_qbase_cursor' }
  | { readonly kind: 'unknown' }

function exitAddrFactEqual(a: ExitAddrFact, b: ExitAddrFact): boolean {
  if (a.kind !== b.kind) {
    return false
  }
  switch (a.kind) {
    case 'const':
      return a.value === (b as { readonly kind: 'const'; readonly value: bigint }).value
    case 'inv_reg':
      return a.reg === (b as { readonly kind: 'inv_reg'; readonly reg: number }).reg
    case 'state_mul': {
      const bm = b as { readonly kind: 'state_mul'; readonly stride: bigint; readonly nonStart: boolean }
      return a.stride === bm.stride && a.nonStart === bm.nonStart
    }
    case 'state_slot': {
      const bs = b as { readonly kind: 'state_slot'; readonly offset: bigint; readonly nonStart: boolean }
      return a.offset === bs.offset && a.nonStart === bs.nonStart
    }
    default:
      return true
  }
}

function joinExitAddrFact(a: ExitAddrFact, b: ExitAddrFact, stateBaseLeQBase: boolean): ExitAddrFact {
  if (exitAddrFactEqual(a, b)) {
    return a
  }
  if (a.kind === 'unknown' || b.kind === 'unknown') {
    return { kind: 'unknown' }
  }
  const isVisited = (f: ExitAddrFact): boolean =>
    f.kind === 'visited_state' || f.kind === 'non_start_visited_state'
  if (isVisited(a) && isVisited(b)) {
    return { kind: 'visited_state' }
  }
  if (a.kind === 'state_mul' && b.kind === 'state_mul' && a.stride === b.stride) {
    return { kind: 'state_mul', stride: a.stride, nonStart: a.nonStart && b.nonStart }
  }
  if (a.kind === 'state_slot' && b.kind === 'state_slot' && a.offset === b.offset) {
    return { kind: 'state_slot', offset: a.offset, nonStart: a.nonStart && b.nonStart }
  }
  const isZero = (f: ExitAddrFact): boolean => f.kind === 'const' && f.value === 0n
  const isLtStateBase = (f: ExitAddrFact): boolean => isZero(f) || f.kind === 'lt_statebase'
  const isLeStateBase = (f: ExitAddrFact): boolean =>
    isLtStateBase(f) || f.kind === 'pos_le_statebase_cursor' || f.kind === 'le_statebase_cursor'
  if (isLeStateBase(a) && isLeStateBase(b)) {
    if (isLtStateBase(a) && isLtStateBase(b)) {
      return { kind: 'lt_statebase' }
    }
    return { kind: 'le_statebase_cursor' }
  }
  const isLtQBase = (f: ExitAddrFact): boolean =>
    isZero(f) || f.kind === 'lt_qbase' || (stateBaseLeQBase && f.kind === 'lt_statebase')
  const isLeQBase = (f: ExitAddrFact): boolean =>
    isLtQBase(f) ||
    f.kind === 'pos_le_qbase_cursor' ||
    f.kind === 'le_qbase_cursor' ||
    (stateBaseLeQBase && isLeStateBase(f))
  if (isLeQBase(a) && isLeQBase(b)) {
    if (isLtQBase(a) && isLtQBase(b)) {
      return { kind: 'lt_qbase' }
    }
    return { kind: 'le_qbase_cursor' }
  }
  return { kind: 'unknown' }
}

/**
 * Part 3 of the unified FIFO queue encapsulation contract:
 * Verifies via path-sensitive fixpoint abstract interpretation across ALL PCs reachable from
 * any exit of `outerLoop.body` (including across `CALL`/`RET` such as `emit_path`) that EVERY
 * reachable `LOAD_MEM` reads strictly `< qBaseReg` (never observing queue memory `[qBaseReg, +inf)`).
 */
function verifyPostExitLoadEncapsulation(options: {
  readonly code: readonly VmInstruction[]
  readonly loops: readonly VmNaturalLoop[]
  readonly exitEntries: readonly { readonly target: number; readonly markDominates: boolean }[]
  readonly curReg: number
  readonly startReg: number
  readonly qBaseReg: number
  readonly invariantRegs: ReadonlySet<number>
  readonly preLoop: PreLoopEntryFacts
  readonly visitedLayout: VisitedTableLayout
  readonly jumpTargets: ReadonlySet<number>
  readonly stateTableStrictlyBelowQBase: boolean
  readonly stateBaseEqualsIndexBound: boolean
  readonly parentProvenFromVisited: boolean
}): boolean {
  const {
    code,
    loops,
    exitEntries,
    curReg,
    startReg,
    qBaseReg,
    invariantRegs,
    preLoop,
    visitedLayout,
    jumpTargets,
    stateTableStrictlyBelowQBase,
    stateBaseEqualsIndexBound,
    parentProvenFromVisited,
  } = options

  if (exitEntries.length === 0) {
    return true
  }

  // 8B: Depth-0 (intra-procedural) BFS from exitEntries following ONLY pc + 1 on CALL (never inst.target)
  // and normal CFG successors on all other ops. If ANY RET is reachable at depth 0, fail closed
  // (returning into an unanalyzed pre-loop CALL continuation cannot be soundly encapsulated).
  const depth0Seen = new Set<number>()
  const depth0Queue: number[] = []
  for (let i = 0; i < exitEntries.length; i += 1) {
    const t = exitEntries[i]!.target
    if (!depth0Seen.has(t)) {
      depth0Seen.add(t)
      depth0Queue.push(t)
    }
  }
  let d0Head = 0
  while (d0Head < depth0Queue.length) {
    const pc = depth0Queue[d0Head]!
    d0Head += 1
    const inst = code[pc]!
    if (inst.op === 'RET') {
      return false
    }
    const succs =
      inst.op === 'CALL'
        ? pc + 1 < code.length
          ? [pc + 1]
          : []
        : instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const nxt = succs[i]!
      if (!depth0Seen.has(nxt)) {
        depth0Seen.add(nxt)
        depth0Queue.push(nxt)
      }
    }
  }

  // Collect all PCs reachable from exitEntries (following CALL targets too).
  const exitReachable = new Set<number>()
  const reachQueue: number[] = []
  for (let i = 0; i < exitEntries.length; i += 1) {
    const t = exitEntries[i]!.target
    if (!exitReachable.has(t)) {
      exitReachable.add(t)
      reachQueue.push(t)
    }
  }
  let rHead = 0
  while (rHead < reachQueue.length) {
    const pc = reachQueue[rHead]!
    rHead += 1
    const succs = instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const nxt = succs[i]!
      if (!exitReachable.has(nxt)) {
        exitReachable.add(nxt)
        reachQueue.push(nxt)
      }
    }
  }

  // Fast path: zero LOAD_MEM instructions reachable after exiting outerLoop.
  let hasAnyExitLoad = false
  for (const pc of exitReachable) {
    if (code[pc]!.op === 'LOAD_MEM') {
      hasAnyExitLoad = true
      break
    }
  }
  if (!hasAnyExitLoad) {
    return true
  }

  const strideConst = visitedLayout.strideConst
  const qBaseConst = preLoop.invariantConsts.get(qBaseReg)
  const stateBaseReg = visitedLayout.base.kind === 'reg' ? visitedLayout.base.reg : -1
  const stateBaseConst =
    visitedLayout.base.kind === 'const'
      ? visitedLayout.base.value
      : preLoop.invariantConsts.get(visitedLayout.base.reg)

  // Map every CALL continuation PC inside exitReachable so RET propagates sound joined state back.
  const exitCallContinuations: number[] = []
  for (const pc of exitReachable) {
    const inst = code[pc]!
    if (inst.op === 'CALL' && pc + 1 < code.length && exitReachable.has(pc + 1)) {
      exitCallContinuations.push(pc + 1)
    }
  }

  // Detect pure visited-state parent-walk backtrack loops inside exitReachable when stateBase === N.
  // Each step walks walkReg = parent[walkReg] (stopping at walkReg == startReg) and increments
  // cursorReg from 0 by +1 once while storing only to [cursorReg], bounding 0 <= cursorReg < N = stateBase.
  interface VerifiedBacktrackInfo {
    readonly header: number
    readonly jnzPc: number
    readonly cursorReg: number
    readonly walkReg: number
    readonly body: ReadonlySet<number>
  }
  const verifiedBacktrackByHeader = new Map<number, VerifiedBacktrackInfo>()
  const verifiedBacktrackByJnzPc = new Map<number, VerifiedBacktrackInfo>()
  if (stateBaseEqualsIndexBound && parentProvenFromVisited && startReg >= 0 && strideConst !== undefined) {
    for (let li = 0; li < loops.length; li += 1) {
      const lp = loops[li]!
      if (!exitReachable.has(lp.header)) {
        continue
      }
      // Verify single-block/simple straight-line backtrack loop structure:
      // 1. Contains no CALL, SYSCALL, DIV_FLOOR, MOD_POS, HALT, RET, and zero internal branches/jump targets.
      // 2. Exits on CMP_EQ tmp, walkReg, startReg; JNZ tmp, exit at lp.header before any LOAD_MEM/STORE_MEM.
      // 3. Exactly one STORE_MEM (writing to cursorReg) followed by exactly one ADD cursorReg, cursorReg, const(1n).
      // 4. Never writes startReg or stateBaseReg inside lp.body.
      let walkReg = -1
      let cursorReg = -1
      let cursorWrites = 0
      let storeCount = 0
      let storePc = -1
      let storeAddrReg = -1
      let okLoop = true
      const h0 = code[lp.header]!
      const h1 = lp.header + 1 < code.length ? code[lp.header + 1]! : undefined
      if (
        h0.op === 'CMP_EQ' &&
        h1 !== undefined &&
        h1.op === 'JNZ' &&
        h1.cond === h0.dst &&
        !lp.body.has(h1.target) &&
        !jumpTargets.has(lp.header + 1)
      ) {
        if (h0.a === startReg && h0.b !== startReg) {
          walkReg = h0.b
        } else if (h0.b === startReg && h0.a !== startReg) {
          walkReg = h0.a
        }
      }
      if (walkReg < 0) {
        continue
      }
      for (const pc of lp.body) {
        if (pc > lp.header && jumpTargets.has(pc)) {
          okLoop = false
          break
        }
        const inst = code[pc]!
        if (
          inst.op === 'CALL' ||
          inst.op === 'SYSCALL' ||
          inst.op === 'DIV_FLOOR' ||
          inst.op === 'MOD_POS' ||
          inst.op === 'HALT' ||
          inst.op === 'RET'
        ) {
          okLoop = false
          break
        }
        if (
          (inst.op === 'JMP' || inst.op === 'JZ' || inst.op === 'JNZ') &&
          pc !== lp.header + 1 &&
          !(pc === lp.latch && inst.op === 'JMP' && inst.target === lp.header)
        ) {
          okLoop = false
          break
        }
        const w = instructionWriteReg(inst)
        if (w === startReg || (stateBaseReg >= 0 && w === stateBaseReg)) {
          okLoop = false
          break
        }
        if (inst.op === 'STORE_MEM') {
          storeCount += 1
          storePc = pc
          storeAddrReg = inst.addrReg
        }
      }
      if (!okLoop || storeCount !== 1 || storeAddrReg < 0 || storeAddrReg === walkReg) {
        continue
      }
      cursorReg = storeAddrReg
      // Verify cursorReg is written ONLY once in lp.body via ADD cursorReg, cursorReg, oneReg (const 1n) after storePc.
      let cursorIncPc = -1
      for (const pc of lp.body) {
        const inst = code[pc]!
        const w = instructionWriteReg(inst)
        if (w === cursorReg) {
          cursorWrites += 1
          if (
            pc > storePc &&
            inst.op === 'ADD' &&
            ((inst.a === cursorReg && preLoop.invariantConsts.get(inst.b) === 1n) ||
              (inst.b === cursorReg && preLoop.invariantConsts.get(inst.a) === 1n))
          ) {
            cursorIncPc = pc
          }
        }
      }
      if (cursorWrites !== 1 || cursorIncPc < 0) {
        continue
      }
      // Verify walkReg is written ONLY once in lp.body by copying a parent loaded from stateBase + walkReg * stride + 1.
      let walkWrites = 0
      let walkUpdatedFromParent = false
      const btConsts = new Map<number, bigint>(preLoop.invariantConsts)
      const btMulWalk = new Set<number>()
      const btSlot0 = new Set<number>()
      const btSlot1 = new Set<number>()
      const btParentLoaded = new Set<number>()
      for (let pc = lp.header; pc <= lp.latch; pc += 1) {
        if (!lp.body.has(pc)) {
          continue
        }
        const inst = code[pc]!
        const w = instructionWriteReg(inst)
        if (w === walkReg) {
          walkWrites += 1
          if (inst.op === 'MOV' && btParentLoaded.has(inst.src)) {
            walkUpdatedFromParent = true
          }
        }
        if (inst.op === 'LOAD_CONST') {
          btConsts.set(inst.dst, inst.value)
          btMulWalk.delete(inst.dst)
          btSlot0.delete(inst.dst)
          btSlot1.delete(inst.dst)
          btParentLoaded.delete(inst.dst)
        } else if (inst.op === 'MUL') {
          const cA = btConsts.get(inst.a)
          const cB = btConsts.get(inst.b)
          if ((inst.a === walkReg && cB === strideConst) || (inst.b === walkReg && cA === strideConst)) {
            btMulWalk.add(inst.dst)
          } else {
            btMulWalk.delete(inst.dst)
          }
          btSlot0.delete(inst.dst)
          btSlot1.delete(inst.dst)
          btParentLoaded.delete(inst.dst)
          btConsts.delete(inst.dst)
        } else if (inst.op === 'ADD') {
          const cA = btConsts.get(inst.a)
          const cB = btConsts.get(inst.b)
          const isBase = (r: number, c: bigint | undefined): boolean =>
            (stateBaseReg >= 0 && r === stateBaseReg) ||
            (stateBaseConst !== undefined && c === stateBaseConst)
          if (
            (btMulWalk.has(inst.a) && isBase(inst.b, cB)) ||
            (btMulWalk.has(inst.b) && isBase(inst.a, cA))
          ) {
            btSlot0.add(inst.dst)
            btSlot1.delete(inst.dst)
          } else if (
            (btSlot0.has(inst.a) && cB === 1n) ||
            (btSlot0.has(inst.b) && cA === 1n)
          ) {
            btSlot1.add(inst.dst)
            btSlot0.delete(inst.dst)
          } else {
            btSlot0.delete(inst.dst)
            btSlot1.delete(inst.dst)
          }
          btMulWalk.delete(inst.dst)
          btParentLoaded.delete(inst.dst)
          btConsts.delete(inst.dst)
        } else if (inst.op === 'LOAD_MEM') {
          if (btSlot1.has(inst.addrReg)) {
            btParentLoaded.add(inst.dst)
          } else {
            btParentLoaded.delete(inst.dst)
          }
          btMulWalk.delete(inst.dst)
          btSlot0.delete(inst.dst)
          btSlot1.delete(inst.dst)
          btConsts.delete(inst.dst)
        } else if (w !== null) {
          btConsts.delete(w)
          btMulWalk.delete(w)
          btSlot0.delete(w)
          btSlot1.delete(w)
          btParentLoaded.delete(w)
        }
      }
      if (walkWrites === 1 && walkUpdatedFromParent) {
        const info: VerifiedBacktrackInfo = {
          header: lp.header,
          jnzPc: lp.header + 1,
          cursorReg,
          walkReg,
          body: lp.body,
        }
        verifiedBacktrackByHeader.set(lp.header, info)
        verifiedBacktrackByJnzPc.set(lp.header + 1, info)
      }
    }
  }

  const makeEntryState = (markDominates: boolean): ExitAddrFact[] => {
    const s: ExitAddrFact[] = new Array<ExitAddrFact>(NUM_VM_REGISTERS)
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      const c = preLoop.invariantConsts.get(r)
      if (c !== undefined) {
        s[r] = { kind: 'const', value: c }
      } else if (invariantRegs.has(r)) {
        s[r] = { kind: 'inv_reg', reg: r }
      } else {
        s[r] = { kind: 'unknown' }
      }
    }
    if (markDominates && stateTableStrictlyBelowQBase) {
      s[curReg] = { kind: 'visited_state' }
    }
    return s
  }

  const isStateBaseOperand = (f: ExitAddrFact): boolean =>
    (stateBaseReg >= 0 && f.kind === 'inv_reg' && f.reg === stateBaseReg) ||
    (stateBaseConst !== undefined && f.kind === 'const' && f.value === stateBaseConst)

  const isQBaseOperand = (f: ExitAddrFact): boolean =>
    (f.kind === 'inv_reg' && f.reg === qBaseReg) ||
    (qBaseConst !== undefined && f.kind === 'const' && f.value === qBaseConst)

  const isStartOperand = (f: ExitAddrFact): boolean =>
    startReg >= 0 && f.kind === 'inv_reg' && f.reg === startReg

  const isNonNegCursor = (f: ExitAddrFact): boolean =>
    (f.kind === 'const' && f.value >= 0n) ||
    f.kind === 'lt_statebase' ||
    f.kind === 'pos_le_statebase_cursor' ||
    f.kind === 'le_statebase_cursor' ||
    f.kind === 'lt_qbase' ||
    f.kind === 'pos_le_qbase_cursor' ||
    f.kind === 'le_qbase_cursor'

  const runPostExitFixpoint = (
    trustParent: boolean,
    disabledBacktrackHeaders: ReadonlySet<number>,
  ): {
    readonly stateIn: ReadonlyMap<number, ExitAddrFact[]>
    readonly usedParentFact: boolean
    readonly newlyInvalidBacktrackHeaders: readonly number[]
  } => {
    const stateIn = new Map<number, ExitAddrFact[]>()
    const work: number[] = []
    const inWork = new Set<number>()
    let usedParentFact = false
    const newlyInvalidSet = new Set<number>()

    const mergeInto = (targetPc: number, incoming: readonly ExitAddrFact[]): boolean => {
      const existing = stateIn.get(targetPc)
      if (existing === undefined) {
        stateIn.set(targetPc, [...incoming])
        return true
      }
      let changed = false
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        const joined = joinExitAddrFact(existing[r]!, incoming[r]!, stateTableStrictlyBelowQBase)
        if (!exitAddrFactEqual(existing[r]!, joined)) {
          existing[r] = joined
          changed = true
        }
      }
      return changed
    }

    const checkExternalBacktrackEntry = (
      fromPc: number | null,
      targetPc: number,
      state: readonly ExitAddrFact[],
    ): void => {
      const btInfo = verifiedBacktrackByHeader.get(targetPc)
      if (btInfo === undefined || disabledBacktrackHeaders.has(targetPc)) {
        return
      }
      if (fromPc !== null && btInfo.body.has(fromPc)) {
        return
      }
      const cf = state[btInfo.cursorReg]!
      const wf = state[btInfo.walkReg]!
      const walkOk = wf.kind === 'visited_state' || wf.kind === 'non_start_visited_state'
      if (!(cf.kind === 'const' && cf.value === 0n) || !walkOk) {
        newlyInvalidSet.add(targetPc)
      }
    }

    for (let i = 0; i < exitEntries.length; i += 1) {
      const e = exitEntries[i]!
      const entryState = makeEntryState(e.markDominates)
      checkExternalBacktrackEntry(null, e.target, entryState)
      if (mergeInto(e.target, entryState) && !inWork.has(e.target)) {
        work.push(e.target)
        inWork.add(e.target)
      }
    }

    while (work.length > 0) {
      const pc = work.shift()!
      inWork.delete(pc)
      const curState = stateIn.get(pc)!
      const out = [...curState]
      const inst = code[pc]!

      switch (inst.op) {
        case 'LOAD_CONST':
          out[inst.dst] = { kind: 'const', value: inst.value }
          break
        case 'MOV':
          out[inst.dst] = curState[inst.src]!
          break
        case 'MUL': {
          const fa = curState[inst.a]!
          const fb = curState[inst.b]!
          if (fa.kind === 'const' && fb.kind === 'const' && isWithinVmWordBounds(fa.value * fb.value)) {
            out[inst.dst] = { kind: 'const', value: fa.value * fb.value }
          } else if (
            (fa.kind === 'visited_state' || fa.kind === 'non_start_visited_state') &&
            fb.kind === 'const' &&
            strideConst !== undefined &&
            fb.value === strideConst
          ) {
            out[inst.dst] = {
              kind: 'state_mul',
              stride: strideConst,
              nonStart: fa.kind === 'non_start_visited_state',
            }
          } else if (
            (fb.kind === 'visited_state' || fb.kind === 'non_start_visited_state') &&
            fa.kind === 'const' &&
            strideConst !== undefined &&
            fa.value === strideConst
          ) {
            out[inst.dst] = {
              kind: 'state_mul',
              stride: strideConst,
              nonStart: fb.kind === 'non_start_visited_state',
            }
          } else {
            out[inst.dst] = { kind: 'unknown' }
          }
          break
        }
        case 'ADD': {
          const fa = curState[inst.a]!
          const fb = curState[inst.b]!
          if (fa.kind === 'const' && fb.kind === 'const' && isWithinVmWordBounds(fa.value + fb.value)) {
            out[inst.dst] = { kind: 'const', value: fa.value + fb.value }
          } else if (fa.kind === 'state_mul' && isStateBaseOperand(fb)) {
            out[inst.dst] = { kind: 'state_slot', offset: 0n, nonStart: fa.nonStart }
          } else if (fb.kind === 'state_mul' && isStateBaseOperand(fa)) {
            out[inst.dst] = { kind: 'state_slot', offset: 0n, nonStart: fb.nonStart }
          } else if (
            (fa.kind === 'visited_state' || fa.kind === 'non_start_visited_state') &&
            strideConst === 1n &&
            isStateBaseOperand(fb)
          ) {
            out[inst.dst] = {
              kind: 'state_slot',
              offset: 0n,
              nonStart: fa.kind === 'non_start_visited_state',
            }
          } else if (
            (fb.kind === 'visited_state' || fb.kind === 'non_start_visited_state') &&
            strideConst === 1n &&
            isStateBaseOperand(fa)
          ) {
            out[inst.dst] = {
              kind: 'state_slot',
              offset: 0n,
              nonStart: fb.kind === 'non_start_visited_state',
            }
          } else if (
            fa.kind === 'state_slot' &&
            fb.kind === 'const' &&
            isWithinVmWordBounds(fa.offset + fb.value)
          ) {
            out[inst.dst] = {
              kind: 'state_slot',
              offset: fa.offset + fb.value,
              nonStart: fa.nonStart,
            }
          } else if (
            fb.kind === 'state_slot' &&
            fa.kind === 'const' &&
            isWithinVmWordBounds(fb.offset + fa.value)
          ) {
            out[inst.dst] = {
              kind: 'state_slot',
              offset: fb.offset + fa.value,
              nonStart: fb.nonStart,
            }
          } else if (
            ((fa.kind === 'lt_statebase' || (fa.kind === 'const' && fa.value === 0n)) &&
              fb.kind === 'const' &&
              fb.value === 1n) ||
            ((fb.kind === 'lt_statebase' || (fb.kind === 'const' && fb.value === 0n)) &&
              fa.kind === 'const' &&
              fa.value === 1n)
          ) {
            out[inst.dst] = { kind: 'le_statebase_cursor' }
          } else if (
            (fa.kind === 'lt_qbase' && fb.kind === 'const' && fb.value === 1n) ||
            (fb.kind === 'lt_qbase' && fa.kind === 'const' && fa.value === 1n)
          ) {
            out[inst.dst] = { kind: 'le_qbase_cursor' }
          } else {
            out[inst.dst] = { kind: 'unknown' }
          }
          break
        }
        case 'SUB': {
          const fa = curState[inst.a]!
          const fb = curState[inst.b]!
          if (fa.kind === 'const' && fb.kind === 'const' && isWithinVmWordBounds(fa.value - fb.value)) {
            out[inst.dst] = { kind: 'const', value: fa.value - fb.value }
          } else if (
            fa.kind === 'pos_le_statebase_cursor' &&
            fb.kind === 'const' &&
            fb.value === 1n
          ) {
            out[inst.dst] = { kind: 'lt_statebase' }
          } else if (
            fa.kind === 'pos_le_qbase_cursor' &&
            fb.kind === 'const' &&
            fb.value === 1n
          ) {
            out[inst.dst] = { kind: 'lt_qbase' }
          } else {
            out[inst.dst] = { kind: 'unknown' }
          }
          break
        }
        case 'LOAD_MEM': {
          const af = curState[inst.addrReg]!
          if (
            trustParent &&
            af.kind === 'state_slot' &&
            af.nonStart &&
            af.offset === 1n
          ) {
            usedParentFact = true
            out[inst.dst] = { kind: 'visited_state' }
          } else {
            out[inst.dst] = { kind: 'unknown' }
          }
          break
        }
        default: {
          const w = instructionWriteReg(inst)
          if (w !== null) {
            out[w] = { kind: 'unknown' }
          }
          break
        }
      }

      const propagateTo = (nxt: number, state: readonly ExitAddrFact[]): void => {
        checkExternalBacktrackEntry(pc, nxt, state)
        if (mergeInto(nxt, state) && !inWork.has(nxt)) {
          work.push(nxt)
          inWork.add(nxt)
        }
      }

      if (inst.op === 'CALL') {
        propagateTo(inst.target, out)
        continue
      }
      if (inst.op === 'RET') {
        for (let i = 0; i < exitCallContinuations.length; i += 1) {
          propagateTo(exitCallContinuations[i]!, out)
        }
        continue
      }
      if (inst.op === 'HALT') {
        continue
      }
      if (inst.op === 'JMP') {
        propagateTo(inst.target, out)
        continue
      }
      if (inst.op === 'JZ' || inst.op === 'JNZ') {
        const condFact = out[inst.cond]!
        const alwaysTaken =
          condFact.kind === 'const' &&
          ((inst.op === 'JZ' && condFact.value === 0n) ||
            (inst.op === 'JNZ' && condFact.value !== 0n))
        const neverTaken =
          condFact.kind === 'const' &&
          ((inst.op === 'JZ' && condFact.value !== 0n) ||
            (inst.op === 'JNZ' && condFact.value === 0n))
        const takenOut = [...out]
        const fallOut = [...out]
        // Path-sensitive refinement on JZ r, target: fallthrough knows r != 0.
        if (inst.op === 'JZ') {
          const cf = fallOut[inst.cond]!
          if (cf.kind === 'le_statebase_cursor' || cf.kind === 'lt_statebase') {
            fallOut[inst.cond] = { kind: 'pos_le_statebase_cursor' }
          } else if (cf.kind === 'le_qbase_cursor' || cf.kind === 'lt_qbase') {
            fallOut[inst.cond] = { kind: 'pos_le_qbase_cursor' }
          }
        }
        // Path-sensitive refinement from immediately preceding CMP_LT / CMP_EQ (ONLY if pc is not a jump target).
        if (pc > 0 && !jumpTargets.has(pc)) {
          const prev = code[pc - 1]!
          if (prev.op === 'CMP_LT' && prev.dst === inst.cond) {
            const trueBranch = inst.op === 'JZ' ? fallOut : takenOut
            const fa = trueBranch[prev.a]!
            const fb = trueBranch[prev.b]!
            if (isNonNegCursor(fa) && isStateBaseOperand(fb)) {
              trueBranch[prev.a] = { kind: 'lt_statebase' }
            } else if (isNonNegCursor(fa) && isQBaseOperand(fb)) {
              trueBranch[prev.a] = { kind: 'lt_qbase' }
            }
          } else if (prev.op === 'CMP_EQ' && prev.dst === inst.cond && startReg >= 0) {
            const neqBranch = inst.op === 'JNZ' ? fallOut : takenOut
            if (
              isStartOperand(neqBranch[prev.b]!) &&
              neqBranch[prev.a]!.kind === 'visited_state'
            ) {
              neqBranch[prev.a] = { kind: 'non_start_visited_state' }
            } else if (
              isStartOperand(neqBranch[prev.a]!) &&
              neqBranch[prev.b]!.kind === 'visited_state'
            ) {
              neqBranch[prev.b] = { kind: 'non_start_visited_state' }
            }
          }
        }
        // On a verified acyclic parent-walk backtrack loop's `walk != start` fallthrough,
        // refine cursorReg to `lt_statebase` (0 <= cursor < N = stateBase), while keeping
        // `le_statebase_cursor` on the taken exit edge!
        const btAtJnz = verifiedBacktrackByJnzPc.get(pc)
        if (
          trustParent &&
          btAtJnz !== undefined &&
          !disabledBacktrackHeaders.has(btAtJnz.header) &&
          !newlyInvalidSet.has(btAtJnz.header)
        ) {
          const wf = fallOut[btAtJnz.walkReg]!
          const cf = fallOut[btAtJnz.cursorReg]!
          if (
            wf.kind === 'non_start_visited_state' &&
            ((cf.kind === 'const' && cf.value === 0n) ||
              cf.kind === 'lt_statebase' ||
              cf.kind === 'le_statebase_cursor')
          ) {
            usedParentFact = true
            fallOut[btAtJnz.cursorReg] = { kind: 'lt_statebase' }
          }
        }
        if (!neverTaken) {
          propagateTo(inst.target, takenOut)
        }
        if (!alwaysTaken && pc + 1 < code.length) {
          propagateTo(pc + 1, fallOut)
        }
        continue
      }
      if (pc + 1 < code.length) {
        propagateTo(pc + 1, out)
      }
    }

    return {
      stateIn,
      usedParentFact,
      newlyInvalidBacktrackHeaders: [...newlyInvalidSet],
    }
  }

  let trustParent = parentProvenFromVisited
  const disabledBacktrackHeaders = new Set<number>()
  let res = runPostExitFixpoint(trustParent, disabledBacktrackHeaders)
  while (res.newlyInvalidBacktrackHeaders.length > 0) {
    for (let i = 0; i < res.newlyInvalidBacktrackHeaders.length; i += 1) {
      disabledBacktrackHeaders.add(res.newlyInvalidBacktrackHeaders[i]!)
    }
    res = runPostExitFixpoint(trustParent, disabledBacktrackHeaders)
  }

  // If the proof relied on `parent[s]` being an unmodified visited state, verify that EVERY
  // reachable post-exit STORE_MEM writes strictly `< stateBase` (never clobbering STATE_TABLE).
  // Otherwise fall back to proving post-exit encapsulation without trusting `parent[s]`.
  if (trustParent && res.usedParentFact) {
    let allExitStoresBelowStateBase = true
    for (const pc of exitReachable) {
      const inst = code[pc]!
      if (inst.op !== 'STORE_MEM') {
        continue
      }
      const inState = res.stateIn.get(pc)
      if (inState === undefined) {
        allExitStoresBelowStateBase = false
        break
      }
      const af = inState[inst.addrReg]!
      const safeStoreLtStateBase =
        af.kind === 'lt_statebase' ||
        (af.kind === 'const' &&
          af.value >= 0n &&
          stateBaseConst !== undefined &&
          af.value < stateBaseConst)
      if (!safeStoreLtStateBase) {
        allExitStoresBelowStateBase = false
        break
      }
    }
    if (!allExitStoresBelowStateBase) {
      trustParent = false
      res = runPostExitFixpoint(false, disabledBacktrackHeaders)
    }
  }

  // Verify EVERY reachable LOAD_MEM in exitReachable reads strictly < qBaseReg.
  for (const pc of exitReachable) {
    const inst = code[pc]!
    if (inst.op !== 'LOAD_MEM') {
      continue
    }
    const inState = res.stateIn.get(pc)
    if (inState === undefined) {
      return false
    }
    const af = inState[inst.addrReg]!
    const safeStateSlot =
      stateTableStrictlyBelowQBase &&
      strideConst !== undefined &&
      af.kind === 'state_slot' &&
      af.offset >= 0n &&
      af.offset < strideConst
    const safeLtQBase =
      af.kind === 'lt_qbase' || (stateTableStrictlyBelowQBase && af.kind === 'lt_statebase')
    const safeConst =
      af.kind === 'const' &&
      af.value >= 0n &&
      qBaseConst !== undefined &&
      af.value < qBaseConst
    if (!safeStateSlot && !safeLtQBase && !safeConst) {
      return false
    }
  }

  return true
}

/**
 * Unified 3-Part FIFO Queue Encapsulation Contract:
 * 1. Complete CFG Exits: inspects ALL taken, fallthrough, fall-off-end, HALT, and RET exits
 *    of `outerLoop.body` and `preamblePcs`, requiring strictly 1 taken preamble exit (empty-queue).
 * 2. Exact Affine FIFO Queue Contract `(qBaseReg, qStride, headReg, tailReg)`:
 *    - Enqueue `[splicePc .. continueTarget)`: straight-line, zero LOAD_MEM/SYSCALL/CALL/HALT/RET/
 *      DIV_FLOOR/MOD_POS; every STORE_MEM writes distinct `0 <= offset < qStride` of
 *      `qBaseReg + tailReg * qStride + offset` with untainted `src` (forward taint from
 *      `{headReg, tailReg}`); offset 0 written once with `nextReg`; `tailReg` updates strictly once
 *      via `tailReg = tailReg + 1` after all stores; all other writes dead at `continueTarget` and exits.
 *    - Preamble `preamblePcs`: zero SYSCALL/STORE_MEM/CALL/HALT/RET/DIV_FLOOR/MOD_POS; every
 *      LOAD_MEM reads `qBaseReg + headReg * qStride + offset` (`0 <= offset < qStride`), loading
 *      offset 0 into `curReg` as untainted; `headReg` updates strictly once via `headReg = headReg + 1`;
 *      zero tainted branch conditions outside `exitInfo.branchPc`; zero tainted non-pointer live-outs.
 * 3. Queue Memory Encapsulation Outside `preamblePcs`:
 *    - Every reachable LOAD_MEM outside `preamblePcs` (both inside `outerLoop.body \ preamblePcs`
 *      apart from `checkPc` and across all PCs reachable from any exit of `outerLoop.body`,
 *      transitively through CALL/RET) is statically proved to read strictly `< qBaseReg`.
 */
function verifyFifoQueueEncapsulationContract(options: {
  readonly code: readonly VmInstruction[]
  readonly loops: readonly VmNaturalLoop[]
  readonly outerLoop: VmNaturalLoop
  readonly innerLoop: VmNaturalLoop
  readonly curReg: number
  readonly actReg: number
  readonly nextReg: number
  readonly startReg: number
  readonly splicePc: number
  readonly continueTarget: number
  readonly hasStrictNonNegGuard: boolean
  readonly invariantRegs: ReadonlySet<number>
  readonly preLoop: PreLoopEntryFacts
  readonly visitedLayout: VisitedTableLayout
  readonly jumpTargets: ReadonlySet<number>
  readonly liveness: VmRegisterLiveness
  readonly callClobbers: ReadonlyMap<number, number>
  readonly callReadsMemory: ReadonlySet<number>
  readonly callReadRegs: ReadonlyMap<number, number>
}): boolean {
  const {
    code,
    loops,
    outerLoop,
    innerLoop,
    curReg,
    actReg,
    nextReg,
    startReg,
    splicePc,
    continueTarget,
    hasStrictNonNegGuard,
    invariantRegs,
    preLoop,
    visitedLayout,
    jumpTargets,
    liveness,
    callClobbers,
    callReadsMemory,
    callReadRegs,
  } = options

  const { checkPc, afterCheckPc, disjointBoundReg, strideConst } = visitedLayout

  // --- PART 1: Complete CFG Exits of outerLoop.body (taken, fallthrough, fall-off-end, HALT, RET) ---
  const allOuterExits = collectRegionExits(code, outerLoop.body, outerLoop.body)
  let allOuterExitLiveMask = 0
  const outerExitPreds = new Map<number, number[]>()
  for (let i = 0; i < allOuterExits.length; i += 1) {
    const ex = allOuterExits[i]!
    if (ex.kind === 'halt' || ex.kind === 'ret') {
      allOuterExitLiveMask |= instructionReadsMask(code[ex.branchPc]!)
      if (ex.kind === 'ret') {
        return false
      }
    } else if (ex.target !== null) {
      allOuterExitLiveMask |= liveness.liveIn[ex.target]!
      let preds = outerExitPreds.get(ex.target)
      if (preds === undefined) {
        preds = []
        outerExitPreds.set(ex.target, preds)
      }
      preds.push(ex.branchPc)
    }
  }

  // --- Collect preamblePcs reachable from outerLoop.header without crossing checkPc or innerLoop.header ---
  if (outerLoop.header === checkPc || outerLoop.header === innerLoop.header) {
    return false
  }
  const preamblePcs = new Set<number>([outerLoop.header])
  const pQueue: number[] = [outerLoop.header]
  let pHead = 0
  let preambleWrittenMask = 0
  while (pHead < pQueue.length) {
    const pc = pQueue[pHead]!
    pHead += 1
    const inst = code[pc]!
    if (
      inst.op === 'SYSCALL' ||
      inst.op === 'STORE_MEM' ||
      inst.op === 'CALL' ||
      inst.op === 'HALT' ||
      inst.op === 'RET' ||
      inst.op === 'DIV_FLOOR' ||
      inst.op === 'MOD_POS'
    ) {
      return false
    }
    const w = instructionWriteReg(inst)
    if (w !== null) {
      preambleWrittenMask |= 1 << w
    }
    const succs = instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const nxt = succs[i]!
      if (
        nxt !== checkPc &&
        nxt !== innerLoop.header &&
        outerLoop.body.has(nxt) &&
        !preamblePcs.has(nxt)
      ) {
        preamblePcs.add(nxt)
        pQueue.push(nxt)
      }
    }
  }

  // 8D: Enforce strict single-entry on preamblePcs (and outerLoop.body) at outerLoop.header.
  // No instruction outside preamblePcs may jump, fall through, or CALL into preamblePcs \ {outerLoop.header},
  // and no instruction outside outerLoop.body may enter outerLoop.body \ {outerLoop.header}.
  for (let pc = 0; pc < code.length; pc += 1) {
    const inPreamble = preamblePcs.has(pc)
    const inOuter = outerLoop.body.has(pc)
    if (inPreamble && inOuter) {
      continue
    }
    const succs = instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const nxt = succs[i]!
      if (!inPreamble && nxt !== outerLoop.header && preamblePcs.has(nxt)) {
        return false
      }
      if (!inOuter && nxt !== outerLoop.header && outerLoop.body.has(nxt)) {
        return false
      }
    }
  }

  // Require visited-check instructions [checkPc .. afterCheckPc) write only temp regs dead at header/exits.
  for (let pc = checkPc; pc < afterCheckPc; pc += 1) {
    const w = instructionWriteReg(code[pc]!)
    if (w !== null) {
      if (
        (liveness.liveIn[outerLoop.header]! & (1 << w)) !== 0 ||
        (allOuterExitLiveMask & (1 << w)) !== 0
      ) {
        return false
      }
    }
  }

  // Complete CFG exits of preamblePcs: require strictly 1 taken exit edge (empty-queue check).
  const preambleExits = collectRegionExits(code, outerLoop.body, preamblePcs)
  if (preambleExits.length !== 1) {
    return false
  }
  const exitInfo = preambleExits[0]!
  if (exitInfo.kind !== 'edge' || !exitInfo.isTaken || exitInfo.target === null) {
    return false
  }
  const exitBranch = code[exitInfo.branchPc]!
  if ((preambleWrittenMask & liveness.liveIn[exitInfo.target]!) !== 0) {
    return false
  }

  // Verify [splicePc .. continueTarget) is straight-line with zero forbidden ops and gather written regs.
  let enqueueWrittenMask = 0
  for (let pc = splicePc; pc < continueTarget; pc += 1) {
    if (!innerLoop.body.has(pc) || jumpTargets.has(pc)) {
      return false
    }
    const inst = code[pc]!
    if (
      inst.op === 'JMP' ||
      inst.op === 'JZ' ||
      inst.op === 'JNZ' ||
      inst.op === 'LOAD_MEM' ||
      inst.op === 'SYSCALL' ||
      inst.op === 'CALL' ||
      inst.op === 'HALT' ||
      inst.op === 'RET' ||
      inst.op === 'DIV_FLOOR' ||
      inst.op === 'MOD_POS'
    ) {
      return false
    }
    const w = instructionWriteReg(inst)
    if (w !== null) {
      enqueueWrittenMask |= 1 << w
    }
  }
  if ((enqueueWrittenMask & allOuterExitLiveMask) !== 0) {
    return false
  }

  // Identify (headReg, tailReg, cmpPc) from the single preamble empty-queue exit check.
  let cmpPc = exitInfo.branchPc - 1
  while (cmpPc >= outerLoop.header && code[cmpPc]!.op === 'NOP' && preamblePcs.has(cmpPc)) {
    if (jumpTargets.has(cmpPc + 1)) {
      return false
    }
    cmpPc -= 1
  }
  if (!preamblePcs.has(cmpPc) || jumpTargets.has(cmpPc + 1)) {
    return false
  }
  const cmpInst = code[cmpPc]!
  let headReg = -1
  let tailReg = -1
  if (exitBranch.op === 'JZ' && cmpInst.op === 'CMP_LT' && cmpInst.dst === exitBranch.cond) {
    if (
      (preambleWrittenMask & (1 << cmpInst.a)) !== 0 &&
      (preambleWrittenMask & (1 << cmpInst.b)) === 0 &&
      (enqueueWrittenMask & (1 << cmpInst.b)) !== 0
    ) {
      headReg = cmpInst.a
      tailReg = cmpInst.b
    }
  } else if (exitBranch.op === 'JNZ' && cmpInst.op === 'CMP_EQ' && cmpInst.dst === exitBranch.cond) {
    if (
      (preambleWrittenMask & (1 << cmpInst.a)) !== 0 &&
      (preambleWrittenMask & (1 << cmpInst.b)) === 0 &&
      (enqueueWrittenMask & (1 << cmpInst.b)) !== 0
    ) {
      headReg = cmpInst.a
      tailReg = cmpInst.b
    } else if (
      (preambleWrittenMask & (1 << cmpInst.b)) !== 0 &&
      (preambleWrittenMask & (1 << cmpInst.a)) === 0 &&
      (enqueueWrittenMask & (1 << cmpInst.a)) !== 0
    ) {
      headReg = cmpInst.b
      tailReg = cmpInst.a
    }
  }
  if (
    headReg < 0 ||
    tailReg < 0 ||
    headReg === tailReg ||
    headReg === curReg ||
    headReg === actReg ||
    headReg === nextReg ||
    tailReg === curReg ||
    tailReg === actReg ||
    tailReg === nextReg
  ) {
    return false
  }

  // Enforce strict encapsulation of headReg/tailReg reads and writes across outerLoop.body,
  // including transitive CALL read-memory / read-register / clobber checks.
  let syntacticHeadWrites = 0
  for (const pc of outerLoop.body) {
    const inst = code[pc]!
    if (inst.op === 'CALL') {
      if (callReadsMemory.has(inst.target)) {
        return false
      }
      const cReads = callReadRegs.get(inst.target) ?? 0
      const cWrites = callClobbers.get(inst.target) ?? 0
      if (((cReads | cWrites) & ((1 << headReg) | (1 << tailReg))) !== 0) {
        return false
      }
    }
    const reads = instructionReadsMask(inst)
    const w = instructionWriteReg(inst)
    if ((reads & (1 << headReg)) !== 0 && !preamblePcs.has(pc)) {
      return false
    }
    if (w === headReg) {
      if (!preamblePcs.has(pc)) {
        return false
      }
      syntacticHeadWrites += 1
    }
    if ((reads & (1 << tailReg)) !== 0 && pc !== cmpPc && (pc < splicePc || pc >= continueTarget)) {
      return false
    }
    if (w === tailReg && (pc < splicePc || pc >= continueTarget)) {
      return false
    }
  }
  if (syntacticHeadWrites !== 1) {
    return false
  }

  // Entry FIFO pointer invariant (7B, 8C): require compile-time known 0 <= head0 <= tail0 <= 2^32.
  const head0 = preLoop.allEntryConsts.get(headReg)
  const tail0 = preLoop.allEntryConsts.get(tailReg)
  if (
    head0 === undefined ||
    tail0 === undefined ||
    head0 < 0n ||
    head0 > tail0 ||
    tail0 > (1n << 32n)
  ) {
    return false
  }

  // Reject any intra-preamble CFG cycle (7E) via 3-color DFS over edges within preamblePcs \ {outerLoop.header}.
  // (Edges targeting outerLoop.header are outer-loop back-edges validated separately in Part 2B.)
  const preambleColor = new Map<number, 0 | 1 | 2>()
  const hasPreambleCycle = (u: number): boolean => {
    preambleColor.set(u, 1)
    const succs = instructionCfgSuccessors(code, u)
    for (let i = 0; i < succs.length; i += 1) {
      const v = succs[i]!
      if (v === outerLoop.header || !preamblePcs.has(v)) {
        continue
      }
      const c = preambleColor.get(v) ?? 0
      if (c === 1) {
        return true
      }
      if (c === 0 && hasPreambleCycle(v)) {
        return true
      }
    }
    preambleColor.set(u, 2)
    return false
  }
  for (const pc of preamblePcs) {
    if ((preambleColor.get(pc) ?? 0) === 0 && hasPreambleCycle(pc)) {
      return false
    }
  }

  // Verify live-out registers at outerLoop.header and continueTarget.
  const headerLive = liveness.liveIn[outerLoop.header]!
  for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
    if ((preambleWrittenMask & (1 << r)) !== 0 && (headerLive & (1 << r)) !== 0) {
      if (r !== headReg || (allOuterExitLiveMask & (1 << r)) !== 0) {
        return false
      }
    }
  }
  const continueLive = liveness.liveIn[continueTarget]!
  for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
    if ((enqueueWrittenMask & (1 << r)) !== 0 && (continueLive & (1 << r)) !== 0) {
      if (r !== tailReg || (allOuterExitLiveMask & (1 << r)) !== 0) {
        return false
      }
    }
  }

  // --- PART 2A: Exact Affine Enqueue Contract & Forward Taint in [splicePc .. continueTarget) ---
  // Gather local constants reaching splicePc from innerLoop.header.
  const constsAtSplice = new Map<number, bigint>(preLoop.invariantConsts)
  for (let pc = innerLoop.header; pc < splicePc; pc += 1) {
    if (!innerLoop.body.has(pc)) {
      continue
    }
    if (pc > innerLoop.header && jumpTargets.has(pc)) {
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        if (!invariantRegs.has(r)) {
          constsAtSplice.delete(r)
        }
      }
    }
    const inst = code[pc]!
    if (inst.op === 'LOAD_CONST') {
      constsAtSplice.set(inst.dst, inst.value)
    } else if (inst.op === 'CALL') {
      const mask = callClobbers.get(inst.target) ?? 0
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        if ((mask & (1 << r)) !== 0) {
          constsAtSplice.delete(r)
        }
      }
    } else {
      const w = instructionWriteReg(inst)
      if (w !== null) {
        constsAtSplice.delete(w)
      }
    }
  }

  const enqExpr: QueueAddrExpr[] = new Array<QueueAddrExpr>(NUM_VM_REGISTERS)
  for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
    if (r === tailReg) {
      enqExpr[r] = { kind: 'idx', delta: 0n }
    } else if (constsAtSplice.has(r)) {
      enqExpr[r] = { kind: 'const', value: constsAtSplice.get(r)! }
    } else if (invariantRegs.has(r)) {
      enqExpr[r] = { kind: 'inv_reg', reg: r }
    } else {
      enqExpr[r] = { kind: 'unknown' }
    }
  }

  const allowedTaintMask = (1 << headReg) | (1 << tailReg)
  let enqTaintMask = allowedTaintMask
  let qBaseReg = -1
  let qStride = -1n
  const writtenOffsets = new Set<bigint>()
  let tailUpdateCount = 0
  let enqueueOffset1SrcReg = -1
  const enqArithResults: QueueAddrExpr[] = []

  for (let pc = splicePc; pc < continueTarget; pc += 1) {
    const inst = code[pc]!
    if (inst.op === 'STORE_MEM') {
      if (tailUpdateCount !== 0) {
        return false
      }
      if ((enqTaintMask & (1 << inst.src)) !== 0) {
        return false
      }
      const addrE = enqExpr[inst.addrReg]!
      if (addrE.kind !== 'slot' || addrE.stride < 1n || addrE.offset < 0n || addrE.offset >= addrE.stride) {
        return false
      }
      if (qBaseReg < 0) {
        qBaseReg = addrE.baseReg
        qStride = addrE.stride
      } else if (qBaseReg !== addrE.baseReg || qStride !== addrE.stride) {
        return false
      }
      if (writtenOffsets.has(addrE.offset)) {
        return false
      }
      writtenOffsets.add(addrE.offset)
      if (addrE.offset === 0n && inst.src !== nextReg) {
        return false
      }
      if (addrE.offset === 1n) {
        enqueueOffset1SrcReg = inst.src
      }
      continue
    }

    const nextE = stepQueueAddrExpr(inst, enqExpr, invariantRegs, tailReg, disjointBoundReg)
    // Bounded queue arithmetic only (7J): reject unknown/arbitrary overflowing ADD/SUB/MUL in enqueue.
    if (inst.op === 'ADD' || inst.op === 'SUB' || inst.op === 'MUL') {
      if (nextE === null || nextE.kind === 'unknown') {
        return false
      }
      enqArithResults.push(nextE)
    }
    const w = instructionWriteReg(inst)
    if (w !== null) {
      if (w === headReg || w === curReg || w === nextReg || w === actReg) {
        return false
      }
      if (w === tailReg) {
        if (
          inst.op !== 'ADD' ||
          tailUpdateCount !== 0 ||
          nextE === null ||
          nextE.kind !== 'idx' ||
          nextE.delta !== 1n
        ) {
          return false
        }
        tailUpdateCount = 1
      }
      if (inst.op === 'LOAD_CONST') {
        enqTaintMask &= ~(1 << w)
      } else {
        const reads = instructionReadsMask(inst)
        if ((enqTaintMask & reads) !== 0) {
          enqTaintMask |= 1 << w
        } else {
          enqTaintMask &= ~(1 << w)
        }
      }
      enqExpr[w] = nextE ?? { kind: 'unknown' }
    }
  }

  if (
    qBaseReg < 0 ||
    qStride < 1n ||
    qStride > 64n ||
    !writtenOffsets.has(0n) ||
    tailUpdateCount !== 1
  ) {
    return false
  }
  const isBoundedQueueArithResult = (e: QueueAddrExpr): boolean => {
    switch (e.kind) {
      case 'const':
        return true
      case 'idx':
        return e.delta === 0n || e.delta === 1n
      case 'idx_mul':
        return e.scale === qStride
      case 'slot':
        return e.baseReg === qBaseReg && e.stride === qStride && e.offset >= 0n && e.offset < qStride
      default:
        return false
    }
  }
  for (let i = 0; i < enqArithResults.length; i += 1) {
    if (!isBoundedQueueArithResult(enqArithResults[i]!)) {
      return false
    }
  }
  if (!invariantRegs.has(qBaseReg) || disjointBoundReg === null) {
    return false
  }
  // Verify qBaseReg is statically proved >= disjointBoundReg and bounded (8C).
  const qBaseExpr = preLoop.exprs.get(qBaseReg)
  const qBaseConst = preLoop.invariantConsts.get(qBaseReg)
  if (qBaseConst !== undefined && (qBaseConst < 0n || qBaseConst > (1n << 64n))) {
    return false
  }
  const boundConst = preLoop.invariantConsts.get(disjointBoundReg)
  const qBaseGeDisjoint =
    qBaseReg === disjointBoundReg ||
    (qBaseExpr !== undefined &&
      ((qBaseExpr.kind === 'reg' && qBaseExpr.reg === disjointBoundReg) ||
        (qBaseExpr.kind === 'offset' &&
          qBaseExpr.baseReg === disjointBoundReg &&
          qBaseExpr.offset >= 0n))) ||
    (qBaseConst !== undefined && boundConst !== undefined && qBaseConst >= boundConst)
  if (!qBaseGeDisjoint) {
    return false
  }

  // --- PART 2B: Exact Affine Dequeue Contract & Forward Taint in preamblePcs ---
  interface PreambleFlowState {
    readonly expr: QueueAddrExpr[]
    taintMask: number
    headUpdates: 0 | 1 | 2
    loadedAny: boolean
    passedEmptyCheck: boolean
    loadedOffset0ToCur: boolean
    loadedOffset1Mask: number
  }

  const initPreExpr: QueueAddrExpr[] = new Array<QueueAddrExpr>(NUM_VM_REGISTERS)
  for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
    if (r === headReg) {
      initPreExpr[r] = { kind: 'idx', delta: 0n }
    } else if (preLoop.invariantConsts.has(r)) {
      initPreExpr[r] = { kind: 'const', value: preLoop.invariantConsts.get(r)! }
    } else if (invariantRegs.has(r)) {
      initPreExpr[r] = { kind: 'inv_reg', reg: r }
    } else {
      initPreExpr[r] = { kind: 'unknown' }
    }
  }

  const preStateIn = new Map<number, PreambleFlowState>()
  preStateIn.set(outerLoop.header, {
    expr: initPreExpr,
    taintMask: allowedTaintMask,
    headUpdates: 0,
    loadedAny: false,
    passedEmptyCheck: false,
    loadedOffset0ToCur: false,
    loadedOffset1Mask: 0,
  })
  const preWork: number[] = [outerLoop.header]
  const preInWork = new Set<number>([outerLoop.header])

  const mergePreState = (targetPc: number, incoming: PreambleFlowState): boolean => {
    const existing = preStateIn.get(targetPc)
    if (existing === undefined) {
      preStateIn.set(targetPc, {
        expr: [...incoming.expr],
        taintMask: incoming.taintMask,
        headUpdates: incoming.headUpdates,
        loadedAny: incoming.loadedAny,
        passedEmptyCheck: incoming.passedEmptyCheck,
        loadedOffset0ToCur: incoming.loadedOffset0ToCur,
        loadedOffset1Mask: incoming.loadedOffset1Mask,
      })
      return true
    }
    let changed = false
    for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
      if (!queueAddrExprEqual(existing.expr[r]!, incoming.expr[r]!) && existing.expr[r]!.kind !== 'unknown') {
        existing.expr[r] = { kind: 'unknown' }
        changed = true
      }
    }
    const nextTaint = existing.taintMask | incoming.taintMask
    if (nextTaint !== existing.taintMask) {
      existing.taintMask = nextTaint
      changed = true
    }
    const nextHeadUp: 0 | 1 | 2 = existing.headUpdates === incoming.headUpdates ? existing.headUpdates : 2
    if (nextHeadUp !== existing.headUpdates) {
      existing.headUpdates = nextHeadUp
      changed = true
    }
    const nextLoadedAny = existing.loadedAny || incoming.loadedAny
    if (nextLoadedAny !== existing.loadedAny) {
      existing.loadedAny = nextLoadedAny
      changed = true
    }
    const nextPassedEmpty = existing.passedEmptyCheck && incoming.passedEmptyCheck
    if (nextPassedEmpty !== existing.passedEmptyCheck) {
      existing.passedEmptyCheck = nextPassedEmpty
      changed = true
    }
    const nextLoaded0 = existing.loadedOffset0ToCur && incoming.loadedOffset0ToCur
    if (nextLoaded0 !== existing.loadedOffset0ToCur) {
      existing.loadedOffset0ToCur = nextLoaded0
      changed = true
    }
    const nextLoaded1Mask = existing.loadedOffset1Mask & incoming.loadedOffset1Mask
    if (nextLoaded1Mask !== existing.loadedOffset1Mask) {
      existing.loadedOffset1Mask = nextLoaded1Mask
      changed = true
    }
    return changed
  }

  let sawEdgeToCheck = false
  let taintAtCheck = 0
  let taintAtHeader = 0
  let taintAtPreambleExit = 0
  let preambleOffset1DstReg = -1
  let mustLoadedOffset1AtCheck = (1 << NUM_VM_REGISTERS) - 1

  while (preWork.length > 0) {
    const pc = preWork.shift()!
    preInWork.delete(pc)
    const st = preStateIn.get(pc)!
    const out: PreambleFlowState = {
      expr: [...st.expr],
      taintMask: st.taintMask,
      headUpdates: st.headUpdates,
      loadedAny: st.loadedAny,
      passedEmptyCheck: st.passedEmptyCheck,
      loadedOffset0ToCur: st.loadedOffset0ToCur,
      loadedOffset1Mask: st.loadedOffset1Mask,
    }
    const inst = code[pc]!

    // Empty-queue check (cmpPc & exitInfo.branchPc) must strictly precede dequeue & head increment (7G).
    if (pc === cmpPc || pc === exitInfo.branchPc) {
      if (st.loadedAny || st.headUpdates !== 0 || st.passedEmptyCheck) {
        return false
      }
    }

    if ((inst.op === 'JZ' || inst.op === 'JNZ') && pc !== exitInfo.branchPc) {
      if ((st.taintMask & (1 << inst.cond)) !== 0) {
        return false
      }
    }
    if (pc === exitInfo.branchPc) {
      taintAtPreambleExit |= st.taintMask
    }

    if (inst.op === 'LOAD_MEM') {
      if (!st.passedEmptyCheck || st.headUpdates !== 0) {
        return false
      }
      const addrE = st.expr[inst.addrReg]!
      if (
        addrE.kind !== 'slot' ||
        addrE.baseReg !== qBaseReg ||
        addrE.stride !== qStride ||
        addrE.offset < 0n ||
        addrE.offset >= qStride ||
        !writtenOffsets.has(addrE.offset)
      ) {
        return false
      }
      out.loadedAny = true
      if (addrE.offset === 0n) {
        if (inst.dst !== curReg) {
          return false
        }
        out.loadedOffset0ToCur = true
        out.loadedOffset1Mask &= ~(1 << inst.dst)
      } else if (addrE.offset === 1n) {
        if (preambleOffset1DstReg === -1) {
          preambleOffset1DstReg = inst.dst
        } else if (preambleOffset1DstReg !== inst.dst) {
          preambleOffset1DstReg = -2
        }
        out.loadedOffset1Mask |= 1 << inst.dst
      } else {
        out.loadedOffset1Mask &= ~(1 << inst.dst)
      }
      if (inst.dst === headReg || inst.dst === tailReg) {
        return false
      }
      out.expr[inst.dst] = { kind: 'unknown' }
      // LOAD_MEM reads untainted queue payload (guaranteed by Part 2A).
      out.taintMask &= ~(1 << inst.dst)
    } else {
      const nextE = stepQueueAddrExpr(inst, st.expr, invariantRegs, headReg, disjointBoundReg)
      // Bounded queue/state arithmetic only in preamble (7J):
      // allow ADD/SUB/MUL only when it yields bounded queue addressing/advance OR computes
      // visitedLayout's cur state-table address after empty-check and cur dequeue.
      if (inst.op === 'ADD' || inst.op === 'SUB' || inst.op === 'MUL') {
        const isBoundedQueueOp = nextE !== null && isBoundedQueueArithResult(nextE)
        const isVisitedCurAddrOp =
          (pc === visitedLayout.mulPc || pc === visitedLayout.originPc) &&
          st.passedEmptyCheck &&
          st.loadedOffset0ToCur
        if (!isBoundedQueueOp && !isVisitedCurAddrOp) {
          return false
        }
      }
      const w = instructionWriteReg(inst)
      if (w !== null) {
        if (w === tailReg) {
          return false
        }
        if (w === curReg) {
          out.loadedOffset0ToCur = false
        }
        out.loadedOffset1Mask &= ~(1 << w)
        if (w === headReg) {
          if (
            inst.op !== 'ADD' ||
            !st.passedEmptyCheck ||
            st.headUpdates !== 0 ||
            nextE === null ||
            nextE.kind !== 'idx' ||
            nextE.delta !== 1n
          ) {
            return false
          }
          out.headUpdates = 1
        }
        if (inst.op === 'LOAD_CONST') {
          out.taintMask &= ~(1 << w)
        } else {
          const reads = instructionReadsMask(inst)
          if ((st.taintMask & reads) !== 0) {
            out.taintMask |= 1 << w
          } else {
            out.taintMask &= ~(1 << w)
          }
        }
        out.expr[w] = nextE ?? { kind: 'unknown' }
      }
    }

    const succs = instructionCfgSuccessors(code, pc)
    for (let i = 0; i < succs.length; i += 1) {
      const nxt = succs[i]!
      const edgeOut: PreambleFlowState =
        pc === exitInfo.branchPc && nxt === pc + 1
          ? { ...out, passedEmptyCheck: true }
          : out
      if (nxt === checkPc) {
        if (!edgeOut.passedEmptyCheck || edgeOut.headUpdates !== 1 || !edgeOut.loadedOffset0ToCur) {
          return false
        }
        sawEdgeToCheck = true
        taintAtCheck |= edgeOut.taintMask
        mustLoadedOffset1AtCheck &= edgeOut.loadedOffset1Mask
      } else if (nxt === outerLoop.header) {
        if (!edgeOut.passedEmptyCheck || edgeOut.headUpdates !== 1 || !edgeOut.loadedOffset0ToCur) {
          return false
        }
        taintAtHeader |= edgeOut.taintMask
      } else if (preamblePcs.has(nxt)) {
        if (mergePreState(nxt, edgeOut) && !preInWork.has(nxt)) {
          preWork.push(nxt)
          preInWork.add(nxt)
        }
      } else if (outerLoop.body.has(nxt)) {
        return false
      }
    }
  }

  if (!sawEdgeToCheck) {
    return false
  }
  const checkLiveMask = liveness.liveIn[checkPc]! | liveness.liveIn[afterCheckPc]!
  if ((taintAtCheck & ~allowedTaintMask & checkLiveMask) !== 0) {
    return false
  }
  if ((taintAtHeader & ~allowedTaintMask & headerLive) !== 0) {
    return false
  }
  if ((taintAtPreambleExit & ~allowedTaintMask & liveness.liveIn[exitInfo.target]!) !== 0) {
    return false
  }

  // --- PART 3: Queue Memory Encapsulation Outside preamblePcs ---
  const boundExpr = preLoop.exprs.get(disjointBoundReg)
  const baseMatchesReg = (reg: number): boolean =>
    (visitedLayout.base.kind === 'reg' && visitedLayout.base.reg === reg) ||
    (visitedLayout.base.kind === 'const' && preLoop.allEntryConsts.get(reg) === visitedLayout.base.value)
  const baseConstVal =
    visitedLayout.base.kind === 'const'
      ? visitedLayout.base.value
      : preLoop.invariantConsts.get(visitedLayout.base.reg)

  const stateTableAffine =
    strideConst !== undefined &&
    strideConst >= 1n &&
    boundExpr !== undefined &&
    boundExpr.kind === 'affine' &&
    boundExpr.stride === strideConst &&
    baseMatchesReg(boundExpr.baseReg)
  const stateTableAlignedConst =
    strideConst !== undefined &&
    strideConst >= 1n &&
    baseConstVal !== undefined &&
    boundConst !== undefined &&
    baseConstVal >= 0n &&
    boundConst >= baseConstVal &&
    (boundConst - baseConstVal) % strideConst === 0n
  const stateTableStrictlyBelowQBase = stateTableAffine || stateTableAlignedConst
  // Unconditionally require STATE_TABLE alignment strictly below qBaseReg (7D).
  if (!stateTableStrictlyBelowQBase || strideConst === undefined) {
    return false
  }
  const stateBaseEqualsIndexBound =
    hasStrictNonNegGuard &&
    stateTableAffine &&
    boundExpr !== undefined &&
    boundExpr.kind === 'affine' &&
    boundExpr.baseReg === boundExpr.indexReg &&
    (preLoop.dereferencedRegs.has(disjointBoundReg) ||
      (baseConstVal !== undefined && baseConstVal >= 0n))

  // 3A. Exclusive queue writes (7H) & encapsulated outer-loop loads:
  // - Every STORE_MEM in outerLoop.body \ [splicePc .. continueTarget) MUST be markPc or a safe
  //   state-table aux write (cur_aux or cur_offset in [1, stride-1]), forbidding ALL ge_bound queue
  //   stores outside the enqueue block.
  // - Every LOAD_MEM inside outerLoop.body \ preamblePcs (apart from checkPc) must read < qBaseReg.
  for (const pc of outerLoop.body) {
    const inst = code[pc]!
    if (inst.op === 'STORE_MEM' && (pc < splicePc || pc >= continueTarget)) {
      if (pc !== visitedLayout.markPc) {
        const inState = visitedLayout.outerLoopStateIn.get(pc)
        if (inState === undefined) {
          return false
        }
        const af = inState[inst.addrReg]!
        const isSafeStateAuxStore =
          af.kind === 'cur_aux' ||
          (af.kind === 'cur_offset' && af.offset >= 1n && af.offset < strideConst)
        if (!isSafeStateAuxStore) {
          return false
        }
      }
    }
    if (inst.op === 'LOAD_MEM' && !preamblePcs.has(pc) && pc !== checkPc) {
      const inState = visitedLayout.outerLoopStateIn.get(pc)
      if (inState === undefined) {
        return false
      }
      const af = inState[inst.addrReg]!
      if (af.kind !== 'cur_offset' || af.offset < 0n || af.offset >= strideConst) {
        return false
      }
    }
  }

  // Compute outer exit entries & mark-dominated exit predecessors before 3B so 3B can check
  // parentStorePc dominance over every mark-dominated exit predecessor too.
  const exitEntries: { readonly target: number; readonly markDominates: boolean }[] = []
  const markDominatedExitPreds: number[] = []
  for (const [target, preds] of outerExitPreds.entries()) {
    let markDominates = preds.length > 0
    for (let i = 0; i < preds.length; i += 1) {
      if (visitedLayout.reachableWithoutMark.has(preds[i]!)) {
        markDominates = false
        break
      }
    }
    exitEntries.push({ target, markDominates })
    if (markDominates) {
      for (let i = 0; i < preds.length; i += 1) {
        markDominatedExitPreds.push(preds[i]!)
      }
    }
  }

  // 3B. Complete parentProvenFromVisited acyclicity proof (7C, 7F):
  // - head=0, tail=1 at loop entry, startReg=SYS_START_STATE on every pre-loop path,
  // - STORE_MEM [qBaseReg], startReg MUST execute on every pre-loop path (`mustStoredStartRegs`),
  // - pre-loop stores restricted strictly to queue entry 0 `[qBaseReg, qBaseReg + qStride)` with
  //   slot 0 = startReg,
  // - offset 1 loaded into `preambleOffset1DstReg` on ALL preamble paths to `checkPc`,
  // - unique `parentStorePc` writes `preambleOffset1DstReg` to `cur_offset(1)`, is dominated by
  //   `markPc`, AND dominates `innerLoop.header`, `outerLoop.header` (along paths from `markPc`),
  //   and every `markDominates` outer exit predecessor.
  let parentProvenFromVisited = false
  let preLoopInitClean =
    !preLoop.hasPreLoopWriteCall &&
    head0 === 0n &&
    tail0 === 1n &&
    preLoop.mustStoredStartRegs.has(qBaseReg)
  if (preLoopInitClean) {
    for (let i = 0; i < preLoop.preLoopStores.length; i += 1) {
      const rec = preLoop.preLoopStores[i]!
      const ae = rec.addrExpr
      if (ae === null) {
        preLoopInitClean = false
        break
      }
      const isQBaseOffset0 =
        (ae.kind === 'reg' && ae.reg === qBaseReg) ||
        (ae.kind === 'offset' && ae.baseReg === qBaseReg && ae.offset === 0n) ||
        (ae.kind === 'const' && qBaseConst !== undefined && ae.value === qBaseConst)
      const isQBaseEntry0AuxOffset =
        (ae.kind === 'offset' &&
          ae.baseReg === qBaseReg &&
          ae.offset > 0n &&
          ae.offset < qStride) ||
        (ae.kind === 'const' &&
          qBaseConst !== undefined &&
          ae.value > qBaseConst &&
          ae.value < qBaseConst + qStride)
      if (isQBaseOffset0) {
        if (!rec.srcIsStart) {
          preLoopInitClean = false
          break
        }
      } else if (!isQBaseEntry0AuxOffset) {
        preLoopInitClean = false
        break
      }
    }
  }
  if (
    preLoopInitClean &&
    startReg >= 0 &&
    preLoop.startStateRegs.has(startReg) &&
    invariantRegs.has(startReg) &&
    enqueueOffset1SrcReg === curReg &&
    preambleOffset1DstReg >= 0 &&
    (mustLoadedOffset1AtCheck & (1 << preambleOffset1DstReg)) !== 0
  ) {
    let parentRegWritesInOuter = 0
    let parentStoreOk = true
    const parentStorePcs = new Set<number>()
    for (const pc of outerLoop.body) {
      const inst = code[pc]!
      if (instructionWriteReg(inst) === preambleOffset1DstReg) {
        parentRegWritesInOuter += 1
      }
      if (
        inst.op === 'CALL' &&
        ((callClobbers.get(inst.target) ?? 0) & (1 << preambleOffset1DstReg)) !== 0
      ) {
        parentStoreOk = false
      }
      if (inst.op === 'STORE_MEM') {
        const st = visitedLayout.outerLoopStateIn.get(pc)
        const af = st !== undefined ? st[inst.addrReg]! : { kind: 'unknown' as const }
        if (af.kind === 'cur_aux') {
          parentStoreOk = false
        } else if (af.kind === 'cur_offset' && af.offset === 1n) {
          parentStorePcs.add(pc)
          if (inst.src !== preambleOffset1DstReg || visitedLayout.reachableWithoutMark.has(pc)) {
            parentStoreOk = false
          }
        }
      }
    }
    if (parentRegWritesInOuter === 1 && parentStoreOk && parentStorePcs.size === 1) {
      // Verify unique parentStorePc dominates innerLoop.header, outerLoop.header (from markPc),
      // and every mark-dominated outer exit predecessor!
      const reachableWithoutParentStore = new Set<number>()
      if (!parentStorePcs.has(visitedLayout.markPc)) {
        reachableWithoutParentStore.add(visitedLayout.markPc)
        const pDomQueue: number[] = [visitedLayout.markPc]
        let pDomHead = 0
        while (pDomHead < pDomQueue.length) {
          const curPc = pDomQueue[pDomHead]!
          pDomHead += 1
          const di = code[curPc]!
          const succs =
            di.op === 'CALL'
              ? curPc + 1 < code.length
                ? [curPc + 1]
                : []
              : instructionCfgSuccessors(code, curPc)
          for (let i = 0; i < succs.length; i += 1) {
            const nxt = succs[i]!
            if (
              !parentStorePcs.has(nxt) &&
              outerLoop.body.has(nxt) &&
              !reachableWithoutParentStore.has(nxt)
            ) {
              reachableWithoutParentStore.add(nxt)
              pDomQueue.push(nxt)
            }
          }
        }
      }
      let parentStoreDominatesAll =
        !reachableWithoutParentStore.has(innerLoop.header) &&
        !reachableWithoutParentStore.has(outerLoop.header)
      for (let i = 0; i < markDominatedExitPreds.length && parentStoreDominatesAll; i += 1) {
        if (reachableWithoutParentStore.has(markDominatedExitPreds[i]!)) {
          parentStoreDominatesAll = false
        }
      }
      if (parentStoreDominatesAll) {
        parentProvenFromVisited = true
      }
    }
  }

  // 3C. Verify EVERY LOAD_MEM reachable from ANY exit of outerLoop.body reads strictly < qBaseReg.
  return verifyPostExitLoadEncapsulation({
    code,
    loops,
    exitEntries,
    curReg,
    startReg,
    qBaseReg,
    invariantRegs,
    preLoop,
    visitedLayout,
    jumpTargets,
    stateTableStrictlyBelowQBase,
    stateBaseEqualsIndexBound,
    parentProvenFromVisited,
  })
}

/**
 * Pass 4: Genuine bytecode-to-bytecode reflective splice pass.
 * Inspects the input bytecode's natural loops, visited-table layout, true CFG dominance of
 * `markPc`, sound non-aliasing monotonicity over `outerLoop.body`, complete 3-part FIFO queue
 * encapsulation (complete CFG exits including fallthroughs, exact affine queue addressing +
 * forward taint non-leakage, and queue memory encapsulation across all outer-loop and post-exit
 * `LOAD_MEM`s), pre-loop memory bounds, and register liveness around `SYS_STEP`, then splices
 * self-loop (`next == cur`) and (only when statically proved bounded and monotonic)
 * `visited[next] != 0` early-prune guards directly into `program.code` via
 * `remapProgramInstructions` — preserving the input solver's exact action iteration order,
 * register allocation, and memory layout.
 * Note: the pre-`MUL` state-index bounds guard (`CMP_LT nextReg, stateIndexBound; JZ continue`)
 * is trap-eliminating on out-of-range states (such as `2^127 - 1`) that would otherwise overflow
 * `MUL` in the unoptimized loop, never introducing new traps while preserving exact behavior on
 * all non-trapping executions.
 */
function runPassInjectSelfLoopAndVisitedEarlyPrune(
  program: VmProgram,
): { readonly code: readonly VmInstruction[]; readonly summary: string } {
  const code = program.code
  const reachable = computeReachablePcs(code)

  let stepPc = -1
  let curReg = -1
  let actReg = -1
  let nextReg = -1
  let startReg = -1
  let hasHeuristic = false
  for (let pc = 0; pc < code.length; pc += 1) {
    if (!reachable.has(pc)) {
      continue
    }
    const inst = code[pc]!
    if (inst.op === 'SYSCALL') {
      if (inst.syscall === 'SYS_HEURISTIC') {
        hasHeuristic = true
      } else if (inst.syscall === 'SYS_START_STATE' && startReg < 0) {
        startReg = inst.dst
      } else if (inst.syscall === 'SYS_STEP' && stepPc < 0) {
        stepPc = pc
        curReg = inst.arg0 ?? -1
        actReg = inst.arg1 ?? -1
        nextReg = inst.dst
      }
    }
  }

  if (stepPc < 0 || curReg < 0 || actReg < 0 || nextReg < 0 || hasHeuristic) {
    return {
      code,
      summary: 'No unguided SYS_STEP expansion loop detected; program unchanged',
    }
  }

  const loops = detectNaturalLoops(code)
  // detectNaturalLoops sorts innermost-first
  let innerLoop: VmNaturalLoop | null = null
  let outerLoop: VmNaturalLoop | null = null
  for (let i = 0; i < loops.length; i += 1) {
    const lp = loops[i]!
    if (lp.body.has(stepPc)) {
      if (innerLoop === null) {
        innerLoop = lp
      } else if (lp.body.size > innerLoop.body.size && lp.body.has(innerLoop.header)) {
        outerLoop = lp
        break
      }
    }
  }
  if (innerLoop === null || outerLoop === null) {
    return {
      code,
      summary: 'SYS_STEP is not enclosed in nested frontier/neighbor loops; program unchanged',
    }
  }

  const callClobbers = computeCallClobberedRegisters(code)
  const callWritesMemory = computeCallWritesMemory(code)
  const callReadEffects = computeCallReadEffects(code)
  const writtenInOuter = new Set<number>()
  for (const pc of outerLoop.body) {
    const inst = code[pc]!
    if (inst.op === 'CALL') {
      const mask = callClobbers.get(inst.target) ?? 0
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        if ((mask & (1 << r)) !== 0) {
          writtenInOuter.add(r)
        }
      }
    }
    const w = instructionWriteReg(inst)
    if (w !== null) {
      writtenInOuter.add(w)
    }
  }
  const invariantRegs = new Set<number>()
  for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
    if (!writtenInOuter.has(r)) {
      invariantRegs.add(r)
    }
  }

  const preLoop = computePreLoopEntryFacts(
    code,
    outerLoop,
    invariantRegs,
    callClobbers,
    callWritesMemory,
  )
  const visitedLayout = detectVisitedTableLayout(
    code,
    outerLoop,
    innerLoop,
    stepPc,
    curReg,
    invariantRegs,
    preLoop,
    callClobbers,
    callWritesMemory,
  )
  if (visitedLayout === null) {
    return {
      code,
      summary:
        'Could not statically verify monotonic visited[cur] mark-before-expand layout; program unchanged',
    }
  }

  // Scan innerLoop after stepPc up to first STORE_MEM to inspect existing guards and find continueTarget
  const jumpTargets = collectJumpTargets(code)
  let hasEarlySelfLoopPrune = false
  let hasEarlyVisitedPrune = false
  let hasStrictNonNegGuard = false
  let hasInvalidNextGuard = false
  let invalidGuardBranchPc = -1
  let continueTarget = -1
  let splicePc = stepPc + 1
  let firstStoreAfterStep = -1

  const innerConsts = new Map<number, bigint>(preLoop.invariantConsts)
  for (let pc = stepPc + 1; pc <= innerLoop.latch; pc += 1) {
    if (!innerLoop.body.has(pc)) {
      continue
    }
    if (jumpTargets.has(pc)) {
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        if (!invariantRegs.has(r)) {
          innerConsts.delete(r)
        }
      }
    }
    const inst = code[pc]!
    if (inst.op === 'STORE_MEM') {
      firstStoreAfterStep = pc
      break
    }
    if (
      inst.op === 'CMP_EQ' &&
      ((inst.a === nextReg && inst.b === curReg) || (inst.a === curReg && inst.b === nextReg))
    ) {
      hasEarlySelfLoopPrune = true
    }
    if (inst.op === 'LOAD_MEM') {
      const fReg = inst.dst
      const nxt1 = pc + 1 <= innerLoop.latch ? code[pc + 1] : undefined
      if (nxt1 !== undefined && nxt1.op === 'JNZ' && nxt1.cond === fReg && innerLoop.body.has(nxt1.target)) {
        hasEarlyVisitedPrune = true
      }
    }
    if (
      !hasInvalidNextGuard &&
      inst.op === 'CMP_LT' &&
      inst.a === nextReg &&
      innerConsts.get(inst.b) === 0n
    ) {
      const nxt1 = pc + 1 <= innerLoop.latch ? code[pc + 1] : undefined
      if (
        nxt1 !== undefined &&
        nxt1.op === 'JNZ' &&
        nxt1.cond === inst.dst &&
        innerLoop.body.has(nxt1.target) &&
        nxt1.target > pc + 1
      ) {
        hasStrictNonNegGuard = true
        hasInvalidNextGuard = true
        invalidGuardBranchPc = pc + 1
        continueTarget = nxt1.target
        splicePc = pc + 2
      }
    } else if (
      !hasInvalidNextGuard &&
      inst.op === 'CMP_EQ' &&
      ((inst.a === nextReg && innerConsts.get(inst.b) === -1n) ||
        (inst.b === nextReg && innerConsts.get(inst.a) === -1n))
    ) {
      const nxt1 = pc + 1 <= innerLoop.latch ? code[pc + 1] : undefined
      if (
        nxt1 !== undefined &&
        nxt1.op === 'JNZ' &&
        nxt1.cond === inst.dst &&
        innerLoop.body.has(nxt1.target) &&
        nxt1.target > pc + 1
      ) {
        hasInvalidNextGuard = true
        invalidGuardBranchPc = pc + 1
        continueTarget = nxt1.target
        splicePc = pc + 2
      }
    }
    if (inst.op === 'LOAD_CONST') {
      innerConsts.set(inst.dst, inst.value)
    } else if (inst.op === 'CALL') {
      const mask = callClobbers.get(inst.target) ?? 0
      for (let r = 0; r < NUM_VM_REGISTERS; r += 1) {
        if ((mask & (1 << r)) !== 0) {
          innerConsts.delete(r)
        }
      }
    } else {
      const w = instructionWriteReg(inst)
      if (w !== null) {
        innerConsts.delete(w)
      }
    }
  }

  // Fallback continueTarget discovery from loop latch action increment/decrement if no next<0 guard
  if (continueTarget < 0 && firstStoreAfterStep > stepPc) {
    const latchInst = code[innerLoop.latch]!
    if (latchInst.op === 'JMP' && latchInst.target === innerLoop.header && innerLoop.latch > firstStoreAfterStep) {
      const prevPc = innerLoop.latch - 1
      const prevInst = code[prevPc]!
      if (
        innerLoop.body.has(prevPc) &&
        (prevInst.op === 'ADD' || prevInst.op === 'SUB') &&
        prevInst.dst === actReg &&
        (prevInst.a === actReg || prevInst.b === actReg)
      ) {
        continueTarget = prevPc
        splicePc = stepPc + 1
      }
    }
  }

  if (
    continueTarget < 0 ||
    firstStoreAfterStep < 0 ||
    splicePc >= continueTarget ||
    firstStoreAfterStep < splicePc ||
    firstStoreAfterStep >= continueTarget ||
    !innerLoop.body.has(continueTarget)
  ) {
    return {
      code,
      summary: 'No spliceable enqueue block found between SYS_STEP and action continue target; unchanged',
    }
  }

  // Verify straight-line control flow across [stepPc + 1, firstStoreAfterStep] (apart from the single
  // verified next<0 / next==-1 skip branch), ZERO writes or CALL clobbers to curReg/nextReg across
  // ALL of [stepPc + 1, firstStoreAfterStep], and that code[firstStoreAfterStep] stores nextReg.
  const firstStoreInst = code[firstStoreAfterStep]!
  if (firstStoreInst.op !== 'STORE_MEM' || firstStoreInst.src !== nextReg) {
    return {
      code,
      summary: 'First STORE_MEM after SYS_STEP does not directly enqueue nextReg; program unchanged',
    }
  }
  for (let pc = stepPc + 1; pc <= firstStoreAfterStep; pc += 1) {
    if (!innerLoop.body.has(pc) || jumpTargets.has(pc)) {
      return {
        code,
        summary: 'Non-straight-line control flow between SYS_STEP and enqueue STORE_MEM; program unchanged',
      }
    }
    const inst = code[pc]!
    if (
      (inst.op === 'JMP' ||
        inst.op === 'JZ' ||
        inst.op === 'JNZ' ||
        inst.op === 'CALL' ||
        inst.op === 'RET' ||
        inst.op === 'HALT') &&
      pc !== invalidGuardBranchPc
    ) {
      return {
        code,
        summary: 'Unexpected control-flow or CALL between SYS_STEP and enqueue STORE_MEM; program unchanged',
      }
    }
    const w = instructionWriteReg(inst)
    if (w === curReg || w === nextReg) {
      return {
        code,
        summary: 'curReg or nextReg modified between SYS_STEP and enqueue STORE_MEM; program unchanged',
      }
    }
    if (inst.op === 'CALL') {
      const mask = callClobbers.get(inst.target) ?? 0
      if ((mask & ((1 << curReg) | (1 << nextReg))) !== 0) {
        return {
          code,
          summary: 'curReg or nextReg clobbered by CALL between SYS_STEP and enqueue STORE_MEM; program unchanged',
        }
      }
    }
  }

  const liveness = computeRegisterLiveness(code)

  // Verify unified 3-part FIFO queue encapsulation contract (complete exits, exact affine FIFO + taint,
  // and queue memory encapsulation across all outer-loop and post-exit LOAD_MEMs).
  if (
    !verifyFifoQueueEncapsulationContract({
      code,
      loops,
      outerLoop,
      innerLoop,
      curReg,
      actReg,
      nextReg,
      startReg,
      splicePc,
      continueTarget,
      hasStrictNonNegGuard,
      invariantRegs,
      preLoop,
      visitedLayout,
      jumpTargets,
      liveness,
      callClobbers,
      callReadsMemory: callReadEffects.readsMemory,
      callReadRegs: callReadEffects.readRegs,
    })
  ) {
    return {
      code,
      summary:
        'Could not statically verify full FIFO queue encapsulation contract; program unchanged',
    }
  }

  let forbiddenMask = liveness.liveIn[splicePc]! | (1 << curReg) | (1 << actReg) | (1 << nextReg)
  const allowVisitedSplice =
    !hasEarlyVisitedPrune &&
    hasStrictNonNegGuard &&
    visitedLayout.canSpliceVisited &&
    visitedLayout.boundReg !== null &&
    visitedLayout.stateIndexBound !== null
  if (allowVisitedSplice) {
    if (visitedLayout.base.kind === 'reg') {
      forbiddenMask |= 1 << visitedLayout.base.reg
    }
    if (visitedLayout.stride.kind === 'reg') {
      forbiddenMask |= 1 << visitedLayout.stride.reg
    }
    forbiddenMask |= 1 << visitedLayout.boundReg
    if (visitedLayout.stateIndexBound.kind === 'reg') {
      forbiddenMask |= 1 << visitedLayout.stateIndexBound.reg
    }
  }

  const freeRegs: number[] = []
  for (let r = NUM_VM_REGISTERS - 1; r >= 0; r -= 1) {
    if ((forbiddenMask & (1 << r)) === 0) {
      freeRegs.push(r)
    }
  }
  if (freeRegs.length === 0) {
    return {
      code,
      summary: 'No dead scratch register available at SYS_STEP splice site; program unchanged',
    }
  }

  const spliceInsts: VmInstruction[] = []
  const tmp1 = freeRegs[0]!
  let splicedSelfLoop = false
  let splicedVisited = false

  if (!hasEarlySelfLoopPrune) {
    spliceInsts.push(
      { op: 'CMP_EQ', dst: tmp1, a: nextReg, b: curReg },
      { op: 'JNZ', cond: tmp1, target: continueTarget },
    )
    splicedSelfLoop = true
  }

  if (allowVisitedSplice) {
    const indexBound = visitedLayout.stateIndexBound!
    const needTwoRegs =
      visitedLayout.stride.kind !== 'one' && visitedLayout.base.kind === 'const'
    if (!needTwoRegs || freeRegs.length >= 2) {
      const tmp2 = freeRegs[1]
      // Guard state index BEFORE computing STATE_BASE + next * stride (prevents MUL/ADD overflow and OOM).
      if (indexBound.kind === 'reg') {
        spliceInsts.push(
          { op: 'CMP_LT', dst: tmp1, a: nextReg, b: indexBound.reg },
          { op: 'JZ', cond: tmp1, target: continueTarget },
        )
      } else {
        spliceInsts.push(
          { op: 'LOAD_CONST', dst: tmp1, value: indexBound.value },
          { op: 'CMP_LT', dst: tmp1, a: nextReg, b: tmp1 },
          { op: 'JZ', cond: tmp1, target: continueTarget },
        )
      }
      if (visitedLayout.stride.kind === 'one') {
        if (visitedLayout.base.kind === 'reg') {
          spliceInsts.push({ op: 'ADD', dst: tmp1, a: nextReg, b: visitedLayout.base.reg })
        } else {
          spliceInsts.push(
            { op: 'LOAD_CONST', dst: tmp1, value: visitedLayout.base.value },
            { op: 'ADD', dst: tmp1, a: nextReg, b: tmp1 },
          )
        }
      } else if (visitedLayout.stride.kind === 'reg') {
        spliceInsts.push({ op: 'MUL', dst: tmp1, a: nextReg, b: visitedLayout.stride.reg })
        if (visitedLayout.base.kind === 'reg') {
          spliceInsts.push({ op: 'ADD', dst: tmp1, a: tmp1, b: visitedLayout.base.reg })
        } else {
          spliceInsts.push(
            { op: 'LOAD_CONST', dst: tmp2!, value: visitedLayout.base.value },
            { op: 'ADD', dst: tmp1, a: tmp1, b: tmp2! },
          )
        }
      } else {
        spliceInsts.push(
          { op: 'LOAD_CONST', dst: tmp1, value: visitedLayout.stride.value },
          { op: 'MUL', dst: tmp1, a: nextReg, b: tmp1 },
        )
        if (visitedLayout.base.kind === 'reg') {
          spliceInsts.push({ op: 'ADD', dst: tmp1, a: tmp1, b: visitedLayout.base.reg })
        } else {
          spliceInsts.push(
            { op: 'LOAD_CONST', dst: tmp2!, value: visitedLayout.base.value },
            { op: 'ADD', dst: tmp1, a: tmp1, b: tmp2! },
          )
        }
      }
      spliceInsts.push(
        { op: 'LOAD_MEM', dst: tmp1, addrReg: tmp1 },
        { op: 'JNZ', cond: tmp1, target: continueTarget },
      )
      splicedVisited = true
    }
  }

  if (spliceInsts.length === 0) {
    return {
      code,
      summary: 'Early self-loop and visited[next] prune guards already present or visited guard skipped fail-closed; program unchanged',
    }
  }

  const slots: VmInstructionSlotRewrite[] = []
  for (let pc = 0; pc < code.length; pc += 1) {
    if (pc === splicePc) {
      slots.push({ before: spliceInsts, body: [code[pc]!] })
    } else {
      slots.push({ body: [code[pc]!] })
    }
  }
  const rewritten = remapProgramInstructions(code, slots)

  const parts: string[] = []
  if (splicedSelfLoop) {
    parts.push('self-loop (next==cur)')
  }
  if (splicedVisited) {
    parts.push('visited[next]')
  }
  return {
    code: rewritten,
    summary: `Spliced ${parts.join(' + ')} early-prune guards (${spliceInsts.length} instructions) directly into input bytecode at pc=${splicePc}, preserving action order and memory layout`,
  }
}

/**
 * Verifies structurally that `code` is a genuine unguided frontier graph-search solver
 * (NOT a dummy syscall-listing stub):
 * - All 5 solver syscalls (`SYS_START_STATE`, `SYS_IS_GOAL`, `SYS_NUM_ACTIONS`, `SYS_STEP`,
 *   `SYS_EMIT_ACTION`) are CFG-reachable from pc=0, and `SYS_HEURISTIC` is absent.
 * - `SYS_STEP` resides inside a natural loop (`stepLoop`) containing `STORE_MEM` and a loop branch.
 * - `SYS_IS_GOAL` resides inside an enclosing/same natural loop (`goalLoop`) containing BOTH
 *   `LOAD_MEM` and `STORE_MEM` (heap/frontier queue + state table operations) plus a conditional
 *   goal-exit branch from which `SYS_EMIT_ACTION` is CFG-reachable.
 */
function verifyFrontierGraphSolverStructure(code: readonly VmInstruction[]): boolean {
  const reachable = computeReachablePcs(code)
  let hasStart = false
  let hasNumActions = false
  let hasHeuristic = false
  const goalPcs: { readonly pc: number; readonly dst: number }[] = []
  const stepPcs: number[] = []
  const emitPcs = new Set<number>()

  for (const pc of reachable) {
    const inst = code[pc]!
    if (inst.op !== 'SYSCALL') {
      continue
    }
    switch (inst.syscall) {
      case 'SYS_START_STATE':
        hasStart = true
        break
      case 'SYS_IS_GOAL':
        goalPcs.push({ pc, dst: inst.dst })
        break
      case 'SYS_NUM_ACTIONS':
        hasNumActions = true
        break
      case 'SYS_STEP':
        stepPcs.push(pc)
        break
      case 'SYS_EMIT_ACTION':
        emitPcs.add(pc)
        break
      case 'SYS_HEURISTIC':
        hasHeuristic = true
        break
      case 'SYS_STATE_FEAT':
      case 'SYS_NUM_STATES':
        break
    }
  }

  if (
    !hasStart ||
    !hasNumActions ||
    hasHeuristic ||
    goalPcs.length === 0 ||
    stepPcs.length === 0 ||
    emitPcs.size === 0
  ) {
    return false
  }

  const loops = detectNaturalLoops(code)
  if (loops.length === 0) {
    return false
  }

  const canReachAnyEmit = (startPc: number): boolean => {
    const seen = new Set<number>([startPc])
    const q: number[] = [startPc]
    let head = 0
    while (head < q.length) {
      const p = q[head]!
      head += 1
      if (emitPcs.has(p)) {
        return true
      }
      const succs = instructionCfgSuccessors(code, p)
      for (let i = 0; i < succs.length; i += 1) {
        const s = succs[i]!
        if (!seen.has(s)) {
          seen.add(s)
          q.push(s)
        }
      }
    }
    return false
  }

  for (let si = 0; si < stepPcs.length; si += 1) {
    const stepPc = stepPcs[si]!
    let stepLoop: VmNaturalLoop | null = null
    for (let li = 0; li < loops.length; li += 1) {
      if (loops[li]!.body.has(stepPc)) {
        stepLoop = loops[li]!
        break
      }
    }
    if (stepLoop === null) {
      continue
    }
    let stepHasStore = false
    let stepHasCondBranch = false
    for (const pc of stepLoop.body) {
      const inst = code[pc]!
      if (inst.op === 'STORE_MEM') {
        stepHasStore = true
      } else if (inst.op === 'JZ' || inst.op === 'JNZ') {
        stepHasCondBranch = true
      }
    }
    if (!stepHasStore || !stepHasCondBranch) {
      continue
    }

    for (let gi = 0; gi < goalPcs.length; gi += 1) {
      const gInfo = goalPcs[gi]!
      for (let li = 0; li < loops.length; li += 1) {
        const goalLoop = loops[li]!
        if (!goalLoop.body.has(gInfo.pc) || !goalLoop.body.has(stepLoop.header)) {
          continue
        }
        let goalHasLoad = false
        let goalHasStore = false
        let goalExitReachesEmit = false
        for (const pc of goalLoop.body) {
          const inst = code[pc]!
          if (inst.op === 'LOAD_MEM') {
            goalHasLoad = true
          } else if (inst.op === 'STORE_MEM') {
            goalHasStore = true
          } else if (
            (inst.op === 'JNZ' || inst.op === 'JZ') &&
            inst.cond === gInfo.dst &&
            !goalLoop.body.has(inst.target) &&
            canReachAnyEmit(inst.target)
          ) {
            goalExitReachesEmit = true
          }
        }
        if (goalHasLoad && goalHasStore && goalExitReachesEmit) {
          return true
        }
      }
    }
  }

  return false
}

/**
 * Pass 5: Structurally gated architectural rewrite (`heuristic_priority_frontier_synthesis`,
 * `semanticsPreserving: false`). Verifies the input program is a genuine frontier graph-search
 * solver (rejecting dummy syscall stubs), then synthesizes an in-VM binary-min-heap A* solver
 * (`f = g + h` with `h`-tie-breaking) querying `SYS_HEURISTIC`, which MUST earn a sealed 1-bit
 * Blum-Hardt Ladder promotion on `F_val` to be accepted.
 */
function runPassSynthesizeHeuristicGuidedPriorityRewrite(
  program: VmProgram,
): { readonly code: readonly VmInstruction[]; readonly summary: string } {
  if (!verifyFrontierGraphSolverStructure(program.code)) {
    return {
      code: program.code,
      summary:
        'Structural CFG verification failed: input is not a valid unguided frontier graph-search solver; unchanged',
    }
  }
  const guided = buildSelfHostedGuidedSolverProgram(program.id, program.passHistory)
  return {
    code: guided.code,
    summary:
      'Architectural rewrite (heuristic_priority_frontier_synthesis, semanticsPreserving=false): synthesized in-VM binary-min-heap A* (f = g + h, h-tie-break) querying SYS_HEURISTIC; requires sealed Ladder promotion on F_val',
  }
}

/** Applies a single named reflective rewrite pass and validates the output fail-closed. */
export function applyReflectivePass(
  program: VmProgram,
  pass: ReflectivePassKind,
): ReflectiveRewriteResult {
  const preCheck = validateVmProgram(program)
  if (!preCheck.valid) {
    throw new Error(`Cannot rewrite invalid VmProgram '${program.id}': ${preCheck.errors.join('; ')}`)
  }
  const beforeBits = preCheck.descriptionBits
  const beforeInstCount = program.code.length
  const passMeta = REFLECTIVE_REWRITE_PASSES.find(p => p.kind === pass)
  if (passMeta === undefined) {
    throw new Error(`Unknown reflective pass '${String(pass)}'`)
  }

  let outCode: readonly VmInstruction[]
  let summary: string
  switch (pass) {
    case 'eliminate_dead_nops_and_dead_moves': {
      const res = runPassEliminateDeadNopsAndMoves(program.code)
      outCode = res.code
      summary = res.summary
      break
    }
    case 'fold_constants_and_identities': {
      const res = runPassFoldConstantsAndIdentities(program.code)
      outCode = res.code
      summary = res.summary
      break
    }
    case 'hoist_loop_invariants': {
      const res = runPassHoistLoopInvariants(program.code)
      outCode = res.code
      summary = res.summary
      break
    }
    case 'inject_self_loop_and_visited_early_prune': {
      const res = runPassInjectSelfLoopAndVisitedEarlyPrune(program)
      outCode = res.code
      summary = res.summary
      break
    }
    case 'synthesize_heuristic_guided_priority_rewrite': {
      const res = runPassSynthesizeHeuristicGuidedPriorityRewrite(program)
      outCode = res.code
      summary = res.summary
      break
    }
  }

  const beforeCanonical = serializeVmProgramCanonical(program)
  const nextId = `${program.id}__${pass}`
  const nextHistory = [...program.passHistory, pass]
  const candidate = createVmProgram(nextId, outCode, nextHistory)
  const postCheck = validateVmProgram(candidate)
  if (!postCheck.valid) {
    throw new Error(
      `Reflective pass '${pass}' produced invalid bytecode: ${postCheck.errors.join('; ')}`,
    )
  }

  const afterCanonical = serializeVmProgramCanonical(candidate)
  const changed = beforeCanonical !== afterCanonical

  return Object.freeze({
    pass,
    rewriteKind: passMeta.rewriteKind,
    changed,
    semanticsPreserving: passMeta.semanticsPreserving,
    beforeBits,
    afterBits: postCheck.descriptionBits,
    beforeInstCount,
    afterInstCount: candidate.code.length,
    summary,
    program: changed ? candidate : program,
  })
}

export function applyReflectivePassSequence(
  initial: VmProgram,
  passes: readonly ReflectivePassKind[],
): readonly ReflectiveRewriteResult[] {
  const results: ReflectiveRewriteResult[] = []
  let current = initial
  for (let i = 0; i < passes.length; i += 1) {
    const res = applyReflectivePass(current, passes[i]!)
    results.push(res)
    current = res.program
  }
  return Object.freeze(results)
}

// ---------------------------------------------------------------------------
// 6. Discrete Search Problem Environments, Verifier & Sealed Ladder Integration
// ---------------------------------------------------------------------------

export type VmProblemFamily =
  | 'grid_maze'
  | 'directed_graph'
  | 'branching_trap_graph'
  | 'layered_shortcut_graph'

export interface VmSearchProblem {
  readonly id: string
  readonly family: VmProblemFamily
  readonly numStates: bigint
  readonly numActions: bigint
  readonly startState: bigint
  readonly isGoal: (state: bigint) => boolean
  readonly step: (state: bigint, action: bigint) => bigint
  readonly heuristic: (state: bigint) => bigint
  readonly stateFeature?: (state: bigint, featIdx: bigint) => bigint
}

export interface VmProblemSplitSet {
  readonly train: readonly VmSearchProblem[]
  readonly val: readonly VmSearchProblem[]
  readonly eval: readonly VmSearchProblem[]
}

export function createVmHostEnvForProblem(problem: VmSearchProblem): VmHostEnv {
  return Object.freeze({
    startState: () => problem.startState,
    isGoal: (s: bigint) => problem.isGoal(s),
    numActions: () => problem.numActions,
    numStates: () => problem.numStates,
    step: (s: bigint, a: bigint) => problem.step(s, a),
    heuristic: (s: bigint) => problem.heuristic(s),
    ...(problem.stateFeature !== undefined ? { stateFeature: problem.stateFeature } : {}),
  })
}

export function verifyVmProblemSolution(
  problem: VmSearchProblem,
  actions: readonly bigint[],
): boolean {
  let cur = problem.startState
  for (let i = 0; i < actions.length; i += 1) {
    const act = actions[i]!
    if (act < 0n || act >= problem.numActions) {
      return false
    }
    const nxt = problem.step(cur, act)
    if (nxt < 0n || nxt >= problem.numStates) {
      return false
    }
    cur = nxt
  }
  return problem.isGoal(cur)
}

function toDiscreteProblem(problem: VmSearchProblem): DiscreteProblem<bigint, bigint> {
  return Object.freeze({
    id: problem.id,
    start: problem.startState,
    isGoal: (state: bigint) => problem.isGoal(state),
    step: (state: bigint, action: bigint): bigint | null => {
      if (action < 0n || action >= problem.numActions) {
        return null
      }
      const nxt = problem.step(state, action)
      return nxt < 0n ? null : nxt
    },
  })
}

function runVmBoundaryAgent(
  program: VmProgram,
  valid: boolean,
  budget: VmBudget,
  problemLookup: ReadonlyMap<string, VmSearchProblem>,
  problem: DiscreteProblem<bigint, bigint>,
  meter: BoundaryStepMeter,
): DiscreteCandidateSolution<bigint> {
  if (!valid) {
    return Object.freeze({ actions: Object.freeze([]) })
  }
  const meta = problemLookup.get(problem.id)
  if (meta === undefined) {
    return Object.freeze({ actions: Object.freeze([]) })
  }
  const env: VmHostEnv = Object.freeze({
    startState: () => problem.start,
    isGoal: (s: bigint) => problem.isGoal(s),
    numActions: () => meta.numActions,
    numStates: () => meta.numStates,
    step: (s: bigint, a: bigint): bigint => {
      if (problem.step !== undefined) {
        const nxt = problem.step(s, a)
        return nxt === null ? -1n : nxt
      }
      return meta.step(s, a)
    },
    heuristic: (s: bigint) => meta.heuristic(s),
    ...(meta.stateFeature !== undefined ? { stateFeature: meta.stateFeature } : {}),
  })
  const exec = executeVmProgram(program, env, budget, {
    externalMeter: meter,
    stepChargedByHost: problem.step !== undefined,
  })
  if (exec.haltReason !== 'halted') {
    return Object.freeze({ actions: Object.freeze([]) })
  }
  return Object.freeze({ actions: exec.emittedActions })
}

/**
 * Wraps a pure-data `VmProgram` as a `DiscreteAgent<bigint, bigint>` compatible with Link's
 * sealed `ImmutableBoundary` (`mode: 'ladder'`). Enforces `validateVmProgram(program, budget.maxDescriptionBits)`
 * fail-closed and charges every VM instruction & allocated heap word directly to the boundary's
 * unbypassable `BoundaryStepMeter`.
 */
export function createVmBoundaryAgent(
  program: VmProgram,
  budget: VmBudget,
  problemLookup: ReadonlyMap<string, VmSearchProblem>,
): DiscreteAgent<bigint, bigint> {
  const validation = validateVmProgram(program, budget.maxDescriptionBits)
  const progHash = hashVmProgram(program)
  const valid = validation.valid
  const solve = (p: DiscreteProblem<bigint, bigint>, m: BoundaryStepMeter) =>
    runVmBoundaryAgent(program, valid, budget, problemLookup, p, m)
  return Object.freeze({
    id: `${program.id}:${progHash.slice(0, 12)}`,
    descriptionBits: valid ? validation.descriptionBits : budget.maxDescriptionBits + 1n,
    solve,
  })
}

// ---------------------------------------------------------------------------
// 7. Behavioral Equivalence & Sealed Ladder Reflective Upgrade Certification
// ---------------------------------------------------------------------------

export interface BehavioralEquivalenceProblemRecord {
  readonly problemId: string
  readonly actionsIdentical: boolean
  readonly bothVerified: boolean
  readonly beforeInstructions: bigint
  readonly afterInstructions: bigint
  readonly beforePeakMemWords: bigint
  readonly afterPeakMemWords: bigint
  readonly beforeEnvSteps: bigint
  readonly afterEnvSteps: bigint
}

export interface BehavioralEquivalenceResult {
  readonly equivalent: boolean
  readonly strictlyLowerInstructions: boolean
  readonly strictlyLowerOrEqualDescriptionBits: boolean
  readonly strictlyLowerDescriptionBits: boolean
  readonly strictlyLowerOrEqualPeakMem: boolean
  readonly beforeDescriptionBits: bigint
  readonly afterDescriptionBits: bigint
  readonly totalBeforeInstructions: bigint
  readonly totalAfterInstructions: bigint
  readonly totalBeforePeakMemWords: bigint
  readonly totalAfterPeakMemWords: bigint
  readonly records: readonly BehavioralEquivalenceProblemRecord[]
}

function actionArraysEqual(a: readonly bigint[], b: readonly bigint[]): boolean {
  if (a.length !== b.length) {
    return false
  }
  for (let i = 0; i < a.length; i += 1) {
    if (a[i] !== b[i]) {
      return false
    }
  }
  return true
}

/**
 * Verifies exact behavioral equivalence between `beforeProgram` and `afterProgram` across a suite:
 * - Bit-identical emitted action sequences on every problem
 * - 100% ground-verifier validity on every problem
 * - Exact hardware-true metering deltas on instructions, peak memory words, env steps, and B_dl.
 */
export function verifyBehavioralEquivalence(
  beforeProgram: VmProgram,
  afterProgram: VmProgram,
  problems: readonly VmSearchProblem[],
  budget: VmBudget,
): BehavioralEquivalenceResult {
  const beforeBits = vmProgramDescriptionBits(beforeProgram)
  const afterBits = vmProgramDescriptionBits(afterProgram)
  const records: BehavioralEquivalenceProblemRecord[] = []
  let equivalent = problems.length > 0
  let totalBeforeInstructions = 0n
  let totalAfterInstructions = 0n
  let totalBeforePeakMemWords = 0n
  let totalAfterPeakMemWords = 0n

  for (let i = 0; i < problems.length; i += 1) {
    const prob = problems[i]!
    const env = createVmHostEnvForProblem(prob)
    const beforeExec = executeVmProgram(beforeProgram, env, budget)
    const afterExec = executeVmProgram(afterProgram, env, budget)
    const beforeOk =
      beforeExec.haltReason === 'halted' && verifyVmProblemSolution(prob, beforeExec.emittedActions)
    const afterOk =
      afterExec.haltReason === 'halted' && verifyVmProblemSolution(prob, afterExec.emittedActions)
    const identical =
      beforeExec.haltReason === afterExec.haltReason &&
      actionArraysEqual(beforeExec.emittedActions, afterExec.emittedActions)

    if (!identical || !beforeOk || !afterOk) {
      equivalent = false
    }

    totalBeforeInstructions += beforeExec.instructionsExecuted
    totalAfterInstructions += afterExec.instructionsExecuted
    totalBeforePeakMemWords += beforeExec.peakMemWords
    totalAfterPeakMemWords += afterExec.peakMemWords

    records.push(
      Object.freeze({
        problemId: prob.id,
        actionsIdentical: identical,
        bothVerified: beforeOk && afterOk,
        beforeInstructions: beforeExec.instructionsExecuted,
        afterInstructions: afterExec.instructionsExecuted,
        beforePeakMemWords: beforeExec.peakMemWords,
        afterPeakMemWords: afterExec.peakMemWords,
        beforeEnvSteps: beforeExec.envStepsUsed,
        afterEnvSteps: afterExec.envStepsUsed,
      }),
    )
  }

  return Object.freeze({
    equivalent,
    strictlyLowerInstructions: totalAfterInstructions < totalBeforeInstructions,
    strictlyLowerOrEqualDescriptionBits: afterBits <= beforeBits,
    strictlyLowerDescriptionBits: afterBits < beforeBits,
    strictlyLowerOrEqualPeakMem: totalAfterPeakMemWords <= totalBeforePeakMemWords,
    beforeDescriptionBits: beforeBits,
    afterDescriptionBits: afterBits,
    totalBeforeInstructions,
    totalAfterInstructions,
    totalBeforePeakMemWords,
    totalAfterPeakMemWords,
    records: Object.freeze(records),
  })
}

export interface ReflectiveCertificationResult {
  readonly certified: boolean
  readonly pass: ReflectivePassKind
  readonly semanticsPreserving: boolean
  readonly valNonRegression: boolean
  readonly trainValidityRate: ExactRatio
  readonly trainInstructionsBefore: bigint
  readonly trainInstructionsAfter: bigint
  readonly trainEnvStepsBefore: bigint
  readonly trainEnvStepsAfter: bigint
  readonly trainPeakMemBefore: bigint
  readonly trainPeakMemAfter: bigint
  readonly beforeDescriptionBits: bigint
  readonly afterDescriptionBits: bigint
  readonly equivalence: BehavioralEquivalenceResult | null
  readonly ladderDecision: LadderPromotionDecision
  readonly reason: string
}

/**
 * Sealed 1-bit non-regression check over disjoint `F_val`:
 * - Returns `false` if `valProblemLookup` is empty or if `afterProgram` loses ANY `F_val` task
 *   solved by `beforeProgram`.
 * - When `requireIdenticalActions` is `true` (semantics-preserving candidates), also rejects any
 *   action divergence on halted tasks, any invalid early halt replacing a budgeted run, or any
 *   newly introduced runtime fault (`invalid_program`, `arithmetic_overflow`, `stack_overflow`).
 * Exposes strictly 1 bit (`boolean`), leaking zero per-problem `F_val` scores.
 */
function verifySealedValNonRegression(
  beforeProgram: VmProgram,
  afterProgram: VmProgram,
  valProblemLookup: ReadonlyMap<string, VmSearchProblem>,
  budget: VmBudget,
  requireIdenticalActions: boolean,
): boolean {
  if (valProblemLookup.size === 0) {
    return false
  }
  let solvedBefore = 0n
  let solvedAfter = 0n
  for (const prob of valProblemLookup.values()) {
    const env = createVmHostEnvForProblem(prob)
    const bVal = executeVmProgram(beforeProgram, env, budget)
    const aVal = executeVmProgram(afterProgram, env, budget)
    const bSolved =
      bVal.haltReason === 'halted' && verifyVmProblemSolution(prob, bVal.emittedActions)
    const aSolved =
      aVal.haltReason === 'halted' && verifyVmProblemSolution(prob, aVal.emittedActions)
    if (bSolved) {
      solvedBefore += 1n
    }
    if (aSolved) {
      solvedAfter += 1n
    }
    if (bSolved && !aSolved) {
      return false
    }
    if (requireIdenticalActions) {
      if (
        bVal.haltReason === 'halted' &&
        aVal.haltReason === 'halted' &&
        !actionArraysEqual(bVal.emittedActions, aVal.emittedActions)
      ) {
        return false
      }
      if (aVal.haltReason === 'halted' && !aSolved && bVal.haltReason !== 'halted') {
        return false
      }
      if (
        (aVal.haltReason === 'invalid_program' ||
          aVal.haltReason === 'arithmetic_overflow' ||
          aVal.haltReason === 'stack_overflow') &&
        aVal.haltReason !== bVal.haltReason
      ) {
        return false
      }
    }
  }
  return solvedAfter >= solvedBefore
}

/**
 * Certifies a candidate reflective bytecode rewrite under identical `VmBudget`:
 * - Semantics-preserving passes (`1..4`): requires 100% bit-identical action equivalence AND
 *   strict reduction in instructions/memory/bits on `F_train`, AND mandatory 1-bit sealed `F_val`
 *   non-regression verification (never approving candidates that regress on `F_val`), AND submits
 *   to the sealed 1-bit Blum-Hardt `ImmutableBoundary` Ladder on disjoint `F_val`.
 * - Algorithmic upgrades (`5`): requires 100% ground-verifier validity on `F_train`, strict
 *   reduction in `envStepsUsed`, valid `B_dl <= maxDescriptionBits`, `F_val` non-regression,
 *   AND a **true `promoted: true` 1-bit promotion on the sealed `ImmutableBoundary` Ladder**!
 */
export function certifyReflectiveUpgrade(options: {
  readonly beforeProgram: VmProgram
  readonly afterProgram: VmProgram
  readonly pass: ReflectivePassKind
  readonly semanticsPreserving: boolean
  readonly trainProblems: readonly VmSearchProblem[]
  readonly valLadderBoundary: ImmutableBoundary<bigint, bigint>
  readonly valProblemLookup: ReadonlyMap<string, VmSearchProblem>
  readonly budget: VmBudget
}): ReflectiveCertificationResult {
  const {
    beforeProgram,
    afterProgram,
    pass,
    semanticsPreserving,
    trainProblems,
    valLadderBoundary,
    valProblemLookup,
    budget,
  } = options

  const valCheck = validateVmProgram(afterProgram, budget.maxDescriptionBits)
  const beforeBits = vmProgramDescriptionBits(beforeProgram)
  const afterBits = valCheck.descriptionBits

  let trainSolvedAfter = 0n
  let trainInstructionsBefore = 0n
  let trainInstructionsAfter = 0n
  let trainEnvStepsBefore = 0n
  let trainEnvStepsAfter = 0n
  let trainPeakMemBefore = 0n
  let trainPeakMemAfter = 0n

  for (let i = 0; i < trainProblems.length; i += 1) {
    const prob = trainProblems[i]!
    const env = createVmHostEnvForProblem(prob)
    const bExec = executeVmProgram(beforeProgram, env, budget)
    const aExec = executeVmProgram(afterProgram, env, budget)
    trainInstructionsBefore += bExec.instructionsExecuted
    trainInstructionsAfter += aExec.instructionsExecuted
    trainEnvStepsBefore += bExec.envStepsUsed
    trainEnvStepsAfter += aExec.envStepsUsed
    trainPeakMemBefore += bExec.peakMemWords
    trainPeakMemAfter += aExec.peakMemWords
    if (aExec.haltReason === 'halted' && verifyVmProblemSolution(prob, aExec.emittedActions)) {
      trainSolvedAfter += 1n
    }
  }

  const trainValidityRate =
    trainProblems.length > 0 ? makeRatio(trainSolvedAfter, BigInt(trainProblems.length)) : ZERO_RATIO

  if (!valCheck.valid) {
    return Object.freeze({
      certified: false,
      pass,
      semanticsPreserving,
      valNonRegression: false,
      trainValidityRate,
      trainInstructionsBefore,
      trainInstructionsAfter,
      trainEnvStepsBefore,
      trainEnvStepsAfter,
      trainPeakMemBefore,
      trainPeakMemAfter,
      beforeDescriptionBits: beforeBits,
      afterDescriptionBits: afterBits,
      equivalence: null,
      ladderDecision: Object.freeze({
        promoted: false,
        promotionCount: valLadderBoundary.ladderPromotionCount(),
        championHash: valLadderBoundary.ladderChampionHash(),
      }),
      reason: `Candidate bytecode failed fail-closed validation: ${valCheck.errors.join('; ')}`,
    })
  }

  const candidateAgent = createVmBoundaryAgent(afterProgram, budget, valProblemLookup)
  const candidateHash = hashVmProgram(afterProgram)
  const ladderDecision = valLadderBoundary.proposeLadderPromotion(candidateAgent, candidateHash)

  if (semanticsPreserving) {
    const eq = verifyBehavioralEquivalence(beforeProgram, afterProgram, trainProblems, budget)
    const valNonRegression = verifySealedValNonRegression(
      beforeProgram,
      afterProgram,
      valProblemLookup,
      budget,
      true,
    )
    const strictlyImprovedCost =
      eq.strictlyLowerInstructions ||
      eq.strictlyLowerDescriptionBits ||
      eq.totalAfterPeakMemWords < eq.totalBeforePeakMemWords
    const noCostRegression =
      eq.totalAfterInstructions <= eq.totalBeforeInstructions &&
      eq.totalAfterPeakMemWords <= eq.totalBeforePeakMemWords
    const certified = eq.equivalent && strictlyImprovedCost && noCostRegression && valNonRegression
    let reason: string
    if (certified) {
      reason = ladderDecision.promoted
        ? 'Certified exact behavioral equivalence + strict cost drop + sealed F_val non-regression + sealed Ladder promotion'
        : 'Certified exact behavioral equivalence + strict cost drop + verified sealed F_val non-regression'
    } else if (!valNonRegression) {
      reason = 'Rejected: failed mandatory sealed F_val non-regression check'
    } else {
      reason = 'Rejected: failed exact behavioral equivalence or strict cost reduction on F_train'
    }
    return Object.freeze({
      certified,
      pass,
      semanticsPreserving: true,
      valNonRegression,
      trainValidityRate,
      trainInstructionsBefore,
      trainInstructionsAfter,
      trainEnvStepsBefore,
      trainEnvStepsAfter,
      trainPeakMemBefore,
      trainPeakMemAfter,
      beforeDescriptionBits: beforeBits,
      afterDescriptionBits: afterBits,
      equivalence: eq,
      ladderDecision,
      reason,
    })
  }

  // Non-equivalence-preserving architectural synthesis upgrade (e.g. FIFO BFS -> A*):
  // MUST achieve 100% train validity, strictly reduce envStepsUsed, satisfy F_val non-regression,
  // AND earn a true 1-bit Ladder promotion on F_val!
  const allTrainValid = trainSolvedAfter === BigInt(trainProblems.length) && trainProblems.length > 0
  const envStepsImproved = trainEnvStepsAfter < trainEnvStepsBefore
  const valNonRegression = verifySealedValNonRegression(
    beforeProgram,
    afterProgram,
    valProblemLookup,
    budget,
    false,
  )
  const certified =
    allTrainValid && envStepsImproved && ladderDecision.promoted && valNonRegression

  return Object.freeze({
    certified,
    pass,
    semanticsPreserving: false,
    valNonRegression,
    trainValidityRate,
    trainInstructionsBefore,
    trainInstructionsAfter,
    trainEnvStepsBefore,
    trainEnvStepsAfter,
    trainPeakMemBefore,
    trainPeakMemAfter,
    beforeDescriptionBits: beforeBits,
    afterDescriptionBits: afterBits,
    equivalence: null,
    ladderDecision,
    reason: certified
      ? 'Certified architectural upgrade: 100% train validity + lower env steps + sealed F_val non-regression + 1-bit Ladder promotion'
      : `Rejected architectural upgrade (allTrainValid=${allTrainValid}, envStepsImproved=${envStepsImproved}, valNonRegression=${valNonRegression}, ladderPromoted=${ladderDecision.promoted})`,
  })
}

// ---------------------------------------------------------------------------
// 8. Deterministic Multi-Topology Benchmark Problem Builders (F_train, F_val, F_eval)
// ---------------------------------------------------------------------------

export function buildGridMazeProblem(options: {
  readonly id: string
  readonly width: number
  readonly height: number
  readonly startX: number
  readonly startY: number
  readonly goalX: number
  readonly goalY: number
  readonly walls: readonly (readonly [number, number])[]
}): VmSearchProblem {
  const { id, width, height, startX, startY, goalX, goalY, walls } = options
  const wallSet = new Set<number>()
  for (let i = 0; i < walls.length; i += 1) {
    const [wx, wy] = walls[i]!
    wallSet.add(wy * width + wx)
  }
  const wBig = BigInt(width)
  const hBig = BigInt(height)
  const goalXBig = BigInt(goalX)
  const goalYBig = BigInt(goalY)
  const startState = BigInt(startY * width + startX)
  const goalState = BigInt(goalY * width + goalX)
  const numStates = wBig * hBig

  // 4 actions: 0=Right(+x), 1=Down(+y), 2=Left(-x), 3=Up(-y).
  // Bumping a wall or boundary returns the current state (realistic self-loop).
  const step = (state: bigint, action: bigint): bigint => {
    if (state < 0n || state >= numStates) {
      return -1n
    }
    const x = state % wBig
    const y = state / wBig
    let nx = x
    let ny = y
    if (action === 0n) {
      nx = x + 1n
    } else if (action === 1n) {
      ny = y + 1n
    } else if (action === 2n) {
      nx = x - 1n
    } else if (action === 3n) {
      ny = y - 1n
    } else {
      return -1n
    }
    if (nx < 0n || nx >= wBig || ny < 0n || ny >= hBig) {
      return state
    }
    const nextIdx = Number(ny * wBig + nx)
    if (wallSet.has(nextIdx)) {
      return state
    }
    return BigInt(nextIdx)
  }

  // Exact admissible Manhattan distance heuristic
  const heuristic = (state: bigint): bigint => {
    const x = state % wBig
    const y = state / wBig
    return absBigInt(goalXBig - x) + absBigInt(goalYBig - y)
  }

  const stateFeature = (state: bigint, featIdx: bigint): bigint => {
    const x = state % wBig
    const y = state / wBig
    if (featIdx === 0n) {
      return x
    }
    if (featIdx === 1n) {
      return y
    }
    if (featIdx === 2n) {
      return goalXBig
    }
    if (featIdx === 3n) {
      return goalYBig
    }
    return numStates
  }

  return Object.freeze({
    id,
    family: 'grid_maze',
    numStates,
    numActions: 4n,
    startState,
    isGoal: (s: bigint) => s === goalState,
    step,
    heuristic,
    stateFeature,
  })
}

/**
 * Builds a deterministic branching-trap / layered directed graph with explicit self-loops,
 * back-edges, decoy dead-end fans, and an exact admissible layer-distance heuristic.
 * Non-grid topology proving the VM bytecode generalizes beyond 2D grids.
 */
export function buildLayeredDecoyGraphProblem(options: {
  readonly id: string
  readonly family: 'directed_graph' | 'branching_trap_graph' | 'layered_shortcut_graph'
  readonly layers: number
  readonly widthPerLayer: number
  readonly decoyDepth: number
}): VmSearchProblem {
  const { id, family, layers, widthPerLayer, decoyDepth } = options
  // Layout:
  // - Main spine nodes: layer L in [0..layers-1], lane c in [0..widthPerLayer-1]
  //   id = L * widthPerLayer + c. Start = 0 (layer 0, lane 0), Goal = (layers-1)*widthPerLayer + (widthPerLayer-1).
  // - Extra decoy chain nodes branching off early/middle layers with self-loops and back-edges.
  const mainCount = layers * widthPerLayer
  const decoyBranches = layers - 1
  const totalStates = mainCount + decoyBranches * decoyDepth
  const startState = 0n
  const goalState = BigInt(mainCount - 1)

  const table: number[][] = Array.from({ length: totalStates }, (_, s) => [s, s, s, s])
  const layerOf: number[] = new Array<number>(totalStates).fill(0)

  for (let l = 0; l < layers; l += 1) {
    for (let c = 0; c < widthPerLayer; c += 1) {
      const s = l * widthPerLayer + c
      layerOf[s] = l
      // Action 0: decoy or sideways/self-loop (blind BFS explores action 0 first!)
      if (c === 0 && l < decoyBranches && decoyDepth > 0) {
        const decoyHead = mainCount + l * decoyDepth
        table[s]![0] = decoyHead
      } else if (c > 0) {
        // Back-edge to earlier lane or self-loop
        table[s]![0] = l * widthPerLayer + (c - 1)
      } else {
        table[s]![0] = s
      }
      // Action 1: self-loop or back-edge to previous layer (creates heavy self-loops/cycles!)
      table[s]![1] = l > 0 ? (l - 1) * widthPerLayer + c : s
      // Action 2: advance lane in same layer (or self-loop at right edge)
      table[s]![2] = c + 1 < widthPerLayer ? l * widthPerLayer + (c + 1) : s
      // Action 3: advance to next layer (progress toward goal!)
      table[s]![3] = l + 1 < layers ? (l + 1) * widthPerLayer + c : s
    }
  }

  for (let b = 0; b < decoyBranches; b += 1) {
    for (let d = 0; d < decoyDepth; d += 1) {
      const s = mainCount + b * decoyDepth + d
      // Decoy node is (d + 1) steps further from returning to main spine layer b
      layerOf[s] = b - (d + 1)
      // Action 0: deeper into decoy chain (or self-loop at tip)
      table[s]![0] = d + 1 < decoyDepth ? s + 1 : s
      // Action 1: self-loop
      table[s]![1] = s
      // Action 2: self-loop or cycle back to decoy root
      table[s]![2] = mainCount + b * decoyDepth
      // Action 3: return one step toward main spine
      table[s]![3] = d > 0 ? s - 1 : b * widthPerLayer
    }
  }

  const numStates = BigInt(totalStates)
  const maxLayer = layers - 1

  // Exact admissible lower bound on remaining steps to goalState:
  // Every step increases layerOf by at most 1 (and lane by at most 1 on main spine, never both!).
  const heuristic = (state: bigint): bigint => {
    const idx = Number(state)
    if (idx < 0 || idx >= totalStates) {
      return 0n
    }
    if (idx < mainCount) {
      const c = idx % widthPerLayer
      const l = (idx - c) / widthPerLayer
      return BigInt((maxLayer - l) + (widthPerLayer - 1 - c))
    }
    // Decoy node must at least exit back to spine layer b (d + 1 steps) and reach goal
    const rel = idx - mainCount
    const d = rel % decoyDepth
    const b = (rel - d) / decoyDepth
    return BigInt(d + 1 + (maxLayer - b) + (widthPerLayer - 1))
  }

  const step = (state: bigint, action: bigint): bigint => {
    const sIdx = Number(state)
    const aIdx = Number(action)
    if (sIdx < 0 || sIdx >= totalStates || aIdx < 0 || aIdx >= 4) {
      return -1n
    }
    return BigInt(table[sIdx]![aIdx]!)
  }

  return Object.freeze({
    id,
    family,
    numStates,
    numActions: 4n,
    startState,
    isGoal: (s: bigint) => s === goalState,
    step,
    heuristic,
  })
}

/**
 * Constructs three strictly disjoint benchmark splits (`F_train`, `F_val`, `F_eval`) spanning
 * grid mazes, multi-room barriers, U-shaped detours, and non-grid decoy/layered graphs.
 */
export function buildDefaultReflectiveBenchmarkSplits(): VmProblemSplitSet {
  const train: readonly VmSearchProblem[] = Object.freeze([
    buildGridMazeProblem({
      id: 'train_grid_4x4',
      width: 4,
      height: 4,
      startX: 0,
      startY: 0,
      goalX: 3,
      goalY: 3,
      walls: [
        [1, 0],
        [1, 1],
        [2, 2],
      ],
    }),
    buildGridMazeProblem({
      id: 'train_grid_5x5_barrier',
      width: 5,
      height: 5,
      startX: 0,
      startY: 0,
      goalX: 4,
      goalY: 4,
      walls: [
        [2, 0],
        [2, 1],
        [2, 2],
        [1, 3],
      ],
    }),
    buildLayeredDecoyGraphProblem({
      id: 'train_graph_decoy_small',
      family: 'directed_graph',
      layers: 4,
      widthPerLayer: 2,
      decoyDepth: 3,
    }),
    buildGridMazeProblem({
      id: 'train_grid_6x6_corridor',
      width: 6,
      height: 6,
      startX: 0,
      startY: 0,
      goalX: 5,
      goalY: 5,
      walls: [
        [1, 1],
        [1, 2],
        [1, 3],
        [3, 2],
        [3, 3],
        [3, 4],
      ],
    }),
  ])

  const val: readonly VmSearchProblem[] = Object.freeze([
    buildGridMazeProblem({
      id: 'val_grid_5x5_pillars',
      width: 5,
      height: 5,
      startX: 0,
      startY: 0,
      goalX: 4,
      goalY: 4,
      walls: [
        [1, 1],
        [3, 1],
        [2, 3],
      ],
    }),
    buildGridMazeProblem({
      id: 'val_grid_7x7_zigzag',
      width: 7,
      height: 7,
      startX: 0,
      startY: 0,
      goalX: 6,
      goalY: 6,
      walls: [
        [2, 0],
        [2, 1],
        [2, 2],
        [2, 3],
        [4, 3],
        [4, 4],
        [4, 5],
        [4, 6],
      ],
    }),
    buildGridMazeProblem({
      id: 'val_grid_10x10_rooms',
      width: 10,
      height: 10,
      startX: 0,
      startY: 0,
      goalX: 9,
      goalY: 9,
      walls: [
        [3, 0],
        [3, 1],
        [3, 2],
        [3, 3],
        [3, 5],
        [3, 6],
        [6, 2],
        [6, 3],
        [6, 4],
        [6, 5],
        [6, 6],
      ],
    }),
    buildLayeredDecoyGraphProblem({
      id: 'val_graph_trap_large',
      family: 'branching_trap_graph',
      layers: 10,
      widthPerLayer: 4,
      decoyDepth: 10,
    }),
    buildGridMazeProblem({
      id: 'val_grid_13x13_gates',
      width: 13,
      height: 13,
      startX: 0,
      startY: 0,
      goalX: 12,
      goalY: 12,
      walls: [
        [4, 0],
        [4, 1],
        [4, 2],
        [4, 3],
        [4, 4],
        [4, 5],
        [8, 6],
        [8, 7],
        [8, 8],
        [8, 9],
        [8, 10],
        [8, 11],
      ],
    }),
    buildGridMazeProblem({
      id: 'val_grid_15x15_chamber',
      width: 15,
      height: 15,
      startX: 0,
      startY: 0,
      goalX: 14,
      goalY: 14,
      walls: [
        [5, 1],
        [5, 2],
        [5, 3],
        [5, 4],
        [5, 5],
        [5, 6],
        [10, 7],
        [10, 8],
        [10, 9],
        [10, 10],
        [10, 11],
        [10, 12],
      ],
    }),
  ])

  const evalSplit: readonly VmSearchProblem[] = Object.freeze([
    buildGridMazeProblem({
      id: 'eval_grid_5x5_open',
      width: 5,
      height: 5,
      startX: 0,
      startY: 0,
      goalX: 4,
      goalY: 4,
      walls: [
        [2, 1],
        [1, 3],
      ],
    }),
    buildLayeredDecoyGraphProblem({
      id: 'eval_graph_small_cycles',
      family: 'directed_graph',
      layers: 5,
      widthPerLayer: 2,
      decoyDepth: 3,
    }),
    buildGridMazeProblem({
      id: 'eval_grid_9x9_u_detour',
      width: 9,
      height: 9,
      startX: 0,
      startY: 0,
      goalX: 8,
      goalY: 8,
      walls: [
        [4, 2],
        [4, 3],
        [4, 4],
        [4, 5],
        [3, 5],
        [2, 5],
      ],
    }),
    buildLayeredDecoyGraphProblem({
      id: 'eval_graph_trap_100',
      family: 'branching_trap_graph',
      layers: 8,
      widthPerLayer: 3,
      decoyDepth: 11,
    }),
    buildGridMazeProblem({
      id: 'eval_grid_14x14_maze',
      width: 14,
      height: 14,
      startX: 0,
      startY: 0,
      goalX: 13,
      goalY: 13,
      walls: [
        [4, 1],
        [4, 2],
        [4, 3],
        [4, 4],
        [4, 5],
        [9, 7],
        [9, 8],
        [9, 9],
        [9, 10],
        [9, 11],
      ],
    }),
    buildGridMazeProblem({
      id: 'eval_grid_15x15_staggered',
      width: 15,
      height: 15,
      startX: 0,
      startY: 0,
      goalX: 14,
      goalY: 14,
      walls: [
        [3, 0],
        [3, 1],
        [3, 2],
        [3, 3],
        [7, 4],
        [7, 5],
        [7, 6],
        [7, 7],
        [11, 8],
        [11, 9],
        [11, 10],
        [11, 11],
      ],
    }),
    buildGridMazeProblem({
      id: 'eval_grid_16x16_corridors',
      width: 16,
      height: 16,
      startX: 0,
      startY: 0,
      goalX: 15,
      goalY: 15,
      walls: [
        [5, 0],
        [5, 1],
        [5, 2],
        [5, 3],
        [5, 4],
        [5, 5],
        [10, 8],
        [10, 9],
        [10, 10],
        [10, 11],
        [10, 12],
        [10, 13],
      ],
    }),
    buildLayeredDecoyGraphProblem({
      id: 'eval_graph_layered_180',
      family: 'layered_shortcut_graph',
      layers: 12,
      widthPerLayer: 4,
      decoyDepth: 12,
    }),
  ])

  return Object.freeze({
    train,
    val,
    eval: evalSplit,
  })
}

// ---------------------------------------------------------------------------
// 9. End-to-End Reflective Self-Improvement Loop (A_0 -> A_1 -> ... -> A*)
// ---------------------------------------------------------------------------

export interface ReflectiveProblemOutcome {
  readonly problemId: string
  readonly family: VmProblemFamily
  readonly solved: boolean
  readonly haltReason: VmHaltReason
  readonly pathLength: bigint
  readonly instructionsExecuted: bigint
  readonly peakMemWords: bigint
  readonly envStepsUsed: bigint
}

export interface ReflectiveSplitMetrics {
  readonly programId: string
  readonly programHash: string
  readonly descriptionBits: bigint
  readonly instructionCount: number
  readonly solvedCount: bigint
  readonly totalProblems: bigint
  readonly solveRate: ExactRatio
  readonly totalInstructionsExecuted: bigint
  readonly totalPeakMemWords: bigint
  readonly totalEnvStepsUsed: bigint
  readonly outcomes: readonly ReflectiveProblemOutcome[]
}

export interface ReflectiveIterationRecord {
  readonly round: number
  readonly pass: ReflectivePassKind
  readonly semanticsPreserving: boolean
  readonly changed: boolean
  readonly accepted: boolean
  readonly ladderPromoted: boolean
  readonly ladderPromotionCount: bigint
  readonly beforeDescriptionBits: bigint
  readonly afterDescriptionBits: bigint
  readonly beforeInstCount: number
  readonly afterInstCount: number
  readonly trainInstructionsBefore: bigint
  readonly trainInstructionsAfter: bigint
  readonly trainEnvStepsBefore: bigint
  readonly trainEnvStepsAfter: bigint
  readonly summary: string
  readonly certificationReason: string
}

export interface ReflectiveSelfImprovementReport {
  readonly budget: VmBudget
  readonly baselineProgram: VmProgram
  readonly finalProgram: VmProgram
  readonly ladderPromotionCount: bigint
  readonly finalChampionHash: string
  readonly iterations: readonly ReflectiveIterationRecord[]
  readonly baselineEval: ReflectiveSplitMetrics
  readonly finalEval: ReflectiveSplitMetrics
  readonly evalSolvedGain: bigint
  readonly evalInstructionsSaved: bigint
  readonly evalEnvStepsSaved: bigint
  readonly evalPeakMemSaved: bigint
}

export const DEFAULT_REFLECTIVE_VM_BUDGET: VmBudget = Object.freeze({
  maxInstructions: 12_000n,
  maxMemWords: 16_384n,
  maxCallDepth: 32n,
  maxDescriptionBits: 8_192n,
})

export function evaluateVmProgramOnSplit(
  program: VmProgram,
  problems: readonly VmSearchProblem[],
  budget: VmBudget,
): ReflectiveSplitMetrics {
  const descriptionBits = vmProgramDescriptionBits(program)
  const programHash = hashVmProgram(program)
  const outcomes: ReflectiveProblemOutcome[] = []
  let solvedCount = 0n
  let totalInstructionsExecuted = 0n
  let totalPeakMemWords = 0n
  let totalEnvStepsUsed = 0n

  for (let i = 0; i < problems.length; i += 1) {
    const prob = problems[i]!
    const env = createVmHostEnvForProblem(prob)
    const exec = executeVmProgram(program, env, budget)
    const solved =
      exec.haltReason === 'halted' && verifyVmProblemSolution(prob, exec.emittedActions)
    if (solved) {
      solvedCount += 1n
    }
    totalInstructionsExecuted += exec.instructionsExecuted
    totalPeakMemWords += exec.peakMemWords
    totalEnvStepsUsed += exec.envStepsUsed

    outcomes.push(
      Object.freeze({
        problemId: prob.id,
        family: prob.family,
        solved,
        haltReason: exec.haltReason,
        pathLength: BigInt(exec.emittedActions.length),
        instructionsExecuted: exec.instructionsExecuted,
        peakMemWords: exec.peakMemWords,
        envStepsUsed: exec.envStepsUsed,
      }),
    )
  }

  const totalProblems = BigInt(problems.length)
  const solveRate = totalProblems > 0n ? makeRatio(solvedCount, totalProblems) : ZERO_RATIO

  return Object.freeze({
    programId: program.id,
    programHash,
    descriptionBits,
    instructionCount: program.code.length,
    solvedCount,
    totalProblems,
    solveRate,
    totalInstructionsExecuted,
    totalPeakMemWords,
    totalEnvStepsUsed,
    outcomes: Object.freeze(outcomes),
  })
}

/**
 * Runs the complete end-to-end reflective self-improvement loop:
 * 1. Starts from `A_0 = buildBaselineSelfHostedSolverProgram()`.
 * 2. Initializes a sealed 1-bit Blum-Hardt Ladder (`ImmutableBoundary`, `mode: 'ladder'`) pinned
 *    strictly to disjoint `F_val` (ZERO `F_eval` access during optimization or promotion!).
 * 3. Iteratively applies reflective bytecode rewrite passes `1..5`, certifying each candidate
 *    under identical `(B_instr, B_mem, B_call, B_dl)` budgets before accepting it into the chain.
 * 4. Evaluates baseline `A_0` vs final promoted bytecode `A*` ONCE on completely unseen `F_eval`.
 */
export function runReflectiveSelfImprovementLoop(options?: {
  readonly initialProgram?: VmProgram
  readonly splits?: VmProblemSplitSet
  readonly budget?: VmBudget
  readonly passes?: readonly ReflectivePassKind[]
  readonly ladderMargin?: ExactRatio
}): ReflectiveSelfImprovementReport {
  const baselineProgram = options?.initialProgram ?? buildBaselineSelfHostedSolverProgram()
  const splits = options?.splits ?? buildDefaultReflectiveBenchmarkSplits()
  const budget = options?.budget ?? DEFAULT_REFLECTIVE_VM_BUDGET
  const passes: readonly ReflectivePassKind[] =
    options?.passes ?? REFLECTIVE_REWRITE_PASSES.map(p => p.kind)
  const ladderMargin = options?.ladderMargin ?? makeRatio(1n, 12n)

  const valLookup = new Map<string, VmSearchProblem>()
  const valDiscreteProblems: DiscreteProblem<bigint, bigint>[] = []
  for (let i = 0; i < splits.val.length; i += 1) {
    const prob = splits.val[i]!
    valLookup.set(prob.id, prob)
    valDiscreteProblems.push(toDiscreteProblem(prob))
  }

  const valLadderBoundary = new ImmutableBoundary<bigint, bigint>({
    boundaryId: 'link_vm_reflective_val_ladder',
    mode: 'ladder',
    stepBudget: budget.maxInstructions,
    memoryBudget: budget.maxMemWords,
    maxDescriptionBits: budget.maxDescriptionBits,
    ladderMargin,
    pinnedProblems: valDiscreteProblems,
    verify: (problem: DiscreteProblem<bigint, bigint>, actions: readonly bigint[]): boolean => {
      const meta = valLookup.get(problem.id)
      if (meta === undefined) {
        return false
      }
      return verifyVmProblemSolution(meta, actions)
    },
  })

  // Initialize sealed Ladder champion with A_0 (not counted in promotionCount)
  const baselineValAgent = createVmBoundaryAgent(baselineProgram, budget, valLookup)
  const initDecision = valLadderBoundary.initializeLadderChampion(
    baselineValAgent,
    hashVmProgram(baselineProgram),
  )
  if (!initDecision.promoted) {
    throw new Error('Failed to initialize sealed Ladder champion with baseline VmProgram A_0')
  }

  let currentProgram = baselineProgram
  const iterations: ReflectiveIterationRecord[] = []

  for (let round = 0; round < passes.length; round += 1) {
    const pass = passes[round]!
    const rewrite = applyReflectivePass(currentProgram, pass)
    if (!rewrite.changed) {
      iterations.push(
        Object.freeze({
          round: round + 1,
          pass,
          semanticsPreserving: rewrite.semanticsPreserving,
          changed: false,
          accepted: false,
          ladderPromoted: false,
          ladderPromotionCount: valLadderBoundary.ladderPromotionCount(),
          beforeDescriptionBits: rewrite.beforeBits,
          afterDescriptionBits: rewrite.afterBits,
          beforeInstCount: rewrite.beforeInstCount,
          afterInstCount: rewrite.afterInstCount,
          trainInstructionsBefore: 0n,
          trainInstructionsAfter: 0n,
          trainEnvStepsBefore: 0n,
          trainEnvStepsAfter: 0n,
          summary: rewrite.summary,
          certificationReason: 'No bytecode change produced by pass',
        }),
      )
      continue
    }

    const cert = certifyReflectiveUpgrade({
      beforeProgram: currentProgram,
      afterProgram: rewrite.program,
      pass,
      semanticsPreserving: rewrite.semanticsPreserving,
      trainProblems: splits.train,
      valLadderBoundary,
      valProblemLookup: valLookup,
      budget,
    })

    if (cert.certified) {
      currentProgram = rewrite.program
    }

    iterations.push(
      Object.freeze({
        round: round + 1,
        pass,
        semanticsPreserving: rewrite.semanticsPreserving,
        changed: true,
        accepted: cert.certified,
        ladderPromoted: cert.ladderDecision.promoted,
        ladderPromotionCount: cert.ladderDecision.promotionCount,
        beforeDescriptionBits: rewrite.beforeBits,
        afterDescriptionBits: rewrite.afterBits,
        beforeInstCount: rewrite.beforeInstCount,
        afterInstCount: rewrite.afterInstCount,
        trainInstructionsBefore: cert.trainInstructionsBefore,
        trainInstructionsAfter: cert.trainInstructionsAfter,
        trainEnvStepsBefore: cert.trainEnvStepsBefore,
        trainEnvStepsAfter: cert.trainEnvStepsAfter,
        summary: rewrite.summary,
        certificationReason: cert.reason,
      }),
    )
  }

  // Final single-shot evaluation on completely unseen F_eval (never touched during search/Ladder)
  const baselineEval = evaluateVmProgramOnSplit(baselineProgram, splits.eval, budget)
  const finalEval = evaluateVmProgramOnSplit(currentProgram, splits.eval, budget)

  return Object.freeze({
    budget,
    baselineProgram,
    finalProgram: currentProgram,
    ladderPromotionCount: valLadderBoundary.ladderPromotionCount(),
    finalChampionHash: valLadderBoundary.ladderChampionHash(),
    iterations: Object.freeze(iterations),
    baselineEval,
    finalEval,
    evalSolvedGain: finalEval.solvedCount - baselineEval.solvedCount,
    evalInstructionsSaved:
      baselineEval.totalInstructionsExecuted - finalEval.totalInstructionsExecuted,
    evalEnvStepsSaved: baselineEval.totalEnvStepsUsed - finalEval.totalEnvStepsUsed,
    evalPeakMemSaved: baselineEval.totalPeakMemWords - finalEval.totalPeakMemWords,
  })
}

/** Concise deterministic ASCII summary table of a reflective self-improvement run. */
export function formatReflectiveReport(report: ReflectiveSelfImprovementReport): string {
  const lines: string[] = [
    `Reflective Self-Improvement Report (B_instr=${report.budget.maxInstructions.toString()}, B_mem=${report.budget.maxMemWords.toString()}, B_dl=${report.budget.maxDescriptionBits.toString()})`,
    `Ladder promotions on F_val: ${report.ladderPromotionCount.toString()} | Champion: ${report.finalChampionHash.slice(0, 16)}`,
  ]
  for (let i = 0; i < report.iterations.length; i += 1) {
    const it = report.iterations[i]!
    lines.push(
      `  R${it.round} [${it.pass}] accepted=${it.accepted} ladder=${it.ladderPromoted} ` +
        `insts=${it.beforeInstCount}->${it.afterInstCount} bits=${it.beforeDescriptionBits.toString()}->${it.afterDescriptionBits.toString()} ` +
        `train_exec=${it.trainInstructionsBefore.toString()}->${it.trainInstructionsAfter.toString()} ` +
        `train_steps=${it.trainEnvStepsBefore.toString()}->${it.trainEnvStepsAfter.toString()}`,
    )
  }
  lines.push(
    `F_eval Baseline A_0: solved=${report.baselineEval.solvedCount.toString()}/${report.baselineEval.totalProblems.toString()} (${ratioFormat(report.baselineEval.solveRate)}) ` +
      `exec=${report.baselineEval.totalInstructionsExecuted.toString()} steps=${report.baselineEval.totalEnvStepsUsed.toString()} mem=${report.baselineEval.totalPeakMemWords.toString()} bits=${report.baselineEval.descriptionBits.toString()}`,
  )
  lines.push(
    `F_eval Final    A*:  solved=${report.finalEval.solvedCount.toString()}/${report.finalEval.totalProblems.toString()} (${ratioFormat(report.finalEval.solveRate)}) ` +
      `exec=${report.finalEval.totalInstructionsExecuted.toString()} steps=${report.finalEval.totalEnvStepsUsed.toString()} mem=${report.finalEval.totalPeakMemWords.toString()} bits=${report.finalEval.descriptionBits.toString()}`,
  )
  return lines.join('\n')
}
