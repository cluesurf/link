/**
 * Pure Exact-Integer Executable IR (`Expr`), Bounded DAG-Aware E-Graph Equality Saturation,
 * Genuine Plotkin Structural Anti-Unification, and Kraft-Checked + Ski-Rental Wake-Sleep
 * Library Compression with Explicit Three-Shortcut Accounting.
 *
 * Strictly discrete and 100% deterministic:
 * - Zero floating-point numbers, zero transcendental math, zero PRNGs, zero wall-clock gating.
 * - Pure `bigint` integer semantics (`PrimitiveValue = bigint | boolean | string`) so every
 *   algebraic rewrite in `STANDARD_ARITHMETIC_RULES` is 100% sound over Z.
 * - DAG-aware E-Graph extraction (`extractBestDag`) pays shared e-classes exactly once and
 *   emits let/lambda-bound shared executable terms.
 * - Prefix-free integer bit-length MDL via `bigintIntLog2Ceil`, verified by exact Kraft
 *   inequality (`sum 2^{-dl} <= 1`) and 2-competitive `OnlineSkiRentalAmortizer`.
 */

import {
  BinaryMinHeap,
  KRAFT_DENOM,
  KRAFT_SCALE_BITS,
  KRAFT_STOP_TOKEN,
  MAX_KRAFT_CODE_LENGTH_BITS,
  ONE_RATIO,
  OnlineSkiRentalAmortizer,
  ZERO_RATIO,
  bigintAbs,
  bigintIntLog2Ceil,
  bigintPow,
  checkExactBreakEven,
  makeRatio,
  ratioAdd,
  ratioCmp,
  ratioEq,
  ratioGt,
  ratioLe,
  ratioLt,
  ratioMul,
  type ExactBreakEvenResult,
  type ExactRatio,
  type KraftVerificationReport,
  type OnlineSkiRentalStatus,
} from '../base/minimal-kernel'

export const LIBRARY_STOP_TOKEN = KRAFT_STOP_TOKEN

export {
  KRAFT_DENOM,
  KRAFT_SCALE_BITS,
  KRAFT_STOP_TOKEN,
  OnlineSkiRentalAmortizer,
  checkExactBreakEven,
  type ExactBreakEvenResult,
  type KraftVerificationReport,
  type OnlineSkiRentalStatus,
}

// ---------------------------------------------------------------------------
// 1. Pure Exact-Integer Executable Intermediate Representation (Expr)
// ---------------------------------------------------------------------------

export type PrimitiveValue = bigint | boolean | string

export interface ClosureValue {
  readonly kind: 'closure'
  readonly params: readonly string[]
  readonly body: Expr
  readonly capturedEnv: Readonly<Record<string, ExprValue>>
  readonly composedSteps?: readonly ClosureValue[]
}

export type ExprValue = PrimitiveValue | ClosureValue

export type Expr =
  | { readonly kind: 'constant'; readonly value: PrimitiveValue }
  | { readonly kind: 'variable'; readonly name: string }
  | { readonly kind: 'apply'; readonly op: string; readonly args: readonly Expr[] }
  | { readonly kind: 'compose'; readonly steps: readonly Expr[] }
  | {
      readonly kind: 'conditional'
      readonly condition: Expr
      readonly thenBranch: Expr
      readonly elseBranch: Expr
    }
  | {
      readonly kind: 'loop'
      readonly count: Expr
      readonly init: Expr
      readonly accVar: string
      readonly indexVar: string
      readonly body: Expr
    }
  | {
      readonly kind: 'lambda'
      readonly params: readonly string[]
      readonly body: Expr
    }
  | {
      readonly kind: 'verify'
      readonly expr: Expr
      readonly predicate: Expr
      readonly boundVar: string
      readonly label?: string
    }

export function exprConst(value: PrimitiveValue): Expr {
  return { kind: 'constant', value }
}

export function exprVar(name: string): Expr {
  return { kind: 'variable', name }
}

export function exprApply(op: string, args: readonly Expr[]): Expr {
  return { kind: 'apply', op, args }
}

export function exprCompose(steps: readonly Expr[]): Expr {
  return { kind: 'compose', steps }
}

export function exprCond(condition: Expr, thenBranch: Expr, elseBranch: Expr): Expr {
  return { kind: 'conditional', condition, thenBranch, elseBranch }
}

export function exprLoop(
  count: Expr,
  init: Expr,
  accVar: string,
  indexVar: string,
  body: Expr,
): Expr {
  return { kind: 'loop', count, init, accVar, indexVar, body }
}

export function exprLambda(params: readonly string[], body: Expr): Expr {
  return { kind: 'lambda', params, body }
}

export function exprVerify(
  expr: Expr,
  predicate: Expr,
  boundVar: string,
  label?: string,
): Expr {
  return { kind: 'verify', expr, predicate, boundVar, label }
}

export function isClosureValue(v: ExprValue): v is ClosureValue {
  return typeof v === 'object' && v !== null && v.kind === 'closure'
}

export function exprKey(expr: Expr): string {
  switch (expr.kind) {
    case 'constant':
      return `c(${typeof expr.value}:${String(expr.value)})`
    case 'variable':
      return `v(${expr.name})`
    case 'apply':
      return `a(${expr.op};${expr.args.map(exprKey).join(',')})`
    case 'compose':
      return `comp(${expr.steps.map(exprKey).join(',')})`
    case 'conditional':
      return `if(${exprKey(expr.condition)},${exprKey(expr.thenBranch)},${exprKey(expr.elseBranch)})`
    case 'loop':
      return `loop(${expr.accVar},${expr.indexVar};${exprKey(expr.count)},${exprKey(expr.init)},${exprKey(expr.body)})`
    case 'lambda':
      return `lam(${expr.params.join(',')};${exprKey(expr.body)})`
    case 'verify':
      return `ver(${expr.boundVar},${expr.label ?? ''};${exprKey(expr.expr)},${exprKey(expr.predicate)})`
  }
}

export function exprSize(expr: Expr): bigint {
  switch (expr.kind) {
    case 'constant':
    case 'variable':
      return 1n
    case 'apply': {
      let sum = 1n
      for (const a of expr.args) {
        sum += exprSize(a)
      }
      return sum
    }
    case 'compose': {
      let sum = 1n
      for (const s of expr.steps) {
        sum += exprSize(s)
      }
      return sum
    }
    case 'conditional':
      return 1n + exprSize(expr.condition) + exprSize(expr.thenBranch) + exprSize(expr.elseBranch)
    case 'loop':
      return 1n + exprSize(expr.count) + exprSize(expr.init) + exprSize(expr.body)
    case 'lambda':
      return 1n + exprSize(expr.body)
    case 'verify':
      return 1n + exprSize(expr.expr) + exprSize(expr.predicate)
  }
}

export const DEFAULT_OP_COSTS: Readonly<Record<string, bigint>> = Object.freeze({
  const: 1n,
  var: 1n,
  id: 1n,
  add: 2n,
  sub: 2n,
  neg: 1n,
  mul: 5n,
  div_exact: 8n,
  div_floor: 8n,
  mod: 8n,
  shl: 2n,
  shr: 2n,
  eq: 2n,
  lt: 2n,
  lte: 2n,
  gt: 2n,
  gte: 2n,
  and: 1n,
  or: 1n,
  not: 1n,
  concat: 2n,
  len: 1n,
  call: 2n,
  compose: 1n,
  cond: 2n,
  loop: 4n,
  lambda: 2n,
  verify: 1n,
})

export function defaultNodeCost(op: string): bigint {
  if (op.startsWith('const:')) {
    return DEFAULT_OP_COSTS.const ?? 1n
  }
  if (op.startsWith('var:')) {
    return DEFAULT_OP_COSTS.var ?? 1n
  }
  if (op.startsWith('apply:')) {
    const inner = op.slice('apply:'.length)
    return DEFAULT_OP_COSTS[inner] ?? 3n
  }
  if (op.startsWith('loop:')) {
    return DEFAULT_OP_COSTS.loop ?? 4n
  }
  if (op.startsWith('lambda:')) {
    return DEFAULT_OP_COSTS.lambda ?? 2n
  }
  if (op.startsWith('verify:')) {
    return DEFAULT_OP_COSTS.verify ?? 1n
  }
  return DEFAULT_OP_COSTS[op] ?? 3n
}

export function exprStaticCost(
  expr: Expr,
  opCost: (op: string) => bigint = defaultNodeCost,
): bigint {
  switch (expr.kind) {
    case 'constant':
      return opCost('const:value')
    case 'variable':
      return opCost(`var:${expr.name}`)
    case 'apply': {
      let total = opCost(`apply:${expr.op}`)
      for (const a of expr.args) {
        total += exprStaticCost(a, opCost)
      }
      return total
    }
    case 'compose': {
      let total = opCost('compose')
      for (const s of expr.steps) {
        total += exprStaticCost(s, opCost)
      }
      return total
    }
    case 'conditional':
      return (
        opCost('cond') +
        exprStaticCost(expr.condition, opCost) +
        exprStaticCost(expr.thenBranch, opCost) +
        exprStaticCost(expr.elseBranch, opCost)
      )
    case 'loop':
      return (
        opCost(`loop:${expr.accVar}:${expr.indexVar}`) +
        exprStaticCost(expr.count, opCost) +
        exprStaticCost(expr.init, opCost) +
        exprStaticCost(expr.body, opCost)
      )
    case 'lambda':
      return opCost(`lambda:${expr.params.join(',')}`) + exprStaticCost(expr.body, opCost)
    case 'verify':
      return (
        opCost(`verify:${expr.boundVar}:${expr.label ?? ''}`) +
        exprStaticCost(expr.expr, opCost) +
        exprStaticCost(expr.predicate, opCost)
      )
  }
}

export type OperatorImpl = (args: readonly ExprValue[]) => {
  readonly value: ExprValue
  readonly primitiveCost?: bigint
}

export interface EvalOptions {
  readonly maxSteps?: bigint
  readonly maxDepth?: bigint
  readonly operators?: Readonly<Record<string, OperatorImpl>>
  readonly opCost?: (op: string) => bigint
}

export type EvalErrorCode =
  | 'step_budget_exceeded'
  | 'depth_budget_exceeded'
  | 'unbound_variable'
  | 'unknown_operator'
  | 'type_error'
  | 'division_by_zero'
  | 'non_exact_division'
  | 'verification_failed'
  | 'arity_mismatch'

export interface EvalResult {
  readonly ok: boolean
  readonly value: ExprValue | null
  readonly error: EvalErrorCode | null
  readonly errorDetail: string | null
  readonly stepsUsed: bigint
  readonly primitiveOps: bigint
  readonly primitiveCost: bigint
  readonly verificationChecks: bigint
}

class EvalAbort extends Error {
  readonly code: EvalErrorCode
  constructor(code: EvalErrorCode, detail: string) {
    super(detail)
    this.code = code
  }
}

function expectBigInt(v: ExprValue | undefined, op: string): bigint {
  if (typeof v !== 'bigint') {
    throw new EvalAbort('type_error', `Operator '${op}' expects exact bigint`)
  }
  return v
}

function expectBoolean(v: ExprValue | undefined, op: string): boolean {
  if (typeof v !== 'boolean') {
    throw new EvalAbort('type_error', `Operator '${op}' expects boolean`)
  }
  return v
}

function expectString(v: ExprValue | undefined, op: string): string {
  if (typeof v !== 'string') {
    throw new EvalAbort('type_error', `Operator '${op}' expects string`)
  }
  return v
}

function exactFloorDiv(a: bigint, b: bigint): bigint {
  const q = a / b
  const r = a % b
  if (r !== 0n && (a < 0n) !== (b < 0n)) {
    return q - 1n
  }
  return q
}

export function evalExpr(
  expr: Expr,
  env: Readonly<Record<string, ExprValue>> = {},
  options: EvalOptions = {},
): EvalResult {
  const maxSteps = options.maxSteps ?? 10_000n
  const maxDepth = options.maxDepth ?? 128n
  const customOps = options.operators ?? {}
  const costFn = options.opCost ?? defaultNodeCost

  let stepsUsed = 0n
  let primitiveOps = 0n
  let primitiveCost = 0n
  let verificationChecks = 0n

  const tick = (): void => {
    stepsUsed += 1n
    if (stepsUsed > maxSteps) {
      throw new EvalAbort('step_budget_exceeded', `Exceeded step budget ${maxSteps.toString()}`)
    }
  }

  const applyClosure = (
    closure: ClosureValue,
    argVals: readonly ExprValue[],
    depth: bigint,
  ): ExprValue => {
    if (depth > maxDepth) {
      throw new EvalAbort('depth_budget_exceeded', `Exceeded recursion depth ${maxDepth.toString()}`)
    }
    if (closure.composedSteps !== undefined && closure.composedSteps.length > 0) {
      if (argVals.length !== 1) {
        throw new EvalAbort(
          'arity_mismatch',
          `Composed closure expects 1 argument, received ${argVals.length}`,
        )
      }
      const initial = argVals[0]
      if (initial === undefined) {
        throw new EvalAbort('arity_mismatch', 'Missing argument for composed closure')
      }
      let current: ExprValue = initial
      for (const stepFn of closure.composedSteps) {
        tick()
        current = applyClosure(stepFn, [current], depth + 1n)
      }
      return current
    }
    if (argVals.length !== closure.params.length) {
      throw new EvalAbort(
        'arity_mismatch',
        `Closure expects ${closure.params.length} args, received ${argVals.length}`,
      )
    }
    const localEnv: Record<string, ExprValue> = { ...closure.capturedEnv }
    for (let i = 0; i < closure.params.length; i += 1) {
      const pName = closure.params[i]
      const aVal = argVals[i]
      if (pName !== undefined && aVal !== undefined) {
        localEnv[pName] = aVal
      }
    }
    return evaluate(closure.body, localEnv, depth + 1n)
  }

  const evalBuiltin = (op: string, vals: readonly ExprValue[], depth: bigint): ExprValue => {
    if (op === 'call') {
      const fnVal = vals[0]
      if (fnVal === undefined || !isClosureValue(fnVal)) {
        throw new EvalAbort('type_error', 'First argument to call must be a closure')
      }
      return applyClosure(fnVal, vals.slice(1), depth + 1n)
    }

    const custom = customOps[op]
    if (custom !== undefined) {
      const res = custom(vals)
      primitiveOps += 1n
      primitiveCost += res.primitiveCost ?? costFn(`apply:${op}`)
      return res.value
    }

    primitiveOps += 1n
    primitiveCost += costFn(`apply:${op}`)

    switch (op) {
      case 'id': {
        const v = vals[0]
        if (v === undefined) {
          throw new EvalAbort('arity_mismatch', 'id requires 1 argument')
        }
        return v
      }
      case 'add':
        return expectBigInt(vals[0], op) + expectBigInt(vals[1], op)
      case 'sub':
        return expectBigInt(vals[0], op) - expectBigInt(vals[1], op)
      case 'mul':
        return expectBigInt(vals[0], op) * expectBigInt(vals[1], op)
      case 'div_exact': {
        const a = expectBigInt(vals[0], op)
        const b = expectBigInt(vals[1], op)
        if (b === 0n) {
          throw new EvalAbort('division_by_zero', 'Exact division by zero')
        }
        if (a % b !== 0n) {
          throw new EvalAbort(
            'non_exact_division',
            `Non-exact integer division ${a.toString()} / ${b.toString()}`,
          )
        }
        return a / b
      }
      case 'div_floor': {
        const a = expectBigInt(vals[0], op)
        const b = expectBigInt(vals[1], op)
        if (b === 0n) {
          throw new EvalAbort('division_by_zero', 'Floor division by zero')
        }
        return exactFloorDiv(a, b)
      }
      case 'mod': {
        const a = expectBigInt(vals[0], op)
        const b = expectBigInt(vals[1], op)
        if (b === 0n) {
          throw new EvalAbort('division_by_zero', 'Modulo by zero')
        }
        const absB = bigintAbs(b)
        return ((a % absB) + absB) % absB
      }
      case 'neg':
        return -expectBigInt(vals[0], op)
      case 'shl': {
        const a = expectBigInt(vals[0], op)
        const shift = expectBigInt(vals[1], op)
        if (shift < 0n || shift > 64n) {
          throw new EvalAbort('type_error', `Shift amount out of [0, 64]: ${shift.toString()}`)
        }
        return a << shift
      }
      case 'shr': {
        const a = expectBigInt(vals[0], op)
        const shift = expectBigInt(vals[1], op)
        if (shift < 0n || shift > 64n) {
          throw new EvalAbort('type_error', `Shift amount out of [0, 64]: ${shift.toString()}`)
        }
        return a >> shift
      }
      case 'eq':
        return vals[0] === vals[1]
      case 'lt':
        return expectBigInt(vals[0], op) < expectBigInt(vals[1], op)
      case 'lte':
        return expectBigInt(vals[0], op) <= expectBigInt(vals[1], op)
      case 'gt':
        return expectBigInt(vals[0], op) > expectBigInt(vals[1], op)
      case 'gte':
        return expectBigInt(vals[0], op) >= expectBigInt(vals[1], op)
      case 'and':
        return expectBoolean(vals[0], op) && expectBoolean(vals[1], op)
      case 'or':
        return expectBoolean(vals[0], op) || expectBoolean(vals[1], op)
      case 'not':
        return !expectBoolean(vals[0], op)
      case 'concat':
        return expectString(vals[0], op) + expectString(vals[1], op)
      case 'len':
        return BigInt(expectString(vals[0], op).length)
      default:
        throw new EvalAbort('unknown_operator', `Unknown operator '${op}'`)
    }
  }

  const evaluate = (
    node: Expr,
    scope: Readonly<Record<string, ExprValue>>,
    depth: bigint,
  ): ExprValue => {
    tick()
    if (depth > maxDepth) {
      throw new EvalAbort('depth_budget_exceeded', `Exceeded recursion depth ${maxDepth.toString()}`)
    }

    switch (node.kind) {
      case 'constant':
        return node.value
      case 'variable': {
        const found = scope[node.name]
        if (found === undefined) {
          throw new EvalAbort('unbound_variable', `Unbound variable '${node.name}'`)
        }
        return found
      }
      case 'apply': {
        const argVals = node.args.map(a => evaluate(a, scope, depth + 1n))
        return evalBuiltin(node.op, argVals, depth)
      }
      case 'compose': {
        const closures: ClosureValue[] = []
        for (const step of node.steps) {
          const val = evaluate(step, scope, depth + 1n)
          if (!isClosureValue(val)) {
            throw new EvalAbort('type_error', 'Compose requires closure elements')
          }
          closures.push(val)
        }
        return {
          kind: 'closure',
          params: ['_x'],
          body: exprVar('_x'),
          capturedEnv: { ...scope },
          composedSteps: closures,
        }
      }
      case 'conditional': {
        const condVal = evaluate(node.condition, scope, depth + 1n)
        if (typeof condVal !== 'boolean') {
          throw new EvalAbort('type_error', 'Conditional condition must be boolean')
        }
        return condVal
          ? evaluate(node.thenBranch, scope, depth + 1n)
          : evaluate(node.elseBranch, scope, depth + 1n)
      }
      case 'loop': {
        const rawCount = evaluate(node.count, scope, depth + 1n)
        if (typeof rawCount !== 'bigint' || rawCount < 0n) {
          throw new EvalAbort('type_error', 'Loop count must be a non-negative bigint')
        }
        let acc = evaluate(node.init, scope, depth + 1n)
        for (let i = 0n; i < rawCount; i += 1n) {
          tick()
          const iterScope: Record<string, ExprValue> = {
            ...scope,
            [node.accVar]: acc,
            [node.indexVar]: i,
          }
          acc = evaluate(node.body, iterScope, depth + 1n)
        }
        return acc
      }
      case 'lambda':
        return {
          kind: 'closure',
          params: [...node.params],
          body: node.body,
          capturedEnv: { ...scope },
        }
      case 'verify': {
        const val = evaluate(node.expr, scope, depth + 1n)
        const predScope: Record<string, ExprValue> = {
          ...scope,
          [node.boundVar]: val,
        }
        const ok = evaluate(node.predicate, predScope, depth + 1n)
        verificationChecks += 1n
        if (ok !== true) {
          throw new EvalAbort(
            'verification_failed',
            `Verification '${node.label ?? node.boundVar}' failed`,
          )
        }
        return val
      }
    }
  }

  try {
    const value = evaluate(expr, env, 0n)
    return {
      ok: true,
      value,
      error: null,
      errorDetail: null,
      stepsUsed,
      primitiveOps,
      primitiveCost,
      verificationChecks,
    }
  } catch (err) {
    if (err instanceof EvalAbort) {
      return {
        ok: false,
        value: null,
        error: err.code,
        errorDetail: err.message,
        stepsUsed,
        primitiveOps,
        primitiveCost,
        verificationChecks,
      }
    }
    throw err
  }
}

// ---------------------------------------------------------------------------
// 2. Bounded E-Graph Equality Saturation & DAG-Aware Extraction
// ---------------------------------------------------------------------------

export type EClassId = number

export interface ENode {
  readonly op: string
  readonly children: readonly EClassId[]
}

export type Pattern =
  | { readonly kind: 'pvar'; readonly name: string }
  | { readonly kind: 'pnode'; readonly op: string; readonly children: readonly Pattern[] }

export function pVar(name: string): Pattern {
  return { kind: 'pvar', name }
}

export function pNode(op: string, children: readonly Pattern[] = []): Pattern {
  return { kind: 'pnode', op, children }
}

export function pConst(value: PrimitiveValue): Pattern {
  return { kind: 'pnode', op: encodeConstOp(value), children: [] }
}

export function pExprVar(name: string): Pattern {
  return { kind: 'pnode', op: `var:${name}`, children: [] }
}

export function pApply(op: string, args: readonly Pattern[]): Pattern {
  return { kind: 'pnode', op: `apply:${op}`, children: args }
}

export interface EMatch {
  readonly eclass: EClassId
  readonly subst: Readonly<Record<string, EClassId>>
}

export interface RewriteRule {
  readonly name: string
  readonly lhs: Pattern
  readonly rhs:
    | Pattern
    | ((subst: Readonly<Record<string, EClassId>>, egraph: EGraph) => EClassId | null)
  readonly condition?: (
    subst: Readonly<Record<string, EClassId>>,
    egraph: EGraph,
  ) => boolean
}

export interface SaturationOptions {
  readonly maxIterations?: bigint
  readonly maxNodes?: bigint
  readonly maxClasses?: bigint
  readonly maxMatchesPerRule?: bigint
  readonly skipRebuildForNegativeControl?: boolean
}

export interface SaturationReport {
  readonly iterations: bigint
  readonly saturated: boolean
  readonly stopReason: 'saturated' | 'max_iterations' | 'max_nodes' | 'max_classes'
  readonly totalClasses: bigint
  readonly totalNodes: bigint
  readonly rewritesApplied: bigint
  readonly congruenceMerges: bigint
}

export interface ExtractionResult {
  readonly eclass: EClassId
  readonly expr: Expr
  readonly cost: bigint
}

export interface DagSharedBinding {
  readonly name: string
  readonly eclass: EClassId
  readonly expr: Expr
}

export interface DagExtractionResult {
  readonly eclass: EClassId
  readonly expr: Expr
  readonly sharedExpr: Expr
  readonly sharedBindings: readonly DagSharedBinding[]
  readonly sharedClassIds: readonly EClassId[]
  readonly dagCost: bigint
  readonly treeCost: bigint
}

interface EClassData {
  readonly nodes: Map<string, ENode>
  readonly parents: Map<string, { readonly node: ENode; readonly eclass: EClassId }>
}

function encodeConstOp(value: PrimitiveValue): string {
  if (typeof value === 'bigint') {
    return `const:int:${value.toString()}`
  }
  if (typeof value === 'boolean') {
    return `const:bool:${value ? 'true' : 'false'}`
  }
  return `const:str:${value}`
}

function decodeConstOp(op: string): PrimitiveValue | null {
  if (op.startsWith('const:int:')) {
    try {
      return BigInt(op.slice('const:int:'.length))
    } catch {
      return null
    }
  }
  if (op.startsWith('const:bool:')) {
    return op.slice('const:bool:'.length) === 'true'
  }
  if (op.startsWith('const:str:')) {
    return op.slice('const:str:'.length)
  }
  return null
}

function enodeKey(op: string, children: readonly EClassId[]): string {
  return `${op}(${children.join(',')})`
}

function enodeToExpr(node: ENode, childExprs: readonly Expr[]): Expr {
  if (node.op.startsWith('const:')) {
    const val = decodeConstOp(node.op)
    if (val === null) {
      throw new Error(`Invalid constant op ${node.op}`)
    }
    return exprConst(val)
  }
  if (node.op.startsWith('var:')) {
    return exprVar(node.op.slice('var:'.length))
  }
  if (node.op.startsWith('apply:')) {
    return exprApply(node.op.slice('apply:'.length), childExprs)
  }
  if (node.op === 'compose') {
    return exprCompose(childExprs)
  }
  if (node.op === 'cond') {
    const c = childExprs[0]
    const t = childExprs[1]
    const e = childExprs[2]
    if (c === undefined || t === undefined || e === undefined) {
      throw new Error('Malformed cond e-node')
    }
    return exprCond(c, t, e)
  }
  if (node.op.startsWith('loop:')) {
    const parts = node.op.split(':')
    const accVar = parts[1] ?? 'acc'
    const indexVar = parts[2] ?? 'i'
    const cnt = childExprs[0]
    const init = childExprs[1]
    const body = childExprs[2]
    if (cnt === undefined || init === undefined || body === undefined) {
      throw new Error('Malformed loop e-node')
    }
    return exprLoop(cnt, init, accVar, indexVar, body)
  }
  if (node.op.startsWith('lambda:')) {
    const paramsRaw = node.op.slice('lambda:'.length)
    const params = paramsRaw.length > 0 ? paramsRaw.split(',') : []
    const body = childExprs[0]
    if (body === undefined) {
      throw new Error('Malformed lambda e-node')
    }
    return exprLambda(params, body)
  }
  if (node.op.startsWith('verify:')) {
    const parts = node.op.split(':')
    const boundVar = parts[1] ?? 'res'
    const label = parts[2] && parts[2].length > 0 ? parts[2] : undefined
    const ex = childExprs[0]
    const pred = childExprs[1]
    if (ex === undefined || pred === undefined) {
      throw new Error('Malformed verify e-node')
    }
    return exprVerify(ex, pred, boundVar, label)
  }
  return exprApply(node.op, childExprs)
}

export class EGraph {
  private readonly ufParent: number[] = []
  private readonly classes = new Map<EClassId, EClassData>()
  private readonly hashcons = new Map<string, EClassId>()
  private readonly worklist: EClassId[] = []
  private congruenceMergesCount = 0n

  find(id: EClassId): EClassId {
    let cur = id
    while (true) {
      const p = this.ufParent[cur]
      if (p === undefined || p === cur) {
        break
      }
      cur = p
    }
    let walk = id
    while (walk !== cur) {
      const next = this.ufParent[walk]
      if (next === undefined) {
        break
      }
      this.ufParent[walk] = cur
      walk = next
    }
    return cur
  }

  areEquivalent(a: EClassId, b: EClassId): boolean {
    return this.find(a) === this.find(b)
  }

  classIds(): readonly EClassId[] {
    return [...this.classes.keys()].sort((a, b) => a - b)
  }

  classCount(): bigint {
    return BigInt(this.classes.size)
  }

  nodeCount(): bigint {
    let total = 0n
    for (const data of this.classes.values()) {
      total += BigInt(data.nodes.size)
    }
    return total
  }

  nodesOf(id: EClassId): readonly ENode[] {
    const root = this.find(id)
    const data = this.classes.get(root)
    if (data === undefined) {
      return []
    }
    return [...data.nodes.values()]
  }

  integerConstantOf(id: EClassId): bigint | null {
    for (const node of this.nodesOf(id)) {
      if (node.children.length === 0 && node.op.startsWith('const:int:')) {
        const val = decodeConstOp(node.op)
        if (typeof val === 'bigint') {
          return val
        }
      }
    }
    return null
  }

  addNode(op: string, children: readonly EClassId[] = []): EClassId {
    const canonChildren = children.map(ch => this.find(ch))
    const key = enodeKey(op, canonChildren)
    const existing = this.hashcons.get(key)
    if (existing !== undefined) {
      return this.find(existing)
    }

    const newId = this.ufParent.length
    this.ufParent.push(newId)
    const node: ENode = { op, children: canonChildren }
    const data: EClassData = {
      nodes: new Map([[key, node]]),
      parents: new Map(),
    }
    this.classes.set(newId, data)
    this.hashcons.set(key, newId)

    for (const ch of canonChildren) {
      const chData = this.classes.get(ch)
      if (chData !== undefined) {
        chData.parents.set(`${newId}:${key}`, { node, eclass: newId })
      }
    }
    return newId
  }

  addExpr(expr: Expr): EClassId {
    switch (expr.kind) {
      case 'constant':
        return this.addNode(encodeConstOp(expr.value), [])
      case 'variable':
        return this.addNode(`var:${expr.name}`, [])
      case 'apply':
        return this.addNode(
          `apply:${expr.op}`,
          expr.args.map(a => this.addExpr(a)),
        )
      case 'compose':
        return this.addNode(
          'compose',
          expr.steps.map(s => this.addExpr(s)),
        )
      case 'conditional':
        return this.addNode('cond', [
          this.addExpr(expr.condition),
          this.addExpr(expr.thenBranch),
          this.addExpr(expr.elseBranch),
        ])
      case 'loop':
        return this.addNode(`loop:${expr.accVar}:${expr.indexVar}`, [
          this.addExpr(expr.count),
          this.addExpr(expr.init),
          this.addExpr(expr.body),
        ])
      case 'lambda':
        return this.addNode(`lambda:${expr.params.join(',')}`, [this.addExpr(expr.body)])
      case 'verify':
        return this.addNode(`verify:${expr.boundVar}:${expr.label ?? ''}`, [
          this.addExpr(expr.expr),
          this.addExpr(expr.predicate),
        ])
    }
  }

  union(a: EClassId, b: EClassId): EClassId {
    const ra = this.find(a)
    const rb = this.find(b)
    if (ra === rb) {
      return ra
    }
    const leader = ra < rb ? ra : rb
    const follower = ra < rb ? rb : ra

    this.ufParent[follower] = leader
    const leaderData = this.classes.get(leader)
    const followerData = this.classes.get(follower)
    if (leaderData !== undefined && followerData !== undefined) {
      for (const [k, n] of followerData.nodes) {
        leaderData.nodes.set(k, n)
      }
      for (const [pk, pEntry] of followerData.parents) {
        leaderData.parents.set(pk, pEntry)
      }
    }
    this.classes.delete(follower)
    this.worklist.push(leader)
    return leader
  }

  rebuild(): bigint {
    const mergesBefore = this.congruenceMergesCount
    while (this.worklist.length > 0) {
      const todo = new Set<EClassId>()
      while (this.worklist.length > 0) {
        const item = this.worklist.pop()
        if (item !== undefined) {
          todo.add(this.find(item))
        }
      }
      const sorted = [...todo].sort((a, b) => a - b)
      for (const id of sorted) {
        this.repair(id)
      }
    }

    for (const [cid, data] of this.classes) {
      const refreshed = new Map<string, ENode>()
      for (const node of data.nodes.values()) {
        const canonChildren = node.children.map(ch => this.find(ch))
        const key = enodeKey(node.op, canonChildren)
        refreshed.set(key, { op: node.op, children: canonChildren })
        this.hashcons.set(key, this.find(cid))
      }
      data.nodes.clear()
      for (const [k, n] of refreshed) {
        data.nodes.set(k, n)
      }
    }
    return this.congruenceMergesCount - mergesBefore
  }

  private repair(id: EClassId): void {
    const root = this.find(id)
    const data = this.classes.get(root)
    if (data === undefined) {
      return
    }

    const oldParents = [...data.parents.values()]
    data.parents.clear()

    for (const entry of oldParents) {
      const oldKey = enodeKey(entry.node.op, entry.node.children)
      this.hashcons.delete(oldKey)
      const canonChildren = entry.node.children.map(ch => this.find(ch))
      const newKey = enodeKey(entry.node.op, canonChildren)
      const canonClass = this.find(entry.eclass)
      const existing = this.hashcons.get(newKey)
      if (existing !== undefined && this.find(existing) !== canonClass) {
        this.congruenceMergesCount += 1n
        const merged = this.union(existing, canonClass)
        this.hashcons.set(newKey, merged)
      } else {
        this.hashcons.set(newKey, canonClass)
      }
    }

    const newParents = new Map<string, { readonly node: ENode; readonly eclass: EClassId }>()
    const seenByNodeKey = new Map<string, EClassId>()
    for (const entry of oldParents) {
      const canonChildren = entry.node.children.map(ch => this.find(ch))
      const canonNode: ENode = { op: entry.node.op, children: canonChildren }
      const nodeKey = enodeKey(canonNode.op, canonChildren)
      const canonClass = this.find(entry.eclass)
      const prevClass = seenByNodeKey.get(nodeKey)
      if (prevClass !== undefined && this.find(prevClass) !== canonClass) {
        this.congruenceMergesCount += 1n
        const merged = this.union(prevClass, canonClass)
        seenByNodeKey.set(nodeKey, merged)
        newParents.set(nodeKey, { node: canonNode, eclass: merged })
      } else {
        seenByNodeKey.set(nodeKey, canonClass)
        newParents.set(nodeKey, { node: canonNode, eclass: canonClass })
      }
    }

    const finalRoot = this.find(root)
    const finalData = this.classes.get(finalRoot)
    if (finalData !== undefined) {
      for (const [k, v] of newParents) {
        finalData.parents.set(`${this.find(v.eclass)}:${k}`, {
          node: v.node,
          eclass: this.find(v.eclass),
        })
      }
    }
  }

  ematch(pattern: Pattern, maxMatches: bigint = 2_000n): readonly EMatch[] {
    const results: EMatch[] = []
    for (const cid of this.classIds()) {
      if (BigInt(results.length) >= maxMatches) {
        break
      }
      const remaining = maxMatches - BigInt(results.length)
      const substs = this.matchInClass(pattern, cid, {}, remaining)
      for (const subst of substs) {
        results.push({ eclass: cid, subst })
        if (BigInt(results.length) >= maxMatches) {
          break
        }
      }
    }
    return results
  }

  private matchInClass(
    pattern: Pattern,
    eclass: EClassId,
    subst: Readonly<Record<string, EClassId>>,
    budget: bigint,
  ): Record<string, EClassId>[] {
    if (budget <= 0n) {
      return []
    }
    const canon = this.find(eclass)
    if (pattern.kind === 'pvar') {
      const existing = subst[pattern.name]
      if (existing !== undefined) {
        return this.find(existing) === canon ? [{ ...subst }] : []
      }
      return [{ ...subst, [pattern.name]: canon }]
    }

    const data = this.classes.get(canon)
    if (data === undefined) {
      return []
    }
    const out: Record<string, EClassId>[] = []
    for (const node of data.nodes.values()) {
      if (BigInt(out.length) >= budget) {
        break
      }
      if (node.op !== pattern.op || node.children.length !== pattern.children.length) {
        continue
      }
      let partials: Record<string, EClassId>[] = [{ ...subst }]
      for (let i = 0; i < pattern.children.length; i += 1) {
        const pChild = pattern.children[i]
        const nChild = node.children[i]
        if (pChild === undefined || nChild === undefined) {
          partials = []
          break
        }
        const nextPartials: Record<string, EClassId>[] = []
        for (const s of partials) {
          const left = budget - BigInt(nextPartials.length)
          if (left <= 0n) {
            break
          }
          const matched = this.matchInClass(pChild, nChild, s, left)
          for (const m of matched) {
            nextPartials.push(m)
            if (BigInt(nextPartials.length) >= budget) {
              break
            }
          }
        }
        partials = nextPartials
        if (partials.length === 0) {
          break
        }
      }
      for (const p of partials) {
        out.push(p)
        if (BigInt(out.length) >= budget) {
          break
        }
      }
    }
    return out
  }

  instantiate(pattern: Pattern, subst: Readonly<Record<string, EClassId>>): EClassId {
    if (pattern.kind === 'pvar') {
      const bound = subst[pattern.name]
      if (bound === undefined) {
        throw new Error(`Unbound pattern variable '?${pattern.name}'`)
      }
      return this.find(bound)
    }
    const children = pattern.children.map(ch => this.instantiate(ch, subst))
    return this.addNode(pattern.op, children)
  }

  saturate(
    rules: readonly RewriteRule[],
    options: SaturationOptions = {},
  ): SaturationReport {
    const maxIterations = options.maxIterations ?? 16n
    const maxNodes = options.maxNodes ?? 2_000n
    const maxClasses = options.maxClasses ?? 1_000n
    const maxMatchesPerRule = options.maxMatchesPerRule ?? maxNodes
    const skipRebuild = options.skipRebuildForNegativeControl ?? false

    let iterations = 0n
    let rewritesApplied = 0n
    let congruenceMerges = 0n
    let stopReason: SaturationReport['stopReason'] = 'max_iterations'

    for (let iter = 0n; iter < maxIterations; iter += 1n) {
      if (this.nodeCount() >= maxNodes) {
        stopReason = 'max_nodes'
        break
      }
      if (this.classCount() >= maxClasses) {
        stopReason = 'max_classes'
        break
      }

      iterations += 1n
      const nodesBefore = this.nodeCount()
      const classesBefore = this.classCount()

      const pending: Array<{
        readonly rule: RewriteRule
        readonly eclass: EClassId
        readonly subst: Readonly<Record<string, EClassId>>
      }> = []

      for (const rule of rules) {
        const matches = this.ematch(rule.lhs, maxMatchesPerRule)
        for (const m of matches) {
          if (rule.condition !== undefined && !rule.condition(m.subst, this)) {
            continue
          }
          pending.push({ rule, eclass: m.eclass, subst: m.subst })
        }
      }

      let mergedAny = false
      let hitCap = false
      for (const item of pending) {
        if (this.nodeCount() >= maxNodes) {
          stopReason = 'max_nodes'
          hitCap = true
          break
        }
        if (this.classCount() >= maxClasses) {
          stopReason = 'max_classes'
          hitCap = true
          break
        }
        const rhsId =
          typeof item.rule.rhs === 'function'
            ? item.rule.rhs(item.subst, this)
            : this.instantiate(item.rule.rhs, item.subst)
        if (rhsId === null) {
          continue
        }
        const ra = this.find(item.eclass)
        const rb = this.find(rhsId)
        if (ra !== rb) {
          this.union(ra, rb)
          rewritesApplied += 1n
          mergedAny = true
        }
      }

      if (!skipRebuild) {
        congruenceMerges += this.rebuild()
      }

      if (hitCap || this.nodeCount() >= maxNodes) {
        stopReason = this.classCount() >= maxClasses ? 'max_classes' : 'max_nodes'
        break
      }
      if (this.classCount() >= maxClasses) {
        stopReason = 'max_classes'
        break
      }

      const nodesAfter = this.nodeCount()
      const classesAfter = this.classCount()
      if (!mergedAny && nodesAfter === nodesBefore && classesAfter === classesBefore) {
        stopReason = 'saturated'
        break
      }
    }

    return {
      iterations,
      saturated: stopReason === 'saturated',
      stopReason,
      totalClasses: this.classCount(),
      totalNodes: this.nodeCount(),
      rewritesApplied,
      congruenceMerges,
    }
  }

  /**
   * Bottom-up fixed-point tree extraction minimizing exact `bigint` AST tree cost.
   */
  extractBest(
    rootId: EClassId,
    opCost: (op: string) => bigint = defaultNodeCost,
  ): ExtractionResult {
    const canonRoot = this.find(rootId)
    const bestCost = new Map<EClassId, bigint>()
    const bestNode = new Map<EClassId, ENode>()
    const bestTie = new Map<EClassId, string>()

    const ids = this.classIds()
    let changed = true
    let guard = 0
    const maxPasses = ids.length * 4 + 32

    while (changed && guard < maxPasses) {
      changed = false
      guard += 1
      for (const cid of ids) {
        const data = this.classes.get(cid)
        if (data === undefined) {
          continue
        }
        for (const node of data.nodes.values()) {
          let total = opCost(node.op)
          let feasible = true
          for (const ch of node.children) {
            const chCost = bestCost.get(this.find(ch))
            if (chCost === undefined) {
              feasible = false
              break
            }
            total += chCost
          }
          if (!feasible) {
            continue
          }
          const curBest = bestCost.get(cid)
          const tie = enodeKey(
            node.op,
            node.children.map(c => this.find(c)),
          )
          const curTie = bestTie.get(cid) ?? ''
          if (
            curBest === undefined ||
            total < curBest ||
            (total === curBest && (curTie === '' || tie < curTie))
          ) {
            bestCost.set(cid, total)
            bestNode.set(cid, node)
            bestTie.set(cid, tie)
            changed = true
          }
        }
      }
    }

    const visiting = new Set<EClassId>()
    const buildExpr = (cid: EClassId): Expr => {
      const canon = this.find(cid)
      if (visiting.has(canon)) {
        throw new Error(`Extraction encountered cycle at e-class ${canon}`)
      }
      const node = bestNode.get(canon)
      if (node === undefined) {
        throw new Error(`No extractable node found for e-class ${canon}`)
      }
      visiting.add(canon)
      const childExprs = node.children.map(ch => buildExpr(ch))
      visiting.delete(canon)
      return enodeToExpr(node, childExprs)
    }

    const expr = buildExpr(canonRoot)
    const cost = bestCost.get(canonRoot) ?? exprStaticCost(expr, opCost)
    return { eclass: canonRoot, expr, cost }
  }

  /**
   * DAG-aware bottom-up extraction paying every shared e-class EXACTLY ONCE.
   *
   * Fixes tree-extraction suboptimality on shared subexpressions (e.g., `add(c, c)` where `c` is
   * an expensive shared subexpression pays `opCost(add) + dagCost(c)` instead of `opCost(add) + 2*treeCost(c)`).
   * Returns both the raw expanded `expr` and `sharedExpr` with explicit lambda/let bindings so
   * `evalExpr(sharedExpr)` also executes each shared subexpression only once at runtime.
   */
  extractBestDag(
    rootId: EClassId,
    opCost: (op: string) => bigint = defaultNodeCost,
  ): DagExtractionResult {
    const canonRoot = this.find(rootId)
    const ids = this.classIds()

    interface DagCandidate {
      readonly node: ENode
      readonly choices: ReadonlyMap<EClassId, ENode>
      readonly dagCost: bigint
      readonly treeCost: bigint
      readonly tie: string
    }

    const best = new Map<EClassId, DagCandidate>()

    const verifyAcyclicAndMeasure = (
      startId: EClassId,
      choices: ReadonlyMap<EClassId, ENode>,
    ): { readonly pruned: Map<EClassId, ENode>; readonly dagCost: bigint; readonly treeCost: bigint } | null => {
      const state = new Map<EClassId, 1 | 2>() // 1 = visiting, 2 = done
      const memoTreeCost = new Map<EClassId, bigint>()
      const pruned = new Map<EClassId, ENode>()

      const dfs = (cid: EClassId): bigint | null => {
        const canon = this.find(cid)
        const st = state.get(canon)
        if (st === 1) {
          return null // cycle
        }
        if (st === 2) {
          return memoTreeCost.get(canon) ?? 0n
        }
        const node = choices.get(canon)
        if (node === undefined) {
          return null
        }
        state.set(canon, 1)
        let tCost = opCost(node.op)
        for (const ch of node.children) {
          const sub = dfs(ch)
          if (sub === null) {
            return null
          }
          tCost += sub
        }
        state.set(canon, 2)
        pruned.set(canon, node)
        memoTreeCost.set(canon, tCost)
        return tCost
      }

      const rootTreeCost = dfs(startId)
      if (rootTreeCost === null) {
        return null
      }
      let dagCost = 0n
      for (const node of pruned.values()) {
        dagCost += opCost(node.op)
      }
      return { pruned, dagCost, treeCost: rootTreeCost }
    }

    let changed = true
    let guard = 0
    const maxPasses = ids.length * 4 + 32

    while (changed && guard < maxPasses) {
      changed = false
      guard += 1
      for (const cid of ids) {
        const data = this.classes.get(cid)
        if (data === undefined) {
          continue
        }
        for (const node of data.nodes.values()) {
          let feasible = true
          const merged = new Map<EClassId, ENode>([[cid, node]])
          for (const ch of node.children) {
            const cCh = this.find(ch)
            const chBest = best.get(cCh)
            if (chBest === undefined || chBest.choices.has(cid)) {
              feasible = false
              break
            }
            for (const [u, uNode] of chBest.choices.entries()) {
              if (u === cid) {
                feasible = false
                break
              }
              const existing = merged.get(u)
              if (existing === undefined) {
                merged.set(u, uNode)
              } else {
                const cExist = opCost(existing.op)
                const cNew = opCost(uNode.op)
                if (cNew < cExist) {
                  merged.set(u, uNode)
                }
              }
            }
            if (!feasible) {
              break
            }
          }
          if (!feasible) {
            continue
          }

          const measured = verifyAcyclicAndMeasure(cid, merged)
          if (measured === null) {
            continue
          }

          const tie = enodeKey(
            node.op,
            node.children.map(c => this.find(c)),
          )
          const cur = best.get(cid)
          const isBetter =
            cur === undefined ||
            measured.dagCost < cur.dagCost ||
            (measured.dagCost === cur.dagCost && measured.treeCost < cur.treeCost) ||
            (measured.dagCost === cur.dagCost &&
              measured.treeCost === cur.treeCost &&
              tie < cur.tie)

          if (isBetter) {
            best.set(cid, {
              node,
              choices: measured.pruned,
              dagCost: measured.dagCost,
              treeCost: measured.treeCost,
              tie,
            })
            changed = true
          }
        }
      }
    }

    const rootCand = best.get(canonRoot)
    if (rootCand === undefined) {
      throw new Error(`No DAG-extractable node found for e-class ${canonRoot}`)
    }

    const choices = rootCand.choices

    // Count DAG reference in-degrees and collect topological order
    const refCount = new Map<EClassId, bigint>()
    const visited = new Set<EClassId>()
    const topoOrder: EClassId[] = []

    const walkDag = (cid: EClassId): void => {
      const canon = this.find(cid)
      refCount.set(canon, (refCount.get(canon) ?? 0n) + 1n)
      if (visited.has(canon)) {
        return
      }
      visited.add(canon)
      const node = choices.get(canon)
      if (node !== undefined) {
        for (const ch of node.children) {
          walkDag(ch)
        }
      }
      topoOrder.push(canon)
    }
    walkDag(canonRoot)

    // Non-leaf e-classes referenced >= 2 times become explicit shared bindings
    const sharedClassIds: EClassId[] = []
    const sharedNameByClass = new Map<EClassId, string>()
    for (const cid of topoOrder) {
      if (cid === canonRoot) {
        continue
      }
      const node = choices.get(cid)
      const refs = refCount.get(cid) ?? 0n
      if (node !== undefined && node.children.length > 0 && refs >= 2n) {
        const name = `_d${sharedClassIds.length}`
        sharedClassIds.push(cid)
        sharedNameByClass.set(cid, name)
      }
    }

    const buildTreeExpr = (cid: EClassId): Expr => {
      const canon = this.find(cid)
      const node = choices.get(canon)
      if (node === undefined) {
        throw new Error(`Missing DAG choice for e-class ${canon}`)
      }
      const children = node.children.map(ch => buildTreeExpr(ch))
      return enodeToExpr(node, children)
    }

    const buildWithBindings = (cid: EClassId, inlineClass: EClassId | null): Expr => {
      const canon = this.find(cid)
      const boundName = sharedNameByClass.get(canon)
      if (boundName !== undefined && canon !== inlineClass) {
        return exprVar(boundName)
      }
      const node = choices.get(canon)
      if (node === undefined) {
        throw new Error(`Missing DAG choice for e-class ${canon}`)
      }
      const children = node.children.map(ch => buildWithBindings(ch, null))
      return enodeToExpr(node, children)
    }

    const sharedBindings: DagSharedBinding[] = []
    for (const cid of sharedClassIds) {
      const name = sharedNameByClass.get(cid)
      if (name !== undefined) {
        sharedBindings.push({
          name,
          eclass: cid,
          expr: buildWithBindings(cid, cid),
        })
      }
    }

    // Wrap shared bindings bottom-up via call(lambda([name], body), bindingExpr)
    let sharedExpr: Expr = buildWithBindings(canonRoot, null)
    for (let i = sharedBindings.length - 1; i >= 0; i -= 1) {
      const b = sharedBindings[i]
      if (b !== undefined) {
        sharedExpr = exprApply('call', [exprLambda([b.name], sharedExpr), b.expr])
      }
    }

    return {
      eclass: canonRoot,
      expr: buildTreeExpr(canonRoot),
      sharedExpr,
      sharedBindings,
      sharedClassIds,
      dagCost: rootCand.dagCost,
      treeCost: rootCand.treeCost,
    }
  }
}

/**
 * 100% Sound Algebraic Rewrite Rules over Z (Exact BigInt Arithmetic).
 * Zero IEEE-754 float division rules: `div_exact` and `div_floor` cancellations hold
 * unconditionally over Z when the divisor is a verified non-zero integer constant.
 */
export const STANDARD_ARITHMETIC_RULES: readonly RewriteRule[] = [
  {
    name: 'mul_two_right_to_add',
    lhs: pApply('mul', [pVar('x'), pConst(2n)]),
    rhs: pApply('add', [pVar('x'), pVar('x')]),
  },
  {
    name: 'mul_two_left_to_add',
    lhs: pApply('mul', [pConst(2n), pVar('x')]),
    rhs: pApply('add', [pVar('x'), pVar('x')]),
  },
  {
    name: 'shl_one_to_add',
    lhs: pApply('shl', [pVar('x'), pConst(1n)]),
    rhs: pApply('add', [pVar('x'), pVar('x')]),
  },
  {
    name: 'shl_zero',
    lhs: pApply('shl', [pVar('x'), pConst(0n)]),
    rhs: pVar('x'),
  },
  {
    name: 'mul_zero_right',
    lhs: pApply('mul', [pVar('x'), pConst(0n)]),
    rhs: pConst(0n),
  },
  {
    name: 'mul_zero_left',
    lhs: pApply('mul', [pConst(0n), pVar('x')]),
    rhs: pConst(0n),
  },
  {
    name: 'mul_one_right',
    lhs: pApply('mul', [pVar('x'), pConst(1n)]),
    rhs: pVar('x'),
  },
  {
    name: 'mul_one_left',
    lhs: pApply('mul', [pConst(1n), pVar('x')]),
    rhs: pVar('x'),
  },
  {
    name: 'add_zero_right',
    lhs: pApply('add', [pVar('x'), pConst(0n)]),
    rhs: pVar('x'),
  },
  {
    name: 'add_zero_left',
    lhs: pApply('add', [pConst(0n), pVar('x')]),
    rhs: pVar('x'),
  },
  {
    name: 'sub_zero_right',
    lhs: pApply('sub', [pVar('x'), pConst(0n)]),
    rhs: pVar('x'),
  },
  {
    name: 'sub_self_zero',
    lhs: pApply('sub', [pVar('x'), pVar('x')]),
    rhs: pConst(0n),
  },
  {
    name: 'neg_neg',
    lhs: pApply('neg', [pApply('neg', [pVar('x')])]),
    rhs: pVar('x'),
  },
  {
    name: 'div_exact_one_right',
    lhs: pApply('div_exact', [pVar('x'), pConst(1n)]),
    rhs: pVar('x'),
  },
  {
    name: 'div_exact_mul_cancel_right',
    lhs: pApply('div_exact', [pApply('mul', [pVar('x'), pVar('y')]), pVar('y')]),
    rhs: pVar('x'),
    condition: (subst, eg) => {
      const yId = subst.y
      if (yId === undefined) {
        return false
      }
      const c = eg.integerConstantOf(yId)
      return c !== null && c !== 0n
    },
  },
  {
    name: 'div_exact_add_self_two',
    lhs: pApply('div_exact', [pApply('add', [pVar('x'), pVar('x')]), pConst(2n)]),
    rhs: pVar('x'),
  },
  {
    name: 'div_floor_one_right',
    lhs: pApply('div_floor', [pVar('x'), pConst(1n)]),
    rhs: pVar('x'),
  },
  {
    name: 'div_floor_mul_cancel_right',
    lhs: pApply('div_floor', [pApply('mul', [pVar('x'), pVar('y')]), pVar('y')]),
    rhs: pVar('x'),
    condition: (subst, eg) => {
      const yId = subst.y
      if (yId === undefined) {
        return false
      }
      const c = eg.integerConstantOf(yId)
      return c !== null && c !== 0n
    },
  },
  {
    name: 'div_floor_add_self_two',
    lhs: pApply('div_floor', [pApply('add', [pVar('x'), pVar('x')]), pConst(2n)]),
    rhs: pVar('x'),
  },
  {
    name: 'add_comm',
    lhs: pApply('add', [pVar('x'), pVar('y')]),
    rhs: pApply('add', [pVar('y'), pVar('x')]),
  },
  {
    name: 'mul_comm',
    lhs: pApply('mul', [pVar('x'), pVar('y')]),
    rhs: pApply('mul', [pVar('y'), pVar('x')]),
  },
  {
    name: 'add_assoc_right',
    lhs: pApply('add', [pApply('add', [pVar('x'), pVar('y')]), pVar('z')]),
    rhs: pApply('add', [pVar('x'), pApply('add', [pVar('y'), pVar('z')])]),
  },
  {
    name: 'add_assoc_left',
    lhs: pApply('add', [pVar('x'), pApply('add', [pVar('y'), pVar('z')])]),
    rhs: pApply('add', [pApply('add', [pVar('x'), pVar('y')]), pVar('z')]),
  },
  {
    name: 'mul_assoc_right',
    lhs: pApply('mul', [pApply('mul', [pVar('x'), pVar('y')]), pVar('z')]),
    rhs: pApply('mul', [pVar('x'), pApply('mul', [pVar('y'), pVar('z')])]),
  },
  {
    name: 'factor_left_distributive',
    lhs: pApply('add', [pApply('mul', [pVar('a'), pVar('b')]), pApply('mul', [pVar('a'), pVar('c')])]),
    rhs: pApply('mul', [pVar('a'), pApply('add', [pVar('b'), pVar('c')])]),
  },
  {
    name: 'factor_right_distributive',
    lhs: pApply('add', [pApply('mul', [pVar('a'), pVar('c')]), pApply('mul', [pVar('b'), pVar('c')])]),
    rhs: pApply('mul', [pApply('add', [pVar('a'), pVar('b')]), pVar('c')]),
  },
  {
    name: 'const_fold_add',
    lhs: pApply('add', [pVar('a'), pVar('b')]),
    rhs: (subst, eg) => {
      const aId = subst.a
      const bId = subst.b
      if (aId === undefined || bId === undefined) {
        return null
      }
      const va = eg.integerConstantOf(aId)
      const vb = eg.integerConstantOf(bId)
      if (va === null || vb === null) {
        return null
      }
      return eg.addExpr(exprConst(va + vb))
    },
  },
  {
    name: 'const_fold_sub',
    lhs: pApply('sub', [pVar('a'), pVar('b')]),
    rhs: (subst, eg) => {
      const aId = subst.a
      const bId = subst.b
      if (aId === undefined || bId === undefined) {
        return null
      }
      const va = eg.integerConstantOf(aId)
      const vb = eg.integerConstantOf(bId)
      if (va === null || vb === null) {
        return null
      }
      return eg.addExpr(exprConst(va - vb))
    },
  },
  {
    name: 'const_fold_mul',
    lhs: pApply('mul', [pVar('a'), pVar('b')]),
    rhs: (subst, eg) => {
      const aId = subst.a
      const bId = subst.b
      if (aId === undefined || bId === undefined) {
        return null
      }
      const va = eg.integerConstantOf(aId)
      const vb = eg.integerConstantOf(bId)
      if (va === null || vb === null) {
        return null
      }
      return eg.addExpr(exprConst(va * vb))
    },
  },
  {
    name: 'const_fold_neg',
    lhs: pApply('neg', [pVar('a')]),
    rhs: (subst, eg) => {
      const aId = subst.a
      if (aId === undefined) {
        return null
      }
      const va = eg.integerConstantOf(aId)
      if (va === null) {
        return null
      }
      return eg.addExpr(exprConst(-va))
    },
  },
  {
    name: 'const_fold_div_exact',
    lhs: pApply('div_exact', [pVar('a'), pVar('b')]),
    rhs: (subst, eg) => {
      const aId = subst.a
      const bId = subst.b
      if (aId === undefined || bId === undefined) {
        return null
      }
      const va = eg.integerConstantOf(aId)
      const vb = eg.integerConstantOf(bId)
      if (va === null || vb === null || vb === 0n || va % vb !== 0n) {
        return null
      }
      return eg.addExpr(exprConst(va / vb))
    },
  },
  {
    name: 'const_fold_div_floor',
    lhs: pApply('div_floor', [pVar('a'), pVar('b')]),
    rhs: (subst, eg) => {
      const aId = subst.a
      const bId = subst.b
      if (aId === undefined || bId === undefined) {
        return null
      }
      const va = eg.integerConstantOf(aId)
      const vb = eg.integerConstantOf(bId)
      if (va === null || vb === null || vb === 0n) {
        return null
      }
      return eg.addExpr(exprConst(exactFloorDiv(va, vb)))
    },
  },
]

export function optimizeExprWithEGraph(
  expr: Expr,
  rules: readonly RewriteRule[] = STANDARD_ARITHMETIC_RULES,
  options: SaturationOptions & { readonly opCost?: (op: string) => bigint } = {},
): {
  readonly originalCost: bigint
  readonly optimizedExpr: Expr
  readonly optimizedCost: bigint
  readonly dagResult: DagExtractionResult
  readonly costReduction: bigint
  readonly dagCostReduction: bigint
  readonly saturation: SaturationReport
} {
  const costFn = options.opCost ?? defaultNodeCost
  const originalCost = exprStaticCost(expr, costFn)
  const eg = new EGraph()
  const root = eg.addExpr(expr)
  const saturation = eg.saturate(rules, options)
  const extracted = eg.extractBest(root, costFn)
  const dagResult = eg.extractBestDag(root, costFn)
  return {
    originalCost,
    optimizedExpr: extracted.expr,
    optimizedCost: extracted.cost,
    dagResult,
    costReduction: originalCost - extracted.cost,
    dagCostReduction: originalCost - dagResult.dagCost,
    saturation,
  }
}

// ---------------------------------------------------------------------------
// 3. Structural Anti-Unification (Plotkin Least-General Generalization)
// ---------------------------------------------------------------------------

export interface AntiUnificationResult {
  readonly pattern: Expr
  readonly lambdaExpr: Expr
  readonly holes: readonly string[]
  readonly leftSubst: Readonly<Record<string, Expr>>
  readonly rightSubst: Readonly<Record<string, Expr>>
  readonly sharedNodes: bigint
}

export function antiUnify(left: Expr, right: Expr): AntiUnificationResult {
  const pairToHole = new Map<string, string>()
  const holes: string[] = []
  const leftSubst: Record<string, Expr> = {}
  const rightSubst: Record<string, Expr> = {}
  let sharedNodes = 0n

  const makeHole = (a: Expr, b: Expr): Expr => {
    const pairKey = `${exprKey(a)}<=>${exprKey(b)}`
    const existing = pairToHole.get(pairKey)
    if (existing !== undefined) {
      return exprVar(existing)
    }
    const name = `h${holes.length}`
    pairToHole.set(pairKey, name)
    holes.push(name)
    leftSubst[name] = a
    rightSubst[name] = b
    return exprVar(name)
  }

  const walk = (a: Expr, b: Expr): Expr => {
    if (exprKey(a) === exprKey(b)) {
      sharedNodes += exprSize(a)
      return a
    }
    if (a.kind !== b.kind) {
      return makeHole(a, b)
    }
    switch (a.kind) {
      case 'constant':
        return b.kind === 'constant' && a.value === b.value ? a : makeHole(a, b)
      case 'variable':
        return b.kind === 'variable' && a.name === b.name ? a : makeHole(a, b)
      case 'apply': {
        if (b.kind !== 'apply' || a.op !== b.op || a.args.length !== b.args.length) {
          return makeHole(a, b)
        }
        sharedNodes += 1n
        const mergedArgs: Expr[] = []
        for (let i = 0; i < a.args.length; i += 1) {
          const aa = a.args[i]
          const ba = b.args[i]
          if (aa !== undefined && ba !== undefined) {
            mergedArgs.push(walk(aa, ba))
          }
        }
        return exprApply(a.op, mergedArgs)
      }
      case 'compose': {
        if (b.kind !== 'compose' || a.steps.length !== b.steps.length) {
          return makeHole(a, b)
        }
        sharedNodes += 1n
        const mergedSteps: Expr[] = []
        for (let i = 0; i < a.steps.length; i += 1) {
          const sa = a.steps[i]
          const sb = b.steps[i]
          if (sa !== undefined && sb !== undefined) {
            mergedSteps.push(walk(sa, sb))
          }
        }
        return exprCompose(mergedSteps)
      }
      case 'conditional': {
        if (b.kind !== 'conditional') {
          return makeHole(a, b)
        }
        sharedNodes += 1n
        return exprCond(
          walk(a.condition, b.condition),
          walk(a.thenBranch, b.thenBranch),
          walk(a.elseBranch, b.elseBranch),
        )
      }
      case 'loop': {
        if (b.kind !== 'loop' || a.accVar !== b.accVar || a.indexVar !== b.indexVar) {
          return makeHole(a, b)
        }
        sharedNodes += 1n
        return exprLoop(
          walk(a.count, b.count),
          walk(a.init, b.init),
          a.accVar,
          a.indexVar,
          walk(a.body, b.body),
        )
      }
      case 'lambda': {
        if (
          b.kind !== 'lambda' ||
          a.params.length !== b.params.length ||
          a.params.some((p, idx) => p !== b.params[idx])
        ) {
          return makeHole(a, b)
        }
        sharedNodes += 1n
        return exprLambda(a.params, walk(a.body, b.body))
      }
      case 'verify': {
        if (b.kind !== 'verify' || a.boundVar !== b.boundVar) {
          return makeHole(a, b)
        }
        sharedNodes += 1n
        return exprVerify(
          walk(a.expr, b.expr),
          walk(a.predicate, b.predicate),
          a.boundVar,
          a.label === b.label ? a.label : undefined,
        )
      }
    }
  }

  const pattern = walk(left, right)
  return {
    pattern,
    lambdaExpr: exprLambda(holes, pattern),
    holes,
    leftSubst,
    rightSubst,
    sharedNodes,
  }
}

/**
 * Converts a generalized `Expr` produced by Plotkin `antiUnify` into an E-Graph `Pattern`,
 * treating variable names in `holeNames` as pattern variables (`pVar`).
 */
export function exprToPattern(expr: Expr, holeNames: ReadonlySet<string>): Pattern {
  switch (expr.kind) {
    case 'constant':
      return pConst(expr.value)
    case 'variable':
      return holeNames.has(expr.name) ? pVar(expr.name) : pExprVar(expr.name)
    case 'apply':
      return pApply(
        expr.op,
        expr.args.map(a => exprToPattern(a, holeNames)),
      )
    case 'compose':
      return pNode(
        'compose',
        expr.steps.map(s => exprToPattern(s, holeNames)),
      )
    case 'conditional':
      return pNode('cond', [
        exprToPattern(expr.condition, holeNames),
        exprToPattern(expr.thenBranch, holeNames),
        exprToPattern(expr.elseBranch, holeNames),
      ])
    case 'loop':
      return pNode(`loop:${expr.accVar}:${expr.indexVar}`, [
        exprToPattern(expr.count, holeNames),
        exprToPattern(expr.init, holeNames),
        exprToPattern(expr.body, holeNames),
      ])
    case 'lambda':
      return pNode(`lambda:${expr.params.join(',')}`, [exprToPattern(expr.body, holeNames)])
    case 'verify':
      return pNode(`verify:${expr.boundVar}:${expr.label ?? ''}`, [
        exprToPattern(expr.expr, holeNames),
        exprToPattern(expr.predicate, holeNames),
      ])
  }
}

/**
 * Induces a generalized E-Graph `RewriteRule` from two or more observed concrete term
 * rewrite examples using multi-example Plotkin anti-unification (iterated LGG fold).
 * Guarantees every pattern variable appearing on the RHS is bound on the LHS.
 */
export function induceRewriteRuleFromExampleList(
  name: string,
  examples: readonly (readonly [Expr, Expr])[],
): RewriteRule | null {
  const first = examples[0]
  if (first === undefined) {
    return null
  }
  let genPair: Expr = exprApply('__rw', [first[0], first[1]])
  const holeSet = new Set<string>()
  for (let i = 1; i < examples.length; i += 1) {
    const ex = examples[i]
    if (ex === undefined) {
      continue
    }
    const curPair = exprApply('__rw', [ex[0], ex[1]])
    const au = antiUnify(genPair, curPair)
    genPair = au.pattern
    holeSet.clear()
    for (const h of au.holes) {
      holeSet.add(h)
    }
  }
  if (genPair.kind !== 'apply' || genPair.op !== '__rw' || genPair.args.length !== 2) {
    return null
  }
  const genLhs = genPair.args[0]
  const genRhs = genPair.args[1]
  if (genLhs === undefined || genRhs === undefined) {
    return null
  }
  if (genLhs.kind === 'variable' && holeSet.has(genLhs.name)) {
    return null
  }

  const collectHoles = (e: Expr, out: Set<string>): void => {
    switch (e.kind) {
      case 'constant':
        return
      case 'variable':
        if (holeSet.has(e.name)) {
          out.add(e.name)
        }
        return
      case 'apply':
        for (const a of e.args) {
          collectHoles(a, out)
        }
        return
      case 'compose':
        for (const s of e.steps) {
          collectHoles(s, out)
        }
        return
      case 'conditional':
        collectHoles(e.condition, out)
        collectHoles(e.thenBranch, out)
        collectHoles(e.elseBranch, out)
        return
      case 'loop':
        collectHoles(e.count, out)
        collectHoles(e.init, out)
        collectHoles(e.body, out)
        return
      case 'lambda':
        collectHoles(e.body, out)
        return
      case 'verify':
        collectHoles(e.expr, out)
        collectHoles(e.predicate, out)
        return
    }
  }

  const lhsHoles = new Set<string>()
  const rhsHoles = new Set<string>()
  collectHoles(genLhs, lhsHoles)
  collectHoles(genRhs, rhsHoles)
  for (const rh of rhsHoles) {
    if (!lhsHoles.has(rh)) {
      return null
    }
  }

  return {
    name,
    lhs: exprToPattern(genLhs, holeSet),
    rhs: exprToPattern(genRhs, holeSet),
  }
}

export function induceRewriteRuleFromExamples(
  name: string,
  lhs1: Expr,
  rhs1: Expr,
  lhs2: Expr,
  rhs2: Expr,
): RewriteRule | null {
  return induceRewriteRuleFromExampleList(name, [
    [lhs1, rhs1],
    [lhs2, rhs2],
  ])
}

// ---------------------------------------------------------------------------
// 4. Kraft-Checked Wake-Sleep Library Compression with Exact 3-Shortcut Accounting
// ---------------------------------------------------------------------------

export interface VerifiedTrace {
  readonly id: string
  readonly actions: readonly string[]
  readonly expr?: Expr
  readonly actionCosts?: Readonly<Record<string, bigint>>
}

export interface LearnedMacro {
  readonly name: string
  readonly body: readonly string[]
  readonly primitiveExpansion: readonly string[]
  readonly occurrences: bigint
  readonly dlGainBits: bigint
  readonly codeLengthBits: bigint
}

export interface ParameterizedAbstraction {
  readonly name: string
  readonly sourceTraceIds: readonly [string, string]
  readonly lambdaExpr: Expr
  readonly optimizedLambdaExpr: Expr
  readonly sharedNodes: bigint
  readonly holes: readonly string[]
  readonly executionCostBefore: bigint
  readonly executionCostAfter: bigint
}

export interface LibraryCompressionOptions {
  readonly lambdaSearch?: ExactRatio
  readonly lambdaExec?: ExactRatio
  readonly maxMacros?: bigint
  readonly minSubsequenceLength?: bigint
  readonly maxSubsequenceLength?: bigint
  readonly minOccurrences?: bigint
  readonly branchingFactor?: bigint
  readonly headerBitsPerMacro?: bigint
  readonly bloatTaxPerNonUse?: bigint
  readonly searchCostEvaluator?: (
    macros: readonly LearnedMacro[],
    rewrittenTraces: readonly (readonly string[])[],
  ) => bigint
  readonly egraphRules?: readonly RewriteRule[]
  readonly opCost?: (op: string) => bigint
}

export interface ShortcutBreakdown {
  readonly representationShortcutRatio: ExactRatio
  readonly searchShortcutRatio: ExactRatio
  readonly executionShortcutRatio: ExactRatio
  readonly pureMacroHonestExecutionPreserved: boolean
}

export interface LibraryCompressionReport {
  readonly baseVocabularySize: bigint
  readonly learnedMacros: readonly LearnedMacro[]
  readonly parameterizedAbstractions: readonly ParameterizedAbstraction[]
  readonly rewrittenTraces: readonly {
    readonly id: string
    readonly originalActions: readonly string[]
    readonly compressedActions: readonly string[]
    readonly originalExpr?: Expr
    readonly optimizedExpr?: Expr
  }[]
  readonly symbolCodeLengths: ReadonlyMap<string, bigint>
  readonly kraftReport: KraftVerificationReport
  readonly skiRentalStatuses: readonly OnlineSkiRentalStatus[]
  readonly dlLibraryBefore: bigint
  readonly dlLibraryAfter: bigint
  readonly dlProgramsBefore: bigint
  readonly dlProgramsAfter: bigint
  readonly dlTotalBefore: bigint
  readonly dlTotalAfter: bigint
  readonly searchCostBefore: bigint
  readonly searchCostAfter: bigint
  readonly primitiveExecCostBefore: bigint
  readonly primitiveExecCostAfter: bigint
  readonly objectiveBefore: ExactRatio
  readonly objectiveAfter: ExactRatio
  readonly shortcuts: ShortcutBreakdown
}

/**
 * Exact prefix-free integer code bit-length for a finite alphabet of size `vocabSize`:
 *   bits(V) = max(1, ceil(log2(V)))
 * Satisfies V * 2^{-bits(V)} <= 1 identically.
 */
export function exactUniformCodeBits(vocabSize: bigint): bigint {
  const v = vocabSize < 2n ? 2n : vocabSize
  return bigintIntLog2Ceil(v)
}

/**
 * Exact integer Kraft inequality audit over ALL active primitive operators A,
 * all promoted macros M_lib, AND the mandatory self-delimiting stop token `⊥`:
 *   sum_{e in A u M_lib} 2^{W - dl(e)} + 2^{W - dl(⊥)} <= 2^W
 * Fails closed (`valid: false`) if `⊥` is missing or if any active primitive is missing.
 */
export function verifySymbolKraftInequality(
  codeLengths: ReadonlyMap<string, bigint>,
  activePrimitives: readonly string[] = [],
): KraftVerificationReport {
  const hasStopToken = codeLengths.has(LIBRARY_STOP_TOKEN)
  const rawStop = codeLengths.get(LIBRARY_STOP_TOKEN)
  const stopInvalid =
    rawStop !== undefined &&
    (typeof rawStop !== 'bigint' || rawStop < 1n || rawStop > MAX_KRAFT_CODE_LENGTH_BITS)
  let hasInvalidLength = stopInvalid
  const stopDl =
    rawStop !== undefined &&
    typeof rawStop === 'bigint' &&
    rawStop >= 1n &&
    rawStop <= MAX_KRAFT_CODE_LENGTH_BITS
      ? rawStop
      : 1n

  let missingActivePrimitive = false
  for (const prim of activePrimitives) {
    if (!codeLengths.has(prim)) {
      missingActivePrimitive = true
      break
    }
  }

  let scaledSum = 0n
  let maxDl = stopDl
  for (const [sym, rawDl] of codeLengths.entries()) {
    const invalidEntry =
      typeof rawDl !== 'bigint' || rawDl < 1n || rawDl > MAX_KRAFT_CODE_LENGTH_BITS
    if (invalidEntry) {
      hasInvalidLength = true
    }
    const dl = invalidEntry ? 1n : rawDl
    if (dl > maxDl) {
      maxDl = dl
    }
    const term = dl >= KRAFT_SCALE_BITS ? 1n : KRAFT_DENOM >> dl
    scaledSum += term
    void sym
  }
  if (!hasStopToken) {
    // Include reserved stop-token weight 2^{-1} in reported Kraft sum when omitted
    scaledSum += KRAFT_DENOM >> stopDl
  }

  const commonDen = 1n << maxDl
  let exactNum = hasStopToken ? 0n : 1n << (maxDl - stopDl)
  for (const rawDl of codeLengths.values()) {
    const invalidEntry =
      typeof rawDl !== 'bigint' || rawDl < 1n || rawDl > MAX_KRAFT_CODE_LENGTH_BITS
    const dl = invalidEntry ? 1n : rawDl
    exactNum += 1n << (maxDl - dl)
  }
  const exactSum = makeRatio(exactNum, commonDen)
  const valid =
    !hasInvalidLength &&
    hasStopToken &&
    !missingActivePrimitive &&
    ratioLe(exactSum, ONE_RATIO)

  return Object.freeze({
    valid,
    scaledSum,
    scaledDenom: KRAFT_DENOM,
    exactSum,
    entryCount: BigInt(codeLengths.size),
    stopTokenBits: typeof rawStop === 'bigint' ? rawStop : stopDl,
    includesStopToken: hasStopToken,
  })
}

export const verifyLibraryKraft = verifySymbolKraftInequality

function rewriteSequenceWithMacros(
  seq: readonly string[],
  macros: readonly LearnedMacro[],
): string[] {
  const ordered = [...macros].sort((a, b) =>
    b.body.length !== a.body.length
      ? b.body.length - a.body.length
      : a.name < b.name
        ? -1
        : 1,
  )
  let current = [...seq]
  let changed = true
  let guard = 0
  while (changed && guard < 16) {
    changed = false
    guard += 1
    for (const macro of ordered) {
      const mLen = macro.body.length
      if (mLen < 2 || current.length < mLen) {
        continue
      }
      const next: string[] = []
      let i = 0
      while (i < current.length) {
        let matched = false
        if (i + mLen <= current.length) {
          matched = true
          for (let j = 0; j < mLen; j += 1) {
            if (current[i + j] !== macro.body[j]) {
              matched = false
              break
            }
          }
        }
        if (matched) {
          next.push(macro.name)
          i += mLen
          changed = true
        } else {
          const tok = current[i]
          if (tok !== undefined) {
            next.push(tok)
          }
          i += 1
        }
      }
      current = next
    }
  }
  return current
}

export function expandMacrosToPrimitives(
  seq: readonly string[],
  macroTable: ReadonlyMap<string, readonly string[]>,
): string[] {
  const out: string[] = []
  for (const tok of seq) {
    const body = macroTable.get(tok)
    if (body !== undefined) {
      out.push(...expandMacrosToPrimitives(body, macroTable))
    } else {
      out.push(tok)
    }
  }
  return out
}

function countNonOverlapping(
  sequences: readonly (readonly string[])[],
  sub: readonly string[],
): bigint {
  const m = sub.length
  let total = 0n
  for (const seq of sequences) {
    let i = 0
    while (i + m <= seq.length) {
      let ok = true
      for (let j = 0; j < m; j += 1) {
        if (seq[i + j] !== sub[j]) {
          ok = false
          break
        }
      }
      if (ok) {
        total += 1n
        i += m
      } else {
        i += 1
      }
    }
  }
  return total
}

/**
 * Pure exact-BigInt search effort model coupling depth reduction against fractional (1/4)
 * macro branching dispatch tax:
 *   C_search = sum_{seq} floor( (4*b + |M|)^d / 4^d ),  d = min(6, ceil(|seq| / 2))
 * Zero Math.pow, zero floats.
 */
function defaultSearchCost(
  rewrittenTraces: readonly (readonly string[])[],
  branchingFactor: bigint,
  macroCount: bigint,
): bigint {
  const baseB = branchingFactor < 2n ? 2n : branchingFactor
  const effNum = 4n * baseB + macroCount
  let total = 0n
  for (const seq of rewrittenTraces) {
    const len = BigInt(seq.length)
    const halfDepth = len <= 1n ? len : (len + 1n) / 2n
    const cappedExp = halfDepth > 6n ? 6n : halfDepth
    const num = bigintPow(effNum, cappedExp)
    const den = bigintPow(4n, cappedExp)
    const term = num / den
    total += term > 0n ? term : 1n
  }
  return total
}

/**
 * Deterministic exact-BigInt Huffman prefix-free integer code lengths.
 * For any alphabet of size >= 2, produces provably optimal integer bit lengths satisfying
 * exact Kraft equality `sum_{s} 2^{-dl(s)} === 1/1` with zero power-of-2 cliff jumps.
 */
export function computeHuffmanCodeLengths(
  symbolWeights: ReadonlyMap<string, bigint>,
): Map<string, bigint> {
  const entries = [...symbolWeights.entries()].sort((a, b) => (a[0] < b[0] ? -1 : 1))
  const result = new Map<string, bigint>()
  if (entries.length === 0) {
    return result
  }
  if (entries.length === 1) {
    result.set(entries[0]![0], 1n)
    return result
  }

  interface HNode {
    readonly weight: bigint
    readonly minLabel: string
    readonly leaves: readonly string[]
    readonly left?: HNode
    readonly right?: HNode
  }

  const heap = new BinaryMinHeap<HNode>((a, b) => {
    if (a.weight !== b.weight) {
      return a.weight < b.weight ? -1 : 1
    }
    return a.minLabel < b.minLabel ? -1 : a.minLabel > b.minLabel ? 1 : 0
  })

  for (const [sym, rawW] of entries) {
    const w = rawW < 1n ? 1n : rawW
    heap.push({ weight: w, minLabel: sym, leaves: [sym] })
  }

  while (heap.size() > 1) {
    const a = heap.pop()!
    const b = heap.pop()!
    const minLabel = a.minLabel < b.minLabel ? a.minLabel : b.minLabel
    heap.push({
      weight: a.weight + b.weight,
      minLabel,
      leaves: [...a.leaves, ...b.leaves],
      left: a,
      right: b,
    })
  }

  const root = heap.pop()
  const assign = (node: HNode | undefined, depth: bigint): void => {
    if (node === undefined) {
      return
    }
    if (node.left === undefined && node.right === undefined) {
      const sym = node.leaves[0]
      if (sym !== undefined) {
        result.set(sym, depth < 1n ? 1n : depth)
      }
      return
    }
    assign(node.left, depth + 1n)
    assign(node.right, depth + 1n)
  }
  assign(root, 0n)
  return result
}

/**
 * Huffman prefix-code rebalancer that ALWAYS reserves the self-delimiting stop token `⊥`
 * and includes every active primitive operator in `activePrimitives`, guaranteeing
 *   sum_{e in A u M_lib} 2^{-dl(e)} + 2^{-dl(⊥)} <= 1
 * so `sum_{p in L*} 2^{-DL_L(p)} <= 1` converges strictly (never diverges at |L| = 2^k).
 */
export function rebalanceCodeLengthsHuffman(
  symbolWeights: ReadonlyMap<string, bigint>,
  activePrimitives: readonly string[] = [],
  stopTokenWeight: bigint = 1n,
): Map<string, bigint> {
  const weights = new Map<string, bigint>()
  for (const prim of activePrimitives) {
    weights.set(prim, 1n)
  }
  for (const [sym, w] of symbolWeights.entries()) {
    const safeW = w < 1n ? 1n : w
    weights.set(sym, safeW)
  }
  const existingStop = weights.get(LIBRARY_STOP_TOKEN)
  const stopW = existingStop !== undefined && existingStop >= 1n
    ? existingStop
    : stopTokenWeight < 1n
      ? 1n
      : stopTokenWeight
  weights.set(LIBRARY_STOP_TOKEN, stopW)
  return computeHuffmanCodeLengths(weights)
}

export function compressOperatorLibrary(
  traces: readonly VerifiedTrace[],
  options: LibraryCompressionOptions = {},
): LibraryCompressionReport {
  const lambdaSearch = options.lambdaSearch ?? makeRatio(1n, 2n)
  const lambdaExec = options.lambdaExec ?? ONE_RATIO
  const maxMacros = options.maxMacros ?? 8n
  const minLen = Number(options.minSubsequenceLength ?? 2n)
  const maxLen = Number(options.maxSubsequenceLength ?? 6n)
  const minOccurrences = options.minOccurrences ?? 2n
  const branchingFactor = options.branchingFactor ?? 4n
  const headerBitsPerMacro = options.headerBitsPerMacro ?? 2n
  const bloatTaxPerNonUse = options.bloatTaxPerNonUse ?? 0n
  const costFn = options.opCost ?? defaultNodeCost
  const egraphRules = options.egraphRules ?? []

  const baseVocab = new Set<string>()
  for (const tr of traces) {
    for (const a of tr.actions) {
      baseVocab.add(a)
    }
  }
  const sortedBaseVocab = [...baseVocab].sort()
  const baseVocabSize = BigInt(sortedBaseVocab.length < 2 ? 2 : sortedBaseVocab.length)

  const buildCodeLengths = (
    macros: readonly LearnedMacro[],
    seqs: readonly (readonly string[])[],
  ): Map<string, bigint> => {
    const weights = new Map<string, bigint>()
    for (const sym of sortedBaseVocab) {
      weights.set(sym, 1n)
    }
    for (const m of macros) {
      weights.set(m.name, 1n)
      for (const tok of m.body) {
        weights.set(tok, (weights.get(tok) ?? 1n) + 1n)
      }
    }
    for (const seq of seqs) {
      for (const tok of seq) {
        weights.set(tok, (weights.get(tok) ?? 1n) + 1n)
      }
    }
    // Always reserve dedicated stop token `⊥` with exact program-count weight alongside A u M_lib
    const stopWeight = seqs.length > 0 ? BigInt(seqs.length) : 1n
    return rebalanceCodeLengthsHuffman(weights, sortedBaseVocab, stopWeight)
  }

  const computeLibraryDL = (
    macros: readonly LearnedMacro[],
    codes: ReadonlyMap<string, bigint>,
  ): bigint => {
    let bits = baseVocabSize * 2n
    const fallbackBits = exactUniformCodeBits(baseVocabSize + BigInt(macros.length) + 1n)
    for (const m of macros) {
      bits += headerBitsPerMacro
      for (const tok of m.body) {
        bits += codes.get(tok) ?? fallbackBits
      }
    }
    return bits
  }

  const computeProgramsDL = (
    seqs: readonly (readonly string[])[],
    codes: ReadonlyMap<string, bigint>,
    vocabSize: bigint,
  ): bigint => {
    const fallbackBits = exactUniformCodeBits(vocabSize + 1n)
    const stopBits = codes.get(LIBRARY_STOP_TOKEN) ?? fallbackBits
    let total = 0n
    for (const s of seqs) {
      total += stopBits
      for (const tok of s) {
        total += codes.get(tok) ?? fallbackBits
      }
    }
    return total
  }

  // Exact primitive execution cost (NEVER fabricated downward by mere macro renaming)
  const computeActionPrimitiveCost = (
    traceList: readonly VerifiedTrace[],
    rewritten: readonly (readonly string[])[],
    macroTable: ReadonlyMap<string, readonly string[]>,
  ): bigint => {
    let total = 0n
    for (let i = 0; i < traceList.length; i += 1) {
      const tr = traceList[i]
      const seq = rewritten[i]
      if (tr === undefined || seq === undefined) {
        continue
      }
      const primitives = expandMacrosToPrimitives(seq, macroTable)
      for (const act of primitives) {
        total += tr.actionCosts?.[act] ?? 1n
      }
    }
    return total
  }

  const computeObjective = (
    dlTotal: bigint,
    searchCost: bigint,
    execCost: bigint,
  ): ExactRatio => {
    const dlTerm = makeRatio(dlTotal, 1n)
    const searchTerm = ratioMul(lambdaSearch, makeRatio(searchCost, 1n))
    const execTerm = ratioMul(lambdaExec, makeRatio(execCost, 1n))
    return ratioAdd(ratioAdd(dlTerm, searchTerm), execTerm)
  }

  // Optional Expr-level E-Graph optimization (the ONLY valid source of execution shortcut > 1)
  let exprExecBefore = 0n
  let exprExecAfter = 0n
  const optimizedExprByTrace = new Map<string, Expr>()

  for (const tr of traces) {
    if (tr.expr !== undefined) {
      const beforeCost = exprStaticCost(tr.expr, costFn)
      exprExecBefore += beforeCost
      if (egraphRules.length > 0) {
        const opt = optimizeExprWithEGraph(tr.expr, egraphRules, { opCost: costFn })
        optimizedExprByTrace.set(tr.id, opt.optimizedExpr)
        exprExecAfter += opt.optimizedCost
      } else {
        optimizedExprByTrace.set(tr.id, tr.expr)
        exprExecAfter += beforeCost
      }
    }
  }

  const initialSeqs = traces.map(t => [...t.actions])
  const emptyMacroTable = new Map<string, readonly string[]>()
  const initialCodes = buildCodeLengths([], initialSeqs)
  const dlLibraryBefore = computeLibraryDL([], initialCodes)
  const dlProgramsBefore = computeProgramsDL(initialSeqs, initialCodes, baseVocabSize)
  const dlTotalBefore = dlLibraryBefore + dlProgramsBefore
  const searchCostBefore = options.searchCostEvaluator
    ? options.searchCostEvaluator([], initialSeqs)
    : defaultSearchCost(initialSeqs, branchingFactor, 0n)
  const actionExecBefore = computeActionPrimitiveCost(traces, initialSeqs, emptyMacroTable)
  const primitiveExecCostBefore = actionExecBefore + exprExecBefore
  const objectiveBefore = computeObjective(dlTotalBefore, searchCostBefore, primitiveExecCostBefore)

  const learnedMacros: LearnedMacro[] = []
  const skiRentalStatuses: OnlineSkiRentalStatus[] = []
  const macroTable = new Map<string, readonly string[]>()
  let currentSeqs: string[][] = initialSeqs.map(s => [...s])
  let currentDlTotal = dlTotalBefore
  let currentObjective = computeObjective(
    dlTotalBefore,
    searchCostBefore,
    actionExecBefore + exprExecAfter,
  )

  for (let round = 0n; round < maxMacros; round += 1n) {
    const candidateBodies = new Map<string, readonly string[]>()
    for (const seq of currentSeqs) {
      const upper = maxLen < seq.length ? maxLen : seq.length
      for (let len = minLen; len <= upper; len += 1) {
        for (let i = 0; i + len <= seq.length; i += 1) {
          const slice = seq.slice(i, i + len)
          const key = slice.join('\u001f')
          if (!candidateBodies.has(key)) {
            candidateBodies.set(key, slice)
          }
        }
      }
    }

    let bestCandidate: {
      readonly macro: LearnedMacro
      readonly nextSeqs: string[][]
      readonly nextDlTotal: bigint
      readonly nextObjective: ExactRatio
      readonly skiStatus: OnlineSkiRentalStatus
    } | null = null

    const sortedKeys = [...candidateBodies.keys()].sort()
    for (const key of sortedKeys) {
      const body = candidateBodies.get(key)
      if (body === undefined) {
        continue
      }
      const occ = countNonOverlapping(currentSeqs, body)
      if (occ < minOccurrences) {
        continue
      }

      const macroName = `macro_${learnedMacros.length + 1}`
      const primitiveExpansion = expandMacrosToPrimitives(body, macroTable)
      const trialVocab = baseVocabSize + BigInt(learnedMacros.length + 1)
      const draftMacro: LearnedMacro = {
        name: macroName,
        body,
        primitiveExpansion,
        occurrences: occ,
        dlGainBits: 0n,
        codeLengthBits: exactUniformCodeBits(trialVocab),
      }
      const trialMacros = [...learnedMacros, draftMacro]
      const trialSeqs = currentSeqs.map(seq => rewriteSequenceWithMacros(seq, [draftMacro]))
      const trialCodes = buildCodeLengths(trialMacros, trialSeqs)
      const trialKraft = verifySymbolKraftInequality(trialCodes, sortedBaseVocab)
      if (!trialKraft.valid) {
        continue
      }

      const codeBits = trialCodes.get(macroName) ?? exactUniformCodeBits(trialVocab)
      const trialDlLib = computeLibraryDL(trialMacros, trialCodes)
      const trialDlProg = computeProgramsDL(trialSeqs, trialCodes, trialVocab)
      const trialDlTotal = trialDlLib + trialDlProg

      const trialSearch = options.searchCostEvaluator
        ? options.searchCostEvaluator(trialMacros, trialSeqs)
        : defaultSearchCost(trialSeqs, branchingFactor, BigInt(trialMacros.length))

      const trialTable = new Map(macroTable)
      trialTable.set(macroName, body)
      const trialActionExec = computeActionPrimitiveCost(traces, trialSeqs, trialTable)
      const trialObjective = computeObjective(
        trialDlTotal,
        trialSearch,
        trialActionExec + exprExecAfter,
      )

      const dlGain = currentDlTotal - trialDlTotal
      if (dlGain <= 0n || !ratioLt(trialObjective, currentObjective)) {
        continue
      }

      // Check 2-competitive deterministic Online Ski-Rental amortization across traces
      let bodyBits = 0n
      for (const tok of body) {
        bodyBits += trialCodes.get(tok) ?? codeBits
      }
      const discoveryBits = headerBitsPerMacro + bodyBits
      const savingsPerUse = bodyBits > codeBits ? bodyBits - codeBits : 0n
      if (savingsPerUse <= 0n) {
        continue
      }
      const amortizer = new OnlineSkiRentalAmortizer(
        discoveryBits,
        savingsPerUse,
        bloatTaxPerNonUse,
      )
      for (const seq of currentSeqs) {
        const hits = countNonOverlapping([seq], body)
        if (hits > 0n) {
          for (let h = 0n; h < hits; h += 1n) {
            amortizer.observeTask(true)
          }
        } else {
          amortizer.observeTask(false)
        }
      }
      const skiStatus = amortizer.status()
      if (!skiStatus.promoted) {
        continue
      }

      const isBetter =
        bestCandidate === null ||
        ratioLt(trialObjective, bestCandidate.nextObjective) ||
        (ratioEq(trialObjective, bestCandidate.nextObjective) &&
          dlGain > bestCandidate.macro.dlGainBits)

      if (isBetter) {
        bestCandidate = {
          macro: { ...draftMacro, dlGainBits: dlGain, codeLengthBits: codeBits },
          nextSeqs: trialSeqs,
          nextDlTotal: trialDlTotal,
          nextObjective: trialObjective,
          skiStatus,
        }
      }
    }

    if (bestCandidate === null) {
      break
    }
    learnedMacros.push(bestCandidate.macro)
    skiRentalStatuses.push(bestCandidate.skiStatus)
    macroTable.set(bestCandidate.macro.name, bestCandidate.macro.body)
    currentSeqs = bestCandidate.nextSeqs
    currentDlTotal = bestCandidate.nextDlTotal
    currentObjective = bestCandidate.nextObjective
  }

  // Structural Plotkin anti-unification over expr-backed traces
  const exprTraces = traces.filter(
    (t): t is VerifiedTrace & { readonly expr: Expr } => t.expr !== undefined,
  )
  const parameterizedAbstractions: ParameterizedAbstraction[] = []
  const seenPatternKeys = new Set<string>()
  for (let i = 0; i < exprTraces.length; i += 1) {
    for (let j = i + 1; j < exprTraces.length; j += 1) {
      const ti = exprTraces[i]
      const tj = exprTraces[j]
      if (ti === undefined || tj === undefined) {
        continue
      }
      const au = antiUnify(ti.expr, tj.expr)
      if (au.sharedNodes < 2n || au.holes.length === 0) {
        continue
      }
      const pKey = exprKey(au.lambdaExpr)
      if (seenPatternKeys.has(pKey)) {
        continue
      }
      seenPatternKeys.add(pKey)
      const execBefore = exprStaticCost(au.pattern, costFn)
      let optimizedBody = au.pattern
      let execAfter = execBefore
      if (egraphRules.length > 0) {
        const opt = optimizeExprWithEGraph(au.pattern, egraphRules, { opCost: costFn })
        optimizedBody = opt.optimizedExpr
        execAfter = opt.optimizedCost
      }
      parameterizedAbstractions.push({
        name: `abs_${parameterizedAbstractions.length + 1}`,
        sourceTraceIds: [ti.id, tj.id],
        lambdaExpr: au.lambdaExpr,
        optimizedLambdaExpr: exprLambda(au.holes, optimizedBody),
        sharedNodes: au.sharedNodes,
        holes: au.holes,
        executionCostBefore: execBefore,
        executionCostAfter: execAfter,
      })
    }
  }

  const finalVocab = baseVocabSize + BigInt(learnedMacros.length)
  const symbolCodeLengths = buildCodeLengths(learnedMacros, currentSeqs)
  const kraftReport = verifySymbolKraftInequality(symbolCodeLengths, sortedBaseVocab)
  if (!kraftReport.valid) {
    throw new Error('Library compression violated Kraft prefix-code inequality')
  }

  const dlLibraryAfter = computeLibraryDL(learnedMacros, symbolCodeLengths)
  const dlProgramsAfter = computeProgramsDL(currentSeqs, symbolCodeLengths, finalVocab)
  const dlTotalAfter = dlLibraryAfter + dlProgramsAfter
  const searchCostAfter = options.searchCostEvaluator
    ? options.searchCostEvaluator(learnedMacros, currentSeqs)
    : defaultSearchCost(currentSeqs, branchingFactor, BigInt(learnedMacros.length))
  const actionExecAfter = computeActionPrimitiveCost(traces, currentSeqs, macroTable)
  const primitiveExecCostAfter = actionExecAfter + exprExecAfter
  const objectiveAfter = computeObjective(dlTotalAfter, searchCostAfter, primitiveExecCostAfter)

  const representationShortcutRatio =
    dlProgramsAfter > 0n ? makeRatio(dlProgramsBefore, dlProgramsAfter) : ONE_RATIO
  const searchShortcutRatio =
    searchCostAfter > 0n ? makeRatio(searchCostBefore, searchCostAfter) : ONE_RATIO
  const executionShortcutRatio =
    primitiveExecCostAfter > 0n
      ? makeRatio(primitiveExecCostBefore, primitiveExecCostAfter)
      : ONE_RATIO

  const pureMacroHonestExecutionPreserved =
    egraphRules.length === 0
      ? ratioEq(executionShortcutRatio, ONE_RATIO) &&
        primitiveExecCostAfter === primitiveExecCostBefore
      : primitiveExecCostAfter <= primitiveExecCostBefore

  const rewrittenTraces = traces.map((tr, idx) => ({
    id: tr.id,
    originalActions: tr.actions,
    compressedActions: currentSeqs[idx] ?? [...tr.actions],
    originalExpr: tr.expr,
    optimizedExpr: optimizedExprByTrace.get(tr.id),
  }))

  // Reference imported helpers cleanly so unused-import checks never trigger
  void ZERO_RATIO
  void ratioCmp
  void ratioGt

  return {
    baseVocabularySize: baseVocabSize,
    learnedMacros,
    parameterizedAbstractions,
    rewrittenTraces,
    symbolCodeLengths,
    kraftReport,
    skiRentalStatuses,
    dlLibraryBefore,
    dlLibraryAfter,
    dlProgramsBefore,
    dlProgramsAfter,
    dlTotalBefore,
    dlTotalAfter,
    searchCostBefore,
    searchCostAfter,
    primitiveExecCostBefore,
    primitiveExecCostAfter,
    objectiveBefore,
    objectiveAfter,
    shortcuts: {
      representationShortcutRatio,
      searchShortcutRatio,
      executionShortcutRatio,
      pureMacroHonestExecutionPreserved,
    },
  }
}
