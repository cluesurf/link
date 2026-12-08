/**
 * Typed Executable IR, E-Graph Equality Saturation, Structural Anti-Unification,
 * and DreamCoder-Style Wake-Sleep Library Compression with Explicit Three-Shortcut Accounting.
 *
 * Implements:
 * 1. Bounded deterministic executable IR (`Expr`: Constant, Variable, Apply, Compose,
 *    Conditional, Loop, Lambda, Verify) with strict step-budgeted interpreter (`evalExpr`).
 * 2. Hash-consed E-Graph (`EGraph`) with union-find e-classes, pattern matching (`ematch`),
 *    equality saturation (`saturate`) with congruence closure rebuilding, and bottom-up
 *    cost-guided extraction (`extractBest`).
 * 3. DreamCoder-style wake-sleep compression (`compressOperatorLibrary`) optimizing
 *    J(L) = DL(L) + sum DL(p_i | L) + lambda_search * C_search(L) + lambda_exec * C_exec(L)
 *    while reporting search, representation, and primitive execution shortcuts separately.
 *
 * Strictly deterministic (zero Math.random).
 */

// ---------------------------------------------------------------------------
// 1. Typed Executable Intermediate Representation (Expr)
// ---------------------------------------------------------------------------

export type PrimitiveValue = number | boolean | string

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

export function exprSize(expr: Expr): number {
  switch (expr.kind) {
    case 'constant':
    case 'variable':
      return 1
    case 'apply':
      return 1 + expr.args.reduce((acc, a) => acc + exprSize(a), 0)
    case 'compose':
      return 1 + expr.steps.reduce((acc, s) => acc + exprSize(s), 0)
    case 'conditional':
      return 1 + exprSize(expr.condition) + exprSize(expr.thenBranch) + exprSize(expr.elseBranch)
    case 'loop':
      return 1 + exprSize(expr.count) + exprSize(expr.init) + exprSize(expr.body)
    case 'lambda':
      return 1 + exprSize(expr.body)
    case 'verify':
      return 1 + exprSize(expr.expr) + exprSize(expr.predicate)
  }
}

export const DEFAULT_OP_COSTS: Readonly<Record<string, number>> = {
  const: 1,
  var: 1,
  id: 1,
  add: 2,
  sub: 2,
  neg: 1,
  mul: 5,
  div: 8,
  mod: 8,
  eq: 2,
  lt: 2,
  lte: 2,
  gt: 2,
  gte: 2,
  and: 1,
  or: 1,
  not: 1,
  concat: 2,
  len: 1,
  call: 2,
  compose: 1,
  cond: 2,
  loop: 4,
  lambda: 2,
  verify: 1,
}

export function defaultNodeCost(op: string): number {
  if (op.startsWith('const:')) {
    return DEFAULT_OP_COSTS.const ?? 1
  }
  if (op.startsWith('var:')) {
    return DEFAULT_OP_COSTS.var ?? 1
  }
  if (op.startsWith('apply:')) {
    const inner = op.slice('apply:'.length)
    return DEFAULT_OP_COSTS[inner] ?? 3
  }
  if (op.startsWith('loop:')) {
    return DEFAULT_OP_COSTS.loop ?? 4
  }
  if (op.startsWith('lambda:')) {
    return DEFAULT_OP_COSTS.lambda ?? 2
  }
  if (op.startsWith('verify:')) {
    return DEFAULT_OP_COSTS.verify ?? 1
  }
  return DEFAULT_OP_COSTS[op] ?? 3
}

export function exprStaticCost(
  expr: Expr,
  opCost: (op: string) => number = defaultNodeCost,
): number {
  switch (expr.kind) {
    case 'constant':
      return opCost('const:value')
    case 'variable':
      return opCost(`var:${expr.name}`)
    case 'apply':
      return (
        opCost(`apply:${expr.op}`) +
        expr.args.reduce((acc, a) => acc + exprStaticCost(a, opCost), 0)
      )
    case 'compose':
      return (
        opCost('compose') +
        expr.steps.reduce((acc, s) => acc + exprStaticCost(s, opCost), 0)
      )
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
  readonly primitiveCost?: number
}

export interface EvalOptions {
  readonly maxSteps?: number
  readonly maxDepth?: number
  readonly operators?: Readonly<Record<string, OperatorImpl>>
  readonly opCost?: (op: string) => number
}

export type EvalErrorCode =
  | 'step_budget_exceeded'
  | 'depth_budget_exceeded'
  | 'unbound_variable'
  | 'unknown_operator'
  | 'type_error'
  | 'division_by_zero'
  | 'verification_failed'
  | 'arity_mismatch'

export interface EvalResult {
  readonly ok: boolean
  readonly value: ExprValue | null
  readonly error: EvalErrorCode | null
  readonly errorDetail: string | null
  readonly stepsUsed: number
  readonly primitiveOps: number
  readonly primitiveCost: number
  readonly verificationChecks: number
}

class EvalAbort extends Error {
  readonly code: EvalErrorCode
  constructor(code: EvalErrorCode, detail: string) {
    super(detail)
    this.code = code
  }
}

function expectNumber(v: ExprValue | undefined, op: string): number {
  if (typeof v !== 'number' || !Number.isFinite(v)) {
    throw new EvalAbort('type_error', `Operator '${op}' expects finite number`)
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

export function evalExpr(
  expr: Expr,
  env: Readonly<Record<string, ExprValue>> = {},
  options: EvalOptions = {},
): EvalResult {
  const maxSteps = options.maxSteps ?? 10_000
  const maxDepth = options.maxDepth ?? 128
  const customOps = options.operators ?? {}
  const costFn = options.opCost ?? defaultNodeCost

  let stepsUsed = 0
  let primitiveOps = 0
  let primitiveCost = 0
  let verificationChecks = 0

  const tick = (): void => {
    stepsUsed += 1
    if (stepsUsed > maxSteps) {
      throw new EvalAbort('step_budget_exceeded', `Exceeded step budget ${maxSteps}`)
    }
  }

  const applyClosure = (
    closure: ClosureValue,
    argVals: readonly ExprValue[],
    depth: number,
  ): ExprValue => {
    if (depth > maxDepth) {
      throw new EvalAbort('depth_budget_exceeded', `Exceeded recursion depth ${maxDepth}`)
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
        current = applyClosure(stepFn, [current], depth + 1)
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
    return evaluate(closure.body, localEnv, depth + 1)
  }

  const evalBuiltin = (op: string, vals: readonly ExprValue[], depth: number): ExprValue => {
    if (op === 'call') {
      const fnVal = vals[0]
      if (fnVal === undefined || !isClosureValue(fnVal)) {
        throw new EvalAbort('type_error', 'First argument to call must be a closure')
      }
      return applyClosure(fnVal, vals.slice(1), depth + 1)
    }

    const custom = customOps[op]
    if (custom !== undefined) {
      const res = custom(vals)
      primitiveOps += 1
      primitiveCost += res.primitiveCost ?? costFn(`apply:${op}`)
      return res.value
    }

    primitiveOps += 1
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
        return expectNumber(vals[0], op) + expectNumber(vals[1], op)
      case 'sub':
        return expectNumber(vals[0], op) - expectNumber(vals[1], op)
      case 'mul':
        return expectNumber(vals[0], op) * expectNumber(vals[1], op)
      case 'div': {
        const a = expectNumber(vals[0], op)
        const b = expectNumber(vals[1], op)
        if (b === 0) {
          throw new EvalAbort('division_by_zero', 'Division by zero')
        }
        return a / b
      }
      case 'mod': {
        const a = expectNumber(vals[0], op)
        const b = expectNumber(vals[1], op)
        if (b === 0) {
          throw new EvalAbort('division_by_zero', 'Modulo by zero')
        }
        return ((a % b) + Math.abs(b)) % Math.abs(b)
      }
      case 'neg':
        return -expectNumber(vals[0], op)
      case 'eq':
        return vals[0] === vals[1]
      case 'lt':
        return expectNumber(vals[0], op) < expectNumber(vals[1], op)
      case 'lte':
        return expectNumber(vals[0], op) <= expectNumber(vals[1], op)
      case 'gt':
        return expectNumber(vals[0], op) > expectNumber(vals[1], op)
      case 'gte':
        return expectNumber(vals[0], op) >= expectNumber(vals[1], op)
      case 'and':
        return expectBoolean(vals[0], op) && expectBoolean(vals[1], op)
      case 'or':
        return expectBoolean(vals[0], op) || expectBoolean(vals[1], op)
      case 'not':
        return !expectBoolean(vals[0], op)
      case 'concat':
        return expectString(vals[0], op) + expectString(vals[1], op)
      case 'len':
        return expectString(vals[0], op).length
      default:
        throw new EvalAbort('unknown_operator', `Unknown operator '${op}'`)
    }
  }

  const evaluate = (
    node: Expr,
    scope: Readonly<Record<string, ExprValue>>,
    depth: number,
  ): ExprValue => {
    tick()
    if (depth > maxDepth) {
      throw new EvalAbort('depth_budget_exceeded', `Exceeded recursion depth ${maxDepth}`)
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
        const argVals = node.args.map(a => evaluate(a, scope, depth + 1))
        return evalBuiltin(node.op, argVals, depth)
      }
      case 'compose': {
        const closures: ClosureValue[] = []
        for (const step of node.steps) {
          const val = evaluate(step, scope, depth + 1)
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
        const condVal = evaluate(node.condition, scope, depth + 1)
        if (typeof condVal !== 'boolean') {
          throw new EvalAbort('type_error', 'Conditional condition must be boolean')
        }
        return condVal
          ? evaluate(node.thenBranch, scope, depth + 1)
          : evaluate(node.elseBranch, scope, depth + 1)
      }
      case 'loop': {
        const rawCount = evaluate(node.count, scope, depth + 1)
        if (typeof rawCount !== 'number' || !Number.isInteger(rawCount) || rawCount < 0) {
          throw new EvalAbort('type_error', 'Loop count must be a non-negative integer')
        }
        let acc = evaluate(node.init, scope, depth + 1)
        for (let i = 0; i < rawCount; i += 1) {
          tick()
          const iterScope: Record<string, ExprValue> = {
            ...scope,
            [node.accVar]: acc,
            [node.indexVar]: i,
          }
          acc = evaluate(node.body, iterScope, depth + 1)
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
        const val = evaluate(node.expr, scope, depth + 1)
        const predScope: Record<string, ExprValue> = {
          ...scope,
          [node.boundVar]: val,
        }
        const ok = evaluate(node.predicate, predScope, depth + 1)
        verificationChecks += 1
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
    const value = evaluate(expr, env, 0)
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
// 2. E-Graph Equality Saturation (Union-Find, Hash-Cons, Ematch, Congruence, Extract)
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
  readonly maxIterations?: number
  readonly maxNodes?: number
  readonly maxClasses?: number
  readonly skipRebuildForNegativeControl?: boolean
}

export interface SaturationReport {
  readonly iterations: number
  readonly saturated: boolean
  readonly stopReason: 'saturated' | 'max_iterations' | 'max_nodes' | 'max_classes'
  readonly totalClasses: number
  readonly totalNodes: number
  readonly rewritesApplied: number
  readonly congruenceMerges: number
}

export interface ExtractionResult {
  readonly eclass: EClassId
  readonly expr: Expr
  readonly cost: number
}

interface EClassData {
  readonly nodes: Map<string, ENode>
  readonly parents: Map<string, { readonly node: ENode; readonly eclass: EClassId }>
}

function encodeConstOp(value: PrimitiveValue): string {
  if (typeof value === 'number') {
    return `const:num:${value}`
  }
  if (typeof value === 'boolean') {
    return `const:bool:${value ? 'true' : 'false'}`
  }
  return `const:str:${value}`
}

function decodeConstOp(op: string): PrimitiveValue | null {
  if (op.startsWith('const:num:')) {
    const parsed = Number(op.slice('const:num:'.length))
    return Number.isFinite(parsed) ? parsed : null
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

export class EGraph {
  private readonly ufParent: number[] = []
  private readonly classes = new Map<EClassId, EClassData>()
  private readonly hashcons = new Map<string, EClassId>()
  private readonly worklist: EClassId[] = []
  private congruenceMergesCount = 0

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

  classCount(): number {
    return this.classes.size
  }

  nodeCount(): number {
    let total = 0
    for (const data of this.classes.values()) {
      total += data.nodes.size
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

  numericConstantOf(id: EClassId): number | null {
    for (const node of this.nodesOf(id)) {
      if (node.children.length === 0 && node.op.startsWith('const:num:')) {
        const val = decodeConstOp(node.op)
        if (typeof val === 'number') {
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
    // Always keep smaller canonical ID as leader for deterministic ordering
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

  rebuild(): number {
    let mergesBefore = this.congruenceMergesCount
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

    // Re-canonicalize every remaining e-class's node map & hashcons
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

    // Phase 1: remove stale hashcons entries and re-insert canonicalized parent nodes
    for (const entry of oldParents) {
      const oldKey = enodeKey(entry.node.op, entry.node.children)
      this.hashcons.delete(oldKey)
      const canonChildren = entry.node.children.map(ch => this.find(ch))
      const newKey = enodeKey(entry.node.op, canonChildren)
      const canonClass = this.find(entry.eclass)
      const existing = this.hashcons.get(newKey)
      if (existing !== undefined && this.find(existing) !== canonClass) {
        this.congruenceMergesCount += 1
        const merged = this.union(existing, canonClass)
        this.hashcons.set(newKey, merged)
      } else {
        this.hashcons.set(newKey, canonClass)
      }
    }

    // Phase 2: deduplicate parent list for congruence checks across same-signature parents
    const newParents = new Map<string, { readonly node: ENode; readonly eclass: EClassId }>()
    const seenByNodeKey = new Map<string, EClassId>()
    for (const entry of oldParents) {
      const canonChildren = entry.node.children.map(ch => this.find(ch))
      const canonNode: ENode = { op: entry.node.op, children: canonChildren }
      const nodeKey = enodeKey(canonNode.op, canonChildren)
      const canonClass = this.find(entry.eclass)
      const prevClass = seenByNodeKey.get(nodeKey)
      if (prevClass !== undefined && this.find(prevClass) !== canonClass) {
        this.congruenceMergesCount += 1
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

  ematch(pattern: Pattern): readonly EMatch[] {
    const results: EMatch[] = []
    for (const cid of this.classIds()) {
      const substs = this.matchInClass(pattern, cid, {})
      for (const subst of substs) {
        results.push({ eclass: cid, subst })
      }
    }
    return results
  }

  private matchInClass(
    pattern: Pattern,
    eclass: EClassId,
    subst: Readonly<Record<string, EClassId>>,
  ): Record<string, EClassId>[] {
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
          const matched = this.matchInClass(pChild, nChild, s)
          for (const m of matched) {
            nextPartials.push(m)
          }
        }
        partials = nextPartials
        if (partials.length === 0) {
          break
        }
      }
      for (const p of partials) {
        out.push(p)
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
    const maxIterations = options.maxIterations ?? 16
    const maxNodes = options.maxNodes ?? 2_000
    const maxClasses = options.maxClasses ?? 1_000
    const skipRebuild = options.skipRebuildForNegativeControl ?? false

    let iterations = 0
    let rewritesApplied = 0
    let congruenceMerges = 0
    let stopReason: SaturationReport['stopReason'] = 'max_iterations'

    for (let iter = 0; iter < maxIterations; iter += 1) {
      iterations += 1
      const nodesBefore = this.nodeCount()
      const classesBefore = this.classCount()

      // Read phase: deterministically collect all rule matches before mutating
      const pending: Array<{
        readonly rule: RewriteRule
        readonly eclass: EClassId
        readonly subst: Readonly<Record<string, EClassId>>
      }> = []

      for (const rule of rules) {
        const matches = this.ematch(rule.lhs)
        for (const m of matches) {
          if (rule.condition !== undefined && !rule.condition(m.subst, this)) {
            continue
          }
          pending.push({ rule, eclass: m.eclass, subst: m.subst })
        }
      }

      // Write phase: apply collected rewrites under resource caps
      let mergedAny = false
      for (const item of pending) {
        if (this.nodeCount() >= maxNodes) {
          stopReason = 'max_nodes'
          break
        }
        if (this.classCount() >= maxClasses) {
          stopReason = 'max_classes'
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
          rewritesApplied += 1
          mergedAny = true
        }
      }

      if (!skipRebuild) {
        congruenceMerges += this.rebuild()
      }

      if (this.nodeCount() >= maxNodes) {
        stopReason = 'max_nodes'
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

  extractBest(
    rootId: EClassId,
    opCost: (op: string) => number = defaultNodeCost,
  ): ExtractionResult {
    const canonRoot = this.find(rootId)
    const bestCost = new Map<EClassId, number>()
    const bestNode = new Map<EClassId, ENode>()
    const bestTie = new Map<EClassId, string>()

    const ids = this.classIds()
    for (const id of ids) {
      bestCost.set(id, Number.POSITIVE_INFINITY)
    }

    // Bottom-up fixed-point DP (naturally avoids cycles in e-graphs)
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
            const chCost = bestCost.get(this.find(ch)) ?? Number.POSITIVE_INFINITY
            if (!Number.isFinite(chCost)) {
              feasible = false
              break
            }
            total += chCost
          }
          if (!feasible) {
            continue
          }
          const curBest = bestCost.get(cid) ?? Number.POSITIVE_INFINITY
          const tie = enodeKey(
            node.op,
            node.children.map(c => this.find(c)),
          )
          const curTie = bestTie.get(cid) ?? ''
          if (total < curBest || (total === curBest && (curTie === '' || tie < curTie))) {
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

    const expr = buildExpr(canonRoot)
    const cost = bestCost.get(canonRoot) ?? exprStaticCost(expr, opCost)
    return { eclass: canonRoot, expr, cost }
  }
}

export const STANDARD_ARITHMETIC_RULES: readonly RewriteRule[] = [
  {
    name: 'mul_two_right_to_add',
    lhs: pApply('mul', [pVar('x'), pConst(2)]),
    rhs: pApply('add', [pVar('x'), pVar('x')]),
  },
  {
    name: 'mul_two_left_to_add',
    lhs: pApply('mul', [pConst(2), pVar('x')]),
    rhs: pApply('add', [pVar('x'), pVar('x')]),
  },
  {
    name: 'mul_zero_right',
    lhs: pApply('mul', [pVar('x'), pConst(0)]),
    rhs: pConst(0),
  },
  {
    name: 'mul_zero_left',
    lhs: pApply('mul', [pConst(0), pVar('x')]),
    rhs: pConst(0),
  },
  {
    name: 'mul_one_right',
    lhs: pApply('mul', [pVar('x'), pConst(1)]),
    rhs: pVar('x'),
  },
  {
    name: 'mul_one_left',
    lhs: pApply('mul', [pConst(1), pVar('x')]),
    rhs: pVar('x'),
  },
  {
    name: 'add_zero_right',
    lhs: pApply('add', [pVar('x'), pConst(0)]),
    rhs: pVar('x'),
  },
  {
    name: 'add_zero_left',
    lhs: pApply('add', [pConst(0), pVar('x')]),
    rhs: pVar('x'),
  },
  {
    name: 'sub_zero_right',
    lhs: pApply('sub', [pVar('x'), pConst(0)]),
    rhs: pVar('x'),
  },
  {
    name: 'sub_self_zero',
    lhs: pApply('sub', [pVar('x'), pVar('x')]),
    rhs: pConst(0),
  },
  {
    name: 'div_one_right',
    lhs: pApply('div', [pVar('x'), pConst(1)]),
    rhs: pVar('x'),
  },
  {
    name: 'div_mul_cancel_right',
    lhs: pApply('div', [pApply('mul', [pVar('x'), pVar('y')]), pVar('y')]),
    rhs: pVar('x'),
    condition: (subst, eg) => {
      const yId = subst.y
      if (yId === undefined) {
        return false
      }
      const c = eg.numericConstantOf(yId)
      return c !== null && c !== 0
    },
  },
  {
    name: 'div_add_self_two',
    lhs: pApply('div', [pApply('add', [pVar('x'), pVar('x')]), pConst(2)]),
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
      const va = eg.numericConstantOf(aId)
      const vb = eg.numericConstantOf(bId)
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
      const va = eg.numericConstantOf(aId)
      const vb = eg.numericConstantOf(bId)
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
      const va = eg.numericConstantOf(aId)
      const vb = eg.numericConstantOf(bId)
      if (va === null || vb === null) {
        return null
      }
      return eg.addExpr(exprConst(va * vb))
    },
  },
]

export function optimizeExprWithEGraph(
  expr: Expr,
  rules: readonly RewriteRule[] = STANDARD_ARITHMETIC_RULES,
  options: SaturationOptions & { readonly opCost?: (op: string) => number } = {},
): {
  readonly originalCost: number
  readonly optimizedExpr: Expr
  readonly optimizedCost: number
  readonly costReduction: number
  readonly saturation: SaturationReport
} {
  const costFn = options.opCost ?? defaultNodeCost
  const originalCost = exprStaticCost(expr, costFn)
  const eg = new EGraph()
  const root = eg.addExpr(expr)
  const saturation = eg.saturate(rules, options)
  const extracted = eg.extractBest(root, costFn)
  return {
    originalCost,
    optimizedExpr: extracted.expr,
    optimizedCost: extracted.cost,
    costReduction: originalCost - extracted.cost,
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
  readonly sharedNodes: number
}

export function antiUnify(left: Expr, right: Expr): AntiUnificationResult {
  const pairToHole = new Map<string, string>()
  const holes: string[] = []
  const leftSubst: Record<string, Expr> = {}
  const rightSubst: Record<string, Expr> = {}
  let sharedNodes = 0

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
        sharedNodes += 1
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
        sharedNodes += 1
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
        sharedNodes += 1
        return exprCond(
          walk(a.condition, b.condition),
          walk(a.thenBranch, b.thenBranch),
          walk(a.elseBranch, b.elseBranch),
        )
      }
      case 'loop': {
        if (
          b.kind !== 'loop' ||
          a.accVar !== b.accVar ||
          a.indexVar !== b.indexVar
        ) {
          return makeHole(a, b)
        }
        sharedNodes += 1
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
        sharedNodes += 1
        return exprLambda(a.params, walk(a.body, b.body))
      }
      case 'verify': {
        if (b.kind !== 'verify' || a.boundVar !== b.boundVar) {
          return makeHole(a, b)
        }
        sharedNodes += 1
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

// ---------------------------------------------------------------------------
// 4. DreamCoder-Style Wake-Sleep Library Compression with 3-Shortcut Accounting
// ---------------------------------------------------------------------------

export interface VerifiedTrace {
  readonly id: string
  readonly actions: readonly string[]
  readonly expr?: Expr
  readonly actionCosts?: Readonly<Record<string, number>>
}

export interface LearnedMacro {
  readonly name: string
  readonly body: readonly string[]
  readonly primitiveExpansion: readonly string[]
  readonly occurrences: number
  readonly dlGainBits: number
}

export interface ParameterizedAbstraction {
  readonly name: string
  readonly sourceTraceIds: readonly [string, string]
  readonly lambdaExpr: Expr
  readonly optimizedLambdaExpr: Expr
  readonly sharedNodes: number
  readonly holes: readonly string[]
  readonly executionCostBefore: number
  readonly executionCostAfter: number
}

export interface LibraryCompressionOptions {
  readonly lambdaSearch?: number
  readonly lambdaExec?: number
  readonly maxMacros?: number
  readonly minSubsequenceLength?: number
  readonly maxSubsequenceLength?: number
  readonly minOccurrences?: number
  readonly branchingFactor?: number
  readonly headerBitsPerMacro?: number
  readonly searchCostEvaluator?: (
    macros: readonly LearnedMacro[],
    rewrittenTraces: readonly (readonly string[])[],
  ) => number
  readonly egraphRules?: readonly RewriteRule[]
  readonly opCost?: (op: string) => number
}

export interface ShortcutBreakdown {
  readonly representationShortcutRatio: number
  readonly searchShortcutRatio: number
  readonly executionShortcutRatio: number
  readonly pureMacroHonestExecutionPreserved: boolean
}

export interface LibraryCompressionReport {
  readonly baseVocabularySize: number
  readonly learnedMacros: readonly LearnedMacro[]
  readonly parameterizedAbstractions: readonly ParameterizedAbstraction[]
  readonly rewrittenTraces: readonly {
    readonly id: string
    readonly originalActions: readonly string[]
    readonly compressedActions: readonly string[]
    readonly originalExpr?: Expr
    readonly optimizedExpr?: Expr
  }[]
  readonly dlLibraryBefore: number
  readonly dlLibraryAfter: number
  readonly dlProgramsBefore: number
  readonly dlProgramsAfter: number
  readonly dlTotalBefore: number
  readonly dlTotalAfter: number
  readonly searchCostBefore: number
  readonly searchCostAfter: number
  readonly primitiveExecCostBefore: number
  readonly primitiveExecCostAfter: number
  readonly objectiveBefore: number
  readonly objectiveAfter: number
  readonly shortcuts: ShortcutBreakdown
}

function log2Safe(n: number): number {
  return Math.log2(Math.max(2, n))
}

function rewriteSequenceWithMacros(
  seq: readonly string[],
  macros: readonly LearnedMacro[],
): string[] {
  // Longest-body-first deterministic greedy replacement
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

function expandMacrosToPrimitives(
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
): number {
  const m = sub.length
  let total = 0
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
        total += 1
        i += m
      } else {
        i += 1
      }
    }
  }
  return total
}

function defaultSearchCost(
  rewrittenTraces: readonly (readonly string[])[],
  branchingFactor: number,
  macroCount: number,
): number {
  // Models effective depth reduction balanced against branching-factor overhead of added macros
  const effBranch = Math.max(1.5, branchingFactor + 0.25 * macroCount)
  let total = 0
  for (const seq of rewrittenTraces) {
    // Bounded smooth proxy proportional to b_eff^(depth / 2) for bidirectional / hierarchical search
    const exponent = Math.min(12, seq.length * 0.5)
    total += Math.pow(effBranch, exponent)
  }
  return total
}

export function compressOperatorLibrary(
  traces: readonly VerifiedTrace[],
  options: LibraryCompressionOptions = {},
): LibraryCompressionReport {
  const lambdaSearch = options.lambdaSearch ?? 0.5
  const lambdaExec = options.lambdaExec ?? 1.0
  const maxMacros = options.maxMacros ?? 8
  const minLen = options.minSubsequenceLength ?? 2
  const maxLen = options.maxSubsequenceLength ?? 6
  const minOccurrences = options.minOccurrences ?? 2
  const branchingFactor = options.branchingFactor ?? 4
  const headerBitsPerMacro = options.headerBitsPerMacro ?? 2
  const costFn = options.opCost ?? defaultNodeCost
  const egraphRules = options.egraphRules ?? []

  // Collect base action vocabulary
  const baseVocab = new Set<string>()
  for (const tr of traces) {
    for (const a of tr.actions) {
      baseVocab.add(a)
    }
  }
  const baseVocabSize = Math.max(2, baseVocab.size)

  const computeLibraryDL = (macros: readonly LearnedMacro[]): number => {
    let bits = baseVocabSize * 2
    let vocabCursor = baseVocabSize
    for (const m of macros) {
      bits += headerBitsPerMacro + m.body.length * log2Safe(vocabCursor)
      vocabCursor += 1
    }
    return bits
  }

  const computeProgramsDL = (
    seqs: readonly (readonly string[])[],
    vocabSize: number,
  ): number => {
    const bitsPerTok = log2Safe(vocabSize)
    let total = 0
    for (const s of seqs) {
      total += 1 + s.length * bitsPerTok
    }
    return total
  }

  // Exact primitive execution cost of action traces (NEVER reduced by mere macro renaming!)
  const computeActionPrimitiveCost = (
    traceList: readonly VerifiedTrace[],
    rewritten: readonly (readonly string[])[],
    macroTable: ReadonlyMap<string, readonly string[]>,
  ): number => {
    let total = 0
    for (let i = 0; i < traceList.length; i += 1) {
      const tr = traceList[i]
      const seq = rewritten[i]
      if (tr === undefined || seq === undefined) {
        continue
      }
      const primitives = expandMacrosToPrimitives(seq, macroTable)
      for (const act of primitives) {
        total += tr.actionCosts?.[act] ?? 1
      }
    }
    return total
  }

  // Optional Expr-level e-graph optimization (the ONLY legitimate source of execution shortcut > 1.0!)
  let exprExecBefore = 0
  let exprExecAfter = 0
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
  const dlLibraryBefore = computeLibraryDL([])
  const dlProgramsBefore = computeProgramsDL(initialSeqs, baseVocabSize)
  const dlTotalBefore = dlLibraryBefore + dlProgramsBefore
  const searchCostBefore = options.searchCostEvaluator
    ? options.searchCostEvaluator([], initialSeqs)
    : defaultSearchCost(initialSeqs, branchingFactor, 0)
  const actionExecBefore = computeActionPrimitiveCost(traces, initialSeqs, emptyMacroTable)
  const primitiveExecCostBefore = actionExecBefore + exprExecBefore
  const objectiveBefore =
    dlTotalBefore + lambdaSearch * searchCostBefore + lambdaExec * primitiveExecCostBefore

  // Wake-Sleep iterative macro discovery minimizing extended MDL J(L)
  const learnedMacros: LearnedMacro[] = []
  const macroTable = new Map<string, readonly string[]>()
  let currentSeqs: string[][] = initialSeqs.map(s => [...s])
  let currentDlTotal = dlTotalBefore
  let currentObjective =
    dlTotalBefore +
    lambdaSearch * searchCostBefore +
    lambdaExec * (actionExecBefore + exprExecAfter)

  for (let round = 0; round < maxMacros; round += 1) {
    // Enumerate candidate recurring contiguous subsequences across current rewritten traces
    const candidateBodies = new Map<string, readonly string[]>()
    for (const seq of currentSeqs) {
      const upper = Math.min(maxLen, seq.length)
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
      readonly nextDlTotal: number
      readonly nextObjective: number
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
      const draftMacro: LearnedMacro = {
        name: macroName,
        body,
        primitiveExpansion,
        occurrences: occ,
        dlGainBits: 0,
      }
      const trialMacros = [...learnedMacros, draftMacro]
      const trialSeqs = currentSeqs.map(seq => rewriteSequenceWithMacros(seq, [draftMacro]))
      const trialVocab = baseVocabSize + trialMacros.length
      const trialDlLib = computeLibraryDL(trialMacros)
      const trialDlProg = computeProgramsDL(trialSeqs, trialVocab)
      const trialDlTotal = trialDlLib + trialDlProg

      const trialSearch = options.searchCostEvaluator
        ? options.searchCostEvaluator(trialMacros, trialSeqs)
        : defaultSearchCost(trialSeqs, branchingFactor, trialMacros.length)

      const trialTable = new Map(macroTable)
      trialTable.set(macroName, body)
      const trialActionExec = computeActionPrimitiveCost(traces, trialSeqs, trialTable)
      const trialObjective =
        trialDlTotal + lambdaSearch * trialSearch + lambdaExec * (trialActionExec + exprExecAfter)

      // Accept ONLY when BOTH pure MDL (DL(L) + sum DL(p_i | L)) AND extended J(L) strictly improve!
      const dlGain = currentDlTotal - trialDlTotal
      if (dlGain > 1e-9 && trialObjective < currentObjective - 1e-9) {
        if (
          bestCandidate === null ||
          trialObjective < bestCandidate.nextObjective - 1e-9 ||
          (Math.abs(trialObjective - bestCandidate.nextObjective) <= 1e-9 &&
            dlGain > bestCandidate.macro.dlGainBits)
        ) {
          bestCandidate = {
            macro: { ...draftMacro, dlGainBits: dlGain },
            nextSeqs: trialSeqs,
            nextDlTotal: trialDlTotal,
            nextObjective: trialObjective,
          }
        }
      }
    }

    if (bestCandidate === null) {
      break
    }
    learnedMacros.push(bestCandidate.macro)
    macroTable.set(bestCandidate.macro.name, bestCandidate.macro.body)
    currentSeqs = bestCandidate.nextSeqs
    currentDlTotal = bestCandidate.nextDlTotal
    currentObjective = bestCandidate.nextObjective
  }

  // Structural anti-unification over expr-backed traces
  const exprTraces = traces.filter((t): t is VerifiedTrace & { readonly expr: Expr } => t.expr !== undefined)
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
      if (au.sharedNodes < 2 || au.holes.length === 0) {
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

  const finalVocab = baseVocabSize + learnedMacros.length
  const dlLibraryAfter = computeLibraryDL(learnedMacros)
  const dlProgramsAfter = computeProgramsDL(currentSeqs, finalVocab)
  const dlTotalAfter = dlLibraryAfter + dlProgramsAfter
  const searchCostAfter = options.searchCostEvaluator
    ? options.searchCostEvaluator(learnedMacros, currentSeqs)
    : defaultSearchCost(currentSeqs, branchingFactor, learnedMacros.length)
  const actionExecAfter = computeActionPrimitiveCost(traces, currentSeqs, macroTable)
  const primitiveExecCostAfter = actionExecAfter + exprExecAfter
  const objectiveAfter =
    dlTotalAfter + lambdaSearch * searchCostAfter + lambdaExec * primitiveExecCostAfter

  const representationShortcutRatio =
    dlProgramsAfter > 0 ? dlProgramsBefore / dlProgramsAfter : 1.0
  const searchShortcutRatio =
    searchCostAfter > 0 ? searchCostBefore / searchCostAfter : 1.0
  const executionShortcutRatio =
    primitiveExecCostAfter > 0 ? primitiveExecCostBefore / primitiveExecCostAfter : 1.0

  const pureMacroHonestExecutionPreserved =
    egraphRules.length === 0
      ? Math.abs(executionShortcutRatio - 1.0) < 1e-12
      : primitiveExecCostAfter <= primitiveExecCostBefore

  const rewrittenTraces = traces.map((tr, idx) => ({
    id: tr.id,
    originalActions: tr.actions,
    compressedActions: currentSeqs[idx] ?? [...tr.actions],
    originalExpr: tr.expr,
    optimizedExpr: optimizedExprByTrace.get(tr.id),
  }))

  return {
    baseVocabularySize: baseVocabSize,
    learnedMacros,
    parameterizedAbstractions,
    rewrittenTraces,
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
