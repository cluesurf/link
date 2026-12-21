/**
 * Branching, Fuel-Bounded Loop, and Parameterized Skill Engine (Link Theory)
 *
 * Pure-discrete, 100% deterministic rich skill language extending Link Theory's
 * straight-line compositional specialists with:
 * - Parameterized argument slots (`param(slot)`) and library macro calls (`call(skillIndex)`),
 * - Observation-conditioned branching (`if_obs(expectedObservation, thenBranch, elseBranch)`),
 * - Fuel-bounded total loops (`while_fuel(guardObservation, maxIterations, body)`),
 * - Exact Kraft-McMillan prefix-free bit accounting matching Lean Theorem 27
 *   (`code/proof/Link/BranchingParameterizedSkills.lean`) bit-for-bit,
 * - Total, stack-safe, fail-closed live execution over any `UniversalDiscreteProblem`,
 * - Automatic structural anti-unification from verified action traces (`antiUnifyTracesToParameterizedSkill`)
 *   and automatic branch synthesis from observed divergent traces (`synthesizeBranchingGateSkill`).
 *
 * Exact Kraft-McMillan Tag Scheme (Kraft sum = 1/4 + 1/4 + 4/8 = 1):
 * - `atom`: 2 + actionBits
 * - `seq(l, r)`: 2 + bits(l) + bits(r)
 * - `param(slot)`: 3 + eliasGammaBits(slot)
 * - `call(skillIndex)`: 3 + eliasGammaBits(skillIndex)
 * - `if_obs(obs, t, e)`: 3 + observationBits + bits(t) + bits(e)
 * - `while_fuel(obs, fuel, body)`: 3 + observationBits + eliasGammaBits(fuel) + bits(body)
 * - `libraryBits(lib)`: |lib| + 1 + sum(bits(e)) (1-bit continuation per entry + 1-bit stop bit)
 * - `invocationBits(idx, argCount)`: 3 + eliasGammaBits(idx) + eliasGammaBits(argCount) + argCount * actionBits
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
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
 * 1. Rich Branching & Parameterized Skill AST
 * ========================================================================== */

export type BranchSkillExpr<O, A> =
  | { readonly kind: 'atom'; readonly action: A }
  | {
      readonly kind: 'seq'
      readonly left: BranchSkillExpr<O, A>
      readonly right: BranchSkillExpr<O, A>
    }
  | { readonly kind: 'param'; readonly slot: number }
  | { readonly kind: 'call'; readonly skillIndex: number }
  | {
      readonly kind: 'if_obs'
      readonly expectedObservation: O
      readonly thenBranch: BranchSkillExpr<O, A>
      readonly elseBranch: BranchSkillExpr<O, A>
    }
  | {
      readonly kind: 'while_fuel'
      readonly guardObservation: O
      readonly maxIterations: bigint
      readonly body: BranchSkillExpr<O, A>
    }

export interface ParameterizedInvocationSpec {
  readonly skillIndex: number
  readonly argCount: number
}

export interface ParameterizedFamilyMdlReport {
  readonly taskCount: bigint
  readonly libraryBits: bigint
  readonly invocationsBits: bigint
  readonly totalTwoPartMdlBits: bigint
  readonly flatFamilyBits: bigint
  readonly twoPartBitsSaved: bigint
  readonly twoPartCompressedStrictly: boolean
}

export interface BranchSkillExecutionContext<S, O, A> {
  readonly problem: UniversalDiscreteProblem<S, A>
  readonly observe: (state: S) => O
  readonly observationsEqual?: (left: O, right: O) => boolean
  readonly isActionSafe?: (state: S, action: A) => boolean
  readonly library: readonly BranchSkillExpr<NoInfer<O>, NoInfer<A>>[]
  readonly args: readonly NoInfer<A>[]
  readonly maxCallDepth: bigint
  readonly maxTotalSteps: bigint
  readonly maxControlSteps?: bigint
}

export type BranchSkillExecutionStatus =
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

export interface BranchSkillExecutionResult<S, A> {
  readonly status: BranchSkillExecutionStatus
  readonly reachedGoal: boolean
  readonly finalState: S
  readonly actionsExecuted: readonly A[]
  readonly totalCost: bigint
  readonly whileIterationsExecuted: bigint
  readonly controlStepsExecuted: bigint
}

export interface AntiUnificationResult<O, A> {
  readonly template: BranchSkillExpr<O, A>
  readonly parameterCount: number
  readonly extractedArgsPerTrace: readonly (readonly A[])[]
  readonly roundTripVerified: boolean
}

export interface ObservedBranchTrace<O, A> {
  readonly observation: O
  readonly subplan: readonly A[]
}

export interface BranchSynthesisResult<O, A> {
  readonly skill: BranchSkillExpr<O, A>
  readonly distinctObservationCount: number
  readonly branchDepth: number
}

/* ============================================================================
 * 2. Internal Validation & Canonical Structural Equality Helpers
 * ========================================================================== */

function assertPositiveBigInt(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

function assertNonNegativeBigInt(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

const MAX_AST_VISIT_NODES = 100000

function isNonNegativeSafeInteger(value: number): boolean {
  return Number.isSafeInteger(value) && value >= 0 && !Object.is(value, -0)
}

function assertNonNegativeInteger(value: number, label: string): void {
  if (!isNonNegativeSafeInteger(value)) {
    throw new RangeError(`${label} must be a non-negative safe integer (got ${String(value)})`)
  }
}

function canonicalValueKeyInternal(
  value: unknown,
  activeAncestors: Set<object>,
  visitBudget: { count: number },
): string {
  visitBudget.count += 1
  if (visitBudget.count > MAX_AST_VISIT_NODES) {
    throw new RangeError(`canonicalValueKey exceeded maximum node budget (${MAX_AST_VISIT_NODES})`)
  }
  if (typeof value === 'bigint') {
    return `bigint:${value.toString()}`
  }
  if (value === null) {
    return 'null:null'
  }
  if (typeof value === 'undefined') {
    return 'undefined:undefined'
  }
  if (typeof value === 'boolean') {
    return `boolean:${value ? 'true' : 'false'}`
  }
  if (typeof value === 'number') {
    return `number:${Object.is(value, -0) ? '-0' : String(value)}`
  }
  if (typeof value === 'string') {
    return `string:${JSON.stringify(value)}`
  }
  if (typeof value === 'symbol' || typeof value === 'function') {
    throw new RangeError(`canonicalValueKey does not support ${typeof value} values`)
  }
  if (typeof value !== 'object') {
    throw new RangeError(`canonicalValueKey does not support ${typeof value} values`)
  }
  if (activeAncestors.has(value)) {
    throw new RangeError('canonicalValueKey does not support circular references')
  }
  if (Array.isArray(value)) {
    activeAncestors.add(value)
    try {
      const items: string[] = []
      for (let index = 0; index < value.length; index += 1) {
        items.push(canonicalValueKeyInternal(value[index], activeAncestors, visitBudget))
      }
      return `arr:${JSON.stringify(items)}`
    } finally {
      activeAncestors.delete(value)
    }
  }
  const proto: unknown = Object.getPrototypeOf(value)
  if (proto !== Object.prototype && proto !== null) {
    throw new RangeError(
      'canonicalValueKey only supports plain objects, arrays, and discrete primitives',
    )
  }
  activeAncestors.add(value)
  try {
    const record = value as Record<string, unknown>
    const keys = Object.keys(record).sort()
    const pairs: Array<readonly [string, string]> = []
    for (let index = 0; index < keys.length; index += 1) {
      const key = keys[index]!
      pairs.push([key, canonicalValueKeyInternal(record[key], activeAncestors, visitBudget)])
    }
    return `obj:${JSON.stringify(pairs)}`
  } finally {
    activeAncestors.delete(value)
  }
}

/**
 * Collision-free canonical structural key for discrete primitives, bigints, nested arrays,
 * and sorted-key plain objects (`Object.prototype` or `null` prototype).
 * Fails closed with `RangeError` on circular references, symbols, functions, and non-plain
 * object instances (`Set`, `Map`, `Uint8Array`, `Date`, `RegExp`, custom classes).
 */
export function canonicalValueKey(value: unknown): string {
  return canonicalValueKeyInternal(value, new Set<object>(), { count: 0 })
}

function actionKeyOf<A>(action: A, encodeAction?: (candidate: A) => string): string {
  return encodeAction !== undefined ? encodeAction(action) : canonicalValueKey(action)
}

/**
 * Deterministic structural equality over primitives, bigints, arrays, and plain objects.
 */
export function defaultValuesEqual<T>(left: T, right: T): boolean {
  if (Object.is(left, right)) {
    return true
  }
  if (
    left !== null &&
    right !== null &&
    typeof left === 'object' &&
    typeof right === 'object'
  ) {
    return canonicalValueKey(left) === canonicalValueKey(right)
  }
  return false
}

function isActionAdmissible<A>(
  action: A,
  admissibleActions: readonly A[],
  encodeAction?: (candidate: A) => string,
): boolean {
  if (encodeAction !== undefined) {
    const targetKey = encodeAction(action)
    for (let index = 0; index < admissibleActions.length; index += 1) {
      if (encodeAction(admissibleActions[index]!) === targetKey) {
        return true
      }
    }
    return false
  }
  for (let index = 0; index < admissibleActions.length; index += 1) {
    if (Object.is(action, admissibleActions[index]!)) {
      return true
    }
  }
  if (action !== null && typeof action === 'object') {
    const targetKey = canonicalValueKey(action)
    for (let index = 0; index < admissibleActions.length; index += 1) {
      const candidate = admissibleActions[index]!
      if (
        candidate !== null &&
        typeof candidate === 'object' &&
        canonicalValueKey(candidate) === targetKey
      ) {
        return true
      }
    }
  }
  return false
}

function actionSequencesEqual<A>(
  left: readonly A[],
  right: readonly A[],
  encodeAction?: (candidate: A) => string,
): boolean {
  if (left.length !== right.length) {
    return false
  }
  for (let index = 0; index < left.length; index += 1) {
    if (actionKeyOf(left[index]!, encodeAction) !== actionKeyOf(right[index]!, encodeAction)) {
      return false
    }
  }
  return true
}

/* ============================================================================
 * 3. Exact Kraft-McMillan Prefix-Free Bit Accounting (Lean Theorem 27 Parity)
 * ========================================================================== */

/**
 * Compute exact prefix-free bit length for a `BranchSkillExpr<O, A>` matching Lean Theorem 27:
 * - `atom`: `2n + actionBits`
 * - `seq(left, right)`: `2n + bits(left) + bits(right)`
 * - `param(slot)`: `3n + eliasGammaBits(BigInt(slot))`
 * - `call(skillIndex)`: `3n + eliasGammaBits(BigInt(skillIndex))`
 * - `if_obs(obs, thenBranch, elseBranch)`: `3n + observationBits + bits(thenBranch) + bits(elseBranch)`
 * - `while_fuel(obs, maxIterations, body)`: `3n + observationBits + eliasGammaBits(maxIterations) + bits(body)`
 */
export function computeBranchSkillBits<O, A>(
  expr: BranchSkillExpr<O, A>,
  actionBits: bigint,
  observationBits: bigint,
): bigint {
  assertPositiveBigInt(actionBits, 'actionBits')
  assertPositiveBigInt(observationBits, 'observationBits')

  let total = 0n
  let visitedNodes = 0
  const stack: BranchSkillExpr<O, A>[] = [expr]

  while (stack.length > 0) {
    const current = stack.pop()!
    visitedNodes += 1
    if (visitedNodes > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `computeBranchSkillBits exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    if (current === null || typeof current !== 'object') {
      throw new RangeError('computeBranchSkillBits encountered malformed non-object AST node')
    }
    switch (current.kind) {
      case 'atom':
        total += 2n + actionBits
        break
      case 'seq':
        total += 2n
        stack.push(current.right)
        stack.push(current.left)
        break
      case 'param':
        assertNonNegativeInteger(current.slot, 'param.slot')
        total += 3n + eliasGammaBits(BigInt(current.slot))
        break
      case 'call':
        assertNonNegativeInteger(current.skillIndex, 'call.skillIndex')
        total += 3n + eliasGammaBits(BigInt(current.skillIndex))
        break
      case 'if_obs':
        total += 3n + observationBits
        stack.push(current.elseBranch)
        stack.push(current.thenBranch)
        break
      case 'while_fuel':
        assertNonNegativeBigInt(current.maxIterations, 'while_fuel.maxIterations')
        total += 3n + observationBits + eliasGammaBits(current.maxIterations)
        stack.push(current.body)
        break
      default:
        throw new RangeError(
          `computeBranchSkillBits encountered unsupported AST kind: ${String((current as { readonly kind?: unknown }).kind)}`,
        )
    }
  }

  return total
}

/**
 * Exact Kraft-McMillan prefix-free bit length of storing a branching/parameterized skill library:
 * `BigInt(library.length) + 1n + sum(computeBranchSkillBits(entry, actionBits, observationBits))`
 * (1-bit continuation flag per entry plus 1-bit terminator -> Kraft sum <= 1).
 */
export function computeBranchLibraryBits<O, A>(
  library: readonly BranchSkillExpr<O, A>[],
  actionBits: bigint,
  observationBits: bigint,
): bigint {
  assertPositiveBigInt(actionBits, 'actionBits')
  assertPositiveBigInt(observationBits, 'observationBits')

  let total = BigInt(library.length) + 1n
  for (let index = 0; index < library.length; index += 1) {
    total += computeBranchSkillBits(library[index]!, actionBits, observationBits)
  }
  return total
}

/**
 * Exact Kraft-McMillan prefix-free bit length of invoking a parameterized library skill
 * with `argCount` action arguments:
 * `3n + eliasGammaBits(BigInt(skillIndex)) + eliasGammaBits(BigInt(argCount)) + BigInt(argCount) * actionBits`.
 */
export function computeBranchInvocationBits(
  skillIndex: number,
  argCount: number,
  actionBits: bigint,
): bigint {
  assertNonNegativeInteger(skillIndex, 'skillIndex')
  assertNonNegativeInteger(argCount, 'argCount')
  assertPositiveBigInt(actionBits, 'actionBits')

  return (
    3n +
    eliasGammaBits(BigInt(skillIndex)) +
    eliasGammaBits(BigInt(argCount)) +
    BigInt(argCount) * actionBits
  )
}

/**
 * Compute exact two-part Kraft-McMillan family MDL report comparing a shared parameterized
 * skill library + per-task invocations against encoding every task independently as a flat
 * `.atom`-tagged action sequence.
 */
export function computeParameterizedFamilyMdlReport<O, A>(
  library: readonly BranchSkillExpr<O, A>[],
  invocations: readonly ParameterizedInvocationSpec[],
  flatTaskActionCounts: readonly bigint[],
  actionBits: bigint,
  observationBits: bigint,
): ParameterizedFamilyMdlReport {
  assertPositiveBigInt(actionBits, 'actionBits')
  assertPositiveBigInt(observationBits, 'observationBits')

  if (invocations.length !== flatTaskActionCounts.length) {
    throw new RangeError(
      `invocations.length (${invocations.length}) must equal flatTaskActionCounts.length (${flatTaskActionCounts.length})`,
    )
  }

  const libraryBits = computeBranchLibraryBits(library, actionBits, observationBits)
  let invocationsBits = 0n
  let flatFamilyBits = 0n

  for (let index = 0; index < invocations.length; index += 1) {
    const invocation = invocations[index]!
    assertNonNegativeInteger(invocation.skillIndex, `invocations[${index}].skillIndex`)
    if (invocation.skillIndex >= library.length) {
      throw new RangeError(
        `invocations[${index}].skillIndex (${invocation.skillIndex}) out of bounds for library length ${library.length}`,
      )
    }
    invocationsBits += computeBranchInvocationBits(
      invocation.skillIndex,
      invocation.argCount,
      actionBits,
    )

    const actionCount = flatTaskActionCounts[index]!
    assertNonNegativeBigInt(actionCount, `flatTaskActionCounts[${index}]`)
    flatFamilyBits += computeFlatSequenceBits(actionCount, actionBits)
  }

  const totalTwoPartMdlBits = libraryBits + invocationsBits
  const twoPartBitsSaved = flatFamilyBits - totalTwoPartMdlBits

  return {
    taskCount: BigInt(invocations.length),
    libraryBits,
    invocationsBits,
    totalTwoPartMdlBits,
    flatFamilyBits,
    twoPartBitsSaved,
    twoPartCompressedStrictly: totalTwoPartMdlBits < flatFamilyBits,
  }
}

/* ============================================================================
 * 4. AST Utilities & Total Live Execution Engine
 * ========================================================================== */

/**
 * Build a right-nested `seq`-of-`atom` expression from a non-empty action sequence.
 */
export function buildFlatBranchSkillExpr<O, A>(actions: readonly A[]): BranchSkillExpr<O, A> {
  if (actions.length === 0) {
    throw new RangeError('actions must be non-empty')
  }
  let current: BranchSkillExpr<O, A> = { kind: 'atom', action: actions[actions.length - 1]! }
  for (let index = actions.length - 2; index >= 0; index -= 1) {
    current = {
      kind: 'seq',
      left: { kind: 'atom', action: actions[index]! },
      right: current,
    }
  }
  return current
}

type FormatFrame<O, A> =
  | { readonly kind: 'expr'; readonly expr: BranchSkillExpr<O, A> }
  | { readonly kind: 'literal'; readonly text: string }

/**
 * Format any `BranchSkillExpr<O, A>` iteratively into a compact, deterministic human-readable
 * string (heap-stack traversal, immune to JS call-stack overflow on deep ASTs).
 */
export function formatBranchSkillExpr<O, A>(
  expr: BranchSkillExpr<O, A>,
  formatAction?: (action: A) => string,
  formatObservation?: (observation: O) => string,
): string {
  const showAction = (action: A): string =>
    formatAction !== undefined ? formatAction(action) : String(action)
  const showObservation = (observation: O): string =>
    formatObservation !== undefined ? formatObservation(observation) : String(observation)

  const parts: string[] = []
  let visitedNodes = 0
  const stack: FormatFrame<O, A>[] = [{ kind: 'expr', expr }]

  while (stack.length > 0) {
    const frame = stack.pop()!
    if (frame.kind === 'literal') {
      parts.push(frame.text)
      continue
    }
    visitedNodes += 1
    if (visitedNodes > MAX_AST_VISIT_NODES) {
      throw new RangeError(
        `formatBranchSkillExpr exceeded maximum AST node budget (${MAX_AST_VISIT_NODES})`,
      )
    }
    const current = frame.expr
    if (current === null || typeof current !== 'object') {
      throw new RangeError('formatBranchSkillExpr encountered malformed non-object AST node')
    }
    switch (current.kind) {
      case 'atom':
        parts.push(`atom(${showAction(current.action)})`)
        break
      case 'seq':
        parts.push('seq(')
        stack.push({ kind: 'literal', text: ')' })
        stack.push({ kind: 'expr', expr: current.right })
        stack.push({ kind: 'literal', text: ', ' })
        stack.push({ kind: 'expr', expr: current.left })
        break
      case 'param':
        parts.push(`param(${current.slot})`)
        break
      case 'call':
        parts.push(`call(${current.skillIndex})`)
        break
      case 'if_obs':
        parts.push(`if_obs(${showObservation(current.expectedObservation)}, `)
        stack.push({ kind: 'literal', text: ')' })
        stack.push({ kind: 'expr', expr: current.elseBranch })
        stack.push({ kind: 'literal', text: ', ' })
        stack.push({ kind: 'expr', expr: current.thenBranch })
        break
      case 'while_fuel':
        parts.push(
          `while_fuel(${showObservation(current.guardObservation)}, ${current.maxIterations.toString()}, `,
        )
        stack.push({ kind: 'literal', text: ')' })
        stack.push({ kind: 'expr', expr: current.body })
        break
      default:
        throw new RangeError(
          `formatBranchSkillExpr encountered unsupported AST kind: ${String((current as { readonly kind?: unknown }).kind)}`,
        )
    }
  }

  return parts.join('')
}

/**
 * Expand a pure straight-line parameterized expression (`atom`, `seq`, `param` only) against `args`.
 * Returns `undefined` if any node is not straight-line, malformed, exceeds node budget, or any
 * `param.slot` is out of bounds.
 */
export function instantiateStraightLineSkill<O, A>(
  expr: BranchSkillExpr<O, A>,
  args: readonly A[],
): readonly A[] | undefined {
  const output: A[] = []
  let visitedNodes = 0
  const stack: BranchSkillExpr<O, A>[] = [expr]

  while (stack.length > 0) {
    const current = stack.pop()!
    visitedNodes += 1
    if (visitedNodes > MAX_AST_VISIT_NODES) {
      return undefined
    }
    if (current === null || typeof current !== 'object') {
      return undefined
    }
    switch (current.kind) {
      case 'atom':
        output.push(current.action)
        break
      case 'seq':
        stack.push(current.right)
        stack.push(current.left)
        break
      case 'param':
        if (!isNonNegativeSafeInteger(current.slot) || current.slot >= args.length) {
          return undefined
        }
        output.push(args[current.slot]!)
        break
      case 'call':
      case 'if_obs':
      case 'while_fuel':
      default:
        return undefined
    }
  }

  return output
}

type ExecutionFrame<O, A> =
  | {
      readonly kind: 'eval'
      readonly expr: BranchSkillExpr<O, A>
      readonly remainingCallDepth: bigint
    }
  | {
      readonly kind: 'while_loop'
      readonly guardObservation: O
      readonly remainingIterations: bigint
      readonly body: BranchSkillExpr<O, A>
      readonly remainingCallDepth: bigint
    }
  | {
      readonly kind: 'while_progress_check'
      readonly stepsBeforeBody: bigint
    }

/**
 * Execute a `BranchSkillExpr<O, A>` deterministically and totally from `problem.initialState`
 * using an explicit heap stack (immune to JS call-stack overflow).
 *
 * Enforces at every primitive and control-flow step:
 * - `isViable(state)` on initial and every transitioned state,
 * - action admissibility against `problem.actionsFor(state)` (matching `verifyPlanOnProblem`),
 * - legal deterministic transition `problem.step(state, action)` with non-negative `bigint` cost,
 * - `maxTotalSteps` primitive action cap,
 * - `maxControlSteps` total AST/loop control-flow dispatch cap (default `maxTotalSteps * 16n + 256n`),
 * - `maxCallDepth` library call depth cap,
 * - `while_fuel` iteration cap (`<= maxIterations`) AND strict forward-progress guard rejecting
 *   zero-primitive-step loop bodies immediately with `'non_progressing_loop'`.
 *
 * Fail-closed guarantee: `reachedGoal` is `true` ONLY when `status === 'ok'` and
 * `problem.isGoal(finalState)` holds.
 */
export function executeBranchSkill<S, O, A>(
  context: BranchSkillExecutionContext<S, O, A>,
  expr: BranchSkillExpr<NoInfer<O>, NoInfer<A>>,
): BranchSkillExecutionResult<S, A> {
  assertNonNegativeBigInt(context.maxCallDepth, 'context.maxCallDepth')
  assertNonNegativeBigInt(context.maxTotalSteps, 'context.maxTotalSteps')
  const maxControlSteps = context.maxControlSteps ?? context.maxTotalSteps * 16n + 256n
  assertNonNegativeBigInt(maxControlSteps, 'context.maxControlSteps')

  const { problem, observe, library, args } = context
  const observationsEqual = context.observationsEqual ?? defaultValuesEqual
  const isViable = problem.isViable ?? (() => true)

  let currentState = problem.initialState
  const actionsExecuted: A[] = []
  let totalCost = 0n
  let stepsExecuted = 0n
  let whileIterationsExecuted = 0n
  let controlStepsExecuted = 0n

  const failResult = (status: BranchSkillExecutionStatus): BranchSkillExecutionResult<S, A> => ({
    status,
    reachedGoal: false,
    finalState: currentState,
    actionsExecuted,
    totalCost,
    whileIterationsExecuted,
    controlStepsExecuted,
  })

  if (!isViable(currentState)) {
    return failResult('non_viable_state')
  }

  const stack: ExecutionFrame<O, A>[] = [
    {
      kind: 'eval',
      expr,
      remainingCallDepth: context.maxCallDepth,
    },
  ]

  const executePrimitiveAction = (action: A): BranchSkillExecutionStatus | undefined => {
    if (stepsExecuted >= context.maxTotalSteps) {
      return 'step_budget_exhausted'
    }
    if (context.isActionSafe !== undefined && !context.isActionSafe(currentState, action)) {
      return 'unsafe_action'
    }
    const admissibleActions = problem.actionsFor(currentState)
    if (!isActionAdmissible(action, admissibleActions, problem.encodeAction)) {
      return 'illegal_action'
    }
    const transition = problem.step(currentState, action)
    if (transition === undefined) {
      return 'illegal_action'
    }
    assertNonNegativeBigInt(transition.cost, 'transition.cost')

    stepsExecuted += 1n
    actionsExecuted.push(action)
    totalCost += transition.cost
    currentState = transition.nextState

    if (!isViable(currentState)) {
      return 'non_viable_state'
    }
    return undefined
  }

  while (stack.length > 0) {
    const frame = stack.pop()!

    if (frame.kind === 'while_progress_check') {
      if (stepsExecuted === frame.stepsBeforeBody) {
        return failResult('non_progressing_loop')
      }
      continue
    }

    if (controlStepsExecuted >= maxControlSteps) {
      return failResult('control_budget_exhausted')
    }
    controlStepsExecuted += 1n

    if (frame.kind === 'while_loop') {
      if (frame.remainingIterations === 0n) {
        continue
      }
      const currentObservation = observe(currentState)
      if (!observationsEqual(currentObservation, frame.guardObservation)) {
        continue
      }
      whileIterationsExecuted += 1n
      stack.push({
        kind: 'while_loop',
        guardObservation: frame.guardObservation,
        remainingIterations: frame.remainingIterations - 1n,
        body: frame.body,
        remainingCallDepth: frame.remainingCallDepth,
      })
      stack.push({
        kind: 'while_progress_check',
        stepsBeforeBody: stepsExecuted,
      })
      stack.push({
        kind: 'eval',
        expr: frame.body,
        remainingCallDepth: frame.remainingCallDepth,
      })
      continue
    }

    const node = frame.expr
    if (node === null || typeof node !== 'object') {
      return failResult('invalid_expr')
    }
    switch (node.kind) {
      case 'atom': {
        const failureStatus = executePrimitiveAction(node.action)
        if (failureStatus !== undefined) {
          return failResult(failureStatus)
        }
        break
      }
      case 'param': {
        if (!isNonNegativeSafeInteger(node.slot) || node.slot >= args.length) {
          return failResult('oob_param')
        }
        const failureStatus = executePrimitiveAction(args[node.slot]!)
        if (failureStatus !== undefined) {
          return failResult(failureStatus)
        }
        break
      }
      case 'seq': {
        stack.push({
          kind: 'eval',
          expr: node.right,
          remainingCallDepth: frame.remainingCallDepth,
        })
        stack.push({
          kind: 'eval',
          expr: node.left,
          remainingCallDepth: frame.remainingCallDepth,
        })
        break
      }
      case 'call': {
        if (!isNonNegativeSafeInteger(node.skillIndex) || node.skillIndex >= library.length) {
          return failResult('oob_call')
        }
        if (frame.remainingCallDepth === 0n) {
          return failResult('call_depth_exhausted')
        }
        stack.push({
          kind: 'eval',
          expr: library[node.skillIndex]!,
          remainingCallDepth: frame.remainingCallDepth - 1n,
        })
        break
      }
      case 'if_obs': {
        const currentObservation = observe(currentState)
        const selectedBranch = observationsEqual(currentObservation, node.expectedObservation)
          ? node.thenBranch
          : node.elseBranch
        stack.push({
          kind: 'eval',
          expr: selectedBranch,
          remainingCallDepth: frame.remainingCallDepth,
        })
        break
      }
      case 'while_fuel': {
        assertNonNegativeBigInt(node.maxIterations, 'while_fuel.maxIterations')
        stack.push({
          kind: 'while_loop',
          guardObservation: node.guardObservation,
          remainingIterations: node.maxIterations,
          body: node.body,
          remainingCallDepth: frame.remainingCallDepth,
        })
        break
      }
      default:
        return failResult('invalid_expr')
    }
  }

  return {
    status: 'ok',
    reachedGoal: problem.isGoal(currentState),
    finalState: currentState,
    actionsExecuted,
    totalCost,
    whileIterationsExecuted,
    controlStepsExecuted,
  }
}

/* ============================================================================
 * 5. Automatic Structural Anti-Unification & Branching Synthesis
 * ========================================================================== */

/**
 * Automatically anti-unify `2+` equal-length verified action traces into a minimal
 * parameterized `BranchSkillExpr<O, A>` template:
 * - Constant positions across all traces become `{ kind: 'atom', action }`.
 * - Varying positions become `{ kind: 'param', slot }`, automatically reusing the exact same
 *   `slot` whenever two positions co-vary identically across every input trace.
 * - Independently round-trip verifies that instantiating the extracted template with
 *   `extractedArgsPerTrace[i]` reproduces `traces[i]` bit-for-bit.
 */
export function antiUnifyTracesToParameterizedSkill<O, A>(
  traces: readonly (readonly A[])[],
  encodeAction?: (action: A) => string,
): AntiUnificationResult<O, A> {
  if (traces.length < 2) {
    throw new RangeError(
      `antiUnifyTracesToParameterizedSkill requires at least 2 traces (got ${traces.length})`,
    )
  }
  const traceLength = traces[0]!.length
  if (traceLength === 0) {
    throw new RangeError('antiUnifyTracesToParameterizedSkill requires non-empty traces')
  }
  for (let traceIndex = 1; traceIndex < traces.length; traceIndex += 1) {
    if (traces[traceIndex]!.length !== traceLength) {
      throw new RangeError(
        `all traces must have equal length (trace 0 has ${traceLength}, trace ${traceIndex} has ${traces[traceIndex]!.length})`,
      )
    }
  }

  const leaves: BranchSkillExpr<O, A>[] = []
  const slotByColumnSignature = new Map<string, number>()
  const slotColumns: Array<readonly A[]> = []

  for (let position = 0; position < traceLength; position += 1) {
    const columnKeys: string[] = []
    let allIdentical = true
    const firstKey = actionKeyOf(traces[0]![position]!, encodeAction)
    columnKeys.push(firstKey)

    for (let traceIndex = 1; traceIndex < traces.length; traceIndex += 1) {
      const key = actionKeyOf(traces[traceIndex]![position]!, encodeAction)
      columnKeys.push(key)
      if (key !== firstKey) {
        allIdentical = false
      }
    }

    if (allIdentical) {
      leaves.push({ kind: 'atom', action: traces[0]![position]! })
    } else {
      const signature = JSON.stringify(columnKeys)
      const existingSlot = slotByColumnSignature.get(signature)
      if (existingSlot !== undefined) {
        leaves.push({ kind: 'param', slot: existingSlot })
      } else {
        const newSlot = slotColumns.length
        slotByColumnSignature.set(signature, newSlot)
        const columnValues: A[] = []
        for (let traceIndex = 0; traceIndex < traces.length; traceIndex += 1) {
          columnValues.push(traces[traceIndex]![position]!)
        }
        slotColumns.push(columnValues)
        leaves.push({ kind: 'param', slot: newSlot })
      }
    }
  }

  let template: BranchSkillExpr<O, A> = leaves[leaves.length - 1]!
  for (let index = leaves.length - 2; index >= 0; index -= 1) {
    template = {
      kind: 'seq',
      left: leaves[index]!,
      right: template,
    }
  }

  const parameterCount = slotColumns.length
  const extractedArgsPerTrace: Array<readonly A[]> = []
  for (let traceIndex = 0; traceIndex < traces.length; traceIndex += 1) {
    const argsForTrace: A[] = []
    for (let slotIndex = 0; slotIndex < parameterCount; slotIndex += 1) {
      argsForTrace.push(slotColumns[slotIndex]![traceIndex]!)
    }
    extractedArgsPerTrace.push(argsForTrace)
  }

  let roundTripVerified = true
  for (let traceIndex = 0; traceIndex < traces.length; traceIndex += 1) {
    const expanded = instantiateStraightLineSkill(template, extractedArgsPerTrace[traceIndex]!)
    if (
      expanded === undefined ||
      !actionSequencesEqual(expanded, traces[traceIndex]!, encodeAction)
    ) {
      roundTripVerified = false
      break
    }
  }

  return {
    template,
    parameterCount,
    extractedArgsPerTrace,
    roundTripVerified,
  }
}

/**
 * Synthesize an observation-conditioned `if_obs` decision skill automatically from observed
 * `(observation, verifiedSubplan)` branch traces.
 *
 * Enforces deterministic consistency: duplicate observations with identical subplans are
 * deduplicated cleanly, while contradictory subplans for the same observation fail closed
 * with a `RangeError`. If all distinct observations share the exact same subplan, collapses
 * cleanly to the flat straight-line expression (`branchDepth = 0`).
 */
export function synthesizeBranchingGateSkill<O, A>(
  branches: readonly ObservedBranchTrace<O, A>[],
  options?: {
    readonly observationsEqual?: (left: O, right: O) => boolean
    readonly encodeAction?: (action: A) => string
  },
): BranchSynthesisResult<O, A> {
  if (branches.length === 0) {
    throw new RangeError('synthesizeBranchingGateSkill requires at least 1 observed branch')
  }

  const observationsEqual = options?.observationsEqual ?? defaultValuesEqual
  const encodeAction = options?.encodeAction
  const uniqueBranches: ObservedBranchTrace<O, A>[] = []

  for (let index = 0; index < branches.length; index += 1) {
    const candidate = branches[index]!
    if (candidate.subplan.length === 0) {
      throw new RangeError(`branches[${index}].subplan must be non-empty`)
    }

    let matchedExisting = false
    for (let existingIndex = 0; existingIndex < uniqueBranches.length; existingIndex += 1) {
      const existing = uniqueBranches[existingIndex]!
      if (observationsEqual(existing.observation, candidate.observation)) {
        if (!actionSequencesEqual(existing.subplan, candidate.subplan, encodeAction)) {
          throw new RangeError(
            `contradictory subplans observed for identical observation at branches[${index}]`,
          )
        }
        matchedExisting = true
        break
      }
    }

    if (!matchedExisting) {
      uniqueBranches.push(candidate)
    }
  }

  let allSubplansIdentical = true
  for (let index = 1; index < uniqueBranches.length; index += 1) {
    if (
      !actionSequencesEqual(uniqueBranches[0]!.subplan, uniqueBranches[index]!.subplan, encodeAction)
    ) {
      allSubplansIdentical = false
      break
    }
  }

  if (uniqueBranches.length === 1 || allSubplansIdentical) {
    return {
      skill: buildFlatBranchSkillExpr<O, A>(uniqueBranches[0]!.subplan),
      distinctObservationCount: uniqueBranches.length,
      branchDepth: 0,
    }
  }

  let skill: BranchSkillExpr<O, A> = buildFlatBranchSkillExpr<O, A>(
    uniqueBranches[uniqueBranches.length - 1]!.subplan,
  )
  for (let index = uniqueBranches.length - 2; index >= 0; index -= 1) {
    const branch = uniqueBranches[index]!
    skill = {
      kind: 'if_obs',
      expectedObservation: branch.observation,
      thenBranch: buildFlatBranchSkillExpr<O, A>(branch.subplan),
      elseBranch: skill,
    }
  }

  return {
    skill,
    distinctObservationCount: uniqueBranches.length,
    branchDepth: uniqueBranches.length - 1,
  }
}

/* ============================================================================
 * 6. Built-In Concrete Worlds (Mirroring Lean Theorem 27)
 * ========================================================================== */

export type BranchingGateSide = 'left_gate' | 'right_gate'
export type BranchingGateAction = 'go_left' | 'go_right'

export interface BranchingGateState {
  readonly phase: 'at_gate' | 'cleared' | 'trapped'
  readonly side: BranchingGateSide
}

export interface BranchingGateWorldInstance {
  readonly problem: UniversalDiscreteProblem<BranchingGateState, BranchingGateAction>
  readonly observeIsLeft: (state: BranchingGateState) => boolean
  readonly actionBits: bigint
  readonly observationBits: bigint
}

/**
 * Branching Gate World (Lean Theorem 27 separation witness):
 * Observable `is_left` bit indicates `'left_gate'` vs `'right_gate'`.
 * Taking the matching gate action clears the gate (`cost = 1n`); taking the wrong action
 * enters a non-viable `'trapped'` state.
 * A single `if_obs(true, atom('go_left'), atom('go_right'))` solves both worlds, whereas
 * NO straight-line plan of any length solves both worlds.
 */
export function createBranchingGateWorld(
  initialSide: BranchingGateSide,
): BranchingGateWorldInstance {
  const problem: UniversalDiscreteProblem<BranchingGateState, BranchingGateAction> = {
    initialState: { phase: 'at_gate', side: initialSide },
    encodeState: (state) => `gate:${state.side}:${state.phase}`,
    encodeAction: (action) => action,
    actionsFor: (state) => (state.phase === 'at_gate' ? ['go_left', 'go_right'] : []),
    step: (state, action) => {
      if (state.phase !== 'at_gate') {
        return undefined
      }
      const correct =
        (state.side === 'left_gate' && action === 'go_left') ||
        (state.side === 'right_gate' && action === 'go_right')
      return {
        nextState: { phase: correct ? 'cleared' : 'trapped', side: state.side },
        cost: 1n,
      }
    },
    isViable: (state) => state.phase !== 'trapped',
    isGoal: (state) => state.phase === 'cleared',
  }

  return {
    problem,
    observeIsLeft: (state) => state.side === 'left_gate',
    actionBits: exactBitWidth(2n),
    observationBits: exactBitWidth(2n),
  }
}

export type CountdownLoopAction = 'decrement'

export interface CountdownLoopState {
  readonly remaining: bigint
}

export interface CountdownLoopWorldInstance {
  readonly problem: UniversalDiscreteProblem<CountdownLoopState, CountdownLoopAction>
  readonly observeNonZero: (state: CountdownLoopState) => boolean
  readonly startCount: bigint
  readonly actionBits: bigint
  readonly observationBits: bigint
}

/**
 * Countdown Loop World (Lean Theorem 27 fuel-bounded loop witness):
 * Starts at `remaining = startCount >= 0n`. Observable bit `observeNonZero` is `true`
 * iff `remaining > 0n`. Solved in exact `startCount` iterations by
 * `while_fuel(true, fuel, atom('decrement'))` whenever `fuel >= startCount`, and halts
 * cleanly at `0n` iterations when `startCount === 0n` or `fuel === 0n`.
 */
export function createCountdownLoopWorld(startCount: bigint): CountdownLoopWorldInstance {
  assertNonNegativeBigInt(startCount, 'startCount')

  const problem: UniversalDiscreteProblem<CountdownLoopState, CountdownLoopAction> = {
    initialState: { remaining: startCount },
    encodeState: (state) => `countdown:${state.remaining.toString()}`,
    encodeAction: (action) => action,
    actionsFor: (state) => (state.remaining > 0n ? ['decrement'] : []),
    step: (state, action) => {
      if (action !== 'decrement' || state.remaining <= 0n) {
        return undefined
      }
      return {
        nextState: { remaining: state.remaining - 1n },
        cost: 1n,
      }
    },
    isViable: (state) => state.remaining >= 0n,
    isGoal: (state) => state.remaining === 0n,
  }

  return {
    problem,
    observeNonZero: (state) => state.remaining > 0n,
    startCount,
    actionBits: exactBitWidth(2n),
    observationBits: exactBitWidth(2n),
  }
}

export type ParameterizedTargetAction = 'setup' | 'teardown' | `target_${string}`

export interface ParameterizedTargetState {
  readonly stage: bigint
  readonly selectedTarget?: bigint
  readonly failed: boolean
}

export interface ParameterizedTargetWorldInstance {
  readonly problem: UniversalDiscreteProblem<ParameterizedTargetState, ParameterizedTargetAction>
  readonly observeStage: (state: ParameterizedTargetState) => bigint
  readonly targetCount: bigint
  readonly targetIndex: bigint
  readonly targetAction: ParameterizedTargetAction
  readonly alphabetSize: bigint
  readonly actionBits: bigint
  readonly observationBits: bigint
}

function parseTargetActionIndex(action: ParameterizedTargetAction): bigint | undefined {
  if (!action.startsWith('target_')) {
    return undefined
  }
  const suffix = action.slice('target_'.length)
  if (suffix.length === 0) {
    return undefined
  }
  if (suffix.length > 1 && suffix.charCodeAt(0) === 48) {
    return undefined
  }
  for (let index = 0; index < suffix.length; index += 1) {
    const code = suffix.charCodeAt(index)
    if (code < 48 || code > 57) {
      return undefined
    }
  }
  return BigInt(suffix)
}

/**
 * Parameterized Target Task World (Lean Theorem 27 family-compression witness):
 * 5-step task `['setup', 'setup', 'target_i', 'teardown', 'teardown']` parameterized over
 * `m = targetCount` distinct targets (`0 <= targetIndex < targetCount`).
 *
 * Anti-unifying just 2 solved traces extracts the 1-slot template
 * `seq(setup, seq(setup, seq(param(0), seq(teardown, teardown))))` which generalizes
 * zero-shot to all `m` unseen targets with strict Kraft-McMillan two-part family
 * compression for every `m >= 3, actionBits >= 2`.
 */
export function createParameterizedTargetTaskWorld(
  targetCount: bigint,
  targetIndex: bigint,
): ParameterizedTargetWorldInstance {
  assertPositiveBigInt(targetCount, 'targetCount')
  if (targetIndex < 0n || targetIndex >= targetCount) {
    throw new RangeError(
      `targetIndex (${targetIndex.toString()}) must satisfy 0 <= targetIndex < targetCount (${targetCount.toString()})`,
    )
  }

  const allTargetActions: ParameterizedTargetAction[] = []
  for (let index = 0n; index < targetCount; index += 1n) {
    allTargetActions.push(`target_${index.toString()}`)
  }
  const targetAction: ParameterizedTargetAction = `target_${targetIndex.toString()}`
  const alphabetSize = targetCount + 2n

  const problem: UniversalDiscreteProblem<ParameterizedTargetState, ParameterizedTargetAction> = {
    initialState: { stage: 0n, failed: false },
    encodeState: (state) =>
      `target_task:stage=${state.stage.toString()}:sel=${state.selectedTarget !== undefined ? state.selectedTarget.toString() : 'none'}:failed=${state.failed ? '1' : '0'}`,
    encodeAction: (action) => action,
    actionsFor: (state) => {
      if (state.failed || state.stage >= 5n) {
        return []
      }
      if (state.stage === 2n) {
        return allTargetActions
      }
      return ['setup', 'teardown']
    },
    step: (state, action) => {
      if (state.failed || state.stage >= 5n) {
        return undefined
      }
      if (state.stage === 0n || state.stage === 1n) {
        if (action === 'setup') {
          return {
            nextState: {
              stage: state.stage + 1n,
              selectedTarget: state.selectedTarget,
              failed: false,
            },
            cost: 1n,
          }
        }
        if (action === 'teardown') {
          return {
            nextState: {
              stage: state.stage,
              selectedTarget: state.selectedTarget,
              failed: true,
            },
            cost: 1n,
          }
        }
        return undefined
      }
      if (state.stage === 2n) {
        const parsed = parseTargetActionIndex(action)
        if (parsed === undefined || parsed < 0n || parsed >= targetCount) {
          return undefined
        }
        if (parsed === targetIndex) {
          return {
            nextState: {
              stage: 3n,
              selectedTarget: parsed,
              failed: false,
            },
            cost: 1n,
          }
        }
        return {
          nextState: {
            stage: 2n,
            selectedTarget: parsed,
            failed: true,
          },
          cost: 1n,
        }
      }
      if (state.stage === 3n || state.stage === 4n) {
        if (action === 'teardown') {
          return {
            nextState: {
              stage: state.stage + 1n,
              selectedTarget: state.selectedTarget,
              failed: false,
            },
            cost: 1n,
          }
        }
        if (action === 'setup') {
          return {
            nextState: {
              stage: state.stage,
              selectedTarget: state.selectedTarget,
              failed: true,
            },
            cost: 1n,
          }
        }
        return undefined
      }
      return undefined
    },
    isViable: (state) => !state.failed,
    isGoal: (state) =>
      !state.failed && state.stage === 5n && state.selectedTarget === targetIndex,
  }

  return {
    problem,
    observeStage: (state) => state.stage,
    targetCount,
    targetIndex,
    targetAction,
    alphabetSize,
    actionBits: exactBitWidth(alphabetSize),
    observationBits: exactBitWidth(6n),
  }
}
