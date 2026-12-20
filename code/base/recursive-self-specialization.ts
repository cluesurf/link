/**
 * Recursive Self-Specialization Scaling Lab (Link Theory)
 *
 * Pure-discrete, 100% deterministic compositional specialist synthesis, exact Levin-MDL
 * prefix-free bit accounting, and autonomous multi-stage curriculum scaling built directly
 * on top of Link Theory's single universal solver (`solveUniversalProblem`).
 *
 * Capabilities:
 * - Compositional Specialist AST (`atom`, `seq`, `repeat`, `call`) with exact prefix-free
 *   bit accounting (`exactBitWidth`, `computeSpecialistBits`) aligned with Lean Theorem 26.
 * - Exact Levin-MDL report (`computeLevinMdlReport`) comparing flat trace AST bits against
 *   composed specialist bits with integer work penalty (`searchSteps * (1n << min(bits, 60n))`).
 * - Genuine bottom-up compositional program synthesizer (`synthesizeComposedSpecialist`)
 *   enumerating candidates in ascending Levin-MDL bit order without any hand-supplied
 *   solution list, backed by live fallback search (`solveUniversalProblem`), periodic block
 *   factoring (`discoverPeriodicBlockDecomposition`), and strict MDL promotion gating.
 * - Unbounded procedural curriculum generators (single-skill repeated block worlds with
 *   optional irreversible traps / shifted action regimes, plus two-skill composite worlds).
 * - Autonomous curriculum ladder engine (`AutonomousCurriculumSpecializer`) maintaining a
 *   monotone append-only promoted skill library and bounded LRU family-dispatch registry
 *   with automatic live stale-specialist eviction and recovery on regime shift.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls.
 */

import {
  type UniversalDiscreteProblem,
  type UniversalSolverBudget,
  solveUniversalProblem,
  verifyPlanOnProblem,
} from './universal-solver'

/* ============================================================================
 * 1. Compositional Specialist AST & Exact Prefix-Free Bit Accounting
 * ========================================================================== */

export type SpecialistAst<A> =
  | { readonly kind: 'atom'; readonly action: A }
  | { readonly kind: 'seq'; readonly left: SpecialistAst<A>; readonly right: SpecialistAst<A> }
  | { readonly kind: 'repeat'; readonly count: bigint; readonly body: SpecialistAst<A> }
  | { readonly kind: 'call'; readonly skillIndex: number }

export interface LevinMdlReport {
  readonly flatBits: bigint
  readonly rawActionBits: bigint
  readonly compressedBits: bigint
  readonly bitsSaved: bigint
  readonly compressedStrictly: boolean
  readonly levinWorkPenalty: bigint
}

export interface PromotedSkill<A> {
  readonly skillIndex: number
  readonly name: string
  readonly actions: readonly A[]
  readonly definitionBits: bigint
  readonly promotedAtStage: bigint
}

export interface PeriodicBlockDecomposition<A> {
  readonly block: readonly A[]
  readonly repeatCount: bigint
}

export interface SpecialistVerificationOutcome<S, A> {
  readonly valid: boolean
  readonly rejectedReason?:
    | 'over_dl_budget'
    | 'evaluation_failed'
    | 'invalid_plan'
    | 'suboptimal_cost'
    | 'failed_mdl_compression'
  readonly specialistBits: bigint
  readonly plan?: readonly A[]
  readonly finalState?: S
  readonly totalCost?: bigint
}

export interface CompositionalSynthesisOptions<A> {
  readonly library: readonly PromotedSkill<A>[]
  readonly actionBits: bigint
  readonly maxDescriptionBits: bigint
  readonly maxRepeat: bigint
  readonly candidateBudget: bigint
  readonly maxPlanLength: bigint
  readonly objectSearchBudget?: UniversalSolverBudget
  readonly certifiedOptimalCost?: bigint
  readonly allowObjectFallback?: boolean
  readonly encodeAction?: (action: A) => string
}

export interface CompositionalSynthesisResult<S, A> {
  readonly status: 'synthesized' | 'fallback_solved' | 'none'
  readonly ast?: SpecialistAst<A>
  readonly plan?: readonly A[]
  readonly finalState?: S
  readonly totalCost?: bigint
  readonly specialistBits?: bigint
  readonly flatBits?: bigint
  readonly bitsSaved?: bigint
  readonly compressedStrictly?: boolean
  readonly levinMdlReport?: LevinMdlReport
  readonly metaCandidatesChecked: bigint
  readonly objectSearchExpansions: bigint
  readonly proposedNewSkillBlock?: readonly A[]
  readonly promotedPeriodicRepeat?: bigint
}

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

function assertNonNegativeInteger(value: number, label: string): void {
  if (!Number.isInteger(value) || value < 0) {
    throw new RangeError(`${label} must be a non-negative integer (got ${String(value)})`)
  }
}

function defaultActionKey<A>(action: A): string {
  if (typeof action === 'bigint') {
    return `bigint:${action.toString()}`
  }
  if (action === null || typeof action !== 'object') {
    return `${typeof action}:${String(action)}`
  }
  const record = action as Record<string, unknown>
  const keys = Object.keys(record).sort()
  const pairs: Array<readonly [string, string]> = []
  for (let index = 0; index < keys.length; index += 1) {
    const key = keys[index]!
    pairs.push([key, defaultActionKey(record[key])])
  }
  return `obj:${JSON.stringify(pairs)}`
}

function actionKeyOf<A>(action: A, encodeAction?: (action: A) => string): string {
  return encodeAction !== undefined ? encodeAction(action) : defaultActionKey(action)
}

function actionSequencesEqual<A>(
  left: readonly A[],
  right: readonly A[],
  encodeAction?: (action: A) => string,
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

/**
 * Exact minimum integer bit-width matching Lean's `natBitWidth (n : Nat)`:
 * `if n <= 1 then 1 else floor(log2(n - 1)) + 1`, computed via pure `bigint` shifting
 * with zero floating-point operations (`n <= 2 ^ exactBitWidth(n)`).
 */
export function exactBitWidth(n: bigint): bigint {
  assertNonNegativeBigInt(n, 'n')
  if (n <= 1n) {
    return 1n
  }
  let value = n - 1n
  let bits = 0n
  while (value > 0n) {
    bits += 1n
    value >>= 1n
  }
  return bits
}

/**
 * Compute exact prefix-free AST description length in bits matching Lean Theorem 26:
 * - `atom`: `2 + actionBits`
 * - `seq(l, r)`: `2 + bits(l) + bits(r)`
 * - `repeat(k, body)`: `2 + exactBitWidth(k + 1) + bits(body)` (`k >= 1`)
 * - `call(idx)`: `2 + exactBitWidth(idx + 1)` (`idx >= 0`)
 */
export function computeSpecialistBits<A>(ast: SpecialistAst<A>, actionBits: bigint): bigint {
  assertPositiveBigInt(actionBits, 'actionBits')
  switch (ast.kind) {
    case 'atom':
      return 2n + actionBits
    case 'seq':
      return 2n + computeSpecialistBits(ast.left, actionBits) + computeSpecialistBits(ast.right, actionBits)
    case 'repeat':
      assertPositiveBigInt(ast.count, 'repeat.count')
      return 2n + exactBitWidth(ast.count + 1n) + computeSpecialistBits(ast.body, actionBits)
    case 'call':
      assertNonNegativeInteger(ast.skillIndex, 'call.skillIndex')
      return 2n + exactBitWidth(BigInt(ast.skillIndex + 1))
  }
}

/**
 * Exact flat-plan bit length matching Lean Theorem 26 (`flatBits actionBits len = len * (2 + actionBits)`):
 * the bit cost of spelling out `actionCount` primitive `atom` instructions sequentially without reuse.
 */
export function computeFlatSequenceBits(actionCount: bigint, actionBits: bigint): bigint {
  assertNonNegativeBigInt(actionCount, 'actionCount')
  assertPositiveBigInt(actionBits, 'actionBits')
  return actionCount * (2n + actionBits)
}

/**
 * Construct the canonical flat `seq`-of-`atom` AST representing `actions` (returns `undefined`
 * for an empty sequence).
 */
export function buildFlatSequenceAst<A>(actions: readonly A[]): SpecialistAst<A> | undefined {
  if (actions.length === 0) {
    return undefined
  }
  let current: SpecialistAst<A> = { kind: 'atom', action: actions[actions.length - 1]! }
  for (let index = actions.length - 2; index >= 0; index -= 1) {
    current = {
      kind: 'seq',
      left: { kind: 'atom', action: actions[index]! },
      right: current,
    }
  }
  return current
}

/**
 * Format any `SpecialistAst<A>` into a compact, deterministic human-readable expression.
 */
export function formatSpecialistAst<A>(
  ast: SpecialistAst<A>,
  formatAction?: (action: A) => string,
): string {
  switch (ast.kind) {
    case 'atom':
      return `atom(${formatAction !== undefined ? formatAction(ast.action) : String(ast.action)})`
    case 'seq':
      return `seq(${formatSpecialistAst(ast.left, formatAction)}, ${formatSpecialistAst(ast.right, formatAction)})`
    case 'repeat':
      return `repeat(${ast.count.toString()}, ${formatSpecialistAst(ast.body, formatAction)})`
    case 'call':
      return `call(${ast.skillIndex})`
  }
}

/**
 * Fail-closed AST evaluator expanding a `SpecialistAst<A>` against `library` into a flat
 * action plan. Returns `undefined` immediately (without allocating unbounded arrays) on:
 * - out-of-bounds or non-integer `call.skillIndex`
 * - `repeat.count < 1n`
 * - expanded plan length strictly exceeding `maxPlanLength`
 */
export function evaluateSpecialistAst<A>(
  library: readonly (readonly A[])[],
  ast: SpecialistAst<A>,
  maxPlanLength: bigint = 4096n,
): readonly A[] | undefined {
  assertPositiveBigInt(maxPlanLength, 'maxPlanLength')
  const output: A[] = []

  const expand = (node: SpecialistAst<A>): boolean => {
    switch (node.kind) {
      case 'atom': {
        if (BigInt(output.length) + 1n > maxPlanLength) {
          return false
        }
        output.push(node.action)
        return true
      }
      case 'seq': {
        if (!expand(node.left)) {
          return false
        }
        return expand(node.right)
      }
      case 'repeat': {
        if (node.count < 1n) {
          return false
        }
        // Expand body once into a local scratch slice to check exact length overflow in O(1)
        // before multiplying by `node.count`, preventing OOM on adversarial huge counts.
        const singleIteration = evaluateSpecialistAst(library, node.body, maxPlanLength)
        if (singleIteration === undefined) {
          return false
        }
        const unitLength = BigInt(singleIteration.length)
        if (unitLength > 0n) {
          const remaining = maxPlanLength - BigInt(output.length)
          if (node.count > remaining / unitLength) {
            return false
          }
        }
        for (let iter = 0n; iter < node.count; iter += 1n) {
          for (let index = 0; index < singleIteration.length; index += 1) {
            output.push(singleIteration[index]!)
          }
        }
        return true
      }
      case 'call': {
        if (!Number.isInteger(node.skillIndex) || node.skillIndex < 0 || node.skillIndex >= library.length) {
          return false
        }
        const skillActions = library[node.skillIndex]!
        if (BigInt(output.length) + BigInt(skillActions.length) > maxPlanLength) {
          return false
        }
        for (let index = 0; index < skillActions.length; index += 1) {
          output.push(skillActions[index]!)
        }
        return true
      }
    }
  }

  return expand(ast) ? output : undefined
}

/**
 * Compute exact integer Levin-MDL description-length and search-work report.
 * Uses pure `bigint` shifts (`1n << min(specialistBits, 60n)`) with zero floating-point math.
 */
export function computeLevinMdlReport(
  specialistBits: bigint,
  flatActionCount: bigint,
  actionBits: bigint,
  searchSteps: bigint,
): LevinMdlReport {
  assertPositiveBigInt(specialistBits, 'specialistBits')
  assertNonNegativeBigInt(flatActionCount, 'flatActionCount')
  assertPositiveBigInt(actionBits, 'actionBits')
  assertNonNegativeBigInt(searchSteps, 'searchSteps')

  const flatBits = computeFlatSequenceBits(flatActionCount, actionBits)
  const rawActionBits = flatActionCount * actionBits
  const bitsSaved = flatBits - specialistBits
  const compressedStrictly = specialistBits < flatBits
  const cappedShift = specialistBits < 60n ? specialistBits : 60n
  const levinWorkPenalty = searchSteps * (1n << cappedShift)

  return {
    flatBits,
    rawActionBits,
    compressedBits: specialistBits,
    bitsSaved,
    compressedStrictly,
    levinWorkPenalty,
  }
}

/**
 * Strict MDL skill-promotion gate:
 * - Rejects empty or 1-step bloated wrappers (`block.length < 2`), because wrapping a single
 *   primitive `atom(a)` into a library call adds definition + call overhead with zero compression.
 * - When `observedRepeatCount >= 2n`, verifies strict end-to-end compression: the one-time
 *   skill definition plus `repeat(k, call(skillIndex))` must use strictly fewer bits than
 *   encoding the flat trace of length `k * block.length` directly.
 */
export function passesSkillPromotionMdlGate<A>(
  block: readonly A[],
  actionBits: bigint,
  nextSkillIndex: number,
  observedRepeatCount: bigint = 1n,
): boolean {
  assertPositiveBigInt(actionBits, 'actionBits')
  assertNonNegativeInteger(nextSkillIndex, 'nextSkillIndex')
  assertPositiveBigInt(observedRepeatCount, 'observedRepeatCount')

  if (block.length < 2) {
    return false
  }
  if (observedRepeatCount >= 2n) {
    const blockLength = BigInt(block.length)
    const definitionBits = computeFlatSequenceBits(blockLength, actionBits)
    const repeatCallAst: SpecialistAst<A> = {
      kind: 'repeat',
      count: observedRepeatCount,
      body: { kind: 'call', skillIndex: nextSkillIndex },
    }
    const callProgramBits = computeSpecialistBits(repeatCallAst, actionBits)
    const flatTraceBits = computeFlatSequenceBits(blockLength * observedRepeatCount, actionBits)
    return definitionBits + callProgramBits < flatTraceBits
  }
  return true
}

/**
 * Factor a primitive action trace into its shortest exact periodic block `block^repeatCount`
 * (`repeatCount >= 2n`) whenever the trace is strictly periodic; otherwise returns `undefined`.
 */
export function discoverPeriodicBlockDecomposition<A>(
  actions: readonly A[],
  encodeAction?: (action: A) => string,
): PeriodicBlockDecomposition<A> | undefined {
  const totalLength = actions.length
  if (totalLength < 2) {
    return undefined
  }
  for (let period = 1; period * 2 <= totalLength; period += 1) {
    if (totalLength % period !== 0) {
      continue
    }
    let periodic = true
    for (let index = period; index < totalLength; index += 1) {
      if (
        actionKeyOf(actions[index]!, encodeAction) !==
        actionKeyOf(actions[index % period]!, encodeAction)
      ) {
        periodic = false
        break
      }
    }
    if (periodic) {
      return {
        block: actions.slice(0, period),
        repeatCount: BigInt(totalLength / period),
      }
    }
  }
  return undefined
}

/**
 * Independently verify a single `SpecialistAst<A>` against `problem` and `library`, enforcing:
 * 1. `computeSpecialistBits(ast, actionBits) <= maxDescriptionBits`
 * 2. Fail-closed `evaluateSpecialistAst` (valid skill indices, `count >= 1n`, `<= maxPlanLength`)
 * 3. `verifyPlanOnProblem` (action admissibility via `actionsFor`, viability, exact goal)
 * 4. Optional exact optimal-cost gate (`totalCost <= certifiedOptimalCost`)
 * 5. Optional strict MDL compression gate (`specialistBits < flatBits`)
 */
export function verifySpecialistCandidateOnProblem<S, A>(
  problem: UniversalDiscreteProblem<S, A>,
  library: readonly (readonly A[])[],
  ast: SpecialistAst<A>,
  options: {
    readonly actionBits: bigint
    readonly maxDescriptionBits: bigint
    readonly maxPlanLength: bigint
    readonly certifiedOptimalCost?: bigint
    readonly requireStrictMdlCompression?: boolean
  },
): SpecialistVerificationOutcome<S, A> {
  assertPositiveBigInt(options.actionBits, 'actionBits')
  assertPositiveBigInt(options.maxDescriptionBits, 'maxDescriptionBits')
  assertPositiveBigInt(options.maxPlanLength, 'maxPlanLength')

  let specialistBits: bigint
  try {
    specialistBits = computeSpecialistBits(ast, options.actionBits)
  } catch {
    return {
      valid: false,
      rejectedReason: 'evaluation_failed',
      specialistBits: 0n,
    }
  }

  if (specialistBits > options.maxDescriptionBits) {
    return {
      valid: false,
      rejectedReason: 'over_dl_budget',
      specialistBits,
    }
  }

  const expandedPlan = evaluateSpecialistAst(library, ast, options.maxPlanLength)
  if (expandedPlan === undefined) {
    return {
      valid: false,
      rejectedReason: 'evaluation_failed',
      specialistBits,
    }
  }

  const verified = verifyPlanOnProblem(problem, expandedPlan)
  if (!verified.valid) {
    return {
      valid: false,
      rejectedReason: 'invalid_plan',
      specialistBits,
      plan: expandedPlan,
      finalState: verified.finalState,
      totalCost: verified.totalCost,
    }
  }

  if (
    options.certifiedOptimalCost !== undefined &&
    verified.totalCost > options.certifiedOptimalCost
  ) {
    return {
      valid: false,
      rejectedReason: 'suboptimal_cost',
      specialistBits,
      plan: expandedPlan,
      finalState: verified.finalState,
      totalCost: verified.totalCost,
    }
  }

  if (options.requireStrictMdlCompression === true) {
    const flatBits = computeFlatSequenceBits(BigInt(expandedPlan.length), options.actionBits)
    if (specialistBits >= flatBits) {
      return {
        valid: false,
        rejectedReason: 'failed_mdl_compression',
        specialistBits,
        plan: expandedPlan,
        finalState: verified.finalState,
        totalCost: verified.totalCost,
      }
    }
  }

  return {
    valid: true,
    specialistBits,
    plan: expandedPlan,
    finalState: verified.finalState,
    totalCost: verified.totalCost,
  }
}

/* ============================================================================
 * 2. Bottom-Up Levin-MDL Compositional Program Synthesizer
 * ========================================================================== */

interface RankedAstCandidate<A> {
  readonly ast: SpecialistAst<A>
  readonly bits: bigint
  readonly depth: number
  readonly tieOrder: number
}

function enumerateCompositionalCandidates<A>(
  libraryCount: number,
  initialActions: readonly A[],
  actionBits: bigint,
  maxDescriptionBits: bigint,
  maxRepeat: bigint,
): readonly RankedAstCandidate<A>[] {
  const candidates: RankedAstCandidate<A>[] = []
  let tieOrder = 0

  const pushIfWithinBits = (ast: SpecialistAst<A>, depth: number): void => {
    const bits = computeSpecialistBits(ast, actionBits)
    if (bits <= maxDescriptionBits) {
      candidates.push({ ast, bits, depth, tieOrder })
      tieOrder += 1
    }
  }

  // Depth 0: single library calls `call(i)` and single atoms `atom(a)`
  for (let skillIndex = 0; skillIndex < libraryCount; skillIndex += 1) {
    pushIfWithinBits({ kind: 'call', skillIndex }, 0)
  }
  for (let actionIndex = 0; actionIndex < initialActions.length; actionIndex += 1) {
    pushIfWithinBits({ kind: 'atom', action: initialActions[actionIndex]! }, 0)
  }

  // Depth 1: parametric repeats `repeat(k, call(i))` and `repeat(k, atom(a))`,
  // plus two-skill sequences `seq(call(i), call(j))`
  for (let count = 2n; count <= maxRepeat; count += 1n) {
    for (let skillIndex = 0; skillIndex < libraryCount; skillIndex += 1) {
      pushIfWithinBits({ kind: 'repeat', count, body: { kind: 'call', skillIndex } }, 1)
    }
  }
  for (let leftIndex = 0; leftIndex < libraryCount; leftIndex += 1) {
    for (let rightIndex = 0; rightIndex < libraryCount; rightIndex += 1) {
      pushIfWithinBits(
        {
          kind: 'seq',
          left: { kind: 'call', skillIndex: leftIndex },
          right: { kind: 'call', skillIndex: rightIndex },
        },
        1,
      )
    }
  }
  for (let count = 2n; count <= maxRepeat; count += 1n) {
    for (let actionIndex = 0; actionIndex < initialActions.length; actionIndex += 1) {
      pushIfWithinBits(
        { kind: 'repeat', count, body: { kind: 'atom', action: initialActions[actionIndex]! } },
        1,
      )
    }
  }

  // Depth 2: composed repeats + tails and dual-skill repeat compositions
  //   - `seq(repeat(k, call(i)), call(j))`
  //   - `seq(call(i), repeat(k, call(j)))`
  //   - `repeat(k, seq(call(i), call(j)))`
  //   - `seq(repeat(k1, call(i)), repeat(k2, call(j)))`
  for (let leftIndex = 0; leftIndex < libraryCount; leftIndex += 1) {
    for (let rightIndex = 0; rightIndex < libraryCount; rightIndex += 1) {
      for (let count = 2n; count <= maxRepeat; count += 1n) {
        pushIfWithinBits(
          {
            kind: 'seq',
            left: { kind: 'repeat', count, body: { kind: 'call', skillIndex: leftIndex } },
            right: { kind: 'call', skillIndex: rightIndex },
          },
          2,
        )
        pushIfWithinBits(
          {
            kind: 'seq',
            left: { kind: 'call', skillIndex: leftIndex },
            right: { kind: 'repeat', count, body: { kind: 'call', skillIndex: rightIndex } },
          },
          2,
        )
        pushIfWithinBits(
          {
            kind: 'repeat',
            count,
            body: {
              kind: 'seq',
              left: { kind: 'call', skillIndex: leftIndex },
              right: { kind: 'call', skillIndex: rightIndex },
            },
          },
          2,
        )
      }
    }
  }

  for (let leftIndex = 0; leftIndex < libraryCount; leftIndex += 1) {
    for (let rightIndex = 0; rightIndex < libraryCount; rightIndex += 1) {
      for (let leftCount = 2n; leftCount <= maxRepeat; leftCount += 1n) {
        for (let rightCount = 2n; rightCount <= maxRepeat; rightCount += 1n) {
          pushIfWithinBits(
            {
              kind: 'seq',
              left: { kind: 'repeat', count: leftCount, body: { kind: 'call', skillIndex: leftIndex } },
              right: { kind: 'repeat', count: rightCount, body: { kind: 'call', skillIndex: rightIndex } },
            },
            2,
          )
        }
      }
    }
  }

  // Exact Levin-MDL ordering: ascending description length `bits`, then `depth`, then `tieOrder`.
  candidates.sort((left, right) => {
    if (left.bits !== right.bits) {
      return left.bits < right.bits ? -1 : 1
    }
    if (left.depth !== right.depth) {
      return left.depth - right.depth
    }
    return left.tieOrder - right.tieOrder
  })

  return candidates
}

/**
 * Genuine bottom-up compositional specialist synthesizer.
 *
 * Enumerates AST compositions over `options.library` in strict ascending Levin-MDL bit order
 * (`computeSpecialistBits`), verifies every candidate against `problem` via `verifyPlanOnProblem`
 * (and optional `certifiedOptimalCost`), and returns immediately with `0` object-level graph
 * search expansions when a valid composition is discovered.
 *
 * If no library composition solves `problem` and `allowObjectFallback !== false`, invokes
 * `solveUniversalProblem` to discover an exact shortest primitive trace, checks for periodic
 * block factoring via `discoverPeriodicBlockDecomposition`, and proposes a reusable base block
 * strictly gated by `passesSkillPromotionMdlGate`.
 */
export function synthesizeComposedSpecialist<S, A>(
  problem: UniversalDiscreteProblem<S, A>,
  options: CompositionalSynthesisOptions<A>,
): CompositionalSynthesisResult<S, A> {
  assertPositiveBigInt(options.actionBits, 'options.actionBits')
  assertPositiveBigInt(options.maxDescriptionBits, 'options.maxDescriptionBits')
  assertPositiveBigInt(options.maxRepeat, 'options.maxRepeat')
  assertPositiveBigInt(options.candidateBudget, 'options.candidateBudget')
  assertPositiveBigInt(options.maxPlanLength, 'options.maxPlanLength')

  const libraryActions: readonly (readonly A[])[] = options.library.map((skill) => skill.actions)
  const initialActions = problem.actionsFor(problem.initialState)

  const candidates = enumerateCompositionalCandidates(
    options.library.length,
    initialActions,
    options.actionBits,
    options.maxDescriptionBits,
    options.maxRepeat,
  )

  let metaCandidatesChecked = 0n
  for (let index = 0; index < candidates.length; index += 1) {
    if (metaCandidatesChecked >= options.candidateBudget) {
      break
    }
    metaCandidatesChecked += 1n
    const candidate = candidates[index]!
    const verification = verifySpecialistCandidateOnProblem(problem, libraryActions, candidate.ast, {
      actionBits: options.actionBits,
      maxDescriptionBits: options.maxDescriptionBits,
      maxPlanLength: options.maxPlanLength,
      certifiedOptimalCost: options.certifiedOptimalCost,
    })
    if (verification.valid && verification.plan !== undefined && verification.totalCost !== undefined) {
      const report = computeLevinMdlReport(
        verification.specialistBits,
        BigInt(verification.plan.length),
        options.actionBits,
        metaCandidatesChecked,
      )
      return {
        status: 'synthesized',
        ast: candidate.ast,
        plan: verification.plan,
        finalState: verification.finalState,
        totalCost: verification.totalCost,
        specialistBits: verification.specialistBits,
        flatBits: report.flatBits,
        bitsSaved: report.bitsSaved,
        compressedStrictly: report.compressedStrictly,
        levinMdlReport: report,
        metaCandidatesChecked,
        objectSearchExpansions: 0n,
      }
    }
  }

  if (options.allowObjectFallback === false || options.objectSearchBudget === undefined) {
    return {
      status: 'none',
      metaCandidatesChecked,
      objectSearchExpansions: 0n,
    }
  }

  const fallback = solveUniversalProblem(problem, options.objectSearchBudget)
  if (!fallback.solved) {
    return {
      status: 'none',
      metaCandidatesChecked,
      objectSearchExpansions: fallback.expansions,
    }
  }

  const verifiedFallback = verifyPlanOnProblem(problem, fallback.actions)
  if (
    !verifiedFallback.valid ||
    (options.certifiedOptimalCost !== undefined && verifiedFallback.totalCost > options.certifiedOptimalCost)
  ) {
    return {
      status: 'none',
      metaCandidatesChecked,
      objectSearchExpansions: fallback.expansions,
    }
  }

  const periodic = discoverPeriodicBlockDecomposition(fallback.actions, options.encodeAction)
  let proposedNewSkillBlock: readonly A[] | undefined
  let promotedPeriodicRepeat: bigint | undefined

  if (periodic !== undefined) {
    const alreadyExists = options.library.some((skill) =>
      actionSequencesEqual(skill.actions, periodic.block, options.encodeAction),
    )
    if (
      !alreadyExists &&
      passesSkillPromotionMdlGate(
        periodic.block,
        options.actionBits,
        options.library.length,
        periodic.repeatCount,
      )
    ) {
      proposedNewSkillBlock = periodic.block
      promotedPeriodicRepeat = periodic.repeatCount
    }
  } else {
    const alreadyExists = options.library.some((skill) =>
      actionSequencesEqual(skill.actions, fallback.actions, options.encodeAction),
    )
    if (
      !alreadyExists &&
      passesSkillPromotionMdlGate(fallback.actions, options.actionBits, options.library.length, 1n)
    ) {
      proposedNewSkillBlock = fallback.actions
      promotedPeriodicRepeat = 1n
    }
  }

  const flatAst = buildFlatSequenceAst(fallback.actions)
  const specialistBits =
    flatAst !== undefined ? computeSpecialistBits(flatAst, options.actionBits) : 1n
  const report = computeLevinMdlReport(
    specialistBits,
    BigInt(fallback.actions.length),
    options.actionBits,
    metaCandidatesChecked + fallback.expansions,
  )

  return {
    status: 'fallback_solved',
    ast: flatAst,
    plan: fallback.actions,
    finalState: fallback.finalState,
    totalCost: fallback.totalCost,
    specialistBits,
    flatBits: report.flatBits,
    bitsSaved: report.bitsSaved,
    compressedStrictly: report.compressedStrictly,
    levinMdlReport: report,
    metaCandidatesChecked,
    objectSearchExpansions: fallback.expansions,
    proposedNewSkillBlock,
    promotedPeriodicRepeat,
  }
}

/* ============================================================================
 * 3. Unbounded Procedural Curriculum World Generators
 * ========================================================================== */

export interface BlockCurriculumState {
  readonly progress: bigint
  readonly trapped: boolean
}

export interface ProceduralBlockCurriculumWorld {
  readonly blockDepth: bigint
  readonly repeatCount: bigint
  readonly totalHorizon: bigint
  readonly withTraps: boolean
  readonly actionPrefix: string
  readonly expectedBlockActions: readonly string[]
  readonly expectedOptimalCost: bigint
  readonly actionBits: bigint
  readonly problem: UniversalDiscreteProblem<BlockCurriculumState, string>
}

/**
 * Procedurally generate an unbounded discrete periodic block curriculum world of horizon
 * `blockDepth * repeatCount` (`blockDepth >= 2n`, `repeatCount >= 1n`), with optional
 * irreversible trap transition and customizable `actionPrefix` for shifted-regime tests.
 */
export function createProceduralBlockCurriculumWorld(
  blockDepth: bigint,
  repeatCount: bigint,
  withTraps: boolean = true,
  actionPrefix: string = 'step',
): ProceduralBlockCurriculumWorld {
  assertPositiveBigInt(blockDepth - 1n, 'blockDepth - 1')
  assertPositiveBigInt(repeatCount, 'repeatCount')
  if (actionPrefix.length === 0) {
    throw new RangeError('actionPrefix must be non-empty')
  }

  const totalHorizon = blockDepth * repeatCount
  const expectedBlockActions: string[] = []
  for (let index = 0n; index < blockDepth; index += 1n) {
    expectedBlockActions.push(`${actionPrefix}_${index.toString()}`)
  }
  const allActions: string[] = withTraps
    ? ['trap_shortcut', ...expectedBlockActions]
    : [...expectedBlockActions]
  const actionBits = exactBitWidth(BigInt(allActions.length))

  const problem: UniversalDiscreteProblem<BlockCurriculumState, string> = {
    initialState: { progress: 0n, trapped: false },
    encodeState: (state) =>
      state.trapped ? 'trapped' : `progress:${state.progress.toString()}`,
    actionsFor: (state) => {
      if (state.trapped || state.progress >= totalHorizon) {
        return []
      }
      return allActions
    },
    step: (state, action) => {
      if (state.trapped || state.progress >= totalHorizon) {
        return undefined
      }
      if (withTraps && action === 'trap_shortcut') {
        return {
          nextState: { progress: state.progress, trapped: true },
          cost: 1n,
        }
      }
      const expectedPhase = state.progress % blockDepth
      const expectedAction = `${actionPrefix}_${expectedPhase.toString()}`
      if (action === expectedAction) {
        return {
          nextState: { progress: state.progress + 1n, trapped: false },
          cost: 1n,
        }
      }
      return undefined
    },
    isViable: (state) => !state.trapped,
    isGoal: (state) => !state.trapped && state.progress === totalHorizon,
  }

  return {
    blockDepth,
    repeatCount,
    totalHorizon,
    withTraps,
    actionPrefix,
    expectedBlockActions,
    expectedOptimalCost: totalHorizon,
    actionBits,
    problem,
  }
}

export interface TwoSkillCompositeState {
  readonly progressA: bigint
  readonly progressB: bigint
  readonly trapped: boolean
}

export interface TwoSkillCompositeCurriculumWorld {
  readonly blockA: bigint
  readonly blockB: bigint
  readonly repeatA: bigint
  readonly repeatB: bigint
  readonly totalHorizon: bigint
  readonly expectedBlockA: readonly string[]
  readonly expectedBlockB: readonly string[]
  readonly expectedOptimalCost: bigint
  readonly actionBits: bigint
  readonly problem: UniversalDiscreteProblem<TwoSkillCompositeState, string>
}

/**
 * Procedurally generate a two-phase composite curriculum world requiring `blockA` repeated
 * `repeatA` times followed by `blockB` repeated `repeatB` times (plus an irreversible trap).
 * Enables testing autonomous synthesis of Skill A, Skill B, and zero-expansion composition
 * `seq(repeat(repeatA, call(0)), repeat(repeatB, call(1)))`.
 */
export function createTwoSkillCompositeCurriculumWorld(
  blockA: bigint,
  blockB: bigint,
  repeatA: bigint,
  repeatB: bigint,
  prefixA: string = 'alpha',
  prefixB: string = 'beta',
): TwoSkillCompositeCurriculumWorld {
  assertPositiveBigInt(blockA - 1n, 'blockA - 1')
  assertPositiveBigInt(blockB - 1n, 'blockB - 1')
  assertNonNegativeBigInt(repeatA, 'repeatA')
  assertNonNegativeBigInt(repeatB, 'repeatB')
  if (repeatA + repeatB < 1n) {
    throw new RangeError('repeatA + repeatB must be >= 1')
  }
  if (prefixA.length === 0 || prefixB.length === 0 || prefixA === prefixB) {
    throw new RangeError('prefixA and prefixB must be distinct non-empty strings')
  }

  const horizonA = blockA * repeatA
  const horizonB = blockB * repeatB
  const totalHorizon = horizonA + horizonB

  const expectedBlockA: string[] = []
  for (let index = 0n; index < blockA; index += 1n) {
    expectedBlockA.push(`${prefixA}_${index.toString()}`)
  }
  const expectedBlockB: string[] = []
  for (let index = 0n; index < blockB; index += 1n) {
    expectedBlockB.push(`${prefixB}_${index.toString()}`)
  }

  const allActions: readonly string[] = ['trap_shortcut', ...expectedBlockA, ...expectedBlockB]
  const actionBits = exactBitWidth(BigInt(allActions.length))

  const problem: UniversalDiscreteProblem<TwoSkillCompositeState, string> = {
    initialState: { progressA: 0n, progressB: 0n, trapped: false },
    encodeState: (state) =>
      state.trapped
        ? 'trapped'
        : `a:${state.progressA.toString()}|b:${state.progressB.toString()}`,
    actionsFor: (state) => {
      if (state.trapped || (state.progressA === horizonA && state.progressB === horizonB)) {
        return []
      }
      return allActions
    },
    step: (state, action) => {
      if (state.trapped) {
        return undefined
      }
      if (action === 'trap_shortcut') {
        return {
          nextState: { progressA: state.progressA, progressB: state.progressB, trapped: true },
          cost: 1n,
        }
      }
      if (state.progressA < horizonA) {
        const phaseA = state.progressA % blockA
        if (action === `${prefixA}_${phaseA.toString()}`) {
          return {
            nextState: { progressA: state.progressA + 1n, progressB: 0n, trapped: false },
            cost: 1n,
          }
        }
        return undefined
      }
      if (state.progressB < horizonB) {
        const phaseB = state.progressB % blockB
        if (action === `${prefixB}_${phaseB.toString()}`) {
          return {
            nextState: {
              progressA: state.progressA,
              progressB: state.progressB + 1n,
              trapped: false,
            },
            cost: 1n,
          }
        }
        return undefined
      }
      return undefined
    },
    isViable: (state) => !state.trapped,
    isGoal: (state) =>
      !state.trapped && state.progressA === horizonA && state.progressB === horizonB,
  }

  return {
    blockA,
    blockB,
    repeatA,
    repeatB,
    totalHorizon,
    expectedBlockA,
    expectedBlockB,
    expectedOptimalCost: totalHorizon,
    actionBits,
    problem,
  }
}

/* ============================================================================
 * 4. Autonomous Curriculum Ladder Engine
 * ========================================================================== */

export interface CurriculumStageTelemetry {
  readonly stage: bigint
  readonly familySignature: string
  readonly solved: boolean
  readonly horizon: bigint
  readonly totalCost: bigint
  readonly objectSearchExpansions: bigint
  readonly metaCandidatesChecked: bigint
  readonly flatBits: bigint
  readonly compressedBits: bigint
  readonly bitsSaved: bigint
  readonly compressedStrictly: boolean
  readonly levinWorkPenalty: bigint
  readonly promotedSkillCount: bigint
  readonly dispatchedViaSpecialist: boolean
  readonly staleEvictions: bigint
  readonly staleEvictedThisStage: boolean
  readonly newlyPromotedSkillName?: string
  readonly astSummary: string
}

export interface CurriculumSolveRequest<S, A> {
  readonly familySignature: string
  readonly problem: UniversalDiscreteProblem<S, A>
  readonly actionBits: bigint
  readonly maxDescriptionBits: bigint
  readonly maxRepeat: bigint
  readonly candidateBudget: bigint
  readonly maxPlanLength: bigint
  readonly objectSearchBudget: UniversalSolverBudget
  readonly certifiedOptimalCost?: bigint
  readonly encodeAction?: (action: A) => string
}

export interface CurriculumSolveOutcome<S, A> {
  readonly solved: boolean
  readonly ast?: SpecialistAst<A>
  readonly plan?: readonly A[]
  readonly finalState?: S
  readonly telemetry: CurriculumStageTelemetry
}

interface CachedFamilySpecialist<A> {
  readonly familySignature: string
  readonly ast: SpecialistAst<A>
  readonly specialistBits: bigint
}

/**
 * Autonomous Curriculum Specializer combining:
 * 1. A monotone, append-only promoted skill library (stable `call(skillIndex)` semantics).
 * 2. A bounded-capacity LRU family-dispatch registry with live `O(|plan|)` verification and
 *    automatic stale-specialist eviction on regime shift.
 * 3. Bottom-up Levin-MDL compositional synthesis over the promoted skill library with fallback
 *    to `solveUniversalProblem` and strict MDL promotion gating.
 */
export class AutonomousCurriculumSpecializer<A> {
  private readonly maxCachedFamilies: bigint
  private readonly skills: PromotedSkill<A>[] = []
  private readonly familyRegistry: CachedFamilySpecialist<A>[] = []
  private readonly stageHistory: CurriculumStageTelemetry[] = []

  public stageCounter = 0n
  public totalStaleEvictions = 0n
  public totalSpecialistDispatches = 0n
  public totalSynthesizedHits = 0n
  public totalFallbackSolves = 0n

  constructor(maxCachedFamilies: bigint = 16n) {
    assertPositiveBigInt(maxCachedFamilies, 'maxCachedFamilies')
    this.maxCachedFamilies = maxCachedFamilies
  }

  public getPromotedSkills(): readonly PromotedSkill<A>[] {
    return [...this.skills]
  }

  public getCachedFamilies(): readonly string[] {
    return this.familyRegistry.map((entry) => entry.familySignature)
  }

  public getHistory(): readonly CurriculumStageTelemetry[] {
    return [...this.stageHistory]
  }

  private getLibraryActionArrays(): readonly (readonly A[])[] {
    return this.skills.map((skill) => skill.actions)
  }

  private touchOrCacheFamily(
    familySignature: string,
    ast: SpecialistAst<A>,
    specialistBits: bigint,
  ): void {
    const existingIndex = this.familyRegistry.findIndex(
      (entry) => entry.familySignature === familySignature,
    )
    if (existingIndex >= 0) {
      this.familyRegistry.splice(existingIndex, 1)
    } else if (BigInt(this.familyRegistry.length) >= this.maxCachedFamilies) {
      this.familyRegistry.shift()
    }
    this.familyRegistry.push({ familySignature, ast, specialistBits })
  }

  private evictFamily(familySignature: string): boolean {
    const existingIndex = this.familyRegistry.findIndex(
      (entry) => entry.familySignature === familySignature,
    )
    if (existingIndex >= 0) {
      this.familyRegistry.splice(existingIndex, 1)
      this.totalStaleEvictions += 1n
      return true
    }
    return false
  }

  /**
   * Manually inspect or promote a candidate block through the exact same MDL promotion gate
   * (rejecting bloated 1-step wrappers and duplicates). Returns the promoted skill or `undefined`.
   */
  public tryPromoteSkillBlock(
    block: readonly A[],
    actionBits: bigint,
    observedRepeatCount: bigint = 1n,
    encodeAction?: (action: A) => string,
  ): PromotedSkill<A> | undefined {
    const nextIndex = this.skills.length
    if (!passesSkillPromotionMdlGate(block, actionBits, nextIndex, observedRepeatCount)) {
      return undefined
    }
    const duplicate = this.skills.some((existing) =>
      actionSequencesEqual(existing.actions, block, encodeAction),
    )
    if (duplicate) {
      return undefined
    }
    const promoted: PromotedSkill<A> = {
      skillIndex: nextIndex,
      name: `skill_${nextIndex}`,
      actions: [...block],
      definitionBits: computeFlatSequenceBits(BigInt(block.length), actionBits),
      promotedAtStage: this.stageCounter,
    }
    this.skills.push(promoted)
    return promoted
  }

  /**
   * Solve one curriculum stage:
   * 1. Attempt live-verified specialist dispatch from the bounded LRU family registry.
   *    If the cached specialist fails live verification (world regime shifted), evict it
   *    automatically and continue to compositional synthesis / general fallback.
   * 2. Run bottom-up Levin-MDL compositional synthesis over promoted skills (`0` object search
   *    expansions on unseen composed horizons).
   * 3. On fallback solve, factor periodic blocks and promote new skills passing the MDL gate.
   */
  public solveStage<S>(request: CurriculumSolveRequest<S, A>): CurriculumSolveOutcome<S, A> {
    assertPositiveBigInt(request.actionBits, 'request.actionBits')
    assertPositiveBigInt(request.maxDescriptionBits, 'request.maxDescriptionBits')
    assertPositiveBigInt(request.maxRepeat, 'request.maxRepeat')
    assertPositiveBigInt(request.candidateBudget, 'request.candidateBudget')
    assertPositiveBigInt(request.maxPlanLength, 'request.maxPlanLength')
    assertPositiveBigInt(request.objectSearchBudget.maxExpansions, 'objectSearchBudget.maxExpansions')
    assertPositiveBigInt(
      request.objectSearchBudget.maxMemoryStates,
      'objectSearchBudget.maxMemoryStates',
    )

    this.stageCounter += 1n
    const stage = this.stageCounter
    let staleEvictedThisStage = false

    // Step 1: Check bounded LRU family-dispatch registry
    const cached = this.familyRegistry.find(
      (entry) => entry.familySignature === request.familySignature,
    )
    if (cached !== undefined) {
      const check = verifySpecialistCandidateOnProblem(
        request.problem,
        this.getLibraryActionArrays(),
        cached.ast,
        {
          actionBits: request.actionBits,
          maxDescriptionBits: request.maxDescriptionBits,
          maxPlanLength: request.maxPlanLength,
          certifiedOptimalCost: request.certifiedOptimalCost,
        },
      )
      if (check.valid && check.plan !== undefined && check.totalCost !== undefined) {
        this.touchOrCacheFamily(request.familySignature, cached.ast, check.specialistBits)
        this.totalSpecialistDispatches += 1n
        const report = computeLevinMdlReport(
          check.specialistBits,
          BigInt(check.plan.length),
          request.actionBits,
          1n,
        )
        const telemetry: CurriculumStageTelemetry = {
          stage,
          familySignature: request.familySignature,
          solved: true,
          horizon: BigInt(check.plan.length),
          totalCost: check.totalCost,
          objectSearchExpansions: 0n,
          metaCandidatesChecked: 0n,
          flatBits: report.flatBits,
          compressedBits: report.compressedBits,
          bitsSaved: report.bitsSaved,
          compressedStrictly: report.compressedStrictly,
          levinWorkPenalty: report.levinWorkPenalty,
          promotedSkillCount: BigInt(this.skills.length),
          dispatchedViaSpecialist: true,
          staleEvictions: this.totalStaleEvictions,
          staleEvictedThisStage: false,
          astSummary: formatSpecialistAst(cached.ast),
        }
        this.stageHistory.push(telemetry)
        return {
          solved: true,
          ast: cached.ast,
          plan: check.plan,
          finalState: check.finalState,
          telemetry,
        }
      }
      staleEvictedThisStage = this.evictFamily(request.familySignature)
    }

    // Step 2: Bottom-up compositional synthesis + fallback search
    const synth = synthesizeComposedSpecialist(request.problem, {
      library: this.skills,
      actionBits: request.actionBits,
      maxDescriptionBits: request.maxDescriptionBits,
      maxRepeat: request.maxRepeat,
      candidateBudget: request.candidateBudget,
      maxPlanLength: request.maxPlanLength,
      objectSearchBudget: request.objectSearchBudget,
      certifiedOptimalCost: request.certifiedOptimalCost,
      allowObjectFallback: true,
      encodeAction: request.encodeAction,
    })

    if (synth.status === 'none' || synth.plan === undefined || synth.totalCost === undefined) {
      const telemetry: CurriculumStageTelemetry = {
        stage,
        familySignature: request.familySignature,
        solved: false,
        horizon: 0n,
        totalCost: 0n,
        objectSearchExpansions: synth.objectSearchExpansions,
        metaCandidatesChecked: synth.metaCandidatesChecked,
        flatBits: 0n,
        compressedBits: 0n,
        bitsSaved: 0n,
        compressedStrictly: false,
        levinWorkPenalty: 0n,
        promotedSkillCount: BigInt(this.skills.length),
        dispatchedViaSpecialist: false,
        staleEvictions: this.totalStaleEvictions,
        staleEvictedThisStage,
        astSummary: 'none',
      }
      this.stageHistory.push(telemetry)
      return { solved: false, telemetry }
    }

    if (synth.status === 'synthesized' && synth.ast !== undefined && synth.specialistBits !== undefined) {
      this.totalSynthesizedHits += 1n
      this.touchOrCacheFamily(request.familySignature, synth.ast, synth.specialistBits)
      const report = synth.levinMdlReport!
      const telemetry: CurriculumStageTelemetry = {
        stage,
        familySignature: request.familySignature,
        solved: true,
        horizon: BigInt(synth.plan.length),
        totalCost: synth.totalCost,
        objectSearchExpansions: 0n,
        metaCandidatesChecked: synth.metaCandidatesChecked,
        flatBits: report.flatBits,
        compressedBits: report.compressedBits,
        bitsSaved: report.bitsSaved,
        compressedStrictly: report.compressedStrictly,
        levinWorkPenalty: report.levinWorkPenalty,
        promotedSkillCount: BigInt(this.skills.length),
        dispatchedViaSpecialist: false,
        staleEvictions: this.totalStaleEvictions,
        staleEvictedThisStage,
        astSummary: formatSpecialistAst(synth.ast),
      }
      this.stageHistory.push(telemetry)
      return {
        solved: true,
        ast: synth.ast,
        plan: synth.plan,
        finalState: synth.finalState,
        telemetry,
      }
    }

    // Step 3: Fallback solved via universal search — promote reusable base block if gated
    this.totalFallbackSolves += 1n
    let newlyPromoted: PromotedSkill<A> | undefined
    if (synth.proposedNewSkillBlock !== undefined) {
      newlyPromoted = this.tryPromoteSkillBlock(
        synth.proposedNewSkillBlock,
        request.actionBits,
        synth.promotedPeriodicRepeat ?? 1n,
        request.encodeAction,
      )
    }

    let finalAst = synth.ast
    if (newlyPromoted !== undefined) {
      const repeatCount = synth.promotedPeriodicRepeat ?? 1n
      const promotedAst: SpecialistAst<A> =
        repeatCount > 1n
          ? {
              kind: 'repeat',
              count: repeatCount,
              body: { kind: 'call', skillIndex: newlyPromoted.skillIndex },
            }
          : { kind: 'call', skillIndex: newlyPromoted.skillIndex }
      const promotedCheck = verifySpecialistCandidateOnProblem(
        request.problem,
        this.getLibraryActionArrays(),
        promotedAst,
        {
          actionBits: request.actionBits,
          maxDescriptionBits: request.maxDescriptionBits,
          maxPlanLength: request.maxPlanLength,
          certifiedOptimalCost: request.certifiedOptimalCost,
        },
      )
      if (promotedCheck.valid) {
        finalAst = promotedAst
        this.touchOrCacheFamily(request.familySignature, promotedAst, promotedCheck.specialistBits)
      }
    } else if (finalAst !== undefined && synth.specialistBits !== undefined && synth.specialistBits <= request.maxDescriptionBits) {
      this.touchOrCacheFamily(request.familySignature, finalAst, synth.specialistBits)
    }

    const finalBits =
      finalAst !== undefined ? computeSpecialistBits(finalAst, request.actionBits) : 1n
    const report = computeLevinMdlReport(
      finalBits,
      BigInt(synth.plan.length),
      request.actionBits,
      synth.metaCandidatesChecked + synth.objectSearchExpansions,
    )

    const telemetry: CurriculumStageTelemetry = {
      stage,
      familySignature: request.familySignature,
      solved: true,
      horizon: BigInt(synth.plan.length),
      totalCost: synth.totalCost,
      objectSearchExpansions: synth.objectSearchExpansions,
      metaCandidatesChecked: synth.metaCandidatesChecked,
      flatBits: report.flatBits,
      compressedBits: report.compressedBits,
      bitsSaved: report.bitsSaved,
      compressedStrictly: report.compressedStrictly,
      levinWorkPenalty: report.levinWorkPenalty,
      promotedSkillCount: BigInt(this.skills.length),
      dispatchedViaSpecialist: false,
      staleEvictions: this.totalStaleEvictions,
      staleEvictedThisStage,
      newlyPromotedSkillName: newlyPromoted?.name,
      astSummary: finalAst !== undefined ? formatSpecialistAst(finalAst) : 'empty',
    }
    this.stageHistory.push(telemetry)

    return {
      solved: true,
      ast: finalAst,
      plan: synth.plan,
      finalState: synth.finalState,
      telemetry,
    }
  }
}
