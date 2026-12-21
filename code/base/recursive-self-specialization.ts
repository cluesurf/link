/**
 * Recursive Self-Specialization Scaling Lab (Link Theory)
 *
 * Pure-discrete, 100% deterministic compositional specialist synthesis, true prefix-free
 * Elias-gamma bit accounting, two-part unconditional Levin-MDL reporting (`DL(lib) + DL(expr | lib)`),
 * and autonomous multi-stage curriculum scaling built directly on Link Theory's single
 * universal solver (`solveUniversalProblem`).
 *
 * Exact Parity with Lean Theorem 26 (`code/proof/Link/RecursiveSelfSpecialization.lean`):
 * - `eliasGammaBits(n) = 2 * floor(log2(n + 1)) + 1` (true self-delimiting prefix-free code).
 * - `computeSpecialistBits`:
 *     - `atom`: `2 + actionBits`
 *     - `seq(p, q)`: `2 + bits(p) + bits(q)`
 *     - `repeat(k, p)`: `2 + eliasGammaBits(k) + bits(p)` (`k >= 1`)
 *     - `call(idx)`: `2 + eliasGammaBits(idx)` (`idx >= 0`)
 * - `computeFlatSequenceBits(len, actionBits) = len * (2 + actionBits)` (`.atom`-tagged flat sequence).
 * - `computeLibraryEntryBits(bodyLen, actionBits) = eliasGammaBits(bodyLen) + computeFlatSequenceBits(bodyLen, actionBits)`.
 * - `computeTwoPartMdlBits = libraryDefinitionBits + callSiteBits`.
 *
 * Scope Honesty:
 * - When compositional synthesis succeeds with `objectSearchExpansions = 0n`, it performs
 *   `O(metaCandidatesChecked * horizon)` live legality, viability, and goal rollouts via
 *   `verifyPlanOnProblem` (not free zero-step magic).
 * - Without an explicit `certifiedOptimalCost` witness, live compositional rollouts certify
 *   exact plan admissibility, viability, and goal satisfaction (and minimum call-site DL among
 *   enumerated compositions), NOT global minimum-cost optimality on arbitrary unseen graphs.
 *   When `certifiedOptimalCost` is supplied, every candidate is additionally gated by
 *   `totalCost <= certifiedOptimalCost`.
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
 * 1. Compositional Specialist AST, Elias Gamma & Two-Part Unconditional MDL
 * ========================================================================== */

export type SpecialistAst<A> =
  | { readonly kind: 'atom'; readonly action: A }
  | { readonly kind: 'seq'; readonly left: SpecialistAst<A>; readonly right: SpecialistAst<A> }
  | { readonly kind: 'repeat'; readonly count: bigint; readonly body: SpecialistAst<A> }
  | { readonly kind: 'call'; readonly skillIndex: number }

export interface LevinMdlReport {
  readonly flatBits: bigint
  readonly rawActionBits: bigint
  readonly callSiteBits: bigint
  readonly compressedBits: bigint
  readonly libraryDefinitionBits: bigint
  readonly totalTwoPartMdlBits: bigint
  readonly bitsSaved: bigint
  readonly twoPartBitsSaved: bigint
  readonly compressedStrictly: boolean
  readonly twoPartCompressedStrictly: boolean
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
  readonly callSiteBits?: bigint
  readonly specialistBits?: bigint
  readonly libraryDefinitionBits?: bigint
  readonly totalTwoPartMdlBits?: bigint
  readonly flatBits?: bigint
  readonly bitsSaved?: bigint
  readonly twoPartBitsSaved?: bigint
  readonly compressedStrictly?: boolean
  readonly twoPartCompressedStrictly?: boolean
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

function floorLog2PositiveBigInt(value: bigint): bigint {
  let cursor = value
  let log = 0n
  while (cursor > 1n) {
    cursor >>= 1n
    log += 1n
  }
  return log
}

/**
 * Exact minimum fixed-width integer bit-width matching Lean's `natBitWidth (n : Nat)`:
 * `if n <= 1 then 1 else floor(log2(n - 1)) + 1` (`n <= 2 ^ exactBitWidth(n)`).
 * Used for fixed-alphabet action widths (`actionBits = exactBitWidth(|A|)`).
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
 * True self-delimiting prefix-free Elias gamma bit-length matching Lean Theorem 26:
 * `eliasGammaBits(n) = 2 * floor(log2(n + 1)) + 1` for every `n >= 0n` (Kraft sum = 1).
 * Spot values: `0->1, 1->3, 2->3, 3->5, 4->5, 7->7, 8->7, 15->9, 16->9, 32->11`.
 */
export function eliasGammaBits(n: bigint): bigint {
  assertNonNegativeBigInt(n, 'n')
  return 2n * floorLog2PositiveBigInt(n + 1n) + 1n
}

/**
 * Maximum integer `k >= 0n` satisfying `eliasGammaBits(k) <= maxGammaBits`, capped by `cap`.
 * Returns `0n` if `maxGammaBits < 1n`.
 */
export function maxFeasibleEliasGammaArg(maxGammaBits: bigint, cap: bigint): bigint {
  if (maxGammaBits < 1n || cap <= 0n) {
    return 0n
  }
  const maxLog = (maxGammaBits - 1n) / 2n
  if (maxLog >= 60n) {
    return cap
  }
  const bound = (1n << (maxLog + 1n)) - 2n
  return bound < cap ? bound : cap
}

/**
 * Compute exact prefix-free call-site description length `DL(expr | lib)` in bits matching
 * Lean Theorem 26 (`specialistBits`):
 * - `atom`: `2 + actionBits`
 * - `seq(l, r)`: `2 + bits(l) + bits(r)`
 * - `repeat(k, body)`: `2 + eliasGammaBits(k) + bits(body)` (`k >= 1`)
 * - `call(idx)`: `2 + eliasGammaBits(idx)` (`idx >= 0`)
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
      return 2n + eliasGammaBits(ast.count) + computeSpecialistBits(ast.body, actionBits)
    case 'call':
      assertNonNegativeInteger(ast.skillIndex, 'call.skillIndex')
      return 2n + eliasGammaBits(BigInt(ast.skillIndex))
  }
}

/**
 * Exact `.atom`-tagged flat-plan bit length matching Lean Theorem 26:
 * `flatBits(actionCount, actionBits) = actionCount * (2 + actionBits)`.
 * (Explicit binary `seq`-glued AST `buildFlatSequenceAst` costs an additional `2 * (len - 1)` bits.)
 */
export function computeFlatSequenceBits(actionCount: bigint, actionBits: bigint): bigint {
  assertNonNegativeBigInt(actionCount, 'actionCount')
  assertPositiveBigInt(actionBits, 'actionBits')
  return actionCount * (2n + actionBits)
}

/**
 * Exact prefix-free bit cost of storing one skill macro body of length `bodyLength` in the
 * library (matching Lean Theorem 26 `libraryEntryBits`):
 * `eliasGammaBits(bodyLength) + computeFlatSequenceBits(bodyLength, actionBits)`.
 */
export function computeLibraryEntryBits(bodyLength: bigint, actionBits: bigint): bigint {
  assertNonNegativeBigInt(bodyLength, 'bodyLength')
  assertPositiveBigInt(actionBits, 'actionBits')
  return eliasGammaBits(bodyLength) + computeFlatSequenceBits(bodyLength, actionBits)
}

/**
 * Total Kraft-McMillan prefix-free bit cost `DL(lib)` of storing every skill macro in `library`
 * (matching Lean Theorem 26 `libraryBits`):
 * `library.length + 1 + sum(libraryEntryBits(actionBits, entry))`
 * (1-bit `"1"` continuation prefix per library entry plus 1-bit `"0"` terminator).
 */
export function computeLibraryBits<A>(
  library: readonly (readonly A[])[],
  actionBits: bigint,
): bigint {
  assertPositiveBigInt(actionBits, 'actionBits')
  let total = BigInt(library.length) + 1n
  for (let index = 0; index < library.length; index += 1) {
    total += computeLibraryEntryBits(BigInt(library[index]!.length), actionBits)
  }
  return total
}

/**
 * Construct the canonical flat binary `seq`-of-`atom` AST representing `actions`
 * (returns `undefined` for an empty sequence).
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
 * action plan. Returns `undefined` immediately (without allocating unbounded arrays or
 * spinning on zero-length bodies) on:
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
        const singleIteration = evaluateSpecialistAst(library, node.body, maxPlanLength)
        if (singleIteration === undefined) {
          return false
        }
        const unitLength = BigInt(singleIteration.length)
        if (unitLength === 0n) {
          // Early return so `repeat(10^9, call(empty))` never spins
          return true
        }
        const remaining = maxPlanLength - BigInt(output.length)
        if (node.count > remaining / unitLength) {
          return false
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
 * Compute exact integer Levin-MDL description-length and search-work report, exposing BOTH
 * call-site bits `DL(expr | lib)` and explicit two-part unconditional MDL bits
 * `DL(lib) + DL(expr | lib)`.
 * Uses pure `bigint` shifts (`1n << min(callSiteBits, 60n)`) with zero floating-point math.
 */
export function computeLevinMdlReport(
  callSiteBits: bigint,
  flatActionCount: bigint,
  actionBits: bigint,
  searchSteps: bigint,
  libraryDefinitionBits: bigint = 0n,
): LevinMdlReport {
  assertPositiveBigInt(callSiteBits, 'callSiteBits')
  assertNonNegativeBigInt(flatActionCount, 'flatActionCount')
  assertPositiveBigInt(actionBits, 'actionBits')
  assertNonNegativeBigInt(searchSteps, 'searchSteps')
  assertNonNegativeBigInt(libraryDefinitionBits, 'libraryDefinitionBits')

  const flatBits = computeFlatSequenceBits(flatActionCount, actionBits)
  const rawActionBits = flatActionCount * actionBits
  const totalTwoPartMdlBits = libraryDefinitionBits + callSiteBits
  const bitsSaved = flatBits - callSiteBits
  const twoPartBitsSaved = flatBits - totalTwoPartMdlBits
  const compressedStrictly = callSiteBits < flatBits
  const twoPartCompressedStrictly = totalTwoPartMdlBits < flatBits
  const cappedShift = callSiteBits < 60n ? callSiteBits : 60n
  const levinWorkPenalty = searchSteps * (1n << cappedShift)

  return {
    flatBits,
    rawActionBits,
    callSiteBits,
    compressedBits: callSiteBits,
    libraryDefinitionBits,
    totalTwoPartMdlBits,
    bitsSaved,
    twoPartBitsSaved,
    compressedStrictly,
    twoPartCompressedStrictly,
    levinWorkPenalty,
  }
}

/**
 * Strict two-part Elias-gamma MDL skill-promotion gate:
 * - Rejects empty (`block.length === 0`) and bloated 1-step wrappers (`block.length < 2`).
 * - When `observedRepeatCount >= 2n`, enforces strict unconditional Kraft-McMillan two-part MDL compression:
 *   `framingBits + computeLibraryEntryBits(block.length, actionBits) + computeSpecialistBits(repeat(k, call(idx)), actionBits) < computeFlatSequenceBits(k * block.length, actionBits)`
 *   where `framingBits = nextSkillIndex === 0 ? 2n : 1n` (`1` continuation bit + `1` stop bit on the first entry).
 *   (For example, at `actionBits = 2`: `d = 2, k = 2` gives `13 + 8 = 21 >= 16` -> REJECTED;
 *    `d = 3, k = 3` gives `19 + 10 = 29 < 36` -> ACCEPTED.)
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
    const framingBits = nextSkillIndex === 0 ? 2n : 1n
    const entryBits = framingBits + computeLibraryEntryBits(blockLength, actionBits)
    const repeatCallAst: SpecialistAst<A> = {
      kind: 'repeat',
      count: observedRepeatCount,
      body: { kind: 'call', skillIndex: nextSkillIndex },
    }
    const callProgramBits = computeSpecialistBits(repeatCallAst, actionBits)
    const flatTraceBits = computeFlatSequenceBits(blockLength * observedRepeatCount, actionBits)
    return entryBits + callProgramBits < flatTraceBits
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
 * 5. Optional strict MDL compression gate (`specialistBits < flatBits`, or two-part when
 *    `requireStrictTwoPartMdl` is set)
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
    readonly requireStrictTwoPartMdl?: boolean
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

  const flatBits = computeFlatSequenceBits(BigInt(expandedPlan.length), options.actionBits)
  if (options.requireStrictMdlCompression === true && specialistBits >= flatBits) {
    return {
      valid: false,
      rejectedReason: 'failed_mdl_compression',
      specialistBits,
      plan: expandedPlan,
      finalState: verified.finalState,
      totalCost: verified.totalCost,
    }
  }
  if (options.requireStrictTwoPartMdl === true) {
    const libBits = computeLibraryBits(library, options.actionBits)
    if (libBits + specialistBits >= flatBits) {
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
 * 2. Bounded Bottom-Up Levin-MDL Compositional Program Synthesizer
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
  candidateBudget: bigint,
): readonly RankedAstCandidate<A>[] {
  // Exact Elias-gamma bit-bounded enumeration: compute feasible `k` upper bounds BEFORE
  // looping and check `bits <= maxDescriptionBits` BEFORE allocating AST nodes, capping
  // stored candidate generation cleanly so huge `maxRepeat` or `libraryCount` cannot blow up.
  const maxStoredCandidates = candidateBudget * 4n
  const candidates: RankedAstCandidate<A>[] = []
  let tieOrder = 0

  const canPushMore = (): boolean => BigInt(candidates.length) < maxStoredCandidates

  const callBitsBySkill: bigint[] = []
  for (let skillIndex = 0; skillIndex < libraryCount; skillIndex += 1) {
    callBitsBySkill.push(2n + eliasGammaBits(BigInt(skillIndex)))
  }
  const atomBits = 2n + actionBits

  // Depth 0: single library calls `call(i)` and single atoms `atom(a)`
  for (let skillIndex = 0; skillIndex < libraryCount && canPushMore(); skillIndex += 1) {
    const bits = callBitsBySkill[skillIndex]!
    if (bits <= maxDescriptionBits) {
      candidates.push({ ast: { kind: 'call', skillIndex }, bits, depth: 0, tieOrder })
      tieOrder += 1
    }
  }
  if (atomBits <= maxDescriptionBits) {
    for (let actionIndex = 0; actionIndex < initialActions.length && canPushMore(); actionIndex += 1) {
      candidates.push({
        ast: { kind: 'atom', action: initialActions[actionIndex]! },
        bits: atomBits,
        depth: 0,
        tieOrder,
      })
      tieOrder += 1
    }
  }

  // Depth 1: `repeat(k, call(i))`, `seq(call(i), call(j))`, `repeat(k, atom(a))`
  for (let skillIndex = 0; skillIndex < libraryCount && canPushMore(); skillIndex += 1) {
    const bodyBits = callBitsBySkill[skillIndex]!
    const feasibleK = maxFeasibleEliasGammaArg(maxDescriptionBits - 2n - bodyBits, maxRepeat)
    for (let count = 2n; count <= feasibleK && canPushMore(); count += 1n) {
      const bits = 2n + eliasGammaBits(count) + bodyBits
      if (bits <= maxDescriptionBits) {
        candidates.push({
          ast: { kind: 'repeat', count, body: { kind: 'call', skillIndex } },
          bits,
          depth: 1,
          tieOrder,
        })
        tieOrder += 1
      }
    }
  }
  for (let leftIndex = 0; leftIndex < libraryCount && canPushMore(); leftIndex += 1) {
    const leftBits = callBitsBySkill[leftIndex]!
    for (let rightIndex = 0; rightIndex < libraryCount && canPushMore(); rightIndex += 1) {
      const bits = 2n + leftBits + callBitsBySkill[rightIndex]!
      if (bits <= maxDescriptionBits) {
        candidates.push({
          ast: {
            kind: 'seq',
            left: { kind: 'call', skillIndex: leftIndex },
            right: { kind: 'call', skillIndex: rightIndex },
          },
          bits,
          depth: 1,
          tieOrder,
        })
        tieOrder += 1
      }
    }
  }
  const feasibleAtomK = maxFeasibleEliasGammaArg(maxDescriptionBits - 2n - atomBits, maxRepeat)
  for (let count = 2n; count <= feasibleAtomK && canPushMore(); count += 1n) {
    const bits = 2n + eliasGammaBits(count) + atomBits
    if (bits <= maxDescriptionBits) {
      for (let actionIndex = 0; actionIndex < initialActions.length && canPushMore(); actionIndex += 1) {
        candidates.push({
          ast: { kind: 'repeat', count, body: { kind: 'atom', action: initialActions[actionIndex]! } },
          bits,
          depth: 1,
          tieOrder,
        })
        tieOrder += 1
      }
    }
  }

  // Depth 2: composed repeats + tails and dual-skill repeat compositions
  for (let leftIndex = 0; leftIndex < libraryCount && canPushMore(); leftIndex += 1) {
    const leftBits = callBitsBySkill[leftIndex]!
    for (let rightIndex = 0; rightIndex < libraryCount && canPushMore(); rightIndex += 1) {
      const rightBits = callBitsBySkill[rightIndex]!

      // seq(repeat(k, call(i)), call(j)) and seq(call(i), repeat(k, call(j))): both have
      // overhead `2 (seq) + 2 (repeat) + leftBits + rightBits`
      const singleRepOverhead = 4n + leftBits + rightBits
      const feasibleSingleK = maxFeasibleEliasGammaArg(
        maxDescriptionBits - singleRepOverhead,
        maxRepeat,
      )
      for (let count = 2n; count <= feasibleSingleK && canPushMore(); count += 1n) {
        const bits = singleRepOverhead + eliasGammaBits(count)
        if (bits <= maxDescriptionBits) {
          candidates.push({
            ast: {
              kind: 'seq',
              left: { kind: 'repeat', count, body: { kind: 'call', skillIndex: leftIndex } },
              right: { kind: 'call', skillIndex: rightIndex },
            },
            bits,
            depth: 2,
            tieOrder,
          })
          tieOrder += 1
          if (canPushMore()) {
            candidates.push({
              ast: {
                kind: 'seq',
                left: { kind: 'call', skillIndex: leftIndex },
                right: { kind: 'repeat', count, body: { kind: 'call', skillIndex: rightIndex } },
              },
              bits,
              depth: 2,
              tieOrder,
            })
            tieOrder += 1
          }
          if (canPushMore()) {
            candidates.push({
              ast: {
                kind: 'repeat',
                count,
                body: {
                  kind: 'seq',
                  left: { kind: 'call', skillIndex: leftIndex },
                  right: { kind: 'call', skillIndex: rightIndex },
                },
              },
              bits,
              depth: 2,
              tieOrder,
            })
            tieOrder += 1
          }
        }
      }

      // seq(repeat(k1, call(i)), repeat(k2, call(j))): overhead = 2 (seq) + 2 + left + 2 + right
      const dualRepOverhead = 6n + leftBits + rightBits
      // Smallest k2 >= 2 costs eliasGammaBits(2) = 3 bits
      const feasibleK1 = maxFeasibleEliasGammaArg(
        maxDescriptionBits - dualRepOverhead - 3n,
        maxRepeat,
      )
      for (let leftCount = 2n; leftCount <= feasibleK1 && canPushMore(); leftCount += 1n) {
        const leftGamma = eliasGammaBits(leftCount)
        const feasibleK2 = maxFeasibleEliasGammaArg(
          maxDescriptionBits - dualRepOverhead - leftGamma,
          maxRepeat,
        )
        for (let rightCount = 2n; rightCount <= feasibleK2 && canPushMore(); rightCount += 1n) {
          const bits = dualRepOverhead + leftGamma + eliasGammaBits(rightCount)
          if (bits <= maxDescriptionBits) {
            candidates.push({
              ast: {
                kind: 'seq',
                left: { kind: 'repeat', count: leftCount, body: { kind: 'call', skillIndex: leftIndex } },
                right: { kind: 'repeat', count: rightCount, body: { kind: 'call', skillIndex: rightIndex } },
              },
              bits,
              depth: 2,
              tieOrder,
            })
            tieOrder += 1
          }
        }
      }
    }
  }

  // Exact Levin-MDL ordering: ascending call-site description length `bits`, then `depth`, then `tieOrder`.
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
 * Enumerates AST compositions over `options.library` in strict ascending Elias-gamma
 * call-site bit order (`computeSpecialistBits`), verifying every candidate via
 * `verifyPlanOnProblem` (`O(metaCandidatesChecked * horizon)` live rollouts, `0` object-level
 * graph search expansions) and enforcing optional `certifiedOptimalCost`.
 *
 * If no library composition solves `problem` and `allowObjectFallback !== false`, invokes
 * `solveUniversalProblem` to discover an exact shortest primitive trace, checks for periodic
 * block factoring via `discoverPeriodicBlockDecomposition`, and proposes a reusable base block
 * strictly gated by two-part Elias-gamma `passesSkillPromotionMdlGate`.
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
  const libraryDefinitionBits = computeLibraryBits(libraryActions, options.actionBits)
  const initialActions = problem.actionsFor(problem.initialState)

  const candidates = enumerateCompositionalCandidates(
    options.library.length,
    initialActions,
    options.actionBits,
    options.maxDescriptionBits,
    options.maxRepeat,
    options.candidateBudget,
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
        libraryDefinitionBits,
      )
      return {
        status: 'synthesized',
        ast: candidate.ast,
        plan: verification.plan,
        finalState: verification.finalState,
        totalCost: verification.totalCost,
        callSiteBits: report.callSiteBits,
        specialistBits: report.callSiteBits,
        libraryDefinitionBits: report.libraryDefinitionBits,
        totalTwoPartMdlBits: report.totalTwoPartMdlBits,
        flatBits: report.flatBits,
        bitsSaved: report.bitsSaved,
        twoPartBitsSaved: report.twoPartBitsSaved,
        compressedStrictly: report.compressedStrictly,
        twoPartCompressedStrictly: report.twoPartCompressedStrictly,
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
  const callSiteBits =
    flatAst !== undefined ? computeSpecialistBits(flatAst, options.actionBits) : 1n
  const report = computeLevinMdlReport(
    callSiteBits,
    BigInt(fallback.actions.length),
    options.actionBits,
    metaCandidatesChecked + fallback.expansions,
    libraryDefinitionBits,
  )

  return {
    status: 'fallback_solved',
    ast: flatAst,
    plan: fallback.actions,
    finalState: fallback.finalState,
    totalCost: fallback.totalCost,
    callSiteBits: report.callSiteBits,
    specialistBits: report.callSiteBits,
    libraryDefinitionBits: report.libraryDefinitionBits,
    totalTwoPartMdlBits: report.totalTwoPartMdlBits,
    flatBits: report.flatBits,
    bitsSaved: report.bitsSaved,
    twoPartBitsSaved: report.twoPartBitsSaved,
    compressedStrictly: report.compressedStrictly,
    twoPartCompressedStrictly: report.twoPartCompressedStrictly,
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
  readonly callSiteBits: bigint
  readonly compressedBits: bigint
  readonly libraryDefinitionBits: bigint
  readonly totalTwoPartMdlBits: bigint
  readonly bitsSaved: bigint
  readonly twoPartBitsSaved: bigint
  readonly compressedStrictly: boolean
  readonly twoPartCompressedStrictly: boolean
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
 * 3. Bounded Elias-gamma Levin-MDL compositional synthesis (`O(metaCandidates * horizon)` live
 *    rollouts at `0` object-level graph search expansions) with fallback to `solveUniversalProblem`
 *    and strict two-part MDL promotion gating.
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
   * Manually inspect or promote a candidate block through the exact two-part Elias-gamma MDL
   * promotion gate (rejecting empty blocks, bloated 1-step wrappers, non-compressing periodic
   * blocks, and duplicates).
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
      definitionBits: computeLibraryEntryBits(BigInt(block.length), actionBits),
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
   * 2. Run bottom-up Elias-gamma compositional synthesis over promoted skills (`0` object
   *    search expansions, `O(metaCandidates * horizon)` live legality/goal rollouts).
   * 3. On fallback solve, factor periodic blocks and promote new skills passing the two-part
   *    MDL gate, honestly reporting both `callSiteBits` and `totalTwoPartMdlBits`.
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
      const libraryArrays = this.getLibraryActionArrays()
      const check = verifySpecialistCandidateOnProblem(
        request.problem,
        libraryArrays,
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
        const libraryDefinitionBits = computeLibraryBits(libraryArrays, request.actionBits)
        const report = computeLevinMdlReport(
          check.specialistBits,
          BigInt(check.plan.length),
          request.actionBits,
          1n,
          libraryDefinitionBits,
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
          callSiteBits: report.callSiteBits,
          compressedBits: report.callSiteBits,
          libraryDefinitionBits: report.libraryDefinitionBits,
          totalTwoPartMdlBits: report.totalTwoPartMdlBits,
          bitsSaved: report.bitsSaved,
          twoPartBitsSaved: report.twoPartBitsSaved,
          compressedStrictly: report.compressedStrictly,
          twoPartCompressedStrictly: report.twoPartCompressedStrictly,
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
      const libraryDefinitionBits = computeLibraryBits(this.getLibraryActionArrays(), request.actionBits)
      const telemetry: CurriculumStageTelemetry = {
        stage,
        familySignature: request.familySignature,
        solved: false,
        horizon: 0n,
        totalCost: 0n,
        objectSearchExpansions: synth.objectSearchExpansions,
        metaCandidatesChecked: synth.metaCandidatesChecked,
        flatBits: 0n,
        callSiteBits: 0n,
        compressedBits: 0n,
        libraryDefinitionBits,
        totalTwoPartMdlBits: libraryDefinitionBits,
        bitsSaved: 0n,
        twoPartBitsSaved: 0n,
        compressedStrictly: false,
        twoPartCompressedStrictly: false,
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

    if (synth.status === 'synthesized' && synth.ast !== undefined && synth.callSiteBits !== undefined) {
      this.totalSynthesizedHits += 1n
      this.touchOrCacheFamily(request.familySignature, synth.ast, synth.callSiteBits)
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
        callSiteBits: report.callSiteBits,
        compressedBits: report.callSiteBits,
        libraryDefinitionBits: report.libraryDefinitionBits,
        totalTwoPartMdlBits: report.totalTwoPartMdlBits,
        bitsSaved: report.bitsSaved,
        twoPartBitsSaved: report.twoPartBitsSaved,
        compressedStrictly: report.compressedStrictly,
        twoPartCompressedStrictly: report.twoPartCompressedStrictly,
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
    } else if (
      finalAst !== undefined &&
      synth.callSiteBits !== undefined &&
      synth.callSiteBits <= request.maxDescriptionBits
    ) {
      this.touchOrCacheFamily(request.familySignature, finalAst, synth.callSiteBits)
    }

    const finalBits =
      finalAst !== undefined ? computeSpecialistBits(finalAst, request.actionBits) : 1n
    const updatedLibraryBits = computeLibraryBits(this.getLibraryActionArrays(), request.actionBits)
    const report = computeLevinMdlReport(
      finalBits,
      BigInt(synth.plan.length),
      request.actionBits,
      synth.metaCandidatesChecked + synth.objectSearchExpansions,
      updatedLibraryBits,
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
      callSiteBits: report.callSiteBits,
      compressedBits: report.callSiteBits,
      libraryDefinitionBits: report.libraryDefinitionBits,
      totalTwoPartMdlBits: report.totalTwoPartMdlBits,
      bitsSaved: report.bitsSaved,
      twoPartBitsSaved: report.twoPartBitsSaved,
      compressedStrictly: report.compressedStrictly,
      twoPartCompressedStrictly: report.twoPartCompressedStrictly,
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
