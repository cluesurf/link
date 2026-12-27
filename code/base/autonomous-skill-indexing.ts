/**
 * Autonomous Signature-Indexed Skill Retrieval, Honest Multi-Skill Cost Bounds,
 * Multi-Slot Parameter Binding, and Minimal Sub-Skill Blame Localization
 * (Link Theory - Theorem 31)
 *
 * Pure-discrete, 100% deterministic TypeScript realization mirroring
 * `code/proof/Link/AutonomousSkillIndexingAndBlame.lean`:
 *
 * 1. Zero-`familyId` Structural Problem Signatures (`extractStructuralProblemSignature`,
 *    `computeLeanStructuralSignature`):
 *    - Derives canonical `bigint` structural signatures directly from initial observation,
 *      action alphabet, legal action mask, and bounded safe transition sketch with zero
 *      manual `familyId` labels.
 * 2. Self-Balancing Deterministic AVL Skill Index (`BalancedSkillIndex<V>`):
 *    - Exact `bigint` height, node count, and comparison step metering (`lookupSteps <= height + 1n`),
 *    - Deterministic AVL rotations on `insert` and `remove` plus `verifyInvariants()` and
 *      `buildCompleteBalancedIndex` matching Lean's `balancedIndex` (`2^h - 1` nodes, `<= h + 1` steps).
 * 3. Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Checker
 *    (`computeHonestMultiSkillBatchCost`):
 *    - Exact `bigint` billing matching Lean Theorem 31 (`rawBatchCost`, `honestIndexedBatchCost`,
 *      `linearScanBatchCost`), proving both the indexed win regime and the linear-scan bloat
 *      converse (`rawBatchCost < linearScanBatchCost`).
 * 4. Automatic Multi-Slot Parameter Binding (`bindMultiSlotTemplateArguments`):
 *    - Discovers concrete `param(0)..param(r-1)` bindings automatically from legal safe transitions
 *      over arbitrary `BranchSkillExpr` templates (including `seq`, `call`, `if_obs`, `while_fuel`)
 *      with zero caller-supplied `candidateParameterArguments`, followed by live verification via
 *      `executeBranchSkill`.
 * 5. Minimal Sub-Skill Blame Localization (`localizeTwoStageCompositeBlame`,
 *    `localizeCompositeSkillBlame`):
 *    - Pinpoints the exact failing stage(s) in a composite pipeline against decidable stage
 *      postconditions, preserving healthy prefix/sibling sub-skills instead of whole-chain eviction.
 *
 * Zero floating-point numbers, zero `Math.*`, zero PRNGs, zero wall-clock calls, zero external imports.
 */

import {
  type BranchSkillExecutionResult,
  type BranchSkillExpr,
  canonicalValueKey,
  executeBranchSkill,
} from './branching-parameterized-skills'
import {
  type UniversalDiscreteProblem,
} from './universal-solver'
import {
  type JointCostWeights,
} from './untrusted-proposer-firewall'

/* ============================================================================
 * 1. Zero-`familyId` Structural Problem Signatures
 * ========================================================================== */

const SIGNATURE_MODULUS = (1n << 127n) - 1n

/**
 * Pure-`bigint` polynomial digest step matching Lean's `digestStep acc val = acc * 131 + val + 1`.
 */
export function leanDigestStep(acc: bigint, value: bigint): bigint {
  if (acc < 0n || value < 0n) {
    throw new RangeError('leanDigestStep requires non-negative bigint inputs')
  }
  return acc * 131n + value + 1n
}

/**
 * Bounded modular polynomial digest step for unbounded string/structural payloads so
 * arbitrary problem signatures stay compact while remaining 100% deterministic.
 */
function modularDigestStep(acc: bigint, value: bigint): bigint {
  return (acc * 131n + value + 1n) % SIGNATURE_MODULUS
}

function hashStringToBigInt(text: string): bigint {
  let acc = 17n
  acc = modularDigestStep(acc, BigInt(text.length))
  for (let i = 0; i < text.length; i += 1) {
    acc = modularDigestStep(acc, BigInt(text.charCodeAt(i)))
  }
  return acc
}

/**
 * Exact mirror of Lean's `structuralSignature`:
 * `digestStep (digestStep 41 obsCode) (digestStep actionCount legalMask)`.
 */
export function computeLeanStructuralSignature(
  observationCode: bigint,
  actionCount: bigint,
  legalMask: bigint,
): bigint {
  if (observationCode < 0n || actionCount < 0n || legalMask < 0n) {
    throw new RangeError('computeLeanStructuralSignature requires non-negative bigint inputs')
  }
  return leanDigestStep(
    leanDigestStep(41n, observationCode),
    leanDigestStep(actionCount, legalMask),
  )
}

export interface StructuralSignatureRequest<S, O, A> {
  readonly problem: UniversalDiscreteProblem<S, A>
  readonly observe: (state: S) => O
  readonly isActionSafe?: (state: S, action: A) => boolean
  readonly includeTransitionSketch?: boolean
}

export interface StructuralProblemSignature {
  readonly signatureKey: bigint
  readonly observationKey: string
  readonly actionCount: bigint
  readonly legalActionCount: bigint
  readonly legalMask: bigint
  readonly canonicalSummary: string
}

/**
 * Derives a canonical structural `bigint` signature directly from observable problem
 * structure (initial observation, sorted action alphabet, legal action bitmask, and
 * optional safe 1-step transition sketch) with ZERO manual `familyId`.
 */
export function extractStructuralProblemSignature<S, O, A>(
  request: StructuralSignatureRequest<S, O, A>,
): StructuralProblemSignature {
  const { problem, observe, isActionSafe, includeTransitionSketch = true } = request
  const startState = problem.initialState
  const startViable = problem.isViable ? problem.isViable(startState) : true
  const observationKey = canonicalValueKey(observe(startState))
  const startDesired = startViable && problem.isGoal(startState)
  const rawActions = startViable ? problem.actionsFor(startState) : []

  const indexedActions = rawActions.map((action, index) => ({
    action,
    key: problem.encodeAction ? problem.encodeAction(action) : canonicalValueKey(action),
    index,
  }))
  indexedActions.sort((left, right) => {
    if (left.key < right.key) return -1
    if (left.key > right.key) return 1
    return left.index - right.index
  })

  let legalMask = 0n
  let legalActionCount = 0n
  const transitionParts: string[] = []

  if (startViable) {
    for (let i = 0; i < indexedActions.length; i += 1) {
      const entry = indexedActions[i]!
      const safe = isActionSafe ? isActionSafe(startState, entry.action) : true
      let nextState: S | null = null
      if (safe) {
        const transition = problem.step(startState, entry.action)
        if (transition !== undefined && transition !== null && transition.cost >= 0n) {
          const viable = problem.isViable ? problem.isViable(transition.nextState) : true
          if (viable) {
            nextState = transition.nextState
          }
        }
      }
      const isLegal = nextState !== null
      legalMask = legalMask * 2n + (isLegal ? 1n : 0n)
      if (isLegal && nextState !== null) {
        legalActionCount += 1n
        if (includeTransitionSketch) {
          const nextObsKey = canonicalValueKey(observe(nextState))
          const nextGoal = problem.isGoal(nextState) ? '1' : '0'
          transitionParts.push(`${entry.key}->${nextObsKey}:${nextGoal}`)
        }
      }
    }
  }

  const alphabetPart = indexedActions.map((entry) => entry.key).join(',')
  const sketchPart = includeTransitionSketch ? transitionParts.join(';') : ''
  const canonicalSummary = [
    `viable=${startViable ? '1' : '0'}`,
    `obs=${observationKey}`,
    `goal=${startDesired ? '1' : '0'}`,
    `alpha=[${alphabetPart}]`,
    `mask=${legalMask.toString(16)}`,
    `sketch=[${sketchPart}]`,
  ].join('|')

  let sig = modularDigestStep(41n, hashStringToBigInt(observationKey))
  sig = modularDigestStep(sig, startViable ? 1n : 0n)
  sig = modularDigestStep(sig, startDesired ? 1n : 0n)
  sig = modularDigestStep(sig, BigInt(indexedActions.length))
  sig = modularDigestStep(sig, legalMask % SIGNATURE_MODULUS)
  sig = modularDigestStep(sig, hashStringToBigInt(alphabetPart))
  if (includeTransitionSketch) {
    sig = modularDigestStep(sig, hashStringToBigInt(sketchPart))
  }
  // Ensure positive non-zero signature key
  const signatureKey = sig === 0n ? 1n : sig

  return {
    signatureKey,
    observationKey,
    actionCount: BigInt(indexedActions.length),
    legalActionCount,
    legalMask,
    canonicalSummary,
  }
}

/* ============================================================================
 * 2. Self-Balancing Deterministic AVL Skill Index (`O(log K)` Lookup)
 * ========================================================================== */

interface AvlNode<V> {
  readonly key: bigint
  readonly value: V
  readonly height: bigint
  readonly left: AvlNode<V> | null
  readonly right: AvlNode<V> | null
}

function nodeHeight<V>(node: AvlNode<V> | null): bigint {
  return node === null ? 0n : node.height
}

function maxBigInt(left: bigint, right: bigint): bigint {
  return left >= right ? left : right
}

function makeAvlNode<V>(
  key: bigint,
  value: V,
  left: AvlNode<V> | null,
  right: AvlNode<V> | null,
): AvlNode<V> {
  return {
    key,
    value,
    height: 1n + maxBigInt(nodeHeight(left), nodeHeight(right)),
    left,
    right,
  }
}

function balanceFactor<V>(node: AvlNode<V> | null): bigint {
  if (node === null) {
    return 0n
  }
  return nodeHeight(node.left) - nodeHeight(node.right)
}

function rotateRight<V>(y: AvlNode<V>): AvlNode<V> {
  const x = y.left!
  const t2 = x.right
  const newY = makeAvlNode(y.key, y.value, t2, y.right)
  return makeAvlNode(x.key, x.value, x.left, newY)
}

function rotateLeft<V>(x: AvlNode<V>): AvlNode<V> {
  const y = x.right!
  const t2 = y.left
  const newX = makeAvlNode(x.key, x.value, x.left, t2)
  return makeAvlNode(y.key, y.value, newX, y.right)
}

function rebalance<V>(node: AvlNode<V>): AvlNode<V> {
  const bf = balanceFactor(node)
  if (bf > 1n) {
    const leftChild = node.left!
    if (balanceFactor(leftChild) < 0n) {
      const rotatedLeft = rotateLeft(leftChild)
      return rotateRight(makeAvlNode(node.key, node.value, rotatedLeft, node.right))
    }
    return rotateRight(node)
  }
  if (bf < -1n) {
    const rightChild = node.right!
    if (balanceFactor(rightChild) > 0n) {
      const rotatedRight = rotateRight(rightChild)
      return rotateLeft(makeAvlNode(node.key, node.value, node.left, rotatedRight))
    }
    return rotateLeft(node)
  }
  return node
}

function insertAvlNode<V>(
  node: AvlNode<V> | null,
  key: bigint,
  value: V,
): { readonly node: AvlNode<V>; readonly replaced: boolean } {
  if (node === null) {
    return { node: makeAvlNode(key, value, null, null), replaced: false }
  }
  if (key === node.key) {
    return { node: makeAvlNode(node.key, value, node.left, node.right), replaced: true }
  }
  if (key < node.key) {
    const inserted = insertAvlNode(node.left, key, value)
    return {
      node: rebalance(makeAvlNode(node.key, node.value, inserted.node, node.right)),
      replaced: inserted.replaced,
    }
  }
  const inserted = insertAvlNode(node.right, key, value)
  return {
    node: rebalance(makeAvlNode(node.key, node.value, node.left, inserted.node)),
    replaced: inserted.replaced,
  }
}

function findMinAvlNode<V>(node: AvlNode<V>): AvlNode<V> {
  let current = node
  while (current.left !== null) {
    current = current.left
  }
  return current
}

function removeAvlNode<V>(
  node: AvlNode<V> | null,
  key: bigint,
): { readonly node: AvlNode<V> | null; readonly removed: boolean; readonly removedValue: V | undefined } {
  if (node === null) {
    return { node: null, removed: false, removedValue: undefined }
  }
  if (key < node.key) {
    const result = removeAvlNode(node.left, key)
    if (!result.removed) {
      return { node, removed: false, removedValue: undefined }
    }
    return {
      node: rebalance(makeAvlNode(node.key, node.value, result.node, node.right)),
      removed: true,
      removedValue: result.removedValue,
    }
  }
  if (key > node.key) {
    const result = removeAvlNode(node.right, key)
    if (!result.removed) {
      return { node, removed: false, removedValue: undefined }
    }
    return {
      node: rebalance(makeAvlNode(node.key, node.value, node.left, result.node)),
      removed: true,
      removedValue: result.removedValue,
    }
  }
  // Found node to remove
  const removedValue = node.value
  if (node.left === null) {
    return { node: node.right, removed: true, removedValue }
  }
  if (node.right === null) {
    return { node: node.left, removed: true, removedValue }
  }
  const successor = findMinAvlNode(node.right)
  const prunedRight = removeAvlNode(node.right, successor.key)
  return {
    node: rebalance(makeAvlNode(successor.key, successor.value, node.left, prunedRight.node)),
    removed: true,
    removedValue,
  }
}

function verifyAvlSubtree<V>(
  node: AvlNode<V> | null,
  minExclusive: bigint | null,
  maxExclusive: bigint | null,
): { readonly valid: boolean; readonly computedHeight: bigint; readonly computedCount: bigint } {
  if (node === null) {
    return { valid: true, computedHeight: 0n, computedCount: 0n }
  }
  if (minExclusive !== null && node.key <= minExclusive) {
    return { valid: false, computedHeight: 0n, computedCount: 0n }
  }
  if (maxExclusive !== null && node.key >= maxExclusive) {
    return { valid: false, computedHeight: 0n, computedCount: 0n }
  }
  const leftCheck = verifyAvlSubtree(node.left, minExclusive, node.key)
  if (!leftCheck.valid) {
    return leftCheck
  }
  const rightCheck = verifyAvlSubtree(node.right, node.key, maxExclusive)
  if (!rightCheck.valid) {
    return rightCheck
  }
  const expectedHeight = 1n + maxBigInt(leftCheck.computedHeight, rightCheck.computedHeight)
  const diff = leftCheck.computedHeight - rightCheck.computedHeight
  if (node.height !== expectedHeight || diff < -1n || diff > 1n) {
    return { valid: false, computedHeight: expectedHeight, computedCount: 0n }
  }
  return {
    valid: true,
    computedHeight: expectedHeight,
    computedCount: 1n + leftCheck.computedCount + rightCheck.computedCount,
  }
}

export interface BalancedIndexLookupResult<V> {
  readonly found: boolean
  readonly value: V | undefined
  readonly lookupSteps: bigint
  readonly treeHeight: bigint
  readonly nodeCount: bigint
}

export interface BalancedIndexMutationResult {
  readonly changed: boolean
  readonly treeHeight: bigint
  readonly nodeCount: bigint
}

export interface BalancedIndexInvariantReport {
  readonly validBstAndAvl: boolean
  readonly treeHeight: bigint
  readonly nodeCount: bigint
}

/**
 * Deterministic, self-balancing AVL binary search tree indexing skills by canonical
 * `bigint` structural signatures with exact `bigint` lookup step metering (`<= height + 1n`).
 */
export class BalancedSkillIndex<V> {
  private topNode: AvlNode<V> | null = null
  private count: bigint = 0n

  get nodeCount(): bigint {
    return this.count
  }

  get height(): bigint {
    return nodeHeight(this.topNode)
  }

  insert(signatureKey: bigint, value: V): BalancedIndexMutationResult {
    const inserted = insertAvlNode(this.topNode, signatureKey, value)
    this.topNode = inserted.node
    if (!inserted.replaced) {
      this.count += 1n
    }
    return {
      changed: !inserted.replaced,
      treeHeight: this.height,
      nodeCount: this.count,
    }
  }

  lookup(signatureKey: bigint): BalancedIndexLookupResult<V> {
    let current = this.topNode
    let steps = 0n
    while (current !== null) {
      steps += 1n
      if (signatureKey === current.key) {
        return {
          found: true,
          value: current.value,
          lookupSteps: steps,
          treeHeight: this.height,
          nodeCount: this.count,
        }
      }
      if (signatureKey < current.key) {
        current = current.left
      } else {
        current = current.right
      }
    }
    // Mirror Lean's `indexLookupSteps .leaf _ = 1`: charge 1 step for reaching the empty leaf
    steps += 1n
    return {
      found: false,
      value: undefined,
      lookupSteps: steps,
      treeHeight: this.height,
      nodeCount: this.count,
    }
  }

  remove(signatureKey: bigint): BalancedIndexMutationResult & { readonly removedValue: V | undefined } {
    const result = removeAvlNode(this.topNode, signatureKey)
    this.topNode = result.node
    if (result.removed) {
      this.count -= 1n
    }
    return {
      changed: result.removed,
      removedValue: result.removedValue,
      treeHeight: this.height,
      nodeCount: this.count,
    }
  }

  entriesInOrder(): readonly (readonly [bigint, V])[] {
    const out: [bigint, V][] = []
    const stack: AvlNode<V>[] = []
    let current = this.topNode
    while (current !== null || stack.length > 0) {
      while (current !== null) {
        stack.push(current)
        current = current.left
      }
      const next = stack.pop()!
      out.push([next.key, next.value])
      current = next.right
    }
    return out
  }

  verifyInvariants(): BalancedIndexInvariantReport {
    const report = verifyAvlSubtree(this.topNode, null, null)
    return {
      validBstAndAvl: report.valid && report.computedCount === this.count,
      treeHeight: report.computedHeight,
      nodeCount: report.computedCount,
    }
  }
}

/**
 * Constructs a complete balanced index of height `h` containing all `2^h - 1` keys
 * `1n .. (2^h - 1n)`, mirroring Lean's `balancedIndex`.
 */
export function buildCompleteBalancedIndex<V>(
  height: bigint,
  valueForKey: (key: bigint) => V,
): BalancedSkillIndex<V> {
  if (height < 0n || height > 20n) {
    throw new RangeError('buildCompleteBalancedIndex requires 0 <= height <= 20')
  }
  const index = new BalancedSkillIndex<V>()
  const total = (1n << height) - 1n
  if (total < 1n) {
    return index
  }
  // Level-order (BFS) median insertion fills every depth symmetrically, yielding exact height `h`
  const queue: [bigint, bigint][] = [[1n, total]]
  let head = 0
  while (head < queue.length) {
    const [lo, hi] = queue[head]!
    head += 1
    if (lo > hi) {
      continue
    }
    const mid = (lo + hi) >> 1n
    index.insert(mid, valueForKey(mid))
    if (lo <= mid - 1n) {
      queue.push([lo, mid - 1n])
    }
    if (mid + 1n <= hi) {
      queue.push([mid + 1n, hi])
    }
  }
  return index
}

/* ============================================================================
 * 3. Honest Multi-Skill Amortized Cost Accounting & Bloat Break-Even Checker
 * ========================================================================== */

export interface HonestMultiSkillCostInput {
  readonly weights: JointCostWeights
  readonly taskCount: bigint
  readonly tokensPerCall: bigint
  readonly planSteps: bigint
  readonly screenSteps: bigint
  readonly lookupSteps: bigint
  readonly librarySize: bigint
}

export interface HonestMultiSkillCostReport {
  readonly oraclePerTaskCost: bigint
  readonly rawBatchCost: bigint
  readonly honestIndexedBatchCost: bigint
  readonly linearScanBatchCost: bigint
  readonly indexedBeatsRaw: boolean
  readonly linearScanLosesToRaw: boolean
  readonly indexedBeatsLinearScan: boolean
  readonly indexedSavingsVsRaw: bigint
  readonly linearScanPenaltyVsRaw: bigint
  readonly bloatBreakEvenLibrarySize: bigint | null
  readonly indexedMinBatchSizeToBeatRaw: bigint | null
}

/**
 * Exact `bigint` multi-skill amortized cost accounting matching Lean Theorem 31
 * (`honestIndexedBatchCost`, `rawBatchCost`, `linearScanBatchCost`) bit-for-bit.
 */
export function computeHonestMultiSkillBatchCost(
  input: HonestMultiSkillCostInput,
): HonestMultiSkillCostReport {
  const { weights, taskCount, tokensPerCall, planSteps, screenSteps, lookupSteps, librarySize } = input
  if (
    weights.oracleCallWeight < 0n ||
    weights.tokenWeight < 0n ||
    weights.localStepWeight < 0n ||
    taskCount < 1n ||
    tokensPerCall < 0n ||
    planSteps < 0n ||
    screenSteps < 0n ||
    lookupSteps < 0n ||
    librarySize < 0n
  ) {
    throw new RangeError('computeHonestMultiSkillBatchCost requires non-negative weights/counts and taskCount >= 1')
  }

  const oraclePerTaskCost = weights.oracleCallWeight + weights.tokenWeight * tokensPerCall
  const rawBatchCost = taskCount * (oraclePerTaskCost + weights.localStepWeight * planSteps)
  const honestIndexedBatchCost =
    oraclePerTaskCost +
    weights.localStepWeight * screenSteps +
    taskCount * (weights.localStepWeight * (lookupSteps + planSteps))
  const linearScanBatchCost =
    oraclePerTaskCost +
    weights.localStepWeight * screenSteps +
    taskCount * (weights.localStepWeight * (librarySize + planSteps))

  const indexedBeatsRaw = honestIndexedBatchCost < rawBatchCost
  const linearScanLosesToRaw = rawBatchCost < linearScanBatchCost
  const indexedBeatsLinearScan = honestIndexedBatchCost < linearScanBatchCost

  // Smallest integer libSize such that oraclePerTaskCost < localStepWeight * libSize
  const bloatBreakEvenLibrarySize =
    weights.localStepWeight === 0n
      ? null
      : oraclePerTaskCost / weights.localStepWeight + 1n

  // Exact smallest N >= 2 where localStepWeight * (screenSteps + lookupSteps) < (N - 1) * (oraclePerTaskCost - localStepWeight * lookupSteps)
  const lookupCost = weights.localStepWeight * lookupSteps
  const perRepeatSavings = oraclePerTaskCost - lookupCost
  let indexedMinBatchSizeToBeatRaw: bigint | null = null
  if (perRepeatSavings > 0n) {
    const taskOneOverhead = weights.localStepWeight * (screenSteps + lookupSteps)
    // Need (N - 1) * perRepeatSavings >= taskOneOverhead + 1
    const neededRepeats = taskOneOverhead / perRepeatSavings + 1n
    const candidateN = neededRepeats + 1n
    indexedMinBatchSizeToBeatRaw = candidateN < 2n ? 2n : candidateN
  }

  return {
    oraclePerTaskCost,
    rawBatchCost,
    honestIndexedBatchCost,
    linearScanBatchCost,
    indexedBeatsRaw,
    linearScanLosesToRaw,
    indexedBeatsLinearScan,
    indexedSavingsVsRaw: rawBatchCost - honestIndexedBatchCost,
    linearScanPenaltyVsRaw: linearScanBatchCost - rawBatchCost,
    bloatBreakEvenLibrarySize,
    indexedMinBatchSizeToBeatRaw,
  }
}

/* ============================================================================
 * 4. Automatic Multi-Slot Parameter Binding (`param(0) .. param(r-1)`)
 * ========================================================================== */

export interface MultiSlotBindingRequest<S, O, A> {
  readonly problem: UniversalDiscreteProblem<S, A>
  readonly observe: (state: S) => O
  readonly observationsEqual?: (left: O, right: O) => boolean
  readonly isActionSafe?: (state: S, action: A) => boolean
  readonly library: readonly BranchSkillExpr<NoInfer<O>, NoInfer<A>>[]
  readonly template: BranchSkillExpr<NoInfer<O>, NoInfer<A>>
  /**
   * Required parameter arity `r`: every slot `0 .. r - 1` must be reached and bound along
   * the winning execution trace (unused slots inside untaken `if_obs` branches are rejected
   * unless reached during execution).
   */
  readonly expectedParameterCount: number
  readonly maxCallDepth: bigint
  readonly maxTotalSteps: bigint
  readonly maxSearchExpansions: bigint
  readonly maxControlSteps?: bigint
}

export type MultiSlotBindingStatus =
  | 'bound'
  | 'no_binding_found'
  | 'expansion_budget_exhausted'
  | 'invalid_template'

export interface MultiSlotBindingResult<S, A> {
  readonly status: MultiSlotBindingStatus
  readonly boundArguments: readonly A[]
  readonly finalState: S
  readonly actionsExecuted: readonly A[]
  readonly totalCost: bigint
  readonly expansionsUsed: bigint
  readonly unsafeActionsSkipped: bigint
  readonly verifiedExecution: BranchSkillExecutionResult<S, A> | null
}

type ContinuationFrame<O, A> =
  | { readonly kind: 'expr'; readonly expr: BranchSkillExpr<O, A>; readonly callDepth: bigint }
  | {
      readonly kind: 'while_loop'
      readonly guardObservation: O
      readonly remainingIterations: bigint
      readonly body: BranchSkillExpr<O, A>
      readonly callDepth: bigint
    }
  | { readonly kind: 'while_progress_check'; readonly stepsBeforeBody: bigint }

interface BinderSearchState<S, O, A> {
  readonly state: S
  readonly frames: readonly ContinuationFrame<O, A>[]
  readonly bindings: ReadonlyMap<number, A>
  readonly stepsTaken: bigint
  readonly controlSteps: bigint
  readonly pendingParam?: {
    readonly slot: number
    readonly candidates: readonly A[]
    readonly nextCandidateIndex: number
    readonly restFrames: readonly ContinuationFrame<O, A>[]
  }
}

const MAX_TEMPLATE_VALIDATION_NODES = 100000

function isNonNegativeSafeInteger(value: unknown): value is number {
  return (
    typeof value === 'number' &&
    Number.isSafeInteger(value) &&
    value >= 0 &&
    !Object.is(value, -0)
  )
}

function defaultValuesEqual<T>(left: T, right: T): boolean {
  if (Object.is(left, right)) {
    return true
  }
  if (
    left !== null &&
    right !== null &&
    typeof left === 'object' &&
    typeof right === 'object'
  ) {
    try {
      return canonicalValueKey(left) === canonicalValueKey(right)
    } catch {
      return false
    }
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
    if (defaultValuesEqual(action, admissibleActions[index]!)) {
      return true
    }
  }
  return false
}

/**
 * Iterative heap-stack validator for `BranchSkillExpr` templates and reachable library
 * targets, fail-closed on null/non-object nodes, unknown AST kinds, invalid slots/indices,
 * negative/non-bigint loop fuel, or node-budget exhaustion (`100000` nodes).
 */
function validateTemplateSlots<O, A>(
  expr: BranchSkillExpr<O, A>,
  library: readonly BranchSkillExpr<O, A>[],
  expectedParameterCount: number,
  maxNodes: number = MAX_TEMPLATE_VALIDATION_NODES,
): boolean {
  if (!isNonNegativeSafeInteger(expectedParameterCount) || !Array.isArray(library)) {
    return false
  }
  const visitedExprs = new Set<unknown>()
  const stack: unknown[] = [expr]
  let visitedCount = 0

  while (stack.length > 0) {
    const rawNode = stack.pop()
    if (rawNode === null || typeof rawNode !== 'object') {
      return false
    }
    if (visitedExprs.has(rawNode)) {
      continue
    }
    visitedCount += 1
    if (visitedCount > maxNodes) {
      return false
    }
    visitedExprs.add(rawNode)

    const node = rawNode as BranchSkillExpr<O, A>
    switch (node.kind) {
      case 'atom':
        break
      case 'param':
        if (!isNonNegativeSafeInteger(node.slot) || node.slot >= expectedParameterCount) {
          return false
        }
        break
      case 'seq':
        stack.push(node.right, node.left)
        break
      case 'call':
        if (!isNonNegativeSafeInteger(node.skillIndex) || node.skillIndex >= library.length) {
          return false
        }
        stack.push(library[node.skillIndex])
        break
      case 'if_obs':
        stack.push(node.elseBranch, node.thenBranch)
        break
      case 'while_fuel':
        if (typeof node.maxIterations !== 'bigint' || node.maxIterations < 0n) {
          return false
        }
        stack.push(node.body)
        break
      default:
        return false
    }
  }
  return true
}

/**
 * Automatically discovers concrete `param(0) .. param(r-1)` bindings for any multi-slot
 * `BranchSkillExpr` template directly from legal safe transitions in `problem` with ZERO
 * caller-supplied `candidateParameterArguments`, then cross-verifies the binding with live
 * `executeBranchSkill`.
 *
 * Contract:
 * - Every slot `0 .. expectedParameterCount - 1` must be reached and bound along the winning
 *   execution trace (unused slots inside untaken `if_obs` branches are rejected unless reached).
 * - Uses an explicit heap-allocated DFS stack (zero call-stack recursion) with `while_progress_check`
 *   non-progressing-loop rejection matching `executeBranchSkill`.
 * - Enforces full `UniversalDiscreteProblem` step order (`isActionSafe` -> `actionsFor`
 *   admissibility -> `step` -> `cost >= 0n` -> `isViable`) and bills every candidate probe
 *   against `maxSearchExpansions`.
 */
export function bindMultiSlotTemplateArguments<S, O, A>(
  request: MultiSlotBindingRequest<S, O, A>,
): MultiSlotBindingResult<S, A> {
  const {
    problem,
    observe,
    observationsEqual = defaultValuesEqual,
    isActionSafe,
    library,
    template,
    expectedParameterCount,
    maxCallDepth,
    maxTotalSteps,
    maxSearchExpansions,
    maxControlSteps = maxTotalSteps * 16n + 64n,
  } = request

  if (maxCallDepth < 0n || maxTotalSteps < 0n || maxSearchExpansions < 1n || maxControlSteps < 1n) {
    throw new RangeError('bindMultiSlotTemplateArguments requires valid non-negative budgets and maxSearchExpansions >= 1')
  }

  if (!validateTemplateSlots(template, library, expectedParameterCount)) {
    return {
      status: 'invalid_template',
      boundArguments: [],
      finalState: problem.initialState,
      actionsExecuted: [],
      totalCost: 0n,
      expansionsUsed: 0n,
      unsafeActionsSkipped: 0n,
      verifiedExecution: null,
    }
  }

  const startViable = problem.isViable ? problem.isViable(problem.initialState) : true
  if (!startViable) {
    return {
      status: 'no_binding_found',
      boundArguments: [],
      finalState: problem.initialState,
      actionsExecuted: [],
      totalCost: 0n,
      expansionsUsed: 0n,
      unsafeActionsSkipped: 0n,
      verifiedExecution: null,
    }
  }

  let expansionsUsed = 0n
  let unsafeActionsSkipped = 0n
  let budgetExhausted = false

  const tryStepAction = (
    state: S,
    action: A,
    requireAdmissibility: boolean,
  ): { readonly ok: true; readonly next: S } | { readonly ok: false } => {
    if (isActionSafe && !isActionSafe(state, action)) {
      unsafeActionsSkipped += 1n
      return { ok: false }
    }
    if (requireAdmissibility) {
      const admissible = problem.actionsFor(state)
      if (!isActionAdmissible(action, admissible, problem.encodeAction)) {
        return { ok: false }
      }
    }
    const transition = problem.step(state, action)
    if (transition === undefined || transition === null || transition.cost < 0n) {
      return { ok: false }
    }
    if (problem.isViable && !problem.isViable(transition.nextState)) {
      return { ok: false }
    }
    return { ok: true, next: transition.nextState }
  }

  const dfsStack: BinderSearchState<S, O, A>[] = [
    {
      state: problem.initialState,
      frames: [{ kind: 'expr', expr: template, callDepth: maxCallDepth }],
      bindings: new Map<number, A>(),
      stepsTaken: 0n,
      controlSteps: 0n,
    },
  ]

  let discoveredMap: ReadonlyMap<number, A> | null = null

  while (dfsStack.length > 0) {
    const current = dfsStack.pop()!

    if (current.pendingParam !== undefined) {
      const { slot, candidates, nextCandidateIndex, restFrames } = current.pendingParam
      if (nextCandidateIndex >= candidates.length) {
        continue
      }
      if (expansionsUsed >= maxSearchExpansions) {
        budgetExhausted = true
        break
      }
      expansionsUsed += 1n

      // Push resumption frame for remaining candidates before exploring current candidate (DFS order)
      if (nextCandidateIndex + 1 < candidates.length) {
        dfsStack.push({
          state: current.state,
          frames: current.frames,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps,
          pendingParam: {
            slot,
            candidates,
            nextCandidateIndex: nextCandidateIndex + 1,
            restFrames,
          },
        })
      }

      const candidateAction = candidates[nextCandidateIndex]!
      // Candidate came directly from `problem.actionsFor(current.state)`, so safety/step/cost/viability run next
      const stepped = tryStepAction(current.state, candidateAction, false)
      if (!stepped.ok) {
        continue
      }
      const nextBindings = new Map(current.bindings)
      nextBindings.set(slot, candidateAction)
      dfsStack.push({
        state: stepped.next,
        frames: restFrames,
        bindings: nextBindings,
        stepsTaken: current.stepsTaken + 1n,
        controlSteps: current.controlSteps + 1n,
      })
      continue
    }

    if (expansionsUsed >= maxSearchExpansions) {
      budgetExhausted = true
      break
    }
    expansionsUsed += 1n

    if (current.frames.length === 0) {
      if (problem.isGoal(current.state) && current.bindings.size === expectedParameterCount) {
        discoveredMap = current.bindings
        break
      }
      continue
    }

    const top = current.frames[current.frames.length - 1]!
    const rest = current.frames.slice(0, current.frames.length - 1)

    if (top.kind === 'while_progress_check') {
      if (current.stepsTaken === top.stepsBeforeBody) {
        // Non-progressing loop body: fail this path and backtrack cleanly
        continue
      }
      dfsStack.push({
        state: current.state,
        frames: rest,
        bindings: current.bindings,
        stepsTaken: current.stepsTaken,
        controlSteps: current.controlSteps,
      })
      continue
    }

    if (current.controlSteps >= maxControlSteps) {
      continue
    }

    if (top.kind === 'while_loop') {
      if (top.remainingIterations <= 0n) {
        dfsStack.push({
          state: current.state,
          frames: rest,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps + 1n,
        })
        continue
      }
      const currentObs = observe(current.state)
      if (!observationsEqual(currentObs, top.guardObservation)) {
        dfsStack.push({
          state: current.state,
          frames: rest,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps + 1n,
        })
        continue
      }
      const nextFrames: ContinuationFrame<O, A>[] = [
        ...rest,
        {
          kind: 'while_loop',
          guardObservation: top.guardObservation,
          remainingIterations: top.remainingIterations - 1n,
          body: top.body,
          callDepth: top.callDepth,
        },
        { kind: 'while_progress_check', stepsBeforeBody: current.stepsTaken },
        { kind: 'expr', expr: top.body, callDepth: top.callDepth },
      ]
      dfsStack.push({
        state: current.state,
        frames: nextFrames,
        bindings: current.bindings,
        stepsTaken: current.stepsTaken,
        controlSteps: current.controlSteps + 1n,
      })
      continue
    }

    const expr = top.expr
    switch (expr.kind) {
      case 'atom': {
        if (current.stepsTaken >= maxTotalSteps) {
          break
        }
        const stepped = tryStepAction(current.state, expr.action, true)
        if (!stepped.ok) {
          break
        }
        dfsStack.push({
          state: stepped.next,
          frames: rest,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken + 1n,
          controlSteps: current.controlSteps + 1n,
        })
        break
      }

      case 'seq': {
        const nextFrames: ContinuationFrame<O, A>[] = [
          ...rest,
          { kind: 'expr', expr: expr.right, callDepth: top.callDepth },
          { kind: 'expr', expr: expr.left, callDepth: top.callDepth },
        ]
        dfsStack.push({
          state: current.state,
          frames: nextFrames,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps + 1n,
        })
        break
      }

      case 'call': {
        if (top.callDepth <= 0n) {
          break
        }
        const target = library[expr.skillIndex]
        if (!target) {
          break
        }
        const nextFrames: ContinuationFrame<O, A>[] = [
          ...rest,
          { kind: 'expr', expr: target, callDepth: top.callDepth - 1n },
        ]
        dfsStack.push({
          state: current.state,
          frames: nextFrames,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps + 1n,
        })
        break
      }

      case 'if_obs': {
        const currentObs = observe(current.state)
        const branch = observationsEqual(currentObs, expr.expectedObservation)
          ? expr.thenBranch
          : expr.elseBranch
        const nextFrames: ContinuationFrame<O, A>[] = [
          ...rest,
          { kind: 'expr', expr: branch, callDepth: top.callDepth },
        ]
        dfsStack.push({
          state: current.state,
          frames: nextFrames,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps + 1n,
        })
        break
      }

      case 'while_fuel': {
        const nextFrames: ContinuationFrame<O, A>[] = [
          ...rest,
          {
            kind: 'while_loop',
            guardObservation: expr.guardObservation,
            remainingIterations: expr.maxIterations,
            body: expr.body,
            callDepth: top.callDepth,
          },
        ]
        dfsStack.push({
          state: current.state,
          frames: nextFrames,
          bindings: current.bindings,
          stepsTaken: current.stepsTaken,
          controlSteps: current.controlSteps + 1n,
        })
        break
      }

      case 'param': {
        if (current.stepsTaken >= maxTotalSteps) {
          break
        }
        if (current.bindings.has(expr.slot)) {
          const boundAction = current.bindings.get(expr.slot)!
          const stepped = tryStepAction(current.state, boundAction, true)
          if (!stepped.ok) {
            break
          }
          dfsStack.push({
            state: stepped.next,
            frames: rest,
            bindings: current.bindings,
            stepsTaken: current.stepsTaken + 1n,
            controlSteps: current.controlSteps + 1n,
          })
          break
        }
        const legalCandidates = problem.actionsFor(current.state)
        if (legalCandidates.length > 0) {
          dfsStack.push({
            state: current.state,
            frames: current.frames,
            bindings: current.bindings,
            stepsTaken: current.stepsTaken,
            controlSteps: current.controlSteps,
            pendingParam: {
              slot: expr.slot,
              candidates: legalCandidates,
              nextCandidateIndex: 0,
              restFrames: rest,
            },
          })
        }
        break
      }
    }
  }

  if (discoveredMap === null) {
    return {
      status: budgetExhausted ? 'expansion_budget_exhausted' : 'no_binding_found',
      boundArguments: [],
      finalState: problem.initialState,
      actionsExecuted: [],
      totalCost: 0n,
      expansionsUsed,
      unsafeActionsSkipped,
      verifiedExecution: null,
    }
  }

  const boundArguments: A[] = []
  for (let slot = 0; slot < expectedParameterCount; slot += 1) {
    if (!discoveredMap.has(slot)) {
      return {
        status: 'no_binding_found',
        boundArguments: [],
        finalState: problem.initialState,
        actionsExecuted: [],
        totalCost: 0n,
        expansionsUsed,
        unsafeActionsSkipped,
        verifiedExecution: null,
      }
    }
    boundArguments.push(discoveredMap.get(slot)!)
  }

  const verifiedExecution = executeBranchSkill(
    {
      problem,
      observe,
      observationsEqual,
      isActionSafe,
      library,
      args: boundArguments,
      maxCallDepth,
      maxTotalSteps,
      maxControlSteps,
    },
    template,
  )

  if (verifiedExecution.status !== 'ok' || !verifiedExecution.reachedGoal) {
    return {
      status: 'no_binding_found',
      boundArguments: [],
      finalState: verifiedExecution.finalState,
      actionsExecuted: verifiedExecution.actionsExecuted,
      totalCost: verifiedExecution.totalCost,
      expansionsUsed,
      unsafeActionsSkipped,
      verifiedExecution,
    }
  }

  return {
    status: 'bound',
    boundArguments,
    finalState: verifiedExecution.finalState,
    actionsExecuted: verifiedExecution.actionsExecuted,
    totalCost: verifiedExecution.totalCost,
    expansionsUsed,
    unsafeActionsSkipped,
    verifiedExecution,
  }
}

/* ============================================================================
 * 5. Minimal Sub-Skill Blame Localization vs. Whole-Chain Eviction
 * ========================================================================== */

export type TwoStageBlameVerdict = 'healthy' | 'blame_first' | 'blame_second' | 'blame_both'

export interface TwoStageBlameRequest<S, A> {
  readonly problem: UniversalDiscreteProblem<S, A>
  readonly midOk: (state: S) => boolean
  readonly subSkillA: readonly A[]
  readonly subSkillB: readonly A[]
  readonly rediscoverCostA: bigint
  readonly rediscoverCostB: bigint
  readonly isActionSafe?: (state: S, action: A) => boolean
}

export interface TwoStageBlameReport<S, A> {
  readonly verdict: TwoStageBlameVerdict
  readonly midState: S | null
  readonly finalState: S | null
  readonly survivingSkills: readonly (readonly A[])[]
  readonly wholeChainSurvivingSkills: readonly (readonly A[])[]
  readonly minimalRepairCost: bigint
  readonly wholeChainRecoveryCost: bigint
  readonly recoveryCostSaved: bigint
}

function executeActionSegment<S, A>(
  problem: UniversalDiscreteProblem<S, A>,
  startState: S,
  actions: readonly A[],
  isActionSafe?: (state: S, action: A) => boolean,
): { readonly ok: true; readonly finalState: S } | { readonly ok: false; readonly blockedUnsafe: boolean } {
  let state = startState
  if (problem.isViable && !problem.isViable(state)) {
    return { ok: false, blockedUnsafe: false }
  }
  for (let i = 0; i < actions.length; i += 1) {
    const action = actions[i]!
    // Strict UniversalDiscreteProblem step contract:
    // 1. isActionSafe BEFORE actionsFor and step
    if (isActionSafe && !isActionSafe(state, action)) {
      return { ok: false, blockedUnsafe: true }
    }
    // 2. Admissibility against problem.actionsFor(state)
    const admissible = problem.actionsFor(state)
    if (!isActionAdmissible(action, admissible, problem.encodeAction)) {
      return { ok: false, blockedUnsafe: false }
    }
    // 3. step(state, action) + non-negative transition cost
    const transition = problem.step(state, action)
    if (transition === undefined || transition === null || transition.cost < 0n) {
      return { ok: false, blockedUnsafe: false }
    }
    // 4. Viability of transition.nextState
    if (problem.isViable && !problem.isViable(transition.nextState)) {
      return { ok: false, blockedUnsafe: false }
    }
    state = transition.nextState
  }
  return { ok: true, finalState: state }
}

/**
 * Exact 2-stage blame localizer mirroring Lean's `localizeCompositeBlame`,
 * `minimalBlameRepair`, `wholeChainEviction`, `minimalRepairCost`, and `wholeChainRecoveryCost`,
 * and aligned with `localizeCompositeSkillBlame`:
 * - Halts immediately at stage 0 whenever `subSkillA` fails or violates `midOk` (never
 *   executing `subSkillB` from a corrupted intermediate state), returning `'blame_first'`
 *   and provisionally retaining unreached `subSkillB` pending re-verification after `subSkillA`
 *   is repaired.
 * - On `'blame_second'` (where `subSkillA` passed `midOk` while `subSkillB` failed or missed
 *   `isGoal`), `subSkillA` is verified intact and preserved at `0` re-discovery cost.
 */
export function localizeTwoStageCompositeBlame<S, A>(
  request: TwoStageBlameRequest<S, A>,
): TwoStageBlameReport<S, A> {
  const { problem, midOk, subSkillA, subSkillB, rediscoverCostA, rediscoverCostB, isActionSafe } = request
  if (rediscoverCostA < 0n || rediscoverCostB < 0n) {
    throw new RangeError('localizeTwoStageCompositeBlame requires non-negative rediscover costs')
  }

  const stageA = executeActionSegment(problem, problem.initialState, subSkillA, isActionSafe)
  if (!stageA.ok) {
    return {
      verdict: 'blame_first',
      midState: null,
      finalState: null,
      survivingSkills: [subSkillB],
      wholeChainSurvivingSkills: [],
      minimalRepairCost: rediscoverCostA,
      wholeChainRecoveryCost: rediscoverCostA + rediscoverCostB,
      recoveryCostSaved: rediscoverCostB,
    }
  }

  const sMid = stageA.finalState
  if (!midOk(sMid)) {
    return {
      verdict: 'blame_first',
      midState: sMid,
      finalState: null,
      survivingSkills: [subSkillB],
      wholeChainSurvivingSkills: [],
      minimalRepairCost: rediscoverCostA,
      wholeChainRecoveryCost: rediscoverCostA + rediscoverCostB,
      recoveryCostSaved: rediscoverCostB,
    }
  }

  const stageB = executeActionSegment(problem, sMid, subSkillB, isActionSafe)
  const finalState = stageB.ok ? stageB.finalState : null
  const goalSatisfied = stageB.ok && problem.isGoal(stageB.finalState)

  const verdict: TwoStageBlameVerdict = goalSatisfied ? 'healthy' : 'blame_second'
  const survivingSkills: readonly (readonly A[])[] =
    verdict === 'healthy' ? [subSkillA, subSkillB] : [subSkillA]
  const minimalRepairCost = verdict === 'healthy' ? 0n : rediscoverCostB
  const wholeChainSurvivingSkills: readonly (readonly A[])[] =
    verdict === 'healthy' ? [subSkillA, subSkillB] : []
  const wholeChainRecoveryCost = verdict === 'healthy' ? 0n : rediscoverCostA + rediscoverCostB

  return {
    verdict,
    midState: sMid,
    finalState,
    survivingSkills,
    wholeChainSurvivingSkills,
    minimalRepairCost,
    wholeChainRecoveryCost,
    recoveryCostSaved: wholeChainRecoveryCost - minimalRepairCost,
  }
}

export interface CompositeSkillStageSpec<S, A> {
  readonly skillId: string
  readonly actions: readonly A[]
  readonly postcondition: (state: S) => boolean
  readonly rediscoverCost: bigint
}

export interface CompositeBlameLocalizationRequest<S, A> {
  readonly problem: UniversalDiscreteProblem<S, A>
  readonly stages: readonly CompositeSkillStageSpec<S, A>[]
  readonly isActionSafe?: (state: S, action: A) => boolean
}

export interface CompositeStageDiagnosis {
  readonly stageIndex: number
  readonly skillId: string
  readonly status: 'healthy' | 'blamed_transition_or_safety' | 'blamed_postcondition' | 'unreached_after_failure'
}

export interface CompositeBlameLocalizationReport<S> {
  readonly compositeHealthy: boolean
  readonly firstBlamedStageIndex: number | null
  readonly blamedSkillIds: readonly string[]
  readonly survivingSkillIds: readonly string[]
  readonly stageDiagnoses: readonly CompositeStageDiagnosis[]
  readonly finalState: S
  readonly minimalRepairCost: bigint
  readonly wholeChainRecoveryCost: bigint
  readonly recoveryCostSaved: bigint
}

/**
 * General `k`-stage sequential composite skill blame localizer: executes stages in order,
 * checks each stage's safety/legality and postcondition, blames ONLY the first failing stage
 * (while preserving every healthy prefix stage and un-implicated sibling skills), and computes
 * exact `bigint` recovery savings vs. whole-chain eviction.
 */
export function localizeCompositeSkillBlame<S, A>(
  request: CompositeBlameLocalizationRequest<S, A>,
): CompositeBlameLocalizationReport<S> {
  const { problem, stages, isActionSafe } = request
  if (stages.length === 0) {
    throw new RangeError('localizeCompositeSkillBlame requires at least one stage')
  }
  for (let i = 0; i < stages.length; i += 1) {
    if (stages[i]!.rediscoverCost < 0n) {
      throw new RangeError('localizeCompositeSkillBlame requires non-negative stage rediscoverCost')
    }
  }

  let currentState = problem.initialState
  let firstBlamedStageIndex: number | null = null
  const stageDiagnoses: CompositeStageDiagnosis[] = []
  const blamedSkillIds: string[] = []
  const survivingSkillIds: string[] = []
  let minimalRepairCost = 0n
  let totalPipelineCost = 0n

  for (let i = 0; i < stages.length; i += 1) {
    const stage = stages[i]!
    totalPipelineCost += stage.rediscoverCost

    if (firstBlamedStageIndex !== null) {
      stageDiagnoses.push({
        stageIndex: i,
        skillId: stage.skillId,
        status: 'unreached_after_failure',
      })
      // Unreached downstream stages are not blamed until the upstream stage is repaired
      survivingSkillIds.push(stage.skillId)
      continue
    }

    const segment = executeActionSegment(problem, currentState, stage.actions, isActionSafe)
    if (!segment.ok) {
      firstBlamedStageIndex = i
      blamedSkillIds.push(stage.skillId)
      minimalRepairCost += stage.rediscoverCost
      stageDiagnoses.push({
        stageIndex: i,
        skillId: stage.skillId,
        status: 'blamed_transition_or_safety',
      })
      continue
    }

    currentState = segment.finalState
    const isFinalStage = i === stages.length - 1
    const stageOk = stage.postcondition(currentState) && (!isFinalStage || problem.isGoal(currentState))

    if (!stageOk) {
      firstBlamedStageIndex = i
      blamedSkillIds.push(stage.skillId)
      minimalRepairCost += stage.rediscoverCost
      stageDiagnoses.push({
        stageIndex: i,
        skillId: stage.skillId,
        status: 'blamed_postcondition',
      })
      continue
    }

    survivingSkillIds.push(stage.skillId)
    stageDiagnoses.push({
      stageIndex: i,
      skillId: stage.skillId,
      status: 'healthy',
    })
  }

  const compositeHealthy = firstBlamedStageIndex === null && problem.isGoal(currentState)
  const wholeChainRecoveryCost = compositeHealthy ? 0n : totalPipelineCost

  return {
    compositeHealthy,
    firstBlamedStageIndex,
    blamedSkillIds,
    survivingSkillIds,
    stageDiagnoses,
    finalState: currentState,
    minimalRepairCost,
    wholeChainRecoveryCost,
    recoveryCostSaved: wholeChainRecoveryCost - minimalRepairCost,
  }
}
