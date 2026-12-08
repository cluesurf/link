/**
 * Deterministic fail-closed verification suite for Link Base v3 Engine 4:
 *   1. Stratified egglog E-Graph 3-pass rebuild() leaf preservation and strictly
 *      universal algebraic laws (zero unsound witness-conditioned recolor folding).
 *   2. Stitch lexical let_bind / lambda capture safety and exact alpha/beta-equivalence.
 *   3. Kraft-preserving .link library merge (mergeLinkLibraries): positional parameter
 *      order preservation (sub_ab vs sub_ba) and dual-library corpus MDL retention.
 *   4. Unified 7-domain TypedIr closures ({ kind: 'composed_fn' } avoiding __outer/__inner
 *      capture), pure-BigInt gridTranslate overflow rejection, jagged-grid rejection,
 *      rotate90^4([[]]) shape preservation, pre-increment fuel cap, and injective
 *      varIndexBits / typedIrTypeBits DL accounting.
 *   5. Disjunctive CapabilityHypergraph unary peel hyperedges and shared decrementing
 *      budget enforcement in PrerequisiteCurriculum.rescueStalledTask.
 *   6. Viability-filtered Deterministic Empowerment (hub > corridor > dead_end === 0n),
 *      exact-ratio Discrete VOC allocation, and Compositional Open Games (sequential,
 *      parallel, and Matching Pennies 0 pure Nash equilibria).
 *   7. Full 5-domain G0 -> G3 compounding benchmark (runFiveDomainCompoundingBenchmark),
 *      disjoint F_train/F_val/F_eval isolation (evalReadCountDuringTraining === 0n),
 *      monotone F_eval lift to 24/24, 3-level abstraction stacking (d >= 2), zero
 *      double-crop bloat, Kraft validity, shared C_solve drop, 0 budget overshoots,
 *      unforgeable 1-bit Blum-Hardt Ladder bloat & forged-string rejection, and all 4
 *      strict equal-budget do-ablations.
 *   8. 4 live negative-control mutants proving fail-closed detection (mutants=4/4).
 *
 * Strictly discrete and 100% deterministic: zero floats, zero Math.*, zero PRNGs, zero clocks.
 */

import assert from 'node:assert/strict'
import {
  finiteCost,
  type DiscreteAgent,
  type DiscreteProblem,
} from '../../code/base/minimal-kernel'
import {
  CapabilityHypergraph,
  IR_BOOL,
  IR_GRAPH,
  IR_GRID2D,
  IR_INT,
  IR_LIST_INT,
  PrerequisiteCurriculum,
  SelfImprovingLinkEngine,
  StitchEgglogCompressor,
  addTypedIrAbstraction,
  allocateVocComputeBudget,
  antiUnifyTypedIr,
  areTypedIrAlphaEquivalent,
  assertFiveDomainDisjoint,
  canonicalHash,
  canonicalTypedIrKey,
  checkPureNashEquilibrium,
  composeOpenGamesParallel,
  computeDeterministicEmpowerment,
  computeDiscreteVoc,
  createCoordinationOpenGame,
  createFiveDomainBenchmarkSuite,
  createKeyHubEmpowermentWorld,
  createMatchingPenniesOpenGame,
  createSequentialPricingAndBuyGame,
  createSevenDomainIrDemoSuite,
  createTypedIrLibrary,
  createUntrainedPlanningRrtnWeights,
  executeTypedIr,
  gridsEqual,
  irFnType,
  mergeLinkLibraries,
  mineStitchAbstractions,
  runFiveDomainCompoundingBenchmark,
  simplifyWithCertifiedEGraph,
  synthesizeGridIrProgram,
  synthesizeReversePrerequisites,
  typecheckTypedIr,
  typedIrDescriptionBits,
  typedIrTypeBits,
  typedIrTypesEqual,
  typedIrValuesEqual,
  verifyFiveDomainLadderArtifact,
  verifyTypedIrLibraryKraft,
  type EvaluationSnapshot,
  type FiveDomainBenchmarkSuite,
  type FiveDomainSplit,
  type FiveDomainTask,
  type GridTransformTask,
  type LadderSolutionArtifact,
  type TypedIrBudget,
  type TypedIrExpr,
  type TypedIrGrid,
  type TypedIrLibrary,
  type TypedIrType,
  type TypedIrValue,
} from '../../code/evolve/self-improving-engine'

const DEFAULT_IR_BUDGET: TypedIrBudget = Object.freeze({
  maxSteps: 4096n,
  maxMemCells: 65536n,
  maxCallDepth: 16,
})

function intVal(v: bigint): TypedIrValue {
  return Object.freeze({ kind: 'int', value: v })
}

function gridVal(g: TypedIrGrid): TypedIrValue {
  return Object.freeze({ kind: 'grid2d', value: g })
}

function inlineAbsCallsAudit(
  expr: TypedIrExpr,
  lib: TypedIrLibrary,
  depth = 0,
): TypedIrExpr {
  if (depth > 16) {
    return expr
  }
  const subst = (node: TypedIrExpr, env: ReadonlyMap<string, TypedIrExpr>): TypedIrExpr => {
    switch (node.op) {
      case 'var':
        return env.get(node.name) ?? node
      case 'const_int':
      case 'const_bool':
        return node
      case 'add':
      case 'sub':
      case 'mul':
      case 'mod_pos':
      case 'eq':
      case 'lt':
        return { op: node.op, left: subst(node.left, env), right: subst(node.right, env) }
      case 'if_then_else':
        return {
          op: 'if_then_else',
          cond: subst(node.cond, env),
          thenExpr: subst(node.thenExpr, env),
          elseExpr: subst(node.elseExpr, env),
        }
      case 'list_map_add':
        return { op: 'list_map_add', list: subst(node.list, env), delta: subst(node.delta, env) }
      case 'list_map_mul':
        return { op: 'list_map_mul', list: subst(node.list, env), factor: subst(node.factor, env) }
      case 'list_filter_gt':
        return {
          op: 'list_filter_gt',
          list: subst(node.list, env),
          threshold: subst(node.threshold, env),
        }
      case 'list_reverse':
      case 'list_prefix_sum':
      case 'list_sort_asc':
      case 'list_dedup':
        return { op: node.op, list: subst(node.list, env) }
      case 'grid_reflect_h':
      case 'grid_reflect_v':
      case 'grid_rotate90':
      case 'grid_crop_nonzero':
      case 'grid_tile_2x2':
      case 'grid_nonzero_count':
      case 'grid_to_list':
        return { op: node.op, grid: subst(node.grid, env) }
      case 'grid_recolor':
        return {
          op: 'grid_recolor',
          grid: subst(node.grid, env),
          fromColor: subst(node.fromColor, env),
          toColor: subst(node.toColor, env),
        }
      case 'grid_translate':
        return {
          op: 'grid_translate',
          grid: subst(node.grid, env),
          dRow: subst(node.dRow, env),
          dCol: subst(node.dCol, env),
        }
      case 'grid_recolor_largest_component':
        return {
          op: 'grid_recolor_largest_component',
          grid: subst(node.grid, env),
          toColor: subst(node.toColor, env),
        }
      case 'graph_node_count':
      case 'graph_edge_count':
        return { op: node.op, graph: subst(node.graph, env) }
      case 'let_bind': {
        const nextEnv = new Map(env)
        nextEnv.delete(node.name)
        return {
          op: 'let_bind',
          name: node.name,
          value: subst(node.value, env),
          body: subst(node.body, nextEnv),
        }
      }
      case 'lambda': {
        const nextEnv = new Map(env)
        for (const p of node.params) {
          nextEnv.delete(p.name)
        }
        return { op: 'lambda', params: node.params, body: subst(node.body, nextEnv) }
      }
      case 'compose':
        return { op: 'compose', outer: subst(node.outer, env), inner: subst(node.inner, env) }
      case 'apply':
        return { op: 'apply', fn: subst(node.fn, env), args: node.args.map(a => subst(a, env)) }
      case 'call_abs':
        return { op: 'call_abs', name: node.name, args: node.args.map(a => subst(a, env)) }
    }
  }

  if (expr.op === 'call_abs') {
    const abs = lib.abstractions.get(expr.name)
    if (abs !== undefined && abs.params.length === expr.args.length) {
      const env = new Map<string, TypedIrExpr>()
      for (let i = 0; i < abs.params.length; i += 1) {
        env.set(abs.params[i]!.name, inlineAbsCallsAudit(expr.args[i]!, lib, depth + 1))
      }
      return inlineAbsCallsAudit(subst(abs.body, env), lib, depth + 1)
    }
  }

  switch (expr.op) {
    case 'const_int':
    case 'const_bool':
    case 'var':
      return expr
    case 'add':
    case 'sub':
    case 'mul':
    case 'mod_pos':
    case 'eq':
    case 'lt':
      return {
        op: expr.op,
        left: inlineAbsCallsAudit(expr.left, lib, depth),
        right: inlineAbsCallsAudit(expr.right, lib, depth),
      }
    case 'if_then_else':
      return {
        op: 'if_then_else',
        cond: inlineAbsCallsAudit(expr.cond, lib, depth),
        thenExpr: inlineAbsCallsAudit(expr.thenExpr, lib, depth),
        elseExpr: inlineAbsCallsAudit(expr.elseExpr, lib, depth),
      }
    case 'list_map_add':
      return {
        op: 'list_map_add',
        list: inlineAbsCallsAudit(expr.list, lib, depth),
        delta: inlineAbsCallsAudit(expr.delta, lib, depth),
      }
    case 'list_map_mul':
      return {
        op: 'list_map_mul',
        list: inlineAbsCallsAudit(expr.list, lib, depth),
        factor: inlineAbsCallsAudit(expr.factor, lib, depth),
      }
    case 'list_filter_gt':
      return {
        op: 'list_filter_gt',
        list: inlineAbsCallsAudit(expr.list, lib, depth),
        threshold: inlineAbsCallsAudit(expr.threshold, lib, depth),
      }
    case 'list_reverse':
    case 'list_prefix_sum':
    case 'list_sort_asc':
    case 'list_dedup':
      return { op: expr.op, list: inlineAbsCallsAudit(expr.list, lib, depth) }
    case 'grid_reflect_h':
    case 'grid_reflect_v':
    case 'grid_rotate90':
    case 'grid_crop_nonzero':
    case 'grid_tile_2x2':
    case 'grid_nonzero_count':
    case 'grid_to_list':
      return { op: expr.op, grid: inlineAbsCallsAudit(expr.grid, lib, depth) }
    case 'grid_recolor':
      return {
        op: 'grid_recolor',
        grid: inlineAbsCallsAudit(expr.grid, lib, depth),
        fromColor: inlineAbsCallsAudit(expr.fromColor, lib, depth),
        toColor: inlineAbsCallsAudit(expr.toColor, lib, depth),
      }
    case 'grid_translate':
      return {
        op: 'grid_translate',
        grid: inlineAbsCallsAudit(expr.grid, lib, depth),
        dRow: inlineAbsCallsAudit(expr.dRow, lib, depth),
        dCol: inlineAbsCallsAudit(expr.dCol, lib, depth),
      }
    case 'grid_recolor_largest_component':
      return {
        op: 'grid_recolor_largest_component',
        grid: inlineAbsCallsAudit(expr.grid, lib, depth),
        toColor: inlineAbsCallsAudit(expr.toColor, lib, depth),
      }
    case 'graph_node_count':
    case 'graph_edge_count':
      return { op: expr.op, graph: inlineAbsCallsAudit(expr.graph, lib, depth) }
    case 'let_bind':
      return {
        op: 'let_bind',
        name: expr.name,
        value: inlineAbsCallsAudit(expr.value, lib, depth),
        body: inlineAbsCallsAudit(expr.body, lib, depth),
      }
    case 'lambda':
      return {
        op: 'lambda',
        params: expr.params,
        body: inlineAbsCallsAudit(expr.body, lib, depth),
      }
    case 'compose':
      return {
        op: 'compose',
        outer: inlineAbsCallsAudit(expr.outer, lib, depth),
        inner: inlineAbsCallsAudit(expr.inner, lib, depth),
      }
    case 'apply':
      return {
        op: 'apply',
        fn: inlineAbsCallsAudit(expr.fn, lib, depth),
        args: expr.args.map(a => inlineAbsCallsAudit(a, lib, depth)),
      }
    case 'call_abs':
      return {
        op: 'call_abs',
        name: expr.name,
        args: expr.args.map(a => inlineAbsCallsAudit(a, lib, depth)),
      }
  }
}

function hasDoubleCrop(expr: TypedIrExpr): boolean {
  if (expr.op === 'grid_crop_nonzero' && expr.grid.op === 'grid_crop_nonzero') {
    return true
  }
  switch (expr.op) {
    case 'const_int':
    case 'const_bool':
    case 'var':
      return false
    case 'add':
    case 'sub':
    case 'mul':
    case 'mod_pos':
    case 'eq':
    case 'lt':
      return hasDoubleCrop(expr.left) || hasDoubleCrop(expr.right)
    case 'if_then_else':
      return hasDoubleCrop(expr.cond) || hasDoubleCrop(expr.thenExpr) || hasDoubleCrop(expr.elseExpr)
    case 'list_map_add':
      return hasDoubleCrop(expr.list) || hasDoubleCrop(expr.delta)
    case 'list_map_mul':
      return hasDoubleCrop(expr.list) || hasDoubleCrop(expr.factor)
    case 'list_filter_gt':
      return hasDoubleCrop(expr.list) || hasDoubleCrop(expr.threshold)
    case 'list_reverse':
    case 'list_prefix_sum':
    case 'list_sort_asc':
    case 'list_dedup':
      return hasDoubleCrop(expr.list)
    case 'grid_reflect_h':
    case 'grid_reflect_v':
    case 'grid_rotate90':
    case 'grid_crop_nonzero':
    case 'grid_tile_2x2':
    case 'grid_nonzero_count':
    case 'grid_to_list':
      return hasDoubleCrop(expr.grid)
    case 'grid_recolor':
      return (
        hasDoubleCrop(expr.grid) || hasDoubleCrop(expr.fromColor) || hasDoubleCrop(expr.toColor)
      )
    case 'grid_translate':
      return hasDoubleCrop(expr.grid) || hasDoubleCrop(expr.dRow) || hasDoubleCrop(expr.dCol)
    case 'grid_recolor_largest_component':
      return hasDoubleCrop(expr.grid) || hasDoubleCrop(expr.toColor)
    case 'graph_node_count':
    case 'graph_edge_count':
      return hasDoubleCrop(expr.graph)
    case 'let_bind':
      return hasDoubleCrop(expr.value) || hasDoubleCrop(expr.body)
    case 'lambda':
      return hasDoubleCrop(expr.body)
    case 'compose':
      return hasDoubleCrop(expr.outer) || hasDoubleCrop(expr.inner)
    case 'apply':
      return hasDoubleCrop(expr.fn) || expr.args.some(hasDoubleCrop)
    case 'call_abs':
      return expr.args.some(hasDoubleCrop)
  }
}

function taskStepBudget(task: FiveDomainTask): bigint {
  switch (task.domain) {
    case 'grid_transforms':
      return task.maxSteps
    case 'dpo_graph_rewriting':
      return task.maxExpansions
    case 'symbolic_program_repair':
      return task.subkind === 'list_ir' ? task.maxSteps : task.maxEvaluations
    case 'scaling_planning':
      return task.maxExpansions
    case 'opaque_noisy_pomdp':
      if (task.subkind === 'combination_lock') {
        return task.maxRounds * BigInt(task.secretSequence.length)
      }
      if (task.subkind === 'noisy_corridor') {
        return task.maxRounds * 6n
      }
      return task.maxExpansions
  }
}

function countSnapshotBudgetOvershoots(
  snapshot: EvaluationSnapshot,
  evalTaskMap: ReadonlyMap<string, FiveDomainTask>,
): number {
  let overshoots = 0
  for (const [taskId, outcome] of snapshot.outcomesByTaskId.entries()) {
    const task = evalTaskMap.get(taskId)
    assert.ok(task !== undefined, `Snapshot outcome references unknown eval task '${taskId}'`)
    const cap = taskStepBudget(task)
    if (outcome.stepsUsed > cap) {
      overshoots += 1
    }
  }
  return overshoots
}

// ============================================================================
// 1. E-Graph 3-pass rebuild() leaf preservation & universal-only laws
// ============================================================================

function verifyEGraphLeafPreservationAndUniversalLaws(): void {
  const emptyLib = createTypedIrLibrary()
  const intWitnesses: readonly ReadonlyMap<string, TypedIrValue>[] = [
    new Map([['x', intVal(7n)]]),
    new Map([['x', intVal(-13n)]]),
    new Map([['x', intVal(0n)]]),
  ]

  // 1a. (add (mul x 0) (mul x (add 0 0))) -> (const_int 0) without dropping leaves
  const addMulZeroExpr: TypedIrExpr = {
    op: 'add',
    left: {
      op: 'mul',
      left: { op: 'var', name: 'x' },
      right: { op: 'const_int', value: 0n },
    },
    right: {
      op: 'mul',
      left: { op: 'var', name: 'x' },
      right: {
        op: 'add',
        left: { op: 'const_int', value: 0n },
        right: { op: 'const_int', value: 0n },
      },
    },
  }
  const addRep = simplifyWithCertifiedEGraph(addMulZeroExpr, emptyLib, intWitnesses)
  assert.equal(addRep.witnessVerified, true)
  assert.equal(addRep.simplified.op, 'const_int', '3-pass rebuild must preserve const_int 0 leaf')
  if (addRep.simplified.op === 'const_int') {
    assert.equal(addRep.simplified.value, 0n)
  }
  assert.ok(addRep.dlAfter < addRep.dlBefore, 'Collapsed 0 must strictly reduce DL')

  // 1b. (eq (mul x 0) (mul x (add 0 0))) -> (eq 0 0)
  const eqMulZeroExpr: TypedIrExpr = {
    op: 'eq',
    left: {
      op: 'mul',
      left: { op: 'var', name: 'x' },
      right: { op: 'const_int', value: 0n },
    },
    right: {
      op: 'mul',
      left: { op: 'var', name: 'x' },
      right: {
        op: 'add',
        left: { op: 'const_int', value: 0n },
        right: { op: 'const_int', value: 0n },
      },
    },
  }
  const eqRep = simplifyWithCertifiedEGraph(eqMulZeroExpr, emptyLib, intWitnesses)
  assert.equal(eqRep.witnessVerified, true)
  assert.equal(
    canonicalTypedIrKey(eqRep.simplified),
    '(eq (int 0) (int 0))',
    '(eq (mul x 0) (mul x (add 0 0))) must collapse cleanly to (eq 0 0)',
  )
  const eqExec = executeTypedIr(eqRep.simplified, intWitnesses[0]!, emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(eqExec.ok, true)
  assert.deepEqual(eqExec.value, { kind: 'bool', value: true })

  // 1c. Non-universal recolor(recolor(x, 1, 2), 2, 4) MUST NOT unsafely fold even when witness omits 2
  const chainRecolorExpr: TypedIrExpr = {
    op: 'grid_recolor',
    grid: {
      op: 'grid_recolor',
      grid: { op: 'var', name: 'x' },
      fromColor: { op: 'const_int', value: 1n },
      toColor: { op: 'const_int', value: 2n },
    },
    fromColor: { op: 'const_int', value: 2n },
    toColor: { op: 'const_int', value: 4n },
  }
  // Witness deliberately contains NO 2s so an unsound witness-conditioned chain fold would appear valid
  const misleadingWitness: readonly ReadonlyMap<string, TypedIrValue>[] = [
    new Map([['x', gridVal([[1n, 3n]])]]),
  ]
  const chainRep = simplifyWithCertifiedEGraph(chainRecolorExpr, emptyLib, misleadingWitness)
  assert.equal(chainRep.witnessVerified, true)
  const unseenGrid: TypedIrGrid = [[1n, 2n]]
  const unseenExec = executeTypedIr(
    chainRep.simplified,
    new Map([['x', gridVal(unseenGrid)]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(unseenExec.ok, true)
  assert.ok(unseenExec.value !== null && unseenExec.value.kind === 'grid2d')
  assert.equal(
    gridsEqual(unseenExec.value.value, [[4n, 4n]]),
    true,
    'recolor(recolor(x, 1, 2), 2, 4) on unseen [[1, 2]] must preserve [[4, 4]]',
  )

  // 1d. Universal dead-source law: recolor(recolor(x, 1, 2), 1, 4) universally folds to recolor(x, 1, 2)
  const innerRecolor: TypedIrExpr = {
    op: 'grid_recolor',
    grid: { op: 'var', name: 'x' },
    fromColor: { op: 'const_int', value: 1n },
    toColor: { op: 'const_int', value: 2n },
  }
  const deadSourceRecolor: TypedIrExpr = {
    op: 'grid_recolor',
    grid: innerRecolor,
    fromColor: { op: 'const_int', value: 1n },
    toColor: { op: 'const_int', value: 4n },
  }
  const deadRep = simplifyWithCertifiedEGraph(deadSourceRecolor, emptyLib, [
    new Map([['x', gridVal([[1n, 2n, 4n]])]]),
  ])
  assert.equal(deadRep.witnessVerified, true)
  assert.equal(
    canonicalTypedIrKey(deadRep.simplified),
    canonicalTypedIrKey(innerRecolor),
    'recolor(recolor(x, 1, 2), 1, 4) must universally fold to recolor(x, 1, 2)',
  )
  assert.equal(deadRep.lawsApplied.includes('grid_recolor_dead_source'), true)
  const deadExec = executeTypedIr(
    deadRep.simplified,
    new Map([['x', gridVal([[1n, 2n, 4n]])]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(deadExec.ok, true)
  assert.ok(deadExec.value !== null && deadExec.value.kind === 'grid2d')
  assert.equal(gridsEqual(deadExec.value.value, [[2n, 2n, 4n]]), true)

  // 1e. MIN-4 regression: grid_recolor_dead_source must NOT drop potentially throwing toColor
  //     (such as mod_pos(5, 0)) even when witnessInputs is empty!
  const throwingDeadSource: TypedIrExpr = {
    op: 'grid_recolor',
    grid: innerRecolor,
    fromColor: { op: 'const_int', value: 1n },
    toColor: {
      op: 'mod_pos',
      left: { op: 'const_int', value: 5n },
      right: { op: 'const_int', value: 0n },
    },
  }
  const emptyWitRep = simplifyWithCertifiedEGraph(throwingDeadSource, emptyLib, [])
  assert.equal(
    emptyWitRep.lawsApplied.includes('grid_recolor_dead_source'),
    false,
    'grid_recolor_dead_source must not drop mod_pos(5, 0) when witnessInputs is empty',
  )
  const origThrowExec = executeTypedIr(
    throwingDeadSource,
    new Map([['x', gridVal([[1n, 2n]])]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  const simpThrowExec = executeTypedIr(
    emptyWitRep.simplified,
    new Map([['x', gridVal([[1n, 2n]])]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(origThrowExec.ok, false)
  assert.equal(simpThrowExec.ok, false, 'Simplified expression must preserve mod_pos(5, 0) error semantics')
}

// ============================================================================
// 2. Stitch lexical let_bind / lambda capture safety & beta-equivalence
// ============================================================================

function verifyStitchLexicalCaptureAndBetaEquiv(): void {
  const emptyLib = createTypedIrLibrary()
  const corpusEnv = new Map<string, TypedIrType>([['k', IR_INT]])
  const kWitnesses: readonly ReadonlyMap<string, TypedIrValue>[] = [
    new Map([['k', intVal(5n)]]),
    new Map([['k', intVal(17n)]]),
    new Map([['k', intVal(-9n)]]),
  ]

  // 2a. let x = 20 in (x + arg) + (x * 1)
  const makeLetX = (arg: TypedIrExpr): TypedIrExpr => ({
    op: 'let_bind',
    name: 'x',
    value: { op: 'const_int', value: 20n },
    body: {
      op: 'add',
      left: { op: 'add', left: { op: 'var', name: 'x' }, right: arg },
      right: { op: 'mul', left: { op: 'var', name: 'x' }, right: { op: 'const_int', value: 1n } },
    },
  })

  // Direct anti-unification confirms bound x stays bound (never hoisted into a hole)
  const auLetX = antiUnifyTypedIr(
    makeLetX({ op: 'var', name: 'k' }),
    makeLetX({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 1n } }),
  )
  assert.equal(auLetX.paramNames.includes('x'), false, 'Bound let variable x must not become a parameter')
  assert.equal(auLetX.paramNames.length, 1)

  // Alpha equivalence check on let_bind
  const letAlphaY: TypedIrExpr = {
    op: 'let_bind',
    name: 'y',
    value: { op: 'const_int', value: 20n },
    body: {
      op: 'add',
      left: { op: 'add', left: { op: 'var', name: 'y' }, right: { op: 'var', name: 'k' } },
      right: { op: 'mul', left: { op: 'var', name: 'y' }, right: { op: 'const_int', value: 1n } },
    },
  }
  assert.equal(areTypedIrAlphaEquivalent(makeLetX({ op: 'var', name: 'k' }), letAlphaY), true)

  const letXCorpus: TypedIrExpr[] = [
    makeLetX({ op: 'var', name: 'k' }),
    makeLetX({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 1n } }),
    makeLetX({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 2n } }),
    makeLetX({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 3n } }),
    makeLetX({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 4n } }),
    makeLetX({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 5n } }),
  ]
  const letXMine = mineStitchAbstractions(letXCorpus, emptyLib, {
    generation: 1,
    domain: 'L_T',
    corpusEnv,
    maxAbstractions: 2,
    minSkeletonOps: 2,
    minOccurrences: 2,
    namePrefix: 'let_x_abs',
    witnessesByProgram: letXCorpus.map(() => kWitnesses),
  })
  assert.ok(letXMine.promoted.length >= 1, 'Stitch must mine let x = 20 abstraction cleanly')
  assert.ok(letXMine.totalDlSaved > 0n)
  assert.equal(letXMine.kraftReport.valid, true)
  for (let i = 0; i < letXCorpus.length; i += 1) {
    const orig = letXCorpus[i]!
    const rew = letXMine.rewrittenCorpus[i]!
    const inlined = inlineAbsCallsAudit(rew, letXMine.finalLibrary)
    assert.equal(
      areTypedIrAlphaEquivalent(orig, inlined),
      true,
      `Rewritten let x program ${i} must be alpha/beta-equivalent to original`,
    )
    for (const wit of kWitnesses) {
      const rOrig = executeTypedIr(orig, wit, emptyLib, DEFAULT_IR_BUDGET)
      const rRew = executeTypedIr(rew, wit, letXMine.finalLibrary, DEFAULT_IR_BUDGET)
      assert.equal(rOrig.ok, true)
      assert.equal(rRew.ok, true)
      assert.equal(typedIrValuesEqual(rOrig.value!, rRew.value!), true)
    }
  }

  // 2b. let v0 = 30 in v0 + k (binder collides with default parameter slot name v0!)
  const makeLetV0 = (arg: TypedIrExpr): TypedIrExpr => ({
    op: 'let_bind',
    name: 'v0',
    value: { op: 'const_int', value: 30n },
    body: { op: 'add', left: { op: 'var', name: 'v0' }, right: arg },
  })
  const auLetV0 = antiUnifyTypedIr(
    makeLetV0({ op: 'var', name: 'k' }),
    makeLetV0({ op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: 1n } }),
  )
  assert.equal(
    auLetV0.paramNames.includes('v0'),
    false,
    'antiUnifyTypedIr must avoid capturing binder name v0 when allocating parameter holes',
  )
  assert.equal(auLetV0.paramNames.length, 1)

  const letV0Corpus: TypedIrExpr[] = []
  for (let i = 0; i < 8; i += 1) {
    const arg: TypedIrExpr =
      i === 0
        ? { op: 'var', name: 'k' }
        : { op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: BigInt(i) } }
    letV0Corpus.push(makeLetV0(arg))
  }
  const letV0Mine = mineStitchAbstractions(letV0Corpus, emptyLib, {
    generation: 1,
    domain: 'L_T',
    corpusEnv,
    maxAbstractions: 2,
    minSkeletonOps: 2,
    minOccurrences: 2,
    namePrefix: 'let_v0_abs',
    witnessesByProgram: letV0Corpus.map(() => kWitnesses),
  })
  assert.ok(letV0Mine.promoted.length >= 1, 'Stitch must mine let v0 = 30 in v0 + k safely')
  for (const entry of letV0Mine.promoted) {
    assert.equal(
      entry.abstraction.params.some(p => p.name === 'v0'),
      false,
      'Promoted abstraction over let v0 binder must never use v0 as a parameter name',
    )
  }
  for (let i = 0; i < letV0Corpus.length; i += 1) {
    const orig = letV0Corpus[i]!
    const rew = letV0Mine.rewrittenCorpus[i]!
    const inlined = inlineAbsCallsAudit(rew, letV0Mine.finalLibrary)
    assert.equal(areTypedIrAlphaEquivalent(orig, inlined), true)
    for (const wit of kWitnesses) {
      const rOrig = executeTypedIr(orig, wit, emptyLib, DEFAULT_IR_BUDGET)
      const rRew = executeTypedIr(rew, wit, letV0Mine.finalLibrary, DEFAULT_IR_BUDGET)
      assert.equal(rOrig.ok, true)
      assert.equal(rRew.ok, true)
      assert.equal(typedIrValuesEqual(rOrig.value!, rRew.value!), true)
    }
  }

  // 2c. lambda binder capture safety: apply(lambda([v0: int], (v0 + arg) + (v0 * 2)), [5])
  const makeLambdaV0 = (arg: TypedIrExpr): TypedIrExpr => ({
    op: 'apply',
    fn: {
      op: 'lambda',
      params: [{ name: 'v0', type: IR_INT }],
      body: {
        op: 'add',
        left: { op: 'add', left: { op: 'var', name: 'v0' }, right: arg },
        right: { op: 'mul', left: { op: 'var', name: 'v0' }, right: { op: 'const_int', value: 2n } },
      },
    },
    args: [{ op: 'const_int', value: 5n }],
  })
  const lamCorpus: TypedIrExpr[] = []
  for (let i = 0; i < 6; i += 1) {
    const arg: TypedIrExpr =
      i === 0
        ? { op: 'var', name: 'k' }
        : { op: 'add', left: { op: 'var', name: 'k' }, right: { op: 'const_int', value: BigInt(i) } }
    lamCorpus.push(makeLambdaV0(arg))
  }
  const lamMine = mineStitchAbstractions(lamCorpus, emptyLib, {
    generation: 1,
    domain: 'L_T',
    corpusEnv,
    maxAbstractions: 2,
    minSkeletonOps: 2,
    minOccurrences: 2,
    namePrefix: 'lam_v0_abs',
    witnessesByProgram: lamCorpus.map(() => kWitnesses),
  })
  assert.ok(lamMine.promoted.length >= 1, 'Stitch must mine lambda v0 abstraction cleanly')
  for (const entry of lamMine.promoted) {
    assert.equal(
      entry.abstraction.params.some(p => p.name === 'v0'),
      false,
      'Lambda v0 abstraction parameter must never collide with inner lambda binder v0',
    )
  }
  for (let i = 0; i < lamCorpus.length; i += 1) {
    const orig = lamCorpus[i]!
    const rew = lamMine.rewrittenCorpus[i]!
    const inlined = inlineAbsCallsAudit(rew, lamMine.finalLibrary)
    assert.equal(areTypedIrAlphaEquivalent(orig, inlined), true)
    for (const wit of kWitnesses) {
      const rOrig = executeTypedIr(orig, wit, emptyLib, DEFAULT_IR_BUDGET)
      const rRew = executeTypedIr(rew, wit, lamMine.finalLibrary, DEFAULT_IR_BUDGET)
      assert.equal(rOrig.ok, true)
      assert.equal(rRew.ok, true)
      assert.equal(typedIrValuesEqual(rOrig.value!, rRew.value!), true)
    }
  }
}

// ============================================================================
// 3. .link Kraft-preserving library merge (mergeLinkLibraries)
// ============================================================================

function verifyLinkLibraryMerge(): void {
  const emptyLib = createTypedIrLibrary()

  // 3a. Positional parameter order preserved: sub_ab(a, b) = a - b vs sub_ba(a, b) = b - a
  const libA = addTypedIrAbstraction(emptyLib, {
    name: 'sub_ab',
    domain: 'L_T',
    params: [
      { name: 'a', type: IR_INT },
      { name: 'b', type: IR_INT },
    ],
    returnType: IR_INT,
    body: { op: 'sub', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } },
    generation: 1,
  })
  const libB = addTypedIrAbstraction(emptyLib, {
    name: 'sub_ba',
    domain: 'L_T',
    params: [
      { name: 'a', type: IR_INT },
      { name: 'b', type: IR_INT },
    ],
    returnType: IR_INT,
    body: { op: 'sub', left: { op: 'var', name: 'b' }, right: { op: 'var', name: 'a' } },
    generation: 1,
  })

  const nonCommMerge = mergeLinkLibraries(libA, libB)
  assert.equal(nonCommMerge.deduplicatedCount, 0, 'sub_ab and sub_ba must NOT deduplicate')
  assert.equal(nonCommMerge.finalCount, 2, 'Both positional subtraction macros must remain distinct')
  assert.equal(nonCommMerge.kraftReport.valid, true)
  const mergedAb = nonCommMerge.nameMapA.get('sub_ab')!
  const mergedBa = nonCommMerge.nameMapB.get('sub_ba')!
  assert.notEqual(mergedAb, mergedBa)

  const evalAb = executeTypedIr(
    { op: 'call_abs', name: mergedAb, args: [{ op: 'const_int', value: 10n }, { op: 'const_int', value: 3n }] },
    new Map(),
    nonCommMerge.mergedLibrary,
    DEFAULT_IR_BUDGET,
  )
  const evalBa = executeTypedIr(
    { op: 'call_abs', name: mergedBa, args: [{ op: 'const_int', value: 10n }, { op: 'const_int', value: 3n }] },
    new Map(),
    nonCommMerge.mergedLibrary,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(evalAb.ok, true)
  assert.equal(evalBa.ok, true)
  assert.deepEqual(evalAb.value, intVal(7n))
  assert.deepEqual(evalBa.value, intVal(-7n))

  // Alpha-renamed identical positional order (x - y vs a - b) DOES deduplicate
  const libSameAlpha = addTypedIrAbstraction(emptyLib, {
    name: 'sub_xy',
    domain: 'L_T',
    params: [
      { name: 'x', type: IR_INT },
      { name: 'y', type: IR_INT },
    ],
    returnType: IR_INT,
    body: { op: 'sub', left: { op: 'var', name: 'x' }, right: { op: 'var', name: 'y' } },
    generation: 1,
  })
  const sameMerge = mergeLinkLibraries(libA, libSameAlpha)
  assert.equal(sameMerge.deduplicatedCount, 1)
  assert.equal(sameMerge.finalCount, 1)
  assert.equal(sameMerge.kraftReport.valid, true)

  // 3b. Dual-library corpus retention: libB-referenced abstraction survives MDL pruning
  const gridLibA = addTypedIrAbstraction(emptyLib, {
    name: 'crop_flip_a',
    domain: 'L_T',
    params: [{ name: 'g', type: IR_GRID2D }],
    returnType: IR_GRID2D,
    body: {
      op: 'grid_reflect_h',
      grid: { op: 'grid_crop_nonzero', grid: { op: 'var', name: 'g' } },
    },
    generation: 1,
  })
  const gridLibB = addTypedIrAbstraction(
    addTypedIrAbstraction(emptyLib, {
      name: 'rot_flip_b',
      domain: 'L_T',
      params: [{ name: 'g', type: IR_GRID2D }],
      returnType: IR_GRID2D,
      body: {
        op: 'grid_reflect_v',
        grid: {
          op: 'grid_rotate90',
          grid: { op: 'grid_crop_nonzero', grid: { op: 'var', name: 'g' } },
        },
      },
      generation: 1,
    }),
    {
      name: 'unused_bloat_b',
      domain: 'L_T',
      params: [{ name: 'g', type: IR_GRID2D }],
      returnType: IR_GRID2D,
      body: {
        op: 'grid_tile_2x2',
        grid: { op: 'grid_reflect_v', grid: { op: 'var', name: 'g' } },
      },
      generation: 1,
    },
  )

  const dualCorpus: TypedIrExpr[] = [
    { op: 'call_abs', name: 'rot_flip_b', args: [{ op: 'var', name: 'x' }] },
    {
      op: 'grid_recolor',
      grid: { op: 'call_abs', name: 'rot_flip_b', args: [{ op: 'var', name: 'x' }] },
      fromColor: { op: 'const_int', value: 1n },
      toColor: { op: 'const_int', value: 2n },
    },
    {
      op: 'grid_recolor',
      grid: { op: 'call_abs', name: 'rot_flip_b', args: [{ op: 'var', name: 'x' }] },
      fromColor: { op: 'const_int', value: 2n },
      toColor: { op: 'const_int', value: 3n },
    },
    {
      op: 'grid_tile_2x2',
      grid: { op: 'call_abs', name: 'rot_flip_b', args: [{ op: 'var', name: 'x' }] },
    },
    {
      op: 'grid_reflect_h',
      grid: { op: 'call_abs', name: 'rot_flip_b', args: [{ op: 'var', name: 'x' }] },
    },
    {
      op: 'grid_rotate90',
      grid: { op: 'call_abs', name: 'rot_flip_b', args: [{ op: 'var', name: 'x' }] },
    },
  ]

  const dualMerge = mergeLinkLibraries(gridLibA, gridLibB, dualCorpus)
  assert.equal(dualMerge.kraftReport.valid, true)
  const keptBName = dualMerge.nameMapB.get('rot_flip_b')!
  const prunedUnusedName = dualMerge.nameMapB.get('unused_bloat_b')!
  assert.equal(
    dualMerge.mergedLibrary.abstractions.has(keptBName),
    true,
    'libB-referenced abstraction must survive MDL pruning during dual-library merge',
  )
  assert.equal(
    dualMerge.mergedLibrary.abstractions.has(prunedUnusedName),
    false,
    'Unreferenced bloat abstraction must be pruned for MDL',
  )
  assert.ok(dualMerge.prunedForMdlCount >= 1)
}

// ============================================================================
// 4. TypedIr closures, bounds, fuel, rectangular grids & DL accounting
// ============================================================================

function verifyTypedIrClosuresBoundsFuelAndDl(): { readonly sevenDomainsVerified: number } {
  const emptyLib = createTypedIrLibrary()

  // 4a. Dedicated { kind: 'composed_fn' } closure avoids __outer / __inner capture
  const outerFn: TypedIrExpr = {
    op: 'lambda',
    params: [{ name: 'z', type: IR_INT }],
    body: { op: 'add', left: { op: 'var', name: 'z' }, right: { op: 'const_int', value: 10n } },
  }
  const innerFnOuterName: TypedIrExpr = {
    op: 'lambda',
    params: [{ name: '__outer', type: IR_INT }],
    body: { op: 'add', left: { op: 'var', name: '__outer' }, right: { op: 'const_int', value: 1n } },
  }
  const innerFnInnerName: TypedIrExpr = {
    op: 'lambda',
    params: [{ name: '__inner', type: IR_INT }],
    body: { op: 'add', left: { op: 'var', name: '__inner' }, right: { op: 'const_int', value: 2n } },
  }

  const composedExpr: TypedIrExpr = { op: 'compose', outer: outerFn, inner: innerFnOuterName }
  const composedValRes = executeTypedIr(composedExpr, new Map(), emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(composedValRes.ok, true)
  assert.equal(composedValRes.value?.kind, 'composed_fn')

  const applyComposedOuter: TypedIrExpr = {
    op: 'apply',
    fn: composedExpr,
    args: [{ op: 'const_int', value: 5n }],
  }
  const tcComposed = typecheckTypedIr(applyComposedOuter, new Map(), emptyLib)
  assert.equal(tcComposed.ok, true)
  if (tcComposed.ok) {
    assert.equal(typedIrTypesEqual(tcComposed.type, IR_INT), true)
  }
  const execComposedOuter = executeTypedIr(applyComposedOuter, new Map(), emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(execComposedOuter.ok, true)
  assert.deepEqual(
    execComposedOuter.value,
    intVal(16n),
    'apply(compose(λz. z+10, λ__outer. __outer+1), [5]) must equal 16n with zero capture',
  )

  const applyComposedInner: TypedIrExpr = {
    op: 'apply',
    fn: { op: 'compose', outer: outerFn, inner: innerFnInnerName },
    args: [{ op: 'const_int', value: 5n }],
  }
  const execComposedInner = executeTypedIr(applyComposedInner, new Map(), emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(execComposedInner.ok, true)
  assert.deepEqual(execComposedInner.value, intVal(17n))

  // 4b. Pure-BigInt gridTranslate rejects dRow = 10n ** 400n fail-closed (runtime_error / int_overflow)
  const hugeShiftExpr: TypedIrExpr = {
    op: 'grid_translate',
    grid: { op: 'var', name: 'x' },
    dRow: { op: 'const_int', value: 10n ** 400n },
    dCol: { op: 'const_int', value: 0n },
  }
  const hugeShiftRes = executeTypedIr(
    hugeShiftExpr,
    new Map([['x', gridVal([[1n, 2n], [3n, 4n]])]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(hugeShiftRes.ok, false)
  assert.equal(hugeShiftRes.error, 'runtime_error')
  assert.equal(hugeShiftRes.errorDetail, 'int_overflow')

  // Bounded translation still succeeds accurately
  const boundedShiftRes = executeTypedIr(
    {
      op: 'grid_translate',
      grid: { op: 'var', name: 'x' },
      dRow: { op: 'const_int', value: 1n },
      dCol: { op: 'const_int', value: 1n },
    },
    new Map([['x', gridVal([[1n, 2n], [3n, 4n]])]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(boundedShiftRes.ok, true)
  assert.ok(boundedShiftRes.value !== null && boundedShiftRes.value.kind === 'grid2d')
  assert.equal(gridsEqual(boundedShiftRes.value.value, [[0n, 0n], [0n, 1n]]), true)

  // 4c. Jagged grid rejected fail-closed; rotate90^4([[]]) preserved
  const jaggedGrid: TypedIrGrid = [[1n, 2n], [3n]]
  const jaggedRes = executeTypedIr(
    { op: 'grid_reflect_h', grid: { op: 'var', name: 'x' } },
    new Map([['x', gridVal(jaggedGrid)]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(jaggedRes.ok, false)
  assert.equal(jaggedRes.error, 'runtime_error')
  assert.equal(jaggedRes.errorDetail, 'jagged_grid')

  const rot4Expr: TypedIrExpr = {
    op: 'grid_rotate90',
    grid: {
      op: 'grid_rotate90',
      grid: {
        op: 'grid_rotate90',
        grid: { op: 'grid_rotate90', grid: { op: 'var', name: 'x' } },
      },
    },
  }
  const emptyRowGrid: TypedIrGrid = [[]]
  const rot4Res = executeTypedIr(
    rot4Expr,
    new Map([['x', gridVal(emptyRowGrid)]]),
    emptyLib,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(rot4Res.ok, true)
  assert.ok(rot4Res.value !== null && rot4Res.value.kind === 'grid2d')
  assert.equal(gridsEqual(rot4Res.value.value, [[]]), true, 'rotate90^4([[]]) must preserve [[]]')

  // 4d. Pre-increment fuel check aborts strictly at maxSteps = 3n (stepsUsed <= 3n)
  const sevenStepExpr: TypedIrExpr = {
    op: 'add',
    left: { op: 'add', left: { op: 'const_int', value: 1n }, right: { op: 'const_int', value: 2n } },
    right: { op: 'add', left: { op: 'const_int', value: 3n }, right: { op: 'const_int', value: 4n } },
  }
  const fuelRes = executeTypedIr(sevenStepExpr, new Map(), emptyLib, {
    maxSteps: 3n,
    maxMemCells: 1024n,
  })
  assert.equal(fuelRes.ok, false)
  assert.equal(fuelRes.error, 'fuel_exhausted')
  assert.ok(fuelRes.stepsUsed <= 3n, `Pre-increment fuel check must never exceed maxSteps=3n, got ${fuelRes.stepsUsed.toString()}`)
  assert.equal(fuelRes.stepsUsed, 3n)

  // 4e. Distinct varIndexBits and typedIrTypeBits DL accounting + all 7 domains typecheck
  assert.equal(typedIrTypeBits(IR_INT), 3n)
  assert.equal(typedIrTypeBits(IR_BOOL), 3n)
  assert.equal(typedIrTypeBits(IR_LIST_INT), 3n)
  assert.equal(typedIrTypeBits(IR_GRID2D), 3n)
  assert.equal(typedIrTypeBits(IR_GRAPH), 3n)
  const unaryFnBits = typedIrTypeBits(irFnType([IR_INT], IR_INT))
  const binaryFnBits = typedIrTypeBits(irFnType([IR_INT, IR_GRID2D], IR_BOOL))
  const higherOrderFnBits = typedIrTypeBits(irFnType([irFnType([IR_INT], IR_INT)], IR_INT))
  assert.ok(unaryFnBits > 3n)
  assert.ok(binaryFnBits > unaryFnBits)
  assert.ok(higherOrderFnBits > unaryFnBits)

  // Free variable encoding grows strictly with identifier length (injective UTF-16 Elias-gamma)
  const dlShortFree = typedIrDescriptionBits({ op: 'var', name: 'a' }, emptyLib)
  const dlLongFree = typedIrDescriptionBits({ op: 'var', name: 'long_free_identifier' }, emptyLib)
  assert.ok(dlLongFree > dlShortFree, 'Longer free var name must cost strictly more bits')

  // Bound lexical slot 1 costs strictly more than slot 0 (eliasGammaNonNegBits(1n) > eliasGammaNonNegBits(0n))
  const nestedLetSlot0: TypedIrExpr = {
    op: 'let_bind',
    name: 'a',
    value: { op: 'const_int', value: 1n },
    body: {
      op: 'let_bind',
      name: 'b',
      value: { op: 'const_int', value: 2n },
      body: { op: 'var', name: 'a' },
    },
  }
  const nestedLetSlot1: TypedIrExpr = {
    op: 'let_bind',
    name: 'a',
    value: { op: 'const_int', value: 1n },
    body: {
      op: 'let_bind',
      name: 'b',
      value: { op: 'const_int', value: 2n },
      body: { op: 'var', name: 'b' },
    },
  }
  const dlSlot0 = typedIrDescriptionBits(nestedLetSlot0, emptyLib)
  const dlSlot1 = typedIrDescriptionBits(nestedLetSlot1, emptyLib)
  assert.ok(dlSlot1 > dlSlot0, 'Distinct lexical bound slots must have distinct varIndexBits DL')

  // Verify all 7 domains in createSevenDomainIrDemoSuite()
  const sevenSuite = createSevenDomainIrDemoSuite()
  assert.equal(sevenSuite.length, 7)
  let sevenVerified = 0
  for (const entry of sevenSuite) {
    const tc = typecheckTypedIr(entry.expr, entry.envTypes, emptyLib)
    assert.equal(tc.ok, true, `7-domain IR entry '${entry.name}' failed typecheck`)
    if (tc.ok) {
      assert.equal(typedIrTypesEqual(tc.type, entry.expectedType), true)
      sevenVerified += 1
    }
  }
  assert.equal(sevenVerified, 7)
  return { sevenDomainsVerified: sevenVerified }
}

// ============================================================================
// 5. Disjunctive CapabilityHypergraph & shared-budget rescueStalledTask
// ============================================================================

function verifyCapabilityHypergraphAndSharedBudgetRescue(): void {
  // Construct a composite depth-4 task with zero-padded input, color swap 1->5, and 2x2 tiled output
  const in1: TypedIrGrid = [
    [0n, 0n, 0n, 0n],
    [0n, 1n, 2n, 0n],
    [0n, 1n, 0n, 0n],
    [0n, 0n, 0n, 0n],
  ]
  const in2: TypedIrGrid = [
    [0n, 0n, 0n, 0n],
    [0n, 0n, 1n, 0n],
    [0n, 2n, 1n, 0n],
    [0n, 0n, 0n, 0n],
  ]
  // Expected: tile_2x2(recolor(reflect_h(crop_nonzero(x)), 1, 5))
  const targetAst: TypedIrExpr = {
    op: 'grid_tile_2x2',
    grid: {
      op: 'grid_recolor',
      grid: {
        op: 'grid_reflect_h',
        grid: { op: 'grid_crop_nonzero', grid: { op: 'var', name: 'x' } },
      },
      fromColor: { op: 'const_int', value: 1n },
      toColor: { op: 'const_int', value: 5n },
    },
  }
  const emptyLib = createTypedIrLibrary()
  const out1Res = executeTypedIr(targetAst, new Map([['x', gridVal(in1)]]), emptyLib, DEFAULT_IR_BUDGET)
  const out2Res = executeTypedIr(targetAst, new Map([['x', gridVal(in2)]]), emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(out1Res.ok, true)
  assert.equal(out2Res.ok, true)
  assert.ok(out1Res.value?.kind === 'grid2d' && out2Res.value?.kind === 'grid2d')

  const compositeTask: GridTransformTask = Object.freeze({
    kind: 'grid_transform',
    id: 'composite_crop_refh_recolor_tile',
    examples: Object.freeze([
      Object.freeze({ input: in1, output: out1Res.value.value }),
      Object.freeze({ input: in2, output: out2Res.value.value }),
    ]),
    structuralSignature: 'verify:composite_crop_refh_recolor_tile',
  })

  // 5a. Disjunctive unary peel hyperedges unlock target when 1 alternative peel passes
  const hg = new CapabilityHypergraph()
  const synth = synthesizeReversePrerequisites(compositeTask, hg)
  assert.ok(synth.synthesizedSteps.length >= 2, 'Composite task must emit multiple alternative peels')
  assert.equal(synth.emittedHyperedges.length, synth.synthesizedSteps.length)
  for (const edge of synth.emittedHyperedges) {
    assert.equal(edge.prerequisites.length, 1, 'Each alternative peel emits a unary disjunctive hyperedge')
    assert.equal(edge.targetSkill, compositeTask.id)
  }

  // Before any peel passes, compositeTask is blocked (not in frontier)
  assert.equal(
    hg.getFrontierSkills().some(s => s.id === compositeTask.id),
    false,
    'Target must be blocked while all alternative peels are unpassed',
  )
  assert.ok(hg.getMissingPrerequisites(compositeTask.id).length >= 2)

  // Passing ONLY 1 alternative peel unlocks compositeTask immediately!
  hg.markPassed(synth.synthesizedSteps[0]!.id, finiteCost(10n))
  assert.equal(
    hg.getFrontierSkills().some(s => s.id === compositeTask.id),
    true,
    'Passing 1 alternative unary peel hyperedge must unlock target skill in frontier',
  )
  assert.equal(hg.getMissingPrerequisites(compositeTask.id).length, 0)

  // 5b. Shared decrementing budget box: tightCap fails without overshoot; bigCap rescues within budget
  const subSolver = (
    sub: GridTransformTask | { readonly kind: 'list_transform'; readonly id: string; readonly examples: readonly unknown[]; readonly structuralSignature: string },
    lib: TypedIrLibrary,
    budgetSteps: bigint,
  ) => {
    if (sub.kind !== 'grid_transform') {
      return { solved: false, expr: null, stepsUsed: 0n }
    }
    return synthesizeGridIrProgram(sub, lib, budgetSteps, {
      useEGraphPruning: true,
      maxDepth: 2,
    })
  }

  const tightCurr = new PrerequisiteCurriculum()
  const tightCap = 24n
  const tightRescue = tightCurr.rescueStalledTask(compositeTask, subSolver, emptyLib, tightCap, 2)
  assert.equal(tightRescue.rescued, false, 'Tight budget must fail closed on depth-4 composite task')
  assert.ok(
    tightRescue.stepsUsed <= tightCap,
    `Shared budget box overshoot: ${tightRescue.stepsUsed.toString()} > ${tightCap.toString()}`,
  )

  const bigCurr = new PrerequisiteCurriculum()
  const bigCap = 6000n
  const bigRescue = bigCurr.rescueStalledTask(compositeTask, subSolver, emptyLib, bigCap, 2)
  assert.equal(bigRescue.rescued, true, 'Generous budget must rescue depth-4 composite task via reverse peeling')
  assert.notEqual(bigRescue.expr, null)
  assert.ok(bigRescue.stepsUsed <= bigCap)
  assert.ok(bigRescue.prerequisitesSolved.length >= 1)

  for (const ex of compositeTask.examples) {
    const checkExec = executeTypedIr(
      bigRescue.expr!,
      new Map([['x', gridVal(ex.input)]]),
      emptyLib,
      DEFAULT_IR_BUDGET,
    )
    assert.equal(checkExec.ok, true)
    assert.ok(checkExec.value?.kind === 'grid2d')
    assert.equal(gridsEqual(checkExec.value.value, ex.output), true)
  }
}

// ============================================================================
// 6. Deterministic Empowerment (viability-filtered) & Compositional Open Games
// ============================================================================

function verifyEmpowermentVocAndOpenGames(): {
  readonly hubEmp: bigint
  readonly corridorEmp: bigint
  readonly deadEndEmp: bigint
  readonly parallelEqCount: number
} {
  // 6a. Viability-filtered Deterministic Empowerment: hub > corridor > dead_end === 0n
  const world = createKeyHubEmpowermentWorld()
  const hubRes = computeDeterministicEmpowerment(
    world.keyHubBottleneckState,
    world.keyOf,
    world.actions,
    world.step,
    world.isViable,
    3,
  )
  const corridorRes = computeDeterministicEmpowerment(
    world.startCorridorState,
    world.keyOf,
    world.actions,
    world.step,
    world.isViable,
    3,
  )
  const deadEndRes = computeDeterministicEmpowerment(
    world.deadEndState,
    world.keyOf,
    world.actions,
    world.step,
    world.isViable,
    3,
  )
  assert.equal(deadEndRes.reachableViableCount, 0n, 'Trap dead-end outside viability kernel must have 0 empowerment')
  assert.ok(corridorRes.reachableViableCount > deadEndRes.reachableViableCount)
  assert.ok(hubRes.reachableViableCount > corridorRes.reachableViableCount)

  // Discrete VOC exact-ratio allocation
  const vocPos = computeDiscreteVoc(90n, 30n)
  const vocNeg = computeDiscreteVoc(10n, 40n)
  assert.equal(vocPos.profitable, true)
  assert.equal(vocPos.voc, 60n)
  assert.equal(vocNeg.profitable, false)
  const alloc = allocateVocComputeBudget(
    [
      { id: 'high_roi', category: 'compress', deltaValue: 100n, computeCost: 20n },
      { id: 'med_roi', category: 'train', deltaValue: 60n, computeCost: 30n },
      { id: 'negative_voc', category: 'probe', deltaValue: 10n, computeCost: 50n },
    ],
    45n,
  )
  assert.deepEqual(alloc.selectedIds, ['high_roi'])
  assert.equal(alloc.totalCostSpent, 20n)
  assert.equal(alloc.remainingBudget, 25n)

  // 6b. Compositional Open Games (sequential, parallel, Matching Pennies = 0 pure equilibria)
  const seqGame = createSequentialPricingAndBuyGame()
  const seqEq = checkPureNashEquilibrium(seqGame.composedGame, 1n, ([, bought]) => (bought ? 1n : 0n))
  assert.equal(seqEq.hasPureEquilibrium, true)
  assert.ok(seqEq.equilibria.length >= 1)
  assert.equal(seqEq.equilibriumKeys.includes('(p=4;t=4)'), true)

  const parGame = composeOpenGamesParallel(
    createCoordinationOpenGame(),
    createCoordinationOpenGame(),
  )
  const parEq = checkPureNashEquilibrium(parGame, [0n, 0n] as const, () => [0n, 0n] as const)
  assert.equal(parEq.hasPureEquilibrium, true)
  assert.equal(parEq.equilibria.length, 4, 'Parallel tensor of two 2-equilibria coordination games must have 4 equilibria')

  const mpEq = checkPureNashEquilibrium(createMatchingPenniesOpenGame(), 0n, () => 0n)
  assert.equal(mpEq.hasPureEquilibrium, false)
  assert.equal(mpEq.equilibria.length, 0, 'Matching Pennies must have 0 pure Nash equilibria')

  return {
    hubEmp: hubRes.reachableViableCount,
    corridorEmp: corridorRes.reachableViableCount,
    deadEndEmp: deadEndRes.reachableViableCount,
    parallelEqCount: parEq.equilibria.length,
  }
}

// ============================================================================
// 7. Full 5-Domain G0 -> G3 Compounding Benchmark & Equal-Budget do-Ablations
// ============================================================================

function verifyFullFiveDomainCompoundingAndAblations(): {
  readonly g0Solved: number
  readonly g3Solved: number
  readonly totalEval: number
  readonly maxStackDepth: number
  readonly sharedCsolveG0: bigint
  readonly sharedCsolveG3: bigint
  readonly evalTaskCount: number
  readonly trainedEngine: SelfImprovingLinkEngine
  readonly suite: FiveDomainBenchmarkSuite
} {
  // Run the top-level exported benchmark entry point directly
  const benchReport = runFiveDomainCompoundingBenchmark()

  // Also run via explicit SelfImprovingLinkEngine instance to inspect final champion library & sealed Ladder boundary
  const suite = createFiveDomainBenchmarkSuite()
  const disjointDirect = assertFiveDomainDisjoint(suite)
  assert.equal(disjointDirect.valid, true)

  const engine = new SelfImprovingLinkEngine(suite)
  const report = engine.runCompoundingExperiment()

  // Confirm 100% deterministic bit-exact repeatability between top-level runner and engine instance
  assert.equal(report.generations.length, 4)
  assert.equal(benchReport.generations.length, 4)
  for (let i = 0; i < 4; i += 1) {
    assert.equal(
      report.generations[i]!.evalSnapshot.solvedCount,
      benchReport.generations[i]!.evalSnapshot.solvedCount,
    )
    assert.equal(
      report.generations[i]!.evalSnapshot.totalSteps,
      benchReport.generations[i]!.evalSnapshot.totalSteps,
    )
  }

  // 7a. Disjoint train/val/eval splits and zero eval reads during training
  assert.equal(report.disjointness.valid, true)
  assert.equal(report.disjointness.trainEvalOverlap.length, 0)
  assert.equal(report.disjointness.trainValOverlap.length, 0)
  assert.equal(report.disjointness.valEvalOverlap.length, 0)
  assert.equal(report.evalReadCountDuringTraining, 0n)
  assert.equal(engine.getEvalReadCountDuringTraining(), 0n)

  // 7b. Monotone F_eval lift (G0 < G3, reaching 24/24) + Kraft validity on every generation
  for (let i = 0; i < report.generations.length; i += 1) {
    const gen = report.generations[i]!
    assert.equal(gen.kraftValid, true, `Generation G${i} library must satisfy full-alphabet Kraft <= 1`)
    if (i > 0) {
      assert.ok(
        gen.evalSnapshot.solvedCount >= report.generations[i - 1]!.evalSnapshot.solvedCount,
        `F_eval solvedCount must be monotone non-decreasing at G${i}`,
      )
    }
  }
  const g0 = report.generations[0]!
  const g2 = report.generations[2]!
  const g3 = report.generations[3]!
  assert.ok(g0.evalSnapshot.solvedCount < g3.evalSnapshot.solvedCount, 'Strict F_eval lift G0 < G3 required')
  assert.equal(g3.evalSnapshot.totalCount, 24)
  assert.equal(g3.evalSnapshot.solvedCount, 24, 'G3 must reach 24/24 on cold F_eval')

  // 7b2. MAJ-1 & MAJ-2 & MIN-3 regression checks:
  //      - G0 starts with genuinely untrained msgMinBias < 0n and fails eval_plan_concavity_21
  //      - G2 VOC uses accurate 'stacked_stitch_gen2' (never misnamed 'reverse_curriculum_stitch_gen2')
  //      - G3 VOC runs 'train_planning_relational_detour' with real blockUpdatesApplied > 0,
  //        training msgMinBias to 0n and solving eval_plan_concavity_21 strictly within task.maxExpansions
  //        including billed rrtnForwardSteps + workspaceNodeCount!
  const g0UntrainedWeights = createUntrainedPlanningRrtnWeights()
  for (let r = 0; r < 4; r += 1) {
    assert.ok(
      g0UntrainedWeights.msgMinBias[r]![0]! < 0n,
      `G0 untrained msgMinBias[${r}][0] must start strictly negative`,
    )
  }
  const g3TrainedWeights = engine.getChampionState().rrtnWeights
  for (let r = 0; r < 4; r += 1) {
    assert.equal(
      g3TrainedWeights.msgMinBias[r]![0],
      0n,
      `G3 trained msgMinBias[${r}][0] must converge to 0n via F_train workspaceGraphs`,
    )
  }
  assert.equal(
    g2.vocAllocation.selectedIds.includes('reverse_curriculum_stitch_gen2'),
    false,
    'G2 VOC must not use misnamed reverse_curriculum_stitch_gen2',
  )
  assert.equal(g2.vocAllocation.selectedIds.includes('stacked_stitch_gen2'), true)
  assert.equal(g3.vocAllocation.selectedIds.includes('train_planning_relational_detour'), true)
  assert.ok(g3.rrtnTrainingUpdates > 0, 'G3 must apply genuine relational block updates (> 0)')

  const evalConcavity21Task = suite.eval.scalingTasks.find(t => t.id === 'eval_plan_concavity_21')!
  const g0Concavity21 = g0.evalSnapshot.outcomesByTaskId.get('eval_plan_concavity_21')!
  const g3Concavity21 = g3.evalSnapshot.outcomesByTaskId.get('eval_plan_concavity_21')!
  assert.equal(
    g0Concavity21.solved,
    false,
    'G0 untrained weights must NOT solve eval_plan_concavity_21',
  )
  assert.equal(
    g3Concavity21.solved,
    true,
    'G3 trained weights must solve eval_plan_concavity_21 strictly within billed work budget',
  )
  assert.ok(
    g3Concavity21.stepsUsed <= evalConcavity21Task.maxExpansions,
    `G3 billed work (${g3Concavity21.stepsUsed}) must stay <= maxExpansions (${evalConcavity21Task.maxExpansions})`,
  )
  assert.ok(
    g3Concavity21.detail.includes('fwd=') && g3Concavity21.detail.includes('ws='),
    `G3 scaling_planning detail must transparently report billed fwd and ws counts, got ${g3Concavity21.detail}`,
  )

  // 7c. 3-level abstraction stacking (d >= 2) & zero double-crop bloat in champion library
  assert.ok(g3.maxAbstractionStackDepth >= 2, `Expected 3-level stacking (d >= 2), got ${g3.maxAbstractionStackDepth}`)
  assert.ok(g3.stackedAbstractionsCount >= 1)
  const champLib = engine.getChampionState().library
  assert.equal(verifyTypedIrLibraryKraft(champLib).valid, true)
  for (const abs of champLib.abstractions.values()) {
    assert.equal(
      hasDoubleCrop(abs.body),
      false,
      `Abstraction '${abs.name}' must not contain redundant double-crop bloat`,
    )
    const expandedBody = inlineAbsCallsAudit(abs.body, champLib)
    assert.equal(
      hasDoubleCrop(expandedBody),
      false,
      `Expanded abstraction '${abs.name}' must not contain nested double-crop bloat`,
    )
  }

  // 7d. Shared C_solve drop & 0 budget overshoots across ALL generation + ablation snapshots
  assert.equal(report.csolveDroppedOnShared, true)
  assert.ok(report.sharedTasksSolvedInG0AndG3 > 0)
  assert.ok(report.sharedCsolveG3 < report.sharedCsolveG0)

  const evalTasks: readonly FiveDomainTask[] = [
    ...suite.eval.gridTasks,
    ...suite.eval.dpoTasks,
    ...suite.eval.symbolicTasks,
    ...suite.eval.scalingTasks,
    ...suite.eval.pomdpTasks,
  ]
  const evalTaskMap = new Map<string, FiveDomainTask>(evalTasks.map(t => [t.id, t]))
  let totalOvershoots = 0
  for (const gen of report.generations) {
    totalOvershoots += countSnapshotBudgetOvershoots(gen.evalSnapshot, evalTaskMap)
  }
  for (const ab of report.ablations) {
    totalOvershoots += countSnapshotBudgetOvershoots(ab.snapshot, evalTaskMap)
  }
  assert.equal(totalOvershoots, 0, 'Zero budget overshoots allowed across all generation and ablation snapshots')

  // 7e. Unforgeable Ladder rejects genuine unpruned bloated candidates AND forged "verified:..." strings
  assert.equal(report.bloatRejectionDecision.promoted, false, 'Over-cap genuine bloated candidate must be rejected')
  assert.ok(report.underCapBloatRejectionDecision !== undefined)
  assert.equal(
    report.underCapBloatRejectionDecision.promoted,
    false,
    'Under-cap non-improving bloated candidate must be rejected',
  )

  const sealedBoundary = engine.getLadderBoundary()
  const valProblems = engine.getValProblems()
  assert.throws(
    () => sealedBoundary.verify(valProblems[0]!, ['verified:forged']),
    /ladder mode/,
    'Sealed ladder boundary must reject direct verify() readout',
  )
  const forgedAgent: DiscreteAgent<string, LadderSolutionArtifact | string> = Object.freeze({
    id: 'forged_string_agent',
    descriptionBits: 8n,
    solve: (problem: DiscreteProblem<string, LadderSolutionArtifact | string>) =>
      Object.freeze({ actions: Object.freeze([`verified:${problem.id}:forged`]) }),
  })
  const forgedDecision = sealedBoundary.proposeLadderPromotion(
    forgedAgent,
    canonicalHash('forged_string_agent'),
    valProblems,
  )
  assert.equal(forgedDecision.promoted, false, 'Sealed Ladder must reject forged "verified:..." strings')

  // 7f. All 4 equal-budget do-ablations strictly worse than full_g3
  assert.equal(report.allFourEnginesCausallyPositive, true)
  const expectedAblationNames = [
    'without_dpo',
    'without_psr_atlas',
    'without_tropical_rrtn',
    'without_stitch_curriculum',
  ] as const
  const abByName = new Map(report.ablations.map(a => [a.name, a]))
  const fullG3Ab = abByName.get('full_g3')
  assert.ok(fullG3Ab !== undefined && fullG3Ab.snapshot.solvedCount === 24)
  for (const name of expectedAblationNames) {
    const ab = abByName.get(name)
    assert.ok(ab !== undefined, `Missing ablation '${name}'`)
    assert.equal(ab.strictlyWorseThanFull, true, `Ablation '${name}' must be strictly worse than full_g3`)
    assert.ok(ab.solvedDeltaVsFull > 0, `Ablation '${name}' must drop solved count vs full_g3`)
    assert.ok(ab.snapshot.solvedCount < fullG3Ab.snapshot.solvedCount)
  }

  // Also verify report summary sub-checks match
  assert.equal(report.empowermentCheck.hubStrictlyBeatsDeadEnd, true)
  assert.equal(report.empowermentCheck.deadEndReachable, 0n)
  assert.equal(report.openGamesCheck.matchingPenniesPureEquilibria, 0)
  assert.equal(report.linkLibraryMergeCheck.kraftValid, true)
  assert.equal(report.sevenDomainIrTypesVerified, 7)

  return {
    g0Solved: g0.evalSnapshot.solvedCount,
    g3Solved: g3.evalSnapshot.solvedCount,
    totalEval: g3.evalSnapshot.totalCount,
    maxStackDepth: g3.maxAbstractionStackDepth,
    sharedCsolveG0: report.sharedCsolveG0,
    sharedCsolveG3: report.sharedCsolveG3,
    evalTaskCount: evalTasks.length,
    trainedEngine: engine,
    suite,
  }
}

// ============================================================================
// 8. 4 Live Negative-Control Mutants (mutants=4/4)
// ============================================================================

function runNegativeControlMutants(
  trainedEngine: SelfImprovingLinkEngine,
  suite: FiveDomainBenchmarkSuite,
): number {
  let killed = 0
  const emptyLib = createTypedIrLibrary()

  // Mutant 1: Unsound grid_recolor_chain mutant (caught by unseen [[1, 2]] counterexample)
  const originalRecolorChain: TypedIrExpr = {
    op: 'grid_recolor',
    grid: {
      op: 'grid_recolor',
      grid: { op: 'var', name: 'x' },
      fromColor: { op: 'const_int', value: 1n },
      toColor: { op: 'const_int', value: 2n },
    },
    fromColor: { op: 'const_int', value: 2n },
    toColor: { op: 'const_int', value: 4n },
  }
  const unsoundMutantFolded: TypedIrExpr = {
    op: 'grid_recolor',
    grid: { op: 'var', name: 'x' },
    fromColor: { op: 'const_int', value: 1n },
    toColor: { op: 'const_int', value: 4n },
  }
  // On training witness [[1, 3]] the unsound mutant passes undetected
  const seenWitness = new Map<string, TypedIrValue>([['x', gridVal([[1n, 3n]])]])
  const origSeen = executeTypedIr(originalRecolorChain, seenWitness, emptyLib, DEFAULT_IR_BUDGET)
  const mutSeen = executeTypedIr(unsoundMutantFolded, seenWitness, emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(origSeen.ok && mutSeen.ok, true)
  assert.equal(typedIrValuesEqual(origSeen.value!, mutSeen.value!), true)
  // On unseen counterexample [[1, 2]] the unsound mutant diverges ([[4, 2]] != [[4, 4]]) while genuine E-Graph stays exact
  const unseenCounterexample = new Map<string, TypedIrValue>([['x', gridVal([[1n, 2n]])]])
  const origUnseen = executeTypedIr(originalRecolorChain, unseenCounterexample, emptyLib, DEFAULT_IR_BUDGET)
  const mutUnseen = executeTypedIr(unsoundMutantFolded, unseenCounterexample, emptyLib, DEFAULT_IR_BUDGET)
  const safeCompressor = new StitchEgglogCompressor(emptyLib)
  const safeSimplified = safeCompressor.simplify(originalRecolorChain, [seenWitness])
  const safeUnseen = executeTypedIr(safeSimplified.simplified, unseenCounterexample, emptyLib, DEFAULT_IR_BUDGET)
  assert.equal(origUnseen.ok && mutUnseen.ok && safeUnseen.ok, true)
  assert.equal(
    typedIrValuesEqual(origUnseen.value!, mutUnseen.value!),
    false,
    'Mutant 1: unsound grid_recolor_chain fold must be caught by unseen [[1, 2]] counterexample',
  )
  assert.equal(typedIrValuesEqual(origUnseen.value!, safeUnseen.value!), true)
  killed += 1

  // Mutant 2: Swapped-arg deduplication mutant treating sub_ab == sub_ba (caught by semantic probe on (10, 3))
  const libA = addTypedIrAbstraction(emptyLib, {
    name: 'sub_ab',
    domain: 'L_T',
    params: [
      { name: 'a', type: IR_INT },
      { name: 'b', type: IR_INT },
    ],
    returnType: IR_INT,
    body: { op: 'sub', left: { op: 'var', name: 'a' }, right: { op: 'var', name: 'b' } },
    generation: 1,
  })
  const libB = addTypedIrAbstraction(emptyLib, {
    name: 'sub_ba',
    domain: 'L_T',
    params: [
      { name: 'a', type: IR_INT },
      { name: 'b', type: IR_INT },
    ],
    returnType: IR_INT,
    body: { op: 'sub', left: { op: 'var', name: 'b' }, right: { op: 'var', name: 'a' } },
    generation: 1,
  })
  const realMerge = mergeLinkLibraries(libA, libB)
  assert.equal(realMerge.deduplicatedCount, 0)
  // Mutant collapses sub_ba onto sub_ab's body
  const mutantCollapsedLib = libA
  const probeArgs: readonly TypedIrExpr[] = [
    { op: 'const_int', value: 10n },
    { op: 'const_int', value: 3n },
  ]
  const groundBa = executeTypedIr(
    { op: 'call_abs', name: 'sub_ba', args: probeArgs },
    new Map(),
    libB,
    DEFAULT_IR_BUDGET,
  )
  const mutantBa = executeTypedIr(
    { op: 'call_abs', name: 'sub_ab', args: probeArgs },
    new Map(),
    mutantCollapsedLib,
    DEFAULT_IR_BUDGET,
  )
  const mergedBa = executeTypedIr(
    { op: 'call_abs', name: realMerge.nameMapB.get('sub_ba')!, args: probeArgs },
    new Map(),
    realMerge.mergedLibrary,
    DEFAULT_IR_BUDGET,
  )
  assert.equal(groundBa.ok && mutantBa.ok && mergedBa.ok, true)
  assert.equal(
    typedIrValuesEqual(groundBa.value!, mutantBa.value!),
    false,
    'Mutant 2: swapped-arg deduplication mutant must be caught by semantic probe on (10, 3)',
  )
  assert.equal(typedIrValuesEqual(groundBa.value!, mergedBa.value!), true)
  killed += 1

  // Mutant 3: Forged Ladder string-trust mutant (caught by unforgeable replay verifier rejecting "verified:...")
  const valTasks: readonly FiveDomainTask[] = [
    ...suite.val.gridTasks,
    ...suite.val.dpoTasks,
    ...suite.val.symbolicTasks,
    ...suite.val.scalingTasks,
    ...suite.val.pomdpTasks,
  ]
  assert.ok(valTasks.length >= 5)
  for (const valTask of valTasks) {
    assert.equal(
      verifyFiveDomainLadderArtifact(valTask, `verified:${valTask.id}:forged`),
      false,
      `Mutant 3: unforgeable verifier must reject forged string artifact on '${valTask.id}'`,
    )
  }
  const forgedTrustAgent: DiscreteAgent<string, LadderSolutionArtifact | string> = Object.freeze({
    id: 'mutant_forged_string_trust',
    descriptionBits: 1n,
    solve: (problem: DiscreteProblem<string, LadderSolutionArtifact | string>) =>
      Object.freeze({ actions: Object.freeze([`verified:${problem.id}:forged`]) }),
  })
  const forgedLadderRes = trainedEngine.getLadderBoundary().proposeLadderPromotion(
    forgedTrustAgent,
    canonicalHash('mutant_forged_string_trust'),
    trainedEngine.getValProblems(),
  )
  assert.equal(
    forgedLadderRes.promoted,
    false,
    'Mutant 3: sealed Ladder boundary must reject forged string-trust candidate',
  )
  killed += 1

  // Mutant 4: Eval-split read-leak mutant reading F_eval during training (caught by recursive Proxy evalReadCountDuringTraining > 0n)
  const baseSuite = createFiveDomainBenchmarkSuite()
  let leakArmed = false
  let leakyEngineRef: SelfImprovingLinkEngine | null = null
  const leakingTrainProxy: FiveDomainSplit = new Proxy(baseSuite.train, {
    get(target, prop, receiver) {
      if (leakArmed && leakyEngineRef !== null) {
        leakArmed = false
        // Simulate a covert trainer peeking into guarded F_eval while training Proxy is armed!
        const leakedTask = leakyEngineRef.getGuardedEvalSplitForAudit().gridTasks[0]
        assert.ok(leakedTask !== undefined)
      }
      return Reflect.get(target, prop, receiver)
    },
  })
  const leakySuite: FiveDomainBenchmarkSuite = Object.freeze({
    train: leakingTrainProxy,
    val: baseSuite.val,
    eval: baseSuite.eval,
  })
  const leakyEngine = new SelfImprovingLinkEngine(leakySuite)
  leakyEngineRef = leakyEngine
  leakArmed = true
  const leakyReport = leakyEngine.runCompoundingExperiment()
  assert.ok(
    leakyReport.evalReadCountDuringTraining > 0n,
    `Mutant 4: recursive eval Proxy must catch F_eval read during training, got ${leakyReport.evalReadCountDuringTraining.toString()}`,
  )
  killed += 1

  return killed
}

function main(): void {
  verifyEGraphLeafPreservationAndUniversalLaws()
  verifyStitchLexicalCaptureAndBetaEquiv()
  verifyLinkLibraryMerge()
  const { sevenDomainsVerified } = verifyTypedIrClosuresBoundsFuelAndDl()
  verifyCapabilityHypergraphAndSharedBudgetRescue()
  const { hubEmp, corridorEmp, deadEndEmp, parallelEqCount } = verifyEmpowermentVocAndOpenGames()
  const bench = verifyFullFiveDomainCompoundingAndAblations()
  const mutantsKilled = runNegativeControlMutants(bench.trainedEngine, bench.suite)
  assert.equal(mutantsKilled, 4)

  console.log(
    `PASS verify/self-improving-engine` +
      ` | domains=${sevenDomainsVerified}/7` +
      ` | f_eval=${bench.g0Solved}->${bench.g3Solved}/${bench.totalEval}` +
      ` | stack_depth=${bench.maxStackDepth}` +
      ` | csolve_shared=${bench.sharedCsolveG0.toString()}->${bench.sharedCsolveG3.toString()}` +
      ` | empowerment=${hubEmp.toString()}>${corridorEmp.toString()}>${deadEndEmp.toString()}` +
      ` | open_games_par=${parallelEqCount}` +
      ` | eval_reads_train=0` +
      ` | ablations=4/4` +
      ` | mutants=${mutantsKilled}/4`,
  )
}

main()
