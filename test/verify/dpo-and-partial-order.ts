/**
 * Deterministic fail-closed verification suite for Link Base v3 Engine 1:
 *   1. All 5 DiscreteQuantale<Q> instances (Boolean, Tropical Cost, Lex-Pareto,
 *      Pareto Antichains, PosBool Why-Provenance including uncanonicalized inputs)
 *      with full Lawvere residuation verification and generic quantaleShortestPaths.
 *   2. Adhesive Typed Attributed Directed Multigraphs: 1-WL collision vs exact
 *      multigraph isomorphism (C_6 vs C_3 + C_3), parallel multiedge separation,
 *      empty-graph fixed-map rejection, and factored-tuple round-trip.
 *   3. Double-Pushout (DPO) gluing condition: dangling-edge rejection, delete/preserve
 *      identification rejection, and non-injective conflicting concrete RHS attribute
 *      rejection.
 *   4. Local Church-Rosser: static same-value RHS write conflict (rSetA vs rSetBAndTag),
 *      guard conflict (rSpawn vs rGuard), attrUpdate hidden read conflict
 *      (rCopyXtoY vs rIncX), and parallel-independent commuting rules.
 *   5. Godefroid sleep-set (W, D) partial-order planner: k! symmetry collapse,
 *      protectedNodes pinned in iso closed-set, iso-transported sleepKeys, and
 *      fresh-ID reuse incarnation safety across wave_parallel, lex_min, and lex_max.
 *   6. Structured cospans: associativity, renamed symmetric boundary isomorphism
 *      backtracking (csA vs csB), outer + inner boundary protection, automatic
 *      minimum-vertex-separator discovery (discoverGraphCospanSeparator), and strict
 *      shared totalMaxExpansions budget (left + right <= total).
 *   7. Live negative-control mutants proving fail-closed detection when mechanisms break.
 *
 * Strictly discrete and 100% deterministic: zero floats, zero Math.*, zero PRNGs, zero clocks.
 */

import assert from 'node:assert/strict'
import {
  INF_COST,
  ZERO_COST,
  costCmp,
  costEq,
  costLe,
  finiteCost,
  isFiniteCost,
  lexParetoEq,
  makeLexParetoCost,
  type DiscreteCost,
  type LexParetoCost,
} from '../../code/base/minimal-kernel'
import {
  ATTR_WILDCARD,
  BOOLEAN_QUANTALE,
  LEX_PARETO_QUANTALE,
  PARETO_ANTICHAIN_QUANTALE,
  PROVENANCE_SET_QUANTALE,
  TROPICAL_COST_QUANTALE,
  applyDpoRule,
  areCospansIsomorphic,
  areGraphsIsomorphic,
  canonicalGraphSignature,
  canonicalizeProvenance,
  checkDpoGluingCondition,
  checkParallelIndependence,
  composeCospans,
  computeIndependentCompositions,
  computeParallelWaves,
  computeWlColors,
  computeWorkAndDepth,
  derivePartialOrderFromTrace,
  discoverGraphCospanSeparator,
  emptyTypedGraph,
  executePartialOrderPlan,
  findApplicableDpoMatches,
  findDpoMatches,
  findGraphIsomorphism,
  fromFactoredTuple,
  makeDpoRule,
  makeLexParetoQuantale,
  makeParetoAntichainQuantale,
  makeTypedGraph,
  planDpoPartialOrder,
  provenanceFromTags,
  provenanceTag,
  quantaleShortestPaths,
  solveDecomposedCospanProblem,
  toFactoredTuple,
  validateCospan,
  validateDpoRule,
  validateTypedGraph,
  verifyQuantaleLaws,
  type DiscreteQuantale,
  type DpoMatch,
  type DpoRule,
  type DpoTraceEntry,
  type GraphCospan,
  type GraphEdge,
  type GraphNode,
  type ProvenanceValue,
  type TypeSchema,
  type TypedGraph,
} from '../../code/graph/dpo-and-partial-order'

function c(v: bigint): DiscreteCost {
  return finiteCost(v)
}

function lp(v: bigint, o0: bigint, o1: bigint): LexParetoCost {
  return makeLexParetoCost(c(v), [c(o0), c(o1)])
}

function makeDirectedCycleGraph(
  prefix: string,
  lengths: readonly number[],
): TypedGraph {
  const nodes: GraphNode[] = []
  const edges: GraphEdge[] = []
  let edgeCounter = 0
  for (let comp = 0; comp < lengths.length; comp += 1) {
    const len = lengths[comp]!
    for (let i = 0; i < len; i += 1) {
      nodes.push({ id: `${prefix}_c${comp}_v${i}`, type: 'vertex', attrs: {} })
    }
    for (let i = 0; i < len; i += 1) {
      const src = `${prefix}_c${comp}_v${i}`
      const dst = `${prefix}_c${comp}_v${(i + 1) % len}`
      edges.push({ id: `${prefix}_e${edgeCounter}`, type: 'arc', src, dst, attrs: {} })
      edgeCounter += 1
    }
  }
  return makeTypedGraph(nodes, edges)
}

function verifyQuantales(): { readonly totalTriples: bigint } {
  let totalTriples = 0n

  // 1. Boolean Reachability Quantale
  const boolRep = verifyQuantaleLaws(BOOLEAN_QUANTALE, [false, true])
  assert.equal(boolRep.passed, true, `BOOLEAN_QUANTALE failed: ${boolRep.failures.join('; ')}`)
  totalTriples += boolRep.triplesChecked

  // 2. Tropical Cost Quantale
  const tropSamples: readonly DiscreteCost[] = [INF_COST, ZERO_COST, c(1n), c(2n), c(5n)]
  const tropRep = verifyQuantaleLaws(TROPICAL_COST_QUANTALE, tropSamples)
  assert.equal(tropRep.passed, true, `TROPICAL_COST_QUANTALE failed: ${tropRep.failures.join('; ')}`)
  totalTriples += tropRep.triplesChecked

  // 3. Lex-Pareto Quantale (m = 2)
  const lpQ = makeLexParetoQuantale(2)
  const lpSamples: readonly LexParetoCost[] = [
    lpQ.zero,
    lpQ.one,
    lp(0n, 1n, 3n),
    lp(0n, 2n, 1n),
    lp(1n, 0n, 2n),
  ]
  const lpRep = verifyQuantaleLaws(LEX_PARETO_QUANTALE, lpSamples)
  assert.equal(lpRep.passed, true, `LEX_PARETO_QUANTALE failed: ${lpRep.failures.join('; ')}`)
  totalTriples += lpRep.triplesChecked

  // 4. Pareto Antichain Quantale (m = 2)
  const paQ = makeParetoAntichainQuantale(2)
  const paSamples: readonly (readonly LexParetoCost[])[] = [
    paQ.zero,
    paQ.one,
    [lp(0n, 1n, 4n)],
    [lp(0n, 3n, 1n)],
    [lp(0n, 1n, 4n), lp(0n, 3n, 1n)],
    [lp(1n, 0n, 0n)],
  ]
  const paRep = verifyQuantaleLaws(PARETO_ANTICHAIN_QUANTALE, paSamples)
  assert.equal(paRep.passed, true, `PARETO_ANTICHAIN_QUANTALE failed: ${paRep.failures.join('; ')}`)
  totalTriples += paRep.triplesChecked

  // 5. PosBool Why-Provenance Quantale INCLUDING uncanonicalized inputs (unsorted, dupes, supersets)
  const uncanonA: ProvenanceValue = [
    ['z', 'a', 'a'],
    ['a', 'z', 'extra'],
  ]
  const uncanonB: ProvenanceValue = [
    ['b', 'a', 'b'],
    ['b'],
  ]
  const uncanonC: ProvenanceValue = [
    ['c', 'b'],
    ['a'],
    ['a', 'c'],
  ]
  const provSamples: readonly ProvenanceValue[] = [
    PROVENANCE_SET_QUANTALE.zero,
    PROVENANCE_SET_QUANTALE.one,
    provenanceTag('a'),
    provenanceFromTags(['b', 'a']),
    uncanonA,
    uncanonB,
    uncanonC,
  ]
  const provRep = verifyQuantaleLaws(PROVENANCE_SET_QUANTALE, provSamples)
  assert.equal(provRep.passed, true, `PROVENANCE_SET_QUANTALE failed: ${provRep.failures.join('; ')}`)
  totalTriples += provRep.triplesChecked

  // Verify uncanonicalized inputs compare identically to canonicalized values across all operations
  assert.equal(
    PROVENANCE_SET_QUANTALE.eq(uncanonA, canonicalizeProvenance(uncanonA)),
    true,
    'Uncanonicalized provenance must equal its canonical form',
  )
  assert.equal(
    PROVENANCE_SET_QUANTALE.eq(uncanonB, provenanceTag('b')),
    true,
    'Superset [b, a, b] must be absorbed by minimal witness [b]',
  )
  const resUncanon = PROVENANCE_SET_QUANTALE.residuatedLeft!(uncanonC, uncanonB)
  const resCanon = PROVENANCE_SET_QUANTALE.residuatedLeft!(
    canonicalizeProvenance(uncanonC),
    canonicalizeProvenance(uncanonB),
  )
  assert.equal(
    PROVENANCE_SET_QUANTALE.eq(resUncanon, resCanon),
    true,
    'Lawvere residuation on uncanonicalized provenance must match canonicalized form',
  )

  // Generic Bellman-Ford shortest paths across Tropical, Pareto Antichain, and Provenance
  const states = ['S', 'A', 'B', 'G'] as const
  const tropSp = quantaleShortestPaths({
    quantale: TROPICAL_COST_QUANTALE,
    states,
    stateKey: s => s,
    start: 'S',
    edges: [
      { from: 'S', to: 'A', action: 'sa', weight: c(2n) },
      { from: 'A', to: 'G', action: 'ag', weight: c(5n) },
      { from: 'S', to: 'B', action: 'sb', weight: c(3n) },
      { from: 'B', to: 'G', action: 'bg', weight: c(1n) },
    ],
  })
  assert.equal(tropSp.converged, true)
  assert.equal(costEq(tropSp.distances.get('G')!, c(4n)), true)

  const paSp = quantaleShortestPaths({
    quantale: PARETO_ANTICHAIN_QUANTALE,
    states,
    stateKey: s => s,
    start: 'S',
    edges: [
      { from: 'S', to: 'A', action: 'sa', weight: [lp(0n, 1n, 5n)] },
      { from: 'A', to: 'G', action: 'ag', weight: [lp(0n, 1n, 1n)] },
      { from: 'S', to: 'B', action: 'sb', weight: [lp(0n, 4n, 1n)] },
      { from: 'B', to: 'G', action: 'bg', weight: [lp(0n, 1n, 1n)] },
    ],
  })
  assert.equal(paSp.converged, true)
  const gFront = paSp.distances.get('G')!
  assert.equal(gFront.length, 2, 'Pareto front at G must keep both incomparable trade-offs')
  assert.equal(lexParetoEq(gFront[0]!, lp(0n, 2n, 6n)), true)
  assert.equal(lexParetoEq(gFront[1]!, lp(0n, 5n, 2n)), true)

  const provSp = quantaleShortestPaths({
    quantale: PROVENANCE_SET_QUANTALE,
    states,
    stateKey: s => s,
    start: 'S',
    edges: [
      { from: 'S', to: 'A', action: 'sa', weight: provenanceTag('e1') },
      { from: 'A', to: 'G', action: 'ag', weight: provenanceTag('e2') },
      { from: 'S', to: 'B', action: 'sb', weight: provenanceTag('e3') },
      { from: 'B', to: 'G', action: 'bg', weight: provenanceTag('e2') },
    ],
  })
  assert.equal(provSp.converged, true)
  assert.equal(
    PROVENANCE_SET_QUANTALE.eq(provSp.distances.get('G')!, [['e1', 'e2'], ['e2', 'e3']]),
    true,
  )

  return { totalTriples }
}

function verifyWlAndExactIsomorphism(): void {
  // Classic 1-WL collision: directed C_6 vs disjoint C_3 + C_3
  const c6 = makeDirectedCycleGraph('six', [6])
  const c6Relabeled = makeDirectedCycleGraph('six_copy', [6])
  const c3c3 = makeDirectedCycleGraph('tris', [3, 3])

  const wl6 = computeWlColors(c6, 12n)
  const wl33 = computeWlColors(c3c3, 12n)
  assert.equal(
    wl6.canonicalColorSignature,
    wl33.canonicalColorSignature,
    '1-WL must collide on regular C_6 vs C_3 + C_3',
  )
  assert.equal(
    areGraphsIsomorphic(c6, c3c3),
    false,
    'Exact multigraph isomorphism must separate C_6 from C_3 + C_3 despite 1-WL collision',
  )
  assert.equal(findGraphIsomorphism(c6, c3c3), null)
  assert.equal(
    areGraphsIsomorphic(c6, c6Relabeled),
    true,
    'Exact isomorphism must match relabeled C_6',
  )

  // Parallel multiedge distinction
  const multi2 = makeTypedGraph(
    [
      { id: 'u', type: 'node', attrs: {} },
      { id: 'v', type: 'node', attrs: {} },
    ],
    [
      { id: 'e1', type: 'wire', src: 'u', dst: 'v', attrs: { w: 1n } },
      { id: 'e2', type: 'wire', src: 'u', dst: 'v', attrs: { w: 1n } },
    ],
  )
  const multi2Renamed = makeTypedGraph(
    [
      { id: 'p', type: 'node', attrs: {} },
      { id: 'q', type: 'node', attrs: {} },
    ],
    [
      { id: 'k1', type: 'wire', src: 'p', dst: 'q', attrs: { w: 1n } },
      { id: 'k2', type: 'wire', src: 'p', dst: 'q', attrs: { w: 1n } },
    ],
  )
  const multiDiffAttr = makeTypedGraph(
    [
      { id: 'p', type: 'node', attrs: {} },
      { id: 'q', type: 'node', attrs: {} },
    ],
    [
      { id: 'k1', type: 'wire', src: 'p', dst: 'q', attrs: { w: 1n } },
      { id: 'k2', type: 'wire', src: 'p', dst: 'q', attrs: { w: 2n } },
    ],
  )
  assert.equal(areGraphsIsomorphic(multi2, multi2Renamed), true)
  assert.equal(areGraphsIsomorphic(multi2, multiDiffAttr), false)

  // Empty-graph fixed-map rejection
  const e1 = emptyTypedGraph()
  const e2 = emptyTypedGraph()
  assert.notEqual(findGraphIsomorphism(e1, e2), null, 'Empty graphs without pins are isomorphic')
  assert.equal(
    findGraphIsomorphism(e1, e2, new Map([['ghost', 'ghost']])),
    null,
    'Empty graph with non-empty fixedNodeMap must be rejected',
  )
  assert.equal(
    findGraphIsomorphism(e1, e2, undefined, new Map([['e_ghost', 'e_ghost']])),
    null,
    'Empty graph with non-empty fixedEdgeMap must be rejected',
  )

  // Factored tuple round-trip & schema validation
  const tuple = { alpha: 7n, label: 'ready', count: -3n }
  const asGraph = fromFactoredTuple(tuple)
  const back = toFactoredTuple(asGraph)
  assert.deepEqual(back, tuple)
  assert.ok(canonicalGraphSignature(asGraph).length > 0)

  const schema: TypeSchema = {
    nodeTypes: {
      unit: { attrs: { power: 'bigint' } },
    },
    edgeTypes: {
      link: { srcType: 'unit', dstType: 'unit', attrs: { weight: 'bigint' } },
    },
  }
  const validG = makeTypedGraph(
    [
      { id: 'n1', type: 'unit', attrs: { power: 5n } },
      { id: 'n2', type: 'unit', attrs: { power: 9n } },
    ],
    [{ id: 'e1', type: 'link', src: 'n1', dst: 'n2', attrs: { weight: 2n } }],
  )
  assert.equal(validateTypedGraph(validG, schema).valid, true)
  const badAttrG = makeTypedGraph(
    [{ id: 'n1', type: 'unit', attrs: { power: 'wrong_kind' } }],
    [],
  )
  assert.equal(validateTypedGraph(badAttrG, schema).valid, false)
}

function verifyDpoGluing(): void {
  // 1. Dangling-edge rejection
  const hostWithEdge = makeTypedGraph(
    [
      { id: 'a', type: 'node', attrs: {} },
      { id: 'b', type: 'node', attrs: {} },
    ],
    [{ id: 'e_dangle', type: 'arc', src: 'a', dst: 'b', attrs: {} }],
  )
  const deleteSingleNodeRule = makeDpoRule({
    name: 'delete_node',
    lhs: makeTypedGraph([{ id: 'x', type: 'node', attrs: {} }], []),
    interfaceGraph: emptyTypedGraph(),
    rhs: emptyTypedGraph(),
  })
  assert.equal(validateDpoRule(deleteSingleNodeRule).valid, true)
  const matchA: DpoMatch = { nodeMap: new Map([['x', 'a']]), edgeMap: new Map() }
  const danglingGluing = checkDpoGluingCondition(hostWithEdge, deleteSingleNodeRule, matchA)
  assert.equal(danglingGluing.satisfied, false)
  assert.deepEqual(danglingGluing.danglingEdges, ['e_dangle'])
  const applyDangling = applyDpoRule(hostWithEdge, deleteSingleNodeRule, matchA)
  assert.equal(applyDangling.applied, false)
  if (!applyDangling.applied) {
    assert.equal(applyDangling.reason, 'gluing_condition_violated')
  }

  // 2. Non-injective delete + preserve identification rejection
  const hostSingle = makeTypedGraph([{ id: 'h0', type: 'node', attrs: { color: 'init' } }], [])
  const delOneKeepOne = makeDpoRule({
    name: 'del_l2_keep_l1',
    lhs: makeTypedGraph(
      [
        { id: 'l1', type: 'node', attrs: {} },
        { id: 'l2', type: 'node', attrs: {} },
      ],
      [],
    ),
    interfaceGraph: makeTypedGraph([{ id: 'l1', type: 'node', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'l1', type: 'node', attrs: {} }], []),
  })
  const nonInjMatch: DpoMatch = {
    nodeMap: new Map([
      ['l1', 'h0'],
      ['l2', 'h0'],
    ]),
    edgeMap: new Map(),
  }
  const delIdGluing = checkDpoGluingCondition(hostSingle, delOneKeepOne, nonInjMatch)
  assert.equal(delIdGluing.satisfied, false)
  assert.ok(delIdGluing.identificationViolations.length >= 1)

  // 3. Non-injective conflicting concrete RHS attributes on preserved K nodes rejected
  const conflictingRhsRule = makeDpoRule({
    name: 'conflict_rhs_attrs',
    lhs: makeTypedGraph(
      [
        { id: 'k1', type: 'node', attrs: { color: ATTR_WILDCARD } },
        { id: 'k2', type: 'node', attrs: { color: ATTR_WILDCARD } },
      ],
      [],
    ),
    interfaceGraph: makeTypedGraph(
      [
        { id: 'k1', type: 'node', attrs: {} },
        { id: 'k2', type: 'node', attrs: {} },
      ],
      [],
    ),
    rhs: makeTypedGraph(
      [
        { id: 'k1', type: 'node', attrs: { color: 'crimson' } },
        { id: 'k2', type: 'node', attrs: { color: 'cobalt' } },
      ],
      [],
    ),
  })
  const nonInjConflictMatch: DpoMatch = {
    nodeMap: new Map([
      ['k1', 'h0'],
      ['k2', 'h0'],
    ]),
    edgeMap: new Map(),
  }
  const conflictGluing = checkDpoGluingCondition(
    hostSingle,
    conflictingRhsRule,
    nonInjConflictMatch,
  )
  assert.equal(
    conflictGluing.satisfied,
    false,
    'Non-injective preserved match with conflicting concrete RHS attributes must fail gluing',
  )
  assert.ok(
    conflictGluing.identificationViolations.some(v => v.includes('color')),
    'Identification violation must name the conflicting attribute',
  )
  const conflictApply = applyDpoRule(hostSingle, conflictingRhsRule, nonInjConflictMatch)
  assert.equal(conflictApply.applied, false)
}

function verifyLocalChurchRosser(): void {
  // 1. Static same-value RHS write conflict: rSetA vs rSetBAndTag
  const hostStatic = makeTypedGraph(
    [{ id: 'n0', type: 'cell', attrs: { a: 1n, b: 0n, tag: 'init' } }],
    [],
  )
  const rSetA = makeDpoRule({
    name: 'rSetA',
    lhs: makeTypedGraph([{ id: 'x', type: 'cell', attrs: { a: ATTR_WILDCARD } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'cell', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'cell', attrs: { a: 1n } }], []),
  })
  const rSetBAndTag = makeDpoRule({
    name: 'rSetBAndTag',
    lhs: makeTypedGraph([{ id: 'x', type: 'cell', attrs: { a: ATTR_WILDCARD } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'cell', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'cell', attrs: { a: 2n, b: 1n, tag: 'done' } }], []),
  })
  const mN0: DpoMatch = { nodeMap: new Map([['x', 'n0']]), edgeMap: new Map() }
  const staticInd = checkParallelIndependence(hostStatic, rSetA, mN0, rSetBAndTag, mN0)
  assert.equal(
    staticInd.independent,
    false,
    'Static same-value RHS write rSetA must conflict with rSetBAndTag writing attr a',
  )
  assert.ok(staticInd.attributeConflicts.includes('node:n0.a'))
  const staticComp = computeIndependentCompositions(hostStatic, rSetA, mN0, rSetBAndTag, mN0)
  assert.equal(staticComp.order12Applied, true)
  assert.equal(staticComp.order21Applied, true)
  assert.equal(
    staticComp.isomorphic,
    false,
    'rSetBAndTag(rSetA(G)) has a=2n while rSetA(rSetBAndTag(G)) has a=1n',
  )

  // 2. Guard conflict: rSpawn vs rGuard
  const hostGuard = makeTypedGraph(
    [
      { id: 'u1', type: 'item', attrs: { status: 'open' } },
      { id: 'u2', type: 'item', attrs: { status: 'open' } },
    ],
    [],
  )
  const rSpawn = makeDpoRule({
    name: 'rSpawn',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph(
      [
        { id: 'x', type: 'item', attrs: {} },
        { id: 'fresh', type: 'item', attrs: { status: 'new' } },
      ],
      [],
    ),
  })
  const rGuard = makeDpoRule({
    name: 'rGuard',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: { status: 'open' } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: { status: 'sealed' } }], []),
    guard: (_match, host) => host.nodes.size <= 2,
  })
  const mU1: DpoMatch = { nodeMap: new Map([['x', 'u1']]), edgeMap: new Map() }
  const mU2: DpoMatch = { nodeMap: new Map([['x', 'u2']]), edgeMap: new Map() }
  const guardInd = checkParallelIndependence(hostGuard, rSpawn, mU1, rGuard, mU2)
  assert.equal(
    guardInd.independent,
    false,
    'rSpawn changing graph size must conflict with rGuard reading host.nodes.size',
  )
  const guardComp = computeIndependentCompositions(hostGuard, rSpawn, mU1, rGuard, mU2)
  assert.equal(guardComp.order12Applied, false, 'rGuard must fail after rSpawn increases node count')
  assert.equal(guardComp.order21Applied, true, 'rSpawn succeeds after rGuard')

  // 3. attrUpdate hidden read conflict: rCopyXtoY vs rIncX
  const hostCopy = makeTypedGraph(
    [{ id: 'reg', type: 'reg', attrs: { x: 10n, y: 0n } }],
    [],
  )
  const rCopyXtoY = makeDpoRule({
    name: 'rCopyXtoY',
    lhs: makeTypedGraph([{ id: 'r', type: 'reg', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'r', type: 'reg', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'r', type: 'reg', attrs: {} }], []),
    attrUpdate: (host, match) => {
      const hId = match.nodeMap.get('r')!
      const curX = host.nodes.get(hId)?.attrs.x ?? 0n
      return { nodeAttrs: new Map([['r', { y: curX }]]) }
    },
  })
  const rIncX = makeDpoRule({
    name: 'rIncX',
    lhs: makeTypedGraph([{ id: 'r', type: 'reg', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'r', type: 'reg', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'r', type: 'reg', attrs: {} }], []),
    attrUpdate: (host, match) => {
      const hId = match.nodeMap.get('r')!
      const curX = host.nodes.get(hId)?.attrs.x
      const nextX = typeof curX === 'bigint' ? curX + 1n : 1n
      return { nodeAttrs: new Map([['r', { x: nextX }]]) }
    },
  })
  const mReg: DpoMatch = { nodeMap: new Map([['r', 'reg']]), edgeMap: new Map() }
  const hiddenInd = checkParallelIndependence(hostCopy, rCopyXtoY, mReg, rIncX, mReg)
  assert.equal(
    hiddenInd.independent,
    false,
    'Proxy-tracked attrUpdate hidden read of x must conflict with rIncX',
  )
  assert.ok(hiddenInd.attributeConflicts.includes('node:reg.x'))
  const hiddenComp = computeIndependentCompositions(hostCopy, rCopyXtoY, mReg, rIncX, mReg)
  assert.equal(hiddenComp.order12Applied, true)
  assert.equal(hiddenComp.order21Applied, true)
  assert.equal(hiddenComp.isomorphic, false, 'y=10 vs y=11 must be non-isomorphic')

  // 4. Parallel-independent commuting rules sharing a read-only preserved hub
  const hostHub = makeTypedGraph(
    [
      { id: 'hub', type: 'hub', attrs: { mode: 'active' } },
      { id: 'w1', type: 'wing', attrs: { done: 0n } },
      { id: 'w2', type: 'wing', attrs: { done: 0n } },
    ],
    [
      { id: 'e1', type: 'spoke', src: 'hub', dst: 'w1', attrs: {} },
      { id: 'e2', type: 'spoke', src: 'hub', dst: 'w2', attrs: {} },
    ],
  )
  const activateWing = makeDpoRule({
    name: 'activate_wing',
    lhs: makeTypedGraph(
      [
        { id: 'h', type: 'hub', attrs: { mode: 'active' } },
        { id: 'w', type: 'wing', attrs: { done: 0n } },
      ],
      [{ id: 's', type: 'spoke', src: 'h', dst: 'w', attrs: {} }],
    ),
    interfaceGraph: makeTypedGraph(
      [
        { id: 'h', type: 'hub', attrs: {} },
        { id: 'w', type: 'wing', attrs: {} },
      ],
      [{ id: 's', type: 'spoke', src: 'h', dst: 'w', attrs: {} }],
    ),
    rhs: makeTypedGraph(
      [
        { id: 'h', type: 'hub', attrs: { mode: 'active' } },
        { id: 'w', type: 'wing', attrs: { done: 1n } },
      ],
      [{ id: 's', type: 'spoke', src: 'h', dst: 'w', attrs: {} }],
    ),
  })
  const matches = findApplicableDpoMatches(hostHub, activateWing)
  assert.equal(matches.length, 2)
  const comm = computeIndependentCompositions(
    hostHub,
    activateWing,
    matches[0]!,
    activateWing,
    matches[1]!,
  )
  assert.equal(comm.independence.independent, true)
  assert.equal(comm.order12Applied, true)
  assert.equal(comm.order21Applied, true)
  assert.equal(comm.isomorphic, true)

  // 5. Throwing guard and attrUpdate fail closed in checkParallelIndependence
  const hostThrow = makeTypedGraph(
    [
      { id: 't1', type: 'item', attrs: { v: 0n } },
      { id: 't2', type: 'item', attrs: { v: 0n } },
    ],
    [],
  )
  const throwingGuardRule = makeDpoRule({
    name: 'throwing_guard',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: { v: 1n } }], []),
    guard: () => {
      throw new Error('simulated guard failure')
    },
  })
  const harmlessWriteRule = makeDpoRule({
    name: 'harmless_write',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: { v: 2n } }], []),
  })
  const readOnlyRule = makeDpoRule({
    name: 'read_only_noop',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
  })
  const throwingAttrRule = makeDpoRule({
    name: 'throwing_attr_update',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    attrUpdate: () => {
      throw new Error('simulated attrUpdate failure')
    },
  })
  const deferredThrowGuardRule = makeDpoRule({
    name: 'deferred_throw_guard',
    lhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'x', type: 'item', attrs: {} }], []),
    guard: (_m, h) => {
      if (h.nodes.get('t2')?.attrs.v === 2n) {
        throw new Error('deferred guard failure on composed state')
      }
      return true
    },
  })
  const mT1: DpoMatch = { nodeMap: new Map([['x', 't1']]), edgeMap: new Map() }
  const mT2: DpoMatch = { nodeMap: new Map([['x', 't2']]), edgeMap: new Map() }

  const throwVsMut = checkParallelIndependence(
    hostThrow,
    throwingGuardRule,
    mT1,
    harmlessWriteRule,
    mT2,
  )
  assert.equal(throwVsMut.independent, false, 'Throwing guard must fail closed as non-independent')
  assert.ok(throwVsMut.attributeConflicts.includes('opaque_hook_threw'))

  const throwVsReadOnly = checkParallelIndependence(
    hostThrow,
    throwingGuardRule,
    mT1,
    readOnlyRule,
    mT2,
  )
  assert.equal(
    throwVsReadOnly.independent,
    false,
    'Throwing guard must fail closed even against a read-only rule',
  )
  assert.ok(throwVsReadOnly.attributeConflicts.includes('opaque_hook_threw'))

  const throwAttrRes = checkParallelIndependence(
    hostThrow,
    throwingAttrRule,
    mT1,
    readOnlyRule,
    mT2,
  )
  assert.equal(
    throwAttrRes.independent,
    false,
    'Throwing attrUpdate must fail closed as non-independent',
  )
  assert.ok(throwAttrRes.attributeConflicts.includes('opaque_hook_threw'))

  const deferredThrowRes = checkParallelIndependence(
    hostThrow,
    deferredThrowGuardRule,
    mT1,
    harmlessWriteRule,
    mT2,
  )
  assert.equal(
    deferredThrowRes.independent,
    false,
    'Guard throwing on intermediate composed graph must fail closed without crashing',
  )
}

function verifySleepSetPlannerAndIncarnations(): {
  readonly symTransitions: bigint
  readonly rawTransitions: bigint
  readonly pruned: bigint
} {
  // 1. k=4 distinct independent jobs: Godefroid sleep-set prunes duplicate interleavings
  const fourJobs = makeTypedGraph(
    [
      { id: 'j0', type: 'job', attrs: { slot: 0n, done: 0n } },
      { id: 'j1', type: 'job', attrs: { slot: 1n, done: 0n } },
      { id: 'j2', type: 'job', attrs: { slot: 2n, done: 0n } },
      { id: 'j3', type: 'job', attrs: { slot: 3n, done: 0n } },
    ],
    [],
  )
  const finishJob = makeDpoRule({
    name: 'finish_job',
    lhs: makeTypedGraph([{ id: 'j', type: 'job', attrs: { done: 0n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'j', type: 'job', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'j', type: 'job', attrs: { done: 1n } }], []),
    cost: c(1n),
  })
  const allJobsDone = (g: TypedGraph): boolean => {
    for (const n of g.nodes.values()) {
      if (n.type === 'job' && n.attrs.done !== 1n) {
        return false
      }
    }
    return true
  }
  const symRes = planDpoPartialOrder({
    initialGraph: fourJobs,
    rules: [finishJob],
    isGoal: allJobsDone,
    maxExpansions: 64n,
    enableSymmetryReduction: true,
  })
  const rawRes = planDpoPartialOrder({
    initialGraph: fourJobs,
    rules: [finishJob],
    isGoal: allJobsDone,
    maxExpansions: 256n,
    enableSymmetryReduction: false,
  })
  assert.equal(symRes.solved, true)
  assert.equal(rawRes.solved, true)
  assert.equal(costEq(symRes.totalWork, c(4n)), true)
  assert.equal(costEq(symRes.criticalPathDepth, c(1n)), true, '4 independent jobs have depth 1')
  assert.ok(symRes.prunedBySymmetry > 0n, 'Godefroid sleep-set must prune independent permutations')
  assert.ok(
    symRes.transitionsApplied < rawRes.transitionsApplied,
    `Sleep-set transitions (${symRes.transitionsApplied}) must strictly beat unreduced (${rawRes.transitionsApplied})`,
  )

  // 2. protectedNodes pinned in iso closed-set: distinguish symmetric neighbors of pinned vs unpinned node
  const pinnedHost = makeTypedGraph(
    [
      { id: 'anchor_a', type: 'anchor', attrs: {} },
      { id: 'anchor_b', type: 'anchor', attrs: {} },
      { id: 'slot_a', type: 'slot', attrs: { mark: 0n } },
      { id: 'slot_b', type: 'slot', attrs: { mark: 0n } },
    ],
    [
      { id: 'ea', type: 'holds', src: 'anchor_a', dst: 'slot_a', attrs: {} },
      { id: 'eb', type: 'holds', src: 'anchor_b', dst: 'slot_b', attrs: {} },
    ],
  )
  const markSlot = makeDpoRule({
    name: 'mark_slot',
    lhs: makeTypedGraph([{ id: 's', type: 'slot', attrs: { mark: 0n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 's', type: 'slot', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 's', type: 'slot', attrs: { mark: 1n } }], []),
  })
  const mutateAnchorForbidden = makeDpoRule({
    name: 'corrupt_anchor',
    lhs: makeTypedGraph([{ id: 'a', type: 'anchor', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 'a', type: 'anchor', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'a', type: 'anchor', attrs: { tainted: 1n } }], []),
  })
  const pinnedRes = planDpoPartialOrder({
    initialGraph: pinnedHost,
    rules: [mutateAnchorForbidden, markSlot],
    isGoal: g => g.nodes.get('slot_b')?.attrs.mark === 1n && g.nodes.get('slot_a')?.attrs.mark === 0n,
    maxExpansions: 32n,
    enableSymmetryReduction: true,
    protectedNodes: new Set(['anchor_a', 'anchor_b']),
  })
  assert.equal(
    pinnedRes.solved,
    true,
    'Pinning protectedNodes in iso closed-set must keep slot_a-marked and slot_b-marked distinct',
  )
  assert.equal(
    pinnedRes.finalGraph!.nodes.get('anchor_a')?.attrs.tainted,
    undefined,
    'Protected anchor_a must not be mutated',
  )
  assert.equal(
    pinnedRes.finalGraph!.nodes.get('anchor_b')?.attrs.tainted,
    undefined,
    'Protected anchor_b must not be mutated',
  )

  // 3. Iso-transported sleepKeys with fresh node spawns across symmetric branches
  const spawnHost = makeTypedGraph(
    [
      { id: 'p1', type: 'pad', attrs: { count: 0n } },
      { id: 'p2', type: 'pad', attrs: { count: 0n } },
    ],
    [],
  )
  const spawnLeaf = makeDpoRule({
    name: 'spawn_leaf',
    lhs: makeTypedGraph([{ id: 'p', type: 'pad', attrs: { count: 0n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'p', type: 'pad', attrs: {} }], []),
    rhs: makeTypedGraph(
      [
        { id: 'p', type: 'pad', attrs: { count: 1n } },
        { id: 'leaf', type: 'leaf', attrs: { cooked: 0n } },
      ],
      [{ id: 'stem', type: 'stem', src: 'p', dst: 'leaf', attrs: {} }],
    ),
  })
  const cookLeaf = makeDpoRule({
    name: 'cook_leaf',
    lhs: makeTypedGraph([{ id: 'l', type: 'leaf', attrs: { cooked: 0n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'l', type: 'leaf', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'l', type: 'leaf', attrs: { cooked: 1n } }], []),
  })
  const spawnPlanRes = planDpoPartialOrder({
    initialGraph: spawnHost,
    rules: [spawnLeaf, cookLeaf],
    isGoal: g => {
      let cookedLeaves = 0
      for (const n of g.nodes.values()) {
        if (n.type === 'leaf' && n.attrs.cooked === 1n) {
          cookedLeaves += 1
        }
      }
      return cookedLeaves === 2
    },
    maxExpansions: 64n,
    enableSymmetryReduction: true,
  })
  assert.equal(spawnPlanRes.solved, true, 'Iso-transported sleepKeys must reach 2 cooked leaves')
  assert.equal(costEq(spawnPlanRes.totalWork, c(4n)), true)
  assert.equal(costEq(spawnPlanRes.criticalPathDepth, c(2n)), true)

  // 4. Fresh-ID reuse incarnation safety across wave_parallel, lexicographic_min, lexicographic_max
  const incHost = makeTypedGraph(
    [
      { id: 'lane1', type: 'lane', attrs: { stage: 0n } },
      { id: 'lane2', type: 'lane', attrs: { stage: 0n } },
    ],
    [],
  )
  const allocTmp = makeDpoRule({
    name: 'alloc_tmp',
    lhs: makeTypedGraph([{ id: 'ln', type: 'lane', attrs: { stage: 0n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'ln', type: 'lane', attrs: {} }], []),
    rhs: makeTypedGraph(
      [
        { id: 'ln', type: 'lane', attrs: { stage: 1n } },
        { id: 'tmp', type: 'tmp', attrs: { val: 0n } },
      ],
      [{ id: 'owns', type: 'owns', src: 'ln', dst: 'tmp', attrs: {} }],
    ),
  })
  const tagTmp = makeDpoRule({
    name: 'tag_tmp',
    lhs: makeTypedGraph(
      [
        { id: 'ln', type: 'lane', attrs: { stage: 1n } },
        { id: 'tmp', type: 'tmp', attrs: { val: 0n } },
      ],
      [{ id: 'owns', type: 'owns', src: 'ln', dst: 'tmp', attrs: {} }],
    ),
    interfaceGraph: makeTypedGraph(
      [
        { id: 'ln', type: 'lane', attrs: {} },
        { id: 'tmp', type: 'tmp', attrs: {} },
      ],
      [{ id: 'owns', type: 'owns', src: 'ln', dst: 'tmp', attrs: {} }],
    ),
    rhs: makeTypedGraph(
      [
        { id: 'ln', type: 'lane', attrs: { stage: 2n } },
        { id: 'tmp', type: 'tmp', attrs: { val: 7n } },
      ],
      [{ id: 'owns', type: 'owns', src: 'ln', dst: 'tmp', attrs: {} }],
    ),
  })
  const freeTmp = makeDpoRule({
    name: 'free_tmp',
    lhs: makeTypedGraph(
      [
        { id: 'ln', type: 'lane', attrs: { stage: 2n } },
        { id: 'tmp', type: 'tmp', attrs: { val: 7n } },
      ],
      [{ id: 'owns', type: 'owns', src: 'ln', dst: 'tmp', attrs: {} }],
    ),
    interfaceGraph: makeTypedGraph([{ id: 'ln', type: 'lane', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'ln', type: 'lane', attrs: { stage: 3n } }], []),
  })

  // Build trace where lane1 allocates tmp#0, tags it, deletes tmp#0; THEN lane2 allocates (REUSES tmp#0!), tags it, deletes it.
  const trace: DpoTraceEntry[] = []
  let curG = incHost
  const runRuleOn = (rule: DpoRule, laneId: string): void => {
    const ms = findDpoMatches(curG, rule).filter(m => m.nodeMap.get('ln') === laneId)
    assert.ok(ms.length >= 1, `Expected match for ${rule.name} on ${laneId}`)
    const chosen = ms[0]!
    const res = applyDpoRule(curG, rule, chosen)
    assert.equal(res.applied, true)
    if (res.applied) {
      trace.push({ rule, match: chosen })
      curG = res.result
    }
  }
  runRuleOn(allocTmp, 'lane1')
  runRuleOn(tagTmp, 'lane1')
  runRuleOn(freeTmp, 'lane1')
  runRuleOn(allocTmp, 'lane2') // Reuses host ID 'tmp#0'!
  runRuleOn(tagTmp, 'lane2')
  runRuleOn(freeTmp, 'lane2')

  const derived = derivePartialOrderFromTrace(incHost, trace)
  const wd = computeWorkAndDepth(derived.plan)
  assert.equal(costEq(wd.totalWork, c(6n)), true)
  assert.equal(
    costEq(wd.criticalPathDepth, c(3n)),
    true,
    'Incarnation-safe partial order must parallelize lane1 and lane2 despite reused tmp#0 ID',
  )
  const waves = computeParallelWaves(derived.plan)
  assert.equal(waves.length, 3)

  const execWave = executePartialOrderPlan(incHost, derived.plan, 'wave_parallel')
  const execMin = executePartialOrderPlan(incHost, derived.plan, 'lexicographic_min')
  const execMax = executePartialOrderPlan(incHost, derived.plan, 'lexicographic_max')

  assert.equal(areGraphsIsomorphic(execWave.finalGraph, execMin.finalGraph), true)
  assert.equal(areGraphsIsomorphic(execWave.finalGraph, execMax.finalGraph), true)
  assert.equal(areGraphsIsomorphic(execMin.finalGraph, derived.finalGraph), true)

  // 5. Distinct labeled states with enableSymmetryReduction: false, direct goal check,
  //    and mutable pinnedNodes / pinnedEdges with enableSymmetryReduction: true
  const twoSlotsHost = makeTypedGraph(
    [
      { id: 'slot_a', type: 'slot', attrs: { mark: 0n } },
      { id: 'slot_b', type: 'slot', attrs: { mark: 0n } },
    ],
    [],
  )
  const markSlotGoal = (g: TypedGraph): boolean =>
    g.nodes.get('slot_a')?.attrs.mark === 0n && g.nodes.get('slot_b')?.attrs.mark === 1n

  const noSymSlotRes = planDpoPartialOrder({
    initialGraph: twoSlotsHost,
    rules: [markSlot],
    isGoal: markSlotGoal,
    maxExpansions: 32n,
    enableSymmetryReduction: false,
  })
  assert.equal(
    noSymSlotRes.solved,
    true,
    'enableSymmetryReduction: false must keep {slot_a(1),slot_b(0)} and {slot_a(0),slot_b(1)} distinct',
  )
  assert.equal(noSymSlotRes.finalGraph!.nodes.get('slot_a')?.attrs.mark, 0n)
  assert.equal(noSymSlotRes.finalGraph!.nodes.get('slot_b')?.attrs.mark, 1n)

  const pinnedMutableRes = planDpoPartialOrder({
    initialGraph: twoSlotsHost,
    rules: [markSlot],
    isGoal: markSlotGoal,
    maxExpansions: 32n,
    enableSymmetryReduction: true,
    pinnedNodes: new Set(['slot_b']),
  })
  assert.equal(
    pinnedMutableRes.solved,
    true,
    'enableSymmetryReduction: true with pinnedNodes must allow mutating slot_b while keeping IDs distinct',
  )
  assert.equal(pinnedMutableRes.finalGraph!.nodes.get('slot_a')?.attrs.mark, 0n)
  assert.equal(pinnedMutableRes.finalGraph!.nodes.get('slot_b')?.attrs.mark, 1n)

  const directGoalSymRes = planDpoPartialOrder({
    initialGraph: twoSlotsHost,
    rules: [markSlot],
    isGoal: markSlotGoal,
    maxExpansions: 32n,
    enableSymmetryReduction: true,
  })
  assert.equal(
    directGoalSymRes.solved,
    true,
    'Direct goal reached on a symmetric child state must not be dropped before isGoal check',
  )
  assert.equal(directGoalSymRes.finalGraph!.nodes.get('slot_a')?.attrs.mark, 0n)
  assert.equal(directGoalSymRes.finalGraph!.nodes.get('slot_b')?.attrs.mark, 1n)

  // Multi-step symmetry test proving intermediate labeled states stay separated (not only 1-step goal)
  const markSlot1to2 = makeDpoRule({
    name: 'mark_slot_1_to_2',
    lhs: makeTypedGraph([{ id: 's', type: 'slot', attrs: { mark: 1n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 's', type: 'slot', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 's', type: 'slot', attrs: { mark: 2n } }], []),
  })
  const twoStepSlotGoal = (g: TypedGraph): boolean =>
    g.nodes.get('slot_a')?.attrs.mark === 0n && g.nodes.get('slot_b')?.attrs.mark === 2n

  const twoStepNoSym = planDpoPartialOrder({
    initialGraph: twoSlotsHost,
    rules: [markSlot, markSlot1to2],
    isGoal: twoStepSlotGoal,
    maxExpansions: 32n,
    enableSymmetryReduction: false,
  })
  assert.equal(
    twoStepNoSym.solved,
    true,
    'Multi-step exact labeled dedup must preserve distinct intermediate states when symmetry reduction is off',
  )
  assert.equal(twoStepNoSym.finalGraph!.nodes.get('slot_b')?.attrs.mark, 2n)

  const twoStepPinned = planDpoPartialOrder({
    initialGraph: twoSlotsHost,
    rules: [markSlot, markSlot1to2],
    isGoal: twoStepSlotGoal,
    maxExpansions: 32n,
    enableSymmetryReduction: true,
    pinnedNodes: new Set(['slot_b']),
  })
  assert.equal(
    twoStepPinned.solved,
    true,
    'Multi-step pinnedNodes must preserve distinct intermediate states for mutable slot_b under symmetry reduction',
  )
  assert.equal(twoStepPinned.finalGraph!.nodes.get('slot_b')?.attrs.mark, 2n)

  // Mutable pinnedEdges separation under symmetry reduction
  const twoEdgesHost = makeTypedGraph(
    [
      { id: 'u', type: 'node', attrs: {} },
      { id: 'v', type: 'node', attrs: {} },
    ],
    [
      { id: 'e_a', type: 'wire', src: 'u', dst: 'v', attrs: { stage: 0n } },
      { id: 'e_b', type: 'wire', src: 'u', dst: 'v', attrs: { stage: 0n } },
    ],
  )
  const edgeStep01 = makeDpoRule({
    name: 'edge_0_to_1',
    lhs: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'w', type: 'wire', src: 'a', dst: 'b', attrs: { stage: 0n } }],
    ),
    interfaceGraph: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'w', type: 'wire', src: 'a', dst: 'b', attrs: {} }],
    ),
    rhs: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'w', type: 'wire', src: 'a', dst: 'b', attrs: { stage: 1n } }],
    ),
  })
  const edgeStep12 = makeDpoRule({
    name: 'edge_1_to_2',
    lhs: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'w', type: 'wire', src: 'a', dst: 'b', attrs: { stage: 1n } }],
    ),
    interfaceGraph: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'w', type: 'wire', src: 'a', dst: 'b', attrs: {} }],
    ),
    rhs: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'w', type: 'wire', src: 'a', dst: 'b', attrs: { stage: 2n } }],
    ),
  })
  const pinnedEdgeRes = planDpoPartialOrder({
    initialGraph: twoEdgesHost,
    rules: [edgeStep01, edgeStep12],
    isGoal: g =>
      g.edges.get('e_a')?.attrs.stage === 0n && g.edges.get('e_b')?.attrs.stage === 2n,
    maxExpansions: 32n,
    enableSymmetryReduction: true,
    pinnedEdges: new Set(['e_b']),
  })
  assert.equal(
    pinnedEdgeRes.solved,
    true,
    'pinnedEdges must allow mutating e_b across multiple steps while keeping e_a and e_b distinct',
  )
  assert.equal(pinnedEdgeRes.finalGraph!.edges.get('e_b')?.attrs.stage, 2n)

  // 6. Delete -> queriedMissing anti-dependency in derivePartialOrderFromTrace (nodes and edges)
  const delMissingNodeHost = makeTypedGraph(
    [
      { id: 'old', type: 'tmp', attrs: {} },
      { id: 'target', type: 'box', attrs: { val: 0n } },
    ],
    [],
  )
  const deleteOldNodeRule = makeDpoRule({
    name: 'delete_old_node',
    lhs: makeTypedGraph([{ id: 'o', type: 'tmp', attrs: {} }], []),
    interfaceGraph: emptyTypedGraph(),
    rhs: emptyTypedGraph(),
  })
  const setValIfOldMissingRule = makeDpoRule({
    name: 'set_val_if_old_missing',
    lhs: makeTypedGraph([{ id: 't', type: 'box', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 't', type: 'box', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 't', type: 'box', attrs: {} }], []),
    attrUpdate: host => ({
      nodeAttrs: new Map([['t', { val: !host.nodes.has('old') ? 1n : 0n }]]),
    }),
  })
  const delMissingTrace: readonly DpoTraceEntry[] = [
    { rule: deleteOldNodeRule, match: { nodeMap: new Map([['o', 'old']]), edgeMap: new Map() } },
    {
      rule: setValIfOldMissingRule,
      match: { nodeMap: new Map([['t', 'target']]), edgeMap: new Map() },
    },
  ]
  const delMissingDerived = derivePartialOrderFromTrace(delMissingNodeHost, delMissingTrace)
  assert.equal(
    delMissingDerived.plan.causalEdges.some(e => e.from === 0 && e.to === 1),
    true,
    'Delete -> queriedMissing node anti-dependency must emit causal edge 0 -> 1',
  )
  assert.equal(computeParallelWaves(delMissingDerived.plan).length, 2)

  const dmWave = executePartialOrderPlan(
    delMissingNodeHost,
    delMissingDerived.plan,
    'wave_parallel',
  )
  const dmMin = executePartialOrderPlan(
    delMissingNodeHost,
    delMissingDerived.plan,
    'lexicographic_min',
  )
  const dmMax = executePartialOrderPlan(
    delMissingNodeHost,
    delMissingDerived.plan,
    'lexicographic_max',
  )
  assert.equal(dmWave.finalGraph.nodes.get('target')?.attrs.val, 1n)
  assert.equal(dmMin.finalGraph.nodes.get('target')?.attrs.val, 1n)
  assert.equal(dmMax.finalGraph.nodes.get('target')?.attrs.val, 1n)
  assert.equal(areGraphsIsomorphic(dmWave.finalGraph, dmMin.finalGraph), true)
  assert.equal(areGraphsIsomorphic(dmWave.finalGraph, dmMax.finalGraph), true)
  assert.equal(areGraphsIsomorphic(dmWave.finalGraph, delMissingDerived.finalGraph), true)

  // Symmetric Delete -> queriedMissing edge anti-dependency
  const delMissingEdgeHost = makeTypedGraph(
    [
      { id: 'n1', type: 'node', attrs: {} },
      { id: 'n2', type: 'node', attrs: {} },
      { id: 'target', type: 'box', attrs: { val: 0n } },
    ],
    [{ id: 'e_old', type: 'arc', src: 'n1', dst: 'n2', attrs: {} }],
  )
  const deleteOldEdgeRule = makeDpoRule({
    name: 'delete_old_edge',
    lhs: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [{ id: 'e', type: 'arc', src: 'a', dst: 'b', attrs: {} }],
    ),
    interfaceGraph: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [],
    ),
    rhs: makeTypedGraph(
      [
        { id: 'a', type: 'node', attrs: {} },
        { id: 'b', type: 'node', attrs: {} },
      ],
      [],
    ),
  })
  const setValIfEdgeMissingRule = makeDpoRule({
    name: 'set_val_if_edge_missing',
    lhs: makeTypedGraph([{ id: 't', type: 'box', attrs: {} }], []),
    interfaceGraph: makeTypedGraph([{ id: 't', type: 'box', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 't', type: 'box', attrs: {} }], []),
    attrUpdate: host => ({
      nodeAttrs: new Map([['t', { val: !host.edges.has('e_old') ? 1n : 0n }]]),
    }),
  })
  const delEdgeTrace: readonly DpoTraceEntry[] = [
    {
      rule: deleteOldEdgeRule,
      match: {
        nodeMap: new Map([
          ['a', 'n1'],
          ['b', 'n2'],
        ]),
        edgeMap: new Map([['e', 'e_old']]),
      },
    },
    {
      rule: setValIfEdgeMissingRule,
      match: { nodeMap: new Map([['t', 'target']]), edgeMap: new Map() },
    },
  ]
  const delEdgeDerived = derivePartialOrderFromTrace(delMissingEdgeHost, delEdgeTrace)
  assert.equal(
    delEdgeDerived.plan.causalEdges.some(e => e.from === 0 && e.to === 1),
    true,
    'Delete -> queriedMissing edge anti-dependency must emit causal edge 0 -> 1',
  )
  const dmeWave = executePartialOrderPlan(delMissingEdgeHost, delEdgeDerived.plan, 'wave_parallel')
  const dmeMin = executePartialOrderPlan(
    delMissingEdgeHost,
    delEdgeDerived.plan,
    'lexicographic_min',
  )
  const dmeMax = executePartialOrderPlan(
    delMissingEdgeHost,
    delEdgeDerived.plan,
    'lexicographic_max',
  )
  assert.equal(dmeWave.finalGraph.nodes.get('target')?.attrs.val, 1n)
  assert.equal(dmeMin.finalGraph.nodes.get('target')?.attrs.val, 1n)
  assert.equal(dmeMax.finalGraph.nodes.get('target')?.attrs.val, 1n)
  assert.equal(areGraphsIsomorphic(dmeWave.finalGraph, dmeMin.finalGraph), true)
  assert.equal(areGraphsIsomorphic(dmeWave.finalGraph, dmeMax.finalGraph), true)

  return {
    symTransitions: symRes.transitionsApplied,
    rawTransitions: rawRes.transitionsApplied,
    pruned: symRes.prunedBySymmetry,
  }
}

function verifyCospansAndDecomposition(): {
  readonly discoveredSepSize: bigint
} {
  // 1. Cospan associativity: (c1 ; c2) ; c3 ~= c1 ; (c2 ; c3)
  const b0 = makeTypedGraph([{ id: 'p0', type: 'port', attrs: {} }], [])
  const b1 = makeTypedGraph([{ id: 'p1', type: 'port', attrs: {} }], [])
  const b2 = makeTypedGraph([{ id: 'p2', type: 'port', attrs: {} }], [])
  const b3 = makeTypedGraph([{ id: 'p3', type: 'port', attrs: {} }], [])

  const c1: GraphCospan = {
    name: 'c1',
    leftBoundary: b0,
    apex: makeTypedGraph(
      [
        { id: 'a0', type: 'port', attrs: {} },
        { id: 'm1', type: 'core', attrs: { tag: 'first' } },
        { id: 'a1', type: 'port', attrs: {} },
      ],
      [
        { id: 'e01', type: 'wire', src: 'a0', dst: 'm1', attrs: {} },
        { id: 'e12', type: 'wire', src: 'm1', dst: 'a1', attrs: {} },
      ],
    ),
    rightBoundary: b1,
    leftMap: new Map([['p0', 'a0']]),
    rightMap: new Map([['p1', 'a1']]),
  }
  const c2: GraphCospan = {
    name: 'c2',
    leftBoundary: b1,
    apex: makeTypedGraph(
      [
        { id: 'b1_n', type: 'port', attrs: {} },
        { id: 'm2', type: 'core', attrs: { tag: 'second' } },
        { id: 'b2_n', type: 'port', attrs: {} },
      ],
      [
        { id: 'f01', type: 'wire', src: 'b1_n', dst: 'm2', attrs: {} },
        { id: 'f12', type: 'wire', src: 'm2', dst: 'b2_n', attrs: {} },
      ],
    ),
    rightBoundary: b2,
    leftMap: new Map([['p1', 'b1_n']]),
    rightMap: new Map([['p2', 'b2_n']]),
  }
  const c3: GraphCospan = {
    name: 'c3',
    leftBoundary: b2,
    apex: makeTypedGraph(
      [
        { id: 'c2_n', type: 'port', attrs: {} },
        { id: 'm3', type: 'core', attrs: { tag: 'third' } },
        { id: 'c3_n', type: 'port', attrs: {} },
      ],
      [
        { id: 'g01', type: 'wire', src: 'c2_n', dst: 'm3', attrs: {} },
        { id: 'g12', type: 'wire', src: 'm3', dst: 'c3_n', attrs: {} },
      ],
    ),
    rightBoundary: b3,
    leftMap: new Map([['p2', 'c2_n']]),
    rightMap: new Map([['p3', 'c3_n']]),
  }
  assert.equal(validateCospan(c1).valid, true)
  assert.equal(validateCospan(c2).valid, true)
  assert.equal(validateCospan(c3).valid, true)

  const assocL = composeCospans(composeCospans(c1, c2), c3)
  const assocR = composeCospans(c1, composeCospans(c2, c3))
  assert.equal(
    areCospansIsomorphic(assocL, assocR),
    true,
    'Cospan pushout composition must be associative up to commuting isomorphism',
  )

  // 2. Renamed symmetric boundary isomorphism backtracking (csA vs csB)
  const symLeftA = makeTypedGraph(
    [
      { id: 'ba1', type: 'port', attrs: {} },
      { id: 'ba2', type: 'port', attrs: {} },
    ],
    [],
  )
  const symLeftB = makeTypedGraph(
    [
      { id: 'qb1', type: 'port', attrs: {} },
      { id: 'qb2', type: 'port', attrs: {} },
    ],
    [],
  )
  const csA: GraphCospan = {
    name: 'csA',
    leftBoundary: symLeftA,
    apex: makeTypedGraph(
      [
        { id: 'x1', type: 'port', attrs: {} },
        { id: 'x2', type: 'port', attrs: {} },
        { id: 'flag', type: 'flag', attrs: { v: 1n } },
      ],
      [{ id: 'ea', type: 'tag', src: 'x1', dst: 'flag', attrs: {} }],
    ),
    rightBoundary: emptyTypedGraph(),
    leftMap: new Map([
      ['ba1', 'x1'],
      ['ba2', 'x2'],
    ]),
    rightMap: new Map(),
  }
  // In csB, qb2 (NOT qb1!) carries the flag edge, so lex-first boundary map ba1->qb1 fails and must backtrack to ba1->qb2
  const csB: GraphCospan = {
    name: 'csB',
    leftBoundary: symLeftB,
    apex: makeTypedGraph(
      [
        { id: 'y1', type: 'port', attrs: {} },
        { id: 'y2', type: 'port', attrs: {} },
        { id: 'flagB', type: 'flag', attrs: { v: 1n } },
      ],
      [{ id: 'eb', type: 'tag', src: 'y2', dst: 'flagB', attrs: {} }],
    ),
    rightBoundary: emptyTypedGraph(),
    leftMap: new Map([
      ['qb1', 'y1'],
      ['qb2', 'y2'],
    ]),
    rightMap: new Map(),
  }
  const csWrong: GraphCospan = {
    name: 'csWrong',
    leftBoundary: symLeftB,
    apex: makeTypedGraph(
      [
        { id: 'y1', type: 'port', attrs: {} },
        { id: 'y2', type: 'port', attrs: {} },
        { id: 'flagW', type: 'flag', attrs: { v: 2n } },
      ],
      [{ id: 'ew', type: 'tag', src: 'y2', dst: 'flagW', attrs: {} }],
    ),
    rightBoundary: emptyTypedGraph(),
    leftMap: new Map([
      ['qb1', 'y1'],
      ['qb2', 'y2'],
    ]),
    rightMap: new Map(),
  }
  assert.equal(
    areCospansIsomorphic(csA, csB),
    true,
    'Renamed symmetric boundary isomorphism must backtrack to find commuting map ba1->qb2, ba2->qb1',
  )
  assert.equal(areCospansIsomorphic(csA, csWrong), false)

  // 3. Outer + inner boundary protection & shared totalMaxExpansions budget
  const outerLeft = makeTypedGraph([{ id: 'ol', type: 'gate', attrs: { intact: 1n } }], [])
  const innerSep = makeTypedGraph([{ id: 'sep', type: 'gate', attrs: { intact: 1n } }], [])
  const outerRight = makeTypedGraph([{ id: 'or', type: 'gate', attrs: { intact: 1n } }], [])

  const leftHalfCospan: GraphCospan = {
    name: 'left_wing',
    leftBoundary: outerLeft,
    apex: makeTypedGraph(
      [
        { id: 'ol_a', type: 'gate', attrs: { intact: 1n } },
        { id: 'wL1', type: 'work', attrs: { done: 0n } },
        { id: 'wL2', type: 'work', attrs: { done: 0n } },
        { id: 'sep_l', type: 'gate', attrs: { intact: 1n } },
      ],
      [
        { id: 'el1', type: 'wire', src: 'ol_a', dst: 'wL1', attrs: {} },
        { id: 'el2', type: 'wire', src: 'wL1', dst: 'wL2', attrs: {} },
        { id: 'el3', type: 'wire', src: 'wL2', dst: 'sep_l', attrs: {} },
      ],
    ),
    rightBoundary: innerSep,
    leftMap: new Map([['ol', 'ol_a']]),
    rightMap: new Map([['sep', 'sep_l']]),
  }
  const rightHalfCospan: GraphCospan = {
    name: 'right_wing',
    leftBoundary: innerSep,
    apex: makeTypedGraph(
      [
        { id: 'sep_r', type: 'gate', attrs: { intact: 1n } },
        { id: 'wR1', type: 'work', attrs: { done: 0n } },
        { id: 'wR2', type: 'work', attrs: { done: 0n } },
        { id: 'or_a', type: 'gate', attrs: { intact: 1n } },
      ],
      [
        { id: 'er1', type: 'wire', src: 'sep_r', dst: 'wR1', attrs: {} },
        { id: 'er2', type: 'wire', src: 'wR1', dst: 'wR2', attrs: {} },
        { id: 'er3', type: 'wire', src: 'wR2', dst: 'or_a', attrs: {} },
      ],
    ),
    rightBoundary: outerRight,
    leftMap: new Map([['sep', 'sep_r']]),
    rightMap: new Map([['or', 'or_a']]),
  }

  const completeWork = makeDpoRule({
    name: 'complete_work',
    lhs: makeTypedGraph([{ id: 'w', type: 'work', attrs: { done: 0n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'w', type: 'work', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'w', type: 'work', attrs: { done: 1n } }], []),
    cost: c(1n),
  })
  const sabotageGate = makeDpoRule({
    name: 'sabotage_gate',
    lhs: makeTypedGraph([{ id: 'g', type: 'gate', attrs: { intact: 1n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'g', type: 'gate', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'g', type: 'gate', attrs: { intact: 0n } }], []),
    cost: c(1n),
  })

  const allWorkDone = (g: TypedGraph): boolean => {
    for (const n of g.nodes.values()) {
      if (n.type === 'work' && n.attrs.done !== 1n) {
        return false
      }
    }
    return true
  }

  const decompSolved = solveDecomposedCospanProblem(
    {
      cospan: leftHalfCospan,
      rules: [sabotageGate, completeWork],
      isGoal: allWorkDone,
      maxExpansions: 64n,
    },
    {
      cospan: rightHalfCospan,
      rules: [sabotageGate, completeWork],
      isGoal: allWorkDone,
      maxExpansions: 64n,
    },
    { totalMaxExpansions: 40n },
  )
  assert.equal(decompSolved.solved, true)
  assert.equal(decompSolved.executionMatchesGluedFinal, true)
  assert.ok(decompSolved.totalExpansions <= 40n)
  assert.equal(
    decompSolved.leftResult.expansions + decompSolved.rightResult.expansions,
    decompSolved.totalExpansions,
  )
  assert.equal(costEq(decompSolved.combinedWork, c(4n)), true)
  assert.equal(costEq(decompSolved.combinedDepth, c(1n)), true)
  // Confirm every outer & inner gate stayed intact (never sabotaged)
  for (const n of decompSolved.gluedFinalCospan!.apex.nodes.values()) {
    if (n.type === 'gate') {
      assert.equal(n.attrs.intact, 1n, `Boundary gate '${n.id}' must stay protected`)
    }
  }

  // Strict shared budget cap: when totalMaxExpansions = 3n, left+right MUST NOT exceed 3n
  const tightCap = 3n
  const tightDecomp = solveDecomposedCospanProblem(
    {
      cospan: leftHalfCospan,
      rules: [completeWork],
      isGoal: allWorkDone,
      maxExpansions: 64n,
    },
    {
      cospan: rightHalfCospan,
      rules: [completeWork],
      isGoal: allWorkDone,
      maxExpansions: 64n,
    },
    { totalMaxExpansions: tightCap },
  )
  assert.equal(tightDecomp.solved, false, 'Tight shared totalMaxExpansions must fail closed')
  assert.ok(
    tightDecomp.totalExpansions <= tightCap,
    `Shared budget violated: ${tightDecomp.totalExpansions} > ${tightCap}`,
  )
  assert.equal(
    tightDecomp.leftResult.expansions + tightDecomp.rightResult.expansions,
    tightDecomp.totalExpansions,
  )

  // 4. Automatic minimum-vertex-separator discovery via discoverGraphCospanSeparator
  const hourglass = makeTypedGraph(
    [
      { id: 'L1', type: 'work', attrs: { done: 0n } },
      { id: 'L2', type: 'work', attrs: { done: 0n } },
      { id: 'L3', type: 'hub', attrs: {} },
      { id: 'bridge', type: 'bridge', attrs: {} },
      { id: 'R3', type: 'hub', attrs: {} },
      { id: 'R1', type: 'work', attrs: { done: 0n } },
      { id: 'R2', type: 'work', attrs: { done: 0n } },
    ],
    [
      { id: 'eL1', type: 'wire', src: 'L1', dst: 'L2', attrs: {} },
      { id: 'eL2', type: 'wire', src: 'L2', dst: 'L3', attrs: {} },
      { id: 'eL3', type: 'wire', src: 'L3', dst: 'L1', attrs: {} },
      { id: 'eLB', type: 'wire', src: 'L3', dst: 'bridge', attrs: {} },
      { id: 'eBR', type: 'wire', src: 'bridge', dst: 'R3', attrs: {} },
      { id: 'eR1', type: 'wire', src: 'R1', dst: 'R2', attrs: {} },
      { id: 'eR2', type: 'wire', src: 'R2', dst: 'R3', attrs: {} },
      { id: 'eR3', type: 'wire', src: 'R3', dst: 'R1', attrs: {} },
    ],
  )
  const split = discoverGraphCospanSeparator(hourglass, ['L1', 'L2', 'R1', 'R2'])
  assert.equal(split.found, true)
  assert.equal(split.compositionVerified, true)
  assert.equal(split.separatorSize, 1n)
  assert.deepEqual(split.separatorNodeIds, ['bridge'])
  assert.notEqual(split.leftCospan, null)
  assert.notEqual(split.rightCospan, null)
  assert.equal(
    areGraphsIsomorphic(composeCospans(split.leftCospan!, split.rightCospan!).apex, hourglass),
    true,
  )

  const autoDecomp = solveDecomposedCospanProblem(
    {
      cospan: split.leftCospan!,
      rules: [completeWork],
      isGoal: allWorkDone,
      maxExpansions: 64n,
    },
    {
      cospan: split.rightCospan!,
      rules: [completeWork],
      isGoal: allWorkDone,
      maxExpansions: 64n,
    },
    { totalMaxExpansions: 64n },
  )
  assert.equal(autoDecomp.solved, true)
  assert.equal(autoDecomp.executionMatchesGluedFinal, true)
  assert.equal(costEq(autoDecomp.combinedWork, c(4n)), true)
  assert.equal(costEq(autoDecomp.combinedDepth, c(1n)), true)

  return { discoveredSepSize: split.separatorSize }
}

function runNegativeControlMutants(): number {
  let killed = 0

  // Mutant 1: Broken Lawvere residuation on Tropical quantale MUST fail verifyQuantaleLaws
  const brokenTropical: DiscreteQuantale<DiscreteCost> = {
    ...TROPICAL_COST_QUANTALE,
    residuatedLeft: (target, _step) => target,
  }
  const brokenQRep = verifyQuantaleLaws(brokenTropical, [INF_COST, ZERO_COST, c(1n), c(2n)])
  assert.equal(brokenQRep.passed, false, 'Mutant 1: broken residuation must fail law audit')
  assert.ok(brokenQRep.failures.some(f => f.includes('Lawvere residuation')))
  killed += 1

  // Mutant 2: Gluing violation (dangling edge) MUST block rewrite application
  const host = makeTypedGraph(
    [
      { id: 'v1', type: 'node', attrs: {} },
      { id: 'v2', type: 'node', attrs: {} },
    ],
    [{ id: 'edge_keep', type: 'arc', src: 'v1', dst: 'v2', attrs: {} }],
  )
  const delRule = makeDpoRule({
    name: 'del_v',
    lhs: makeTypedGraph([{ id: 'x', type: 'node', attrs: {} }], []),
    interfaceGraph: emptyTypedGraph(),
    rhs: emptyTypedGraph(),
  })
  const mV1: DpoMatch = { nodeMap: new Map([['x', 'v1']]), edgeMap: new Map() }
  const resMut2 = applyDpoRule(host, delRule, mV1)
  assert.equal(resMut2.applied, false, 'Mutant 2: dangling edge deletion must fail closed')
  killed += 1

  // Mutant 3: Trying to reach a goal that requires mutating an outer cospan boundary MUST fail closed
  const bOut = makeTypedGraph([{ id: 'o', type: 'gate', attrs: { intact: 1n } }], [])
  const bMid = makeTypedGraph([{ id: 'm', type: 'gate', attrs: { intact: 1n } }], [])
  const leftC: GraphCospan = {
    name: 'mut_left',
    leftBoundary: bOut,
    apex: makeTypedGraph(
      [
        { id: 'o_h', type: 'gate', attrs: { intact: 1n } },
        { id: 'm_l', type: 'gate', attrs: { intact: 1n } },
      ],
      [{ id: 'em', type: 'wire', src: 'o_h', dst: 'm_l', attrs: {} }],
    ),
    rightBoundary: bMid,
    leftMap: new Map([['o', 'o_h']]),
    rightMap: new Map([['m', 'm_l']]),
  }
  const rightC: GraphCospan = {
    name: 'mut_right',
    leftBoundary: bMid,
    apex: makeTypedGraph([{ id: 'm_r', type: 'gate', attrs: { intact: 1n } }], []),
    rightBoundary: emptyTypedGraph(),
    leftMap: new Map([['m', 'm_r']]),
    rightMap: new Map(),
  }
  const breakGate = makeDpoRule({
    name: 'break_gate',
    lhs: makeTypedGraph([{ id: 'g', type: 'gate', attrs: { intact: 1n } }], []),
    interfaceGraph: makeTypedGraph([{ id: 'g', type: 'gate', attrs: {} }], []),
    rhs: makeTypedGraph([{ id: 'g', type: 'gate', attrs: { intact: 0n } }], []),
  })
  const mut3 = solveDecomposedCospanProblem(
    {
      cospan: leftC,
      rules: [breakGate],
      isGoal: g => g.nodes.get('o_h')?.attrs.intact === 0n,
      maxExpansions: 16n,
    },
    {
      cospan: rightC,
      rules: [breakGate],
      isGoal: () => true,
      maxExpansions: 16n,
    },
  )
  assert.equal(mut3.solved, false, 'Mutant 3: outer boundary mutation goal must fail closed')
  assert.equal(mut3.reason, 'left_subproblem_unsolved')
  killed += 1

  // Mutant 4: Tight shared budget rejection (totalMaxExpansions = 0n) cannot solve non-goal initial graph
  const mut4 = solveDecomposedCospanProblem(
    {
      cospan: leftC,
      rules: [],
      isGoal: () => false,
      maxExpansions: 16n,
    },
    {
      cospan: rightC,
      rules: [],
      isGoal: () => true,
      maxExpansions: 16n,
    },
    { totalMaxExpansions: 0n },
  )
  assert.equal(mut4.solved, false)
  assert.equal(mut4.totalExpansions, 0n)
  killed += 1

  return killed
}

function main(): void {
  const { totalTriples } = verifyQuantales()
  verifyWlAndExactIsomorphism()
  verifyDpoGluing()
  verifyLocalChurchRosser()
  const { symTransitions, rawTransitions, pruned } = verifySleepSetPlannerAndIncarnations()
  const { discoveredSepSize } = verifyCospansAndDecomposition()
  const mutantsKilled = runNegativeControlMutants()
  assert.equal(mutantsKilled, 4)

  const sepCheck = isFiniteCost(c(discoveredSepSize)) && costLe(c(discoveredSepSize), c(1n))
  assert.equal(sepCheck, true)
  assert.equal(costCmp(c(symTransitions), c(rawTransitions)) < 0, true)

  console.log(
    `PASS dpo-and-partial-order` +
      ` | quantales=5/5(triples=${totalTriples.toString()})` +
      ` | 1wl_vs_iso=C6!=C3+C3` +
      ` | gluing+church_rosser=ok` +
      ` | sleep_set=${symTransitions.toString()}vs${rawTransitions.toString()}(pruned=${pruned.toString()})` +
      ` | incarnations=3/3_iso` +
      ` | cospan_sep=${discoveredSepSize.toString()}_budget_enforced` +
      ` | mutants=${mutantsKilled}/4`,
  )
}

main()
