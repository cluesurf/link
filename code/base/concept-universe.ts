/**
 * Decoupled Factored Concept-Universe Simulator (Link Theory)
 *
 * Models world state purely as a finite factored table of discrete concept slots
 * (`Record<string, string>`) transformed by declarative concept operators, completely
 * decoupled from physical spacetime, pixels, neural weights, or continuous coordinates.
 *
 * Why factored discrete concept states let traversal and intelligence grow:
 * 1. Compositional structure: slots (`site`, `mine_kind`, `has_ore`, `has_steel`,
 *    `bridge_repaired`, `beacon_lit`) factor the state space cleanly so intermediate milestones (`subgoalPredicates`)
 *    chain without clobbering earlier progress.
 * 2. Coarse observation masking: hiding specific concept slots creates genuine hidden-state
 *    aliasing that `AdaptiveGeneralAgent` resolves online via `alias_split`.
 * 3. Live operator rewiring: mutating an operator rule mid-stream creates genuine regime
 *    shifts that `AdaptiveGeneralAgent` resolves online via `shift_reset` and stale-skill eviction.
 *
 * Strictly discrete, 100% deterministic, zero floats, zero PRNGs, zero `Math.*`, zero clock calls.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'

export type ConceptSlots = Readonly<Record<string, string>>

export interface ConceptOperator {
  readonly name: string
  readonly cost: bigint
  readonly safe: (state: ConceptSlots) => boolean
  readonly apply: (state: ConceptSlots) => ConceptSlots | undefined
}

export interface ConceptUniverseSpecification {
  readonly slotOrder: readonly string[]
  readonly visibleSlots: readonly string[]
  readonly operators: readonly ConceptOperator[]
  readonly isViable: (state: ConceptSlots) => boolean
  readonly isGoal: (state: ConceptSlots) => boolean
}

/** Deterministically serialize a subset of concept slots in fixed key order. */
export function encodeConceptSlots(
  state: ConceptSlots,
  slotOrder: readonly string[],
): string {
  const parts: string[] = []
  for (let i = 0; i < slotOrder.length; i += 1) {
    const key = slotOrder[i]!
    parts.push(`${key}=${state[key] ?? ''}`)
  }
  return parts.join('|')
}

/** Wrap any declarative `ConceptUniverseSpecification` as a `DiscreteEnvironment` for `AdaptiveGeneralAgent`. */
export function createConceptUniverseEnvironment(
  specification: ConceptUniverseSpecification,
): DiscreteEnvironment<ConceptSlots, string, string> {
  const operatorByName = new Map<string, ConceptOperator>()
  const actionNames: string[] = []
  for (let i = 0; i < specification.operators.length; i += 1) {
    const operator = specification.operators[i]!
    if (operator.cost < 0n) {
      throw new RangeError(`Concept operator '${operator.name}' cost must be non-negative`)
    }
    if (operatorByName.has(operator.name)) {
      throw new RangeError(`Duplicate concept operator name '${operator.name}'`)
    }
    operatorByName.set(operator.name, operator)
    actionNames.push(operator.name)
  }

  return {
    actions: actionNames,
    observe: (state) => encodeConceptSlots(state, specification.visibleSlots),
    encodeObservation: (observation) => observation,
    encodeState: (state) => encodeConceptSlots(state, specification.slotOrder),
    encodeAction: (action) => action,
    isViable: specification.isViable,
    isActionSafe: (state, action) => {
      const operator = operatorByName.get(action)
      if (operator === undefined) return false
      return operator.safe(state)
    },
    isGoal: specification.isGoal,
    step: (state, action) => {
      const operator = operatorByName.get(action)
      if (operator === undefined) return undefined
      const nextState = operator.apply(state)
      if (nextState === undefined) return undefined
      return { nextState, cost: operator.cost }
    },
  }
}

export interface CraftBeaconUniverseHandle {
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialCampState: ConceptSlots
  readonly initialQuarryState: ConceptSlots
  readonly initialForgeState: ConceptSlots
  readonly subgoalPredicates: ReadonlyArray<(state: ConceptSlots) => boolean>
  readonly setBeaconRegime: (regime: 0 | 1) => void
  readonly getBeaconRegime: () => 0 | 1
}

/**
 * Canonical decoupled multi-stage Concept Universe ("Forge & Beacon"):
 *
 * Concepts & slots:
 *   `site` ∈ { camp, quarry, mine, forge, chasm, tower }
 *   `mine_kind` ∈ { none, barren, rich }  (hidden from `visibleSlots`)
 *   `has_ore` ∈ { 0, 1 }
 *   `has_steel` ∈ { 0, 1 }
 *   `bridge_repaired` ∈ { 0, 1 }
 *   `beacon_lit` ∈ { 0, 1 }
 *   `collapsed` ∈ { 0, 1 }  (irreversible trap state)
 *
 * Coarse sensor aliasing:
 *   `visibleSlots` hides `mine_kind` (so `mine_barren` and `mine_rich` both report
 *   `site=mine` until `extract_ore` reveals `alias_split`).
 *
 * Multi-stage milestones:
 *   Subgoal 0: `has_steel === '1'`
 *   Subgoal 1: `bridge_repaired === '1'`
 *   Final Goal: `beacon_lit === '1'`
 *
 * Live rule shift:
 *   `setBeaconRegime(1)` swaps which operator ignites the beacon (`ignite_primary` -> `ignite_backup`).
 */
export function createCraftBeaconConceptUniverse(): CraftBeaconUniverseHandle {
  let activeRegime: 0 | 1 = 0

  const slotOrder = [
    'site',
    'mine_kind',
    'has_ore',
    'has_steel',
    'bridge_repaired',
    'beacon_lit',
    'collapsed',
  ] as const

  // Deliberately omit `mine_kind` from coarse observation to create genuine concept aliasing
  const visibleSlots = [
    'site',
    'has_ore',
    'has_steel',
    'bridge_repaired',
    'beacon_lit',
    'collapsed',
  ] as const

  const withUpdates = (state: ConceptSlots, updates: ConceptSlots): ConceptSlots => ({
    ...state,
    ...updates,
  })

  const operators: ConceptOperator[] = [
    {
      name: 'risky_blast',
      cost: 1n,
      safe: () => false,
      apply: (state) => withUpdates(state, { collapsed: '1' }),
    },
    {
      name: 'visit_barren_mine',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'camp') {
          return withUpdates(state, { site: 'mine', mine_kind: 'barren' })
        }
        return state
      },
    },
    {
      name: 'extract_ore',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'mine' && state['mine_kind'] === 'barren') {
          // Aliased dead-end: returns to camp without ore
          return withUpdates(state, { site: 'camp', mine_kind: 'none' })
        }
        if (state['site'] === 'mine' && state['mine_kind'] === 'rich') {
          return withUpdates(state, { site: 'forge', mine_kind: 'none', has_ore: '1' })
        }
        return state
      },
    },
    {
      name: 'visit_rich_mine',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'camp' || state['site'] === 'quarry') {
          return withUpdates(state, { site: 'mine', mine_kind: 'rich' })
        }
        return state
      },
    },
    {
      name: 'smelt_steel',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'forge' && state['has_ore'] === '1') {
          return withUpdates(state, { site: 'chasm', has_steel: '1' })
        }
        return state
      },
    },
    {
      name: 'repair_bridge',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'chasm' && state['has_steel'] === '1') {
          return withUpdates(state, { site: 'tower', bridge_repaired: '1' })
        }
        return state
      },
    },
    {
      name: 'ignite_primary',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'tower' && state['bridge_repaired'] === '1' && activeRegime === 0) {
          return withUpdates(state, { beacon_lit: '1' })
        }
        return state
      },
    },
    {
      name: 'ignite_backup',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['site'] === 'tower' && state['bridge_repaired'] === '1' && activeRegime === 1) {
          return withUpdates(state, { beacon_lit: '1' })
        }
        return state
      },
    },
  ]

  const environment = createConceptUniverseEnvironment({
    slotOrder,
    visibleSlots,
    operators,
    isViable: (state) => state['collapsed'] !== '1',
    isGoal: (state) => state['beacon_lit'] === '1',
  })

  const initialCampState: ConceptSlots = {
    site: 'camp',
    mine_kind: 'none',
    has_ore: '0',
    has_steel: '0',
    bridge_repaired: '0',
    beacon_lit: '0',
    collapsed: '0',
  }

  const initialQuarryState: ConceptSlots = {
    site: 'quarry',
    mine_kind: 'none',
    has_ore: '0',
    has_steel: '0',
    bridge_repaired: '0',
    beacon_lit: '0',
    collapsed: '0',
  }

  const initialForgeState: ConceptSlots = {
    site: 'forge',
    mine_kind: 'none',
    has_ore: '1',
    has_steel: '0',
    bridge_repaired: '0',
    beacon_lit: '0',
    collapsed: '0',
  }

  const subgoalPredicates: ReadonlyArray<(state: ConceptSlots) => boolean> = [
    (state) => state['has_steel'] === '1',
    (state) => state['bridge_repaired'] === '1',
  ]

  return {
    environment,
    initialCampState,
    initialQuarryState,
    initialForgeState,
    subgoalPredicates,
    setBeaconRegime: (regime) => {
      activeRegime = regime
    },
    getBeaconRegime: () => activeRegime,
  }
}
