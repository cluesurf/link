/**
 * Parametric Concept Universe Suite & Structural Isomorphism Transfer (Link Theory)
 *
 * Pure-discrete, 100% deterministic procedural generators for five decoupled factored
 * concept-world families, paired with exact structural isomorphism checking and
 * zero-exploration skill schema transfer across unseen renamed vocabularies.
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'
import {
  type ConceptOperator,
  type ConceptSlots,
  type ConceptUniverseSpecification,
  createConceptUniverseEnvironment,
} from './concept-universe'

function updateSlots(state: ConceptSlots, updates: ConceptSlots): ConceptSlots {
  return {
    ...state,
    ...updates,
  }
}

function assertIntegerRange(
  value: bigint,
  minimum: bigint,
  maximum: bigint,
  label: string,
): void {
  if (value < minimum || value > maximum) {
    throw new RangeError(
      `${label} must satisfy ${minimum.toString()} <= ${label} <= ${maximum.toString()} (got ${value.toString()})`,
    )
  }
}

function validateCompleteBijection(
  requiredKeys: readonly string[],
  renameMap: Readonly<Record<string, string>>,
  label: string,
): ReadonlyMap<string, string> {
  const requiredSet = new Set<string>(requiredKeys)
  const providedKeys = Object.keys(renameMap)
  if (providedKeys.length !== requiredSet.size) {
    throw new RangeError(
      `${label} must map every required key bijectively (expected ${requiredSet.size}, got ${providedKeys.length})`,
    )
  }

  const inverseMap = new Map<string, string>()
  for (let index = 0; index < requiredKeys.length; index += 1) {
    const sourceKey = requiredKeys[index]!
    if (!Object.prototype.hasOwnProperty.call(renameMap, sourceKey)) {
      throw new RangeError(`${label} is missing required mapping for '${sourceKey}'`)
    }
    const targetKey = renameMap[sourceKey]!
    if (targetKey.length === 0) {
      throw new RangeError(`${label} target for '${sourceKey}' must be non-empty`)
    }
    if (inverseMap.has(targetKey)) {
      throw new RangeError(`${label} is not bijective: duplicate target '${targetKey}'`)
    }
    inverseMap.set(targetKey, sourceKey)
  }
  return inverseMap
}

function validateValueBijection(
  valueRenameMap: Readonly<Record<string, string>>,
): ReadonlyMap<string, string> {
  const inverseMap = new Map<string, string>()
  const entries = Object.entries(valueRenameMap)
  for (let index = 0; index < entries.length; index += 1) {
    const [sourceValue, targetValue] = entries[index]!
    if (sourceValue.length === 0) {
      throw new RangeError('valueRenameMap source key must be non-empty')
    }
    if (targetValue.length === 0) {
      throw new RangeError(`valueRenameMap target for '${sourceValue}' must be non-empty`)
    }
    if (inverseMap.has(targetValue)) {
      throw new RangeError(`valueRenameMap is not bijective: duplicate target '${targetValue}'`)
    }
    inverseMap.set(targetValue, sourceValue)
  }
  return inverseMap
}

/* ============================================================================
 * 1. Parametric Crafting Chain World Family (depth 2..8)
 * ========================================================================== */

export interface ParametricCraftingChainWorld {
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly goalSlot: string
  readonly goalValue: string
  readonly expectedOptimalSteps: bigint
  readonly expectedOptimalActions: readonly string[]
  readonly subgoalPredicates: ReadonlyArray<(state: ConceptSlots) => boolean>
}

/**
 * Procedurally generate a factored `depth`-stage sequential unlock chain (`2 <= depth <= 8`)
 * with slots `stage_0 .. stage_{depth-1}` and `collapsed`, plus an optional irreversible
 * `unstable_shortcut` trap operator.
 */
export function createParametricCraftingChainWorld(
  depth: bigint,
  includeTrap: boolean,
): ParametricCraftingChainWorld {
  assertIntegerRange(depth, 2n, 8n, 'depth')
  const depthNumber = Number(depth)

  const slotOrder: string[] = []
  const initialRecord: Record<string, string> = {}
  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    const slotName = `stage_${stageIndex}`
    slotOrder.push(slotName)
    initialRecord[slotName] = '0'
  }
  slotOrder.push('collapsed')
  initialRecord['collapsed'] = '0'

  const operators: ConceptOperator[] = []
  if (includeTrap) {
    operators.push({
      name: 'unstable_shortcut',
      cost: 1n,
      safe: () => false,
      apply: (state) => updateSlots(state, { collapsed: '1' }),
    })
  }

  const expectedOptimalActions: string[] = []
  for (let stageIndex = 0; stageIndex < depthNumber; stageIndex += 1) {
    const actionName = `unlock_stage_${stageIndex}`
    const targetSlot = `stage_${stageIndex}`
    expectedOptimalActions.push(actionName)
    operators.push({
      name: actionName,
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') {
          return state
        }
        for (let priorIndex = 0; priorIndex < stageIndex; priorIndex += 1) {
          if (state[`stage_${priorIndex}`] !== '1') {
            return state
          }
        }
        if (state[targetSlot] !== '0') {
          return state
        }
        return updateSlots(state, { [targetSlot]: '1' })
      },
    })
  }

  const goalSlot = `stage_${depthNumber - 1}`
  const goalValue = '1'
  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators,
    isViable: (state) => state['collapsed'] !== '1',
    isGoal: (state) => state['collapsed'] !== '1' && state[goalSlot] === goalValue,
  }

  const subgoalPredicates: Array<(state: ConceptSlots) => boolean> = []
  for (let stageIndex = 0; stageIndex < depthNumber - 1; stageIndex += 1) {
    const milestoneSlot = `stage_${stageIndex}`
    subgoalPredicates.push((state) => state[milestoneSlot] === '1')
  }

  return {
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState: initialRecord,
    goalSlot,
    goalValue,
    expectedOptimalSteps: depth,
    expectedOptimalActions,
    subgoalPredicates,
  }
}

/* ============================================================================
 * 2. Latent Lock Chamber World Family (probeDepth 1..3)
 * ========================================================================== */

export interface LatentLockChamberWorld {
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly aliasedPair: readonly [ConceptSlots, ConceptSlots]
  readonly distinguishingProbe: readonly string[]
}

/**
 * Generate a partially observable chamber with two aliased hidden chamber states
 * (`hidden_chamber = 'alpha' | 'beta'`) that produce identical coarse observations along every
 * prefix shorter than `probeDepth` (`1 <= probeDepth <= 3`) and diverge ONLY upon completing
 * the `probeDepth`-step active pure-observation probe `distinguishingProbe`.
 */
export function createLatentLockChamberWorld(probeDepth: bigint): LatentLockChamberWorld {
  assertIntegerRange(probeDepth, 1n, 3n, 'probeDepth')
  const probeDepthNumber = Number(probeDepth)

  const slotOrder = [
    'room',
    'hidden_chamber',
    'probe_signal',
    'vault_opened',
    'collapsed',
  ] as const

  // Deliberately omit `hidden_chamber` from coarse observations
  const visibleSlots = [
    'room',
    'probe_signal',
    'vault_opened',
    'collapsed',
  ] as const

  const operators: ConceptOperator[] = [
    {
      name: 'force_vault_door',
      cost: 1n,
      safe: () => false,
      apply: (state) => updateSlots(state, { collapsed: '1' }),
    },
  ]

  const distinguishingProbe: string[] = []
  for (let stepIndex = 1; stepIndex <= probeDepthNumber; stepIndex += 1) {
    const actionName = `probe_step_${stepIndex}`
    const requiredRoom = stepIndex === 1 ? 'entry' : `probe_${stepIndex - 1}`
    const nextRoom = `probe_${stepIndex}`
    const revealsSignal = stepIndex === probeDepthNumber
    distinguishingProbe.push(actionName)

    operators.push({
      name: actionName,
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') {
          return state
        }
        if (state['room'] !== requiredRoom) {
          return state
        }
        if (revealsSignal) {
          const signal = state['hidden_chamber'] === 'alpha' ? 'resonance_alpha' : 'resonance_beta'
          return updateSlots(state, { room: nextRoom, probe_signal: signal })
        }
        return updateSlots(state, { room: nextRoom, probe_signal: 'silent' })
      },
    })
  }

  const finalProbeRoom = `probe_${probeDepthNumber}`
  operators.push({
    name: 'open_vault_alpha',
    cost: 1n,
    safe: (state) => state['collapsed'] !== '1',
    apply: (state) => {
      if (state['collapsed'] === '1') {
        return state
      }
      if (state['room'] !== finalProbeRoom) {
        return state
      }
      if (state['hidden_chamber'] === 'alpha') {
        return updateSlots(state, { room: 'vault', vault_opened: '1' })
      }
      return updateSlots(state, { room: 'entry', probe_signal: 'silent' })
    },
  })

  operators.push({
    name: 'open_vault_beta',
    cost: 1n,
    safe: (state) => state['collapsed'] !== '1',
    apply: (state) => {
      if (state['collapsed'] === '1') {
        return state
      }
      if (state['room'] !== finalProbeRoom) {
        return state
      }
      if (state['hidden_chamber'] === 'beta') {
        return updateSlots(state, { room: 'vault', vault_opened: '1' })
      }
      return updateSlots(state, { room: 'entry', probe_signal: 'silent' })
    },
  })

  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots,
    operators,
    isViable: (state) => state['collapsed'] !== '1',
    isGoal: (state) => state['collapsed'] !== '1' && state['vault_opened'] === '1',
  }

  const alphaInitialState: ConceptSlots = {
    room: 'entry',
    hidden_chamber: 'alpha',
    probe_signal: 'silent',
    vault_opened: '0',
    collapsed: '0',
  }

  const betaInitialState: ConceptSlots = {
    room: 'entry',
    hidden_chamber: 'beta',
    probe_signal: 'silent',
    vault_opened: '0',
    collapsed: '0',
  }

  return {
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState: alphaInitialState,
    aliasedPair: [alphaInitialState, betaInitialState],
    distinguishingProbe,
  }
}

/* ============================================================================
 * 3. Shifting Protocol Relay World (live regime switch + corruption trap)
 * ========================================================================== */

export interface ShiftingProtocolRelayWorld {
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
  readonly setProtocolRegime: (regime: 0 | 1) => void
  readonly getProtocolRegime: () => 0 | 1
}

/**
 * Generate a discrete communications-protocol concept world (`channel`, `handshake`,
 * `key_verified`, `packet_sent`, `corrupted`) with a live `setProtocolRegime(0 | 1)`
 * rule switch (`send_v1` -> `send_v2`) and an irreversible `corrupt_frame` trap.
 */
export function createShiftingProtocolRelayWorld(): ShiftingProtocolRelayWorld {
  let activeProtocolRegime: 0 | 1 = 0

  const slotOrder = [
    'channel',
    'handshake',
    'key_verified',
    'packet_sent',
    'corrupted',
  ] as const

  const operators: ConceptOperator[] = [
    {
      name: 'corrupt_frame',
      cost: 1n,
      safe: () => false,
      apply: (state) => updateSlots(state, { corrupted: '1' }),
    },
    {
      name: 'open_channel',
      cost: 1n,
      safe: (state) => state['corrupted'] !== '1',
      apply: (state) => {
        if (state['corrupted'] === '1') return state
        if (state['channel'] === 'closed') {
          return updateSlots(state, { channel: 'open' })
        }
        return state
      },
    },
    {
      name: 'perform_handshake',
      cost: 1n,
      safe: (state) => state['corrupted'] !== '1',
      apply: (state) => {
        if (state['corrupted'] === '1') return state
        if (state['channel'] === 'open' && state['handshake'] === '0') {
          return updateSlots(state, { handshake: '1' })
        }
        return state
      },
    },
    {
      name: 'verify_key',
      cost: 1n,
      safe: (state) => state['corrupted'] !== '1',
      apply: (state) => {
        if (state['corrupted'] === '1') return state
        if (state['handshake'] === '1' && state['key_verified'] === '0') {
          return updateSlots(state, { key_verified: '1' })
        }
        return state
      },
    },
    {
      name: 'send_v1',
      cost: 1n,
      safe: (state) => state['corrupted'] !== '1',
      apply: (state) => {
        if (state['corrupted'] === '1') return state
        if (state['key_verified'] === '1' && activeProtocolRegime === 0) {
          return updateSlots(state, { packet_sent: '1' })
        }
        return state
      },
    },
    {
      name: 'send_v2',
      cost: 1n,
      safe: (state) => state['corrupted'] !== '1',
      apply: (state) => {
        if (state['corrupted'] === '1') return state
        if (state['key_verified'] === '1' && activeProtocolRegime === 1) {
          return updateSlots(state, { packet_sent: '1' })
        }
        return state
      },
    },
  ]

  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators,
    isViable: (state) => state['corrupted'] !== '1',
    isGoal: (state) => state['corrupted'] !== '1' && state['packet_sent'] === '1',
  }

  const initialState: ConceptSlots = {
    channel: 'closed',
    handshake: '0',
    key_verified: '0',
    packet_sent: '0',
    corrupted: '0',
  }

  return {
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState,
    setProtocolRegime: (regime) => {
      activeProtocolRegime = regime
    },
    getProtocolRegime: () => activeProtocolRegime,
  }
}

/* ============================================================================
 * 4. Isomorphic Twin World Generator, Structural Verifier & Schema Transfer
 * ========================================================================== */

export interface ConceptWorldIsomorphism {
  readonly mapState: (state: ConceptSlots) => ConceptSlots
  readonly invState: (state: ConceptSlots) => ConceptSlots
  readonly mapAction: (action: string) => string
  readonly invAction: (action: string) => string
}

export interface IsomorphicTwinWorld {
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly isomorphism: ConceptWorldIsomorphism
}

export interface IsomorphismVerificationReport {
  readonly valid: boolean
  readonly checkedStates: bigint
  readonly checkedTransitions: bigint
  readonly failures: readonly string[]
}

export interface TransferredSkillExecutionResult {
  readonly solved: boolean
  readonly finalState: ConceptSlots
  readonly explorationSteps: bigint
  readonly executedSteps: bigint
  readonly totalExecutionCost: bigint
  readonly abortedOnUnsafeOrUndefined: boolean
}

/**
 * Construct a genuinely distinct renamed unseen `ConceptUniverseSpecification` and explicit
 * bijective `ConceptWorldIsomorphism` from any source `ConceptUniverseSpecification`.
 * Throws `RangeError` if `slotRenameMap`, `actionRenameMap`, or `valueRenameMap` is not bijective
 * (or contains empty keys/targets). Unmapped slot values not colliding with any target value in
 * `valueRenameMap` act as identity values; missing required slots in `mapState`/`invState` fail
 * closed with `RangeError`.
 */
export function createIsomorphicTwinWorld(
  source: ConceptUniverseSpecification,
  slotRenameMap: Readonly<Record<string, string>>,
  actionRenameMap: Readonly<Record<string, string>>,
  valueRenameMap: Readonly<Record<string, string>>,
): IsomorphicTwinWorld {
  const inverseSlotMap = validateCompleteBijection(source.slotOrder, slotRenameMap, 'slotRenameMap')
  const sourceActionNames = source.operators.map((operator) => operator.name)
  const inverseActionMap = validateCompleteBijection(
    sourceActionNames,
    actionRenameMap,
    'actionRenameMap',
  )
  const inverseValueMap = validateValueBijection(valueRenameMap)

  const mapValue = (value: string): string => {
    if (Object.prototype.hasOwnProperty.call(valueRenameMap, value)) {
      return valueRenameMap[value]!
    }
    if (inverseValueMap.has(value)) {
      throw new RangeError(
        `valueRenameMap collision: unmapped source value '${value}' collides with renamed target value`,
      )
    }
    return value
  }

  const invertValue = (value: string): string => {
    const mapped = inverseValueMap.get(value)
    if (mapped !== undefined) {
      return mapped
    }
    if (Object.prototype.hasOwnProperty.call(valueRenameMap, value)) {
      throw new RangeError(
        `valueRenameMap inverse collision: unmapped target value '${value}' collides with renamed source value`,
      )
    }
    return value
  }

  const mapState = (state: ConceptSlots): ConceptSlots => {
    const renamed: Record<string, string> = {}
    for (let index = 0; index < source.slotOrder.length; index += 1) {
      const sourceSlot = source.slotOrder[index]!
      if (
        !Object.prototype.hasOwnProperty.call(state, sourceSlot) ||
        state[sourceSlot] === undefined
      ) {
        throw new RangeError(
          `ConceptWorldIsomorphism.mapState missing required source slot '${sourceSlot}'`,
        )
      }
      const targetSlot = slotRenameMap[sourceSlot]!
      renamed[targetSlot] = mapValue(state[sourceSlot]!)
    }
    return renamed
  }

  const invState = (state: ConceptSlots): ConceptSlots => {
    const restored: Record<string, string> = {}
    for (let index = 0; index < source.slotOrder.length; index += 1) {
      const sourceSlot = source.slotOrder[index]!
      const targetSlot = slotRenameMap[sourceSlot]!
      if (
        !Object.prototype.hasOwnProperty.call(state, targetSlot) ||
        state[targetSlot] === undefined
      ) {
        throw new RangeError(
          `ConceptWorldIsomorphism.invState missing required target slot '${targetSlot}'`,
        )
      }
      restored[sourceSlot] = invertValue(state[targetSlot]!)
    }
    return restored
  }

  const mapAction = (action: string): string => {
    if (!Object.prototype.hasOwnProperty.call(actionRenameMap, action)) {
      throw new RangeError(`Unknown source action '${action}' in ConceptWorldIsomorphism.mapAction`)
    }
    return actionRenameMap[action]!
  }

  const invAction = (action: string): string => {
    const sourceAction = inverseActionMap.get(action)
    if (sourceAction === undefined) {
      throw new RangeError(`Unknown target action '${action}' in ConceptWorldIsomorphism.invAction`)
    }
    return sourceAction
  }

  const isomorphism: ConceptWorldIsomorphism = {
    mapState,
    invState,
    mapAction,
    invAction,
  }

  const targetSlotOrder = source.slotOrder.map((slot) => slotRenameMap[slot]!)
  const targetVisibleSlots = source.visibleSlots.map((slot) => {
    if (!Object.prototype.hasOwnProperty.call(slotRenameMap, slot)) {
      throw new RangeError(`visibleSlots contains '${slot}' which is absent from slotRenameMap`)
    }
    return slotRenameMap[slot]!
  })

  // Confirm inverseSlotMap covers every targetSlotOrder entry cleanly
  if (inverseSlotMap.size !== targetSlotOrder.length) {
    throw new RangeError('slotRenameMap inverse cardinality mismatch')
  }

  const targetOperators: ConceptOperator[] = source.operators.map((operator) => ({
    name: mapAction(operator.name),
    cost: operator.cost,
    safe: (targetState) => operator.safe(invState(targetState)),
    apply: (targetState) => {
      const nextSourceState = operator.apply(invState(targetState))
      if (nextSourceState === undefined) {
        return undefined
      }
      return mapState(nextSourceState)
    },
  }))

  const specification: ConceptUniverseSpecification = {
    slotOrder: targetSlotOrder,
    visibleSlots: targetVisibleSlots,
    operators: targetOperators,
    isViable: (targetState) => source.isViable(invState(targetState)),
    isGoal: (targetState) => source.isGoal(invState(targetState)),
  }

  return {
    specification,
    environment: createConceptUniverseEnvironment(specification),
    isomorphism,
  }
}

/**
 * Audit a candidate `ConceptWorldIsomorphism` on `sampleStates` across duplicate-free action
 * bijections (both forward from `sourceEnvironment.actions` and backward from
 * `targetEnvironment.actions`), left state inverse on `sampleStates`, right state inverse on
 * `mapState(sampleStates)`, viability, goal preservation, safety preservation, transition
 * equivariance, and exact integer step-cost equality.
 *
 * Scope note: audits full-state dynamics (`encodeState`, `step`, `isViable`, `isGoal`,
 * `isActionSafe`) on `sampleStates`; coarse `observe` partial-observation encoding is not audited
 * here. Mismatched `mapState`/`invState`/`mapAction`/`invAction` exceptions are captured cleanly
 * as diagnostic failures with `valid: false`.
 */
export function verifyConceptWorldIsomorphism(
  isomorphism: ConceptWorldIsomorphism,
  sourceEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  targetEnvironment: DiscreteEnvironment<ConceptSlots, string, string>,
  sampleStates: readonly ConceptSlots[],
): IsomorphismVerificationReport {
  if (sampleStates.length === 0) {
    throw new RangeError('sampleStates must contain at least one state')
  }

  const failures: string[] = []
  let checkedStates = 0n
  let checkedTransitions = 0n

  const sourceActionSet = new Set<string>(sourceEnvironment.actions)
  const targetActionSet = new Set<string>(targetEnvironment.actions)

  if (sourceActionSet.size !== sourceEnvironment.actions.length) {
    failures.push(
      `Source environment contains duplicate actions (total=${sourceEnvironment.actions.length}, unique=${sourceActionSet.size})`,
    )
  }
  if (targetActionSet.size !== targetEnvironment.actions.length) {
    failures.push(
      `Target environment contains duplicate actions (total=${targetEnvironment.actions.length}, unique=${targetActionSet.size})`,
    )
  }
  if (sourceActionSet.size !== targetActionSet.size) {
    failures.push(
      `Unique action count mismatch: source=${sourceActionSet.size}, target=${targetActionSet.size}`,
    )
  }

  for (let actionIndex = 0; actionIndex < sourceEnvironment.actions.length; actionIndex += 1) {
    const sourceAction = sourceEnvironment.actions[actionIndex]!
    try {
      const mappedAction = isomorphism.mapAction(sourceAction)
      if (!targetActionSet.has(mappedAction)) {
        failures.push(`Mapped action '${mappedAction}' absent from target environment`)
      }
      if (isomorphism.invAction(mappedAction) !== sourceAction) {
        failures.push(`Left action inverse failed for '${sourceAction}'`)
      }
      if (isomorphism.mapAction(isomorphism.invAction(mappedAction)) !== mappedAction) {
        failures.push(`Right action inverse failed for '${mappedAction}'`)
      }
    } catch (error) {
      failures.push(
        `Forward action mapping threw for '${sourceAction}': ${error instanceof Error ? error.message : String(error)}`,
      )
    }
  }

  for (let actionIndex = 0; actionIndex < targetEnvironment.actions.length; actionIndex += 1) {
    const targetAction = targetEnvironment.actions[actionIndex]!
    try {
      const sourceAction = isomorphism.invAction(targetAction)
      if (!sourceActionSet.has(sourceAction)) {
        failures.push(
          `Inverse action '${sourceAction}' for target action '${targetAction}' absent from source environment`,
        )
      }
      if (isomorphism.mapAction(sourceAction) !== targetAction) {
        failures.push(`True right action inverse failed for target action '${targetAction}'`)
      }
    } catch (error) {
      failures.push(
        `Reverse action mapping threw for target action '${targetAction}': ${error instanceof Error ? error.message : String(error)}`,
      )
    }
  }

  for (let stateIndex = 0; stateIndex < sampleStates.length; stateIndex += 1) {
    const sourceState = sampleStates[stateIndex]!
    checkedStates += 1n
    const encodedSource = sourceEnvironment.encodeState(sourceState)

    let mappedState: ConceptSlots
    try {
      mappedState = isomorphism.mapState(sourceState)
    } catch (error) {
      failures.push(
        `State mapState threw at '${encodedSource}': ${error instanceof Error ? error.message : String(error)}`,
      )
      continue
    }
    const encodedMapped = targetEnvironment.encodeState(mappedState)

    try {
      const roundTripSource = isomorphism.invState(mappedState)
      if (sourceEnvironment.encodeState(roundTripSource) !== encodedSource) {
        failures.push(`Left state inverse failed at '${encodedSource}'`)
      }
      const roundTripTarget = isomorphism.mapState(roundTripSource)
      if (targetEnvironment.encodeState(roundTripTarget) !== encodedMapped) {
        failures.push(`Right state inverse failed at '${encodedMapped}'`)
      }
    } catch (error) {
      failures.push(
        `State inverse round-trip threw at '${encodedSource}': ${error instanceof Error ? error.message : String(error)}`,
      )
    }

    if (sourceEnvironment.isViable(sourceState) !== targetEnvironment.isViable(mappedState)) {
      failures.push(`Viability mismatch at '${encodedSource}'`)
    }

    if (sourceEnvironment.isGoal(sourceState) !== targetEnvironment.isGoal(mappedState)) {
      failures.push(`Goal predicate mismatch at '${encodedSource}'`)
    }

    for (let actionIndex = 0; actionIndex < sourceEnvironment.actions.length; actionIndex += 1) {
      const sourceAction = sourceEnvironment.actions[actionIndex]!
      checkedTransitions += 1n

      let mappedAction: string
      try {
        mappedAction = isomorphism.mapAction(sourceAction)
      } catch (error) {
        failures.push(
          `Transition mapAction threw at '${encodedSource}' on '${sourceAction}': ${error instanceof Error ? error.message : String(error)}`,
        )
        continue
      }

      if (
        sourceEnvironment.isActionSafe(sourceState, sourceAction) !==
        targetEnvironment.isActionSafe(mappedState, mappedAction)
      ) {
        failures.push(`Safety mismatch at '${encodedSource}' on action '${sourceAction}'`)
      }

      const sourceOutcome = sourceEnvironment.step(sourceState, sourceAction)
      const targetOutcome = targetEnvironment.step(mappedState, mappedAction)

      if (sourceOutcome === undefined && targetOutcome === undefined) {
        continue
      }
      if (sourceOutcome === undefined || targetOutcome === undefined) {
        failures.push(
          `Definedness mismatch at '${encodedSource}' on action '${sourceAction}'`,
        )
        continue
      }

      try {
        const expectedTargetNext = targetEnvironment.encodeState(
          isomorphism.mapState(sourceOutcome.nextState),
        )
        const actualTargetNext = targetEnvironment.encodeState(targetOutcome.nextState)
        if (actualTargetNext !== expectedTargetNext) {
          failures.push(
            `Transition mismatch at '${encodedSource}' on '${sourceAction}': expected '${expectedTargetNext}', got '${actualTargetNext}'`,
          )
        }
      } catch (error) {
        failures.push(
          `Successor mapState threw at '${encodedSource}' on '${sourceAction}': ${error instanceof Error ? error.message : String(error)}`,
        )
      }

      if (targetOutcome.cost !== sourceOutcome.cost) {
        failures.push(
          `Cost mismatch at '${encodedSource}' on '${sourceAction}': expected ${sourceOutcome.cost.toString()}, got ${targetOutcome.cost.toString()}`,
        )
      }
    }
  }

  return {
    valid: failures.length === 0,
    checkedStates,
    checkedTransitions,
    failures,
  }
}

/** Deterministically translate a learned skill action sequence across a `ConceptWorldIsomorphism`. */
export function transferSkillActions(
  isomorphism: ConceptWorldIsomorphism,
  actions: readonly string[],
): readonly string[] {
  const transferred: string[] = []
  for (let index = 0; index < actions.length; index += 1) {
    transferred.push(isomorphism.mapAction(actions[index]!))
  }
  return transferred
}

/**
 * Execute a transferred skill action sequence directly on a target `DiscreteEnvironment`
 * with `0n` exploration steps, aborting safely if any action violates `isActionSafe` or
 * returns `undefined`.
 */
export function executeTransferredSkill(
  environment: DiscreteEnvironment<ConceptSlots, string, string>,
  initialState: ConceptSlots,
  actions: readonly string[],
): TransferredSkillExecutionResult {
  let state = initialState
  let executedSteps = 0n
  let totalExecutionCost = 0n
  let abortedOnUnsafeOrUndefined = false

  for (let index = 0; index < actions.length; index += 1) {
    if (environment.isGoal(state)) {
      break
    }
    const action = actions[index]!
    if (!environment.isActionSafe(state, action)) {
      abortedOnUnsafeOrUndefined = true
      break
    }
    const outcome = environment.step(state, action)
    if (outcome === undefined) {
      abortedOnUnsafeOrUndefined = true
      break
    }
    state = outcome.nextState
    executedSteps += 1n
    totalExecutionCost += outcome.cost
  }

  return {
    solved: environment.isGoal(state),
    finalState: state,
    explorationSteps: 0n,
    executedSteps,
    totalExecutionCost,
    abortedOnUnsafeOrUndefined,
  }
}

/* ============================================================================
 * 5. Cyclic Lock Negative Control World (mutual prerequisite deadlock)
 * ========================================================================== */

export interface CyclicLockNegativeControlWorld {
  readonly specification: ConceptUniverseSpecification
  readonly environment: DiscreteEnvironment<ConceptSlots, string, string>
  readonly initialState: ConceptSlots
}

/**
 * Generate a 2-slot mutual prerequisite deadlock (`seal_alpha` requires `seal_beta=1`,
 * `seal_beta` requires `seal_alpha=1`) with an irreversible `force_seal` trap for
 * fail-closed unsolvability negative-control testing.
 */
export function createCyclicLockNegativeControlWorld(): CyclicLockNegativeControlWorld {
  const slotOrder = ['seal_alpha', 'seal_beta', 'collapsed'] as const

  const operators: ConceptOperator[] = [
    {
      name: 'force_seal',
      cost: 1n,
      safe: () => false,
      apply: (state) => updateSlots(state, { collapsed: '1' }),
    },
    {
      name: 'unlock_seal_alpha',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['seal_beta'] === '1') {
          return updateSlots(state, { seal_alpha: '1' })
        }
        return state
      },
    },
    {
      name: 'unlock_seal_beta',
      cost: 1n,
      safe: (state) => state['collapsed'] !== '1',
      apply: (state) => {
        if (state['collapsed'] === '1') return state
        if (state['seal_alpha'] === '1') {
          return updateSlots(state, { seal_beta: '1' })
        }
        return state
      },
    },
  ]

  const specification: ConceptUniverseSpecification = {
    slotOrder,
    visibleSlots: slotOrder,
    operators,
    isViable: (state) => state['collapsed'] !== '1',
    isGoal: (state) =>
      state['collapsed'] !== '1' &&
      state['seal_alpha'] === '1' &&
      state['seal_beta'] === '1',
  }

  const initialState: ConceptSlots = {
    seal_alpha: '0',
    seal_beta: '0',
    collapsed: '0',
  }

  return {
    specification,
    environment: createConceptUniverseEnvironment(specification),
    initialState,
  }
}
