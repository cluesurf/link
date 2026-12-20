/**
 * Autonomous Causal Subgoal Discovery & Cycle Obstruction (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript mirror of
 * `code/proof/Link/AutonomousSubgoalDiscovery.lean` (Theorems 16 and 17).
 *
 * Zero floating-point numbers, zero PRNGs, zero `Math.*`, zero wall-clock calls.
 * All resource counts, indices, depths, costs, and budgets use exact `bigint` arithmetic.
 *
 * Mechanism:
 * - Observes raw discrete slot transitions (`SlotTransitionRecord[]`) with zero hand-supplied
 *   subgoal predicates.
 * - Rejects non-monotone / clobbering slots (slots overwritten out of a non-initial value).
 * - Intersects non-initial pre-state slot values across all transitions achieving each
 *   `(slot, value)` to infer necessary causal prerequisites.
 * - Runs deterministic Kahn topological sorting backward from `(goalSlot, goalValue)` to
 *   extract an ordered non-clobbering milestone chain, rejecting cycles (`cyclic_dependency`)
 *   and unachievable targets (`unreachable_goal`) honestly.
 */

import {
  type SubgoalChainResult,
  type SubgoalStage,
  solveViaSubgoalChain,
} from './adaptive-intelligence'
import {
  type DetActionGraph,
  type DetProblem,
  executeActions,
} from './intelligence-foundation'

function assertNonNegative(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function compareStringsLexicographically(left: string, right: string): number {
  if (left < right) return -1
  if (left > right) return 1
  return 0
}

export interface SlotTransitionRecord {
  readonly before: Readonly<Record<string, string>>
  readonly action: string
  readonly after: Readonly<Record<string, string>>
  readonly cost: bigint
}

export interface CausalSlotDependency {
  readonly targetSlot: string
  readonly targetValue: string
  readonly prerequisiteSlot: string
  readonly prerequisiteValue: string
}

export interface DiscoveredSubgoalMilestone {
  readonly slot: string
  readonly value: string
  readonly predicate: (state: Readonly<Record<string, string>>) => boolean
}

export interface SubgoalDiscoveryResult {
  readonly status: 'discovered' | 'cyclic_dependency' | 'unreachable_goal'
  readonly milestones: readonly DiscoveredSubgoalMilestone[]
  readonly dependencies: readonly CausalSlotDependency[]
  readonly cycleSlots: readonly string[]
}

interface ParsedMilestoneNode {
  readonly key: string
  readonly slot: string
  readonly value: string
}

function encodeMilestoneKey(slot: string, value: string): string {
  return `${slot.length.toString()}:${slot}=${value}`
}

function makeMilestoneNode(slot: string, value: string): ParsedMilestoneNode {
  return {
    key: encodeMilestoneKey(slot, value),
    slot,
    value,
  }
}

function compareMilestoneNodes(left: ParsedMilestoneNode, right: ParsedMilestoneNode): number {
  const slotOrder = compareStringsLexicographically(left.slot, right.slot)
  if (slotOrder !== 0) return slotOrder
  return compareStringsLexicographically(left.value, right.value)
}

function compareDependencies(left: CausalSlotDependency, right: CausalSlotDependency): number {
  const targetSlotOrder = compareStringsLexicographically(left.targetSlot, right.targetSlot)
  if (targetSlotOrder !== 0) return targetSlotOrder
  const targetValueOrder = compareStringsLexicographically(left.targetValue, right.targetValue)
  if (targetValueOrder !== 0) return targetValueOrder
  const prerequisiteSlotOrder = compareStringsLexicographically(
    left.prerequisiteSlot,
    right.prerequisiteSlot,
  )
  if (prerequisiteSlotOrder !== 0) return prerequisiteSlotOrder
  return compareStringsLexicographically(left.prerequisiteValue, right.prerequisiteValue)
}

/**
 * Pure data-driven causal subgoal discovery from observed discrete slot transitions.
 *
 * 1. Detects slot flips and marks any slot flipped out of a non-initial value as clobbered
 *    (non-monotone), preventing transient or toggled distractor slots from becoming milestones.
 * 2. Intersects non-initial pre-state monotone slot values across every transition achieving
 *    each `(slot, value)` to infer necessary causal prerequisites.
 * 3. Runs deterministic backward reachability from `(goalSlot, goalValue)` followed by Kahn
 *    topological sorting, honestly returning `cyclic_dependency` or `unreachable_goal` on
 *    impossible domains and a transitive-reduced non-clobbering milestone chain on DAGs.
 */
export function discoverSlotUnlockSubgoals(
  transitions: readonly SlotTransitionRecord[],
  initialState: Readonly<Record<string, string>>,
  goalSlot: string,
  goalValue: string,
): SubgoalDiscoveryResult {
  if (goalSlot.length === 0) {
    throw new RangeError('goalSlot must be a non-empty string')
  }

  for (let index = 0; index < transitions.length; index += 1) {
    assertNonNegative(transitions[index]!.cost, `transitions[${index.toString()}].cost`)
  }

  if (initialState[goalSlot] === goalValue) {
    return {
      status: 'discovered',
      milestones: [
        {
          slot: goalSlot,
          value: goalValue,
          predicate: (state) => state[goalSlot] === goalValue,
        },
      ],
      dependencies: [],
      cycleSlots: [],
    }
  }

  const slotNameSet = new Set<string>(Object.keys(initialState))
  slotNameSet.add(goalSlot)
  for (let index = 0; index < transitions.length; index += 1) {
    const record = transitions[index]!
    const beforeKeys = Object.keys(record.before)
    for (let keyIndex = 0; keyIndex < beforeKeys.length; keyIndex += 1) {
      slotNameSet.add(beforeKeys[keyIndex]!)
    }
    const afterKeys = Object.keys(record.after)
    for (let keyIndex = 0; keyIndex < afterKeys.length; keyIndex += 1) {
      slotNameSet.add(afterKeys[keyIndex]!)
    }
  }
  const allSlots = Array.from(slotNameSet).sort(compareStringsLexicographically)

  const clobberedSlots = new Set<string>()
  const achievedTransitionsByKey = new Map<string, SlotTransitionRecord[]>()
  const nodeByKey = new Map<string, ParsedMilestoneNode>()

  for (let index = 0; index < transitions.length; index += 1) {
    const record = transitions[index]!
    for (let slotIndex = 0; slotIndex < allSlots.length; slotIndex += 1) {
      const slotName = allSlots[slotIndex]!
      const beforeValue = record.before[slotName]
      const afterValue = record.after[slotName]
      if (beforeValue === afterValue) {
        continue
      }
      const initialValue = initialState[slotName]
      if (beforeValue !== undefined && beforeValue !== initialValue) {
        clobberedSlots.add(slotName)
      }
      if (afterValue !== undefined && afterValue !== initialValue) {
        const node = makeMilestoneNode(slotName, afterValue)
        nodeByKey.set(node.key, node)
        const existing = achievedTransitionsByKey.get(node.key)
        if (existing === undefined) {
          achievedTransitionsByKey.set(node.key, [record])
        } else {
          existing.push(record)
        }
      }
    }
  }

  const goalNode = makeMilestoneNode(goalSlot, goalValue)
  nodeByKey.set(goalNode.key, goalNode)

  if (!achievedTransitionsByKey.has(goalNode.key)) {
    return {
      status: 'unreachable_goal',
      milestones: [],
      dependencies: [],
      cycleSlots: [],
    }
  }

  // Infer necessary monotone causal prerequisites by pre-state intersection per achieved node.
  const prerequisitesByNodeKey = new Map<string, ParsedMilestoneNode[]>()
  const sortedAchievedKeys = Array.from(achievedTransitionsByKey.keys()).sort((leftKey, rightKey) =>
    compareMilestoneNodes(nodeByKey.get(leftKey)!, nodeByKey.get(rightKey)!),
  )

  for (let nodeIndex = 0; nodeIndex < sortedAchievedKeys.length; nodeIndex += 1) {
    const targetKey = sortedAchievedKeys[nodeIndex]!
    const targetNode = nodeByKey.get(targetKey)!
    if (clobberedSlots.has(targetNode.slot) && targetNode.slot !== goalSlot) {
      continue
    }
    const achievingRecords = achievedTransitionsByKey.get(targetKey)!
    const inferredPrerequisites: ParsedMilestoneNode[] = []

    for (let slotIndex = 0; slotIndex < allSlots.length; slotIndex += 1) {
      const candidateSlot = allSlots[slotIndex]!
      if (candidateSlot === targetNode.slot) {
        continue
      }
      if (clobberedSlots.has(candidateSlot)) {
        continue
      }
      const firstPreValue = achievingRecords[0]!.before[candidateSlot]
      if (firstPreValue === undefined) {
        continue
      }
      if (firstPreValue === initialState[candidateSlot]) {
        continue
      }
      let unanimous = true
      for (let recordIndex = 1; recordIndex < achievingRecords.length; recordIndex += 1) {
        if (achievingRecords[recordIndex]!.before[candidateSlot] !== firstPreValue) {
          unanimous = false
          break
        }
      }
      if (unanimous) {
        const prerequisiteNode = makeMilestoneNode(candidateSlot, firstPreValue)
        nodeByKey.set(prerequisiteNode.key, prerequisiteNode)
        inferredPrerequisites.push(prerequisiteNode)
      }
    }

    inferredPrerequisites.sort(compareMilestoneNodes)
    prerequisitesByNodeKey.set(targetKey, inferredPrerequisites)
  }

  // Backward reachability from goalNode to collect the relevant causal subgraph.
  const relevantNodeKeys = new Set<string>([goalNode.key])
  const backwardQueue: string[] = [goalNode.key]
  let queueHead = 0

  while (queueHead < backwardQueue.length) {
    const currentKey = backwardQueue[queueHead]!
    queueHead += 1
    if (!achievedTransitionsByKey.has(currentKey)) {
      return {
        status: 'unreachable_goal',
        milestones: [],
        dependencies: [],
        cycleSlots: [],
      }
    }
    const prerequisiteNodes = prerequisitesByNodeKey.get(currentKey) ?? []
    for (let index = 0; index < prerequisiteNodes.length; index += 1) {
      const prerequisiteKey = prerequisiteNodes[index]!.key
      if (!relevantNodeKeys.has(prerequisiteKey)) {
        relevantNodeKeys.add(prerequisiteKey)
        backwardQueue.push(prerequisiteKey)
      }
    }
  }

  // Build deterministic adjacency structures strictly over relevantNodeKeys.
  const sortedRelevantKeys = Array.from(relevantNodeKeys).sort((leftKey, rightKey) =>
    compareMilestoneNodes(nodeByKey.get(leftKey)!, nodeByKey.get(rightKey)!),
  )
  const dependentsByKey = new Map<string, string[]>()
  const prerequisitesInSubgraphByKey = new Map<string, string[]>()
  const inDegreeByKey = new Map<string, number>()
  const allRelevantDependencies: CausalSlotDependency[] = []

  for (let index = 0; index < sortedRelevantKeys.length; index += 1) {
    const key = sortedRelevantKeys[index]!
    dependentsByKey.set(key, [])
    prerequisitesInSubgraphByKey.set(key, [])
    inDegreeByKey.set(key, 0)
  }

  for (let index = 0; index < sortedRelevantKeys.length; index += 1) {
    const targetKey = sortedRelevantKeys[index]!
    const targetNode = nodeByKey.get(targetKey)!
    const prerequisiteNodes = prerequisitesByNodeKey.get(targetKey) ?? []
    for (let prerequisiteIndex = 0; prerequisiteIndex < prerequisiteNodes.length; prerequisiteIndex += 1) {
      const prerequisiteNode = prerequisiteNodes[prerequisiteIndex]!
      if (!relevantNodeKeys.has(prerequisiteNode.key)) {
        continue
      }
      dependentsByKey.get(prerequisiteNode.key)!.push(targetKey)
      prerequisitesInSubgraphByKey.get(targetKey)!.push(prerequisiteNode.key)
      inDegreeByKey.set(targetKey, (inDegreeByKey.get(targetKey) ?? 0) + 1)
      allRelevantDependencies.push({
        targetSlot: targetNode.slot,
        targetValue: targetNode.value,
        prerequisiteSlot: prerequisiteNode.slot,
        prerequisiteValue: prerequisiteNode.value,
      })
    }
  }

  allRelevantDependencies.sort(compareDependencies)

  // Deterministic Kahn topological sort with lexicographic tie-breaking.
  const readyKeys: string[] = []
  for (let index = 0; index < sortedRelevantKeys.length; index += 1) {
    const key = sortedRelevantKeys[index]!
    if ((inDegreeByKey.get(key) ?? 0) === 0) {
      readyKeys.push(key)
    }
  }

  const orderedKeys: string[] = []
  while (readyKeys.length > 0) {
    readyKeys.sort((leftKey, rightKey) =>
      compareMilestoneNodes(nodeByKey.get(leftKey)!, nodeByKey.get(rightKey)!),
    )
    const currentKey = readyKeys.shift()!
    orderedKeys.push(currentKey)
    const dependents = dependentsByKey.get(currentKey) ?? []
    for (let index = 0; index < dependents.length; index += 1) {
      const dependentKey = dependents[index]!
      const nextDegree = (inDegreeByKey.get(dependentKey) ?? 0) - 1
      inDegreeByKey.set(dependentKey, nextDegree)
      if (nextDegree === 0) {
        readyKeys.push(dependentKey)
      }
    }
  }

  if (orderedKeys.length < relevantNodeKeys.size) {
    const orderedKeySet = new Set<string>(orderedKeys)
    const blockedKeys = new Set<string>()
    for (let index = 0; index < sortedRelevantKeys.length; index += 1) {
      const key = sortedRelevantKeys[index]!
      if (!orderedKeySet.has(key)) {
        blockedKeys.add(key)
      }
    }

    // Reverse Kahn pruning removes downstream sinks so cycleSlots isolates actual cycle members.
    let pruned = true
    while (pruned) {
      pruned = false
      const snapshot = Array.from(blockedKeys)
      for (let index = 0; index < snapshot.length; index += 1) {
        const key = snapshot[index]!
        const dependents = dependentsByKey.get(key) ?? []
        let hasBlockedDependent = false
        for (let depIndex = 0; depIndex < dependents.length; depIndex += 1) {
          if (blockedKeys.has(dependents[depIndex]!)) {
            hasBlockedDependent = true
            break
          }
        }
        if (!hasBlockedDependent) {
          blockedKeys.delete(key)
          pruned = true
        }
      }
    }

    const cycleSlotSet = new Set<string>()
    for (const key of blockedKeys) {
      cycleSlotSet.add(nodeByKey.get(key)!.slot)
    }
    const cycleSlots = Array.from(cycleSlotSet).sort(compareStringsLexicographically)

    return {
      status: 'cyclic_dependency',
      milestones: [],
      dependencies: allRelevantDependencies,
      cycleSlots,
    }
  }

  // Transitive reduction on the verified DAG: retain only direct (Hasse) causal prerequisites.
  const reachableFrom = new Map<string, Set<string>>()
  for (let index = orderedKeys.length - 1; index >= 0; index -= 1) {
    const key = orderedKeys[index]!
    const reachable = new Set<string>()
    const dependents = dependentsByKey.get(key) ?? []
    for (let depIndex = 0; depIndex < dependents.length; depIndex += 1) {
      const dependentKey = dependents[depIndex]!
      reachable.add(dependentKey)
      const transitive = reachableFrom.get(dependentKey)
      if (transitive !== undefined) {
        for (const downstreamKey of transitive) {
          reachable.add(downstreamKey)
        }
      }
    }
    reachableFrom.set(key, reachable)
  }

  const directDependencies: CausalSlotDependency[] = []
  for (let index = 0; index < orderedKeys.length; index += 1) {
    const targetKey = orderedKeys[index]!
    const targetNode = nodeByKey.get(targetKey)!
    const prerequisiteKeys = prerequisitesInSubgraphByKey.get(targetKey) ?? []
    for (let prerequisiteIndex = 0; prerequisiteIndex < prerequisiteKeys.length; prerequisiteIndex += 1) {
      const prerequisiteKey = prerequisiteKeys[prerequisiteIndex]!
      let isTransitive = false
      for (let otherIndex = 0; otherIndex < prerequisiteKeys.length; otherIndex += 1) {
        const intermediateKey = prerequisiteKeys[otherIndex]!
        if (intermediateKey === prerequisiteKey) {
          continue
        }
        if (reachableFrom.get(prerequisiteKey)?.has(intermediateKey)) {
          isTransitive = true
          break
        }
      }
      if (!isTransitive) {
        const prerequisiteNode = nodeByKey.get(prerequisiteKey)!
        directDependencies.push({
          targetSlot: targetNode.slot,
          targetValue: targetNode.value,
          prerequisiteSlot: prerequisiteNode.slot,
          prerequisiteValue: prerequisiteNode.value,
        })
      }
    }
  }
  directDependencies.sort(compareDependencies)

  const milestones: DiscoveredSubgoalMilestone[] = []
  for (let index = 0; index < orderedKeys.length; index += 1) {
    const node = nodeByKey.get(orderedKeys[index]!)!
    milestones.push({
      slot: node.slot,
      value: node.value,
      predicate: (state) => state[node.slot] === node.value,
    })
  }

  return {
    status: 'discovered',
    milestones,
    dependencies: directDependencies,
    cycleSlots: [],
  }
}

/**
 * Exact TypeScript mirror of Theorem 17 (`Link.hasUnlockCycle`):
 * returns `true` iff any slot in a functional prerequisite array enters a cycle
 * (failing to reach `undefined` within `prerequisites.length` backward steps).
 */
export function detectUnlockCycle(prerequisites: readonly (bigint | undefined)[]): boolean {
  const slotCount = BigInt(prerequisites.length)
  for (let index = 0; index < prerequisites.length; index += 1) {
    const prerequisite = prerequisites[index]
    if (prerequisite !== undefined && (prerequisite < 0n || prerequisite >= slotCount)) {
      throw new RangeError(
        `prerequisites[${index.toString()}] out of bounds [0, ${slotCount.toString()}) (got ${prerequisite.toString()})`,
      )
    }
  }

  for (let start = 0n; start < slotCount; start += 1n) {
    const visited = new Set<bigint>()
    let current: bigint | undefined = start
    let steps = 0n
    while (current !== undefined) {
      if (visited.has(current) || steps >= slotCount) {
        return true
      }
      visited.add(current)
      current = prerequisites[Number(current)]
      steps += 1n
    }
  }
  return false
}

export interface AutonomousTreeSearchResult {
  readonly discovery: SubgoalDiscoveryResult
  readonly discoveredStageDepths: readonly bigint[]
  readonly search: SubgoalChainResult<bigint, boolean>
}

function treeSlotName(stageIndex: bigint): string {
  return `stage_${stageIndex.toString()}`
}

function parseTreeStageIndex(slotName: string): bigint | undefined {
  if (!slotName.startsWith('stage_')) {
    return undefined
  }
  const suffix = slotName.slice('stage_'.length)
  if (suffix.length === 0) {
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

function encodeTreeSlots(stages: bigint, stageDepth: bigint, treeState: bigint): Record<string, string> {
  const slots: Record<string, string> = {}
  for (let stageIndex = 0n; stageIndex < stages; stageIndex += 1n) {
    const threshold = 1n << ((stageIndex + 1n) * stageDepth)
    slots[treeSlotName(stageIndex)] = treeState >= threshold ? '1' : '0'
  }
  return slots
}

/**
 * Exact TypeScript mirror of Theorem 16 (`Link.autonomousHierarchicalSolver`):
 * extracts the stage unlock chain purely from raw observed threshold-crossing transitions
 * via `discoverSlotUnlockSubgoals` (zero hand-supplied subgoal predicates), then executes
 * stage-by-stage FIFO BFS strictly over the discovered stage boundaries.
 */
export function runAutonomousHierarchicalTreeSearch(
  stages: bigint,
  stageDepth: bigint,
  fuelCap: bigint,
): AutonomousTreeSearchResult {
  if (stages < 2n) {
    throw new RangeError(`stages must be >= 2 (got ${stages.toString()})`)
  }
  if (stageDepth < 2n) {
    throw new RangeError(`stageDepth must be >= 2 (got ${stageDepth.toString()})`)
  }
  const totalDepth = stages * stageDepth
  if (totalDepth > 24n) {
    throw new RangeError(`stages * stageDepth must be <= 24 to stay bounded (got ${totalDepth.toString()})`)
  }
  assertNonNegative(fuelCap, 'fuelCap')

  const initialSlots = encodeTreeSlots(stages, stageDepth, 1n)
  const observedTransitions: SlotTransitionRecord[] = []
  for (let stageIndex = 0n; stageIndex < stages; stageIndex += 1n) {
    const boundaryDepth = (stageIndex + 1n) * stageDepth
    const beforeState = 1n << (boundaryDepth - 1n)
    const afterState = 1n << boundaryDepth
    observedTransitions.push({
      before: encodeTreeSlots(stages, stageDepth, beforeState),
      action: 'step_left',
      after: encodeTreeSlots(stages, stageDepth, afterState),
      cost: 1n,
    })
  }

  const goalSlot = treeSlotName(stages - 1n)
  const discovery = discoverSlotUnlockSubgoals(observedTransitions, initialSlots, goalSlot, '1')

  const finalThreshold = 1n << totalDepth
  const graph: DetActionGraph<bigint, boolean> = {
    next: (state, action) => (action ? 2n * state + 1n : 2n * state),
    cost: () => 1n,
  }
  const problem: DetProblem<bigint, boolean> = {
    graph,
    current: 1n,
    desired: (state) => state >= finalThreshold,
  }

  if (discovery.status !== 'discovered') {
    const execution = executeActions(problem, [])
    return {
      discovery,
      discoveredStageDepths: [],
      search: {
        solved: false,
        actions: [],
        execution,
        totalExpansions: 0n,
      },
    }
  }

  const discoveredStageDepths: bigint[] = []
  for (let index = 0; index < discovery.milestones.length; index += 1) {
    const stageIndex = parseTreeStageIndex(discovery.milestones[index]!.slot)
    if (stageIndex === undefined) {
      const execution = executeActions(problem, [])
      return {
        discovery,
        discoveredStageDepths: [],
        search: {
          solved: false,
          actions: [],
          execution,
          totalExpansions: 0n,
        },
      }
    }
    discoveredStageDepths.push((stageIndex + 1n) * stageDepth)
  }

  const chain: SubgoalStage<bigint, boolean>[] = []
  for (let index = 0; index < discoveredStageDepths.length; index += 1) {
    const startThreshold = index === 0 ? 1n : 1n << discoveredStageDepths[index - 1]!
    const nextThreshold = 1n << discoveredStageDepths[index]!
    chain.push({
      inStage: (state) => state >= startThreshold,
      bridge: (startState) => {
        const queue: Array<readonly [bigint, readonly boolean[]]> = [[startState, []]]
        let head = 0
        let expansions = 0n
        while (head < queue.length) {
          const entry = queue[head]!
          head += 1
          const [state, path] = entry
          if (state >= nextThreshold) {
            return { actions: path, expansions }
          }
          if (expansions >= fuelCap) {
            break
          }
          expansions += 1n
          queue.push([2n * state, [...path, false]])
          queue.push([2n * state + 1n, [...path, true]])
        }
        return { actions: [], expansions }
      },
    })
  }

  const search = solveViaSubgoalChain(problem, chain)
  return {
    discovery,
    discoveredStageDepths,
    search,
  }
}
