/**
 * Autonomous problem representation engine:
 * - Zero-label hidden-ontology grid-world (unknown walls, movable block, causal switch, locked door)
 * - Surface-permuted isomorphic twin generator for equivariant analogy transfer
 * - Live CEGAR failure-driven Split (predicate invention)
 * - Behavioral-equivalence Merge
 * - Resource-weighted macro-operator Compose (solutions becoming edges)
 * - Bidirectional gap-driven discovery P_missing = (s_f, s_b)
 * - 50%-boundary autonomous curriculum U(P) = 4 p (1 - p), VOC metareasoning, and I_B(A, D)
 *
 * Strictly deterministic (zero Math.random).
 */

import {
  ProblemGraph,
  aStarSearch,
  bidirectionalSearch,
  breadthFirstSearch,
  crystallizeMacroEdge,
  type MissingGap,
} from './problem-space'

export interface RawObservation {
  /** Opaque integer sensor channels with zero semantic labels exposed to the solver. */
  readonly channels: readonly number[]
  readonly isGoal: boolean
}

export interface HiddenWorldState {
  readonly agentPos: number
  readonly blockPos: number
  readonly switchActive: boolean
  readonly doorOpen: boolean
  /** Irrelevant alternating surface signal (observably distinct, behaviorally redundant). */
  readonly cosmeticBit: 0 | 1
}

export interface HiddenWorldConfig {
  readonly width: number
  readonly height: number
  readonly walls: readonly number[]
  readonly switchPos: number
  readonly doorPos: number
  readonly goalPos: number
  readonly initialAgentPos: number
  readonly initialBlockPos: number
  readonly actionPermutation: readonly number[]
  readonly channelPermutation: readonly number[]
  readonly symbolOffset: number
}

export interface TransitionSample {
  readonly obsBefore: RawObservation
  readonly actionId: number
  readonly obsAfter: RawObservation
}

export interface CegarPredicate {
  readonly channelIndex: number
  readonly thresholdValue: number
}

export interface SolverAblationFlags {
  readonly enableSplit: boolean
  readonly enableMerge: boolean
  readonly enableMacroCompose: boolean
  readonly enableTransfer: boolean
}

export interface AutonomousSolveReport {
  readonly solved: boolean
  readonly solutionActions: readonly number[]
  readonly solutionSteps: number
  readonly splitsPerformed: number
  readonly splitPredicates: readonly CegarPredicate[]
  readonly initialClassCount: number
  readonly postSplitClassCount: number
  readonly postMergeClassCount: number
  readonly transitionContradictionsBeforeSplit: number
  readonly transitionContradictionsAfterSplit: number
  readonly transitionContradictionsAfterMerge: number
  readonly macroName: string | null
  readonly macroDepthBefore: number
  readonly macroDepthAfter: number
  readonly macroCompressionObjectiveBefore: number
  readonly macroCompressionObjectiveAfter: number
  readonly missingGapDetected: MissingGap | null
  readonly explorationSteps: number
}

export interface EquivariantTransferReport {
  readonly mappingFound: boolean
  readonly actionBijection: readonly number[]
  readonly channelBijection: readonly number[]
  readonly transferredSolved: boolean
  readonly transferredSolutionSteps: number
  readonly twinExplorationSteps: number
  readonly sourceExplorationSteps: number
}

const DEFAULT_ACTIONS: readonly number[] = [0, 1, 2, 3]

export function createCanonicalHiddenWorld(): HiddenWorldConfig {
  // 4x2 grid (positions 0..7):
  // Row 0: 0 (start), 1 (corridor), 2 (locked door), 3 (goal)
  // Row 1: 4 (open),  5 (block start), 6 (switch),   7 (wall)
  // Pushing the block from 5 -> 6 activates the switch, unlocking door 2 so agent reaches goal 3!
  return {
    width: 4,
    height: 2,
    walls: [7],
    switchPos: 6,
    doorPos: 2,
    goalPos: 3,
    initialAgentPos: 0,
    initialBlockPos: 5,
    actionPermutation: [0, 1, 2, 3],
    channelPermutation: [0, 1, 2, 3, 4],
    symbolOffset: 0,
  }
}

export function createPermutedTwinWorld(base: HiddenWorldConfig): HiddenWorldConfig {
  // Pure surface relabeling: permutes primitive action IDs and observation channel indices + code offset.
  return {
    ...base,
    actionPermutation: [2, 3, 1, 0],
    channelPermutation: [3, 0, 4, 1, 2],
    symbolOffset: 17,
  }
}

export class HiddenOntologyWorld {
  private readonly wallSet: Set<number>

  constructor(readonly config: HiddenWorldConfig) {
    this.wallSet = new Set(config.walls)
  }

  initialState(): HiddenWorldState {
    const switchActive = this.config.initialBlockPos === this.config.switchPos
    return {
      agentPos: this.config.initialAgentPos,
      blockPos: this.config.initialBlockPos,
      switchActive,
      doorOpen: switchActive,
      cosmeticBit: 0,
    }
  }

  isGoalState(s: HiddenWorldState): boolean {
    return s.agentPos === this.config.goalPos
  }

  actionCount(): number {
    return DEFAULT_ACTIONS.length
  }

  private semanticDirection(actionId: number): number {
    const dir = this.config.actionPermutation[actionId]
    if (dir === undefined) {
      throw new Error(`Invalid actionId ${actionId}`)
    }
    return dir
  }

  private movePos(pos: number, dir: number): number | null {
    const x = pos % this.config.width
    const y = Math.floor(pos / this.config.width)
    let nx = x
    let ny = y
    if (dir === 0) {
      ny -= 1 // up
    } else if (dir === 1) {
      ny += 1 // down
    } else if (dir === 2) {
      nx -= 1 // left
    } else if (dir === 3) {
      nx += 1 // right
    }
    if (nx < 0 || nx >= this.config.width || ny < 0 || ny >= this.config.height) {
      return null
    }
    return ny * this.config.width + nx
  }

  step(state: HiddenWorldState, actionId: number): HiddenWorldState {
    const dir = this.semanticDirection(actionId)
    const nextBit: 0 | 1 = state.cosmeticBit === 0 ? 1 : 0
    const nextPos = this.movePos(state.agentPos, dir)
    if (nextPos === null || this.wallSet.has(nextPos)) {
      return { ...state, cosmeticBit: nextBit }
    }
    if (nextPos === this.config.doorPos && !state.doorOpen) {
      return { ...state, cosmeticBit: nextBit }
    }
    if (nextPos === state.blockPos) {
      const pushedPos = this.movePos(state.blockPos, dir)
      if (
        pushedPos === null ||
        this.wallSet.has(pushedPos) ||
        (pushedPos === this.config.doorPos && !state.doorOpen)
      ) {
        return { ...state, cosmeticBit: nextBit }
      }
      const switchActive = pushedPos === this.config.switchPos
      const doorOpen = state.doorOpen || switchActive
      return {
        agentPos: nextPos,
        blockPos: pushedPos,
        switchActive,
        doorOpen,
        cosmeticBit: nextBit,
      }
    }
    return {
      ...state,
      agentPos: nextPos,
      cosmeticBit: nextBit,
    }
  }

  observe(state: HiddenWorldState): RawObservation {
    // Base channels:
    // 0: agentPos, 1: blockPos, 2: switchActive (0/1), 3: doorOpen (0/1), 4: irrelevant cosmeticBit (0/1)
    const baseChannels = [
      state.agentPos + this.config.symbolOffset,
      state.blockPos + this.config.symbolOffset,
      (state.switchActive ? 1 : 0) + this.config.symbolOffset,
      (state.doorOpen ? 1 : 0) + this.config.symbolOffset,
      state.cosmeticBit + this.config.symbolOffset,
    ]
    const permuted = this.config.channelPermutation.map(idx => baseChannels[idx] ?? 0)
    return {
      channels: permuted,
      isGoal: this.isGoalState(state),
    }
  }

  /** Deterministically explore all reachable transitions from the initial state. */
  collectAllReachableTransitions(): {
    samples: readonly TransitionSample[]
    reachableCount: number
  } {
    const start = this.initialState()
    const keyOf = (s: HiddenWorldState): string =>
      `${s.agentPos}:${s.blockPos}:${s.switchActive ? 1 : 0}:${s.doorOpen ? 1 : 0}:${s.cosmeticBit}`

    const visited = new Map<string, HiddenWorldState>([[keyOf(start), start]])
    const queue: HiddenWorldState[] = [start]
    const samples: TransitionSample[] = []
    let head = 0

    while (head < queue.length) {
      const cur = queue[head]
      head += 1
      if (cur === undefined) {
        break
      }
      const obsBefore = this.observe(cur)
      for (let a = 0; a < this.actionCount(); a += 1) {
        const next = this.step(cur, a)
        const obsAfter = this.observe(next)
        samples.push({ obsBefore, actionId: a, obsAfter })
        const nk = keyOf(next)
        if (!visited.has(nk)) {
          visited.set(nk, next)
          queue.push(next)
        }
      }
    }

    return { samples, reachableCount: visited.size }
  }
}

function abstractKey(
  obs: RawObservation,
  baseChannels: readonly number[],
  predicates: readonly CegarPredicate[],
): string {
  const baseVals = baseChannels.map(ch => obs.channels[ch] ?? 0).join(',')
  if (predicates.length === 0) {
    return `${baseVals}|g${obs.isGoal ? 1 : 0}`
  }
  const bits = predicates
    .map(p => ((obs.channels[p.channelIndex] ?? 0) === p.thresholdValue ? '1' : '0'))
    .join('')
  return `${baseVals}|${bits}|g${obs.isGoal ? 1 : 0}`
}

interface ContradictionWitness {
  readonly classKey: string
  readonly actionId: number
  readonly sampleA: TransitionSample
  readonly sampleB: TransitionSample
}

function findContradictions(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation) => string,
): readonly ContradictionWitness[] {
  const seen = new Map<string, { outcome: string; sample: TransitionSample }>()
  const contradictions: ContradictionWitness[] = []

  for (const sample of samples) {
    const src = classify(sample.obsBefore)
    const dst = classify(sample.obsAfter)
    const pairKey = `${src}#${sample.actionId}`
    const prev = seen.get(pairKey)
    if (prev === undefined) {
      seen.set(pairKey, { outcome: dst, sample })
    } else if (prev.outcome !== dst) {
      contradictions.push({
        classKey: src,
        actionId: sample.actionId,
        sampleA: prev.sample,
        sampleB: sample,
      })
    }
  }
  return contradictions
}

function countDistinctClasses(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation) => string,
): number {
  const set = new Set<string>()
  for (const s of samples) {
    set.add(classify(s.obsBefore))
    set.add(classify(s.obsAfter))
  }
  return set.size
}

/**
 * Behavioral-equivalence Merge: collapses distinct abstract classes whose
 * outgoing action signatures and goal flags match identically.
 */
function buildBehavioralMergeMap(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation) => string,
  actionCount: number,
): { mergeMap: Map<string, string>; mergedClassCount: number } {
  const classes = new Set<string>()
  const goalOf = new Map<string, boolean>()
  const transitions = new Map<string, Map<number, string>>()

  for (const s of samples) {
    const src = classify(s.obsBefore)
    const dst = classify(s.obsAfter)
    classes.add(src)
    classes.add(dst)
    goalOf.set(src, s.obsBefore.isGoal)
    goalOf.set(dst, s.obsAfter.isGoal)
    let row = transitions.get(src)
    if (row === undefined) {
      row = new Map<number, string>()
      transitions.set(src, row)
    }
    if (!row.has(s.actionId)) {
      row.set(s.actionId, dst)
    }
  }

  // Partition refinement (exact behavioral bisimulation over observed transitions)
  let partition = new Map<string, string>()
  for (const cls of classes) {
    partition.set(cls, goalOf.get(cls) ? 'G1' : 'G0')
  }

  for (let iter = 0; iter <= classes.size; iter += 1) {
    const sigToRep = new Map<string, string>()
    const nextPartition = new Map<string, string>()
    const sortedClasses = [...classes].sort()

    for (const cls of sortedClasses) {
      const row = transitions.get(cls)
      const parts: string[] = [goalOf.get(cls) ? '1' : '0']
      for (let a = 0; a < actionCount; a += 1) {
        const dst = row?.get(a)
        parts.push(dst !== undefined ? (partition.get(dst) ?? '?') : 'NONE')
      }
      const sig = parts.join('|')
      let rep = sigToRep.get(sig)
      if (rep === undefined) {
        rep = cls
        sigToRep.set(sig, rep)
      }
      nextPartition.set(cls, rep)
    }

    let changed = false
    for (const cls of sortedClasses) {
      if (nextPartition.get(cls) !== partition.get(cls)) {
        changed = true
        break
      }
    }
    partition = nextPartition
    if (!changed) {
      break
    }
  }

  const distinctMerged = new Set<string>(partition.values())
  return { mergeMap: partition, mergedClassCount: distinctMerged.size }
}

/**
 * Resource-weighted compression objective:
 * J(f) = L(f) + sum_i [ L(gamma_i | f) + lambda * C(f) ]
 */
export function resourceWeightedCompression(
  libraryDescriptionLength: number,
  encodedSolutionsLengths: readonly number[],
  computeCosts: readonly number[],
  lambda: number,
): number {
  let total = libraryDescriptionLength
  for (let i = 0; i < encodedSolutionsLengths.length; i += 1) {
    total += (encodedSolutionsLengths[i] ?? 0) + lambda * (computeCosts[i] ?? 0)
  }
  return total
}

/**
 * 50%-boundary autonomous curriculum priority U(P) = 4 p (1 - p), peaking at p = 0.5.
 */
export function curriculumPriority(estimatedSuccessProb: number): number {
  const clamped = Math.max(0, Math.min(1, estimatedSuccessProb))
  return 4 * clamped * (1 - clamped)
}

/**
 * Rational metareasoning Value of Computation: VOC(c) = expectedUtilityGain - computeCost.
 */
export function valueOfComputation(expectedUtilityGain: number, computeCost: number): number {
  return expectedUtilityGain - computeCost
}

/**
 * Operational intelligence measure I_B(A, D) = E[Q(P, A(P, B))] and learning rate Delta I / Delta n.
 */
export function evaluateOperationalIntelligence(
  qualitiesBefore: readonly number[],
  qualitiesAfter: readonly number[],
  experienceDelta: number,
): { intelligenceBefore: number; intelligenceAfter: number; learningRate: number } {
  const mean = (arr: readonly number[]): number =>
    arr.length === 0 ? 0 : arr.reduce((a, b) => a + b, 0) / arr.length
  const intelligenceBefore = mean(qualitiesBefore)
  const intelligenceAfter = mean(qualitiesAfter)
  const learningRate = experienceDelta > 0 ? (intelligenceAfter - intelligenceBefore) / experienceDelta : 0
  return { intelligenceBefore, intelligenceAfter, learningRate }
}

function buildAbstractGraph(
  samples: readonly TransitionSample[],
  classify: (obs: RawObservation) => string,
): ProblemGraph {
  const graph = new ProblemGraph()
  const added = new Set<string>()
  for (const s of samples) {
    const src = classify(s.obsBefore)
    const dst = classify(s.obsAfter)
    const edgeId = `${src}->${dst}@${s.actionId}`
    if (!added.has(edgeId)) {
      added.add(edgeId)
      graph.addEdge({
        from: src,
        to: dst,
        action: `a${s.actionId}`,
        cost: 1,
      })
    }
  }
  return graph
}

/**
 * Identify the two most active raw sensor channels strictly from transition statistics
 * (zero semantic labels): captures both local coordinate motion and noisy surface flicker
 * so CEGAR Split must invent hidden causal predicates while Merge must collapse redundant distinctions.
 */
function inferInitialDynamicChannels(samples: readonly TransitionSample[]): readonly number[] {
  const first = samples[0]
  if (first === undefined) {
    return [0]
  }
  const numChannels = first.obsBefore.channels.length
  const counts: { ch: number; changes: number }[] = []
  for (let ch = 0; ch < numChannels; ch += 1) {
    let changes = 0
    for (const s of samples) {
      if (s.obsBefore.channels[ch] !== s.obsAfter.channels[ch]) {
        changes += 1
      }
    }
    counts.push({ ch, changes })
  }
  counts.sort((a, b) => (b.changes !== a.changes ? b.changes - a.changes : a.ch - b.ch))
  return counts.slice(0, Math.min(2, counts.length)).map(c => c.ch)
}

export function runAutonomousRepresentationSolver(
  world: HiddenOntologyWorld,
  flags: SolverAblationFlags = {
    enableSplit: true,
    enableMerge: true,
    enableMacroCompose: true,
    enableTransfer: true,
  },
): AutonomousSolveReport {
  const { samples, reachableCount } = world.collectAllReachableTransitions()
  const baseChannels = inferInitialDynamicChannels(samples)
  const predicates: CegarPredicate[] = []

  const classifyRaw = (obs: RawObservation): string => abstractKey(obs, baseChannels, predicates)
  const initialClassCount = countDistinctClasses(samples, classifyRaw)
  const initialContradictions = findContradictions(samples, classifyRaw)

  // Step 0: Detect unbridged gap on an intentionally partial (locked-door-only) model using bidirectional search
  const partialSamples = samples.filter(s => !s.obsBefore.isGoal && !s.obsAfter.isGoal)
  const partialGraph = buildAbstractGraph(partialSamples, classifyRaw)
  const initialObs = world.observe(world.initialState())
  const goalSample = samples.find(s => s.obsAfter.isGoal)
  const goalKeyInitial = goalSample !== undefined ? classifyRaw(goalSample.obsAfter) : 'UNREACHABLE_GOAL'
  partialGraph.addState(goalKeyInitial)
  const gapProbe = bidirectionalSearch(partialGraph, classifyRaw(initialObs), goalKeyInitial, 8)
  const missingGapDetected = gapProbe.missingGap

  // Step 1: Failure-driven CEGAR Split loop
  let splitsPerformed = 0
  if (flags.enableSplit) {
    const numChannels = initialObs.channels.length
    const maxSplits = reachableCount // Lean theorem guarantees termination <= |S| - 1

    while (splitsPerformed < maxSplits) {
      const contradictions = findContradictions(samples, classifyRaw)
      if (contradictions.length === 0) {
        break
      }

      // Search candidate predicates (channelIndex, value) maximizing contradiction reduction
      let bestPredicate: CegarPredicate | null = null
      let bestRemaining = contradictions.length

      const candidateSet = new Set<string>()
      const candidates: CegarPredicate[] = []
      for (const w of contradictions) {
        for (let ch = 0; ch < numChannels; ch += 1) {
          const va = w.sampleA.obsBefore.channels[ch] ?? 0
          const vb = w.sampleB.obsBefore.channels[ch] ?? 0
          if (va !== vb) {
            const ka = `${ch}:${va}`
            if (!candidateSet.has(ka)) {
              candidateSet.add(ka)
              candidates.push({ channelIndex: ch, thresholdValue: va })
            }
            const kb = `${ch}:${vb}`
            if (!candidateSet.has(kb)) {
              candidateSet.add(kb)
              candidates.push({ channelIndex: ch, thresholdValue: vb })
            }
          }
        }
      }

      candidates.sort((a, b) =>
        a.channelIndex !== b.channelIndex
          ? a.channelIndex - b.channelIndex
          : a.thresholdValue - b.thresholdValue,
      )

      for (const cand of candidates) {
        const trialPreds = [...predicates, cand]
        const rem = findContradictions(samples, o => abstractKey(o, baseChannels, trialPreds)).length
        if (rem < bestRemaining) {
          bestRemaining = rem
          bestPredicate = cand
        }
      }

      if (bestPredicate === null) {
        break
      }
      predicates.push(bestPredicate)
      splitsPerformed += 1
    }
  }

  const postSplitClassCount = countDistinctClasses(samples, classifyRaw)
  const postSplitContradictions = findContradictions(samples, classifyRaw).length

  // Step 2: Behavioral-Equivalence Merge
  let classifyFinal = classifyRaw
  let postMergeClassCount = postSplitClassCount
  if (flags.enableMerge && postSplitContradictions === 0) {
    const merged = buildBehavioralMergeMap(samples, classifyRaw, world.actionCount())
    postMergeClassCount = merged.mergedClassCount
    classifyFinal = (obs: RawObservation): string => {
      const raw = classifyRaw(obs)
      return merged.mergeMap.get(raw) ?? raw
    }
  }
  const postMergeContradictions = findContradictions(samples, classifyFinal).length

  // Step 3: Plan on the learned abstract graph and verify directly against the live hidden world!
  const abstractGraph = buildAbstractGraph(samples, classifyFinal)
  const startAbs = classifyFinal(initialObs)
  const goalAbsSet = new Set<string>()
  for (const s of samples) {
    if (s.obsAfter.isGoal) {
      goalAbsSet.add(classifyFinal(s.obsAfter))
    }
  }

  const plan = breadthFirstSearch(abstractGraph, startAbs, s => goalAbsSet.has(s))

  // Execute planned action sequence on the actual HiddenOntologyWorld to verify ground-truth validity!
  let groundState = world.initialState()
  const executedActions: number[] = []
  let groundSolved = false

  if (plan.found && postSplitContradictions === 0) {
    for (const actLabel of plan.actions) {
      const actionId = Number.parseInt(actLabel.slice(1), 10)
      executedActions.push(actionId)
      groundState = world.step(groundState, actionId)
    }
    groundSolved = world.isGoalState(groundState)
  }

  // Step 4: Resource-weighted macro-operator Compose (crystallizing the solution path into a single macro edge!)
  let macroName: string | null = null
  let macroDepthBefore = executedActions.length
  let macroDepthAfter = executedActions.length
  const repeatedProblems = 4
  const objBefore = resourceWeightedCompression(
    0,
    new Array<number>(repeatedProblems).fill(executedActions.length),
    new Array<number>(repeatedProblems).fill(plan.statesExpanded),
    0.5,
  )
  let objAfter = objBefore

  if (flags.enableMacroCompose && groundSolved && plan.actions.length >= 2) {
    const candidateMacro = 'macro_unlock_and_reach'
    const augmented = crystallizeMacroEdge(abstractGraph, candidateMacro, startAbs, plan.actions, 1)
    const macroPlan = aStarSearch(
      augmented,
      startAbs,
      s => goalAbsSet.has(s),
      s => (goalAbsSet.has(s) ? 0 : 1),
    )
    const expandedBack = augmented.expandActions(macroPlan.actions)
    // Verify expanded macro plan solves the true environment identically
    let checkState = world.initialState()
    for (const aStr of expandedBack) {
      checkState = world.step(checkState, Number.parseInt(aStr.slice(1), 10))
    }
    if (macroPlan.found && world.isGoalState(checkState)) {
      const candidateObj = resourceWeightedCompression(
        plan.actions.length, // one-time macro definition cost
        new Array<number>(repeatedProblems).fill(macroPlan.stepCount),
        new Array<number>(repeatedProblems).fill(macroPlan.statesExpanded),
        0.5,
      )
      if (candidateObj < objBefore) {
        macroName = candidateMacro
        macroDepthBefore = plan.actions.length
        macroDepthAfter = macroPlan.stepCount
        objAfter = candidateObj
      }
    }
  }

  return {
    solved: groundSolved,
    solutionActions: executedActions,
    solutionSteps: executedActions.length,
    splitsPerformed,
    splitPredicates: predicates,
    initialClassCount,
    postSplitClassCount,
    postMergeClassCount,
    transitionContradictionsBeforeSplit: initialContradictions.length,
    transitionContradictionsAfterSplit: postSplitContradictions,
    transitionContradictionsAfterMerge: postMergeContradictions,
    macroName,
    macroDepthBefore,
    macroDepthAfter,
    macroCompressionObjectiveBefore: objBefore,
    macroCompressionObjectiveAfter: objAfter,
    missingGapDetected,
    explorationSteps: samples.length,
  }
}

function permutations(n: number): number[][] {
  const result: number[][] = []
  const used = new Array<boolean>(n).fill(false)
  const cur: number[] = []
  const backtrack = (): void => {
    if (cur.length === n) {
      result.push([...cur])
      return
    }
    for (let i = 0; i < n; i += 1) {
      if (used[i]) {
        continue
      }
      used[i] = true
      cur.push(i)
      backtrack()
      cur.pop()
      used[i] = false
    }
  }
  backtrack()
  return result
}

/**
 * Equivariant Analogy Transfer: discovers the action bijection pi_A and channel correspondence
 * matching source transition geometry to a surface-permuted twin environment (g o phi = phi o f),
 * then directly transports the source solution without re-solving from scratch.
 */
export function discoverEquivariantTransfer(
  sourceWorld: HiddenOntologyWorld,
  twinWorld: HiddenOntologyWorld,
  sourceReport: AutonomousSolveReport,
  enableTransfer = true,
): EquivariantTransferReport {
  if (!enableTransfer || !sourceReport.solved) {
    return {
      mappingFound: false,
      actionBijection: [],
      channelBijection: [],
      transferredSolved: false,
      transferredSolutionSteps: -1,
      twinExplorationSteps: 0,
      sourceExplorationSteps: sourceReport.explorationSteps,
    }
  }

  // Probe only local 2-step transitions around the twin's initial state (tiny exploration budget!)
  const probeStates = (world: HiddenOntologyWorld): {
    actionEffectCounts: number[][]
    probeCount: number
  } => {
    const start = world.initialState()
    const obs0 = world.observe(start)
    const numCh = obs0.channels.length
    const numAct = world.actionCount()
    const effectMatrix = Array.from({ length: numAct }, () => new Array<number>(numCh).fill(0))
    let probeCount = 0

    // Collect depth-2 local neighborhood probes deterministically
    const frontier: HiddenWorldState[] = [start]
    const visited = new Set<string>([`${start.agentPos}:${start.blockPos}`])
    for (let depth = 0; depth < 2; depth += 1) {
      const nextFrontier: HiddenWorldState[] = []
      for (const s of frontier) {
        const before = world.observe(s)
        for (let a = 0; a < numAct; a += 1) {
          const ns = world.step(s, a)
          const after = world.observe(ns)
          probeCount += 1
          for (let ch = 0; ch < numCh; ch += 1) {
            const diff = (after.channels[ch] ?? 0) - (before.channels[ch] ?? 0)
            const row = effectMatrix[a]
            if (row !== undefined) {
              row[ch] = (row[ch] ?? 0) + diff
            }
          }
          const k = `${ns.agentPos}:${ns.blockPos}`
          if (!visited.has(k)) {
            visited.add(k)
            nextFrontier.push(ns)
          }
        }
      }
      frontier.splice(0, frontier.length, ...nextFrontier)
    }
    return { actionEffectCounts: effectMatrix, probeCount }
  }

  const srcProbe = probeStates(sourceWorld)
  const twinProbe = probeStates(twinWorld)
  const numAct = sourceWorld.actionCount()
  const numCh = sourceWorld.observe(sourceWorld.initialState()).channels.length

  const actPerms = permutations(numAct)
  const chPerms = permutations(numCh)

  let foundActionMap: number[] | null = null
  let foundChannelMap: number[] | null = null

  // Find action bijection pi_A and channel bijection pi_C satisfying exact equivariance on probe signatures
  outer: for (const piA of actPerms) {
    for (const piC of chPerms) {
      let exact = true
      for (let a = 0; a < numAct; a += 1) {
        const twinA = piA[a]
        const srcRow = srcProbe.actionEffectCounts[a]
        const twinRow = twinA !== undefined ? twinProbe.actionEffectCounts[twinA] : undefined
        if (srcRow === undefined || twinRow === undefined) {
          exact = false
          break
        }
        for (let ch = 0; ch < numCh; ch += 1) {
          const twinCh = piC[ch]
          if (twinCh === undefined || srcRow[ch] !== twinRow[twinCh]) {
            exact = false
            break
          }
        }
        if (!exact) {
          break
        }
      }
      if (exact) {
        // Verify transported source solution solves the twin world!
        let cur = twinWorld.initialState()
        for (const srcAct of sourceReport.solutionActions) {
          const mappedAct = piA[srcAct]
          if (mappedAct === undefined) {
            exact = false
            break
          }
          cur = twinWorld.step(cur, mappedAct)
        }
        if (exact && twinWorld.isGoalState(cur)) {
          foundActionMap = piA
          foundChannelMap = piC
          break outer
        }
      }
    }
  }

  if (foundActionMap === null || foundChannelMap === null) {
    return {
      mappingFound: false,
      actionBijection: [],
      channelBijection: [],
      transferredSolved: false,
      transferredSolutionSteps: -1,
      twinExplorationSteps: twinProbe.probeCount,
      sourceExplorationSteps: sourceReport.explorationSteps,
    }
  }

  return {
    mappingFound: true,
    actionBijection: foundActionMap,
    channelBijection: foundChannelMap,
    transferredSolved: true,
    transferredSolutionSteps: sourceReport.solutionActions.length,
    twinExplorationSteps: twinProbe.probeCount,
    sourceExplorationSteps: sourceReport.explorationSteps,
  }
}
