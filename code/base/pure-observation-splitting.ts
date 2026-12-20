/**
 * Pure-Observation Alias Disambiguation Without a State Oracle (Link Theory)
 *
 * Pure-discrete, 100% deterministic TypeScript runtime mirroring
 * `code/proof/Link/PureObservationSplitting.lean` (Theorems 18 and 19).
 *
 * Eliminates any dependency on hidden concrete-state encoders (`encodeState`) by
 * identifying states strictly through coarse observations augmented with active
 * finite action probes (`runObservationProbe`, `computeProbeSignature`).
 *
 * Scope & Assumptions:
 * - Active probe synthesis (`synthesizeDistinguishingProbe`), probe-signature evaluation
 *   (`computeProbeSignature`), and `witnessState` replay inside `PureObservationSplitter`
 *   require a pure, side-effect-free, resettable `step` simulator oracle on candidate
 *   states `S`.
 * - Counterfactual probe executions are NOT free and are executed outside the agent's
 *   live trajectory interaction step counter; every simulator `step` invocation triggered
 *   by probe synthesis or signature evaluation is explicitly metered through `onStepQuery`
 *   and accumulated in `PureObservationSplitter.totalProbeStepQueries`.
 * - Does not implement reset-free homing-sequence synthesis in irreversible physical
 *   worlds where running a probe permanently mutates the live world state.
 *
 * Strictly discrete `bigint` arithmetic: zero floats, zero PRNGs, zero `Math.*`,
 * zero wall-clock calls, zero `.js` import extensions.
 */

import type { DiscreteEnvironment } from './adaptive-intelligence'

/**
 * Single step observation atom in a pure-observation probe trace:
 * - `string`: encoded observable output from `system.encodeObservation(system.observe(state))`
 * - `null`: distinct out-of-band tag denoting an unavailable/blocked transition (never collides
 *   with any string observation, including literals such as `'__blocked__'` or `'null'`).
 */
export type ProbeObservationAtom = string | null

/** Pure-observation trace recorded along a finite action probe. */
export type ProbeResponse = readonly ProbeObservationAtom[]

function assertNonNegativeInteger(value: bigint, label: string): void {
  if (value < 0n) {
    throw new RangeError(`${label} must be non-negative (got ${value.toString()})`)
  }
}

function assertPositiveInteger(value: bigint, label: string): void {
  if (value < 1n) {
    throw new RangeError(`${label} must be >= 1 (got ${value.toString()})`)
  }
}

/**
 * Deterministic coarse-observation system interface for active probing.
 * Notice: deliberately exposes NO `encodeState` oracle anywhere in the type.
 */
export interface PureObservationProbeSystem<S, A, O> {
  readonly actions: readonly A[]
  readonly observe: (state: S) => O
  readonly encodeObservation: (observation: O) => string
  readonly encodeAction: (action: A) => string
  readonly step: (state: S, action: A) => { readonly nextState: S } | undefined
}

/**
 * Execute finite action probe `probe` from `state` and record strictly observable
 * encoded outputs `[obs(s0), obs(s1), ..., obs(sk)]` (with out-of-band `null` for
 * blocked/undefined transitions). Never inspects or returns `S`.
 * Invokes `onStepQuery` on every counterfactual `system.step` call.
 */
export function runObservationProbe<S, A, O>(
  system: PureObservationProbeSystem<S, A, O>,
  state: S,
  probe: readonly A[],
  onStepQuery?: () => void,
): ProbeResponse {
  const responses: ProbeObservationAtom[] = [system.encodeObservation(system.observe(state))]
  let currentState: S | undefined = state
  for (let index = 0; index < probe.length; index += 1) {
    if (currentState === undefined) {
      responses.push(null)
      continue
    }
    const action = probe[index]!
    if (onStepQuery !== undefined) {
      onStepQuery()
    }
    const outcome = system.step(currentState, action)
    if (outcome === undefined) {
      currentState = undefined
      responses.push(null)
      continue
    }
    currentState = outcome.nextState
    responses.push(system.encodeObservation(system.observe(currentState)))
  }
  return responses
}

/** Exact equality comparison between two pure-observation probe responses. */
export function areProbeResponsesEqual(
  firstResponse: ProbeResponse,
  secondResponse: ProbeResponse,
): boolean {
  if (firstResponse.length !== secondResponse.length) {
    return false
  }
  for (let index = 0; index < firstResponse.length; index += 1) {
    if (firstResponse[index] !== secondResponse[index]) {
      return false
    }
  }
  return true
}

/**
 * Compute strictly injective deterministic pure-observation signature over
 * `(coarseObservation, probeResponses)` via canonical structured JSON tuple encoding
 * (`JSON.stringify([coarseObservation, responses])`). Immune to delimiter collisions
 * and in-band sentinel collisions for all observation strings and `null` blocked tags.
 */
export function computeProbeSignature<S, A, O>(
  system: PureObservationProbeSystem<S, A, O>,
  state: S,
  probes: readonly (readonly A[])[],
  onStepQuery?: () => void,
): string {
  const coarseObservation = system.encodeObservation(system.observe(state))
  const responses: ProbeResponse[] = []
  for (let index = 0; index < probes.length; index += 1) {
    const probe = probes[index]!
    responses.push(runObservationProbe(system, state, probe, onStepQuery))
  }
  return JSON.stringify([coarseObservation, responses])
}

/**
 * Deterministic breadth-first search over finite action sequences up to `maxDepth`
 * (strictly bounded by `expansionLimit`, zero silent clamps) returning the shortest
 * action probe `A[]` whose pure-observation responses diverge between `stateA` and
 * `stateB`, or `undefined` if observationally indistinguishable within the depth and
 * expansion bounds. Invokes `onStepQuery` on every counterfactual `system.step` call.
 */
export function synthesizeDistinguishingProbe<S, A, O>(
  system: PureObservationProbeSystem<S, A, O>,
  stateA: S,
  stateB: S,
  maxDepth: bigint,
  expansionLimit = 4096n,
  onStepQuery?: () => void,
): readonly A[] | undefined {
  assertNonNegativeInteger(maxDepth, 'maxDepth')
  assertPositiveInteger(expansionLimit, 'expansionLimit')

  const initialObservationA = system.encodeObservation(system.observe(stateA))
  const initialObservationB = system.encodeObservation(system.observe(stateB))
  if (initialObservationA !== initialObservationB) {
    return []
  }
  if (maxDepth === 0n || system.actions.length === 0) {
    return undefined
  }

  interface FrontierNode {
    readonly currentA: S | undefined
    readonly currentB: S | undefined
    readonly probe: readonly A[]
    readonly depth: bigint
  }

  const queue: FrontierNode[] = [
    {
      currentA: stateA,
      currentB: stateB,
      probe: [],
      depth: 0n,
    },
  ]
  let queueHead = 0
  let expansions = 0n

  while (queueHead < queue.length && expansions < expansionLimit) {
    const node = queue[queueHead]!
    queueHead += 1
    if (node.depth >= maxDepth) {
      continue
    }
    expansions += 1n

    for (let actionIndex = 0; actionIndex < system.actions.length; actionIndex += 1) {
      const action = system.actions[actionIndex]!
      let outcomeA: { readonly nextState: S } | undefined
      if (node.currentA !== undefined) {
        if (onStepQuery !== undefined) {
          onStepQuery()
        }
        outcomeA = system.step(node.currentA, action)
      }
      let outcomeB: { readonly nextState: S } | undefined
      if (node.currentB !== undefined) {
        if (onStepQuery !== undefined) {
          onStepQuery()
        }
        outcomeB = system.step(node.currentB, action)
      }
      const nextA = outcomeA?.nextState
      const nextB = outcomeB?.nextState

      const observationA: ProbeObservationAtom =
        nextA === undefined ? null : system.encodeObservation(system.observe(nextA))
      const observationB: ProbeObservationAtom =
        nextB === undefined ? null : system.encodeObservation(system.observe(nextB))

      const candidateProbe: readonly A[] = [...node.probe, action]
      if (observationA !== observationB) {
        const responseA = runObservationProbe(system, stateA, candidateProbe, onStepQuery)
        const responseB = runObservationProbe(system, stateB, candidateProbe, onStepQuery)
        if (!areProbeResponsesEqual(responseA, responseB)) {
          return candidateProbe
        }
      }

      const nextDepth = node.depth + 1n
      if (nextDepth < maxDepth && (nextA !== undefined || nextB !== undefined)) {
        queue.push({
          currentA: nextA,
          currentB: nextB,
          probe: candidateProbe,
          depth: nextDepth,
        })
      }
    }
  }

  return undefined
}

export interface PureObservationSplitterConfiguration {
  readonly maxDepth?: bigint
  readonly expansionLimit?: bigint
  readonly maxProbesPerObservation?: bigint
}

export type SplitterObservationOutcome =
  | 'consistent'
  | 'alias_split'
  | 'shift_detected'
  | 'probe_capacity_reached'

type ProbeRegistrationStatus = 'added' | 'duplicate' | 'capacity_reached' | 'empty'

interface WitnessedTransition<S, A> {
  readonly witnessState: S
  readonly witnessNextState: S
  readonly action: A
  readonly coarseObservation: string
  readonly nextObservation: string
  readonly nextSignature: string
}

/**
 * Stateful online pure-observation splitter mapping coarse observations to active
 * distinguishing probe lists (`Map<string, A[][]>`). Refines aliased buckets strictly
 * by observable probe signatures with zero `encodeState` calls, meters every counterfactual
 * simulator `step` query in `totalProbeStepQueries`, and separates genuine world-rule
 * shifts (`'shift_detected'`) from saturated probe capacity (`'probe_capacity_reached'`).
 */
export class PureObservationSplitter<S, A, O> {
  private readonly system: PureObservationProbeSystem<S, A, O>
  private readonly maxDepth: bigint
  private readonly expansionLimit: bigint
  private readonly maxProbesPerObservation: bigint
  private readonly probesByCoarseObservation = new Map<string, A[][]>()
  private readonly probeKeysByCoarseObservation = new Map<string, Set<string>>()
  private readonly activeSignaturesByCoarseObservation = new Map<string, Set<string>>()
  private readonly observedTransitions = new Map<string, WitnessedTransition<S, A>>()

  public totalSplits = 0n
  public totalShiftDetections = 0n
  public totalProbeStepQueries = 0n
  public maxPartitionClasses = 0n

  private readonly recordStepQuery = (): void => {
    this.totalProbeStepQueries += 1n
  }

  constructor(
    system: PureObservationProbeSystem<S, A, O>,
    configuration: PureObservationSplitterConfiguration = {},
  ) {
    const maxDepth = configuration.maxDepth ?? 3n
    const expansionLimit = configuration.expansionLimit ?? 4096n
    const maxProbesPerObservation = configuration.maxProbesPerObservation ?? 32n
    assertPositiveInteger(maxDepth, 'configuration.maxDepth')
    assertPositiveInteger(expansionLimit, 'configuration.expansionLimit')
    assertPositiveInteger(maxProbesPerObservation, 'configuration.maxProbesPerObservation')
    this.system = system
    this.maxDepth = maxDepth
    this.expansionLimit = expansionLimit
    this.maxProbesPerObservation = maxProbesPerObservation
  }

  /** Total number of active probes stored across all coarse observation buckets. */
  public get probeLibrarySize(): bigint {
    let total = 0n
    for (const probes of this.probesByCoarseObservation.values()) {
      total += BigInt(probes.length)
    }
    return total
  }

  /** Current total number of distinct observable partition classes across all coarse observations. */
  public get currentPartitionClasses(): bigint {
    let total = 0n
    for (const signatures of this.activeSignaturesByCoarseObservation.values()) {
      total += BigInt(signatures.size)
    }
    return total
  }

  /** Read the active probe list currently attached to a coarse observation bucket. */
  public getProbesFor(coarseObservation: string): readonly (readonly A[])[] {
    return this.probesByCoarseObservation.get(coarseObservation) ?? []
  }

  private encodeProbeKey(probe: readonly A[]): string {
    const encodedActions: string[] = []
    for (let index = 0; index < probe.length; index += 1) {
      encodedActions.push(this.system.encodeAction(probe[index]!))
    }
    return JSON.stringify(encodedActions)
  }

  private encodeEdgeKey(signature: string, actionKey: string): string {
    return JSON.stringify([signature, actionKey])
  }

  private recordActiveSignature(coarseObservation: string, signature: string): void {
    let bucket = this.activeSignaturesByCoarseObservation.get(coarseObservation)
    if (bucket === undefined) {
      bucket = new Set<string>()
      this.activeSignaturesByCoarseObservation.set(coarseObservation, bucket)
    }
    bucket.add(signature)
    const activeCount = this.currentPartitionClasses
    if (activeCount > this.maxPartitionClasses) {
      this.maxPartitionClasses = activeCount
    }
  }

  private evaluateSignature(state: S): {
    readonly coarseObservation: string
    readonly signature: string
  } {
    const coarseObservation = this.system.encodeObservation(this.system.observe(state))
    const probes = this.probesByCoarseObservation.get(coarseObservation) ?? []
    const signature = computeProbeSignature(this.system, state, probes, this.recordStepQuery)
    return { coarseObservation, signature }
  }

  /** Compute the current pure-observation probe signature for `state` without reading state identity. */
  public signatureFor(state: S): string {
    const evaluated = this.evaluateSignature(state)
    this.recordActiveSignature(evaluated.coarseObservation, evaluated.signature)
    return evaluated.signature
  }

  private registerProbeInternal(
    coarseObservation: string,
    probe: readonly A[],
  ): ProbeRegistrationStatus {
    if (probe.length === 0) {
      return 'empty'
    }
    let probeKeys = this.probeKeysByCoarseObservation.get(coarseObservation)
    if (probeKeys === undefined) {
      probeKeys = new Set<string>()
      this.probeKeysByCoarseObservation.set(coarseObservation, probeKeys)
    }
    const probeKey = this.encodeProbeKey(probe)
    if (probeKeys.has(probeKey)) {
      return 'duplicate'
    }

    let probes = this.probesByCoarseObservation.get(coarseObservation)
    if (probes === undefined) {
      probes = []
      this.probesByCoarseObservation.set(coarseObservation, probes)
    }
    if (BigInt(probes.length) >= this.maxProbesPerObservation) {
      return 'capacity_reached'
    }

    probeKeys.add(probeKey)
    probes.push([...probe])
    this.totalSplits += 1n

    // Replace pre-split signatures in this coarse bucket and refresh all witnessed nextSignatures
    this.activeSignaturesByCoarseObservation.delete(coarseObservation)
    const previousEntries = Array.from(this.observedTransitions.values())
    this.observedTransitions.clear()
    for (let index = 0; index < previousEntries.length; index += 1) {
      const entry = previousEntries[index]!
      const updatedSignature = this.signatureFor(entry.witnessState)
      const updatedNextSignature = this.signatureFor(entry.witnessNextState)
      const actionKey = this.system.encodeAction(entry.action)
      this.observedTransitions.set(this.encodeEdgeKey(updatedSignature, actionKey), {
        witnessState: entry.witnessState,
        witnessNextState: entry.witnessNextState,
        action: entry.action,
        coarseObservation: entry.coarseObservation,
        nextObservation: entry.nextObservation,
        nextSignature: updatedNextSignature,
      })
    }
    return 'added'
  }

  /**
   * Register a non-empty distinguishing probe for `coarseObservation`, flushing stale
   * pre-split signatures for that bucket and re-indexing witnessed transitions.
   */
  public registerProbe(coarseObservation: string, probe: readonly A[]): boolean {
    return this.registerProbeInternal(coarseObservation, probe) === 'added'
  }

  /**
   * Attempt to synthesize and register a shortest pure-observation probe separating
   * two candidate states. Refuses to split if already separated or indistinguishable up to `maxDepth`.
   */
  public refinePair(stateA: S, stateB: S): readonly A[] | undefined {
    const coarseA = this.system.encodeObservation(this.system.observe(stateA))
    const coarseB = this.system.encodeObservation(this.system.observe(stateB))
    if (coarseA !== coarseB) {
      return undefined
    }
    if (this.signatureFor(stateA) !== this.signatureFor(stateB)) {
      return undefined
    }
    const probe = synthesizeDistinguishingProbe(
      this.system,
      stateA,
      stateB,
      this.maxDepth,
      this.expansionLimit,
      this.recordStepQuery,
    )
    if (probe === undefined || probe.length === 0) {
      return undefined
    }
    const status = this.registerProbeInternal(coarseA, probe)
    if (status !== 'added') {
      return undefined
    }
    this.signatureFor(stateA)
    this.signatureFor(stateB)
    return probe
  }

  /**
   * Process an observed live transition `(state, action) -> nextState`:
   * - Consistent with prior `(nextObservation, nextSignature)` -> `'consistent'`
   * - Contradiction with distinguishable active probe response and available probe capacity
   *   -> registers probe and returns `'alias_split'`
   * - Contradiction with distinguishable active probe response when `maxProbesPerObservation`
   *   is full -> returns `'probe_capacity_reached'` WITHOUT incrementing `totalShiftDetections`
   *   or wiping `observedTransitions`
   * - Contradiction with identical probe responses up to `maxDepth` -> refuses to split,
   *   clears stale `observedTransitions` and `activeSignaturesByCoarseObservation`, re-records
   *   fresh post-shift signatures, and returns `'shift_detected'`
   */
  public observeTransition(state: S, action: A, nextState: S): SplitterObservationOutcome {
    const evaluatedSource = this.evaluateSignature(state)
    const coarseObservation = evaluatedSource.coarseObservation
    const currentSignature = evaluatedSource.signature
    const actionKey = this.system.encodeAction(action)
    const evaluatedNext = this.evaluateSignature(nextState)
    const nextObservation = evaluatedNext.coarseObservation
    const nextSignature = evaluatedNext.signature

    const edgeKey = this.encodeEdgeKey(currentSignature, actionKey)
    const prior = this.observedTransitions.get(edgeKey)
    if (prior === undefined) {
      this.recordActiveSignature(coarseObservation, currentSignature)
      this.recordActiveSignature(nextObservation, nextSignature)
      this.observedTransitions.set(edgeKey, {
        witnessState: state,
        witnessNextState: nextState,
        action,
        coarseObservation,
        nextObservation,
        nextSignature,
      })
      return 'consistent'
    }

    if (prior.nextObservation === nextObservation && prior.nextSignature === nextSignature) {
      this.recordActiveSignature(coarseObservation, currentSignature)
      this.recordActiveSignature(nextObservation, nextSignature)
      return 'consistent'
    }

    // First test the immediate contradicting 1-step probe `[action]` in the current system
    const immediateProbe: readonly A[] = [action]
    const priorImmediateResponse = runObservationProbe(
      this.system,
      prior.witnessState,
      immediateProbe,
      this.recordStepQuery,
    )
    const currentImmediateResponse = runObservationProbe(
      this.system,
      state,
      immediateProbe,
      this.recordStepQuery,
    )

    let distinguishingProbe: readonly A[] | undefined
    if (!areProbeResponsesEqual(priorImmediateResponse, currentImmediateResponse)) {
      distinguishingProbe = immediateProbe
    } else {
      distinguishingProbe = synthesizeDistinguishingProbe(
        this.system,
        prior.witnessState,
        state,
        this.maxDepth,
        this.expansionLimit,
        this.recordStepQuery,
      )
    }

    if (distinguishingProbe !== undefined && distinguishingProbe.length > 0) {
      const registrationStatus = this.registerProbeInternal(coarseObservation, distinguishingProbe)
      if (registrationStatus === 'added') {
        this.signatureFor(prior.witnessState)
        const updatedSignature = this.signatureFor(state)
        const updatedNextSignature = this.signatureFor(nextState)
        this.observedTransitions.set(this.encodeEdgeKey(updatedSignature, actionKey), {
          witnessState: state,
          witnessNextState: nextState,
          action,
          coarseObservation,
          nextObservation,
          nextSignature: updatedNextSignature,
        })
        return 'alias_split'
      }
      if (registrationStatus === 'capacity_reached') {
        this.recordActiveSignature(coarseObservation, currentSignature)
        this.recordActiveSignature(nextObservation, nextSignature)
        return 'probe_capacity_reached'
      }
    }

    // Identical observable signatures up to `maxDepth` -> genuine rule shift: flush stale partition & expectations
    this.totalShiftDetections += 1n
    this.observedTransitions.clear()
    this.activeSignaturesByCoarseObservation.clear()
    this.recordActiveSignature(coarseObservation, currentSignature)
    this.recordActiveSignature(nextObservation, nextSignature)
    this.observedTransitions.set(edgeKey, {
      witnessState: state,
      witnessNextState: nextState,
      action,
      coarseObservation,
      nextObservation,
      nextSignature,
    })
    return 'shift_detected'
  }
}

/**
 * Wrap any `DiscreteEnvironment<S, A, O>` so that `encodeState(state)` is strictly
 * computed from `splitter.signatureFor(state)` (pure observation + active probes),
 * NEVER invoking `baseEnvironment.encodeState`.
 *
 * Scope & Assumptions:
 * - Requires `baseEnvironment.step` to be pure, side-effect-free, and resettable on
 *   candidate states `S` so `splitter` can execute counterfactual active probes and
 *   witness-state replays.
 * - Counterfactual probe step calls are executed outside the agent's live trajectory step
 *   budget and are transparently metered in `splitter.totalProbeStepQueries`.
 */
export function wrapEnvironmentWithPureObservationIdentity<S, A, O>(
  baseEnvironment: DiscreteEnvironment<S, A, O>,
  splitter: PureObservationSplitter<S, A, O>,
): DiscreteEnvironment<S, A, O> {
  return {
    actions: baseEnvironment.actions,
    observe: baseEnvironment.observe,
    encodeObservation: baseEnvironment.encodeObservation,
    encodeState: (state) => splitter.signatureFor(state),
    encodeAction: baseEnvironment.encodeAction,
    isViable: baseEnvironment.isViable,
    isActionSafe: baseEnvironment.isActionSafe,
    isGoal: baseEnvironment.isGoal,
    step: (state, action) => {
      const outcome = baseEnvironment.step(state, action)
      if (outcome !== undefined) {
        splitter.observeTransition(state, action, outcome.nextState)
      }
      return outcome
    },
  }
}
