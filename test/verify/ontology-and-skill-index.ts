/**
 * Standalone Pure-Discrete Mutated Verification Suite for:
 * From-Scratch Ontology & Type-Schema Invention, Closed-Loop Scientific Invariant Discovery,
 * and Sub-Linear Tropical Metric-Tree Skill Indexing / Global Refactoring / Distribution-Shift Eviction
 * (`code/science/ontology-and-skill-index.ts`).
 *
 * Strictly discrete and 100% deterministic:
 * - Zero float literals, zero Math.*, zero Float*Array, zero parseFloat, zero NaN/Infinity.
 * - Zero PRNGs/randomness, zero wall-clock calls, zero .localeCompare.
 */

import assert from 'node:assert/strict'
import { INF_COST, costEq, finiteCost, makeRatio } from '../../code/base/minimal-kernel'
import {
  OnlineSkillEvictor,
  ScientificInvariantEngine,
  TropicalSkillIndex,
  antiUnifySkillPrograms,
  bigintMod,
  buildCandidateInvariant,
  compileInvariantPruner,
  computeExactGf2NullspaceMasks,
  computeTropicalSkillDistance,
  createAsymmetricThreeVesselWorld,
  createMonotoneEnergyDrainWorld,
  createParityLockedFlipWorld,
  discoverAndCompileInvariants,
  evalSkillProgram,
  falsifyInvariantAdversarially,
  induceOntologyFromRawEpisodes,
  induceOntologyFromRawStreams,
  refactorSkillLibraryGlobally,
  runDistributionShiftEvictionBenchmark,
  runUnprunedBfsReachability,
  verifyFullAlphabetKraft,
  type ConcreteSkillDefinition,
  type EvictableSkillSpec,
  type IndexedSkill,
  type OpaqueDiscreteSystem,
  type SkillProgram,
} from '../../code/science/ontology-and-skill-index'

function verifyRawStreamOntologyAndSymmetries(): void {
  // 1. 6-channel permuted raw stream:
  //    ch0 = cyclic mod 7 counter (0..6 wrapping with +1)
  //    ch1 = coupled block member A (A + B = 30)
  //    ch2 = constant structure (42)
  //    ch3 = finite categorical enum ({100, 200, 300} toggling every 4 steps)
  //    ch4 = coupled block member B (30 - A)
  //    ch5 = monotone counter (0, 2, 4, ..., 2*t)
  const enumVals: readonly bigint[] = [100n, 200n, 300n]
  const stream6: (readonly bigint[])[] = []
  for (let t = 0; t < 48; t += 1) {
    const tBig = BigInt(t)
    const mod7 = tBig % 7n
    const a = 5n + ((tBig * 3n) % 19n)
    const b = 30n - a
    const cat = enumVals[Number((tBig / 4n) % 3n)]!
    const mono = tBig * 2n
    stream6.push(Object.freeze([mod7, a, 42n, cat, b, mono]))
  }

  const schema6 = induceOntologyFromRawStreams(stream6)
  assert.equal(schema6.channelCount, 6)
  assert.equal(schema6.schemaUpgradeAccepted, true, 'Structured 6-channel stream must accept MDL schema upgrade')
  assert.ok(schema6.compressionGainBits > 0n, 'Structured 6-channel stream must achieve strict MDL bit savings')
  assert.equal(schema6.schemaVersion, 1n)
  assert.equal(schema6.channels[0]!.domainKind, 'cyclic_modular', 'ch0 must be induced as cyclic_modular')
  assert.equal(schema6.channels[0]!.modularDomain?.modulus, 7n, 'ch0 must recover exact modulus 7n')
  assert.equal(schema6.channels[2]!.role, 'constant_structure', 'ch2 must be induced as constant_structure')
  assert.equal(schema6.channels[3]!.role, 'finite_categorical_enum', 'ch3 must be induced as finite_categorical_enum')
  assert.equal(schema6.channels[5]!.domainKind, 'monotone_counter', 'ch5 must be induced as monotone_counter')
  assert.equal(schema6.channels[1]!.role, 'coupled_relational_block', 'ch1 must join coupled block')
  assert.equal(schema6.channels[4]!.role, 'coupled_relational_block', 'ch4 must join coupled block')
  assert.equal(schema6.channels[1]!.blockId, schema6.channels[4]!.blockId)
  assert.ok(schema6.blocks.length >= 1)
  const abBlock = schema6.blocks.find(bk => bk.channels.includes(1) && bk.channels.includes(4))
  assert.ok(abBlock !== undefined, 'Must recover coupled relational block for (ch1, ch4)')
  assert.ok(abBlock.exactLinearLaws.length >= 1, 'Coupled block must recover exact linear conservation law')
  assert.equal(
    schema6.channels[1]!.eliminatedByBlockLaw || schema6.channels[4]!.eliminatedByBlockLaw,
    true,
    'Exact unit-weight linear law must eliminate one redundant coupled channel',
  )

  // 2. Unimodular triangular multi-law check on Chair C's 5-channel stream ensuring lossless back-substitution.
  //    5 channels: [c0, c1, c2, c3, c4] where:
  //      c2 = 2*k, c3 = 25 - c0 - k, c4 = 15 - c1 - k
  //    Exact integer nullspace has 2 laws:
  //      2*c0 + c2 + 2*c3 = 50  (|w[c2]| = 1, |w[c3]| = 2)
  //      2*c1 + c2 + 2*c4 = 30  (|w[c2]| = 1, |w[c4]| = 2)
  //    Non-unimodular determinant = 2 if both laws tried to eliminate; triangular unimodular gate
  //    must eliminate ONLY a lossless unimodular subset so reverse back-substitution is 100% exact!
  const chairCStream: (readonly bigint[])[] = []
  for (let t = 0; t < 36; t += 1) {
    const c0 = BigInt((t * 5 + 1) % 11)
    const c1 = BigInt((t * 3 + 2) % 13)
    const k = BigInt((t * 7 + 3) % 9)
    const c2 = 2n * k
    const c3 = 25n - c0 - k
    const c4 = 15n - c1 - k
    chairCStream.push(Object.freeze([c0, c1, c2, c3, c4]))
  }
  const chairCSchema = induceOntologyFromRawStreams(chairCStream)
  const chairCBlock = chairCSchema.blocks[0]
  assert.ok(chairCBlock !== undefined && chairCBlock.exactLinearLaws.length === 2)
  const chairCElimLaws = chairCBlock.exactLinearLaws.filter(l => l.eliminatedChannel !== null)
  assert.equal(
    chairCElimLaws.length,
    1,
    'Chair C non-unimodular det=2 pair must eliminate at most 1 channel to keep |det(W[:,E])|=1',
  )

  // Also test a 5-channel unimodular 2-law stream where BOTH laws safely eliminate via triangular back-substitution
  const unimodStream5: (readonly bigint[])[] = []
  for (let t = 0; t < 36; t += 1) {
    const x = BigInt((t * 5 + 1) % 11)
    const y = BigInt((t * 3 + 2) % 13)
    const z = BigInt((t * 7 + 4) % 9)
    const u = 40n - x - y
    const v = 50n - y - z
    unimodStream5.push(Object.freeze([x, y, z, u, v]))
  }
  const unimodSchema5 = induceOntologyFromRawStreams(unimodStream5)
  const uniLaws = unimodSchema5.blocks.flatMap(b => b.exactLinearLaws.filter(l => l.eliminatedChannel !== null))
  assert.equal(uniLaws.length, 2, 'Unimodular 5-channel 2-law system must eliminate 2 channels cleanly')

  // Verify exact integer lossless reverse back-substitution on EVERY frame for BOTH 5-channel streams
  const verifyLosslessBackSub = (
    frames: readonly (readonly bigint[])[],
    schema: ReturnType<typeof induceOntologyFromRawStreams>,
  ): void => {
    const elimLaws = schema.blocks.flatMap(b => b.exactLinearLaws.filter(l => l.eliminatedChannel !== null))
    const elimSet = new Set(elimLaws.map(l => l.eliminatedChannel!))
    for (const frame of frames) {
      const recon = new Map<number, bigint>()
      for (let c = 0; c < frame.length; c += 1) {
        if (!elimSet.has(c)) {
          recon.set(c, frame[c]!)
        }
      }
      // Solve in reverse elimination order (upper-triangular unimodular W[:, E])
      for (let idx = elimLaws.length - 1; idx >= 0; idx -= 1) {
        const law = elimLaws[idx]!
        const target = law.eliminatedChannel!
        let targetWeight = 0n
        let knownSum = 0n
        for (let k = 0; k < law.channels.length; k += 1) {
          const ch = law.channels[k]!
          const w = law.weights[k] ?? 0n
          if (w === 0n) {
            continue
          }
          if (ch === target) {
            targetWeight = w
          } else {
            const knownVal = recon.get(ch)
            assert.ok(knownVal !== undefined, `Channel c${ch} must already be known before reconstructing c${target}`)
            knownSum += w * knownVal
          }
        }
        assert.ok(
          targetWeight === 1n || targetWeight === -1n,
          `Unimodular pivot must be +-1, got ${targetWeight.toString()}`,
        )
        const solved = (law.constantValue - knownSum) * targetWeight
        assert.equal(solved, frame[target], `Back-substitution must losslessly reconstruct c${target}`)
        recon.set(target, solved)
      }
    }
  }
  verifyLosslessBackSub(chairCStream, chairCSchema)
  verifyLosslessBackSub(unimodStream5, unimodSchema5)

  // 3. Noise refusal on incompressible high-entropy deterministic stream
  const noiseStream: (readonly bigint[])[] = []
  let h0 = 13n
  let h1 = 97n
  for (let t = 0; t < 24; t += 1) {
    h0 = (h0 * 131n + 17n) % 4093n
    h1 = (h1 * 257n + 29n) % 4091n
    const v0 = (t & 1) === 0 ? h0 : -h0
    const v1 = (t & 1) === 1 ? h1 : -h1
    noiseStream.push(Object.freeze([v0, v1]))
  }
  const noiseSchema = induceOntologyFromRawStreams(noiseStream)
  assert.equal(
    noiseSchema.schemaUpgradeAccepted,
    false,
    'Incompressible high-entropy stream must refuse schema upgrade',
  )
  assert.equal(noiseSchema.schemaVersion, 0n)

  // 4. discoverPairwiseSymmetries: reject diagonal-only witnesses vs certify true symmetric orbits + orbit header non-regression
  const diagEpisodes: (readonly (readonly bigint[])[])[] = [
    [
      [0n, 0n],
      [1n, 1n],
      [2n, 2n],
      [3n, 3n],
      [4n, 4n],
    ],
  ]
  const diagSchema = induceOntologyFromRawEpisodes(diagEpisodes)
  assert.equal(
    diagSchema.symmetryGroup.certifiedTranspositions.length,
    0,
    'Diagonal-only witnesses (ch0 === ch1 everywhere) must NOT certify permutation symmetry',
  )
  assert.equal(diagSchema.symmetryGroup.orbits.length, 0)

  const symEpisodes: (readonly (readonly bigint[])[])[] = [
    [
      [100n, 200n],
      [100n, 300n],
      [200n, 300n],
      [300n, 300n],
      [300n, 100n],
      [200n, 100n],
    ],
    [
      [200n, 100n],
      [300n, 100n],
      [300n, 200n],
      [300n, 300n],
      [100n, 300n],
      [100n, 200n],
    ],
  ]
  const symSchema = induceOntologyFromRawEpisodes(symEpisodes)
  assert.ok(
    symSchema.symmetryGroup.certifiedTranspositions.length >= 1,
    'True non-diagonal commuting transitions must certify permutation equivariance',
  )
  assert.deepEqual(symSchema.symmetryGroup.orbits, [[0, 1]])
  assert.equal(symSchema.symmetryGroup.groupOrder, 2n)
  // Orbit header non-regression: sum of individual channel headers + stream + base header >= totalInducedBits
  const baseHeader =
    symSchema.channels.reduce((acc, ch) => acc + ch.schemaHeaderBits, 0n) +
    symSchema.encodedStreamBits
  assert.ok(
    symSchema.totalInducedBits <= symSchema.rawFlatBits,
    'Orbit header sharing must never regress total induced bits above raw flat bits',
  )
  assert.ok(
    symSchema.schemaHeaderBits <= baseHeader + 32n,
    'Orbit header accounting must never bloat header bits',
  )
}

function verifyScientificInvariantEngineAndSoundPruner(): void {
  // 1. delayed_gate_2000: bounded_verified stays strictly advisory, ZERO false INF_COST!
  const delayedGate2000: OpaqueDiscreteSystem = Object.freeze({
    name: 'delayed_gate_2000',
    dimension: 2,
    channelNames: Object.freeze(['tick', 'gate']),
    actions: Object.freeze(['advance']),
    initialStates: Object.freeze([Object.freeze([0n, 0n])]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      if (action !== 'advance') {
        return null
      }
      const tick = state[0] ?? 0n
      const gate = state[1] ?? 0n
      if (tick >= 2050n) {
        return null
      }
      const nextTick = tick + 1n
      const nextGate = nextTick >= 2000n ? 1n : gate
      return Object.freeze([nextTick, nextGate])
    },
  })
  const delayedRep = discoverAndCompileInvariants(delayedGate2000, {
    verificationStateBudget: 250n,
  })
  assert.equal(
    delayedRep.verifiedGlobalInvariants.some(v => v.verificationKind === 'bounded_verified'),
    true,
    'delayed_gate_2000 under budget 250 must only bounded_verify gate=const',
  )
  assert.equal(
    delayedRep.pruner.invariants.length,
    0,
    'Sound pruner must NOT promote bounded_verified laws into hard INF_COST sound laws',
  )
  const delayedCheck = delayedRep.pruner.canReachGoal([0n, 0n], [2010n, 1n])
  assert.equal(delayedCheck.reachable, true, 'delayed_gate_2000 must emit 0 false INF_COST on reachable goal')
  assert.equal(costEq(delayedCheck.costLowerBound, INF_COST), false)
  assert.ok((delayedCheck.advisoryWarnings?.length ?? 0) > 0, 'Bounded law must surface as advisory warning')

  // 2. unlock_step_10: 0 inadmissible overestimation under both bounded and exhaustive verification!
  const unlockStep10: OpaqueDiscreteSystem = Object.freeze({
    name: 'unlock_step_10',
    dimension: 2,
    channelNames: Object.freeze(['pos', 'unlocked']),
    actions: Object.freeze(['step1', 'warp5']),
    initialStates: Object.freeze([Object.freeze([0n, 0n])]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const pos = state[0] ?? 0n
      if (action === 'step1' && pos < 20n) {
        const np = pos + 1n
        return Object.freeze([np, np >= 10n ? 1n : 0n])
      }
      if (action === 'warp5' && pos >= 10n && pos <= 15n) {
        return Object.freeze([pos + 5n, 1n])
      }
      return null
    },
  })
  // True shortest path from [0, 0] to [20, 1] is 10 steps of +1 plus 2 steps of +5 = 12 steps!
  const unlockBounded = discoverAndCompileInvariants(unlockStep10, { verificationStateBudget: 8n })
  const unlockBoundedLb = unlockBounded.pruner.lowerBoundCost([0n, 0n], [20n, 1n])
  assert.equal(unlockBoundedLb.kind, 'finite')
  if (unlockBoundedLb.kind === 'finite') {
    assert.ok(unlockBoundedLb.value <= 12n, 'Bounded unlock_step_10 must produce 0 inadmissible overestimation')
  }
  const unlockExhaustive = discoverAndCompileInvariants(unlockStep10, { verificationStateBudget: 200n })
  const unlockExhLb = unlockExhaustive.pruner.lowerBoundCost([0n, 0n], [20n, 1n])
  assert.equal(unlockExhLb.kind, 'finite')
  if (unlockExhLb.kind === 'finite') {
    assert.ok(unlockExhLb.value <= 12n, 'Exhaustive unlock_step_10 lower bound must remain <= 12n')
  }

  // 3. Exhaustive O(1) unreachability pruner + foreign start safety on 3-Vessel Valve World
  const vesselWorld = createAsymmetricThreeVesselWorld()
  const vesselRep = discoverAndCompileInvariants(vesselWorld)
  assert.ok(vesselRep.verifiedGlobalInvariants.length >= 1)
  assert.ok(vesselRep.refutedConjectures.length >= 1, 'Shallow gate=const conjecture must be adversarially refuted')
  assert.ok(vesselRep.verifiedConditionalInvariants.length >= 1, 'Refuted gate=const must yield k=1 conditional laws')
  const vesselPrune = vesselRep.pruner.canReachGoal([24n, 0n, 0n, 0n], [10n, 10n, 5n, 0n])
  assert.equal(vesselPrune.reachable, false, '3-Vessel pruner must prove sum=25 unreachable in O(1)')
  assert.equal(costEq(vesselPrune.costLowerBound, INF_COST), true)
  assert.equal(vesselPrune.stepsUsed, 1n)
  const vesselBfs = runUnprunedBfsReachability(vesselWorld, [24n, 0n, 0n, 0n], [10n, 10n, 5n, 0n], 500n)
  assert.equal(vesselBfs.found, false)
  assert.equal(vesselBfs.stepsExpanded, 500n)

  // Foreign start outside verified reachable component (sum = 100 != 24) MUST stay strictly advisory!
  const foreignCheck = vesselRep.pruner.canReachGoal([100n, 0n, 0n, 0n], [99n, 0n, 0n, 0n])
  assert.equal(
    foreignCheck.reachable,
    true,
    'Foreign start outside verified reachable component must NOT emit hard INF_COST',
  )
  assert.equal(costEq(foreignCheck.costLowerBound, INF_COST), false)
  assert.ok((foreignCheck.advisoryWarnings?.length ?? 0) > 0)

  // 4. Exhaustive O(1) unreachability pruner on Parity-Locked Flip World + Monotone Energy Drain
  const parityWorld = createParityLockedFlipWorld()
  const parityRep = discoverAndCompileInvariants(parityWorld)
  const parityPrune = parityRep.pruner.canReachGoal([0n, 0n, 0n, 0n], [1n, 0n, 0n, 0n])
  assert.equal(parityPrune.reachable, false)
  assert.equal(costEq(parityPrune.costLowerBound, INF_COST), true)
  assert.equal(parityPrune.stepsUsed, 1n)
  const parityBfs = runUnprunedBfsReachability(parityWorld, [0n, 0n, 0n, 0n], [1n, 0n, 0n, 0n], 500n)
  assert.equal(parityBfs.found, false)
  assert.equal(parityBfs.stepsExpanded, 500n)

  const energyRep = discoverAndCompileInvariants(createMonotoneEnergyDrainWorld())
  const energyBack = energyRep.pruner.canReachGoal([12n, 0n, 0n], [14n, 0n, 0n])
  assert.equal(energyBack.reachable, false)
  assert.equal(costEq(energyBack.costLowerBound, INF_COST), true)

  // 5. mod5_world & mod7_world (exact integer Smith Normal Form modular parity discovery)
  const makeModWorld = (modulus: bigint, name: string): OpaqueDiscreteSystem =>
    Object.freeze({
      name,
      dimension: 3,
      channelNames: Object.freeze(['a', 'b', 'c']),
      actions: Object.freeze(['act_ab', 'act_bc', 'act_ca', 'jump_a']),
      initialStates: Object.freeze([Object.freeze([0n, 0n, 0n])]),
      step: (s: readonly bigint[], act: string): readonly bigint[] | null => {
        const a = s[0] ?? 0n
        const b = s[1] ?? 0n
        const c = s[2] ?? 0n
        const cap = modulus
        switch (act) {
          case 'act_ab':
            return Object.freeze([bigintMod(a + 2n, cap), bigintMod(b + (modulus - 2n), cap), c])
          case 'act_bc':
            return Object.freeze([a, bigintMod(b + 1n, cap), bigintMod(c + (modulus - 1n), cap)])
          case 'act_ca':
            return Object.freeze([bigintMod(a + (modulus - 1n), cap), b, bigintMod(c + 1n, cap)])
          case 'jump_a':
            return Object.freeze([bigintMod(a + modulus, cap * 2n), b, c])
          default:
            return null
        }
      },
    })

  const mod5Rep = discoverAndCompileInvariants(makeModWorld(5n, 'mod5_world'), {
    initialSampleTransitions: 40n,
    initialSampleMaxDepth: 4n,
    verificationStateBudget: 500n,
  })
  assert.equal(
    mod5Rep.verifiedGlobalInvariants.some(
      v => v.invariant.spec.kind === 'modular_parity' && v.invariant.spec.modulus === 5n,
    ),
    true,
    'SNF must discover exact mod-5 conservation law on mod5_world',
  )
  assert.equal(mod5Rep.pruner.canReachGoal([0n, 0n, 0n], [1n, 0n, 0n]).reachable, false)

  const mod7Rep = discoverAndCompileInvariants(makeModWorld(7n, 'mod7_world'), {
    initialSampleTransitions: 40n,
    initialSampleMaxDepth: 4n,
    verificationStateBudget: 500n,
  })
  assert.equal(
    mod7Rep.verifiedGlobalInvariants.some(
      v => v.invariant.spec.kind === 'modular_parity' && v.invariant.spec.modulus === 7n,
    ),
    true,
    'SNF must discover exact mod-7 conservation law on mod7_world',
  )
  assert.equal(mod7Rep.pruner.canReachGoal([0n, 0n, 0n], [1n, 0n, 0n]).reachable, false)

  // 6. xor10_world: exact O(dim^3) GF(2) elimination discovers 10-channel bitwise XOR conservation law
  //    Target parity mask: bits {0, 2, 5, 7, 9} -> every action flips an EVEN number of bits in that mask!
  const secretMask = (1n << 0n) | (1n << 2n) | (1n << 5n) | (1n << 7n) | (1n << 9n)
  const flipMasks: readonly bigint[] = [
    (1n << 0n) | (1n << 1n) | (1n << 2n), // hits {0,2} (2 bits) + {1}
    (1n << 2n) | (1n << 3n) | (1n << 5n), // hits {2,5} (2 bits) + {3}
    (1n << 5n) | (1n << 4n) | (1n << 7n), // hits {5,7} (2 bits) + {4}
    (1n << 7n) | (1n << 6n) | (1n << 9n), // hits {7,9} (2 bits) + {6}
    (1n << 0n) | (1n << 8n) | (1n << 9n), // hits {0,9} (2 bits) + {8}
    (1n << 1n) | (1n << 3n),
    (1n << 4n) | (1n << 6n),
    (1n << 6n) | (1n << 8n),
  ]
  const gf2Null = computeExactGf2NullspaceMasks(flipMasks, 10)
  assert.equal(gf2Null.includes(secretMask), true, 'GF(2) nullspace must recover exact 10-bit parity mask')

  const xor10World: OpaqueDiscreteSystem = Object.freeze({
    name: 'xor10_world',
    dimension: 10,
    actions: Object.freeze(flipMasks.map((_, i) => `flip_${i}`)),
    initialStates: Object.freeze([Object.freeze(Array.from({ length: 10 }, () => 0n))]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const idx = Number(action.slice('flip_'.length))
      const fm = flipMasks[idx]
      if (fm === undefined) {
        return null
      }
      const next: bigint[] = []
      for (let b = 0; b < 10; b += 1) {
        const bitFlip = ((fm >> BigInt(b)) & 1n) === 1n ? 1n : 0n
        next.push((state[b] ?? 0n) ^ bitFlip)
      }
      return Object.freeze(next)
    },
  })
  const xor10Rep = discoverAndCompileInvariants(xor10World, {
    initialSampleTransitions: 64n,
    initialSampleMaxDepth: 4n,
    verificationStateBudget: 1200n,
  })
  assert.equal(
    xor10Rep.verifiedGlobalInvariants.some(
      v => v.invariant.spec.kind === 'bitwise_xor_parity' && v.invariant.spec.mask === secretMask,
    ),
    true,
    'ScientificInvariantEngine must discover and verify exact 10-bit GF(2) XOR conservation law',
  )
  const oddTarget = Array.from({ length: 10 }, (_, b) => (b === 0 ? 1n : 0n))
  const xor10Prune = xor10Rep.pruner.canReachGoal(
    Array.from({ length: 10 }, () => 0n),
    oddTarget,
  )
  assert.equal(xor10Prune.reachable, false, 'xor10_world pruner must prove odd-parity target unreachable in O(1)')
  assert.equal(costEq(xor10Prune.costLowerBound, INF_COST), true)

  // 7. channel_eq guard refinement: vault stays conserved ONLY when mode === 1n,
  //    while mode in {0, 2, 3} violates vault conservation across all timer values (blocking le/ge/neq/mod2).
  const channelEqWorld: OpaqueDiscreteSystem = Object.freeze({
    name: 'channel_eq_guard_world',
    dimension: 3,
    channelNames: Object.freeze(['mode', 'timer', 'vault']),
    actions: Object.freeze(['tick', 'shift_mode', 'mutate_vault']),
    initialStates: Object.freeze([Object.freeze([1n, 0n, 10n])]),
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const mode = state[0] ?? 0n
      const timer = state[1] ?? 0n
      const vault = state[2] ?? 0n
      if (action === 'tick') {
        return Object.freeze([mode, (timer + 1n) % 4n, vault])
      }
      if (action === 'shift_mode') {
        if (mode === 1n && timer < 3n) {
          return null
        }
        return Object.freeze([(mode + 1n) % 4n, timer, vault])
      }
      if (action === 'mutate_vault') {
        if (mode === 1n) {
          return null
        }
        return Object.freeze([mode, timer, 10n + ((vault - 10n + 1n) % 2n)])
      }
      return null
    },
  })
  const engineEq = new ScientificInvariantEngine({
    initialSampleTransitions: 12n,
    initialSampleMaxDepth: 2n,
    verificationStateBudget: 400n,
  })
  const eqRep = engineEq.discoverAndCompile(channelEqWorld)
  assert.equal(
    eqRep.verifiedConditionalInvariants.some(
      v =>
        v.invariant.spec.kind === 'conditional_action_law' &&
        v.invariant.spec.guard !== null &&
        v.invariant.spec.guard.kind === 'channel_eq' &&
        v.invariant.spec.guard.channel === 0 &&
        v.invariant.spec.guard.value === 1n,
    ),
    true,
    'k=1 refinement must synthesize exact channel_eq guard (mode == 1)',
  )
}

function verifyTropicalSkillIndexAndRefactoring(): {
  readonly skillCount: number
  readonly queriesVerified: bigint
} {
  // 1. TropicalSkillIndex 1,024-skill exact bit-identical recall across symmetric L_inf, asym(7,2), asym(1,13)
  const skills1024: IndexedSkill<bigint>[] = []
  for (let i = 0; i < 1024; i += 1) {
    const b = BigInt(i)
    const sig: readonly bigint[] = Object.freeze([
      (b * 37n + 11n) % 251n,
      (b * 73n + 19n) % 257n,
      (b * 101n + 23n) % 263n,
      (b * 149n + 29n) % 269n,
    ])
    skills1024.push(
      Object.freeze({
        id: `sk_${i.toString().padStart(4, '0')}`,
        signature: sig,
        descriptionLength: 16n + (b % 9n),
        payload: b,
      }),
    )
  }
  const queries: (readonly bigint[])[] = []
  for (let q = 0; q < 32; q += 1) {
    const qb = BigInt(q)
    queries.push(
      Object.freeze([
        (qb * 53n + 7n) % 251n,
        (qb * 89n + 13n) % 257n,
        (qb * 127n + 3n) % 263n,
        (qb * 163n + 41n) % 269n,
      ]),
    )
  }

  const idxSym = new TropicalSkillIndex(skills1024, { metric: 'symmetric_linf', leafCapacity: 8 })
  const repSym = idxSym.verifyExactRecallAgainstBruteForce(queries, 5)
  assert.equal(repSym.recallExact, true, 'symmetric_linf must have 100% bit-identical recall')
  assert.ok(repSym.totalSubtreesPruned > 0n)
  assert.ok(repSym.totalTreeSkillsEvaluated < repSym.totalBruteForceEvaluated)

  const idxAsym72 = new TropicalSkillIndex(skills1024, {
    metric: 'tropical_asymmetric',
    asymmetricPosWeight: 7n,
    asymmetricNegWeight: 2n,
    leafCapacity: 8,
  })
  const repAsym72 = idxAsym72.verifyExactRecallAgainstBruteForce(queries, 5)
  assert.equal(repAsym72.recallExact, true, 'asym(7,2) must have 100% bit-identical recall')
  assert.ok(repAsym72.totalSubtreesPruned > 0n)
  assert.ok(repAsym72.totalTreeSkillsEvaluated < repAsym72.totalBruteForceEvaluated)

  const idxAsym113 = new TropicalSkillIndex(skills1024, {
    metric: 'tropical_asymmetric',
    asymmetricPosWeight: 1n,
    asymmetricNegWeight: 13n,
    leafCapacity: 8,
  })
  const repAsym113 = idxAsym113.verifyExactRecallAgainstBruteForce(queries, 5)
  assert.equal(repAsym113.recallExact, true, 'asym(1,13) must have 100% bit-identical recall')
  assert.ok(repAsym113.totalSubtreesPruned > 0n)
  assert.ok(repAsym113.totalTreeSkillsEvaluated < repAsym113.totalBruteForceEvaluated)

  // 2. antiUnifySkillPrograms fresh param slot offset (param(0) preserved, new slot uses param(1))
  const progWithParamA: SkillProgram = {
    kind: 'op',
    op: 'add',
    left: { kind: 'param', slot: 0 },
    right: { kind: 'const', value: 10n },
  }
  const progWithParamB: SkillProgram = {
    kind: 'op',
    op: 'add',
    left: { kind: 'param', slot: 0 },
    right: { kind: 'const', value: 25n },
  }
  const auOffset = antiUnifySkillPrograms([progWithParamA, progWithParamB])
  assert.equal(auOffset.compatible, true)
  assert.equal(auOffset.paramSlotOffset, 1, 'Fresh parameter must allocate above existing param(0)')
  assert.equal(auOffset.arity, 1)
  assert.ok(auOffset.template !== null && auOffset.template.kind === 'op')
  if (auOffset.template.kind === 'op') {
    assert.deepEqual(auOffset.template.left, { kind: 'param', slot: 0 })
    assert.deepEqual(auOffset.template.right, { kind: 'param', slot: 1 })
  }
  assert.equal(evalSkillProgram(auOffset.template, [], [7n, 10n]), 17n)
  assert.equal(evalSkillProgram(auOffset.template, [], [7n, 25n]), 32n)

  // 3. refactorSkillLibraryGlobally: strict MDL reduction + behavioral exactness + Kraft validity
  const testInputs: readonly (readonly bigint[])[] = [
    [0n, 1n],
    [3n, 5n],
    [11n, 7n],
    [-4n, 9n],
  ]
  const redundantLib: ConcreteSkillDefinition[] = []
  for (let k = 1; k <= 6; k += 1) {
    const kb = BigInt(k)
    redundantLib.push({
      id: `affine_shift_${k}`,
      program: {
        kind: 'op',
        op: 'add',
        left: {
          kind: 'op',
          op: 'mul',
          left: { kind: 'input', index: 0 },
          right: { kind: 'const', value: kb * 2n },
        },
        right: { kind: 'const', value: kb * 5n },
      },
    })
  }
  for (let k = 1; k <= 6; k += 1) {
    const kb = BigInt(k)
    redundantLib.push({
      id: `mod_clamp_${k}`,
      program: {
        kind: 'op',
        op: 'max',
        left: {
          kind: 'op',
          op: 'mod',
          left: { kind: 'input', index: 0 },
          right: { kind: 'const', value: kb + 3n },
        },
        right: { kind: 'input', index: 1 },
      },
    })
  }
  redundantLib.push({
    id: 'singleton_xor',
    program: {
      kind: 'op',
      op: 'xor',
      left: { kind: 'input', index: 0 },
      right: { kind: 'input', index: 1 },
    },
  })

  const refRep = refactorSkillLibraryGlobally(redundantLib, testInputs)
  assert.equal(refRep.strictMdlReduction, true, 'Redundant 12-skill library must strictly drop MDL bits')
  assert.ok(refRep.afterBits < refRep.beforeBits)
  assert.equal(refRep.collapsedFamilies.length, 2)
  assert.equal(refRep.kraftBefore.valid, true)
  assert.equal(refRep.kraftAfter.valid, true)
  assert.equal(refRep.behavioralPreservationVerified, true)

  // Strict MDL non-regression rollback on tiny 2-skill pair whose template header exceeds savings
  const tinyPair: ConcreteSkillDefinition[] = [
    { id: 'tiny_a', program: { kind: 'const', value: 1n } },
    { id: 'tiny_b', program: { kind: 'const', value: 2n } },
  ]
  const tinyRep = refactorSkillLibraryGlobally(tinyPair, testInputs)
  assert.ok(
    tinyRep.afterBits <= tinyRep.beforeBits,
    'Strict MDL non-regression rollback must prevent afterBits > beforeBits',
  )
  assert.equal(tinyRep.kraftAfter.valid, true)
  assert.equal(tinyRep.behavioralPreservationVerified, true)

  return { skillCount: skills1024.length, queriesVerified: BigInt(queries.length * 3) }
}

function verifyOnlineSkillEvictorAndColdRecall(): {
  readonly evictorCost: bigint
  readonly staticCost: bigint
  readonly fifoCost: bigint
} {
  // 1. Bounded shadow cap under 500 1-off noise tasks
  const noiseEvictor = new OnlineSkillEvictor({
    maxSkills: 4,
    maxDescriptionBits: 64n,
    maxShadowSkills: 10,
  })
  for (let t = 0; t < 500; t += 1) {
    noiseEvictor.observe({
      step: BigInt(t),
      skill: {
        id: `one_off_noise_${t}`,
        regimeTag: 'noise',
        descriptionBits: 16n,
        discoveryCost: 24n,
      },
      baseCost: 20n,
      reuseCost: 4n,
    })
  }
  const noiseSum = noiseEvictor.summary()
  assert.ok(
    noiseEvictor.shadowSize() <= 10 && (noiseSum.maxShadowSizeObserved ?? 0) <= 10,
    'Bounded shadow cap must stay <= maxShadowSkills across 500 1-off noise tasks',
  )
  assert.equal(noiseSum.activeSkillIds.length, 0, '1-off noise tasks must never promote into active library')
  assert.equal(noiseSum.capacityInvariantsHeld, true)

  // 2. L_cold TropicalSkillIndex demotion & zero-re-synthesis recall on A -> B -> A
  const abaEvictor = new OnlineSkillEvictor({
    maxSkills: 2,
    maxDescriptionBits: 32n,
    decayNum: 3n,
    decayDen: 4n,
    coldRecallCost: 0n,
  })
  const makeRegimeSkill = (id: string, tag: string, sig: readonly bigint[]): EvictableSkillSpec =>
    Object.freeze({
      id,
      regimeTag: tag,
      descriptionBits: 16n,
      discoveryCost: 24n,
      featureSignature: sig,
    })
  const skA0 = makeRegimeSkill('a0', 'A', [10n, 0n, 0n, 0n])
  const skA1 = makeRegimeSkill('a1', 'A', [20n, 0n, 0n, 0n])
  const skB0 = makeRegimeSkill('b0', 'B', [0n, 100n, 0n, 0n])
  const skB1 = makeRegimeSkill('b1', 'B', [0n, 200n, 0n, 0n])

  let step = 0n
  // Regime A: warm up and promote a0, a1
  for (let r = 0; r < 6; r += 1) {
    abaEvictor.observe({ step: step++, skill: skA0, baseCost: 20n, reuseCost: 4n })
    abaEvictor.observe({ step: step++, skill: skA1, baseCost: 20n, reuseCost: 4n })
  }
  assert.deepEqual(abaEvictor.summary().activeSkillIds, ['a0', 'a1'])

  // Regime B: sustained B causes eviction & demotion of a0, a1 into L_cold
  for (let r = 0; r < 14; r += 1) {
    abaEvictor.observe({ step: step++, skill: skB0, baseCost: 20n, reuseCost: 4n })
    abaEvictor.observe({ step: step++, skill: skB1, baseCost: 20n, reuseCost: 4n })
  }
  assert.deepEqual(abaEvictor.summary().activeSkillIds, ['b0', 'b1'])
  assert.equal(abaEvictor.coldArchiveSize(), 2, 'Evicted Regime-A skills must be archived in L_cold')
  const coldLookup = abaEvictor.recallFromColdArchive([10n, 0n, 0n, 0n], 1)
  assert.equal(coldLookup.matches.length, 1)
  assert.equal(coldLookup.matches[0]!.skill.id, 'a0', 'TropicalSkillIndex L_cold lookup must retrieve a0 exactly')
  assert.equal(coldLookup.matches[0]!.distance, 0n)

  // Return to Regime A: recall from L_cold with ZERO re-synthesis discoveryCost!
  let recalledZeroCost = false
  for (let r = 0; r < 14; r += 1) {
    const resA0 = abaEvictor.observe({ step: step++, skill: skA0, baseCost: 20n, reuseCost: 4n })
    if (resA0.recalledFromCold === true) {
      assert.equal(
        resA0.stepCost,
        20n,
        'Cold recall must pay zero re-synthesis discoveryCost (stepCost === baseCost)',
      )
      recalledZeroCost = true
    }
    abaEvictor.observe({ step: step++, skill: skA1, baseCost: 20n, reuseCost: 4n })
  }
  assert.equal(recalledZeroCost, true, 'Returning Regime A must recall dormant a0 directly from L_cold')
  assert.ok((abaEvictor.summary().totalColdRecalls ?? 0n) >= 1n)
  assert.equal(abaEvictor.summary().capacityInvariantsHeld, true)

  // 3. Full distribution shift eviction benchmark: evictor < static < fifo
  const bench = runDistributionShiftEvictionBenchmark()
  assert.equal(bench.evictorBeatsStatic, true)
  assert.equal(bench.evictorBeatsFifo, true)
  assert.ok(
    bench.evictor.totalCost < bench.staticNoEviction.totalCost &&
      bench.staticNoEviction.totalCost < bench.naiveFifo.totalCost,
    `Expected evictor (${bench.evictor.totalCost}) < static (${bench.staticNoEviction.totalCost}) < fifo (${bench.naiveFifo.totalCost})`,
  )
  assert.equal(bench.evictor.capacityInvariantsHeld, true)

  return {
    evictorCost: bench.evictor.totalCost,
    staticCost: bench.staticNoEviction.totalCost,
    fifoCost: bench.naiveFifo.totalCost,
  }
}

function verifyNegativeControlMutants(): { readonly killed: number; readonly total: number } {
  let killed = 0
  const total = 4

  // Mutant 1: Break 3-vessel mass conservation (+1n leak on pour_0_to_1) -> falsified by adversarial BFS
  const baseVessel = createAsymmetricThreeVesselWorld()
  const leakyVessel: OpaqueDiscreteSystem = Object.freeze({
    ...baseVessel,
    name: 'mutant_leaky_vessel',
    step: (state: readonly bigint[], action: string): readonly bigint[] | null => {
      const next = baseVessel.step(state, action)
      if (next === null) {
        return null
      }
      if (action === 'pour_0_to_1') {
        return Object.freeze([next[0]!, next[1]! + 1n, next[2]!, next[3]!])
      }
      return next
    },
  })
  const massLaw = buildCandidateInvariant({
    kind: 'linear_conservation',
    weights: [1n, 1n, 1n, 0n],
  })
  const falsified = falsifyInvariantAdversarially(leakyVessel, massLaw, 200n)
  assert.equal(falsified.falsified, true, 'Mutant 1: leaky conservation law must be adversarially falsified')
  assert.ok(falsified.counterexample !== null)
  killed += 1

  // Mutant 2: Over-packed Kraft codeword lengths violating full-alphabet Kraft sum (with stop token)
  const badKraft = verifyFullAlphabetKraft([1n, 1n], 1n)
  assert.equal(badKraft.valid, false, 'Mutant 2: Kraft sum 3/2 > 1 must fail closed')
  killed += 1

  // Mutant 3: Disable k=1 conditional refinement -> 0 conditional invariants recovered on 3-Vessel Valve
  const noRefine = discoverAndCompileInvariants(baseVessel, {
    enableConditionalRefinement: false,
  })
  assert.equal(
    noRefine.verifiedConditionalInvariants.length,
    0,
    'Mutant 3: disabling conditional refinement must yield 0 conditional laws',
  )
  killed += 1

  // Mutant 4: Asymmetric tropical distance sensitivity (direction swap changes distance strictly)
  const dForward = computeTropicalSkillDistance([0n, 10n], [5n, 10n], 'tropical_asymmetric', 7n, 2n)
  const dReverse = computeTropicalSkillDistance([5n, 10n], [0n, 10n], 'tropical_asymmetric', 7n, 2n)
  assert.equal(dForward, 35n)
  assert.equal(dReverse, 10n)
  assert.notEqual(dForward, dReverse, 'Mutant 4: directed tropical quasimetric must distinguish direction')
  killed += 1

  return { killed, total }
}

function main(): void {
  verifyRawStreamOntologyAndSymmetries()
  verifyScientificInvariantEngineAndSoundPruner()
  const idxInfo = verifyTropicalSkillIndexAndRefactoring()
  const evInfo = verifyOnlineSkillEvictorAndColdRecall()
  const mut = verifyNegativeControlMutants()

  // Also ensure compileInvariantPruner standalone call with empty invariants stays sound
  const emptyPruner = compileInvariantPruner([])
  assert.equal(emptyPruner.canReachGoal([0n], [1n]).reachable, true)
  assert.equal(costEq(emptyPruner.lowerBoundCost([0n], [1n]), finiteCost(0n)), true)
  assert.ok(makeRatio(1n, 2n).den === 2n)

  console.log(
    `PASS ontology-and-skill-index | skills=${idxInfo.skillCount} | queries=${idxInfo.queriesVerified.toString()}` +
      ` | shift_cost=${evInfo.evictorCost.toString()}<${evInfo.staticCost.toString()}<${evInfo.fifoCost.toString()}` +
      ` | mutants=${mut.killed}/${mut.total}`,
  )
}

main()
