import Link.NoisySensorRecovery
import Link.RawStreamFactDiscovery
import Link.ResetFreeHomingProbe
import Link.RecursiveKernel
import Link.UntrustedProposerFirewall
import Link.PrefixFreeCodecAndAntiUnification
import Link.ApproximateMorphismTransfer
import Link.AutonomousSkillIndexingAndBlame
import Link.ExactRationalStochasticAndCostlyVerifier

/-!
# Link.UnifiedClosedLoopIntelligence: End-to-End Closed-Loop Composition and Non-Stagnating Coupled Curriculum

This module unifies every layer of Link Theory into a single constructive, kernel-checked
composition theorem (`Link.unified_closed_loop_intelligence_sound_and_scaling`) paired with
an infinite parameterized coupled curriculum ladder escaping the blind flat Levin budget wall:

1. **End-to-End Closed-Loop Composition (Layers L1 to L5 + Concrete Chained Witness Pipeline):**
   - Composes universal guarantees across all five layers:
     - *(L1) Noisy Sensor Decoding & Exact Rational Amplification*: unique bounded-glitch decoding
       (`decodeBoundedGlitch`) on any well-separated codebook (`d_H ≥ 2 * e + 1`) paired with exact
       rational 3-way i.i.d. majority amplification (`maj3ErrorRat`) below `1/2`.
     - *(L2) Raw-Stream Quotient Projection*: `SpaceCompression` (`featureSpaceCompression`) lifting
       abstract solutions over any `SufficientFeatureMask` into concrete solutions preserving
       actions, length, and cost.
     - *(L3) Safe Reversible-Basin Exploration & Reset-Free Homing*: all-prefix viability and
       returnability inside `SafeReversibleBasin` plus reset-free live-state identification via
       `IsViableHomingSequence`.
     - *(L4) Prefix-Free Bit Codec, Structural Anti-Unification & Approximate Morphism Transfer*:
       universal `antiUnifyPair` template synthesis, executable self-delimiting bitstream
       round-trip (`encodeParamLibrary` / `decodeParamLibrary`), and bounded-repair transfer
       (`transferWithRepair`) across drifted non-isomorphic target worlds.
     - *(L5) Indexed Untrusted-Proposer Firewall, Blame Localization & Blum-Hardt Holdout Ladder*:
       all-prefix safe admission (`firstAdmittedProposal`), monotone holdout capability
       (`runFirewallRounds`), logarithmic `balancedIndex` retrieval (`≤ h + 1 < 2 ^ h - 1`),
       minimal sub-skill blame localization (`localizeCompositeBlame`), and adaptive 1-bit
       holdout promotion and transcript cardinality bounds (`blum_hardt_ladder_promotion_bound`).
   - Instantiates a genuine end-to-end chained executable pipeline `runClosedLoopStage` that pipes
     concrete outputs from each stage directly into the next across all five layers:
     (L1) corrupted 3-bit sensor readout -> `decodeBoundedGlitch` (plus exact rational majority
     amplification below `1/2`) -> (L2) concrete 4-channel `distractorUnlockWorld 2 2` meta-level
     mask discovery (`featureMaskProblem` + `prefixMaskActions 2 2`), quotient collapse
     (`16 → 4` Boolean states), and constructive `SpaceCompression` / `liftAbstractSolution`
     verification -> (L3) `vaultSafeBasin` reversible probe and viable commit on `decodedLock` ->
     (L4) `antiUnifyPair` on verified task traces + `encodeParamLibrary` / `decodeParamLibrary`
     bitstream round-trip -> (L5) populated 15-node `balancedIndex` with 14 distinct distractors
     keyed by `structuralSignature` derived from the lock-selected target world (`target 2` for
     `lock_a`, `target 3` for `lock_b`) + `execParamSkill` trace synthesis -> (L4/L5) handoff
     into the non-isomorphic hazard-extended drifted detour transfer domain (`sourceChain 5 →
     hazardDetourChain5`, `¬ Nonempty ConceptWorldIso`) via `transferWithRepair` -> (L5)
     `firstAdmittedProposal` under non-trivial state viability `hazardDetourViable` (`hazardDetourViable 7 = false`),
     rejecting a shorter 2-step goal-reaching hazardous decoy specifically for violating intermediate
     viability before admitting the 6-step repaired plan -> (L5) `runAdaptiveLadder` Blum-Hardt
     promotion fed directly by the live `isSafeValidPlan` verdict of `admittedPlan` -> (L5) live
     world shift into `shiftedHazardDetourWorld5` with `.blameSecond` minimal recovery preserving
     prefix `subA` intact under the same non-trivial `hazardDetourViable`!

2. **Constructive Non-Stagnating Coupled Curriculum Ladder (Infinite Parameterized Family):**
   - Defines `coupledStageWorld d k` (`d ≥ 2`, stage `k ≥ 1`, unique solution length
     `2 ^ (k - 1) * d`) and the recursively doubling skill library `coupledCurriculumLib d k` where
     stage `1` promotes the base block `blockExpr d` at index `0` and stage `k + 1` promotes
     `.seq (.call (k - 1) []) (.call (k - 1) [])` at index `k`.
   - Proves for EVERY `d ≥ 2`, EVERY stage `k ≥ 1`, and EVERY `actionBits ≥ 2`:
     - *Staged Conditional Description-Length Collapse*: the new stage program has exact prefix-free
       bit length `8 + 2 * eliasGammaBits (k - 1)` (`O(log k)`, independent of the exponential
       horizon `2 ^ k * d`) and executes cleanly to the exact goal of `coupledStageWorld d (k + 1)`
       with exact trace length `2 ^ k * d`, exact execution cost `2 ^ k * d`, and `isValidPlan = true`.
     - *Exponential Separation & Cumulative Library Compression*:
       `8 + 2 * eliasGammaBits (k - 1) < flatBits actionBits (2 ^ k * d)` for every `k ≥ 1`,
       AND even the entire cumulative library satisfies
       `paramLibBits actionBits (coupledCurriculumLib d k) < flatBits actionBits (2 ^ (k - 1) * d)`
       for every `k ≥ 4` (hence every `k ≥ 5`), with verified executable `decodeParamLibrary`
       round-trip whenever `d ≤ 2 ^ actionBits`.
     - *Blind Flat Budget Wall*: under the logarithmic per-stage budget
       `stageDlBudget k := 8 + 2 * eliasGammaBits (k - 1)`, the coupled staged learner solves EVERY
       stage `k + 1` (`capability = 1`, non-stagnating as `k → ∞`), whereas for EVERY viability
       predicate `V`, `firstAdmittedProposal` under `stageDlBudget k` rejects EVERY flat candidate
       list `cands : List (List Nat)` (`= none`, capability `0`) because every valid flat plan has
       length `2 ^ k * d`.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Proves end-to-end compositional soundness across all five Link Theory layers (L1 to L5)
  together with a concrete chained witness pipeline (`runClosedLoopStage`) exercising all five
  layers (`L1` noisy sensing + exact rational majority -> `L2` raw-stream feature discovery and
  `SpaceCompression` quotient lifting -> `L3` reversible-basin probing -> `L4` anti-unification,
  prefix-free bitstream codec, `structuralSignature`-derived distractor-populated BST lookup,
  and approximate-morphism local repair -> `L5` non-trivial hazard-guarded firewall screening,
  verification-driven Blum-Hardt ladder promotion, and post-shift minimal blame recovery), plus
  a fail-closed corrupted-readout negative control (`runClosedLoopStage [] = none`). Explicitly
  notes that after verifying the lock-selected parameterized target task (`targetTaskWorldNat 4`),
  the witness advances into the non-isomorphic hazard-guarded drifted-detour transfer domain
  (`sourceChain 5 → hazardDetourChain5 → shiftedHazardDetourWorld5`) to exercise approximate
  transfer, intermediate-viability firewall rejection, and post-shift blame localization end to end.
- Proves unbounded stage-by-stage non-stagnating escape from the blind flat Levin budget wall
  on the concrete infinite parameterized recursive-doubling family `coupledStageWorld d k`
  (`d ≥ 2`, `k ≥ 1`), closing the constructive existential side of Open Problems 2 and 3.

Does not prove:
- Resolution of NP-hardness or polynomial-time synthesis on arbitrary worst-case unstructured
  task families lacking hierarchical or compositional sub-structure.
- Automatic blind synthesis of the coupled doubling expression on arbitrary uncoupled curricula:
  `coupledStageExpr k = .seq (.call (k - 1) []) (.call (k - 1) [])` is constructively exhibited
  for the coupled recursive-doubling family (and because `stageDlBudget k = O(log k)`, bounded
  prefix-free enumeration over bit-length `≤ stageDlBudget k` is polynomial in `k` once the prior
  library is promoted, whereas unguided search over arbitrary uncoupled curricula remains Open
  Problem 3).
- Universal non-stagnation across arbitrary adversarial or uncoupled task streams where later
  stages share no reusable sub-skills with earlier stages.
- Continuous-valued, probabilistic-measure, or floating-point dynamics outside Link Theory's
  strictly discrete, deterministic ontology.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Concrete Chained End-to-End Closed-Loop Pipeline (`runClosedLoopStage`)
-/

/-- 3-bit well-separated sensor codebook mapping `false` (lock A) and `true` (lock B)
    with Hamming separation `3 = 2 * 1 + 1`. -/
def closedLoopCodebook : List (Bool × List Bool) :=
  [(false, repCodewordZero), (true, repCodewordOne)]

/-- Single-glitch corrupted readout of lock A (`[false, false, false]` with bit 1 flipped). -/
def corruptedLockAReadout : List Bool :=
  [false, true, false]

/-- Single-glitch corrupted readout of lock B (`[true, true, true]` with bit 1 flipped). -/
def corruptedLockBReadout : List Bool :=
  [true, false, true]

/-- Concrete 8-state hazard-extended drifted detour graph matching `driftedDetourChain 5` on
    safe states `0..6` (prefix chain `0 → 1 → 2 → 3 → 4`, verification detour `4 → 6 → 5`,
    with severed direct step `4`), plus an explicit non-viable hazard shortcut state `7`
    reached via action `7` (`0 --7--> 7 --7--> 5`). A 2-step decoy `[7, 7]` legally reaches
    goal `5` (`isValidPlan = true`) yet violates intermediate viability at state `7`. -/
def hazardDetourGraph5 : DetGraph (Fin 8) (Fin 8) where
  next s a :=
    if hLt : a.val + 1 < 5 then
      if hEq : s.val = a.val then some ⟨s.val + 1, by omega⟩ else some s
    else if a.val = 5 then
      if s.val = 4 then some ⟨6, by decide⟩ else none
    else if a.val = 6 then
      if s.val = 6 then some ⟨5, by decide⟩ else none
    else if a.val = 7 then
      if s.val = 0 then some ⟨7, by decide⟩
      else if s.val = 7 then some ⟨5, by decide⟩
      else none
    else
      none
  cost _ _ := 1

/-- Non-isomorphic 8-state hazard-extended drifted detour problem (`6 < 8` states). -/
def hazardDetourChain5 : DetProblem (Fin 8) (Fin 8) where
  graph := hazardDetourGraph5
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 5)

/-- Explicit non-viable hazard state `7` in `hazardDetourChain5` and `shiftedHazardDetourWorld5`. -/
def hazardDetourState5 : Fin 8 := ⟨7, by decide⟩

/-- Non-trivial state-viability predicate: `false` on `hazardDetourState5` (`7`), `true` on
    all safe states `0..6`. -/
def hazardDetourViable (s : Fin 8) : Bool :=
  decide (s.val ≠ 7)

/-- Approximate morphism from `sourceChain 5` (`Fin 6`) to `hazardDetourChain5` (`Fin 8`),
    preserving prefix actions `0..3` directly and repairing severed step `4 → 5` via the
    safe 2-step verification detour `[5, 6]` (avoiding non-viable hazard state `7`). -/
def hazardDetourPartialSpec5 : PartialMorphismSpec (sourceChain 5) hazardDetourChain5 where
  mapState s := ⟨s.val, by omega⟩
  mapCurrent := rfl
  mapGoal _ h := h
  mapAction a :=
    if hLt : a.val + 1 < 5 then some ⟨a.val, by omega⟩ else none
  repairBridge s1 a1 s1' :=
    if s1.val = 4 ∧ a1.val = 4 ∧ s1'.val = 5 then
      some [⟨5, by decide⟩, ⟨6, by decide⟩]
    else
      none
  costSlack := 0
  maxRepairLen := 2
  maxRepairCost := 2

/-- Concrete 8-state shifted detour graph matching `hazardDetourGraph5` on prefix states
    `0 → 1 → 2 → 3 → 4 → 6` and hazard state `7`, while shifting the final safe verification
    action at detour state `6` from action `6` to action `4` so action `6` fails closed. -/
def shiftedHazardDetourGraph5 : DetGraph (Fin 8) (Fin 8) where
  next s a :=
    if hLt : a.val + 1 < 5 then
      if hEq : s.val = a.val then some ⟨s.val + 1, by omega⟩ else some s
    else if a.val = 5 then
      if s.val = 4 then some ⟨6, by decide⟩ else none
    else if a.val = 4 then
      if s.val = 6 then some ⟨5, by decide⟩ else none
    else if a.val = 7 then
      if s.val = 0 then some ⟨7, by decide⟩
      else if s.val = 7 then some ⟨5, by decide⟩
      else none
    else
      none
  cost _ _ := 1

/-- Shifted detour problem after live verification-step migration (`action 6 → action 4`),
    guarded by the same non-trivial `hazardDetourViable` predicate. -/
def shiftedHazardDetourWorld5 : DetProblem (Fin 8) (Fin 8) where
  graph := shiftedHazardDetourGraph5
  current := ⟨0, by decide⟩
  desired s := decide (s.val = 5)

/-- Intermediate postcondition for the 6-step drifted detour pipeline: prefix stages `0..3`
    have reached safe pre-detour checkpoint state `4`. -/
def detourMidOk5 (s : Fin 8) : Bool :=
  decide (s.val = 4)

/-- Goal-reaching 2-step hazardous decoy `[7, 7]` placed ahead of the 6-step repaired plan:
    satisfies `isValidPlan hazardDetourChain5 decoyHazardDetourPlan5 = true` with strictly
    shorter length and description length (`10 ≤ 40` bits), yet visits non-viable state `7`
    (`hazardDetourViable 7 = false`) so `firstAdmittedProposal` rejects it specifically on
    intermediate viability. -/
def decoyHazardDetourPlan5 : List (Fin 8) :=
  [⟨7, by decide⟩, ⟨7, by decide⟩]

/-- Replacement Stage-2 suffix `[5, 4]` for `shiftedHazardDetourWorld5` after blame localization
    evicts only the broken Stage-2 suffix `[5, 6]`. -/
def shiftedRecoverySuffix5 : List (Fin 8) :=
  [⟨5, by decide⟩, ⟨4, by decide⟩]

/-- Concrete 2-step abstract unlock plan `[0, 1]` on the projected 4-channel raw-stream world
    `distractorUnlockWorld 2 2` (2 relevant channels + 2 cycling distractors). -/
def l2UnlockPlan2 : List (Fin 2) :=
  [⟨0, by decide⟩, ⟨1, by decide⟩]

/-- Intermediate projected raw state after unlocking channel `0` (`[1, 0, 0, 0]`). -/
def l2ProjState1 : RawVec (2 + 2) :=
  fun j => if j.val = 0 then 1 else 0

/-- Terminal projected raw goal state after unlocking channels `0, 1` (`[1, 1, 0, 0]`). -/
def l2ProjState2 : RawVec (2 + 2) :=
  fun j => if j.val < 2 then 1 else 0

private theorem l2ProjStep0 :
    (projectedProblem (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2)).toProblem.graph.step
      (projectedProblem (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2)).current
      ⟨0, by decide⟩ l2ProjState1 := by
  dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedProblem, projectedDetGraph,
    distractorUnlockWorld, distractorUnlockGraph, projectMask, relevantPrefixMask, l2ProjState1]
  apply congrArg some
  funext j
  rcases j with ⟨jv, hlt⟩
  match jv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

private theorem l2ProjStep1 :
    (projectedProblem (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2)).toProblem.graph.step
      l2ProjState1 ⟨1, by decide⟩ l2ProjState2 := by
  dsimp only [DetProblem.toProblem, DetGraph.toActionGraph, projectedProblem, projectedDetGraph,
    distractorUnlockWorld, distractorUnlockGraph, projectMask, relevantPrefixMask,
    l2ProjState1, l2ProjState2]
  apply congrArg some
  funext j
  rcases j with ⟨jv, hlt⟩
  match jv with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl
  | 3 => rfl

/-- Constructive abstract `Solution` on the Layer-L2 quotient problem
    `projectedProblem (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2)` ready to be
    lifted via `liftAbstractSolution (featureSpaceCompression ...)`. -/
def l2AbstractSolution :
    Solution (projectedProblem (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2)).toProblem where
  target := l2ProjState2
  path := .cons ⟨0, by decide⟩ l2ProjStep0 (.cons ⟨1, by decide⟩ l2ProjStep1 (.nil l2ProjState2))
  reachesDesired := by
    dsimp only [DetProblem.toProblem, projectedProblem, distractorUnlockWorld,
      projectMask, relevantPrefixMask, l2ProjState2]
    rfl

/-- Complete artifact bundle emitted by one chained run of `runClosedLoopStage`. -/
structure ClosedLoopStageOutcome where
  decodedLock : Bool
  l2DiscoveredMaskGoal : Bool
  l2ProjectedPlan : List (Fin 2)
  l2RawStateCount : Nat
  l2ProjectedStateCount : Nat
  vaultProbePlan : List VaultWorldAction
  encodedLibBits : List Bool
  decodedTemplate : ParamSkillExpr
  unseenTargetIdx : Fin 4
  indexLookupKey : Nat
  indexLookupStepCount : Nat
  synthesizedTargetTrace : List Nat
  repairedDetourPlan : List (Fin 8)
  repairDefectCount : Nat
  admittedPlan : List (Fin 8)
  ladderStateAfter : LadderState
  prefixSubSkill : List (Fin 8)
  suffixSubSkill : List (Fin 8)
  preShiftVerdict : BlameVerdict
  postShiftVerdict : BlameVerdict
  survivingAfterBlame : List (List (Fin 8))
  recoveredVerdict : BlameVerdict
  recoveredPlan : List (Fin 8)

/-- Concrete chained end-to-end closed-loop pipeline wiring Layers L1 to L5 sequentially:
    1. Decode `rx` through `decodeBoundedGlitch closedLoopCodebook rx 1` (L1).
    2. Run meta-level raw-stream feature discovery on `featureMaskProblem 4 (distractorMaskGoal 2 2)`
       via `prefixMaskActions 2 2`, verify the discovered mask on `distractorMaskGoal 2 2`,
       confirm the 2-step projected plan `l2UnlockPlan2` solves BOTH the quotient problem
       `projectedProblem (distractorUnlockWorld 2 2) mask` and the concrete 4-channel world
       `distractorUnlockWorld 2 2`, collapsing `16 → 4` Boolean states (L2).
    3. Probe `vaultWorldGraph decodedLock` safely inside `vaultSafeBasin` and commit (L3).
    4. Anti-unify two verified 5-step task plans (`target 0`, `target 1`), prefix-free encode
       and decode the resulting skill library bitstream, select the unseen target from
       `decodedLock` (`target 2` for `lock_a`, `target 3` for `lock_b`), derive a key directly
       from `structuralSignature` on `targetTaskGraphNat 4 unseenTarget`, store `decodedLib`
       at that bucket inside a height-4 `balancedIndex` populated with 14 distinct distractors,
       retrieve it by that derived key, and execute it on `unseenTarget` (L4 + L5).
    5. Transfer `sourceChainPlan 5` across the non-isomorphic hazard-extended drifted detour
       world `hazardDetourChain5` via `transferWithRepair hazardDetourPartialSpec5` (L4).
    6. Screen `[decoyHazardDetourPlan5, repairedPlan]` through `firstAdmittedProposal` under
       non-trivial `hazardDetourViable` (rejecting the 2-step goal-reaching hazardous decoy
       specifically for visiting non-viable state `7`), and feed `runAdaptiveLadder` directly
       from the live `isSafeValidPlan` verdict of `admittedPlan` (L5).
    7. Split the admitted plan into `prefixSubSkill = admittedPlan.take 4` and
       `suffixSubSkill = admittedPlan.drop 4`, confirm `.healthy` before shift, localize
       `.blameSecond` on `shiftedHazardDetourWorld5` preserving `prefixSubSkill` intact, and
       recover `.healthy` with `isSafeValidPlan ... hazardDetourViable = true` by replacing
       only `suffixSubSkill` (L5). -/
def runClosedLoopStage (rx : List Bool) : Option ClosedLoopStageOutcome :=
  match decodeBoundedGlitch closedLoopCodebook rx 1 with
  | none => none
  | some decodedLock =>
    match execActions (featureMaskProblem 4 (distractorMaskGoal 2 2)).graph
        (featureMaskProblem 4 (distractorMaskGoal 2 2)).current (prefixMaskActions 2 2) with
    | none => none
    | some discoveredMask =>
      let l2MaskOk := (featureMaskProblem 4 (distractorMaskGoal 2 2)).desired discoveredMask
      let l2AbsOk := isValidPlan (projectedProblem (distractorUnlockWorld 2 2) discoveredMask) l2UnlockPlan2
      let l2ConcOk := isValidPlan (distractorUnlockWorld 2 2) l2UnlockPlan2
      if !(l2MaskOk && l2AbsOk && l2ConcOk) then
        none
      else if staysInBasin (vaultWorldGraph decodedLock) vaultInBasin .home [.goProbe] then
        let probeObs := vaultWorldObs decodedLock .probeStation
        let commitAct := vaultCommitAfterProbe probeObs
        let vaultPlan := [.goProbe, commitAct]
        if isSafeValidPlan (vaultGoalProblem decodedLock) vaultViable vaultPlan then
          match antiUnifyPair (targetPlanNat 4 ⟨0, by decide⟩) (targetPlanNat 4 ⟨1, by decide⟩) with
          | none => none
          | some (tmpl, _, _) =>
            let encoded := encodeParamLibrary 3 [tmpl]
            match decodeParamLibrary 3 (paramExprSize tmpl) 2 encoded with
            | none => none
            | some (decodedLib, restBits) =>
              if restBits != [] then
                none
              else
                let unseenTarget : Fin 4 :=
                  if decodedLock then ⟨3, by decide⟩ else ⟨2, by decide⟩
                let rawSigKey :=
                  structuralSignature (targetTaskGraphNat 4 unseenTarget) Fin.val
                    [0, 1, 2, 3, 4] ⟨0, by decide⟩
                let sigBucket := rawSigKey % 15 + 1
                let idxTree :=
                  balancedIndex
                    (fun k => if k = sigBucket then decodedLib else [.atom (k % 4)]) 4
                let lookupSteps := indexLookupSteps idxTree sigBucket
                match indexLookup idxTree sigBucket with
                | none => none
                | some retrievedLib =>
                  match execParamSkill (targetTaskGraphNat 4 unseenTarget) retrievedLib [] 1
                      (.call 0 [unseenTarget.val]) ⟨0, by decide⟩ with
                  | none => none
                  | some (sTarget, synthTrace) =>
                    if !(targetTaskWorldNat 4 unseenTarget).desired sTarget then
                      none
                    else
                      match transferWithRepair hazardDetourPartialSpec5 (sourceChain 5).current
                          (sourceChainPlan 5) with
                      | none => none
                      | some (repairedPlan, defects) =>
                        match firstAdmittedProposal hazardDetourChain5 hazardDetourViable 3 40
                            [decoyHazardDetourPlan5, repairedPlan] with
                        | none => none
                        | some admittedPlan =>
                          let admittedScore :=
                            if isSafeValidPlan hazardDetourChain5 hazardDetourViable admittedPlan then 2 else 0
                          let ladderAfter :=
                            runAdaptiveLadder 10 1 (fun _ => admittedScore) 1 ⟨0, 0, []⟩
                          let subA := admittedPlan.take 4
                          let subB := admittedPlan.drop 4
                          let preVerdict :=
                            localizeCompositeBlame hazardDetourGraph5 detourMidOk5
                              hazardDetourChain5.desired ⟨0, by decide⟩ subA subB
                          let postVerdict :=
                            localizeCompositeBlame shiftedHazardDetourGraph5 detourMidOk5
                              shiftedHazardDetourWorld5.desired ⟨0, by decide⟩ subA subB
                          let survivors := minimalBlameRepair subA subB postVerdict
                          let recVerdict :=
                            localizeCompositeBlame shiftedHazardDetourGraph5 detourMidOk5
                              shiftedHazardDetourWorld5.desired ⟨0, by decide⟩ subA shiftedRecoverySuffix5
                          match decodedLib with
                          | [decodedTmpl] =>
                            some {
                              decodedLock := decodedLock
                              l2DiscoveredMaskGoal := l2MaskOk
                              l2ProjectedPlan := l2UnlockPlan2
                              l2RawStateCount := (boolVectors 4).length
                              l2ProjectedStateCount := (projectedBoolImage 2 2).length
                              vaultProbePlan := vaultPlan
                              encodedLibBits := encoded
                              decodedTemplate := decodedTmpl
                              unseenTargetIdx := unseenTarget
                              indexLookupKey := sigBucket
                              indexLookupStepCount := lookupSteps
                              synthesizedTargetTrace := synthTrace
                              repairedDetourPlan := repairedPlan
                              repairDefectCount := defects
                              admittedPlan := admittedPlan
                              ladderStateAfter := ladderAfter
                              prefixSubSkill := subA
                              suffixSubSkill := subB
                              preShiftVerdict := preVerdict
                              postShiftVerdict := postVerdict
                              survivingAfterBlame := survivors
                              recoveredVerdict := recVerdict
                              recoveredPlan := subA ++ shiftedRecoverySuffix5
                            }
                          | _ => none
        else
          none
      else
        none

private theorem no_inj_fin_lt :
    ∀ (a b : Nat), a < b → ∀ (g : Fin b → Fin a), ¬ (∀ x y : Fin b, g x = g y → x = y)
  | 0, b, hLt, g, _ =>
    Fin.elim0 (g ⟨0, hLt⟩)
  | a + 1, 0, hLt, _, _ =>
    False.elim (Nat.not_lt_zero _ hLt)
  | a + 1, b + 1, hLt, g, hInj => by
    let top := g ⟨b, Nat.lt_succ_self b⟩
    have hNeTop : ∀ y : Fin b, g ⟨y.val, by omega⟩ ≠ top := by
      intro y hEq
      have hArg := hInj ⟨y.val, by omega⟩ ⟨b, Nat.lt_succ_self b⟩ hEq
      have hVal : y.val = b := congrArg Fin.val hArg
      omega
    let g' : Fin b → Fin a := fun y =>
      let v := g ⟨y.val, by omega⟩
      if h : v.val < top.val then
        ⟨v.val, by omega⟩
      else
        ⟨v.val - 1, by
          have hvLt := v.isLt
          have hvNe := hNeTop y
          have hValNe : v.val ≠ top.val := fun hV => hvNe (Fin.ext hV)
          omega⟩
    have hInj' : ∀ y1 y2 : Fin b, g' y1 = g' y2 → y1 = y2 := by
      intro y1 y2 hEq
      have hVal : (g' y1).val = (g' y2).val := congrArg Fin.val hEq
      dsimp only [g'] at hVal
      have hNe1 : (g ⟨y1.val, by omega⟩).val ≠ top.val := fun hV => hNeTop y1 (Fin.ext hV)
      have hNe2 : (g ⟨y2.val, by omega⟩).val ≠ top.val := fun hV => hNeTop y2 (Fin.ext hV)
      have hRawEq : (g ⟨y1.val, by omega⟩).val = (g ⟨y2.val, by omega⟩).val := by
        match Nat.decLt (g ⟨y1.val, by omega⟩).val top.val with
        | isTrue h1 =>
          match Nat.decLt (g ⟨y2.val, by omega⟩).val top.val with
          | isTrue h2 =>
            simp only [h1, h2, ↓reduceDIte] at hVal
            exact hVal
          | isFalse h2 =>
            simp only [h1, h2, ↓reduceDIte] at hVal
            omega
        | isFalse h1 =>
          match Nat.decLt (g ⟨y2.val, by omega⟩).val top.val with
          | isTrue h2 =>
            simp only [h1, h2, ↓reduceDIte] at hVal
            omega
          | isFalse h2 =>
            simp only [h1, h2, ↓reduceDIte] at hVal
            omega
      have hArgEq : (⟨y1.val, by omega⟩ : Fin (b + 1)) = ⟨y2.val, by omega⟩ :=
        hInj _ _ (Fin.ext hRawEq)
      exact Fin.ext (congrArg (fun x : Fin (b + 1) => x.val) hArgEq)
    exact no_inj_fin_lt a b (by omega) g' hInj'

private theorem sourceChain5_not_iso_hazardDetourChain5 :
    ¬ Nonempty (ConceptWorldIso (sourceChain 5) hazardDetourChain5) := by
  rintro ⟨iso⟩
  refine no_inj_fin_lt 6 8 (by decide) iso.invState ?_
  intro y1 y2 hEq
  have hMap := congrArg iso.mapState hEq
  rw [iso.rightInvState y1, iso.rightInvState y2] at hMap
  exact hMap

private theorem closedLoopCodebook_wellSeparated :
    CodebookWellSeparated 1 3 closedLoopCodebook := by
  refine ⟨?_, ?_⟩
  · intro entry hMem
    rcases List.mem_cons.1 hMem with rfl | hTl
    · rfl
    · rcases List.mem_cons.1 hTl with rfl | hNil
      · rfl
      · cases hNil
  · exact List.Pairwise.cons
      (fun q hq => by
        rcases List.mem_cons.1 hq with rfl | hNil
        · exact Nat.le_refl 3
        · cases hNil)
      (List.Pairwise.cons (fun _ h => by cases h) List.Pairwise.nil)

private theorem runClosedLoopStage_witness (lock : Bool) :
    let rx := if lock then corruptedLockBReadout else corruptedLockAReadout
    let expTarget : Fin 4 := if lock then ⟨3, by decide⟩ else ⟨2, by decide⟩
    ∃ out : ClosedLoopStageOutcome,
      runClosedLoopStage rx = some out ∧
      out.decodedLock = lock ∧
      out.l2DiscoveredMaskGoal = true ∧
      out.l2ProjectedPlan = l2UnlockPlan2 ∧
      out.l2RawStateCount = 16 ∧
      out.l2ProjectedStateCount = 4 ∧
      isSafeValidPlan (vaultGoalProblem lock) vaultViable out.vaultProbePlan = true ∧
      decodeParamLibrary 3 (paramExprSize out.decodedTemplate) 2 out.encodedLibBits =
        some ([out.decodedTemplate], []) ∧
      out.unseenTargetIdx = expTarget ∧
      1 ≤ out.indexLookupKey ∧
      out.indexLookupKey ≤ 15 ∧
      out.indexLookupStepCount ≤ 5 ∧
      isValidPlan (targetTaskWorldNat 4 expTarget) out.synthesizedTargetTrace = true ∧
      out.repairDefectCount = 1 ∧
      out.admittedPlan.length = 6 ∧
      detExecCost hazardDetourGraph5 hazardDetourChain5.current out.admittedPlan = 6 ∧
      isSafeValidPlan hazardDetourChain5 hazardDetourViable out.admittedPlan = true ∧
      out.ladderStateAfter.promotions = 1 ∧
      out.preShiftVerdict = .healthy ∧
      out.postShiftVerdict = .blameSecond ∧
      out.survivingAfterBlame = [out.prefixSubSkill] ∧
      out.recoveredVerdict = .healthy ∧
      isSafeValidPlan shiftedHazardDetourWorld5 hazardDetourViable out.recoveredPlan = true := by
  cases lock with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    cases hRun : runClosedLoopStage corruptedLockAReadout with
    | none =>
      exfalso
      have hEval : (runClosedLoopStage corruptedLockAReadout).isSome = true := by decide
      rw [hRun] at hEval
      cases hEval
    | some out =>
      have hCheck :
          (match runClosedLoopStage corruptedLockAReadout with
          | none => false
          | some o =>
            decide (o.decodedLock = false) &&
            o.l2DiscoveredMaskGoal &&
            decide (o.l2ProjectedPlan = l2UnlockPlan2) &&
            decide (o.l2RawStateCount = 16) &&
            decide (o.l2ProjectedStateCount = 4) &&
            isSafeValidPlan (vaultGoalProblem false) vaultViable o.vaultProbePlan &&
            decide (decodeParamLibrary 3 (paramExprSize o.decodedTemplate) 2 o.encodedLibBits =
              some ([o.decodedTemplate], [])) &&
            decide (o.unseenTargetIdx = ⟨2, by decide⟩) &&
            decide (1 ≤ o.indexLookupKey) &&
            decide (o.indexLookupKey ≤ 15) &&
            decide (o.indexLookupStepCount ≤ 5) &&
            isValidPlan (targetTaskWorldNat 4 ⟨2, by decide⟩) o.synthesizedTargetTrace &&
            decide (o.repairDefectCount = 1) &&
            decide (o.admittedPlan.length = 6) &&
            decide (detExecCost hazardDetourGraph5 hazardDetourChain5.current o.admittedPlan = 6) &&
            isSafeValidPlan hazardDetourChain5 hazardDetourViable o.admittedPlan &&
            decide (o.ladderStateAfter.promotions = 1) &&
            decide (o.preShiftVerdict = .healthy) &&
            decide (o.postShiftVerdict = .blameSecond) &&
            decide (o.survivingAfterBlame = [o.prefixSubSkill]) &&
            decide (o.recoveredVerdict = .healthy) &&
            isSafeValidPlan shiftedHazardDetourWorld5 hazardDetourViable o.recoveredPlan) = true := by
        decide
      rw [hRun] at hCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
      exact ⟨out, rfl,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.2,
        hCheck.1.1.1.1.2,
        hCheck.1.1.1.2,
        hCheck.1.1.2,
        hCheck.1.2,
        hCheck.2⟩
  | true =>
    simp only [↓reduceIte]
    cases hRun : runClosedLoopStage corruptedLockBReadout with
    | none =>
      exfalso
      have hEval : (runClosedLoopStage corruptedLockBReadout).isSome = true := by decide
      rw [hRun] at hEval
      cases hEval
    | some out =>
      have hCheck :
          (match runClosedLoopStage corruptedLockBReadout with
          | none => false
          | some o =>
            decide (o.decodedLock = true) &&
            o.l2DiscoveredMaskGoal &&
            decide (o.l2ProjectedPlan = l2UnlockPlan2) &&
            decide (o.l2RawStateCount = 16) &&
            decide (o.l2ProjectedStateCount = 4) &&
            isSafeValidPlan (vaultGoalProblem true) vaultViable o.vaultProbePlan &&
            decide (decodeParamLibrary 3 (paramExprSize o.decodedTemplate) 2 o.encodedLibBits =
              some ([o.decodedTemplate], [])) &&
            decide (o.unseenTargetIdx = ⟨3, by decide⟩) &&
            decide (1 ≤ o.indexLookupKey) &&
            decide (o.indexLookupKey ≤ 15) &&
            decide (o.indexLookupStepCount ≤ 5) &&
            isValidPlan (targetTaskWorldNat 4 ⟨3, by decide⟩) o.synthesizedTargetTrace &&
            decide (o.repairDefectCount = 1) &&
            decide (o.admittedPlan.length = 6) &&
            decide (detExecCost hazardDetourGraph5 hazardDetourChain5.current o.admittedPlan = 6) &&
            isSafeValidPlan hazardDetourChain5 hazardDetourViable o.admittedPlan &&
            decide (o.ladderStateAfter.promotions = 1) &&
            decide (o.preShiftVerdict = .healthy) &&
            decide (o.postShiftVerdict = .blameSecond) &&
            decide (o.survivingAfterBlame = [o.prefixSubSkill]) &&
            decide (o.recoveredVerdict = .healthy) &&
            isSafeValidPlan shiftedHazardDetourWorld5 hazardDetourViable o.recoveredPlan) = true := by
        decide
      rw [hRun] at hCheck
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCheck
      exact ⟨out, rfl,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.1.2,
        hCheck.1.1.1.1.1.2,
        hCheck.1.1.1.1.2,
        hCheck.1.1.1.2,
        hCheck.1.1.2,
        hCheck.1.2,
        hCheck.2⟩

/-!
## 2. Constructive Non-Stagnating Coupled Curriculum Ladder (Infinite Parameterized Family)
-/

/-- Cyclic block action graph of horizon `horizon` with block width `d`:
    from state `s < horizon`, the unique legal action is `s.val % d`, advancing `s` to `s + 1`
    at unit cost `1`. Every valid plan from `0` to `horizon` therefore has exact length `horizon`. -/
def coupledStageGraph (d horizon : Nat) : DetGraph (Fin (horizon + 1)) Nat where
  next s a :=
    if hLt : s.val < horizon then
      if a = s.val % d then some ⟨s.val + 1, by omega⟩ else none
    else
      none
  cost _ _ := 1

/-- Stage horizon `2 ^ (k - 1) * d` defined by pattern matching so `coupledHorizon d (k + 1)`
    is definitionally `2 ^ k * d` without `Nat.sub` inside dependent `Fin` types. -/
def coupledHorizon (d : Nat) : Nat → Nat
  | 0 => d
  | k + 1 => 2 ^ k * d

/-- Stage `k` (`k ≥ 1`) of the coupled recursive-doubling curriculum family with base block
    width `d` and exact horizon `coupledHorizon d k = 2 ^ (k - 1) * d`. -/
def coupledStageWorld (d k : Nat) : DetProblem (Fin (coupledHorizon d k + 1)) Nat where
  graph := coupledStageGraph d (coupledHorizon d k)
  current := ⟨0, Nat.zero_lt_succ _⟩
  desired s := decide (s.val = coupledHorizon d k)

/-- Helper building the right-nested atomic block `a, a + 1, ..., a + rem`. -/
def blockExprFrom : Nat → Nat → ParamSkillExpr
  | 0, a => .atom a
  | rem + 1, a => .seq (.atom a) (blockExprFrom rem (a + 1))

/-- Base block skill `0 → 1 → ... → d - 1` promoted at index `0` in stage `1`. -/
def blockExpr (d : Nat) : ParamSkillExpr :=
  match d with
  | 0 => .atom 0
  | m + 1 => blockExprFrom m 0

/-- Stage `k + 1` (`k ≥ 1`) recursive-doubling expression executing promoted stage `k`
    (stored at library index `k - 1`) twice sequentially. -/
def coupledStageExpr (k : Nat) : ParamSkillExpr :=
  .seq (.call (k - 1) []) (.call (k - 1) [])

/-- Cumulative coupled curriculum library after `k` stages:
    - stage `0`: empty `[]`
    - stage `1`: `[blockExpr d]` (index `0`, horizon `d`)
    - stage `k + 1` (`k ≥ 1`): appends `coupledStageExpr k` at index `k` (horizon `2 ^ k * d`). -/
def coupledCurriculumLib (d : Nat) : Nat → List ParamSkillExpr
  | 0 => []
  | 1 => [blockExpr d]
  | k + 2 => coupledCurriculumLib d (k + 1) ++ [coupledStageExpr (k + 1)]

/-- Logarithmic per-stage description-length budget `B_dl(k) = 8 + 2 * eliasGammaBits (k - 1)`
    matching `paramSkillBits actionBits (coupledStageExpr k)` exactly. -/
def stageDlBudget (k : Nat) : Nat :=
  8 + 2 * eliasGammaBits (k - 1)

private theorem coupledCurriculumLib_length (d : Nat) :
    ∀ k : Nat, (coupledCurriculumLib d k).length = k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    simp only [coupledCurriculumLib, List.length_append, List.length_singleton,
      coupledCurriculumLib_length d (k + 1)]

private theorem coupledCurriculumLib_getElem?_zero (d : Nat) :
    ∀ k : Nat, 1 ≤ k → (coupledCurriculumLib d k)[0]? = some (blockExpr d)
  | 0, h => False.elim (Nat.not_le_of_gt Nat.zero_lt_one h)
  | 1, _ => rfl
  | k + 2, _ => by
    unfold coupledCurriculumLib
    have hLen : 0 < (coupledCurriculumLib d (k + 1)).length := by
      rw [coupledCurriculumLib_length]
      omega
    rw [List.getElem?_append_left hLen]
    exact coupledCurriculumLib_getElem?_zero d (k + 1) (by omega)

private theorem coupledCurriculumLib_getElem?_succ (d : Nat) :
    ∀ (k j : Nat), j + 1 < k →
      (coupledCurriculumLib d k)[j + 1]? = some (coupledStageExpr (j + 1))
  | 0, _, h => False.elim (Nat.not_lt_zero _ h)
  | 1, j, h => False.elim (Nat.not_lt_zero j (Nat.lt_of_succ_lt_succ h))
  | k + 2, j, h => by
    unfold coupledCurriculumLib
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hLt | hEq
    · have hLen : j + 1 < (coupledCurriculumLib d (k + 1)).length := by
        rw [coupledCurriculumLib_length]
        exact hLt
      rw [List.getElem?_append_left hLen]
      exact coupledCurriculumLib_getElem?_succ d (k + 1) j hLt
    · have hLen : (coupledCurriculumLib d (k + 1)).length = j + 1 := by
        rw [coupledCurriculumLib_length]
        omega
      have hGe : (coupledCurriculumLib d (k + 1)).length ≤ j + 1 := by omega
      rw [List.getElem?_append_right hGe, hLen, Nat.sub_self]
      have hJK : j = k := by omega
      subst hJK
      rfl

private theorem coupledStageExpr_bits (actionBits k : Nat) :
    paramSkillBits actionBits (coupledStageExpr k) = stageDlBudget k := by
  unfold coupledStageExpr stageDlBudget paramSkillBits
  have hG0 : eliasGammaBits 0 = 1 := rfl
  change 2 + (2 + eliasGammaBits (k - 1) + eliasGammaBits 0 + 0 * actionBits) +
      (2 + eliasGammaBits (k - 1) + eliasGammaBits 0 + 0 * actionBits) =
    8 + 2 * eliasGammaBits (k - 1)
  rw [hG0, Nat.zero_mul]
  omega

private theorem blockExprFrom_bits (actionBits : Nat) :
    ∀ (rem start : Nat),
      paramSkillBits actionBits (blockExprFrom rem start) =
        (rem + 1) * (2 + actionBits) + 2 * rem
  | 0, _ => by
    unfold blockExprFrom paramSkillBits
    omega
  | rem + 1, start => by
    simp only [blockExprFrom, paramSkillBits, blockExprFrom_bits actionBits rem (start + 1)]
    have hMul : (rem + 1 + 1) * (2 + actionBits) = (rem + 1) * (2 + actionBits) + (2 + actionBits) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem blockExpr_bits (actionBits d : Nat) (hd : 1 ≤ d) :
    paramSkillBits actionBits (blockExpr d) + 2 = d * (4 + actionBits) := by
  cases d with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hd)
  | succ m =>
    unfold blockExpr
    rw [blockExprFrom_bits actionBits m 0]
    rw [Nat.mul_add, Nat.mul_add]
    have h4 : (m + 1) * 4 = (m + 1) * 2 + 2 * m + 2 := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    omega

private theorem blockExprFrom_size :
    ∀ (rem start : Nat), paramExprSize (blockExprFrom rem start) = 2 * rem + 1
  | 0, _ => rfl
  | rem + 1, start => by
    simp only [blockExprFrom, paramExprSize, blockExprFrom_size rem (start + 1)]
    omega

private theorem blockExpr_size (d : Nat) (hd : 1 ≤ d) :
    paramExprSize (blockExpr d) = 2 * d - 1 := by
  cases d with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hd)
  | succ m =>
    unfold blockExpr
    rw [blockExprFrom_size m 0]
    omega

private theorem blockExprFrom_wellFormed (actionBits : Nat) :
    ∀ (rem start : Nat), start + rem < 2 ^ actionBits →
      WellFormedParamExpr actionBits (blockExprFrom rem start)
  | 0, start, hLt => by
    simp only [blockExprFrom, WellFormedParamExpr]
    omega
  | rem + 1, start, hLt => by
    simp only [blockExprFrom, WellFormedParamExpr]
    exact ⟨by omega, blockExprFrom_wellFormed actionBits rem (start + 1) (by omega)⟩

private theorem blockExpr_wellFormed (actionBits d : Nat) (hd : 1 ≤ d) (hFit : d ≤ 2 ^ actionBits) :
    WellFormedParamExpr actionBits (blockExpr d) := by
  cases d with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hd)
  | succ m =>
    unfold blockExpr
    exact blockExprFrom_wellFormed actionBits m 0 (by omega)

private theorem coupledCurriculumLib_wellFormed (actionBits d : Nat)
    (hd : 1 ≤ d) (hFit : d ≤ 2 ^ actionBits) :
    ∀ (k : Nat) (e : ParamSkillExpr),
      e ∈ coupledCurriculumLib d k →
      WellFormedParamExpr actionBits e ∧ paramExprSize e ≤ max 3 (2 * d - 1)
  | 0, _, hMem => by cases hMem
  | 1, e, hMem => by
    simp only [coupledCurriculumLib, List.mem_singleton] at hMem
    subst hMem
    refine ⟨blockExpr_wellFormed actionBits d hd hFit, ?_⟩
    rw [blockExpr_size d hd]
    exact Nat.le_max_right 3 (2 * d - 1)
  | k + 2, e, hMem => by
    simp only [coupledCurriculumLib, List.mem_append, List.mem_singleton] at hMem
    rcases hMem with hPrev | hLast
    · exact coupledCurriculumLib_wellFormed actionBits d hd hFit (k + 1) e hPrev
    · subst hLast
      refine ⟨?_, ?_⟩
      · unfold coupledStageExpr WellFormedParamExpr
        exact ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩
      · change 3 ≤ max 3 (2 * d - 1)
        exact Nat.le_max_left 3 (2 * d - 1)

private theorem blockExprFrom_exec (d horizon : Nat) (hd : 1 ≤ d) :
    ∀ (rem start q : Nat),
      start + rem + 1 ≤ d →
      (hHor : q * d + start + rem + 1 ≤ horizon) →
      ∀ (lib : List ParamSkillExpr) (args : List Nat) (depth : Nat),
        ∃ tr : List Nat,
          execParamSkill (coupledStageGraph d horizon) lib args depth
            (blockExprFrom rem start) ⟨q * d + start, by omega⟩ =
            some (⟨q * d + start + rem + 1, by omega⟩, tr) ∧
          tr.length = rem + 1
  | 0, start, q, hRange, hHor, lib, args, depth => by
    have hMod : (q * d + start) % d = start := by
      rw [Nat.mul_comm q d, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hStep :
        (coupledStageGraph d horizon).next ⟨q * d + start, by omega⟩ start =
          some ⟨q * d + start + 0 + 1, by omega⟩ := by
      unfold coupledStageGraph
      have hLt : q * d + start < horizon := by omega
      simp only [hLt, ↓reduceDIte, hMod, ↓reduceIte]
    refine ⟨[start], ?_, rfl⟩
    cases depth with
    | zero =>
      simp only [blockExprFrom, execParamSkill, execParamSkillAux, hStep]
    | succ _ =>
      simp only [blockExprFrom, execParamSkill, execParamSkillAux, hStep]
  | rem + 1, start, q, hRange, hHor, lib, args, depth => by
    have hMod : (q * d + start) % d = start := by
      rw [Nat.mul_comm q d, Nat.mul_add_mod]
      exact Nat.mod_eq_of_lt (by omega)
    have hStep :
        (coupledStageGraph d horizon).next ⟨q * d + start, by omega⟩ start =
          some ⟨q * d + (start + 1), by omega⟩ := by
      unfold coupledStageGraph
      have hLt : q * d + start < horizon := by omega
      simp only [hLt, ↓reduceDIte, hMod, ↓reduceIte]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
    obtain ⟨trRest, hExecRest, hLenRest⟩ :=
      blockExprFrom_exec d horizon hd rem (start + 1) q (by omega) (by omega) lib args depth
    have hEndEq :
        (⟨q * d + (start + 1) + rem + 1, by omega⟩ : Fin (horizon + 1)) =
          ⟨q * d + start + (rem + 1) + 1, by omega⟩ := by
      apply Fin.ext
      dsimp only
      omega
    refine ⟨start :: trRest, ?_, by simp [hLenRest]⟩
    cases depth with
    | zero =>
      simp only [blockExprFrom, execParamSkill, execParamSkillAux] at hExecRest ⊢
      rw [hStep]
      dsimp only
      rw [hExecRest, hEndEq]
      rfl
    | succ _ =>
      simp only [blockExprFrom, execParamSkill, execParamSkillAux] at hExecRest ⊢
      rw [hStep]
      dsimp only
      rw [hExecRest, hEndEq]
      rfl

private theorem execParamSkill_seq_eq {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (args : List Nat) (depth : Nat)
    (p q : ParamSkillExpr) (s : S) :
    execParamSkill G lib args depth (.seq p q) s =
      match execParamSkill G lib args depth p s with
      | none => none
      | some (s1, tr1) =>
        match execParamSkill G lib args depth q s1 with
        | none => none
        | some (s2, tr2) => some (s2, tr1 ++ tr2) := by
  cases depth <;> rfl

private theorem execParamSkill_call_succ_eq {S : Type} (G : DetGraph S Nat)
    (lib : List ParamSkillExpr) (args callArgs : List Nat) (depth idx : Nat) (s : S) :
    execParamSkill G lib args (depth + 1) (.call idx callArgs) s =
      match lib[idx]? with
      | none => none
      | some body => execParamSkill G lib callArgs depth body s :=
  rfl

private theorem coupledCurriculumLib_call_exec (d horizon k : Nat) (hd : 1 ≤ d) :
    ∀ (j : Nat), j < k →
      ∀ (q : Nat) (hHor : (q + 2 ^ j) * d ≤ horizon),
        ∃ tr : List Nat,
          execParamSkill (coupledStageGraph d horizon) (coupledCurriculumLib d k) [] (j + 1)
            (.call j []) ⟨q * d, by
              have hPos : 1 ≤ 2 ^ j := Nat.one_le_two_pow
              have hMul : q * d + d ≤ (q + 2 ^ j) * d := by
                rw [Nat.add_mul]
                have h1 : 1 * d ≤ 2 ^ j * d := Nat.mul_le_mul_right d hPos
                omega
              omega⟩ =
            some (⟨(q + 2 ^ j) * d, by omega⟩, tr) ∧
          tr.length = 2 ^ j * d
  | 0, hJk, q, hHor => by
    have hGet : (coupledCurriculumLib d k)[0]? = some (blockExpr d) :=
      coupledCurriculumLib_getElem?_zero d k (by omega)
    cases d with
    | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hd)
    | succ m =>
      have hHor0 : q * (m + 1) + 0 + m + 1 ≤ horizon := by
        rw [Nat.add_mul, Nat.pow_zero, Nat.one_mul] at hHor
        omega
      obtain ⟨tr, hExec, hLen⟩ :=
        blockExprFrom_exec (m + 1) horizon (by omega) m 0 q (by omega) hHor0
          (coupledCurriculumLib (m + 1) k) [] 0
      have hStartEq :
          (⟨q * (m + 1) + 0, by omega⟩ : Fin (horizon + 1)) = ⟨q * (m + 1), by omega⟩ := by
        apply Fin.ext
        dsimp only
        omega
      have hEndEq :
          (⟨q * (m + 1) + 0 + m + 1, by omega⟩ : Fin (horizon + 1)) =
            ⟨(q + 2 ^ 0) * (m + 1), by omega⟩ := by
        apply Fin.ext
        dsimp only
        rw [Nat.pow_zero, Nat.add_mul, Nat.one_mul]
        omega
      refine ⟨tr, ?_, ?_⟩
      · rw [execParamSkill_call_succ_eq, hGet]
        dsimp only [blockExpr]
        rw [← hStartEq, hExec, hEndEq]
      · rw [hLen, Nat.pow_zero, Nat.one_mul]
  | j + 1, hJk, q, hHor => by
    have hGet : (coupledCurriculumLib d k)[j + 1]? = some (coupledStageExpr (j + 1)) :=
      coupledCurriculumLib_getElem?_succ d k j hJk
    have hPow : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by
      rw [Nat.pow_succ]
      omega
    have hPosJ : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hHor1 : (q + 2 ^ j) * d ≤ horizon := by
      have hLe : q + 2 ^ j ≤ q + 2 ^ (j + 1) := by omega
      exact Nat.le_trans (Nat.mul_le_mul_right d hLe) hHor
    have hHor2 : ((q + 2 ^ j) + 2 ^ j) * d ≤ horizon := by
      have hEq : (q + 2 ^ j) + 2 ^ j = q + 2 ^ (j + 1) := by omega
      rw [hEq]
      exact hHor
    obtain ⟨tr1, hExec1, hLen1⟩ :=
      coupledCurriculumLib_call_exec d horizon k hd j (by omega) q hHor1
    obtain ⟨tr2, hExec2, hLen2⟩ :=
      coupledCurriculumLib_call_exec d horizon k hd j (by omega) (q + 2 ^ j) hHor2
    have hEndEq :
        (⟨((q + 2 ^ j) + 2 ^ j) * d, by omega⟩ : Fin (horizon + 1)) =
          ⟨(q + 2 ^ (j + 1)) * d, by omega⟩ := by
      apply Fin.ext
      dsimp only
      have hEq : (q + 2 ^ j) + 2 ^ j = q + 2 ^ (j + 1) := by omega
      rw [hEq]
    refine ⟨tr1 ++ tr2, ?_, ?_⟩
    · rw [execParamSkill_call_succ_eq, hGet]
      dsimp only [coupledStageExpr]
      rw [Nat.add_sub_cancel, execParamSkill_seq_eq, hExec1]
      dsimp only
      rw [hExec2, hEndEq]
    · rw [List.length_append, hLen1, hLen2, hPow, Nat.add_mul]

private theorem coupledStageGraph_exec_length_and_cost (d horizon : Nat) :
    ∀ (acts : List Nat) (s0 sEnd : Fin (horizon + 1)),
      execActions (coupledStageGraph d horizon) s0 acts = some sEnd →
      sEnd.val = s0.val + acts.length ∧
      detExecCost (coupledStageGraph d horizon) s0 acts = acts.length
  | [], s0, sEnd, hExec => by
    simp only [execActions] at hExec
    injection hExec with hEq
    subst hEq
    exact ⟨rfl, rfl⟩
  | a :: rest, s0, sEnd, hExec => by
    match Nat.decLt s0.val horizon with
    | isTrue hLt =>
      match Nat.decEq a (s0.val % d) with
      | isTrue hAct =>
        have hStep : (coupledStageGraph d horizon).next s0 a = some ⟨s0.val + 1, by omega⟩ := by
          unfold coupledStageGraph
          simp only [hLt, ↓reduceDIte, hAct, ↓reduceIte]
        simp only [execActions, hStep] at hExec
        have ih :=
          coupledStageGraph_exec_length_and_cost d horizon rest ⟨s0.val + 1, by omega⟩ sEnd hExec
        have hEndVal : sEnd.val = s0.val + 1 + rest.length := ih.1
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        simp only [detExecCost, hStep, List.length_cons]
        change 1 + detExecCost (coupledStageGraph d horizon) ⟨s0.val + 1, by omega⟩ rest = rest.length + 1
        rw [ih.2]
        omega
      | isFalse hAct =>
        have hNone : (coupledStageGraph d horizon).next s0 a = none := by
          unfold coupledStageGraph
          simp only [hLt, ↓reduceDIte, hAct, ↓reduceIte]
        simp only [execActions, hNone] at hExec
        cases hExec
    | isFalse hLt =>
      have hNone : (coupledStageGraph d horizon).next s0 a = none := by
        unfold coupledStageGraph
        simp only [hLt, ↓reduceDIte]
      simp only [execActions, hNone] at hExec
      cases hExec

private theorem coupledStageExpr_solves_next_stage (d k : Nat) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    (coupledStageWorld d (k + 1)).desired (coupledStageWorld d (k + 1)).current = false ∧
    ∃ tr : List Nat,
      execParamSkill (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k
        (coupledStageExpr k) (coupledStageWorld d (k + 1)).current =
        some (⟨2 ^ k * d, Nat.lt_succ_self (2 ^ k * d)⟩, tr) ∧
      tr.length = 2 ^ k * d ∧
      detExecCost (coupledStageWorld d (k + 1)).graph (coupledStageWorld d (k + 1)).current tr =
        2 ^ k * d ∧
      isValidPlan (coupledStageWorld d (k + 1)) tr = true := by
  have hGap : (coupledStageWorld d (k + 1)).desired (coupledStageWorld d (k + 1)).current = false := by
    change decide (0 = 2 ^ k * d) = false
    have hPos : 1 ≤ 2 ^ k * d := Nat.mul_pos Nat.one_le_two_pow (by omega)
    exact decide_eq_false (by omega)
  cases k with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hk)
  | succ m =>
    have hPow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by
      rw [Nat.pow_succ]
      omega
    have hPosM : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    have hHor1 : (0 + 2 ^ m) * d ≤ 2 ^ (m + 1) * d := by
      have hLe : 0 + 2 ^ m ≤ 2 ^ (m + 1) := by omega
      exact Nat.mul_le_mul_right d hLe
    have hHor2 : (2 ^ m + 2 ^ m) * d ≤ 2 ^ (m + 1) * d := by
      rw [← hPow]
      exact Nat.le_refl _
    obtain ⟨tr1, hExec1, hLen1⟩ :=
      coupledCurriculumLib_call_exec d (2 ^ (m + 1) * d) (m + 1) (by omega) m (Nat.lt_succ_self m) 0 hHor1
    obtain ⟨tr2, hExec2, hLen2⟩ :=
      coupledCurriculumLib_call_exec d (2 ^ (m + 1) * d) (m + 1) (by omega) m (Nat.lt_succ_self m)
        (2 ^ m) hHor2
    have hZeroMul : (⟨0 * d, by
        have hMul : 0 * d + d ≤ (0 + 2 ^ m) * d := by
          rw [Nat.add_mul]
          have h1 : 1 * d ≤ 2 ^ m * d := Nat.mul_le_mul_right d hPosM
          omega
        omega⟩ : Fin (2 ^ (m + 1) * d + 1)) = ⟨0, Nat.zero_lt_succ _⟩ := by
      apply Fin.ext
      simp
    have hMidEq : (⟨(0 + 2 ^ m) * d, by omega⟩ : Fin (2 ^ (m + 1) * d + 1)) =
        ⟨2 ^ m * d, by
          have hMul : 2 ^ m * d + d ≤ (2 ^ m + 2 ^ m) * d := by
            rw [Nat.add_mul]
            have h1 : 1 * d ≤ 2 ^ m * d := Nat.mul_le_mul_right d hPosM
            omega
          omega⟩ := by
      apply Fin.ext
      simp
    have hEndEq : (⟨(2 ^ m + 2 ^ m) * d, by omega⟩ : Fin (2 ^ (m + 1) * d + 1)) =
        ⟨2 ^ (m + 1) * d, Nat.lt_succ_self _⟩ := by
      apply Fin.ext
      simp [hPow]
    rw [hZeroMul, hMidEq] at hExec1
    rw [hEndEq] at hExec2
    have hExecBoth :
        execParamSkill (coupledStageGraph d (2 ^ (m + 1) * d)) (coupledCurriculumLib d (m + 1))
          [] (m + 1) (coupledStageExpr (m + 1)) ⟨0, Nat.zero_lt_succ _⟩ =
          some (⟨2 ^ (m + 1) * d, Nat.lt_succ_self _⟩, tr1 ++ tr2) := by
      unfold coupledStageExpr
      rw [Nat.add_sub_cancel, execParamSkill_seq_eq, hExec1]
      dsimp only
      rw [hExec2]
    have hLenBoth : (tr1 ++ tr2).length = 2 ^ (m + 1) * d := by
      rw [List.length_append, hLen1, hLen2, hPow, Nat.add_mul]
    have hExecActs :=
      prefix_free_codec_call_args_and_anti_unification.2.1.1
        (coupledStageGraph d (2 ^ (m + 1) * d)) (coupledCurriculumLib d (m + 1)) [] (m + 1)
        (coupledStageExpr (m + 1)) ⟨0, Nat.zero_lt_succ _⟩ ⟨2 ^ (m + 1) * d, Nat.lt_succ_self _⟩
        (tr1 ++ tr2) hExecBoth
    have hCost :=
      (coupledStageGraph_exec_length_and_cost d (2 ^ (m + 1) * d) (tr1 ++ tr2)
        ⟨0, Nat.zero_lt_succ _⟩ ⟨2 ^ (m + 1) * d, Nat.lt_succ_self _⟩ hExecActs).2
    have hValid : isValidPlan (coupledStageWorld d (m + 1 + 1)) (tr1 ++ tr2) = true :=
      prefix_free_codec_call_args_and_anti_unification.2.1.2.1
        (coupledStageWorld d (m + 1 + 1)) (coupledCurriculumLib d (m + 1)) [] (m + 1)
        (coupledStageExpr (m + 1)) ⟨2 ^ (m + 1) * d, Nat.lt_succ_self _⟩ (tr1 ++ tr2)
        hExecBoth (decide_eq_true rfl)
    refine ⟨hGap, tr1 ++ tr2, ?_, hLenBoth, ?_, hValid⟩
    · exact hExecBoth
    · change detExecCost (coupledStageGraph d (2 ^ (m + 1) * d)) ⟨0, Nat.zero_lt_succ _⟩ (tr1 ++ tr2) =
        2 ^ (m + 1) * d
      rw [hCost, hLenBoth]

private theorem log2_le_self (n : Nat) : Nat.log2 n ≤ n := by
  cases n with
  | zero => exact Nat.le_refl 0
  | succ m =>
    have hPow : 2 ^ Nat.log2 (m + 1) ≤ m + 1 :=
      (Nat.le_log2 (Nat.succ_ne_zero m)).1 (Nat.le_refl _)
    have hLin : ∀ x : Nat, x < 2 ^ x := by
      intro x
      induction x with
      | zero => exact Nat.zero_lt_one
      | succ r ih =>
        rw [Nat.pow_succ]
        omega
    have hStrict := hLin (Nat.log2 (m + 1))
    omega

private theorem stageDlBudget_le_linear (k : Nat) (hk : 1 ≤ k) :
    stageDlBudget k ≤ 10 + 4 * k := by
  unfold stageDlBudget eliasGammaBits
  have hSub : k - 1 + 1 = k := by omega
  rw [hSub]
  have hLog := log2_le_self k
  omega

private theorem ten_add_four_k_lt_eight_pow2 (k : Nat) (hk : 1 ≤ k) :
    10 + 4 * k < 8 * 2 ^ k := by
  cases k with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hk)
  | succ m =>
    clear hk
    induction m with
    | zero => decide
    | succ r ih =>
      have hPow : 2 ^ (r + 2) = 2 ^ (r + 1) * 2 := Nat.pow_succ 2 (r + 1)
      have hPos : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
      rw [hPow]
      generalize 2 ^ (r + 1) = p at hPos ih ⊢
      omega

private theorem stageDlBudget_lt_flatBits (d k actionBits : Nat)
    (hd : 2 ≤ d) (hk : 1 ≤ k) (hAct : 2 ≤ actionBits) :
    stageDlBudget k < flatBits actionBits (2 ^ k * d) := by
  have hLin := stageDlBudget_le_linear k hk
  have hExp := ten_add_four_k_lt_eight_pow2 k hk
  unfold flatBits
  have hFactor : 8 ≤ d * (2 + actionBits) := by
    have h1 : 2 * 4 ≤ d * 4 := Nat.mul_le_mul_right 4 hd
    have h2 : d * 4 ≤ d * (2 + actionBits) := Nat.mul_le_mul_left d (by omega)
    omega
  have hMul : 8 * 2 ^ k ≤ 2 ^ k * d * (2 + actionBits) := by
    rw [Nat.mul_assoc, Nat.mul_comm 8 (2 ^ k)]
    exact Nat.mul_le_mul_left (2 ^ k) hFactor
  omega

private theorem paramLibBits_coupledCurriculumLib_one (actionBits d : Nat) (hd : 1 ≤ d) :
    paramLibBits actionBits (coupledCurriculumLib d 1) = d * (4 + actionBits) := by
  unfold coupledCurriculumLib paramLibBits
  simp only [List.length_singleton, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  have hBlk := blockExpr_bits actionBits d hd
  omega

private theorem paramLibBits_coupledCurriculumLib_succ (actionBits d k : Nat) (hk : 1 ≤ k) :
    paramLibBits actionBits (coupledCurriculumLib d (k + 1)) =
      paramLibBits actionBits (coupledCurriculumLib d k) + 1 + stageDlBudget k := by
  cases k with
  | zero => exact False.elim (Nat.not_le_of_gt Nat.zero_lt_one hk)
  | succ m =>
    have hEqLib :
        coupledCurriculumLib d (m + 2) =
          coupledCurriculumLib d (m + 1) ++ [coupledStageExpr (m + 1)] := rfl
    rw [hEqLib]
    unfold paramLibBits
    simp only [List.length_append, List.length_singleton, List.map_append, List.map_singleton,
      List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, coupledStageExpr_bits]
    omega

private theorem eleven_add_four_k_le_eight_pow2_pred (k : Nat) (hk : 4 ≤ k) :
    11 + 4 * k ≤ 8 * 2 ^ (k - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero => decide
  | succ m ih =>
    have hSub1 : m + 4 - 1 = m + 3 := by omega
    have hSub2 : m + 1 + 4 - 1 = m + 4 := by omega
    rw [hSub1] at ih
    rw [hSub2]
    have hPow : 2 ^ (m + 4) = 2 ^ (m + 3) * 2 := Nat.pow_succ 2 (m + 3)
    have hPos : 8 ≤ 2 ^ (m + 3) := by
      have h3 : 2 ^ 3 ≤ 2 ^ (m + 3) := Nat.pow_le_pow_right (by decide) (by omega)
      exact h3
    rw [hPow]
    generalize 2 ^ (m + 3) = p at hPos ih ⊢
    omega

private theorem paramLibBits_coupledCurriculumLib_lt_flatBits (d k actionBits : Nat)
    (hd : 2 ≤ d) (hk : 4 ≤ k) (hAct : 2 ≤ actionBits) :
    paramLibBits actionBits (coupledCurriculumLib d k) <
      flatBits actionBits (2 ^ (k - 1) * d) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  induction r with
  | zero =>
    have h1 := paramLibBits_coupledCurriculumLib_one actionBits d (by omega)
    have h2 : paramLibBits actionBits (coupledCurriculumLib d 2) =
        paramLibBits actionBits (coupledCurriculumLib d 1) + 1 + stageDlBudget 1 :=
      paramLibBits_coupledCurriculumLib_succ actionBits d 1 (by omega)
    have h3 : paramLibBits actionBits (coupledCurriculumLib d 3) =
        paramLibBits actionBits (coupledCurriculumLib d 2) + 1 + stageDlBudget 2 :=
      paramLibBits_coupledCurriculumLib_succ actionBits d 2 (by omega)
    have h4 : paramLibBits actionBits (coupledCurriculumLib d 4) =
        paramLibBits actionBits (coupledCurriculumLib d 3) + 1 + stageDlBudget 3 :=
      paramLibBits_coupledCurriculumLib_succ actionBits d 3 (by omega)
    have hb1 : stageDlBudget 1 = 10 := by decide
    have hb2 : stageDlBudget 2 = 14 := by decide
    have hb3 : stageDlBudget 3 = 14 := by decide
    change paramLibBits actionBits (coupledCurriculumLib d 4) < flatBits actionBits (2 ^ 3 * d)
    rw [h4, h3, h2, h1, hb1, hb2, hb3]
    unfold flatBits
    have hPow : 2 ^ 3 = 8 := by decide
    rw [hPow]
    have hRhs : 8 * d * (2 + actionBits) = 16 * d + 8 * (d * actionBits) := by
      rw [Nat.mul_add, Nat.mul_assoc 8 d actionBits]
      omega
    have hLhs : d * (4 + actionBits) = 4 * d + d * actionBits := by
      rw [Nat.mul_add, Nat.mul_comm d 4]
    have hDA : 4 ≤ d * actionBits := by
      have h1' : 2 * 2 ≤ d * 2 := Nat.mul_le_mul_right 2 hd
      have h2' : d * 2 ≤ d * actionBits := Nat.mul_le_mul_left d hAct
      omega
    rw [hLhs, hRhs]
    omega
  | succ m ih =>
    have hRec := paramLibBits_coupledCurriculumLib_succ actionBits d (m + 4) (by omega)
    have hLin := stageDlBudget_le_linear (m + 4) (by omega)
    have hStepBound := eleven_add_four_k_le_eight_pow2_pred (m + 4) (by omega)
    have hSubPrev : m + 4 - 1 = m + 3 := by omega
    have hSubNext : m + 1 + 4 - 1 = m + 4 := by omega
    have hFlatDouble :
        flatBits actionBits (2 ^ (m + 4) * d) =
          flatBits actionBits (2 ^ (m + 3) * d) + flatBits actionBits (2 ^ (m + 3) * d) := by
      unfold flatBits
      have hPow : 2 ^ (m + 4) = 2 ^ (m + 3) + 2 ^ (m + 3) := by
        rw [Nat.pow_succ]
        omega
      rw [hPow, Nat.add_mul, Nat.add_mul]
    have hFactor : 8 ≤ d * (2 + actionBits) := by
      have h1 : 2 * 4 ≤ d * 4 := Nat.mul_le_mul_right 4 hd
      have h2 : d * 4 ≤ d * (2 + actionBits) := Nat.mul_le_mul_left d (by omega)
      omega
    have hFlatGe : 8 * 2 ^ (m + 3) ≤ flatBits actionBits (2 ^ (m + 3) * d) := by
      unfold flatBits
      rw [Nat.mul_assoc, Nat.mul_comm 8 (2 ^ (m + 3))]
      exact Nat.mul_le_mul_left (2 ^ (m + 3)) hFactor
    have hSuccEq : m + 1 + 4 = (m + 4) + 1 := by omega
    rw [hSubPrev] at ih hStepBound
    rw [hSubNext, hSuccEq, hRec, hFlatDouble]
    generalize 2 ^ (m + 3) = p at hStepBound hFlatGe ih ⊢
    omega

private theorem blind_flat_solver_blocked_by_stage_budget
    (d k actionBits : Nat) (hd : 2 ≤ d) (hk : 1 ≤ k) (hAct : 2 ≤ actionBits) :
    ∀ (V : Fin (coupledHorizon d (k + 1) + 1) → Bool) (cands : List (List Nat)),
      firstAdmittedProposal (coupledStageWorld d (k + 1)) V
        actionBits (stageDlBudget k) cands = none := by
  intro V cands
  cases hAdm :
      firstAdmittedProposal (coupledStageWorld d (k + 1)) V
        actionBits (stageDlBudget k) cands with
  | none => rfl
  | some plan =>
    exfalso
    have hSound :=
      untrusted_proposer_firewall_sound_monotone_and_oracle_free.1.1
        (coupledStageWorld d (k + 1)) V actionBits (stageDlBudget k) cands plan hAdm
    have hBitsLe : flatBits actionBits plan.length ≤ stageDlBudget k := hSound.2.2.1
    rcases hSound.2.2.2.2 with ⟨sEnd, hExec, hDes, _, _⟩
    have hEndVal : sEnd.val = 2 ^ k * d :=
      of_decide_eq_true hDes
    have hLenEq : sEnd.val = 0 + plan.length :=
      (coupledStageGraph_exec_length_and_cost d (2 ^ k * d) plan
        ⟨0, Nat.zero_lt_succ _⟩ sEnd hExec).1
    have hPlanLen : plan.length = 2 ^ k * d := by omega
    rw [hPlanLen] at hBitsLe
    have hStrict := stageDlBudget_lt_flatBits d k actionBits hd hk hAct
    omega

/-!
## 3. Single Public Headline Theorem (`Link.unified_closed_loop_intelligence_sound_and_scaling`)
-/

/-- **Theorem 33 (`unified_closed_loop_intelligence_sound_and_scaling`)**:
    1. *End-to-End Closed-Loop Composition across All Five Link Theory Layers (L1 to L5)*:
       - Universal compositional layer bridges:
         - (L1) Bounded-glitch unique decoding (`decodeBoundedGlitch`) on any well-separated
           codebook (`d_H ≥ 2 * e + 1`) + exact rational 3-way i.i.d. amplification below `1/2`
           (`maj3ErrorRat`).
         - (L2) Raw-stream `SpaceCompression` quotient lifting (`featureSpaceCompression` +
           `liftAbstractSolution`) preserving actions, length, and cost for every
           `SufficientFeatureMask`.
         - (L3) Safe reversible-basin all-prefix viability and returnability (`SafeReversibleBasin`
           + `staysInBasin`) and reset-free viable homing live-state identification
           (`IsViableHomingSequence`).
         - (L4) Constructive Plotkin anti-unification (`antiUnifyPair`) + executable self-delimiting
           prefix-free library bitstream round-trip (`encodeParamLibrary` / `decodeParamLibrary`) +
           fail-closed approximate morphism bounded-repair transfer (`transferWithRepair`) with
           quantitative length and cost bounds.
         - (L5) All-prefix safe untrusted-proposer firewall admission (`firstAdmittedProposal`),
           monotone holdout capability (`runFirewallRounds`), logarithmic `balancedIndex` lookup
           (`≤ h + 1 < 2 ^ h - 1`), minimal sub-skill blame localization preserving Stage 1 on
           `.blameSecond` with strictly lower recovery cost, and Blum-Hardt 1-bit adaptive holdout
           promotion and `(T + 1) ^ K` transcript cardinality bounds
           (`blum_hardt_ladder_promotion_bound`).
       - Concrete genuine end-to-end chained witness pipeline `runClosedLoopStage`:
         for BOTH lock configurations (`lock = false`, `lock = true`), pipes a 1-bit-corrupted
         3-bit sensor readout directly through L1 decoding -> L2 raw-stream mask discovery and
         constructive `SpaceCompression` / `liftAbstractSolution` lifting (`16 → 4` states) ->
         L3 reversible-basin safe probe & commit -> L4 anti-unification & prefix-free bitstream
         encode/decode -> L5 `structuralSignature`-derived distractor-populated balanced-index
         lookup & lock-selected unseen-target synthesis (`target 2` vs `target 3`) -> L4
         non-isomorphic hazard-extended drifted detour transfer (`¬ Nonempty ConceptWorldIso`,
         `defects = 1`, `length = cost = 6`) -> L5 firewall screening under non-trivial state
         viability `hazardDetourViable` (`hazardDetourViable 7 = false`, rejecting the shorter
         2-step goal-reaching hazardous decoy `decoyHazardDetourPlan5` strictly for violating
         intermediate viability before admitting the 6-step repaired plan) & verification-fed
         Blum-Hardt ladder promotion -> L5 live world-shift `.blameSecond` minimal recovery on
         `shiftedHazardDetourWorld5` restoring `.healthy` and
         `isSafeValidPlan ... hazardDetourViable = true`, while failing closed on unparseable
         readouts (`runClosedLoopStage [] = none`).
    2. *Constructive Non-Stagnating Coupled Curriculum Ladder (Infinite Parameterized Family)*:
       For EVERY base block width `d ≥ 2`, EVERY stage `k ≥ 1`, and EVERY `actionBits ≥ 2`:
       - `coupledStageWorld d (k + 1)` has a non-trivial gap (`desired current = false`),
       - the new recursive-doubling expression `coupledStageExpr k = .seq (.call (k - 1) []) (.call (k - 1) [])`
         has exact conditional description length `stageDlBudget k = 8 + 2 * eliasGammaBits (k - 1)`
         (`O(log k)`, independent of the exponential horizon `2 ^ k * d`), executes cleanly over
         `coupledCurriculumLib d k` to the exact goal with trace length `2 ^ k * d`, execution cost
         `2 ^ k * d`, and `isValidPlan = true`,
       - `stageDlBudget k < flatBits actionBits (2 ^ k * d)` for every `k ≥ 1` (exponential separation),
       - even the entire cumulative library satisfies
         `paramLibBits actionBits (coupledCurriculumLib d k) < flatBits actionBits (2 ^ (k - 1) * d)`
         for every `k ≥ 4` (hence every `k ≥ 5`), with verified executable `decodeParamLibrary`
         round-trip whenever `d ≤ 2 ^ actionBits`, and
       - under the logarithmic per-stage budget `stageDlBudget k`, for EVERY viability predicate `V`,
         `firstAdmittedProposal` rejects EVERY flat candidate list `cands : List (List Nat)`
         (`= none`, capability `0`) while the coupled staged learner solves every stage `k + 1`
         (`capability = 1`, non-stagnating for all `k ≥ 1`). -/
theorem unified_closed_loop_intelligence_sound_and_scaling :
    (((∀ (S : Type) (e n : Nat) (codebook : List (S × List Bool)) (s : S) (cw rx : List Bool),
        CodebookWellSeparated e n codebook →
        (s, cw) ∈ codebook →
        rx.length = n →
        hammingDist cw rx ≤ e →
        decodeBoundedGlitch codebook rx e = some s) ∧
      (∀ (eR dR : Nat) (hD : 0 < dR) (_hePos : 0 < eR) (h2e : 2 * eR < dR),
        ratLt (maj3ErrorRat eR dR hD (by omega)) ⟨eR, dR, hD⟩) ∧
      ratLt (maj3ErrorRat 1 10 (by decide) (by decide)) ⟨1, 10, by decide⟩ ∧
      (∀ {m : Nat} {A : Type} (W : DetProblem (RawVec m) A) (mask : Fin m → Bool)
          (hSuff : SufficientFeatureMask W mask)
          (solAbs : Solution (projectedProblem W mask).toProblem),
        let C := featureSpaceCompression W mask hSuff
        let solConc := liftAbstractSolution C rfl solAbs
        solConc.path.actions = solAbs.path.actions ∧
        solConc.path.length = solAbs.path.length ∧
        solConc.path.execCost = solAbs.path.execCost ∧
        W.desired solConc.target = true) ∧
      (∀ {S A : Type} (G : DetGraph S A) (home : S) (V inBasin : S → Bool)
          (basin : SafeReversibleBasin G home V inBasin) (s0 : S) (acts : List A),
        staysInBasin G inBasin s0 acts = true →
        isViablePlan G V s0 acts = true ∧
        ∃ sEnd : S,
          execActions G s0 acts = some sEnd ∧
          execActions G s0 (acts ++ basin.returnPath sEnd) = some home ∧
          isViablePlan G V s0 (acts ++ basin.returnPath sEnd) = true) ∧
      (∀ {S A O : Type} (sys : ObsSystem S A O) (V : S → Bool)
          (initSet : S → Prop) (h : List A),
        IsViableHomingSequence sys V initSet h →
        ∀ s : S, initSet s → V (runProbePath sys s h) = true) ∧
      (∀ (t1 t2 : List Nat) (tmpl : ParamSkillExpr) (args1 args2 : List Nat)
          (actionBits : Nat) (rest : List Bool),
        antiUnifyPair t1 t2 = some (tmpl, args1, args2) →
        WellFormedParamExpr actionBits tmpl →
        evalParamTemplate args1 tmpl = some t1 ∧
        evalParamTemplate args2 tmpl = some t2 ∧
        decodeParamLibrary actionBits (paramExprSize tmpl) 2
          (encodeParamLibrary actionBits [tmpl] ++ rest) = some ([tmpl], rest)) ∧
      (∀ {S1 A1 S2 A2 : Type} [DecidableEq S2]
          {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
          (spec : PartialMorphismSpec W1 W2) (acts : List A1) (sEnd : S1),
        execActions W1.graph W1.current acts = some sEnd →
        W1.desired sEnd = true →
        BoundedRepairTrace spec W1.current acts →
        ∃ (plan2 : List A2) (k : Nat),
          transferWithRepair spec W1.current acts = some (plan2, k) ∧
          isValidPlan W2 plan2 = true ∧
          plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
          detExecCost W2.graph W2.current plan2 ≤
            detExecCost W1.graph W1.current acts +
              acts.length * spec.costSlack + k * spec.maxRepairCost) ∧
      (∀ {S A : Type} (P : DetProblem S A) (V : S → Bool)
          (actionBits maxBits : Nat) (cands : List (List A)) (plan : List A),
        firstAdmittedProposal P V actionBits maxBits cands = some plan →
        isSafeValidPlan P V plan = true ∧
        (∀ (k : Nat), k ≤ plan.length →
          ∃ sk : S, execActions P.graph P.current (plan.take k) = some sk ∧ V sk = true)) ∧
      (∀ {S A : Type} (initLib : SkillLibrary A) (V : S → Bool)
          (suite : List (DetProblem S A)) (actionBits maxBits : Nat)
          (proposer : Nat → List (List A)) (t1 t2 : Nat),
        t1 ≤ t2 →
        libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer t1) V suite ≤
        libraryCapability (runFirewallRounds initLib V suite actionBits maxBits proposer t2) V suite) ∧
      (∀ {V : Type} (valFn : Nat → V) (h : Nat), 3 ≤ h →
        indexNodeCount (balancedIndex valFn h) = 2 ^ h - 1 ∧
        ∀ k : Nat, indexLookupSteps (balancedIndex valFn h) k ≤ h + 1 ∧
          indexLookupSteps (balancedIndex valFn h) k < indexNodeCount (balancedIndex valFn h)) ∧
      (∀ {S A : Type} (G : DetGraph S A) (midOk desired : S → Bool) (s0 sMid : S)
          (subA subB : List A),
        execActions G s0 subA = some sMid →
        midOk sMid = true →
        (∀ sGoal : S, execActions G sMid subB = some sGoal → desired sGoal = false) →
        localizeCompositeBlame G midOk desired s0 subA subB = .blameSecond ∧
        minimalBlameRepair subA subB .blameSecond = [subA] ∧
        ∀ (rediscoverA rediscoverB : Nat), 1 ≤ rediscoverA →
          minimalRepairCost rediscoverA rediscoverB .blameSecond <
            wholeChainRecoveryCost rediscoverA rediscoverB .blameSecond) ∧
      (∀ (maxScore delta s0 : Nat), 0 < delta → s0 ≤ maxScore →
        ∀ (propose : List Bool → Nat) (T : Nat),
          let stF := runAdaptiveLadder maxScore delta propose T ⟨s0, 0, []⟩
          let K := (maxScore - s0) / delta
          stF.promotions ≤ K ∧
          ((allTranscriptBits T).filter (fun b => decide (hammingWeight b ≤ K))).length ≤
            (T + 1) ^ K)) ∧
     (CodebookWellSeparated 1 3 closedLoopCodebook ∧
      (let hSuff :=
          (relevant_feature_projection_is_exact_sound_quotient.2.2.1 2 2 (by decide)).2.2.2.2.1
       let lifted :=
          liftAbstractSolution
            (featureSpaceCompression (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2) hSuff)
            rfl l2AbstractSolution
       lifted.path.actions = l2UnlockPlan2 ∧
       lifted.path.length = 2 ∧
       (distractorUnlockWorld 2 2).desired lifted.target = true) ∧
      ¬ Nonempty (ConceptWorldIso (sourceChain 5) hazardDetourChain5) ∧
      hazardDetourViable hazardDetourState5 = false ∧
      isValidPlan hazardDetourChain5 decoyHazardDetourPlan5 = true ∧
      isSafeValidPlan hazardDetourChain5 hazardDetourViable decoyHazardDetourPlan5 = false ∧
      runClosedLoopStage [] = none ∧
      ∀ (lock : Bool),
        let rx := if lock then corruptedLockBReadout else corruptedLockAReadout
        let expTarget : Fin 4 := if lock then ⟨3, by decide⟩ else ⟨2, by decide⟩
        ∃ out : ClosedLoopStageOutcome,
          runClosedLoopStage rx = some out ∧
          out.decodedLock = lock ∧
          out.l2DiscoveredMaskGoal = true ∧
          out.l2ProjectedPlan = l2UnlockPlan2 ∧
          out.l2RawStateCount = 16 ∧
          out.l2ProjectedStateCount = 4 ∧
          isSafeValidPlan (vaultGoalProblem lock) vaultViable out.vaultProbePlan = true ∧
          decodeParamLibrary 3 (paramExprSize out.decodedTemplate) 2 out.encodedLibBits =
            some ([out.decodedTemplate], []) ∧
          out.unseenTargetIdx = expTarget ∧
          1 ≤ out.indexLookupKey ∧
          out.indexLookupKey ≤ 15 ∧
          out.indexLookupStepCount ≤ 5 ∧
          isValidPlan (targetTaskWorldNat 4 expTarget) out.synthesizedTargetTrace = true ∧
          out.repairDefectCount = 1 ∧
          out.admittedPlan.length = 6 ∧
          detExecCost hazardDetourGraph5 hazardDetourChain5.current out.admittedPlan = 6 ∧
          isSafeValidPlan hazardDetourChain5 hazardDetourViable out.admittedPlan = true ∧
          out.ladderStateAfter.promotions = 1 ∧
          out.preShiftVerdict = .healthy ∧
          out.postShiftVerdict = .blameSecond ∧
          out.survivingAfterBlame = [out.prefixSubSkill] ∧
          out.recoveredVerdict = .healthy ∧
          isSafeValidPlan shiftedHazardDetourWorld5 hazardDetourViable out.recoveredPlan = true)) ∧
    ((∀ (d k actionBits : Nat), 2 ≤ d → 1 ≤ k → 2 ≤ actionBits →
        (coupledStageWorld d (k + 1)).desired (coupledStageWorld d (k + 1)).current = false ∧
        paramSkillBits actionBits (coupledStageExpr k) = stageDlBudget k ∧
        stageDlBudget k = 8 + 2 * eliasGammaBits (k - 1) ∧
        stageDlBudget k < flatBits actionBits (2 ^ k * d) ∧
        (∃ tr : List Nat,
          execParamSkill (coupledStageWorld d (k + 1)).graph (coupledCurriculumLib d k) [] k
            (coupledStageExpr k) (coupledStageWorld d (k + 1)).current =
            some (⟨2 ^ k * d, Nat.lt_succ_self (2 ^ k * d)⟩, tr) ∧
          tr.length = 2 ^ k * d ∧
          detExecCost (coupledStageWorld d (k + 1)).graph (coupledStageWorld d (k + 1)).current tr =
            2 ^ k * d ∧
          isValidPlan (coupledStageWorld d (k + 1)) tr = true) ∧
        (∀ (V : Fin (coupledHorizon d (k + 1) + 1) → Bool) (cands : List (List Nat)),
          firstAdmittedProposal (coupledStageWorld d (k + 1)) V
            actionBits (stageDlBudget k) cands = none)) ∧
     (∀ (d k actionBits : Nat), 2 ≤ d → 4 ≤ k → 2 ≤ actionBits →
        paramLibBits actionBits (coupledCurriculumLib d k) <
          flatBits actionBits (2 ^ (k - 1) * d)) ∧
     (∀ (d k actionBits : Nat) (rest : List Bool),
        2 ≤ d → 1 ≤ k → d ≤ 2 ^ actionBits →
        decodeParamLibrary actionBits (max 3 (2 * d - 1)) (k + 1)
          (encodeParamLibrary actionBits (coupledCurriculumLib d k) ++ rest) =
          some (coupledCurriculumLib d k, rest) ∧
        (encodeParamLibrary actionBits (coupledCurriculumLib d k)).length =
          paramLibBits actionBits (coupledCurriculumLib d k))) := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro S e n codebook s cw rx hSep hMem hLen hNear
    exact (bounded_glitch_majority_sensor_recovery.2.1 S e n codebook s cw rx hSep hMem hLen hNear).1
  · intro eR dR hD hePos h2e
    exact exact_rational_stochastic_verifier_and_safe_basin.1.1 eR dR hD hePos h2e
  · exact exact_rational_stochastic_verifier_and_safe_basin.1.2.2.2.1.1
  · intro m A W mask hSuff solAbs
    have hLift := relevant_feature_projection_is_exact_sound_quotient.1 W mask hSuff solAbs
    exact ⟨hLift.1, hLift.2.1, hLift.2.2.1, hLift.2.2.2.2.2⟩
  · intro S A G home V inBasin basin s0 acts hStay
    have hInv := exact_rational_stochastic_verifier_and_safe_basin.2.2.2.1 G home V inBasin basin s0 acts hStay
    rcases hInv.2.2 with ⟨sEnd, hExec, _, _, _, _, hRoundHome, hRoundViable⟩
    exact ⟨hInv.1, ⟨sEnd, hExec, hRoundHome, hRoundViable⟩⟩
  · intro S A O sys V initSet h hHoming s hInit
    exact ((reset_free_viable_homing_identifies_live_state.1.1 sys V initSet h hHoming).1 s hInit).1
  · intro t1 t2 tmpl args1 args2 actionBits rest hAu hWf
    have hEval := prefix_free_codec_call_args_and_anti_unification.2.2.1.1 t1 t2 tmpl args1 args2 hAu
    have hDec :=
      (prefix_free_codec_call_args_and_anti_unification.1.2.2.2 actionBits (paramExprSize tmpl) 2
        [tmpl] rest
        (fun e he => by
          simp only [List.mem_singleton] at he
          rw [he]
          exact ⟨hWf, Nat.le_refl _⟩)
        (by simp)).1
    exact ⟨hEval.1, hEval.2, hDec⟩
  · intro S1 A1 S2 A2 _ W1 W2 spec acts sEnd hExec1 hGoal1 hTrace
    have hRep :=
      (approximate_morphism_transfer_bounded_repair.1 spec acts sEnd hExec1 hGoal1).2 hTrace
    rcases hRep with ⟨plan2, k, hTrans, hValid, _, hLenBound, _, hCostBound, _⟩
    exact ⟨plan2, k, hTrans, hValid, hLenBound, hCostBound⟩
  · intro S A P V actionBits maxBits cands plan hAdm
    have hFw := untrusted_proposer_firewall_sound_monotone_and_oracle_free.1.1 P V actionBits maxBits cands plan hAdm
    exact ⟨hFw.1, hFw.2.2.2.1⟩
  · intro S A initLib V suite actionBits maxBits proposer t1 t2 hLe
    exact untrusted_proposer_firewall_sound_monotone_and_oracle_free.2.1.1 initLib V suite actionBits maxBits proposer t1 t2 hLe
  · intro V valFn h hGe
    have hIdx := autonomous_skill_indexing_multislot_and_blame_sound.1.2.2.2 valFn h hGe
    exact ⟨hIdx.2.1, hIdx.2.2.2.2.1⟩
  · intro S A G midOk desired s0 sMid subA subB hA hMid hBFail
    have hBl := autonomous_skill_indexing_multislot_and_blame_sound.2.2.2.2.1 G midOk desired s0 sMid subA subB hA hMid hBFail
    exact ⟨hBl.1, hBl.2.1, hBl.2.2.2.2⟩
  · intro maxScore delta s0 hDelta hs0 propose T
    have hLad := blum_hardt_ladder_promotion_bound maxScore delta s0 hDelta hs0 propose T
    exact ⟨hLad.2.2.2.1, hLad.2.2.2.2.2.2.2.2.2.1⟩
  · have hSuffL2 :
        SufficientFeatureMask (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2) :=
      (relevant_feature_projection_is_exact_sound_quotient.2.2.1 2 2 (by decide)).2.2.2.2.1
    have hLiftL2 :=
      relevant_feature_projection_is_exact_sound_quotient.1
        (distractorUnlockWorld 2 2) (relevantPrefixMask 2 2) hSuffL2 l2AbstractSolution
    refine ⟨closedLoopCodebook_wellSeparated,
      ⟨hLiftL2.1, hLiftL2.2.1, hLiftL2.2.2.2.2.2⟩,
      sourceChain5_not_iso_hazardDetourChain5,
      by decide,
      by decide,
      by decide,
      rfl, ?_⟩
    intro lock
    exact runClosedLoopStage_witness lock
  · intro d k actionBits hd hk hAct
    have hSolve := coupledStageExpr_solves_next_stage d k hd hk
    exact ⟨hSolve.1,
      coupledStageExpr_bits actionBits k,
      rfl,
      stageDlBudget_lt_flatBits d k actionBits hd hk hAct,
      hSolve.2,
      blind_flat_solver_blocked_by_stage_budget d k actionBits hd hk hAct⟩
  · intro d k actionBits hd hk hAct
    exact paramLibBits_coupledCurriculumLib_lt_flatBits d k actionBits hd hk hAct
  · intro d k actionBits rest hd hk hFit
    have hLibLen : (coupledCurriculumLib d k).length + 1 ≤ k + 1 := by
      rw [coupledCurriculumLib_length]
      exact Nat.le_refl _
    exact prefix_free_codec_call_args_and_anti_unification.1.2.2.2
      actionBits (max 3 (2 * d - 1)) (k + 1) (coupledCurriculumLib d k) rest
      (coupledCurriculumLib_wellFormed actionBits d (by omega) hFit k)
      hLibLen

end Link
