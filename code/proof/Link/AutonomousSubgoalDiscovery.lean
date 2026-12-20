import Link.AdaptiveRealizability

/-!
# Link.AutonomousSubgoalDiscovery: Data-Driven Causal Subgoal Discovery & Cycle Obstruction

This module removes the hand-supplied subgoal-ordering assumption of Theorem 13
(`Link.AdaptiveRealizability`) on factored discrete milestone worlds, proving both
sound autonomous causal chain extraction from observed slot-flip transitions and
the matching negative-control obstruction for cyclic prerequisite locks:

1. **Theorem 16 (`autonomous_causal_subgoal_discovery_soundness`)**:
   - *Data-Driven Non-Clobbering Lifting*: Formalizes `FactoredMilestoneWorld` over an
     arbitrary `ActionGraph S A` equipped with a `k`-slot sensor readout (`slotVal`),
     together with pure computable discovery functions `inferPrereqMap`,
     `discoverUnlockOrder`, and `buildDiscoveredSubgoalChain` driven by observed
     slot-flip transitions `obs : List (SlotObservation k)`. Proves that any acyclic
     unlock chain extracted from observed transitions satisfies the non-clobbering
     invariant and lifts via `SubgoalChain` + `solveViaSubgoalChain` into a verified
     end-to-end `Solution P`.
   - *Executing Autonomous Horizon Escape*: On the `k`-stage depth-`d` factored
     milestone binary tree (`k ≥ 2`, `d ≥ 2`), where the factored world provides the
     slot-sensor readout `treeSlotState d` and `observedTreeMilestoneTransitions k d`
     is a pre-supplied offline transition log witnessing all `k` slot crossings
     (including the goal crossing), proves that `inferPrereqMap` and
     `discoverUnlockOrder` autonomously extract the exact causal unlock ordering over
     the `k` slots (without discovering `d` or the state-space slot abstraction itself),
     and that `autonomousHierarchicalSolver` solves `binaryTreeProblem (k * d)` with
     online sequential BFS expansions `discoverySteps = k * (2^d - 1) < 2^(k * d) - 1`
     (measuring online hierarchical BFS expansions rather than offline log-collection
     or prerequisite-inference cost), whereas flat `blindTreeSolver fuel'` fails that
     step budget for EVERY `fuel' : Nat`.
2. **Theorem 17 (`dependency_cycle_obstruction_for_monotone_unlock`)**:
   - *Cyclic Unreachability*: In the 2-slot mutual-prerequisite cyclic lock
     (`unlockA` requires `slotB = true`, `unlockB` requires `slotA = true`, starting
     at `(false, false)`), NO finite action sequence can ever reach `(true, true)` and
     no `Solution` exists.
   - *Fail-Closed Cycle Detection*: Proves that the deterministic cycle detector
     `hasUnlockCycle` returns `true` on every prerequisite graph containing a nonempty
     closed cycle (including the 2-slot mutual cycle, where `discoverUnlockOrder` returns
     `none`) and returns `false` on every valid linear unlock chain `0 → 1 → ... → (k - 1)`.

All proofs are 100% constructive and kernel-checked with zero classical choice and zero
custom postulates.

Scope:
- Proves sound autonomous causal unlock-ordering extraction and non-clobbering
  `SubgoalChain` lifting on factored discrete milestone worlds that supply a slot-sensor
  readout (`slotVal` / `treeSlotState d`) and an observed slot-flip log `obs` satisfying
  `hInfer` (`inferPrereqMap k obs = W.prereq`) together with `FactoredMilestoneWorld.monotoneUnlock`.
- Proves exact non-vacuous autonomous unlock-order recovery from the offline log
  `observedTreeMilestoneTransitions k d` and exact online BFS expansion separation
  against flat blind BFS on the parameterized `k`-stage depth-`d` milestone binary tree.
- Proves unreachability of mutual-prerequisite cyclic monotone locks and exact
  fail-closed behavior of `hasUnlockCycle` on cyclic versus linear prerequisite graphs.
- Lean-vs-TypeScript scope delta: this Lean module formalizes the single-prerequisite
  monotone fragment (guarded by `hInfer` and `FactoredMilestoneWorld.monotoneUnlock`,
  measuring online BFS `discoverySteps` over the discovered chain); the companion
  TypeScript runtime (`code/base/autonomous-subgoal.ts`) extends this fragment with
  clobber filtering, unobserved-prerequisite and contradictory-slot `unreachable_goal`
  fail-closure, multi-parent DAG Kahn topological sorting with Hasse transitive
  reduction, and exact Tarjan SCC cycle isolation.

Does not prove:
- Discovery of the depth parameter `d` or discovery of state-space slot abstractions in
  opaque unfactored graphs lacking a factored slot-sensor readout.
- Online log-collection cost or prerequisite-inference cost inside `discoverySteps`
  (Theorem 16 Part 2 uses the pre-supplied offline transition log
  `observedTreeMilestoneTransitions k d` and meters online hierarchical BFS expansions).
- Elimination of observational confounding on passive logs: pre-state intersection
  requires observational coverage and diversity, and cannot rule out coincidental
  always-on monotone distractors seen on a single rollout without counterfactual
  interventions.
- Automatic discovery of unobserved milestone slots that never flip in `obs`, or
  tractability in arbitrary PSPACE-hard domains with non-monotone multi-key clobbering
  cycles.
- Completeness of Lean's single-prerequisite chains for arbitrary multi-parent DAGs
  (handled by Kahn topological sorting and Tarjan SCC in the companion runtime).
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Observed Slot-Flip Transitions & Data-Driven Prerequisite Discovery
-/

/-- One raw observed discrete transition over `k` factored Boolean milestone slots. -/
structure SlotObservation (k : Nat) where
  before : Fin k → Bool
  after : Fin k → Bool

/-- All observed transitions in `obs` that flip slot `j` from `false` to `true`. -/
def unlocksFor {k : Nat} (obs : List (SlotObservation k)) (j : Fin k) :
    List (SlotObservation k) :=
  obs.filter (fun o => !o.before j && o.after j)

/-- Pure data-driven test: slot `p ≠ j` is an observed necessary prerequisite of `j`
    iff `j` was observed to unlock at least once and `p` was already `true` before
    every observed unlock of `j`. -/
def isNecessaryPrereq {k : Nat} (obs : List (SlotObservation k)) (p j : Fin k) : Bool :=
  !(unlocksFor obs j).isEmpty && decide (p ≠ j) && (unlocksFor obs j).all (fun o => o.before p)

/-- Count of observed necessary prerequisites of slot `s` across all `k` slots. -/
def prereqCount (k : Nat) (obs : List (SlotObservation k)) (s : Fin k) : Nat :=
  (List.finRange k).countP (fun q => isNecessaryPrereq obs q s)

private def pickBestPrereq {k : Nat} (score : Fin k → Nat) (isCand : Fin k → Bool) :
    List (Fin k) → Option (Fin k) → Option (Fin k)
  | [], best => best
  | p :: rest, best =>
    if isCand p then
      match best with
      | none => pickBestPrereq score isCand rest (some p)
      | some b =>
        if score b < score p then
          pickBestPrereq score isCand rest (some p)
        else
          pickBestPrereq score isCand rest (some b)
    else
      pickBestPrereq score isCand rest best

/-- Extract the direct causal prerequisite of each slot `j` purely from raw observed
    transitions `obs`: selects the necessary prerequisite `p` of `j` with the highest
    observed ancestor count (the immediate predecessor in the unlock order). -/
def inferPrereqMap (k : Nat) (obs : List (SlotObservation k)) (j : Fin k) : Option (Fin k) :=
  pickBestPrereq (prereqCount k obs) (fun p => isNecessaryPrereq obs p j) (List.finRange k) none

private def memFinList {k : Nat} (x : Fin k) : List (Fin k) → Bool
  | [] => false
  | y :: rest => decide (x = y) || memFinList x rest

private theorem mem_of_memFinList_eq_true {k : Nat} (x : Fin k) :
    ∀ (l : List (Fin k)), memFinList x l = true → x ∈ l
  | [], h => by cases h
  | y :: rest, h => by
    unfold memFinList at h
    cases hEq : decide (x = y) with
    | true =>
      have hXy : x = y := of_decide_eq_true hEq
      subst hXy
      exact List.mem_cons_self ..
    | false =>
      simp only [hEq, Bool.false_or] at h
      exact List.mem_cons_of_mem y (mem_of_memFinList_eq_true x rest h)

/-- Deterministic bounded backward walk along a prerequisite map `prereq`, returning
    `some [u_0, ..., goal]` in forward execution order or `none` if a cycle is hit. -/
def walkPrereqBack {k : Nat} :
    Nat → (Fin k → Option (Fin k)) → Fin k → List (Fin k) → Option (List (Fin k))
  | 0, _, _, _ => none
  | fuel + 1, prereq, cur, acc =>
    if memFinList cur acc then
      none
    else
      match prereq cur with
      | none => some (cur :: acc)
      | some prev => walkPrereqBack fuel prereq prev (cur :: acc)

/-- Autonomously extract an ordered acyclic unlock chain ending at `goal` from a
    prerequisite map `prereq` (failing closed with `none` on any cycle). -/
def discoverUnlockOrder (k : Nat) (prereq : Fin k → Option (Fin k)) (goal : Fin k) :
    Option (List (Fin k)) :=
  walkPrereqBack k prereq goal []

/-- Deterministic cycle detector on `k`-slot prerequisite graphs: returns `true` iff
    some slot fails to reach a base unlock within `k` steps without revisiting a slot. -/
def hasUnlockCycle (k : Nat) (prereq : Fin k → Option (Fin k)) : Bool :=
  (List.finRange k).any (fun s => (discoverUnlockOrder k prereq s).isNone)

/-- Canonical linear unlock prerequisite map `0 → 1 → ... → (k - 1)`. -/
def linearPrereq (k : Nat) (j : Fin k) : Option (Fin k) :=
  if h : j.val = 0 then none else some ⟨j.val - 1, by omega⟩

/-!
## 2. Factored Milestone Worlds & Non-Clobbering `SubgoalChain` Lifting
-/

/-- A factored discrete milestone world over an `ActionGraph S A` with `k` Boolean
    milestone slots: whenever a slot's prerequisite is satisfied in state `s`, there is
    a constructive path unlocking `slot` without clobbering any previously unlocked slot. -/
structure FactoredMilestoneWorld {S A : Type} (G : ActionGraph S A) (k : Nat) where
  slotVal : S → Fin k → Bool
  prereq : Fin k → Option (Fin k)
  monotoneUnlock :
    ∀ (s : S) (slot : Fin k),
      (match prereq slot with | none => True | some p => slotVal s p = true) →
      Σ t : S, ActionPath G s t ×
        PLift (slotVal t slot = true ∧ ∀ u : Fin k, slotVal s u = true → slotVal t u = true)

private def IsPrereqStepList {k : Nat} (prereq : Fin k → Option (Fin k)) :
    List (Fin k) → Prop
  | [] => True
  | [_] => True
  | u :: v :: rest => prereq v = some u ∧ IsPrereqStepList prereq (v :: rest)

/-- Specification of a valid acyclic forward unlock chain terminating at `goal`. -/
def IsValidUnlockChain {k : Nat} (prereq : Fin k → Option (Fin k))
    (goal : Fin k) (chain : List (Fin k)) : Prop :=
  match chain with
  | [] => False
  | u :: rest =>
    prereq u = none ∧
    IsPrereqStepList prereq (u :: rest) ∧
    (u :: rest).getLast (by simp) = goal

private def AccTailInv {k : Nat} (prereq : Fin k → Option (Fin k))
    (goal cur : Fin k) : List (Fin k) → Prop
  | [] => cur = goal
  | next :: rest =>
    prereq next = some cur ∧
    IsPrereqStepList prereq (next :: rest) ∧
    (next :: rest).getLast (by simp) = goal

private theorem walkPrereqBack_valid {k : Nat} (prereq : Fin k → Option (Fin k)) (goal : Fin k) :
    ∀ (fuel : Nat) (cur : Fin k) (acc chain : List (Fin k)),
      AccTailInv prereq goal cur acc →
      walkPrereqBack fuel prereq cur acc = some chain →
      IsValidUnlockChain prereq goal chain
  | 0, _, _, _, _, hWalk => by cases hWalk
  | fuel + 1, cur, acc, chain, hInv, hWalk => by
    unfold walkPrereqBack at hWalk
    cases hCont : memFinList cur acc with
    | true =>
      simp only [hCont, ↓reduceIte] at hWalk
      cases hWalk
    | false =>
      simp only [hCont, Bool.false_eq_true, ↓reduceIte] at hWalk
      cases hPre : prereq cur with
      | none =>
        simp only [hPre] at hWalk
        injection hWalk with hEq
        subst hEq
        cases acc with
        | nil =>
          simp only [AccTailInv] at hInv
          exact ⟨hPre, trivial, by simp [hInv]⟩
        | cons next rest =>
          rcases hInv with ⟨hNext, hSteps, hLast⟩
          exact ⟨hPre, ⟨hNext, hSteps⟩, by simpa using hLast⟩
      | some prev =>
        simp only [hPre] at hWalk
        have hNewInv : AccTailInv prereq goal prev (cur :: acc) := by
          cases acc with
          | nil =>
            simp only [AccTailInv] at hInv
            exact ⟨hPre, trivial, by simp [hInv]⟩
          | cons next rest =>
            rcases hInv with ⟨hNext, hSteps, hLast⟩
            exact ⟨hPre, ⟨hNext, hSteps⟩, by simpa using hLast⟩
        exact walkPrereqBack_valid prereq goal fuel prev (cur :: acc) chain hNewInv hWalk

private theorem discoverUnlockOrder_valid {k : Nat} (prereq : Fin k → Option (Fin k))
    (goal : Fin k) (chain : List (Fin k))
    (hDisc : discoverUnlockOrder k prereq goal = some chain) :
    IsValidUnlockChain prereq goal chain :=
  walkPrereqBack_valid prereq goal k goal [] chain rfl hDisc

private theorem isPrereqStepList_getElem {k : Nat} (prereq : Fin k → Option (Fin k)) :
    ∀ (l : List (Fin k)), IsPrereqStepList prereq l →
      ∀ (r : Nat) (hR : r + 1 < l.length),
        prereq l[r + 1] = some l[r]
  | [], _, _, hR => by simp at hR
  | [_], _, _, hR => by simp at hR
  | _ :: v :: rest, ⟨hEdge, hRest⟩, 0, _ => hEdge
  | _ :: v :: rest, ⟨_, hRest⟩, r + 1, hR =>
    isPrereqStepList_getElem prereq (v :: rest) hRest r (by simp at hR ⊢; omega)

private theorem take_succ_eq_append_getElem {α : Type} :
    ∀ (l : List α) (i : Nat) (hi : i < l.length),
      l.take (i + 1) = l.take i ++ [l[i]]
  | [], _, hi => by simp at hi
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
    simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
    exact congrArg (x :: ·) (take_succ_eq_append_getElem xs i (by simp at hi; omega))

private theorem getElem_mem_take_of_lt {α : Type} (l : List α) (r n : Nat)
    (hRn : r < n) (hRl : r < l.length) :
    l[r] ∈ l.take n := by
  have hLen : r < (l.take n).length := by
    rw [List.length_take]
    exact Nat.lt_min.2 ⟨hRn, hRl⟩
  have hEq : (l.take n)[r] = l[r] := List.getElem_take
  rw [← hEq]
  exact List.getElem_mem hLen

private theorem prereq_map_ext {k : Nat} (p1 p2 : Fin k → Option (Fin k))
    (hExt : ∀ j, p1 j = p2 j) :
    ∀ (fuel : Nat) (cur : Fin k) (acc : List (Fin k)),
      walkPrereqBack fuel p1 cur acc = walkPrereqBack fuel p2 cur acc
  | 0, _, _ => rfl
  | fuel + 1, cur, acc => by
    unfold walkPrereqBack
    cases memFinList cur acc with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, hExt cur]
      cases p2 cur with
      | none => rfl
      | some prev => exact prereq_map_ext p1 p2 hExt fuel prev (cur :: acc)

/-- Constructively build a non-clobbering `SubgoalChain` of length `chain.length`
    directly from the unlock chain autonomously extracted from `obs`. -/
def buildDiscoveredSubgoalChain {S A : Type} {G : ActionGraph S A} {k : Nat}
    (W : FactoredMilestoneWorld G k)
    (obs : List (SlotObservation k))
    (hInfer : ∀ j, inferPrereqMap k obs j = W.prereq j)
    (goal : Fin k)
    (chain : List (Fin k))
    (hDisc : discoverUnlockOrder k (inferPrereqMap k obs) goal = some chain) :
    SubgoalChain G chain.length where
  stage i s := (chain.take i.val).all (fun slot => W.slotVal s slot)
  bridge i s hStage := by
    have hDiscW : discoverUnlockOrder k W.prereq goal = some chain := by
      unfold discoverUnlockOrder at hDisc ⊢
      rw [← prereq_map_ext (inferPrereqMap k obs) W.prereq hInfer k goal []]
      exact hDisc
    have hValid := discoverUnlockOrder_valid W.prereq goal chain hDiscW
    let target : Fin k := chain[i.val]
    have hPrereqSat :
        match W.prereq target with
        | none => True
        | some p => W.slotVal s p = true := by
      cases hChain : chain with
      | nil =>
        rw [hChain] at hValid
        exact False.elim hValid
      | cons u rest =>
        rw [hChain] at hValid
        rcases hValid with ⟨hHeadNone, hSteps, _⟩
        cases hI : i.val with
        | zero =>
          have hTargetEq : target = u := by
            show chain[i.val] = u
            simp [hChain, hI]
          rw [hTargetEq, hHeadNone]
          trivial
        | succ r =>
          have hLenEq : (u :: rest).length = chain.length := congrArg List.length hChain.symm
          have hR1 : r + 1 < (u :: rest).length := by
            have hi := i.isLt
            omega
          have hStep : W.prereq (u :: rest)[r + 1] = some (u :: rest)[r] :=
            isPrereqStepList_getElem W.prereq (u :: rest) hSteps r hR1
          have hTargetEq : target = (u :: rest)[r + 1] := by
            show chain[i.val] = (u :: rest)[r + 1]
            simp [hChain, hI]
          rw [hTargetEq, hStep]
          have hAll : ∀ slot ∈ chain.take (r + 1), W.slotVal s slot = true := by
            have hS : (chain.take (r + 1)).all (fun slot => W.slotVal s slot) = true := by
              simpa [hI] using hStage
            exact List.all_eq_true.1 hS
          have hMem : (u :: rest)[r] ∈ chain.take (r + 1) := by
            have hRl : r < chain.length := by
              have hi := i.isLt; omega
            have hEqElem : (u :: rest)[r] = chain[r] := by simp [hChain]
            rw [hEqElem]
            exact getElem_mem_take_of_lt chain r (r + 1) (Nat.lt_succ_self r) hRl
          exact hAll _ hMem
    let ⟨t, path, ⟨hTargetTrue, hPres⟩⟩ := W.monotoneUnlock s target hPrereqSat
    refine ⟨t, path, ⟨?_⟩⟩
    show (chain.take (i.val + 1)).all (fun slot => W.slotVal t slot) = true
    rw [take_succ_eq_append_getElem chain i.val i.isLt, List.all_append, List.all_cons, List.all_nil]
    have hPrevTrue : (chain.take i.val).all (fun slot => W.slotVal t slot) = true := by
      rw [List.all_eq_true]
      intro slot hMem
      have hOld : W.slotVal s slot = true := (List.all_eq_true.1 hStage) slot hMem
      exact hPres slot hOld
    rw [hPrevTrue, hTargetTrue]
    rfl

private theorem discoveredSubgoalChain_end_implies_goal {S A : Type} {G : ActionGraph S A} {k : Nat}
    (W : FactoredMilestoneWorld G k)
    (obs : List (SlotObservation k))
    (hInfer : ∀ j, inferPrereqMap k obs j = W.prereq j)
    (goal : Fin k)
    (chain : List (Fin k))
    (hDisc : discoverUnlockOrder k (inferPrereqMap k obs) goal = some chain)
    (s : S)
    (hFinal : (buildDiscoveredSubgoalChain W obs hInfer goal chain hDisc).stage
      ⟨chain.length, Nat.lt_succ_self chain.length⟩ s = true) :
    W.slotVal s goal = true := by
  have hDiscW : discoverUnlockOrder k W.prereq goal = some chain := by
    unfold discoverUnlockOrder at hDisc ⊢
    rw [← prereq_map_ext (inferPrereqMap k obs) W.prereq hInfer k goal []]
    exact hDisc
  have hValid := discoverUnlockOrder_valid W.prereq goal chain hDiscW
  have hAll : ∀ slot ∈ chain, W.slotVal s slot = true := by
    have hTake : chain.take chain.length = chain := List.take_length
    have hStage : (chain.take chain.length).all (fun slot => W.slotVal s slot) = true := hFinal
    rw [hTake] at hStage
    exact List.all_eq_true.1 hStage
  cases hChain : chain with
  | nil =>
    rw [hChain] at hValid
    exact False.elim hValid
  | cons u rest =>
    rw [hChain] at hValid hAll
    rcases hValid with ⟨_, _, hLast⟩
    have hGoalMem : goal ∈ u :: rest := by
      rw [← hLast]
      exact List.getLast_mem (by simp)
    exact hAll goal hGoalMem

/-!
## 3. Autonomous Milestone Binary Tree Discovery & Executing Sequential BFS Escape
-/

/-- Factored `k`-slot milestone readout of a binary-tree state `s` at stage depth `d`:
    slot `i` unlocks once `s` reaches depth `(i + 1) * d`. -/
def treeSlotState {k : Nat} (d s : Nat) (i : Fin k) : Bool :=
  decide (2 ^ ((i.val + 1) * d) ≤ s)

/-- Pre-supplied offline transition log witnessing all `k` threshold-crossing transitions
    of the `k`-stage depth-`d` binary tree: each observation `j` records the factored
    slot-sensor readout `treeSlotState d` before and after crossing depth `(j + 1) * d`
    via `2 ^ ((j + 1) * d - 1) ↦ 2 ^ ((j + 1) * d)`. -/
def observedTreeMilestoneTransitions (k d : Nat) : List (SlotObservation k) :=
  (List.finRange k).map (fun j =>
    { before := treeSlotState d (2 ^ ((j.val + 1) * d - 1))
      after := treeSlotState d (2 ^ ((j.val + 1) * d)) })

/-- Executing sequential BFS over an autonomously discovered list of stage depths. -/
def runDiscoveredTreeBfs (fuelPerStage : Nat) : List Nat → Nat → List Bool × Nat
  | [], _ => ([], 0)
  | goalDepth :: rest, curState =>
    let res := bfsSearch (treeStageProblem goalDepth curState) fuelPerStage [(curState, [])] 0
    match execActions (binaryTreeProblem goalDepth).graph curState res.1 with
    | none => (res.1, res.2)
    | some nextState =>
      let tail := runDiscoveredTreeBfs fuelPerStage rest nextState
      (res.1 ++ tail.1, res.2 + tail.2)

/-- Executing autonomous hierarchical solver: extracts the causal unlock ordering over the
    `k` factored slots from the offline log `observedTreeMilestoneTransitions k d` via
    `inferPrereqMap` + `discoverUnlockOrder`, fails closed if discovery returns `none`,
    and reports online sequential BFS expansions in `discoverySteps` (offline log
    collection and prerequisite inference are outside `discoverySteps`). -/
def autonomousHierarchicalSolver (k d fuelPerStage : Nat) : BoundedSolver Nat Bool :=
  let discoveredRun : List Bool × Nat :=
    if hK : 1 ≤ k then
      let obs := observedTreeMilestoneTransitions k d
      let prereq := inferPrereqMap k obs
      match discoverUnlockOrder k prereq ⟨k - 1, by omega⟩ with
      | none => ([], 0)
      | some chain =>
        runDiscoveredTreeBfs fuelPerStage (chain.map (fun slot => (slot.val + 1) * d)) 1
    else
      ([], 0)
  { descriptionBits := natBitWidth (k + 1) + natBitWidth (d + 1) + 4
    solve := fun _ => discoveredRun.1
    discoverySteps := fun _ => discoveredRun.2
    peakMemory := fun _ => 2 ^ d + k * d }

private theorem pow2_pos_auto (n : Nat) : 1 ≤ 2 ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ m ih => rw [Nat.pow_succ]; omega

private theorem pow2_lt_pow2_of_lt {a b : Nat} (h : a < b) : 2 ^ a < 2 ^ b := by
  obtain ⟨delta, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
  clear h
  induction delta with
  | zero =>
    rw [Nat.add_zero, Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_add_of_pos_right (pow2_pos_auto a)
  | succ m ih =>
    rw [← Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
    exact Nat.lt_trans ih (Nat.lt_add_of_pos_right (pow2_pos_auto (a.succ + m)))

private theorem pow2_le_pow2_iff (a b : Nat) : 2 ^ a ≤ 2 ^ b ↔ a ≤ b := by
  constructor
  · intro h
    cases Nat.decLe a b with
    | isTrue hLe => exact hLe
    | isFalse hGt =>
      have hLt : b < a := Nat.lt_of_not_ge hGt
      have hStrict : 2 ^ b < 2 ^ a := pow2_lt_pow2_of_lt hLt
      omega
  · intro h
    exact Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem treeSlotState_before_eq {k : Nat} (d : Nat) (hd : 1 ≤ d) (j i : Fin k) :
    treeSlotState d (2 ^ ((j.val + 1) * d - 1)) i = decide (i.val < j.val) := by
  unfold treeSlotState
  rw [decide_eq_decide, pow2_le_pow2_iff]
  constructor
  · intro h
    have hPos : 1 ≤ (j.val + 1) * d := Nat.mul_pos (Nat.succ_pos j.val) (by omega)
    have hLt : (i.val + 1) * d < (j.val + 1) * d := by omega
    cases Nat.decLt i.val j.val with
    | isTrue hLtIJ => exact hLtIJ
    | isFalse hGe =>
      have hLe : j.val + 1 ≤ i.val + 1 := by omega
      have hMul := Nat.mul_le_mul_right d hLe
      omega
  · intro h
    have hLe : i.val + 1 ≤ j.val := h
    have hMul : (i.val + 1) * d ≤ j.val * d := Nat.mul_le_mul_right d hLe
    have hEq : (j.val + 1) * d = j.val * d + d := by rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem treeSlotState_after_eq {k : Nat} (d : Nat) (hd : 1 ≤ d) (j i : Fin k) :
    treeSlotState d (2 ^ ((j.val + 1) * d)) i = decide (i.val ≤ j.val) := by
  unfold treeSlotState
  rw [decide_eq_decide, pow2_le_pow2_iff]
  constructor
  · intro h
    cases Nat.decLe i.val j.val with
    | isTrue hLe => exact hLe
    | isFalse hGt =>
      have hStep : j.val + 2 ≤ i.val + 1 := by omega
      have hMul : (j.val + 2) * d ≤ (i.val + 1) * d := Nat.mul_le_mul_right d hStep
      have hAdd : (j.val + 2) * d = (j.val + 1) * d + d := by
        rw [show j.val + 2 = (j.val + 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
      omega
  · intro h
    exact Nat.mul_le_mul_right d (Nat.succ_le_succ h)

private theorem filter_finRange_eq_singleton {k : Nat} (j : Fin k) :
    (List.finRange k).filter (fun m => decide (m = j)) = [j] := by
  have hAux : ∀ (n : Nat) (hNk : n ≤ k) (j : Fin k),
      ((List.finRange n).map (Fin.castLE hNk)).filter (fun m => decide (m = j)) =
        if j.val < n then [j] else [] := by
    intro n
    induction n with
    | zero =>
      intro _ _
      simp
    | succ r ih =>
      intro hRk j
      have hFinSucc : List.finRange (r + 1) =
          (List.finRange r).map Fin.castSucc ++ [⟨r, Nat.lt_succ_self r⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 h2
          simp only [List.length_finRange] at h1
          cases Nat.decLt idx r with
          | isTrue hLt =>
            rw [List.getElem_finRange, List.getElem_append_left (by simp; omega)]
            simp
          | isFalse hGe =>
            have hEq : idx = r := by omega
            subst hEq
            rw [List.getElem_finRange, List.getElem_append_right (by simp)]
            simp
      rw [hFinSucc, List.map_append, List.filter_append]
      have hMapComp : ((List.finRange r).map Fin.castSucc).map (Fin.castLE hRk) =
          (List.finRange r).map (Fin.castLE (by omega)) := by
        rw [List.map_map]
        rfl
      rw [hMapComp, ih (by omega) j]
      simp only [List.map_singleton, List.filter_cons, List.filter_nil]
      cases Nat.decLt j.val r with
      | isTrue hLt =>
        have hLtS : j.val < r + 1 := by omega
        have hNe : (⟨r, by omega⟩ : Fin k) ≠ j := by
          intro hEq
          have := congrArg Fin.val hEq
          simp at this
          omega
        simp [hLt, hLtS, hNe]
      | isFalse hGe =>
        cases Nat.decEq j.val r with
        | isTrue hEqR =>
          have hLtS : j.val < r + 1 := by omega
          have hEqFin : (⟨r, by omega⟩ : Fin k) = j := Fin.ext hEqR.symm
          simp [hGe, hLtS, hEqFin]
        | isFalse hNeR =>
          have hNotLtS : ¬ j.val < r + 1 := by omega
          have hNe : (⟨r, by omega⟩ : Fin k) ≠ j := by
            intro hEq
            have := congrArg Fin.val hEq
            simp at this
            omega
          simp [hGe, hNotLtS, hNe]
  have hId : (List.finRange k).map (Fin.castLE (Nat.le_refl k)) = List.finRange k := by
    apply List.ext_getElem <;> simp
  have hInst := hAux k (Nat.le_refl k) j
  rw [hId] at hInst
  simpa [j.isLt] using hInst

private theorem unlocksFor_tree_eq {k : Nat} (d : Nat) (hd : 1 ≤ d) (j : Fin k) :
    unlocksFor (observedTreeMilestoneTransitions k d) j =
      [{ before := treeSlotState d (2 ^ ((j.val + 1) * d - 1))
         after := treeSlotState d (2 ^ ((j.val + 1) * d)) }] := by
  unfold unlocksFor observedTreeMilestoneTransitions
  rw [List.filter_map]
  have hPred : (fun m : Fin k =>
      !treeSlotState d (2 ^ ((m.val + 1) * d - 1)) j &&
      treeSlotState d (2 ^ ((m.val + 1) * d)) j) = (fun m : Fin k => decide (m = j)) := by
    funext m
    rw [treeSlotState_before_eq d hd m j, treeSlotState_after_eq d hd m j]
    cases Nat.decEq m.val j.val with
    | isTrue hEq =>
      have hFin : m = j := Fin.ext hEq
      subst hFin
      simp
    | isFalse hNe =>
      have hFinNe : m ≠ j := fun h => hNe (congrArg Fin.val h)
      cases Nat.decLt j.val m.val with
      | isTrue hLt => simp [hLt, hFinNe]
      | isFalse hGe =>
        have hNotLe : ¬ j.val ≤ m.val := by omega
        simp [hGe, hNotLe, hFinNe]
  show ((List.finRange k).filter (fun m : Fin k =>
      !treeSlotState d (2 ^ ((m.val + 1) * d - 1)) j &&
      treeSlotState d (2 ^ ((m.val + 1) * d)) j)).map _ = _
  rw [hPred, filter_finRange_eq_singleton j]
  rfl

private theorem isNecessaryPrereq_tree {k : Nat} (d : Nat) (hd : 1 ≤ d) (p j : Fin k) :
    isNecessaryPrereq (observedTreeMilestoneTransitions k d) p j = decide (p.val < j.val) := by
  unfold isNecessaryPrereq
  rw [unlocksFor_tree_eq d hd j]
  simp only [List.isEmpty_cons, Bool.not_false, Bool.true_and, List.all_cons, List.all_nil,
    Bool.and_true]
  rw [treeSlotState_before_eq d hd j p]
  cases Nat.decLt p.val j.val with
  | isTrue hLt =>
    have hNe : p ≠ j := fun h => by subst h; omega
    simp [hLt, hNe]
  | isFalse hGe =>
    simp [hGe]

private theorem countP_finRange_lt (k : Nat) (s : Fin k) :
    (List.finRange k).countP (fun q => decide (q.val < s.val)) = s.val := by
  have hAux : ∀ (n : Nat) (hNk : n ≤ k) (m : Nat),
      ((List.finRange n).map (Fin.castLE hNk)).countP (fun q => decide (q.val < m)) =
        min n m := by
    intro n
    induction n with
    | zero =>
      intro _ _
      simp
    | succ r ih =>
      intro hRk m
      have hFinSucc : List.finRange (r + 1) =
          (List.finRange r).map Fin.castSucc ++ [⟨r, Nat.lt_succ_self r⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 _
          simp only [List.length_finRange] at h1
          cases Nat.decLt idx r with
          | isTrue hLt =>
            rw [List.getElem_finRange, List.getElem_append_left (by simp; omega)]
            simp
          | isFalse hGe =>
            have hEq : idx = r := by omega
            subst hEq
            rw [List.getElem_finRange, List.getElem_append_right (by simp)]
            simp
      rw [hFinSucc, List.map_append, List.countP_append]
      have hMapComp : ((List.finRange r).map Fin.castSucc).map (Fin.castLE hRk) =
          (List.finRange r).map (Fin.castLE (by omega)) := by
        rw [List.map_map]; rfl
      rw [hMapComp, ih (by omega) m]
      simp only [List.map_singleton, List.countP_cons, List.countP_nil, Fin.val_castLE]
      cases Nat.decLt r m with
      | isTrue hLt => simp [hLt]; omega
      | isFalse hGe => simp [hGe]; omega
  have hId : (List.finRange k).map (Fin.castLE (Nat.le_refl k)) = List.finRange k := by
    apply List.ext_getElem <;> simp
  have hInst := hAux k (Nat.le_refl k) s.val
  rw [hId] at hInst
  rw [hInst]
  exact Nat.min_eq_right (Nat.le_of_lt s.isLt)

private theorem prereqCount_tree (k d : Nat) (hd : 1 ≤ d) (s : Fin k) :
    prereqCount k (observedTreeMilestoneTransitions k d) s = s.val := by
  unfold prereqCount
  have hEq : (fun q : Fin k => isNecessaryPrereq (observedTreeMilestoneTransitions k d) q s) =
      (fun q : Fin k => decide (q.val < s.val)) := by
    funext q
    exact isNecessaryPrereq_tree d hd q s
  rw [hEq]
  exact countP_finRange_lt k s

private theorem pickBestPrereq_ext {k : Nat} (s1 s2 : Fin k → Nat) (c1 c2 : Fin k → Bool)
    (hS : ∀ x, s1 x = s2 x) (hC : ∀ x, c1 x = c2 x) :
    ∀ (l : List (Fin k)) (best : Option (Fin k)),
      pickBestPrereq s1 c1 l best = pickBestPrereq s2 c2 l best
  | [], _ => rfl
  | p :: rest, best => by
    unfold pickBestPrereq
    rw [hC p]
    cases c2 p with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact pickBestPrereq_ext s1 s2 c1 c2 hS hC rest best
    | true =>
      simp only [↓reduceIte]
      cases best with
      | none => exact pickBestPrereq_ext s1 s2 c1 c2 hS hC rest (some p)
      | some b =>
        dsimp only
        rw [hS b, hS p]
        cases Nat.decLt (s2 b) (s2 p) with
        | isTrue hLt =>
          simp only [hLt, ↓reduceIte]
          exact pickBestPrereq_ext s1 s2 c1 c2 hS hC rest (some p)
        | isFalse hGe =>
          simp only [hGe, ↓reduceIte]
          exact pickBestPrereq_ext s1 s2 c1 c2 hS hC rest (some b)

private theorem pickBestPrereq_append {k : Nat} (score : Fin k → Nat) (isCand : Fin k → Bool) :
    ∀ (l1 l2 : List (Fin k)) (best : Option (Fin k)),
      pickBestPrereq score isCand (l1 ++ l2) best =
        pickBestPrereq score isCand l2 (pickBestPrereq score isCand l1 best)
  | [], _, _ => rfl
  | p :: rest, l2, best => by
    simp only [List.cons_append]
    cases hP : isCand p with
    | false =>
      simp only [pickBestPrereq, hP, Bool.false_eq_true, ↓reduceIte]
      exact pickBestPrereq_append score isCand rest l2 best
    | true =>
      cases best with
      | none =>
        simp only [pickBestPrereq, hP, ↓reduceIte]
        exact pickBestPrereq_append score isCand rest l2 (some p)
      | some b =>
        cases Nat.decLt (score b) (score p) with
        | isTrue hLt =>
          simp only [pickBestPrereq, hP, hLt, ↓reduceIte]
          exact pickBestPrereq_append score isCand rest l2 (some p)
        | isFalse hGe =>
          simp only [pickBestPrereq, hP, hGe, ↓reduceIte]
          exact pickBestPrereq_append score isCand rest l2 (some b)

private theorem pickBestPrereq_finRange_lt (k : Nat) (j : Fin k) :
    pickBestPrereq Fin.val (fun p => decide (p.val < j.val)) (List.finRange k) none =
      linearPrereq k j := by
  have hPrefix : ∀ (n : Nat) (hNk : n ≤ k),
      pickBestPrereq Fin.val (fun p => decide (p.val < j.val))
        ((List.finRange n).map (Fin.castLE hNk)) none =
        if h : min n j.val = 0 then none else some ⟨min n j.val - 1, by omega⟩ := by
    intro n
    induction n with
    | zero =>
      intro _
      simp [pickBestPrereq]
    | succ r ih =>
      intro hRk
      have hFinSucc : List.finRange (r + 1) =
          (List.finRange r).map Fin.castSucc ++ [⟨r, Nat.lt_succ_self r⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 _
          simp only [List.length_finRange] at h1
          cases Nat.decLt idx r with
          | isTrue hLt =>
            rw [List.getElem_finRange, List.getElem_append_left (by simp; omega)]
            simp
          | isFalse hGe =>
            have hEq : idx = r := by omega
            subst hEq
            rw [List.getElem_finRange, List.getElem_append_right (by simp)]
            simp
      rw [hFinSucc, List.map_append, pickBestPrereq_append]
      have hMapComp : ((List.finRange r).map Fin.castSucc).map (Fin.castLE hRk) =
          (List.finRange r).map (Fin.castLE (by omega)) := by
        rw [List.map_map]; rfl
      rw [hMapComp, ih (by omega)]
      simp only [List.map_singleton, pickBestPrereq, Fin.val_castLE]
      cases Nat.decLt r j.val with
      | isTrue hLt =>
        simp only [decide_eq_true hLt, ↓reduceIte]
        have hMinR : min r j.val = r := Nat.min_eq_left (Nat.le_of_lt hLt)
        have hMinS : min (r + 1) j.val = r + 1 := Nat.min_eq_left hLt
        cases r with
        | zero =>
          simp only [hMinR, hMinS, ↓reduceDIte]
          apply congrArg some
          exact Fin.ext rfl
        | succ m =>
          have hNe0 : ¬ min (m + 1) j.val = 0 := by omega
          have hNeS : ¬ min (m + 2) j.val = 0 := by omega
          simp only [hNe0, hNeS, ↓reduceDIte]
          have hLtScore : min (m + 1) j.val - 1 < m + 1 := by omega
          simp only [hLtScore, ↓reduceIte]
          apply congrArg some
          apply Fin.ext
          simp [hMinS]
      | isFalse hGe =>
        simp only [decide_eq_false hGe, Bool.false_eq_true, ↓reduceIte]
        have hMin1 : min r j.val = j.val := Nat.min_eq_right (Nat.le_of_not_lt hGe)
        have hMin2 : min (r + 1) j.val = j.val := Nat.min_eq_right (by omega)
        simp only [hMin1, hMin2]
  have hId : (List.finRange k).map (Fin.castLE (Nat.le_refl k)) = List.finRange k := by
    apply List.ext_getElem <;> simp
  have hInst := hPrefix k (Nat.le_refl k)
  rw [hId] at hInst
  have hMin : min k j.val = j.val := Nat.min_eq_right (Nat.le_of_lt j.isLt)
  rw [hInst]
  unfold linearPrereq
  simp only [hMin]

private theorem inferPrereqMap_tree (k d : Nat) (hd : 1 ≤ d) (j : Fin k) :
    inferPrereqMap k (observedTreeMilestoneTransitions k d) j = linearPrereq k j := by
  unfold inferPrereqMap
  rw [pickBestPrereq_ext (prereqCount k (observedTreeMilestoneTransitions k d)) Fin.val
        (fun p => isNecessaryPrereq (observedTreeMilestoneTransitions k d) p j)
        (fun p => decide (p.val < j.val))
        (fun x => prereqCount_tree k d hd x)
        (fun x => isNecessaryPrereq_tree d hd x j)]
  exact pickBestPrereq_finRange_lt k j

private theorem walkPrereqBack_linear (k : Nat) :
    ∀ (m : Nat) (hm : m < k) (fuel : Nat) (hFuel : m + 1 ≤ fuel) (acc : List (Fin k)),
      (∀ x ∈ acc, m < x.val) →
      walkPrereqBack fuel (linearPrereq k) ⟨m, hm⟩ acc =
        some ((List.finRange (m + 1)).map (Fin.castLE (by omega)) ++ acc)
  | 0, hm, fuel, hFuel, acc, hAcc => by
    cases fuel with
    | zero => omega
    | succ f =>
      unfold walkPrereqBack
      have hNotCont : memFinList ⟨0, hm⟩ acc = false := by
        cases hC : memFinList ⟨0, hm⟩ acc with
        | false => rfl
        | true =>
          have hMem : (⟨0, hm⟩ : Fin k) ∈ acc := mem_of_memFinList_eq_true ⟨0, hm⟩ acc hC
          have hGt := hAcc ⟨0, hm⟩ hMem
          simp at hGt
      simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, linearPrereq, ↓reduceDIte]
      rfl
  | r + 1, hm, fuel, hFuel, acc, hAcc => by
    cases fuel with
    | zero => omega
    | succ f =>
      unfold walkPrereqBack
      have hNotCont : memFinList ⟨r + 1, hm⟩ acc = false := by
        cases hC : memFinList ⟨r + 1, hm⟩ acc with
        | false => rfl
        | true =>
          have hMem : (⟨r + 1, hm⟩ : Fin k) ∈ acc := mem_of_memFinList_eq_true ⟨r + 1, hm⟩ acc hC
          have hGt := hAcc ⟨r + 1, hm⟩ hMem
          simp at hGt
      have hPre : linearPrereq k ⟨r + 1, hm⟩ = some ⟨r, by omega⟩ := by
        simp [linearPrereq]
      simp only [hNotCont, Bool.false_eq_true, ↓reduceIte, hPre]
      have hNewAcc : ∀ x ∈ (⟨r + 1, hm⟩ : Fin k) :: acc, r < x.val := by
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hTl
        · simp
        · have hGt := hAcc x hTl; omega
      rw [walkPrereqBack_linear k r (by omega) f (by omega) (⟨r + 1, hm⟩ :: acc) hNewAcc]
      congr 1
      have hFinSucc : List.finRange (r + 2) =
          (List.finRange (r + 1)).map Fin.castSucc ++ [⟨r + 1, Nat.lt_succ_self (r + 1)⟩] := by
        apply List.ext_getElem
        · simp
        · intro idx h1 _
          simp only [List.length_finRange] at h1
          cases Nat.decLt idx (r + 1) with
          | isTrue hLt =>
            rw [List.getElem_finRange, List.getElem_append_left (by simp; omega)]
            simp
          | isFalse hGe =>
            have hEq : idx = r + 1 := by omega
            subst hEq
            rw [List.getElem_finRange, List.getElem_append_right (by simp)]
            simp
      rw [hFinSucc, List.map_append, List.map_map, List.append_assoc]
      rfl

private theorem discoverUnlockOrder_linear_full (k : Nat) (hK : 1 ≤ k) :
    discoverUnlockOrder k (linearPrereq k) ⟨k - 1, by omega⟩ = some (List.finRange k) := by
  unfold discoverUnlockOrder
  have hWalk := walkPrereqBack_linear k (k - 1) (by omega) k (by omega) [] (fun _ h => by cases h)
  rw [hWalk, List.append_nil]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro idx h1 h2
    simp

private theorem runDiscoveredTreeBfs_eq_hierarchical (d fuelPerStage : Nat) :
    ∀ (rem stageIdx curState : Nat),
      runDiscoveredTreeBfs fuelPerStage
        ((List.range rem).map (fun i => (stageIdx + i + 1) * d)) curState =
      runHierarchicalTreeBfs d fuelPerStage rem stageIdx curState
  | 0, _, _ => rfl
  | r + 1, stageIdx, curState => by
    have hRange : List.range (r + 1) = 0 :: (List.range r).map (· + 1) :=
      List.range_succ_eq_map (n := r)
    rw [hRange, List.map_cons, List.map_map]
    unfold runDiscoveredTreeBfs runHierarchicalTreeBfs
    dsimp only
    have hHead : (stageIdx + 0 + 1) * d = (stageIdx + 1) * d := by simp
    rw [hHead]
    have hTailMap :
        (List.range r).map ((fun i => (stageIdx + i + 1) * d) ∘ (· + 1)) =
        (List.range r).map (fun i => (stageIdx + 1 + i + 1) * d) := by
      apply List.map_congr_left
      intro i _
      show (stageIdx + (i + 1) + 1) * d = (stageIdx + 1 + i + 1) * d
      have : stageIdx + (i + 1) + 1 = stageIdx + 1 + i + 1 := by omega
      rw [this]
    rw [hTailMap]
    cases execActions (binaryTreeProblem ((stageIdx + 1) * d)).graph curState
        (bfsSearch (treeStageProblem ((stageIdx + 1) * d) curState) fuelPerStage [(curState, [])] 0).1 with
    | none => rfl
    | some nextState =>
      dsimp only
      rw [runDiscoveredTreeBfs_eq_hierarchical d fuelPerStage r (stageIdx + 1) nextState]

private theorem autonomous_eq_hierarchical_run (k d fuelPerStage : Nat)
    (hk : 1 ≤ k) (hd : 1 ≤ d) :
    (autonomousHierarchicalSolver k d fuelPerStage).solve (binaryTreeProblem (k * d)) =
      (hierarchicalTreeSolver k d fuelPerStage).solve (binaryTreeProblem (k * d)) ∧
    (autonomousHierarchicalSolver k d fuelPerStage).discoverySteps (binaryTreeProblem (k * d)) =
      (hierarchicalTreeSolver k d fuelPerStage).discoverySteps (binaryTreeProblem (k * d)) ∧
    discoverUnlockOrder k (inferPrereqMap k (observedTreeMilestoneTransitions k d))
      ⟨k - 1, by omega⟩ = some (List.finRange k) := by
  have hDisc :
      discoverUnlockOrder k (inferPrereqMap k (observedTreeMilestoneTransitions k d))
        ⟨k - 1, by omega⟩ = some (List.finRange k) := by
    unfold discoverUnlockOrder
    rw [prereq_map_ext (inferPrereqMap k (observedTreeMilestoneTransitions k d)) (linearPrereq k)
          (inferPrereqMap_tree k d hd) k ⟨k - 1, by omega⟩ []]
    exact discoverUnlockOrder_linear_full k hk
  have hMapDepths :
      (List.finRange k).map (fun slot => (slot.val + 1) * d) =
      (List.range k).map (fun i => (0 + i + 1) * d) := by
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      simp
  have hRunEq :
      runDiscoveredTreeBfs fuelPerStage
        ((List.finRange k).map (fun slot => (slot.val + 1) * d)) 1 =
      runHierarchicalTreeBfs d fuelPerStage k 0 1 := by
    rw [hMapDepths]
    exact runDiscoveredTreeBfs_eq_hierarchical d fuelPerStage k 0 1
  refine ⟨?_, ?_, hDisc⟩
  · unfold autonomousHierarchicalSolver hierarchicalTreeSolver
    simp only [hk, ↓reduceDIte, hDisc, hRunEq]
  · unfold autonomousHierarchicalSolver hierarchicalTreeSolver
    simp only [hk, ↓reduceDIte, hDisc, hRunEq]

private def posTreeLeftSteps (n : Nat) :
    ∀ (steps : Nat) (s : { x : Nat // 1 ≤ x }),
      Σ t : { x : Nat // 1 ≤ x },
        ActionPath (posBinaryTreeProblem n).toProblem.graph s t ×
          PLift (t.val = 2 ^ steps * s.val)
  | 0, s => ⟨s, .nil s, ⟨by simp⟩⟩
  | r + 1, s =>
    let sNext : { x : Nat // 1 ≤ x } := ⟨2 * s.val, by have := s.property; omega⟩
    let ⟨t, pRest, ⟨hVal⟩⟩ := posTreeLeftSteps n r sNext
    ⟨t, .cons false rfl pRest, ⟨by
      rw [hVal, Nat.pow_succ]
      show 2 ^ r * (2 * s.val) = 2 ^ r * 2 * s.val
      rw [Nat.mul_assoc]⟩⟩

/-- Concrete non-vacuity witness showing `FactoredMilestoneWorld` is inhabited by every
    positive binary tree `posBinaryTreeProblem (k * d)` (`k ≥ 1`, `d ≥ 1`). -/
private def posBinaryTreeMilestoneWorld (k d : Nat) :
    FactoredMilestoneWorld (posBinaryTreeProblem (k * d)).toProblem.graph k where
  slotVal s i := treeSlotState d s.val i
  prereq := linearPrereq k
  monotoneUnlock s slot _ :=
    let steps := (slot.val + 1) * d
    let ⟨t, path, ⟨hVal⟩⟩ := posTreeLeftSteps (k * d) steps s
    ⟨t, path, ⟨⟨by
      unfold treeSlotState
      rw [decide_eq_true_eq, hVal]
      have hS : 1 ≤ s.val := s.property
      have hMul : 2 ^ steps * 1 ≤ 2 ^ steps * s.val := Nat.mul_le_mul_left _ hS
      simpa using hMul,
      fun u hU => by
        unfold treeSlotState at hU ⊢
        rw [decide_eq_true_eq] at hU ⊢
        rw [hVal]
        have hPow : 1 ≤ 2 ^ steps := pow2_pos_auto steps
        have hLe : 1 * s.val ≤ 2 ^ steps * s.val := Nat.mul_le_mul_right s.val hPow
        rw [Nat.one_mul] at hLe
        exact Nat.le_trans hU hLe⟩⟩⟩

private theorem posBinaryTreeMilestoneWorld_nonvacuous (k d : Nat) (hk : 2 ≤ k) (hd : 2 ≤ d) :
    Solvable (posBinaryTreeProblem (k * d)).toProblem := by
  let W := posBinaryTreeMilestoneWorld k d
  let obs := observedTreeMilestoneTransitions k d
  have hInfer : ∀ j : Fin k, inferPrereqMap k obs j = W.prereq j :=
    inferPrereqMap_tree k d (by omega)
  have hDisc : discoverUnlockOrder k (inferPrereqMap k obs) ⟨k - 1, by omega⟩ =
      some (List.finRange k) :=
    (autonomous_eq_hierarchical_run k d (2 ^ d) (by omega) (by omega)).2.2
  let C := buildDiscoveredSubgoalChain W obs hInfer ⟨k - 1, by omega⟩ (List.finRange k) hDisc
  have hStart : C.stage ⟨0, Nat.zero_lt_succ (List.finRange k).length⟩
      (posBinaryTreeProblem (k * d)).toProblem.current = true := rfl
  have hEnd : ∀ s, C.stage ⟨(List.finRange k).length, Nat.lt_succ_self _⟩ s = true →
      (posBinaryTreeProblem (k * d)).toProblem.desired s = true := by
    intro s hFin
    have hSlot := discoveredSubgoalChain_end_implies_goal W obs hInfer ⟨k - 1, by omega⟩
      (List.finRange k) hDisc s hFin
    have hK : (k - 1 + 1) * d = k * d := by
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
    simpa [W, posBinaryTreeMilestoneWorld, treeSlotState, posBinaryTreeProblem,
      DetProblem.toProblem, hK] using hSlot
  exact ⟨solveViaSubgoalChain C hStart hEnd⟩

/-- **Theorem 16 (`autonomous_causal_subgoal_discovery_soundness`)**:
    1. *Autonomous Non-Clobbering Chain Lifting*: In any `FactoredMilestoneWorld` equipped
       with a `k`-slot sensor readout whose observed transitions `obs` satisfy `hInfer`,
       any acyclic unlock ordering extracted by `discoverUnlockOrder k (inferPrereqMap k obs) goal`
       constructs a non-clobbering `SubgoalChain` and lifts via `solveViaSubgoalChain`
       into a verified end-to-end `Solution P`.
    2. *Executing Autonomous Horizon Escape*: For every `k ≥ 2` stages of depth `d ≥ 2`,
       given the slot-sensor readout `treeSlotState d` and pre-supplied offline transition
       log `observedTreeMilestoneTransitions k d`, `discoverUnlockOrder` autonomously
       recovers the exact causal unlock ordering over the `k` slots, and
       `autonomousHierarchicalSolver k d (2 ^ d)` solves `binaryTreeProblem (k * d)`
       within budget
       `B = (k * (2^d - 1), 2^d + k * d, natBitWidth (k+1) + natBitWidth (d+1) + 4)`
       with online sequential BFS expansions `discoverySteps = k * (2^d - 1) < 2^(k * d) - 1`,
       whereas flat `blindTreeSolver fuel'` fails that step budget for EVERY `fuel' : Nat`. -/
theorem autonomous_causal_subgoal_discovery_soundness :
    (∀ {S A : Type} {P : Problem S A} {k : Nat}
      (W : FactoredMilestoneWorld P.graph k)
      (obs : List (SlotObservation k)),
      (∀ j, inferPrereqMap k obs j = W.prereq j) →
      ∀ (goal : Fin k)
      (chain : List (Fin k)),
      discoverUnlockOrder k (inferPrereqMap k obs) goal = some chain →
      (∀ s, W.slotVal s goal = true → P.desired s = true) →
      Solvable P) ∧
    (∀ (k d : Nat) (hk : 2 ≤ k) (hd : 2 ≤ d),
      let P := binaryTreeProblem (k * d)
      let B : ResourceBudget :=
        ⟨k * (2 ^ d - 1), 2 ^ d + k * d, natBitWidth (k + 1) + natBitWidth (d + 1) + 4⟩
      let aSolver := autonomousHierarchicalSolver k d (2 ^ d)
      discoverUnlockOrder k (inferPrereqMap k (observedTreeMilestoneTransitions k d))
        ⟨k - 1, by omega⟩ = some (List.finRange k) ∧
      SolvesWithinBudget aSolver B P ∧
      aSolver.discoverySteps P = k * (2 ^ d - 1) ∧
      k * (2 ^ d - 1) < 2 ^ (k * d) - 1 ∧
      (∀ fuel' : Nat, ¬ SolvesWithinBudget (blindTreeSolver fuel') B P)) := by
  constructor
  · intro S A P k W obs hInfer goal chain hDisc hGoal
    let C := buildDiscoveredSubgoalChain W obs hInfer goal chain hDisc
    have hStart : C.stage ⟨0, Nat.zero_lt_succ chain.length⟩ P.current = true := rfl
    have hEnd : ∀ s, C.stage ⟨chain.length, Nat.lt_succ_self chain.length⟩ s = true →
        P.desired s = true := fun s hFin =>
      hGoal s (discoveredSubgoalChain_end_implies_goal W obs hInfer goal chain hDisc s hFin)
    exact ⟨solveViaSubgoalChain C hStart hEnd⟩
  · intro k d hk hd
    dsimp only
    obtain ⟨hSolveEq, hStepsEq, hDisc⟩ :=
      autonomous_eq_hierarchical_run k d (2 ^ d) (by omega) (by omega)
    have hThm13 := hierarchical_subgoal_decomposition_exponential_horizon_escape.2 k d hk hd
    dsimp only at hThm13
    rcases hThm13 with ⟨hHWithin, hHSteps, hSep, hBlindFails⟩
    refine ⟨hDisc, ?_, ?_, hSep, hBlindFails⟩
    · rcases hHWithin with ⟨hDl, hSt, hMem, t, hExec, hGoal⟩
      refine ⟨hDl, ?_, hMem, t, ?_, hGoal⟩
      · rw [hStepsEq]; exact hSt
      · rw [hSolveEq]; exact hExec
    · rw [hStepsEq]; exact hHSteps

/-!
## 4. Theorem 17: Negative Control — Cyclic Prerequisite Lock Obstruction & Fail-Closed Detector
-/

/-- 2-slot mutual-prerequisite cyclic lock:
    - action `false` (`unlockA`) sets `slotA := true` only when `slotB = true`,
    - action `true` (`unlockB`) sets `slotB := true` only when `slotA = true`. -/
def cyclicLockGraph : DetGraph (Bool × Bool) Bool where
  next s act :=
    match act with
    | false => some (if s.2 then true else s.1, s.2)
    | true => some (s.1, if s.1 then true else s.2)
  cost _ _ := 1

/-- Problem of unlocking both mutually gated slots starting from `(false, false)`. -/
def cyclicLockProblem : Problem (Bool × Bool) Bool :=
  (DetProblem.mk cyclicLockGraph (false, false) (fun s => s.1 && s.2)).toProblem

/-- 2-slot mutual-prerequisite cyclic dependency graph (`0 ← 1`, `1 ← 0`). -/
def mutualCyclePrereq : Fin 2 → Option (Fin 2)
  | ⟨0, _⟩ => some ⟨1, by omega⟩
  | ⟨1, _⟩ => some ⟨0, by omega⟩

private theorem cyclicLock_exec_stay :
    ∀ (acts : List Bool), execActions cyclicLockGraph (false, false) acts = some (false, false)
  | [] => rfl
  | false :: rest => cyclicLock_exec_stay rest
  | true :: rest => cyclicLock_exec_stay rest

private theorem cyclicLock_path_stay :
    ∀ {u v : Bool × Bool},
      ActionPath cyclicLockProblem.graph u v → u = (false, false) → v = (false, false)
  | _, _, .nil _, hU => hU
  | _, _, .cons act hStep rest, hU => by
    subst hU
    cases act with
    | false =>
      have hMid : (false, false) = _ := Option.some.inj hStep
      exact cyclicLock_path_stay rest hMid.symm
    | true =>
      have hMid : (false, false) = _ := Option.some.inj hStep
      exact cyclicLock_path_stay rest hMid.symm

private theorem walkPrereqBack_none_of_closed {k : Nat}
    (prereq : Fin k → Option (Fin k))
    (inCycle : Fin k → Bool)
    (hClosed : ∀ s : Fin k, inCycle s = true → ∃ p : Fin k, prereq s = some p ∧ inCycle p = true) :
    ∀ (fuel : Nat) (cur : Fin k) (acc : List (Fin k)),
      inCycle cur = true →
      walkPrereqBack fuel prereq cur acc = none
  | 0, _, _, _ => rfl
  | fuel + 1, cur, acc, hCur => by
    unfold walkPrereqBack
    cases memFinList cur acc with
    | true => rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hClosed cur hCur with ⟨p, hPre, hInP⟩
      rw [hPre]
      exact walkPrereqBack_none_of_closed prereq inCycle hClosed fuel p (cur :: acc) hInP

private theorem hasUnlockCycle_of_closed {k : Nat}
    (prereq : Fin k → Option (Fin k))
    (inCycle : Fin k → Bool)
    (hNonEmpty : ∃ s : Fin k, inCycle s = true)
    (hClosed : ∀ s : Fin k, inCycle s = true → ∃ p : Fin k, prereq s = some p ∧ inCycle p = true) :
    hasUnlockCycle k prereq = true := by
  rcases hNonEmpty with ⟨s, hS⟩
  unfold hasUnlockCycle
  rw [List.any_eq_true]
  refine ⟨s, List.mem_finRange s, ?_⟩
  unfold discoverUnlockOrder
  rw [walkPrereqBack_none_of_closed prereq inCycle hClosed k s [] hS]
  rfl

private theorem hasUnlockCycle_linear_false (k : Nat) :
    hasUnlockCycle k (linearPrereq k) = false := by
  unfold hasUnlockCycle
  cases hAny : (List.finRange k).any (fun s => (discoverUnlockOrder k (linearPrereq k) s).isNone) with
  | false => rfl
  | true =>
    rcases List.any_eq_true.1 hAny with ⟨s, _, hNone⟩
    have hWalk := walkPrereqBack_linear k s.val s.isLt k s.isLt [] (fun _ h => by cases h)
    have hDisc : discoverUnlockOrder k (linearPrereq k) s =
        some ((List.finRange (s.val + 1)).map (Fin.castLE s.isLt) ++ []) := by
      unfold discoverUnlockOrder
      exact hWalk
    rw [hDisc] at hNone
    cases hNone

/-- **Theorem 17 (`dependency_cycle_obstruction_for_monotone_unlock`)**:
    1. *Mutual-Lock Unreachability*: In the 2-slot mutual-prerequisite cyclic lock
       starting at `(false, false)`, every finite action sequence stays at `(false, false)`
       (never reaching `(true, true)`), and `cyclicLockProblem` has NO `Solution`.
    2. *Fail-Closed Cycle Detection*: `hasUnlockCycle` returns `true` on every prerequisite
       graph possessing a nonempty closed cycle (including the concrete 2-slot mutual
       cycle `mutualCyclePrereq`, where `discoverUnlockOrder` returns `none` for both slots)
       and returns `false` on every valid linear unlock chain `linearPrereq k`. -/
theorem dependency_cycle_obstruction_for_monotone_unlock :
    ((∀ acts : List Bool,
        execActions cyclicLockGraph (false, false) acts = some (false, false) ∧
        execActions cyclicLockGraph (false, false) acts ≠ some (true, true)) ∧
      ¬ Solvable cyclicLockProblem) ∧
    ((∀ {k : Nat} (prereq : Fin k → Option (Fin k)) (inCycle : Fin k → Bool),
        (∃ s : Fin k, inCycle s = true) →
        (∀ s : Fin k, inCycle s = true → ∃ p : Fin k, prereq s = some p ∧ inCycle p = true) →
        hasUnlockCycle k prereq = true) ∧
      hasUnlockCycle 2 mutualCyclePrereq = true ∧
      discoverUnlockOrder 2 mutualCyclePrereq ⟨0, by omega⟩ = none ∧
      discoverUnlockOrder 2 mutualCyclePrereq ⟨1, by omega⟩ = none ∧
      (∀ k : Nat, hasUnlockCycle k (linearPrereq k) = false)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, hasUnlockCycle_linear_false⟩
  · intro acts
    have hStay := cyclicLock_exec_stay acts
    refine ⟨hStay, ?_⟩
    rw [hStay]
    intro hEq
    have hPair := Option.some.inj hEq
    have hFst := congrArg Prod.fst hPair
    cases hFst
  · intro hSolv
    rcases hSolv with ⟨sol⟩
    have hEq := cyclicLock_path_stay sol.path rfl
    have hDes := sol.reachesDesired
    rw [hEq] at hDes
    cases hDes
  · intro k prereq inCycle hNonEmpty hClosed
    exact hasUnlockCycle_of_closed prereq inCycle hNonEmpty hClosed
  · exact hasUnlockCycle_of_closed mutualCyclePrereq (fun _ => true)
      ⟨⟨0, by omega⟩, rfl⟩
      (fun s _ => by
        rcases s with ⟨v, hv⟩
        match v with
        | 0 => exact ⟨⟨1, by omega⟩, rfl, rfl⟩
        | 1 => exact ⟨⟨0, by omega⟩, rfl, rfl⟩)
  · exact walkPrereqBack_none_of_closed mutualCyclePrereq (fun _ => true)
      (fun s _ => by
        rcases s with ⟨v, hv⟩
        match v with
        | 0 => exact ⟨⟨1, by omega⟩, rfl, rfl⟩
        | 1 => exact ⟨⟨0, by omega⟩, rfl, rfl⟩)
      2 ⟨0, by omega⟩ [] rfl
  · exact walkPrereqBack_none_of_closed mutualCyclePrereq (fun _ => true)
      (fun s _ => by
        rcases s with ⟨v, hv⟩
        match v with
        | 0 => exact ⟨⟨1, by omega⟩, rfl, rfl⟩
        | 1 => exact ⟨⟨0, by omega⟩, rfl, rfl⟩)
      2 ⟨1, by omega⟩ [] rfl

end Link
