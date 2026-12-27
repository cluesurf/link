import Link.ParametricConceptWorld

/-!
# Link.ApproximateMorphismTransfer: Approximate Morphism Transfer with Bounded Repair Distance

This module closes the exact-isomorphism fragility gap (Open Problem 9): real target worlds
frequently drift away from a previously solved source world by inserting intermediate verification
steps, removing or replacing individual operators, adding dead-end branches, or inflating step
costs, which destroys any bijective `ConceptWorldIso`.

Rather than falling back to blind cold-start search or accepting unverified heuristics, we define
a general `PartialMorphismSpec W1 W2` combining a state correspondence, an optional action map, a
local `repairBridge`, a symmetric per-step `costSlack`, and local repair length/cost bounds
`(maxRepairLen, maxRepairCost)`. The computable transfer engine `transferWithRepair` replays
intact actions directly at zero defect count while enforcing symmetric `costSlack`, and patches
drifted steps via `repairBridge` while directly enforcing `execActions W2.graph`, `maxRepairLen`,
and `maxRepairCost` on every candidate patch before accepting it.

All proofs are 100% constructive and kernel-checked with zero unproven gaps, zero classical
choice, and zero custom postulates.

Scope:
- Defines `PartialMorphismSpec`, `tryRepairStep`, `transferStep`, `transferWithRepair`,
  `StepWellRepaired`, and `BoundedRepairTrace` for arbitrary deterministic problems
  `W1 : DetProblem S1 A1` and `W2 : DetProblem S2 A2` (`[DecidableEq S2]`).
- Proves unconditional fail-closed soundness and quantitative bounds for `transferWithRepair`:
  whenever `transferWithRepair spec W1.current acts = some (plan2, k)` on any valid source plan
  (without trusting `repairBridge` or assuming `BoundedRepairTrace`), ALL of the following hold:
  - `isValidPlan W2 plan2 = true`,
  - `k ≤ acts.length`,
  - `plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen` (and `≤ acts.length + k * spec.maxRepairLen`),
  - `detExecCost W2.graph W2.current plan2 ≤ detExecCost W1.graph W1.current acts + acts.length * spec.costSlack + k * spec.maxRepairCost`,
  - exact zero-defect, zero-slack reduction to isomorphism (`k = 0 ∧ costSlack = 0` forces
    `plan2.length = acts.length` and `detExecCost W2 = detExecCost W1`).
- Proves completeness under `BoundedRepairTrace spec W1.current acts`: `transferWithRepair` is
  guaranteed to return `some (plan2, k)` satisfying every bound above.
- Instantiates a parametric non-isomorphic drifted-world family `(sourceChain n, driftedDetourChain n)`
  for every `n ≥ 2` where an extra intermediate verification state (`n + 2` states vs `n + 1`) splits
  the final transition `(n - 1) → n` into `(n - 1) → detour → n`: proves exact isomorphism fails
  universally (`¬ Nonempty (ConceptWorldIso (sourceChain n) (driftedDetourChain n))`) via
  constructive finite pigeonhole while `transferWithRepair` solves `driftedDetourChain n` with
  `defectCount = 1`, `plan2.length = n + 1`, and `detExecCost = n + 1`.
- Instantiates a parametric cost-drift family `costDriftedChain n` (`n ≥ 2`) with `+1` cost
  inflation on every intact step (`costSlack = 1`): proves exact `ConceptWorldIso` fails, proves
  `transferWithRepair (costDriftSpec n)` succeeds with `defectCount = 0`, `plan2.length = n`, and
  `detExecCost = 2 * n`, AND proves the tight-slack negative control `tightCostDriftSpec n`
  (`costSlack = 0`) fails closed with `transferWithRepair = none`.
- Instantiates an unbridgeable-cut negative control `unbridgeableCutWorld n` (`n ≥ 2`) where the
  final stage is severed: proves `¬ Solvable (unbridgeableCutWorld n).toProblem` and proves
  `transferWithRepair` returns `none` for EVERY `PartialMorphismSpec` regardless of `repairBridge`.

Does not prove:
- Automatic discovery of an unknown state correspondence or local repair bridge in polynomial time
  on arbitrary worst-case unlabeled graphs (the companion TypeScript engine combines bounded local
  exact Dijkstra repair with structural prefix/suffix alignment).
- Stochastic, continuous, or probabilistic transfer metrics outside Link Theory's strictly discrete,
  deterministic `DetProblem` ontology.
- Global optimality of a locally repaired plan across all paths in `W2`: repairing each drifted
  edge locally bounds length and cost relative to the source plan plus repair budgets, but an
  unrelated global shortcut in `W2` could achieve a strictly lower cost.
-/

set_option autoImplicit false

namespace Link

/-!
## 1. Approximate Morphism Specification & Computable Bounded-Repair Transfer
-/

/-- Specification for approximate / incomplete structural transfer from `W1` to `W2`:
    maps source states into target states (preserving initial and goal states), optionally
    maps intact actions, supplies a local `repairBridge` for drifted transitions, and declares
    symmetric integer `costSlack` plus local repair length and cost ceilings. -/
structure PartialMorphismSpec {S1 A1 S2 A2 : Type}
    (W1 : DetProblem S1 A1) (W2 : DetProblem S2 A2) where
  mapState : S1 → S2
  mapCurrent : mapState W1.current = W2.current
  mapGoal : ∀ s : S1, W1.desired s = true → W2.desired (mapState s) = true
  mapAction : A1 → Option A2
  repairBridge : S1 → A1 → S1 → Option (List A2)
  costSlack : Nat
  maxRepairLen : Nat
  maxRepairCost : Nat

/-- Query `spec.repairBridge` for step `(s1, a1, s1')` and directly verify in `W2.graph`
    that the returned patch lands on `spec.mapState s1'` AND respects both
    `patch.length ≤ spec.maxRepairLen` and `detExecCost ≤ spec.maxRepairCost`. -/
def tryRepairStep {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1) : Option (List A2) :=
  match spec.repairBridge s1 a1 s1' with
  | none => none
  | some patch =>
    match execActions W2.graph (spec.mapState s1) patch with
    | none => none
    | some s2End =>
      if s2End = spec.mapState s1' ∧
         patch.length ≤ spec.maxRepairLen ∧
         detExecCost W2.graph (spec.mapState s1) patch ≤ spec.maxRepairCost then
        some patch
      else
        none

/-- Transfer one verified source transition `(s1, a1) → s1'`:
    tries direct action transport first (`defectInc = 0`), enforcing symmetric `spec.costSlack`
    (failing closed with `none` if an intact transition exceeds `spec.costSlack`), and falls back
    to budget-checked local repair (`defectInc = 1`) whenever direct transport is absent or
    lands elsewhere. -/
def transferStep {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1) :
    Option (List A2 × Nat) :=
  match spec.mapAction a1 with
  | some a2 =>
    match W2.graph.next (spec.mapState s1) a2 with
    | some s2' =>
      if s2' = spec.mapState s1' then
        if W2.graph.cost (spec.mapState s1) a2 ≤ W1.graph.cost s1 a1 + spec.costSlack ∧
           W1.graph.cost s1 a1 ≤ W2.graph.cost (spec.mapState s1) a2 + spec.costSlack then
          some ([a2], 0)
        else
          none
      else
        match tryRepairStep spec s1 a1 s1' with
        | none => none
        | some patch => some (patch, 1)
    | none =>
      match tryRepairStep spec s1 a1 s1' with
      | none => none
      | some patch => some (patch, 1)
  | none =>
    match tryRepairStep spec s1 a1 s1' with
    | none => none
    | some patch => some (patch, 1)

/-- Computably walk a source action sequence `acts` from `s1`, returning `(repairedPlan, defectCount)`
    on `W2` or failing closed with `none` if any source step, cost slack, or local repair fails. -/
def transferWithRepair {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) : S1 → List A1 → Option (List A2 × Nat)
  | _, [] => some ([], 0)
  | s1, a1 :: rest =>
    match W1.graph.next s1 a1 with
    | none => none
    | some s1' =>
      match transferStep spec s1 a1 s1' with
      | none => none
      | some (seg, defInc) =>
        match transferWithRepair spec s1' rest with
        | none => none
        | some (tailPlan, tailDefects) =>
          some (seg ++ tailPlan, defInc + tailDefects)

/-- Step-level well-repairedness condition for `(s1, a1, s1')`:
    every intact direct transport respects symmetric `spec.costSlack`, and whenever direct
    transport is unavailable, `spec.repairBridge` supplies a verified patch bounded by
    `spec.maxRepairLen` and `spec.maxRepairCost`. -/
def StepWellRepaired {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1) : Prop :=
  (∀ a2 : A2,
    spec.mapAction a1 = some a2 →
    W2.graph.next (spec.mapState s1) a2 = some (spec.mapState s1') →
    W2.graph.cost (spec.mapState s1) a2 ≤ W1.graph.cost s1 a1 + spec.costSlack ∧
    W1.graph.cost s1 a1 ≤ W2.graph.cost (spec.mapState s1) a2 + spec.costSlack) ∧
  ((∃ a2 : A2,
      spec.mapAction a1 = some a2 ∧
      W2.graph.next (spec.mapState s1) a2 = some (spec.mapState s1')) ∨
   (∃ patch : List A2,
      spec.repairBridge s1 a1 s1' = some patch ∧
      execActions W2.graph (spec.mapState s1) patch = some (spec.mapState s1') ∧
      patch.length ≤ spec.maxRepairLen ∧
      detExecCost W2.graph (spec.mapState s1) patch ≤ spec.maxRepairCost))

/-- Recursive trace hypothesis asserting that every step executed along `acts` from `s1` in `W1`
    satisfies `StepWellRepaired spec`. -/
def BoundedRepairTrace {S1 A1 S2 A2 : Type}
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) : S1 → List A1 → Prop
  | _, [] => True
  | s1, a1 :: rest =>
    ∃ s1' : S1,
      W1.graph.next s1 a1 = some s1' ∧
      StepWellRepaired spec s1 a1 s1' ∧
      BoundedRepairTrace spec s1' rest

/-!
## 2. Unconditional Soundness, Quantitative Bounds & Completeness Under `BoundedRepairTrace`
-/

private theorem execActions_append {S A : Type} (G : DetGraph S A) :
    ∀ (p q : List A) (s mid : S),
      execActions G s p = some mid →
      execActions G s (p ++ q) = execActions G mid q
  | [], q, s, mid, hExec => by
    simp only [execActions] at hExec
    injection hExec with hEq
    subst hEq
    rfl
  | a :: p', q, s, mid, hExec => by
    simp only [execActions] at hExec
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some s1 =>
      rw [hNext] at hExec
      dsimp only at hExec
      simp only [List.cons_append, execActions, hNext]
      exact execActions_append G p' q s1 mid hExec

private theorem detExecCost_append {S A : Type} (G : DetGraph S A) :
    ∀ (p q : List A) (s mid : S),
      execActions G s p = some mid →
      detExecCost G s (p ++ q) = detExecCost G s p + detExecCost G mid q
  | [], q, s, mid, hExec => by
    simp only [execActions] at hExec
    injection hExec with hEq
    subst hEq
    simp only [List.nil_append, detExecCost, Nat.zero_add]
  | a :: p', q, s, mid, hExec => by
    simp only [execActions] at hExec
    cases hNext : G.next s a with
    | none =>
      rw [hNext] at hExec
      cases hExec
    | some s1 =>
      rw [hNext] at hExec
      dsimp only at hExec
      simp only [List.cons_append, detExecCost, hNext]
      rw [detExecCost_append G p' q s1 mid hExec, Nat.add_assoc]

private theorem tryRepairStep_sound {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1) (patch : List A2)
    (hRep : tryRepairStep spec s1 a1 s1' = some patch) :
    execActions W2.graph (spec.mapState s1) patch = some (spec.mapState s1') ∧
    patch.length ≤ spec.maxRepairLen ∧
    detExecCost W2.graph (spec.mapState s1) patch ≤ spec.maxRepairCost := by
  unfold tryRepairStep at hRep
  cases hBr : spec.repairBridge s1 a1 s1' with
  | none =>
    rw [hBr] at hRep
    cases hRep
  | some cand =>
    rw [hBr] at hRep
    dsimp only at hRep
    cases hExec : execActions W2.graph (spec.mapState s1) cand with
    | none =>
      rw [hExec] at hRep
      cases hRep
    | some s2End =>
      rw [hExec] at hRep
      dsimp only at hRep
      split at hRep
      · rename_i hCond
        rcases hCond with ⟨hEq, hLen, hCost⟩
        injection hRep with hPatch
        subst hPatch
        rw [hEq] at hExec
        exact ⟨hExec, hLen, hCost⟩
      · cases hRep

private theorem transferStep_sound {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1)
    (seg : List A2) (defInc : Nat)
    (hStep : transferStep spec s1 a1 s1' = some (seg, defInc)) :
    execActions W2.graph (spec.mapState s1) seg = some (spec.mapState s1') ∧
    ((defInc = 0 ∧
      seg.length = 1 ∧
      detExecCost W2.graph (spec.mapState s1) seg ≤ W1.graph.cost s1 a1 + spec.costSlack ∧
      W1.graph.cost s1 a1 ≤ detExecCost W2.graph (spec.mapState s1) seg + spec.costSlack) ∨
     (defInc = 1 ∧
      seg.length ≤ spec.maxRepairLen ∧
      detExecCost W2.graph (spec.mapState s1) seg ≤ spec.maxRepairCost)) := by
  unfold transferStep at hStep
  cases hMap : spec.mapAction a1 with
  | none =>
    rw [hMap] at hStep
    dsimp only at hStep
    cases hRep : tryRepairStep spec s1 a1 s1' with
    | none =>
      rw [hRep] at hStep
      cases hStep
    | some patch =>
      rw [hRep] at hStep
      dsimp only at hStep
      injection hStep with hPair
      injection hPair with hSeg hDef
      subst hSeg
      subst hDef
      have ⟨hExec, hLen, hCost⟩ := tryRepairStep_sound spec s1 a1 s1' patch hRep
      exact ⟨hExec, Or.inr ⟨rfl, hLen, hCost⟩⟩
  | some a2 =>
    rw [hMap] at hStep
    dsimp only at hStep
    cases hNext : W2.graph.next (spec.mapState s1) a2 with
    | none =>
      rw [hNext] at hStep
      dsimp only at hStep
      cases hRep : tryRepairStep spec s1 a1 s1' with
      | none =>
        rw [hRep] at hStep
        cases hStep
      | some patch =>
        rw [hRep] at hStep
        dsimp only at hStep
        injection hStep with hPair
        injection hPair with hSeg hDef
        subst hSeg
        subst hDef
        have ⟨hExec, hLen, hCost⟩ := tryRepairStep_sound spec s1 a1 s1' patch hRep
        exact ⟨hExec, Or.inr ⟨rfl, hLen, hCost⟩⟩
    | some s2' =>
      rw [hNext] at hStep
      dsimp only at hStep
      split at hStep
      · rename_i hEq
        split at hStep
        · rename_i hSlack
          rcases hSlack with ⟨hUpper, hLower⟩
          injection hStep with hPair
          injection hPair with hSeg hDef
          subst hSeg
          subst hDef
          refine ⟨?_, Or.inl ⟨rfl, rfl, ?_, ?_⟩⟩
          · simp only [execActions, hNext, hEq]
          · simp only [detExecCost, hNext, Nat.add_zero]
            exact hUpper
          · simp only [detExecCost, hNext, Nat.add_zero]
            exact hLower
        · cases hStep
      · cases hRep : tryRepairStep spec s1 a1 s1' with
        | none =>
          rw [hRep] at hStep
          cases hStep
        | some patch =>
          rw [hRep] at hStep
          dsimp only at hStep
          injection hStep with hPair
          injection hPair with hSeg hDef
          subst hSeg
          subst hDef
          have ⟨hExec, hLen, hCost⟩ := tryRepairStep_sound spec s1 a1 s1' patch hRep
          exact ⟨hExec, Or.inr ⟨rfl, hLen, hCost⟩⟩

private theorem add_rearr_intact_cost (c1 cRest nS s kR : Nat) :
    (c1 + s) + (cRest + nS + kR) = c1 + cRest + (nS + s) + kR := by
  omega

private theorem add_rearr_repair_cost (c1 cRest nS s cRep kR : Nat) :
    cRep + (cRest + nS + kR) ≤ c1 + cRest + (nS + s) + (cRep + kR) := by
  omega

private theorem transferWithRepair_exec_sound {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) :
    ∀ (acts : List A1) (s1 sEnd : S1) (plan2 : List A2) (k : Nat),
      execActions W1.graph s1 acts = some sEnd →
      transferWithRepair spec s1 acts = some (plan2, k) →
      execActions W2.graph (spec.mapState s1) plan2 = some (spec.mapState sEnd) ∧
      k ≤ acts.length ∧
      plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
      plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
      detExecCost W2.graph (spec.mapState s1) plan2 ≤
        detExecCost W1.graph s1 acts + acts.length * spec.costSlack + k * spec.maxRepairCost ∧
      (k = 0 → spec.costSlack = 0 →
        plan2.length = acts.length ∧
        detExecCost W2.graph (spec.mapState s1) plan2 = detExecCost W1.graph s1 acts)
  | [], s1, sEnd, plan2, k, hExec1, hTrans => by
    simp only [execActions] at hExec1
    injection hExec1 with hEq
    subst hEq
    simp only [transferWithRepair] at hTrans
    injection hTrans with hPair
    injection hPair with hPlan hK
    subst hPlan
    subst hK
    refine ⟨rfl, Nat.le_refl 0, ?_, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [detExecCost]
    · intro _ _
      exact ⟨rfl, rfl⟩
  | a1 :: rest, s1, sEnd, plan2, k, hExec1, hTrans => by
    simp only [execActions] at hExec1
    simp only [transferWithRepair] at hTrans
    cases hNext1 : W1.graph.next s1 a1 with
    | none =>
      rw [hNext1] at hExec1
      cases hExec1
    | some s1' =>
      rw [hNext1] at hExec1 hTrans
      dsimp only at hExec1 hTrans
      cases hStep : transferStep spec s1 a1 s1' with
      | none =>
        rw [hStep] at hTrans
        cases hTrans
      | some stepPair =>
        rcases stepPair with ⟨seg, defInc⟩
        rw [hStep] at hTrans
        dsimp only at hTrans
        cases hTail : transferWithRepair spec s1' rest with
        | none =>
          rw [hTail] at hTrans
          cases hTrans
        | some tailPair =>
          rcases tailPair with ⟨tailPlan, tailDefects⟩
          rw [hTail] at hTrans
          dsimp only at hTrans
          injection hTrans with hPair
          injection hPair with hPlan hK
          subst hPlan
          subst hK
          have ⟨hSegExec, hCases⟩ := transferStep_sound spec s1 a1 s1' seg defInc hStep
          have ⟨hTailExec, hTailKLe, hTailLenExact, hTailLenLoose, hTailCost, hTailZero⟩ :=
            transferWithRepair_exec_sound spec rest s1' sEnd tailPlan tailDefects hExec1 hTail
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [execActions_append W2.graph seg tailPlan (spec.mapState s1) (spec.mapState s1') hSegExec]
            exact hTailExec
          · rcases hCases with ⟨hDef, _, _, _⟩ | ⟨hDef, _, _⟩
            · subst hDef
              show 0 + tailDefects ≤ rest.length + 1
              rw [Nat.zero_add]
              exact Nat.le_succ_of_le hTailKLe
            · subst hDef
              show 1 + tailDefects ≤ rest.length + 1
              rw [Nat.add_comm 1 tailDefects]
              exact Nat.succ_le_succ hTailKLe
          · rw [List.length_append]
            rcases hCases with ⟨hDef, hSegLen, _, _⟩ | ⟨hDef, hSegLen, _⟩
            · subst hDef
              show seg.length + tailPlan.length ≤
                ((rest.length + 1) - (0 + tailDefects)) + (0 + tailDefects) * spec.maxRepairLen
              rw [hSegLen, Nat.zero_add, Nat.succ_sub hTailKLe]
              have hStep1 : 1 + tailPlan.length ≤
                  1 + ((rest.length - tailDefects) + tailDefects * spec.maxRepairLen) :=
                Nat.add_le_add_left hTailLenExact 1
              have hRearr : 1 + ((rest.length - tailDefects) + tailDefects * spec.maxRepairLen) =
                  (rest.length - tailDefects) + 1 + tailDefects * spec.maxRepairLen := by
                rw [Nat.add_comm 1, Nat.add_right_comm]
              rw [← hRearr]
              exact hStep1
            · subst hDef
              show seg.length + tailPlan.length ≤
                ((rest.length + 1) - (1 + tailDefects)) + (1 + tailDefects) * spec.maxRepairLen
              have hSub : (rest.length + 1) - (1 + tailDefects) = rest.length - tailDefects := by
                rw [Nat.add_comm 1 tailDefects]
                exact Nat.succ_sub_succ rest.length tailDefects
              have hMul : (1 + tailDefects) * spec.maxRepairLen =
                  spec.maxRepairLen + tailDefects * spec.maxRepairLen := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [hSub, hMul]
              have hAdd := Nat.add_le_add hSegLen hTailLenExact
              have hRearr : spec.maxRepairLen + ((rest.length - tailDefects) + tailDefects * spec.maxRepairLen) =
                  (rest.length - tailDefects) + (spec.maxRepairLen + tailDefects * spec.maxRepairLen) := by
                rw [Nat.add_left_comm]
              rw [← hRearr]
              exact hAdd
          · rw [List.length_append]
            rcases hCases with ⟨hDef, hSegLen, _, _⟩ | ⟨hDef, hSegLen, _⟩
            · subst hDef
              show seg.length + tailPlan.length ≤
                (rest.length + 1) + (0 + tailDefects) * spec.maxRepairLen
              rw [hSegLen, Nat.zero_add]
              have hAdd := Nat.add_le_add_left hTailLenLoose 1
              have hRearr : 1 + (rest.length + tailDefects * spec.maxRepairLen) =
                  (rest.length + 1) + tailDefects * spec.maxRepairLen := by
                rw [Nat.add_comm 1, Nat.add_right_comm]
              rw [← hRearr]
              exact hAdd
            · subst hDef
              show seg.length + tailPlan.length ≤
                (rest.length + 1) + (1 + tailDefects) * spec.maxRepairLen
              have hMul : (1 + tailDefects) * spec.maxRepairLen =
                  spec.maxRepairLen + tailDefects * spec.maxRepairLen := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [hMul]
              have hAdd := Nat.add_le_add hSegLen hTailLenLoose
              have hRearr : spec.maxRepairLen + (rest.length + tailDefects * spec.maxRepairLen) =
                  rest.length + (spec.maxRepairLen + tailDefects * spec.maxRepairLen) := by
                rw [Nat.add_left_comm]
              have hStep2 : rest.length + (spec.maxRepairLen + tailDefects * spec.maxRepairLen) ≤
                  (rest.length + 1) + (spec.maxRepairLen + tailDefects * spec.maxRepairLen) :=
                Nat.add_le_add_right (Nat.le_succ rest.length) _
              rw [hRearr] at hAdd
              exact Nat.le_trans hAdd hStep2
          · rw [detExecCost_append W2.graph seg tailPlan (spec.mapState s1) (spec.mapState s1') hSegExec]
            simp only [detExecCost, hNext1]
            have hSlackMul : (rest.length + 1) * spec.costSlack =
                rest.length * spec.costSlack + spec.costSlack := by
              rw [Nat.add_mul, Nat.one_mul]
            rcases hCases with ⟨hDef, _, hSegUpper, _⟩ | ⟨hDef, _, hSegCost⟩
            · subst hDef
              show detExecCost W2.graph (spec.mapState s1) seg +
                  detExecCost W2.graph (spec.mapState s1') tailPlan ≤
                W1.graph.cost s1 a1 + detExecCost W1.graph s1' rest +
                  (rest.length + 1) * spec.costSlack + (0 + tailDefects) * spec.maxRepairCost
              rw [hSlackMul, Nat.zero_add]
              have hSum := Nat.add_le_add hSegUpper hTailCost
              rw [add_rearr_intact_cost] at hSum
              exact hSum
            · subst hDef
              show detExecCost W2.graph (spec.mapState s1) seg +
                  detExecCost W2.graph (spec.mapState s1') tailPlan ≤
                W1.graph.cost s1 a1 + detExecCost W1.graph s1' rest +
                  (rest.length + 1) * spec.costSlack + (1 + tailDefects) * spec.maxRepairCost
              have hRepMul : (1 + tailDefects) * spec.maxRepairCost =
                  spec.maxRepairCost + tailDefects * spec.maxRepairCost := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [hSlackMul, hRepMul]
              have hSum := Nat.add_le_add hSegCost hTailCost
              exact Nat.le_trans hSum (add_rearr_repair_cost _ _ _ _ _ _)
          · intro hKZero hSlackZero
            rcases hCases with ⟨hDef, hSegLen, hSegUpper, hSegLower⟩ | ⟨hDef, _, _⟩
            · subst hDef
              have hTailKZero : tailDefects = 0 := by
                rw [Nat.zero_add] at hKZero
                exact hKZero
              have ⟨hTailLenEq, hTailCostEq⟩ := hTailZero hTailKZero hSlackZero
              refine ⟨?_, ?_⟩
              · rw [List.length_append, hSegLen, hTailLenEq, Nat.add_comm]
                rfl
              · rw [detExecCost_append W2.graph seg tailPlan (spec.mapState s1) (spec.mapState s1') hSegExec]
                simp only [detExecCost, hNext1]
                rw [hTailCostEq]
                have hSegEq : detExecCost W2.graph (spec.mapState s1) seg = W1.graph.cost s1 a1 := by
                  rw [hSlackZero, Nat.add_zero] at hSegUpper hSegLower
                  exact Nat.le_antisymm hSegUpper hSegLower
                rw [hSegEq]
            · subst hDef
              rw [Nat.add_comm 1 tailDefects] at hKZero
              exact False.elim (Nat.succ_ne_zero tailDefects hKZero)

private theorem transferWithRepair_valid_plan_bounds {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2)
    (acts : List A1) (sEnd : S1) (plan2 : List A2) (k : Nat)
    (hExec1 : execActions W1.graph W1.current acts = some sEnd)
    (hGoal1 : W1.desired sEnd = true)
    (hTrans : transferWithRepair spec W1.current acts = some (plan2, k)) :
    isValidPlan W2 plan2 = true ∧
    k ≤ acts.length ∧
    plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
    plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
    detExecCost W2.graph W2.current plan2 ≤
      detExecCost W1.graph W1.current acts +
        acts.length * spec.costSlack + k * spec.maxRepairCost ∧
    (k = 0 → spec.costSlack = 0 →
      plan2.length = acts.length ∧
      detExecCost W2.graph W2.current plan2 = detExecCost W1.graph W1.current acts) := by
  have ⟨hExec2, hKLe, hLenExact, hLenLoose, hCost, hZero⟩ :=
    transferWithRepair_exec_sound spec acts W1.current sEnd plan2 k hExec1 hTrans
  refine ⟨?_, hKLe, hLenExact, hLenLoose, ?_, ?_⟩
  · unfold isValidPlan
    rw [← spec.mapCurrent, hExec2]
    exact spec.mapGoal sEnd hGoal1
  · rw [← spec.mapCurrent]
    exact hCost
  · intro hK0 hS0
    rw [← spec.mapCurrent]
    exact hZero hK0 hS0

private theorem tryRepairStep_of_patch {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1) (patch : List A2)
    (hBr : spec.repairBridge s1 a1 s1' = some patch)
    (hPatchExec : execActions W2.graph (spec.mapState s1) patch = some (spec.mapState s1'))
    (hPatchLen : patch.length ≤ spec.maxRepairLen)
    (hPatchCost : detExecCost W2.graph (spec.mapState s1) patch ≤ spec.maxRepairCost) :
    tryRepairStep spec s1 a1 s1' = some patch := by
  unfold tryRepairStep
  rw [hBr]
  dsimp only
  rw [hPatchExec]
  dsimp only
  have hCond : spec.mapState s1' = spec.mapState s1' ∧
      patch.length ≤ spec.maxRepairLen ∧
      detExecCost W2.graph (spec.mapState s1) patch ≤ spec.maxRepairCost :=
    ⟨rfl, hPatchLen, hPatchCost⟩
  split
  · rfl
  · rename_i hNot
    exact absurd hCond hNot

private theorem transferStep_of_wellRepaired {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) (s1 : S1) (a1 : A1) (s1' : S1)
    (hWell : StepWellRepaired spec s1 a1 s1') :
    ∃ seg defInc, transferStep spec s1 a1 s1' = some (seg, defInc) := by
  rcases hWell with ⟨hSlack, hDirectOrPatch⟩
  cases hMap : spec.mapAction a1 with
  | some a2 =>
    cases hNext : W2.graph.next (spec.mapState s1) a2 with
    | some s2' =>
      match decEq s2' (spec.mapState s1') with
      | isTrue hEq =>
        subst hEq
        have hBounds := hSlack a2 hMap hNext
        refine ⟨[a2], 0, ?_⟩
        unfold transferStep
        rw [hMap]
        dsimp only
        rw [hNext]
        dsimp only
        split
        · rfl
        · rename_i hNe
          exact absurd rfl hNe
      | isFalse hEq =>
        rcases hDirectOrPatch with ⟨a2', hMap', hNext'⟩ | ⟨patch, hBr, hPatchExec, hPatchLen, hPatchCost⟩
        · rw [hMap] at hMap'
          injection hMap' with hA
          subst hA
          rw [hNext] at hNext'
          injection hNext' with hS
          exact absurd hS hEq
        · have hTry := tryRepairStep_of_patch spec s1 a1 s1' patch hBr hPatchExec hPatchLen hPatchCost
          refine ⟨patch, 1, ?_⟩
          unfold transferStep
          rw [hMap]
          dsimp only
          rw [hNext]
          dsimp only
          simp only [hEq, ↓reduceIte, hTry]
    | none =>
      rcases hDirectOrPatch with ⟨a2', hMap', hNext'⟩ | ⟨patch, hBr, hPatchExec, hPatchLen, hPatchCost⟩
      · rw [hMap] at hMap'
        injection hMap' with hA
        subst hA
        rw [hNext] at hNext'
        cases hNext'
      · have hTry := tryRepairStep_of_patch spec s1 a1 s1' patch hBr hPatchExec hPatchLen hPatchCost
        refine ⟨patch, 1, ?_⟩
        unfold transferStep
        rw [hMap]
        dsimp only
        rw [hNext]
        dsimp only
        rw [hTry]
  | none =>
    rcases hDirectOrPatch with ⟨a2', hMap', _⟩ | ⟨patch, hBr, hPatchExec, hPatchLen, hPatchCost⟩
    · rw [hMap] at hMap'
      cases hMap'
    · have hTry := tryRepairStep_of_patch spec s1 a1 s1' patch hBr hPatchExec hPatchLen hPatchCost
      refine ⟨patch, 1, ?_⟩
      unfold transferStep
      rw [hMap]
      dsimp only
      rw [hTry]

private theorem transferWithRepair_complete {S1 A1 S2 A2 : Type} [DecidableEq S2]
    {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
    (spec : PartialMorphismSpec W1 W2) :
    ∀ (acts : List A1) (s1 : S1),
      BoundedRepairTrace spec s1 acts →
      ∃ (plan2 : List A2) (k : Nat),
        transferWithRepair spec s1 acts = some (plan2, k)
  | [], _, _ => ⟨[], 0, rfl⟩
  | a1 :: rest, s1, hTrace => by
    rcases hTrace with ⟨s1', hNext1, hWell, hTailTrace⟩
    obtain ⟨seg, defInc, hStep⟩ := transferStep_of_wellRepaired spec s1 a1 s1' hWell
    obtain ⟨tailPlan, tailDefects, hTailTrans⟩ := transferWithRepair_complete spec rest s1' hTailTrace
    refine ⟨seg ++ tailPlan, defInc + tailDefects, ?_⟩
    unfold transferWithRepair
    rw [hNext1]
    dsimp only
    rw [hStep]
    dsimp only
    rw [hTailTrans]

/-!
## 3. Constructive Finite Pigeonhole: Cardinality Mismatch Breaks Exact `ConceptWorldIso`
-/

/-- Constructive finite pigeonhole principle: no injection exists from `Fin b` into `Fin a`
    whenever `a < b`. Uses zero classical choice and zero external libraries. -/
private theorem no_inj_fin :
    ∀ (a b : Nat), a < b →
      ∀ (g : Fin b → Fin a), (∀ y1 y2 : Fin b, g y1 = g y2 → y1 = y2) → False
  | 0, b, hLt, g, _ =>
    Fin.elim0 (g ⟨0, hLt⟩)
  | a + 1, 0, hLt, _, _ => False.elim (Nat.not_lt_zero (a + 1) hLt)
  | a + 1, b + 1, hLt, g, hInj => by
    let last : Fin (b + 1) := ⟨b, Nat.lt_succ_self b⟩
    let top : Fin (a + 1) := g last
    have hNeTop : ∀ (y : Fin b), (g ⟨y.val, by omega⟩).val ≠ top.val := by
      intro y hValEq
      have hFinEq : g ⟨y.val, by omega⟩ = g last := Fin.ext hValEq
      have hArgEq : (⟨y.val, by omega⟩ : Fin (b + 1)) = last := hInj _ _ hFinEq
      have hValArg : y.val = b := congrArg (fun x : Fin (b + 1) => x.val) hArgEq
      have := y.isLt
      omega
    let g' : Fin b → Fin a := fun y =>
      let v := g ⟨y.val, by omega⟩
      if hV : v.val < top.val then
        ⟨v.val, by have := top.isLt; omega⟩
      else
        ⟨v.val - 1, by
          have hvLt := v.isLt
          have hvNe := hNeTop y
          omega⟩
    have hInj' : ∀ y1 y2 : Fin b, g' y1 = g' y2 → y1 = y2 := by
      intro y1 y2 hEq
      have hVal : (g' y1).val = (g' y2).val := congrArg Fin.val hEq
      dsimp only [g'] at hVal
      have hNe1 := hNeTop y1
      have hNe2 := hNeTop y2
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
      have hYVal : y1.val = y2.val := congrArg (fun x : Fin (b + 1) => x.val) hArgEq
      exact Fin.ext hYVal
    exact no_inj_fin a b (by omega) g' hInj'

private theorem no_iso_of_fin_card_lt {n1 n2 : Nat} {A1 A2 : Type}
    {W1 : DetProblem (Fin n1) A1} {W2 : DetProblem (Fin n2) A2}
    (hLt : n1 < n2) :
    ¬ Nonempty (ConceptWorldIso W1 W2) := by
  rintro ⟨iso⟩
  refine no_inj_fin n1 n2 hLt iso.invState ?_
  intro y1 y2 hEq
  have hMap := congrArg iso.mapState hEq
  rw [iso.rightInvState y1, iso.rightInvState y2] at hMap
  exact hMap

/-!
## 4. Concrete Parametric Separation Worlds (`n ≥ 2`)
-/

/-- Canonical `n`-stage straight source chain (`n + 1` states `0 → 1 → ... → n`, cost `n`). -/
def sourceChain (n : Nat) : DetProblem (Fin (n + 1)) (Fin n) :=
  parametricChainWorld n

/-- Explicit canonical action sequence `[n - remaining, ..., n - 1]` for `sourceChain n`. -/
def chainPlanFrom (n : Nat) : (remaining : Nat) → remaining ≤ n → List (Fin n)
  | 0, _ => []
  | r + 1, hLe => ⟨n - (r + 1), by omega⟩ :: chainPlanFrom n r (by omega)

/-- Canonical `n`-step solution plan `[0, 1, ..., n - 1]` for `sourceChain n`. -/
def sourceChainPlan (n : Nat) : List (Fin n) :=
  chainPlanFrom n n (Nat.le_refl n)

private theorem chainPlanFrom_length (n remaining : Nat) (hLe : remaining ≤ n) :
    (chainPlanFrom n remaining hLe).length = remaining := by
  induction remaining with
  | zero => rfl
  | succ r ih =>
    simp only [chainPlanFrom, List.length_cons]
    rw [ih (by omega)]

private theorem chainPlanFrom_exec (n remaining : Nat) (hLe : remaining ≤ n) :
    execActions (sourceChain n).graph ⟨n - remaining, by omega⟩ (chainPlanFrom n remaining hLe) =
      some ⟨n, Nat.lt_succ_self n⟩ := by
  induction remaining with
  | zero =>
    simp only [chainPlanFrom, execActions]
    apply congrArg some
    apply Fin.ext
    simp
  | succ r ih =>
    simp only [chainPlanFrom, execActions]
    have hStep : (sourceChain n).graph.next ⟨n - (r + 1), by omega⟩ ⟨n - (r + 1), by omega⟩ =
        some ⟨n - r, by omega⟩ := by
      unfold sourceChain parametricChainWorld parametricChainGraph
      dsimp only
      match hDec : Nat.decEq (n - (r + 1)) (n - (r + 1)) with
      | isTrue _ =>
        apply congrArg some
        apply Fin.ext
        dsimp only
        omega
      | isFalse hNe =>
        exact absurd rfl hNe
    rw [hStep]
    exact ih (by omega)

/-- Drifted target graph with `n + 2` states: states `0 .. n` correspond to the source stages,
    while state `n + 1` is an extra intermediate verification state (`detour`).
    Prefix actions `0 .. n - 2` remain intact; action `n - 1` is severed (`none`); actions `n`
    and `n + 1` implement the 2-step verification detour `(n - 1) → detour → n`. -/
def driftedDetourGraph (n : Nat) : DetGraph (Fin (n + 2)) (Fin (n + 2)) where
  next s a :=
    if hLt : a.val + 1 < n then
      if hEq : s.val = a.val then some ⟨s.val + 1, by omega⟩ else some s
    else if a.val = n then
      if s.val + 1 = n then some ⟨n + 1, by omega⟩ else none
    else if a.val = n + 1 then
      if s.val = n + 1 then some ⟨n, by omega⟩ else none
    else
      none
  cost _ _ := 1

/-- Drifted target problem with `n + 2` states (`n + 1 < n + 2`, so exact isomorphism fails). -/
def driftedDetourChain (n : Nat) : DetProblem (Fin (n + 2)) (Fin (n + 2)) where
  graph := driftedDetourGraph n
  current := ⟨0, by omega⟩
  desired s := decide (s.val = n)

/-- Approximate morphism from `sourceChain n` to `driftedDetourChain n`:
    directly maps prefix actions `0 .. n - 2` and repairs the drifted final step `(n - 1) → n`
    via the 2-step detour patch `[n, n + 1]`. -/
def detourPartialSpec (n : Nat) :
    PartialMorphismSpec (sourceChain n) (driftedDetourChain n) where
  mapState s := ⟨s.val, by omega⟩
  mapCurrent := rfl
  mapGoal _ h := h
  mapAction a :=
    if a.val + 1 < n then some ⟨a.val, by omega⟩ else none
  repairBridge s1 a1 s1' :=
    if s1.val + 1 = n ∧ a1.val + 1 = n ∧ s1'.val = n then
      some [⟨n, by omega⟩, ⟨n + 1, by omega⟩]
    else
      none
  costSlack := 0
  maxRepairLen := 2
  maxRepairCost := 2

private theorem detour_repair_exec (n : Nat) (hn : 2 ≤ n) :
    execActions (driftedDetourChain n).graph ⟨n - 1, by omega⟩
      [⟨n, by omega⟩, ⟨n + 1, by omega⟩] = some ⟨n, by omega⟩ := by
  have h1 : (driftedDetourChain n).graph.next ⟨n - 1, by omega⟩ ⟨n, by omega⟩ =
      some ⟨n + 1, by omega⟩ := by
    unfold driftedDetourChain driftedDetourGraph
    dsimp only
    have hNotLt : ¬ (n + 1 < n) := by omega
    have hPrev : n - 1 + 1 = n := by omega
    simp only [hNotLt, hPrev, ↓reduceDIte, ↓reduceIte]
  have h2 : (driftedDetourChain n).graph.next ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ =
      some ⟨n, by omega⟩ := by
    unfold driftedDetourChain driftedDetourGraph
    dsimp only
    have hNotLt : ¬ (n + 1 + 1 < n) := by omega
    have hNeN : ¬ (n + 1 = n) := by omega
    simp only [hNotLt, hNeN, ↓reduceDIte, ↓reduceIte]
  simp only [execActions, h1, h2]

private theorem detour_repair_cost (n : Nat) (hn : 2 ≤ n) :
    detExecCost (driftedDetourChain n).graph ⟨n - 1, by omega⟩
      [⟨n, by omega⟩, ⟨n + 1, by omega⟩] = 2 := by
  have h1 : (driftedDetourChain n).graph.next ⟨n - 1, by omega⟩ ⟨n, by omega⟩ =
      some ⟨n + 1, by omega⟩ := by
    unfold driftedDetourChain driftedDetourGraph
    dsimp only
    have hNotLt : ¬ (n + 1 < n) := by omega
    have hPrev : n - 1 + 1 = n := by omega
    simp only [hNotLt, hPrev, ↓reduceDIte, ↓reduceIte]
  have h2 : (driftedDetourChain n).graph.next ⟨n + 1, by omega⟩ ⟨n + 1, by omega⟩ =
      some ⟨n, by omega⟩ := by
    unfold driftedDetourChain driftedDetourGraph
    dsimp only
    have hNotLt : ¬ (n + 1 + 1 < n) := by omega
    have hNeN : ¬ (n + 1 = n) := by omega
    simp only [hNotLt, hNeN, ↓reduceDIte, ↓reduceIte]
  simp only [detExecCost, h1, h2]
  rfl

private theorem detour_transfer_from (n : Nat) (hn : 2 ≤ n) :
    ∀ (remaining : Nat) (hGe : 1 ≤ remaining) (hLe : remaining ≤ n),
      ∃ plan2 : List (Fin (n + 2)),
        transferWithRepair (detourPartialSpec n) ⟨n - remaining, by omega⟩
          (chainPlanFrom n remaining hLe) = some (plan2, 1) ∧
        execActions (driftedDetourChain n).graph ⟨n - remaining, by omega⟩ plan2 =
          some ⟨n, by omega⟩ ∧
        plan2.length = remaining + 1 ∧
        detExecCost (driftedDetourChain n).graph ⟨n - remaining, by omega⟩ plan2 =
          remaining + 1
  | 0, hGe, _ => False.elim (Nat.not_succ_le_zero 0 hGe)
  | 1, _, hLe => by
    let patch : List (Fin (n + 2)) := [⟨n, by omega⟩, ⟨n + 1, by omega⟩]
    have hNext1 : (sourceChain n).graph.next ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ =
        some ⟨n, Nat.lt_succ_self n⟩ := by
      unfold sourceChain parametricChainWorld parametricChainGraph
      dsimp only
      match hDec : Nat.decEq (n - 1) (n - 1) with
      | isTrue _ =>
        apply congrArg some
        apply Fin.ext
        dsimp only
        omega
      | isFalse hNe =>
        exact absurd rfl hNe
    have hMapNone : (detourPartialSpec n).mapAction ⟨n - 1, by omega⟩ = none := by
      unfold detourPartialSpec
      dsimp only
      have hNotLt : ¬ (n - 1 + 1 < n) := by omega
      simp only [hNotLt, ↓reduceIte]
    have hBr : (detourPartialSpec n).repairBridge ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
        ⟨n, Nat.lt_succ_self n⟩ = some patch := by
      unfold detourPartialSpec
      dsimp only
      have hPrev : n - 1 + 1 = n := by omega
      simp only [hPrev, and_self, ↓reduceIte, patch]
    have hPatchLen : patch.length ≤ (detourPartialSpec n).maxRepairLen := Nat.le_refl 2
    have hPatchCost :
        detExecCost (driftedDetourChain n).graph ((detourPartialSpec n).mapState ⟨n - 1, by omega⟩) patch ≤
          (detourPartialSpec n).maxRepairCost := by
      show detExecCost (driftedDetourChain n).graph ⟨n - 1, by omega⟩ patch ≤ 2
      rw [detour_repair_cost n hn]
      exact Nat.le_refl 2
    have hTry : tryRepairStep (detourPartialSpec n) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
        ⟨n, Nat.lt_succ_self n⟩ = some patch :=
      tryRepairStep_of_patch (detourPartialSpec n) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
        ⟨n, Nat.lt_succ_self n⟩ patch hBr (detour_repair_exec n hn) hPatchLen hPatchCost
    have hStep : transferStep (detourPartialSpec n) ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩
        ⟨n, Nat.lt_succ_self n⟩ = some (patch, 1) := by
      unfold transferStep
      rw [hMapNone]
      dsimp only
      rw [hTry]
    refine ⟨patch, ?_, detour_repair_exec n hn, rfl, detour_repair_cost n hn⟩
    simp only [chainPlanFrom, transferWithRepair, hNext1, hStep, List.append_nil, Nat.add_zero]
  | r + 2, _, hLe => by
    let s1 : Fin (n + 1) := ⟨n - (r + 2), by omega⟩
    let a1 : Fin n := ⟨n - (r + 2), by omega⟩
    let s1' : Fin (n + 1) := ⟨n - (r + 1), by omega⟩
    let a2 : Fin (n + 2) := ⟨n - (r + 2), by omega⟩
    have hNext1 : (sourceChain n).graph.next s1 a1 = some s1' := by
      unfold sourceChain parametricChainWorld parametricChainGraph
      dsimp only [s1, a1, s1']
      match hDec : Nat.decEq (n - (r + 2)) (n - (r + 2)) with
      | isTrue _ =>
        apply congrArg some
        apply Fin.ext
        dsimp only
        omega
      | isFalse hNe =>
        exact absurd rfl hNe
    have hLtN : a1.val + 1 < n := by
      dsimp only [a1]
      omega
    have hMap : (detourPartialSpec n).mapAction a1 = some a2 := by
      unfold detourPartialSpec
      dsimp only
      simp only [hLtN, ↓reduceIte]
      rfl
    have hNext2 : (driftedDetourChain n).graph.next ((detourPartialSpec n).mapState s1) a2 =
        some ((detourPartialSpec n).mapState s1') := by
      unfold driftedDetourChain driftedDetourGraph detourPartialSpec
      dsimp only [s1, a2, s1']
      have hA2Lt : n - (r + 2) + 1 < n := by omega
      simp only [hA2Lt, ↓reduceDIte]
      apply congrArg some
      apply Fin.ext
      dsimp only
      omega
    have hSlack :
        (driftedDetourChain n).graph.cost ((detourPartialSpec n).mapState s1) a2 ≤
          (sourceChain n).graph.cost s1 a1 + (detourPartialSpec n).costSlack ∧
        (sourceChain n).graph.cost s1 a1 ≤
          (driftedDetourChain n).graph.cost ((detourPartialSpec n).mapState s1) a2 +
            (detourPartialSpec n).costSlack :=
      ⟨Nat.le_refl 1, Nat.le_refl 1⟩
    have hStep : transferStep (detourPartialSpec n) s1 a1 s1' = some ([a2], 0) := by
      unfold transferStep
      rw [hMap]
      dsimp only
      rw [hNext2]
      dsimp only
      split
      · rfl
      · rename_i hNe
        exact absurd rfl hNe
    obtain ⟨tailPlan, hTailTrans, hTailExec, hTailLen, hTailCost⟩ :=
      detour_transfer_from n hn (r + 1) (by omega) (by omega)
    refine ⟨a2 :: tailPlan, ?_, ?_, ?_, ?_⟩
    · have hUnf : chainPlanFrom n (r + 2) hLe = a1 :: chainPlanFrom n (r + 1) (by omega) := rfl
      rw [hUnf]
      have hEval : transferWithRepair (detourPartialSpec n) s1 (a1 :: chainPlanFrom n (r + 1) (by omega)) =
          some (a2 :: tailPlan, 1) := by
        unfold transferWithRepair
        rw [hNext1]
        dsimp only
        rw [hStep]
        dsimp only
        rw [hTailTrans]
        rfl
      exact hEval
    · simp only [execActions]
      have hNext2' : (driftedDetourChain n).graph.next ⟨n - (r + 2), by omega⟩ a2 =
          some ⟨n - (r + 1), by omega⟩ := hNext2
      rw [hNext2']
      exact hTailExec
    · simp only [List.length_cons, hTailLen]
    · simp only [detExecCost]
      have hNext2' : (driftedDetourChain n).graph.next ⟨n - (r + 2), by omega⟩ a2 =
          some ⟨n - (r + 1), by omega⟩ := hNext2
      rw [hNext2']
      show 1 + detExecCost (driftedDetourChain n).graph ⟨n - (r + 1), by omega⟩ tailPlan =
        (r + 2) + 1
      rw [hTailCost]
      omega

/-!
## 5. Cost-Drift Slack Witness (`costSlack = 1`, `defectCount = 0`) & Tight-Slack Control
-/

/-- Cost-drifted chain world: identical state and transition structure to `sourceChain n`,
    but every transition cost inflates from `1` to `2`. -/
def costDriftedGraph (n : Nat) : DetGraph (Fin (n + 1)) (Fin n) where
  next := (sourceChain n).graph.next
  cost _ _ := 2

def costDriftedChain (n : Nat) : DetProblem (Fin (n + 1)) (Fin n) where
  graph := costDriftedGraph n
  current := ⟨0, Nat.zero_lt_succ n⟩
  desired s := decide (s.val = n)

/-- Approximate morphism with `costSlack = 1` covering exact `+1` cost inflation at `0` defects. -/
def costDriftSpec (n : Nat) :
    PartialMorphismSpec (sourceChain n) (costDriftedChain n) where
  mapState s := s
  mapCurrent := rfl
  mapGoal _ h := h
  mapAction a := some a
  repairBridge _ _ _ := none
  costSlack := 1
  maxRepairLen := 0
  maxRepairCost := 0

/-- Tight zero-slack morphism (`costSlack = 0`) against the `+1` cost-drifted chain:
    must fail closed with `transferWithRepair = none` for every `n ≥ 2`. -/
def tightCostDriftSpec (n : Nat) :
    PartialMorphismSpec (sourceChain n) (costDriftedChain n) where
  mapState s := s
  mapCurrent := rfl
  mapGoal _ h := h
  mapAction a := some a
  repairBridge _ _ _ := none
  costSlack := 0
  maxRepairLen := 0
  maxRepairCost := 0

private theorem no_iso_costDrifted (n : Nat) (hn : 2 ≤ n) :
    ¬ Nonempty (ConceptWorldIso (sourceChain n) (costDriftedChain n)) := by
  rintro ⟨iso⟩
  have hCost := iso.preserveCost ⟨0, Nat.zero_lt_succ n⟩ ⟨0, by omega⟩
  have hEq : (2 : Nat) = 1 := hCost
  omega

private theorem costDrift_transfer_from (n : Nat) :
    ∀ (remaining : Nat) (hLe : remaining ≤ n),
      transferWithRepair (costDriftSpec n) ⟨n - remaining, by omega⟩
        (chainPlanFrom n remaining hLe) = some (chainPlanFrom n remaining hLe, 0) ∧
      execActions (costDriftedChain n).graph ⟨n - remaining, by omega⟩
        (chainPlanFrom n remaining hLe) = some ⟨n, Nat.lt_succ_self n⟩ ∧
      detExecCost (costDriftedChain n).graph ⟨n - remaining, by omega⟩
        (chainPlanFrom n remaining hLe) = 2 * remaining
  | 0, _ => by
    refine ⟨rfl, ?_, rfl⟩
    simp only [chainPlanFrom, execActions]
    apply congrArg some
    apply Fin.ext
    simp
  | r + 1, hLe => by
    let s1 : Fin (n + 1) := ⟨n - (r + 1), by omega⟩
    let a1 : Fin n := ⟨n - (r + 1), by omega⟩
    let s1' : Fin (n + 1) := ⟨n - r, by omega⟩
    have hNext1 : (sourceChain n).graph.next s1 a1 = some s1' := by
      unfold sourceChain parametricChainWorld parametricChainGraph
      dsimp only [s1, a1, s1']
      match hDec : Nat.decEq (n - (r + 1)) (n - (r + 1)) with
      | isTrue _ =>
        apply congrArg some
        apply Fin.ext
        dsimp only
        omega
      | isFalse hNe =>
        exact absurd rfl hNe
    have hSlack :
        (costDriftedChain n).graph.cost ((costDriftSpec n).mapState s1) a1 ≤
          (sourceChain n).graph.cost s1 a1 + (costDriftSpec n).costSlack ∧
        (sourceChain n).graph.cost s1 a1 ≤
          (costDriftedChain n).graph.cost ((costDriftSpec n).mapState s1) a1 +
            (costDriftSpec n).costSlack :=
      ⟨Nat.le_refl 2, Nat.le_succ_of_le (Nat.le_succ 1)⟩
    have hStep : transferStep (costDriftSpec n) s1 a1 s1' = some ([a1], 0) := by
      unfold transferStep
      have hMap : (costDriftSpec n).mapAction a1 = some a1 := rfl
      have hNext2 : (costDriftedChain n).graph.next ((costDriftSpec n).mapState s1) a1 =
          some ((costDriftSpec n).mapState s1') := hNext1
      rw [hMap]
      dsimp only
      rw [hNext2]
      dsimp only
      split
      · rfl
      · rename_i hNe
        exact absurd rfl hNe
    have ⟨hTailTrans, hTailExec, hTailCost⟩ := costDrift_transfer_from n r (by omega)
    have hUnf : chainPlanFrom n (r + 1) hLe = a1 :: chainPlanFrom n r (by omega) := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hUnf]
      have hEval : transferWithRepair (costDriftSpec n) s1 (a1 :: chainPlanFrom n r (by omega)) =
          some (a1 :: chainPlanFrom n r (by omega), 0) := by
        unfold transferWithRepair
        rw [hNext1]
        dsimp only
        rw [hStep]
        dsimp only
        rw [hTailTrans]
        rfl
      exact hEval
    · rw [hUnf]
      simp only [execActions]
      have hNext2 : (costDriftedChain n).graph.next s1 a1 = some s1' := hNext1
      rw [hNext2]
      exact hTailExec
    · rw [hUnf]
      simp only [detExecCost]
      have hNext2 : (costDriftedChain n).graph.next s1 a1 = some s1' := hNext1
      rw [hNext2]
      show 2 + detExecCost (costDriftedChain n).graph s1' (chainPlanFrom n r (by omega)) =
        2 * (r + 1)
      rw [hTailCost]
      omega

private theorem tightCostDrift_transfer_none (n : Nat) (hn : 2 ≤ n) :
    transferWithRepair (tightCostDriftSpec n) (sourceChain n).current (sourceChainPlan n) = none := by
  cases hN : n with
  | zero => exact False.elim (Nat.not_succ_le_zero 1 (hN ▸ hn))
  | succ m =>
    let s0 : Fin (m + 2) := ⟨0, Nat.zero_lt_succ (m + 1)⟩
    let a0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let s1 : Fin (m + 2) := ⟨1, by omega⟩
    have hPlan : sourceChainPlan (m + 1) = a0 :: chainPlanFrom (m + 1) m (by omega) := by
      show ⟨m + 1 - (m + 1), by omega⟩ :: chainPlanFrom (m + 1) m (by omega) =
        a0 :: chainPlanFrom (m + 1) m (by omega)
      have hA : (⟨m + 1 - (m + 1), by omega⟩ : Fin (m + 1)) = a0 := by
        apply Fin.ext
        simp [a0]
      rw [hA]
    have hNext1 : (sourceChain (m + 1)).graph.next s0 a0 = some s1 := rfl
    have hNotSlack :
        ¬ ((costDriftedChain (m + 1)).graph.cost ((tightCostDriftSpec (m + 1)).mapState s0) a0 ≤
            (sourceChain (m + 1)).graph.cost s0 a0 + (tightCostDriftSpec (m + 1)).costSlack ∧
           (sourceChain (m + 1)).graph.cost s0 a0 ≤
            (costDriftedChain (m + 1)).graph.cost ((tightCostDriftSpec (m + 1)).mapState s0) a0 +
              (tightCostDriftSpec (m + 1)).costSlack) := by
      intro hPair
      have hBad : 2 ≤ 1 + 0 := hPair.1
      omega
    have hStepNone : transferStep (tightCostDriftSpec (m + 1)) s0 a0 s1 = none := by
      unfold transferStep
      have hMap : (tightCostDriftSpec (m + 1)).mapAction a0 = some a0 := rfl
      have hNext2 : (costDriftedChain (m + 1)).graph.next ((tightCostDriftSpec (m + 1)).mapState s0) a0 =
          some ((tightCostDriftSpec (m + 1)).mapState s1) := hNext1
      rw [hMap]
      dsimp only
      rw [hNext2]
      dsimp only
      split
      · rfl
      · rename_i hNe
        exact absurd rfl hNe
    rw [hPlan]
    show transferWithRepair (tightCostDriftSpec (m + 1)) s0 (a0 :: chainPlanFrom (m + 1) m (by omega)) = none
    unfold transferWithRepair
    rw [hNext1]
    dsimp only
    rw [hStepNone]

/-!
## 6. Unbridgeable Cut Fail-Closed Negative Control (`n ≥ 2`)
-/

/-- Unbridgeable cut graph: all transitions into the goal state `n` are completely severed
    (`next s a = none` whenever `s.val + 1 ≥ n`), leaving no detour path to the goal. -/
def unbridgeableCutGraph (n : Nat) : DetGraph (Fin (n + 1)) (Fin n) where
  next s a :=
    if hLt : s.val + 1 < n then
      if s.val = a.val then some ⟨s.val + 1, by omega⟩ else none
    else
      none
  cost _ _ := 1

def unbridgeableCutWorld (n : Nat) : DetProblem (Fin (n + 1)) (Fin n) where
  graph := unbridgeableCutGraph n
  current := ⟨0, Nat.zero_lt_succ n⟩
  desired s := decide (s.val = n)

private theorem unbridgeableCut_step_lt (n : Nat) (s t : Fin (n + 1)) (a : Fin n)
    (hStep : (unbridgeableCutGraph n).next s a = some t) :
    t.val < n := by
  unfold unbridgeableCutGraph at hStep
  dsimp only at hStep
  split at hStep
  · rename_i hLt
    split at hStep
    · injection hStep with hEq
      rw [← hEq]
      exact hLt
    · cases hStep
  · cases hStep

private theorem unbridgeableCut_path_lt (n : Nat) :
    ∀ {u v : Fin (n + 1)},
      ActionPath (unbridgeableCutGraph n).toActionGraph u v →
      u.val < n →
      v.val < n
  | _, _, .nil _, hU => hU
  | _, _, .cons (u := u) (v := mid) a hStep rest, _ =>
    unbridgeableCut_path_lt n rest (unbridgeableCut_step_lt n u mid a hStep)

private theorem unbridgeableCut_not_solvable (n : Nat) (hn : 2 ≤ n) :
    ¬ Solvable (unbridgeableCutWorld n).toProblem := by
  rintro ⟨sol⟩
  have hStartLt : (unbridgeableCutWorld n).current.val < n := by
    show 0 < n
    omega
  have hTargetLt : sol.target.val < n :=
    unbridgeableCut_path_lt n sol.path hStartLt
  have hGoal : decide (sol.target.val = n) = true := sol.reachesDesired
  have hTargetEq : sol.target.val = n := of_decide_eq_true hGoal
  omega

private theorem unbridgeableCut_transfer_none (n : Nat) (hn : 2 ≤ n)
    (spec : PartialMorphismSpec (sourceChain n) (unbridgeableCutWorld n)) :
    transferWithRepair spec (sourceChain n).current (sourceChainPlan n) = none := by
  cases hTrans : transferWithRepair spec (sourceChain n).current (sourceChainPlan n) with
  | none => rfl
  | some res =>
    rcases res with ⟨plan2, k⟩
    have hExec1 : execActions (sourceChain n).graph (sourceChain n).current (sourceChainPlan n) =
        some ⟨n, Nat.lt_succ_self n⟩ := by
      have hFrom := chainPlanFrom_exec n n (Nat.le_refl n)
      have hCur : (⟨n - n, by omega⟩ : Fin (n + 1)) = (sourceChain n).current := by
        apply Fin.ext
        simp [sourceChain, parametricChainWorld]
      rw [hCur] at hFrom
      exact hFrom
    have hGoal1 : (sourceChain n).desired ⟨n, Nat.lt_succ_self n⟩ = true := by
      show decide (n = n) = true
      simp
    have hValid :=
      (transferWithRepair_valid_plan_bounds spec (sourceChainPlan n) ⟨n, Nat.lt_succ_self n⟩
        plan2 k hExec1 hGoal1 hTrans).1
    unfold isValidPlan at hValid
    cases hExec2 : execActions (unbridgeableCutWorld n).graph (unbridgeableCutWorld n).current plan2 with
    | none =>
      rw [hExec2] at hValid
      cases hValid
    | some t =>
      rw [hExec2] at hValid
      exact False.elim (unbridgeableCut_not_solvable n hn
        ⟨detSolution (unbridgeableCutWorld n) plan2 t hExec2 hValid⟩)

/-!
## 7. Headline Theorem: Approximate Morphism Transfer with Bounded Repair Distance
-/

/-- **Theorem (`approximate_morphism_transfer_bounded_repair`)**:
    1. *Unconditional Bounded-Repair Soundness, Quantitative Bounds & Completeness*:
       For arbitrary deterministic problems `W1 : DetProblem S1 A1` and `W2 : DetProblem S2 A2`
       (`[DecidableEq S2]`), any `spec : PartialMorphismSpec W1 W2`, and any verified source plan
       `acts` reaching `sEnd` with `W1.desired sEnd = true`:
       - (a) *Unconditional fail-closed soundness & bounds*: ANY `some (plan2, k)` returned by
         `transferWithRepair spec W1.current acts` (without trusting `repairBridge` or assuming
         `BoundedRepairTrace`) satisfies `isValidPlan W2 plan2 = true`, `k ≤ acts.length`,
         `plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen`,
         `plan2.length ≤ acts.length + k * spec.maxRepairLen`,
         `detExecCost W2.graph W2.current plan2 ≤ detExecCost W1.graph W1.current acts + acts.length * spec.costSlack + k * spec.maxRepairCost`,
         and exact zero-defect, zero-slack isomorphism parity (`k = 0 → spec.costSlack = 0 → plan2.length = acts.length ∧ detExecCost W2 = detExecCost W1`).
       - (b) *Completeness*: whenever `BoundedRepairTrace spec W1.current acts` holds,
         `transferWithRepair spec W1.current acts` computably produces `some (plan2, k)` satisfying
         every soundness, length, cost, and zero-defect parity property above.
    2. *Non-Isomorphic Drifted-World Separation Witness*: For every `n ≥ 2`, exact structural
       isomorphism fails universally (`¬ Nonempty (ConceptWorldIso (sourceChain n) (driftedDetourChain n))`)
       due to the extra intermediate verification state (`n + 2` vs `n + 1` states), yet
       `transferWithRepair (detourPartialSpec n)` solves `driftedDetourChain n` with exact
       `defectCount = 1`, `isValidPlan = true`, `plan2.length = n + 1`, and `detExecCost = n + 1`.
    3. *Cost-Drift Slack Witness & Tight-Slack Control*: For every `n ≥ 2`, `+1` per-step cost
       inflation breaks exact `ConceptWorldIso (sourceChain n) (costDriftedChain n)`,
       `transferWithRepair (costDriftSpec n)` (`costSlack = 1`) succeeds with `defectCount = 0`,
       `isValidPlan = true`, `plan2.length = n`, and `detExecCost = 2 * n`, while the tight-slack
       control `tightCostDriftSpec n` (`costSlack = 0`) fails closed with `transferWithRepair = none`.
    4. *Unbridgeable Cut Fail-Closed Negative Control*: For every `n ≥ 2`, `unbridgeableCutWorld n`
       is unsolvable (`¬ Solvable (unbridgeableCutWorld n).toProblem`) and `transferWithRepair spec`
       returns `none` for EVERY `PartialMorphismSpec (sourceChain n) (unbridgeableCutWorld n)`. -/
theorem approximate_morphism_transfer_bounded_repair :
    (∀ {S1 A1 S2 A2 : Type} [DecidableEq S2]
      {W1 : DetProblem S1 A1} {W2 : DetProblem S2 A2}
      (spec : PartialMorphismSpec W1 W2) (acts : List A1) (sEnd : S1),
      execActions W1.graph W1.current acts = some sEnd →
      W1.desired sEnd = true →
      (∀ (plan2 : List A2) (k : Nat),
        transferWithRepair spec W1.current acts = some (plan2, k) →
        isValidPlan W2 plan2 = true ∧
        k ≤ acts.length ∧
        plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
        plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
        detExecCost W2.graph W2.current plan2 ≤
          detExecCost W1.graph W1.current acts +
            acts.length * spec.costSlack + k * spec.maxRepairCost ∧
        (k = 0 → spec.costSlack = 0 →
          plan2.length = acts.length ∧
          detExecCost W2.graph W2.current plan2 =
            detExecCost W1.graph W1.current acts)) ∧
      (BoundedRepairTrace spec W1.current acts →
        ∃ (plan2 : List A2) (k : Nat),
          transferWithRepair spec W1.current acts = some (plan2, k) ∧
          isValidPlan W2 plan2 = true ∧
          k ≤ acts.length ∧
          plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
          plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
          detExecCost W2.graph W2.current plan2 ≤
            detExecCost W1.graph W1.current acts +
              acts.length * spec.costSlack + k * spec.maxRepairCost ∧
          (k = 0 → spec.costSlack = 0 →
            plan2.length = acts.length ∧
            detExecCost W2.graph W2.current plan2 =
              detExecCost W1.graph W1.current acts))) ∧
    (∀ (n : Nat), 2 ≤ n →
      ¬ Nonempty (ConceptWorldIso (sourceChain n) (driftedDetourChain n)) ∧
      ∃ (plan2 : List (Fin (n + 2))),
        transferWithRepair (detourPartialSpec n) (sourceChain n).current (sourceChainPlan n) =
          some (plan2, 1) ∧
        isValidPlan (driftedDetourChain n) plan2 = true ∧
        plan2.length = n + 1 ∧
        detExecCost (driftedDetourChain n).graph (driftedDetourChain n).current plan2 = n + 1) ∧
    (∀ (n : Nat), 2 ≤ n →
      ¬ Nonempty (ConceptWorldIso (sourceChain n) (costDriftedChain n)) ∧
      transferWithRepair (tightCostDriftSpec n) (sourceChain n).current (sourceChainPlan n) = none ∧
      ∃ (plan2 : List (Fin n)),
        transferWithRepair (costDriftSpec n) (sourceChain n).current (sourceChainPlan n) =
          some (plan2, 0) ∧
        isValidPlan (costDriftedChain n) plan2 = true ∧
        plan2.length = n ∧
        detExecCost (costDriftedChain n).graph (costDriftedChain n).current plan2 = 2 * n) ∧
    (∀ (n : Nat), 2 ≤ n →
      ¬ Solvable (unbridgeableCutWorld n).toProblem ∧
      ∀ (spec : PartialMorphismSpec (sourceChain n) (unbridgeableCutWorld n)),
        transferWithRepair spec (sourceChain n).current (sourceChainPlan n) = none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro S1 A1 S2 A2 _ W1 W2 spec acts sEnd hExec1 hGoal1
    have hUncond :
        ∀ (plan2 : List A2) (k : Nat),
          transferWithRepair spec W1.current acts = some (plan2, k) →
          isValidPlan W2 plan2 = true ∧
          k ≤ acts.length ∧
          plan2.length ≤ (acts.length - k) + k * spec.maxRepairLen ∧
          plan2.length ≤ acts.length + k * spec.maxRepairLen ∧
          detExecCost W2.graph W2.current plan2 ≤
            detExecCost W1.graph W1.current acts +
              acts.length * spec.costSlack + k * spec.maxRepairCost ∧
          (k = 0 → spec.costSlack = 0 →
            plan2.length = acts.length ∧
            detExecCost W2.graph W2.current plan2 =
              detExecCost W1.graph W1.current acts) := by
      intro plan2 k hTrans
      exact transferWithRepair_valid_plan_bounds spec acts sEnd plan2 k hExec1 hGoal1 hTrans
    refine ⟨hUncond, ?_⟩
    intro hTrace
    obtain ⟨plan2, k, hTrans⟩ := transferWithRepair_complete spec acts W1.current hTrace
    exact ⟨plan2, k, hTrans, hUncond plan2 k hTrans⟩
  · intro n hn
    refine ⟨no_iso_of_fin_card_lt (by omega : n + 1 < n + 2), ?_⟩
    obtain ⟨plan2, hTrans, hExec, hLen, hCost⟩ :=
      detour_transfer_from n hn n (by omega) (Nat.le_refl n)
    have hCur1 : (⟨n - n, by omega⟩ : Fin (n + 1)) = (sourceChain n).current := by
      apply Fin.ext
      simp [sourceChain, parametricChainWorld]
    have hCur2 : (⟨n - n, by omega⟩ : Fin (n + 2)) = (driftedDetourChain n).current := by
      apply Fin.ext
      simp [driftedDetourChain]
    rw [hCur1] at hTrans
    rw [hCur2] at hExec hCost
    have hValid : isValidPlan (driftedDetourChain n) plan2 = true := by
      unfold isValidPlan
      rw [hExec]
      show decide (n = n) = true
      simp
    exact ⟨plan2, hTrans, hValid, hLen, hCost⟩
  · intro n hn
    refine ⟨no_iso_costDrifted n hn, tightCostDrift_transfer_none n hn, ?_⟩
    have ⟨hTrans, hExec, hCost⟩ := costDrift_transfer_from n n (Nat.le_refl n)
    have hCur1 : (⟨n - n, by omega⟩ : Fin (n + 1)) = (sourceChain n).current := by
      apply Fin.ext
      simp [sourceChain, parametricChainWorld]
    have hCur2 : (⟨n - n, by omega⟩ : Fin (n + 1)) = (costDriftedChain n).current := by
      apply Fin.ext
      simp [costDriftedChain]
    rw [hCur1] at hTrans
    rw [hCur2] at hExec hCost
    have hValid : isValidPlan (costDriftedChain n) (sourceChainPlan n) = true := by
      unfold isValidPlan sourceChainPlan
      rw [hExec]
      show decide (n = n) = true
      simp
    have hLen : (sourceChainPlan n).length = n := chainPlanFrom_length n n (Nat.le_refl n)
    exact ⟨sourceChainPlan n, hTrans, hValid, hLen, hCost⟩
  · intro n hn
    exact ⟨unbridgeableCut_not_solvable n hn, unbridgeableCut_transfer_none n hn⟩

end Link
